"""Traductor de PDFs con interfaz gráfica (GUI) que conserva el formato original.

Traduce archivos PDF de inglés a español usando un motor gratuito sin clave API,
manteniendo imágenes, gráficos vectoriales, tablas, bloques de código, fórmulas
matemáticas, fondos de color, tipografía aproximada y disposición de bloques
mediante PyMuPDF. Opcionalmente genera también un PDF bilingüe con páginas
alternadas (inglés / español).
"""

from __future__ import annotations

import html
import os
import queue
import re
import subprocess
import sys
import threading
import time
from dataclasses import dataclass
from pathlib import Path
from typing import Callable
import tkinter as tk
from tkinter import filedialog, messagebox, ttk
from tkinter.scrolledtext import ScrolledText

import pymupdf
import requests

try:
    from deep_translator import MyMemoryTranslator
except ImportError:
    MyMemoryTranslator = None


# Etiquetas de idiomas disponibles en la interfaz
LANGUAGES = {
    "Inglés (en)": "en",
    "Español (es)": "es",
    "Francés (fr)": "fr",
    "Alemán (de)": "de",
    "Italiano (it)": "it",
    "Portugués (pt)": "pt",
}

# Pistas en nombres de fuentes para detectar la familia tipográfica original
MONO_FONT_HINTS = (
    "mono",
    "courier",
    "consolas",
    "menlo",
    "inconsolata",
    "fira code",
    "firacode",
    "source code",
    "sourcecode",
    "code",
    "fixed",
    "typewriter",
    "ocr",
    "cmtt",
    "lmtt",
    "txtt",
    "ecrmtt",
    "tt10",
    "tt9",
    "tt8",
)
MATH_FONT_HINTS = (
    "cmmi",
    "cmsy",
    "cmex",
    "msam",
    "msbm",
    "eufm",
    "eurm",
    "rsfs",
    "math",
    "symbol",
    "mtex",
    "stix",
    "cambriamath",
    "txsy",
    "txmi",
    "pxsy",
    "pxmi",
)
SERIF_FONT_HINTS = (
    "serif",
    "times",
    "baskerville",
    "garamond",
    "georgia",
    "palatino",
    "cambria",
    "minion",
    "book",
    "roman",
    "charter",
    "century",
    "cmr",
    "cmbx",
    "cmti",
    "lmr",
)
SANS_FONT_HINTS = (
    "sans",
    "arial",
    "helvetica",
    "calibri",
    "verdana",
    "tahoma",
    "gothic",
    "futura",
    "roboto",
    "inter",
    "segoe",
    "myriad",
    "open sans",
    "opensans",
    "lato",
    "ubuntu",
    "cmss",
    "lmss",
)

BATCH_SEPARATOR = "@@SEP@@"
BATCH_SPLIT_RE = re.compile(r"\s*@@\s*SEP\s*@@\s*", flags=re.IGNORECASE)
URL_ONLY_RE = re.compile(r"^(https?://|www\.)\S+$", flags=re.IGNORECASE)
TOC_LINE_RE = re.compile(r"^(?P<title>.+?)\s*(?:\.\s*){3,}\s*(?P<page>\d{1,4})\s*$")
TOC_SECTION_RE = re.compile(r"^\d+(?:\.\d+)*\s+\S+.*?\s+\d{1,4}$")

# Patrones para detectar código fuente incluso si usa fuente proporcional (ej. LaTeX listings)
CODE_SYNTAX_RE = re.compile(
    r"(?:"
    r"//|/\*|\*/|>>=|<<=|\^=|!=|==|<=|>=|->|"
    r"\b(?:sizeof|return|void|int|char|uint\d*_t|struct|typedef|assert|else|while|for)\s*[\(\{;]|"
    r"\b(?:def|import|from|class)\s+[A-Za-z_]\w*|"
    r"^\s*\d*\s*(?:f\s*o\s*r|w\s*h\s*i\s*l\s*e|r\s*e\s*t\s*u\s*r\s*n|v\s*o\s*i\s*d|i\s*f|e\s*l\s*s\s*e)\b"
    r")"
)
MATH_SYMBOLS = set("=<>≤≥≠∈∉∑∏∫√∞±×÷·−⌊⌋⌈⌉∆Δαβγδεθλμπσφω∀∃⊂⊃∪∩→←↔≈≡")
MATH_KEYWORDS = {
    "mod",
    "deg",
    "log",
    "ln",
    "exp",
    "sin",
    "cos",
    "tan",
    "min",
    "max",
    "crc",
    "crcu",
    "gf",
    "xor",
    "and",
    "pow",
}
IDENTIFIER_RE = re.compile(r"^[A-Za-z0-9_./+\-≤≥=,:()\[\]%±]+$")


@dataclass
class TextBlockInfo:
    """Almacena el texto y los metadatos visuales de un bloque traducible."""

    orig_bbox: pymupdf.Rect
    redact_rects: list[pymupdf.Rect]
    expanded_bbox: pymupdf.Rect
    text: str
    font_family: str
    font_size: float
    color_hex: str
    is_bold: bool
    is_italic: bool
    text_align: str
    line_height: float
    clip_bounds: pymupdf.Rect | None = None
    preserve_suffix: str = ""


class TranslationCancelled(Exception):
    """Se lanza cuando el usuario cancela la traducción en curso."""


class FreeTranslator:
    """Traductor gratuito sin clave API basado en Google Translate (endpoint gtx).

    Incluye caché en memoria para textos repetidos (encabezados, pies de página),
    agrupación por lotes para acelerar libros largos, reintentos con espera
    exponencial ante límites de frecuencia y respaldo opcional con MyMemory.
    """

    GTX_URL = "https://translate.googleapis.com/translate_a/single"

    def __init__(
        self,
        source_lang: str = "en",
        target_lang: str = "es",
        request_delay: float = 0.25,
        max_retries: int = 4,
        cancel_event: threading.Event | None = None,
    ) -> None:
        """Inicializa la sesión HTTP, la caché y los parámetros de reintento."""
        self.source_lang = source_lang
        self.target_lang = target_lang
        self.request_delay = request_delay
        self.max_retries = max_retries
        self.cancel_event = cancel_event or threading.Event()
        self.cache: dict[str, str] = {}
        self.session = requests.Session()
        self.session.headers.update(
            {
                "User-Agent": (
                    "Mozilla/5.0 (Windows NT 10.0; Win64; x64) "
                    "AppleWebKit/537.36 (KHTML, like Gecko) "
                    "Chrome/124.0.0.0 Safari/537.36"
                )
            }
        )
        self._last_request_time = 0.0

    def _check_cancelled(self) -> None:
        """Comprueba si el usuario solicitó cancelar y detiene el proceso."""
        if self.cancel_event.is_set():
            raise TranslationCancelled("Traducción cancelada por el usuario.")

    def _throttle(self) -> None:
        """Aplica una pausa breve entre peticiones para evitar bloqueos."""
        elapsed = time.monotonic() - self._last_request_time
        wait = self.request_delay - elapsed
        if wait > 0:
            self.cancel_event.wait(wait)
        self._check_cancelled()
        self._last_request_time = time.monotonic()

    def _call_google_gtx(self, text: str) -> str:
        """Envía una petición POST al endpoint gtx de Google Translate con reintentos."""
        last_error: Exception | None = None

        for attempt in range(self.max_retries):
            self._check_cancelled()
            self._throttle()
            try:
                response = self.session.post(
                    self.GTX_URL,
                    params={
                        "client": "gtx",
                        "sl": self.source_lang,
                        "tl": self.target_lang,
                        "dt": "t",
                    },
                    data={"q": text},
                    timeout=25,
                )
                if response.status_code == 200:
                    data = response.json()
                    if data and data[0]:
                        return "".join(
                            segment[0] for segment in data[0] if segment and segment[0]
                        )
                    return text

                if response.status_code in (429, 500, 502, 503, 504):
                    backoff = min(2.0 * (2**attempt), 20.0)
                    self.cancel_event.wait(backoff)
                    last_error = RuntimeError(
                        f"HTTP {response.status_code} del servicio de traducción."
                    )
                    continue

                response.raise_for_status()
            except TranslationCancelled:
                raise
            except Exception as exc:
                last_error = exc
                backoff = min(1.5 * (2**attempt), 15.0)
                self.cancel_event.wait(backoff)

        raise RuntimeError(
            f"No se pudo traducir tras {self.max_retries} intentos: {last_error}"
        )

    def _fallback_mymemory(self, text: str) -> str | None:
        """Intenta traducir fragmentos cortos (<= 500 caracteres) con MyMemory."""
        if MyMemoryTranslator is None or len(text) > 500:
            return None
        try:
            translator = MyMemoryTranslator(
                source=self.source_lang, target=self.target_lang
            )
            result = translator.translate(text)
            return result if result else None
        except Exception:
            return None

    def translate_text(self, text: str) -> str:
        """Traduce un texto individual usando caché y dividiéndolo si supera el límite."""
        cleaned = text.strip()
        if not cleaned:
            return text
        if cleaned in self.cache:
            return self.cache[cleaned]

        if len(cleaned) > 3500:
            chunks = self._split_long_text(cleaned, max_chars=3200)
            translated_chunks = [self.translate_text(chunk) for chunk in chunks]
            translated = " ".join(translated_chunks)
            self.cache[cleaned] = translated
            return translated

        try:
            translated = self._call_google_gtx(cleaned)
        except TranslationCancelled:
            raise
        except Exception:
            fallback = self._fallback_mymemory(cleaned)
            if fallback is None:
                raise
            translated = fallback

        self.cache[cleaned] = translated
        return translated

    def translate_batch(self, texts: list[str], max_batch_chars: int = 3400) -> list[str]:
        """Traduce una lista de textos agrupándolos en lotes para reducir peticiones."""
        results: list[str | None] = [None] * len(texts)
        pending_indices: list[int] = []

        for idx, text in enumerate(texts):
            key = text.strip()
            if not key:
                results[idx] = text
            elif key in self.cache:
                results[idx] = self.cache[key]
            else:
                pending_indices.append(idx)

        current_batch: list[int] = []
        current_len = 0

        def flush_batch(batch_indices: list[int]) -> None:
            if not batch_indices:
                return
            self._check_cancelled()

            if len(batch_indices) == 1:
                i = batch_indices[0]
                results[i] = self.translate_text(texts[i])
                return

            batch_texts = [texts[i].strip() for i in batch_indices]
            payload = f"\n{BATCH_SEPARATOR}\n".join(batch_texts)
            try:
                raw_translated = self._call_google_gtx(payload)
                parts = [p.strip() for p in BATCH_SPLIT_RE.split(raw_translated)]
                if len(parts) == len(batch_indices):
                    for i, src, dst in zip(batch_indices, batch_texts, parts):
                        self.cache[src] = dst
                        results[i] = dst
                    return
            except TranslationCancelled:
                raise
            except Exception:
                pass

            for i in batch_indices:
                results[i] = self.translate_text(texts[i])

        for idx in pending_indices:
            t = texts[idx].strip()
            if len(t) > max_batch_chars:
                flush_batch(current_batch)
                current_batch = []
                current_len = 0
                results[idx] = self.translate_text(t)
                continue

            extra = len(t) + len(BATCH_SEPARATOR) + 2
            if current_batch and (current_len + extra > max_batch_chars):
                flush_batch(current_batch)
                current_batch = []
                current_len = 0

            current_batch.append(idx)
            current_len += extra

        flush_batch(current_batch)
        return [r if r is not None else texts[i] for i, r in enumerate(results)]

    @staticmethod
    def _split_long_text(text: str, max_chars: int = 3200) -> list[str]:
        """Divide un texto muy extenso en fragmentos respetando límites de oración."""
        sentences = re.split(r"(?<=[.!?])\s+", text)
        chunks: list[str] = []
        current = ""
        for sentence in sentences:
            if len(current) + len(sentence) + 1 <= max_chars:
                current = f"{current} {sentence}".strip()
            else:
                if current:
                    chunks.append(current)
                if len(sentence) <= max_chars:
                    current = sentence
                else:
                    for pos in range(0, len(sentence), max_chars):
                        chunks.append(sentence[pos : pos + max_chars])
                    current = ""
        if current:
            chunks.append(current)
        return chunks


class PDFTranslatorEngine:
    """Motor de extracción, protección de layout, redacción y re-inserción en PDFs."""

    # ------------------------------------------------------------------
    # Detección de geometría de página: tablas, recuadros y gráficos
    # ------------------------------------------------------------------

    @staticmethod
    def _detect_page_structures(
        page: pymupdf.Page,
    ) -> tuple[list[pymupdf.Rect], list[pymupdf.Rect], list[pymupdf.Rect], list[pymupdf.Rect]]:
        """Detecta tablas, celdas, marcos vectoriales y gráficos en la página.

        Devuelve una tupla:
            (table_bboxes, table_cells, bordered_frames, chart_frames)
        """
        page_rect = page.rect
        table_bboxes: list[pymupdf.Rect] = []
        table_cells: list[pymupdf.Rect] = []

        # 1. Detectar tablas y sus celdas con PyMuPDF
        try:
            found = page.find_tables()
            for tbl in getattr(found, "tables", []):
                t_rect = pymupdf.Rect(tbl.bbox)
                if t_rect.width < 40 or t_rect.height < 18:
                    continue
                valid_cells = [
                    pymupdf.Rect(c)
                    for c in (tbl.cells or [])
                    if c is not None
                    and (c[2] - c[0]) > 4.0
                    and (c[3] - c[1]) > 4.0
                ]
                # Considerar tabla real si tiene al menos 2 celdas válidas
                if len(valid_cells) >= 2:
                    table_bboxes.append(t_rect)
                    table_cells.extend(valid_cells)
        except Exception:
            pass

        # 2. Detectar marcos/cuadros con borde (listados de código, gráficos, cajas)
        drawings = page.get_drawings() or []
        bordered_frames: list[pymupdf.Rect] = []
        drawing_rects: list[pymupdf.Rect] = []
        h_lines: list[pymupdf.Rect] = []
        v_lines: list[pymupdf.Rect] = []

        for d in drawings:
            r = d.get("rect")
            if r is None:
                continue
            rect = pymupdf.Rect(r)
            drawing_rects.append(rect)
            has_stroke = d.get("color") is not None

            # Guardar segmentos horizontales/verticales largos para reconstruir marcos LaTeX de 4 líneas
            if rect.width >= 100.0 and rect.height <= 3.0:
                h_lines.append(rect)
            elif rect.height >= 45.0 and rect.width <= 3.0:
                v_lines.append(rect)

            if (
                has_stroke
                and rect.width >= 100.0
                and rect.height >= 45.0
                and rect.width < page_rect.width * 0.96
                and rect.height < page_rect.height * 0.96
            ):
                if not any(
                    abs(rect.x0 - t.x0) < 6
                    and abs(rect.y0 - t.y0) < 6
                    and abs(rect.x1 - t.x1) < 6
                    and abs(rect.y1 - t.y1) < 6
                    for t in table_bboxes
                ):
                    bordered_frames.append(rect)

        # Reconstruir marcos rectangulares formados por 4 líneas independientes (ej. LaTeX listings)
        for i in range(len(h_lines)):
            top = h_lines[i]
            for j in range(i + 1, len(h_lines)):
                bot = h_lines[j]
                if abs(top.x0 - bot.x0) > 6.0 or abs(top.x1 - bot.x1) > 6.0:
                    continue
                y0, y1 = (top.y0, bot.y1) if top.y0 < bot.y0 else (bot.y0, top.y1)
                if not (45.0 <= (y1 - y0) < page_rect.height * 0.96):
                    continue
                x0, x1 = min(top.x0, bot.x0), max(top.x1, bot.x1)
                has_left = any(
                    abs(v.x0 - x0) <= 6.0 and v.y0 <= y0 + 6.0 and v.y1 >= y1 - 6.0
                    for v in v_lines
                )
                has_right = any(
                    abs(v.x0 - x1) <= 6.0 and v.y0 <= y0 + 6.0 and v.y1 >= y1 - 6.0
                    for v in v_lines
                )
                if has_left and has_right:
                    cand = pymupdf.Rect(x0, y0, x1, y1)
                    if not any(
                        abs(cand.x0 - t.x0) < 6
                        and abs(cand.y0 - t.y0) < 6
                        and abs(cand.x1 - t.x1) < 6
                        and abs(cand.y1 - t.y1) < 6
                        for t in table_bboxes
                    ):
                        bordered_frames.append(cand)

        # Deduplicar marcos casi idénticos (bordes dobles)
        unique_frames: list[pymupdf.Rect] = []
        for fr in sorted(bordered_frames, key=lambda r: r.get_area(), reverse=True):
            if not any(
                abs(fr.x0 - u.x0) < 4
                and abs(fr.y0 - u.y0) < 4
                and abs(fr.x1 - u.x1) < 4
                and abs(fr.y1 - u.y1) < 4
                for u in unique_frames
            ):
                unique_frames.append(fr)

        # 3. Identificar qué marcos parecen gráficos/diagramas (muchos trazos vectoriales)
        chart_frames: list[pymupdf.Rect] = []
        for fr in unique_frames:
            if fr.width < 150.0 or fr.height < 90.0:
                continue
            inner_drawings = sum(
                1
                for dr in drawing_rects
                if dr != fr
                and fr.contains(dr)
                and dr.get_area() < fr.get_area() * 0.85
            )
            if inner_drawings >= 18:
                chart_frames.append(fr)

        return table_bboxes, table_cells, unique_frames, chart_frames

    # ------------------------------------------------------------------
    # Clasificación de fuentes, código y fórmulas matemáticas
    # ------------------------------------------------------------------

    @staticmethod
    def _is_mono_span(span: dict) -> bool:
        """Determina si un span pertenece a una fuente monoespaciada (código)."""
        flags = span.get("flags", 0)
        font_name = span.get("font", "").lower()
        if flags & 8:
            return True
        return any(hint in font_name for hint in MONO_FONT_HINTS)

    @staticmethod
    def _is_math_span(span: dict) -> bool:
        """Determina si un span usa una fuente matemática (CMMI, CMSY, CMEX, etc.)."""
        font_name = span.get("font", "").lower()
        return any(hint in font_name for hint in MATH_FONT_HINTS)

    @staticmethod
    def _is_horizontal_span(span: dict, line_dir: tuple[float, float]) -> bool:
        """Comprueba que el texto esté en orientación horizontal estándar."""
        dx, dy = line_dir
        return dx >= 0.9 and abs(dy) <= 0.15

    @classmethod
    def _is_code_rows(cls, rows: list[dict]) -> bool:
        """Detecta si un conjunto de filas corresponde a código fuente."""
        total_chars = 0
        mono_chars = 0
        code_lines = 0
        non_empty_rows = 0

        for row in rows:
            text = row["text"].strip()
            if not text:
                continue
            non_empty_rows += 1
            for span in row["spans"]:
                st = span.get("text", "").strip()
                if not st:
                    continue
                n = len(st)
                total_chars += n
                if cls._is_mono_span(span):
                    mono_chars += n

            # Detección por sintaxis (cubre listados de LaTeX con fuente proporcional)
            if (
                CODE_SYNTAX_RE.search(text)
                or text.endswith((";", "{", "}"))
                or re.match(r"^\d*\s*//", text)
            ):
                code_lines += 1

        if total_chars == 0 or non_empty_rows == 0:
            return False
        if (mono_chars / total_chars) >= 0.80:
            return True
        if non_empty_rows >= 2 and (code_lines / non_empty_rows) >= 0.45:
            return True
        if non_empty_rows == 1 and code_lines == 1:
            t = rows[0]["text"].strip()
            if t.endswith((";", "{", "}")) and len(re.findall(r"[A-Za-z]{4,}", t)) <= 4:
                return True
        return False

    @classmethod
    def _count_prose_words(cls, rows: list[dict]) -> tuple[int, float, float]:
        """Cuenta palabras reales de prosa y calcula ratio de fuente/símbolos matemáticos."""
        prose_words = 0
        total_chars = 0
        math_font_chars = 0
        math_sym_chars = 0

        for row in rows:
            for span in row["spans"]:
                st = span.get("text", "")
                stripped = st.strip()
                if not stripped:
                    continue
                n = len(stripped)
                total_chars += n
                if cls._is_math_span(span):
                    math_font_chars += n
                math_sym_chars += sum(1 for ch in stripped if ch in MATH_SYMBOLS)

            # Extraer palabras alfabéticas reales (excluyendo identificadores CamelCase/math)
            for token in re.findall(r"\b[A-Za-z]{3,}\b", row["text"]):
                low = token.lower()
                if low in MATH_KEYWORDS:
                    continue
                # Ignorar identificadores técnicos CamelCase como MulByXpowD o CrcWordN
                if re.search(r"[a-z][A-Z]", token):
                    continue
                # Ignorar acrónimos cortos todo mayúsculas (CRC, ALU, CPU, AMD)
                if token.isupper() and len(token) <= 4:
                    continue
                prose_words += 1

        if total_chars == 0:
            return (0, 0.0, 0.0)
        return (
            prose_words,
            math_font_chars / total_chars,
            math_sym_chars / total_chars,
        )

    @classmethod
    def _is_math_block(cls, rows: list[dict]) -> bool:
        """Detecta fórmulas matemáticas independientes para conservarlas intactas."""
        prose_words, math_font_ratio, math_sym_ratio = cls._count_prose_words(rows)
        full_text = " ".join(r["text"] for r in rows).strip()
        if not full_text:
            return False

        # Ecuación con número a la derecha como "(1)" o "(15)" y casi sin prosa
        if prose_words == 0 and (math_font_ratio >= 0.15 or math_sym_ratio >= 0.06):
            return True
        if prose_words <= 1 and (math_font_ratio >= 0.30 or math_sym_ratio >= 0.10):
            return True
        if prose_words <= 2 and math_font_ratio >= 0.45 and math_sym_ratio >= 0.06:
            return True
        # Expresiones cortas tipo "v(x) = v_L(x) + ..." o "M(x), v(x)"
        if prose_words == 0 and re.search(r"[A-Za-z]\s*\([A-Za-z0-9,\s']+\)", full_text):
            return True
        return False

    @staticmethod
    def _is_translatable_text(text: str, in_table_cell: bool = False) -> bool:
        """Descarta vacíos, números puros, URLs o identificadores técnicos en tablas."""
        stripped = text.strip()
        if not stripped or URL_ONLY_RE.match(stripped):
            return False

        letters = sum(1 for ch in stripped if ch.isalpha())
        if letters < 2:
            return False

        if in_table_cell:
            # En celdas de tabla, conservar datos técnicos/códigos (CRC-32, AMD64, GCC/SSE2, N=2)
            words = re.findall(r"[A-Za-z]{3,}", stripped)
            if not words:
                return False
            # Si contiene "/" o dígitos pegados a letras o siglas (GCC/C++, CL/SSE2, 64K)
            if re.search(r"[/\\=]|\d+[A-Za-z]|[A-Za-z]-\d+", stripped):
                return False
            # Celdas de una sola palabra corta que suelen ser nombres propios/métodos
            # (ej. "Sarwate", "Black", "Slicing", "ICL", "CL")
            if len(stripped.split()) == 1 and stripped.lower() not in {
                "method",
                "platform",
                "improvement",
                "size",
                "total",
                "average",
                "time",
                "result",
                "results",
                "description",
                "name",
                "type",
                "value",
                "notes",
                "summary",
                "table",
                "figure",
            }:
                return False

        return True

    # ------------------------------------------------------------------
    # Reconstrucción de filas visuales y partición limpia de bloques
    # ------------------------------------------------------------------

    @staticmethod
    def _join_row_spans(spans: list[dict]) -> str:
        """Une los spans de una fila insertando espacios donde hay separación visual."""
        if not spans:
            return ""
        ordered = sorted(spans, key=lambda s: s["bbox"][0])
        parts: list[str] = []
        prev_x1: float | None = None
        prev_size: float = 10.0

        for sp in ordered:
            txt = sp.get("text", "")
            if not txt:
                continue
            x0, _, x1, _ = sp["bbox"]
            size = float(sp.get("size", 10.0))

            if prev_x1 is not None and parts:
                gap = x0 - prev_x1
                prev_ends_space = parts[-1][-1].isspace()
                cur_starts_space = txt[0].isspace()
                # En PDFs de LaTeX los espacios entre cambios de fuente son huecos X
                threshold = max(1.1, min(prev_size, size) * 0.14)
                if gap > threshold and not prev_ends_space and not cur_starts_space:
                    parts.append(" ")

            parts.append(txt)
            prev_x1 = max(prev_x1, x1) if prev_x1 is not None else x1
            prev_size = size

        return re.sub(r"\s+", " ", "".join(parts)).strip()

    @classmethod
    def _build_visual_rows(cls, spans: list[dict]) -> list[dict]:
        """Agrupa spans en filas visuales coherentes (incluyendo sub/superíndices)."""
        clean_spans = [s for s in spans if s.get("text", "").strip()]
        if not clean_spans:
            return []

        # Ordenar por centro vertical para agrupar correctamente subíndices y paréntesis altos
        clean_spans.sort(
            key=lambda s: ((s["bbox"][1] + s["bbox"][3]) / 2.0, s["bbox"][0])
        )

        row_clusters: list[dict] = []
        for sp in clean_spans:
            sy0, sy1 = sp["bbox"][1], sp["bbox"][3]
            scenter = (sy0 + sy1) / 2.0
            sheight = max(1.0, sy1 - sy0)
            placed = False

            for cluster in reversed(row_clusters):
                cy0, cy1 = cluster["core_y0"], cluster["core_y1"]
                overlap = min(sy1, cy1) - max(sy0, cy0)
                min_h = min(sheight, max(1.0, cy1 - cy0))
                # Pertenece a la misma fila si solapa verticalmente o es sub/superíndice cercano
                if overlap > min_h * 0.35 or (cy0 - 2.5 <= scenter <= cy1 + 2.5):
                    cluster["spans"].append(sp)
                    cluster["x0"] = min(cluster["x0"], sp["bbox"][0])
                    cluster["y0"] = min(cluster["y0"], sy0)
                    cluster["x1"] = max(cluster["x1"], sp["bbox"][2])
                    cluster["y1"] = max(cluster["y1"], sy1)
                    # Actualizar banda central solo con spans de tamaño normal (no paréntesis gigantes)
                    if sheight <= (cy1 - cy0) * 1.45:
                        cluster["core_y0"] = min(cy0, sy0)
                        cluster["core_y1"] = max(cy1, sy1)
                    placed = True
                    break

            if not placed:
                row_clusters.append(
                    {
                        "spans": [sp],
                        "x0": sp["bbox"][0],
                        "y0": sy0,
                        "x1": sp["bbox"][2],
                        "y1": sy1,
                        "core_y0": sy0,
                        "core_y1": sy1,
                    }
                )

        row_clusters.sort(key=lambda c: c["core_y0"])
        rows: list[dict] = []
        for c in row_clusters:
            text = cls._join_row_spans(c["spans"])
            if not text:
                continue
            rows.append(
                {
                    "bbox": pymupdf.Rect(c["x0"], c["y0"], c["x1"], c["y1"]),
                    "core_y0": c["core_y0"],
                    "core_y1": c["core_y1"],
                    "spans": sorted(c["spans"], key=lambda s: s["bbox"][0]),
                    "text": text,
                }
            )
        return rows

    @classmethod
    def _row_style_signature(cls, row: dict) -> tuple[float, str, bool]:
        """Devuelve (tamaño dominante, color hex, es_negrita) de una fila visual."""
        size_sum = 0.0
        total = 0
        bold_w = 0
        color_w: dict[str, int] = {}

        for span in row["spans"]:
            text = span.get("text", "").strip()
            if not text:
                continue
            w = len(text)
            total += w
            size_sum += float(span.get("size", 10.0)) * w
            color = cls._int_color_to_hex(span.get("color", 0))
            color_w[color] = color_w.get(color, 0) + w
            flags = span.get("flags", 0)
            lower_font = span.get("font", "").lower()
            if (flags & 16) or any(
                k in lower_font for k in ("bold", "demi", "heavy", "black", "semi", "cmbx")
            ):
                bold_w += w

        if total == 0:
            return (10.0, "#000000", False)
        return (
            size_sum / total,
            max(color_w, key=color_w.get),
            (bold_w / total) >= 0.75,
        )

    @staticmethod
    def _split_row_by_large_gap(row: dict, gap_threshold: float = 35.0) -> list[dict]:
        """Divide una fila única si contiene fragmentos muy separados (ej. título y nº pág.)."""
        spans = row["spans"]
        if len(spans) <= 1:
            return [row]
        groups: list[list[dict]] = [[spans[0]]]
        for sp in spans[1:]:
            prev_x1 = max(s["bbox"][2] for s in groups[-1])
            if sp["bbox"][0] - prev_x1 > gap_threshold:
                groups.append([sp])
            else:
                groups[-1].append(sp)

        if len(groups) == 1:
            return [row]

        out: list[dict] = []
        for grp in groups:
            text = PDFTranslatorEngine._join_row_spans(grp)
            if not text:
                continue
            x0 = min(s["bbox"][0] for s in grp)
            y0 = min(s["bbox"][1] for s in grp)
            x1 = max(s["bbox"][2] for s in grp)
            y1 = max(s["bbox"][3] for s in grp)
            out.append(
                {
                    "bbox": pymupdf.Rect(x0, y0, x1, y1),
                    "core_y0": y0,
                    "core_y1": y1,
                    "spans": grp,
                    "text": text,
                }
            )
        return out

    @classmethod
    def _split_rows_into_groups(cls, rows: list[dict]) -> list[list[dict]]:
        """Separa una secuencia de filas en párrafos, títulos o entradas de índice."""
        if not rows:
            return []

        # Caso especial: fila única con gran hueco horizontal (encabezado + nº de página)
        if len(rows) == 1:
            pieces = cls._split_row_by_large_gap(rows[0], gap_threshold=35.0)
            return [[p] for p in pieces]

        # Detectar bloque de Tabla de Contenidos (índice con puntos o números de página)
        toc_matches = sum(
            1
            for r in rows
            if TOC_LINE_RE.match(r["text"]) or TOC_SECTION_RE.match(r["text"])
        )
        if toc_matches >= max(2, len(rows) // 2):
            return [[r] for r in rows]

        # Margen izquierdo y derecho típicos del bloque para detectar sangrías de párrafo
        min_x0 = min(r["bbox"].x0 for r in rows)
        max_x1 = max(r["bbox"].x1 for r in rows)
        block_width = max(1.0, max_x1 - min_x0)

        groups: list[list[dict]] = []
        current: list[dict] = []
        prev_sig: tuple[float, str, bool] | None = None
        prev_row: dict | None = None

        for row in rows:
            sig = cls._row_style_signature(row)
            should_split = False

            if current and prev_sig is not None and prev_row is not None:
                prev_size, prev_color, prev_bold = prev_sig
                cur_size, cur_color, cur_bold = sig
                vertical_gap = row["core_y0"] - prev_row["core_y1"]
                ref_size = max(prev_size, cur_size)

                # Cambio de tamaño o color (título vs cuerpo)
                if abs(cur_size - prev_size) >= 1.1 or cur_color != prev_color:
                    should_split = True
                # Transición de encabezado en negrita a cuerpo normal
                elif prev_bold and not cur_bold and len(current) <= 2:
                    should_split = True
                # Salto vertical evidente entre párrafos o bloques
                elif vertical_gap > ref_size * 0.95:
                    should_split = True
                # Nuevo párrafo por sangría de primera línea (típico en LaTeX)
                elif (
                    block_width > 180.0
                    and (row["bbox"].x0 - min_x0) >= 8.0
                    and (prev_row["bbox"].x0 - min_x0) <= 4.0
                    and (max_x1 - prev_row["bbox"].x1) >= 20.0
                ):
                    should_split = True
                # Nuevo ítem numerado o referencia bibliográfica ([Bla93], 1., 2.)
                elif re.match(r"^(?:\[\w+\+?\.?\d*\]|\d+\.\s+)", row["text"]):
                    should_split = True

            if should_split:
                groups.append(current)
                current = [row]
            else:
                current.append(row)

            prev_sig = sig
            prev_row = row

        if current:
            groups.append(current)
        return groups

    @staticmethod
    def _clean_rows_text(rows: list[dict]) -> str:
        """Une el texto de varias filas de un párrafo reconstruyendo palabras con guion."""
        raw_lines = [r["text"].strip() for r in rows if r["text"].strip()]
        if not raw_lines:
            return ""
        merged = raw_lines[0]
        for next_line in raw_lines[1:]:
            if (
                merged.endswith("-")
                and not merged.endswith(" -")
                and next_line
                and next_line[0].islower()
            ):
                merged = merged[:-1] + next_line
            else:
                merged = f"{merged} {next_line}"
        return merged

    # ------------------------------------------------------------------
    # Fusión de bloques solapados (soluciona párrafos LaTeX divididos)
    # ------------------------------------------------------------------

    @staticmethod
    def _crosses_any_frame(
        r1: pymupdf.Rect, r2: pymupdf.Rect, frames: list[pymupdf.Rect]
    ) -> bool:
        """Devuelve True si r1 y r2 están en lados opuestos de algún borde de cuadro."""
        c1 = pymupdf.Point((r1.x0 + r1.x1) / 2.0, (r1.y0 + r1.y1) / 2.0)
        c2 = pymupdf.Point((r2.x0 + r2.x1) / 2.0, (r2.y0 + r2.y1) / 2.0)
        for fr in frames:
            if fr.contains(c1) != fr.contains(c2):
                return True
        return False

    @classmethod
    def _merge_overlapping_span_groups(
        cls,
        groups: list[tuple[pymupdf.Rect, list[dict]]],
        frames: list[pymupdf.Rect],
    ) -> list[tuple[pymupdf.Rect, list[dict]]]:
        """Fusiona bloques de texto cuyas cajas se solapan (paréntesis/math inline en LaTeX)."""
        if len(groups) <= 1:
            return groups

        # Usar Union-Find para agrupar bloques solapados en el mismo párrafo
        n = len(groups)
        parent = list(range(n))

        def find(i: int) -> int:
            while parent[i] != i:
                parent[i] = parent[parent[i]]
                i = parent[i]
            return i

        def union(i: int, j: int) -> None:
            ri, rj = find(i), find(j)
            if ri != rj:
                parent[ri] = rj

        for i in range(n):
            ri = groups[i][0]
            for j in range(i + 1, n):
                rj = groups[j][0]
                if cls._crosses_any_frame(ri, rj, frames):
                    continue
                inter = ri & rj
                if inter.is_empty:
                    continue
                # Fusionar si hay solapamiento real (no simple contacto de borde)
                if inter.width > 1.5 and inter.height > 1.5:
                    union(i, j)

        merged_map: dict[int, list[dict]] = {}
        for idx, (_, spans) in enumerate(groups):
            root = find(idx)
            merged_map.setdefault(root, []).extend(spans)

        merged_result: list[tuple[pymupdf.Rect, list[dict]]] = []
        for spans in merged_map.values():
            x0 = min(s["bbox"][0] for s in spans)
            y0 = min(s["bbox"][1] for s in spans)
            x1 = max(s["bbox"][2] for s in spans)
            y1 = max(s["bbox"][3] for s in spans)
            merged_result.append((pymupdf.Rect(x0, y0, x1, y1), spans))

        merged_result.sort(key=lambda item: (item[0].y0, item[0].x0))
        return merged_result

    # ------------------------------------------------------------------
    # Estilo visual y cajas no solapadas
    # ------------------------------------------------------------------

    @staticmethod
    def _classify_font_family(font_name: str, flags: int) -> str:
        """Asigna la familia CSS más cercana ('serif', 'sans-serif' o 'monospace')."""
        lower = font_name.lower()
        if (flags & 8) or any(h in lower for h in MONO_FONT_HINTS):
            return "monospace"
        if any(h in lower for h in SANS_FONT_HINTS):
            return "sans-serif"
        if (flags & 4) or any(h in lower for h in SERIF_FONT_HINTS):
            return "serif"
        return "sans-serif"

    @staticmethod
    def _int_color_to_hex(color_int: int) -> str:
        """Convierte el entero RGB de PyMuPDF en un color hexadecimal CSS."""
        r = (color_int >> 16) & 0xFF
        g = (color_int >> 8) & 0xFF
        b = color_int & 0xFF
        return f"#{r:02x}{g:02x}{b:02x}"

    @classmethod
    def _detect_style(
        cls,
        rows: list[dict],
        bbox: pymupdf.Rect,
        page_rect: pymupdf.Rect,
        content_left: float,
        in_table_cell: bool = False,
    ) -> dict:
        """Calcula el estilo visual dominante del bloque ponderado por caracteres."""
        family_weights: dict[str, int] = {}
        color_weights: dict[str, int] = {}
        size_weighted_sum = 0.0
        total_weight = 0
        bold_weight = 0
        italic_weight = 0

        for row in rows:
            for span in row["spans"]:
                text = span.get("text", "").strip()
                if not text:
                    continue
                weight = len(text)
                flags = span.get("flags", 0)
                font_name = span.get("font", "")
                lower_font = font_name.lower()

                family = cls._classify_font_family(font_name, flags)
                family_weights[family] = family_weights.get(family, 0) + weight

                color_hex = cls._int_color_to_hex(span.get("color", 0))
                color_weights[color_hex] = color_weights.get(color_hex, 0) + weight

                size_weighted_sum += float(span.get("size", 10.0)) * weight
                total_weight += weight

                if (flags & 16) or any(
                    k in lower_font for k in ("bold", "demi", "heavy", "black", "semi", "cmbx")
                ):
                    bold_weight += weight
                if (flags & 2) or any(
                    k in lower_font for k in ("italic", "oblique", "slant", "cmti")
                ):
                    italic_weight += weight

        if total_weight == 0:
            return {
                "font_family": "sans-serif",
                "font_size": 10.0,
                "color_hex": "#000000",
                "is_bold": False,
                "is_italic": False,
                "text_align": "left",
                "line_height": 1.15,
            }

        dominant_family = max(family_weights, key=family_weights.get)
        dominant_color = max(color_weights, key=color_weights.get)
        dominant_size = max(5.5, min(48.0, size_weighted_sum / total_weight))
        is_bold = (bold_weight / total_weight) >= 0.65
        is_italic = (italic_weight / total_weight) >= 0.65

        text_align = "left"
        if in_table_cell:
            text_align = "center" if len(rows) == 1 else "left"
        else:
            page_center = (page_rect.x0 + page_rect.x1) / 2.0
            if len(rows) >= 2:
                x0s = [r["bbox"].x0 for r in rows]
                centers = [(r["bbox"].x0 + r["bbox"].x1) / 2.0 for r in rows]
                if (max(x0s) - min(x0s)) > 6.0 and (max(centers) - min(centers)) <= 4.5:
                    text_align = "center"
            else:
                block_center = (bbox.x0 + bbox.x1) / 2.0
                if (
                    bbox.width < page_rect.width * 0.68
                    and abs(block_center - page_center) <= 10.0
                    and bbox.x0 > content_left + 35.0
                ):
                    text_align = "center"

        line_height = 1.15
        if len(rows) >= 2:
            ys = [r["core_y0"] for r in rows]
            gaps = [ys[i + 1] - ys[i] for i in range(len(ys) - 1) if ys[i + 1] > ys[i]]
            if gaps:
                avg_gap = sum(gaps) / len(gaps)
                line_height = max(1.02, min(1.42, avg_gap / dominant_size))

        return {
            "font_family": dominant_family,
            "font_size": dominant_size,
            "color_hex": dominant_color,
            "is_bold": is_bold,
            "is_italic": is_italic,
            "text_align": text_align,
            "line_height": line_height,
        }

    @staticmethod
    def _compute_expanded_rect(
        orig_rect: pymupdf.Rect,
        obstacles: list[pymupdf.Rect],
        page_rect: pymupdf.Rect,
        content_right: float,
        line_count: int,
        text_align: str,
        clip_bounds: pymupdf.Rect | None = None,
    ) -> pymupdf.Rect:
        """Expande ligeramente el recuadro en zonas libres sin cruzar bordes ni obstáculos."""
        bounds = clip_bounds if clip_bounds is not None else page_rect

        # Dentro de una celda de tabla, mantener los límites exactos y la línea base vertical
        if clip_bounds is not None and clip_bounds != page_rect:
            top_y = max(clip_bounds.y0 + 1.0, orig_rect.y0 - 0.5)
            inner = pymupdf.Rect(
                clip_bounds.x0 + 1.5,
                top_y,
                clip_bounds.x1 - 1.5,
                clip_bounds.y1 - 1.0,
            )
            if inner.width > 4 and inner.height > 4:
                return inner

        expanded = pymupdf.Rect(orig_rect)
        same_band_right = min(content_right, bounds.x1 - 2.0)
        same_band_left = max(page_rect.x0 + 24.0, bounds.x0 + 2.0)
        below_limit = min(page_rect.y1 - 18.0, bounds.y1 - 1.5)

        for obs in obstacles:
            if obs == orig_rect:
                continue
            vertical_overlap = min(orig_rect.y1, obs.y1) - max(orig_rect.y0, obs.y0)
            if vertical_overlap > 1.5:
                if obs.x0 >= orig_rect.x1 - 1.0:
                    same_band_right = min(same_band_right, obs.x0 - 4.0)
                if obs.x1 <= orig_rect.x0 + 1.0:
                    same_band_left = max(same_band_left, obs.x1 + 4.0)

            horizontal_overlap = min(orig_rect.x1, obs.x1) - max(orig_rect.x0, obs.x0)
            if horizontal_overlap > 1.5 and obs.y0 >= orig_rect.y1 - 1.0:
                below_limit = min(below_limit, obs.y0 - 2.0)

        if text_align == "left" and line_count <= 2 and same_band_right > expanded.x1:
            max_gain = max(orig_rect.width * 0.40, 80.0)
            expanded.x1 = min(same_band_right, orig_rect.x1 + max_gain)
        elif text_align == "center":
            extra = min(
                orig_rect.x0 - same_band_left,
                same_band_right - orig_rect.x1,
                orig_rect.width * 0.20,
            )
            if extra > 0:
                expanded.x0 -= extra
                expanded.x1 += extra

        vertical_pad = min(3.5, max(0.0, below_limit - expanded.y1))
        expanded.y1 += vertical_pad
        expanded.y0 = max(bounds.y0 + 2.0, expanded.y0 - 0.8)

        return expanded & bounds

    @staticmethod
    def _resolve_bbox_overlaps(
        blocks: list[TextBlockInfo], fixed_obstacles: list[pymupdf.Rect]
    ) -> list[TextBlockInfo]:
        """Garantiza geométricamente que ninguna caja traducida solape con otra o con obstáculos."""
        blocks.sort(key=lambda b: (b.expanded_bbox.y0, b.expanded_bbox.x0))

        # 1. Evitar que las cajas expandidas invadan obstáculos fijos (fórmulas, tablas, código)
        for blk in blocks:
            for obs in fixed_obstacles:
                inter = blk.expanded_bbox & obs
                if inter.is_empty or inter.width <= 1.0 or inter.height <= 1.0:
                    continue
                # Si la expansión causó el solapamiento, recortar hacia el lado libre
                if obs.y0 >= blk.orig_bbox.y1 - 1.0:
                    blk.expanded_bbox.y1 = min(blk.expanded_bbox.y1, obs.y0 - 1.5)
                elif obs.y1 <= blk.orig_bbox.y0 + 1.0:
                    blk.expanded_bbox.y0 = max(blk.expanded_bbox.y0, obs.y1 + 1.5)
                elif obs.x0 >= blk.orig_bbox.x1 - 1.0:
                    blk.expanded_bbox.x1 = min(blk.expanded_bbox.x1, obs.x0 - 2.0)
                elif obs.x1 <= blk.orig_bbox.x0 + 1.0:
                    blk.expanded_bbox.x0 = max(blk.expanded_bbox.x0, obs.x1 + 2.0)

        # 2. Garantizar que ningún par de bloques traducidos se superponga entre sí
        for i in range(len(blocks)):
            bi = blocks[i]
            for j in range(i + 1, len(blocks)):
                bj = blocks[j]
                inter = bi.expanded_bbox & bj.expanded_bbox
                if inter.is_empty or inter.width <= 1.0 or inter.height <= 1.0:
                    continue

                # Separar verticalmente si bi está encima de bj
                if bi.orig_bbox.y0 < bj.orig_bbox.y0 - 2.0:
                    mid_y = (bi.orig_bbox.y1 + bj.orig_bbox.y0) / 2.0
                    bi.expanded_bbox.y1 = min(bi.expanded_bbox.y1, max(bi.orig_bbox.y1, mid_y) - 0.5)
                    bj.expanded_bbox.y0 = max(bj.expanded_bbox.y0, bi.expanded_bbox.y1 + 1.0)
                # Separar horizontalmente si están en la misma franja
                elif bi.orig_bbox.x0 < bj.orig_bbox.x0:
                    bi.expanded_bbox.x1 = min(bi.expanded_bbox.x1, bj.orig_bbox.x0 - 2.0)

        return [
            b
            for b in blocks
            if b.expanded_bbox.width >= 4.0 and b.expanded_bbox.height >= 4.0
        ]

    # ------------------------------------------------------------------
    # Extracción principal de bloques traducibles de una página
    # ------------------------------------------------------------------

    @classmethod
    def extract_translatable_blocks(
        cls,
        page: pymupdf.Page,
        skip_code: bool = True,
        skip_math_and_charts: bool = True,
    ) -> list[TextBlockInfo]:
        """Extrae todos los bloques traducibles respetando tablas, marcos, código y fórmulas."""
        page_dict = page.get_text("dict")
        raw_blocks = page_dict.get("blocks", [])
        page_rect = page.rect

        table_bboxes, table_cells, bordered_frames, chart_frames = (
            cls._detect_page_structures(page)
        )
        all_enclosing_frames = bordered_frames + table_bboxes

        # 1. Separar spans según pertenezcan a gráficos, celdas de tabla o cuerpo general
        chart_set = chart_frames if skip_math_and_charts else []
        cell_spans: dict[int, list[dict]] = {}
        body_block_groups: list[tuple[pymupdf.Rect, list[dict]]] = []
        image_obstacles: list[pymupdf.Rect] = []
        fixed_obstacles: list[pymupdf.Rect] = list(chart_set)

        for block in raw_blocks:
            if block.get("type") != 0:
                if "bbox" in block:
                    image_obstacles.append(pymupdf.Rect(block["bbox"]))
                continue

            block_body_spans: list[dict] = []
            for line in block.get("lines", []):
                line_dir = line.get("dir", (1.0, 0.0))
                for span in line.get("spans", []):
                    if not span.get("text", "").strip():
                        continue
                    if not cls._is_horizontal_span(span, line_dir):
                        fixed_obstacles.append(pymupdf.Rect(span["bbox"]))
                        continue

                    srect = pymupdf.Rect(span["bbox"])
                    scenter = pymupdf.Point(
                        (srect.x0 + srect.x1) / 2.0, (srect.y0 + srect.y1) / 2.0
                    )

                    # Ignorar texto dentro de gráficos/diagramas con ejes y leyendas
                    if any(cf.contains(scenter) for cf in chart_set):
                        continue

                    # Asignar a su celda de tabla exacta si está dentro de una tabla
                    assigned_cell: int | None = None
                    for ci, cell_rect in enumerate(table_cells):
                        if cell_rect.contains(scenter):
                            assigned_cell = ci
                            break

                    if assigned_cell is not None:
                        cell_spans.setdefault(assigned_cell, []).append(span)
                    else:
                        block_body_spans.append(span)

            if block_body_spans:
                x0 = min(s["bbox"][0] for s in block_body_spans)
                y0 = min(s["bbox"][1] for s in block_body_spans)
                x1 = max(s["bbox"][2] for s in block_body_spans)
                y1 = max(s["bbox"][3] for s in block_body_spans)
                body_block_groups.append((pymupdf.Rect(x0, y0, x1, y1), block_body_spans))

        # 2. Detectar marcos con borde que contienen listados de código (ej. Listing 1..6)
        code_frames: list[pymupdf.Rect] = []
        if skip_code:
            for fr in bordered_frames:
                if fr in chart_set:
                    continue
                frame_spans = [
                    sp
                    for _, spans in body_block_groups
                    for sp in spans
                    if fr.contains(
                        pymupdf.Point(
                            (sp["bbox"][0] + sp["bbox"][2]) / 2.0,
                            (sp["bbox"][1] + sp["bbox"][3]) / 2.0,
                        )
                    )
                ]
                if not frame_spans:
                    continue
                frame_rows = cls._build_visual_rows(frame_spans)
                if cls._is_code_rows(frame_rows):
                    code_frames.append(fr)
                    fixed_obstacles.append(fr)

        # Filtrar spans pertenecientes a marcos de código (y números de línea junto al borde izquierdo)
        filtered_body_groups: list[tuple[pymupdf.Rect, list[dict]]] = []
        for brect, spans in body_block_groups:
            kept: list[dict] = []
            for sp in spans:
                srect = pymupdf.Rect(sp["bbox"])
                scenter = pymupdf.Point(
                    (srect.x0 + srect.x1) / 2.0, (srect.y0 + srect.y1) / 2.0
                )
                in_code_frame = any(cf.contains(scenter) for cf in code_frames)
                # Números de línea pegados al borde izquierdo del marco de código
                is_line_num = False
                if not in_code_frame and sp["text"].strip().isdigit():
                    for cf in code_frames:
                        if (
                            cf.y0 - 4 <= scenter.y <= cf.y1 + 4
                            and cf.x0 - 30 <= scenter.x <= cf.x0 + 4
                        ):
                            is_line_num = True
                            break
                if not in_code_frame and not is_line_num:
                    kept.append(sp)
            if kept:
                x0 = min(s["bbox"][0] for s in kept)
                y0 = min(s["bbox"][1] for s in kept)
                x1 = max(s["bbox"][2] for s in kept)
                y1 = max(s["bbox"][3] for s in kept)
                filtered_body_groups.append((pymupdf.Rect(x0, y0, x1, y1), kept))

        # 3. Fusionar bloques solapados (resuelve párrafos LaTeX rotos por paréntesis/math)
        merged_body_groups = cls._merge_overlapping_span_groups(
            filtered_body_groups, all_enclosing_frames
        )

        # 4. Dividir cada grupo en sub-bloques homogéneos (títulos, párrafos, líneas de índice)
        candidate_units: list[tuple[list[dict], pymupdf.Rect | None, bool]] = []
        for _, spans in merged_body_groups:
            rows = cls._build_visual_rows(spans)
            for row_group in cls._split_rows_into_groups(rows):
                # Determinar si el bloque vive dentro de un marco con borde para no salirse
                grp_rect = pymupdf.Rect(
                    min(r["bbox"].x0 for r in row_group),
                    min(r["bbox"].y0 for r in row_group),
                    max(r["bbox"].x1 for r in row_group),
                    max(r["bbox"].y1 for r in row_group),
                )
                gcenter = pymupdf.Point(
                    (grp_rect.x0 + grp_rect.x1) / 2.0,
                    (grp_rect.y0 + grp_rect.y1) / 2.0,
                )
                enclosing = [fr for fr in bordered_frames if fr.contains(gcenter)]
                clip_rect = (
                    min(enclosing, key=lambda r: r.get_area()) if enclosing else None
                )
                candidate_units.append((row_group, clip_rect, False))

        # Añadir cada celda de tabla como unidad independiente estrictamente acotada
        for ci, spans in cell_spans.items():
            rows = cls._build_visual_rows(spans)
            if rows:
                candidate_units.append((rows, table_cells[ci], True))

        # Calcular márgenes globales y obstáculos de la página
        all_unit_rects = [
            pymupdf.Rect(
                min(r["bbox"].x0 for r in rows),
                min(r["bbox"].y0 for r in rows),
                max(r["bbox"].x1 for r in rows),
                max(r["bbox"].y1 for r in rows),
            )
            for rows, _, _ in candidate_units
        ]
        all_obstacles = all_unit_rects + image_obstacles + table_bboxes + code_frames
        content_right = max(
            (r.x1 for r in all_obstacles if r.x1 <= page_rect.x1 - 10.0),
            default=page_rect.x1 - 36.0,
        )
        content_left = min(
            (r.x0 for r in all_obstacles if r.x0 >= page_rect.x0 + 10.0),
            default=page_rect.x0 + 36.0,
        )

        # 5. Filtrar y construir los TextBlockInfo finales
        extracted: list[TextBlockInfo] = []
        for rows, clip_rect, in_table_cell in candidate_units:
            orig_bbox = pymupdf.Rect(
                min(r["bbox"].x0 for r in rows),
                min(r["bbox"].y0 for r in rows),
                max(r["bbox"].x1 for r in rows),
                max(r["bbox"].y1 for r in rows),
            )

            if skip_code and not in_table_cell and cls._is_code_rows(rows):
                fixed_obstacles.append(orig_bbox)
                continue

            if skip_math_and_charts and cls._is_math_block(rows):
                fixed_obstacles.append(orig_bbox)
                continue

            text = cls._clean_rows_text(rows)
            preserve_suffix = ""
            redact_rects = [r["bbox"] for r in rows]

            # Caso especial: línea de índice con puntos y número de página al final
            if len(rows) == 1 and not in_table_cell:
                toc_m = TOC_LINE_RE.match(text)
                if toc_m:
                    title_part = toc_m.group("title").strip()
                    page_part = toc_m.group("page").strip()
                    if cls._is_translatable_text(title_part):
                        text = title_part
                        preserve_suffix = f" ... {page_part}"

            if not cls._is_translatable_text(text, in_table_cell=in_table_cell):
                fixed_obstacles.append(orig_bbox)
                continue

            style = cls._detect_style(
                rows,
                orig_bbox,
                page_rect,
                content_left,
                in_table_cell=in_table_cell,
            )
            expanded_bbox = cls._compute_expanded_rect(
                orig_rect=orig_bbox,
                obstacles=all_obstacles,
                page_rect=page_rect,
                content_right=content_right,
                line_count=len(rows),
                text_align=style["text_align"],
                clip_bounds=clip_rect,
            )

            extracted.append(
                TextBlockInfo(
                    orig_bbox=orig_bbox,
                    redact_rects=redact_rects,
                    expanded_bbox=expanded_bbox,
                    text=text,
                    font_family=style["font_family"],
                    font_size=style["font_size"],
                    color_hex=style["color_hex"],
                    is_bold=style["is_bold"],
                    is_italic=style["is_italic"],
                    text_align=style["text_align"],
                    line_height=style["line_height"],
                    clip_bounds=clip_rect,
                    preserve_suffix=preserve_suffix,
                )
            )

        # 6. Garantizar cero superposiciones entre bloques y obstáculos fijos
        return cls._resolve_bbox_overlaps(extracted, fixed_obstacles + image_obstacles)

    @classmethod
    def translate_page(
        cls,
        page: pymupdf.Page,
        translator: FreeTranslator,
        skip_code: bool = True,
        skip_math_and_charts: bool = True,
    ) -> int:
        """Traduce una página completa in situ conservando imágenes, fondos, tablas y fórmulas.

        Devuelve la cantidad de bloques de texto traducidos en la página.
        """
        blocks = cls.extract_translatable_blocks(
            page,
            skip_code=skip_code,
            skip_math_and_charts=skip_math_and_charts,
        )
        if not blocks:
            return 0

        translated_texts = translator.translate_batch([b.text for b in blocks])

        # 1. Marcar únicamente los bloques traducidos con redacción transparente (fill=False)
        for block in blocks:
            for rect in block.redact_rects:
                page.add_redact_annot(rect, fill=False)

        # Aplicar redacciones sin tocar imágenes ni gráficos/bordes vectoriales
        page.apply_redactions(
            images=pymupdf.PDF_REDACT_IMAGE_NONE,
            graphics=pymupdf.PDF_REDACT_LINE_ART_NONE,
        )

        # 2. Insertar el texto traducido con autoajuste automático dentro de cada recuadro
        for block, translated in zip(blocks, translated_texts):
            final_text = f"{translated}{block.preserve_suffix}"
            escaped_text = html.escape(final_text)
            font_weight = "bold" if block.is_bold else "normal"
            font_style = "italic" if block.is_italic else "normal"
            css = (
                "* {"
                f" font-family: {block.font_family};"
                f" font-size: {block.font_size:.2f}pt;"
                f" color: {block.color_hex};"
                f" font-weight: {font_weight};"
                f" font-style: {font_style};"
                f" text-align: {block.text_align};"
                f" line-height: {block.line_height:.2f};"
                " margin: 0; padding: 0;"
                " }"
            )
            page.insert_htmlbox(
                block.expanded_bbox,
                escaped_text,
                css=css,
                scale_low=0,
            )

        return len(blocks)

    @classmethod
    def save_bilingual_pdf(
        cls,
        source_doc: pymupdf.Document,
        translated_doc: pymupdf.Document,
        start_idx: int,
        page_count: int,
        bilingual_path: str,
    ) -> None:
        """Crea un PDF bilingüe alternando cada página en inglés con su traducción."""
        bilingual_doc = pymupdf.open()
        try:
            for offset in range(page_count):
                src_page_num = start_idx + offset
                bilingual_doc.insert_pdf(
                    source_doc, from_page=src_page_num, to_page=src_page_num
                )
                bilingual_doc.insert_pdf(
                    translated_doc, from_page=offset, to_page=offset
                )
            bilingual_doc.save(bilingual_path, garbage=3, deflate=True)
        finally:
            bilingual_doc.close()

    @classmethod
    def translate_pdf(
        cls,
        input_path: str,
        output_es_path: str,
        start_page: int,
        end_page: int,
        source_lang: str,
        target_lang: str,
        skip_code: bool,
        bilingual_path: str | None,
        cancel_event: threading.Event,
        skip_math_and_charts: bool = True,
        progress_callback: Callable[[int, int, float], None] | None = None,
        log_callback: Callable[[str], None] | None = None,
    ) -> dict:
        """Traduce el rango de páginas indicado de un PDF y guarda los archivos resultantes.

        Devuelve un diccionario con el estado final (completado o cancelado),
        páginas traducidas y rutas generadas.
        """
        src_doc = pymupdf.open(input_path)
        es_doc = pymupdf.open()
        start_idx = start_page - 1
        end_idx = end_page - 1
        total_pages = end_idx - start_idx + 1
        translated_pages = 0
        started_at = time.monotonic()

        translator = FreeTranslator(
            source_lang=source_lang,
            target_lang=target_lang,
            cancel_event=cancel_event,
        )

        try:
            es_doc.insert_pdf(src_doc, from_page=start_idx, to_page=end_idx)
            if log_callback:
                log_callback(
                    f"Documento abierto: {total_pages} página(s) a traducir "
                    f"(de la {start_page} a la {end_page})."
                )

            cancelled = False
            for offset in range(total_pages):
                if cancel_event.is_set():
                    cancelled = True
                    break

                page_num_display = start_page + offset
                try:
                    blocks_count = cls.translate_page(
                        es_doc[offset],
                        translator=translator,
                        skip_code=skip_code,
                        skip_math_and_charts=skip_math_and_charts,
                    )
                    translated_pages += 1
                    if log_callback:
                        log_callback(
                            f"Página {page_num_display}/{end_page}: "
                            f"{blocks_count} bloque(s) traducido(s)."
                        )
                except TranslationCancelled:
                    cancelled = True
                    break
                except Exception as exc:
                    if log_callback:
                        log_callback(
                            f"Aviso en página {page_num_display}: {exc} "
                            "(se mantiene el contenido original de esta página)."
                        )
                    translated_pages += 1

                if progress_callback:
                    elapsed = time.monotonic() - started_at
                    progress_callback(translated_pages, total_pages, elapsed)

            if cancelled:
                return {
                    "status": "cancelled",
                    "translated_pages": translated_pages,
                    "total_pages": total_pages,
                    "es_doc": es_doc,
                    "src_doc": src_doc,
                    "start_idx": start_idx,
                    "output_es_path": output_es_path,
                    "bilingual_path": bilingual_path,
                }

            if log_callback:
                log_callback("Optimizando fuentes y guardando PDF en español...")
            try:
                es_doc.subset_fonts()
            except Exception:
                pass
            es_doc.save(output_es_path, garbage=3, deflate=True)

            if bilingual_path:
                if log_callback:
                    log_callback("Generando PDF bilingüe con páginas alternadas...")
                cls.save_bilingual_pdf(
                    source_doc=src_doc,
                    translated_doc=es_doc,
                    start_idx=start_idx,
                    page_count=total_pages,
                    bilingual_path=bilingual_path,
                )

            src_doc.close()
            es_doc.close()
            return {
                "status": "completed",
                "translated_pages": translated_pages,
                "total_pages": total_pages,
                "output_es_path": output_es_path,
                "bilingual_path": bilingual_path,
            }
        except Exception:
            src_doc.close()
            es_doc.close()
            raise


class PDFTranslatorApp:
    """Interfaz gráfica Tkinter para traducir PDFs y crear versiones bilingües."""

    def __init__(self, root: tk.Tk) -> None:
        """Construye la ventana principal, variables de estado y controles de la GUI."""
        self.root = root
        self.root.title("Traductor de PDFs Inglés → Español (con formato)")
        self.root.minsize(720, 590)

        self.ui_queue: queue.Queue = queue.Queue()
        self.cancel_event = threading.Event()
        self.worker_thread: threading.Thread | None = None
        self.total_doc_pages = 0

        self.input_pdf = tk.StringVar()
        self.output_es_pdf = tk.StringVar()
        self.generate_bilingual = tk.BooleanVar(value=True)
        self.output_bilingual_pdf = tk.StringVar()
        self.source_lang_label = tk.StringVar(value="Inglés (en)")
        self.target_lang_label = tk.StringVar(value="Español (es)")
        self.start_page_var = tk.IntVar(value=1)
        self.end_page_var = tk.IntVar(value=1)
        self.skip_code_var = tk.BooleanVar(value=True)
        self.skip_math_var = tk.BooleanVar(value=True)
        self.doc_info_var = tk.StringVar(value="Ningún archivo seleccionado.")
        self.status_var = tk.StringVar(value="Listo para traducir.")

        self._build_ui()
        self.root.protocol("WM_DELETE_WINDOW", self._on_close)
        self._poll_queue()

    def _build_ui(self) -> None:
        """Crea y organiza todos los widgets de la interfaz gráfica."""
        main_frame = ttk.Frame(self.root, padding=12)
        main_frame.pack(fill=tk.BOTH, expand=True)
        main_frame.columnconfigure(0, weight=1)
        main_frame.rowconfigure(4, weight=1)

        # --- Sección 1: Archivo de entrada ---
        input_group = ttk.LabelFrame(
            main_frame, text="1. Archivo PDF original (en inglés)", padding=10
        )
        input_group.grid(row=0, column=0, sticky="ew", pady=(0, 8))
        input_group.columnconfigure(1, weight=1)

        ttk.Label(input_group, text="PDF de entrada:").grid(
            row=0, column=0, sticky="w", padx=(0, 8)
        )
        ttk.Entry(input_group, textvariable=self.input_pdf).grid(
            row=0, column=1, sticky="ew", padx=(0, 8)
        )
        self.btn_browse_in = ttk.Button(
            input_group, text="Examinar...", command=self.browse_input_pdf
        )
        self.btn_browse_in.grid(row=0, column=2)

        ttk.Label(
            input_group, textvariable=self.doc_info_var, foreground="#444444"
        ).grid(row=1, column=1, columnspan=2, sticky="w", pady=(4, 0))

        # --- Sección 2: Archivos de salida ---
        output_group = ttk.LabelFrame(
            main_frame, text="2. Archivos de salida", padding=10
        )
        output_group.grid(row=1, column=0, sticky="ew", pady=(0, 8))
        output_group.columnconfigure(1, weight=1)

        ttk.Label(output_group, text="PDF en español:").grid(
            row=0, column=0, sticky="w", padx=(0, 8), pady=(0, 6)
        )
        ttk.Entry(output_group, textvariable=self.output_es_pdf).grid(
            row=0, column=1, sticky="ew", padx=(0, 8), pady=(0, 6)
        )
        self.btn_browse_es = ttk.Button(
            output_group,
            text="Guardar como...",
            command=lambda: self.browse_save_pdf(self.output_es_pdf),
        )
        self.btn_browse_es.grid(row=0, column=2, pady=(0, 6))

        self.chk_bilingual = ttk.Checkbutton(
            output_group,
            text="Generar también PDF bilingüe (páginas alternadas inglés / español)",
            variable=self.generate_bilingual,
            command=self._toggle_bilingual_fields,
        )
        self.chk_bilingual.grid(
            row=1, column=0, columnspan=3, sticky="w", pady=(2, 6)
        )

        ttk.Label(output_group, text="PDF bilingüe:").grid(
            row=2, column=0, sticky="w", padx=(0, 8)
        )
        self.entry_bilingual = ttk.Entry(
            output_group, textvariable=self.output_bilingual_pdf
        )
        self.entry_bilingual.grid(row=2, column=1, sticky="ew", padx=(0, 8))
        self.btn_browse_bilingual = ttk.Button(
            output_group,
            text="Guardar como...",
            command=lambda: self.browse_save_pdf(self.output_bilingual_pdf),
        )
        self.btn_browse_bilingual.grid(row=2, column=2)

        # --- Sección 3: Opciones de traducción ---
        options_group = ttk.LabelFrame(
            main_frame, text="3. Opciones de traducción", padding=10
        )
        options_group.grid(row=2, column=0, sticky="ew", pady=(0, 8))

        lang_row = ttk.Frame(options_group)
        lang_row.pack(fill=tk.X, pady=(0, 6))

        ttk.Label(lang_row, text="Idioma origen:").pack(side=tk.LEFT, padx=(0, 6))
        self.combo_src = ttk.Combobox(
            lang_row,
            textvariable=self.source_lang_label,
            values=list(LANGUAGES.keys()),
            state="readonly",
            width=16,
        )
        self.combo_src.pack(side=tk.LEFT, padx=(0, 16))

        ttk.Label(lang_row, text="Idioma destino:").pack(side=tk.LEFT, padx=(0, 6))
        self.combo_dst = ttk.Combobox(
            lang_row,
            textvariable=self.target_lang_label,
            values=list(LANGUAGES.keys()),
            state="readonly",
            width=16,
        )
        self.combo_dst.pack(side=tk.LEFT, padx=(0, 20))

        ttk.Label(lang_row, text="Páginas:").pack(side=tk.LEFT, padx=(0, 6))
        self.spin_start = ttk.Spinbox(
            lang_row, from_=1, to=99999, textvariable=self.start_page_var, width=6
        )
        self.spin_start.pack(side=tk.LEFT)
        ttk.Label(lang_row, text="a").pack(side=tk.LEFT, padx=6)
        self.spin_end = ttk.Spinbox(
            lang_row, from_=1, to=99999, textvariable=self.end_page_var, width=6
        )
        self.spin_end.pack(side=tk.LEFT)

        self.chk_skip_code = ttk.Checkbutton(
            options_group,
            text="Conservar bloques y recuadros de código sin traducir",
            variable=self.skip_code_var,
        )
        self.chk_skip_code.pack(anchor="w")

        self.chk_skip_math = ttk.Checkbutton(
            options_group,
            text="Conservar fórmulas matemáticas, gráficos y celdas numéricas intactos",
            variable=self.skip_math_var,
        )
        self.chk_skip_math.pack(anchor="w", pady=(2, 0))

        # --- Sección 4: Controles y barra de progreso ---
        action_frame = ttk.Frame(main_frame)
        action_frame.grid(row=3, column=0, sticky="ew", pady=(0, 8))
        action_frame.columnconfigure(0, weight=1)

        btn_bar = ttk.Frame(action_frame)
        btn_bar.grid(row=0, column=0, sticky="ew", pady=(0, 6))

        self.btn_translate = ttk.Button(
            btn_bar, text="Traducir PDF", command=self.start_translation
        )
        self.btn_translate.pack(side=tk.LEFT, padx=(0, 8))

        self.btn_cancel = ttk.Button(
            btn_bar, text="Cancelar", command=self.cancel_translation, state=tk.DISABLED
        )
        self.btn_cancel.pack(side=tk.LEFT, padx=(0, 8))

        self.btn_open_folder = ttk.Button(
            btn_bar, text="Abrir carpeta de salida", command=self.open_output_folder
        )
        self.btn_open_folder.pack(side=tk.RIGHT)

        self.progress = ttk.Progressbar(
            action_frame, orient=tk.HORIZONTAL, mode="determinate", maximum=100
        )
        self.progress.grid(row=1, column=0, sticky="ew")

        ttk.Label(action_frame, textvariable=self.status_var).grid(
            row=2, column=0, sticky="w", pady=(4, 0)
        )

        # --- Sección 5: Registro de actividad ---
        log_group = ttk.LabelFrame(main_frame, text="Registro de actividad", padding=8)
        log_group.grid(row=4, column=0, sticky="nsew")
        log_group.columnconfigure(0, weight=1)
        log_group.rowconfigure(0, weight=1)

        self.log_box = ScrolledText(log_group, height=10, state=tk.DISABLED, wrap=tk.WORD)
        self.log_box.grid(row=0, column=0, sticky="nsew")

    def _toggle_bilingual_fields(self) -> None:
        """Habilita o deshabilita la ruta del PDF bilingüe según el checkbox."""
        state = tk.NORMAL if self.generate_bilingual.get() else tk.DISABLED
        self.entry_bilingual.configure(state=state)
        self.btn_browse_bilingual.configure(state=state)

    def _set_controls_running(self, running: bool) -> None:
        """Bloquea los controles de configuración mientras la traducción está activa."""
        cfg_state = tk.DISABLED if running else tk.NORMAL
        self.btn_browse_in.configure(state=cfg_state)
        self.btn_browse_es.configure(state=cfg_state)
        self.chk_bilingual.configure(state=cfg_state)
        self.chk_skip_code.configure(state=cfg_state)
        self.chk_skip_math.configure(state=cfg_state)
        self.spin_start.configure(state=cfg_state)
        self.spin_end.configure(state=cfg_state)
        self.combo_src.configure(state=tk.DISABLED if running else "readonly")
        self.combo_dst.configure(state=tk.DISABLED if running else "readonly")
        self.btn_translate.configure(state=cfg_state)
        self.btn_cancel.configure(state=tk.NORMAL if running else tk.DISABLED)
        if running:
            self.entry_bilingual.configure(state=tk.DISABLED)
            self.btn_browse_bilingual.configure(state=tk.DISABLED)
        else:
            self._toggle_bilingual_fields()

    def _append_log(self, message: str) -> None:
        """Añade una línea con hora actual al cuadro de registro de actividad."""
        timestamp = time.strftime("%H:%M:%S")
        self.log_box.configure(state=tk.NORMAL)
        self.log_box.insert(tk.END, f"[{timestamp}] {message}\n")
        self.log_box.see(tk.END)
        self.log_box.configure(state=tk.DISABLED)

    def browse_input_pdf(self) -> None:
        """Permite elegir el PDF de entrada y autocompleta rutas y número de páginas."""
        filename = filedialog.askopenfilename(
            title="Seleccionar PDF en inglés",
            filetypes=[("Archivos PDF", "*.pdf")],
        )
        if not filename:
            return

        try:
            with pymupdf.open(filename) as doc:
                page_count = len(doc)
        except Exception as exc:
            messagebox.showerror("Error al abrir PDF", f"No se pudo leer el PDF:\n{exc}")
            return

        if page_count == 0:
            messagebox.showerror("PDF vacío", "El archivo PDF seleccionado no tiene páginas.")
            return

        self.input_pdf.set(filename)
        self.total_doc_pages = page_count
        self.doc_info_var.set(f"{page_count} página(s) detectada(s).")
        self.start_page_var.set(1)
        self.end_page_var.set(page_count)
        self.spin_start.configure(from_=1, to=page_count)
        self.spin_end.configure(from_=1, to=page_count)

        src_path = Path(filename)
        self.output_es_pdf.set(str(src_path.with_name(f"{src_path.stem}_es.pdf")))
        self.output_bilingual_pdf.set(
            str(src_path.with_name(f"{src_path.stem}_bilingue.pdf"))
        )
        self._append_log(f"Archivo seleccionado: {src_path.name} ({page_count} páginas).")

    def browse_save_pdf(self, target_var: tk.StringVar) -> None:
        """Abre un diálogo para escoger la ruta de guardado de un PDF de salida."""
        initial_dir = os.path.dirname(target_var.get()) or os.path.dirname(
            self.input_pdf.get()
        )
        filename = filedialog.asksaveasfilename(
            title="Guardar archivo PDF",
            initialdir=initial_dir or None,
            defaultextension=".pdf",
            filetypes=[("Archivos PDF", "*.pdf")],
        )
        if filename:
            target_var.set(filename)

    def open_output_folder(self) -> None:
        """Abre en el explorador del sistema la carpeta del archivo de salida."""
        target = self.output_es_pdf.get().strip() or self.input_pdf.get().strip()
        folder = os.path.dirname(target) if target else os.getcwd()
        if not os.path.isdir(folder):
            messagebox.showwarning(
                "Carpeta no encontrada", "Aún no existe la carpeta de salida."
            )
            return
        if sys.platform == "win32":
            os.startfile(folder)
        elif sys.platform == "darwin":
            subprocess.Popen(["open", folder])
        else:
            subprocess.Popen(["xdg-open", folder])

    def start_translation(self) -> None:
        """Valida los campos del formulario y lanza la traducción en un hilo secundario."""
        in_path = self.input_pdf.get().strip()
        out_es = self.output_es_pdf.get().strip()
        out_bi = (
            self.output_bilingual_pdf.get().strip()
            if self.generate_bilingual.get()
            else None
        )

        if not in_path or not os.path.isfile(in_path):
            messagebox.showerror("Error", "Selecciona un archivo PDF válido de entrada.")
            return
        if not out_es:
            messagebox.showerror("Error", "Indica una ruta para el PDF en español.")
            return
        if os.path.abspath(in_path) == os.path.abspath(out_es):
            messagebox.showerror(
                "Error", "El archivo de salida no puede sobrescribir al original."
            )
            return
        if out_bi and os.path.abspath(out_bi) in (
            os.path.abspath(in_path),
            os.path.abspath(out_es),
        ):
            messagebox.showerror(
                "Error",
                "La ruta del PDF bilingüe debe ser distinta del original y del español.",
            )
            return

        try:
            start_page = int(self.start_page_var.get())
            end_page = int(self.end_page_var.get())
        except (ValueError, tk.TclError):
            messagebox.showerror("Error", "El rango de páginas debe contener números válidos.")
            return

        if self.total_doc_pages <= 0:
            with pymupdf.open(in_path) as doc:
                self.total_doc_pages = len(doc)

        if start_page < 1 or end_page > self.total_doc_pages or start_page > end_page:
            messagebox.showerror(
                "Rango inválido",
                f"El rango de páginas debe estar entre 1 y {self.total_doc_pages}.",
            )
            return

        src_lang = LANGUAGES[self.source_lang_label.get()]
        dst_lang = LANGUAGES[self.target_lang_label.get()]
        if src_lang == dst_lang:
            messagebox.showerror(
                "Idiomas iguales", "El idioma de origen y destino deben ser distintos."
            )
            return

        self.cancel_event.clear()
        self.progress["value"] = 0
        self.status_var.set("Iniciando traducción...")
        self._set_controls_running(True)
        self._append_log(
            f"Iniciando traducción ({src_lang} → {dst_lang}), páginas {start_page}-{end_page}..."
        )

        self.worker_thread = threading.Thread(
            target=self._translation_worker,
            args=(
                in_path,
                out_es,
                start_page,
                end_page,
                src_lang,
                dst_lang,
                self.skip_code_var.get(),
                self.skip_math_var.get(),
                out_bi,
            ),
            daemon=True,
        )
        self.worker_thread.start()

    def _translation_worker(
        self,
        in_path: str,
        out_es: str,
        start_page: int,
        end_page: int,
        src_lang: str,
        dst_lang: str,
        skip_code: bool,
        skip_math: bool,
        out_bi: str | None,
    ) -> None:
        """Ejecuta el motor de traducción en segundo plano enviando eventos a la GUI."""
        try:
            result = PDFTranslatorEngine.translate_pdf(
                input_path=in_path,
                output_es_path=out_es,
                start_page=start_page,
                end_page=end_page,
                source_lang=src_lang,
                target_lang=dst_lang,
                skip_code=skip_code,
                skip_math_and_charts=skip_math,
                bilingual_path=out_bi,
                cancel_event=self.cancel_event,
                progress_callback=lambda done, total, elapsed: self.ui_queue.put(
                    ("progress", done, total, elapsed)
                ),
                log_callback=lambda msg: self.ui_queue.put(("log", msg)),
            )
            self.ui_queue.put(("done", result))
        except Exception as exc:
            self.ui_queue.put(("error", str(exc)))

    def cancel_translation(self) -> None:
        """Señaliza la cancelación del proceso de traducción en curso."""
        if self.worker_thread and self.worker_thread.is_alive():
            self.cancel_event.set()
            self.btn_cancel.configure(state=tk.DISABLED)
            self.status_var.set("Cancelando traducción...")
            self._append_log("Cancelación solicitada por el usuario...")

    def _format_eta(self, seconds: float) -> str:
        """Formatea una duración en segundos como texto legible (ej. '3 min 12 s')."""
        secs = max(0, int(round(seconds)))
        mins, rem = divmod(secs, 60)
        hours, mins = divmod(mins, 60)
        if hours > 0:
            return f"{hours} h {mins} min"
        if mins > 0:
            return f"{mins} min {rem} s"
        return f"{rem} s"

    def _handle_cancelled_result(self, result: dict) -> None:
        """Gestiona una traducción cancelada ofreciendo guardar el progreso parcial."""
        es_doc: pymupdf.Document = result["es_doc"]
        src_doc: pymupdf.Document = result["src_doc"]
        done = result["translated_pages"]
        total = result["total_pages"]

        try:
            if done > 0 and messagebox.askyesno(
                "Traducción cancelada",
                f"Se tradujeron {done} de {total} páginas antes de cancelar.\n\n"
                "¿Quieres guardar las páginas ya traducidas?",
            ):
                if done < len(es_doc):
                    es_doc.delete_pages(from_page=done, to_page=len(es_doc) - 1)
                try:
                    es_doc.subset_fonts()
                except Exception:
                    pass
                es_doc.save(result["output_es_path"], garbage=3, deflate=True)
                self._append_log(
                    f"Progreso parcial guardado ({done} páginas) en: {result['output_es_path']}"
                )
                if result["bilingual_path"]:
                    PDFTranslatorEngine.save_bilingual_pdf(
                        source_doc=src_doc,
                        translated_doc=es_doc,
                        start_idx=result["start_idx"],
                        page_count=done,
                        bilingual_path=result["bilingual_path"],
                    )
                    self._append_log(
                        f"PDF bilingüe parcial guardado en: {result['bilingual_path']}"
                    )
                self.status_var.set(f"Cancelado. Se guardaron {done} páginas traducidas.")
            else:
                self.status_var.set("Traducción cancelada.")
                self._append_log("Traducción cancelada sin guardar archivos.")
        finally:
            src_doc.close()
            es_doc.close()

    def _poll_queue(self) -> None:
        """Procesa mensajes del hilo de traducción para actualizar la interfaz de forma segura."""
        try:
            while True:
                event = self.ui_queue.get_nowait()
                kind = event[0]

                if kind == "log":
                    self._append_log(event[1])

                elif kind == "progress":
                    _, done, total, elapsed = event
                    pct = (done / total) * 100.0 if total else 0.0
                    self.progress["value"] = pct
                    avg_per_page = elapsed / done if done else 0.0
                    eta_str = self._format_eta(avg_per_page * (total - done))
                    self.status_var.set(
                        f"Página {done} de {total} ({pct:.1f}%) · Restante aprox.: {eta_str}"
                    )

                elif kind == "done":
                    result = event[1]
                    self._set_controls_running(False)
                    if result["status"] == "cancelled":
                        self._handle_cancelled_result(result)
                    else:
                        self.progress["value"] = 100
                        self.status_var.set("¡Traducción completada con éxito!")
                        msg_lines = [
                            f"PDF traducido guardado en:\n{result['output_es_path']}"
                        ]
                        if result["bilingual_path"]:
                            msg_lines.append(
                                f"\nPDF bilingüe guardado en:\n{result['bilingual_path']}"
                            )
                        self._append_log("Proceso finalizado con éxito.")
                        messagebox.showinfo("Traducción completada", "\n".join(msg_lines))

                elif kind == "error":
                    self._set_controls_running(False)
                    self.status_var.set("Ocurrió un error durante la traducción.")
                    self._append_log(f"ERROR: {event[1]}")
                    messagebox.showerror("Error", f"Ocurrió un error:\n{event[1]}")
        except queue.Empty:
            pass
        finally:
            self.root.after(100, self._poll_queue)

    def _on_close(self) -> None:
        """Pide confirmación antes de cerrar la ventana si hay una traducción activa."""
        if self.worker_thread and self.worker_thread.is_alive():
            if not messagebox.askyesno(
                "Traducción en curso",
                "Hay una traducción en marcha. ¿Seguro que quieres cerrar el programa?",
            ):
                return
            self.cancel_event.set()
        self.root.destroy()


if __name__ == "__main__":
    root = tk.Tk()
    app = PDFTranslatorApp(root)
    root.mainloop()
