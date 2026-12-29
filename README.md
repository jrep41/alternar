# PDF español a inglés

Aplicación de escritorio sencilla para combinar dos archivos PDF —uno en inglés y otro en español— alternando sus páginas. El resultado queda en este orden: página 1 en inglés, página 1 en español, página 2 en inglés, página 2 en español, y así sucesivamente.

## Requisitos

- Python 3
- Tkinter, incluido habitualmente con Python (en algunas distribuciones de Linux se instala por separado)
- PyPDF2

Instala la dependencia con:

```bash
python -m pip install PyPDF2
```

## Uso

Ejecuta la aplicación desde la carpeta del proyecto:

```bash
python pypdf2_i_e.py
```

En la ventana:

1. Selecciona el PDF en inglés con **Examinar**.
2. Selecciona el PDF en español.
3. Elige el nombre y la ubicación del archivo de salida, o conserva `libro_combinado.pdf`.
4. Pulsa **Combinar PDFs**.

El archivo resultante se guardará en la ubicación elegida. La aplicación combina páginas hasta llegar al final del PDF más corto; si los documentos tienen distinta cantidad de páginas, las páginas sobrantes del más largo no se incluyen.

## Archivos

- `pypdf2_i_e.py`: código de la interfaz y la lógica para alternar las páginas.
- Los archivos PDF presentes en el repositorio son documentos de entrada de ejemplo; la aplicación también permite seleccionar otros archivos desde tu equipo.

## Notas

- Los PDF deben poder abrirse y leerse con PyPDF2.
- El programa crea un PDF nuevo; no modifica los archivos originales.
- Asegúrate de tener derecho a usar y combinar los documentos que selecciones.
