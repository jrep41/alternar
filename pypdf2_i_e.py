from PyPDF2 import PdfReader, PdfWriter
import tkinter as tk
from tkinter import filedialog, messagebox


class PDFMergerApp:
    def __init__(self, root):
        """Inicializa la ventana principal y construye la interfaz gráfica."""
        self.root = root
        self.root.title("Combinador de PDFs Inglés-Español")

        # Variables para almacenar rutas de archivos
        self.english_pdf = tk.StringVar()
        self.spanish_pdf = tk.StringVar()
        self.output_pdf = tk.StringVar(value="libro_combinado.pdf")

        # Crear widgets
        tk.Label(root, text="PDF en inglés:").grid(
            row=0, column=0, sticky="w", padx=10, pady=5
        )
        tk.Entry(root, textvariable=self.english_pdf, width=40).grid(
            row=0, column=1, padx=5, pady=5
        )
        tk.Button(
            root, text="Examinar", command=lambda: self.browse_file(self.english_pdf)
        ).grid(row=0, column=2, padx=5, pady=5)

        tk.Label(root, text="PDF en español:").grid(
            row=1, column=0, sticky="w", padx=10, pady=5
        )
        tk.Entry(root, textvariable=self.spanish_pdf, width=40).grid(
            row=1, column=1, padx=5, pady=5
        )
        tk.Button(
            root, text="Examinar", command=lambda: self.browse_file(self.spanish_pdf)
        ).grid(row=1, column=2, padx=5, pady=5)

        tk.Label(root, text="Archivo de salida:").grid(
            row=2, column=0, sticky="w", padx=10, pady=5
        )
        tk.Entry(root, textvariable=self.output_pdf, width=40).grid(
            row=2, column=1, padx=5, pady=5
        )
        tk.Button(
            root, text="Examinar", command=lambda: self.save_file(self.output_pdf)
        ).grid(row=2, column=2, padx=5, pady=5)

        tk.Button(
            root,
            text="Combinar PDFs",
            command=self.merge_pdfs,
            bg="#4CAF50",
            fg="white",
        ).grid(row=3, column=1, pady=15)

    def browse_file(self, file_var):
        """Abre un diálogo para seleccionar un PDF y guarda su ruta en file_var."""
        filename = filedialog.askopenfilename(filetypes=[("PDF files", "*.pdf")])
        if filename:
            file_var.set(filename)

    def save_file(self, file_var):
        """Abre un diálogo para elegir dónde guardar el PDF resultante y guarda la ruta en file_var."""
        filename = filedialog.asksaveasfilename(
            defaultextension=".pdf", filetypes=[("PDF files", "*.pdf")]
        )
        if filename:
            file_var.set(filename)

    def merge_pdfs(self):
        """Combina los PDFs en inglés y español alternando sus páginas en un único archivo de salida."""
        try:
            if not self.english_pdf.get() or not self.spanish_pdf.get():
                messagebox.showerror("Error", "Debe seleccionar ambos archivos PDF")
                return

            pdf_ingles = PdfReader(self.english_pdf.get())
            pdf_espanol = PdfReader(self.spanish_pdf.get())

            output_pdf = PdfWriter()
            num_paginas = min(len(pdf_ingles.pages), len(pdf_espanol.pages))

            for i in range(num_paginas):
                output_pdf.add_page(pdf_ingles.pages[i])
                output_pdf.add_page(pdf_espanol.pages[i])

            with open(self.output_pdf.get(), "wb") as output_file:
                output_pdf.write(output_file)

            messagebox.showinfo(
                "Éxito", f"PDF combinado creado con éxito:\n{self.output_pdf.get()}"
            )

        except Exception as e:
            messagebox.showerror("Error", f"Ocurrió un error:\n{str(e)}")


if __name__ == "__main__":
    root = tk.Tk()
    app = PDFMergerApp(root)
    root.mainloop()
