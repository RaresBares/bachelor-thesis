# Build settings (pdfLaTeX, output directory, acronyms) live in .latexmkrc.
tex_target ?= thesis

LATEXMK := latexmk -quiet

figs_svg = $(wildcard figures/*.svg)
figs_eps = $(wildcard figures/*.eps)
figs_pdf = $(patsubst %.svg,%.pdf,$(figs_svg)) $(patsubst %.eps,%.pdf,$(figs_eps))

.PHONY: all
all: build/$(tex_target).pdf

# Always invoke latexmk and let it decide which steps are necessary.
.PHONY: build/$(tex_target).pdf
build/$(tex_target).pdf: $(figs_pdf)
	$(LATEXMK) $(tex_target).tex

# Continuously rebuild on every save.
.PHONY: watch
watch:
	latexmk -pvc $(tex_target).tex

figures/%.pdf: figures/%.svg
	inkscape --export-type=pdf --export-filename=$@ $<

figures/%.pdf: figures/%.eps
	epstopdf $<

# Source archive (e.g. for hand-in), without build output.
$(tex_target).zip: all
	zip -r $@ . -x 'build/*' '.git/*' '.vscode/*' '$@' '.DS_Store'

.PHONY: clean
clean:
	latexmk -C
	rm -f $(tex_target).zip
