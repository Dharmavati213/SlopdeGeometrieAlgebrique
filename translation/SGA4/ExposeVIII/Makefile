TEX := SGA4-VIII.tex

.PHONY: all pdf clean

all: pdf

pdf:
	latexmk -lualatex -interaction=nonstopmode -halt-on-error $(TEX)

clean:
	latexmk -C $(TEX)
