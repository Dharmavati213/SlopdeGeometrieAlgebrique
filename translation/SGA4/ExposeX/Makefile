TEX := SGA4-X.tex

.PHONY: all pdf clean

all: pdf

pdf:
	latexmk -lualatex -interaction=nonstopmode -halt-on-error $(TEX)

clean:
	latexmk -C $(TEX)
