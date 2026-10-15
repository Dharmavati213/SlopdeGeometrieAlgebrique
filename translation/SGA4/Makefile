DIRS := ExposeI ExposeII ExposeIII ExposeIV ExposeV ExposeVbis ExposeVI ExposeVII ExposeVIII ExposeIX ExposeX ExposeXI ExposeXII ExposeXIII ExposeXIV ExposeXV ExposeXVI ExposeXVII ExposeXVIII ExposeXIX

.PHONY: all check pdf book clean $(DIRS)

all: check pdf

check:
	python3 tools/check_coverage.py

pdf: $(DIRS)

$(DIRS):
	$(MAKE) -C $@

book: check
	latexmk -lualatex -interaction=nonstopmode -halt-on-error SGA4-English.tex

clean:
	@for d in $(DIRS); do $(MAKE) -C $$d clean || exit 1; done
	latexmk -C SGA4-English.tex
