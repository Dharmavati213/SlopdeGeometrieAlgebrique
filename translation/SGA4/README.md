# SGA 4 English

Unofficial English of *Théorie des topos et cohomologie étale des schémas*
(SGA 4, Séminaire de Géométrie Algébrique du Bois-Marie 1963–1964, directed
by M. Artin, A. Grothendieck and J.-L. Verdier), Exposés I–XIX including
Vbis. The source is F. Orgogozo's TeX recomposition of SGA 4 (git commit
`71766d9`, 2024-07-30); its corrected reading is translated, with the
recomposition's editor's notes (N.D.E.). The French is not in this
repository (see [`../../COPYRIGHT.md`](../../COPYRIGHT.md)).

Conventions and terminology: [`CONVENTIONS.md`](CONVENTIONS.md).
Macros: [`sga4-en.sty`](sga4-en.sty) (LuaLaTeX; the French macros under the
same names).

## Status

All exposés have complete English drafts. Every fragment passes the
structural checker against its French chunk and compiles on its own; every
fragment was then compared with the French sentence by sentence by a second
agent, who fixed what was wrong (the "meaning-level fixes" column counts
omissions, mistranslations and altered formulas found that way). Scholarly
proofreading remains outstanding.

| Exposé | Title | Author(s) | Fragments | PDF pages | Meaning-level fixes in review | Misprints listed |
| --- | --- | --- | --- | --- | --- | --- |
| [I](ExposeI/) | Presheaves | A. Grothendieck and J.-L. Verdier | 13 | 99 | 0 | 198 |
| [II](ExposeII/) | Topologies and sheaves | J.-L. Verdier | 3 | 27 | 0 | 39 |
| [III](ExposeIII/) | Functoriality of categories of sheaves | J.-L. Verdier | 2 | 21 | 0 | 34 |
| [IV](ExposeIV/) | Topoi | A. Grothendieck and J.-L. Verdier | 17 | 113 | 1 | 191 |
| [V](ExposeV/) | Cohomology in topoi | J.-L. Verdier | 6 | 53 | 0 | 102 |
| [Vbis](ExposeVbis/) | Techniques of cohomological descent | B. Saint-Donat | 5 | 49 | 0 | 69 |
| [VI](ExposeVI/) | Finiteness conditions. Fibered topoi and sites. Applications to questions of passage to the limit | A. Grothendieck and J.-L. Verdier | 13 | 89 | 1 | 226 |
| [VII](ExposeVII/) | The étale site and topos of a scheme | A. Grothendieck | 2 | 16 | 0 | 42 |
| [VIII](ExposeVIII/) | Fiber functors, supports, cohomological study of finite morphisms | A. Grothendieck | 3 | 25 | 0 | 51 |
| [IX](ExposeIX/) | Constructible sheaves. Cohomology of an algebraic curve | M. Artin | 4 | 27 | 0 | 52 |
| [X](ExposeX/) | Cohomological dimension: first results | M. Artin | 1 | 15 | 0 | 9 |
| [XI](ExposeXI/) | Comparison with classical cohomology: the case of a smooth scheme | M. Artin | 1 | 13 | 0 | 14 |
| [XII](ExposeXII/) | Base change theorem for a proper morphism | M. Artin | 4 | 31 | 0 | 77 |
| [XIII](ExposeXIII/) | Base change theorem for a proper morphism: end of the proof | M. Artin | 1 | 11 | 0 | 20 |
| [XIV](ExposeXIV/) | Finiteness theorem for a proper morphism; cohomological dimension of affine algebraic schemes | M. Artin | 2 | 15 | 0 | 15 |
| [XV](ExposeXV/) | Acyclic morphisms | M. Artin | 2 | 19 | 0 | 27 |
| [XVI](ExposeXVI/) | Base change theorem by a smooth morphism, and applications | M. Artin | 3 | 23 | 0 | 32 |
| [XVII](ExposeXVII/) | Cohomology with proper supports | P. Deligne | 14 | 111 | 0 | 98 |
| [XVIII](ExposeXVIII/) | The global duality formula | P. Deligne | 10 | 71 | 0 | 58 |
| [XIX](ExposeXIX/) | Cohomology of excellent preschemes of equal characteristic | M. Artin | 3 | 27 | 0 | 43 |
| | | | 109 | 855 | 2 | 1397 |

The misprints of the French are the reviewers' lists, kept as printed in the
English and marked there with `% source misprint:`; they have not been
verified further. The cross-references left undefined in the PDFs (in IV
and XIV) are undefined in the French recomposition too.

## Build

Needs LuaLaTeX and `latexmk` (TeX Live, with `unicode-math`, `polyglossia`,
`xypic` and the Latin Modern OpenType fonts).

```bash
make -C translation/SGA4/ExposeIX        # → ExposeIX/SGA4-IX.pdf
make -C translation/SGA4 pdf             # every exposé
make -C translation/SGA4 book            # SGA4-English.pdf, the whole volume
```

Cross-references to other exposés resolve in the single-exposé PDFs once
those exposés have been built (`\externaldocument`), and always in the book.

## Pipeline

The scripts in [`tools/`](tools/) use paths relative to the repository root.

1. `tools/fetch_source.sh` downloads the French snapshot of commit `71766d9`
   from the recomposition's gitweb into `source/SGA4/SGA4_orig/` and checks
   each exposé file against the SHA-256 in [`manifest.json`](manifest.json).
2. `tools/split_chunks.py` cuts the French into the 109 chunks of
   `manifest.json` (about 30 kB each, cut before a `\section` or
   `\subsection`), written to `source/SGA4/chunks/<Id>-<k>.tex`. The English
   of chunk `<Id>-<k>` is `Expose<Id>/en-<k>.tex`.
3. One agent translates each chunk following `CONVENTIONS.md`, then runs
   - `tools/check_chunk.py --id IX-02 -v`: labels, cross-reference and
     citation keys, footnotes and editor's notes, original-page markers,
     sectioning, environments, statement numbers, equation tags; warnings
     for formulas on one side only, word-count ratio, French left in the
     English. Exit status 1 means a structural difference.
   - `tools/compile_chunk.sh IX 2`: compiles the fragment alone
     (`--french IX 2` compiles the French chunk with the same harness).
4. A second agent compares the chunk with the French sentence by sentence and
   fixes the English; where it finds substantial problems, a third agent
   does it again. Their reports are in the gitignored `source/SGA4/state/`.
5. `tools/make_wrappers.py` writes the exposé wrappers, Makefiles and
   `SGA4-English.tex`; `tools/check_coverage.py --source` checks the whole
   volume; `tools/status.py` shows the per-chunk state.
