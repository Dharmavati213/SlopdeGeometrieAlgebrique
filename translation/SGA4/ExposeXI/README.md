# SGA 4, XI

Comparison with classical cohomology: the case of a smooth scheme. By M. Artin.

French source (local only): `source/SGA4/SGA4_orig/tree/SGA4-HEAD-71766d9/11/11.tex`, body lines 49–640 (heading lines 43–47), Orgogozo's recomposition at commit `71766d9`.

Build: `make -C translation/SGA4/ExposeXI` → `SGA4-XI.pdf`.

| Fragment | French lines | Translated and checked | Review 1 | Review 2 |
| --- | --- | --- | --- | --- |
| `en-01.tex` | 49–640 | yes | clean | — |

"Translated and checked": the translator ran the structural checker (`tools/check_chunk.py`) and compiled the fragment. Reviews compare the English with the French sentence by sentence; the count is the number of meaning-level problems (omissions, mistranslations, altered formulas, wrong `\sisi` branch) found and fixed. Scholarly proofreading remains outstanding.

## Misprints of the French kept as printed

Places where the corrected French reading is itself wrong. The English keeps the printed text and marks the line with a `% source misprint:` comment. The list is the reviewer's, who compared the English with the French; it has not been verified further, and some entries may be misreadings.

- `en-01.tex`, Section 2, paragraph after Theorem 2.1: "si $k$ n'est pas défini" (if k is not defined), presumably "infini"
- `en-01.tex`, Proof of 2.1 (ii): $\bar{V}{}''=F(V'')$, F for f (corrected branch of \sisi{f}{F})
- `en-01.tex`, Proof of 3.3, first paragraph: $U'=U\cap V'$ for $U\cap f^{-1}(V')$ (corrected branch of \sisi{f^{-1}(V')}{V'})
- `en-01.tex`, Proof of 3.3, definition of the projection: $y_i=\sum a_{i_{\nu}}x_{\nu}$: subscript $a_{i_\nu}$ for $a_{i\nu}$
- `en-01.tex`, Proof of 3.3, last paragraph: "s'envoie isomorphiquement sur $\PP^{n-1}$ est définie en chaque point de $Y$": words missing (corrected branch of \sisi{. De plus, la projection}{} is empty)
- `en-01.tex`, Proof of 4.3 (ii): "$Y(\CC)\rightarrow X(\CC)$ est un isomorphisme", presumably $Y(\CC)\rightarrow X'(\CC)$
- `en-01.tex`, Proof of 4.3 (iii): "D'après ([2] §2, Satz 8) s'étend à": subject $\eta'$ missing (corrected branch of \sisi{$\eta'$}{} is empty)
- `en-01.tex`, Theorem 4.4 (i): quasi-inverse functors written ${}_{\ast}$ and ${}^{\ast}$ without the letter $\epsilon$
- `en-01.tex`, Theorem 4.4 (iii): "Avec les notations de (i)", presumably (ii), where F is introduced
- `en-01.tex`, Variant 4.6, exact homotopy sequence: $\pi_0(X_0(\CC))$, presumably $\pi_n(X_0(\CC))$
- `en-01.tex`, Variant 4.6, definition of a good group: completion written ${\pi}_1=\varprojlim_N \pi_1/N$ without the hat (corrected branch of \sisi{\widehat}{})
- `en-01.tex`, Bibliography [2]: "GRAUERT H et REMMERT R.": period missing after H (corrected branch of \sisi{.}{})
- `en-01.tex`, Bibliography [3]: Hironaka, Annals of Math. "Vol. 39" for Vol. 79
- `en-01.tex`, Bibliography [4]: Serre, GAGA, "p. 1-12" for p. 1-42

## Open doubts left by the reviewers

- `en-01.tex`: Coordinator decision needed (already flagged in XI-01.translate.json): in 11.tex the \sisi arguments appear to be swapped, i.e. \sisi{corrected}{original}. As CONVENTIONS requires, the English keeps the second argument. In 5 places this gives wrong or garbled text, each marked '% source misprint ... first argument of the source sisi reads ...': F(V'') for f(V'') (proof of 2.1 (ii)); U\cap V' for U\cap f^{-1}(V') (proof of 3.3); the sentence missing '. Moreover, the projection' (end of proof of 3.3); 'According to ([2] §2, Satz 8) extends' missing its subject \eta' (proof of 4.3 (iii)); the completion written {\pi}_1 without the hat (Variant 4.6). If the first arguments are adopted for Exposé XI, also change Z/n to Z/nZ (8 times), X\cap L to \bar{X}\cap L in the choice of H_0, 'For each' to 'for each' in 4.0, 'GAGA \cite{4}' to '(GAGA) \cite{4}', 'prove the following:' to 'prove the following lemma:', drop the 'and' before 'one can therefore assume $F$ constant', and restore the period in 'GRAUERT H.'.

<!-- notes -->
