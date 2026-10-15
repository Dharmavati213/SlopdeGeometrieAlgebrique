# SGA 4, XIV

Finiteness theorem for a proper morphism; cohomological dimension of affine algebraic schemes. By M. Artin.

French source (local only): `source/SGA4/SGA4_orig/tree/SGA4-HEAD-71766d9/14/14.tex`, body lines 49–1073 (heading lines 43–47), Orgogozo's recomposition at commit `71766d9`.

Build: `make -C translation/SGA4/ExposeXIV` → `SGA4-XIV.pdf`.

| Fragment | French lines | Translated and checked | Review 1 | Review 2 |
| --- | --- | --- | --- | --- |
| `en-01.tex` | 49–603 | yes | clean | — |
| `en-02.tex` | 604–1073 | yes | clean | — |

"Translated and checked": the translator ran the structural checker (`tools/check_chunk.py`) and compiled the fragment. Reviews compare the English with the French sentence by sentence; the count is the number of meaning-level problems (omissions, mistranslations, altered formulas, wrong `\sisi` branch) found and fixed. Scholarly proofreading remains outstanding.

## Misprints of the French kept as printed

Places where the corrected French reading is itself wrong. The English keeps the printed text and marks the line with a `% source misprint:` comment. The list is the reviewer's, who compared the English with the French; it has not been verified further, and some entries may be misreadings.

- `en-01.tex`, Remark 1.3, N.D.E. (twice): \ref{XIVthm1.1} lacks the dot of the label XIV.thm1.1
- `en-01.tex`, Proof of Lemma 1.5: f_*G = prod_i (f pi_i)_* G_i: G_i printed for C_i
- `en-01.tex`, Proof of Lemma 1.7, first paragraph: the parenthesis opened at "(note that" is never closed
- `en-01.tex`, Proof of Lemma 1.8, end: D_i^alpha is the image of f_*G^alpha under delta: f_*G^alpha printed for f_*C^alpha (the source of delta); likewise "f_*G is constructible" for f_*C^alpha
- `en-01.tex`, 1.11, before the noetherian induction on S: "F est de dimension relative <= 0": F printed for f
- `en-01.tex`, 1.11, construction of pi: Xbar' -> X': "un morphisme fini surjectif," is dangling, with no object
- `en-01.tex`, Remark 1.11: number 1.11 repeats paragraph 1.11 (1.12 meant)
- `en-02.tex`, Proof of Proposition 2.3: "Soient $x'\in X'$": X' printed for X (X' is not defined in the proof)
- `en-02.tex`, Theorem 3.1, N.D.E.: \ref{XIVthm1.1} (theorem 1.1, key without the dot) where theorem 3.1 is meant
- `en-02.tex`, 3.1 (d) implies 3.4 (d), after "Soif $F'$": "le faisceau induit de F sur X": X printed for X'
- `en-02.tex`, Remark 3.6, N.D.E.: \ref{XIVthm3.1} lacks the dot of the label XIV.thm3.1
- `en-02.tex`, Lemma 4.2: "f est le morphisme structural": f printed for f'
- `en-02.tex`, Proof of Lemma 4.2: "pour n convenable": n printed for N; "d(F') <= d" printed for delta(F') <= d
- `en-02.tex`, Proof of Lemma 4.4: "d(supp F') <= d" printed for delta(supp F'); "R^q i_* F" for R^q i_* F' (twice); X' reused for the closed subscheme, \widetilde{X} for \widetilde{X}', F on U for \widetilde{F} on \widetilde{U}
- `en-02.tex`, Proof of Lemma 4.5: X printed for X' throughout; x_0 never introduced; "point générique de Y'" for Y''; Hochschild-Serre E_2 term H^q(G, ...) for H^p(G, ...) and abutment H^n(U,F) for H^n(U'',F)

## Changes made only so that the TeX compiles

- `en-02.tex`: Added \providecommand{\degtr}{{\rm deg.tr.\ }} (with an explaining TeX comment) as the first lines of the fragment: \degtr is defined by a \newcommand in the body of chunk 1 (14.tex), so chunk 2 compiled alone fails with 'Undefined control sequence' (8 errors in the French build too). \providecommand is a no-op in the full exposé build where en-01 defines it; no mathematics changed.

<!-- notes -->
