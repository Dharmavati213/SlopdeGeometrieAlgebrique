# SGA 4, XV

Acyclic morphisms. By M. Artin.

French source (local only): `source/SGA4/SGA4_orig/tree/SGA4-HEAD-71766d9/15/15.tex`, body lines 49–1414 (heading lines 43–47), Orgogozo's recomposition at commit `71766d9`.

Build: `make -C translation/SGA4/ExposeXV` → `SGA4-XV.pdf`.

| Fragment | French lines | Translated and checked | Review 1 | Review 2 |
| --- | --- | --- | --- | --- |
| `en-01.tex` | 49–678 | yes | clean | — |
| `en-02.tex` | 679–1414 | yes | clean | — |

"Translated and checked": the translator ran the structural checker (`tools/check_chunk.py`) and compiled the fragment. Reviews compare the English with the French sentence by sentence; the count is the number of meaning-level problems (omissions, mistranslations, altered formulas, wrong `\sisi` branch) found and fixed. Scholarly proofreading remains outstanding.

## Misprints of the French kept as printed

Places where the corrected French reading is itself wrong. The English keeps the printed text and marks the line with a `% source misprint:` comment. The list is the reviewer's, who compared the English with the French; it has not been verified further, and some entries may be misreadings.

- `en-01.tex`, Introduction, first paragraph: "acyclicité locale de $f$ ... implique que $f$ est acyclique": $f$ for $g$
- `en-01.tex`, Proposition 1.1 (ii bis): "Si $f$ est quasi-compact et quasi-séparé": $f$ for $g$
- `en-01.tex`, proof of 1.1 (i) => (iii): no full stop after the reference VIII 5.6
- `en-01.tex`, proof of 1.1 (i) => (iii), corrected branch of \sisi: "on a $f_{\ast}(F)\rightarrow g_{\ast}g^{\ast}f^{\ast}F)$": $f^{\ast}F$ for $f_{\ast}F$, stray ")", and "est injectif (resp. bijectif)" missing
- `en-01.tex`, Proposition 1.6 (iv): $H^{q}(Y',Z/\ell^{\nu})$: $Z$ for $\ZZ$
- `en-01.tex`, proof of 1.6, (i) => (iii): corrected branch drops "déduit de f par le changement de base g", leaving "Soit $f':X'\rightarrow X$ le morphisme."
- `en-01.tex`, Remarks 1.8 c): stray full stops after the references 1.6 and 1.7
- `en-01.tex`, Proposition 1.9 (ii): "la limite projective des $g$": $g$ for $g_{\alpha}$
- `en-01.tex`, proof of 1.10, (i) => (iii): "1.5 (iii)" presumably for 1.6 (iii); and $H^{q}(\widetilde{Y}',\widetilde{F})\to H^{q}(\widetilde{X}',\ldots)$ presumably for $\widetilde{Y}''$, $\widetilde{X}''$
- `en-01.tex`, proof of 1.10, (ii) => (i): $\fprod{Y}{Y'_{0}}{Y_{0}}$ presumably for the product with $\widetilde{Y}$; $f'_{\alpha}:\widetilde{Y}'_{\alpha}\to Y'_{\alpha}$ presumably for $\widetilde{Y}'\to Y'_{\alpha}$; "les faisceaux $f'_{\alpha}{}_{\ast}F$": $F$ for $\widetilde{F}$
- `en-01.tex`, Remarks 1.14: "lorsque $f$ est localement de présentation finie, alors $f$ est ...": $f$ for $g$
- `en-02.tex`, Corollary 1.17: "each geometric fiber $X_{\bar{z}}$ of $g$, relative to a geometric point $\bar{z}$ of $Y$": probably the fiber of $\widetilde{g}$ over a geometric point of $\widetilde{Y}$ is meant (cf. the proof)
- `en-02.tex`, Proof of 1.15, the two Leray exact sequences (abelian and non-commutative cases): a closing parenthesis is missing in $H^{0}(Y,R^{n}g_{\ast}(g^{\ast}(F))$ and $H^{0}(Y,R^{1}g_{\ast}(g^{\ast}(F))$
- `en-02.tex`, Proof of 1.15, choice of $Y'$: $Z=X-U$ for $Z=Y-U$
- `en-02.tex`, Proof of 1.15, case $n\geq 1$, diagram: the arrows $j$, $j'$ go from $Y$, $Y'$ to $Z$, $Z'$, although $j:Z\rightarrow Y$, $j':Z'\rightarrow Y'$
- `en-02.tex`, Proof of 1.15, case $n=0$: missing reference: "by virtue of \qquad" (blank in the source)
- `en-02.tex`, Proof of 1.15, case $n=0$: a closing parenthesis is missing on each side of $g_Z{}^{\ast}(j^{\ast}(i_{\ast}(F_U))=j'{}^{\ast}(g^{\ast}(i_{\ast}(F_U))$
- `en-02.tex`, Remark 1.18: second statement numbered 1.18 (after Corollary 1.18)
- `en-02.tex`, Remark 1.18, display: $M_{x'}$ for $M_{X'}$
- `en-02.tex`, Proof of Lemma 2.5, reduction to $A=A_{\alpha}$: "geometric fiber of $\Spec A_{\alpha}\{t\}$ over $\Spec A$" for "over $\Spec A_{\alpha}$"
- `en-02.tex`, Proof of Lemma 3.1, inertia groups: "SGA IV 2", probably for "SGA 1 V 2"
- `en-02.tex`, Proof of Lemma 3.1, Abhyankar reduction: $A_i$ for $A_1$
- `en-02.tex`, Proof of Lemma 3.1, purity theorem: unmatched closing parenthesis after "SGA 2, X 3.4"
- `en-02.tex`, Proof of Lemma 3.1, end: unmatched opening parenthesis in "(SGA 1 I 10.1,"
- `en-02.tex`, Proof of Lemma 3.3, display: $\mathcal{B}$ for $\mathcal{B}'$ in $\mathcal{B}\xrightarrow{\sim}i_{\ast}(\mathcal{C})$
- `en-02.tex`, Proof of Lemma 3.3, reduced statement: "sheaf of $\Oo_{U'}$-algebras defining $U'$", probably for $\Oo_{U}$-algebras
- `en-02.tex`, Proof of Lemma 3.3, completion step: $\widehat{C}$ is not defined in the text

<!-- notes -->
