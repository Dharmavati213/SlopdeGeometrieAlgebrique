# SGA 4, X

Cohomological dimension: first results. By M. Artin.

French source (local only): `source/SGA4/SGA4_orig/tree/SGA4-HEAD-71766d9/10/10.tex`, body lines 49–934 (heading lines 43–47), Orgogozo's recomposition at commit `71766d9`.

Build: `make -C translation/SGA4/ExposeX` → `SGA4-X.pdf`.

| Fragment | French lines | Translated and checked | Review 1 | Review 2 |
| --- | --- | --- | --- | --- |
| `en-01.tex` | 49–934 | yes | clean | — |

"Translated and checked": the translator ran the structural checker (`tools/check_chunk.py`) and compiled the fragment. Reviews compare the English with the French sentence by sentence; the count is the number of meaning-level problems (omissions, mistranslations, altered formulas, wrong `\sisi` branch) found and fixed. Scholarly proofreading remains outstanding.

## Misprints of the French kept as printed

Places where the corrected French reading is itself wrong. The English keeps the printed text and marks the line with a `% source misprint:` comment. The list is the reviewer's, who compared the English with the French; it has not been verified further, and some entries may be misreadings.

- `en-01.tex`, proof of Lemma 2.2.1, last sentence: "since $K'$ is its total ring of fractions, it is indeed a field": $K'$ for $\widehat{K}'$ (the total ring of fractions of $\widehat{R}'$)
- `en-01.tex`, proof of 2.2 (i), last display: $\ZZ/r=H^1(H,𝛍_{\ell})$: $\ZZ/r$ for $\ZZ/\ell$ (cf. 2.2.2)
- `en-01.tex`, proof of Corollary 2.4: "a separable extension of $R(\widetilde{A})=K$": $R(\widetilde{A})$ for $R(A)$
- `en-01.tex`, 3.0, third paragraph: stray period in "in the easy case 3.2. below"
- `en-01.tex`, proof of Corollary 4.3: $2n+cd_{\ell}k$: cd without backslash (prints italic cd instead of the operator \cd)
- `en-01.tex`, proof of Corollary 4.3, display: $\deg.\tr.K(y)/k$: $K(y)$ probably for $k(y)$
- `en-01.tex`, proof of Corollary 5.2: $\epsilon(rv)=r^p\epsilon(V)$: $\epsilon(V)$ for $\epsilon(v)$
- `en-01.tex`, proof of Corollary 5.2: "the map $\Phi$ of the affine scheme deduced from $\Phi$": the second $\Phi$ probably for $\varphi$
- `en-01.tex`, proof of Corollary 5.2: "it follows that $\Phi$ is surjective since $k$ is separably closed": probably $\varphi$ (the map on $V$) for $\Phi$

## Open doubts left by the reviewers

- `en-01.tex`: Recomposition link oddity kept verbatim: '(CG II \hyperref[X.thm2.2]{2.2})' (after Theorem 2.1 and in the Remark after 2.2) links to X 2.2 although it cites CG II 2.2.
- `en-01.tex`: The editors' \nde placeholders ('Cite work of Katô XXX', 'Proved by O. Gabber XXX', 'See [Gabber-Orgogozo] XXX') are translated with their XXX kept, as in the French.

<!-- notes -->
