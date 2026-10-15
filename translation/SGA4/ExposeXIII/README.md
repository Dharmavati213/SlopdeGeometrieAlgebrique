# SGA 4, XIII

Base change theorem for a proper morphism: end of the proof. By M. Artin.

French source (local only): `source/SGA4/SGA4_orig/tree/SGA4-HEAD-71766d9/13/13.tex`, body lines 49–546 (heading lines 43–47), Orgogozo's recomposition at commit `71766d9`.

Build: `make -C translation/SGA4/ExposeXIII` → `SGA4-XIII.pdf`.

| Fragment | French lines | Translated and checked | Review 1 | Review 2 |
| --- | --- | --- | --- | --- |
| `en-01.tex` | 49–546 | yes | clean | — |

"Translated and checked": the translator ran the structural checker (`tools/check_chunk.py`) and compiled the fragment. Reviews compare the English with the French sentence by sentence; the count is the number of meaning-level problems (omissions, mistranslations, altered formulas, wrong `\sisi` branch) found and fixed. Scholarly proofreading remains outstanding.

## Misprints of the French kept as printed

Places where the corrected French reading is itself wrong. The English keeps the printed text and marks the line with a `% source misprint:` comment. The list is the reviewer's, who compared the English with the French; it has not been verified further, and some entries may be misreadings.

- `en-01.tex`, §1, first sentence: stray period in the reference '5.9. bis'
- `en-01.tex`, Lemma 1.2: '$(\Sch)/S(\Ens)$': arrow missing
- `en-01.tex`, Proof of 1.2: 'Since $F$ is proper': $F$ for $f$
- `en-01.tex`, Proof of 1.3: 'flat over the fiber $Z_z$' and 'flat over $Z$ at the points of $Z_s$': presumably the fiber $X_z$ of $X_Z$ (flatness over $X_Z$)
- `en-01.tex`, Proof of 1.4, associativity: $\Hhom(M\times M\otimes M, M)$ for $\Hhom(M\otimes M\otimes M, M)$
- `en-01.tex`, Proof of 1.4, unit section: plain $\Hom(M,M)$ where the rest of the proof writes $\Hhom$
- `en-01.tex`, 1.5, sentence before (**): 'express the condition $(**)$ as follows': $(**)$ for $(*)$
- `en-01.tex`, End of §1: 'theorem 1.1' though 1.1 is a Proposition; '(SGA II 1.1)' for SGA 1 II 1.1
- `en-01.tex`, End of §1, 'Now since $S$ is the spectrum of a henselian ring and $Z/S$ passing through $z_\circ$:': words missing (presumably 'Z/S smooth at z_0, there exists a section of Z/S passing through z_0'); translated as printed
- `en-01.tex`, Proof of Lemma 2.2: $A[x_\circ,\ldots,x_N]$ vs $k[X_\circ,\ldots,X_N]$; $(0\leq i\leq N-n)$ for $1\leq i$; $\PP^N_{\bar{S}}$ for $\PP^N_S$; $f_{\nu}$ for $f_{N-n}$
- `en-01.tex`, Proof of 2.1, after the diagram: 'Now it is essentially surjective by 1.1': 'il' should be $a$; 'diagram of schemes' (it is of categories); $Z_0$, $X_0$ for $Z_\circ$, $X_\circ$
- `en-01.tex`, Proof of 2.3, first sentence: 'of dimension 1': the numeral 1 is a \hyperref to §1 (XIII.sec1), kept verbatim
- `en-01.tex`, Proof of 2.3, last paragraph: $k(z_i)$: the points $z_i$ (of $V$) are never introduced
- `en-01.tex`, Remark 2.4, last sentence: $X=V(\mathfrak{F})$ for $V(J)$; 'quasi-coherent Modules on $X$', presumably on $Z$
- `en-01.tex`, Proposition 3.1 (i): 'such that $\supp$ ($D_\circ$ does not meet $Z_\circ$': parenthesis never closed
- `en-01.tex`, Proposition 3.1 (ii): 'condition automatiquement satisfaite $X$ est noethérien et si ...': 'si' missing before $X$
- `en-01.tex`, Proof of 3.1 (i): 'for every $x\in X$, and in particular for $z\in\Ass\Oo_X$' (x/z); 'for $s\in\Ass\Oo_X$ of the second type': $s$ for $z$; $Y'_n$ for $Y'_x$; $d'_x$ for $D'_x$
- `en-01.tex`, Proof of 3.1 (ii): stray 'pour' ('signifie en effet que pour $\LL_\circ$ admet une section')
- `en-01.tex`, Corollary 3.2: $\Pic(X)\rightarrow\Pic(X_\circ)$, presumably $\Pic(X'_\circ)$
- `en-01.tex`, Lemma 1.3; end of §1: $O_S$, $O^N$ (plain O) beside $\Oo$

<!-- notes -->
