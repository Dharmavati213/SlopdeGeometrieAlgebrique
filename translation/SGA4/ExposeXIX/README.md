# SGA 4, XIX

Cohomology of excellent preschemes of equal characteristic. By M. Artin.

French source (local only): `source/SGA4/SGA4_orig/tree/SGA4-HEAD-71766d9/19/19.tex`, body lines 49–1917 (heading lines 43–47), Orgogozo's recomposition at commit `71766d9`.

Build: `make -C translation/SGA4/ExposeXIX` → `SGA4-XIX.pdf`.

| Fragment | French lines | Translated and checked | Review 1 | Review 2 |
| --- | --- | --- | --- | --- |
| `en-01.tex` | 49–810 | yes | clean | — |
| `en-02.tex` | 811–1535 | yes | clean | — |
| `en-03.tex` | 1536–1917 | yes | clean | — |

"Translated and checked": the translator ran the structural checker (`tools/check_chunk.py`) and compiled the fragment. Reviews compare the English with the French sentence by sentence; the count is the number of meaning-level problems (omissions, mistranslations, altered formulas, wrong `\sisi` branch) found and fixed. Scholarly proofreading remains outstanding.

## Misprints of the French kept as printed

Places where the corrected French reading is itself wrong. The English keeps the printed text and marks the line with a `% source misprint:` comment. The list is the reviewer's, who compared the English with the French; it has not been verified further, and some entries may be misreadings.

- `en-01.tex`, Proof of Lemma 1.3, 'it remains to prove that ...': $H^{0}(U,\GG_{m})/H^{0}(U,\GG_{m}))^{n}$: unbalanced parenthesis, the opening '(' before the second H^0 is missing
- `en-01.tex`, Lemma 1.5, end of statement: isomorphism \fprod{\UU}{X}{X^{0}}\simeq\UU for \fprod{\UU^{0}}{X}{X^{0}}\simeq\UU
- `en-01.tex`, Proof of 1.2, after 'Let us set V = V^0 x_X X^0': H^{0}(\VV^{0},𝛍_n) for H^{q}(\VV^{0},𝛍_n)
- `en-01.tex`, Proof of 1.5, footnote 1: k[[X_1,...,X_{r-1}]] with capital X_i for x_i
- `en-01.tex`, Proof of 1.5, 'one takes for B^0_j the normalization of ...': A[Y]/(f^{0}_{j}) for A^{0}[Y]/(f^{0}_{j})
- `en-01.tex`, Lemma 2.2, statement: 'whose set of images in $A$' for 'in $A'$'
- `en-01.tex`, Proof of Lemma 2.2, first paragraph: B=A/(x) for B=A/(x_r)
- `en-01.tex`, Proof of Lemma 2.2, after the isomorphism H^q(Y) -> H^q(Y'): $(𝛍_{n})\simeq (\ZZ/n)_{Y}$: subscript Y missing on (𝛍_n)
- `en-01.tex`, Proof of Lemma 2.2, after the morphism of exact sequences: 'to prove that c' is surjective' for c
- `en-01.tex`, Proof of Lemma 2.2, 'Let K ⊂ A be an arbitrary separably closed field': K for k
- `en-01.tex`, Proof of Lemma 2.2, same paragraph: 'the hypotheses of 2.1 are satisfied for the morphism A^0 -> A' (reference \hyperref[XIX.thm2.1]{2.1}); the hypotheses of Lemma 2.2 are meant
- `en-01.tex`, Proof of Lemma 2.2, commutative square: lower right corner H^{m-1}(Y^{0},\ZZ/n) for H^{m-1}(Y,\ZZ/n)
- `en-01.tex`, Proof of Lemma 2.4, first paragraph: 'f' is a resolution of Spec A' for Spec A'
- `en-01.tex`, Proof of Lemma 2.4, second paragraph: Spec O_{X',p'} ∩ Y = V(x'_1,...,x'_r): Y for Y'
- `en-01.tex`, Proof of Lemma 2.5, Leray spectral sequence and the two following displays: U' for \hat{U} (three times)
- `en-01.tex`, Proof of Lemma 2.5, 'it is therefore a matter of proving that ...': H^{q}(U,/u_{n}) for H^{q}(U,𝛍_{n})
- `en-01.tex`, Proof of Lemma 2.5, same paragraph: \bar{x}=x_{r} for \hat{x}=x_{r}
- `en-01.tex`, Proof of Theorem 3.2, last paragraph: 'The case c>i' and 'codimension c>i' for c>1 (twice)
- `en-01.tex`, Proof of Theorem 3.2, last paragraph: (R^{p}u^{!})(R^{1}v^{!})F for (R^{p}u^{!})(R^{q}v^{!})F
- `en-02.tex`, 3.3.1: unbalanced parenthesis in (R^{1}j_{*})mu_n) and stray mu in j_{*}(mu G_m)_U
- `en-02.tex`, 3.3.2: (R^{*}_{i}{}^{!}), probably (R^{2}i^{!})
- `en-02.tex`, 3.4 (i): reference (3.3') for (3.3.2)
- `en-02.tex`, 3.4 (ii): 'couples lisses' (smooth pairs), probably regular pairs
- `en-02.tex`, 3.4 (ii) diagram and (3.4.1): \boxtimes for \otimes; (Y,X) for \varphi(Y,X); exponent missing on (R^{2c}w^{!})mu_n
- `en-02.tex`, 3.4 (iii): mu_n set as a subscript in (R^{2a}u^{!})_{mu_n}
- `en-02.tex`, proof of 3.4: Z-C\cap\bar{Z} for \bar{Z}-C\cap\bar{Z}; closing parenthesis missing after \Psi(Z,Y_i,X)
- `en-02.tex`, proof of 4.1: 'g et un morphisme local' (et for est); 'a>0' for 'q>0' in the last display
- `en-02.tex`, 4.2 diagram: top arrow X'->X labelled g instead of g'
- `en-02.tex`, after 5.1: stray period after the reference 3.2
- `en-02.tex`, proof of 6.2: Hochschild-Serre E_2 term H^q(U,.), probably H^q(\widetilde{U},.)
- `en-02.tex`, proof of 6.5: \delta(z)\geq d-q, probably \delta(z)>d-q
- `en-02.tex`, proof of 6.6: F for \widetilde{F} and U for \widetilde{U}; 0_X for O_X
- `en-02.tex`, proof of 6.7: [[x_2,...,x_d]] for k[[x_2,...,x_d]]; 'R(A) over k((x))', probably R(B) over R(A)=k((x))
- `en-02.tex`, 6.8: A_0 in the statement, A^0 elsewhere
- `en-03.tex`, 7.2, line before the display (Since H^q(U, ...) ~ H^q(Ubar, ...)): $H^{q}(U,pi_{\ast}\bigdot)$: 'pi' without backslash, for $\pi_{\ast}$
- `en-03.tex`, 7.3.0, paragraph after Lemma 7.3: 'replacing $(A,k)$ by $(\bar{A},k')$, where $\bar{A}'$ is the normalization of $A'$': $(\bar{A},k')$ for $(\bar{A}',k')$
- `en-03.tex`, after Corollary 7.4, definition of D(x): '$\infty$ qui équivaut d'ailleurs': $\infty$ for 'ce' (ce qui équivaut)
- `en-03.tex`, proof of Lemma 7.5, display after 'for the morphism Spec B[y/x] -> Spec B one has': $(R^{q}i_{\ast}\ZZ/\ell)\leq d-q$: the $\delta$ is missing, for $\delta(R^{q}i_{\ast}\ZZ/\ell)\leq d-q$
- `en-03.tex`, proof of Lemma 7.5, after 7.7: 's'identifie ... à l'ouvert $C=V(x/y)$': 'open subset' although $C=V(x/y)$ is closed (the closed subset, or its open complement, is meant)
- `en-03.tex`, proof of Lemma 7.5, spectral sequence for j: $H^{p+q}(\Spec B[y/x],\ZZ\ell)$: slash missing, for $\ZZ/\ell$
- `en-03.tex`, proof of 7.5 (ii), first displayed vanishing for U_{A,f}: '$\text{\rm si}\quad a>d$': $a$ for $q$
- `en-03.tex`, bibliography item 1 (Abhyankar): Annals of Math. vol. 63 (1963): the volume appeared in 1956
- `en-03.tex`, bibliography item 3 (Artin): 'Amer, Journal Math.': comma for period

## Open doubts left by the reviewers

- `en-02.tex`: 3.4 (ii): the French says 'couples lisses' where the theorem concerns regular pairs; translated literally as 'smooth pairs' and flagged as a probable misprint, but it may be the author's own wording.
- `en-02.tex`: The \footnotemark of Theorems 6.1 and 6.1 bis has no \footnotetext inside this chunk (same in the French).
- `en-03.tex`: Proof of Lemma 7.5, after the spectral sequence for j: the source writes $(R^{q}j_{\ast}\ZZ/\ell)_{P}\simeq H^{q}(\Spec B_{1}[y/x],j_{\ast}\ZZ/\ell)$; the coefficient $j_{\ast}$ may stand for $i_{\ast}$ (the next sentence uses a sequence analogous to 7.6, which is about $i_{\ast}$). Kept as printed, not marked as a misprint since uncertain.

<!-- notes -->
