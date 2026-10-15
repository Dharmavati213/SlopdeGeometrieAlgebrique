# SGA 4, Vbis

Techniques of cohomological descent. By B. Saint-Donat.

French source (local only): `source/SGA4/SGA4_orig/tree/SGA4-HEAD-71766d9/05bis/05bis.tex`, body lines 51–3752 (heading lines 45–49), Orgogozo's recomposition at commit `71766d9`.

Build: `make -C translation/SGA4/ExposeVbis` → `SGA4-Vbis.pdf`.

| Fragment | French lines | Translated and checked | Review 1 | Review 2 |
| --- | --- | --- | --- | --- |
| `en-01.tex` | 51–581 | yes | clean | — |
| `en-02.tex` | 582–1421 | yes | clean | — |
| `en-03.tex` | 1422–2042 | yes | clean | — |
| `en-04.tex` | 2043–2816 | yes | clean | — |
| `en-05.tex` | 2817–3752 | yes | clean | — |

"Translated and checked": the translator ran the structural checker (`tools/check_chunk.py`) and compiled the fragment. Reviews compare the English with the French sentence by sentence; the count is the number of meaning-level problems (omissions, mistranslations, altered formulas, wrong `\sisi` branch) found and fixed. Scholarly proofreading remains outstanding.

## Misprints of the French kept as printed

Places where the corrected French reading is itself wrong. The English keeps the printed text and marks the line with a `% source misprint:` comment. The list is the reviewer's, who compared the English with the French; it has not been verified further, and some entries may be misreadings.

- `en-01.tex`, Introduction 2, formula (2.1): \prod (twice) for the disjoint sum \coprod that the text describes (X_0 is the disjoint sum of the U_i)
- `en-01.tex`, Introduction 2 a), formula (2.3): left-hand side \mathcal{C}^q(\Uu, C^n(\mathfrak{F})) has C^n where the rest of the formula has C^p
- `en-01.tex`, Introduction 3, formula (3.1): \Delta^{0} for \Delta^{\circ}
- `en-01.tex`, 1.2.7, formula for X_n: stray \times: 'R \times_S \times R \times \ldots \times_S R'
- `en-01.tex`, proof of 1.2.10, definition of I \amalg_f J: stray comma 'x, y, \in \ob (I)' and 'x, y, \in \ob (J)' in the first two cases
- `en-01.tex`, proof of 1.2.10, paragraph on triples: 'a B-functor $F$': the first B is printed as text, not $B$
- `en-01.tex`, proof of 1.2.10, paragraph on triples: '$G \circ f = f(G)$': f(G) where the lemma's notation gives f^{\ast}(G)
- `en-01.tex`, Corollary 1.2.11, last line: 'where a is an object of $E$ over $i$': the object a is printed as text, not $a$
- `en-01.tex`, proof of 1.2.12: \wedge_i (twice) for the index set \Lambda_i
- `en-01.tex`, 1.2.13: '1 \to T^{\circ}S' for 1 \to T \circ S
- `en-01.tex`, Definition 1.2.14: the adjunction is written '\Hom(\Phi^{\ast}. , .) \xrightarrow{\sim} (. , \Phi_{\ast}{}^{\bigdot})' with \Hom missing on the right-hand side
- `en-01.tex`, Lemma 1.2.16: 'a left adjoint to $\phi_i$' for \Phi_i
- `en-01.tex`, last paragraph (after Scholium 1.2.17): 'for every object $i$ of $D (\alpha_{\ast_{i}}, \alpha^{\ast}_i) : ...$': the comma and closing $ after D are missing, so D runs into the formula
- `en-01.tex`, last sentence of the chunk: unbalanced parentheses: '(For the verification ... refer to (\cite{4} - (1.17)).' never closes the first parenthesis
- `en-02.tex`, Remark 1.3.3: target of the induced morphism printed $(\Ysheaf{\Gamma}(E), A')$ for $(\Ysheaf{\Gamma}(E'), A')$
- `en-02.tex`, 1.3.6: target of $\varphi^{\ast}$ printed $\Mod(E, A)$ without underline, for $\underline{\Mod}(E, A)$
- `en-02.tex`, N.D.E. in 1.3.8: for $f:(S,\mathcal{O}_S)\to(T,\mathcal{O}_T)$ the derived $f^*$ is printed $D^+(S,\mathcal{O}_S)\to D^+(T,\mathcal{O}_T)$ instead of $D^+(T,\mathcal{O}_T)\to D^+(S,\mathcal{O}_S)$
- `en-02.tex`, Proposition 1.3.10 (i): "pour tout objet $F$ de $\Mod(\Ysheaf{\Gamma}(E), A)$", presumably for "de $I_{(E, A)}$" (cf. Remark 1.3.13)
- `en-02.tex`, proof of 1.3.10 (i): $e_{i^{\ast}}$ for $e_{i\ast}$
- `en-02.tex`, Lemma 1.3.10.5: unbalanced parentheses in the three terms of the displayed sequence
- `en-02.tex`, proof of Corollary 1.3.11: "complexes fermés" (closed), presumably for "complexes formés"
- `en-02.tex`, proof of Corollary 1.3.12: "dont on vérifie que $i$ est" for "que c'est"
- `en-02.tex`, Remark 1.3.13: "$i$ est ce que l'on fait" for "c'est ce que l'on fait"
- `en-02.tex`, 2.1.3: sentence after the display truncated at its start ("désignerons par la même lettre ...")
- `en-02.tex`, proof of Proposition 2.2.7 (b): $\tau_{\leq}$ without the index $n$
- `en-02.tex`, proof of Proposition 2.2.7 (b): $F^{n-1} \to F^{n-1}$ for $F^{n-2} \to F^{n-1}$ in the truncated complex
- `en-02.tex`, 2.3.2: $k^{\bigdot\bigdot}$ for $K^{\bigdot\bigdot}$
- `en-02.tex`, 2.3.4: unbalanced parentheses in $h(a)=(\alpha\mapsto\Hom_A(\alpha,a)$ and $h(\varepsilon_{Z^{\bigdot}\ast}(F)$
- `en-02.tex`, 2.3.4 and proof of 2.3.5: $Z^{\circ}$ for $Z^0$ (likewise $(\ldots)^{\circ}$ for $(\ldots)^0$)
- `en-02.tex`, Proposition 2.3.5: $G \circ K^+(\varepsilon_\ast)$ for $Q \circ K^+(\varepsilon_\ast)$
- `en-02.tex`, (2.3.10.2): $S^{n,m}_1, S^{n,m}_2$ for $s^{n,m}_1, s^{n,m}_2$ of (2.3.10.1); summation index $i$ for $j$ in $S^{n,m}_2$
- `en-03.tex`, Lemma 2.4.4.2, first assertion: 'le morphisme canonique ... est un morphisme': presumably 'isomorphisme'
- `en-03.tex`, Lemma 2.4.4.2, last assertion: $R_G (D^+_G(\Ysheaf{\Gamma}(\bar{X}), \Oo))$: $R_G$ without $\Gamma(\alpha_{\ast})$, presumably $R_G\Gamma(\alpha_{\ast})$
- `en-03.tex`, Proposition 2.4.6: $K^+_G(\Ysheaf{\Gamma})(\bar{X}), \mathcal{O}$: parentheses misplaced, for $K^+_G(\Ysheaf{\Gamma}(\bar{X}), \mathcal{O})$
- `en-03.tex`, 2.5.2, definition of $D^+_B F(A)$: $H^j(\Gr_j(X^{\bigdot})) \in B$ for every pair $(i,j)$: $H^j$ for $H^i$
- `en-03.tex`, 2.5.2, after the forgetful functor: $\iota(K^+_B (F(A)) \subset K^+_B (A)$: unbalanced parenthesis
- `en-03.tex`, Proposition 2.5.3, factorization and diagram: arrow label printed $F^{R\varepsilon} Z^{\bigdot}\ast$ (garbled) and diagram label $F^{R\epsilon_{Z^{\bigdot}\ast}}$, for ${}_F R\varepsilon_{Z^{\bigdot}\ast}$ (the notation used after (2.5.3.3))
- `en-03.tex`, Proof of 2.5.5, after (2.5.5.2): $\id_{D^{+}(S,\mathcal{O}_S)} \xrightarrow{\sim} R \bar{\theta}_\ast \circ \bar{\theta}_\ast$: second factor presumably $\bar{\theta}^\ast$
- `en-03.tex`, Diagram (2.5.5.3): target of $\Gr_i$ printed $D^{+}F(R,\Oo_R)$, presumably $D^{+}(R,\Oo_R)$
- `en-03.tex`, Proposition 2.5.7: 'Soient $\mathcal{O} : X \to C^D_S$ une augmentation': $\mathcal{O}$ for $\theta$
- `en-03.tex`, 3.0.2.2, diagram: common target printed $\Hom_E(X_p,X'_p)$, presumably $\Hom_E(X_p,X'_n)$
- `en-03.tex`, Proof of Lemma 3.0.2.4: limit over $[q] \to [k]$, $q \geq n$: presumably $q \leq n$ (cf. (3.0.1.2))
- `en-04.tex`, 3.1.1, N.D.E. on the flat augmentation (3.1.1.3): '$(XfX')_{(0,i)}=X_0$' for '$X_i$'
- `en-04.tex`, 3.1.1, the two canonical arrows before (3.1.1.8): second arrow '$K^+(\bar{u}^\ast)(F^{\bigdot}) \to r^{\ast}_0(J^{\bigdot})$' for '$K^+(\bar{u}'^\ast)(F^{\bigdot}) \to r^{\ast}_0(J^{\bigdot})$' (in diagram (3.1.1.8) r_0 belongs to the u' row)
- `en-04.tex`, after (3.1.1.8), before Lemma 3.1.1.9: 'To complete the proof of (3.11)': (3.11) for (3.1.1)
- `en-04.tex`, proof of Lemma 3.1.1.9: '$C^{\bar{\Gamma \times D}}_S$': \Gamma for I (the category was just named $\bar{I \times D}$)
- `en-04.tex`, proof of Lemma 3.1.1.9, displayed double arrow: '$r^+_1(J^{\bigdot})$' for '$r^{\ast}_1(J^{\bigdot})$'
- `en-04.tex`, Proposition 3.1.5: unclosed parenthesis: '\emph{(\cf (1.2.7)}'
- `en-04.tex`, 3.2.2, diagram (3.2.2.2): '$f'{\ast}(g'_{\ast}(F))$' for '$f'^{\ast}(g'_{\ast}(F))$'
- `en-04.tex`, 3.2.2, N.D.E. on the base change morphism: '$g'\circ$' for '$g'^\circ$'
- `en-04.tex`, proof of Lemma 3.2.3.3, morphism t: '$K^+(\Gamma(u'_{\alpha}))$' for '$K^+(\Gamma(u'_{\ast}))$' (the factorization below has u'_\ast)
- `en-04.tex`, Lemma 3.3.4.2: unbalanced parentheses: '$X'_2 \xrightarrow{\sim} (\cosk)_1(X'))_2$'
- `en-05.tex`, proof of 4.1.2 (French line 59): "voisinages de $Y$", presumably of $y$
- `en-05.tex`, proof of 4.1.2 (French line 64): "(4.1.3) résulte du lemme suivant", presumably (4.1.2)
- `en-05.tex`, proof of 4.1.4 (French line 90): "qui comme $B$", presumably "qui couvre $B$"
- `en-05.tex`, proof of 4.1.3, case i=0 (French line 102): $W_y$ for $W_{ij}$
- `en-05.tex`, Proposition 4.1.8: "homomorphisme local", presumably "homéomorphisme local"
- `en-05.tex`, proof of 5.1.3 (French line 425): $Y'_n = (\cosk_n Y)_{n+1}$, presumably $Y'_{n+1}$ (flagged by the French editors)
- `en-05.tex`, 5.1.4 c): $x'$ an object of $E_b$, presumably $E_{b'}$
- `en-05.tex`, 5.1.4 e): "objet $G$ de $B$", presumably $b$
- `en-05.tex`, Definition 5.1.5 (i): "objet $G$ de $B$", presumably $b$
- `en-05.tex`, Proposition 5.1.8 (ii): both vertical arrows labelled $\alpha$ while the text speaks of $\alpha$ and $\alpha'$
- `en-05.tex`, 5.2.1, first paragraph: De Rham complex $\Omega_{X/k}^{\Zar.}$, presumably $\Omega_{X_i/k}^{\Zar.}$
- `en-05.tex`, 5.2.1, second paragraph: unbalanced parenthesis after $H^{\bigdot}(u, \CC)$; $\bar{u}_+$ presumably $\bar{u}_{\ast}$, likewise $\bar{u}(\CC)$
- `en-05.tex`, proof of 5.2.8: $H^{\bigdot}(+, \CC)$, presumably $H^{\bigdot}(\ast, \CC)$
- `en-05.tex`, 5.3.1: $h : \bar{X}'\to \bar{X}$, presumably $\bar{h}$
- `en-05.tex`, proof of 5.3.2: garbled punctuation "l'image de $j : (T, ...)$ vérifie", presumably "l'image de $j$; $(T, ...)$ vérifie"
- `en-05.tex`, proof of 5.3.4: "Les conditions a) b) d) et c)", presumably e) for the second c)
- `en-05.tex`, bibliography [6] and [8]: "1'" for "l'" in "Publications de l'I.H.E.S"

## Changes made only so that the TeX compiles

- `en-02.tex`: Added '\let\Ysheaf=\sheaf' (the French chunk 1's own in-body definition, also in en-01) as the first line of en-02.tex: chunk 2 uses \Ysheaf, which is defined only in chunk 1, so the French and English chunks both fail with 'Undefined control sequence \Ysheaf' when compiled alone; harmless (identical redefinition) in the full exposé build. Other Vbis chunks will hit the same error.

## Open doubts left by the reviewers

- `en-04.tex`: Proof of Lemma 3.2.3.3: the augmentation is printed 'X f X' -> C^{\Delta'}_S (cf. 3.1.1.2)'. Delta' occurs nowhere else in the expose, and the construction of (3.1.1.2) suggests C^{I \times \Delta}_{S'}. Kept as printed and not marked as a misprint, because the intended notation is uncertain.
- `en-04.tex`: N.D.E. in 3.2.3: 'derivations' renders 'derivations inhabituelles h_{c*}' literally. The editors probably mean the unusual variance of the notation, but the text was not reinterpreted.
- `en-04.tex`: After the rewritten proof of Lemma 3.3.3.3, 'Then using (3.3.1) one sees that alpha_iota ...' refers to alpha_iota, which is defined only in the commented-out original proof. Kept as printed, as in the French.

<!-- notes -->
