# SGA 4, VIII

Fiber functors, supports, cohomological study of finite morphisms. By A. Grothendieck.

French source (local only): `source/SGA4/SGA4_orig/tree/SGA4-HEAD-71766d9/08/08.tex`, body lines 49–1973 (heading lines 43–47), Orgogozo's recomposition at commit `71766d9`.

Build: `make -C translation/SGA4/ExposeVIII` → `SGA4-VIII.pdf`.

| Fragment | French lines | Translated and checked | Review 1 | Review 2 |
| --- | --- | --- | --- | --- |
| `en-01.tex` | 49–708 | yes | clean | — |
| `en-02.tex` | 709–1339 | yes | clean | — |
| `en-03.tex` | 1340–1973 | yes | clean | — |

"Translated and checked": the translator ran the structural checker (`tools/check_chunk.py`) and compiled the fragment. Reviews compare the English with the French sentence by sentence; the count is the number of meaning-level problems (omissions, mistranslations, altered formulas, wrong `\sisi` branch) found and fixed. Scholarly proofreading remains outstanding.

## Misprints of the French kept as printed

Places where the corrected French reading is itself wrong. The English keeps the printed text and marks the line with a `% source misprint:` comment. The list is the reviewer's, who compared the English with the French; it has not been verified further, and some entries may be misreadings.

- `en-01.tex`, Proof of Theorem 1.1, after the reduction to A finite: $A [t_1, \ldots t_n]$: comma missing after \ldots
- `en-01.tex`, Proof of Theorem 1.1, footnote: 'the fibers of $S'_i$': $S'_i$ is never defined, presumably the $X_i = \Spec A'_i$ just defined
- `en-01.tex`, Proposition 2.1, last sentence: $\Bb_{\pi^{\bigdot}}$: the closing period is set as a superscript dot inside the subscript of B_pi
- `en-01.tex`, 3.1, last sentence: 'determined up to non-unique $k$-isomorphism': $k$ for $k(x)$
- `en-01.tex`, 3.4, first sentence: '(12.4)' for '(2.4)'
- `en-01.tex`, 3.4, first paragraph: $\omega = k(\xi)$: lowercase omega for $\Omega$
- `en-01.tex`, 3.4 second paragraph, and Theorem 3.5 b): $F_{\bar{X}}$ for $F_{\bar{x}}$
- `en-01.tex`, 3.4, transitivity property: '$f = X'\to X$' for '$f : X'\to X$'; '$u' : \xi'\to X'$ a geometric point of $X$' for 'of $X'$'; formula $(fu)^{\ast} \xrightarrow{\sim} u^{\ast} f^{\ast}$ for $(fu')^{\ast} \simeq u'^{\ast} f^{\ast}$
- `en-01.tex`, Proof of Proposition 3.9: 'the composite a $\varphi^{\bigdot} i$': the sheafification functor 'a' is set in text outside the formula
- `en-01.tex`, Proof of Theorem 3.5 b), end: $\fprod{X'_x}{X'_x}{X}$ $(x, y \in X)$: $X'_x \times_X X'_x$ for $X'_x \times_X X'_y$
- `en-01.tex`, 3.11, first sentence: '$X-$ schéma': the hyphen of 'X-scheme' is set as a math minus
- `en-01.tex`, 3.12, first sentence: $\bar{x} = \Spec k(x)$ for $\Spec \bar{k(x)}$
- `en-01.tex`, Remark 3.13 a): $\Spec(𝒵)$: script 𝒵 for $\ZZ$
- `en-01.tex`, Remark 3.13 c): '$\bar{x}$ is a finite set': $\bar{x}$ for the closure of $\{x\}$
- `en-01.tex`, 4.1 (i): 'maximal ideals of B': B set in text, not math
- `en-01.tex`, 4.1 (iii): 'Comme (ii). mais': period for comma, kept as 'As (ii). but'
- `en-01.tex`, Paragraph after Definition 4.2: 'a section of $X$ over $Y$ passing through $y$': $y$ for $x$
- `en-02.tex`, 4.4: 'the separably closed extension $\omega$ of $k$': $\omega$ for $\Omega$
- `en-02.tex`, Proposition 4.6: fiber functor '$f \mapsto F_x$' for '$F \mapsto F_x$'
- `en-02.tex`, Corollary 4.8: $\bar{X} = \Spec O_{X, x}$ for $\Spec O_{X, \xi}$
- `en-02.tex`, 5.1, before Theorem 5.2: $\fprod{X'}{Y'}{Y} \to Y'$: $X'$ for $X$
- `en-02.tex`, 5.4: stray commas in $X_{y} \otimes_{k(y),} k(\bar{y}),$
- `en-02.tex`, Proposition 5.5: 'y a point of $Y$': y outside math mode
- `en-02.tex`, Proposition 5.5, displayed formula: index $X_{y}\otimes_{k(y)} (\bar{y})$ for $X_{y}\otimes_{k(y)} k(\bar{y})$
- `en-02.tex`, Proposition 5.5: base change $y'\to Y$ for $Y'\to Y$
- `en-02.tex`, after Proposition 5.5: stray period in 'independent of 5.2. and of'
- `en-02.tex`, Section 6, first paragraph: '$I \in \Ob X_{\text{ét}}$': $I$ for $U$
- `en-02.tex`, proof of 6.1: $X_{\text{ét}/F'}$: $F'$ for $F$
- `en-02.tex`, proof of 6.3: $G$ for $F$ in '$G \to i_{\ast} i^{\ast} G$', 'the hypothesis made on $G$' and '$i^{\ast} (G) \to i^{\ast} (i_{\ast} i^{\ast} (G))$'
- `en-02.tex`, 6.5: 'the description IV 3.3' is linked to \hyperref[VIII.def3.3] (Exp. VIII) instead of IV 3.3; key kept
- `en-02.tex`, 6.5: '$u$ a homomorphism from $F'$ to $i^{\ast} j_{\ast} (F')$': $F'$ for $F''$ in $j_{\ast}(F'')$
- `en-02.tex`, 6.6: missing comma in $H^q (ℰ_{\complement U} F)$
- `en-02.tex`, 6.6: '$ℋ^{q}_Y = R^{q_{y}!}$', garbled, presumably for $R^q i^{!}$
- `en-02.tex`, 7.1: 'a strictly local $x$-scheme $\bar{X}(\xi)$': probably $x$ for $X$
- `en-03.tex`, 7.8, first paragraph: $E$ for $ℰ$ in 'the topos $E$', in $\sheaf{\Pt}(E)$ and at the start of the next paragraph
- `en-03.tex`, 7.8, display defining a fiber functor: $\varphi = ℰ \to (\Ens)$: '=' for ':'
- `en-03.tex`, Proof of 7.9 a), 'When $\varphi$ is of the form $\Ee_{\xi}$': $\Ee_{\xi}$ for $\Ee_{\xi'}$
- `en-03.tex`, Proof of 7.9 a), display $\Hom_X(\bar{X}(\xi'), X_i) \simeq \varinjlim_j \Hom_X(X_j, X_i)$: $X_j$ for $X'_j$
- `en-03.tex`, 7.9.1, display after 'by remarking that': $\Hom(\varinjlim_{C_{\varphi}} \check{Y},)$: second argument $\varphi$ missing and $C_{\varphi}$ for $C_{/\varphi}$; $\varphi(\check{Y})$ for $\varphi(\widetilde{Y})$ at the end
- `en-03.tex`, 7.9.2: $\xi \in (Y)$ for $\xi \in \varphi(Y)$; the fiber functor of $ℰ_{/Y}$ is first called $\varphi$, then $\psi$
- `en-03.tex`, 7.9.3, parenthesis after the map $\varphi_0$: 'for $u \in \Uu(X)$': $u$ for $U$
- `en-03.tex`, 7.9.3, display after 'i.e.': $\varphi(U) = ∅ \Leftrightarrow x \in U$: '= ∅' for '\neq ∅'
- `en-03.tex`, 7.9.3, 'if $(X', \xi) \in \Ob X_{\text{ét}}$': $\Ob X_{\text{ét}}$ for $\Ob C_{/\varphi}$
- `en-03.tex`, 7.9.3, last display: $\varinjlim_{C_{\varphi}}$: $C_{\varphi}$ for $C_{/\varphi}$
- `en-03.tex`, Proposition 8.1, display: $H^{\ast}(X,F)$ for $H^{\ast}(Y,F)$ as abutment
- `en-03.tex`, Proof of Lemma 8.2: $A^{\ast}_{y}$ for $A^{\ast}_{\bar{y}}$
- `en-03.tex`, End of proof of 8.1, display $H^q(Y,A^n\otimes F)\simeq \ldots$: $\Longrightarrow$, presumably for '='
- `en-03.tex`, Proof of Corollary 8.6, first sentence: separable closure '$k(y)=k(\bar{y})$' for $\bar{k(y)}=k(\bar{y})$
- `en-03.tex`, Proof of Proposition 9.1, 'for two sheaves $F$, $G$ on $Y$': on $Y$ for on $X$
- `en-03.tex`, Proof of Proposition 9.1 (after Lemma 9.3): stray period in 'by virtue of 9.3.'
- `en-03.tex`, 9.4.1: 'has a section over $Y'=X'$' for over $Y=X'$

<!-- notes -->
