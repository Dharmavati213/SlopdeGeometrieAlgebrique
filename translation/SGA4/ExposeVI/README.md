# SGA 4, VI

Finiteness conditions. Fibered topoi and sites. Applications to questions of passage to the limit. By A. Grothendieck and J.-L. Verdier.

French source (local only): `source/SGA4/SGA4_orig/tree/SGA4-HEAD-71766d9/06/06.tex`, body lines 51–7364 (heading lines 44–49), Orgogozo's recomposition at commit `71766d9`.

Build: `make -C translation/SGA4/ExposeVI` → `SGA4-VI.pdf`.

| Fragment | French lines | Translated and checked | Review 1 | Review 2 |
| --- | --- | --- | --- | --- |
| `en-01.tex` | 51–677 | yes | clean | — |
| `en-02.tex` | 678–1197 | yes | clean | — |
| `en-03.tex` | 1198–1736 | yes | 1 fixed | — |
| `en-04.tex` | 1737–2418 | yes | clean | — |
| `en-05.tex` | 2419–2936 | yes | clean | — |
| `en-06.tex` | 2937–3416 | yes | clean | — |
| `en-07.tex` | 3417–4230 | yes | clean | — |
| `en-08.tex` | 4231–4582 | yes | clean | — |
| `en-09.tex` | 4583–5251 | yes | clean | — |
| `en-10.tex` | 5252–5856 | yes | clean | — |
| `en-11.tex` | 5857–6444 | yes | clean | — |
| `en-12.tex` | 6445–6915 | yes | clean | — |
| `en-13.tex` | 6916–7364 | yes | clean | — |

"Translated and checked": the translator ran the structural checker (`tools/check_chunk.py`) and compiled the fragment. Reviews compare the English with the French sentence by sentence; the count is the number of meaning-level problems (omissions, mistranslations, altered formulas, wrong `\sisi` branch) found and fixed. Scholarly proofreading remains outstanding.

## Misprints of the French kept as printed

Places where the corrected French reading is itself wrong. The English keeps the printed text and marks the line with a `% source misprint:` comment. The list is the reviewer's, who compared the English with the French; it has not been verified further, and some entries may be misreadings.

- `en-01.tex`, Introduction, second-to-last paragraph, first line: semicolon for comma after 'En deuxième lieu' ('In the second place; we develop')
- `en-01.tex`, Introduction, second-to-last paragraph: '§§ 7.8' for '§§ 7, 8'
- `en-01.tex`, Introduction, last paragraph: 'elle présente d'ailleurs dans ce des phénomènes': 'cas' missing after 'ce' ('presents in this some ... phenomena')
- `en-01.tex`, proof of 1.2, before 'Since these factor': garbled sentence 'il résulte de nouveau une famille épimorphismes correspondants ... forment une famille épimorphique' (words missing), translated word for word
- `en-01.tex`, proof of 1.4, necessity: '\amalg_{j=J}' for '\amalg_{j\in J}' (twice)
- `en-01.tex`, proof of 1.4, quasi-compactness of X_i: '$Y_j \amalg {X'}_i \to X_j \amalg {X'}_i = X$': X_j for X_i
- `en-01.tex`, Remark 1.5.1: induced topos '$E_{/X'}$' for '$E_{/X}$'
- `en-01.tex`, Proposition 1.8 (ii): '$f': X'= \fprod{X}{Y'}{Y} \to$': target Y' of f' missing
- `en-01.tex`, Proposition 1.8 (iii): '$g : Y \to Z$ and $Y \to Z$': morphism repeated
- `en-01.tex`, proof of 1.8, after diagram (*): second '$\Delta_{Y/Z}$ is quasi-compact' for '$\Delta_{X/Y}$ is quasi-compact'
- `en-01.tex`, proof of 1.8, after diagram (**): '$\Gamma_F$' for '$\Gamma_f$'
- `en-01.tex`, proof of 1.8 (iii): the clause 'et que la conclusion $f$ quasi-séparé signifie que $\Delta_{X/Y}$ est quasi-compact' is printed twice
- `en-01.tex`, Remark 1.9.1, first line: 'une partie de ob' (ob without E)
- `en-01.tex`, Remark 1.9.1, end: stray period: '1.8 and 1.8.1. are valid'
- `en-01.tex`, 1.9.3, first line: 'd'un topos ob $E$': stray 'ob'
- `en-01.tex`, proof of 1.10 (ii), end: '$\fprod{X_i}{S}{Y_i}$': S for S_α
- `en-01.tex`, proof of 1.11: 'the diagram 1.8 $(\ast)$' for 1.8 $(\ast\ast)$ (Γ_{f_i}, pr_2 and f_i ×_Z id_Y are maps of (**))
- `en-01.tex`, proof of 1.14, quasi-separated case: 'prouvons que $f$ est quasi-compact' for '$g$'
- `en-01.tex`, proof of 1.14, quasi-separated case: '(1.8 (iii))' for '(1.8 (iv))'
- `en-01.tex`, Corollary 1.15: '$I \in U$' for '$I \in 𝒰$'
- `en-01.tex`, proof of 1.18, necessity: 'les $Y \in \ob C$' for '$X \in \ob C$'
- `en-01.tex`, proof of 1.18, sufficiency: 'tout morphisme $Z'\to Y$' for '$Z \to Y$'
- `en-01.tex`, Remark 1.20.1: '$X$ soit quasi-compact-séparé' ('quasi-compact-separated'), presumably for 'quasi-séparé'
- `en-02.tex`, Proof of 1.23 (i), Necessity, display for Ker(f, g): index j \geq l for j \geq i
- `en-02.tex`, Proof of 1.23 (ii), last sentence: composition with the Y_j -> X for the X_alpha -> X
- `en-02.tex`, Proof of 1.24, after the display C ⊂ E_coh ⊂ E_PF: composite inclusion written C ⊃ E_PF for C ⊂ E_PF
- `en-02.tex`, Proof of 1.24.2 b): coker(R_i ⇉ X_0) = X_i for X'_i; 'with X_i coherent' for X_1; 'whence X_i ≃ Coker(X_1 ⇉ X_0)' for X'_i
- `en-02.tex`, Corollary 1.25, display: Ind(c) for Ind(C)
- `en-02.tex`, Exercise 1.28, definition of R_n: comma for ∩ between pr_12^{-1}(R_{n-1}) and pr_23^{-1}(R_{n-1})
- `en-02.tex`, Exercise 1.28 f): garbled formula '$(\Ens) p_1(\bar{k}):p_2(\bar{k}): X_1(\bar{k}) ⇉ X_0(\bar{k})$' ((Ens) inside the math, colons for commas); final parenthesis '(One should take care ...' never closed
- `en-02.tex`, 1.32, last paragraph: 'every object X of E over a quasi-separated object X of E': same letter X for both objects
- `en-02.tex`, Example 1.33, first paragraph: unmatched closing parenthesis after 'with H finite.)'
- `en-03.tex`, Corollary 2.1.1, statement: '$E : C^{\sim}$' (colon) for '$E = C^{\sim}$'
- `en-03.tex`, Proof of 2.1.1, first paragraph: '$Z_j \to Y$' for '$Z_j \to X$'
- `en-03.tex`, Proof of 2.1.2, paragraph after Lemma 2.1.3: 'with $G$' printed twice
- `en-03.tex`, Proof of 2.2, (i) => (ii): 'hence $X$ is quasi-separated by virtue of 1.14 (ii)': $X$ for $X \times Y$
- `en-03.tex`, 2.4.1: '$E_{\epsilon(X)}$' for '$E_{/\epsilon(X)}$'
- `en-03.tex`, 2.4.2: 'a family $(X_i)_{i \in I}$ of objects of $X$': $X$ for $E$
- `en-03.tex`, 2.4.7, first sentence: closing parenthesis missing after '(resp. quasi-separated'
- `en-03.tex`, Proof of 2.5: 'via 2.2 i bis)': opening parenthesis missing
- `en-03.tex`, Proof of 2.8: '$X_i = \fprod{X}{X_i}{Y}$' for '$\fprod{X}{Y_i}{Y}$'
- `en-03.tex`, Definition 2.11: unbalanced parentheses: '(or what amounts to the same (1.32)) prenoetherian and quasi-separated)'
- `en-03.tex`, 2.12: '$E_{X_i}$' for '$E_{/X_i}$'
- `en-03.tex`, 2.12: reference '(2.11 (i))' for '(2.10 (i))' (hyperref key VI.def2.11 kept)
- `en-04.tex`, Example 2.15 (i): unbalanced parenthesis: '(i.e. every open set of X is quasi-compact), i.e. every increasing sequence ... is stationary);' kept as printed
- `en-04.tex`, Exercise 2.16, introduction: 'the induced topos $E_{/X}$' for $E_{/X'}$
- `en-04.tex`, Exercise 2.16 b): structure morphism named $p_U$ but defined by '$P_U(u, g) = g\cdot u$'
- `en-04.tex`, Exercise 2.17 d): parentheses '(\ie (b)) where the objects of C are not all coherent)' kept as printed
- `en-04.tex`, Exercise 2.17 d): '$p_i^2 = \id_{T_i}$' (from $u_i v_i = \id_X$ one gets $p_i^2 = p_i$)
- `en-04.tex`, Exercise 2.17 e): '$f$, $g : Y \rightrightarrows Y$' (presumably $Y \rightrightarrows Z$); the morphisms $u_i$ used in $fu_i = gu_i$ are not introduced
- `en-04.tex`, Exercise 2.17 f): 'the example given in d)' presumably for e) (the objects $Y$, $Z$, $T_i$ are those of e))
- `en-04.tex`, Exercise 2.18 b): '$X(i) = \displaystyle{\mathop{\Sup}_{i \in I}} X_i .)$' (presumably $X(j) = \Sup_{i \in j} X_i$, $j \in J$); closing '.)' inside the formula
- `en-04.tex`, Exercise 2.18 d): the parenthesis opened at '(In particular' is never closed
- `en-04.tex`, proof of Proposition 3.2: 'by virtue of a)': 3.2 has no item a) (presumably the first case)
- `en-04.tex`, Proposition 3.5 (ii): localization morphism '${E'}_{/Y'} \to {E'}_{/f^{\ast}(Y)}$ deduced from $Y$' (presumably from $v$)
- `en-04.tex`, Proposition 3.5 (ii ter): '$v_{i'} : X'_{i'} \to f(X_i)$' for $f^{\ast}(X_i)$; '$E'_{/{X'}_{i'}} \to E_{/X}$ defined by $v_i$' for $E_{/X_i}$ and $v_{i'}$
- `en-04.tex`, proof of Corollary 3.6: 'the implication (i bis) => (i) of 3.4' (\hyperref[VI.prop3.4]) for 3.5
- `en-04.tex`, Exercise 3.11 d): '(made explicit in C))' for c); 'induced by $F^{\ast}$' for $f^{\ast}$
- `en-04.tex`, Exercise 3.12 c): '2,17 g)' for 2.17 g)
- `en-05.tex`, 4.1, first display: '$E'' = E_{/U}$': the closed subtopos $E''$ is written with the same notation as the open subtopos $E' = E_{/U}$
- `en-05.tex`, Proof of 4.2.1, second sentence: 'identifiant (par $i_{\ast}$) $E'$ à la sous-catégorie pleine de $E$' with $E'$ for $E''$
- `en-05.tex`, Proof of 4.2.1, second sentence: 'les sous-objets sans $E'$ de l'objet $Z$ de $E''$': 'sans $E'$' (without $E'$) for 'dans $E''$' (in $E''$); translated as printed ('without $E'$')
- `en-05.tex`, Proof of 4.2.1, last sentence: 'celle annoncée dans 3.14.1': there is no 3.14.1 in Exposé VI; probably 4.2.1 (old numbering)
- `en-05.tex`, Proof of 4.3 a): 'en vertu de 3.14': there is no 3.14 in Exposé VI; probably 4.2 (old numbering)
- `en-05.tex`, Proof of 4.4, first paragraph: 'Lorsqu'on suppose $Y$ quasi-compact' for '$U$ quasi-compact' (the first of the two hypotheses of 4.4)
- `en-05.tex`, Proof of 4.4, first paragraph: closing parenthesis set inside the math: 'la quasi-compacité de $U)$'; kept
- `en-05.tex`, Proof of 4.6 b), quasi-separated case: '(sachant qu'il en est ainsi dans $E''$)' with $E''$ for $E$
- `en-05.tex`, Remark 4.6.1: the quasi-compact subobjects are called $U_{\alpha}$ but then indexed by $i$: '$E''_i$ complémentaire des $E_{/U_i}$'
- `en-05.tex`, 4.9.3, first paragraph: 'on conclut par 3.4.5': there is no 3.4.5 in Exposé VI; probably 2.4.5 (the criterion used in the proof of 4.6 b))
- `en-05.tex`, (4.9.4): 'G : {E''}^{0} \to \Pro({E'}^{0})' for '\Pro(E')^{0}' (the sheaf takes values in $\Pro(E')^{0}$, as stated just before)
- `en-05.tex`, 4.9.3, after (4.9.7): unbalanced closing parenthesis in '(II 6.2.1))'
- `en-05.tex`, 4.9.3, before (4.9.8): 'on prend $C = E'_{\coh}$' for '$C = E''_{\coh}$' ($C$ is a subcategory of $E''$; cf. (4.9.8))
- `en-05.tex`, 4.9.10: 'un foncteur $G_C : G^{0} \to P$' for '$G_C : C^{0} \to P$'
- `en-06.tex`, 4.12 a), display: $Y = (Y', Y'', v : Y''\to f(y'))$: $f(y')$ for $f(Y')$ (and the arrow named $v$ like the morphism $v = (v', v'')$)
- `en-06.tex`, 4.12 c), first sentence: 'pour tout objet $X''$ de $F''$': $F''$ for $E''$
- `en-06.tex`, 4.12 c): 'avec $X''_{\alpha} \in \Ob E'_{\coh}$': $X''_{\alpha}$ for $X'_{\alpha}$; 'un morphisme d'un $({X'}_i, u_i)$': index $i$ for $\alpha$
- `en-06.tex`, 4.12 c), diagram $(*)$: $f(x'_{\alpha})$ for $f(X'_{\alpha})$ and $f'(v'_\alpha)$ for $f(v'_\alpha)$
- `en-06.tex`, 4.12 c), condition (iv bis): '$X''\in \Ob E'_{\coh}$' for $E''_{\coh}$; 'une flèche $v : Y'\to X'$' without '$Y'$ coherent'; 'à travers $f(v') : f(X') \to f(X')$' for $f(v) : f(Y') \to f(X')$
- `en-06.tex`, 4.12 d): sentence garbled as printed: 'la famille des $f(X'_{0})\to f(X')$, avec $f(X'_0)_P \to f(X')_P$ soit surjective' (presumably: the family of the $f(X'_0)_p \to f(X')_p$ is surjective); $P$ for $p$; later 'pour tout $X'\in \Ob E$': $E$ for $E'$
- `en-06.tex`, 4.12 e): 'les foncteurs composés $h : X'\to f(X')_P$': $P$ for $p$
- `en-06.tex`, proof of Lemma 4.12.1: 'suffisance' and 'nécessité' are interchanged with respect to the statement (the first argument proves that the condition is necessary)
- `en-06.tex`, 4.12 f): '$X'\to \Hom(X', f(X'))$' for $\Hom(X'', f(X'))$; '$\Pro(X'_{PF})$' for $\Pro(E'_{PF})$
- `en-06.tex`, Remark 4.13: 'à valeurs dans $\Pro(E'')^{0}$' for $\Pro(E')^{0}$
- `en-06.tex`, after Remark 4.13, first paragraph: 'le foncteur $g \mapsto \alpha \circ g'$': $g'$ for $g$; 'dans $\Hom E'_{\coh}$ et dans $E'$': stray $\Hom$
- `en-06.tex`, (4.13.2): $\varphi : {E'}^0_{\coh} \to \Pro(E'_{\coh})^0$: ${E'}^0_{\coh}$ for ${E''}^0_{\coh}$ (a sheaf on $E''_{\coh}$)
- `en-06.tex`, after Remark 4.13, before (4.13.3): 'la sous-catégorie pleine de $E'_{\coh} = \Hom(E'_{\coh}, (\Ens))$': $E'_{\coh}$ for the functor category $\Ev{\coh}$ of (4.13.1)
- `en-06.tex`, after Corollary 4.14: 'si dans $P$ les $\varinjlim$ finies sont représentables': $\varinjlim$ for $\varprojlim$ (left exactness)
- `en-06.tex`, proof of 5.1-5.3: '$(X \in \ob C)$' and 'tout objet $X$ de $C$': $C$ for $E_{\text{cohalg}}$
- `en-06.tex`, proof of Lemma 5.4: 'famille couvrante finie par des objets de $C^{\bigdot}$': $C^{\bigdot}$ for $C$; in the final chain '$= \varinjlim_i C^{\bigdot}(\mathfrak{X}, F_i)) = 0$': $H^q$ missing and parenthesis unbalanced
- `en-06.tex`, Corollary 5.5: 'les foncteurs $H^q_{\Phi} (E, -)$ et $H^q_{\Phi}$': the second is presumably $ℋ^q_{\Phi}$ (as in the proof)
- `en-06.tex`, Definition 5.6: equation tagged (5.5.1) (label VI.eq5.5.1) inside Definition 5.6; '$\cdots L_1$' without arrow
- `en-06.tex`, proof of Proposition 5.7: '$\Eext^{i}_A(G, F) : \Hh^{i} (\Hhom_A(L., F))$': ':' for '\simeq'
- `en-06.tex`, Corollary 5.10: '$G$ un $A$-Module de $q$-présentation finie' but the condition reads $\dfrac{i(i-1)}{2} \leq r - 1$ ($q$ / $r$)
- `en-07.tex`, 6.0, third paragraph: 'Soit $f : \xi \to n$': $n$ for $\eta$
- `en-07.tex`, 6.1.1: 'deux objets $X$ et $Y$ de $F_{\xi}$': $F_{\xi}$ for $\Ff_{\xi}$
- `en-07.tex`, 6.1.2, first sentence: 'Un objet de $Y$ au-dessus de $\eta$' for 'Un objet $Y$ de $\Ff$ au-dessus de $\eta$'; rendered 'An object of $Y$'
- `en-07.tex`, (6.1.2.2): $C_{gh, f}$ on the right-hand side for $C_{gf, h}$ (with $C_{f,g} : f^{\ast}g^{\ast} \to (gf)^{\ast}$ of 6.1.2.1, $C_{gh,f}$ is not even defined)
- `en-07.tex`, 6.1.3: $C_{f, g} : f^{\ast} g^{\ast} \to (fg)^{\ast}$: $(fg)^{\ast}$ for $(gf)^{\ast}$ as in 6.1.2.1
- `en-07.tex`, 6.4.0: 'tout $\xi \in \ob$': argument of $\ob$ missing ($\ob(\Ee)$)
- `en-07.tex`, Proposition 6.5 c), the resp. diagram: '$t\in S)$' for '$t'\in S)$'
- `en-07.tex`, Proposition 6.5 e): parenthesis opened at '(adjoint à gauche au foncteur $Q^{\ast}$ (I 5.1)' never closed
- `en-07.tex`, argument after Proposition 6.9: '$\Hom_{\Cart/\Ee} (C \Ee, \Ff)$': $C \Ee$ for $C \times \Ee$
- `en-07.tex`, 6.10: '$\Hhom_{\Cart/} (\Ee, \Ff)$': $\Hhom_{\Cart/}$ for $\Hhom_{\Cart/\Ee}$
- `en-07.tex`, 6.11, diagram: the vertical arrow $f^{\ast}$ goes from $\Ff_{\xi}$ to $\Ff_{\eta}$ (with $v_{\xi}$ horizontal, $v_{\eta}$ diagonal), against $f^{\ast} : \Ff_{\eta} \to \Ff_{\xi}$ in the same sentence: the indices $\xi$, $\eta$ are swapped
- `en-07.tex`, 7.1.3: 'propriété 6.2.2.2' for 6.1.2.2
- `en-07.tex`, 7.1.6: 'Comme $f^{\ast} : G \to F$ est un $I$-foncteur': $f^{\ast}$ for $m^{\ast}$
- `en-07.tex`, 7.1.7, first paragraph: the clause 'et, d'autre part, l'ensemble des $I^0$-foncteurs de $F'$ dans $G'$ qui, fibre par fibre, sont exacts et commutent aux limites inductives' is printed twice; translated twice
- `en-07.tex`, 7.1.8, composition map: '$\Homtop_{/I} (G, F)$' for '$\Homtop_{/I} (G, H)$'
- `en-07.tex`, 7.1.8, after the composition functor: 'au cas des $U$-topos fibrés': $U$ for $𝒰$
- `en-07.tex`, 7.1.8, last sentence: 'un $𝒰$-topos fibré sur $I$ « n'est autre » qu'un morphisme de $𝒰$-topos' where 'qu'un $𝒰$-topos' is meant
- `en-07.tex`, 7.1.9: 'notées $p'_j : F'_j \to J^{\circ}$': lower-case $j$ for $J$
- `en-07.tex`, 7.1.9.2: '$\Hhom_{J^{\circ}}(F'_{J^{\circ}},G_{J^{\circ}})$': $G_{J^{\circ}}$ for $G'_{J^{\circ}}$
- `en-08.tex`, 7.2.2, before (7.2.2.1): \Ccont_I (D, C) for \Cont_I (D, C) as the subset of objects of \Hom_I (D, C)
- `en-08.tex`, 7.2.4, first sentence: "catégories fibrées" (fibered categories), presumably for "catégories fibres" (fiber categories)
- `en-08.tex`, 7.2.4, second sentence: "aussi suffisante" (also sufficient), presumably for "aussi nécessaire" (also necessary)
- `en-08.tex`, 7.2.5, functor (Top/I) -> (Site/I): U for 𝒰 in \text{-}U\text{-}\Site_{/I}
- `en-08.tex`, 7.2.6, first sentence: f^* : C_i \to C_{i} for C_j \to C_i
- `en-08.tex`, (7.2.6.5): (bg) for (b_g)
- `en-08.tex`, (7.2.6.7) and the following sentence: \epsilon_{c/I} for \epsilon_{C/I} (twice)
- `en-08.tex`, (7.3.1.4): F1(E) for \text{Fl}(E) (twice)
- `en-08.tex`, 7.3.1, after (7.3.1.4): "topos fibrés" (fibered topoi), presumably for "topos fibres" (fiber topoi)
- `en-08.tex`, 7.3.2, after (7.3.2.5): missing I in \epsilon_C \circ \phi : \to C^{\sim}
- `en-09.tex`, Definition 7.4.1: '$i \in \ob$ \emph{(I) (III 3.6)}': the (I) of ob(I) printed outside the formula
- `en-09.tex`, 7.4.2.1, second sentence: 'T 3' lacks its closing parenthesis (after 'T 1), T 2),')
- `en-09.tex`, Proof of Lemma 7.4.2.2, i) => ii): 'm and n n : Y \rightrightarrows \alpha_{i!}(R)': n doubled
- `en-09.tex`, Proof of Lemma 7.4.2.2, i) => ii), end: arrows of the covering family labelled V_\delta, then written v_\delta
- `en-09.tex`, Remark 7.4.3 4): \alpha_i = (\alpha^{\ast}_i, \alpha^{i\ast}): \alpha^{i\ast} for \alpha_{i\ast}
- `en-09.tex`, Proof of Prop. 7.4.4: 'Comme les cribles couvrants X (7.4.2.1)),': the sentence has no verb (presumably 'the sieves R' cover X') and an unmatched closing parenthesis
- `en-09.tex`, 7.4.5, diagram (7.4.5.1): lower left vertex C_j for C^{\sim}_j
- `en-09.tex`, 7.4.5, after (7.4.5.4): 'f_* \alpha^*_i F(Y) - F(\alpha_{i!} f^*(Y)))': '-' for '=' and one closing parenthesis too many
- `en-09.tex`, 7.4.6, display: F1(I) for Fl(I)
- `en-09.tex`, Proof of Prop. 7.4.7, first sentence: \Hom_{I°}(I°, (C^{\sim})') for \Hhom_{I°}(I°, (C^{\sim/I})')
- `en-09.tex`, Proof of Prop. 7.4.7: canonical cartesian morphism printed f(Y) -> Y for f^*Y -> Y
- `en-09.tex`, Proof of Prop. 7.4.7, display: f_*(p(X))(Y) for f_*\sigma(p(X))(Y)
- `en-09.tex`, Proof of Prop. 7.4.7: map printed \sigma(p(X))(Y) -> \sigma(p(X))(X) for \sigma(p(Y))(Y) -> \sigma(p(X))(X)
- `en-09.tex`, 7.4.9, last sentence: m_* : Top(C) -> Top(F) for Top(D)
- `en-09.tex`, Proof of Prop. 7.4.10: (m^{\sim/i})^* for (m^{\sim/I})^*
- `en-09.tex`, Proof of Prop. 7.4.10, (7.4.10.1): m^*_i f_* -> f^* m^*_j: f_* for f^* in the source term
- `en-09.tex`, Proof of Prop. 7.4.10, (7.4.10.3): first term m^*_j f^* for m^*_j f_*
- `en-09.tex`, Proof of Prop. 7.4.10, after (7.4.10.3): unmatched parentheses: '(7.4.10.1))' and 'le morphisme (3 est'
- `en-09.tex`, Proof of Prop. 7.4.10, before (7.4.10.5): \Hhom_{I°}(I° (D^{\sim/I})'): comma missing
- `en-09.tex`, Proof of Prop. 7.4.10, after (7.4.10.5): '(7.4.5.8))' unmatched parenthesis; '\sigma(i = m^*_i(\tau(i))' for '\sigma(i) = ...'
- `en-09.tex`, Proof of Lemma 7.4.12: '\alpha_{i! (X)} est le section j -> f^*_i(X)': \alpha_{i!(X)} for \alpha_{i!}(X), f^*_i for f^*_j
- `en-09.tex`, 7.4.13.3: covering sieve R -> X 'of C_i/X' for D_i/X
- `en-09.tex`, 7.4.13.4, first display: 'f^* mj' for f^* m_j
- `en-09.tex`, 7.4.13.5: \Hhom_{I°}(I°, D) for \Hhom_{I°}(I°, D')
- `en-09.tex`, 7.4.13.6: m/i : D_{/e_i} -> D_{m(e_i)} for C_{/m(e_i)}; the same functor is later written m_{/i}
- `en-09.tex`, 7.4.13.7, diagram: lower right vertex C for C^{\sim}
- `en-09.tex`, 7.4.13.7: 'les foncteurs \alpha^*_i, m^\sim et \alpha^*_i': \alpha^*_i listed twice (presumably \alpha_{i!} once)
- `en-10.tex`, 8.1.2, first paragraph: hypothesis names the morphism $m_I$, then $m_1$; '$\gamma : m_{1} \xrightarrow{\sim} m_{\circ} (n \times \id_I)$' has $m_{\circ}$ for $m \circ$
- `en-10.tex`, 8.1.2, diagram (8.1.2.1): vertical arrow labelled $m\times \id_I$ for $n\times \id_I$ and diagonal arrow labelled $m_1$ for $m$
- `en-10.tex`, 8.1.2, formula (8.1.2.2): '$\gamma \circ m (n \times \id) = \gamma'$': $n$ for $\eta$
- `en-10.tex`, 8.1.3: '$\underleftarrow{F} \times {i}$': ${i}$ for $\{i\}$
- `en-10.tex`, 8.1.4, last formula: the isomorphism is called $n$ in the text but $\eta$ in '$\gamma \circ \mu (\eta \times \id) = \gamma'$'
- `en-10.tex`, 8.1.5: '$\mu' : \underleftarrow{F} \times I' \to F$': target $F$ for $F_{\phi}$
- `en-10.tex`, 8.1.6, first sentence: '$U$-topos' for '$𝒰$-topos'
- `en-10.tex`, 8.1.6, formula (8.1.6.5): '$\Pi : F \to \varinjlim_{I^{\circ}}$': $F$ missing after the limit
- `en-10.tex`, Proof of 8.1.7: 'de 6.3 que le foncteur 8.1.6.4 est une equivalence': reference 8.1.6.4 for 8.1.6.3 (key VI.eq8.1.6.4 kept)
- `en-10.tex`, Lemma 8.2.2 iv): '$F_j \xrightarrow{\alpha_{i!}} F$': $F_j$ for $F_i$
- `en-10.tex`, Proof of 8.2.2: '$D^{\simeq}$' for '$D^{\sim}$'
- `en-10.tex`, Proof of 8.2.2: '$f/\alpha_{i!} (e_i)$' for '$F/\alpha_{i!} (e_i)$'
- `en-10.tex`, Proof of 8.2.2, general case: '$\pr_{1^{\circ}}(n\pi, p)^{\sim/I} = n'$': $\pr_{1^{\circ}}$ for $\pr_1 \circ$
- `en-10.tex`, Theorem 8.2.3 2): '$\mu : \underrightarrow{F}^{\sim} \times I \to F^{\sim}/I$': $F^{\sim}/I$ for $F^{\sim/I}$
- `en-10.tex`, 8.2.8, first display: '$\mu \limtop{I} F_i \times I \to F$': colon missing after $\mu$
- `en-10.tex`, 8.2.12 (proof of 8.2.9): 'l'equivalence $F' \simeq \Hhom_{I^{\circ}}(I^{\circ},F)$' for '$F^{\sim} \simeq \Hhom_{I^{\circ}}(I^{\circ},F')$'
- `en-11.tex`, 8.3.1, 8.3.3 2), 8.3.5: '(PTO)' with a letter O for '(PT0)'
- `en-11.tex`, 8.3.1: '$(f^{\ast}(Y_{\ast}) \to f^{\ast}(Y))_{\alpha \in A}$': $Y_{\ast}$ for $Y_{\alpha}$
- `en-11.tex`, 8.3.2: '$\phi_{\alpha} : \pi(X_{\alpha} \simeq Y_{\alpha})$': parenthesis misplaced
- `en-11.tex`, proof of 8.3.4, first diagram: $\pi(u)$ for $\pi(n)$
- `en-11.tex`, proof of 8.3.4, third diagram: $\pi(u')$ for $\pi(n')$, $\pi(m')$ for $\pi(m'')$
- `en-11.tex`, 8.3.5, first paragraph: 'comme dans la démonstration de 8.3.3' for 8.3.4
- `en-11.tex`, 8.3.5, displayed assertion: '$(\pi(Z) \times_{\pi(Y)} \pi(Y) \to \pi(Z)_{\alpha \in A}$' for '$(\pi(Z) \times_{\pi(Y)} \pi(Y_{\alpha}) \to \pi(Z))_{\alpha \in A}$', and '$\Cov((Z))$' for '$\Cov(\pi(Z))$'
- `en-11.tex`, 8.3.5, second paragraph: 'commutent aux produits fibrés (8.3.3)' for (8.3.4); 'pour tout $i$ ob $I$' for '$i \in \ob I$'
- `en-11.tex`, 8.3.7: '$Z_{\alpha}$ un objet de $F_i$' for $F_{i_{\alpha}}$; '$\phi$' for '$\phi_{\alpha}$'
- `en-11.tex`, 8.3.8, first diagram: $f^{\ast}(Z_{\alpha\beta})$ for $f^{\ast}_{\alpha}(Z_{\alpha\beta})$ (newly marked in review)
- `en-11.tex`, 8.3.8, second diagram: $\pi(f^{\ast}_{\alpha}(m_{\alpha\beta}))$ for $\pi(f^{\ast}_{\alpha}(n_{\alpha\beta}))$; $\pi(S_\alpha)^{-1}$ for $\pi(s_\alpha)^{-1}$
- `en-11.tex`, 8.3.8, last sentence: '$f^{\ast}(n_{\alpha})$' and '$f^{\ast}(Z_{\alpha})$' for $f^{\ast}_{\alpha}(n_{\alpha\beta})$ and $f^{\ast}_{\alpha}(Z_{\alpha})$
- `en-11.tex`, 8.3.10: '$(Y_{\alpha} \to Y) \alpha \in A$' (index not a subscript); '$\Cov(k^{\ast}(Y_{\alpha}))$' for '$\Cov(k^{\ast}(Y))$'
- `en-11.tex`, proof of 8.3.11, (8.3.11.1): double period after $X$
- `en-11.tex`, proof of 8.3.11, after (8.3.11.1): '$f^{\ast}(X') \simeq Y_2$' for $f^{\ast}(X) \simeq Y_2$; '$f^{\ast}(m) : Y_2 \to Y_3$' for $Y_3 \to Y_2$
- `en-11.tex`, proof of 8.3.11, last paragraph: '$\id_{f'^{\ast}(f'^{\ast}(X'))}$' for $\id_{f'^{\ast}(f^{\ast}(X'))}$; '$\ell^{\ast} = ff'$' for $\ell = ff'$; one sentence partly repeated
- `en-11.tex`, 8.3.12: '$(Z_{\alpha\beta} \to Z)$' for $Z_{\alpha}$; '$\Phi_{\alpha}$' for '$\phi_{\alpha}$'
- `en-11.tex`, Theorem 8.3.13, end of statement: final period missing
- `en-11.tex`, proof of 8.3.13, first paragraph: '$f^{\ast} : (F_i)_{\coh} \to (F_j)_{\coh}$' for $(F_j)_{\coh} \to (F_i)_{\coh}$
- `en-11.tex`, proof of 8.3.13, last assertion: '$\limtop{ℐ}$' for $\limtop{I}$; '$(F_{\coh})^{\sim}$' for $(\underrightarrow{F}_{\coh})^{\sim}$; '$R' = \fprod{Y'}{Y'}{X'_i}$' with $X'_i$ for $X_i$
- `en-11.tex`, proof of 8.3.14: '$m^{\ast}_{\coh} = G_{\coh} \to F_{\coh}$' with '=' for ':'
- `en-11.tex`, 8.4.6: unbalanced closing parenthesis after '(8.4.3.1)'; '$\Loc_p(E$' missing its closing parenthesis
- `en-12.tex`, VI 8.5.1, after (8.5.1.2): "Le topos $F$ s'identifie à $\Hhom_{\Cart/I^{\circ}}(I^{\circ}, F')$" and "pour tout objet $M$ de $F$": $F$ for $\underleftarrow{F}$
- `en-12.tex`, VI (8.5.1.7): $F$ for $\underleftarrow{F}$ and $\Top(X)$ for $\Top(F)$; the arrow $\beta_i$ is drawn from $F_i$ to the total topos although $\beta_i : \Top(F) \to F_i$
- `en-12.tex`, VI (8.5.2.1): $\mu_{\ast}^j M_j$ for $\mu_j^{\ast} M_j$
- `en-12.tex`, VI proof of 8.5.2, definition of $t_f$ (8.5.2.6): intermediate object $\mu^{\ast}_j(f^{\ast}(M_j))$ for $\mu^{\ast}_i(f^{\ast}(M_j))$
- `en-12.tex`, VI proof of 8.5.2, definition of $d_f$: stray parenthesis in $\Hom_{F_i}(M_i), \mu_{i\ast}(N))$
- `en-12.tex`, VI proof of 8.5.2, description of $d_f$: $d_F(u_i)$ for $d_f(u_i)$
- `en-12.tex`, VI proof of 8.5.2, last display: $\Hom(\varinjlim_{I^{\circ}} \mu_{i\ast}(M_i), N))$: $\mu_{i\ast}$ for $\mu^{\ast}_i$, and an extra closing parenthesis
- `en-12.tex`, VI 8.5.3, statement: $\Hom_I^{\circ}(I^{\circ}, F')$ for $\Hom_{I^{\circ}}(I^{\circ}, F')$
- `en-12.tex`, VI proof of 8.5.3: section $i \mapsto \varinjlim_{f : j \to i} f_{\ast} M_{i}$ for $f_{\ast} M_{j}$
- `en-12.tex`, VI proof of 8.5.4: $\varinjlim_{\alpha} {M}$ for $\varinjlim_{\alpha} {M}^{\alpha}$
- `en-12.tex`, VI proof of 8.5.7, first display: stray comma in $\Hom (X, \mu_{i\ast}, \mu^{\ast}_i (M_i))$
- `en-12.tex`, VI proof of 8.5.8: closing parenthesis missing in $\underleftarrow{m}_{\ast} (N \simeq Q^{\ast}m^{\sim}_{\ast} Q_{\ast} (N)$
- `en-12.tex`, VI proof of 8.5.9: "le morphisme identique de $I$" for "de $i$"; translated as printed ("the identity morphism of $I$")
- `en-12.tex`, VI 8.6.2, first sentence: "limite projective d'un $𝒰$-topos annelé $(F_i, A_i, i \in I)$", presumably "topos fibré annelé"; translated as printed
- `en-12.tex`, VI 8.6.4, last sentence: $m : (F_i, A_i, i \in I) \to (G_i, A_i, i \in I)$: $A_i$ for (presumably) $B_i$ on the target
- `en-13.tex`, 8.7.1, first sentence; proof of 8.7.2, first paragraph: '$U$-topos fibrés annelés' / '$U$-topos fibré' with $U$ for $𝒰$
- `en-13.tex`, 8.7.1: '$m_{i\ast} : (F_i, A_i) \to (G_i, B_j)$' with $B_j$ for $B_i$
- `en-13.tex`, 8.7.1: '$(f : i \to j \in F1(I))$' with 'F1' for 'Fl'
- `en-13.tex`, Proof of 8.7.2, second paragraph: unbalanced parentheses in 'D'après (8.5.3.1)), on a, pour tout $i \in \ob (I$'
- `en-13.tex`, Proof of 8.7.2: the exact sequence '$0 \to N' \to N'' \to 0$' lacks the middle term $N$
- `en-13.tex`, Proof of 8.7.2, (b): '$m_{\ast} (N) \to m_{\ast} (N'')$' with $m_{\ast}$ for $\underleftarrow{m}_{\ast}$
- `en-13.tex`, Proof of 8.7.2, end: '$0 \to \mu_{i\ast}(N) \to \mu_{i\ast}(N') \to \mu_{i\ast}(N'') \to 0$' with $N$ and $N'$ interchanged
- `en-13.tex`, (8.7.3.1): '$R^{n} m_{\ast} Q^{\ast} (j \to M_j) \sim \ldots$' with $m_{\ast}$ for $\underleftarrow{m}_{\ast}$ and \sim for \simeq
- `en-13.tex`, (8.7.4.1), (8.7.6.2), (8.7.6.3), (8.7.9.1), proof of 8.7.5: unbalanced closing parenthesis: '\mu_{j\ast} (N))', 'f_{\ast} (M_i))', '\Ext^n_{\underrightarrow{A}}(\underleftarrow{F}), ...', '$Q^{\ast} (f : j \to i) \mapsto f^{\ast}(M_i))$'
- `en-13.tex`, (8.7.6.3): 'R^n f_{\ast} f_{\ast} (M_i)' with $f_{\ast} f_{\ast}$ for $f_{\ast} f^{\ast}$
- `en-13.tex`, Proof of 8.7.6: 'Les formules (8.7.6.1)) et ((8.7.6.2) sont ... des formules (8.7.3.1)), ((8.7.4.1) et (8.7.5.1)': doubled parentheses (\eqhyperref already prints them), and two formulas named against three (8.7.6.3 presumably omitted)
- `en-13.tex`, Proof of 8.7.7, last sentence: '$H^{n}(\mu^{\ast}_i (X, -))$' for '$H^{n}(\mu^{\ast}_i (X), -)$'
- `en-13.tex`, Remark 8.7.8: 'dans 8.6.7' for 'dans 8.7.7' (the hypothesis on $X$, resp. $F_i$, is made in 8.7.7)
- `en-13.tex`, Proof of 9.0: 'il existe $u \in \ob \Ss$ et $\ss$, $\ss' \in \Ff(U)$' with $u$ for $U$
- `en-13.tex`, After Lemma 9.1, definition of 'Q raffine P': '$P$ est la restriction de $Q$ à $J$' with $J$ for $I$
- `en-13.tex`, Lemma 9.2: 'vérifiant $\ss_q \neq \ss'_p$' for '$\ss_q \neq \ss'_q$'
- `en-13.tex`, Lemma 9.3: 'dans l'image de l'un des $(V_i)$' for 'des $Q(V_i)$'
- `en-13.tex`, Proof of 9.4, item (ii): 'l'image de $f$ sans $Q_e(V)$': 'sans' (without) for 'dans' (in); translated as printed ('without')
- `en-13.tex`, Proof of 9.4: 'vérifie $\ss_{Q'_q} \neq \ss'_{Q'_e}$' with $Q'_q$ for $Q'_e$
- `en-13.tex`, Proof of 9.4: 'en appliquant le lemme 9.3 à $Q_{e'}$' for 'à $Q'_e$'
- `en-13.tex`, After the proof of 9.4 (sequence $Q_n$ proving 9.2), item (iii): '$\ss'_{Q^n}$' for '$\ss'_{Q_n}$'
- `en-13.tex`, Corollary 9.5: 'Soit $e$ le cardinal $\sup(\quad)_{\circ}$, $\card(\text{\rm Fl } \Ss))$': $e$ for $c$ (used in (i), (ii)), and garbled formula, presumably $\sup(\aleph_{0}, \card(\Fl \Ss))$
- `en-13.tex`, Corollary 9.5: 'il existe un ensemble très dense de points de $\Ss$': the set is not named, though (i), (ii) call it $X$
- `en-13.tex`, Bibliography [1]: 'Calculus of Fraction' for 'Calculus of Fractions' (title kept as printed)

## Open doubts left by the reviewers

- `en-01.tex`: Cross-reference keys kept verbatim although they point into Exposé VI while the printed text cites another exposé: 'II \hyperref[VI.cor4.4]{4.4}' (proof of 1.2), 'II \hyperref[VI.lem4.5.1]{4.5.1}' (proof of 1.4), '\cite{6} \hyperref[VI.def6.3]{6.3}' (1.6.2), '(VII 3.3 and \hyperref[VI.prop5.7]{5.7})' (Introduction, means VII 5.7); worth listing in the exposé README.
- `en-07.tex`: Possible source misprints left unmarked because the intended reading is unclear: $b^{\ast}_f$ in 7.1.6.2 (the cocycle computation needs $b_f$ composed with $g^{\ast}$); $\Ee^{0}$ in the 6.4.0 diagram and $\varinjlim_{\mathcal{E}}$ without the circle in the formula for $u_{\xi}$; '$\to$' where '$\mapsto$' is meant in 6.11 ('$\xi \to \Ff_{\xi}$') and at the end of 7.1.9 ('morphisme $\to$ image directe'). All are kept as printed.
- `en-11.tex`: 8.4.1: printed text cites 'exercise I 8.2.8' but the recomposition's key is \hyperref[VI.subsubsec8.2.8]{8.2.8} (points to VI 8.2.8, not Exposé I); key kept verbatim, coordinator may want to retarget it.
- `en-13.tex`: 9.4 (ii): the French 'sans' (without), a one-letter misprint for 'dans' (in), is translated as printed ('without') with a misprint mark, following the convention; the English sentence reads oddly there.
- `en-13.tex`: Bibliography [4], [6]: the empty '${\rm n^{\circ}}$' became 'no.' per CONVENTIONS; the checker warns on these 2 unmatched French formulas (warning, not ERROR).

<!-- notes -->
