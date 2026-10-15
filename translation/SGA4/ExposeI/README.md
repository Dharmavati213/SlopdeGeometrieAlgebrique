# SGA 4, I

Presheaves. By A. Grothendieck and J.-L. Verdier.

French source (local only): `source/SGA4/SGA4_orig/tree/SGA4-HEAD-71766d9/01/01.tex`, body lines 42–8922 (heading lines 36–40), Orgogozo's recomposition at commit `71766d9`.

Build: `make -C translation/SGA4/ExposeI` → `SGA4-I.pdf`.

| Fragment | French lines | Translated and checked | Review 1 | Review 2 |
| --- | --- | --- | --- | --- |
| `en-01.tex` | 42–824 | yes | clean | — |
| `en-02.tex` | 825–1589 | yes | clean | — |
| `en-03.tex` | 1590–2034 | yes | clean | — |
| `en-04.tex` | 2035–2668 | yes | clean | — |
| `en-05.tex` | 2669–3408 | yes | clean | — |
| `en-06.tex` | 3409–4270 | yes | clean | — |
| `en-07.tex` | 4271–5078 | yes | clean | — |
| `en-08.tex` | 5079–5699 | yes | clean | — |
| `en-09.tex` | 5700–6348 | yes | clean | — |
| `en-10.tex` | 6349–6659 | yes | clean | — |
| `en-11.tex` | 6660–7423 | yes | clean | — |
| `en-12.tex` | 7424–8025 | yes | clean | — |
| `en-13.tex` | 8026–8922 | yes | clean | — |

"Translated and checked": the translator ran the structural checker (`tools/check_chunk.py`) and compiled the fragment. Reviews compare the English with the French sentence by sentence; the count is the number of meaning-level problems (omissions, mistranslations, altered formulas, wrong `\sisi` branch) found and fixed. Scholarly proofreading remains outstanding.

## Misprints of the French kept as printed

Places where the corrected French reading is itself wrong. The English keeps the printed text and marks the line with a `% source misprint:` comment. The list is the reviewer's, who compared the English with the French; it has not been verified further, and some entries may be misreadings.

- `en-01.tex`, §0, sentence after (𝒰 A') ('One can show (11) ...'): $(UA')$ and $(UA)$ with a plain U for $(𝒰 A')$, $(𝒰 A)$
- `en-01.tex`, §0, correspondence between strongly inaccessible cardinals and artinian universes: 'the unique artinian universe $U_c$' for $𝒰_c$ (the display uses $𝒰_c$)
- `en-01.tex`, §0, display after 'Let $c<c'$ be two strongly inaccessible cardinals': $𝒰_c\in 𝒰'_{c'}$: $𝒰'_{c'}$ for $𝒰_{c'}$
- `en-01.tex`, Construction-definition 1.3, 'On remarquera qu'on $a$, dans les cas (a) et (b)': the French verb 'a' (has) is typeset as math $a$; the English reads 'one has' (no way to keep it), marked with a comment
- `en-01.tex`, Construction-definition 1.3, definition of $h_{𝒰}(x)(u)$: $\varphi(y,x)\Hom_C(x,u)\varphi(y,x)^{-1}$: $\Hom_C(x,u)$ for $\Hom_C(u,x)$ and $\varphi(y,x)^{-1}$ for $\varphi(y',x)^{-1}$
- `en-01.tex`, Construction-definition 1.3, last sentence: 'a functor $\widehat{C}\rightarrow 𝒰$-$\Ens$' for $C^\circ\rightarrow 𝒰$-$\Ens$
- `en-01.tex`, Proof of Proposition 2.3, last sentence: $\Ker(X \Lright^u_v Y)=X\prod_{X\times Y} X$: \prod for the fibered-product sign \times
- `en-01.tex`, Proposition 2.3.3: '$G\in\ob$ $I$ a small set of objects of $I$' for $G\subset\ob I$
- `en-01.tex`, Proposition 2.3.3: closing parenthesis missing after '(resp. $\varinjlim_I F$'
- `en-01.tex`, Proof of Proposition 2.3.3: $\varprojlim_I F'$ (resp. $\varinjlim_I F'$): $F'$ for $F$
- `en-01.tex`, Proof of Proposition 2.3.3: parenthesis opened at '(resp. a quotient' never closed
- `en-02.tex`, proof of 5.1, display for xi_X: $\xi_X:u_{!}(u(X))\to G(u(X))$: $u_{!}(u(X))$ for $u_{!}F(u(X))$
- `en-02.tex`, proof of 5.1, following sentence: $(u(X),\id_{u(X)})$ called an object of $I^{u(X)}_u$; should be $(X,\id_{u(X)})$
- `en-02.tex`, proof of 5.1, converse direction: 'for every object $Y$ of $C$' for 'of $C'$'
- `en-02.tex`, proof of 5.6: $\Psi(K):u^\ast u_\ast\rightarrow K$ (the $K$ after $u_\ast$ is missing)
- `en-02.tex`, proof of 5.6, last sentence: $\Psi(𝒦)$ for $\Psi(K)$
- `en-02.tex`, 5.8.2, first sentence: 'the functor est:' ('est') for 'esj'
- `en-02.tex`, Proposition 5.8.3 (1), diagram (*): bottom arrow labelled $u_{\ast}$ for $u^{\ast}$
- `en-02.tex`, 5.10, last sentence: $j_{X!}$ said to be 'right adjoint' to $j^\ast_X$; it is the left adjoint (5.1)
- `en-02.tex`, proof of 5.11 (2): $e_X\circ j^\ast$ for $e_X\circ j^\ast_X$
- `en-02.tex`, proof of 5.11 (2): $H\times H\xrightarrow{\pr_2}X$ for $H\times X\xrightarrow{\pr_2}X$
- `en-03.tex`, Proposition 5.14 3), diagram, right vertical arrow: u.u^{\bigdot}(\alpha) for u^{*}u_{!}(\alpha)
- `en-03.tex`, Proof of 5.14 1), triangle diagram: u^{\bigdot}f for u_{!}f
- `en-03.tex`, Proof of 5.14 1), item b): m_\circ=\id_{X} for \id_{uX}
- `en-03.tex`, Proposition 6.2, first line: 'The notations are those of 5.1' (\hyperref[I.prop5.1]{5.1}) for 6.1
- `en-03.tex`, Proposition 6.2 (v), last line: limit 'of \varphi_i(D) in E_i' for 'of \varphi_i(F) in F_i'
- `en-03.tex`, Proposition 6.5 (iii): E_{/p(X)} for E_{/p(X')}
- `en-03.tex`, Proposition 6.5 (iv): F\in \ob\widehat{C} for F\in \ob\widehat{E}
- `en-03.tex`, Proof of 6.5.2 (i): 'let us prove that u is an isomorphism' for u'
- `en-03.tex`, Proof of 6.5.2 (ii): fiber category E_X (twice) for E'_X
- `en-03.tex`, Proof of 6.5.2 (ii): factorization X' \rightrightarrows u^\ast(Y)\rightarrow Y' for u^\ast(Y')
- `en-03.tex`, Proof of 6.5, (iii) => (i): E_{/p(X)} for E_{/p(X')}
- `en-04.tex`, Definition 7.1, first sentence: the two resp. branches are interchanged: 'generating by strict epimorphisms (resp. by epimorphisms)' if the family 'is epimorphic (resp. strictly epimorphic)'
- `en-04.tex`, 7.1.3: reference (7.1.2), presumably for 7.1.1
- `en-04.tex`, proof of Corollary 7.3: 'diagram of implications 6.2 (ii)', presumably for 7.2 (ii)
- `en-04.tex`, proof of 7.2 (i), formula (*): \varprojlim_{C_{/C}} for \varprojlim_{C_{/X}}
- `en-04.tex`, proof of 7.4, non-resp. assertion: target of the double arrow X => T written T, clashing with T in ob C
- `en-04.tex`, proof of 7.4, non-resp. assertion: 'of the form if' printed in roman for $if$
- `en-04.tex`, Corollary 7.5: 'X an object of C', presumably for 'object of E'
- `en-04.tex`, 7.5.1: $fp_i=q_i$ for $vp_i=q_i$
- `en-04.tex`, proof of 7.6, display after (7.6.1): second \card\ob C_{/X} for \card\ob C
- `en-04.tex`, proof of 7.6, after (7.6.1): \car (prints 'car') for \card
- `en-04.tex`, proof of Lemma 7.6.2: 'the family of the X_i x_X T ->' with the target T missing
- `en-04.tex`, proof of 7.6, after Lemma 7.6.2: maps $j\rightarrow I$ for $J\rightarrow I$
- `en-04.tex`, proof of 7.6, after Lemma 7.6.2: families $S_j$, $f_j$, $v_j$: f_j for g_j
- `en-04.tex`, Proposition 7.7: conservative (5.1), presumably for 6.1
- `en-04.tex`, proof of 7.7: 'By virtue of 6.1 (iv)', presumably for 6.2 (iv)
- `en-04.tex`, proof of 7.7: $\varphi_i(X')\rightarrow\varphi(X)$ for $\varphi_i(X')\rightarrow\varphi_i(X_\alpha)$
- `en-04.tex`, proof of 7.7: fibered product \varphi(X_\alpha) x_{\varphi_{i(Y)}} \varphi_i(Y'): \varphi for \varphi_i and \varphi_{i(Y)} for \varphi_i(Y)
- `en-04.tex`, proof of 7.10, last line: 'whence $wu=wv$' for $wu\neq wv$
- `en-04.tex`, Corollary 7.11: double arrow $Y\rightrightarrows X$ (u',v'), presumably for $T\rightrightarrows X'$
- `en-04.tex`, Examples 7.13: embedding of $\mathcal{O}_X[F^\ast]$, presumably for $\mathcal{O}_X[F]$
- `en-05.tex`, 8.1.2, after (8.1.2.1): 'posant $v=v^\circ$' for $v=u^\circ$
- `en-05.tex`, Proposition 8.1.3 a), condition F 1): $\Hom(i',\varphi(i))\neq \phi$: \phi printed for the empty set
- `en-05.tex`, proof of 8.1.3: opening parenthesis missing before the reference 3.4 ('le foncteur final sur $I'$ 3.4)')
- `en-05.tex`, proof of 8.1.3: 'Alors $I$ est filtrante' for '$I'$ est filtrante'
- `en-05.tex`, proof of 8.1.3: 'on peut supposer $k'$ de la forme $\varphi(i)$', probably $j'$ for $k'$
- `en-05.tex`, 8.1.4: 'l'ensemble préordonné $OB$ $I'$': $OB$ for \Ob
- `en-05.tex`, proof of 8.1.6, definition of final object of a subdiagram: 'pour tout $x\in D'$' ($D'$ not yet defined; presumably $x\in\mathcal{O}$)
- `en-05.tex`, proof of 8.1.6, definition of final object of a subdiagram: 'de source $x$ et de but $y$' for 'de but $e$'
- `en-05.tex`, proof of 8.1.6, item 3: '$D$, $D'\subset E$' for $D'\in E$
- `en-05.tex`, proof of 8.1.6, item 3: 'sous-diagramme fini de $E$' for 'de $I$'
- `en-05.tex`, proof of 8.1.6, item 3: 'objet final de $D'$' for $D''$
- `en-05.tex`, proof of 8.1.6, item 3: $ff_x=f'f'_{x'}$ for $ff_x=f'f'_x$
- `en-05.tex`, 8.2.3: 'où $I$ est une deuxième catégorie filtrante' for $I'$
- `en-05.tex`, 8.2.4, formula (8.2.4.1): $𝒴=(Y_j)_{j\in I}$ for $(Y_j)_{j\in J}$
- `en-05.tex`, 8.2.4: 'la composition des ind-objets de $𝒞$': $𝒞$ for $C$
- `en-05.tex`, 8.2.4, before (8.2.4.6): $\Ind_{𝒱'}(,𝒰)$ for $\Ind_{𝒱'}(C,𝒰)$
- `en-05.tex`, 8.2.4, after (8.2.4.8): 'le foncteur qu'il pro-représente' for 'ind-représente'
- `en-05.tex`, Exercise 8.2.8: $(J,\Psi)$ for $(J,\psi)$
- `en-05.tex`, Exercise 8.2.8, conditions 1) and 2): $F(s)$, $F(p_1(I,\varphi))=F(p_2(I,\varphi))$ for $G$
- `en-05.tex`, 8.3.2.3: 'et fortiori' for 'et a fortiori' (not kept: rendered 'and a fortiori')
- `en-05.tex`, Theorem 8.3.3 (iii bis): 'majoré par un objet $X_i$, i.e. admette un $F$-morphisme $X_i\rightarrow X$': arrow reversed, for $X\rightarrow X_i$
- `en-05.tex`, Theorem 8.3.3 (v): 'limites inductives filtrantes', probably for 'finies' (cf. (iii) and the proof (iii)<=>(v))
- `en-05.tex`, Theorem 8.3.3 (v): the adverb 'y' typeset in math mode as $y$ (not kept: rendered as the word 'there')
- `en-05.tex`, proof of 8.3.3, (i)=>(ii): $X'\rightarrow X'_i$ for $X'\rightarrow X_{i'}$
- `en-05.tex`, proof of 8.3.3, (i)=>(ii): $(X_i\rightarrow F)_{\in \Ob I}$: index $i$ missing
- `en-05.tex`, proof of 8.3.3, (ii)=>(i): 'foncteur canonique (8.3.2.1)', presumably (8.3.2.2); and $\varphi:I=C_{/F}\longrightarrow F$ for $\longrightarrow C$
- `en-05.tex`, proof of 8.3.3, (iii)=>(ii): 'on a signalé (8.3.1)', the remark is 8.3.2.3
- `en-05.tex`, Remark 8.3.4: 'considéré comme préfaisceau sur $C^\circ$', presumably $C$ ($F$ is a functor on $C'=C^\circ$)
- `en-06.tex`, Exercise 8.5.5 a) (iv): functor written $\lim c:\Ind C\rightarrow C$ for ${\varinjlim}_C$ (8.7.1.5)
- `en-06.tex`, 8.6.2, diagram (8.6.2.2): top arrow labelled \ind(f) for \Ind(f)
- `en-06.tex`, proof of Proposition 8.6.4 b), first sentence: 'On peut supposer deja $g$ donc Ind(f) pleinement fidele': $g$ for $f$
- `en-06.tex`, Corollary 8.6.5: 'Dans $\Ind(E)$ les images de projecteurs': \Ind(E) for \Ind(C)
- `en-06.tex`, 8.7.1.7, before (8.7.1.8): isomorphism 'fonctoriel en $X\in\ob\Ind(C)'$' for $X\in\ob C$ (c(X) is formed)
- `en-06.tex`, proof of Proposition 8.7.3: 'aussi-inverse' (presumably 'quasi-inverse'), rendered 'also-inverse'
- `en-06.tex`, proof of Proposition 8.7.5 a): $u_j:\Hom(𝒳_j,𝒴)\rightarrow \Hom(\bar{f}(𝒳_j),𝒴)$: target should be \Hom(\bar{f}(𝒳_j),\bar{f}(𝒴))
- `en-06.tex`, Corollary 8.7.6: 'l'image essentielle du foncteur $\bar{f}$': \bar{f} for \bar{g}
- `en-06.tex`, proof of Corollary 8.7.7, (ii) => (i): '8.6.4 b) applique a l'inclusion $E\hookrightarrow E_{PF}$': presumably C \hookrightarrow E_{PF}
- `en-06.tex`, Exercise 8.7.8 b): $g\mapsto g\circ\varphi:\Hhom(K,F)\to\Hhom(K,F)$: target should be \Hhom(C,F)
- `en-06.tex`, Exercise 8.7.8 d): 'les conditions de 8.5.4 b)' (hyperref I.sec8.5.4): presumably 8.6.4 b)
- `en-06.tex`, Proposition 8.7.5, last paragraph; Corollary 8.7.7 (iii): French adverb 'y' typeset as math $y$; not kept (no English counterpart), translated 'commutes with them' / 'representable in it'
- `en-07.tex`, proof of 8.8.2: \Hhom(C,J) for \Hhom(J,C)
- `en-07.tex`, Lemma 8.8.5.1: J''\in\Ob J'' for j''\in\Ob J''
- `en-07.tex`, Exercise 8.8.7 a): y\in A for y\in C in the definition of L_\circ(x)
- `en-07.tex`, Exercise 8.8.7 a): L for L_\circ ("L est une application injective")
- `en-07.tex`, Exercise 8.8.8: X_i called a subset of N instead of X
- `en-07.tex`, proof of 8.9.1 c), before 8.9.2: "Supposons d'abord I fini" for J
- `en-07.tex`, Corollary 8.9.2, formula (8.9.2.2): \varprojlim_j for \varinjlim_j
- `en-07.tex`, Corollary 8.9.3, formula (8.9.3.1): A(\alpha)_{i_\alpha} for X(\alpha)_{i_\alpha}
- `en-07.tex`, Remarks 8.9.4: \varprojlim_i\varphi for \varprojlim_j\varphi
- `en-07.tex`, Remark 8.9.6: missing comma after "somme de deux objets"
- `en-07.tex`, Exercise 8.9.9 d): garbled fibered product R\times_{X_XX}X_i \times X_i
- `en-07.tex`, Exercise 8.9.9 g), condition ST): Z_n= for Z_{n+1}=
- `en-07.tex`, Exercise 8.9.10 b): sum in \Ind(C) for \Pro(C)
- `en-07.tex`, Exercise 8.9.10 b): (i_\alpha)_{a\in I} for (i_\alpha)_{\alpha\in J}
- `en-07.tex`, Exercise 8.9.11 a): morphisms with target X_i for target X
- `en-08.tex`, 8.10, definition of morphisms of pro-objects (before (8.10.2)): 'in-objets' for 'ind-objets' (kept as 'in-objects'), and a period between the references '(8.2.4.2). (8.2.5.1)'
- `en-08.tex`, 8.11.1, after (8.11.1.2): 'the full subcategory of $C'$ formed by the ind-representable functors' for '$\widehat{C}$'
- `en-08.tex`, 8.11.1, before (8.11.1.3): '$f^\ast$ maps objects of $C$ (identified with a full subcategory of $\widehat{C}$)' for $C'$ and $\widehat{C}'$
- `en-08.tex`, 8.11.1, after (8.11.1.5): '$Y'\in \Ob \Ind(C')$' for $𝒴'$
- `en-08.tex`, 8.11.1, before (8.11.1.8): 'canonical extension of $f$ to ind-objects' for 'of $f^{\ad}$'
- `en-08.tex`, proof of Proposition 8.11.2: 'adjunction isomorphism in the pro-objects $𝒳=(X_i)_{i\in I}$' for 'ind-objects'
- `en-08.tex`, proof of Lemma 8.12.4 b), necessity: 'filtered inductive limit of right exact functors' for 'left exact'
- `en-08.tex`, proof of Lemma 8.12.4 c): 'where $C$ is a fixed small generating subcategory of $C$' for '$C'$'
- `en-08.tex`, Proposition 8.12.5 b): '$(X'\in \Ob C, u'\in F(X))$' for '$u'\in F(X')$'
- `en-08.tex`, proof of Lemma 8.12.8.1: '$({}_F\backslash C^\circ)$' for '$({}_F\backslash C)^\circ$'
- `en-08.tex`, Examples 8.12.9, first sentence: 'the hypotheses on $E$' for 'on $C$'
- `en-08.tex`, Examples 8.12.9, first sentence: unbalanced parentheses: '(or more generally, on a $𝒰$-site (II (3.0.2)).' lacks one ')'
- `en-08.tex`, Examples 8.12.9, after the definition of $X_i$: 'projective system $(X_i)_{i\in I}$ in $E$' for 'in $C$'
- `en-09.tex`, proof of 8.13.2 b): $F$ for $f$ (${}_F\backslash C$, $F(X)$, $F(X_i)$), the functor being called $f$ in the statement
- `en-09.tex`, proof of 8.13.4: 'small generating subcategory of $C$' for 'of $C'$'; '$Y'\in \Ob C'$' (twice) presumably for '$Y'\in \Ob C'_1$'
- `en-09.tex`, Proposition 9.6: the cardinal is introduced as $\pi$ (and $\pi$ in (ii)) while the subcategory is written $\Hhom(E,F)_{\Pi}$
- `en-09.tex`, Corollary 9.8, statement: '$\card F\ell \leq \Pi$' with $J$ missing
- `en-09.tex`, Corollary 9.8, formula (9.8.3): $\varinjlim_j:\Hhom(J,F)\to F$ for $\varprojlim_j$
- `en-09.tex`, proof of 9.8, injectivity: 'same image in $h(i,j)$' for $h(i(j),j)$
- `en-09.tex`, Corollary 9.9: 'the same holds for $\varprojlim X_j$' for $\varinjlim X_j$
- `en-09.tex`, paragraph after Proposition 9.11: 'every object of $E$ is accessible' for 'preaccessible'; 'strict subobjects of $E$' for 'of $X$'
- `en-09.tex`, proof of Lemma 9.11.1: '$I$ a set large compared to $I$' for 'large compared to $\Pi$'; '$\card J\leq\Pi$' for '$\card I'\leq\Pi$'
- `en-09.tex`, Lemma 9.11.2: '$\Pi$-preadmissible' for '$\Pi$-preaccessible'; 'Then $X$ is a $\Pi$-accessible' (noun missing)
- `en-09.tex`, proof of Lemma 9.11.2: 'with $Y_i\rightarrow Y_i$' for $Y_i\rightarrow Y_{i'}$
- `en-09.tex`, proof of Lemma 9.11.2, end: '$u_if_\alpha=v_i$' for $v_\alpha$; '$p_iu_i=p$' for $p_iu_i=u$
- `en-09.tex`, Definition 9.12 b): reference '(9.3)' (hyperref I.def9.3) for 9.1 (condition $L_{\Pi_\circ}$)
- `en-09.tex`, Definition 9.12 c), last sentence: probably '$X\in \ob \Filt^{\Pi}(E)$' for '$\Filt^{\Pi'}(E)$' (cf. the proof of 9.13 c))
- `en-09.tex`, Example 9.12.2: $\Phi_\circ=\aleph_\circ$ for $\Pi_\circ=\aleph_\circ$
- `en-09.tex`, proof of 9.13 c), last line before Lemma 9.13.1: 'where one takes $I=C_{/X}$' for '$J=C_{/X}$' (the filtered category of 9.13.1 is $J$)
- `en-10.tex`, Lemma 9.13.1: \Hom(j,J') printed for \Hom(j,j')
- `en-10.tex`, Proposition 9.14, (9.14.1): \Filt^{\Pi^{\Pi'}}(F) printed for \Filt^{\Pi^{\Pi_1}}(F)
- `en-10.tex`, Proof of 9.14: \Pi^{\Pi^1} printed for \Pi^{\Pi_1}
- `en-10.tex`, Corollary 9.17: "sous-categorie strictement pleine de E_Pi de E": the first "de" is spurious (the strictly full subcategory E_Pi of E)
- `en-10.tex`, Corollary 9.19: unmatched closing parenthesis after f|C
- `en-10.tex`, Exercise 9.20.1: \Pi_\circ\in \card F\ell\, C printed for \Pi_\circ\geq \card F\ell\, C
- `en-11.tex`, 9.21, formula (9.21.2): L_{\prod'_{\circ}} for L_{\Pi'_{\circ}}
- `en-11.tex`, 9.21, after (9.21.3): 'for each $a\in \ob B$' for $\alpha\in \ob B$
- `en-11.tex`, proof of 9.21.9 (ii), before (9.21.11): 'inductive systems in the $E$', presumably the $E_\alpha$
- `en-11.tex`, Lemma 9.21.13 b), diagram: X(\alpha)_\varphi(i) for X(\alpha)_{\varphi(i)}
- `en-11.tex`, remark after Lemma 9.21.13: 'the two upper trapezoids in b)' and 'b) in fact asserts' for c) (the trapezoid-and-triangle diagram is that of 9.21.13 c), as the proof says)
- `en-11.tex`, proof of 9.21.13, first paragraph: $X(\alpha_i)$ for $X(\alpha)_i$
- `en-11.tex`, proof of 9.21.13, first paragraph: 'since $X(\alpha)\in \ob C_\alpha$' for $X(\alpha)_i$
- `en-11.tex`, proof of 9.21.13, first paragraph: 'factors through an $f^\ast(X(\alpha)_j)$' for $f^\ast(X(\beta)_j)$
- `en-11.tex`, proof of 9.21.13, first paragraph: 'grand devant c)' (stray parenthesis, c not in math) for 'grand devant $c$'
- `en-11.tex`, proof of 9.21.13, first paragraph: $f\in \mathrm{F}{}l\, F$ for $\mathrm{F}{}l\, B$
- `en-11.tex`, proof of 9.21.13, second paragraph: X(\beta)_{\varphi^2(i)}, X(\beta), X(\beta)_j for X(\gamma)_{\varphi^2(i)}, X(\gamma), X(\gamma)_j (targets of the two composites in the triangle of 9.21.13 c))
- `en-11.tex`, proof of 9.21.13, second paragraph: '$X(\alpha)_{\varphi^2(i)}$ is $c$-accessible' for $X(\alpha)_i$, and '$X(\alpha)\simeq \varinjlim X(\alpha)_j$' for $X(\gamma)\simeq\varinjlim X(\gamma)_j$
- `en-11.tex`, proof of 9.21.13, second paragraph: 'of cardinal $\geq c^2=c$' for $\leq c^2=c$
- `en-11.tex`, proof of 9.21.13, second paragraph: $\lambda'(i,f):X(\beta)_i\to X(\beta)_{\varphi'(i)}$ for source $X(\alpha)_i$
- `en-11.tex`, 9.21.14, condition c): 'for every $a\in \ob B$' for $\alpha\in \ob B$
- `en-11.tex`, proof of Lemma 9.21.16: '$I$ est grand $\Pi$' for 'grand devant $\Pi$' (kept as 'is large $\Pi$')
- `en-11.tex`, proof of Lemma 9.21.16, transfinite induction: $S_a=\bigcup_{a<a}S_a$ for $\bigcup_{a'<a}S_{a'}$; 'si a un ordinal limite' (verb missing, a not in math), kept as 'if a a limit ordinal'
- `en-11.tex`, proof of Lemma 9.21.16, end: parenthesis '(using the fact that $A$ is large compared to $\Pi'_\circ$,' left open, sentence ends with a comma
- `en-11.tex`, Lemma 9.21.17: 'cartesian sections of $E$ over $F$' for 'over $B$'
- `en-11.tex`, Lemma 9.21.17 (ii): ${F'}^{\Pi}=F'\cap F^{\Pi_\circ}$, presumably for $F'\cap F^{\Pi}$
- `en-11.tex`, Lemma 9.21.18: French adverb 'y' set in math as $y$ ('lorsqu'on $y$ remplace')
- `en-11.tex`, Lemma 9.21.19 d), second diagram: f^{\ast}X(\alpha)_{\varphi(i)} for f^{\ast}X(\beta)_{\varphi(i)}; x(\alpha)_i (lowercase) for X(\alpha)_i; \lambda(i,j) for \lambda(i,f)
- `en-11.tex`, proof of Lemma 9.21.19: 'one proceeds as in 9.21.3' for 9.21.13
- `en-11.tex`, 9.21.20, end: 'hence that $X\in \ob F'$' for $X_J$
- `en-11.tex`, Theorem 9.22: 'for every $\alpha\in \ob E$' for $\ob B$
- `en-11.tex`, proof of 9.22: $(\Filt^{\Pi}(E))_{\Pi\geq\Pi_\alpha}$ for $\Filt^{\Pi}(E_\alpha)$
- `en-11.tex`, proof of 9.22: $\Filt^C(E_\alpha)$ for $\Filt^c(E_\alpha)$
- `en-11.tex`, Corollary 9.23: $X(\alpha)\in \ob \Filt^c(E)$ for $\Filt^c(E_\alpha)$
- `en-11.tex`, Corollary 9.24: '$(\alpha\in \ob E)$' for $\ob B$
- `en-12.tex`, 10.3, formula (10.3.1); 10.3 (definition of epimorphism); 10.4; 10.9 (last paragraph): $𝒜$ / \Hom_{𝒜} for the category $C$ (the recomposition corrected only the occurrence in 10.1)
- `en-12.tex`, 10.3, definition of strict epimorphic family: $g_i u=g_iv$ for $g_i u=g_j v$
- `en-12.tex`, 10.3, same paragraph: $g_i \pr_1=g_i \pr_2$ for $g_i \pr_1=g_j \pr_2$
- `en-12.tex`, 10.3, definition of effective epimorphic family: $A_i\times_A A_j$ for $A_i\times_B A_j$
- `en-12.tex`, 10.3, definition of universal epimorphic family: 'quarrable (10.3)' for '(10.7)'
- `en-12.tex`, 10.3, same sentence: $f'_i:A'_i\rightarrow A_i\times_B B'$ for $f'_i:A'_i=A_i\times_B B'\rightarrow B'$
- `en-12.tex`, 10.4: monomorphic family written $f_i:A_i\rightarrow B$ (common target) for $f_i:B\rightarrow A_i$
- `en-12.tex`, 10.4: '(resp. a strict monomorphism.\ldots)': period for comma
- `en-12.tex`, 10.10: $\Pi:A\rightarrow B$ for $\pi:A\rightarrow B$
- `en-12.tex`, bibliography item [1]: 'Academie Press' for 'Academic Press'
- `en-12.tex`, Appendix, Proposition 1: $X\in U$ for $x\in U$
- `en-12.tex`, Appendix, Corollary 1 of Prop. 4 and proof of Prop. 5: 'chap.IV, \S' and 'chap. II, \S' with the section number missing
- `en-12.tex`, Appendix no. 2, second paragraph: 'Si' missing: '$X$ et $X'$ sont des éléments de $U$ ..., alors' (translated as printed: '$X$ and $X'$ are elements of $U$ ..., then')
- `en-12.tex`, Appendix no. 2, example * 2): 'a quotient of $\ZZ^{X\times Y}$, which is a subset of $\ZZ^{X\times Y}$': the first should be $\ZZ^{(X\times Y)}$
- `en-12.tex`, Appendix no. 3, proof of Proposition 9: '(\cf. \S 1, ...)': \cf followed by a period, prints 'cf..'
- `en-13.tex`, Definition 2, (FI.2): $\card(I)<d$ for $\card(I)<\sheaf{\sheaf{d}}$
- `en-13.tex`, Proof of Theorem 1, (2): 'A_{n+1} = union of the elements of A_n = set of the elements of A_n' for '... = set of the elements of the elements of A_n'
- `en-13.tex`, Proof of Theorem 1, proof of (5): $X\subset A_{n+1}$ for $x\subset A_{n+1}$
- `en-13.tex`, Proof of Theorem 1, (U.IV): missing closing parenthesis in $\card([\mathcal{E},\alpha(\lambda)]<\sheaf{\sheaf{c}}$
- `en-13.tex`, Proof of Theorem 1, (U.IV): 'Hence $x_\lambda\in B_\beta$ by what we saw in the proof of (U.I)' for $x_\lambda\subset B_\beta$
- `en-13.tex`, No. 6, after Corollary 1 of Theorem 2: 'cor. l' (letter l) for 'cor. 1'
- `en-13.tex`, No. 6, proof of Lemma 1: $g'\in S(g)$ for $g'\in S(h)$
- `en-13.tex`, No. 6, proof of Theorem 2 a): 'the function $\varphi$ of lemma 2' for 'lemma 1'
- `en-13.tex`, No. 6, proof of Theorem 2 b), after Lemma 3: map $(x_{n+1}\in x_n\in x_{n+1}\ldots)$ for $(x_{n+1}\in x_n\in x_{n-1}\ldots)$
- `en-13.tex`, No. 6, end of proof of Theorem 2 b): $z_=∅$ for $z_0=∅$
- `en-13.tex`, No. 7, Exercise 2): $x_n\in x_{n-1}\in \ldots \in x_0=$ with A missing after '='
- `en-13.tex`, No. 7, N.B. after Exercise 3), condition gamma): 'the set $M_{g'}$ of upper bounds of $g$' for 'of $g'$'

## Open doubts left by the reviewers

- `en-08.tex`: Terminology: following the harmonized CONVENTIONS row 'majore par -> bounded above by', I changed 'majorized by'/'majorizing' to 'bounded above by'/'an upper bound of' in the proof of 8.12.4 b), Proposition 8.12.5 b) and the proof of 8.12.7. Chunks I-05, I-06 and I-07 still say 'majorized' for the same French, so Expose I should be harmonized one way or the other.
- `en-08.tex`: Terminology: 'co-filtrante' (proof of 8.12.7) is now 'cofiltered', as in the harmonized table.
- `en-12.tex`: The 27 minor fixes are one systematic change: the Bourbaki 'n°', encoded in the French as the math ${\rm n^{\circ}}$, was kept as math in this chunk but rendered 'no.~N' in the continuation chunk I-13 of the same appendix and in CONVENTIONS (n° -> no.); it is now 'no.~N' here too. The checker reports these as FR-only math (warning only). ExposeIV/en-01.tex still keeps ${\rm n^{\circ}}$ 195 as math; the coordinator may want to harmonize it.

<!-- notes -->
