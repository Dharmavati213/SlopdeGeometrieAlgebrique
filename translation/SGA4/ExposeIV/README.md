# SGA 4, IV

Topoi. By A. Grothendieck and J.-L. Verdier.

French source (local only): `source/SGA4/SGA4_orig/tree/SGA4-HEAD-71766d9/04/04.tex`, body lines 33–9849 (heading lines 27–31), Orgogozo's recomposition at commit `71766d9`.

Build: `make -C translation/SGA4/ExposeIV` → `SGA4-IV.pdf`.

| Fragment | French lines | Translated and checked | Review 1 | Review 2 |
| --- | --- | --- | --- | --- |
| `en-01.tex` | 33–597 | yes | clean | — |
| `en-02.tex` | 598–1136 | yes | clean | — |
| `en-03.tex` | 1137–1825 | yes | clean | — |
| `en-04.tex` | 1826–2354 | yes | clean | — |
| `en-05.tex` | 2355–3082 | yes | clean | — |
| `en-06.tex` | 3083–3735 | yes | clean | — |
| `en-07.tex` | 3736–4308 | yes | 1 fixed | — |
| `en-08.tex` | 4309–4858 | yes | clean | — |
| `en-09.tex` | 4859–5256 | yes | clean | — |
| `en-10.tex` | 5257–5826 | yes | clean | — |
| `en-11.tex` | 5827–6401 | yes | clean | — |
| `en-12.tex` | 6402–6920 | yes | clean | — |
| `en-13.tex` | 6921–7507 | yes | clean | — |
| `en-14.tex` | 7508–8245 | yes | clean | — |
| `en-15.tex` | 8246–8871 | yes | clean | — |
| `en-16.tex` | 8872–9593 | yes | clean | — |
| `en-17.tex` | 9594–9849 | yes | clean | — |

"Translated and checked": the translator ran the structural checker (`tools/check_chunk.py`) and compiled the fragment. Reviews compare the English with the French sentence by sentence; the count is the number of meaning-level problems (omissions, mistranslations, altered formulas, wrong `\sisi` branch) found and fixed. Scholarly proofreading remains outstanding.

## Misprints of the French kept as printed

Places where the corrected French reading is itself wrong. The English keeps the printed text and marks the line with a `% source misprint:` comment. The list is the reviewer's, who compared the English with the French; it has not been verified further, and some entries may be misreadings.

- `en-01.tex`, 0.1, near the end: stray period in mid-sentence: 'the ``comparison lemma'' III 4.1. furnishes'
- `en-01.tex`, Theorem 1.2 iv): the name of the left adjoint is printed as text 'a' ('admitting a left adjoint a which is left exact') instead of $a$
- `en-01.tex`, 1.2.4.1, proof: unbalanced parentheses: '(This last property ... category of sheaves (II 4.1.)' never closes the first parenthesis
- `en-01.tex`, proof of 1.4, covering family: 'by definition of the canonical topology $ℰ$': the French lacks 'de' (topology of $ℰ$)
- `en-01.tex`, proof of 1.4, notation before diagram (*): '$V$-sheaves' for '$𝒱$-sheaves'
- `en-01.tex`, proof of 1.4, notation before diagram (*): '$J_E:E\rightarrow E_{𝒱}$' for '$J_E:E\rightarrow E^{\widetilde{\phantom{,}}}_{𝒱}$'
- `en-02.tex`, 2.5, first paragraph (the big topos): the associated 𝒱-topos is written $(\Esp)_{/X}$, the notation of the site itself (tilde dropped)
- `en-02.tex`, 2.5, second paragraph: 'the sheaf $(\in \Top(X))$ which it defines': $\Top(X)$ for $\TOP(X)$ (the big topos)
- `en-02.tex`, 2.7.1, second sentence: '\emph{strict}. \ie the transition morphisms...': period for comma before i.e.
- `en-02.tex`, 2.7.1, 'One also says that 𝒢 operates on E': 'an operation of $G$ on $E$': $G$ for $𝒢$
- `en-03.tex`, 3.4, first paragraph: 'vu' typeset outside math mode, and 'uv et vu isomorphes respectivement au morphisme identique de E et de E'' with the order reversed (uv is an endomorphism of E'); kept as printed
- `en-03.tex`, 4.1.1, first paragraph (twice): f^* called the 'right adjoint' (adjoint à droite) of f_*; it is the left adjoint; kept as printed
- `en-03.tex`, 4.1.1, third paragraph: text missing after the display X -> Y -> Z: the sentence breaks off ', de morphismes de topos.' (presumably an isomorphism Top(gf) = Top(g)Top(f)); kept as printed
- `en-03.tex`, 4.1.1, display (4.1.1.1): \top (the symbol) for \Top in (𝒱-𝒰-\top); kept as printed
- `en-03.tex`, 4.2.3, paragraph after the statement: 'ensemble ordonné I' with I outside math mode; kept as plain 'I'
- `en-03.tex`, 4.3.4: G_{\circ E'} for G_{\circ E}; kept as printed
- `en-03.tex`, 4.3.5: 'constant de E' with E outside math mode; kept as plain 'E'
- `en-03.tex`, 4.5.2, title: 'pro-groupe variable $G$' for $𝒢$; kept as printed
- `en-03.tex`, 3.3.1, second paragraph: verb missing: 'le foncteur u^*v^* exact à gauche' (for 'est exact à gauche'); no trace in the English
- `en-03.tex`, 4.1.1, first paragraph: 'dont définit bien' for 'donc définit bien'; no trace in the English
- `en-03.tex`, 4.1.1, second paragraph: 'un espace étale sur X' for 'étalé'; no trace in the English
- `en-03.tex`, 4.2.1, construction of X_sob: 'U est en ouvert de X' for 'un ouvert'; no trace in the English
- `en-03.tex`, 4.3.4: 'où I_C' for 'ou I_C'; no trace in the English
- `en-04.tex`, 4.6.1, display of the left adjoint f_!: $f_{!}:C\longrightarrow C'$ for $f_{!}:\widehat{C}\longrightarrow \widehat{C}'$ (f_! is the extension to the presheaf categories)
- `en-04.tex`, 4.6.2, first paragraph: morphism $f\circ g\rightarrow F\circ f$ for $F\circ g\rightarrow F\circ f$
- `en-04.tex`, 4.7, formula after (4.7.3): $\widetilde{f}^{\ast}=\underline{a}\widehat{f}^{\ast} i'$ keeps the old name $i'$ of the inclusion, which the corrected branch of (4.7.2) and the following sentence rename $i_{\ast}'$
- `en-04.tex`, 4.9.3: category of morphisms of sites $\Mmorsite(C',C)$ 'from C to C'' (de C dans C') for 'from C' to C', against the convention of 4.9.1 and the end of the same sentence
- `en-04.tex`, 4.9.6: 'cf. 4.7 4)' for 'cf. 4.7.4)' (the reference is printed as \hyperref[IV.subsec4.7]{4.7} 4)
- `en-05.tex`, 4.10.3, before (4.10.3.1): the morphism is printed $u_{\ast}(\underline{F}_{X''})\rightarrow \underline{F}_{X'}$; the adjoint of $\varphi_u$ (4.10.3.1) goes $\underline{F}_{X'}\rightarrow u_{\ast}(\underline{F}_{X''})$
- `en-05.tex`, Exercise 4.10.6 a): $ℳ$ for $\underline{M}$
- `en-05.tex`, Exercise 4.10.6 1°), 2°), 4°), 5°): $S(u)^x$, $f^x$, $g^x$, $g_x$: superscript/subscript x for \ast
- `en-05.tex`, Exercise 4.10.6 5°), parenthetical example: 'pour $M$ les morphismes lisses': $M$ for $\underline{M}$
- `en-05.tex`, 5.1, first sentence: 'objets de $E$ au-dessous de $X$' (below) for 'au-dessus' (over)
- `en-05.tex`, 5.3: 'objet final de $ℰ$': $ℰ$ for $E$
- `en-05.tex`, 5.8, definition of $c_{\ast}$: target printed $B_G$ for $(B_G)_{/X}$
- `en-05.tex`, 5.8.3, after (5.8.3.1): 'le topos induit $E'=((B_G)_{X/G)/Z}$': garbled, for $E'_{/Z}=((B_G)_{/(X,G)})_{/Z}$
- `en-05.tex`, Exercise 5.9 b): $\Ttors(E,q^{\ast}(G))$ and 'torseurs (à droite) sur $E$': $E$ for $E'$ ($q^{\ast}(G)$ is a Group of $E'$)
- `en-05.tex`, Exercise 5.9 c): 'sous-Groupe de $p^{\ast}(G)$': $p^{\ast}$ for $\pi^{\ast}$
- `en-06.tex`, 5.10, first sentence: X'=f^*(X) 'its inverse image in E' for 'in E''
- `en-06.tex`, 5.10, inclusion functors: j_{X'!}:E_{/X}\rightarrow E for j_{X'!}:E'_{/X'}\rightarrow E'
- `en-06.tex`, 5.10.4: the morphism \Top(X')\rightarrow\Top(Y') deduced from X'\rightarrow Y' for \Top(X')\rightarrow\Top(X) deduced from X'\rightarrow X
- `en-06.tex`, Proposition 5.11, end: \Hhomtop(F,E'_{/X}) for \Hhomtop(F,E'_{/X'})
- `en-06.tex`, 5.11.1, definition of u: \Psi(X)=X\times X for j(X)=X\times X
- `en-06.tex`, 5.11.1, after the first cartesian square: graph morphism \Gamma_p=(\id_X,p) for (\id_{X'},p)
- `en-06.tex`, Paragraph after Lemma 5.11.2: (\psi,u) (twice) for (\Psi,u)
- `en-06.tex`, Paragraph after Lemma 5.11.2: 'the notation {}_{/\Gamma} used in the statement of 5.11.1' (\hyperref[IV.subsubsec5.11.1]) for 5.11.2
- `en-06.tex`, Exercise 5.14 a): alpha an isomorphism of morphisms of topoi 'from E to G' for 'from F to E'
- `en-06.tex`, Definition 6.1, last sentence: 'fiber of E at p' for 'fiber of F at p'
- `en-06.tex`, Exercise 6.5.2: topology T_p (four times) for T_P
- `en-07.tex`, 6.6, first display: \Point(E') (plain) for \Ppoint(E') (bold) as target of \Ppoint(f)
- `en-07.tex`, 6.6, second display: E\xrightarrow{f} E'\xrightarrow{g} E': target of g printed E' for E''
- `en-07.tex`, Corollary 6.7.3: period for comma: 'Inversement. si' (kept as 'Conversely. if')
- `en-07.tex`, Remark 6.7.4: family indexed by the sum set of the $E_{p_{\alpha}}$ (should be $X_{p_{\alpha}}$)
- `en-07.tex`, Remark 6.7.4: doubled opening parenthesis '($(i\in I$ and $p$ variable)'
- `en-07.tex`, 6.8, end of proof of cofinality: $(X',u')$ over $(X,p)$ for over $(X,u)$
- `en-07.tex`, 6.8.2, last sentence: 'formation du préfaisceau associé' for 'faisceau associé' (II 3.6 concerns the associated sheaf)
- `en-07.tex`, 6.8.6, first sentence: chaotic topology 'so that $C=\widehat{C}$' for $C^{\sim}=\widehat{C}$
- `en-07.tex`, Exercise 6.9, preamble: $M(I')$ the union of the $M(I'')$ for the union of the $m(I'')$
- `en-07.tex`, Exercise 6.9 d): $\Ffib(C)\approxeq \Ffib(C)$: one side presumably $\Ppoint(C)^{\circ}$
- `en-07.tex`, Exercise 6.10: sheaves on $C$ 'with values in $F$' for 'with values in $D$'
- `en-07.tex`, Exercise 7.1.11: '$V$-topos $\TOP(X)$' for '$𝒱$-topos'
- `en-08.tex`, 7.2.5, first sentence: 'every point of the classifying topos $E_G$' for $B_G$
- `en-08.tex`, Exercise 7.2.6 b): 'whence a classifying topos $B_{𝒰}$' for $B_{𝒢}$
- `en-08.tex`, Exercise 7.2.6 e): the gerbe is introduced as $𝒯$ and then called $T$; 'with band $G$' and 'twist the classifying topos $B_G$' for $𝒢$ and $B_{𝒢}$
- `en-08.tex`, 7.3, second paragraph: 'the category $\Pro-(C)$' for $\Pro(C)$
- `en-08.tex`, 7.4, first sentence: 'due to $P$. Deligne' with the initial P in math mode
- `en-08.tex`, Exercise 7.5 a): the image of a projector is identified 'with a subobject or with a quotient object of $C$' for 'of $X$'
- `en-08.tex`, Exercise 7.6 a): 'essential morphism from the topos $E$ to the topos $E'$' for $F$ (the morphism is $f:E\rightarrow F$)
- `en-08.tex`, Exercise 7.6 e), first sentence: unbalanced parentheses '(cf (7.5 c))'
- `en-08.tex`, Exercise 7.6 e), hint: 'every isolated point of $\widehat{C}$', probably for 'every essential point'
- `en-08.tex`, Exercise 7.8 a): '$U_p\neq \phi$' with \phi for the empty set (8.1.1 uses ∅)
- `en-08.tex`, Exercise 7.8 f): 'the subset $X'$ of $\Ppoint(E)$', probably for $\Point(E)$
- `en-09.tex`, 8.2: 'on voit aussitôt que $C$ est de nature locale': $C$ for $T$
- `en-09.tex`, paragraph after Definition 8.3: verb missing: 'l'ambiguïté introduite ... par le choix de $e_E$ inoffensive' (for 'est inoffensive'); translated without the verb
- `en-09.tex`, 8.4.1: 'les ouverts du topos $T(X)$': $T(X)$ for $\Top(X)$
- `en-09.tex`, 8.5, first paragraph: 'le foncteurs de localisation' (number disagreement); rendered 'the localization functors'
- `en-09.tex`, 8.5.4: unbalanced parentheses in 'stable par changement de base (resp. stable par descente), resp. de nature locale)'
- `en-09.tex`, 8.5.4: 'Lorsque la topologie de $E$': $E$ for $C$
- `en-09.tex`, 8.5.5: 'universellement finie' in the list of properties (presumably 'universellement fermé', universally closed); rendered 'universally finite'
- `en-09.tex`, Exercise 8.7, preamble: doubled closing parenthesis after the reference to II 4.6.2
- `en-09.tex`, Exercise 8.7 d): induced morphisms written $g_i:E_{/e_i}\rightarrow F_{/f_i}$ (arrow reversed; should be $F_{/f_i}\rightarrow E_{/e_i}$)
- `en-09.tex`, Exercise 8.7 d): reference '(8.7 1)' for (8.7.1)
- `en-09.tex`, Exercise 8.8 a) (i): stray '=' in 'où $\phi_E$, $=\phi_{E'}$ désignent les objets initiaux'
- `en-09.tex`, Exercise 8.8 c): ', ((' opening the parenthetical hint, as printed
- `en-10.tex`, Remark 9.1.2 a): direct image functor $f_{\ast}$ associated with the morphism $g:F\rightarrow E$, for $g_{\ast}$
- `en-10.tex`, Proof of 9.1.4: $g_{\ast}=f_{\ast}i_{\ast}$ for $g_{\ast}=i_{\ast}f_{\ast}$
- `en-10.tex`, Proof of 9.1.4: 'a left adjoint which is right exact' (exact à droite) for 'left exact' (the next sentence proves left exactness)
- `en-10.tex`, Sentence before Corollary 9.1.5: 'one deduces in particular from 9.1.5' for 'from 9.1.4'
- `en-10.tex`, Exercise 9.1.6 e): $g_U$ 'the morphism of topoi induced by f' for 'induced by g'
- `en-10.tex`, Exercise 9.1.6 f): $i_{/X\alpha}$ for $i_{/X_{\alpha}}$
- `en-10.tex`, Exercise 9.1.7 e): 'subtopos generated by the $E_i$' for $E'_i$
- `en-10.tex`, Exercise 9.1.7 f): 'such that the corresponding multiplicative subset ... contains S', probably for 'contains A' (as printed the clause is tautological)
- `en-10.tex`, Exercise 9.1.7 f): 'the following three types (i) to (iv)': four types are listed
- `en-10.tex`, Exercise 9.1.7 f) (iv): $u'=X'=X\times_{Y}Y'\rightarrow Y'$ for $u':X'=\dots$
- `en-10.tex`, Exercise 9.1.7.2 b): 'f induce an equivalence f' of E with its image' for 'of F'
- `en-11.tex`, Exercise 9.1.11 a), line 75: 'sous-objets de $x$' for '$X$'
- `en-11.tex`, Exercise 9.1.11 a), line 84: corrected branch drops the closing parenthesis of the '(\resp ...' clause
- `en-11.tex`, Exercise 9.1.11 b), line 98: parenthesis opened before 'contrairement' never closed
- `en-11.tex`, Exercise 9.1.11 c)(iii), line 112: corrected branch '(\cf 9.1.13.' leaves the parenthesis unclosed
- `en-11.tex`, Exercise 9.1.12 b), line 219: corrected branch gives the reference VI 2.11 without parentheses
- `en-11.tex`, Exercise 9.1.12 d), line 244: 'le Inf $y$ est distributif': the adverb 'y' set in math mode
- `en-11.tex`, Exercise 9.1.13 a), line 297: 'sous-topos $E''_1$ de tels que': object of 'de' missing
- `en-11.tex`, Exercise 9.1.13 b)(i bis), line 313: 'complementaire de $E$' presumably for '$E'$'
- `en-11.tex`, 9.1.14, line 351: parenthesis opened before 'donc' never closed
- `en-11.tex`, 9.1.14 a'), line 367: parenthesis opened before 'ce qui' never closed; '$E=E'\vee E''$' presumably for '$F=E'\vee E''$'
- `en-11.tex`, 9.1.14 e), line 410: 'sous-topos de $E$' presumably for 'de $F$'
- `en-11.tex`, Exercise 9.1.11 g), line 173: corrected branch writes $X_{cons}$ (italic) instead of $X_{\cons}$; kept as printed
- `en-12.tex`, 9.3.2, display after (9.3.2.2): $\pr_I$ for $\pr_1$
- `en-12.tex`, Proposition 9.3.3 b): $m:E\longrightarrow X'$ for $m:X\longrightarrow X'$
- `en-12.tex`, Proposition 9.3.4: 'the subobjects $X$ of $E$' (sous-objets) for 'the objects $X$ of $E$'
- `en-12.tex`, Proposition 9.3.4, last sentence: adjunction morphism $X\rightarrow i^{\ast}i_{\ast}X$ for $X\rightarrow i_{\ast}i^{\ast}X$
- `en-12.tex`, 9.3.6, formula (9.3.6.3): $\rho=i_{\ast}j^{\ast}$ for $\rho=i^{\ast}j_{\ast}$ (cf. 9.4.1 d))
- `en-12.tex`, Proof of 9.4.1: (probable) 'The functors $i_{\ast}$ and $j_{\ast}$ are left exact and consequently $\rho$ is left exact' with $i_{\ast}$ for $i^{\ast}$
- `en-12.tex`, Proof of 9.4.2: 'condition (**) is equivalent to the condition (**)' with the first (**) for (*)
- `en-12.tex`, Corollary 9.4.3: $g\circ i':\mathcal{F}\rightarrow E$ for $g\circ i':\mathcal{F}'\rightarrow E$
- `en-12.tex`, Corollary 9.4.5: $(\mathcal{F}_i)_{i\in 1}$ and $i\in 1$ for $i\in I$ (twice)
- `en-12.tex`, Exercise 9.4.8 c): (probable) 'there exists a subobject $V$ of $e$ with $e\simeq U\amalg V$' with $V$ for $U$
- `en-13.tex`, 9.5.2: '$(A,B,f)\rightarrow (A,B,f')$' for '$(B,A,f)\rightarrow (B,A,f')$' (the notation of 9.5.1)
- `en-13.tex`, 9.5.7 b), display defining n: '$\coprod_{i\in 1} Y_i$' for '$\coprod_{i\in I} Y_i$', and target '$(\coprod_{i\in I}X_i)$' for '$\rho(\coprod_{i\in I}X_i)$'
- `en-13.tex`, 9.5.7 c), diagram of the equivalence relation: arrow labels '$f(u)$', '$f(v)$' for '$\rho(u)$', '$\rho(v)$'
- `en-13.tex`, 9.5.7 d), second paragraph: '$I(X')$' (twice) for '$I(X'')$'
- `en-13.tex`, 9.5.7 d), second paragraph: '$\phi(X')$' for '$\rho(X')$' in the triple $(\phi_{\mathcal{F}}, X',\phi_{\mathcal{F}}\rightarrow \phi(X'))$
- `en-13.tex`, 9.5.7 d), second paragraph: closing parenthesis of the triple $(X'',\sigma(X'')_i, u_{X''}:X''\rightarrow \rho(\sigma (X'')_i)$ missing
- `en-13.tex`, 9.5.8.1: '$u:X\longmapsto \rho(Y)$' for '$u:X\longrightarrow \rho(Y)$'
- `en-13.tex`, 9.5.8.5: '($\phi$ objet initial de)': the category ($\mathcal{F}$) is missing; kept as '($\phi$ initial object of)'
- `en-13.tex`, Exercise 9.5.10 a): closing parenthesis missing after '(I 4.1, 8.4.4'
- `en-13.tex`, Exercise 9.5.10 c) (ii): closing parenthesis of '(ou encore, il admet un adjoint à gauche (9.5.10.2).' missing
- `en-13.tex`, Exercise 9.5.11 a): '$(\bar{\mathcal{U}},\bar{\mathcal{F}},\bar{\rho})$' for '$(\bar{\mathcal{F}},\bar{\mathcal{U}},\bar{\rho})$' (order of the notation of 9.5.1)
- `en-13.tex`, Exercise 9.5.12 b): closing parenthesis of '(composée de ... et du pro-adjoint $\sigma$ de $\rho$.' missing
- `en-13.tex`, Problem after 9.5.12: '$A$-t-on une réciproque ?': the verb 'A' set in math italic; translated 'Does one have a converse?'
- `en-13.tex`, 9.6, last sentence of the paragraph: closing parenthesis of '(ou à une situation $(E,U,\mathcal{F})$ comme dans (9.3)' missing
- `en-14.tex`, Proposition 9.7.2 c): the display rho:U->F is repeated after 'and where' ('et où $$\rho:...$$, on a identifié'), as printed
- `en-14.tex`, Proof of 9.7.2 c), diagram: \Point(\Gg), \Pro(\Gg) (calligraphic G) for the closed subtopos \mathcal{F}
- `en-14.tex`, Proof of 9.7.2 c), align display: the sign \simeq is missing at the start of the second and third lines
- `en-14.tex`, Exercise 9.7.5: '\resp.' (doubled period after resp.) before 'localement fermée'
- `en-14.tex`, Exercise 9.8.1 b): closing parenthesis after 'étales de schémas.)' with no opening one
- `en-14.tex`, Exercise 9.8.1 d): 'le foncteur envisagé dans $c$)' where the functor of b) (into the category of descent data) is meant
- `en-14.tex`, Exercise 9.8.2 a), first diagram: tag \leqno{(9.8.5.1)} for (9.8.2.1) (label IV.eq9.8.2.1)
- `en-14.tex`, Exercise 9.8.2 a): the parenthesis opened at '(Pour un énoncé plus général' is not closed in the corrected branch (\cf VI 8 Define ...)
- `en-14.tex`, Exercise 9.8.2 a), last diagram: \Top(X_o) (letter o) for \Top(X_0)
- `en-14.tex`, Exercise 9.8.2 d), second paragraph: the parenthesis opened at '(ou « groupoïde »' is not closed
- `en-14.tex`, Exercise 9.8.2 d), second paragraph: correspondence $X\rightarrow \Top(Y)$ for $X\mapsto \Top(X)$
- `en-14.tex`, Exercise 9.8.2 e) (i): 'final object of $E$' for 'of $T$', and $T_{/S_1}$ for $T_{/S_i}$
- `en-14.tex`, Exercise 9.8.2 e) (i'): $S\in \Ob E$ for $S\in \Ob T$
- `en-14.tex`, Exercise 9.8.2 g): $\Ppoint(J)$ for $\Ppoint(T)$
- `en-14.tex`, Exercise 9.8.2 i), Hint: '$\Top(X)-T/P$': '-' for an equivalence sign between Top(X) and T/P
- `en-14.tex`, Exercise 9.8.2 j): period for comma after 'étendue analytique réelle.' before \resp
- `en-14.tex`, Exercise 9.8.2 j): $(T_{/E}, \Oo_T/E)$: $E$ for $S_i$
- `en-14.tex`, Exercise 9.8.3 f): 'les composantes connexes $X^r$' ('de' missing: of $X^r$)
- `en-14.tex`, Exercise 9.8.3 m): $\Top(X)_{/p}\ast_{(U)}$ for $\Top(X)_{/p^{\ast}(U)}$
- `en-14.tex`, Exercise 9.8.3 m): 'l'espace $X^r$ de $f$': item f) written as $f$ in math
- `en-15.tex`, IV 10.2, formula 10.2.1: \scrHom_E on the right-hand side, for \Hom_E
- `en-15.tex`, IV Lemma 10.4.2: subscript V for 𝒱 in E^{\sim}_{V}
- `en-15.tex`, IV 10.5.2: "objet Y de E" for E'
- `en-15.tex`, IV 10.5.3: extra closing parenthesis in \Hom_{E'}(v_{!}(X\times v^{\ast}Z),Y))
- `en-15.tex`, IV 10.6.1: \Pi_i for \Pi_I
- `en-15.tex`, IV proof of 10.8: extra closing parenthesis after $\id_Z:Z\rightarrow Z$
- `en-15.tex`, IV 11.1.5: {}_BF for {}_BE
- `en-15.tex`, IV proof of 11.3.1: extra closing parenthesis after III 1.7
- `en-15.tex`, IV proof of 11.3.3: e_x for e_X
- `en-15.tex`, IV proof of 11.3.3: A/X for A| X in the unit section e_X -> A/X
- `en-15.tex`, IV Exercise 11.3.5: closing parenthesis missing after (6.7.2)
- `en-15.tex`, IV 12, section title: "Opération" (singular) in the title
- `en-15.tex`, IV proof of 12.1: \Hom_Z, probably for \Hom_A
- `en-16.tex`, Proof of 12.3, first item: label 'Let us prove d).' for 'b).' (the item proves b); the third item is the real d))
- `en-16.tex`, Proof of 12.3 b), third line of the chain: \Hom_{\Lambda} for \Hom_A
- `en-16.tex`, Proof of 12.3 b), last line of the chain: \scrHom_{A| X}(j^{\ast}_X M, j^{\ast}_XM) for (j^{\ast}_X M, j^{\ast}_XN)
- `en-16.tex`, Proof of 12.3 c), first line of the chain: semicolon for comma in \scrHom_{A| X}(j^{\ast}_XM; P)
- `en-16.tex`, Proof of 12.3 d), last line of the chain: \Hom missing before (Y, j_{X\ast}\scrHom_{A| X}(P, j^{\ast}_XN))
- `en-16.tex`, Corollary 12.6, first sentence: 'X an object of A' for 'an object of E'
- `en-16.tex`, Proposition 12.10, statement: M'(X)\otimes_{A(X)}N'(X) for \otimes_{A'(X)} (the proof has A'(X))
- `en-16.tex`, Proof of 12.11 a), last line of the chain: closing parenthesis missing after \scrHom_{\underline{\ZZ}}(j^{\ast}_XN,R)
- `en-16.tex`, Corollary 12.13, display: J_{X!} for j_{X!}, and one closing parenthesis too many at the end
- `en-16.tex`, 13.2, first sentence: u=(m,\theta):(E,A)\rightarrow (E',A^{\ast}) for (E',A')
- `en-16.tex`, 13.2.2: A\otimes_m\ast_{A'}m^{\ast}N and m^{\ast}N\otimes_m\ast_{A'}A for \otimes_{m^{\ast}A'}
- `en-16.tex`, Proposition 13.4 c), formula (13.4.5): one closing parenthesis too many in u^{-1}(M\otimes_{A'}N))
- `en-16.tex`, Proof of 13.4, chain for (13.4.2), last line: \Hom_{A'}(X,\scrHom_{A'}(N,u_{\ast}M)) for \Hom_{E'}(X,...)
- `en-16.tex`, Proof of 13.4, after the chain for (13.4.2): 'the formula 13.3.2' (which does not exist) for 13.4.2
- `en-16.tex`, Exercise 13.9 c) (i): X\in\ob E' for X'\in\ob E'; X=f^{-1}(X) for X=f^{-1}(X'); X'_{s'}=f^{-1}(X_s) for X_s=f^{-1}(X'_{s'})
- `en-17.tex`, Proposition 14.6, display (14.6.2): $i_{!}i^{\ast}P$ for $i_{\ast}i^{!}P$ (cf. 14.7, where the same sequence has $i_{\ast}i^{!}P$)
- `en-17.tex`, Proof of Proposition 14.6, first sentence: $({}_{A/U}U, {}_{A/F}F; i^{\ast}j_{\ast})$: $A/U$, $A/F$ for $A|U$, $A|F$
- `en-17.tex`, Proof of Proposition 14.6, second displayed sequence: $(M,N,u)$ for $(M,N;u)$
- `en-17.tex`, 14.7, first sentence: 'the functor $i_{!}i^{\ast}$' for $i_{\ast}i^{!}$
- `en-17.tex`, Proposition 14.8, first sentence: 'whose support (9.3.5) contains $F$' for 'is contained in $F$' (the support is a closed subtopos, 9.3.5; the next sentence says 'with support contained in $F$')
- `en-17.tex`, Proposition 14.10, item 2): $P\mapsto i^{!}i^{\ast}P$ for $P\mapsto i_{\ast}i^{!}P$, and $P\rightarrow \scrHom_A(i_{\ast}i^{\ast}A,P)$ with $\rightarrow$ for $\mapsto$
- `en-17.tex`, Proof of Proposition 14.10, references to 12.3 and 12.6: stray period in '(12.3. and 12.6)'
- `en-17.tex`, Proof of Proposition 14.10, 'from the exact sequence 14.10.1': corrected branch \ref{{IV.eq14.10.1}} has doubled braces in the key, so the reference is undefined and prints ?? (key kept verbatim)
- `en-17.tex`, Bibliography [5]: 'II rue P. Curie' for '11 rue P. Curie'
- `en-17.tex`, Bibliography [6]: 'North Holland Pub, Cie' for 'Pub. Cie'
- `en-17.tex`, Bibliography [12]: French title 'Distributivité des lim par rapports aux lim': 'rapports' for 'rapport'
- `en-17.tex`, Bibliography [13]: 'irreductibility' for 'irreducibility'

## Open doubts left by the reviewers

- `en-09.tex`: Missing glyph U+2113 (from {\rm f\ell\,} in 8.5.4) in the compile, identical in the French compile; math left unchanged.
- `en-09.tex`: Other Exposé IV chunks still use 'structural morphism' (en-05, en-11, en-14, en-16) and 'less fine' (en-05, en-14) against the harmonized 'structure morphism' / 'coarser'; not touched here (outside this chunk).
- `en-11.tex`: 9.1.12 d): the French 'le Inf $y$ est distributif' is rendered 'there the Inf is distributive' (the math-mode $y$ read as the French adverb 'y'); the checker WARNING 'FR-only math: y' comes from this deliberate rendering, which is marked with a source-misprint comment.
- `en-12.tex`: Two source misprints are marked only as '(probable)': proof of 9.4.1 ('The functors i_* and j_* are left exact', likely i^* for i_*) and Exercise 9.4.8 c) ('a subobject V of e with e = U amalg V', likely U for V). Neither could be checked against the printed SGA 4.
- `en-14.tex`: Exercise 9.8.1 d): the reference 'c)' is marked as a probable source misprint for b) (inferred from the mathematics: effective descent means the functor of b) is an equivalence); kept as printed.

<!-- notes -->
