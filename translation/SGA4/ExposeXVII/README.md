# SGA 4, XVII

Cohomology with proper supports. By P. Deligne.

French source (local only): `source/SGA4/SGA4_orig/tree/SGA4-HEAD-71766d9/17/17.tex`, body lines 50–9545 (heading lines 44–48), Orgogozo's recomposition at commit `71766d9`.

Build: `make -C translation/SGA4/ExposeXVII` → `SGA4-XVII.pdf`.

| Fragment | French lines | Translated and checked | Review 1 | Review 2 |
| --- | --- | --- | --- | --- |
| `en-01.tex` | 50–891 | yes | clean | — |
| `en-02.tex` | 892–1438 | yes | clean | — |
| `en-03.tex` | 1439–2151 | yes | clean | — |
| `en-04.tex` | 2152–2781 | yes | clean | — |
| `en-05.tex` | 2782–3603 | yes | clean | — |
| `en-06.tex` | 3604–4162 | yes | clean | — |
| `en-07.tex` | 4163–4957 | yes | clean | — |
| `en-08.tex` | 4958–5615 | yes | clean | — |
| `en-09.tex` | 5616–6274 | yes | clean | — |
| `en-10.tex` | 6275–6943 | yes | clean | — |
| `en-11.tex` | 6944–7637 | yes | clean | — |
| `en-12.tex` | 7638–8183 | yes | clean | — |
| `en-13.tex` | 8184–8807 | yes | clean | — |
| `en-14.tex` | 8808–9545 | yes | clean | — |

"Translated and checked": the translator ran the structural checker (`tools/check_chunk.py`) and compiled the fragment. Reviews compare the English with the French sentence by sentence; the count is the number of meaning-level problems (omissions, mistranslations, altered formulas, wrong `\sisi` branch) found and fixed. Scholarly proofreading remains outstanding.

## Misprints of the French kept as printed

Places where the corrected French reading is itself wrong. The English keeps the printed text and marks the line with a `% source misprint:` comment. The list is the reviewer's, who compared the English with the French; it has not been verified further, and some entries may be misreadings.

- `en-01.tex`, 1.1.4.2.1, definition of K(*): "complexe I-uple associé ou complexe naïf I-uple K" ("ou", or) presumably for "associé au complexe naïf"; translated as printed
- `en-01.tex`, formula (1.1.4.4): $d_j[1_i]^{\sheafk} = -d_j[1_i]^{\sheafk+1_i}$: right-hand side presumably $-d_j^{\sheafk+1_i}$
- `en-01.tex`, formula (1.1.4.5): subscript $\id_{K^{\sheafk +1}i}$ presumably for $\id_{K^{\sheafk +1_i}}$
- `en-01.tex`, proof of Lemma 1.1.5.4, sentence after the list: $F(f):F(L)[-i]\rightarrow K$: target presumably $F(K)$
- `en-01.tex`, 1.1.9, definition of a contraction morphism: "pour tout $X\in \Aa$": $\Aa$ presumably for $\Aa_i$
- `en-01.tex`, Remark 1.1.11, second sentence: "Un foncteur additif F ... et un foncteur qui vérifie" ("et", and) for "est" (is); translated as printed
- `en-01.tex`, 1.1.12, second sentence: "les foncteurs $F_{i}$ admettent des adjoints à droite $F_{i}$": the first presumably $F^{i}$; "et ${}^td^i$ ... est le transposé" with "et" (and) presumably for "si" (if); "$F$." presumably for $F_{\bigdot}$
- `en-02.tex`, 1.2 (after the definition of A^+, A^-): $A\rightarrow A^{-}$ for $A\mapsto A^{-}$
- `en-02.tex`, Proposition 1.2.2 (ii): $(A''_1, (A_1))$ for $(A''_1, (A_i))$
- `en-02.tex`, Proof of 1.2.2 (ii), five lemma: the "5" of "lemme des 5" (five lemma) is hyperlinked to section 5 (\hyperref[XVII.sec5]{5})
- `en-02.tex`, Proposition 1.2.6 (b): stray "$0$-" in "la $0$-suite" (translated "$0$-sequence")
- `en-02.tex`, Proof of 1.2.6: $\PP$ (bold P) for $𝒫$ in $\Iim(d_i)\in \PP$
- `en-02.tex`, Proposition 2.1.3, first line: $\epsilon$ for $\Ee$
- `en-02.tex`, Diagram (2.1.3.3), bottom-left vertex: $g'_{\ast}f_{\ast}F$ for $g^{\ast}f_{\ast}F$
- `en-02.tex`, Diagram (2.1.3.3), bottom row third vertex: $g'f^{\ast}f_{\ast}F$ for $g'{}^{\ast}f^{\ast}f_{\ast}F$
- `en-03.tex`, Proposition 2.2.5, last line: "est additive (resp. abélienne, resp. triangulée) sur $\Bb$": $\Bb$ where $\Bb'$ is meant (A' = A x_B B' is over B')
- `en-03.tex`, 2.2.13.1, triangulated case, three-row diagram, bottom row, first entry: $\Hom_f(X,Y)$ where $\Hom_f(X,Y')$ is meant
- `en-03.tex`, 2.2.13.1, triangulated case, three-row diagram, bottom row, last entry: $\Hom_x(X,Y[1])$ where $\Hom_f(X,Y[1])$ is meant
- `en-03.tex`, (2.3.1): the corrected branch \sisi{S}{{S'}} puts ${S'}^{-1}$ on the right-hand side, $\Bb'\times_{\Bb}\Aa({S'}^{-1})$, where $\Bb'\times_{\Bb}\Aa(S^{-1})$ is meant (as in the paragraph after Lemma 2.3.2)
- `en-03.tex`, proof of Proposition 2.3.5, paragraph after the statement: "de fibres $\Aa_0(S^{-1}_0)$ et $\Aa_1(S^{-1})$": $\Aa_1(S^{-1})$ where $\Aa_1(S^{-1}_1)$ is meant
- `en-03.tex`, proof of Proposition 2.3.5 (ii), last paragraph: "le Ind-objet $F^{\ast}(A^{+}_1)$ de $\Aa_0(S^{-})$": $\Aa_0(S^{-})$ where $\Aa_0(S^{-1}_0)$ is meant
- `en-03.tex`, Theorem 2.3.7: $Rf^{\ast}$ where $RF^{\ast}$ is meant; and $A_0\in\Ob\Aa(S^{-1}_0)$ where $\Aa_0(S^{-1}_0)$ is meant
- `en-03.tex`, proof of Lemma 2.4.1.3, first paragraph: "Soit $f$ une flèche de $\Aa$, de but $A$, de source $B$": source and target reversed, in (2.4.1.4) $f$ goes from $A$ to $B$
- `en-04.tex`, 3.1, last paragraph: 'introduces in no. \hyperref[XVII.sec2]{2}': the link target is section 2 of the exposé, whereas no. 2 of \S 3 (i.e. 3.2, compactifiable morphisms) is meant
- `en-04.tex`, proof of 3.2.2 (iii): '$f=fh$ factors through' for '$f=gh$'
- `en-04.tex`, proof of 3.2.6 (ii): 'the projection $p$ of $\fprod{\bar{Y}_1}{\bar{Y}_2}{S}$ to $X$': fibered product over $S$ where $X$ seems meant
- `en-04.tex`, 3.3.1, item (a') and (b'): 'analogous conditions for $(S,p)$' where $(S,i)$ seems meant ((a), (b) already concern proper morphisms)
- `en-04.tex`, 3.3.2.3, displayed formula: '$(fg)_{\ast}=(\bar{g}\,\bar{\bar{g}})_{\ast}(j'j)_{\ast}$' for '$(\bar{f}\bar{\bar{g}})_{\ast}$' (the compactification of $fg$ is $(\bar{f}\bar{\bar{g}})(j'j)$)
- `en-04.tex`, Proposition 3.3.4: 'a category $F$ cofibered over $S$' where 'fibered' seems meant (the data of 3.3.3 are fibered categories with functors $p^{\ast}$)
- `en-05.tex`, proof of Proposition 4.1.1, 3x5 diagram, third row, last entry: $K\otimes M$ where $K\otimes N$ is meant
- `en-05.tex`, Scholium 4.1.3 (b)(i): closing parenthesis missing in "(resp. $D^{+}(\Ss)$ est triangulée"; kept as printed
- `en-05.tex`, proof of Proposition 4.2.3, short exact sequences before (4.2.3.1): $0\to\mathcal{Z}^{n+1}(F)\to\Cc^{n}(F)\to\mathcal{Z}^{n}(F)\to 0$: $\mathcal{Z}^{n+1}(F)$ where $\mathcal{Z}^{n-1}(F)$ is meant
- `en-05.tex`, Lemma 4.2.8 (iii): $\forall x\in V$ where $\forall x\in X$ is meant
- `en-05.tex`, proof of Proposition 4.2.10, second paragraph: "on pose $K=K_3$": $K=K_3$ where $K_3=K$ is meant
- `en-05.tex`, proof of Proposition 4.2.13, prism diagram, bottom right entry: $f'_{\ast}K^{c'}_{2'}$ where $f'_{\ast}K^{c'}_{2}$ is meant
- `en-06.tex`, 4.3.1, proof (Lazard's theorem): the initial D of 'D. Lazard' is set in math mode ($D$. Lazard); kept as printed
- `en-06.tex`, 5.1.3.1: corrected branch prints (j_1 j_2)! with the ! not a subscript, for (j_1 j_2)_!; kept as printed
- `en-06.tex`, proof of Lemma 5.1.6, last sentence: 'zero outside U' where both sides of 5.1.5.2 live on Y and V is meant; kept as printed
- `en-06.tex`, Variant 5.1.12: R^1 f_! = R^1 \bar f_* \circ f_! with f_! where j_! is meant (compactification f = \bar f j); kept as printed
- `en-06.tex`, Variant 5.1.14: conditions (i) (ii) (iii) 'analogous to those of 5.1.4' where 5.1.8 is meant (the editors corrected the same reference in 5.1.11 but not here); kept as printed
- `en-07.tex`, Proof of Lemma 5.2.3, display defining c'_1, c'_2: \bar{g}_{2}^*\ast and {j'}_{2}^*\ast print a doubled star (for \bar{g}_2^{\ast}, {j'}_2^{\ast}); kept as printed
- `en-07.tex`, 5.3.1, last display: Rf_{\cl}=Rp_{\cl \ast} j_{\cl !} with Rf_{\cl} for Rf_{\cl !}; kept as printed
- `en-07.tex`, 5.4.1.5, 'Set ... L_{1}=g_{\ast}K': L_{1}=g_{\ast}K for L_{1}=g_{\ast}L; kept as printed
- `en-07.tex`, 5.4.1.5, following paragraph: L_{1}\rightarrow g_{\ast}K for L_{1}\rightarrow g_{\ast}L; kept as printed
- `en-07.tex`, 5.4.2, diagram of the compactifications: the corrected branch of \sisi{Y'\ar[l]_{q'}}{} is empty, so the top-right vertex Y' is missing (the arrows j_2 and g start from an empty cell); kept as printed
- `en-08.tex`, 5.5.2.1, display defining Sym^n: unbalanced parenthesis: no ')' closes "\Sym^{n}_{\Spec(A)}(\Spec(B)"
- `en-08.tex`, 5.5.2.6, formula (5.5.2.6.1): "\Gamma^{n'}(M)\otimes \Gamma^{n''}(M)" where \Gamma^{n'}(M')\otimes \Gamma^{n''}(M'') is meant
- `en-08.tex`, 5.5.7, first paragraph: "external tensor product of $n$ copies" where k copies are meant
- `en-08.tex`, 5.5.11, unnumbered display before (5.5.11.1): exponent "n_{i}-i_{\alpha}" where n_{\alpha}-i_{\alpha} is meant
- `en-08.tex`, 5.5.11, formula (5.5.11.2): "\Gamma^{k}_{\ext}(F'')" where \Gamma^{k_{2}}_{\ext}(F'') is meant
- `en-09.tex`, 5.5.12, diagram after (5.5.12.0), label of the lower horizontal arrow: TS^{n}_{\ext(v)} printed for TS^{n}_{\ext}(v)
- `en-09.tex`, 5.5.15, second paragraph, parenthesis "(apply 5.5.2.4 and the theorem of Eilenberg-Zilber-Cartier (...: Dold-Puppe [DP, 2.9 p. 213]).": the parenthesis opened before "apply" is never closed
- `en-09.tex`, 5.5.15, last display (|LGamma^k_ext(Delta)| = LGamma^k_ext(|Delta|)): extra closing parenthesis in \lvert L\Gamma^{k}_{\ext}(\Delta))\rvert
- `en-09.tex`, Lemma 5.5.16 (ii): "relatif à un isomorphisme de topos f", presumably for "morphisme de topos"; translated as printed ("isomorphism of topoi")
- `en-09.tex`, 5.5.19, composite defining (5.5.19.2), first line: L\Gamma^{n}_{\ext j!} printed for L\Gamma^{n}_{\ext}j_{!}
- `en-09.tex`, 5.5.19, composite defining (5.5.19.2), second line: R\Sym^n_s(\bar{u})_* with lower-case s for \Sym^n_S
- `en-09.tex`, proof of Lemma 5.5.22.2, first paragraph: "la dimension des flèches de u", presumably for "dimension des fibres de u"; translated as printed ("dimension of the arrows of u")
- `en-09.tex`, 5.5.22.4: "ses restrictions aux flèches géométriques de Sym^n_S(Y)", presumably for "fibres géométriques"; translated as printed ("geometric arrows")
- `en-09.tex`, 5.5.22.6: u_{i}:X_{1}\rightarrow Y_{i} printed for u_{i}:X_{i}\rightarrow Y_{i}
- `en-10.tex`, 5.5.25.5, second sentence: "it suffices to treat the case where $F$ is of the form $j_{!}A_{X'}$": $F$ for $K$ (the corrected branch of 5.5.25.4 renamed the sheaf $F$ to $K$ but left this occurrence)
- `en-10.tex`, proof of Lemma 5.5.26, end of the paragraph on the case p>0: "the geometric generic fiber $X_{\bar{\eta}}$ of $X$ over $S$": $X_{\bar{\eta}}$ of $X$ for $X'_{\bar{\eta}}$ of $X'$ ($X$ lives over $\Spec(k)$, the lifted curve $X'$ over $S$)
- `en-10.tex`, 5.5.29 b): "$\mathcal{G}_n$-equivariant sheaf": $\mathcal{G}_n$ for the symmetric group $\Sf_n$
- `en-10.tex`, 5.5.29, paragraph after b): "one then defines the functor $\Gamma^{m}_{\text{\rm ext}}$ as being the 0-th left derived functor of the functor $TS^{n}_{\ext}$": $\Gamma^{m}$ for $\Gamma^{n}$
- `en-10.tex`, proof of Proposition 5.5.34, step c), first sentence: "a complex $K_{0}$ of quasi-coherent modules on $S$": presumably on $X$ ($K$ is a complex of $\Oo_X$-modules)
- `en-11.tex`, 6.2.1, first paragraph: $f^{\ast}U=\prod_{i\in I}V_{i}$: \prod for \coprod (decomposition into open and closed parts)
- `en-11.tex`, diagram (6.2.1.2): $f_{!}f^{\ast}\Tt|U$: \Tt for \Ff
- `en-11.tex`, proof of 6.2.2, general case: $\Phi_{f_{x}}(S_{x})$ for $\Psi_{f_{x}}(S_{x})$
- `en-11.tex`, 6.2.3 (Var 3), diagram: $g_{!}h_{!}h^{\ast}g_{\ast}$: g_{\ast} for g^{\ast}
- `en-11.tex`, Lemma 6.2.3.1: 'sum of $\Tr_{f!}$ and $\Tr_{f''}$': \Tr_{f!} for \Tr_{f'}
- `en-11.tex`, 6.2.10, first sentence: $K\in \Ob^{-}(Y,\Aa)$: missing D, for $\Ob D^{-}(Y,\Aa)$
- `en-11.tex`, Lemma 6.3.2, diagram: $TS^{n}(\End(L')\oplus\Ens(L''))$: \Ens(L'') for \End(L'')
- `en-11.tex`, diagram (6.3.3.1): $\Gamma^{n}_A\Gamma^n_{B}(C)$: \Gamma^n_{B} for \Gamma^m_{B} (cf. $TS^{n}_A TS^{m}_B(C)$ in 6.3.3)
- `en-12.tex`, 6.3.8, first paragraph: unmatched closing parenthesis in '\textsc{Grothendieck} \cite{Gr})' (the corrected branch drops the opening bracket)
- `en-12.tex`, Proof of 6.3.11.1 b), last paragraph: 'and $\varphi$ by $\det u$', presumably for $u$ replaced by $\det u$
- `en-12.tex`, Prop. 6.3.12: 'CohenMacaulay' without hyphen, from the markup Cohen\sisi{-}Macaulay
- `en-12.tex`, Prop. 6.3.17 (ii): 'mutadis mutandis' for 'mutatis mutandis'
- `en-12.tex`, Paragraph after (6.3.17.1): '(in the sense of 6.2.17)', presumably for 6.3.17
- `en-12.tex`, Example 6.3.18, first display: closing parenthesis of \Spec( missing in the corrected branch
- `en-13.tex`, 6.3.21, proof paragraph after the proposition: "prendre $K=G_{Y}$": presumably $\Tr_{u}(K)=G_{Y}$ is meant
- `en-13.tex`, 6.3.23, proof b): "l'hensélisé de $\Sym^{n}_{T}(Y)$ en y": the point y is set in text, not math
- `en-13.tex`, 6.3.23, proof b): "un diagramme 6.3.23.3 avec $y=x(z)$": presumably $y=y(z)$
- `en-13.tex`, 6.3.23, proof b): exponent $(\dots)^{h+1}$ in $\Sym^{h\,n}_{T}((X^{h}_{u^{-1}(Z)}/Y^{h}_{Z})^{h+1})$, presumably $k+1$
- `en-13.tex`, 6.3.24.0: corrected branch reads $(u^K)_{n}$, presumably $(u^{\ast}K)_{n}$
- `en-13.tex`, 6.3.25.1: "Pour $X$ torseur sous $G$ sur $X$": presumably $K$
- `en-13.tex`, 7.0.4: $D(\sheafGamma(\bar{Y},\mathcal{A}))$: misplaced parenthesis, presumably $D(\sheafGamma(\bar{Y}),\mathcal{A})$
- `en-14.tex`, 7.1.3 a), first display: [[X_1,X_2|X]]_{[n]x[m]} = [X_1|X]_n x [X_2|X]_n: the second factor presumably carries the index m
- `en-14.tex`, 7.1.3 a), second display: [X_1|S]_n presumably for [X_1|X]_n
- `en-14.tex`, Construction 7.1.4: comma missing in (p_2,j_2g_2)
- `en-14.tex`, 7.1.4.1, first sentence: (p_2,j_2,f_2) for the pseudo-compactification of g, presumably (p_2,j_2,g_2)
- `en-14.tex`, Proof of Lemma 7.1.4.2.3, last sentence: R^+u_{f_1*} o j_{1!} o L^+\bar{u}_{p_1*} o R^+\bar{u}_{p_1*}: L^+\bar{u}_{p_1*} presumably for L^+\bar{u}_{p_1}^* (cf. the definition of R^{+(1)}f_! in 7.1.2)
- `en-14.tex`, 7.1.4.2, chain of isomorphisms (lines 2 and 3): j'_{2!} presumably for j''_{2!} (cf. diagram 7.1.4.2.1 and Lemma 7.1.4.2.3)
- `en-14.tex`, 7.1.4.4, first diagram: R^{+(12)}(fg)_1 and R^{+(1)}f_1 for (fg)_! and f_!
- `en-14.tex`, Construction 7.1.9, parenthetical proof: uses \bar{u}_{p_1} although the statement names the pseudo-compactification (\pi_1,j_1,f_1)
- `en-14.tex`, Proof of 7.2.1, spectral sequence: E_1^{pq} = (+) R^p(fj_P)_! j_P^*(F): R^p presumably for R^q
- `en-14.tex`, Proof of 7.2.2: unbalanced parenthesis in C^+(C^+(Mod(X,A_X))
- `en-14.tex`, Proof of 7.2.2, last paragraph: 'for every $\sim$', presumably 'for every n'
- `en-14.tex`, Proof of 7.2.4, spectral sequence diagram, top right: R^{p+q}f_l for R^{p+q}f_!
- `en-14.tex`, Proof of 7.2.4, spectral sequence diagram, bottom row: \pi'^{p}_1(g'^*(K)) presumably for \pi'^{p*}_1(g'^*(K)); R^+f'_! presumably for R^{p+q}f'_!

## Open doubts left by the reviewers

- `en-05.tex`: Possible source slips kept as printed without a misprint mark (as in the translation pass): 4.1.10 (iii) has target $D(S,\Cc)$ where 4.1.6/4.1.7 have $D(S,C)$ ($C$ the center of $\Aa$); in the proof of 4.2.10, $\tau_{\geq i}K_1$ and $K_2=\tau''_{\geq -N}K_1$ (probably $K$ and $K_1^{\ast}$); in 4.2.13, the direction of the $f$-morphism $u$, the missing ${f'}^{\ast}$ in $v'$ and $c'_{u,v}$, and $g^{\ast}$ for ${g'}^{\ast}$ in $K'_2={f'}^{\ast}L\otimes g^{\ast}K$.
- `en-07.tex`: After Lemma 5.2.5 the French says 'On laisse au lecteur le soin de le moduler'; 'moduler' is odd here (perhaps for 'rédiger' or 'détailler'). The English keeps it literally as 'the task of modulating it'. This is wording only, not mathematics.
- `en-11.tex`: Doubtful source readings left as printed and unmarked (each is uncertain): 'site fpqf' in 6.2.11.1, $j^{\ast}_{p}$ and $f_{p!}$ (perhaps $P$) in (6.2.10.3), $\Ff_x^{I_x}$ in the proof of 6.2.2, the reference to 6.2.8 in the proof of 6.2.9, and $\Psi$ without subscript $f$ at the end of 6.2.1
- `en-12.tex`: Prop. 6.3.12: the recomposition writes Cohen\sisi{-}Macaulay with one argument, so the corrected branch prints 'CohenMacaulay'; the English keeps it as printed with a misprint comment, but the coordinator may prefer to print 'Cohen-Macaulay'
- `en-12.tex`: French slips rendered in their evident sense and not marked: 'dépend que de' (missing 'ne') at the end of the proof of 6.3.11.1, '(iii) et conséquence' ('et' for 'est') after Prop. 6.3.15

<!-- notes -->
