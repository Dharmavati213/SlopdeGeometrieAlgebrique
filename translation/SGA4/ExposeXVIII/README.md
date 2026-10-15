# SGA 4, XVIII

The global duality formula. By P. Deligne.

French source (local only): `source/SGA4/SGA4_orig/tree/SGA4-HEAD-71766d9/18/18.tex`, body lines 49–5925 (heading lines 43–47), Orgogozo's recomposition at commit `71766d9`.

Build: `make -C translation/SGA4/ExposeXVIII` → `SGA4-XVIII.pdf`.

| Fragment | French lines | Translated and checked | Review 1 | Review 2 |
| --- | --- | --- | --- | --- |
| `en-01.tex` | 49–534 | yes | clean | — |
| `en-02.tex` | 535–1108 | yes | clean | — |
| `en-03.tex` | 1109–1817 | yes | clean | — |
| `en-04.tex` | 1818–2191 | yes | clean | — |
| `en-05.tex` | 2192–2960 | yes | clean | — |
| `en-06.tex` | 2961–3559 | yes | clean | — |
| `en-07.tex` | 3560–4397 | yes | clean | — |
| `en-08.tex` | 4398–4692 | yes | clean | — |
| `en-09.tex` | 4693–5598 | yes | clean | — |
| `en-10.tex` | 5599–5925 | yes | clean | — |

"Translated and checked": the translator ran the structural checker (`tools/check_chunk.py`) and compiled the fragment. Reviews compare the English with the French sentence by sentence; the count is the number of meaning-level problems (omissions, mistranslations, altered formulas, wrong `\sisi` branch) found and fixed. Scholarly proofreading remains outstanding.

## Misprints of the French kept as printed

Places where the corrected French reading is itself wrong. The English keeps the printed text and marks the line with a `% source misprint:` comment. The list is the reviewer's, who compared the English with the French; it has not been verified further, and some entries may be misreadings.

- `en-01.tex`, 1.1.1, paragraph defining F(i) for torsion sheaves (French line 141): "résiduelles de X": X printed outside math mode; kept as printed with a source-misprint comment
- `en-01.tex`, diagram (1.1.3.5), bottom row (French line 243): bottom-left term printed 𝛍_n, should be 𝛍_{n'} (kernel of x^{n'}); kept as printed with a source-misprint comment
- `en-01.tex`, proof of Proposition 1.1.6, Kummer morphism (French line 381): $\ZZ/n\rightarrow R^{1}p_{\ast}\ZZ/n(1)$: R^1 should be R^2; kept as printed with a source-misprint comment
- `en-01.tex`, proof of Proposition 1.1.6, density of X' (French line 418): $R^{2}(fj_{!})$ for $R^{2}(fj)_{!}$ (as in the next display); kept as printed with a source-misprint comment
- `en-02.tex`, proof of Lemma 1.2.3, final display: \Hom_{S}(\Spec (H^0(X,\Oo_{X}),G): one closing parenthesis is missing; kept as printed and marked with a TeX comment
- `en-02.tex`, proof of Lemma 1.2.6, first paragraph: the rigidity lemma is credited to Mumford but cited as \cite[6.1 p.~115]{6}, which is Serre's item; Mumford is item 4, as cited in the proof of 1.2.3. Kept as printed and marked with a TeX comment
- `en-02.tex`, proof of Lemma 1.2.8, first paragraph: \ZZ/\ell_{i}\sim 𝛍_{\ell i}: the subscript reads \ell i where \ell_{i} is meant; kept as printed and marked with a TeX comment
- `en-03.tex`, 1.3.3, second line of the display rewriting 1.3.3.3: \varphi_{\Ll_{2}.K}: period for comma in the subscript; kept, marked
- `en-03.tex`, 1.3.3, the identity after 1.3.3.4: \varphi_{\Ll_{1}}\otimes_{\Ll_{2},K} printed for \varphi_{\Ll_1\otimes\Ll_2,K}; kept, marked
- `en-03.tex`, 1.3.5, 'the section 1 of O(D)': the canonical section 1 of O(D) is typeset as \hyperref[XVIII.sec1]{1}, a link to section 1 of the exposé (recomposition error); kept, marked
- `en-03.tex`, 1.3.7, 'the sheaf f_*G_m is the torus': $f_{\ast}G_{m}$ for $f_{\ast}\GG_{m}$; kept, marked
- `en-03.tex`, 1.3.8.6, second item: 'For L an invertible sheaf on X' where L must live on Y (u^*L and <L,Tr_{X/Y}K] are formed); kept, marked
- `en-03.tex`, proof of 1.3.10, paragraph before Example 1.3.11: \langle x,\Psi(F)] for \langle \ast,\Psi(F)]; kept, marked
- `en-03.tex`, first N.D.E. after 1.3.12: $S=\Spec k[\epsilon]$ but $(T-\varepsilon)(T+\varepsilon)$: two different epsilons; kept as printed
- `en-04.tex`, 1.3.16.4, displayed align: right-hand sides read \Ll^{\otimes\deg(\Mm)} and \Mm^{\otimes\deg(\Ll)} where \Ll_0^{\otimes\deg(\Mm)} and \Mm_0^{\otimes\deg(\Ll)} (sheaves on S) are meant; kept as printed, marked with a TeX comment
- `en-04.tex`, proof of Lemma 1.3.18, last line of the eqnarray: unbalanced parenthesis in ((f_{1}f_{2})^{v_{x}(g_{2})}\cdot (g_{1}g_{2})^{-v_{x}(f_{1})} (a closing )(x) is missing); kept as printed, marked with a TeX comment
- `en-05.tex`, 1.4.8, definition of a biadditive functor: $\fprod{\Pp_{1}}{\Pp_{2}}{S}$: plain $S$ for the site $\Ss$
- `en-05.tex`, 1.4.8 b), diagram, bottom vertex: lowercase $f(y_1,x_2)+f(y_1,y_2)$ for $F(y_1,x_2)+F(y_1,y_2)$
- `en-05.tex`, 1.4.11 (II): 'an arrow from $x$ to y': the second y is not in math mode
- `en-05.tex`, proof of 1.4.13 (II), item (d): 'with coordinates $K_{i}$' for $k_{i}$
- `en-05.tex`, proof of 1.4.13 (II), consequence of (h): $\ell^{-1}(0,x,x)$ with a comma for $\ell^{-1}(0;x,x)$
- `en-05.tex`, proof of 1.4.18: $\Ob C^{[-1,0]}(S)$: plain $S$ for the site $\Ss$
- `en-05.tex`, 1.4.22: 'addition de Brauer', probably for 'addition de Baer' (Baer sum of extensions)
- `en-06.tex`, 1.5.3, diagram (1.5.3.6), right vertical arrow: label printed as Tr_u without backslash (italic Tr) instead of \Tr_u; kept as printed
- `en-06.tex`, Lemma 1.5.7: the parenthesis opened before 'ou sur S_fppf' is never closed; kept as printed
- `en-06.tex`, 1.5.10.4: affine line written g:\EE^{1}_{s}\rightarrow S with lowercase s where \EE^{1}_{S} is meant (cf. 1.5.12); g' is used without being defined
- `en-06.tex`, 1.5.10, N.D.E. on the general position argument: '(m_i,k) verifie (1.5.10.2)': condition (1.5.10.4) on pairs is meant, as in Lemma 1.5.11 (I)
- `en-06.tex`, Lemma 1.5.11, first sentence: 'faisceau inversible sur X' where \bar{X} is meant (L is trivialized along Y, cf. 1.5.10)
- `en-06.tex`, 1.5.12, before (1.5.12.2): '(pour i=0,1)' where the indices are i=1,2
- `en-06.tex`, 1.5.12, formula (1.5.12.3): \id_{\Tr_{E/S}}(K) where \id_{\Tr_{E/S}(K)} is meant
- `en-06.tex`, 1.5.15, second case (before (1.5.15.2)): 'faisceau inversible sur X_1' where \bar{X}_1 is meant (L is rigidified along Y_1)
- `en-07.tex`, 1.6.5, second paragraph: $\sheafPic_{\mathfrak{m},X/k}$ where $\sheafPic_{\mathfrak{m},\bar{X}/k}$ is presumably meant (m is the ideal of Y in \bar{X}; the subgroup and the display use \bar{X}); kept as printed, TeX comment added in review
- `en-07.tex`, 1.6.5, sentence before diagram 1.6.5.1: stray period after the reference XVII 6.3 ('6.3. et')
- `en-07.tex`, 1.6.6, second proof, characteristic p paragraph: 'une section s'_i de \bar{X} sur W(k)' where \bar{X}_1 is presumably meant
- `en-07.tex`, Lemma 2.3: unclosed parenthesis in '(EGA IV 6.8.1 et 12.2.1 (vii)'
- `en-07.tex`, 2.7.1: R^{p+q}(fg)!F for R^{p+q}(fg)_{!}F
- `en-07.tex`, Theorem 2.9 (Var 2), second diagram: g^{\ast F} for g^{\ast}F in the lower right corner, and arrow labels Tr_{f'}, Tr_f written without \Tr
- `en-07.tex`, 2.9 e), before diagram 2.9.3: unmatched '.)' after the reference XVII 6.2
- `en-08.tex`, 2.11, Künneth isomorphism display: Rf_{!}(Z/n) ... Rg_{!}(Z/n): Z/n printed for \ZZ/n (twice); kept as printed
- `en-08.tex`, Lemma 2.14.2, statement: f_i : K_i -> K_{i+i} printed for K_{i+1}; kept as printed
- `en-08.tex`, Proof of Lemma 2.14.2, last paragraph: 'the diagram 2.12.3 relative to K_{2k}' refers to diagram 2.14.3; kept as printed
- `en-08.tex`, Corollary 2.14.4, definition of the arrow t: \sigma_{\geq 2d}Rf'_{V} and H^{2d}(Rf'_{V}...) printed for Rf'_{V!} (twice); kept as printed
- `en-08.tex`, Proof of 2.14, first commutative diagram after 'The following diagram is commutative': Rf'\ZZ/n(d) for Rf'_{!}\ZZ/n(d) and Rh'_1 for Rh'_{1!}; kept as printed
- `en-08.tex`, Proof of 2.14, last paragraph: Rf_{W}\ZZ/n(d) and R^{i}f_{W}\ZZ/n(d) printed for Rf_{W!}, R^{i}f_{W!}; kept as printed
- `en-09.tex`, 3.1.4.4 (diagram, bottom row): \Hom(Rf_!K,L[-1] lacks its closing parenthesis
- `en-09.tex`, Remark 3.1.5 (last display): \Hom_{K(X)}(K',L') printed for \Hom_{K(X)}(K',f^{!}_{\bigdot}L')
- `en-09.tex`, Proof of Proposition 3.1.10, after 3.1.10.2: 'For V=X, this is none other than 3.1.4.3': V=X for V=S (V runs over S_et; for V=S, 3.1.10.2 is 3.1.4.3)
- `en-09.tex`, Lemma 3.1.10.3 (diagram, bottom left): stray comma in \Hom(k^{\ast}_X,K, Rf^{!}_Vk^{\ast}_XL)
- `en-09.tex`, 3.1.14 (diagram of the cofibered category): all four vertices printed X (for S, X, S', X')
- `en-09.tex`, 3.1.14 a): parenthesis opened before 'with the same definition by transposition of (3.1.14.1)' is never closed
- `en-09.tex`, 3.1.16 (after 3.1.16.1): the morphism is written U (for u) in 'If U: K_1 -> K_2 ... then U induces', and the objects are referred to as (3.1.11.1) for (3.1.16.1)
- `en-09.tex`, Proposition 3.1.17 (iii): 'morphism of objects (3.1.11.1)' for (3.1.16.1)
- `en-09.tex`, Example 3.1.18: unbalanced ')' after '(3.1.4.7)' in 'let us set (3.1.4.7))'
- `en-10.tex`, 3.2.1.1 (second line of the display): "\varphi !" printed for \varphi_{!} in j_{!}R^{2d}\varphi ! \ZZ/n
- `en-10.tex`, 3.2.1.1 (last line of the display): \ZZ/N(-d) printed for \ZZ/n(-d), and an unmatched closing parenthesis in K''(U,V,\varphi))
- `en-10.tex`, 3.2.1.2: Rk^{!} printed for RK^{!} (the functor defined in 3.1.16)
- `en-10.tex`, 3.2.4, diagram (top left entry): unbalanced parentheses in h^{\ast}(g^{\ast}L(d_2)[2d_2])(d_1)[2d_1])
- `en-10.tex`, 3.2.6: reference to "the isomorphism 3.2.5.1", which is not a numbered formula (the adjunction isomorphism of Theorem 3.2.5 is meant); kept as plain text as printed

## Changes made only so that the TeX compiles

- `en-02.tex`: Added, as the first two lines of the fragment, a TeX comment and \providecommand{\acorriger}[1]{\csname nde\endcsname{#1}}: \acorriger is defined by \newcommand{\acorriger}[1]{\nde{#1}} in the body of 18.tex (kept in en-01.tex), so chunk 2 compiled alone fails with 'Undefined control sequence' at the N.D.E. of 1.2.7 (same error in the French build of the chunk). The \providecommand is a no-op in the full exposé build; \csname nde\endcsname is used instead of \nde in the definition so that the checker's editor's-note count (13) still matches the French. No mathematics changed.
- `en-03.tex`: Proposition 1.3.4 diagram: \rotatebox{-50}{$\Arrowvert$} -> \rotatebox{-50}{$\Vert$}. unicode-math rejects the legacy symbol \Arrowvert; the same error is in the French log (fr-XVIII-03/chunk.log lines 1302, 1320) although the harness summary missed it there because the file path wrapped. \Vert is the same double bar.
- `en-07.tex`: Added two lines at the top of the fragment, a TeX comment and \providecommand{\acorriger}[1]{\csname nde\endcsname{#1}}, as en-02.tex does: \acorriger is defined by \newcommand in the body of chunk 1 (en-01.tex, as in 18.tex), so this chunk compiled alone fails with 'Undefined control sequence' at the N.D.E. of 1.6.2. The same error occurs in the French build of the chunk; the harness does not report it there only because the long file path wraps the log line. The \providecommand does nothing in the full exposé build, and \csname nde\endcsname keeps the checker's \nde count equal to the French count. No mathematics changed.

## Open doubts left by the reviewers

- `en-02.tex`: The French writes \AA^1 in the N.D.E. to the proof of Lemma 1.2.6. Neither the source nor sga4-en.sty redefines \AA, so it prints as the letter Å, and the compile reports a missing glyph Å x2. This comes from the source macro, not from the translation; the math is kept character for character.
- `en-03.tex`: Proposition 1.3.4 diagram: the English keeps \rotatebox{-50}{$\Vert$} where the French has $\Arrowvert$, a compile fix made at translation (verified: unicode-math raises an error on the legacy \Arrowvert under sga4-en.sty). This is the source of the checker's single math WARNING; the French symbol could be restored if sga4-en.sty were to map \Arrowvert.
- `en-03.tex`: First N.D.E. after 1.3.12: $\AA^1_S$ is kept verbatim but prints a text Å (missing-glyph warning), because \AA is not defined as a math macro in sga4-en.sty (same as in en-02).
- `en-05.tex`: 1.4.22 'pour l'addition de Brauer' is translated as printed ('the Brauer addition'). The addition of extensions is the Baer sum, so this is probably a slip for 'Baer'. I could not check the original printing, so it is marked as a probable source misprint, not corrected.
- `en-06.tex`: Source slips translated as printed and not marked: 1.5.10.2 says 'equal to 1 on Y' where Y_s seems meant; 1.5.10.1, 1.5.10.2 and the N.D.E. to 1.5.10 speak of sections over X_s equal to 1 on Y_s, where \bar{X}_s seems meant (Y_s is not in X_s).
- `en-06.tex`: The French N.D.E. to 1.5.10 has a grammatical slip ('du fait la deuxieme partie', missing 'que'); rendered as 'the fact that'.
- `en-07.tex`: The French writes \AA^{d} in 2.6 and in 2.9 a). Neither the source nor sga4-en.sty redefines \AA, so it prints as the letter Å, and the compile reports 'missing glyph Å U+00C5 x2'. The French build gives the same message, so this comes from the source macro, not from the translation; the math is kept character for character.
- `en-07.tex`: The first two lines of en-07.tex (a TeX comment and \providecommand{\acorriger}[1]{\csname nde\endcsname{#1}}) are a compile fix carried over from the translation pass, as in en-02.tex: \acorriger is defined only in the body of chunk 1. They do nothing in the full exposé build.

<!-- notes -->
