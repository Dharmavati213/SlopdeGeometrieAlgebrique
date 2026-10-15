# SGA 4, V

Cohomology in topoi. By J.-L. Verdier.

French source (local only): `source/SGA4/SGA4_orig/tree/SGA4-HEAD-71766d9/05/05.tex`, body lines 54–4407 (heading lines 48–52), Orgogozo's recomposition at commit `71766d9`.

Build: `make -C translation/SGA4/ExposeV` → `SGA4-V.pdf`.

| Fragment | French lines | Translated and checked | Review 1 | Review 2 |
| --- | --- | --- | --- | --- |
| `en-01.tex` | 54–801 | yes | clean | — |
| `en-02.tex` | 802–1361 | yes | clean | — |
| `en-03.tex` | 1362–2047 | yes | clean | — |
| `en-04.tex` | 2048–2703 | yes | clean | — |
| `en-05.tex` | 2704–3430 | yes | clean | — |
| `en-06.tex` | 3431–4407 | yes | clean | — |

"Translated and checked": the translator ran the structural checker (`tools/check_chunk.py`) and compiled the fragment. Reviews compare the English with the French sentence by sentence; the count is the number of meaning-level problems (omissions, mistranslations, altered formulas, wrong `\sisi` branch) found and fixed. Scholarly proofreading remains outstanding.

## Misprints of the French kept as printed

Places where the corrected French reading is itself wrong. The English keeps the printed text and marks the line with a `% source misprint:` comment. The list is the reviewer's, who compared the English with the French; it has not been verified further, and some entries may be misreadings.

- `en-01.tex`, Proposition 0.5, item c): the parenthesis opened at '(hence commutes with ...' is never closed
- `en-01.tex`, Proof of Proposition 1.2, last part: 'injective abelian sheaf I': the first I is set in text, not math ($I$)
- `en-01.tex`, Proof of Proposition 1.3.2: $i_\ast i^\ast (i_\ast M_A P)$: 'M_A P' for 'M \otimes_A P'
- `en-01.tex`, Formula (1.5.4): '\Vois(-x)' for '\Vois(x)'
- `en-01.tex`, Proof of Proposition 1.5, after (1.5.4): $\Hom(x^{\ast}_V(w), N)$: lowercase 'w' for the neighborhood 'W' of the preceding formula
- `en-01.tex`, 1.6.2, proof of 1): $\otimes_{A_\ast}$ for $\otimes_{A_x}$; $x_{V_\ast}$ for $x_{V\ast}$; the last $\otimes_{A_x}$ inside $x^\ast_V(\dots)$ is presumably $\otimes_{A/V}$
- `en-01.tex`, 1.6.2, proof of 2): $P'_{x_i} \otimes_{A_x} M_x$ for $P'_{x_i} \otimes_{A_{x_i}} M_{x_i}$
- `en-01.tex`, Proof of Proposition 1.7: $x^\ast_V - j^\ast(x / V)^{\ast}$: '-' for '='
- `en-01.tex`, Proof of Proposition 1.9, second display: $\ZZ_A$ for $\ZZ_X$ (twice)
- `en-02.tex`, 1.10, definition of S_n(U), of s(g) and (1.10.2): products written U_{f(1)} x_X ... x_X U_{f(n)} although Delta_n = {0,...,n} (should start at U_{f(0)})
- `en-02.tex`, 2.3.2, last display: spurious S in the index of varprojlim_{C/S}^q on the right-hand side (should be C); flagged by the editors
- `en-02.tex`, 2.3.3, diagram of A_bullet: A_{U_i x_X U_j}: letter x for \times_X
- `en-02.tex`, Corollary 2.3.5: m'_i : U_i -> H'_{phi(i)} for U'_{phi'(i)}
- `en-02.tex`, Corollary 2.3.5: phi^q, phi'^q : H^q(U, M) -> H^q(U', M): arrow reversed (a morphism U -> U' induces H^q(U', M) -> H^q(U, M))
- `en-02.tex`, Exercise 2.3.6 a): 0 < 1 < n for 0 < i < n
- `en-02.tex`, Exercise 2.3.6 g): varprojlim_C for varinjlim_C (four times: functor declared right exact with left derived functors, cf. h)); misplaced parenthesis in H_q(ST_bullet(M) \sim H_q(C, M))
- `en-02.tex`, Exercise 2.3.6 h): U_! for u_!
- `en-02.tex`, Exercise 2.3.6 i): locally constant presheaf M on C° for \check{M}; ST.(C°, \check{M}) for ST_bullet(C°, \check{M})
- `en-02.tex`, 2.4.1: C^\wedge (twice) for the topos of sheaves C^\sim; H^q(X, M) = H^q(X, M), an epsilon probably missing (H^q(epsilon X, M)); flagged by the editors
- `en-02.tex`, (2.4.6.1): unbalanced parenthesis after \check{\Hh}^q(M))
- `en-02.tex`, 2.5.1: $V$-topos for 𝒱-topos and $U$-faisceaux for 𝒰-faisceaux
- `en-02.tex`, 2.5.2: H^q(R, \Hh^q(M)) probably for H^p(R, \Hh^q(M)) (cf. the E_2 term of 3.2.1, which refers back to 2.5.2)
- `en-02.tex`, 2.5.2, last sentence: stray parentheses around the references, printed '(2.5.1.2)) and from ((2.4.5.4)'
- `en-03.tex`, Proof of Prop. 3.1, first Hom: \Hom_{C^{}\wedge_{A, 𝒱}} printed for \Hom_{C^{\wedge}_{A, 𝒱}}
- `en-03.tex`, Proof of Prop. 3.1, last sentence: \Hom_{C_{A, 𝒱}} printed for \Hom_{C^{\wedge}_{A, 𝒱}}
- `en-03.tex`, Thm. 3.2, final parenthesis: C^{\wedge}_V and 'where V' printed for 𝒱; one unmatched closing parenthesis
- `en-03.tex`, Cor. 3.4, (3.4.3) and (3.4.4): edge morphisms printed as \Hh^q(M) -> \Hh^q(M) and H^q(X,M) -> H^q(X,M); the source should carry the Čech check
- `en-03.tex`, Exercise 3.6, item 3): sentence garbled as printed (the recomposition flags its punctuation and parenthesization); translated as printed
- `en-03.tex`, Cor. 4.5 ii): family printed with both letters, '𝒳 \mathfrak{X} = (X_i -> X)'
- `en-03.tex`, Proof of Cor. 4.5: 'the equivalence i) <=> ii) of 4.2' (hyperref V.subsec4.2): the equivalence is that of 4.3
- `en-03.tex`, 4.6, last sentence: 'exercise 4.1.3' for 4.13
- `en-03.tex`, Proof of Prop. 4.9 1): 'one has H^q(u^*(𝒳), F) for q > 0' with '= 0' missing
- `en-03.tex`, Proof of Prop. 4.9 1), chain of equalities: parentheses misplaced in H^q(C^∙(u^*(𝒳 , F))
- `en-03.tex`, Proof of Prop. 4.9 2): unmatched closing parenthesis after the reference 5.3.2
- `en-03.tex`, Proof of Prop. 4.10 2), display: H^q(\Hom_{\ZZ}^{∙}(C_∙(𝒳), \Hhom_A(F, G)) lacks one closing parenthesis
- `en-03.tex`, Proof of Prop. 4.11 2): garbled doubled sentence: 'The sheaf of sections of F with support in Z is then the inclusion morphism.' before the correct sentence
- `en-03.tex`, Exercise 4.17, second sentence: garbled: 'Denote by ε : C~_𝒰 -> C~_𝒱 the corresponding categories of sheaves and the canonical injection'
- `en-03.tex`, 5.0, first sentence: 'u_* = E -> E' printed for u_* : E -> E'
- `en-03.tex`, Prop. 5.1 3): u_{/X} printed for u_{/X'}
- `en-03.tex`, Proof of Prop. 5.1, first display: u_* ≃ a u^∧_* {}^{0}: the \Hh of \Hh^0 is missing (the recomposition flags it 'sens ?')
- `en-03.tex`, Proof of Prop. 5.1, second sentence: u^{\wedge}_x printed for u^{\wedge}_\ast
- `en-04.tex`, (6.1.2): $\Eext^q_A(F, G)$ for $\Eext^q_A(M, N)$
- `en-04.tex`, 6.3, first paragraph: sheaf version of the derived functors written $H^q_Z(⋅)$ for $ℋ^q_Z(⋅)$
- `en-04.tex`, 6.3, footnote: 'cité p-80 plus bas': 'p-80' for 'p. 80' (kept as 'cited p-80 below')
- `en-04.tex`, (6.3.5): right-hand side $ℋ^{0}_{Z_{/X}}(E_{/X}, M|X)$ for $H^{0}_{Z_{/X}}(E_{/X}, M|X)$
- `en-04.tex`, (6.4.1): left-hand side $ℋ^{0}_Z(M)|X$ for $ℋ^q_Z(M)|X$
- `en-04.tex`, (6.5.2): $R^{q-1}j_x(M|U)$: $j_x$ for $j_\ast$
- `en-04.tex`, footnote to (6.5.3): $H^q_Z(E, N)$ for $H^q_Z(E, M)$
- `en-04.tex`, proof of 6.6: 'acyclique pour $H^{0}_Z(X;M)$': semicolon and $M$ for the functor $H^{0}_Z(X, ⋅)$
- `en-04.tex`, Proposition 6.7, display: $H^{0}_Z(\Hhom_A(M, N))$ for $ℋ^{0}_Z(\Hhom_A(M, N))$ (sheaf isomorphisms)
- `en-04.tex`, 6.8, after (6.8.5): $\Ext^q_{A, Z}(X, M, N)$: comma for semicolon after $X$
- `en-04.tex`, (6.8.6), second line: $𝒩^{0}_Z(N)$ for $ℋ^{0}_Z(N)$
- `en-04.tex`, (6.9.2): abutment $\Ext^{p+q}_{A, Z}(M, N)$ for $\Ext^{p+q}_{A, Z}(X;M, N)$; second line $'E^{p, q}_Z$ for $'E^{p, q}_2$ and $\Eext^q_{AZ}$ for $\Eext^q_{A, Z}$
- `en-04.tex`, proof of 6.10, display: $\Ext^Q_A$ for $\Ext^q_A$
- `en-04.tex`, (6.13.6): $H^{0}((X, \Eext^{0}_A(M, N))$: doubled parenthesis and missing subscript, for $H^{0}_{\Phi}(X, \Eext^{0}_A(M, N))$
- `en-04.tex`, (6.13.7), first line: $H^{0}_{\Phi} \simeq ℋ^{0}_Z$ for $ℋ^{0}_{\Phi} \simeq ℋ^{0}_Z$
- `en-04.tex`, (6.13.8): $\Eext^q_{A, \phi}$ (lowercase phi) for $\Eext^q_{A, \Phi}$
- `en-04.tex`, (6.14.1): $H^{0}_{\Phi}(N)$ for $H^{0}_{\Phi}(E, N)$
- `en-04.tex`, (6.15.1): presumably $E_2^{p,q} = H^p_{\Phi}(E, ℋ^q_{\Phi}(N))$ for $H^p(E, ℋ^q_{\Phi}(N))$ (inductive limit of (6.4.2), as the proof says)
- `en-04.tex`, (6.15.2): $\text{\rm Exp}^{p+q}_{A, \Phi}$: 'Exp' for 'Ext'
- `en-04.tex`, 7.1.0: $i_n : 𝚫[n] \to \Delta$: $\Delta$ for $𝚫$
- `en-04.tex`, Proposition 7.1.2 1): presumed: $\cosk_n \to \cosk_n\cosk_m$ is an isomorphism for $n \leq m$, not for '(resp. $n \geq m$)' as printed (or read $\cosk_m \to \cosk_n\cosk_m$)
- `en-05.tex`, 7.2.0, first paragraph: "objet semi-simplicial $K$ de $k$": $k$ for $E$
- `en-05.tex`, 7.2.0, definition of acyclic: the same condition $H_i(K, M) = 0$ is stated twice (the second presumably $H_i(K)$)
- `en-05.tex`, proof of 7.2.1: $K_{∙}n$ for $K_{∙}[n]$
- `en-05.tex`, proof of 7.2.1, after (7.2.2): "$P$." for $P_{∙}$
- `en-05.tex`, proof of 7.2.1: "theoreme d'Hurwitz" for Hurewicz
- `en-05.tex`, proof of 7.2.1, last sentence: "se releve en un morphisme dans $L_∙$" for "dans $K_∙$"
- `en-05.tex`, 7.3.1.1, HR3): "isomorphisme couvrant", presumably "morphisme couvrant"
- `en-05.tex`, 7.3.1.6, first sentence: $\sheaf{\Delta}_n^c$ for $\sheaf{\Delta}_n$
- `en-05.tex`, 7.3.1.6, second sentence: parenthesis "(a valeur dans ..." never closed
- `en-05.tex`, 7.3.5: "dedaignons" for "designons"
- `en-05.tex`, proof of 7.3.6: arrow labelled (x) in the diagram but called $(\ast)$ in the text
- `en-05.tex`, 7.3.7, first sentence: $HR_P$ for $HR_p$
- `en-05.tex`, 7.4.0, before (7.4.0.3): comma before capitalized "Comme"
- `en-05.tex`, 7.4.1 3): the monomorphism $\Hvr{r}(C, G) \to H^q$ is drawn with $\xrightarrow{\sim}$ and has target $H^q$ for $H^r$
- `en-05.tex`, 7.4.1 4): $\Hvv{q}(G, G)$ for $\Hvv{q}(C, G)$
- `en-05.tex`, 7.4.2 2): $i_{0} \in l$ for $i_{0} \in I$
- `en-06.tex`, 8.1.0, first item: '$U \in \Ob$' with the category $\Bb$ missing
- `en-06.tex`, Definition 8.1.1: ($\Ll0$): $\lambda \in \Ob \Ll_V$ for $\Ll_U$; ($\Ll1$): family $(\Ss_i)$ for $(\lambda_i)$; ($\Ll2$): $\Ss \rightrightarrows \mu$ for $\lambda \rightrightarrows \mu$, $p(\psi_j) \neq f_j$ for $=$, stray comma in $\phi_1, \psi_j$, statement ends with a comma
- `en-06.tex`, 8.1.1.1: 'fibered over $\Ss^{\ast}$' for $\Ss$; $\Ob S$ for $\Ob \Ss$; labels $(\Ll_\ast 0)$, $(\Ll_1)$, $(\Ll_2)$ for $(\Ll0)$, $(\Ll1)$, $(\Ll2)$
- `en-06.tex`, Definition 8.1.2.1: 'La catégorie dans systèmes' ('dans' for 'des'), rendered 'The category of'
- `en-06.tex`, Definition 8.1.4 (CF2): $f(\lambda)$ for $F(\lambda)$; covering written $f_j : U_j \rightrightarrows U$
- `en-06.tex`, Proposition 8.1.5: unbalanced parentheses in $\Hom (c_{\Ll} ({}_X), X_{F(\lambda)})_{\lambda \in \Ll} )$
- `en-06.tex`, Lemma 8.1.6: 'est' for 'et' (rendered 'and'); hypothesis has $\lambda'_i$, the diagram $\lambda_1$, $\lambda_2$
- `en-06.tex`, proof of 8.1.5: $(X_{\mu})_{\mu \in \Ll}$ for $\mu \in \Mm$ and $X_{F(\mu)}$ for $X_{\mu}$; ':' for '=' in $\phi_{\mu, j} : \phi_j \circ \psi_{\lambda j}$; 'commutative diagram in' with no object; $\phi_{\mu, n}$ for $\phi_{\mu, j}$; final '$\psi = F^{\ast}$' for '$\psi = F^{\ast}\phi$'
- `en-06.tex`, proof of 8.1.7: 'est' for 'et' (rendered 'and'); final period missing after 'for $\Ll'$'; $\Ss_X$ for $\lambda_X$ (twice)
- `en-06.tex`, proof of Lemma 8.1.8: (ii): $\Ll_{U_j}$ for $\Ll'_{U_j}$, $E_{V_j}$ for $E_{U_j}$ (also in (v)); (iii): $(\Ll3)$ for $(\Ll2)$; (v): label '((v)', stray comma in '$\phi_{0}$, $\psi_j = \phi_1 \psi_j$'
- `en-06.tex`, 8.1.9.0: $\Ss^{0}$ presumably for $\Ll^{\circ}$
- `en-06.tex`, 8.1.10: the morphism of sites $\Tt \to \Ss$ is not named $q$ although $q^{\ast}$ is used; target written $(V',\phi', U', \lambda')$ for $(V', U', \phi', \lambda')$
- `en-06.tex`, proof of Lemma 8.1.11: $\Hom p_{ij}$ for $\Hom_{p_{ij}}$ and $q^{\ast}(P_{ij})$ in the diagram; '$f = (f, g_i, h_i)$'; $U1$, $q^{\ast} U_2$ for $U^1$, $U^2$; $(\lambda_1 \chi_j, h_2 \chi_j)$ and '$h$, $\chi_j = h_2 \chi_j$' for $h_1 \chi_j$; ($\Ll_2$) for ($\Ll2$)
- `en-06.tex`, proof of Proposition 8.1.12: $t_x$ for $t_{\ast}$; sentence begins in lower case ('hence by the comparison lemma'); $\Ss^1$, $\Ss^2$, $\Ss_j$, $\Ss_k$ for $\lambda^1$, $\lambda^2$, $\lambda_j$, $\lambda_k$; '2' for $\lambda^2$ in the diagram of (i); '$\Ob {\ }^{\ast}_U$' (letter missing), $\Ss$ for $\lambda$ and second $\mu$ for $\mu'$ in the diagram of (ii); (iv) $\overline{g}$ presumably for $\overline{f}$
- `en-06.tex`, 8.1.13.0: '$(q_{\ast} \mathsf{e})_U = \mathsf{e}_q x_{U}$' garbled; the sentence 'If $(X_{\lambda})$ ... by the formula' lacks its main clause; $\mathsf{L^{x}}$ for $\Ll^{\ast}$
- `en-06.tex`, Proposition 8.1.13.1: '=' missing between the two limits
- `en-06.tex`, paragraph before 8.1.14 and 8.1.14: 'indexed by $\lambda^{\ast}$' for $\Ss^{\ast}$; statement ends with '..'
- `en-06.tex`, 8.2.0: morphism of '$\Ff/U$-faisceaux' ($\Ff$ is a sheaf; presumably $\Tt/p^{\ast}U$); 'over $s$' for $\Ss$
- `en-06.tex`, proof of 8.2.2, Proposition 8.2.6, Lemma 8.2.8: $s/U$, $s/V$ for $\Ss/U$; 'Propositions 8.1.13' for 8.1.13.1
- `en-06.tex`, Lemma 8.2.3: $\varprojlim_{U} a \Ff_U$ for $\varinjlim_{U}$
- `en-06.tex`, Proposition 8.2.7 and its proof: 'un $\Oo_T$-Modules' (plural, twice), rendered singular; 'hypotheses made in 2.6' (presumably 8.2.6); $P^{\ast}$ for $p^{\ast}$ in the display after 8.2.8
- `en-06.tex`, Lemma 8.2.10 and proof: 'cas' for 'car' (rendered 'since'); the diagram has $\Ff_1$, $\Ff_2$ where the presentation has $\Ff_0$, $\Ff_1$
- `en-06.tex`, proof of Theorem 8.2.12: period missing after the first display; $(\mathsf{e} \mathfrak{F} 2)$ for $(C \mathfrak{F} 2)$; $\Ll_2$ for $\Ll_0$ in the last display
- `en-06.tex`, bibliography: [4] '1'I.H.E.S' (digit 1 for l'), rendered 'of the I.H.E.S'; [6] 'Homotopie Theory and Calculus of Fraction' as printed; [7] 'Herman' for 'Hermann'; [16] 'Séminaire Cartan 1957-1957'; [17] 'D.Sullivan'

## Open doubts left by the reviewers

- `en-04.tex`: Two flagged misprints are presumptions from the mathematics, not certainties: (6.15.1) E_2 printed H^p_Phi(E, H^q_Phi(N)) where the proof (limit of 6.4.2) gives H^p(E, H^q_Phi(N)); 7.1.2 1) '(resp. n >= m)' for cosk_n -> cosk_n cosk_m, which is an isomorphism for n <= m. Both kept as printed with a '% source misprint' comment.
- `en-04.tex`: 'de caractère local' is now 'local in nature' throughout this chunk per the harmonized CONVENTIONS table; en-03 (lines 469-526, around exer. 4.15) still says 'of local character' and should be aligned by its reviewer.

<!-- notes -->
