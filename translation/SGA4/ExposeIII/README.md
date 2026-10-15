# SGA 4, III

Functoriality of categories of sheaves. By J.-L. Verdier.

French source (local only): `source/SGA4/SGA4_orig/tree/SGA4-HEAD-71766d9/03/03.tex`, body lines 33–1548 (heading lines 27–31), Orgogozo's recomposition at commit `71766d9`.

Build: `make -C translation/SGA4/ExposeIII` → `SGA4-III.pdf`.

| Fragment | French lines | Translated and checked | Review 1 | Review 2 |
| --- | --- | --- | --- | --- |
| `en-01.tex` | 33–765 | yes | clean | — |
| `en-02.tex` | 766–1548 | yes | clean | — |

"Translated and checked": the translator ran the structural checker (`tools/check_chunk.py`) and compiled the fragment. Reviews compare the English with the French sentence by sentence; the count is the number of meaning-level problems (omissions, mistranslations, altered formulas, wrong `\sisi` branch) found and fixed. Scholarly proofreading remains outstanding.

## Misprints of the French kept as printed

Places where the corrected French reading is itself wrong. The English keeps the printed text and marks the line with a `% source misprint:` comment. The list is the reviewer's, who compared the English with the French; it has not been verified further, and some entries may be misreadings.

- `en-01.tex`, Paragraph 1.11 (heading): paragraph numbered 1.11 for 1.1.1 (\setcounter{subsection}{10}), as in the original; the recomposition's editors flag it in a TeX comment
- `en-01.tex`, Proof of 1.2, i) => iv) diagram and both diagrams of iv) => ii): arrow label u^{S} for u^{s} (3 times)
- `en-01.tex`, Proof of 1.2, iv) => ii), after the first diagram: reference '(1.4 3))' (\hyperref[III.rem1.4]); Remark 1.4 has no item 3), probably I 5.4 3)
- `en-01.tex`, Proof of 1.2, iv) => ii), last diagram: bottom right vertex 'C',' (with a stray '&') for C' tilde (sheaves)
- `en-01.tex`, Proof of 1.2, iv) => ii), last paragraph: u^s\underline{a}(V) for u^s\underline{a}(v)
- `en-01.tex`, 1.2.1, first line: 'u^s of 2.2 iv)' (\hyperref[III.prop2.2]) for 1.2 iv)
- `en-01.tex`, Proposition 1.3, first line: '$U$-site' for 𝒰-site
- `en-01.tex`, Proof of 1.5, diagram (*): top right vertex C'^_{\underline{V}} for C'^_{\underline{U}}
- `en-01.tex`, Proposition 1.6, footnote 1: 'il suffit que $n$ commute' for $u$
- `en-01.tex`, Proof of 1.6, iii) => i), first exact diagram: closing parentheses missing: F(u(X) and F(u(X_i\times_X X_j)
- `en-01.tex`, Proof of 1.6, iii) => i), second exact diagram: X_i\times_X X_J for X_j
- `en-01.tex`, Proposition 1.7 2): \underline{a}'_{\gamma} u'_{\gamma !} for u_{\gamma !}
- `en-01.tex`, Proposition 1.7 4), diagram: arrow label u_{Y}^{s} for u_{\gamma}^{s}
- `en-01.tex`, Proposition 1.7 5): '\esj^{\sim} (resp. \esj^{\sim})' for '(resp. {\esj'}^{\sim})'
- `en-01.tex`, Proposition 1.7, last paragraph: 'si $V$ est un univers' for 𝒱
- `en-01.tex`, Proposition 1.7, diagram (1.7.1): arrow label u^s_{r\underline{V}} for u^s_{\gamma\underline{V}}
- `en-01.tex`, Proof of 2.2, necessity: Y\xrightarrow{P} for Y\xrightarrow{p}
- `en-01.tex`, Proposition 2.3, first sentence: u^{\ast}:\widehat{C}'\rightarrow\widehat{C} (presheaves) for the sheaf categories \widetilde{C}', \widetilde{C}
- `en-01.tex`, Proposition 2.3, first sentence: 'où a désigne' with a plain text 'a' for $\underline{a}$; kept as 'where a denotes'
- `en-01.tex`, Proposition 2.3 4): closing parenthesis of the '(resp. u_{\ast_{𝒱}} ...' clause missing
- `en-02.tex`, Example 2.7: 'The functor $i$ is right adjoint to the functor $\Phi$': $i$ for $i^{-1}$
- `en-02.tex`, 3.1: $𝒯_{𝒰}=𝒯_{𝒰}$ for $𝒯_{𝒱}=𝒯_{𝒰}$
- `en-02.tex`, Corollary 3.3, first line: '$u:C\rightarrow C'$ a sheaf' (un faisceau) for 'a functor'
- `en-02.tex`, Corollary 3.4 ii): '$U$-topology (I 3.0.2)': $U$ for $𝒰$ and 'I 3.0.2' for 'II 3.0.2'
- `en-02.tex`, Proof of 3.5: $T=𝒯_U$ for $T=𝒯_{𝒰}$
- `en-02.tex`, Proof of 3.5 A): $F(\epsilon_C(X)\rightarrow\prod_i F(\epsilon_C(X_i))$: parentheses unbalanced, $F(\epsilon_C(X))$ meant
- `en-02.tex`, Proof of 3.6.1, last sentence: 'the morphisms $u:F\rightarrow F$ and $\diag_u:F\rightarrow F\times_G G$': $u:F\rightarrow G$ and $F\times_G F$ meant
- `en-02.tex`, Proof of 3.7: $i\in 1$ for $i\in I$
- `en-02.tex`, 4.1.1, first step: 'two morphisms from an object $Z$ of $C'$ to $H'$': $H'$ for $u_{!}u^{\ast}H$
- `en-02.tex`, 4.1.1, first step, end: stray period in 'the adjunction morphism $u^su_sH\rightarrow H$. is an isomorphism'
- `en-02.tex`, 4.1.2: $v_i=u_s(x_i)$ for $v_i=u_s(w_i)$
- `en-02.tex`, 4.2, diagram (4.2.2): arrow labels $i^{S}$, $u^S$ for $i^s$, $u^s$
- `en-02.tex`, 4.2, proof of iv) => i): 'the functor $i\circ u:G\rightarrow C'$' for $u\circ i$
- `en-02.tex`, Proof of 5.2 4): $(G)_i$ for $(G_i)$

## Open doubts left by the reviewers

- `en-01.tex`: Introduction: the French uses the n-degree sign as math (${\rm n^{\circ}}$, 3 times), rendered as text 'nos.~1 and 2', 'no.~3', 'no.~4' per CONVENTIONS; the checker reports these as 3 FR-only formulas (WARNING, not ERROR).
- `en-02.tex`: Checker WARNING (not ERROR): the two ${\rm n^{\circ}}$ (proof of 3.5 B 'IV n° 1' and the bibliography 'Ind n° 1252') are rendered 'no.~' in text as CONVENTIONS prescribes.
- `en-02.tex`: References kept as printed without a misprint mark because the intended target is uncertain: 'I 1.1.6' in the proof of 3.6.1, 'La dernière assertion résulte de 2.2' at the end of the proof of 3.7 (1.5 seems meant), the unlabelled '(4.3.2)' in 5.3 and '(cf. 2.9.2)' in 5.3 3); also '$F\in \ob C_i$' in the proof of 3.7 (F is a sheaf on C_i) and 'sieve covering $X$' for u(X) in the second step of 4.1.1.

<!-- notes -->
