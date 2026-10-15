# SGA 4, II

Topologies and sheaves. By J.-L. Verdier.

French source (local only): `source/SGA4/SGA4_orig/tree/SGA4-HEAD-71766d9/02/02.tex`, body lines 32–2115 (heading lines 26–30), Orgogozo's recomposition at commit `71766d9`.

Build: `make -C translation/SGA4/ExposeII` → `SGA4-II.pdf`.

| Fragment | French lines | Translated and checked | Review 1 | Review 2 |
| --- | --- | --- | --- | --- |
| `en-01.tex` | 32–764 | yes | clean | — |
| `en-02.tex` | 765–1452 | yes | clean | — |
| `en-03.tex` | 1453–2115 | yes | clean | — |

"Translated and checked": the translator ran the structural checker (`tools/check_chunk.py`) and compiled the fragment. Reviews compare the English with the French sentence by sentence; the count is the number of meaning-level problems (omissions, mistranslations, altered formulas, wrong `\sisi` branch) found and fixed. Scholarly proofreading remains outstanding.

## Misprints of the French kept as printed

Places where the corrected French reading is itself wrong. The English keeps the printed text and marks the line with a `% source misprint:` comment. The list is the reviewer's, who compared the English with the French; it has not been verified further, and some entries may be misreadings.

- `en-01.tex`, Proof of Proposition 1.4: the sieve $R'\times_X Y$ of $Y$ is said to belong to $J'(X)$ instead of $J'(Y)$
- `en-01.tex`, Definition 2.1: category of sheaves 'most often denoted $\widehat{C}$' (the presheaf notation) for $\widetilde{C}$; the footnote gives the variant $C^{\widetilde{\phantom{,}}}$
- `en-01.tex`, Proof of Proposition 2.2 (paragraph after the enumerate): 'in cases 1) and (2)' for '1) and 2)'
- `en-01.tex`, 3.0.5: 'representable by an element of $V$' for $𝒱$
- `en-01.tex`, Proof of Proposition 3.2, 3): $v\circ i\circ \pr_2=u\circ m\circ p_2$ for $v\circ i\circ \pr_2=u\circ \pr_2$ (the next sentence composes with $p_1$)
- `en-01.tex`, Remark 3.3, last sentence: reference truncated: 'the construction of [' (French 'la construction de [') with no number and no closing bracket
- `en-02.tex`, Proof of 4.2, first sentence: reference "(4.1 1))" for u being a monomorphism of presheaves, presumably for (4.1 3))
- `en-02.tex`, Proof of 4.3, part 3): "(4.1.1))": stray parenthesis; the reference is presumably (4.1 3))
- `en-02.tex`, Proof of 4.3, part 2) (paragraph after item b)): $\underline{a}i:\underline{a}X'\rightarrow X$ for $\underline{a}j$
- `en-02.tex`, Proof of 4.4, i) => ii), first diagram: \ell(x) for \ell(X) on the top-left arrow
- `en-02.tex`, Proof of 4.4, after (4.6.1): "on $a$": the verb "a" set in math mode (translated "one has")
- `en-02.tex`, Proof of 4.4, after diagram (4.6.2): $J_{Q_i}:Q_1\hookrightarrow Y$ for $J_{Q_1}$
- `en-02.tex`, Proof of 4.4, before the last diagram: $\beta:Y\rightarrow S$ for $\beta:Y\rightarrow S_2$
- `en-02.tex`, Proof of 4.4, last diagram: arrow label V_2 for v_2
- `en-02.tex`, Corollary 4.4.4: "the $\Uu$-site $e$" and "topology on $e$": $e$ for $C$ (twice)
- `en-02.tex`, Corollary 4.4.4: "(resp. presheaves)", presumably for "(resp. separated presheaves)" (cf. Proposition 2.2)
- `en-02.tex`, Definition 4.5: "the sum $s=\amalg_{i\in I} S_i$": $s$ for $S$
- `en-02.tex`, Proposition 4.6 2) i) c): stray period: "the presheaf. $X_i\times_X X_j$"
- `en-02.tex`, Proof of 4.6 2): $(i,j)\in i\times I$ for $I\times I$
- `en-02.tex`, Corollary 4.6.2 gamma): $X_i\times_X X_J$ for $X_i\times_X X_j$ (twice)
- `en-02.tex`, Proof of 4.6.3, i) => ii): "condition b) of 4.6.2)" (4.6.2 has conditions alpha)-gamma)), presumably for condition b) of 4.6 2)
- `en-02.tex`, Proposition 4.7: $\Pi:X\rightarrow Y$ in the statement, $\pi$ in the proof
- `en-02.tex`, Proof of 4.7, ii) => i): $R\rightarrow X\times_X X$ for $X\times_Y X$
- `en-02.tex`, Proof of 4.7, ii) => i): $\Hom(X,F)\longrightarrow\Hom(S,F)$, presumably for $\Hom(Y,F)\longrightarrow\Hom(S,F)$
- `en-02.tex`, Proof of 4.7, i) => ii): $J_C(X)\times_{J_C(Y)}J_C(X)$ for $\epsilon_C(X)\times_{\epsilon_C(Y)}\epsilon_C(X)$
- `en-03.tex`, 4.9, second sentence: 'the category $C$ of U-sheaves on C' and 'generating family in $C$' for \widetilde{C}
- `en-03.tex`, Proposition 4.10, last sentence: 'objects of $C$' for 'objects of $\widetilde{C}$'
- `en-03.tex`, Proof of 4.10, diagram: bottom row has F for F' (both rows read F)
- `en-03.tex`, Proof of 4.11: F, F'\in \ob C for \ob\widetilde{C}
- `en-03.tex`, Corollary 4.12: 'for every object of \widetilde{C}' lacks the name $X$ used afterwards
- `en-03.tex`, Proof of 5.1, (i) => (ii): u:(H\times_K X)\rightarrow \underline{a}(X), probably for \underline{a}(H\times_K X)\rightarrow\underline{a}(X)
- `en-03.tex`, Proof of 5.1, 'Conversely': 'the family of the X_i\rightarrow K', probably for the family of all X\rightarrow K, X\in\ob C
- `en-03.tex`, Proposition 5.3 i): extra closing parenthesis after (5.2)
- `en-03.tex`, Proof of 5.4, last two sentences: \pr_2:H\times_K X\rightarrow X (twice) for X_\lambda
- `en-03.tex`, Proof of 6.7, functor i_A a_A: source C^{\widehat{\phantom{,}}} for C^{\widehat{\phantom{,}}}_A
- `en-03.tex`, Proof of 6.7, formulas (*), (**), (***): i_a for i_A
- `en-03.tex`, Notation 6.8, last sentence: script 𝒜_X for A_X
- `en-03.tex`, Bibliography item 2: 'Lecteur Notes' for 'Lecture Notes'
- `en-03.tex`, Bibliography item 3: 'AIgèbre' (capital I) for 'Algèbre'

## Open doubts left by the reviewers

- `en-01.tex`: Source cross-references that look wrong but are kept as printed and unmarked (not translation issues): '(1.3 3)' in the proof of Lemma 3.1, '(3.1 4))' in the proof of 3.2 2) and '(3.1 2))' in the proof of 3.2 3) (3.1 3) would fit), '(1.1.3)' after the pretopology in Remark 3.3.

<!-- notes -->
