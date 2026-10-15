# SGA 4, VII

The étale site and topos of a scheme. By A. Grothendieck.

French source (local only): `source/SGA4/SGA4_orig/tree/SGA4-HEAD-71766d9/07/07.tex`, body lines 49–1029 (heading lines 43–47), Orgogozo's recomposition at commit `71766d9`.

Build: `make -C translation/SGA4/ExposeVII` → `SGA4-VII.pdf`.

| Fragment | French lines | Translated and checked | Review 1 | Review 2 |
| --- | --- | --- | --- | --- |
| `en-01.tex` | 49–744 | yes | clean | — |
| `en-02.tex` | 745–1029 | yes | clean | — |

"Translated and checked": the translator ran the structural checker (`tools/check_chunk.py`) and compiled the fragment. Reviews compare the English with the French sentence by sentence; the count is the number of meaning-level problems (omissions, mistranslations, altered formulas, wrong `\sisi` branch) found and fixed. Scholarly proofreading remains outstanding.

## Misprints of the French kept as printed

Places where the corrected French reading is itself wrong. The English keeps the printed text and marks the line with a `% source misprint:` comment. The list is the reviewer's, who compared the English with the French; it has not been verified further, and some entries may be misreadings.

- `en-01.tex`, introduction, second paragraph: stray comma 'notamment dans la démonstration, de 6.3' (kept: 'in the proof, of 6.3')
- `en-01.tex`, 1.2, definition of the étale topology: '$I \in U$' for '$I \in 𝒰$'
- `en-01.tex`, 1.3: '$Et_{/X}$' for '$\Et_{/X}$'
- `en-01.tex`, 1.5, both Leray spectral sequences: '$E^{p. q}_2$' (period for comma in the superscript)
- `en-01.tex`, 1.6: '« restriction à $Y$ »', presumably 'restriction to $X$'
- `en-01.tex`, 1.6: '$i_{X/Y} = X_{\text{ét}} \to Y_{\text{ét}}$': '=' for ':'
- `en-01.tex`, 1.7, last sentence: '$U$-site' for '$𝒰$-site'
- `en-01.tex`, 2 a), footnote (label page6): semicolon in 'Par exemple; si' and '$S = \Spec k$' with $S$ for $X$
- `en-01.tex`, 2 a), after (*): 'tout $X'\in \Ob \widetilde{X_{\text{ét}}}$', presumably '$X'\in \Ob X_{\text{ét}}$'
- `en-01.tex`, 2 a), interpretation of H^1: empty footnote '\footnote{\etiquette[7]{page7}}' after 'la thèse de J. Giraud' (kept empty)
- `en-01.tex`, Remarks 2.1, formula (*): '$Z_y = \fprod{Z}{Y}{X}$' for '$Z_Y$'
- `en-01.tex`, Remarks 2.1 b): 'somme directe de I copies': I not in math mode
- `en-01.tex`, Remarks 2.1 b), paragraph after (**): 'qui figure au 2ème membre de $(\ast)$', presumably $({\ast}{\ast})$
- `en-01.tex`, 4.0: '$u_{\ast} (F) \to F \circ u$', presumably '=' for '\to'
- `en-01.tex`, 4.0, footnote on u^*: '$U$-sites' and '$U$-petite' for '$𝒰$'; the full subcategory replacing $(\Sch)_{/X}$ is also written $(\Sch)_{/X}$
- `en-01.tex`, Proposition 4.1 (i): 'l'homomorphisme canonique $G \mapsto u_{\ast} u^{\ast} (G)$': \mapsto presumably for \to
- `en-01.tex`, Proposition 4.1 (ii): parenthesis '(définis par exemple comme edge-homomorphismes de la suite spectrales de Leray' never closed
- `en-01.tex`, Proposition 4.1 (ii), display: the two displayed isomorphisms are identical ($H^{\ast} (X_{\text{ét}}, F \circ u) \xrightarrow{\sim} H^{\ast}((\Sch)_{/X}, F)$ twice); the one for $G$ is missing
- `en-01.tex`, after Proposition 4.1: 'Ainsi, (i) montre que pour l'étude de la cohomologie', presumably (ii)
- `en-01.tex`, 4.2, last sentence: '$(\Sch)/X$' for '$(\Sch)_{/X}$'
- `en-01.tex`, 4.2.1: parenthesis '(ou une topologie, telle fppf, envisagée dans SGA 3' never closed
- `en-01.tex`, 4.2.1: 'les groupes radiciels sur $S$': $S$ for $X$
- `en-01.tex`, 4.2.2, morphism of topoi: '$\widetilde{X_{Zar}}$' for '$\widetilde{X_{\Zar}}$'
- `en-01.tex`, proof of 4.3: '$H^{\ast} (X_{\Zar'} f_{\ast} (F_{\text{ét}}))$': prime for comma
- `en-01.tex`, proof of 4.4: '$f ; X \to Y$': semicolon for colon
- `en-01.tex`, Remarks 4.5: 'isomorphismes analogues à celui de 3.3', presumably 4.3
- `en-01.tex`, 5.1: '$\mathfrak{X} = (X)_{i \in I}$' for '$(X_i)_{i \in I}$'
- `en-01.tex`, 5.1: '$𝒜_i$ est une Algèbre quasi-cohérente sur $X_i$', presumably on $X_{i_0}$ (the isomorphism is an $X_{i_0}$-isomorphism)
- `en-02.tex`, 5.3, functor phi: $\varphi : \Ff_\mathfrak{X} \to \Ff_{X'}$: $\Ff_{X'}$ for $\Ff_X$
- `en-02.tex`, 5.3, display (*): index $\varinjlim_{\Ff_X /\Cat I}$ for $\varinjlim_{\Ff_{\mathfrak{X}}/\cat(I)}$
- `en-02.tex`, 5.4, first sentence: stray period after the reference '5.2.'
- `en-02.tex`, 5.4, list of classes (M): 'affines, resp. affines': affine listed twice
- `en-02.tex`, 5.4, last sentence: 'par. Il' for 'par. 11' (EGA IV §11)
- `en-02.tex`, paragraph before Theorem 5.7: 'appliquer les résultats de à la situation présente': the reference after 'de' is missing
- `en-02.tex`, Theorem 5.7: '(\ie $(3)$) un foncteur ... un faisceau sur $X_i$)': stray '$(3)$)' and unbalanced parentheses
- `en-02.tex`, sentence before Corollary 5.8: 'explicité également dans' with no reference following
- `en-02.tex`, Corollary 5.8: $F_{\infty} = u^{\ast}_i (F_{i_0})$: $u^{\ast}_i$ for $u^{\ast}_{i_0}$
- `en-02.tex`, proof of Corollary 5.9: '5,7' for 5.7
- `en-02.tex`, paragraph after Corollary 5.10: '5,9' for 5.9
- `en-02.tex`, Corollary 5.11: '(où $u_i : X \to X_i$ est le morphisme canonique)': $u_i$ where $v_i : Y \to Y_i$ is meant (cf. 5.13)
- `en-02.tex`, proof of Corollary 5.11: parenthesis '(où on se ramène à 5.8, ...' never closed; comma for a period before 'On prouve de même'
- `en-02.tex`, Remark 5.14 a): 'dans le contexte général de Il est certainement possible': reference and period missing after 'de'

## Open doubts left by the reviewers

- `en-01.tex`: End of proof of 4.4: the recomposition links 'TDTE I, B, 1.1' to the key VII.subsec1.1, which is the wrong target (the reference is to FGA/TDTE); the key is kept verbatim as required.
- `en-02.tex`: Proof of 5.9: the French says 'the restricted étale site of $G_{\infty}$' where that of $X$ seems to be meant (the sheaves $F_{\infty}$ and $\faisc(G_{\infty})$ live on $X$). It is translated as printed and not marked because I am not certain.
- `en-02.tex`: Checker WARNING (justified): the two `${\rm n^{\circ}}$` in 5.14 b) are rendered 'no.' as CONVENTIONS requires, and two displays now brace a subscript (`\Ff_{\mathfrak{X}}`, `\Gg_{\mathfrak{X}}` for `\Ff_\mathfrak{X}`, `\Gg_\mathfrak{X}`). Without the braces unicode-math raised 5 'Missing { inserted' TeX errors. This is a compile fix only and leaves the mathematics unchanged.

<!-- notes -->
