# SGA 4, XII

Base change theorem for a proper morphism. By M. Artin.

French source (local only): `source/SGA4/SGA4_orig/tree/SGA4-HEAD-71766d9/12/12.tex`, body lines 49–2166 (heading lines 43–47), Orgogozo's recomposition at commit `71766d9`.

Build: `make -C translation/SGA4/ExposeXII` → `SGA4-XII.pdf`.

| Fragment | French lines | Translated and checked | Review 1 | Review 2 |
| --- | --- | --- | --- | --- |
| `en-01.tex` | 49–742 | yes | clean | — |
| `en-02.tex` | 743–1354 | yes | clean | — |
| `en-03.tex` | 1355–1924 | yes | clean | — |
| `en-04.tex` | 1925–2166 | yes | clean | — |

"Translated and checked": the translator ran the structural checker (`tools/check_chunk.py`) and compiled the fragment. Reviews compare the English with the French sentence by sentence; the count is the number of meaning-level problems (omissions, mistranslations, altered formulas, wrong `\sisi` branch) found and fixed. Scholarly proofreading remains outstanding.

## Misprints of the French kept as printed

Places where the corrected French reading is itself wrong. The English keeps the printed text and marks the line with a `% source misprint:` comment. The list is the reviewer's, who compared the English with the French; it has not been verified further, and some entries may be misreadings.

- `en-01.tex`, 3, after Proposition 3.1: 'the action of $f_{\ast}G$ on $F_{\ast}C$': $F_{\ast}C$ for $f_{\ast}C$
- `en-01.tex`, Proposition 3.2: $X'=\fprod{X}{Z'}{X}$ for $\fprod{X}{Z'}{Z}$
- `en-01.tex`, proof of 3.3, second paragraph: $\prod_{1\leq i\leq n}i_{x^{\ast}}i_{x}{}^{\ast}F$ indexed by $x$ instead of $x_i$
- `en-01.tex`, proof of 3.3, second paragraph: 'The sheaf $i_{x^{\ast}}i_{\ast}{}^{\ast}F$': $i_{\ast}{}^{\ast}$ for $i_{x}{}^{\ast}$
- `en-01.tex`, 4, before (4.2): 'By restricting (4.1)) to abelian sheaves (resp. of groups one deduces': stray ')' after (4.1) and unclosed '(resp. of groups'
- `en-01.tex`, 4, before (4.2): $\varphi^q=\varphi^g g$, presumably for $\varphi^q_g$
- `en-01.tex`, 4, display after (4.2 adj): $R^q{'}fg')_{\ast}$ for $R^q(fg')_{\ast}$, and the unbalanced $(R^q(gf')_{\ast}$
- `en-01.tex`, 4, display after (4.2 adj): target of $c$ is $g^{\ast}(R^q{f'}_{\ast}){g'}^{\ast}$ for $g_{\ast}(R^q{f'}_{\ast}){g'}^{\ast}$ (the right side of (4.2 adj))
- `en-01.tex`, Remark 4.3: 'the morphism a above': the letter a set outside math
- `en-01.tex`, Proposition 4.4 (i), second diagram: garbled arrow labels $gh$, $h^{\ast}{}_{\ast}g$, $h ^{}\ast g'^{\ast}$ (presumably $\varphi_{gh}$, $h^{\ast}\varphi_g$, $\varphi_h g'^{\ast}$)
- `en-01.tex`, Theorem 5.1 (ii): 'Let $f$ be a sheaf of groups': $f$ for $F$
- `en-01.tex`, 5, after Theorem 5.1: 'for each sheaf $G$ on $X$' for 'on $X'$'
- `en-01.tex`, Corollary 5.3: 'Under the conditions of (X 5.2)': the recomposition links and prints X 5.2 where XII 5.2 (Corollary 5.2 above) is meant; key kept
- `en-01.tex`, Corollary 5.4 (ii): $H^1(X,F)\xrightarrow{\sim} H^1(X',F')$ with an isomorphism sign on a map said only to be injective (resp. bijective)
- `en-01.tex`, proof of Corollary 5.5 (ii), injectivity: 'classes which have the same image in $H^{\circ}(X_{\circ},F_{\circ})$' for $H^1(X_{\circ},F_{\circ})$
- `en-01.tex`, proof of Corollary 5.5 (ii), injectivity: 'the image of $\beta'$ in $H^{\circ}(\bar{X},\bar{F}^{\alpha})^G$' for $H^1(\bar{X},\bar{F}^{\alpha})^G$
- `en-01.tex`, proof of Corollary 5.5 (ii), effaceability: the Godement resolution is called $F\xrightarrow{u}C$, but the next lines write $H^1(\bar{X},\bar{G})=\varinjlim H^1(X',C)$, $H^1(X_0,G_0)$, $H^1(\bar{X}_0,\bar{G}_0)^G$ ($G$ is also the Galois group)
- `en-01.tex`, proof of Corollary 5.5 (iii), spectral sequence diagram: missing ')' in $H^{p}(G,H^{q} (\bar{X},\bar{F})$; $H^{p}(G,H^q,\bar{X}_0,\bar{F}_0 ))$ for $H^{p}(G,H^q(\bar{X}_0,\bar{F}_0))$; abutment $H^{n}(\bar{X}_0,\bar{F}_0)$ for $H^{n}(X_0,F_0)$
- `en-01.tex`, 5.6: 'Let $F=S_X$ be a constant sheaf of sets ... with value $T$': $S_X$ for $T_X$
- `en-01.tex`, proof of Lemma 5.8: 'hence contains $S_{\circ}$' for $s_{\circ}$
- `en-01.tex`, 5.9.0: '(VII 2.1))': doubled closing parenthesis
- `en-01.tex`, after Theorem 5.9: 'by Galois theory (SGA V)', presumably for SGA 1 V
- `en-02.tex`, proof of 6.1: 'the strict localizations $\bar{S}$ and $\bar{S}'$ of $S$' for 'of $S$ and $S'$'
- `en-02.tex`, proof of 6.1, second square: $H^{i}(\bar{X}'\bar{s'},\bar{F}')$ for $H^{i}(\bar{X}'_{\bar{s}'},\bar{F}')$
- `en-02.tex`, 6.1.1: situation $(F,f,-)$ for $(f,F,-)$
- `en-02.tex`, proof of 6.2: garbled reference 'proof of 6.$''$ below'
- `en-02.tex`, proof of 6.2: 'The implication b) => c) is trivial if $n=1$': probably b) => a) and $n=-1$
- `en-02.tex`, 6.3, hypothesis: $T'^{\bigdot}(K^{\bigdot})$ for ${T'}^{i}(K^{\bigdot})$
- `en-02.tex`, 6.3 (i): 'an isomorphism for $i<n$': probably $i\leq n$
- `en-02.tex`, 6.3 (ii): 'the image of $T^{n+1}(L^{\bigdot})$ in $T^{n1}(K^{\bigdot})$' for ${T'}^{n+1}(L^{\bigdot})$ in ${T'}^{n+1}(K^{\bigdot})$
- `en-02.tex`, 6.3 (ii), last sentence: $\xi\in{T'}^{n+1}(A)$, image of $T^{n+1}(A)$: $A$ for $L^{\bigdot}$
- `en-02.tex`, proof of 6.3 (i): cohomology of $K'^{\bigdot}$ 'zero in degrees $\leq m+1$': probably $\leq m$
- `en-02.tex`, proof of 6.3 (ii), diagram: $T^{n+1}(L^{\cdot})$ for $T^{n+1}(L^{\bigdot})$
- `en-02.tex`, 6.5 (i) b): $h^{\circ}:Y'\rightarrow X'$ for $h'$
- `en-02.tex`, 6.5 (i) b'): map $U\mapsto {h'}^{-1}(U)$ said to go from subsets of $Y'$ to subsets of $X'$ (direction reversed)
- `en-02.tex`, 6.5 (i) b''): $\Pi_{\circ}(h'):\Pi_{\circ}(X')\longrightarrow\Pi_{\circ}(Y')$, arrow reversed
- `en-02.tex`, 6.5 (ii) a): $H^1$ for $H^i$ (statement says 'for $i=0$, $1$')
- `en-02.tex`, 6.5 (ii) b): $H^1(X',G_{X'})\to H^1(Y',G_{X'})$ for $H^i(X',G_{X'})\to H^i(Y',G_{Y'})$
- `en-02.tex`, 6.5 (ii) b''): 'if $x'$ is non-empty' for $X'$
- `en-02.tex`, 6.5 (iii) b): misplaced parentheses in $(\ZZ/\ell^{\nu}\ZZ_{X'}$ and $\ZZ/\ell^{\nu}\ZZ)_{Y'})$
- `en-02.tex`, proof of 6.6 (iii): ${T'}^{i}=H^{i}(Y,g^{\ast}(F))$: $g^{\ast}$ for $h^{\ast}$
- `en-02.tex`, proof of 6.6 (iii): 'the functor $h^{\bigdot}$ is exact' for $h^{\ast}$
- `en-02.tex`, proof of 6.6 (ii): 'the image of $\eta$ in $H^1(Y,h^{\ast}(G))$' for 'the image $\eta$ of $\xi$'
- `en-02.tex`, proof of 6.6 (ii): $H^1(Y,h\xi (F))$ for $H^1(Y,h^{\ast}(F))$
- `en-02.tex`, proof of 6.5 (iii): empty reference '(\quad)' after 'are effaceable'
- `en-02.tex`, proof of 6.5 (iii): $p_{i^{\ast}}(G_{i X'_i})$ for $p_{i\ast}$
- `en-02.tex`, proof of 6.5 (iii): $R^{i}_{p_{\ast}}$ for $R^{i}p_{\ast}$
- `en-03.tex`, Remark 6.7, 3): "on prendre pour $F$ le $\ZZ/\ell\ZZ$-Module libre engendré par $F$": $F$ printed for $G$
- `en-03.tex`, Proposition 6.8, statement: $p_y:\bar{Y}\rightarrow Y$ printed for $p_Y$
- `en-03.tex`, Proposition 6.8 (i): conclusion reads "le morphisme $h:X\rightarrow Y$" for $h:Y\rightarrow X$
- `en-03.tex`, Proof of 6.8, first sentence: $X=p(\bar{x})\cup h(Y)$ with lowercase $\bar{x}$ for $\bar{X}$
- `en-03.tex`, Proof of 6.8, case (i): $H^{\circ}(X,F)\rightarrow H^{\ast}(Y,h^{\ast}(F))$: $H^{\ast}$ for $H^{\circ}$
- `en-03.tex`, Proof of 6.8 (ii): homomorphisms $H^{i}(X,-)\rightarrow H^1(Y,-)$ for $H^{i}(Y,-)$
- `en-03.tex`, Proof of 6.8 (ii): $H^1(C,-)\rightarrow H^1(Y,-)$: $C$ for $X$
- `en-03.tex`, Proof of 6.8 (ii): $H^{\ast}(R^1(p_{\ast}(\bar{F}))\rightarrow R^1p_{\ast}(\bar{h}^{\ast}(\bar{F}))$: $H^{\ast}$ for $h^{\ast}$ and $R^1p_{\ast}$ for $R^1p_{Y\ast}$
- `en-03.tex`, Proof of 6.8 (iii), display (2): $H^{\ast}(Rp_{\ast}(\bar{F}))$ for $h^{\ast}(Rp_{\ast}(\bar{F}))$
- `en-03.tex`, Corollary 6.10 (i), condition 2°): "faisceau de ind-$\LL$-groupes $\bar{F}$ sur $X$": $X$ for $\bar{X}$
- `en-03.tex`, Corollary 6.10 (ii): "dans le premier cas, on suppose $n=1$", presumably for $n=-1$
- `en-03.tex`, Proof of 6.10: $(\xi|Y'_{\lambda})\in \Iim (X'_{\lambda},F|X'_{\lambda})$: $H^n$ missing
- `en-03.tex`, Proposition 6.11, case (ii): $h^{\ast}(R^1p_{\ast}(\bar{F}))\rightarrow R^1p_{Y^{\ast}}(\ldots)$ "bijectif pour $i=0,1$": $R^1$ for $R^{i}$
- `en-03.tex`, Proof of 6.11 (ii): "faisceau en groupes in-$\LL$-finis": "in-" for "ind-" (kept as in-$\LL$-finite)
- `en-03.tex`, Proof of 6.11 (ii): "comme on a remarqué dans la démonstration de 6.8 (i)": presumably 6.8 (ii)
- `en-03.tex`, Proof of 6.11 (iii): "(qui est une résolution de $h^{\ast}(\bar{F})$)": $h^{\ast}$ for $\bar{h}^{\ast}$
- `en-03.tex`, Proof of 6.11 (iii), display of the composite homomorphism: middle term $\RR\Gamma_Y(h^{\ast}(\bar{F}))$ for $\RR\Gamma_Y(h^{\ast}(Rp_{\ast}(\bar{F})))$
- `en-03.tex`, Remark 6.12, last paragraph: "argument différent dans 6.10 (ii)": presumably 6.11 (ii)
- `en-03.tex`, Remarks 6.13: "schéma $X$ quasi-complet et quasi-séparé": quasi-complet for quasi-compact (kept as quasi-complete)
- `en-04.tex`, Lemma 7.1: '$\bar{U}=\fprod{U}{\bar{X}}{X}=\Pi^{-1}(U)$' with $\Pi$ for $\pi$
- `en-04.tex`, proof of 7.1, first paragraph: '${\pi'}^{-1}(U)'$' for '${\pi'}^{-1}(U')$'
- `en-04.tex`, proof of 7.1, second paragraph: '$V=\cap^n_{k=1}U_k\neq \phi$' for '$\cap^r_{k=1}U_k$'
- `en-04.tex`, proof of 8.1, first paragraph (condition 3): 'since $X$ is projective over $S$' for '$\bar{X}$'
- `en-04.tex`, proof of 8.1, second paragraph: 'the inductive limit of the fields $k$ of the $A_i$' for 'the fields $k_i$'
- `en-04.tex`, proof of 8.1, second paragraph: 'Let $S=\Spec (A_i)$, $X_i=\PP^r_{S_i}$' for '$S_i=\Spec (A_i)$'
- `en-04.tex`, proof of 8.1, end: '$F_i=u_{i^{\ast}}(F)$' for '$u_{i\ast}(F)$'
- `en-04.tex`, proof of 8.3: 'as are those of $f_1:X_1\rightarrow X$' for '$f_1:X_1\rightarrow S$'
- `en-04.tex`, Lemma 8.4: '5.9 bis bis': the hyperref text is already '5.9 bis' and a further 'bis' follows
- `en-04.tex`, proof of 8.5, first paragraph: 'every prime number 1' for 'every prime number $\ell$'
- `en-04.tex`, proof of 8.5, Kummer diagram: '$H^{2}(X, {\phantom{a}}_n)$' and '$H^2(X_0, {\phantom{a}}_n)$': the $\mu$ of $\mu_n$ is missing

<!-- notes -->
