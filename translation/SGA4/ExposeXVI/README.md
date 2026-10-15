# SGA 4, XVI

Base change theorem by a smooth morphism, and applications. By M. Artin.

French source (local only): `source/SGA4/SGA4_orig/tree/SGA4-HEAD-71766d9/16/16.tex`, body lines 49–1557 (heading lines 43–47), Orgogozo's recomposition at commit `71766d9`.

Build: `make -C translation/SGA4/ExposeXVI` → `SGA4-XVI.pdf`.

| Fragment | French lines | Translated and checked | Review 1 | Review 2 |
| --- | --- | --- | --- | --- |
| `en-01.tex` | 49–440 | yes | clean | — |
| `en-02.tex` | 441–956 | yes | clean | — |
| `en-03.tex` | 957–1557 | yes | clean | — |

"Translated and checked": the translator ran the structural checker (`tools/check_chunk.py`) and compiled the fragment. Reviews compare the English with the French sentence by sentence; the count is the number of meaning-level problems (omissions, mistranslations, altered formulas, wrong `\sisi` branch) found and fixed. Scholarly proofreading remains outstanding.

## Misprints of the French kept as printed

Places where the corrected French reading is itself wrong. The English keeps the printed text and marks the line with a `% source misprint:` comment. The list is the reviewer's, who compared the English with the French; it has not been verified further, and some entries may be misreadings.

- `en-01.tex`, Proof of 1.1, quasi-projective case, 'Since $g\times_Y\bar{Y}$ ...': $\fprod{g}{\bar{Y}}{Y}:\fprod{Y'}{\bar{Y}}{Y}\rightarrow \bar{Y}$: $\bar{Y}$ (three times) for the compactification $\bar{X}$
- `en-01.tex`, Proof of Lemma 1.3, after display ($\ast$): $\widetilde{X}=\fprod{X}{Y}{Y}$, $\widetilde{X}'=\fprod{X'}{Y'}{Y'}$: second factors $Y$, $Y'$ for $\widetilde{Y}$, $\widetilde{Y}'$
- `en-01.tex`, Corollary 2.3, hypothesis on $f$: 'resp. locally $1$-acyclic for $\LL$' for $n$-acyclic (conclusion is for $q\leq n$)
- `en-01.tex`, Corollary 2.3, 'in the case $n=0$ i.e. $g$ locally $0$-acyclic': $g$ for $f$
- `en-01.tex`, Proof of 2.3, first sentence: 'mapping ... the generic point to $y'_1$' for 'to $y_1$' ($y'_1$ is the generic point of $Y'$)
- `en-01.tex`, Proof of 2.3, 'one can assume $Y$ normal and $k(y'_1)$ algebraically closed': $Y$ for $Y'$
- `en-01.tex`, Lemma 2.4, conclusion: 'resp. bijective for $q=n$' for $q\leq n$
- `en-01.tex`, Lemma 2.4, 'in the case $n=0$ i.e. $g$ locally acyclic': $g$ for $f$
- `en-01.tex`, Proof of 2.4, 'the hypothesis that $g$ is locally $0$-acyclic': $g$ for $f$ (it is the base change by $f$ that is used)
- `en-01.tex`, Proof of 2.4, same sentence: $R^{q}g_{\ast}(G_y)$: $G_y$ for $G_{y_1}$
- `en-01.tex`, Corollary 2.5: 'for the geometric points $y$ of $Y$' for $\bar{y}$
- `en-02.tex`, §3, paragraph after Definition 3.1 ('Recall (SGA II 4.10)'): 'SGA II 4.10' for SGA 1 II 4.10 (volume number missing)
- `en-02.tex`, Proof of Proposition 3.2, first sentences: '$\bar{x}$ a geometric point of $X$ over $S$': presumably over $\bar{s}$
- `en-02.tex`, Proof of Proposition 3.2, first sentences: $\widetilde{U}=\fprod{U}{\widetilde{U}}{X}$ ($\widetilde{U}$ defined in terms of itself): presumably $U\times_X\widetilde{X}$
- `en-02.tex`, Proof of Theorem 3.3, second paragraph: the parenthesis opened before '$\bar{S}\rightarrow S$ being finite (EGA IV 7.8.3 (iii) (vi))' is never closed
- `en-02.tex`, Proof of Lemma 3.5, third paragraph: 'that is, $\bar{U}_m=\widetilde{U}$': $\bar{U}_m$ is not defined, presumably $\widetilde{U}_m$
- `en-02.tex`, Proof of Theorem 3.7, case c>1: the French reads 'où couple est un S-couple lisse' (a word, presumably 'chaque', is missing); rendered 'where each pair is a smooth S-pair'
- `en-02.tex`, Proof of Theorem 3.7, last sentence: $u^{\ast}w^{\ast}(F)$: no $w$ is defined, presumably $v^{\ast}$
- `en-02.tex`, Proof of Corollary 3.8: the homomorphism is named $\varphi$ in the display and $\phi$ in the text
- `en-02.tex`, Corollary 3.9, last line: unmatched closing parenthesis after 'the constant sheaf $\ZZ/n\ZZ$)'
- `en-03.tex`, 4, paragraph before 'Case f proper': 'One may obviously assume $Y$, hence also $X$, of finite type': $Y$ for $S$
- `en-03.tex`, proof of Lemma 4.2, first sentence: $(\bar{h},\bar{j}_{!}\bar{F})$: $\bar{h}$ for $h$
- `en-03.tex`, proof of Lemma 4.2, second display: $(R^{q}f_{\cl\ast})_{\epsilon}{}^{\ast}$ for $(R^{q}h_{\cl\ast})\epsilon^{\ast}$
- `en-03.tex`, proof of Lemma 4.3, first diagram: base labelled $Y=\Spec\CC$ for $S=\Spec\CC$
- `en-03.tex`, proof of Lemma 4.3, Leray spectral sequence diagram: $R^{p}h_{\text{et}\ast}$ for $R^{p}b_{\text{et}\ast}$
- `en-03.tex`, proof of Lemma 4.3, abelian torsion case: $\dim Y\leq n$ for $\dim Y<n$
- `en-03.tex`, proof of Lemma 4.3, abelian torsion case: 'verify 4.1 for $(f,j_{!}j^{\ast}F)$': $f$ for $g$
- `en-03.tex`, after proof of Lemma 4.4 ('To treat this last case'): unbalanced closing parenthesis after '\cite{2} 4.14.1))'
- `en-03.tex`, proof of Lemma 4.6, commutative diagram: top right vertex $h_{\text{cl}\ast}\varepsilon^{\ast}f_{\ast}F'$ for $h_{\text{cl}\ast}\varepsilon^{\ast}f'_{\ast}F'$
- `en-03.tex`, proof of Theorem 5.2, first lines: stray 'et' in 'D'après XI 3.3 et il existe' (translated 'By 3.3 and there exists')
- `en-03.tex`, proof of Theorem 5.2, after the diagram: '$j_{\ast}F$ is locally constant on $X$': $X$ for $\bar{X}$
- `en-03.tex`, proof of Theorem 5.2, after the diagram: '$(R^{q}j_{\ast})F=0$ if $q>0$': $q>0$ for $q>1$

<!-- notes -->
