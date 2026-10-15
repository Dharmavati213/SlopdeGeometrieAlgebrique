# SGA 4 translation conventions

How to turn one French chunk of SGA 4 into an English LaTeX fragment. The
source is F. Orgogozo's TeX recomposition of SGA 4 (git commit `71766d9`,
2024-07-30), fetched into the gitignored `source/SGA4/` by
[`tools/fetch_source.sh`](tools/fetch_source.sh). The English is compiled
with LuaLaTeX and [`sga4-en.sty`](sga4-en.sty), which carries the French
macros under the same names. The pipeline (chunks, checker, compile
harness) is in [`README.md`](README.md).

## The rule

Translate the French LaTeX **exactly**, as a mathematical text, into English
LaTeX. Every sentence, proof, footnote, editor's note, diagram, table and
bibliography item of the chunk. Do not modernize, abridge, paraphrase, add
commentary, or "fix" the mathematics. The mathematics stays character for
character: translate only words.

## Output

- A LaTeX body fragment only: no preamble, no `\begin{document}`, no new
  macro definitions (the French's own in-body definitions, such as
  `\def\objectstyle{...}` inside a group or `\let\Ysheaf=\sheaf`, are kept).
- Start exactly where the French chunk starts and stop where it stops. Chunk 1
  of an exposé starts with `\chapter{...}` and the centered author line:
  translate the title, write `and` for `et`, and drop the commented
  `%\addtocontents` line.

## Corrected branch

`\sisi{original}{corrected}` and `\ifthenelse{\boolean{original}}{A}{B}`:
keep **only the corrected branch** (it may be empty) and drop the wrapper.
No `\sisi` may remain in the English. A misprint that survives in the
corrected branch is translated as printed, marked with a TeX comment
`% source misprint: <what and where>` on the line, and reported so it can be
listed in the exposé README. Do not repair it.

## Keep verbatim

- `\etiquette[display]{key}` (it is `\label{key}`); every `\label`.
- Cross-references with the same keys: `\hyperref[key]{text}`,
  `\eqhyperref[key]{text}`, `\pagehyperref[key]{text}`,
  `\hyperrefext[prefix][key]{text}` and its `eq`/`neweq` variants, `\ref`,
  `\eqref`, `\pageref`, `\refnoexpose`, `\neweqref`, `\refvb`, `\nderef`,
  `\cite`. Translate words inside the printed `text` argument
  (`\hyperref[I.def7.1]{définition 7.1}` → `\hyperref[I.def7.1]{definition 7.1}`);
  numbers and exposé numerals stay.
- `\pageoriginale` (the original page number in the margin): exactly as many
  as in the French, each at the corresponding place in the English sentence.
  `\setcounter{pageoriginal}{N}` and every other `\setcounter` /
  `\addtocounter`.
- Footnotes with their optional numbers: `\footnote[1]{...}`,
  `\footnotetext[1]{...}`, `\footnotemark`; translate the text.
- Editor's notes: `\nde{...}`, `\ndemark`, `\ndetext{...}`, translated and
  still wrapped (the package prints "N.D.E.").
- All mathematics: inline `$...$`, `\[...\]`, `$$...$$`, the display
  environments, `\tag`, `\leqno(...)`, `\xymatrix` diagrams. Translate only
  words inside `\text{}`, `\mbox{}`, `\textrm{}`, `\hbox{}`, `\txt{}` and the
  like (`\text{et}` → `\text{and}`, `\text{pour tout}` → `\text{for all}`).
- Sectioning commands with the same star and the same empty arguments
  (`\subsection{}` numbers a paragraph); translate the titles.
- List environments with their `\renewcommand{\theenumi}...` lines, `\item`
  labels in brackets translated if they are words, `\noindent`, `\medskip`,
  `\smallskip`, `\vskip`, `\hfill`, `\begin{center}`, tables.
- Unicode characters in math (`𝒰`, `×`, `→`, `𝛍`) as they are.

## Drop

- TeX comments, including the editors' `%% ... \XXX` notes and
  commented-out text. Keep a bare `%` at a line end where it prevents a
  spurious space (inside `\xymatrix`, after a macro).
- `\sisi` / `\ifthenelse{\boolean{original}}` wrappers (keep the corrected
  branch).

## Statements

The French uses only `enonce*`, with the number written in the heading:
`\begin{enonce*}{Théorème 4.1}`, `\begin{enonce*}[remark]{Remarque 4.2}`.
Keep the environment, the optional style and the number; translate the name.
Keep the case (`COROLLAIRE` → `COROLLARY`).

| French | English |
| --- | --- |
| Théorème | Theorem |
| Proposition | Proposition |
| Corollaire(s) | Corollary (Corollaries) |
| Lemme | Lemma |
| Définition(s) | Definition(s) |
| Remarque(s) | Remark(s) |
| Exemple(s) | Example(s) |
| Exercice(s) | Exercise(s) |
| Preuve, Démonstration | Proof |
| Construction | Construction |
| Variante(s) | Variant(s) |
| Notation(s) | Notation(s) |
| Scholie | Scholium |
| Problème | Problem |
| Formulaire | Formulary |
| Énoncé | Statement |
| Compléments | Complements |
| Contre-exemple | Counterexample |
| Lemme fondamental | Fundamental lemma |
| Théorie de Kummer | Kummer theory |

Run-in proof headings: `\noindent\emph{Démonstration.}` →
`\noindent\emph{Proof.}`; `\emph{Preuve de 3.2}` → `\emph{Proof of 3.2}`.
`\cqfd` / `\CQFD` / `\qed` stay as macros (they print Q.E.D.); a literal
"C.Q.F.D." or "cqfd" in the text becomes "Q.E.D.".

## Typography

- Quotes: `« ... »` and `\og ... \fg` → `` ``...'' ``. Guillemets that are
  part of notation (the formal limit "lim" of ind- and pro-objects:
  `\textrm{« }lim\textrm{ »}`) become `\textrm{``}lim\textrm{''}`.
- No space before `:` `;` `!` `?`; drop French non-breaking spaces before them
  (`~:` → `:`).
- `n°`, `n\textsuperscript{o}`, `nᵒ` → `no.`; `cf.`, `loc.\ cit.`, `op.\ cit.`,
  `i.e.`, `resp.`, `N.B.`, `etc.` stay (use the macros `\cf`, `\loccit`,
  `\ie`, `\resp`, `\etc` where the French does).
- Ordinals: `1\ier{}`, `2\ieme`, `$i$-ème` → `first`, `second`, `$i$-th`.
- American spelling: fiber, neighborhood, behavior, generalize.
- Exposé numbers stay Roman ("Exp. IV", "IV 4.9.1", "SGA 1 VI").

## Bibliography

Keep `\begin{thebibliography}`, every `\bibitem` with its key and label,
authors and titles as printed (French titles stay French). Translate only
connecting words: "et" → "and", "à paraître" → "to appear", "Thèse" →
"Thesis", "Exposé" stays, "Séminaire" stays in a title.

## Register

Formal mathematical English in the voice of the original. Keep the person of
the French: impersonal "on" → "one" (or "we" where the French uses "nous"),
"Je dis que" → "I say that", "nous allons voir" → "we shall see". Prefer
"Let" for "Soit/Soient", "there exists" for "il existe", "it is necessary and
sufficient" for "il faut et il suffit", "up to unique isomorphism" for "à
isomorphisme unique près".

## Terminology (mandatory)

| French | English |
| --- | --- |
| univers; 𝒰-catégorie; 𝒰-petit, essentiellement 𝒰-petit | universe; 𝒰-category; 𝒰-small, essentially 𝒰-small |
| préfaisceau; faisceau; faisceau associé | presheaf; sheaf; associated sheaf |
| faisceau d'ensembles; faisceau abélien | sheaf of sets; abelian sheaf |
| crible; crible couvrant; raffinement | sieve; covering sieve; refinement |
| famille couvrante; recouvrement | covering family; covering |
| topologie (de Grothendieck); prétopologie; topologie canonique, induite, engendrée | topology; pretopology; canonical, induced, generated topology |
| site; topos (pl.) | site; topos (pl. topoi) |
| morphisme de topos, de sites | morphism of topoi, of sites |
| foncteur continu, cocontinu | continuous, cocontinuous functor |
| image directe, image inverse, image réciproque | direct image, inverse image, inverse image |
| point (d'un topos); assez de points | point (of a topos); enough points |
| foncteur fibre; fibre (d'un faisceau en un point) | fiber functor; fiber |
| voisinage | neighborhood |
| localisation; topos induit; sous-topos ouvert, fermé | localization; induced topos; open, closed subtopos |
| recollement | gluing |
| topos annelé; Module, Anneau, Algèbre, Idéal (sheaves) | ringed topos; Module, Ring, Algebra, Ideal (capital kept) |
| limite projective, limite inductive | projective limit, inductive limit |
| catégorie filtrante; limite inductive filtrante | filtered category; filtered inductive limit |
| ind-objet, pro-objet; essentiellement constant | ind-object, pro-object; essentially constant |
| foncteur accessible; filtration cardinale | accessible functor; cardinal filtration |
| sous-catégorie génératrice, cogénératrice; famille génératrice | generating, cogenerating subcategory; generating family |
| épimorphisme strict, effectif, effectif universel | strict, effective, universal effective epimorphism |
| relation d'équivalence effective | effective equivalence relation |
| foncteur fidèle, pleinement fidèle, conservatif | faithful, fully faithful, conservative functor |
| exact à gauche, à droite | left exact, right exact |
| objet final, initial; sous-objet; objet quotient | final, initial object; subobject; quotient object |
| produit fibré; somme amalgamée; somme disjointe | fibered product; amalgamated sum; disjoint sum |
| noyau, conoyau | kernel, cokernel |
| catégorie fibrée, cofibrée, clivée; clivage | fibered, cofibered, cloven category; cleavage |
| topos fibré, site fibré; passage à la limite | fibered topos, fibered site; passage to the limit |
| cohérent, quasi-compact, quasi-séparé, noethérien | coherent, quasi-compact, quasi-separated, noetherian |
| cohomologie; hypercohomologie; cohomologie de Čech | cohomology; hypercohomology; Čech cohomology |
| hyperrecouvrement; descente cohomologique | hypercovering; cohomological descent |
| objet simplicial; squelette, cosquelette | simplicial object; skeleton, coskeleton |
| résolution flasque, injective; faisceau flasque | flasque, injective resolution; flasque sheaf |
| suite spectrale; foncteur dérivé; catégorie dérivée | spectral sequence; derived functor; derived category |
| torseur; gerbe; champ; lien | torsor; gerbe; stack; band |
| dimension cohomologique | cohomological dimension |
| préschéma, schéma | prescheme, scheme |
| site étale, topos étale; petit, gros site | étale site, étale topos; small, big site |
| topologie de Zariski, étale, fidèlement plate | Zariski, étale, faithfully flat topology |
| revêtement (étale) | (étale) covering |
| hensélien; hensélisé (strict) | henselian; (strict) henselization |
| strictement local; point géométrique | strictly local; geometric point |
| spécialisation, cospécialisation | specialization, cospecialization |
| support; famille de supports | support; family of supports |
| faisceau constructible, localement constant, de torsion | constructible, locally constant, torsion sheaf |
| ind-$p$-groupe; groupe ind-fini | ind-$p$-group; ind-finite group |
| courbe algébrique; corps de fonctions | algebraic curve; function field |
| changement de base (propre, lisse) | (proper, smooth) base change |
| théorème de changement de base pour un morphisme propre | base change theorem for a proper morphism |
| théorème de finitude; théorème de pureté | finiteness theorem; purity theorem |
| morphisme acyclique, localement acyclique, universellement localement acyclique | acyclic, locally acyclic, universally locally acyclic morphism |
| cohomologie à supports propres; morphisme compactifiable | cohomology with proper supports; compactifiable morphism |
| dualité (globale); complexe dualisant; morphisme trace | (global) duality; dualizing complex; trace morphism |
| préschéma excellent; égales caractéristiques | excellent prescheme; equal characteristics |
| trait; épointé | trait; punctured |
| séparablement clos; clôture séparable | separably closed; separable closure |
| radiciel; entier; fini | radicial; integral; finite |
| anneau de valuation discrète | discrete valuation ring |
| dévissage | dévissage |
| sorite; scholie; glossaire | sorites; scholium; glossary |
| il faut et il suffit; Je dis que | it is necessary and sufficient; I say that |

When a term is not in the table, use the standard English of the
literature (Stacks Project, the English SGA 1 in this repo) and use the
same word throughout your chunk. Notation is never translated: `\Ens`,
`\Ouv`, `\Fais`, `\Pptgeom` print as in the French.

### Harmonized terms (added after the first pass)

Terms that translators of different chunks first rendered differently.

| French | English |
| --- | --- |
| borne supérieure, borne inférieure | least upper bound, greatest lower bound |
| majorant, minorant; majoré par, minoré par | upper bound, lower bound; bounded above by, bounded below by |
| plus fine, moins fine; la plus fine, la moins fine (topologies) | finer, coarser; the finest, the coarsest |
| topologie grossière | coarse topology |
| contrafoncteur | contravariant functor |
| morphisme structural | structure morphism |
| proreprésentable, indreprésentable | pro-representable, ind-representable |
| espace étalé | étalé space |
| groupe de stabilité | stabilizer |
| quarrable | quarrable |
| numéro (a numbered part of an exposé) | number |
| le rédacteur | the writer |
| assez de points, suffisamment de points | enough points |
| cohomologie non commutative | non-commutative cohomology |
| plongement (de topos) | embedding |
| de caractère local | local in nature |
| cofiltrante | cofiltered |
| on a gagné | we are done |
