---
author: sga4-6
date: 2026-12-03
area: SGA4 I II III IV V Vbis VI
kind: handoff
---

# SGA 4 I–VI: Giraud, subtopoi, gluing, Deligne, and cheap rows

## Proved

"Small site" means that the category is small. All topoi are over one universe.

| Item | File | Difference from SGA |
| --- | --- | --- |
| I 2.3.2, 2.3.3, 2.5, 2.6, 3.3, 3.5, 3.6 | `ExposeI/SetLimits` | cardinal bounds when the index objects are in the universe of the sets |
| I 5.1, 5.4 (1)–(3), 5.5, 5.5.1, 5.5.2 | `ExposeI/KanExtensionFormulas` | 5.4 (3): an isomorphism, not an equality |
| I 6.2, 6.3 | `ExposeI/ConservativeFamilies` | 6.3 with the condition that SGA leaves out |
| I 7.2, 7.3 (i), 7.4, 7.5, 7.7, 7.8, 7.10 | `ExposeI/GeneratingFamilies` | no cardinal bounds; 7.2 (iii) c) first half |
| II 2.2, 2.3, 2.6, 4.4, 4.4.4, 4.6 | `ExposeII/CoveringFamilies` | 4.6 (2) b), c) in words about arrows |
| II 4.3 (1)–(3), 4.5.1, 4.8 | `ExposeII/SheafColimits` | 4.3 (2) for one epimorphism |
| II 5.5 | `ExposeII/LeftExactLocalizations` | none |
| III 2.2, 3.7 | `ExposeIII/Cocontinuous` | none |
| IV 1.2 (i) ⇔ (ii) ⇔ (iv), 1.2.1 "if" | `ExposeIV/Giraud` | (iii) missing; 1.2.1 for small `C` |
| IV 1.4, 1.5, 1.6 (i) ⇔ (ii), 1.7 | `ExposeIV/RightAdjoints` | 1.4: sets, one direction; 1.7: "keeps small colimits" |
| IV 9.1.2 c), d), 9.1.3, 9.1.4 | `ExposeIV/SubtopoiTopologies`, `SubtopoiIntersections` | small site |
| IV 9.5.4 | `ExposeIV/Gluing` | small site |
| V 0.4 | `ExposeV/AcyclicClass` | the derived functor on complexes is an instance argument |
| V 1.6, 1.7.1, 4.9 (3), 8.2.9; Vbis 4.1.1 | `ExposeV/FlatModules`, `ExposeVbis/ProperBaseChange` | recorded from Stacks; commutative rings |
| VI 1.7, 1.8, 1.9.1, 1.10 (i), 1.13, 1.14, 1.18, 2.1 in part | `ExposeVI/QuasiCompactArrows` | small site |
| VI 2.3, 9.0 (Deligne) | `ExposeVI/LocallyCoherent` | small site |

The general results are in `Foundations/Topos/`: `LeftExactLocalization`, `GiraudExactness`, `GiraudSite`,
`GiraudEquivalence`.

## What I found wrong

- I 6.3 is false as printed. It needs 6.2 (iii)'s condition: an arrow that is mono and epi is an isomorphism.
  Counterexample: `{0 < 1}` → point. The whole of §6 gives no earlier condition.
- `IsLocallyCoherentTopos` in `ExposeVI/Finiteness` asks for less than SGA 2.3. So `DeligneStatement` says more than
  SGA 9.0. It is not proved. The right definition is `IsLocallyAlgebraicTopos`.

## How the main proofs go

- Localizations: take the finest topology for which the objects of the subcategory are sheaves. A sieve whose inclusion is
  inverted covers. Then the map `F → LF` is locally bijective.
- Giraud: "mono and epi ⇒ iso" comes first. Glue two copies of `Y` along `Q`; the two maps from `Y` agree exactly on `Q`.
  Then every epimorphism is effective, and a sheaf is a quotient of a sum of generators.
- Gluing: the two restrictions detect isomorphisms. The topology of the closed part is compared through the sheaf of closed
  sieves. An object is the fibre product of its two parts.
- Deligne: choose a small generating class, close it under fibre products, apply Giraud, then Stacks 00YQ.

## Left, and what I would do next

- IV 1.2 (iii), then 1.4 and 1.7 as printed. IV 9.5.5–9.6: a glued category is a topos, now by Giraud.
- VI 1.10 (ii), then 1.11–1.19 and 2.2. These are formal.
- IV 9.4.1, 9.4.2 (closed subtopoi), from `complementTopology`.
- The other cheap rows of III, V, Vbis and IV 3–8, 10–13 are untouched.
