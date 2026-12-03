---
author: sga4-2
date: 2026-12-03
area: SGA4 IX XIII XIV XVII XVIII, Foundations/Etale
kind: handoff
---

# SGA 4 phase 1: the two drafts, and most of the list sga4-1 left

All files below build through `lk`, and they import together without name clashes. `#print axioms` on
their 64 public declarations gives only `propext`, `Classical.choice`, `Quot.sound`. Nothing is in a
barrel. Every item number was checked against `translation/SGA4`.

## The two drafts

Both compiled on the first try. I then changed what they say.

- `ExposeXVII/Constructibility`: 5.3.8 now has SGA's form. `k` is separably closed (Stacks 0GLH wants
  it algebraically closed) and the groups `H^q_c(X, F)` are finite. The statements hold for any
  compactification. 5.3.6 is as before.
- `ExposeXVIII/PoincareDuality`: the number was wrong. It proves 3.2.6 (over an algebraically closed
  field), for `X` proper and connected and prime `n`. It is not 3.2.5, which is over any base.

## New files

| File | What it proves |
| --- | --- |
| `Foundations/Etale/ConstructibleSeparablyClosed` | constructible sheaves on `Spec k`, `k` separably closed, have finitely generated sections |
| `Foundations/Etale/BoundedSiteInverseImage` | inverse images on the two étale sites agree, also for composites |
| `Foundations/Etale/ConstructibleLimits` | Stacks 09YU (3) on mathlib's site |
| `ExposeIX/Stratification` | IX 2.4 (i), both directions, for modules |
| `ExposeIX/LimitsConstructible` | IX 2.7.4 for modules, directed index set |
| `ExposeIX/CurveRootsOfUnity` | IX 4.5 and 4.6 for smooth curves over an algebraically closed field; 4.7 in degrees 1 and 2 |
| `ExposeXIII/EtaleCoverings` | XIII 1.1 and 2.1 (Stacks 0A48, more general) |
| `ExposeXIV/FiniteCohomology` | XIV 1.2, exact |
| `ExposeXVIII/UpperShriekFunctoriality` | XVIII 3.1.12.3, 3.1.13, 3.1.14 b) |
| `ExposeXVIII/UpperShriekOpenImmersion` | XVIII 3.1.8 (iii) for open immersions |

## What was hard

- Fullness in IX 2.7.4. Stacks proves it on the bounded site, and moving it to mathlib's site needs the
  two composition isomorphisms `(f ≫ g)^* ≅ g^* f^*` to match. The trick is to check this on direct
  images, where every map is restriction along an isomorphism of fibre products, and then carry it to
  inverse images by a general lemma on mates (`Adjunction.map_comp_leftAdjointCompIso`). Stacks'
  `SmallEtale.mateEquiv_restrictionPullbackBaseChange` is the key input.
- `rw [← cancel_mono …]` on these sheaf categories hits the universe trap; `Iso.cancel_iso_hom_right`
  applied as a term does not.
- `simp` fails on composites in `X.Etale` ("not type-correct under implicit transparency"). Prove the
  rearrangement as a lemma in an abstract category and apply it.
- The quotient of `Sheaf.H` by a subgroup times out on `Normal`; state kernel and surjectivity instead.

## Missing

- XVIII 2.9 (trace) and 3.2.5 over a general base: I searched Stacks by SGA tag and by name and found
  neither.
- XVIII 3.1.13, cocycle condition: I found associativity of `R(gf)_! ≅ Rg_! Rf_!` in Stacks on `D⁺` only.
- XVIII 3.1.12.2: it needs the projection formula map to be natural in `E`; I found no such
  lemma in Stacks.
- XVIII 3.1.8 (i), (ii), and (iii) for étale maps that are not open immersions.
- IX 2.4, 2.7.4 for sheaves of sets or groups; IX 4.1–4.4; `H⁰` in 4.7 on mathlib's site (Stacks has it
  on the bounded site).
- XIII: the exposé is the end of the proof of proper base change; nearby cycles are in SGA 7. 1.2–1.5,
  2.2, 2.3, 3.1 are not formalized.
- XIX: going by the SGA tags, Stacks has smooth pairs over a field (XVI 3.7, already done) and parts
  of 3.3; I did not look further.

Next: naturality of the projection formula map, which gives 3.1.12.2; `Rf_! = f_!` for separated étale
`f`, which gives the rest of 3.1.8 (iii); 3.2.6 for non-proper `X`.
