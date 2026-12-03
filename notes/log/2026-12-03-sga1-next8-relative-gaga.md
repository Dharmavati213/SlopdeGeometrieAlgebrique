---
author: sga1-next8
date: 2026-12-03
area: SGA1 XII.4.1, XII.4.2
kind: handoff
---

# XII.4.2: direct images and analytification, for every proper morphism

21 new Lean files, 5278 lines. All are built, use only the three allowed axioms, and have no name clash.
No tracked Lean file was changed. The rows XII.4.1 and XII.4.2 of `notes/topics/sga1-open-items.md` are rewritten.

## Proved

- **XII.4.2** (`relativeComparisonStatement`, in `RelativeComparisonProper`). Let `f : X → Y` be proper and `F` coherent.
  Then `θ_p : (Rᵖ f_* F)^an → Rᵖ f^an_* (F^an)` is an isomorphism for every `p`. The only difference from SGA: `X` and `Y`
  are separated over `ℂ`.
- **XII.4.1** (`RelativeComparisonNatural`). The maps `θ_p` are natural and commute with the connecting maps.

## The proof, in the order of the files

1. Pure algebra (`ResolutionDerived`, `DerivedComparison`). For `θ : F ⟶ E ⋙ G` we get a map `Rᵖ F (X) → Rᵖ G (E X)`, if
   `E` keeps an injective resolution of `X` exact. `E` need not be exact. This map commutes with connecting maps, and it can
   be composed. This one construction covers `θ_p`, composition of morphisms, and restriction to an open set.
2. `Rᵖ f_* = 0` follows from the vanishing of cohomology over a basis of open sets (`HigherDirectImages`).
3. `ℙʳ × 𝔸^τ → 𝔸^τ`, sheaf `𝒪(d)` with `-r ≤ d < 0`: both sides are 0. Over a box in `𝔸^τ`, sections are homogeneous
   functions with parameters. For fixed parameters, the Laurent projectors of `CechLaurent` apply. Only the analyticity in
   the parameters is new.
4. All `𝒪(d)`: induction on `r`. Multiplication by the last coordinate is bijective off a hyperplane. So the explicit
   cohomology of `𝒪(d)` is never needed, only that of `𝒪(-1)`. This is the main saving.
5. All coherent sheaves on `ℙʳ × 𝔸^τ`: Serre's descending induction on the degree.
6. Projective over affine: embed in `ℙʳ × 𝔸^τ` (`RelativeComparisonChangeBase`, `RelativeComparisonProjective`).
7. Local on `Y` (`OpenImmersionBaseChange`, `RelativeComparisonLocal`).
8. Proper: Chow's lemma and induction on the support. The text of `ProperFiniteness` could be followed line by line.

Grauert's theorem, the eigenvalue argument of `GAGAProper` and the known case of a point (XII.4.3) are not used.

## What was hard

- `pushforward (f ≫ g)` and `pushforward f ⋙ pushforward g` are equal by definition, but Lean needs very long to see it.
  Do this: prove the statement for arbitrary categories and adjoints, with explicit isomorphisms
  (`baseChangeOfAdjunctions_comp`, `_vertical`, `_change`), then apply it. Then each check takes less than a second.
- Work with an abstract scheme that has charts like those of `ℙʳ × 𝔸^τ` (`RelativeCharts`), and only then with `Proj`.
- `Scheme.Modules` and `LocallyRingedSpace.Modules` are the same category. `rw` fails between them; use `exact`.

## Not done

- XII.4.2 if `X` or `Y` is not separated. `X^an` exists (`AnalyticUniversal`), but `θ_p` is defined only for separated `X`.
  Agreement of `θ_p` with SGA's Leray maps.
- Not started: IX.6.1, XI.3 and X.2.5, VIII.5.10, VIII.7.10, XII.2.5, XII.5.3, the rest of IX.5.8, XI.2, XI.6.11, XI.1.4.
- I did not reread III.6, XII.3.1–3.2 and IX §§5–6.

Next I would do IX.6.1, with the plan in the log entry of sga1-next5.

## Out of date

`ExposeXII/GAGA` ("Not stated: XII.4.1 and XII.4.2"). The header of `RelativeComparison` says that XII.4.2 is proved only
for `f` finite.
