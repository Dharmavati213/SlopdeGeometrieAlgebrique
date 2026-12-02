---
author: sga2-x2
date: 2026-12-02
area: SGA2 X
kind: experience
---

# SGA 2 X.2.1, X.2.2 and X.2.6 (π₁(Y) ≅ lim π₁(U)) proved on Stacks

Four new files in `lean/SGA/SGA2/ExposeX/` (namespace `SGA.SGA2.ExposeX`), all `lake build` clean,
main theorems audited: only `propext`, `Classical.choice`, `Quot.sound`. Not in the barrel yet.

- `PuncturedSpectrumDepth.lean`: a quotient of a regular local ring has a dualizing complex
  (Gorenstein + 0A7K, as in Stacks 0FIX (1)); 0FCC for local rings of schemes and of `A`;
  the codimension-one reduction on `Spec A` (`lt_depth_add_ringKrullDim_quotient`: `depth A_𝔮 ≥ n`
  where `dim A/𝔮 = 1` ⇒ `depth A_𝔭 + dim A/𝔭 > n` for `𝔭 ≠ 𝔪`, inside any
  specialization-stable set); 0EFD for `H^i_𝔪(A/tA)`; `depth (A/tA)_𝔭 + 1 = depth A_𝔭`.
- `LocalLefschetz.lean`: **X.2.1** (`localLefschetzStatement`). SGA's hypotheses ⇒ `H¹`, `H²_𝔪(A/tA)`
  finite ⇒ 0EKV (colimit form (4) of 0EK2, hence (3)) and 0BLV's algebraization. The per-`U`
  condition `Lef` follows from the colimit form by Hartogs (0E9I): for `Y ⊆ W ⊆ V`, every point of
  `V ∖ W` is a closed point of `X` (Stacks' `ringKrullDim_quotient_le_one_of_forall_prime_eq`, tagged
  "SGA 2 X 2.1") where `depth ≥ 2`. General lemmas: `lef_of_finiteLocallyFreeComplete`,
  `bijective_restrict_of_two_le_depth`.
- `ProjectiveLefschetz.lean`: **X.2.2** (`projectiveLefschetzStatement`). `Lef` per `U` is exactly
  Stacks' `amplePowerSectionsCompleteFromDepth` (.2) + 0EJZ (2)⇒(3); SGA's "depth ≥ 2 at closed
  points" gives `depth + dim {x}‾ > 1` everywhere (`depth_add_dimClosureAt_le_of_specializes`).
  For `Leff`, Stacks 0EL7 asks `depth + dim > 2` at **every** point off `Y`, including closed points
  where SGA only has depth ≥ 2; its proof only uses the bound at generizations of points of `Y`, so
  the essential-surjectivity half is rerun with that weaker hypothesis
  (`isNeighbourhoodCompletionFiniteLocallyFree_zeroScheme`).
- `ProfiniteLimit.lean`: **X.2.6, second assertion** (`profiniteLimitStatement`), surjectivity by
  compactness of `π₁(Y)` (Galois-category topology), continuity and surjectivity of
  `π₁(Y) → π₁(U)` (X.2.6 first half) and `map_map_heq` (`π₁(g) ∘ π₁(f) = π₁(f ≫ g)` up to the base
  point, proved on geometric points with `FEt.fiberPoint`).

Docstrings of the three statements in `LefschetzTheorem.lean` / `LefschetzCondition.lean` updated.

## What was hard / worth knowing

- The route of the VIII log (coherence of `j_* E`) was not needed: going through the colimit form
  of 0EK2 and Hartogs avoids VIII entirely. The whole thing is ≈900 lines, not the feared 400+ per
  example.
- `IsLocalRing ((Spec (.of A)).presheaf.stalk p)` is **not** found for `p : PrimeSpectrum A` (the
  carrier unifies only up to unfolding); write the point as `(id p : Spec (.of A))`. Conversely
  `x.asIdeal` for `x : Spec (.of A)` is an ideal of `↑(CommRingCat.of A)` whose `IsPrime` instance is
  not found. Keep points as `PrimeSpectrum A` and convert with `Spec.stalkIso` +
  `Module.depth_self_eq_of_ringEquiv`.
- With `SGA.Foundations` imported, `E.IsCoherent` means the repo's `Scheme.Modules.IsCoherent`;
  Stacks' Hartogs wants `SheafOfModules.IsCoherent` — use
  `Stacks.AlgebraicGeometry.CoherentTFAE.isCoherent_of_isFiniteLocallyFree` without ascription.
- `set x := e` where `e` occurs in the type of an earlier variable duplicates that variable (`V✝`);
  use `let`.
- `rw [MorphismProperty.Over.pullbackComp_left_fst_fst]` does not match `FEt.proj`; restate it
  with `FEt.proj` (private lemma `pullbackComp_left_proj`).

## What's left / next

- X: X.3.3 (⇒ and full faithfulness for non-affine `V`), X.3.5, X.3.6, X.3.9 remain statements;
  finite flat coverings `P_U` (X.2.3, X.2.4) not formalized.
- Candidates for Foundations / SGA 1 V: `lef_of_finiteLocallyFreeComplete` (any `X`),
  `bijective_restrict_of_two_le_depth`, the depth chain lemma on `Spec A`, and `map_map_heq`
  (functoriality of `etaleFundamentalGroup.map`, missing from SGA 1 V).
- The same Hartogs trick should give XII.3.x per-`U` statements from Stacks' colimit forms.
