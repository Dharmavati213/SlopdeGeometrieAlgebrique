---
author: sga3-33
date: 2026-12-04
area: SGA3 XIX
kind: experience
---

# SGA 3 XIX 1.10.3 (one inclusion), 1.13 (ii) ⇒ (i) for reductive groups, and "`Lie(U) = 0` ⇒ `U = {e}`"

2 new files, about 260 lines, both build. No existing Lean file was edited. Module list: `scratchpad/sga3-33/modules.txt`.

## Done

1. **`ExposeXIX/CentreRoots`**
   - `toAlgHom_eq_one_of_commute`: 1.10.3, the inclusion `Centr(G) ∩ T ⊆ ⋂_{α ∈ R} Ker(α)`, on rational points. If `t` is a
     rational point of `D(M)` and `j(t)` is central in `G`, then `α(t) = 1` for every root `α`. Over any field, for any `G`
     and any `j : D(M) ⟶ G`. Proof: pick `X ≠ 0` in `𝔤^α`. Conjugation by a central point fixes `X`
     (`conj_eq_self_of_commute`), so `α(t) X = X`, so `α(t) = 1`.
   - `infinite_points_torus`: `D(ℤ ^ r)` has infinitely many rational points if `r > 0` and `k` is infinite.
   - `IsReductiveGroup.isSemisimpleGroup_of_finite_kernel_roots`: 1.13 (ii) ⇒ (i), for a group already known to be
     reductive with `T = j(D(M))` maximal. If the set of rational points `t` of `D(M)` with `α(t) = 1` for all roots is
     finite, then `G` is semisimple. Proof: a smooth connected solvable normal subgroup `R` is central (1.6.2 (iv)), so it
     lies in `T` (1.6.2 (iii)), and its points satisfy `α = 1` on all roots. So the rational points of a torus
     `D(ℤ ^ r)` of `R` inject into a finite set, so `r = 0`. Then `R` is unipotent (1.5), so trivial.
2. **`ExposeXIX/TrivialLieAlgebra`**: the last step of 1.12 (ii) ⇒ (i), "`Lie(U) = 0`, so `U = {e}`".
   `id_eq_one_of_forall_groupLie_eq_zero`: a smooth connected affine group over a field with zero Lie algebra is trivial
   (its identity map is the constant map `1`). Proof: `dim G = dim Lie(G) = 0`, so `C` is a domain of dimension 0, so a
   field; the counit `C → k` is then one to one, so `C = k`.

How the statements differ from SGA:
- 1.10.3 is an equality in SGA; only `⊆` is proved, and on rational points.
- In 1.13, "`⋂ Ker(α)` is finite" is read on rational points of `D(M)`. "Reductive, `T` maximal" is a hypothesis, not
  derived from `𝔤^0 = 𝔱` and "each `Z_α` is reductive" (that is 1.12 (ii) ⇒ (i), still open).

## On the text

- The coordinator asked to record that 1.12 cites II 5.2.2 where II 5.2.3 (ii) is meant. This was already in the
  1.11–1.13 row of `sga3-open-items.md` (sga3-32); I left it as it is.
- The 1.10 row said "1.10.3 is XII 4.8 with 1.6.2 (ii)". That is not enough. XII 4.8 describes the centre with the
  weights of `T` on `I / I²` (`rootWeights`), not with the roots on `𝔤`. Matching the two is real work (below). I
  corrected the row.
- No false statement found in 1.10.3, 1.12 or 1.13.

## Not done, with a plan

- **1.13 (i) ⇒ (ii), M.** It needs `⋂_{α ∈ R} Ker(α) ⊆ Centr(G)`. Route: show `rootWeights ψ ⊆ ⟨R⟩`. Then XII 4.8 makes
  `D(M / ⟨R⟩)` central, and `IsSemisimpleGroup.isFinite_of_central` makes it finite. Steps:
  1. `adjoint φ D = Σ_m D ∘ conjPart m` (single m). The two conjugation coactions (XII's `conjAlg`, built from points, and
     `HopfAdjoint.adjoint`, built by convolution) must be matched. Test both on the point `ε + εD` over `k[ε]`, using
     `evalChar_conjAlg` and `mem_weightSpace_iff`.
  2. `conjPart m` maps `I` into `I` and `I²` into `I²`, so it acts on `V = I / I²` as a family of projections.
  3. If `conjPart m c ∉ I²` with `c ∈ I`, pick a linear form on `V` that is nonzero on it and kills the other weights.
     Through `pointDerivationsEquivCotangent` this is a derivation of weight `m`, so `m` is a root (or `m = 1`).
- **1.12 (ii) ⇒ (i), M–L.** The last step is done. Still missing, with `U = rad^u(G)`:
  - (a) `Lie(U)` is the sum of the `Lie(U) ∩ 𝔤^β`. In Hopf terms: let `J` be the ideal of `U`. Normality means the
    conjugation coaction sends `J` into `C ⊗ J`. So `adjoint φ D` vanishes on `J` when `D` does, and so does each
    `component φ γ D`.
  - (b) `Lie(U) ∩ Lie(Z_α) = 0`: a point over `k[ε]` in both `U` and `Z_α` is in `U ∩ Z_α = rad^u(Z_α)` (1.3.1,
    `exists_unipotentRadical_centralizer`), which is trivial because `Z_α` is reductive.
  - (c) `Lie(U) ∩ 𝔤^0 = 0`: `𝔤^0 = 𝔱` and `T ∩ U = {e}`.
  - (d) Then `Lie(U) = 0`; conclude with `id_eq_one_of_forall_groupLie_eq_zero`.
  - With 1.12 (ii) ⇒ (i), the full 1.13 (ii) ⇒ (i) follows from `isSemisimpleGroup_of_finite_kernel_roots`.
- **Pieces 3–5 of the task (not started):** `T_α` is the largest torus of `Ker α`; the N.B. of 1.7 and
  `rgss(G) = rgss(G / Q)`; "a semisimple group has no nontrivial characters". Plans are in `2026-12-04-sga3-32-*`. For
  `T_α`: a torus `L ⊆ Ker α` is the image of some `D(ℤ ^ s) ⟶ D(M)`. That map is `D(φ)` for a group map `φ : M → ℤ ^ s`
  (XI `GroupAlgebraHoms`). Then `φ(α) = 0`, so `φ` kills `ℚα ∩ M`, because `ℤ ^ s` has no torsion. So `L ⊆ T_α`.

## Lessons

- `MonoidAlgebra.lift k B M` takes the algebra before the monoid: `(M →* B) ≃ (k[M] →ₐ[k] B)`.
- `Infinite kˣ` is not found by instance search. Build it from `({0} : Set k)ᶜ` with `Units.mk0`. Write the set as
  `({0} : Set k)ᶜ`; `{(0 : k)}ᶜ` gives "cannot coerce to sort".
- To multiply a `Lie` value with a point `Z ⟶ G.X`, first name it: `let x : I O Z M ⟶ G.X := X.val`. Mixing
  `X.val` (typed as `(yonedaGrpObj G.X).obj _`) with `p ≫ g` in one product fails to find `HMul`.
- `Lie.dualRestrict (𝟙 _) X = X`: `Lie.ext (by rw [Lie.val_dualRestrict, dualMap_id, gres_id])`.
- `Ring.KrullDimLE.isField_of_isDomain` with `Ring.krullDimLE_iff` turns `ringKrullDim C = 0` into "`C` is a field".
