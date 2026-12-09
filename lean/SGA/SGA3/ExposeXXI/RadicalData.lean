/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA3.ExposeXXI.TrivialFactor

/-!
# SGA 3, Exposé XXI, 6.3.4–6.3.6 for the root data `corad(𝓡)` and `rad(𝓡)`

`Radical` proves 6.3 on the groups. Here the statements are about the trivial root data
`corad(𝓡) = (N, N^*, ∅, ∅)`, `N = ⋂_α Ker(α^*)` (`corad`), and `rad(𝓡) = corad(𝓡^*)^*` (`rad`), whose
group is the dual of `⋂_α Ker(α)` in `M^*` (SGA's `M / V(R) ∩ M`, by 6.3.1).

* `coradToRad`, `isIsogeny_coradToRad` (6.3.4): the morphism `u : corad(𝓡) → rad(𝓡)` is an isogeny.
* `nGroupEquivIsogenyKCoradToRad` (6.3.5): `N(𝓡) = K(u)`.
* `reductiveRank_corad`, `reductiveRank_rad`, `isSemisimple_tfae_corad_rad` (6.3.6).
-/

open Set

namespace SGA.SGA3.ExposeXXI

variable {ι M M' : Type*} [AddCommGroup M] [AddCommGroup M'] {P : RootDatum ι M M'}
  [Finite ι] [Module.Free ℤ M] [Module.Finite ℤ M] [Module.Free ℤ M'] [Module.Finite ℤ M']

variable (P) in
/-- XXI.6.3.4: the morphism `u : corad(𝓡) → rad(𝓡)`. On the groups it is `x ↦ (y ↦ (x, y))`, from
`⋂_α Ker(α^*)` to the dual of `⋂_α Ker(α)`. -/
noncomputable def coradToRad : RootPairing.Hom (corad P) (rad P) where
  weightMap := toCoradicalDual P.flip ∘ₗ (coradical P).subtype
  coweightMap := toCoradicalDual P ∘ₗ (coradical P.flip).subtype
  indexEquiv := Equiv.refl Empty
  weight_coweight_transpose := rfl
  root_weightMap := funext fun i ↦ i.elim
  coroot_coweightMap := funext fun i ↦ i.elim

omit [Finite ι] in
lemma coradToRad_weightMap_apply (x : coradical P) (y : coradical P.flip) :
    (coradToRad P).weightMap x y = P.toLinearMap (x : M) (y : M') := rfl

/-- **XXI.6.3.4**: `u : corad(𝓡) → rad(𝓡)` is an isogeny. -/
theorem isIsogeny_coradToRad : IsIsogeny (coradToRad P) := by
  have hker : LinearMap.ker (toCoradicalDual P.flip) = saturation (P.rootSpan ℤ) :=
    coradical_dual_ker P.flip
  refine ⟨fun x y hxy ↦ ?_, ?_⟩
  · -- `u(x - y) = 0`, so `x - y ∈ V(R) ∩ M`, and it is in the coradical
    have h1 : (x : M) - y ∈ saturation (P.rootSpan ℤ) := by
      rw [← hker, LinearMap.mem_ker, map_sub, sub_eq_zero]
      exact hxy
    have h2 := coradicalToRadical_injective P (a₁ := x - y) (a₂ := 0) (by
      change (saturation (P.rootSpan ℤ)).mkQ ((x : M) - y) = (saturation (P.rootSpan ℤ)).mkQ 0
      rw [map_zero, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      exact h1)
    exact sub_eq_zero.mp h2
  · obtain ⟨n, hn, hn'⟩ := (finite_quotient_iff _).mp (finite_coradicalToRadical P)
    refine (finite_quotient_iff _).mpr ⟨n, hn, fun ψ ↦ ?_⟩
    obtain ⟨m, rfl⟩ := coradical_dual_surjective P.flip ψ
    obtain ⟨c, hc⟩ := hn' ((saturation (P.rootSpan ℤ)).mkQ m)
    refine ⟨c, ?_⟩
    change toCoradicalDual P.flip (c : M) = n • toCoradicalDual P.flip m
    rw [← map_zsmul, ← sub_eq_zero, ← map_sub, ← LinearMap.mem_ker, hker]
    have : (saturation (P.rootSpan ℤ)).mkQ ((c : M) - n • m) = 0 := by
      rw [map_sub, map_zsmul]
      exact sub_eq_zero.mpr hc
    rwa [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at this

/-- **XXI.6.3.5**: `N(𝓡) = K(u)` for `u : corad(𝓡) → rad(𝓡)`. -/
noncomputable def nGroupEquivIsogenyKCoradToRad : nGroup P ≃ₗ[ℤ] isogenyK (coradToRad P) := by
  let T := toCoradicalDual P.flip
  let g := (LinearMap.range (coradToRad P).weightMap).mkQ ∘ₗ T
  have hg : Function.Surjective g :=
    (Submodule.mkQ_surjective _).comp (coradical_dual_surjective P.flip)
  have hker : LinearMap.ker g = saturation (P.rootSpan ℤ) ⊔ coradical P := by
    have hrange : LinearMap.range (coradToRad P).weightMap = (coradical P).map T := by
      change LinearMap.range (T ∘ₗ (coradical P).subtype) = _
      rw [LinearMap.range_comp, Submodule.range_subtype]
    rw [LinearMap.ker_comp, Submodule.ker_mkQ, hrange, Submodule.comap_map_eq,
      coradical_dual_ker P.flip, sup_comm]
    rfl
  exact (Submodule.quotEquivOfEq _ _ hker.symm).trans (g.quotKerEquivOfSurjective hg)

omit [Module.Free ℤ M'] [Module.Finite ℤ M'] in
/-- XXI.6.3.6: `rgred(corad(𝓡)) + rgss(𝓡) = rgred(𝓡)`. -/
theorem reductiveRank_corad : reductiveRank (corad P) + semisimpleRank P = reductiveRank P :=
  finrank_coradical P

/-- XXI.6.3.6: `rgred(rad(𝓡)) = rgred(corad(𝓡))`. -/
theorem reductiveRank_rad : reductiveRank (rad P) = reductiveRank (corad P) :=
  (reductiveRank_eq _ isIsogeny_coradToRad).symm

/-- **XXI.6.3.6**: `𝓡` is semisimple if and only if `corad(𝓡) = 0`, if and only if `rad(𝓡) = 0`. -/
theorem isSemisimple_tfae_corad_rad :
    [IsSemisimple P, Subsingleton (coradical P),
      Subsingleton (Module.Dual ℤ (coradical P.flip))].TFAE := by
  have hc : IsSemisimple P ↔ Subsingleton (coradical P) := by
    rw [show IsSemisimple P ↔ coradical P = ⊥ from (isSemisimple_tfae (P := P)).out 1 2,
      ← Submodule.finrank_eq_zero, Module.finrank_zero_iff]
  have hr : Subsingleton (coradical P) ↔ Subsingleton (Module.Dual ℤ (coradical P.flip)) := by
    have h := reductiveRank_rad (P := P)
    unfold reductiveRank at h
    rw [← Module.finrank_zero_iff (R := ℤ) (M := coradical P),
      ← Module.finrank_zero_iff (R := ℤ) (M := Module.Dual ℤ (coradical P.flip)), h]
  tfae_have 1 ↔ 2 := hc
  tfae_have 2 ↔ 3 := hr
  tfae_finish

end SGA.SGA3.ExposeXXI
