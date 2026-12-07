/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeII.Coordinates

/-!
# SGA 1, II.4.9 and II.4.11: all the equivalent conditions

`Coordinates` proves two of the four conditions of II.4.9 and of II.4.11. This file adds the others:

* `formallyEtale_coordinates_tfae`: II.4.9, (i) ⇔ (ii) ⇔ (iii) ⇔ (iv).
* `exists_basis_cotangent`: the last assertion of II.4.9. The classes of the `gᵢ` form a basis of `J/J²`.
  (The map `J/J² → Ω¹_{X/S} ⊗ 𝒪_Y` is universally injective, because it has a retraction. See
  `formallySmooth_iff_split_injection`.)
* `minimalGenerators_tfae`: II.4.11, (i) ⇔ (ii) ⇔ (iii) ⇔ (iv).

As in `Coordinates` the statements are about the local ring `P = 𝒪_{X,x}` and the ideal `J = 𝒥_x`. The
fibre `Ω¹_{Y/S}(x)` is written `κ(x) ⊗_P Ω¹_{(P/J)/R}`.
-/

universe u

open Algebra KaehlerDifferential TensorProduct IsLocalRing Function

namespace SGA.SGA1.ExposeII

/-! ### Linear algebra -/

section LinearAlgebra

variable {K V W ι κ : Type*} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
  (π : V →ₗ[K] W) {u : ι → V} {w : κ → V}

private lemma sumElim_of_span_eq_ker (hu : LinearIndependent K u)
    (hker : Submodule.span K (Set.range u) = LinearMap.ker π) (hw : LinearIndependent K (π ∘ w))
    (hw' : Submodule.span K (Set.range (π ∘ w)) = ⊤) :
    LinearIndependent K (Sum.elim u w) ∧ Submodule.span K (Set.range (Sum.elim u w)) = ⊤ := by
  constructor
  · refine linearIndependent_sum.mpr ⟨by simpa using hu, by simpa using hw.of_comp, ?_⟩
    rw [Sum.elim_comp_inl, Sum.elim_comp_inr, hker]
    exact (Submodule.range_ker_disjoint hw).symm
  · rw [Set.Sum.elim_range, Submodule.span_union, hker]
    rw [Set.range_comp, ← Submodule.map_span] at hw'
    rw [_root_.eq_top_iff, ← Submodule.comap_top π, ← hw', Submodule.comap_map_eq, sup_comm]

private lemma quotient_of_span_eq_ker (hπ : Surjective π)
    (hker : Submodule.span K (Set.range u) = LinearMap.ker π)
    (h : LinearIndependent K (Sum.elim u w))
    (h' : Submodule.span K (Set.range (Sum.elim u w)) = ⊤) :
    LinearIndependent K (π ∘ w) ∧ Submodule.span K (Set.range (π ∘ w)) = ⊤ := by
  obtain ⟨-, h2, h3⟩ := linearIndependent_sum.mp h
  rw [Sum.elim_comp_inl, Sum.elim_comp_inr, hker] at h3
  rw [Sum.elim_comp_inr] at h2
  refine ⟨h2.map h3.symm, ?_⟩
  rw [Set.Sum.elim_range, Submodule.span_union, hker] at h'
  have h4 := congrArg (Submodule.map π) h'
  rw [Submodule.map_sup, Submodule.map_top, LinearMap.range_eq_top.mpr hπ, Submodule.map_span,
    ← Set.range_comp, LinearMap.le_ker_iff_map.mp (le_refl (LinearMap.ker π)), bot_sup_eq] at h4
  exact h4

private lemma span_eq_ker_of_quotient (hu : ∀ i, π (u i) = 0)
    (h' : Submodule.span K (Set.range (Sum.elim u w)) = ⊤) (hw : LinearIndependent K (π ∘ w)) :
    Submodule.span K (Set.range u) = LinearMap.ker π := by
  have hle : Submodule.span K (Set.range u) ≤ LinearMap.ker π := by
    rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    exact hu i
  refine le_antisymm hle fun x hx ↦ ?_
  have hx' : x ∈ Submodule.span K (Set.range (Sum.elim u w)) := h' ▸ Submodule.mem_top
  rw [Set.Sum.elim_range, Submodule.span_union, Submodule.mem_sup] at hx'
  obtain ⟨y, hy, z, hz, rfl⟩ := hx'
  have hz' : z ∈ LinearMap.ker π := by
    have h1 : π y = 0 := hle hy
    have h2 : π (y + z) = 0 := hx
    rw [map_add, h1, zero_add] at h2
    exact h2
  have h0 : z = 0 := (Submodule.disjoint_def.mp (Submodule.range_ker_disjoint hw)) z hz hz'
  rw [h0, add_zero]
  exact hy

end LinearAlgebra

/-! ### Minimal systems of generators -/

section Minimal

variable {P : Type u} [CommRing P]

/-- The family `g` is a minimal system of generators of the ideal `J`: it generates `J`, and it does not if
one omits a member. -/
def IsMinimalGenerators {ι : Type*} (J : Ideal P) (g : ι → P) : Prop :=
  Ideal.span (Set.range g) = J ∧ ∀ i, Ideal.span (g '' (Set.univ \ {i})) ≠ J

variable [IsLocalRing P] {J : Ideal P} {ι : Type*} {g : ι → P} (hg : ∀ i, g i ∈ J)

private lemma span_tmul_eq_top_iff (hJ : J.FG) (s : Set ι) :
    Submodule.span (ResidueField P)
      ((fun i ↦ (1 : ResidueField P) ⊗ₜ[P] (⟨g i, hg i⟩ : J)) '' s) = ⊤ ↔ Ideal.span (g '' s) = J := by
  have : Module.Finite P J := .of_fg hJ
  have h1 : Submodule.span P ((fun i ↦ (⟨g i, hg i⟩ : J)) '' s) = ⊤ ↔ Ideal.span (g '' s) = J := by
    have h := span_subtype_eq_top_iff J J rfl (fun i : s ↦ g i) (fun i ↦ hg i)
    rw [Set.image_eq_range, Set.image_eq_range]
    exact h
  have h2 := Submodule.restrictScalars_span P (ResidueField P) Ideal.Quotient.mk_surjective
    ((fun i ↦ (1 : ResidueField P) ⊗ₜ[P] (⟨g i, hg i⟩ : J)) '' s)
  rw [← h1, ← map_tensorProduct_mk_eq_top (R := P) (M := J), Submodule.map_span, ← Set.image_comp,
    ← Submodule.restrictScalars_eq_top_iff P, h2]
  rfl

/-- A family of elements of `J` is a minimal system of generators if and only if it is a basis of
`J/𝔪 J`. -/
lemma isMinimalGenerators_iff (hJ : J.FG) : IsMinimalGenerators J g ↔
    LinearIndependent (ResidueField P) (fun i ↦ (1 : ResidueField P) ⊗ₜ[P] (⟨g i, hg i⟩ : J)) ∧
      Ideal.span (Set.range g) = J := by
  rw [IsMinimalGenerators, and_comm]
  refine and_congr_left fun hsp ↦ ?_
  rw [linearIndependent_iff_notMem_span]
  refine forall_congr' fun i ↦ not_congr ?_
  rw [← span_tmul_eq_top_iff hg hJ]
  have hsp' := (span_tmul_eq_top_iff hg hJ Set.univ).mpr (by rwa [Set.image_univ])
  refine ⟨fun h ↦ h ▸ Submodule.mem_top, fun h ↦ ?_⟩
  rw [_root_.eq_top_iff, ← hsp', Submodule.span_le]
  rintro _ ⟨j, -, rfl⟩
  by_cases hj : j = i
  · subst hj
    exact h
  · exact Submodule.subset_span ⟨j, ⟨trivial, hj⟩, rfl⟩

end Minimal

/-! ### The conormal map at a point -/

section Conormal

variable (R : Type u) {P : Type u} [CommRing R] [CommRing P] [Algebra R P] [IsLocalRing P]

/-- The differential `df(x)` of `f` at the closed point, in `κ ⊗ Ω¹`. -/
local notation "δ" => fun f ↦ (1 : ResidueField P) ⊗ₜ[P] D R P f

/-- The map `κ ⊗ J → κ ⊗ Ω¹`, for `J ⊆ 𝔪`. -/
noncomputable def conormalMapAt (J : Ideal P) (hJ : J ≤ maximalIdeal P) :
    ResidueField P ⊗[P] J →ₗ[ResidueField P] ResidueField P ⊗[P] Ω[P⁄R] :=
  LinearMap.liftBaseChange _
    { toFun := fun j ↦ (1 : ResidueField P) ⊗ₜ[P] D R P j.1
      map_add' := fun x y ↦ by rw [Submodule.coe_add, map_add, tmul_add]
      map_smul' := fun r x ↦ by
        rw [SetLike.val_smul, smul_eq_mul, Derivation.leibniz, tmul_add, RingHom.id_apply,
          tmul_smul, tmul_smul, ← algebraMap_smul (ResidueField P) x.1, ResidueField.algebraMap_eq,
          (residue_eq_zero_iff x.1).mpr (hJ x.2), zero_smul, add_zero] }

lemma conormalMapAt_tmul (J : Ideal P) (hJ : J ≤ maximalIdeal P) (j : J) :
    conormalMapAt R J hJ (1 ⊗ₜ j) = (1 : ResidueField P) ⊗ₜ[P] D R P j.1 := by
  rw [conormalMapAt, LinearMap.liftBaseChange_tmul, one_smul]
  rfl

/-- The map `Ω¹_{X/S}(x) → Ω¹_{Y/S}(x)`. -/
noncomputable def restrictAt (J : Ideal P) :
    ResidueField P ⊗[P] Ω[P⁄R] →ₗ[ResidueField P] ResidueField P ⊗[P] Ω[P ⧸ J⁄R] :=
  (KaehlerDifferential.map R R P (P ⧸ J)).baseChange (ResidueField P)

lemma restrictAt_tmul (J : Ideal P) (f : P) : restrictAt R J (1 ⊗ₜ D R P f) =
    (1 : ResidueField P) ⊗ₜ[P] D R (P ⧸ J) (Ideal.Quotient.mk J f) := by
  rw [restrictAt, LinearMap.baseChange_tmul, map_D]
  rfl

lemma restrictAt_surjective (J : Ideal P) : Surjective (restrictAt R J) :=
  LinearMap.lTensor_surjective _ (map_surjective_of_surjective R R P (P ⧸ J) Ideal.Quotient.mk_surjective)

/-- An element of `Ω¹_{X/S}` that vanishes in `Ω¹_{Y/S}` has at `x` the same value as some `dj`, `j ∈ J`. -/
private lemma exists_tmul_eq_of_map_eq_zero (J : Ideal P) (hJ : J ≤ maximalIdeal P) (z : Ω[P⁄R])
    (hz : KaehlerDifferential.map R R P (P ⧸ J) z = 0) :
    ∃ j ∈ J, (1 : ResidueField P) ⊗ₜ[P] z = (1 : ResidueField P) ⊗ₜ[P] D R P j := by
  have h1 : mapBaseChange R P (P ⧸ J) (1 ⊗ₜ z) = 0 := by rw [mapBaseChange_tmul, hz, smul_zero]
  obtain ⟨y, hy⟩ :=
    ((exact_kerCotangentToTensor_mapBaseChange R P (P ⧸ J) Ideal.Quotient.mk_surjective).1 _).mp h1
  obtain ⟨j, rfl⟩ := Ideal.toCotangent_surjective _ y
  rw [kerCotangentToTensor_toCotangent] at hy
  refine ⟨j.1, Ideal.Quotient.eq_zero_iff_mem.mp j.2, ?_⟩
  let φ : P ⧸ J →ₗ[P] ResidueField P := (Ideal.Quotient.factorₐ P hJ).toLinearMap
  have h2 := congrArg (φ.rTensor Ω[P⁄R]) hy
  rw [LinearMap.rTensor_tmul, LinearMap.rTensor_tmul] at h2
  have h3 : φ 1 = 1 := map_one (Ideal.Quotient.factorₐ P hJ)
  rw [h3] at h2
  exact h2.symm

private lemma ker_restrictAt (J : Ideal P) (hJ : J ≤ maximalIdeal P) :
    LinearMap.ker (restrictAt R J) = LinearMap.range (conormalMapAt R J hJ) := by
  apply le_antisymm
  · intro x hx
    have hex := lTensor_exact (ResidueField P)
      (LinearMap.exact_subtype_ker_map (KaehlerDifferential.map R R P (P ⧸ J)))
      (map_surjective_of_surjective R R P (P ⧸ J) Ideal.Quotient.mk_surjective)
    obtain ⟨y, rfl⟩ := (hex x).mp hx
    induction y with
    | zero => rw [map_zero]; exact Submodule.zero_mem _
    | add a b ha hb =>
      rw [map_add]
      exact Submodule.add_mem _ (ha (by exact (hex _).mpr ⟨_, rfl⟩))
        (hb (by exact (hex _).mpr ⟨_, rfl⟩))
    | tmul a z =>
      obtain ⟨j, hj, h⟩ := exists_tmul_eq_of_map_eq_zero R J hJ z.1 z.2
      refine ⟨a ⊗ₜ ⟨j, hj⟩, ?_⟩
      rw [LinearMap.lTensor_tmul, Submodule.subtype_apply]
      have e1 (M : Type u) [AddCommGroup M] [Module P M] (m : M) :
          a ⊗ₜ[P] m = a • ((1 : ResidueField P) ⊗ₜ[P] m) := by
        rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
      rw [e1, e1, map_smul, conormalMapAt_tmul, h]
  · rintro _ ⟨y, rfl⟩
    induction y with
    | zero => rw [map_zero]; exact Submodule.zero_mem _
    | add a b ha hb => rw [map_add]; exact Submodule.add_mem _ ha hb
    | tmul a j =>
      rw [← mul_one a, ← smul_eq_mul, ← TensorProduct.smul_tmul', map_smul, conormalMapAt_tmul]
      refine Submodule.smul_mem _ _ ?_
      rw [LinearMap.mem_ker, restrictAt_tmul, Ideal.Quotient.eq_zero_iff_mem.mpr j.2, map_zero,
        tmul_zero]

/-- If the `gᵢ` generate `J`, their differentials at `x` span the kernel of
`Ω¹_{X/S}(x) → Ω¹_{Y/S}(x)`. -/
private lemma span_tmul_eq_ker {ι : Type*} (J : Ideal P) (hJ : J ≤ maximalIdeal P) (hfg : J.FG)
    (g : ι → P) (hg : Ideal.span (Set.range g) = J) :
    Submodule.span (ResidueField P) (Set.range fun i ↦ (1 : ResidueField P) ⊗ₜ[P] D R P (g i)) =
      LinearMap.ker (restrictAt R J) := by
  have hmem (i : ι) : g i ∈ J := hg ▸ Ideal.subset_span ⟨i, rfl⟩
  have h := (span_tmul_eq_top_iff hmem hfg Set.univ).mpr (by rwa [Set.image_univ])
  rw [ker_restrictAt R J hJ, LinearMap.range_eq_map, ← h, Submodule.map_span, ← Set.image_comp,
    Set.image_univ]
  congr 2
  funext i
  exact (conormalMapAt_tmul R J hJ ⟨g i, hmem i⟩).symm

/-- If `Y` is smooth at `x`, then `κ ⊗ J → κ ⊗ Ω¹` is injective. -/
private lemma conormalMapAt_injective [FormallySmooth R P] [EssFiniteType R P] (J : Ideal P)
    (hJ : J ≤ maximalIdeal P) (hfg : J.FG) (hY : FormallySmooth R (P ⧸ J)) :
    Injective (conormalMapAt R J hJ) := by
  have : Module.Free P Ω[P⁄R] := free_kaehler_of_formallySmooth R P
  obtain ⟨p, g, hgJ, hli⟩ := (formallySmooth_quotient_iff_exists_linearIndependent J hJ hfg).mp hY
  have hmem (i : Fin p) : g i ∈ J := hgJ ▸ Ideal.subset_span ⟨i, rfl⟩
  have h := (span_tmul_eq_top_iff hmem hfg Set.univ).mpr (by rwa [Set.image_univ])
  rw [Set.image_univ] at h
  have hli' : LinearIndependent (ResidueField P) (conormalMapAt R J hJ ∘ fun i ↦
      (1 : ResidueField P) ⊗ₜ[P] (⟨g i, hmem i⟩ : J)) := by
    convert hli using 1
    funext i
    exact conormalMapAt_tmul R J hJ ⟨g i, hmem i⟩
  have hd := Submodule.range_ker_disjoint hli'
  rw [h, top_disjoint] at hd
  exact LinearMap.ker_eq_bot.mp hd

end Conormal

/-! ### II.4.9 and II.4.11 -/

section Main

variable {R P : Type u} [CommRing R] [CommRing P] [Algebra R P] [IsLocalRing P]
  [FormallySmooth R P] [EssFiniteType R P]

/-- **II.4.9**, local form: let `P = 𝒪_{X,x}` be local, essentially of finite type and formally smooth over
`R` (`X` is smooth over `S` at `x`), `J ⊆ 𝔪_P` a finitely generated ideal (the ideal of `Y` at `x ∈ Y`), and
`g₁,…,gₚ,h₁,…,h_q` elements of `P`. The following are equivalent:

1. `(g, h) : X → S[t₁,…,tₙ]` is étale at `x`, and the `gᵢ` generate `J`;
2. `Y` is smooth over `S` at `x`, `gᵢ ∈ J`, the `dgᵢ(x)`, `dhⱼ(x)` form a basis of `Ω¹_{X/S}(x)`, and the
   `dh'ⱼ(x)` form a basis of `Ω¹_{Y/S}(x)`, where `h'ⱼ` is the restriction of `hⱼ` to `Y`;
3. the `gᵢ` generate `J`, and the `dgᵢ(x)`, `dhⱼ(x)` form a basis of `Ω¹_{X/S}(x)`;
4. `Y` is smooth over `S` at `x`, the `gᵢ` form a minimal system of generators of `J`, and the `dh'ⱼ(x)` form
   a basis of `Ω¹_{Y/S}(x)`.

SGA's `x` need not lie on `Y`, but the conditions only make sense if it does. -/
theorem formallyEtale_coordinates_tfae {p q : ℕ} (J : Ideal P) (hJ : J ≤ maximalIdeal P) (hfg : J.FG)
    (g : Fin p → P) (h : Fin q → P) : List.TFAE [
      Ideal.span (Set.range g) = J ∧
        (MvPolynomial.aeval (R := R) (Sum.elim g h)).toRingHom.FormallyEtale,
      FormallySmooth R (P ⧸ J) ∧ (∀ i, g i ∈ J) ∧
        (LinearIndependent (ResidueField P) (Sum.elim
          (fun i ↦ (1 : ResidueField P) ⊗ₜ[P] D R P (g i))
          (fun j ↦ (1 : ResidueField P) ⊗ₜ[P] D R P (h j))) ∧
        Submodule.span (ResidueField P) (Set.range (Sum.elim
          (fun i ↦ (1 : ResidueField P) ⊗ₜ[P] D R P (g i))
          (fun j ↦ (1 : ResidueField P) ⊗ₜ[P] D R P (h j)))) = ⊤) ∧
        LinearIndependent (ResidueField P)
          (fun j ↦ (1 : ResidueField P) ⊗ₜ[P] D R (P ⧸ J) (Ideal.Quotient.mk J (h j))) ∧
        Submodule.span (ResidueField P) (Set.range
          fun j ↦ (1 : ResidueField P) ⊗ₜ[P] D R (P ⧸ J) (Ideal.Quotient.mk J (h j))) = ⊤,
      Ideal.span (Set.range g) = J ∧
        LinearIndependent (ResidueField P) (Sum.elim
          (fun i ↦ (1 : ResidueField P) ⊗ₜ[P] D R P (g i))
          (fun j ↦ (1 : ResidueField P) ⊗ₜ[P] D R P (h j))) ∧
        Submodule.span (ResidueField P) (Set.range (Sum.elim
          (fun i ↦ (1 : ResidueField P) ⊗ₜ[P] D R P (g i))
          (fun j ↦ (1 : ResidueField P) ⊗ₜ[P] D R P (h j)))) = ⊤,
      FormallySmooth R (P ⧸ J) ∧ IsMinimalGenerators J g ∧
        LinearIndependent (ResidueField P)
          (fun j ↦ (1 : ResidueField P) ⊗ₜ[P] D R (P ⧸ J) (Ideal.Quotient.mk J (h j))) ∧
        Submodule.span (ResidueField P) (Set.range
          fun j ↦ (1 : ResidueField P) ⊗ₜ[P] D R (P ⧸ J) (Ideal.Quotient.mk J (h j))) = ⊤] := by
  have : Module.Free P Ω[P⁄R] := free_kaehler_of_formallySmooth R P
  have hh' : (fun j ↦ (1 : ResidueField P) ⊗ₜ[P] D R (P ⧸ J) (Ideal.Quotient.mk J (h j))) =
      restrictAt R J ∘ fun j ↦ (1 : ResidueField P) ⊗ₜ[P] D R P (h j) :=
    funext fun j ↦ (restrictAt_tmul R J (h j)).symm
  have hgc (hmem : ∀ i, g i ∈ J) : (fun i ↦ (1 : ResidueField P) ⊗ₜ[P] D R P (g i)) =
      conormalMapAt R J hJ ∘ fun i ↦ (1 : ResidueField P) ⊗ₜ[P] (⟨g i, hmem i⟩ : J) :=
    funext fun i ↦ (conormalMapAt_tmul R J hJ ⟨g i, hmem i⟩).symm
  rw [hh']
  tfae_have 1 ↔ 3 := formallyEtale_and_span_iff J g h
  tfae_have 3 → 2 := by
    rintro ⟨hgJ, hli, hsp⟩
    have hker := span_tmul_eq_ker R J hJ hfg g hgJ
    refine ⟨(formallySmooth_quotient_iff_exists_linearIndependent J hJ hfg).mpr
      ⟨p, g, hgJ, hli.comp Sum.inl Sum.inl_injective⟩, fun i ↦ hgJ ▸ Ideal.subset_span ⟨i, rfl⟩,
      ⟨hli, hsp⟩, quotient_of_span_eq_ker _ (restrictAt_surjective R J) hker hli hsp⟩
  tfae_have 2 → 3 := by
    rintro ⟨hY, hmem, ⟨hli, hsp⟩, hli', -⟩
    refine ⟨?_, hli, hsp⟩
    have hker := span_eq_ker_of_quotient (restrictAt R J) (fun i ↦ by
      rw [restrictAt_tmul, Ideal.Quotient.eq_zero_iff_mem.mpr (hmem i), map_zero, tmul_zero]) hsp hli'
    rw [ker_restrictAt R J hJ, hgc hmem, Set.range_comp, ← Submodule.map_span, LinearMap.range_eq_map,
      (Submodule.map_injective_of_injective (conormalMapAt_injective R J hJ hfg hY)).eq_iff] at hker
    have h1 := (span_tmul_eq_top_iff hmem hfg Set.univ).mp (by rwa [Set.image_univ])
    rwa [Set.image_univ] at h1
  tfae_have 3 → 4 := by
    rintro ⟨hgJ, hli, hsp⟩
    have hker := span_tmul_eq_ker R J hJ hfg g hgJ
    have hmem (i : Fin p) : g i ∈ J := hgJ ▸ Ideal.subset_span ⟨i, rfl⟩
    have hli' := hli.comp Sum.inl Sum.inl_injective
    refine ⟨(formallySmooth_quotient_iff_exists_linearIndependent J hJ hfg).mpr
      ⟨p, g, hgJ, hli'⟩, (isMinimalGenerators_iff hmem hfg).mpr ⟨?_, hgJ⟩,
      quotient_of_span_eq_ker _ (restrictAt_surjective R J) hker hli hsp⟩
    rw [Sum.elim_comp_inl, hgc hmem] at hli'
    exact hli'.of_comp
  tfae_have 4 → 3 := by
    rintro ⟨hY, hmin, hli', hsp'⟩
    have hgJ := hmin.1
    have hmem (i : Fin p) : g i ∈ J := hgJ ▸ Ideal.subset_span ⟨i, rfl⟩
    have hli := ((isMinimalGenerators_iff hmem hfg).mp hmin).1.map'  (conormalMapAt R J hJ)
      (LinearMap.ker_eq_bot.mpr (conormalMapAt_injective R J hJ hfg hY))
    rw [← hgc hmem] at hli
    exact ⟨hgJ, sumElim_of_span_eq_ker _ hli (span_tmul_eq_ker R J hJ hfg g hgJ) hli' hsp'⟩
  tfae_finish

/-- **II.4.9**, the last assertion, and II.4.11, (i) ⇒ (ii): if the `gᵢ` generate `J` and the `dgᵢ(x)` are
linearly independent, then the classes of the `gᵢ` form a basis of `J/J²` over `P/J`. -/
theorem exists_basis_cotangent {p : ℕ} (J : Ideal P) (g : Fin p → P)
    (hgJ : Ideal.span (Set.range g) = J)
    (hli : LinearIndependent (ResidueField P) (fun i ↦ (1 : ResidueField P) ⊗ₜ[P] D R P (g i)))
    (hmem : ∀ i, g i ∈ J) :
    ∃ b : Module.Basis (Fin p) (P ⧸ J) J.Cotangent, ∀ i, b i = J.toCotangent ⟨g i, hmem i⟩ := by
  classical
  -- complete the `gᵢ` to étale coordinates, so that the `dgᵢ` are part of a basis of `Ω¹`
  obtain ⟨q, h, hgh⟩ := (linearIndependent_iff_exists_formallyEtale (R := R) g).mp hli
  algebraize [(MvPolynomial.aeval (R := R) (Sum.elim g h)).toRingHom]
  have : IsScalarTower R (MvPolynomial (Fin p ⊕ Fin q) R) P :=
    .of_algHom (MvPolynomial.aeval (Sum.elim g h))
  obtain ⟨hli', hsp'⟩ := (formallyEtale_mvPolynomial_iff (R := R) (B := P) (ι := Fin p ⊕ Fin q)).mp hgh
  let b := Module.Basis.mk hli' hsp'.ge
  have hb (i : Fin p) : b (Sum.inl i) = D R P (g i) := by
    simp [b, RingHom.algebraMap_toAlgebra]
  -- the coordinates of `dx` lie in `J`, for `x ∈ J²`
  have hsq (i : Fin p) (x : P) (hx : x ∈ J ^ 2) : b.coord (Sum.inl i) (D R P x) ∈ J := by
    rw [pow_two] at hx
    induction hx using Submodule.mul_induction_on' with
    | mem_mul_mem a ha c hc =>
      rw [Derivation.leibniz, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
      exact J.add_mem (J.mul_mem_right _ ha) (J.mul_mem_right _ hc)
    | add a ha c hc h1 h2 =>
      rw [map_add, map_add]
      exact J.add_mem h1 h2
  let v (i : Fin p) : J.Cotangent := J.toCotangent ⟨g i, hmem i⟩
  have hv : LinearIndependent (P ⧸ J) v := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    choose a ha using fun i ↦ Ideal.Quotient.mk_surjective (I := J) (c i)
    have h1 : J.toCotangent (∑ i, a i • (⟨g i, hmem i⟩ : J)) = 0 := by
      rw [map_sum, ← hc]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [map_smul, ← ha i]
      rfl
    rw [Ideal.toCotangent_eq_zero] at h1
    have h2 := hsq i _ h1
    have h3 : ((∑ i, a i • (⟨g i, hmem i⟩ : J) : J) : P) = ∑ i, a i * g i := by
      rw [AddSubmonoidClass.coe_finsetSum]
      rfl
    have h4 : b.coord (Sum.inl i) (D R P (∑ j, a j * g j)) =
        ∑ j, (a j * (if j = i then 1 else 0) + g j * b.coord (Sum.inl i) (D R P (a j))) := by
      rw [map_sum, map_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Derivation.leibniz, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, ← hb,
        Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply]
      simp only [Sum.inl.injEq]
    rw [h3, h4, Finset.sum_add_distrib] at h2
    have h5 : ∑ j, a j * (if j = i then 1 else 0) = a i := by simp
    rw [h5] at h2
    have h6 : a i ∈ J := (J.add_mem_iff_left (J.sum_mem fun j _ ↦ J.mul_mem_right _ (hmem j))).mp h2
    rw [← ha i]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr h6
  have hspan : ⊤ ≤ Submodule.span (P ⧸ J) (Set.range v) := by
    rintro x -
    obtain ⟨⟨y, hy⟩, rfl⟩ := J.toCotangent_surjective x
    rw [← hgJ] at hy
    obtain ⟨a, ha⟩ := (Ideal.mem_span_range_iff_exists_fun).mp hy
    have h1 : (⟨y, hgJ ▸ hy⟩ : J) = ∑ i, a i • (⟨g i, hmem i⟩ : J) := by
      refine Subtype.ext ?_
      rw [AddSubmonoidClass.coe_finsetSum]
      exact ha.symm
    rw [h1, map_sum]
    refine Submodule.sum_mem _ fun i _ ↦ ?_
    rw [map_smul]
    have h2 : v i ∈ Submodule.span (P ⧸ J) (Set.range v) := Submodule.subset_span ⟨i, rfl⟩
    exact Submodule.smul_mem _ (Ideal.Quotient.mk J (a i)) h2
  exact ⟨Module.Basis.mk hv hspan, fun i ↦ by rw [Module.Basis.mk_apply]⟩

/-- **II.4.11**, local form: let `P = 𝒪_{X,x}` and `J ⊆ 𝔪_P` be as in II.4.9, with `Y` smooth over `S` at `x`,
and let `g₁,…,gₚ` be elements of `J`. The following are equivalent:

1. the `gᵢ` generate `J`, and the `dgᵢ(x)` are linearly independent in `Ω¹_{X/S}(x)`;
2. the classes of the `gᵢ` form a basis of `J/J²`;
3. the `gᵢ` form a minimal system of generators of `J`;
4. there are `h₁,…,h_q` such that `(g, h) : X → S[t₁,…,tₙ]` is étale at `x` and `Y` is the inverse image of
   `t₁ = ⋯ = tₚ = 0` (that is, the `gᵢ` generate `J`). -/
theorem minimalGenerators_tfae {p : ℕ} (J : Ideal P) (hJ : J ≤ maximalIdeal P) (hfg : J.FG)
    (hY : FormallySmooth R (P ⧸ J)) (g : Fin p → P) (hmem : ∀ i, g i ∈ J) : List.TFAE [
      Ideal.span (Set.range g) = J ∧
        LinearIndependent (ResidueField P) (fun i ↦ (1 : ResidueField P) ⊗ₜ[P] D R P (g i)),
      ∃ b : Module.Basis (Fin p) (P ⧸ J) J.Cotangent, ∀ i, b i = J.toCotangent ⟨g i, hmem i⟩,
      IsMinimalGenerators J g,
      ∃ (q : ℕ) (h : Fin q → P), Ideal.span (Set.range g) = J ∧
        (MvPolynomial.aeval (R := R) (Sum.elim g h)).toRingHom.FormallyEtale] := by
  have hgc : (fun i ↦ (1 : ResidueField P) ⊗ₜ[P] D R P (g i)) =
      conormalMapAt R J hJ ∘ fun i ↦ (1 : ResidueField P) ⊗ₜ[P] (⟨g i, hmem i⟩ : J) :=
    funext fun i ↦ (conormalMapAt_tmul R J hJ ⟨g i, hmem i⟩).symm
  tfae_have 1 ↔ 4 := by
    rw [linearIndependent_iff_exists_formallyEtale (R := R) g]
    exact ⟨fun ⟨h1, q, h, h2⟩ ↦ ⟨q, h, h1, h2⟩, fun ⟨q, h, h1, h2⟩ ↦ ⟨h1, q, h, h2⟩⟩
  tfae_have 1 → 2 := fun ⟨h1, h2⟩ ↦ exists_basis_cotangent J g h1 h2 hmem
  tfae_have 2 → 3 := by
    rintro ⟨b, hb⟩
    have : Nontrivial (P ⧸ J) :=
      Ideal.Quotient.nontrivial_iff.mpr (ne_top_of_le_ne_top (maximalIdeal.isMaximal P).ne_top hJ)
    have hle : Ideal.span (Set.range g) ≤ J := by
      rw [Ideal.span_le]
      rintro _ ⟨i, rfl⟩
      exact hmem i
    -- `J = (g) + J²`
    have hgJ : Ideal.span (Set.range g) = J := by
      refine le_antisymm hle (Submodule.le_of_le_smul_of_le_jacobson_bot hfg (I := J) ?_ ?_)
      · rw [jacobson_eq_maximalIdeal _ bot_ne_top]
        exact hJ
      · intro x hx
        have h1 := b.sum_repr (J.toCotangent ⟨x, hx⟩)
        choose a ha using fun i ↦ Ideal.Quotient.mk_surjective (I := J)
          (b.repr (J.toCotangent ⟨x, hx⟩) i)
        have h2 : J.toCotangent (∑ i, a i • (⟨g i, hmem i⟩ : J)) = J.toCotangent ⟨x, hx⟩ := by
          rw [map_sum, ← h1]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [map_smul, ← ha i, hb]
          rfl
        rw [Ideal.toCotangent_eq] at h2
        have h3 : ((∑ i, a i • (⟨g i, hmem i⟩ : J) : J) : P) = ∑ i, a i * g i := by
          rw [AddSubmonoidClass.coe_finsetSum]
          rfl
        rw [h3, pow_two] at h2
        have h4 : x = ∑ i, a i * g i - (∑ i, a i * g i - x) := by ring
        rw [h4]
        have h5 : ∑ i, a i * g i ∈ Ideal.span (Set.range g) := Ideal.sum_mem _ fun i _ ↦
          Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_range_self i))
        exact Submodule.sub_mem _ (Submodule.mem_sup_left h5) (Submodule.mem_sup_right h2)
    refine ⟨hgJ, fun i hi ↦ ?_⟩
    -- `gᵢ` is not in the ideal of the others, because `b` is linearly independent
    refine b.linearIndependent.notMem_span_image (s := Set.univ \ {i}) (x := i) (fun h ↦ h.2 rfl) ?_
    have key : ∀ y ∈ Ideal.span (g '' (Set.univ \ {i})), ∀ hy : y ∈ J,
        J.toCotangent ⟨y, hy⟩ ∈ Submodule.span (P ⧸ J) (b '' (Set.univ \ {i})) := by
      intro y hy
      induction hy using Submodule.span_induction with
      | mem y hy =>
        obtain ⟨j, hj, rfl⟩ := hy
        intro hy
        exact Submodule.subset_span ⟨j, hj, hb j⟩
      | zero =>
        intro hy
        have : (⟨0, hy⟩ : J) = 0 := rfl
        rw [this, map_zero]
        exact Submodule.zero_mem _
      | add y z hy hz h1 h2 =>
        intro hyz
        have hle' : Ideal.span (g '' (Set.univ \ {i})) ≤ J := hi.le
        have : (⟨y + z, hyz⟩ : J) = ⟨y, hle' hy⟩ + ⟨z, hle' hz⟩ := rfl
        rw [this, map_add]
        exact Submodule.add_mem _ (h1 _) (h2 _)
      | smul r y hy h1 =>
        intro hry
        have hle' : Ideal.span (g '' (Set.univ \ {i})) ≤ J := hi.le
        have : (⟨r • y, hry⟩ : J) = r • ⟨y, hle' hy⟩ := rfl
        rw [this, map_smul]
        exact Submodule.smul_mem _ (Ideal.Quotient.mk J r) (h1 _)
    rw [hb]
    exact key (g i) (hi ▸ hmem i) (hmem i)
  tfae_have 3 → 1 := by
    intro hmin
    refine ⟨hmin.1, ?_⟩
    rw [hgc]
    exact ((isMinimalGenerators_iff hmem hfg).mp hmin).1.map' _
      (LinearMap.ker_eq_bot.mpr (conormalMapAt_injective R J hJ hfg hY))
  tfae_finish

end Main

end SGA.SGA1.ExposeII
