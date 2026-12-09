/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeIV.LocalCriterion
import Mathlib.RingTheory.Regular.RegularSequence
import Mathlib.LinearAlgebra.TensorProduct.Quotient
import StacksFrontier.RingTheory.CohenMacaulay.MaximalRegularSequence
import Mathlib.RingTheory.HopkinsLevitzki
import Mathlib.RingTheory.KrullDimension.Regular
import StacksFrontier.RingTheory.Ideal.RadicalMaximalQuotient


/-!
# SGA 3, Exposé VI_A, 1.1.1: parameters over an artinian base

VI_A 1.1.1 says that at a point `x` of a group `G` locally of finite type and flat over an
artinian local ring `A`, the local ring `B = 𝒪_{G,x}` has a system of parameters `a₁, …, a_n` with
`B / (a₁, …, a_n)` finite and flat over `A`. That the closed fibre `B / 𝔪_A B` is Cohen–Macaulay is
`CohenMacaulay` (the group is Cohen–Macaulay over its base). Here, in terms of the local ring:

* `isWeaklyRegular_and_flat_of_fibre`: **EGA 0_IV 15.1.16**, for a local homomorphism `A → B` of
  noetherian local rings and a finite `B`-module `M` flat over `A`: a sequence that is regular on
  the closed fibre `M / 𝔪_A M` is regular on `M`, and the quotient is flat over `A`. One element at
  a time this is SGA 1 IV.5.7 (`injective_and_flat_coker_iff`), with `M ⊗_A k = M / 𝔪_A M`
  (`tensorResidueEquiv`, `injective_rTensor_lsmul_iff`) and the two quotients commuting
  (`quotSMulTopFibreEquiv`).
* `exists_isRegular_flat_quotient`: **1.1.1** over an artinian `A`, if the closed fibre is
  Cohen–Macaulay of dimension `d`: `dim B = d`, and a regular sequence `a₁, …, a_d` in `𝔪_B`,
  generating an ideal of radical `𝔪_B` (a system of parameters), with `B / (a)` artinian and flat
  over `A`. The sequence lifts one of the fibre (Stacks 06LC,
  `exists_forall_mem_maximalIdeal_isRegular_map_ringKrullDim_quotient_eq_zero`); the radical is
  `𝔪_B` because `𝔪_A B` is nilpotent (`radical_eq_maximalIdeal_of_isNilpotent`).

* `exists_isRegular_finite_free_quotient`: if moreover the residue field of `B` is finite over `A`
  (a closed point of a group locally of finite type), `B / (a)` is finite and free over `A`
  (`IsSemiprimaryRing.finite_of_isArtinian`).

Not done here: the passage from the group scheme to its local ring.
-/

open IsLocalRing RingTheory.Sequence TensorProduct
open scoped Pointwise

namespace SGA.SGA3.ExposeVIA

variable {A B : Type*} [CommRing A] [CommRing B] [Algebra A B]

section Fibre

variable [IsLocalRing A]

omit [IsLocalRing A] [Algebra A B] in
lemma range_lsmul_eq (M : Type*) [AddCommGroup M] [Module B M] (r : B) :
    LinearMap.range (LinearMap.lsmul B M r) = r • (⊤ : Submodule B M) := by
  ext x
  rw [LinearMap.mem_range, Submodule.mem_smul_pointwise_iff_exists]
  simp

variable (A B) in
/-- The closed fibre `M / 𝔪_A M` of a `B`-module, as a `B`-module. -/
abbrev fibreModule (M : Type*) [AddCommGroup M] [Module B M] :=
  M ⧸ ((maximalIdeal A).map (algebraMap A B) • ⊤ : Submodule B M)

variable (A B) in
/-- `M ⊗_A k ≅ M / 𝔪_A M`, as `A`-modules. -/
noncomputable def tensorResidueEquiv (M : Type*) [AddCommGroup M] [Module A M] [Module B M]
    [IsScalarTower A B M] :
    M ⊗[A] (A ⧸ maximalIdeal A) ≃ₗ[A] fibreModule A B M :=
  TensorProduct.tensorQuotEquivQuotSMul M (maximalIdeal A) ≪≫ₗ
    Submodule.quotEquivOfEq ((maximalIdeal A) • ⊤ : Submodule A M)
      (((maximalIdeal A).map (algebraMap A B) • ⊤ : Submodule B M).restrictScalars A)
      (by rw [Ideal.smul_restrictScalars, Submodule.restrictScalars_top]) ≪≫ₗ
    (Submodule.Quotient.restrictScalarsEquiv A _)

lemma tensorResidueEquiv_tmul (M : Type*) [AddCommGroup M] [Module A M] [Module B M]
    [IsScalarTower A B M] (m : M) (a : A) :
    tensorResidueEquiv A B M (m ⊗ₜ Ideal.Quotient.mk _ a) = Submodule.Quotient.mk (a • m) := by
  simp [tensorResidueEquiv, TensorProduct.tensorQuotEquivQuotSMul]

/-- Under `M ⊗_A k ≅ M / 𝔪_A M`, multiplication by `r ∈ B` on `M` becomes multiplication by `r`. -/
lemma injective_rTensor_lsmul_iff (M : Type*) [AddCommGroup M] [Module A M] [Module B M]
    [IsScalarTower A B M] (r : B) :
    Function.Injective (((LinearMap.lsmul B M r).restrictScalars A).rTensor
      (A ⧸ maximalIdeal A)) ↔ IsSMulRegular (fibreModule A B M) r := by
  have key : ∀ x, tensorResidueEquiv A B M
      (((LinearMap.lsmul B M r).restrictScalars A).rTensor (A ⧸ maximalIdeal A) x) =
        r • tensorResidueEquiv A B M x := by
    intro x
    induction x with
    | zero => simp
    | tmul m c =>
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective c
      rw [LinearMap.rTensor_tmul, LinearMap.restrictScalars_apply, LinearMap.lsmul_apply,
        tensorResidueEquiv_tmul, tensorResidueEquiv_tmul, ← Submodule.Quotient.mk_smul,
        smul_comm]
    | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, smul_add]
  constructor
  · intro h x y hxy
    apply (tensorResidueEquiv A B M).symm.injective
    apply h
    apply (tensorResidueEquiv A B M).injective
    rw [key, key, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
    exact hxy
  · intro h x y hxy
    apply (tensorResidueEquiv A B M).injective
    apply h
    change r • _ = r • _
    rw [← key, ← key, hxy]

/-- Quotients by `r` and by `𝔪_A` commute. -/
noncomputable def quotSMulTopFibreEquiv (M : Type*) [AddCommGroup M] [Module B M] (r : B) :
    QuotSMulTop r (fibreModule A B M) ≃ₗ[B] fibreModule A B (QuotSMulTop r M) :=
  let I := ((maximalIdeal A).map (algebraMap A B) • ⊤ : Submodule B M)
  let T := (r • ⊤ : Submodule B M)
  Submodule.quotEquivOfEq _ (T.map I.mkQ)
      (by rw [Submodule.map_pointwise_smul, Submodule.map_top, Submodule.range_mkQ]) ≪≫ₗ
    Submodule.quotientQuotientEquivQuotientSup I T ≪≫ₗ
    Submodule.quotEquivOfEq _ _ (sup_comm _ _) ≪≫ₗ
    (Submodule.quotientQuotientEquivQuotientSup T I).symm ≪≫ₗ
    Submodule.quotEquivOfEq _ _
      (by rw [Submodule.map_smul'', Submodule.map_top, Submodule.range_mkQ])

end Fibre

section Local

variable [IsLocalRing A] [IsLocalRing B] [IsNoetherianRing A] [IsNoetherianRing B]
  [IsLocalHom (algebraMap A B)]

/-- **EGA 0_IV 15.1.16**, used in SGA 3 VI_A 1.1.1: let `A → B` be a local homomorphism of
noetherian local rings and `M` a finite `B`-module, flat over `A`. If a sequence of elements of `B`
is regular on the closed fibre `M / 𝔪_A M`, then it is regular on `M`, and the quotient of `M` by
it is flat over `A`. (By SGA 1 IV.5.7, one element at a time.) -/
theorem isWeaklyRegular_and_flat_of_fibre (rs : List B) :
    ∀ (M : Type*) [AddCommGroup M] [Module A M] [Module B M] [IsScalarTower A B M]
      [Module.Finite B M] [Module.Flat A M], IsWeaklyRegular (fibreModule A B M) rs →
      IsWeaklyRegular M rs ∧ Module.Flat A (M ⧸ (Ideal.ofList rs • ⊤ : Submodule B M)) := by
  induction rs with
  | nil =>
    intro M _ _ _ _ _ _ _
    refine ⟨IsWeaklyRegular.nil B M, ?_⟩
    have h0 : (Ideal.ofList ([] : List B) • ⊤ : Submodule B M) = ⊥ := by
      rw [Ideal.ofList_nil, Submodule.bot_smul]
    exact Module.Flat.of_linearEquiv ((Submodule.quotEquivOfEqBot _ h0).restrictScalars A)
  | cons r rs ih =>
    intro M _ _ _ _ _ _ hreg
    obtain ⟨h1, h2⟩ :=
      (RingTheory.Sequence.isWeaklyRegular_cons_iff (fibreModule A B M) r rs).1 hreg
    obtain ⟨hu, hflat⟩ := (SGA.SGA1.ExposeIV.injective_and_flat_coker_iff
      (LinearMap.lsmul B M r)).2 ((injective_rTensor_lsmul_iff (A := A) M r).2 h1)
    have : Module.Flat A (QuotSMulTop r M) := Module.Flat.of_linearEquiv
      ((Submodule.quotEquivOfEq _ _ (range_lsmul_eq M r)).restrictScalars A).symm
    obtain ⟨ih1, ih2⟩ := ih (QuotSMulTop r M)
      (((quotSMulTopFibreEquiv M r).isWeaklyRegular_congr rs).1 h2)
    refine ⟨(RingTheory.Sequence.isWeaklyRegular_cons_iff M r rs).2 ⟨hu, ih1⟩, ?_⟩
    exact Module.Flat.of_linearEquiv
      ((Submodule.quotOfListConsSMulTopEquivQuotSMulTopInner M r rs).restrictScalars A)

omit [IsLocalRing A] [IsNoetherianRing A] [IsNoetherianRing B] [Algebra A B]
  [IsLocalHom (algebraMap A B)] in
/-- If `I` is a nilpotent ideal of a local ring `B`, `J ⊆ 𝔪_B`, and `(B/I)/J` has dimension `0`,
then `J` has radical `𝔪_B`. -/
lemma radical_eq_maximalIdeal_of_isNilpotent {I J : Ideal B} (hI : IsNilpotent I)
    (hJ : J ≤ maximalIdeal B)
    (hdim : Ring.KrullDimLE 0 ((B ⧸ I) ⧸ J.map (Ideal.Quotient.mk I))) :
    J.radical = maximalIdeal B := by
  refine le_antisymm ((Ideal.radical_mono hJ).trans (maximalIdeal.isMaximal B).isPrime.radical.le)
    ?_
  rw [Ideal.radical_eq_sInf]
  refine le_sInf fun p ⟨hJp, hp⟩ ↦ ?_
  have hIp : I ≤ p := by
    obtain ⟨n, hn⟩ := hI
    exact hp.le_of_pow_le (by rw [hn]; exact bot_le)
  let f := Ideal.Quotient.mk I
  let g := Ideal.Quotient.mk (J.map f)
  have hf : Function.Surjective f := Ideal.Quotient.mk_surjective
  have hg : Function.Surjective g := Ideal.Quotient.mk_surjective
  have h1 : (p.map f).IsPrime :=
    Ideal.map_isPrime_of_surjective hf (by rw [Ideal.mk_ker]; exact hIp)
  have h2 : ((p.map f).map g).IsPrime :=
    Ideal.map_isPrime_of_surjective hg (by rw [Ideal.mk_ker]; exact Ideal.map_mono hJp)
  have h3 : ((p.map f).map g).IsMaximal := h2.isMaximal'
  have hp' : p = ((((p.map f).map g).comap g).comap f) := by
    rw [Ideal.comap_map_of_surjective' g hg, Ideal.mk_ker,
      sup_eq_left.2 (Ideal.map_mono hJp), Ideal.comap_map_of_surjective' f hf, Ideal.mk_ker,
      sup_eq_left.2 hIp]
  have hmax : p.IsMaximal := by
    rw [hp']
    have h4 : (((p.map f).map g).comap g).IsMaximal := Ideal.comap_isMaximal_of_surjective g hg
    exact Ideal.comap_isMaximal_of_surjective f hf
  exact (IsLocalRing.eq_maximalIdeal hmax).ge

omit [IsNoetherianRing A] [IsNoetherianRing B] in
/-- The closed fibre `B / 𝔪_A B` of a local homomorphism is a local ring. -/
instance isLocalRing_quotient_map_maximalIdeal :
    IsLocalRing (B ⧸ (maximalIdeal A).map (algebraMap A B)) :=
  have : Nontrivial (B ⧸ (maximalIdeal A).map (algebraMap A B)) :=
    Ideal.Quotient.nontrivial_iff.2
      (ne_top_of_le_ne_top (maximalIdeal.isMaximal B).ne_top (IsLocalRing.map_maximalIdeal_le _))
  .of_surjective' (Ideal.Quotient.mk _) Ideal.Quotient.mk_surjective

/-- VI_A 1.1.1, first form (the full statement is `exists_isRegular_flat_quotient`): if `B` is
flat over an artinian `A`, with Cohen–Macaulay closed fibre `B / 𝔪_A B` of dimension `d`, there
are `a₁, …, a_d ∈ 𝔪_B`, a weakly regular sequence of `B`, with `√(a) = 𝔪_B` and `B / (a)` flat
over `A`. -/
theorem exists_isWeaklyRegular_flat_quotient [IsArtinianRing A] [Module.Flat A B]
    (hCM : IsCohenMacaulayLocalRing (B ⧸ (maximalIdeal A).map (algebraMap A B))) (d : ℕ)
    (hd : ringKrullDim (B ⧸ (maximalIdeal A).map (algebraMap A B)) = d) :
    ∃ a : Fin d → B, (∀ i, a i ∈ maximalIdeal B) ∧ IsWeaklyRegular B (List.ofFn a) ∧
      Module.Flat A (B ⧸ (Ideal.ofList (List.ofFn a) • ⊤ : Submodule B B)) ∧
      (Ideal.ofList (List.ofFn a)).radical = maximalIdeal B := by
  set I := (maximalIdeal A).map (algebraMap A B) with hIdef
  have hI : I ≤ maximalIdeal B := IsLocalRing.map_maximalIdeal_le _
  have hmax : maximalIdeal (B ⧸ I) = ((maximalIdeal B).map (Ideal.Quotient.mk I)).radical := by
    have h : ((maximalIdeal B).map (Ideal.Quotient.mk I)).IsMaximal := by
      refine (Ideal.map_eq_top_or_isMaximal_of_surjective _ Ideal.Quotient.mk_surjective
        (maximalIdeal.isMaximal B)).resolve_left fun htop ↦ (maximalIdeal.isMaximal B).ne_top ?_
      have := congrArg (Ideal.comap (Ideal.Quotient.mk I)) htop
      rwa [Ideal.comap_map_of_surjective' _ Ideal.Quotient.mk_surjective, Ideal.mk_ker,
        sup_eq_left.2 hI, Ideal.comap_top] at this
    rw [h.isPrime.radical, IsLocalRing.eq_maximalIdeal h]
  obtain ⟨f, hfm, hreg, hdim0⟩ :=
    exists_forall_mem_maximalIdeal_isRegular_map_ringKrullDim_quotient_eq_zero hCM
      (Ideal.Quotient.mk I) hmax d hd
  have hfib : IsWeaklyRegular (fibreModule A B B) (List.ofFn f) := by
    have h1 : IsWeaklyRegular (B ⧸ I) ((List.ofFn f).map (algebraMap B (B ⧸ I))) := by
      rw [List.map_ofFn]
      exact hreg.toIsWeaklyRegular
    rw [isWeaklyRegular_map_algebraMap_iff] at h1
    refine ((Submodule.quotEquivOfEq (I : Submodule B B) (I • ⊤ : Submodule B B)
      ?_).isWeaklyRegular_congr _).1 h1
    rw [smul_eq_mul, Ideal.mul_top]
  obtain ⟨hreg', hflat⟩ := isWeaklyRegular_and_flat_of_fibre (List.ofFn f) B hfib
  refine ⟨f, hfm, hreg', hflat, radical_eq_maximalIdeal_of_isNilpotent (I := I) ?_ ?_ ?_⟩
  · obtain ⟨n, hn⟩ := (isArtinianRing_iff_isNilpotent_maximalIdeal A).1 inferInstance
    exact ⟨n, by rw [hIdef, ← Ideal.map_pow, hn, Ideal.zero_eq_bot, Ideal.map_bot]; rfl⟩
  · rw [Ideal.ofList, Ideal.span_le]
    rintro _ hx
    obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hx
    exact hfm i
  · rw [Ring.krullDimLE_iff, Ideal.map_ofList, List.map_ofFn]
    exact hdim0.le

/-- **VI_A 1.1.1**, the parameters, over an artinian local base, in terms of the local ring
`B = 𝒪_{G,x}` over `A`: let `B` be flat over `A` with Cohen–Macaulay closed fibre `B / 𝔪_A B` of
dimension `d`. Then `dim B = d`, and there is a system of parameters `a₁, …, a_d ∈ 𝔪_B` of `B`
(`√(a) = 𝔪_B`), which is a regular sequence, such that `B / (a)` is artinian and flat over `A`.
(It is finite over `A` when the residue field of `B` is finite over that of `A`, as for a closed
point of a group of finite type; this is not proved here.) -/
theorem exists_isRegular_flat_quotient [IsArtinianRing A] [Module.Flat A B]
    (hCM : IsCohenMacaulayLocalRing (B ⧸ (maximalIdeal A).map (algebraMap A B))) (d : ℕ)
    (hd : ringKrullDim (B ⧸ (maximalIdeal A).map (algebraMap A B)) = d) :
    ringKrullDim B = d ∧ ∃ a : Fin d → B, (∀ i, a i ∈ maximalIdeal B) ∧
      IsRegular B (List.ofFn a) ∧
      Module.Flat A (B ⧸ (Ideal.ofList (List.ofFn a) • ⊤ : Submodule B B)) ∧
      (Ideal.ofList (List.ofFn a)).radical = maximalIdeal B ∧
      IsArtinianRing (B ⧸ Ideal.ofList (List.ofFn a)) := by
  obtain ⟨a, ha, hwreg, hflat, hrad⟩ := exists_isWeaklyRegular_flat_quotient hCM d hd
  have hmem : ∀ r ∈ List.ofFn a, r ∈ maximalIdeal B := fun r hr ↦ by
    obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hr
    exact ha i
  have hreg : IsRegular B (List.ofFn a) :=
    (IsLocalRing.isRegular_iff_isWeaklyRegular_of_subset_maximalIdeal hmem).2 hwreg
  have hart : IsArtinianRing (B ⧸ Ideal.ofList (List.ofFn a)) :=
    isArtinianRing_quotient_of_radical_isMaximal _ (hrad ▸ maximalIdeal.isMaximal B)
  have hne : Ideal.ofList (List.ofFn a) ≠ ⊤ := fun h ↦ (maximalIdeal.isMaximal B).ne_top
    (by rw [← hrad, h, Ideal.radical_top])
  have : Nontrivial (B ⧸ Ideal.ofList (List.ofFn a)) := Ideal.Quotient.nontrivial_iff.2 hne
  have h0 : ringKrullDim (B ⧸ Ideal.ofList (List.ofFn a)) = 0 := by
    refine le_antisymm (Ring.krullDimLE_iff.1 inferInstance) ringKrullDim_nonneg_of_nontrivial
  have hdim := ringKrullDim_add_length_eq_ringKrullDim_of_isRegular (List.ofFn a) hreg
  rw [h0, zero_add, List.length_ofFn] at hdim
  exact ⟨hdim.symm, a, ha, hreg, hflat, hrad, hart⟩

/-- **VI_A 1.1.1** with the finiteness: if moreover the residue field of `B` is finite over `A` (as
at a closed point of a group locally of finite type), then `B / (a)` is finite and free over `A`. -/
theorem exists_isRegular_finite_free_quotient [IsArtinianRing A] [Module.Flat A B]
    [Module.Finite A (ResidueField B)]
    (hCM : IsCohenMacaulayLocalRing (B ⧸ (maximalIdeal A).map (algebraMap A B))) (d : ℕ)
    (hd : ringKrullDim (B ⧸ (maximalIdeal A).map (algebraMap A B)) = d) :
    ringKrullDim B = d ∧ ∃ a : Fin d → B, (∀ i, a i ∈ maximalIdeal B) ∧
      IsRegular B (List.ofFn a) ∧ (Ideal.ofList (List.ofFn a)).radical = maximalIdeal B ∧
      Module.Finite A (B ⧸ Ideal.ofList (List.ofFn a)) ∧
      Module.Free A (B ⧸ Ideal.ofList (List.ofFn a)) := by
  obtain ⟨hdim, a, ha, hreg, hflat, hrad, hart⟩ := exists_isRegular_flat_quotient hCM d hd
  set J := Ideal.ofList (List.ofFn a)
  have hJ : J ≤ maximalIdeal B := hrad ▸ Ideal.le_radical
  have hne : J ≠ ⊤ := ne_top_of_le_ne_top (maximalIdeal.isMaximal B).ne_top hJ
  have : Nontrivial (B ⧸ J) := Ideal.Quotient.nontrivial_iff.2 hne
  have : IsLocalRing (B ⧸ J) := .of_surjective' (Ideal.Quotient.mk J) Ideal.Quotient.mk_surjective
  -- the residue field of `B / J` is that of `B`
  have hmax : maximalIdeal (B ⧸ J) = (maximalIdeal B).map (Ideal.Quotient.mk J) := by
    have h : ((maximalIdeal B).map (Ideal.Quotient.mk J)).IsMaximal := by
      refine (Ideal.map_eq_top_or_isMaximal_of_surjective _ Ideal.Quotient.mk_surjective
        (maximalIdeal.isMaximal B)).resolve_left fun htop ↦ (maximalIdeal.isMaximal B).ne_top ?_
      have := congrArg (Ideal.comap (Ideal.Quotient.mk J)) htop
      rwa [Ideal.comap_map_of_surjective' _ Ideal.Quotient.mk_surjective, Ideal.mk_ker,
        sup_eq_left.2 hJ, Ideal.comap_top] at this
    exact (IsLocalRing.eq_maximalIdeal h).symm
  have : Module.Finite A ((B ⧸ J) ⧸ Ring.jacobson (B ⧸ J)) := by
    rw [← Ideal.jacobson_bot, IsLocalRing.jacobson_eq_maximalIdeal ⊥ bot_ne_top, hmax]
    have : Module.Finite A (B ⧸ maximalIdeal B) :=
      inferInstanceAs (Module.Finite A (ResidueField B))
    exact Module.Finite.equiv ((DoubleQuot.quotQuotEquivQuotOfLEₐ A hJ).symm.toLinearEquiv)
  have hfin : Module.Finite A (B ⧸ J) := IsSemiprimaryRing.finite_of_isArtinian A (B ⧸ J) (B ⧸ J)
  have hJ' : (J • ⊤ : Submodule B B) = J := by rw [smul_eq_mul, Ideal.mul_top]
  have : Module.Flat A (B ⧸ J) := Module.Flat.of_linearEquiv
    ((Submodule.quotEquivOfEq _ _ hJ').restrictScalars A).symm
  exact ⟨hdim, a, ha, hreg, hrad, hfin, Module.free_of_flat_of_isLocalRing⟩

end Local

end SGA.SGA3.ExposeVIA
