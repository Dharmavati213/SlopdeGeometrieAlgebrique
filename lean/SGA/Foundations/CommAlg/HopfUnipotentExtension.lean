/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import Mathlib.RingTheory.Bialgebra.TensorProduct
import SGA.Foundations.CommAlg.HopfUnipotent

/-!
# Unipotent groups: extensions, and extensions of the base field

`IsCounipotent k C` (from `HopfUnipotent`) says that every nonzero subspace of `C` which is stable under translations contains `1`.

* `HopfUnipotent.exists_invariant_mem`: a nonzero stable subspace contains a nonzero function which is invariant under a unipotent subgroup.
* `HopfUnipotent.isCounipotent_of_extension`: an extension of a unipotent group by a unipotent group is unipotent.
* `HopfUnipotent.isCounipotent_of_baseChange`: a group is unipotent if it is unipotent over an extension of the base field.
-/

open TensorProduct Coalgebra

namespace HopfUnipotent

section Extension

variable {k : Type*} [Field k] {B C D : Type*} [CommRing B] [Bialgebra k B] [CommRing C] [Bialgebra k C] [CommRing D] [Bialgebra k D]

/-- Let `π : C → D` be a homomorphism of bialgebras, where `D` is counipotent (a unipotent subgroup). A nonzero subspace of `C` which is stable under translations
contains a nonzero function which is invariant under the subgroup. -/
theorem exists_invariant_mem (π : C →ₐc[k] D) (hD : IsCounipotent k D) (W : Submodule k C) (hW0 : W ≠ ⊥) (hW : ∀ w ∈ W, comul (R := k) w ∈ tensorSub W C) :
    ∃ w ∈ W, w ≠ 0 ∧ (π : C →ₐ[k] D).toLinearMap.lTensor C (comul (R := k) w) = w ⊗ₜ[k] 1 := by
  obtain ⟨V, hVW, hV0, hVfin, hV⟩ := exists_finite_sub W hW0 hW
  have hVnt : Nontrivial V := Submodule.nontrivial_iff_ne_bot.mpr hV0
  have hex (v : V) : ∃ y : V ⊗[k] C, V.subtype.rTensor C y = comul (R := k) (v : C) := hV v v.2
  have hinj : Function.Injective (V.subtype.rTensor C) := Module.Flat.rTensor_preserves_injective_linearMap _ V.injective_subtype
  have hinj' : Function.Injective (V.subtype.rTensor (D ⊗[k] D)) := Module.Flat.rTensor_preserves_injective_linearMap _ V.injective_subtype
  let ρC : V →ₗ[k] V ⊗[k] C :=
    { toFun := fun v ↦ (hex v).choose
      map_add' := fun v w ↦ hinj (by rw [(hex (v + w)).choose_spec, map_add, (hex v).choose_spec, (hex w).choose_spec, Submodule.coe_add, map_add])
      map_smul' := fun c v ↦ hinj (by rw [(hex (c • v)).choose_spec, map_smul, (hex v).choose_spec, Submodule.coe_smul, map_smul, RingHom.id_apply]) }
  have hρC (v : V) : V.subtype.rTensor C (ρC v) = comul (R := k) (v : C) := (hex v).choose_spec
  let p : C →ₗ[k] D := (π : C →ₐ[k] D).toLinearMap
  let ρ : V →ₗ[k] V ⊗[k] D := p.lTensor V ∘ₗ ρC
  have hρ (v : V) : V.subtype.rTensor D (ρ v) = p.lTensor C (comul (R := k) (v : C)) := by
    rw [← hρC]
    have h1 : V.subtype.rTensor D ∘ₗ p.lTensor V = p.lTensor C ∘ₗ V.subtype.rTensor C := by
      rw [LinearMap.rTensor_comp_lTensor, LinearMap.lTensor_comp_rTensor]
    exact LinearMap.congr_fun h1 (ρC v)
  have hcoassoc (v : V) : TensorProduct.assoc k V D D (ρ.rTensor D (ρ v)) = (comul (R := k) (A := D)).lTensor V (ρ v) := by
    refine hinj' ?_
    have h1 : V.subtype.rTensor (D ⊗[k] D) (TensorProduct.assoc k V D D (ρ.rTensor D (ρ v))) =
        TensorProduct.assoc k C D D ((V.subtype.rTensor D ∘ₗ ρ).rTensor D (ρ v)) := by
      generalize ρ v = x
      induction x using TensorProduct.induction_on with
      | zero => simp only [map_zero]
      | add x y hx hy => simp only [map_add, hx, hy]
      | tmul w d =>
        rw [LinearMap.rTensor_tmul, LinearMap.rTensor_tmul, show (V.subtype.rTensor D ∘ₗ ρ) w = V.subtype.rTensor D (ρ w) from rfl]
        generalize ρ w = x
        induction x using TensorProduct.induction_on with
        | zero => simp only [map_zero, TensorProduct.zero_tmul]
        | add x y hx hy => simp only [map_add, TensorProduct.add_tmul, hx, hy]
        | tmul u d' => rw [TensorProduct.assoc_tmul, LinearMap.rTensor_tmul, LinearMap.rTensor_tmul, TensorProduct.assoc_tmul]
    have h2 : V.subtype.rTensor D ∘ₗ ρ = p.lTensor C ∘ₗ (comul (R := k) (A := C)) ∘ₗ V.subtype := LinearMap.ext hρ
    have h3 : (p.lTensor C ∘ₗ (comul (R := k) (A := C)) ∘ₗ V.subtype).rTensor D (ρ v) =
        (p.lTensor C ∘ₗ (comul (R := k) (A := C))).rTensor D (p.lTensor C (comul (R := k) (v : C))) := by
      rw [← hρ, ← LinearMap.comp_assoc, LinearMap.rTensor_comp, LinearMap.comp_apply]
    have h4 : V.subtype.rTensor (D ⊗[k] D) ((comul (R := k) (A := D)).lTensor V (ρ v)) =
        (comul (R := k) (A := D)).lTensor C (p.lTensor C (comul (R := k) (v : C))) := by
      rw [← hρ]
      have h5 : V.subtype.rTensor (D ⊗[k] D) ∘ₗ (comul (R := k) (A := D)).lTensor V = (comul (R := k) (A := D)).lTensor C ∘ₗ V.subtype.rTensor D := by
        rw [LinearMap.rTensor_comp_lTensor, LinearMap.lTensor_comp_rTensor]
      exact LinearMap.congr_fun h5 (ρ v)
    rw [h1, h2, h3, h4]
    have h5 (x : C ⊗[k] C) : TensorProduct.assoc k C D D ((p.lTensor C ∘ₗ (comul (R := k) (A := C))).rTensor D (p.lTensor C x)) =
        (TensorProduct.map p p).lTensor C (TensorProduct.assoc k C C C ((comul (R := k) (A := C)).rTensor C x)) := by
      induction x using TensorProduct.induction_on with
      | zero => simp only [map_zero]
      | add x y hx hy => simp only [map_add, hx, hy]
      | tmul c c' =>
        rw [LinearMap.lTensor_tmul, LinearMap.rTensor_tmul, LinearMap.rTensor_tmul, LinearMap.comp_apply]
        generalize comul (R := k) c = y
        induction y using TensorProduct.induction_on with
        | zero => simp only [map_zero, TensorProduct.zero_tmul]
        | add x y hx hy => simp only [map_add, TensorProduct.add_tmul, hx, hy]
        | tmul d d' => rw [LinearMap.lTensor_tmul, TensorProduct.assoc_tmul, TensorProduct.assoc_tmul, LinearMap.lTensor_tmul, TensorProduct.map_tmul]
    have h6 : (comul (R := k) (A := D)) ∘ₗ p = TensorProduct.map p p ∘ₗ (comul (R := k) (A := C)) := (CoalgHomClass.map_comp_comul π).symm
    have h7 : (comul (R := k) (A := D)).lTensor C ∘ₗ p.lTensor C = (TensorProduct.map p p).lTensor C ∘ₗ (comul (R := k) (A := C)).lTensor C := by
      rw [← LinearMap.lTensor_comp, ← LinearMap.lTensor_comp, h6]
    rw [h5, Coalgebra.coassoc_apply]
    exact (LinearMap.congr_fun h7 _).symm
  have hcounit (v : V) : TensorProduct.rid k V ((counit (R := k) (A := D)).lTensor V (ρ v)) = v := by
    refine Subtype.ext ?_
    have h1 : ((TensorProduct.rid k V ((counit (R := k) (A := D)).lTensor V (ρ v)) : V) : C) =
        TensorProduct.rid k C ((counit (R := k) (A := D)).lTensor C (V.subtype.rTensor D (ρ v))) := by
      generalize ρ v = x
      induction x using TensorProduct.induction_on with
      | zero => simp only [map_zero, ZeroMemClass.coe_zero]
      | add x y hx hy => simp only [map_add, Submodule.coe_add, hx, hy]
      | tmul w d => rw [LinearMap.lTensor_tmul, TensorProduct.rid_tmul, LinearMap.rTensor_tmul, LinearMap.lTensor_tmul, TensorProduct.rid_tmul]; rfl
    have h2 : (counit (R := k) (A := D)) ∘ₗ p = counit (R := k) (A := C) := CoalgHomClass.counit_comp π
    rw [h1, hρ, ← LinearMap.comp_apply, ← LinearMap.lTensor_comp, h2, Coalgebra.lTensor_counit_comul, TensorProduct.rid_tmul, one_smul]
  obtain ⟨v, hv0, hv⟩ := exists_invariant hD ρ hcoassoc hcounit
  refine ⟨v, hVW v.2, fun h ↦ hv0 (Subtype.ext h), ?_⟩
  have h1 := congrArg (V.subtype.rTensor D) hv
  rw [hρ, LinearMap.rTensor_tmul] at h1
  exact h1

/-- XVII 2.2 (iv): an extension of a unipotent group by a unipotent group is unipotent. Here `f : B → C` are the functions on the quotient, and `π : C → D` those on the
subgroup; every function which is invariant under the subgroup comes from the quotient. -/
theorem isCounipotent_of_extension (f : B →ₐc[k] C) (hf : Function.Injective f) (π : C →ₐc[k] D) (hB : IsCounipotent k B) (hD : IsCounipotent k D)
    (hinv : ∀ c : C, (π : C →ₐ[k] D).toLinearMap.lTensor C (comul (R := k) c) = c ⊗ₜ[k] 1 → c ∈ Set.range f) : IsCounipotent k C := by
  intro W hW0 hW
  obtain ⟨w, hw, hw0, hwinv⟩ := exists_invariant_mem π hD W hW0 hW
  obtain ⟨b, rfl⟩ := hinv w hwinv
  let φ : B →ₗ[k] C := (f : B →ₐ[k] C).toLinearMap
  have hφ : Function.Injective φ := hf
  have h1 : (1 : B) ∈ W.comap φ := by
    refine hB _ (fun h ↦ hw0 ?_) fun x hx ↦ ?_
    · have hb : b ∈ W.comap φ := hw
      rw [h, Submodule.mem_bot] at hb
      rw [hb, map_zero]
    · -- in `C ⊗ C`, the element `Δ(x)` is in `W ⊗ C` and in `f(B) ⊗ f(B)`
      let q : C →ₗ[k] C ⧸ W := W.mkQ
      have hx' : (q ∘ₗ φ).rTensor B (comul (R := k) x) = 0 := by
        have hinj : Function.Injective (φ.lTensor (C ⧸ W)) := Module.Flat.lTensor_preserves_injective_linearMap _ hφ
        refine hinj ?_
        rw [map_zero]
        have h2 : φ.lTensor (C ⧸ W) ∘ₗ (q ∘ₗ φ).rTensor B = q.rTensor C ∘ₗ TensorProduct.map φ φ := TensorProduct.ext' fun _ _ ↦ rfl
        have h3 : comul (R := k) (φ x) = TensorProduct.map φ φ (comul (R := k) x) := (CoalgHomClass.map_comp_comul_apply f x).symm
        have h4 : q.rTensor C (comul (R := k) (φ x)) = 0 := by
          obtain ⟨y, hy⟩ := hW (φ x) hx
          rw [← hy, ← LinearMap.comp_apply, ← LinearMap.rTensor_comp]
          have h5 : q ∘ₗ W.subtype = 0 := LinearMap.ext fun w ↦ (Submodule.Quotient.mk_eq_zero W).mpr w.2
          rw [h5, LinearMap.rTensor_zero, LinearMap.zero_apply]
        rw [← LinearMap.comp_apply, h2, LinearMap.comp_apply, ← h3, h4]
      have h6 := mem_tensorSub_ker hx'
      have h7 : LinearMap.ker (q ∘ₗ φ) = W.comap φ := by
        rw [LinearMap.ker_comp, Submodule.ker_mkQ]
      rwa [h7] at h6
  have h2 : φ 1 ∈ W := h1
  rwa [show φ 1 = 1 from map_one f] at h2

end Extension

section BaseChange

variable {k K : Type*} [Field k] [Field K] [Algebra k K] {C : Type*} [CommRing C] [Bialgebra k C]

/-- XVII 1.2, 2.2 (i): a group over a field is unipotent if it is unipotent over an extension of the field. -/
theorem isCounipotent_of_baseChange (h : IsCounipotent K (K ⊗[k] C)) : IsCounipotent k C := by
  intro W hW0 hW
  have h1 : (1 : K ⊗[k] C) ∈ W.baseChange K := by
    refine h _ (fun h0 ↦ hW0 ?_) ?_
    · refine (Submodule.eq_bot_iff W).mpr fun w hw ↦ ?_
      have h2 : (1 : K) ⊗ₜ[k] w ∈ W.baseChange K := Submodule.tmul_mem_baseChange_of_mem 1 hw
      rw [h0, Submodule.mem_bot] at h2
      have h3 : Function.Injective (TensorProduct.mk k K C 1) := Module.FaithfullyFlat.tensorProduct_mk_injective (A := k) (B := K) C
      exact h3 (h2.trans (map_zero _).symm)
    · intro x hx
      rw [Submodule.baseChange_eq_span] at hx
      refine Submodule.span_induction (p := fun x _ ↦ comul (R := K) x ∈ tensorSub (W.baseChange K) (K ⊗[k] C)) ?_ ?_ ?_ ?_ hx
      · rintro _ ⟨w, hw, rfl⟩
        obtain ⟨y, hy⟩ := hW w hw
        change comul (R := K) ((1 : K) ⊗ₜ[k] w) ∈ _
        rw [TensorProduct.comul_tmul, ← hy]
        clear hy
        induction y using TensorProduct.induction_on with
        | zero =>
          rw [map_zero, TensorProduct.tmul_zero, map_zero]
          exact zero_mem _
        | add a b ha hb =>
          rw [map_add, TensorProduct.tmul_add, map_add]
          exact add_mem ha hb
        | tmul a b =>
          rw [LinearMap.rTensor_tmul, Bialgebra.comul_one]
          change ((1 : K) ⊗ₜ[k] (a : C)) ⊗ₜ[K] ((1 : K) ⊗ₜ[k] b) ∈ _
          exact tmul_mem_tensorSub (Submodule.tmul_mem_baseChange_of_mem 1 a.2) _
      · rw [map_zero]
        exact zero_mem _
      · intro a b _ _ ha hb
        rw [map_add]
        exact add_mem ha hb
      · intro r a _ ha
        rw [map_smul]
        exact Submodule.smul_mem _ _ ha
  -- descent
  have h2 : W.mkQ.lTensor K ((1 : K) ⊗ₜ[k] (1 : C)) = 0 := by
    have h3 : W.baseChange K ≤ LinearMap.ker (W.mkQ.baseChange K) := by
      rw [Submodule.baseChange_eq_span, Submodule.span_le]
      rintro _ ⟨w, hw, rfl⟩
      change W.mkQ.baseChange K ((1 : K) ⊗ₜ[k] w) = 0
      rw [LinearMap.baseChange_tmul, (Submodule.Quotient.mk_eq_zero W).mpr hw |> (show W.mkQ w = 0 from ·), TensorProduct.tmul_zero]
    exact h3 h1
  have h3 : Function.Injective (TensorProduct.mk k K (C ⧸ W) 1) := Module.FaithfullyFlat.tensorProduct_mk_injective (A := k) (B := K) (C ⧸ W)
  exact (Submodule.Quotient.mk_eq_zero W).mp (h3 ((show TensorProduct.mk k K (C ⧸ W) 1 (W.mkQ 1) = 0 from h2).trans (map_zero _).symm))

end BaseChange

end HopfUnipotent
