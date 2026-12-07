/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import Mathlib.RingTheory.LocalRing.Length
import Mathlib.RingTheory.Flat.Equalizer
import SGA.SGA2.ExposeXIV.GeometricDepth
import StacksFrontier.RingTheory.CompleteLocalRing.MinimalRegularPresentation
import StacksFrontier.RingTheory.CohenMacaulay.RegularSequence.DimensionCriterion
import StacksFrontier.RingTheory.LocalCompleteIntersection.FlatDescent
import StacksFrontier.RingTheory.AdicCompletion.PermanenceOfProperties

/-!
# SGA 2, Exposé XIV, 5.3–5.5: the geometric depth of a noetherian local ring

The completion of a noetherian local ring `A` is a quotient of a regular local ring `B` by an ideal `I`.
The geometric depth of `A` is `dim B - q`, where `q` is the minimal number of generators of `I`.

* `geometricDepth`, `geometricDepth_eq`: the definition XIV.5.3, and its independence of `B`;
* `geometricDepth_eq_of_surjective`: the same number, if `A` itself is a quotient of a regular local ring;
* `geometricDepth_le_ringKrullDim`, `geometricDepth_eq_ringKrullDim_iff`: XIV.5.4;
* `geometricDepth_eq_of_flat`: XIV.5.5.

The proofs use the module `H₁(x)` of relations between generators `x` of the maximal ideal, modulo the
trivial relations (see `GeometricDepth`): its length does not change under a flat local homomorphism
`A → A'` with `𝔪_A A' = 𝔪_A'` (`koszulLength_map_of_flat`).
-/

noncomputable section

universe u

open IsLocalRing TensorProduct

namespace SGA.SGA2.ExposeXIV

section Flat

variable {A B : Type*} [CommRing A] [CommRing B] [Algebra A B] {ι : Type*} [Fintype ι]

/-- The map `B ⊗ H → B^ι` for the module `H` of the relations between the `xᵢ`. -/
private def baseChangeRelations [DecidableEq ι] (x : ι → A) : B ⊗[A] relations x →ₗ[B] (ι → B) :=
  (TensorProduct.piScalarRight A B B ι).toLinearMap ∘ₗ
    AlgebraTensorModule.lTensor B B (relations x).subtype

private theorem baseChangeRelations_tmul [DecidableEq ι] (x : ι → A) (b : B) (a : relations x) (i : ι) :
    baseChangeRelations x (b ⊗ₜ[A] a) i = algebraMap A B (a.1 i) * b := by
  simp [baseChangeRelations, Algebra.smul_def]

private theorem injective_baseChangeRelations [DecidableEq ι] [Module.Flat A B] (x : ι → A) :
    Function.Injective (baseChangeRelations (B := B) x) :=
  (TensorProduct.piScalarRight A B B ι).injective.comp
    (Module.Flat.lTensor_preserves_injective_linearMap (M := B) (relations x).subtype
      (relations x).injective_subtype)

private theorem range_baseChangeRelations [DecidableEq ι] [Module.Flat A B] (x : ι → A) :
    LinearMap.range (baseChangeRelations (B := B) x) = relations (fun i ↦ algebraMap A B (x i)) := by
  apply le_antisymm
  · rintro _ ⟨t, rfl⟩
    induction t with
    | zero => rw [map_zero]; exact zero_mem _
    | add s t hs ht => rw [map_add]; exact add_mem hs ht
    | tmul b a =>
      rw [mem_relations]
      have h := congrArg (algebraMap A B) (mem_relations.mp a.2)
      rw [map_sum, map_zero] at h
      calc _ = b * ∑ i, algebraMap A B (a.1 i * x i) := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [baseChangeRelations_tmul, map_mul]
              ring
        _ = 0 := by rw [h, mul_zero]
  · intro b hb
    obtain ⟨t, rfl⟩ := (TensorProduct.piScalarRight A B B ι).surjective b
    have hrid : ∀ t : B ⊗[A] (ι → A), TensorProduct.rid A B ((Fintype.linearCombination A x).lTensor B t) =
        ∑ i, (TensorProduct.piScalarRight A B B ι t) i * algebraMap A B (x i) := by
      intro t
      induction t with
      | zero => simp
      | add s t hs ht => simp only [map_add, hs, ht, Pi.add_apply, add_mul, Finset.sum_add_distrib]
      | tmul b a =>
        simp only [LinearMap.lTensor_tmul, TensorProduct.rid_tmul, Fintype.linearCombination_apply,
          TensorProduct.piScalarRight_apply, TensorProduct.piScalarRightHom_tmul, smul_eq_mul,
          Algebra.smul_def, map_sum, Finset.sum_mul, map_mul]
        exact Finset.sum_congr rfl fun i _ ↦ by ring
    have hker : (Fintype.linearCombination A x).lTensor B t = 0 := by
      apply (TensorProduct.rid A B).injective
      rw [hrid, map_zero]
      exact mem_relations.mp hb
    have hexact : Function.Exact ((relations x).subtype.lTensor B)
        ((Fintype.linearCombination A x).lTensor B) :=
      Module.Flat.lTensor_exact B (LinearMap.exact_subtype_ker_map _)
    obtain ⟨s, rfl⟩ := (hexact t).1 hker
    exact ⟨s, rfl⟩

/-- The relation `x_l e_k - x_k e_l`. -/
private def basicRelation [DecidableEq ι] (x : ι → A) (k l : ι) : ι → A :=
  Pi.single k (x l) - Pi.single l (x k)

private theorem basicRelation_mem [DecidableEq ι] (x : ι → A) (k l : ι) :
    basicRelation x k l ∈ trivialRelations x := by
  refine mem_trivialRelations.mpr ⟨fun i j ↦ if i = k ∧ j = l then 1 else 0, fun i ↦ ?_⟩
  simp only [basicRelation, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib, Pi.single_apply, ite_mul,
    one_mul, zero_mul]
  congr 1
  · by_cases hi : i = k <;> simp [hi]
  · by_cases hi : i = l <;> simp [hi]

private theorem trivialRelations_eq_sum [DecidableEq ι] (x : ι → A) (c : ι → ι → A) :
    trivialRelationsMap x c = ∑ k, ∑ l, c k l • basicRelation x k l := by
  ext i
  simp only [trivialRelationsMap, LinearMap.coe_mk, AddHom.coe_mk, Finset.sum_apply, Pi.smul_apply,
    basicRelation, Pi.sub_apply, smul_eq_mul, mul_sub, Finset.sum_sub_distrib, Pi.single_apply, sub_mul]
  congr 1
  · simp
  · rw [Finset.sum_comm]
    simp

/-- If `A → B` is flat, then `B ⊗ H₁(x)` is `H₁` of the image of `x` in `B`. -/
def koszulOneBaseChange [Module.Flat A B] (x : ι → A) :
    (B ⊗[A] KoszulOne x) ≃ₗ[B] KoszulOne (fun i ↦ algebraMap A B (x i)) := by
  classical
  let T := (trivialRelations x).submoduleOf (relations x)
  let q : B ⊗[A] relations x →ₗ[B] B ⊗[A] KoszulOne x := AlgebraTensorModule.lTensor B B T.mkQ
  have hq : Function.Surjective q := LinearMap.lTensor_surjective B T.mkQ_surjective
  let P : B ⊗[A] relations x →ₗ[B] relations (fun i ↦ algebraMap A B (x i)) :=
    (baseChangeRelations x).codRestrict _ fun t ↦
      range_baseChangeRelations (B := B) x ▸ LinearMap.mem_range_self _ t
  have hP : Function.Surjective P := by
    intro b
    obtain ⟨t, ht⟩ := (range_baseChangeRelations (B := B) x).ge b.2
    exact ⟨t, Subtype.ext ht⟩
  let g : B ⊗[A] relations x →ₗ[B] KoszulOne (fun i ↦ algebraMap A B (x i)) := (Submodule.mkQ _).comp P
  have hg : Function.Surjective g := (Submodule.mkQ_surjective _).comp hP
  have hexact : Function.Exact (T.subtype.lTensor B) (T.mkQ.lTensor B) :=
    lTensor_exact B (LinearMap.exact_subtype_mkQ T) T.mkQ_surjective
  have hker : LinearMap.ker q = LinearMap.ker g := by
    ext t
    have h1 : t ∈ LinearMap.ker q ↔ t ∈ Set.range (T.subtype.lTensor B) := hexact t
    have h2 : t ∈ LinearMap.ker g ↔
        baseChangeRelations x t ∈ trivialRelations (fun i ↦ algebraMap A B (x i)) :=
      Submodule.Quotient.mk_eq_zero _
    rw [h1, h2]
    clear h1 h2
    constructor
    · rintro ⟨s, rfl⟩
      induction s with
      | zero => rw [map_zero, map_zero]; exact zero_mem _
      | add s t hs ht => rw [map_add, map_add]; exact add_mem hs ht
      | tmul b a =>
        obtain ⟨c, hc⟩ := mem_trivialRelations.mp (show (a.1.1 : ι → A) ∈ trivialRelations x from a.2)
        refine mem_trivialRelations.mpr ⟨fun i j ↦ algebraMap A B (c i j) * b, fun i ↦ ?_⟩
        rw [LinearMap.lTensor_tmul, baseChangeRelations_tmul]
        have h := congrArg (algebraMap A B) (hc i)
        rw [map_sum] at h
        refine Eq.trans ?_ (congrArg (· * b) h)
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [map_mul, map_sub]
        ring
    · rintro ⟨c, hc⟩
      let s : B ⊗[A] T := ∑ k, ∑ l, c k l ⊗ₜ[A]
        (⟨⟨basicRelation x k l, trivialRelations_le x (basicRelation_mem x k l)⟩,
          basicRelation_mem x k l⟩ : T)
      refine ⟨s, injective_baseChangeRelations x ?_⟩
      rw [← hc, trivialRelations_eq_sum, map_sum, map_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [map_sum, map_sum]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [LinearMap.lTensor_tmul]
      ext i
      rw [baseChangeRelations_tmul]
      change algebraMap A B (basicRelation x k l i) * c k l =
        c k l * basicRelation (fun i ↦ algebraMap A B (x i)) k l i
      rw [mul_comm]
      congr 1
      simp only [basicRelation, Pi.sub_apply, map_sub, Pi.single_apply]
      split_ifs <;> simp
  exact (q.quotKerEquivOfSurjective hq).symm.trans
    ((Submodule.quotEquivOfEq _ _ hker).trans (g.quotKerEquivOfSurjective hg))

/-- The length of `H₁(x)` does not change under a flat local homomorphism `A → B` with `𝔪_A B = 𝔪_B`. -/
theorem koszulLength_map_of_flat [IsLocalRing A] [IsLocalRing B] [IsLocalHom (algebraMap A B)]
    [Module.Flat A B] (hm : (maximalIdeal A).map (algebraMap A B) = maximalIdeal B) (x : ι → A) :
    koszulLength (fun i ↦ algebraMap A B (x i)) = koszulLength x := by
  have : IsSimpleModule B (B ⧸ maximalIdeal B) :=
    isSimpleModule_iff_isCoatom.mpr (maximalIdeal.isMaximal B).out
  rw [koszulLength, ← (koszulOneBaseChange (B := B) x).length_eq, IsLocalRing.length_baseChange, hm,
    Module.length_eq_one B, mul_one]
  rfl

end Flat

section Definition

variable (A : Type u) [CommRing A] [IsLocalRing A] [IsNoetherianRing A]

/-- Cohen's theorem: the completion of `A` is a quotient of a regular local ring. -/
theorem exists_regular_presentation :
    ∃ (B : Type u) (_ : CommRing B) (_ : IsRegularLocalRing B)
      (f : B →+* AdicCompletion (maximalIdeal A) A), Function.Surjective f := by
  have : IsAdicComplete (maximalIdeal (AdicCompletion (maximalIdeal A) A))
      (AdicCompletion (maximalIdeal A) A) :=
    AdicCompletion.isAdicComplete_of_fg (maximalIdeal A).fg_of_isNoetherianRing
  obtain ⟨B, h1, h2, f, hf, -⟩ :=
    IsLocalRing.exists_isRegularLocalRing_surjective_spanFinrank_maximalIdeal_eq
      (AdicCompletion (maximalIdeal A) A)
  exact ⟨B, h1, h2, f, hf⟩

/-- A regular local ring has a finite dimension. -/
private theorem exists_ringKrullDim_eq (B : Type*) [CommRing B] [IsRegularLocalRing B] :
    ∃ d : ℕ, ringKrullDim B = d :=
  ⟨_, ((isRegularLocalRing_iff B).1 inferInstance).symm⟩

/-- The geometric depth of `A` is the number of elements of `x` minus the length of `H₁(x)`, for any finite
family `x` that generates the maximal ideal of `A`. Here it is compared with a presentation of the
completion. -/
private theorem koszulLength_add_eq {B : Type u} [CommRing B] [IsRegularLocalRing B]
    (f : B →+* AdicCompletion (maximalIdeal A) A) (hf : Function.Surjective f) (d : ℕ)
    (hd : ringKrullDim B = d) {n : ℕ} (x : Fin n → A) (hx : Ideal.span (Set.range x) = maximalIdeal A) :
    koszulLength x + d = (RingHom.ker f).spanFinrank + n := by
  obtain ⟨y, hy, hly⟩ := exists_koszulLength_eq_spanFinrank f hf d hd
  have hm := (AdicCompletion.maximalIdeal_eq_map (R := A)).symm
  have hx' : Ideal.span (Set.range fun i ↦ algebraMap A (AdicCompletion (maximalIdeal A) A) (x i)) =
      maximalIdeal (AdicCompletion (maximalIdeal A) A) := by
    rw [← hm, ← hx, Ideal.map_span, ← Set.range_comp]
    rfl
  have hsimple : IsSimpleModule (AdicCompletion (maximalIdeal A) A)
      (AdicCompletion (maximalIdeal A) A ⧸ maximalIdeal (AdicCompletion (maximalIdeal A) A)) :=
    isSimpleModule_iff_isCoatom.mpr (maximalIdeal.isMaximal _).out
  have h := koszulLength_add_card_eq _ y (by rw [hx']; exact Module.length_eq_one _ _)
    (hx'.trans hy.symm)
  rwa [hly, koszulLength_map_of_flat hm] at h

/-- The number `dim B - q` of XIV.5.3 depends only on `A`. -/
theorem existsUnique_geometricDepth :
    ∃! n : ℤ, ∀ (B : Type u) [CommRing B] [IsRegularLocalRing B]
      (f : B →+* AdicCompletion (maximalIdeal A) A), Function.Surjective f → ∀ d : ℕ,
        ringKrullDim B = d → n = (d : ℤ) - (RingHom.ker f).spanFinrank := by
  obtain ⟨B₀, _, _, f₀, hf₀⟩ := exists_regular_presentation A
  obtain ⟨d₀, hd₀⟩ := exists_ringKrullDim_eq B₀
  refine ⟨(d₀ : ℤ) - (RingHom.ker f₀).spanFinrank, fun B _ _ f hf d hd ↦ ?_,
    fun n hn ↦ hn B₀ f₀ hf₀ d₀ hd₀⟩
  have h := ringKrullDim_add_spanFinrank_eq f₀ hf₀ f hf d₀ d hd₀ hd
  omega

/-- XIV.5.3: the geometric depth of a noetherian local ring `A`. It is `dim B - q`, where the completion of
`A` is the quotient of a regular local ring `B` by an ideal that can be generated by `q` elements and not by
fewer. By `geometricDepth_eq`, it does not depend on `B`. It is an integer, and it can be negative. SGA asks
that `B` is complete; this gives the same number. -/
def geometricDepth : ℤ := (existsUnique_geometricDepth A).choose

variable {A}

/-- XIV.5.3: the geometric depth of `A` is `dim B - q`, for every regular local ring `B` and every surjection
from `B` to the completion of `A`, whose kernel needs `q` generators. -/
theorem geometricDepth_eq {B : Type u} [CommRing B] [IsRegularLocalRing B]
    (f : B →+* AdicCompletion (maximalIdeal A) A) (hf : Function.Surjective f) (d : ℕ)
    (hd : ringKrullDim B = d) : geometricDepth A = (d : ℤ) - (RingHom.ker f).spanFinrank :=
  (existsUnique_geometricDepth A).choose_spec.1 B f hf d hd

/-- The geometric depth of `A` is the number of elements of `x` minus the length of `H₁(x)`, for any finite
family `x` that generates the maximal ideal of `A`. -/
theorem geometricDepth_eq_sub_koszulLength {n : ℕ} (x : Fin n → A)
    (hx : Ideal.span (Set.range x) = maximalIdeal A) :
    ∃ l : ℕ, koszulLength x = l ∧ geometricDepth A = (n : ℤ) - l := by
  obtain ⟨B, _, _, f, hf⟩ := exists_regular_presentation A
  obtain ⟨d, hd⟩ := exists_ringKrullDim_eq B
  have h := koszulLength_add_eq A f hf d hd x hx
  have hfin : koszulLength x ≠ ⊤ := by
    intro htop
    rw [htop, top_add] at h
    exact ENat.natCast_ne_top ((RingHom.ker f).spanFinrank + n) (h.symm)
  obtain ⟨l, hl⟩ := ENat.ne_top_iff_exists.mp hfin
  refine ⟨l, hl.symm, ?_⟩
  rw [← hl] at h
  have h' : l + d = (RingHom.ker f).spanFinrank + n := by exact_mod_cast h
  rw [geometricDepth_eq f hf d hd]
  omega

/-- XIV.5.2, 5.3: if `A` itself is the quotient of a regular local ring `B`, the geometric depth of `A` is
`dim B - q`. -/
theorem geometricDepth_eq_of_surjective {B : Type u} [CommRing B] [IsRegularLocalRing B]
    (f : B →+* A) (hf : Function.Surjective f) (d : ℕ) (hd : ringKrullDim B = d) :
    geometricDepth A = (d : ℤ) - (RingHom.ker f).spanFinrank := by
  obtain ⟨x, hx, hlx⟩ := exists_koszulLength_eq_spanFinrank f hf d hd
  obtain ⟨l, hl, h⟩ := geometricDepth_eq_sub_koszulLength x hx
  rw [h]
  have : l = (RingHom.ker f).spanFinrank := by exact_mod_cast hl.symm.trans hlx
  rw [this]

/-- XIV.5.4, the inequality: the geometric depth of `A` is at most its dimension. -/
theorem geometricDepth_le_ringKrullDim (d : ℕ) (hd : ringKrullDim A = d) : geometricDepth A ≤ d := by
  obtain ⟨B, _, _, f, hf⟩ := exists_regular_presentation A
  obtain ⟨e, he⟩ := exists_ringKrullDim_eq B
  have h := ringKrullDim_le_add_spanFinrank f hf
  rw [he, ← ringKrullDim_adicCompletion_maximalIdeal, hd] at h
  have h' : e ≤ d + (RingHom.ker f).spanFinrank := by exact_mod_cast h
  rw [geometricDepth_eq f hf e he]
  omega

/-- XIV.5.4, the case of equality: the geometric depth of `A` is its dimension if and only if `A` is a
complete intersection. -/
theorem geometricDepth_eq_ringKrullDim_iff (d : ℕ) (hd : ringKrullDim A = d) :
    geometricDepth A = d ↔ LocalCompleteIntersection.IsCompleteIntersectionRing A := by
  have hdim : ∀ {B : Type u} [CommRing B] (f : B →+* AdicCompletion (maximalIdeal A) A),
      Function.Surjective f → ringKrullDim (B ⧸ RingHom.ker f) = d := fun f hf ↦
    ((ringKrullDim_eq_of_ringEquiv (RingHom.quotientKerEquivOfSurjective hf)).trans
      ringKrullDim_adicCompletion_maximalIdeal.symm).trans hd
  constructor
  · intro h
    obtain ⟨B, _, _, f, hf⟩ := exists_regular_presentation A
    obtain ⟨e, he⟩ := exists_ringKrullDim_eq B
    rw [geometricDepth_eq f hf e he] at h
    have hfg : (RingHom.ker f).FG := IsNoetherian.noetherian _
    obtain ⟨s, hs, hspan⟩ := Submodule.FG.exists_span_finset_card_eq_spanFinrank hfg
    have hofList : Ideal.ofList s.toList = RingHom.ker f := by
      rw [← hspan]
      unfold Ideal.ofList
      congr 1
      ext r
      simp
    refine ⟨B, _, inferInstance, f, hf, hf.isLocalHom, s.toList, ?_, hofList⟩
    refine ((IsRegularLocalRing.isRegular_and_isRegularLocalRing_quotient_and_isMaximalCohenMacaulay
      B).2.isRegular_iff_ringKrullDim_add_length_eq_ringKrullDim s.toList fun r hr ↦ ?_).1.2 ?_
    · exact le_maximalIdeal (RingHom.ker_ne_top f) (hofList ▸ Ideal.subset_span hr)
    · rw [hofList, hdim f hf, he, Finset.length_toList, hs]
      have : d + (RingHom.ker f).spanFinrank = e := by omega
      exact_mod_cast this
  · rintro ⟨B, _, _, f, hf, -, rs, hrs, hker⟩
    obtain ⟨e, he⟩ := exists_ringKrullDim_eq B
    have h1 := ringKrullDim_add_length_eq_ringKrullDim_of_isRegular rs hrs
    rw [hker, hdim f hf, he] at h1
    have h1' : d + rs.length = e := by exact_mod_cast h1
    have h2 : (RingHom.ker f).spanFinrank ≤ rs.length := by
      classical
      rw [← hker]
      have : Ideal.ofList rs = Ideal.span (rs.toFinset : Set B) := by
        unfold Ideal.ofList
        congr 1
        ext r
        simp
      rw [this]
      refine (Submodule.spanFinrank_span_le_ncard_of_finite (Finset.finite_toSet _)).trans ?_
      rw [Set.ncard_coe_finset]
      exact List.toFinset_card_le rs
    have h3 := geometricDepth_le_ringKrullDim d hd
    rw [geometricDepth_eq f hf e he] at h3 ⊢
    omega

/-- XIV.5.5: let `A → A'` be a flat local homomorphism of noetherian local rings such that `A' ⊗ k` is a
field, where `k` is the residue field of `A`. Then `A` and `A'` have the same geometric depth. SGA also asks
that the field `A' ⊗ k` is separable over `k`; this is not needed. The ring `A' ⊗ k` is written
`A' / 𝔪_A A'`. -/
theorem geometricDepth_eq_of_flat {A' : Type u} [CommRing A'] [IsLocalRing A'] [IsNoetherianRing A']
    [Algebra A A'] [IsLocalHom (algebraMap A A')] [Module.Flat A A']
    (h : IsField (A' ⧸ (maximalIdeal A).map (algebraMap A A'))) :
    geometricDepth A = geometricDepth A' := by
  have hm : (maximalIdeal A).map (algebraMap A A') = maximalIdeal A' :=
    IsLocalRing.eq_maximalIdeal (Ideal.Quotient.maximal_of_isField _ h)
  obtain ⟨n, x, hx⟩ := Submodule.fg_iff_exists_fin_generating_family.mp
    (maximalIdeal A).fg_of_isNoetherianRing
  have hx' : Ideal.span (Set.range fun i ↦ algebraMap A A' (x i)) = maximalIdeal A' := by
    have hx2 : Ideal.span (Set.range x) = maximalIdeal A := hx
    rw [← hm, ← hx2, Ideal.map_span, ← Set.range_comp]
    rfl
  obtain ⟨l, hl, hA⟩ := geometricDepth_eq_sub_koszulLength x hx
  obtain ⟨l', hl', hA'⟩ := geometricDepth_eq_sub_koszulLength _ hx'
  rw [koszulLength_map_of_flat hm, hl] at hl'
  have : l = l' := by exact_mod_cast hl'
  rw [hA, hA', this]

end Definition

end SGA.SGA2.ExposeXIV
