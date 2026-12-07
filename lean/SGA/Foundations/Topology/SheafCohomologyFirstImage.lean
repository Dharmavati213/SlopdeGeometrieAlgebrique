/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.Topology.SheafCohomologyFibration

/-!
# The first direct image of a constant sheaf along a locally trivial map

`TopCat.SheafH.IsCurveFibration.isFiniteLocConst_firstImage`: for a locally trivial map whose fibres have the
cohomology of a curve, `R¹ f_* A` is locally constant with finite stalks.
-/

open CategoryTheory CategoryTheory.Limits TopologicalSpace Abelian Opposite
open Stacks.Cohomology.AbelianColimit (sheafPullback)
open TopCat.SheafCohomology Topology

universe u

namespace TopCat.SheafH

variable {Z S : TopCat.{u}} (f : Z ⟶ S) {T : ShortComplex (AbSh Z)} (hT : T.ShortExact)

theorem res_res {X : TopCat.{u}} (F : AbSh X) {U V W : Opens X} (h : U ≤ V) (h' : V ≤ W)
    (x : F.obj.obj (op W)) :
    F.obj.map (homOfLE h).op (F.obj.map (homOfLE h').op x) = F.obj.map (homOfLE (h.trans h')).op x := by
  rw [← ConcreteCategory.comp_apply, ← Functor.map_comp]
  rfl

theorem freeOpenHomEquiv_sub (W : Opens Z) {G : AbSh Z} (φ ψ : freeOpen W ⟶ G) :
    freeOpenHomEquiv W G (φ - ψ) = freeOpenHomEquiv W G φ - freeOpenHomEquiv W G ψ := by
  rw [freeOpenHomEquiv_apply, freeOpenHomEquiv_apply, freeOpenHomEquiv_apply]
  rfl

/-- Epimorphisms of abelian sheaves are surjective on sections, locally. -/
theorem exists_local_lift {F G : AbSh S} (φ : F ⟶ G) [hφ : Epi φ] (V : Opens S)
    (g : G.obj.obj (op V)) (s : S) (hs : s ∈ V) :
    ∃ (V' : Opens S) (h : V' ≤ V) (t : F.obj.obj (op V')),
      s ∈ V' ∧ φ.hom.app (op V') t = G.obj.map (homOfLE h).op g := by
  have h1 := (TopCat.Sheaf.isLocallySurjective_iff_epi (C := AddCommGrpCat.{u}) (X := S) φ).2 hφ
  obtain ⟨V', h, ⟨t, ht⟩, hs'⟩ := (TopCat.Presheaf.isLocallySurjective_iff _).1 h1 V g s hs
  exact ⟨V', h, t, hs', ht⟩

/-- The class of degree `1` given by a section of `T₃`. -/
noncomputable def secδ (W : Opens Z) : T.X₃.obj.obj (op W) → Ext.{u} (freeOpen W) T.X₁ 1 :=
  fun t => (Ext.mk₀ ((freeOpenHomEquiv W T.X₃).symm t)).comp hT.extClass (zero_add 1)

theorem secδ_restrict {W' W : Opens Z} (h : W' ≤ W) (t : T.X₃.obj.obj (op W)) :
    secδ hT W' (T.X₃.obj.map (homOfLE h).op t) =
      (Ext.mk₀ (freeOpenMap h)).comp (secδ hT W t) (zero_add 1) := by
  rw [secδ, secδ, Ext.mk₀_comp_mk₀_assoc]
  congr 2
  rw [Equiv.symm_apply_eq, freeOpenHomEquiv_freeOpenMap_comp, Equiv.apply_symm_apply]

theorem secδ_eq_iff (W : Opens Z) (t t' : T.X₃.obj.obj (op W)) :
    secδ hT W t = secδ hT W t' ↔ ∃ i : T.X₂.obj.obj (op W), T.g.hom.app (op W) i = t - t' := by
  have hsub : (freeOpenHomEquiv W T.X₃).symm t - (freeOpenHomEquiv W T.X₃).symm t' =
      (freeOpenHomEquiv W T.X₃).symm (t - t') := by
    rw [Equiv.eq_symm_apply, freeOpenHomEquiv_sub, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  have h0 : secδ hT W t = secδ hT W t' ↔
      (Ext.mk₀ ((freeOpenHomEquiv W T.X₃).symm (t - t'))).comp hT.extClass (zero_add 1) = 0 := by
    rw [secδ, secδ, ← hsub, ← sub_eq_zero, sub_eq_add_neg, ← Ext.neg_comp, ← Ext.add_comp,
      sub_eq_add_neg, Ext.mk₀_add, Ext.mk₀_neg]
  rw [h0]
  constructor
  · intro h
    obtain ⟨y, hy⟩ := Ext.covariant_sequence_exact₃ _ hT _ (zero_add 1) h
    obtain ⟨ψ, rfl⟩ := (Ext.mk₀_bijective _ _).2 y
    rw [Ext.mk₀_comp_mk₀] at hy
    have hy' := (Ext.mk₀_bijective _ _).1 hy
    refine ⟨freeOpenHomEquiv W _ ψ, ?_⟩
    rw [← freeOpenHomEquiv_comp, hy', Equiv.apply_symm_apply]
  · rintro ⟨i, hi⟩
    have h1 : (freeOpenHomEquiv W T.X₃).symm (t - t') = (freeOpenHomEquiv W T.X₂).symm i ≫ T.g := by
      rw [Equiv.symm_apply_eq, freeOpenHomEquiv_comp, Equiv.apply_symm_apply, hi]
    rw [h1, ← Ext.mk₀_comp_mk₀_assoc, hT.comp_extClass, Ext.comp_zero]

theorem secδ_surjective [Injective T.X₂] (W : Opens Z) : Function.Surjective (secδ hT W) := by
  intro x
  obtain ⟨y, hy⟩ := Ext.covariant_sequence_exact₁ _ hT x (Ext.eq_zero_of_injective _) (zero_add 1)
  obtain ⟨φ, rfl⟩ := (Ext.mk₀_bijective _ _).2 y
  exact ⟨freeOpenHomEquiv W _ φ, by rw [secδ, Equiv.symm_apply_apply, hy]⟩

/-- The projection `f_* T₃ → R¹ f_* T₁` on sections. -/
noncomputable abbrev firstImageSec (T : ShortComplex (AbSh Z)) (V : Opens S) :
    T.X₃.obj.obj (op ((Opens.map f).obj V)) →+ (firstImage f T).obj.obj (op V) :=
  (((cokernel.π (imageQuotientMap f T)).hom.app (op V)).hom :
    ((sheafPushforward f).obj T.X₃).obj.obj (op V) →+ _)

theorem firstImageSec_res {V' V : Opens S} (h : V' ≤ V) (t : T.X₃.obj.obj (op ((Opens.map f).obj V))) :
    (firstImage f T).obj.map (homOfLE h).op (firstImageSec f T V t) =
      firstImageSec f T V' (T.X₃.obj.map (homOfLE ((Opens.map f).monotone h)).op t) :=
  (ConcreteCategory.congr_hom
    ((cokernel.π (imageQuotientMap f T)).hom.naturality (homOfLE h).op) t).symm

theorem firstImageSec_map (V : Opens S) (i : T.X₂.obj.obj (op ((Opens.map f).obj V))) :
    firstImageSec f T V (T.g.hom.app (op ((Opens.map f).obj V)) i) = 0 := by
  have h1 : (sheafPushforward f).map T.g ≫ cokernel.π (imageQuotientMap f T) = 0 := by
    have : (sheafPushforward f).map T.g =
        cokernel.π ((sheafPushforward f).map T.f) ≫ imageQuotientMap f T := by
      rw [imageQuotientMap, cokernel.π_desc]
    rw [this, Category.assoc, cokernel.condition, comp_zero]
  exact ConcreteCategory.congr_hom (congrArg (fun ψ => ψ.hom.app (op V)) h1) i

/-- Sections of `R¹ f_* T₁` come locally from sections of `T₃`. -/
theorem exists_firstImageSec (V : Opens S) (g : (firstImage f T).obj.obj (op V)) (s : S) (hs : s ∈ V) :
    ∃ (V' : Opens S) (h : V' ≤ V) (t : T.X₃.obj.obj (op ((Opens.map f).obj V'))),
      s ∈ V' ∧ firstImageSec f T V' t = (firstImage f T).obj.map (homOfLE h).op g := by
  exact exists_local_lift (cokernel.π (imageQuotientMap f T)) V g s hs

include hT in
/-- A section of `T₃` which vanishes in `R¹ f_* T₁` comes locally on the base from `T₂`. -/
theorem exists_of_firstImageSec_eq_zero (V : Opens S) (t : T.X₃.obj.obj (op ((Opens.map f).obj V)))
    (ht : firstImageSec f T V t = 0) (s : S) (hs : s ∈ V) :
    ∃ (V' : Opens S) (h : V' ≤ V) (i : T.X₂.obj.obj (op ((Opens.map f).obj V'))), s ∈ V' ∧
      T.g.hom.app (op ((Opens.map f).obj V')) i =
        T.X₃.obj.map (homOfLE ((Opens.map f).monotone h)).op t := by
  have hb := shortExact_firstImage f hT
  have := hb.mono_f
  let φ : freeOpen V ⟶ (sheafPushforward f).obj T.X₃ := (freeOpenHomEquiv V _).symm t
  have hφ : φ ≫ cokernel.π (imageQuotientMap f T) = 0 := by
    apply (freeOpenHomEquiv V _).injective
    rw [freeOpenHomEquiv_comp]
    refine (congrArg _ ((freeOpenHomEquiv V ((sheafPushforward f).obj T.X₃)).apply_symm_apply t)).trans ?_
    refine ht.trans ?_
    rw [freeOpenHomEquiv_apply]
    rfl
  let κ : freeOpen V ⟶ imageQuotient f T := hb.exact.lift φ hφ
  have hκ : κ ≫ imageQuotientMap f T = φ := hb.exact.lift_f φ hφ
  obtain ⟨V', h, i, hs', hi⟩ := exists_local_lift (cokernel.π ((sheafPushforward f).map T.f)) V
    (freeOpenHomEquiv V _ κ) s hs
  refine ⟨V', h, i, hs', ?_⟩
  have h2 : cokernel.π ((sheafPushforward f).map T.f) ≫ imageQuotientMap f T =
      (sheafPushforward f).map T.g := by rw [imageQuotientMap, cokernel.π_desc]
  have h3 := ConcreteCategory.congr_hom (congrArg (fun ψ => ψ.hom.app (op V')) h2) i
  refine h3.symm.trans ?_
  refine (congrArg ((imageQuotientMap f T).hom.app (op V')) hi).trans ?_
  have h4 := ConcreteCategory.congr_hom ((imageQuotientMap f T).hom.naturality (homOfLE h).op)
    (freeOpenHomEquiv V _ κ)
  refine h4.trans ?_
  have h5 : (imageQuotientMap f T).hom.app (op V) (freeOpenHomEquiv V _ κ) = t := by
    rw [← freeOpenHomEquiv_comp, hκ]
    exact (freeOpenHomEquiv V ((sheafPushforward f).obj T.X₃)).apply_symm_apply t
  exact congrArg _ h5

include hT in
/-- `R¹ f_* T₁` is locally constant with finite stalks if restriction between small contractible open
subsets of the base is bijective on classes of degree `1`, with finite groups of classes. -/
theorem isFiniteLocConst_firstImage [Injective T.X₂]
    (hc : ∀ (s : S) (V : Opens S), s ∈ V → ∃ D : Opens S, s ∈ D ∧ D ≤ V ∧ ContractibleSpace D)
    (hfin : ∀ s : S, ∃ (D₀ : Opens S) (_ : s ∈ D₀), ∀ (D : Opens S), D ≤ D₀ → ContractibleSpace D →
      Finite (Ext.{u} (freeOpen ((Opens.map f).obj D)) T.X₁ 1) ∧
      ∀ (D' : Opens S) (hD' : D' ≤ D), ContractibleSpace D' → Function.Bijective
        fun x : Ext.{u} (freeOpen ((Opens.map f).obj D)) T.X₁ 1 =>
          (Ext.mk₀ (freeOpenMap ((Opens.map f).monotone hD'))).comp x (zero_add 1)) :
    IsFiniteLocConst (firstImage f T) := by
  intro s
  obtain ⟨D₀, hsD₀, hD₀⟩ := hfin s
  obtain ⟨D, hsD, hDD₀, hDc⟩ := hc s D₀ hsD₀
  obtain ⟨hfinD, hres⟩ := hD₀ D hDD₀ hDc
  let W := (Opens.map f).obj D
  let R : AddSubgroup (T.X₃.obj.obj (op W)) := (T.g.hom.app (op W)).hom.range
  let σ : T.X₃.obj.obj (op W) ⧸ R →+ (firstImage f T).obj.obj (op D) :=
    QuotientAddGroup.lift R (firstImageSec f T D) (by
      rintro _ ⟨i, rfl⟩
      exact firstImageSec_map f D i)
  have hR : ∀ t t' : T.X₃.obj.obj (op W), (t : T.X₃.obj.obj (op W) ⧸ R) = t' ↔
      secδ hT W t = secδ hT W t' := by
    intro t t'
    rw [secδ_eq_iff, eq_comm, QuotientAddGroup.eq]
    constructor
    · rintro ⟨i, hi⟩
      exact ⟨i, hi.trans (neg_add_eq_sub _ _)⟩
    · rintro ⟨i, hi⟩
      exact ⟨i, hi.trans (neg_add_eq_sub _ _).symm⟩
  have hfinA : Finite (T.X₃.obj.obj (op W) ⧸ R) := by
    refine Finite.of_injective (fun a : T.X₃.obj.obj (op W) ⧸ R => secδ hT W a.out) fun a b hab => ?_
    have := (hR _ _).2 hab
    rwa [QuotientAddGroup.out_eq', QuotientAddGroup.out_eq'] at this
  refine ⟨D, hsD, AddCommGrpCat.of (T.X₃.obj.obj (op W) ⧸ R), hfinA, σ, fun y hy => ⟨?_, fun g => ?_⟩⟩
  · refine (injective_iff_map_eq_zero
      (((TopCat.Presheaf.germ (X := S) (firstImage f T).obj D y hy).hom).comp σ)).2 fun a ha => ?_
    obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective a
    have ha' : TopCat.Presheaf.germ (X := S) (firstImage f T).obj D y hy (firstImageSec f T D t) =
        TopCat.Presheaf.germ (X := S) (firstImage f T).obj D y hy 0 := by
      rw [map_zero]
      exact ha
    obtain ⟨V, hyV, i₁, i₂, hV⟩ := TopCat.Presheaf.germ_eq (X := S) _ y hy hy _ _ ha'
    have hV' : firstImageSec f T V (T.X₃.obj.map (homOfLE ((Opens.map f).monotone i₁.le)).op t) = 0 := by
      rw [← firstImageSec_res f i₁.le]
      exact hV.trans (map_zero _)
    obtain ⟨V', h', i, hyV', hi⟩ := exists_of_firstImageSec_eq_zero f hT V _ hV' y hyV
    obtain ⟨D', hyD', hD'V', hDc'⟩ := hc y V' hyV'
    have hD'D : D' ≤ D := (hD'V'.trans h').trans i₁.le
    have h0 : secδ hT W t = secδ hT W 0 := by
      apply (hres D' hD'D hDc').1
      dsimp only
      rw [← secδ_restrict, ← secδ_restrict, secδ_eq_iff]
      refine ⟨T.X₂.obj.map (homOfLE ((Opens.map f).monotone hD'V')).op i, ?_⟩
      have h1 := ConcreteCategory.congr_hom
        (T.g.hom.naturality (homOfLE ((Opens.map f).monotone hD'V')).op) i
      refine h1.trans ((congrArg (T.X₃.obj.map (homOfLE ((Opens.map f).monotone hD'V')).op) hi).trans ?_)
      rw [res_res, res_res, map_zero, sub_zero]
    exact (hR t 0).2 h0
  · obtain ⟨V, hyV, g', rfl⟩ := TopCat.Presheaf.exists_germ_eq (X := S) _ g
    obtain ⟨V', h', t', hyV', ht'⟩ := exists_firstImageSec f V g' y hyV
    obtain ⟨D', hyD', hD'V', hDc'⟩ := hc y (V' ⊓ D) ⟨hyV', hy⟩
    have hD'D : D' ≤ D := hD'V'.trans inf_le_right
    let t'' := T.X₃.obj.map (homOfLE ((Opens.map f).monotone (hD'V'.trans inf_le_left))).op t'
    obtain ⟨x, hx⟩ := (hres D' hD'D hDc').2 (secδ hT ((Opens.map f).obj D') t'')
    obtain ⟨t, rfl⟩ := secδ_surjective hT W x
    dsimp only at hx
    rw [← secδ_restrict, secδ_eq_iff] at hx
    obtain ⟨i, hi⟩ := hx
    refine ⟨(t : T.X₃.obj.obj (op W) ⧸ R), ?_⟩
    have h1 : firstImageSec f T D'
        (T.X₃.obj.map (homOfLE ((Opens.map f).monotone hD'D)).op t) = firstImageSec f T D' t'' := by
      rw [← sub_eq_zero, ← map_sub, ← hi]
      exact firstImageSec_map f D' i
    rw [← firstImageSec_res f hD'D, ← firstImageSec_res f (hD'V'.trans inf_le_left), ht'] at h1
    have h2 := TopCat.Presheaf.germ_res_apply (X := S) (firstImage f T).obj (homOfLE hD'D) y hyD'
      (firstImageSec f T D t)
    have h3 := TopCat.Presheaf.germ_res_apply (X := S) (firstImage f T).obj
      (homOfLE (hD'V'.trans inf_le_left)) y hyD' ((firstImage f T).obj.map (homOfLE h').op g')
    have h4 := TopCat.Presheaf.germ_res_apply (X := S) (firstImage f T).obj (homOfLE h') y hyV' g'
    exact h2.symm.trans ((congrArg _ h1).trans (h3.trans h4))

end TopCat.SheafH
