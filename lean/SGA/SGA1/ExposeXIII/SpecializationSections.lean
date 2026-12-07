/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeXIII.CohomologicalProperness
import SGA.SGA1.ExposeXIII.SpecializationGeneric
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.ConstructibleEmbedding.SeparablyClosedNormalCover
import StacksFrontier.AlgebraicGeometry.MoreMorphisms.FiniteOverSmooth.NormalFibre

/-!
# SGA 1, Exposé XIII, 1.14 in degree `0`

Let `f : X ⟶ S` be universally locally `0`-acyclic and `F` a locally constant sheaf of sets on `X` such that `(F, f)` is
cohomologically proper in dimension `≤ 0`.

* `restrictsBijectively_specialization`: let `T = Spec A ⟶ S`, with `A` strictly henselian, and let `t : Spec K ⟶ T` be a geometric
  point (`K` separably closed). Then the sections of `F` on `X ×_S T` and on the geometric fibre `X ×_S Spec K` are the same.

If `T` is the strict localization of `S` at `s̄₂` and `t` gives a specialization `s̄₁ → s̄₂`, the first set is the stalk of `f_* F` at
`s̄₂` and the second one is the stalk at `s̄₁`. So this is the bijectivity of `a₀ : (f_* F)_{s̄₂} ⟶ (f_* F)_{s̄₁}`.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry Opposite IsLocalRing
open AlgebraicGeometry.Scheme (SectionMap etalePullback etaleBaseChangeMap RestrictsBijectively)

-- See the comment in `SGA.Foundations.Etale.Functoriality`.
set_option backward.isDefEq.respectTransparency false

namespace SGA.SGA1.ExposeXIII

/-- A separably closed field is strictly henselian. -/
lemma isStrictlyHenselian_of_isSepClosed (K : Type u) [Field K] [IsSepClosed K] : IsStrictlyHenselian (CommRingCat.of K) := by
  have h₁ : HenselianLocalRing K := inferInstance
  have h₂ : IsSepClosed (ResidueField K) := IsSepClosed.of_ringEquiv' (RingEquiv.ofBijective (residue K)
    ⟨RingHom.injective _, residue_surjective⟩)
  exact (isStrictlyHenselian_iff K).2 ⟨h₁, h₂⟩

section Local

variable {A A' : CommRingCat.{u}} [IsStrictlyHenselian A] [IsStrictlyHenselian A'] {φ : A ⟶ A'} [IsLocalHom φ.hom] {X X' : Scheme.{u}}
  {f : X ⟶ Spec A} {f' : X' ⟶ Spec A'} {h : X' ⟶ X} {F : Sheaf X.smallEtaleTopology (Type u)}

/-- The sections of a cohomologically proper sheaf do not change under a local change of strictly henselian base. -/
lemma IsCohomologicallyProperLEZero.restrictsBijectively_of_isLocalHom (hF : IsCohomologicallyProperLEZero (𝟙 (Spec A)) f F)
    (hX : IsPullback h f' f (Spec.map φ)) : RestrictsBijectively h F := by
  have : IsIso ((etaleBaseChangeMap hX.w).app F) :=
    hF (Spec.map φ) (𝟙 _) (Spec.map φ) h f' (IsPullback.of_vert_isIso ⟨by simp⟩) hX
  exact RestrictsBijectively.of_isIso_etaleBaseChangeMap hX.w F (.of_isLocalHom φ _)

end Local

section Points

/-- A point of `X` with values in a field factors through the spectrum of the local ring. -/
lemma exists_comp_fromSpecStalk_eq {X : Scheme.{u}} {K : Type u} [Field K] (τ : Spec (.of K) ⟶ X) {x : X}
    (h : τ (closedPoint K) = x) : ∃ u : Spec (.of K) ⟶ Spec (X.presheaf.stalk x), u ≫ X.fromSpecStalk x = τ := by
  subst h
  exact ⟨Spec.map (Scheme.stalkClosedPointTo τ), Scheme.Spec_stalkClosedPointTo_fromSpecStalk τ⟩

/-- The map of residue fields of a point with values in a field. -/
lemma exists_comp_fromSpecResidueField_eq {X : Scheme.{u}} {K : Type u} [Field K] (τ : Spec (.of K) ⟶ X) {x : X}
    (h : τ.imagePoint = x) : ∃ e : X.residueField x ⟶ .of K, Spec.map e ≫ X.fromSpecResidueField x = τ := by
  subst h
  exact ⟨τ.residueFieldEmbedding, τ.fromSpecResidueField_eq⟩

/-- Let `A` be strictly henselian and `t` a geometric point of `Spec A`, with values in a separably closed field `K`. There are a normal
strictly henselian domain `A'` with separably closed field of fractions, a local homomorphism `A → A'`, and a lifting of `t` to the
generic point of `Spec A'`. -/
theorem exists_normal_strictlyHenselian {A : CommRingCat.{u}} [IsLocalRing A] {K : Type u} [Field K] [IsSepClosed K]
    (t : Spec (.of K) ⟶ Spec A) : ∃ (A' : CommRingCat.{u}) (_ : IsStrictlyHenselian A') (_ : AlgebraicGeometry.IsIntegral (Spec A'))
      (_ : IsNormal (Spec A')) (_ : IsSepClosed (Spec A').functionField) (φ : A ⟶ A') (_ : IsLocalHom φ.hom)
      (u : Spec (.of K) ⟶ Spec (Spec A').functionField), u ≫ (Spec A').fromSpecStalk (genericPoint (Spec A')) ≫ Spec.map φ = t := by
  let x := t (closedPoint K)
  obtain ⟨Y, _, h, _, _, _, hx, hsep⟩ := exists_isIntegralHom_isNormal_isSepClosed_functionField x
  -- `t` lifts to the generic point of `Y`
  obtain ⟨τ, hτ, hτg⟩ : ∃ τ : Spec (.of K) ⟶ Y, τ ≫ h = t ∧ τ (closedPoint K) = genericPoint Y := by
    obtain ⟨e, he⟩ := exists_comp_fromSpecResidueField_eq t ((t.apply_eq_imagePoint (closedPoint K)).symm.trans hx.symm)
    let _ : Algebra ((Spec A).residueField (h (genericPoint Y))) (Y.residueField (genericPoint Y)) :=
      (h.residueFieldMap (genericPoint Y)).hom.toAlgebra
    let _ : Algebra ((Spec A).residueField (h (genericPoint Y))) K := e.hom.toAlgebra
    let σ : Y.residueField (genericPoint Y) →ₐ[(Spec A).residueField (h (genericPoint Y))] K := IsSepClosed.lift
    have hσ : h.residueFieldMap (genericPoint Y) ≫ CommRingCat.ofHom σ.toRingHom = e :=
      CommRingCat.hom_ext (RingHom.ext fun c ↦ σ.commutes c)
    refine ⟨Spec.map (CommRingCat.ofHom σ.toRingHom) ≫ Y.fromSpecResidueField (genericPoint Y), ?_, ?_⟩
    · rw [Category.assoc, ← Scheme.Hom.SpecMap_residueFieldMap_fromSpecResidueField, ← Category.assoc, ← Spec.map_comp, hσ, he]
    · rw [Scheme.Hom.comp_apply]
      exact Scheme.fromSpecResidueField_apply _ _
  -- a point over the closed point
  obtain ⟨y₀, hy₀⟩ : ∃ y₀ : Y, h y₀ = closedPoint A := by
    have h₁ : IsClosed (Set.range h) := h.isClosedMap.isClosed_range
    exact (specializes_closedPoint (R := A) (h (genericPoint Y))).mem_closed h₁ ⟨_, rfl⟩
  let A' := Y.presheaf.stalk y₀
  have hic : IsIntegrallyClosed A' := IsNormal.stalk_normal y₀
  obtain ⟨hA, hk⟩ := normal_local_domain_sepClosed_fractionField_isStrictlyHenselian A' Y.functionField
  have hA' : IsStrictlyHenselian A' := (isStrictlyHenselian_iff A').2 ⟨hA, hk⟩
  have hnor : IsNormal (Spec A') := isNormal_spec_of_isIntegrallyClosed (A' : Type u)
  have hfs : IsSepClosed (Spec A').functionField := IsSepClosed.of_ringEquiv'
    (IsLocalization.algEquiv (nonZeroDivisors A') Y.functionField (Spec A').functionField).toRingEquiv
  let φ : A ⟶ A' := Spec.preimage (Y.fromSpecStalk y₀ ≫ h)
  have hφ : Spec.map φ = Y.fromSpecStalk y₀ ≫ h := Spec.map_preimage _
  have hφl : IsLocalHom φ.hom := by
    rw [isLocalHom_iff_comap_closedPoint]
    have h₁ : Spec.map φ (closedPoint A') = closedPoint A := by
      rw [hφ, Scheme.Hom.comp_apply]
      exact (congrArg h (Y.fromSpecStalk_closedPoint (x := y₀))).trans hy₀
    exact h₁
  obtain ⟨u₁, hu₁⟩ := exists_comp_fromSpecStalk_eq τ hτg
  let τ' : Spec (.of K) ⟶ Spec A' := u₁ ≫ Spec.map (Y.presheaf.stalkSpecializes (genericPoint_specializes y₀))
  have hτ' : τ' ≫ Y.fromSpecStalk y₀ = τ := by
    rw [Category.assoc, Scheme.SpecMap_stalkSpecializes_fromSpecStalk, hu₁]
  have hτ'g : τ' (closedPoint K) = genericPoint (Spec A') := by
    refine (Y.fromSpecStalk y₀).injective ?_
    have h₁ : Y.fromSpecStalk y₀ (τ' (closedPoint K)) = genericPoint Y := by
      rw [← Scheme.Hom.comp_apply, hτ', hτg]
    have h₂ : Y.fromSpecStalk y₀ (genericPoint (Spec A')) ⤳ genericPoint Y := by
      rw [← h₁]
      exact (genericPoint_specializes (τ' (closedPoint K))).map (Y.fromSpecStalk y₀).continuous
    rw [h₁]
    exact (genericPoint_specializes _).antisymm h₂ |>.eq
  obtain ⟨u, hu⟩ := exists_comp_fromSpecStalk_eq τ' hτ'g
  refine ⟨A', hA', inferInstance, hnor, hfs, φ, hφl, u, ?_⟩
  rw [← Category.assoc, hu, hφ, ← Category.assoc, hτ', hτ]

end Points

section Main

variable {X S : Scheme.{u}} {f : X ⟶ S} {F : Sheaf X.smallEtaleTopology (Type u)}

/-- **XIII 1.14 in degree `0`, for sheaves of sets.** Let `F` be a locally constant sheaf of sets on `X`, such that `(F, f)` is
cohomologically proper in dimension `≤ 0`, and let `f` be universally locally `0`-acyclic. Let `T = Spec A ⟶ S` with `A` strictly
henselian, and `t : Spec K ⟶ T` with `K` separably closed. Then `F` has the same sections on `X ×_S T` and on `X ×_S Spec K`.

SGA: `T` is the strict localization of `S` at `s̄₂`, `t` is a specialization `s̄₁ → s̄₂`, and the specialization morphism
`(f_* F)_{s̄₂} ⟶ (f_* F)_{s̄₁}` is bijective. Here the two stalks are replaced by the sections on `X ×_S T` and on the geometric
fibre, which are the same as the stalks. SGA assumes that `f` is locally `0`-acyclic; the acyclicity is used after changes of base. -/
theorem restrictsBijectively_specialization (hF : Scheme.IsLocallyConstantSheaf F) (hfF : IsCohomologicallyProperLEZero (𝟙 S) f F)
    (hf : f.IsUniversallyLocallyZeroAcyclic) {A : CommRingCat.{u}} [IsStrictlyHenselian A] {a : Spec A ⟶ S} {K : Type u} [Field K]
    [IsSepClosed K] {t : Spec (.of K) ⟶ Spec A} {XA XK : Scheme.{u}} {gA : XA ⟶ X} {fA : XA ⟶ Spec A} (hA : IsPullback gA fA f a)
    {m : XK ⟶ XA} {fK : XK ⟶ Spec (.of K)} (hK : IsPullback m fK fA t) : RestrictsBijectively m ((etalePullback gA).obj F) := by
  obtain ⟨A', _, _, _, _, φ, _, u, hu⟩ := exists_normal_strictlyHenselian t
  have hid {Z : Scheme.{u}} (z : Z ⟶ Spec A) : IsPullback z (𝟙 Z) (𝟙 (Spec A)) z := IsPullback.of_vert_isIso ⟨by simp⟩
  let G := (etalePullback gA).obj F
  have hG : Scheme.IsLocallyConstantSheaf G := hF.etalePullback gA
  have hfA : IsCohomologicallyProperLEZero (𝟙 (Spec A)) fA G := hfF.baseChange
    (IsPullback.of_vert_isIso ⟨by simp⟩ : IsPullback a (𝟙 _) (𝟙 S) a) hA
  -- the base change to `A'`
  let XA' := pullback fA (Spec.map φ)
  let b : XA' ⟶ XA := pullback.fst fA (Spec.map φ)
  let fA' : XA' ⟶ Spec A' := pullback.snd fA (Spec.map φ)
  have hb : IsPullback b fA' fA (Spec.map φ) := IsPullback.of_hasPullback fA (Spec.map φ)
  have h₁ : RestrictsBijectively b G := hfA.restrictsBijectively_of_isLocalHom hb
  have hfA' : IsCohomologicallyProperLEZero (𝟙 (Spec A')) fA' ((etalePullback b).obj G) := hfA.baseChange (hid (Spec.map φ)) hb
  have hacyc : fA'.IsLocallyZeroAcyclic := hf _ _ _ (hb.paste_horiz hA)
  -- the generic fibre
  let η := (Spec A').fromSpecStalk (genericPoint (Spec A'))
  let Xη := pullback fA' η
  let j : Xη ⟶ XA' := pullback.fst fA' η
  let fη : Xη ⟶ Spec (Spec A').functionField := pullback.snd fA' η
  have hj : IsPullback j fη fA' η := IsPullback.of_hasPullback fA' η
  have hjqc : QuasiCompact j := MorphismProperty.pullback_fst (P := @QuasiCompact) fA' η inferInstance
  have h₂ : RestrictsBijectively j ((etalePullback b).obj G) := restrictsBijectively_generic hacyc hj (hG.etalePullback b)
  have hfη : IsCohomologicallyProperLEZero (𝟙 (Spec (Spec A').functionField)) fη ((etalePullback j).obj ((etalePullback b).obj G)) :=
    hfA'.baseChange (IsPullback.of_vert_isIso ⟨by simp⟩ : IsPullback η (𝟙 _) (𝟙 (Spec A')) η) hj
  -- the geometric fibre
  have hKs := isStrictlyHenselian_of_isSepClosed K
  have hηs : IsStrictlyHenselian (Spec A').functionField := isStrictlyHenselian_of_isSepClosed (Spec A').functionField
  let ψ : (Spec A').functionField ⟶ .of K := Spec.preimage u
  have hψ : Spec.map ψ = u := Spec.map_preimage u
  have hψl : IsLocalHom ψ.hom := ⟨fun c hc ↦ by
    by_contra hn
    have h0 : c = 0 := by
      by_contra hne
      exact hn (isUnit_iff_ne_zero.2 hne)
    rw [h0, map_zero] at hc
    exact not_isUnit_zero hc⟩
  have hbj : IsPullback (j ≫ b) fη fA (η ≫ Spec.map φ) := hj.paste_horiz hb
  let c : XK ⟶ Xη := hbj.lift m (fK ≫ u) (by rw [hK.w, Category.assoc, ← hu])
  have hc₁ : c ≫ j ≫ b = m := hbj.lift_fst _ _ _
  have hc₂ : c ≫ fη = fK ≫ u := hbj.lift_snd _ _ _
  have hc : IsPullback c fK fη (Spec.map ψ) := by
    refine IsPullback.of_right (h₁₂ := j ≫ b) (h₂₂ := η ≫ Spec.map φ) (v₁₃ := fA) ?_ (by rw [hc₂, hψ]) hbj
    rw [hc₁, hψ, hu]
    exact hK
  have h₃ : RestrictsBijectively c ((etalePullback j).obj ((etalePullback b).obj G)) := hfη.restrictsBijectively_of_isLocalHom hc
  have h₄ : RestrictsBijectively (c ≫ j) ((etalePullback b).obj G) := h₂.comp_iff_left.2 h₃
  have h₅ : RestrictsBijectively ((c ≫ j) ≫ b) G := h₁.comp_iff_left.2 h₄
  exact h₅.of_eq (by rw [Category.assoc, hc₁])

/-- The sections of `F` on two geometric fibres over a strictly henselian `T` are the same, by way of the sections on `X ×_S T`. In
particular the special geometric fibre and any other geometric fibre have the same number of sections. -/
theorem nonempty_sections_equiv (hF : Scheme.IsLocallyConstantSheaf F) (hfF : IsCohomologicallyProperLEZero (𝟙 S) f F)
    (hf : f.IsUniversallyLocallyZeroAcyclic) {A : CommRingCat.{u}} [IsStrictlyHenselian A] {a : Spec A ⟶ S} {K₁ K₂ : Type u} [Field K₁]
    [IsSepClosed K₁] [Field K₂] [IsSepClosed K₂] {t₁ : Spec (.of K₁) ⟶ Spec A} {t₂ : Spec (.of K₂) ⟶ Spec A} {XA X₁ X₂ : Scheme.{u}}
    {gA : XA ⟶ X} {fA : XA ⟶ Spec A} (hA : IsPullback gA fA f a) {m₁ : X₁ ⟶ XA} {f₁ : X₁ ⟶ Spec (.of K₁)} (h₁ : IsPullback m₁ f₁ fA t₁)
    {m₂ : X₂ ⟶ XA} {f₂ : X₂ ⟶ Spec (.of K₂)} (h₂ : IsPullback m₂ f₂ fA t₂) :
    Nonempty (((etalePullback m₁).obj ((etalePullback gA).obj F)).obj.obj (op (Scheme.Etale.top X₁)) ≃
      ((etalePullback m₂).obj ((etalePullback gA).obj F)).obj.obj (op (Scheme.Etale.top X₂))) :=
  ⟨(Equiv.ofBijective _ (restrictsBijectively_specialization hF hfF hf hA h₁)).symm.trans
    (Equiv.ofBijective _ (restrictsBijectively_specialization hF hfF hf hA h₂))⟩

end Main

end SGA.SGA1.ExposeXIII
