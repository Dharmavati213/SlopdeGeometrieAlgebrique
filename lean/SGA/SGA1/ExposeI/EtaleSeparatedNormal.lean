/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeI.NormalCoveringsScheme
import StacksFrontier.AlgebraicGeometry.Descent.Germs.EtaleQuasiFinite
import StacksFrontier.AlgebraicGeometry.Morphisms.Normalization.RelativeSmoothBaseChange

/-!
# SGA 1, Exposé I, 10.1: étale schemes over a normal scheme

Let `f : X ⟶ Y` be étale and separated (and quasi-compact: in Exposé I an étale morphism is of
finite type), with `Y` normal and integral.

* If `X` is connected, it is integral, its function field is a finite separable extension of that
  of `Y`, and `X` is an open subscheme of the normalization of `Y` in the function field of `X`
  (`exists_isOpenImmersion_normalization_functionField`).
* In general, `X` is a dense open subscheme of the normalization of `Y` in the generic fibre of `X`
  (`exists_isOpenImmersion_normalization_genericFibre`).

By Zariski's Main Theorem (mathlib) `X` is open in the normalization of `Y` in `X`. Since `X` is
normal, this is the normalization of `Y` in the function field of `X`
(`exists_iso_normalization_comp`).
-/

universe u

namespace SGA.SGA1.ExposeI

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

section Formal

variable {S X Y : Scheme.{u}} (k : S ⟶ X) (f : X ⟶ Y) [QuasiCompact k] [QuasiSeparated k]
  [IsIso k.fromNormalization]

include k in
/-- If `X` is integrally closed in `S`, two morphisms from `X` to a scheme affine over `Y` are
equal when they agree on `S`. -/
lemma eq_of_comp_eq_of_isIso_fromNormalization {T : Scheme.{u}} (t : T ⟶ Y) [IsAffineHom t]
    {a b : X ⟶ T} (ha : a ≫ t = f) (hb : b ≫ t = f) (h : k ≫ a = k ≫ b) : a = b := by
  let a' : X ⟶ pullback f t := pullback.lift (𝟙 X) a (by simp [ha])
  let b' : X ⟶ pullback f t := pullback.lift (𝟙 X) b (by simp [hb])
  have ha₁ : a' ≫ pullback.fst f t = 𝟙 X := pullback.lift_fst _ _ _
  have ha₂ : a' ≫ pullback.snd f t = a := pullback.lift_snd _ _ _
  have hb₁ : b' ≫ pullback.fst f t = 𝟙 X := pullback.lift_fst _ _ _
  have hb₂ : b' ≫ pullback.snd f t = b := pullback.lift_snd _ _ _
  have : IsAffineHom (pullback.fst f t) := MorphismProperty.of_isPullback (P := @IsAffineHom)
    (IsPullback.of_hasPullback f t).flip ‹_›
  have h' : k.fromNormalization ≫ a' = k.fromNormalization ≫ b' := by
    refine Scheme.Hom.normalization.hom_ext k _ _ (pullback.fst f t) ?_ ?_ ?_
    · rw [Scheme.Hom.toNormalization_fromNormalization_assoc,
        Scheme.Hom.toNormalization_fromNormalization_assoc]
      apply pullback.hom_ext
      · rw [Category.assoc, Category.assoc, ha₁, hb₁]
      · rw [Category.assoc, Category.assoc, ha₂, hb₂, h]
    · rw [Category.assoc, ha₁, Category.comp_id]
    · rw [Category.assoc, hb₁, Category.comp_id]
  rw [← ha₂, ← hb₂, (cancel_epi _).mp h']

/-- If `X` is integrally closed in `S`, the normalization of `Y` in `X` is the normalization of `Y`
in `S`. -/
theorem exists_iso_normalization_comp [QuasiCompact f] [QuasiSeparated f] :
    ∃ e : f.normalization ≅ (k ≫ f).normalization,
      e.hom ≫ (k ≫ f).fromNormalization = f.fromNormalization ∧
        k ≫ f.toNormalization ≫ e.hom = (k ≫ f).toNormalization := by
  let t := (k ≫ f).fromNormalization
  let l : S ⟶ pullback f t := pullback.lift k (k ≫ f).toNormalization
    (Scheme.Hom.toNormalization_fromNormalization _).symm
  have hl : k = l ≫ pullback.fst f t := (pullback.lift_fst _ _ _).symm
  let d := k.normalizationDesc l (pullback.fst f t) hl
  let σ : X ⟶ (k ≫ f).normalization := inv k.fromNormalization ≫ d ≫ pullback.snd f t
  have hσ : σ ≫ t = f := by
    simp only [σ, Category.assoc, ← pullback.condition]
    rw [← Category.assoc d, Scheme.Hom.normalizationDesc_comp, IsIso.inv_hom_id_assoc]
  have hkσ : k ≫ σ = (k ≫ f).toNormalization := by
    have h₁ : k ≫ inv k.fromNormalization = k.toNormalization := by
      rw [IsIso.comp_inv_eq, Scheme.Hom.toNormalization_fromNormalization]
    simp only [σ]
    rw [reassoc_of% h₁, ← Category.assoc, Scheme.Hom.toNormalization_normalizationDesc]
    exact pullback.lift_snd _ _ _
  let u := f.normalizationDesc σ t hσ.symm
  have hu : f.toNormalization ≫ u = σ := Scheme.Hom.toNormalization_normalizationDesc ..
  have hut : u ≫ t = f.fromNormalization := Scheme.Hom.normalizationDesc_comp ..
  let v := (k ≫ f).normalizationDesc (k ≫ f.toNormalization) f.fromNormalization
    (by rw [Category.assoc, Scheme.Hom.toNormalization_fromNormalization])
  have hv : (k ≫ f).toNormalization ≫ v = k ≫ f.toNormalization :=
    Scheme.Hom.toNormalization_normalizationDesc ..
  have hvt : v ≫ f.fromNormalization = t := Scheme.Hom.normalizationDesc_comp ..
  have hσv : σ ≫ v = f.toNormalization := by
    refine eq_of_comp_eq_of_isIso_fromNormalization k f f.fromNormalization ?_
      (Scheme.Hom.toNormalization_fromNormalization f) ?_
    · rw [Category.assoc, hvt, hσ]
    · rw [← Category.assoc, hkσ, hv]
  refine ⟨⟨u, v, ?_, ?_⟩, hut, ?_⟩
  · refine Scheme.Hom.normalization.hom_ext f _ _ f.fromNormalization ?_ ?_ (Category.id_comp _)
    · rw [← Category.assoc, hu, hσv, Category.comp_id]
    · rw [Category.assoc, hvt, hut]
  · refine Scheme.Hom.normalization.hom_ext (k ≫ f) _ _ t ?_ ?_ (Category.id_comp _)
    · rw [← Category.assoc, hv, Category.assoc, hu, hkσ, Category.comp_id]
    · rw [Category.assoc, hut, hvt]
  · rw [hu, hkσ]

/-- The open immersion of I.10.1, in general form: `X` is étale, separated and quasi-compact over
`Y`, and integrally closed in `S`. -/
theorem exists_isOpenImmersion_normalization_comp [Etale f] [IsSeparated f] [QuasiCompact f]
    {i : S ⟶ Y} [QuasiCompact i] [QuasiSeparated i] (hi : i = k ≫ f) :
    ∃ φ : X ⟶ i.normalization, IsOpenImmersion φ ∧
      φ ≫ i.fromNormalization = f ∧ k ≫ φ = i.toNormalization := by
  subst hi
  obtain ⟨e, he, hk⟩ := exists_iso_normalization_comp k f
  refine ⟨f.toNormalization ≫ e.hom, inferInstance, ?_, hk⟩
  rw [Category.assoc, he, Scheme.Hom.toNormalization_fromNormalization]

end Formal

section Normal

variable {X Y : Scheme.{u}}

/-- A normal integral scheme is integrally closed in its function field. -/
theorem isIso_fromNormalization_fromSpecStalk_genericPoint (X : Scheme.{u}) [IsIntegral X]
    [IsNormal X] : IsIso (X.fromSpecStalk (genericPoint X)).fromNormalization := by
  have h : X.fromSpecStalk (genericPoint X) = X.fromSpecStalk (genericPoint X) ≫ 𝟙 X :=
    (Category.comp_id _).symm
  have := normalizationDesc_isIso_of_finite_etale_connected (𝟙 X)
  obtain ⟨e, he, -⟩ := exists_normalization_iso_of_eq h (f := 𝟙 X)
    ((X.fromSpecStalk (genericPoint X) ≫ 𝟙 X).normalizationDesc (X.fromSpecStalk (genericPoint X))
      (𝟙 X) rfl) (Scheme.Hom.normalizationDesc_comp ..)
  rw [← he]
  infer_instance

/-- I.10.1, first part: a connected scheme which is étale and quasi-compact over a normal integral
scheme is integral. -/
theorem isIntegral_of_etale_of_connectedSpace (f : X ⟶ Y) [IsIntegral Y] [IsNormal Y] [Etale f]
    [QuasiCompact f] [ConnectedSpace X] : IsIntegral X := by
  have : IsNormal X := isNormal_of_etale f
  have : LocallyQuasiFinite f := (locallyQuasiFinite_of_etale f).2
  have hfin : (f ⁻¹' {genericPoint Y}).Finite := f.finite_preimage_singleton _
  obtain ⟨ι, Z, -, hZ, ⟨e⟩⟩ := (isNormal_iff_exists_iso_coproduct (X := X) (fun U _ ↦ by
    have hgen (η : genericPoints U) : (U.ι ≫ f) η.1 = genericPoint Y := by
      obtain ⟨z, hz, hfz⟩ := Flat.generalizingMap (U.ι ≫ f) (genericPoint_specializes
        ((U.ι ≫ f) η.1))
      rwa [← Stacks.AlgebraicGeometry.GenericPointGluing.eq_of_specializes_genericPoint η.2 hz]
    have : Finite (f ⁻¹' {genericPoint Y}) := hfin.to_subtype
    have : Finite (genericPoints U) := Finite.of_injective
      (fun η ↦ (⟨U.ι η.1, hgen η⟩ : f ⁻¹' {genericPoint Y}))
      fun a b hab ↦ Subtype.ext (Subtype.ext congr(($hab).1))
    exact (Finite.of_equiv (genericPoints U) genericPoints.equiv :
      Finite (irreducibleComponents U)))).mp ‹_›
  let C : Scheme.{u} := ∐ Z
  have : ConnectedSpace C :=
    (TopCat.homeoOfIso (Scheme.forgetToTop.mapIso e)).connectedSpace_iff.mp ‹ConnectedSpace X›
  have : ConnectedSpace (Σ i, Z i) :=
    (AlgebraicGeometry.sigmaMk Z).connectedSpace_iff.mpr ‹ConnectedSpace C›
  obtain ⟨⟨i, x⟩⟩ : Nonempty (Σ i, Z i) := inferInstance
  have hsub : Subsingleton ι := by
    suffices H : ∀ j, j = i from ⟨fun a b ↦ (H a).trans (H b).symm⟩
    intro j
    have := hZ j
    obtain ⟨y⟩ : Nonempty (Z j) := inferInstance
    obtain ⟨w, hw⟩ := (isConnected_univ (α := Σ i, Z i)).isPreconnected.subset_isClopen
      isClopen_range_sigmaMk ⟨⟨i, x⟩, Set.mem_univ _, x, rfl⟩ (Set.mem_univ ⟨j, y⟩)
    exact congrArg Sigma.fst hw.symm
  let : Unique ι := uniqueOfSubsingleton i
  have : IsIntegral (Z default) := hZ default
  exact IsIntegral.of_isIso (e ≪≫ coproductUniqueIso Z).inv

/-- I.10.1: let `f : X ⟶ Y` be étale, separated and quasi-compact, with `Y` normal and integral and
`X` connected. Then `X` is integral, its function field is a finite separable extension of the
function field of `Y`, and `X` is an open subscheme of the normalization of `Y` in the function
field of `X`. (In SGA the components of `X` are considered one by one, and "étale" includes
"of finite type"; "the normalization of `X` in `Kᵢ`" in the text is a misprint for "of `Y`".) -/
theorem exists_isOpenImmersion_normalization_functionField (f : X ⟶ Y) [IsIntegral Y] [IsNormal Y]
    [Etale f] [IsSeparated f] [QuasiCompact f] [ConnectedSpace X] :
    ∃ (_ : IsIntegral X) (_ : IsDominant f),
      letI := functionFieldAlgebra f
      Module.Finite Y.functionField X.functionField ∧
      Algebra.IsSeparable Y.functionField X.functionField ∧
      ∃ φ : X ⟶ (fromSpecFunctionFieldExtension Y X.functionField).normalization,
        IsOpenImmersion φ ∧
        φ ≫ (fromSpecFunctionFieldExtension Y X.functionField).fromNormalization = f ∧
        X.fromSpecStalk (genericPoint X) ≫ φ =
          (fromSpecFunctionFieldExtension Y X.functionField).toNormalization := by
  have : IsIntegral X := isIntegral_of_etale_of_connectedSpace f
  have : IsDominant f := isDominant_of_etale f
  have : IsNormal X := isNormal_of_etale f
  let := functionFieldAlgebra f
  have := isIso_fromNormalization_fromSpecStalk_genericPoint X
  obtain ⟨h₁, h₂⟩ := finite_and_isSeparable_functionField f
  exact ⟨inferInstance, inferInstance, h₁, h₂, exists_isOpenImmersion_normalization_comp _ f
    (fromSpecFunctionFieldExtension_functionField f)⟩

/-- I.10.1, last part: let `f : X ⟶ Y` be étale, separated and quasi-compact, with `Y` normal and
integral. Then `X` is a dense open subscheme of the normalization of `Y` in the generic fibre
`X_K` of `X`. SGA writes "in `R(X)`": `X_K` is the spectrum of the ring `R(X)` of rational
functions. -/
theorem exists_isOpenImmersion_normalization_genericFibre (f : X ⟶ Y) [IsIntegral Y] [IsNormal Y]
    [Etale f] [IsSeparated f] [QuasiCompact f] :
    letI k := pullback.fst f (Y.fromSpecStalk (genericPoint Y))
    ∃ φ : X ⟶ (k ≫ f).normalization, IsOpenImmersion φ ∧ IsDominant φ ∧
      φ ≫ (k ≫ f).fromNormalization = f ∧ k ≫ φ = (k ≫ f).toNormalization := by
  let g := Y.fromSpecStalk (genericPoint Y)
  let k := pullback.fst f g
  have hiso : IsIso g.fromNormalization :=
    isIso_fromNormalization_fromSpecStalk_genericPoint Y
  have hk : IsIso k.fromNormalization :=
    MorphismProperty.of_isPullback (P := .isomorphisms Scheme)
      (isPullback_normalizationMap_of_smooth g f (IsPullback.of_hasPullback f g).flip) hiso
  obtain ⟨φ, h₁, h₂, h₃⟩ := exists_isOpenImmersion_normalization_comp k f (i := k ≫ f) rfl
  refine ⟨φ, h₁, ?_, h₂, h₃⟩
  have : IsDominant (k ≫ φ) := by
    rw [h₃]
    infer_instance
  exact IsDominant.of_comp k φ

end Normal

end SGA.SGA1.ExposeI
