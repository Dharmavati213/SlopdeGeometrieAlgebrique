/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeI.NormalCoveringsEquivalence
import SGA.SGA1.ExposeV.ExactFunctors
import SGA.SGA1.ExposeV.NormalBaseScheme

/-!
# SGA 1, I.10.3 for étale coverings that are not connected

Let `Y` be a normal integral scheme with function field `K`. I.10.3 is about connected étale coverings of
`Y` and extensions `L` of `K` unramified over `Y` (`connectedEtaleCoveringEquivalence`). Here we treat all
étale coverings. They correspond to the `K`-algebras which SGA calls unramified over `Y`: the finite
products of fields `Lᵢ`, finite over `K`, such that the normalization of `Y` in each `Lᵢ` is unramified
over `Y`.

The functor is `X ↦ X ×_Y Spec K = Spec R(X)`. It is fully faithful, and its image is the category of the
disjoint unions of the `Spec Lᵢ` (`etaleCoveringEquivalence`).
-/

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry PreGaloisCategory

noncomputable section

namespace SGA.SGA1.ExposeV

open ExposeI

section GenericFibre

variable {X S : Scheme.{u}} [IsIntegral S] [IsNormal S] [IsIntegral X] (f : X ⟶ S) [IsFinite f]
  [Etale f] [IsDominant f]

omit [IsNormal S] in
/-- I.10.3: the generic fibre of a connected étale covering `X` of `S` is the spectrum of the function
field of `X`. -/
theorem isPullback_functionField :
    IsPullback (X.fromSpecStalk (genericPoint X)) (Spec.map (functionFieldMap f)) f
      (S.fromSpecStalk (genericPoint S)) := by
  let j := S.fromSpecStalk (genericPoint S)
  let P := pullback f j
  let a : P ⟶ X := pullback.fst f j
  have hmono : Mono a := inferInstance
  have hconn : ConnectedSpace P := connectedSpace_pullback_fromSpecStalk_genericPoint f
  have hsub : Subsingleton (Spec S.functionField) :=
    inferInstanceAs (Subsingleton (PrimeSpectrum S.functionField))
  -- the generic fibre is the spectrum of a local ring, with one point
  have hfin : IsFinite (pullback.snd f j) := inferInstance
  have haff : IsAffine P := isAffine_of_isAffineHom (pullback.snd f j)
  have hdisc : DiscreteTopology P := by
    have h := (pullback.snd f j).isDiscrete_preimage_singleton
      (IsLocalRing.closedPoint S.functionField)
    have huniv : (pullback.snd f j) ⁻¹' {IsLocalRing.closedPoint S.functionField} = Set.univ :=
      Set.eq_univ_of_forall fun _ ↦ hsub.elim _ _
    exact isDiscrete_univ_iff.1 ((congrArg _root_.IsDiscrete huniv).mp h)
  have hP : Subsingleton P := PreconnectedSpace.trivial_of_discrete
  let R := Γ(P, ⊤)
  have hR : Subsingleton (PrimeSpectrum R) := by
    have : Subsingleton (Spec R) := P.isoSpec.inv.homeomorph.toEquiv.subsingleton
    exact this
  have hRne : Nonempty (PrimeSpectrum R) := by
    have : Nonempty (Spec R) := P.isoSpec.hom.homeomorph.toEquiv.nonempty_congr.1 inferInstance
    exact this
  have : IsLocalRing R := by
    obtain ⟨q⟩ := hRne
    have hne : Nontrivial R := PrimeSpectrum.nontrivial q
    refine IsLocalRing.of_unique_max_ideal ?_
    obtain ⟨m, hm⟩ := Ideal.exists_maximal R
    refine ⟨m, hm, fun m' hm' ↦ ?_⟩
    exact congrArg PrimeSpectrum.asIdeal
      (Subsingleton.elim (⟨m', hm'.isPrime⟩ : PrimeSpectrum R) ⟨m, hm.isPrime⟩)
  -- its point goes to the generic point of `X`
  have hpt (p : P) : a p = genericPoint X := by
    have hξ : genericPoint X ∈ Set.range a := by
      rw [Scheme.Pullback.range_fst]
      exact ⟨IsLocalRing.closedPoint S.functionField,
        Scheme.fromSpecStalk_closedPoint.trans (map_genericPoint_of_isDominant f).symm⟩
    obtain ⟨q, hq⟩ := hξ
    rw [Subsingleton.elim p q, hq]
  let m : Spec R ⟶ X := P.isoSpec.inv ≫ a
  have hm : m (IsLocalRing.closedPoint R) = genericPoint X := hpt _
  let r : Spec R ⟶ Spec (X.presheaf.stalk (genericPoint X)) :=
    Spec.map (Scheme.stalkClosedPointTo m) ≫
      Spec.map (X.presheaf.stalkSpecializes (specializes_of_eq hm))
  have hr : r ≫ X.fromSpecStalk (genericPoint X) = m := by
    rw [Category.assoc, Scheme.SpecMap_stalkSpecializes_fromSpecStalk,
      Scheme.Spec_stalkClosedPointTo_fromSpecStalk]
  have hw : X.fromSpecStalk (genericPoint X) ≫ f = Spec.map (functionFieldMap f) ≫ j :=
    (SpecMap_functionFieldMap_fromSpecStalk f).symm
  let l : Spec X.functionField ⟶ P := pullback.lift _ _ hw
  have hl : l ≫ a = X.fromSpecStalk (genericPoint X) := pullback.lift_fst _ _ _
  let r' : P ⟶ Spec X.functionField := P.isoSpec.hom ≫ r
  have hr' : r' ≫ X.fromSpecStalk (genericPoint X) = a := by
    change (P.isoSpec.hom ≫ r) ≫ _ = a
    rw [Category.assoc, hr, Iso.hom_inv_id_assoc]
  let e : Spec X.functionField ≅ P :=
    { hom := l
      inv := r'
      hom_inv_id := by
        rw [← cancel_mono (X.fromSpecStalk (genericPoint X)), Category.assoc, hr', hl,
          Category.id_comp]
      inv_hom_id := by
        rw [← cancel_mono a, Category.assoc, hl, hr', Category.id_comp] }
  exact IsPullback.of_iso_pullback ⟨hw⟩ e hl (pullback.lift_snd _ _ _)

end GenericFibre

section Equivalence

variable (Y : Scheme.{u}) [IsIntegral Y] [IsNormal Y]

/-- The functor `X ↦ X ×_Y Spec K` from étale coverings of `Y` to étale coverings of `Spec K`. -/
abbrev genericFibreFunctor : FEt Y ⥤ FEt (Spec Y.functionField) :=
  FEt.pullback (Y.fromSpecStalk (genericPoint Y))

/-- A geometric point of `Spec K`. -/
abbrev genericGeometricPoint :
    Spec (.of (AlgebraicClosure Y.functionField)) ⟶ Spec Y.functionField :=
  Spec.map (CommRingCat.ofHom (algebraMap Y.functionField (AlgebraicClosure Y.functionField)))

instance : FiberFunctor (genericFibreFunctor Y ⋙ FEt.fiber _ (genericGeometricPoint Y)) :=
  fiberFunctor_of_iso (FEt.pullbackFiberIso _ _ (genericGeometricPoint Y)).symm

/-- I.10.3, morphisms: the functor `X ↦ X ×_Y Spec K` is fully faithful on étale coverings (connected or
not). -/
theorem full_and_faithful_genericFibreFunctor :
    (genericFibreFunctor Y).Full ∧ (genericFibreFunctor Y).Faithful := by
  have h : PreservesIsConnected (genericFibreFunctor Y) :=
    ⟨fun {X} _ ↦ FEt.isConnected_pullback_fromSpecStalk_genericPoint X⟩
  exact ((surjective_autWhiskerLeft_tfae (genericFibreFunctor Y)
    (FEt.fiber _ (genericGeometricPoint Y))).out 2 3).1 h

instance : PreservesFiniteCoproducts (genericFibreFunctor Y) where
  preserves n := by
    let F := FEt.fiber _ (genericGeometricPoint Y)
    have : PreservesColimitsOfShape (Discrete (Fin n)) (genericFibreFunctor Y ⋙ F) := inferInstance
    have : ReflectsColimitsOfShape (Discrete (Fin n)) F :=
      reflectsColimitsOfShape_of_reflectsIsomorphisms
    exact preservesColimitsOfShape_of_reflects_of_preserves (genericFibreFunctor Y) F

/-- The spectrum of a finite separable field extension is finite and étale. -/
lemma finiteEtaleHom_SpecMap_algebraMap (K L : Type u) [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L] [Algebra.IsSeparable K L] :
    finiteEtaleHom (Spec.map (CommRingCat.ofHom (algebraMap K L))) := by
  have : Algebra.FormallyEtale K L := .of_isSeparable _ _
  have : Algebra.FinitePresentation K L := Algebra.FinitePresentation.of_finiteType.1 inferInstance
  have : Algebra.Etale K L := { }
  refine ⟨?_, ?_⟩
  · rw [IsFinite.SpecMap_iff]
    exact RingHom.finite_algebraMap.mpr inferInstance
  · rw [HasRingHomProperty.Spec_iff (P := @Etale)]
    exact RingHom.etale_algebraMap.mpr inferInstance

variable {Y} in
/-- The spectrum of a finite separable extension of `K`, as an étale covering of `Spec K`. -/
def fieldCovering (L : Type u) [Field L] [Algebra Y.functionField L]
    [FiniteDimensional Y.functionField L] [Algebra.IsSeparable Y.functionField L] :
    FEt (Spec Y.functionField) :=
  MorphismProperty.Over.mk ⊤ (Spec.map (CommRingCat.ofHom (algebraMap Y.functionField L)))
    (finiteEtaleHom_SpecMap_algebraMap Y.functionField L)

omit [IsNormal Y] in
variable {Y} in
/-- Isomorphic extensions have isomorphic spectra. -/
lemma nonempty_fieldCovering_iso (L L' : Type u) [Field L] [Field L'] [Algebra Y.functionField L]
    [Algebra Y.functionField L'] [FiniteDimensional Y.functionField L]
    [FiniteDimensional Y.functionField L'] [Algebra.IsSeparable Y.functionField L]
    [Algebra.IsSeparable Y.functionField L'] (e : L ≃ₐ[Y.functionField] L') :
    Nonempty (fieldCovering (Y := Y) L ≅ fieldCovering L') := by
  let i : Spec (.of L) ≅ Spec (.of L') := Scheme.Spec.mapIso e.symm.toRingEquiv.toCommRingCatIso.op
  refine ⟨MorphismProperty.Over.isoMk i ?_⟩
  have h : CommRingCat.ofHom (algebraMap Y.functionField L') ≫ e.symm.toRingEquiv.toCommRingCatIso.hom =
      CommRingCat.ofHom (algebraMap Y.functionField L) := by
    ext x
    exact e.symm.commutes x
  exact (Spec.map_comp _ _).symm.trans (congrArg Spec.map h)

omit [IsNormal Y] in
variable {Y} in
/-- The generic fibre of a connected étale covering is the spectrum of its function field. -/
theorem nonempty_genericFibre_iso {Z : Scheme.{u}} (f : Z ⟶ Y) [IsIntegral Z] [IsFinite f] [Etale f]
    [IsDominant f] [Algebra Y.functionField Z.functionField]
    [FiniteDimensional Y.functionField Z.functionField]
    [Algebra.IsSeparable Y.functionField Z.functionField]
    (h : CommRingCat.ofHom (algebraMap Y.functionField Z.functionField) = functionFieldMap f) :
    Nonempty ((genericFibreFunctor Y).obj (MorphismProperty.Over.mk ⊤ f ⟨‹_›, ‹_›⟩) ≅
      fieldCovering Z.functionField) := by
  have h' := isPullback_functionField f
  refine ⟨(MorphismProperty.Over.isoMk h'.isoPullback ?_).symm⟩
  exact h'.isoPullback_hom_snd.trans (congrArg Spec.map h.symm)

/-- I.10.3: the étale coverings of `Spec K` given by the `K`-algebras unramified over `Y`: the finite
disjoint unions of spectra of fields `Lᵢ`, finite over `K`, such that the normalization of `Y` in `Lᵢ` is
unramified over `Y`. -/
def unramifiedAlgebras : ObjectProperty (FEt (Spec Y.functionField)) := fun E ↦
  ∃ (ι : Type) (_ : Finite ι) (L : ι → Type u) (_ : ∀ i, Field (L i))
    (_ : ∀ i, Algebra Y.functionField (L i)) (_ : ∀ i, FiniteDimensional Y.functionField (L i))
    (_ : ∀ i, Algebra.IsSeparable Y.functionField (L i)), (∀ i, IsUnramifiedOverScheme Y (L i)) ∧
      Nonempty (E ≅ ∐ fun i ↦ fieldCovering (Y := Y) (L i))

/-- I.10.3, objects: an étale covering of `Spec K` is the generic fibre of an étale covering of `Y` if and
only if it is given by a `K`-algebra unramified over `Y`. -/
theorem mem_essImage_genericFibreFunctor_iff (E : FEt (Spec Y.functionField)) :
    (genericFibreFunctor Y).essImage E ↔ unramifiedAlgebras Y E := by
  constructor
  · rintro ⟨X, ⟨e⟩⟩
    obtain ⟨ι, _, X', e', hX'⟩ := has_decomp_connected_components' X
    let Z (i : ι) : Scheme.{u} := (X' i).left
    let f (i : ι) : Z i ⟶ Y := (X' i).hom
    have hint (i : ι) : ∃ (_ : IsIntegral (Z i)), IsDominant (f i) :=
      have := hX' i
      FEt.isIntegral_and_isDominant_of_isConnected (X' i)
    choose h1 h2 using hint
    have hfin (i : ι) : IsFinite (f i) := (X' i).prop.1
    have het (i : ι) : Etale (f i) := (X' i).prop.2
    let alg (i : ι) : Algebra Y.functionField (Z i).functionField := functionFieldAlgebra (f i)
    have hsep (i : ι) := finite_and_isSeparable_functionField (f i)
    refine ⟨ι, inferInstance, fun i ↦ (Z i).functionField, fun i ↦ inferInstance, alg,
      fun i ↦ (hsep i).1, fun i ↦ (hsep i).2, fun i ↦
        isUnramifiedOverScheme_functionField_of_isFinite_of_etale (f i), ?_⟩
    have hiso (i : ι) : Nonempty ((genericFibreFunctor Y).obj (X' i) ≅
        @fieldCovering Y _ (Z i).functionField _ (alg i) (hsep i).1 (hsep i).2) :=
      have := (hsep i).1
      have := (hsep i).2
      nonempty_genericFibre_iso (f i) rfl
    exact ⟨e.symm ≪≫ (genericFibreFunctor Y).mapIso e'.symm ≪≫
      (PreservesCoproduct.iso (genericFibreFunctor Y) X') ≪≫
      Sigma.mapIso fun i ↦ (hiso i).some⟩
  · rintro ⟨ι, _, L, _, _, _, _, hL, ⟨e⟩⟩
    let N (i : ι) : Scheme.{u} := (fromSpecFunctionFieldExtension Y (L i)).normalization
    let g (i : ι) : N i ⟶ Y := (fromSpecFunctionFieldExtension Y (L i)).fromNormalization
    have hg (i : ι) := (isUnramifiedOverScheme_iff_isFinite_and_etale Y (L i)).1 (hL i)
    let X (i : ι) : FEt Y := MorphismProperty.Over.mk ⊤ (g i) (hg i)
    have hiso (i : ι) : Nonempty ((genericFibreFunctor Y).obj (X i) ≅ fieldCovering (L i)) := by
      have : IsFinite (g i) := (hg i).1
      have : Etale (g i) := (hg i).2
      have : IsIntegral (N i) :=
        inferInstanceAs (IsIntegral (fromSpecFunctionFieldExtension Y (L i)).normalization)
      have hdom : IsDominant (g i) := isDominant_of_etale (g i)
      let := functionFieldAlgebra (g i)
      have hsep := finite_and_isSeparable_functionField (g i)
      have := hsep.1
      have := hsep.2
      obtain ⟨e₁⟩ := nonempty_genericFibre_iso (g i) rfl
      obtain ⟨e₂⟩ := nonempty_functionField_normalization_algEquiv Y (L i)
      obtain ⟨e₃⟩ := nonempty_fieldCovering_iso (N i).functionField (L i) e₂
      exact ⟨e₁ ≪≫ e₃⟩
    exact ⟨∐ X, ⟨PreservesCoproduct.iso (genericFibreFunctor Y) X ≪≫
      Sigma.mapIso (fun i ↦ (hiso i).some) ≪≫ e.symm⟩⟩

/-- I.10.3 for all étale coverings: for a normal integral scheme `Y` with function field `K`, the functor
`X ↦ X ×_Y Spec K` is an equivalence from the étale coverings of `Y` to the étale coverings of `Spec K`
given by the `K`-algebras unramified over `Y`. For connected coverings see
`connectedEtaleCoveringEquivalence`. -/
def etaleCoveringEquivalence : FEt Y ≌ (unramifiedAlgebras Y).FullSubcategory :=
  haveI := (full_and_faithful_genericFibreFunctor Y).1
  haveI := (full_and_faithful_genericFibreFunctor Y).2
  (genericFibreFunctor Y).toEssImage.asEquivalence.trans
    (ObjectProperty.fullSubcategoryCongr
      (funext fun E ↦ propext (mem_essImage_genericFibreFunctor_iff Y E)))

end Equivalence

end SGA.SGA1.ExposeV
