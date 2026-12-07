/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.Cohomology.Coherent
import SGA.SGA2.ExposeXII.UniversalGraded
import StacksFrontier.AlgebraicGeometry.FlatBaseChangeCohomology.Derived.FlatBaseChange

/-!
# SGA 2, Exposé XII, 5.11 2°: the finiteness condition over a field

Let `g : U → X` be a morphism over `S` and `F` a quasi-coherent module on `U`. The condition of 5.10 says that the direct images
of `F` are coherent after every change of base.

* `rightDerivedPushforwardFlatIso`: direct images commute with flat change of base.
* `universallyCoherentImage_iff_isCoherent`: over a field it is enough that the direct image of `F` itself is coherent.
* `exists_fibres_isCoherent_and_not_isCoherent`: over a discrete valuation ring it is not enough that the condition holds on the
  fibres.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry TopologicalSpace AlgebraicGeometry.CohomologyAux

attribute [local instance] HasDerivedCategory.standard

namespace SGA.SGA2.ExposeXII

section Flat

/-- Direct images of quasi-coherent modules commute with flat change of base (EGA III 1.4.15). -/
def rightDerivedPushforwardFlatIso {U X U' X' : Scheme.{u}} {c : U' ⟶ U} {g' : U' ⟶ X'} {g : U ⟶ X} {b : X' ⟶ X}
    (H : IsPullback c g' g b) [Flat b] [QuasiCompact g] [QuasiSeparated g] (F : U.Modules) [F.IsQuasicoherent] (n : ℕ) :
    (Scheme.Modules.pullback b).obj (((Scheme.Modules.pushforward g).rightDerived n).obj F) ≅
      ((Scheme.Modules.pushforward g').rightDerived n).obj ((Scheme.Modules.pullback c).obj F) :=
  (Scheme.Modules.pullback b).mapIso ((Stacks.DerivedIndexing.rightDerivedIso (Scheme.Modules.pushforward g) n).app F) ≪≫
    Stacks.AlgebraicGeometry.FlatBaseChangeDerived.higherBaseChangeIso H F (n : ℤ) ≪≫
      ((Stacks.DerivedIndexing.rightDerivedIso (Scheme.Modules.pushforward g') n).app
        ((Scheme.Modules.pullback c).obj F)).symm

end Flat

section Field

variable {U X S : Scheme.{u}} (g : U ⟶ X) (f : X ⟶ S) (F : U.Modules) (n : ℕ)

/-- The square of `U' → U` and `X' → X` is cartesian. -/
theorem isPullback_baseChangeMap {T : Scheme.{u}} (s : T ⟶ S) :
    IsPullback (pullback.fst (g ≫ f) s) (baseChangeMap g f s) g (pullback.fst f s) := by
  refine IsPullback.of_bot ?_ ?_ (IsPullback.of_hasPullback f s)
  · rw [pullback.lift_snd]
    exact IsPullback.of_hasPullback (g ≫ f) s
  · exact (pullback.lift_fst _ _ _).symm

/-- After a flat change of base, `Rⁿg'_*F'` is coherent if `Rⁿg_*F` is. -/
theorem isCoherent_rightDerived_baseChange_of_flat [QuasiCompact g] [QuasiSeparated g] [F.IsQuasicoherent]
    [LocallyOfFiniteType f] {T : Scheme.{u}} [IsLocallyNoetherian T] (s : T ⟶ S) [Flat s]
    (h : SheafOfModules.IsCoherent (((Scheme.Modules.pushforward g).rightDerived n).obj F)) :
    SheafOfModules.IsCoherent
      (((Scheme.Modules.pushforward (baseChangeMap g f s)).rightDerived n).obj (baseChangeModule g f F s)) := by
  have : IsLocallyNoetherian (pullback f s) := LocallyOfFiniteType.isLocallyNoetherian (pullback.snd f s)
  have := isCoherent_pullback (pullback.fst f s) (((Scheme.Modules.pushforward g).rightDerived n).obj F)
  exact Stacks.AlgebraicGeometry.CoherentDevissage.isCoherent_of_iso (R := (pullback f s).ringCatSheaf)
    (rightDerivedPushforwardFlatIso (isPullback_baseChangeMap g f s) F n).symm

/-- **XII.5.11 2°**, over a field: let `X` be locally of finite type over a field `k`, `g : U → X` quasi-compact and
quasi-separated and `F` a quasi-coherent module on `U`. Then `Rⁿg'_*F'` is coherent after every change of base `S' → Spec k`
if and only if `Rⁿg_*F` is coherent. Here `S'` is affine and noetherian.

In SGA `g` is an open immersion and `X` is proper over `k`; this is not needed. -/
theorem universallyCoherentImage_iff_isCoherent (k : Type u) [Field k] (f : X ⟶ Spec (.of k)) [LocallyOfFiniteType f]
    [QuasiCompact g] [QuasiSeparated g] [F.IsQuasicoherent] :
    UniversallyCoherentImage g f F n ↔
      SheafOfModules.IsCoherent (((Scheme.Modules.pushforward g).rightDerived n).obj F) := by
  refine ⟨fun h ↦ ?_, fun h A _ s ↦ ?_⟩
  · have h1 := (isCoherent_rightDerived_iff_of_isPullback g f F (𝟙 (Spec (.of k)))
      (a := 𝟙 U) (b := g ≫ f) (c := 𝟙 X) (d := f) (k := g) (IsPullback.of_vert_isIso ⟨by simp⟩).flip
      (IsPullback.of_vert_isIso ⟨by simp⟩).flip (by simp) rfl n).2 (h (.of k) (𝟙 _))
    have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
    exact Stacks.AlgebraicGeometry.CoherentDevissage.isCoherent_of_iso (R := X.ringCatSheaf)
      (((Scheme.Modules.pushforward g).rightDerived n).mapIso ((Scheme.Modules.pullbackId U).app F).symm)
  · obtain ⟨φ, rfl⟩ := Spec.map_surjective s
    have : Flat (Spec.map φ) := by
      rw [Flat.SpecMap_iff]
      algebraize [φ.hom]
      exact (inferInstance : Module.Flat k A)
    exact isCoherent_rightDerived_baseChange_of_flat g f F n _ h

end Field

section Example

/-- An open immersion into a scheme with one point has coherent direct images. -/
theorem isCoherent_rightDerived_of_isField {P Q : Scheme.{u}} [IsLocallyNoetherian Q] [Subsingleton Q] (k : P ⟶ Q)
    [IsOpenImmersion k] (F : P.Modules) (hF : SheafOfModules.IsCoherent F) (n : ℕ) :
    SheafOfModules.IsCoherent (((Scheme.Modules.pushforward k).rightDerived n).obj F) := by
  have : IsClosedImmersion k := by
    refine IsClosedImmersion.of_isPreimmersion k ?_
    rcases (Set.range k).eq_empty_or_nonempty with h | ⟨x, hx⟩
    · rw [h]
      exact isClosed_empty
    · rw [show Set.range k = Set.univ from Set.eq_univ_of_forall fun y ↦ Subsingleton.elim x y ▸ hx]
      exact isClosed_univ
  have := AlgebraicGeometry.ProperCoherenceWitness.higherDirectImageIsCoherent P Q k inferInstance inferInstance F hF n
  exact Stacks.AlgebraicGeometry.CoherentDevissage.isCoherent_of_iso (R := Q.ringCatSheaf)
    ((Stacks.DerivedIndexing.rightDerivedIso (Scheme.Modules.pushforward k) n).app F)

/-- If `X` is affine, and if the function `a` lies in all maximal ideals and is not nilpotent, the direct image of the structure
sheaf of `D(a)` is not coherent. -/
theorem not_isCoherent_pushforward_unit_basicOpen {X : Scheme.{u}} [IsAffine X] (a : Γ(X, ⊤))
    (ha : a ∈ Ideal.jacobson (⊥ : Ideal Γ(X, ⊤))) (ha' : ¬ IsNilpotent a) :
    ¬ SheafOfModules.IsCoherent ((Scheme.Modules.pushforward (X.basicOpen a).ι).obj
      (SheafOfModules.unit (X.basicOpen a).toScheme.ringCatSheaf)) := by
  intro h
  let N : X.Modules := (Scheme.Modules.pushforward (X.basicOpen a).ι).obj
    (SheafOfModules.unit (X.basicOpen a).toScheme.ringCatSheaf)
  have hN : SheafOfModules.IsCoherent N := h
  have hq : N.IsQuasicoherent := _root_.isQuasicoherent_of_isCoherent N
  have hft : N.IsFiniteType :=
    (Stacks.AlgebraicGeometry.CoherentTFAE.isQuasicoherent_isFiniteType_of_isCoherent N).2
  have hfin : Module.Finite Γ(X, ⊤) Γ(N, ⊤) := finite_sections_of_isFiniteType N (isAffineOpen_top X)
  let e : Γ(N, ⊤) →+ Γ((X.basicOpen a).toScheme, (X.basicOpen a).ι ⁻¹ᵁ ⊤) := AddMonoidHom.id _
  have hsmul : ∀ (r : Γ(X, ⊤)) (m : Γ(N, ⊤)), e (r • m) = (X.basicOpen a).ι.app ⊤ r * e m := fun r m ↦ rfl
  have hW : (X.basicOpen a).ι ''ᵁ ((X.basicOpen a).ι ⁻¹ᵁ ⊤) = X.basicOpen a := by
    rw [Scheme.Hom.preimage_top, Scheme.Hom.image_top_eq_opensRange, Scheme.Opens.opensRange_ι]
  have hunit : IsUnit ((X.basicOpen a).ι.app ⊤ a) := by
    have h2 := (X.toRingedSpace.isUnit_res_basicOpen a).map (X.presheaf.map (homOfLE hW.le).op).hom
    have h3 : X.presheaf.map (homOfLE hW.le).op (X.presheaf.map (homOfLE (X.basicOpen_le a)).op a) =
        (X.basicOpen a).ι.app ⊤ a := by
      rw [← CommRingCat.comp_apply, ← Functor.map_comp]
      rfl
    exact h3 ▸ h2
  obtain ⟨b, hb⟩ := hunit.exists_right_inv
  have hle : (⊤ : Submodule Γ(X, ⊤) Γ(N, ⊤)) ≤ Ideal.span {a} • ⊤ := by
    intro m _
    let m' : Γ(N, ⊤) := (b * e m : Γ((X.basicOpen a).toScheme, (X.basicOpen a).ι ⁻¹ᵁ ⊤))
    have hm : m = a • m' := by
      have h2 : e (a • m') = e m := by
        rw [hsmul]
        exact (mul_assoc _ _ _).symm.trans ((congrArg (· * e m) hb).trans (one_mul _))
      exact h2.symm
    rw [hm]
    exact Submodule.smul_mem_smul (Ideal.mem_span_singleton_self a) trivial
  have hbot : (⊤ : Submodule Γ(X, ⊤) Γ(N, ⊤)) = ⊥ :=
    Submodule.eq_bot_of_le_smul_of_le_jacobson_bot _ _ hfin.fg_top hle
      (by rwa [Ideal.span_singleton_le_iff_mem])
  let one : Γ(N, ⊤) := (1 : Γ((X.basicOpen a).toScheme, (X.basicOpen a).ι ⁻¹ᵁ ⊤))
  have hone : one ∈ (⊤ : Submodule Γ(X, ⊤) Γ(N, ⊤)) := trivial
  rw [hbot, Submodule.mem_bot] at hone
  have h1 : (1 : Γ((X.basicOpen a).toScheme, (X.basicOpen a).ι ⁻¹ᵁ ⊤)) = 0 := hone
  have h2 : X.presheaf.map (homOfLE hW.ge).op
      (1 : Γ(X, (X.basicOpen a).ι ''ᵁ ((X.basicOpen a).ι ⁻¹ᵁ ⊤))) = 0 := by
    rw [show (1 : Γ(X, (X.basicOpen a).ι ''ᵁ ((X.basicOpen a).ι ⁻¹ᵁ ⊤))) = 0 from h1, map_zero]
  rw [map_one] at h2
  obtain ⟨n, hn⟩ := exists_pow_mul_eq_zero_of_res_basicOpen_eq_zero_of_isCompact X
    (isAffineOpen_top X).isCompact 1 a (by
      change X.presheaf.map (homOfLE (X.basicOpen_le a)).op 1 = 0
      rw [map_one, h2])
  exact ha' ⟨n, by rwa [mul_one] at hn⟩

/-- **XII.5.11 2°**, the example: let `R` be a discrete valuation ring, `S = X = Spec R`, and `U` the generic point. After a
change of base to any field, all direct images of `𝒪_U` are coherent, so the condition holds on the fibres. But the direct
image of `𝒪_U` on `S` is not coherent. -/
theorem exists_fibres_isCoherent_and_not_isCoherent (R : Type u) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] :
    ∃ U : (Spec (.of R)).Opens, (U : Set (Spec (.of R))) = {genericPoint (Spec (.of R))} ∧
      (∀ (k : Type u) [Field k] (s : Spec (.of k) ⟶ Spec (.of R)) (n : ℕ), SheafOfModules.IsCoherent
        (((Scheme.Modules.pushforward (baseChangeMap U.ι (𝟙 _) s)).rightDerived n).obj
          (baseChangeModule U.ι (𝟙 _) (SheafOfModules.unit U.toScheme.ringCatSheaf) s))) ∧
      ¬ SheafOfModules.IsCoherent ((Scheme.Modules.pushforward U.ι).obj (SheafOfModules.unit U.toScheme.ringCatSheaf)) := by
  obtain ⟨p, hp⟩ := IsDiscreteValuationRing.exists_irreducible R
  let E := (Scheme.ΓSpecIso (.of R)).commRingCatIsoToRingEquiv
  have hEp : E (E.symm p) = p := E.apply_symm_apply p
  have hmax : IsLocalRing.maximalIdeal R = Ideal.span {p} := hp.maximalIdeal_eq
  refine ⟨(Spec (.of R)).basicOpen (E.symm p), ?_, fun k _ s n ↦ ?_, ?_⟩
  · rw [AlgebraicGeometry.basicOpen_eq_of_affine']
    ext x
    rw [Set.mem_singleton_iff, genericPoint_eq_bot_of_affine]
    change (Scheme.ΓSpecIso (.of R)).hom (E.symm p) ∉ x.asIdeal ↔ _
    rw [show (Scheme.ΓSpecIso (.of R)).hom (E.symm p) = p from hEp]
    refine ⟨fun hx ↦ PrimeSpectrum.ext ?_, fun hx ↦ ?_⟩
    · by_contra hne
      have hm : x.asIdeal = IsLocalRing.maximalIdeal R :=
        IsLocalRing.eq_maximalIdeal (x.isPrime.isMaximal hne)
      exact hx (by rw [hm, hmax]; exact Ideal.mem_span_singleton_self p)
    · subst hx
      exact fun h ↦ hp.ne_zero h
  · let U := (Spec (.of R)).basicOpen (E.symm p)
    have hs : Subsingleton (pullback (𝟙 (Spec (.of R))) s : Scheme.{u}) :=
      (Scheme.Hom.homeomorph (pullback.snd (𝟙 (Spec (.of R))) s)).injective.subsingleton
    have : IsLocallyNoetherian (pullback (𝟙 (Spec (.of R))) s) :=
      LocallyOfFiniteType.isLocallyNoetherian (pullback.snd (𝟙 (Spec (.of R))) s)
    have : IsOpenImmersion (baseChangeMap U.ι (𝟙 _) s) :=
      MorphismProperty.of_isPullback (P := @IsOpenImmersion) (isPullback_baseChangeMap U.ι (𝟙 _) s) inferInstance
    have hU : IsLocallyNoetherian U.toScheme := inferInstance
    have : IsLocallyNoetherian (pullback (U.ι ≫ 𝟙 _) s) :=
      LocallyOfFiniteType.isLocallyNoetherian (baseChangeMap U.ι (𝟙 _) s)
    have hunit : SheafOfModules.IsCoherent (SheafOfModules.unit U.toScheme.ringCatSheaf : U.toScheme.Modules) :=
      Stacks.AlgebraicGeometry.CoherenceCriteria.structureSheaf_isCoherent U.toScheme
    exact isCoherent_rightDerived_of_isField (baseChangeMap U.ι (𝟙 _) s) _
      (isCoherent_pullback (pullback.fst (U.ι ≫ 𝟙 _) s) _) n
  · refine not_isCoherent_pushforward_unit_basicOpen (E.symm p) ?_ fun h ↦ ?_
    · refine Ideal.mem_jacobson_bot.2 fun y ↦ ?_
      have h1 : IsUnit (p * E y + 1) := by
        by_contra h
        have h2 : p * E y ∈ IsLocalRing.maximalIdeal R := by
          rw [hmax]
          exact Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self p)
        have h3 : (1 : R) ∈ IsLocalRing.maximalIdeal R := by
          have := Ideal.sub_mem _ ((IsLocalRing.mem_maximalIdeal _).2 h) h2
          rwa [add_sub_cancel_left] at this
        exact (IsLocalRing.mem_maximalIdeal _).1 h3 isUnit_one
      have h2 := h1.map E.symm
      rwa [map_add, map_mul, E.symm_apply_apply, map_one] at h2
    · have h1 := h.map E
      rw [hEp] at h1
      exact hp.ne_zero h1.eq_zero

end Example

end SGA.SGA2.ExposeXII
