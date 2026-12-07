/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.Limits.ProperSmoothNoetherianModel
import SGA.SGA1.ExposeXIII.DirectImageR1Transport
import SGA.SGA1.ExposeXIII.GenericLocalAsphericity
import SGA.SGA1.ExposeXIII.NormalCrossingsSemidirect
import SGA.SGA1.ExposeXIII.TameR1Finite

/-!
# SGA 1, Exposé XIII, 2.8, 2.9 and 4.4 for proper smooth morphisms, over any base

Let `f : X ⟶ S` be proper and smooth. The base `S` is any scheme: it does not have to be noetherian.

* `isLocallyConstantFiniteSheaf_pushforward_of_isProper_of_smooth`: if `F` is locally constant with finite values on `X`, so is `f_* F`.
* `isLocallyConstantFiniteSheaf_directImageR1_of_isProper_of_smooth`: if `C` is a finite group whose order is invertible on `S`, then `R¹f_* C` is locally constant with finite values.
* `isProLShortExact_of_isProper_of_smooth`: 4.4, second part. If `S` is connected, the geometric fibres of `f` are connected, and `f` has a section, then the sequence
  `1 → π₁^L(X_s, a) → π'₁(X, a) → π₁(S, a) → 1` is exact.
* `isSemidirectBySection_of_isProper_of_smooth`: 4.5. The group `π'₁(X, a)` is a semidirect product.

Locally on `S`, the situation comes from a noetherian base, where these statements are known. The formation of `f_* F` and of `R¹f_* C` commutes with every change of base.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry Opposite
open AlgebraicGeometry.Scheme (SectionMap locConstGroup locConstConstantGroup isSheaf_locConstGroup etalePullback etalePushforward etaleYoneda IsLocallyConstantFiniteSheaf
  etaleBaseChangeMap)

-- See the comment in `SGA.Foundations.Etale.Functoriality`.
set_option backward.isDefEq.respectTransparency false

namespace SGA.SGA1.ExposeXIII

open SGA.SGA1.ExposeV

section Primes

/-- The map from a ring to the residue field at a point of its spectrum. Its kernel is the prime ideal of the point. -/
lemma exists_toResidueField {A : Type u} [CommRing A] (x : Spec (.of A)) :
    ∃ φ : A →+* (Spec (.of A)).residueField x, ∀ a : A, a ∈ x.asIdeal → φ a = 0 := by
  obtain ⟨φ, hφ⟩ := Spec.map_surjective ((Spec (.of A)).fromSpecResidueField x)
  refine ⟨φ.hom, fun a ha ↦ ?_⟩
  have h₁ : Spec.map φ (IsLocalRing.closedPoint _) = x := by
    rw [hφ]
    exact Scheme.fromSpecResidueField_apply _ _
  rw [← h₁] at ha
  have h₂ : φ.hom a ∈ IsLocalRing.maximalIdeal ((Spec (.of A)).residueField x) := ha
  rwa [IsLocalRing.maximalIdeal_eq_bot, Ideal.mem_bot] at h₂

/-- The order of an `L`-group is a unit of `A`, if `L` is the set of the primes which are invertible on `Spec A`. -/
lemma isUnit_natCast_of_isLGroup {A : Type u} [CommRing A] {C : Type*} [Group C] (hC : IsLGroup (primesInvertibleOn (Spec (.of A))) C) :
    IsUnit ((Nat.card C : ℕ) : A) := by
  have hfin : Finite C := hC.1
  by_contra hcon
  obtain ⟨m, hm, hmem⟩ := exists_max_ideal_of_mem_nonunits hcon
  let x : Spec (.of A) := ⟨m, hm.isPrime⟩
  obtain ⟨φ, hφ⟩ := exists_toResidueField x
  have h₁ : ((Nat.card C : ℕ) : (Spec (.of A)).residueField x) = 0 := by
    rw [← map_natCast φ]
    exact hφ _ hmem
  have hdvd : ringChar ((Spec (.of A)).residueField x) ∣ Nat.card C := (ringChar.spec _ _).1 h₁
  rcases CharP.char_is_prime_or_zero ((Spec (.of A)).residueField x) (ringChar ((Spec (.of A)).residueField x)) with hp | h0
  · exact (hC.2 _ hp hdvd).2 x rfl
  · rw [h0, zero_dvd_iff] at hdvd
    exact Nat.card_pos.ne' hdvd

/-- If the order of `C` is a unit of `A`, the prime factors of this order are invertible on `Spec A`. -/
lemma isLGroup_of_isUnit {A : Type u} [CommRing A] {C : Type*} [Group C] [Finite C] (h : IsUnit ((Nat.card C : ℕ) : A)) :
    IsLGroup (primesInvertibleOn (Spec (.of A))) C := by
  refine ⟨inferInstance, fun ℓ hℓ hd ↦ ⟨hℓ, fun x hx ↦ ?_⟩⟩
  obtain ⟨φ, -⟩ := exists_toResidueField x
  have h₁ := h.map φ
  rw [map_natCast] at h₁
  exact h₁.ne_zero ((ringChar.spec _ _).2 (hx ▸ hd))

end Primes

section Noetherian

variable {X S : Scheme.{u}} (f : X ⟶ S) [IsProper f] [Smooth f] [IsLocallyNoetherian S]

/-- `f_* F` is locally constant, over a locally noetherian base. -/
lemma isLocallyConstantFiniteSheaf_pushforward_of_isLocallyNoetherian {F : Sheaf X.smallEtaleTopology (Type u)} (hF : IsLocallyConstantFiniteSheaf F) :
    IsLocallyConstantFiniteSheaf ((etalePushforward f).obj F) := by
  have hcp : IsCohomologicallyProperLEZero (𝟙 S) f F := isCohomologicallyProperLEZero_of_isProper f F
  have hg : f.IsLocallyZeroAcyclic := (isLocallyOneAspherical_of_smooth_base f).isLocallyZeroAcyclic
  refine isLocallyConstantFiniteSheaf_of_finite_fibres (isConstantAlongSpecializations_pushforward_of_isLocallyZeroAcyclic hF.isLocallyConstantSheaf hcp hg)
    fun Ω _ _ ξ ↦ ?_
  have hsq : IsPullback (pullback.fst f ξ) (pullback.snd f ξ) f ξ := .of_hasPullback f ξ
  have hiso : IsIso ((etaleBaseChangeMap hsq.w).app F) := hcp.isIso_etaleBaseChangeMap hsq
  let B := (etalePullback (pullback.fst f ξ)).obj F
  have hln : IsLocallyNoetherian (pullback f ξ) := LocallyOfFiniteType.isLocallyNoetherian (pullback.snd f ξ)
  have hcs : CompactSpace ↥(pullback f ξ) := QuasiCompact.compactSpace_of_compactSpace (pullback.snd f ξ)
  have hN : IsNoetherian (pullback f ξ) := { }
  have hns : TopologicalSpace.NoetherianSpace ↥(pullback f ξ) := inferInstance
  have h₁ : Finite (B.obj.obj (op (Scheme.Etale.top (pullback f ξ)))) := finite_sections_of_noetherianSpace (hF.etalePullback _)
  have h₂ : Finite (B.obj.obj (op ((Scheme.Etale.pullback (pullback.snd f ξ)).obj (Scheme.Etale.top (Spec (.of Ω)))))) :=
    Finite.of_injective _ ((B.obj.mapIso (Scheme.Etale.pullbackTopIso (pullback.snd f ξ)).symm.op).toEquiv.injective)
  exact @Finite.of_injective _ _ h₂ _ (Scheme.RestrictsBijectively.bijective_hom_app (asIso ((etaleBaseChangeMap hsq.w).app F)) (op (Scheme.Etale.top _))).1

/-- `R¹f_* C` is locally constant, over a locally noetherian base. (The scheme `X` is written as an open subset of itself.) -/
lemma isLocallyConstantFiniteSheaf_directImageR1_of_isLocallyNoetherian (C : Type u) [Group C] (hC : IsLGroup (primesInvertibleOn S) C) :
    IsLocallyConstantFiniteSheaf (directImageR1 ((⊤ : X.Opens).ι ≫ f) (isSheaf_locConstGroup ((⊤ : X.Opens) : Scheme.{u}) C)) := by
  have hfin : Finite C := hC.1
  have hY : IsNormalCrossingsSupport f (((⊤ : X.Opens) : Set X)ᶜ) := by
    have h₁ : (((⊤ : X.Opens) : Set X)ᶜ) = ∅ := by simp
    rw [h₁]
    exact isNormalCrossingsSupport_empty f
  have hcp : IsCohomologicallyProperLEOneGroup (𝟙 S) ((⊤ : X.Opens).ι ≫ f) (isSheaf_locConstGroup ((⊤ : X.Opens) : Scheme.{u}) C) :=
    isCohomologicallyProperLEOneGroup_of_isProper (𝟙 S) _ _ (isIndFiniteGroup_locConstGroup (C := C) _)
  refine isLocallyConstantFiniteSheaf_of_finite_fibres (isConstantAlongSpecializations_directImageR1 (isLocallyConstantIndLGroup_locConstGroup hC) hcp
    (isLocallyOneAspherical_of_smooth_base _)) fun Ω _ _ ξ ↦ ?_
  refine finite_fibre_directImageR1_of_isNormalCrossingsSupport f hY (isSheaf_locConstGroup _ C) (isLocallyConstantConstructible_locConstGroup C _)
    (isTamelyRamifiedSheaf_locConstGroup hY C) (isPrimeToResidueChars_locConstGroup C hC) (fun x ↦ ?_) hcp.1 ξ
  exact ⟨_, 𝟙 _, inferInstance, C, inferInstance, ⟨x, rfl⟩, hfin, ⟨constantGroupRestrict (locConstConstantGroup _ C) (𝟙 _)⟩⟩

end Noetherian

section Affine

variable {A : Type u} [CommRing A] {X : Scheme.{u}} (f : X ⟶ Spec (.of A)) [IsProper f] [Smooth f]

/-- `f_* F` is locally constant, over an affine base. -/
lemma isLocallyConstantFiniteSheaf_pushforward_of_affine {F : Sheaf X.smallEtaleTopology (Type u)} (hF : IsLocallyConstantFiniteSheaf F) :
    IsLocallyConstantFiniteSheaf ((etalePushforward f).obj F) := by
  obtain ⟨E, ⟨eE⟩⟩ := exists_fEt_iso_of_isLocallyConstantFiniteSheaf hF
  have hE₁ : IsFinite E.hom := E.prop.1
  have hE₂ : Etale E.hom := E.prop.2
  obtain ⟨B, X₀, Y₀, f₀, p₀, e, d, hf₁, hf₂, hp₁, hp₂, hsq, hsq'⟩ := Scheme.exists_proper_smooth_noetherianModel ℤ A f E.hom
  have hB : IsLocallyNoetherian (Spec (.of B.1)) := inferInstance
  have hY₀ : IsFinite (Scheme.Etale.mk p₀).hom := hp₁
  let F₀ := (etaleYoneda X₀).obj (Scheme.Etale.mk p₀)
  have hF₀ : IsLocallyConstantFiniteSheaf F₀ := Scheme.isLocallyConstantFiniteSheaf_etaleYoneda (Scheme.Etale.mk p₀)
  let j : (Scheme.Etale.pullback e).obj (Scheme.Etale.mk p₀) ≅ fEtToEtale E := MorphismProperty.Over.isoMk hsq'.isoPullback.symm hsq'.isoPullback_inv_snd
  let i : (etalePullback e).obj F₀ ≅ F := Scheme.etalePullbackYonedaIso e (Scheme.Etale.mk p₀) ≪≫ (etaleYoneda X).mapIso j ≪≫ eE
  have hiso : IsIso ((etaleBaseChangeMap hsq.w).app F₀) := Scheme.isIso_etaleBaseChangeMap_of_isProper hsq F₀
  exact ((isLocallyConstantFiniteSheaf_pushforward_of_isLocallyNoetherian f₀ hF₀).etalePullback _).of_iso
    (asIso ((etaleBaseChangeMap hsq.w).app F₀) ≪≫ (etalePushforward f).mapIso i)

/-- `R¹f_* C` is locally constant, over an affine base. -/
lemma isLocallyConstantFiniteSheaf_directImageR1_of_affine (C : Type u) [Group C] (hC : IsLGroup (primesInvertibleOn (Spec (.of A))) C) :
    IsLocallyConstantFiniteSheaf (directImageR1 f (isSheaf_locConstGroup X C)) := by
  have hfin : Finite C := hC.1
  let N := Nat.card C
  have hN : IsUnit ((N : ℕ) : A) := isUnit_natCast_of_isLGroup hC
  -- a base ring in which the order of `C` is invertible
  let R := Localization.Away (N : ℤ)
  have hRn : IsNoetherianRing R := IsLocalization.isNoetherianRing (Submonoid.powers (N : ℤ)) R inferInstance
  have hN' : IsUnit (Int.castRingHom A (N : ℤ)) := by simpa using hN
  let _ : Algebra R A := (IsLocalization.Away.lift (N : ℤ) hN').toAlgebra
  obtain ⟨B, X₀, -, f₀, -, e, -, hf₁, hf₂, -, -, hsq, -⟩ := Scheme.exists_proper_smooth_noetherianModel R A f (𝟙 X)
  have hNR : IsUnit ((N : ℕ) : R) := by
    have h₁ := IsLocalization.Away.algebraMap_isUnit (S := R) (N : ℤ)
    simpa using h₁
  have hNB : IsUnit ((N : ℕ) : B.1) := by
    have h₁ := hNR.map (algebraMap R B.1)
    rwa [map_natCast] at h₁
  have hCB : IsLGroup (primesInvertibleOn (Spec (.of B.1))) C := isLGroup_of_isUnit hNB
  have hB : IsLocallyNoetherian (Spec (.of B.1)) := inferInstance
  let V : X₀.Opens := ⊤
  let e' : X ⟶ (V : Scheme.{u}) := e ≫ inv V.ι
  have he' : IsPullback e' f (V.ι ≫ f₀) (Spec.map (CommRingCat.ofHom (algebraMap B.1 A))) := by
    refine hsq.of_iso (Iso.refl _) (asIso V.ι).symm (Iso.refl _) (Iso.refl _) ?_ ?_ ?_ ?_
    · rfl
    · exact (Category.comp_id f).trans (Category.id_comp f).symm
    · change f₀ ≫ 𝟙 _ = inv V.ι ≫ V.ι ≫ f₀
      rw [Category.comp_id, IsIso.inv_hom_id_assoc]
    · exact (Category.comp_id _).trans (Category.id_comp _).symm
  have hcp : IsCohomologicallyProperLEOneGroup (𝟙 _) (V.ι ≫ f₀) (isSheaf_locConstGroup (V : Scheme.{u}) C) :=
    isCohomologicallyProperLEOneGroup_of_isProper (𝟙 _) _ _ (isIndFiniteGroup_locConstGroup (C := C) _)
  obtain ⟨i⟩ := nonempty_etalePullback_directImageR1_iso he' (isSheaf_locConstGroup (V : Scheme.{u}) C) (isSheaf_locConstGroup X C) (isInverseImage_lcMap C e')
    (isGroupMap_lcMap C e') hcp
  exact ((isLocallyConstantFiniteSheaf_directImageR1_of_isLocallyNoetherian f₀ C hCB).etalePullback _).of_iso i

end Affine

section Any

variable {X S : Scheme.{u}} (f : X ⟶ S) [IsProper f] [Smooth f]

/-- **XIII 2.8** for sets, if `U = X` and `f` is smooth, over any base: if `F` is locally constant with finite values on `X`, so is `f_* F`. -/
theorem isLocallyConstantFiniteSheaf_pushforward_of_isProper_of_smooth {F : Sheaf X.smallEtaleTopology (Type u)} (hF : IsLocallyConstantFiniteSheaf F) :
    IsLocallyConstantFiniteSheaf ((etalePushforward f).obj F) := by
  have hcp : IsCohomologicallyProperLEZero (𝟙 S) f F := isCohomologicallyProperLEZero_of_isProper f F
  have hg : f.IsLocallyZeroAcyclic := (isLocallyOneAspherical_of_smooth_base f).isLocallyZeroAcyclic
  refine isLocallyConstantFiniteSheaf_pushforward_of_isLocallyZeroAcyclic hF.isLocallyConstantSheaf hcp hg fun s ↦ ?_
  obtain ⟨_, ⟨V, hV, rfl⟩, hsV, -⟩ := S.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ s) isOpen_univ
  let j : Spec Γ(S, V) ⟶ S := IsAffineOpen.fromSpec hV
  have hsq : IsPullback (pullback.fst f j) (pullback.snd f j) f j := .of_hasPullback f j
  have hiso : IsIso ((etaleBaseChangeMap hsq.w).app F) := Scheme.isIso_etaleBaseChangeMap_of_isProper hsq F
  let f' : pullback f j ⟶ Spec (.of Γ(S, V)) := pullback.snd f j
  have h₁ : IsLocallyConstantFiniteSheaf ((etalePushforward f').obj ((etalePullback (pullback.fst f j)).obj F)) :=
    isLocallyConstantFiniteSheaf_pushforward_of_affine f' (hF.etalePullback _)
  refine ⟨_, j, inferInstance, ?_, (h₁.of_iso (asIso ((etaleBaseChangeMap hsq.w).app F)).symm).isConstructibleSheaf⟩
  rw [IsAffineOpen.range_fromSpec]
  exact hsV

/-- **XIII 2.9** for constant groups, if `U = X`, over any base: if `C` is a finite group whose order is prime to the residue characteristics of `S`, then `R¹f_* C` is locally
constant with finite values. -/
theorem isLocallyConstantFiniteSheaf_directImageR1_of_isProper_of_smooth (C : Type u) [Group C] (hC : IsLGroup (primesInvertibleOn S) C) :
    IsLocallyConstantFiniteSheaf (directImageR1 f (isSheaf_locConstGroup X C)) := by
  have hfin : Finite C := hC.1
  have hcp : IsCohomologicallyProperLEOneGroup (𝟙 S) f (isSheaf_locConstGroup X C) :=
    isCohomologicallyProperLEOneGroup_of_isProper (𝟙 S) f _ (isIndFiniteGroup_locConstGroup (C := C) X)
  refine isLocallyConstantFiniteSheaf_directImageR1 (isLocallyConstantIndLGroup_locConstGroup hC) hcp (isLocallyOneAspherical_of_smooth_base f) fun s ↦ ?_
  obtain ⟨_, ⟨V, hV, rfl⟩, hsV, -⟩ := S.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ s) isOpen_univ
  let j : Spec Γ(S, V) ⟶ S := IsAffineOpen.fromSpec hV
  let f' : pullback f j ⟶ Spec (.of Γ(S, V)) := pullback.snd f j
  have hsq : IsPullback (pullback.fst f j) f' f j := .of_hasPullback f j
  obtain ⟨i⟩ := nonempty_etalePullback_directImageR1_iso hsq (isSheaf_locConstGroup X C) (isSheaf_locConstGroup _ C) (isInverseImage_lcMap C _) (isGroupMap_lcMap C _) hcp
  have hC' : IsLGroup (primesInvertibleOn (Spec (.of Γ(S, V)))) C := ⟨hC.1, fun p hp hd ↦ primesInvertibleOn_subset j (hC.2 p hp hd)⟩
  refine ⟨_, j, inferInstance, ?_, ((isLocallyConstantFiniteSheaf_directImageR1_of_affine f' C hC').of_iso i.symm).isConstructibleSheaf⟩
  rw [IsAffineOpen.range_fromSpec]
  exact hsV

/-- **XIII 4.4, second part**, over any connected base: let `f : X ⟶ S` be proper and smooth, with connected geometric fibres and a section, and `S` connected. Let `L` be the set of
the primes which are invertible on `S`. For every geometric point `s` of `S` (with values in a separably closed field) and every geometric point `a` of `X_s`, the sequence
`1 → π₁^L(X_s, a) → π'₁(X, a) → π₁(S, a) → 1` is exact. (SGA also says that `f` is of finite presentation. This is so for every proper smooth morphism.) -/
theorem isProLShortExact_of_isProper_of_smooth [GeometricallyConnected f] [ConnectedSpace S] {o : S ⟶ X} (ho : o ≫ f = 𝟙 S) {Ω₀ : Type u} [Field Ω₀] [IsSepClosed Ω₀]
    (s : Spec (.of Ω₀) ⟶ S) {Ω : Type u} [Field Ω] [IsSepClosed Ω] (a : Spec (.of Ω) ⟶ pullback f s) :
    IsProLShortExact (primesInvertibleOn S) (FundamentalGroup.map (pullback.fst f s) a) (FundamentalGroup.map f (a ≫ pullback.fst f s)) := by
  have hconn : ConnectedSpace ↥(pullback f s) := GeometricallyConnected.geometrically_connectedSpace s _ _ (IsPullback.of_hasPullback f s)
  refine isProLShortExact_of_section isZeroAcyclic_of_geometricallyConnected (isLocallyOneAspherical_of_smooth_base f) ho (fun C _ hC ↦ ?_) (fun C _ hC ↦ ?_)
    (fun C _ hC U P ↦ ?_) (fun S' E _ _ ↦ ?_) s a
  · have hfin : Finite C := hC.1
    exact isCohomologicallyProperLEOneGroup_of_isProper (𝟙 S) f (isSheaf_locConstGroup X C) (isIndFiniteGroup_locConstGroup (C := C) X)
  · exact isEtaleLocallyConstructible_of_isLocallyConstantFiniteSheaf (isLocallyConstantFiniteSheaf_directImageR1_of_isProper_of_smooth f C hC)
  · have hfin : Finite C := hC.1
    have hU : IsPullback (overProj f U) (overBase f U) f U.hom := isPullback_over f U
    have h₁ : IsProper (overBase f U) := MorphismProperty.of_isPullback hU ‹IsProper f›
    have h₂ : Smooth (overBase f U) := MorphismProperty.of_isPullback hU ‹Smooth f›
    exact isEtaleLocallyConstructible_of_isLocallyConstantFiniteSheaf (isLocallyConstantFiniteSheaf_pushforward_of_isProper_of_smooth (overBase f U)
      (isLocallyConstantFiniteSheaf_homSheaf_locConstGroup P))
  · have hEf : IsFinite (fEtObj E).hom := E.prop.1
    exact isEtaleLocallyConstructible_of_isLocallyConstantFiniteSheaf (isLocallyConstantFiniteSheaf_pushforward_of_isProper_of_smooth (pullback.fst S'.hom f)
      (Scheme.isLocallyConstantFiniteSheaf_etaleYoneda (fEtObj E)))

/-- **XIII 4.5** for proper smooth morphisms, over any connected base: with the hypotheses of `isProLShortExact_of_isProper_of_smooth`, if `a` lies on the section, then `π'₁(X, a)` is
the semidirect product of `π₁^L(X_s, a)` and of the image of `π₁(S)` by the section. -/
theorem isSemidirectBySection_of_isProper_of_smooth [GeometricallyConnected f] [ConnectedSpace S] {o : S ⟶ X} (ho : o ≫ f = 𝟙 S) {Ω₀ : Type u} [Field Ω₀] [IsSepClosed Ω₀]
    (s : Spec (.of Ω₀) ⟶ S) {Ω : Type u} [Field Ω] [IsSepClosed Ω] (a : Spec (.of Ω) ⟶ pullback f s)
    (ha : ((a ≫ pullback.fst f s) ≫ f) ≫ o = a ≫ pullback.fst f s) : IsSemidirectBySection (primesInvertibleOn S) f o s a ha := by
  have hX : ConnectedSpace X := connectedSpace_of_section f o ho
  exact isSemidirectBySection_of_isProLShortExact ho s a ha (isProLShortExact_of_isProper_of_smooth f ho s a)

end Any

end SGA.SGA1.ExposeXIII
