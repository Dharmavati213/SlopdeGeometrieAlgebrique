/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeXIII.CurveTameLiftFibre
import SGA.SGA1.ExposeXIII.CurveTameLiftGroups
import SGA.SGA1.ExposeXIII.FundamentalGroupNames
import SGA.SGA1.ExposeXIII.InertiaSpecialization
import SGA.SGA1.ExposeXIII.NormalCrossingsSpecialization

/-!
# SGA 1, XIII.2.12: from the generic fibre to the closed fibre

Let `A` be a strictly henselian discrete valuation ring of characteristic `0`, `f : X ⟶ Spec A` a proper smooth relative curve with connected geometric fibres, and `U` the
complement of disjoint sections `sⱼ`.

* `tameCurvePrimeToPConclusion_of_geometricFibre`: if the conclusion of XIII.2.12 ("in other words", for the quotient `π₁^{p'}`) holds for the geometric generic fibre of `U`, then it
  holds for the closed fibre of `U`.

Proof. Let `L` be the set of the primes which are different from the characteristic of the closed fibre. The maps `π₁^L(U_η) → π₁^L(U) ← π₁^L(U_s)` are isomorphisms
(`bijective_proLMap_geometricFibre_of_isNormalCrossingsSupport`, `bijective_proLMap_of_isNormalCrossingsSupport`), and inertia groups of both fibres become inertia groups of `U`
(`isInertiaSubgroupAt_map_of_section`). The rest is group theory (`exists_isProLSurfaceGroup_of_bijective_proLMap`).
-/

universe u

open CategoryTheory Limits AlgebraicGeometry Opposite IsLocalRing PreGaloisCategory
open scoped Pointwise

namespace SGA.SGA1.ExposeXIII

open ExposeV AffineLineChart LoopInertia

section Groups

variable {L : Set ℕ} {Γ Γ' Γ'' : Type*} [Group Γ] [TopologicalSpace Γ] [Group Γ'] [TopologicalSpace Γ'] [Group Γ''] [TopologicalSpace Γ'']

/-- An isomorphism of topological groups gives an isomorphism of the largest pro-`L` quotients. -/
lemma bijective_proLMap_of_continuousMulEquiv (E : Γ ≃ₜ* Γ') (hE : Continuous (E.toMulEquiv.toMonoidHom : Γ →* Γ')) :
    Function.Bijective (proLMap L E.toMulEquiv.toMonoidHom hE) := by
  refine ⟨(injective_iff_map_eq_one _).2 fun q hq ↦ ?_, proLMap_surjective _ _ E.surjective⟩
  induction q using QuotientGroup.induction_on with
  | H x =>
    have h₁ : E x ∈ proLKernel L Γ' := (QuotientGroup.eq_one_iff (E x)).1 hq
    have h₂ : E.symm (E x) ∈ proLKernel L Γ := proLKernel_le_comap L E.symm.toMulEquiv.toMonoidHom E.symm.continuous h₁
    rw [ContinuousMulEquiv.symm_apply_apply] at h₂
    exact (QuotientGroup.eq_one_iff x).2 h₂

/-- The map on largest pro-`L` quotients of a composite is bijective if both maps are. -/
lemma bijective_proLMap_comp {ψ : Γ →* Γ'} {hψ : Continuous ψ} {ψ' : Γ' →* Γ''} {hψ' : Continuous ψ'} (h : Function.Bijective (proLMap L ψ hψ))
    (h' : Function.Bijective (proLMap L ψ' hψ')) {ψ'' : Γ →* Γ''} (hψ'' : Continuous ψ'') (hc : ∀ x, ψ'' x = ψ' (ψ x)) :
    Function.Bijective (proLMap L ψ'' hψ'') := by
  have h₁ : (proLMap L ψ'' hψ'' : _ → _) = proLMap L ψ' hψ' ∘ proLMap L ψ hψ := by
    funext q
    induction q using QuotientGroup.induction_on with
    | H x => exact congrArg QuotientGroup.mk (hc x)
  rw [h₁]
  exact h'.comp h

omit [Group Γ'] [TopologicalSpace Γ'] [Group Γ''] [TopologicalSpace Γ''] in
/-- The kernel of `Γ → Γ^L` is larger for a smaller set of primes. -/
lemma proLKernel_le_of_subset {L' : Set ℕ} (hL : L ⊆ L') : proLKernel L' Γ ≤ proLKernel L Γ := fun _ hγ ↦
  mem_proLKernel.2 fun N hN ho hNL ↦ mem_proLKernel.1 hγ N hN ho ⟨hNL.1, fun p hp hd ↦ hL (hNL.2 p hp hd)⟩

omit [Group Γ'] [TopologicalSpace Γ'] [Group Γ''] [TopologicalSpace Γ''] in
/-- A presentation for a set of primes gives a presentation for a smaller set. -/
lemma IsProLSurfaceGroup.mono {L' : Set ℕ} (hL : L ⊆ L') {g n : ℕ} {x y : Fin g → Γ} {σ : Fin n → Γ} (h : IsProLSurfaceGroup.{u} L' x y σ) :
    IsProLSurfaceGroup.{u} L x y σ :=
  ⟨proLKernel_le_of_subset hL h.1, fun G _ _ _ hG ↦ h.2 G ⟨hG.1, fun p hp hd ↦ hL (hG.2 p hp hd)⟩⟩

end Groups

section Fundamental

variable {L : Set ℕ} {T T' S : Scheme.{u}} {Ω Ω' : Type u} [Field Ω] [IsSepClosed Ω] [Field Ω'] [IsSepClosed Ω']

/-- An isomorphism of schemes does not change `π₁^L`. -/
lemma bijective_proLMap_map_of_isIso [ConnectedSpace T] [ConnectedSpace T'] (θ : T ⟶ T') [IsIso θ] (y : Spec (.of Ω) ⟶ T) :
    Function.Bijective (proLMap L (FundamentalGroup.map θ y) (FundamentalGroup.continuous_map θ y)) := by
  have hb : Function.Bijective (FundamentalGroup.map θ y) := (bijective_etaleFundamentalGroup_map_iff_isEquivalence θ Ω y).2 inferInstance
  have hφ := FundamentalGroup.continuous_map θ y
  let e := Equiv.ofBijective (FundamentalGroup.map θ y) hb
  let E : FundamentalGroup y ≃ₜ* FundamentalGroup (y ≫ θ) :=
    { toMulEquiv := MulEquiv.ofBijective (FundamentalGroup.map θ y) hb
      continuous_toFun := hφ
      continuous_invFun := (hφ.homeoOfEquivCompactToT2 (f := e)).symm.continuous }
  exact bijective_proLMap_of_continuousMulEquiv E hφ

/-- If `π₁^L(T') → π₁^L(S)` is bijective, so is `π₁^L(T) → π₁^L(S)`, for `T` isomorphic to `T'`. -/
lemma bijective_proLMap_map_iso_comp [ConnectedSpace T] [ConnectedSpace T'] (θ : T ⟶ T') [IsIso θ] (m : T' ⟶ S) (m' : T ⟶ S) (hm : θ ≫ m = m')
    (y : Spec (.of Ω) ⟶ T)
    (h : Function.Bijective (proLMap L (FundamentalGroup.map m (y ≫ θ)) (FundamentalGroup.continuous_map m (y ≫ θ)))) :
    Function.Bijective (proLMap L (FundamentalGroup.map m' y) (FundamentalGroup.continuous_map m' y)) := by
  subst hm
  have h₁ := bijective_proLMap_comp (bijective_proLMap_map_of_isIso (L := L) θ y) h (ψ'' := (FundamentalGroup.map m (y ≫ θ)).comp (FundamentalGroup.map θ y))
    ((FundamentalGroup.continuous_map m (y ≫ θ)).comp (FundamentalGroup.continuous_map θ y)) fun _ ↦ rfl
  let E : FundamentalGroup ((y ≫ θ) ≫ m) ≃ₜ* FundamentalGroup (y ≫ θ ≫ m) :=
    etaleFundamentalGroup.continuousMulEquivOfPath Ω Ω (FEt.fiberCongr Ω (Category.assoc y θ m))
  refine bijective_proLMap_comp h₁ (bijective_proLMap_of_continuousMulEquiv (L := L) E E.continuous) _ fun x ↦ ?_
  have h₂ := FundamentalGroup.map_comp_map θ m y x
  have h₃ : nameChange (Category.assoc y θ m) (nameChange (Category.assoc y θ m).symm (FundamentalGroup.map (θ ≫ m) y x)) = FundamentalGroup.map (θ ≫ m) y x := by
    have h₄ {a b : Spec (.of Ω) ⟶ S} (hab : a = b) (z : FundamentalGroup b) : nameChange hab (nameChange hab.symm z) = z := by
      subst hab
      rw [nameChange_refl, nameChange_refl]
    exact h₄ _ _
  rw [← h₃, ← h₂]
  rfl

end Fundamental

section Conjugate

variable {T U : Scheme.{u}} (p : T ⟶ U) {Ω₁ Ω₂ Ω : Type u} [Field Ω₁] [Field Ω₂] [Field Ω]

/-- The images of `π₁(T)` in `π₁(U)`, for two base points of `T` joined by a path. -/
lemma exists_path_map_range_eq (η₁ : Spec (.of Ω₁) ⟶ T) (η₂ : Spec (.of Ω₂) ⟶ T) (δ : etalePaths Ω₁ Ω₂ η₁ η₂) :
    ∃ δ' : etalePaths Ω₁ Ω₂ (η₁ ≫ p) (η₂ ≫ p), (etaleFundamentalGroup.map Ω₁ p η₁).range.map
      (etaleFundamentalGroup.continuousMulEquivOfPath Ω₁ Ω₂ δ').toMonoidHom = (etaleFundamentalGroup.map Ω₂ p η₂).range := by
  let e₁ := FEt.pullbackFiberIso Ω₁ p η₁
  let e₂ := FEt.pullbackFiberIso Ω₂ p η₂
  refine ⟨e₁.symm ≪≫ Functor.isoWhiskerLeft (FEt.pullback p) δ ≪≫ e₂, ?_⟩
  have h₁ : (etaleFundamentalGroup.continuousMulEquivOfPath Ω₁ Ω₂ (e₁.symm ≪≫ Functor.isoWhiskerLeft (FEt.pullback p) δ ≪≫ e₂)).toMonoidHom.comp
      (etaleFundamentalGroup.map Ω₁ p η₁) =
      (etaleFundamentalGroup.map Ω₂ p η₂).comp (etaleFundamentalGroup.continuousMulEquivOfPath Ω₁ Ω₂ δ).toMonoidHom := by
    refine (conjAut_comp_autMap (FEt.pullback p) e₁ (e₁.symm ≪≫ Functor.isoWhiskerLeft (FEt.pullback p) δ ≪≫ e₂)).trans ?_
    rw [Iso.self_symm_id_assoc]
    ext σ : 1
    apply Iso.ext
    refine NatTrans.ext (funext fun Y ↦ ?_)
    change (autMap (FEt.pullback p) (Functor.isoWhiskerLeft (FEt.pullback p) δ ≪≫ e₂) σ).hom.app Y =
      (autMap (FEt.pullback p) e₂ (δ.conjAut σ)).hom.app Y
    simp [autMap_hom_app, Iso.conjAut_hom, Iso.conj_apply]
  rw [← MonoidHom.range_comp, h₁, MonoidHom.range_comp, MonoidHom.range_eq_top.2 (etaleFundamentalGroup.continuousMulEquivOfPath Ω₁ Ω₂ δ).surjective,
    ← MonoidHom.range_eq_map]

end Conjugate

section Inertia

variable {X : Scheme.{u}} {U : X.Opens} {Ω₀ : Type u} [Field Ω₀] [IsSepClosed Ω₀] {xb : Spec (.of Ω₀) ⟶ X} {Ω : Type u} [Field Ω] [IsSepClosed Ω]
  {ξ : Spec (.of Ω) ⟶ (U : Scheme.{u})} {H₁ H₂ : Subgroup (etaleFundamentalGroup Ω ξ)}

/-- **Two inertia groups at the same geometric point are conjugate**, if the punctured strict localization is connected. -/
theorem IsInertiaSubgroupAt.exists_conj_eq [ConnectedSpace ↥(pullback U.ι xb.fromSpecStrictLocalization)] (h₁ : IsInertiaSubgroupAt U xb ξ H₁)
    (h₂ : IsInertiaSubgroupAt U xb ξ H₂) : ∃ g : etaleFundamentalGroup Ω ξ, MulAut.conj g • H₁ = H₂ := by
  obtain ⟨Ω₁, i₁, j₁, η₁, γ₁, rfl⟩ := h₁
  obtain ⟨Ω₂, i₂, j₂, η₂, γ₂, rfl⟩ := h₂
  obtain ⟨δ⟩ := etalePaths.nonempty Ω₁ Ω₂ η₁ η₂
  obtain ⟨δ', hδ'⟩ := exists_path_map_range_eq (pullback.fst U.ι xb.fromSpecStrictLocalization) η₁ η₂ δ
  let g : etaleFundamentalGroup Ω ξ := γ₁.symm ≪≫ δ' ≪≫ γ₂
  refine ⟨g, ?_⟩
  have h₃ (K : Subgroup (etaleFundamentalGroup Ω ξ)) : MulAut.conj g • K = K.map (etaleFundamentalGroup.continuousMulEquivOfPath Ω Ω g).toMonoidHom := by
    rw [Subgroup.pointwise_smul_def]
    exact congrArg (fun φ ↦ K.map φ) (MonoidHom.ext fun σ ↦ (continuousMulEquivOfPath_self_apply g σ).symm)
  rw [h₃, map_continuousMulEquivOfPath_trans, Iso.self_symm_id_assoc, ← map_continuousMulEquivOfPath_trans, hδ']

end Inertia

section Connected

variable {A : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A] [IsSepClosed (ResidueField A)] [CharZero A] {X : Scheme.{u}}
  {f : X ⟶ Spec (.of A)} [SmoothOfRelativeDimension 1 f] {s : Spec (.of A) ⟶ X} (hs : s ≫ f = 𝟙 _) {W : X.Opens} (hW : IsAffineOpen W)
  (hsW : s (closedPoint A) ∈ W) {τ : Γ(X, W)} (hτ : RingHom.ker (sectionEval s W hsW).hom = Ideal.span {τ}) {U : X.Opens} (hUW : U ⊓ W = X.basicOpen τ)

include hs hW hτ hUW in
omit [IsSepClosed (ResidueField A)] in
/-- The punctured strict localization at the closed point of a section is connected. -/
theorem connectedSpace_pullback_sectionClosedPoint : ConnectedSpace ↥(pullback U.ι (sectionClosedPoint s).fromSpecStrictLocalization) := by
  let a := sectionClosedPoint s
  have ha : a.imagePoint = s (closedPoint A) := imagePoint_sectionClosedPoint s
  have haW : a.imagePoint ∈ W := ha ▸ hsW
  obtain ⟨hreg, hpar, -⟩ := isPartOfRegularSystemOfParameters_strictLocalization f hs hW hsW hτ a ha haW
  have hdomR : IsDomain (StrictLocalizationAway haW τ) := IsLocalization.isDomain_localization (powers_le_nonZeroDivisors_of_noZeroDivisors (hpar.ne_zero 0))
  have hconn₁ : ConnectedSpace ↥(Spec (.of (StrictLocalizationAway haW τ))) := inferInstanceAs (ConnectedSpace (PrimeSpectrum (StrictLocalizationAway haW τ)))
  exact Scheme.connectedSpace_of_iso (pullbackIsoOfInfEq hW haW τ U hUW)

end Connected

section Primes

/-- The primes which are invertible on the spectrum of a local domain of characteristic `0` are the primes which are different from the residue characteristic. -/
theorem primesInvertibleOn_spec_eq (A : Type u) [CommRing A] [IsLocalRing A] {k : Type u} [Field k] (φ : A →+* k) [IsLocalHom φ] :
    primesInvertibleOn (Spec (.of A)) = primesDifferentFrom (ringChar k) := by
  have hcl : ringChar k = ringChar (ResidueField A) := by
    let _ : Algebra (ResidueField A) k := (ResidueField.lift φ).toAlgebra
    exact (Algebra.ringChar_eq (ResidueField A) k).symm
  -- the residue fields of `Spec A`
  have hres (P : Spec (.of A)) (ℓ : ℕ) : ((ℓ : ℕ) : (Spec (.of A)).residueField P) = 0 ↔ (ℓ : A) ∈ P.asIdeal := by
    have hP : P.asIdeal.IsPrime := P.isPrime
    let ε := (Scheme.Spec.residueFieldIso (.of A) P).commRingCatIsoToRingEquiv
    have h₁ : ((ℓ : ℕ) : P.asIdeal.ResidueField) = 0 ↔ (ℓ : A) ∈ P.asIdeal := by
      rw [← map_natCast (algebraMap A P.asIdeal.ResidueField), Ideal.algebraMap_residueField_eq_zero]
    rw [← h₁, ← map_natCast ε, map_eq_zero_iff ε ε.injective]
  have hcp (ℓ : ℕ) : (ℓ : A) ∈ maximalIdeal A ↔ ((ℓ : ℕ) : ResidueField A) = 0 := by
    rw [← residue_eq_zero_iff, map_natCast]
  let c : Spec (.of A) := closedPoint A
  ext ℓ
  constructor
  · rintro ⟨hℓ, h⟩
    refine ⟨hℓ, fun hk ↦ h c ?_⟩
    have h₂ : ((ℓ : ℕ) : (Spec (.of A)).residueField c) = 0 := by
      rw [hres]
      refine (hcp ℓ).2 ?_
      rw [hk, hcl]
      exact ringChar.Nat.cast_ringChar
    rcases (Nat.dvd_prime hℓ).1 ((ringChar.spec _ ℓ).1 h₂) with h₃ | h₃
    · have h₄ : ((1 : ℕ) : (Spec (.of A)).residueField c) = 0 := by rw [← h₃]; exact ringChar.Nat.cast_ringChar
      rw [Nat.cast_one] at h₄
      exact absurd h₄ one_ne_zero
    · exact h₃
  · rintro ⟨hℓ, h⟩
    refine ⟨hℓ, fun P hP ↦ h ?_⟩
    have h₂ : ((ℓ : ℕ) : (Spec (.of A)).residueField P) = 0 := by rw [← hP]; exact ringChar.Nat.cast_ringChar
    rw [hres] at h₂
    have h₃ : ((ℓ : ℕ) : ResidueField A) = 0 := (hcp ℓ).1 (IsLocalRing.le_maximalIdeal P.isPrime.ne_top h₂)
    rw [hcl]
    rcases (Nat.dvd_prime hℓ).1 ((ringChar.spec _ ℓ).1 h₃) with h₄ | h₄
    · have h₅ : ((1 : ℕ) : ResidueField A) = 0 := by rw [← h₄]; exact ringChar.Nat.cast_ringChar
      rw [Nat.cast_one] at h₅
      exact absurd h₅ one_ne_zero
    · exact h₄.symm

end Primes

section Transfer

variable {A : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A] [HenselianLocalRing A] [IsSepClosed (ResidueField A)] [CharZero A] {X : Scheme.{u}}
  {f : X ⟶ Spec (.of A)} [IsProper f] [SmoothOfRelativeDimension 1 f] [GeometricallyConnected f] {n : ℕ} {s : Fin n → (Spec (.of A) ⟶ X)}
  (hs : ∀ j, s j ≫ f = 𝟙 _) (hinj : Function.Injective fun j ↦ s j (closedPoint A)) {U : X.Opens} (hU : (U : Set X) = (⋃ j, Set.range (s j))ᶜ)
  -- the closed fibre
  {k : Type u} [Field k] [IsAlgClosed k] {φ₀ : A →+* k} [IsLocalHom φ₀] {X₀ : Scheme.{u}} {e₀ : X₀ ⟶ X} {f₀ : X₀ ⟶ Spec (.of k)}
  (sq₀ : IsPullback e₀ f₀ f (Spec.map (CommRingCat.ofHom φ₀))) {x₀ : Fin n → (Spec (.of k) ⟶ X₀)} (hx₀ : ∀ j, x₀ j ≫ f₀ = 𝟙 _)
  (hxe₀ : ∀ j, x₀ j ≫ e₀ = Spec.map (CommRingCat.ofHom φ₀) ≫ s j)
  -- the geometric generic fibre
  {K : Type u} [Field K] [IsAlgClosed K] [CharZero K] {φ₁ : A →+* K} {X₁ : Scheme.{u}} {e₁ : X₁ ⟶ X} {f₁ : X₁ ⟶ Spec (.of K)}
  (sq₁ : IsPullback e₁ f₁ f (Spec.map (CommRingCat.ofHom φ₁))) {x₁ : Fin n → (Spec (.of K) ⟶ X₁)} (hx₁ : ∀ j, x₁ j ≫ f₁ = 𝟙 _)
  (hxe₁ : ∀ j, x₁ j ≫ e₁ = Spec.map (CommRingCat.ofHom φ₁) ≫ s j)

include hs hinj hU sq₀ in
omit [CharZero A] in
/-- `π₁^L(U_s) → π₁^L(U)` is bijective for the closed fibre. -/
theorem bijective_proLMap_closedFibre_compl_sections {Ω : Type u} [Field Ω] [IsSepClosed Ω] (ξ : Spec (.of Ω) ⟶ (e₀ ⁻¹ᵁ U : Scheme.{u})) :
    Function.Bijective (proLMap (primesInvertibleOn (Spec (.of A))) (FundamentalGroup.map (e₀ ∣_ U) ξ) (FundamentalGroup.continuous_map (e₀ ∣_ U) ξ)) := by
  have hsm : Smooth f := SmoothOfRelativeDimension.smooth 1 f
  have hY : IsNormalCrossingsSupport f (U : Set X)ᶜ := isNormalCrossingsSupport_sections f hs hinj hU
  have hX : (U : Set X) = ((U : Set X)ᶜ)ᶜ := (compl_compl _).symm
  have hstrict : IsStrictlyHenselian (CommRingCat.of A) := { toHenselianLocalRing := ‹HenselianLocalRing A›, isSepClosed_residueField := inferInstance }
  have hnoeth : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  have hconn : GeometricallyConnected (U.ι ≫ f) := geometricallyConnected_of_isNormalCrossingsSupport hY hX
  have hsq : IsPullback (e₀ ∣_ U) ((e₀ ⁻¹ᵁ U).ι ≫ f₀) (U.ι ≫ f) (Spec.map (CommRingCat.ofHom φ₀)) := (isPullback_morphismRestrict e₀ U).paste_vert sq₀
  have hc₀ : ConnectedSpace (e₀ ⁻¹ᵁ U : Scheme.{u}) := GeometricallyConnected.geometrically_connectedSpace (f := U.ι ≫ f) _ _ _ hsq
  have hloc : IsLocalHom (CommRingCat.ofHom φ₀).hom := ‹IsLocalHom φ₀›
  have hsep : IsSepClosed k := inferInstance
  have hconnA : ConnectedSpace ↥(Spec (.of A)) := inferInstanceAs (ConnectedSpace (PrimeSpectrum A))
  have hsmU : Smooth (U.ι ≫ f) := inferInstance
  have hopen : UniversallyOpen (U.ι ≫ f) := inferInstance
  have hcU : ConnectedSpace (U : Scheme.{u}) := GeometricallyConnected.connectedSpace (U.ι ≫ f) (U.ι ≫ f).isOpenMap
  exact bijective_proLMap_of_isNormalCrossingsSupport hY hX hsq ξ

include hs hinj hU sq₁ in
omit [CharZero A] [CharZero K] in
/-- `π₁^L(U_η) → π₁^L(U)` is bijective for each geometric fibre. -/
theorem bijective_proLMap_geometricFibre_compl_sections {Ω : Type u} [Field Ω] [IsSepClosed Ω] (ξ : Spec (.of Ω) ⟶ (e₁ ⁻¹ᵁ U : Scheme.{u})) :
    Function.Bijective (proLMap (primesInvertibleOn (Spec (.of A))) (FundamentalGroup.map (e₁ ∣_ U) ξ) (FundamentalGroup.continuous_map (e₁ ∣_ U) ξ)) := by
  have hsm : Smooth f := SmoothOfRelativeDimension.smooth 1 f
  have hY : IsNormalCrossingsSupport f (U : Set X)ᶜ := isNormalCrossingsSupport_sections f hs hinj hU
  have hX : (U : Set X) = ((U : Set X)ᶜ)ᶜ := (compl_compl _).symm
  have hstrict : IsStrictlyHenselian (CommRingCat.of A) := { toHenselianLocalRing := ‹HenselianLocalRing A›, isSepClosed_residueField := inferInstance }
  have hconn : GeometricallyConnected (U.ι ≫ f) := geometricallyConnected_of_isNormalCrossingsSupport hY hX
  have hsq : IsPullback (e₁ ∣_ U) ((e₁ ⁻¹ᵁ U).ι ≫ f₁) (U.ι ≫ f) (Spec.map (CommRingCat.ofHom φ₁)) := (isPullback_morphismRestrict e₁ U).paste_vert sq₁
  have hc₁ : ConnectedSpace (e₁ ⁻¹ᵁ U : Scheme.{u}) := GeometricallyConnected.geometrically_connectedSpace (f := U.ι ≫ f) _ _ _ hsq
  have hc₂ : ConnectedSpace ↥(pullback (U.ι ≫ f) (Spec.map (CommRingCat.ofHom φ₁))) := Scheme.connectedSpace_of_iso hsq.isoPullback.symm
  have hnoethA : IsNoetherianRing (CommRingCat.of A) := inferInstanceAs (IsNoetherianRing A)
  exact bijective_proLMap_map_iso_comp hsq.isoPullback.hom (pullback.fst _ _) (e₁ ∣_ U) hsq.isoPullback_hom_fst ξ
    (bijective_proLMap_geometricFibre_of_isNormalCrossingsSupport hY (Spec.map (CommRingCat.ofHom φ₁)) (ξ ≫ hsq.isoPullback.hom))

include hs hinj hU sq₀ hx₀ hxe₀ sq₁ hx₁ hxe₁ in
/-- **XIII.2.12, from the generic fibre to the closed fibre.** Let `A` be a strictly henselian discrete valuation ring of characteristic `0`, `f : X ⟶ Spec A` a proper smooth
relative curve with connected geometric fibres, and `U` the complement of disjoint sections `s₁, …, sₙ`. If the conclusion of XIII.2.12 for `π₁^{p'}` holds for the geometric generic
fibre of `U`, then it holds for the closed fibre (over an algebraically closed field). -/
theorem tameCurvePrimeToPConclusion_of_geometricFibre {g : ℕ} {Ω₁ : Type u} [Field Ω₁] [IsSepClosed Ω₁] {ξ₁ : Spec (.of Ω₁) ⟶ (e₁ ⁻¹ᵁ U : Scheme.{u})}
    (h : TameCurvePrimeToPConclusion K X₁ g n (fun j ↦ x₁ j (closedPoint K)) (e₁ ⁻¹ᵁ U) Ω₁ ξ₁) {Ω₀ : Type u} [Field Ω₀] [IsSepClosed Ω₀]
    (ξ₀ : Spec (.of Ω₀) ⟶ (e₀ ⁻¹ᵁ U : Scheme.{u})) :
    TameCurvePrimeToPConclusion k X₀ g n (fun j ↦ x₀ j (closedPoint k)) (e₀ ⁻¹ᵁ U) Ω₀ ξ₀ := by
  have hsm : Smooth f := SmoothOfRelativeDimension.smooth 1 f
  have hY : IsNormalCrossingsSupport f (U : Set X)ᶜ := isNormalCrossingsSupport_sections f hs hinj hU
  have hX : (U : Set X) = ((U : Set X)ᶜ)ᶜ := (compl_compl _).symm
  have hnoeth : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  have hconn : GeometricallyConnected (U.ι ≫ f) := geometricallyConnected_of_isNormalCrossingsSupport hY hX
  have hsq₀ : IsPullback (e₀ ∣_ U) ((e₀ ⁻¹ᵁ U).ι ≫ f₀) (U.ι ≫ f) (Spec.map (CommRingCat.ofHom φ₀)) := (isPullback_morphismRestrict e₀ U).paste_vert sq₀
  have hc₀ : ConnectedSpace (e₀ ⁻¹ᵁ U : Scheme.{u}) := GeometricallyConnected.geometrically_connectedSpace (f := U.ι ≫ f) _ _ _ hsq₀
  have hconnA : ConnectedSpace ↥(Spec (.of A)) := inferInstanceAs (ConnectedSpace (PrimeSpectrum A))
  have hsmU : Smooth (U.ι ≫ f) := inferInstance
  have hopen : UniversallyOpen (U.ι ≫ f) := inferInstance
  have hcU : ConnectedSpace (U : Scheme.{u}) := GeometricallyConnected.connectedSpace (U.ι ≫ f) (U.ι ≫ f).isOpenMap
  choose W hW hsW τ hUW hτ using fun j ↦ exists_chart_compl_sections f hs hinj hU j
  -- the set of primes
  have hL : primesInvertibleOn (Spec (.of A)) = primesDifferentFrom (ringChar k) := primesInvertibleOn_spec_eq A φ₀
  set L := primesDifferentFrom (ringChar k)
  have hLK : L ⊆ primesDifferentFrom (ringChar K) := fun ℓ hℓ ↦ ⟨hℓ.1, by rw [ringChar.eq_zero]; exact hℓ.1.ne_zero⟩
  -- the maps of fundamental groups
  obtain ⟨δ⟩ := etalePaths.nonempty Ω₁ Ω₀ (ξ₁ ≫ e₁ ∣_ U) (ξ₀ ≫ e₀ ∣_ U)
  let E : etaleFundamentalGroup Ω₁ (ξ₁ ≫ e₁ ∣_ U) ≃ₜ* etaleFundamentalGroup Ω₀ (ξ₀ ≫ e₀ ∣_ U) := etaleFundamentalGroup.continuousMulEquivOfPath Ω₁ Ω₀ δ
  let ψ₁ : etaleFundamentalGroup Ω₁ ξ₁ →* etaleFundamentalGroup Ω₀ (ξ₀ ≫ e₀ ∣_ U) := E.toMulEquiv.toMonoidHom.comp (etaleFundamentalGroup.map Ω₁ (e₁ ∣_ U) ξ₁)
  have hψ₁ : Continuous ψ₁ := E.continuous.comp (etaleFundamentalGroup.continuous_map Ω₁ (e₁ ∣_ U) ξ₁)
  have hb₁ : Function.Bijective (proLMap L ψ₁ hψ₁) := by
    have h₁ := bijective_proLMap_geometricFibre_compl_sections hs hinj hU sq₁ ξ₁
    rw [hL] at h₁
    exact bijective_proLMap_comp h₁ (bijective_proLMap_of_continuousMulEquiv (L := L) E E.continuous) hψ₁ fun _ ↦ rfl
  let ψ₂ := etaleFundamentalGroup.map Ω₀ (e₀ ∣_ U) ξ₀
  have hψ₂ : Continuous ψ₂ := etaleFundamentalGroup.continuous_map Ω₀ (e₀ ∣_ U) ξ₀
  have hb₂ : Function.Bijective (proLMap L ψ₂ hψ₂) := by
    have h₁ := bijective_proLMap_closedFibre_compl_sections hs hinj hU sq₀ ξ₀
    rw [hL] at h₁
    exact h₁
  -- the generic fibre
  obtain ⟨x, y, σ, hxyσ, hin⟩ := h
  choose Ω' hΩ' hΩ's xb H hxb hH hHσ using hin
  -- inertia groups of the closed fibre
  have hf₀ : SmoothOfRelativeDimension 1 f₀ := ExposeX.smoothOfRelativeDimension_baseChange 1 sq₀ ‹_›
  have hsm₀ : Smooth f₀ := SmoothOfRelativeDimension.smooth 1 f₀
  have hcX₀ : ConnectedSpace X₀ := GeometricallyConnected.geometrically_connectedSpace (f := f) _ _ _ sq₀
  obtain ⟨hint₀, -⟩ := isIntegral_and_isNormalScheme_of_smooth_field f₀
  have hne₀ : ((e₀ ⁻¹ᵁ U : X₀.Opens) : Set X₀).Nonempty := ⟨_, (ξ₀ (closedPoint Ω₀)).2⟩
  choose H₀ hH₀ using fun j ↦ exists_isInertiaSubgroupAt (e₀ ⁻¹ᵁ U) hne₀ (x₀ j) ξ₀
  have hpt₀ (j) : (x₀ j).imagePoint = x₀ j (closedPoint k) := ((x₀ j).apply_eq_imagePoint _).symm
  -- the comparison of inertia groups
  have hconj (j) : ∃ γ : etaleFundamentalGroup Ω₀ (ξ₀ ≫ e₀ ∣_ U), MulAut.conj γ • (H₀ j).map ψ₂ = (H j).map ψ₁ := by
    have hT := connectedSpace_pullback_sectionClosedPoint (hs j) (hW j) (hsW j) (hτ j) (hUW j)
    have h₁ : IsInertiaSubgroupAt U (sectionClosedPoint (s j)) (ξ₀ ≫ e₀ ∣_ U) ((H₀ j).map ψ₂) :=
      isInertiaSubgroupAt_map_of_section (hs j) sq₀ (hx₀ j) (hxe₀ j) (hW j) (hsW j) (hτ j) (hUW j) (hpt₀ j) (hH₀ j)
    have h₂ : IsInertiaSubgroupAt U (sectionClosedPoint (s j)) (ξ₁ ≫ e₁ ∣_ U) ((H j).map (etaleFundamentalGroup.map Ω₁ (e₁ ∣_ U) ξ₁)) :=
      isInertiaSubgroupAt_map_of_section (hs j) sq₁ (hx₁ j) (hxe₁ j) (hW j) (hsW j) (hτ j) (hUW j) (hxb j) (hH j)
    have h₃ := h₂.map_path δ
    have h₄ : ((H j).map (etaleFundamentalGroup.map Ω₁ (e₁ ∣_ U) ξ₁)).map (etaleFundamentalGroup.continuousMulEquivOfPath Ω₁ Ω₀ δ).toMonoidHom = (H j).map ψ₁ :=
      Subgroup.map_map _ _ _
    rw [h₄] at h₃
    exact h₁.exists_conj_eq h₃
  obtain ⟨x', y', σ', h', hin'⟩ := exists_isProLSurfaceGroup_of_bijective_proLMap hb₁ hb₂ (hxyσ.mono hLK)
    (fun j ↦ topologicalClosure_sup_eq_of_le (hHσ j) (proLKernel_le_of_subset hLK)) hconj
  refine ⟨x', y', σ', h', fun j ↦ ?_⟩
  obtain ⟨γ, hγ⟩ := hin' j
  exact ⟨k, inferInstance, inferInstance, x₀ j, _, hpt₀ j, (hH₀ j).conj γ, hγ⟩

end Transfer

end SGA.SGA1.ExposeXIII
