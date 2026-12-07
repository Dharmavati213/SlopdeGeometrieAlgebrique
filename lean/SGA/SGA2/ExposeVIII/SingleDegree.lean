/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA2.ExposeVIII.ChartFiniteness
import SGA.Foundations.Cohomology.LocalCohomologySheaf
import StacksFrontier.AlgebraicGeometry.DerivedPushforward.IsoTransport
import StacksFrontier.AlgebraicGeometry.LocalCohomology.PushforwardCoherence.CutoffCriterionAffine
import StacksFrontier.AlgebraicGeometry.LocalCohomology.PushforwardCoherence.DepthDimensionCriterionGlobal
import StacksFrontier.AlgebraicGeometry.Modules.CoherentLocal

/-!
# SGA 2, Exposé VIII, 2.1: the finiteness theorem in one degree

This file proves `FinitenessTheoremStatement` (SGA 2 VIII.2.1) and the implication c) ⇒ b) of
VIII.2.2: on a scheme locally immersible in a regular scheme, if `H^{i-1}(F_x) = 0` at the points
`x ∈ U` with `c(x) = 1`, then `ℋⁱ_Y(F)` is coherent (`isCoherent_localCohomology_of_codimOne`).

The question is local on `X`, so it is enough to treat an affine open `V` whose ring is a quotient
of a regular ring. There `R^{i-1} j_*(F|_U)` is coherent if and only if the module `H^i_I(Γ(V, F))`
is finite ([Stacks, Tag 0BK0]), which is `finite_localCohomologyModule_chartModule`.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry IsLocalRing TopologicalSpace
open Stacks.LocalCohomologySequence

attribute [local instance 10000] HasDerivedCategory.standard

namespace SGA.SGA2.ExposeVIII

/-- Modules on a scheme are isomorphic if their restrictions along an isomorphism are. -/
theorem nonempty_iso_of_restrict_iso {W W' : Scheme.{u}} (a : W ≅ W') {G H : W'.Modules}
    (e : (Scheme.Modules.restrictFunctor a.hom).obj G ≅
      (Scheme.Modules.restrictFunctor a.hom).obj H) : Nonempty (G ≅ H) := by
  have t : ∀ Z : W'.Modules, Z ≅ (Scheme.Modules.restrictFunctor a.inv).obj
      ((Scheme.Modules.restrictFunctor a.hom).obj Z) := fun Z =>
    (Scheme.Modules.restrictFunctorId.app Z).symm ≪≫
      (Scheme.Modules.restrictFunctorCongr a.inv_hom_id.symm).app Z ≪≫
      (Scheme.Modules.restrictFunctorComp a.inv a.hom).app Z
  exact ⟨t G ≪≫ (Scheme.Modules.restrictFunctor a.inv).mapIso e ≪≫ (t H).symm⟩

/-- Change of the ideal in a finiteness statement. -/
private lemma finite_localCohomologyModule_congr {A : Type u} [CommRing A] {I J : Ideal A}
    (hI : I.FG) (hJ : J.FG) (h : J = I) (M : ModuleCat.{u} A) (i : ℤ)
    (hfin : Module.Finite A (Stacks.LocalCohomology.localCohomologyModule A J hJ M i)) :
    Module.Finite A (Stacks.LocalCohomology.localCohomologyModule A I hI M i) := by
  subst h
  exact hfin

/-- Finiteness of local cohomology over a quotient ring follows from finiteness over the ring. -/
theorem finite_localCohomologyModule_of_surjective {R A : Type u} [CommRing R] [CommRing A]
    (π : R →+* A) (hπ : Function.Surjective π) (I : Ideal A) (hI : I.FG) (hI' : (I.comap π).FG)
    (M : ModuleCat.{u} A) (i : ℤ)
    (h : Module.Finite R (Stacks.LocalCohomology.localCohomologyModule R (I.comap π) hI'
      ((ModuleCat.restrictScalars π).obj M) i)) :
    Module.Finite A (Stacks.LocalCohomology.localCohomologyModule A I hI M i) := by
  have e := Stacks.LocalCohomology.localCohomologyModuleRestrictScalarsIso.{u, u} π (I.comap π)
    hI' M i
  have h' : Module.Finite R ((ModuleCat.restrictScalars π).obj
      (Stacks.LocalCohomology.localCohomologyModule A ((I.comap π).map π) (hI'.map π) M i)) :=
    Module.Finite.equiv e.toLinearEquiv
  exact finite_localCohomologyModule_congr hI (hI'.map π) (Ideal.map_comap_of_surjective π hπ I) M i
    ((SGA.SGA2.ExposeV.restrictScalars_finite_iff_of_surjective π hπ _).mp h')

/-- **SGA 2 VIII.2.1 on a chart**: if `H^{i-1}(F_x) = 0` at the points `x ∈ U` with `c(x) = 1`, then
`R^{i-1} j_*(F|_U)` is coherent over an affine open `V` whose ring is a quotient of a regular
ring. -/
theorem isCoherent_rightDerived_morphismRestrict {X : Scheme.{u}} [IsLocallyNoetherian X]
    (U : X.Opens) (F : X.Modules) [F.IsCoherent] (p : ℕ)
    (hc : ∀ x ∈ U, codimInClosure (U : Set X)ᶜ x = 1 →
      IsZero ((localCohomology (maximalIdeal (X.presheaf.stalk x)) p).obj
        (ModuleCat.of (X.presheaf.stalk x) (F.presheaf.stalk x))))
    {V : X.Opens} (hV : IsAffineOpen V) {B : Type u} [CommRing B] [IsRegularRing (ULift.{0} B)]
    (π : ULift.{0} B →+* Γ(X, V)) (hπ : Function.Surjective π) :
    (((Scheme.Modules.pushforward (U.ι ∣_ V)).rightDerived p).obj
      ((Scheme.Modules.restrictFunctor (U.ι ⁻¹ᵁ V).ι).obj
        ((Scheme.Modules.restrictFunctor U.ι).obj F))).IsCoherent := by
  have hnA : IsNoetherianRing Γ(X, V) := IsLocallyNoetherian.component_noetherian ⟨V, hV⟩
  have hVN : IsLocallyNoetherian V.toScheme := isLocallyNoetherian_of_isOpenImmersion V.ι
  have : IsOpenImmersion hV.fromSpec := hV.isOpenImmersion_fromSpec
  let N : (Spec Γ(X, V)).Modules := F.restrict hV.fromSpec
  have hNcoh : N.IsCoherent :=
    Stacks.AlgebraicGeometry.ReflexiveModules.isCoherent_restrict_of_isOpenImmersion hV.fromSpec F
      inferInstance
  have hNqc : N.IsQuasicoherent :=
    (Stacks.AlgebraicGeometry.CoherentTFAE.isQuasicoherent_isFiniteType_of_isCoherent N).1
  let M : ModuleCat.{u} Γ(X, V) := moduleSpecΓFunctor.obj N
  let eM : M ≅ ModuleCat.of Γ(X, V) Γ(F, V) :=
    (AlgebraicGeometry.affineSectionsLinearEquiv F hV).toModuleIso
  have hFfin : Module.Finite Γ(X, V) Γ(F, V) := AlgebraicGeometry.moduleFinite_sections F ⟨V, hV⟩
  have hMfin : Module.Finite Γ(X, V) M := Module.Finite.equiv eM.toLinearEquiv.symm
  -- the ideal of the complement of `U` in `V`
  obtain ⟨I, hI⟩ := (PrimeSpectrum.isClosed_iff_zeroLocus_ideal
    ((hV.fromSpec ⁻¹ᵁ U : (Spec Γ(X, V)).Opens) : Set (Spec Γ(X, V)))ᶜ).mp
      (hV.fromSpec ⁻¹ᵁ U).isOpen.isClosed_compl
  have hmemI : ∀ z : PrimeSpectrum Γ(X, V), hV.fromSpec.base z ∈ U ↔ ¬ I ≤ z.asIdeal := by
    intro z
    have h1 : z ∈ ((hV.fromSpec ⁻¹ᵁ U : (Spec Γ(X, V)).Opens) : Set (Spec Γ(X, V)))ᶜ ↔
        I ≤ z.asIdeal := Set.ext_iff.mp hI z
    exact not_iff_not.mp (by rw [not_not]; exact h1)
  let W : (Spec Γ(X, V)).Opens := zeroLocusCompl I
  have hWmem : ∀ z : PrimeSpectrum Γ(X, V), z ∈ W ↔ hV.fromSpec.base z ∈ U := fun z => by
    rw [hmemI z]; exact Iff.rfl
  -- `U ∩ V` is isomorphic to `W`
  have hrange : Set.range ((U.ι ∣_ V) ≫ hV.isoSpec.hom).base = Set.range W.ι.base := by
    rw [Scheme.Opens.range_ι]
    ext z
    constructor
    · rintro ⟨w, rfl⟩
      refine (hWmem (hV.isoSpec.hom.base ((U.ι ∣_ V).base w))).mpr ?_
      have h1 : hV.fromSpec.base (hV.isoSpec.hom.base ((U.ι ∣_ V).base w)) =
          ((U.ι ∣_ V).base w).1 := hV.fromSpec_primeIdealOf ((U.ι ∣_ V).base w)
      rw [h1, morphismRestrict_base_coe]
      exact ((U.ι ⁻¹ᵁ V).ι.base w).2
    · intro hz
      have hzU : hV.fromSpec.base z ∈ U := (hWmem z).mp hz
      let v := hV.isoSpec.inv.base z
      have hv : hV.isoSpec.hom.base v = z := Scheme.inv_hom_apply hV.isoSpec z
      have hvU : v.1 ∈ U := hzU
      let w : (U.ι ⁻¹ᵁ V).toScheme := ⟨⟨v.1, hvU⟩, v.2⟩
      refine ⟨w, ?_⟩
      change hV.isoSpec.hom.base ((U.ι ∣_ V).base w) = z
      rw [← hv]
      congr 1
      exact Subtype.ext (morphismRestrict_base_coe U.ι V w)
  let a : (U.ι ⁻¹ᵁ V).toScheme ≅ W.toScheme :=
    IsOpenImmersion.isoOfRangeEq ((U.ι ∣_ V) ≫ hV.isoSpec.hom) W.ι hrange
  have ha : a.hom ≫ W.ι = (U.ι ∣_ V) ≫ hV.isoSpec.hom := IsOpenImmersion.isoOfRangeEq_hom_fac _ _ _
  have hrel : a.hom ≫ W.ι ≫ hV.fromSpec = (U.ι ⁻¹ᵁ V).ι ≫ U.ι := by
    rw [reassoc_of% ha]
    have h1 : hV.isoSpec.hom ≫ hV.fromSpec = V.ι := by
      change hV.isoSpec.hom ≫ hV.isoSpec.inv ≫ V.ι = V.ι
      rw [Iso.hom_inv_id_assoc]
    rw [h1, morphismRestrict_ι]
  -- the module on `W`
  let H : W.toScheme.Modules := (tilde M).restrict W.ι
  let E : (U.ι ⁻¹ᵁ V).toScheme.Modules := (Scheme.Modules.restrictFunctor (U.ι ⁻¹ᵁ V).ι).obj
    ((Scheme.Modules.restrictFunctor U.ι).obj F)
  have hNiso : IsIso N.fromTildeΓ :=
    Scheme.Modules.isIso_fromTildeΓ_of_isQuasicoherent N
  let eN : tilde M ≅ N := @asIso _ _ _ _ N.fromTildeΓ hNiso
  have e₁ : (Scheme.Modules.restrictFunctor a.hom).obj H ≅ E :=
    (Scheme.Modules.restrictFunctor a.hom).mapIso
        ((Scheme.Modules.restrictFunctor W.ι).mapIso eN ≪≫
          ((Scheme.Modules.restrictFunctorComp W.ι hV.fromSpec).app F).symm) ≪≫
      ((Scheme.Modules.restrictFunctorComp a.hom (W.ι ≫ hV.fromSpec)).app F).symm ≪≫
      (Scheme.Modules.restrictFunctorCongr hrel).app F ≪≫
      (Scheme.Modules.restrictFunctorComp (U.ι ⁻¹ᵁ V).ι U.ι).app F
  have haop : IsOpenImmersion a.hom := inferInstance
  have hcounit : IsIso (Scheme.Modules.restrictAdjunction a.hom).counit := inferInstance
  obtain ⟨e₂⟩ := nonempty_iso_of_restrict_iso a
    ((asIso (Scheme.Modules.restrictAdjunction a.hom).counit).app E ≪≫ e₁.symm :
      (Scheme.Modules.restrictFunctor a.hom).obj ((Scheme.Modules.pushforward a.hom).obj E) ≅
        (Scheme.Modules.restrictFunctor a.hom).obj H)
  -- finiteness of the local cohomology module
  have hfin := finite_localCohomologyModule_chartModule U F (p + 1) (by omega)
    (by simpa using hc) hV π hπ I (fun x hx => by
      rw [← hmemI (hV.primeIdealOf ⟨x, hx⟩)]
      have := hV.fromSpec_primeIdealOf ⟨x, hx⟩
      change _ ↔ hV.fromSpec (hV.primeIdealOf ⟨x, hx⟩) ∈ U
      rw [this])
  have hfinA := finite_localCohomologyModule_of_surjective π hπ I (IsNoetherian.noetherian I) _
    (ModuleCat.of Γ(X, V) Γ(F, V)) ((p + 1 : ℕ) : ℤ) hfin
  have hfinM : Module.Finite Γ(X, V) (Stacks.LocalCohomology.localCohomologyModule Γ(X, V) I
      (IsNoetherian.noetherian I) M ((p + 1 : ℕ) : ℤ)) := by
    have e := (DerivedCategory.homologyFunctor (ModuleCat.{u} Γ(X, V)) ((p + 1 : ℕ) : ℤ)).mapIso
      ((Dualizing.derivedPowerTorsionProperty Γ(X, V) I (IsNoetherian.noetherian I)).ι.mapIso
        ((Dualizing.localCohomologyFunctor Γ(X, V) I (IsNoetherian.noetherian I)).mapIso
          ((DerivedCategory.singleFunctor (ModuleCat.{u} Γ(X, V)) 0).mapIso eM)))
    exact Module.Finite.equiv e.toLinearEquiv.symm
  have hfinS := Module.Finite.equiv
    (Stacks.LocalCohomology.localCohomologyWithSupportInIsoLocalCohomologyModule Γ(X, V) I
      (IsNoetherian.noetherian I) M ((p + 1 : ℕ) : ℤ)).toLinearEquiv.symm
  have hcohH : (((Scheme.Modules.pushforward W.ι).rightDerived p).obj H).IsCoherent :=
    (isCoherent_rightDerived_iff_finite_localCohomology I M p).mpr hfinS
  refine (Stacks.AlgebraicGeometry.DerivedPushforward.isCoherent_rightDerived_transport_iff
    (U.ι ∣_ V) W.ι a hV.isoSpec ha p E).mpr ?_
  have := hcohH
  exact Stacks.AlgebraicGeometry.CoherentDevissage.isCoherent_of_iso
    (((Scheme.Modules.pushforward W.ι).rightDerived p).mapIso e₂)

/-- **The finiteness theorem in one degree**, for the derived direct images: if `X` is locally
immersible in a regular scheme and `H^p(F_x) = 0` at the points `x ∈ U` with `c(x) = 1`, then
`R^p j_*(F|_U)` is coherent. -/
theorem isCoherent_rightDerived_of_codimOne {X : Scheme.{u}} [IsLocallyNoetherian X]
    (hX : X.IsLocallyImmersibleInRegular) (U : X.Opens) (F : X.Modules) [F.IsCoherent] (p : ℕ)
    (hc : ∀ x ∈ U, codimInClosure (U : Set X)ᶜ x = 1 →
      IsZero ((localCohomology (maximalIdeal (X.presheaf.stalk x)) p).obj
        (ModuleCat.of (X.presheaf.stalk x) (F.presheaf.stalk x)))) :
    (((Scheme.Modules.pushforward U.ι).rightDerived p).obj
      ((Scheme.Modules.restrictFunctor U.ι).obj F)).IsCoherent := by
  let FU := (Scheme.Modules.restrictFunctor U.ι).obj F
  have hUN : IsLocallyNoetherian U.toScheme := isLocallyNoetherian_of_isOpenImmersion U.ι
  have hFU : FU.IsCoherent :=
    Stacks.AlgebraicGeometry.ReflexiveModules.isCoherent_restrict_of_isOpenImmersion U.ι F
      inferInstance
  have hqc : FU.IsQuasicoherent :=
    (Stacks.AlgebraicGeometry.CoherentTFAE.isQuasicoherent_isFiniteType_of_isCoherent FU).1
  -- over a chart
  have hloc : ∀ x : X, ∃ V : X.Opens, x ∈ V ∧
      (((Scheme.Modules.pushforward (U.ι ∣_ V)).rightDerived p).obj
        ((Scheme.Modules.restrictFunctor (U.ι ⁻¹ᵁ V).ι).obj FU)).IsCoherent := by
    intro x
    obtain ⟨V, hV, hxV, R, _, _, π, hπ⟩ := exists_regularChart hX x
    have hR : IsRegularRing (ULift.{0} R) := IsRegularRing.of_ringEquiv ULift.ringEquiv.symm
    exact ⟨V, hxV, isCoherent_rightDerived_morphismRestrict U F p hc hV
      (π.comp (ULift.ringEquiv : ULift.{0} R ≃+* R).toRingHom)
      (hπ.comp (ULift.ringEquiv : ULift.{0} R ≃+* R).surjective)⟩
  choose V hxV hcohV using hloc
  refine AlgebraicGeometry.Modules.isCoherent_of_restrict _ V
    (top_unique fun x _ => Opens.mem_iSup.mpr ⟨x, hxV x⟩) fun x => ?_
  have h4 : (((Scheme.Modules.pushforward (U.ι ∣_ V x)).rightDerivedPlus (p : ℤ)).obj
      ((Scheme.Modules.restrictFunctor (U.ι ⁻¹ᵁ V x).ι).obj FU)).IsCoherent := by
    have := hcohV x
    exact Stacks.AlgebraicGeometry.CoherentDevissage.isCoherent_of_iso
      ((Stacks.DerivedIndexing.rightDerivedIso
        (Scheme.Modules.pushforward (U.ι ∣_ V x)) p).app _).symm
  have h3 : ((Scheme.Modules.restrictFunctor (V x).ι).obj
      (((Scheme.Modules.pushforward U.ι).rightDerivedPlus (p : ℤ)).obj FU)).IsCoherent := by
    have := h4
    exact Stacks.AlgebraicGeometry.CoherentDevissage.isCoherent_of_iso
      (Stacks.AlgebraicGeometry.SchemeHigherDirectImage.rightDerivedPlusRestrictObjIso
        U.ι (V x) p FU).symm
  have := h3
  exact Stacks.AlgebraicGeometry.CoherentDevissage.isCoherent_of_iso
    ((Scheme.Modules.restrictFunctor (V x).ι).mapIso
      ((Stacks.DerivedIndexing.rightDerivedIso (Scheme.Modules.pushforward U.ι) p).app FU))

/-- `ℋ^{p+1}_Z(F)` is coherent if `R^p j_*(F|_V)` is, `V` the complement of `Z` ([Stacks, Tag
0A45]). -/
theorem isCoherent_localCohomology_succ_openComplementOf {X : Scheme.{u}} [IsLocallyNoetherian X]
    (Z : Set X) (hZ : IsClosed Z) (F : X.Modules) [hF : F.IsCoherent] (p : ℕ)
    (h : (((Scheme.Modules.pushforward
      (Scheme.Modules.openComplementOf Z hZ).ι).rightDerived p).obj
      ((Scheme.Modules.restrictFunctor
        (Scheme.Modules.openComplementOf Z hZ).ι).obj F)).IsCoherent) :
    ((Scheme.Modules.localCohomology Z (p + 1)).obj F).IsCoherent := by
  open Stacks.AlgebraicGeometry.ProperMapping Stacks.AlgebraicGeometry.CoherentDevissage in
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · have := h
    have h0 : ((Scheme.Modules.pushforward (Scheme.Modules.openComplementOf Z hZ).ι).obj
        ((Scheme.Modules.restrictFunctor
          (Scheme.Modules.openComplementOf Z hZ).ι).obj F)).IsCoherent :=
      isCoherent_of_iso ((Scheme.Modules.pushforward
        (Scheme.Modules.openComplementOf Z hZ).ι).rightDerivedZeroIsoSelf.app _).symm
    have hC : (cokernel (Scheme.Modules.toPushforwardRestrict Z hZ F)).IsCoherent :=
      isCoherent_cokernel_modules hF h0 _
    have := hC
    exact isCoherent_of_iso (Scheme.Modules.localCohomologyOneIso Z hZ F)
  · have := h
    exact isCoherent_of_iso
      (Scheme.Modules.rightDerivedPushforwardRestrictIsoLocalCohomology Z hZ F p hp).symm

/-- **SGA 2 VIII.2.2, c) ⇒ b)**: if `X` is locally noetherian and locally immersible in a regular
scheme, `i ≥ 1` and `H^{i-1}(F_x) = 0` at the points `x ∈ U` with `c(x) = 1`, then `ℋⁱ_Y(F)` is
coherent, `Y = X ∖ U`. -/
theorem isCoherent_localCohomology_of_codimOne {X : Scheme.{u}} [IsLocallyNoetherian X]
    (hX : X.IsLocallyImmersibleInRegular) (U : X.Opens) (F : X.Modules) [F.IsCoherent] (i : ℕ)
    (hi : 1 ≤ i) (hc : ∀ x ∈ U, codimInClosure (U : Set X)ᶜ x = 1 →
      IsZero ((localCohomology (maximalIdeal (X.presheaf.stalk x)) (i - 1)).obj
        (ModuleCat.of (X.presheaf.stalk x) (F.presheaf.stalk x)))) :
    ((Scheme.Modules.localCohomology (U : Set X)ᶜ i).obj F).IsCoherent := by
  have hZ : IsClosed (U : Set X)ᶜ := U.isOpen.isClosed_compl
  have hU : Scheme.Modules.openComplementOf (U : Set X)ᶜ hZ = U :=
    TopologicalSpace.Opens.ext (compl_compl (U : Set X))
  have h := isCoherent_localCohomology_succ_openComplementOf (U : Set X)ᶜ hZ F (i - 1)
  rw [hU, Nat.sub_add_cancel hi] at h
  exact h (isCoherent_rightDerived_of_codimOne hX U F (i - 1) hc)

/-- **SGA 2 VIII.2.1.** Let `X` be locally noetherian and locally immersible in a regular scheme,
`Y ⊆ X` closed with complement `U`, `F` a coherent `𝒪_X`-module and `i ≥ 0`. If
`H^{i - c(x)}(F_x) = 0` for every `x ∈ U` (a condition only when `c(x) ≤ i`), then `ℋⁱ_Y(F)` is
coherent. (SGA allows any integer `i`; for `i < 0` both conditions are empty.) -/
theorem finitenessTheoremStatement : FinitenessTheoremStatement.{u} := by
  intro X _ hX U F _ i h
  rcases Nat.eq_zero_or_pos i with rfl | hi
  · exact (Scheme.Modules.forall_isCoherent_localCohomology_iff U F 0).mpr
      (fun j hj => absurd hj (Nat.not_lt_zero j)) 0 le_rfl
  · exact isCoherent_localCohomology_of_codimOne hX U F i hi fun x hx hcx =>
      vanishing_of_codimInClosure_eq_one U F i hi h x hx hcx

end SGA.SGA2.ExposeVIII
