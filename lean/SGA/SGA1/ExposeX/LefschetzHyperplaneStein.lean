/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeX.LefschetzHyperplane
import SGA.SGA1.ExposeI.NormalCoveringsScheme
import SGA.Foundations.Cohomology.GeometricConnectedness
import SGA.Foundations.Cohomology.SteinFactorization
import StacksFrontier.AlgebraicGeometry.FunctionField.SectionsIntersectionStalks
import StacksFrontier.Topology.Dimension.SpecializingSurjection

/-!
# SGA 1, Exposé X, 2.10 and 2.11 for an arbitrary morphism `g : X ⟶ ℙʳ_k`

SGA 1 X.2.10–2.11: let `X` be proper over an algebraically closed field `k`, irreducible and
normal, `g : X ⟶ ℙʳ_k` a morphism with `dim g(X) ≥ 2`, `H` a hyperplane and
`Y = X ×_{ℙʳ} H`. Then `Y` is connected, `π₁(Y) → π₁(X)` is surjective, and for every connected
étale covering `X'` of `X` the covering `Y' = X' ×_X Y` is connected.

`SGA.SGA1.ExposeX.LefschetzHyperplane` proves this when `g` is affine (e.g. finite), where
`X ×_{ℙʳ} H` is the zero scheme of a section of the ample sheaf `g^*𝒪(1)`. Here `g` is any
`k`-morphism, and the hypothesis is SGA's `dim g(X) ≥ 2`:

* `connectedSpace_hyperplaneSection_of_range`: `Y` is connected;
* `connectedSpace_pullback_hyperplaneSection_of_range`: X.2.11;
* `surjective_map_hyperplaneSection_of_range`: `π₁(Y) → π₁(X)` is surjective.

The reduction to the finite case is by Stein factorization, not by SGA's argument (Bertini's
theorem for the generic hyperplane and Zariski's connectedness theorem over the space of
hyperplanes). Let `X ⟶ Z ⟶ ℙʳ_k` be the Stein factorization of `g` (`g.normalization`,
EGA III 4.3.3, `AlgebraicGeometry.steinFactorizationStatement`). Then:

* `Z` is integral and normal (`isNormal_normalization`, from `isIntegrallyClosed_sections`:
  the sections of a normal integral scheme over any nonempty open are integrally closed);
* `Z` is finite over `ℙʳ_k` with image `g(X)`, so `dim Z ≥ dim g(X) ≥ 2`
  (`topologicalKrullDim_range_le`);
* so `Z ×_{ℙʳ} H` is connected (`connectedSpace_hyperplaneSection`, the finite case);
* `X ×_{ℙʳ} H = X ×_Z (Z ×_{ℙʳ} H) ⟶ Z ×_{ℙʳ} H` is closed and surjective with connected fibres
  (Zariski's connectedness theorem, `connectedSpace_pullback_of_isIso_app_of_isImmersion`), so
  `X ×_{ℙʳ} H` is connected (`connectedSpace_of_isClosedMap`).

A connected étale covering `X'` of `X` is again normal and integral with the same image in
`ℙʳ_k`, which gives X.2.11, and X.2.11 gives the surjectivity on `π₁`, as in SGA.

Compared with SGA: `k` is any field (SGA: algebraically closed); `ℙʳ_k` is
`Proj k[T₀, …, T_r]` with its structure morphism `projectiveSpaceToSpec k r`, `g` a morphism over
`k` and the hyperplane that of a linear form `l` (`Stacks.ProjectiveSpace.hyperplane l`; every `l`
is allowed, `l = 0` giving `Y = X`). `X.2.13` is not covered by this reduction; it is in
`LefschetzHyperplane` for `g` affine, in particular for SGA's immersions.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry

namespace SGA.SGA1.ExposeX

open SGA.SGA1.ExposeV

section Normal

/-- On an integral normal scheme, the sections over every nonempty open (affine or not) form an
integrally closed domain: inside the function field, `Γ(X, W)` is the intersection of the local
rings at the points of `W`, each of which is integrally closed. -/
theorem isIntegrallyClosed_sections {X : Scheme.{u}} [IsIntegral X] [IsNormal X] (W : X.Opens)
    [Nonempty W] : IsIntegrallyClosed Γ(X, W) := by
  have hinj : Function.Injective (algebraMap Γ(X, W) X.functionField) :=
    X.germToFunctionField_injective W
  have : FaithfulSMul Γ(X, W) X.functionField :=
    (faithfulSMul_iff_algebraMap_injective _ _).mpr hinj
  have : IsIntegrallyClosedIn Γ(X, W) X.functionField := by
    refine isIntegrallyClosedIn_iff.mpr ⟨hinj, fun {z} hz ↦ ?_⟩
    refine exists_germToFunctionField_eq_of_forall_mem_range X W z fun x ↦ ?_
    have := functionField_isScalarTower X W x
    exact (isIntegrallyClosed_iff X.functionField).mp (IsNormal.stalk_normal x.1)
      hz.tower_top
  exact .of_isIntegrallyClosedIn Γ(X, W) X.functionField

/-- The integral closure of a ring `R` in an integrally closed domain `S` is integrally closed. -/
theorem isIntegrallyClosed_integralClosure (R S : Type*) [CommRing R] [CommRing S] [IsDomain S]
    [Algebra R S] [IsIntegrallyClosed S] : IsIntegrallyClosed (integralClosure R S) := by
  have : IsIntegrallyClosedIn S (FractionRing S) :=
    (isIntegrallyClosed_iff_isIntegrallyClosedIn (FractionRing S)).mp inferInstance
  have : IsIntegralClosure (integralClosure R S) R (FractionRing S) :=
    .of_isIntegralClosure_of_isIntegrallyClosedIn R (integralClosure R S) S (FractionRing S)
  have : IsIntegrallyClosedIn (integralClosure R S) (FractionRing S) :=
    .of_isIntegralClosure (R := R)
  have : FaithfulSMul (integralClosure R S) (FractionRing S) :=
    (faithfulSMul_iff_algebraMap_injective _ _).mpr
      (IsIntegralClosure.algebraMap_injective _ R (FractionRing S))
  exact .of_isIntegrallyClosedIn (integralClosure R S) (FractionRing S)

/-- The local ring at a point of an affine open `V` whose ring of sections is an integrally closed
domain is integrally closed. -/
theorem isIntegrallyClosed_stalk_of_isAffineOpen {Z : Scheme.{u}} {V : Z.Opens}
    (hV : IsAffineOpen V) [IsDomain Γ(Z, V)] [IsIntegrallyClosed Γ(Z, V)] {z : Z} (hz : z ∈ V) :
    IsIntegrallyClosed (Z.presheaf.stalk z) := by
  let := TopCat.Presheaf.algebra_section_stalk Z.presheaf (⟨z, hz⟩ : V)
  have := hV.isLocalization_stalk ⟨z, hz⟩
  exact isIntegrallyClosed_of_isLocalization (Z.presheaf.stalk z)
    (hV.primeIdealOf ⟨z, hz⟩).asIdeal.primeCompl (Ideal.primeCompl_le_nonZeroDivisors _)

/-- The relative normalization of `Y` in an integral normal scheme `X` (for instance the middle
term of the Stein factorization of a proper `f : X ⟶ Y`) is normal. -/
theorem isNormal_normalization {X Y : Scheme.{u}} (f : X ⟶ Y) [QuasiCompact f] [QuasiSeparated f]
    [IsIntegral X] [IsNormal X] :
    IsNormal f.normalization := by
  refine ⟨fun z ↦ inferInstance, fun z ↦ ?_⟩
  obtain ⟨U, hU, hzU, -⟩ : ∃ U : Y.Opens, IsAffineOpen U ∧ f.fromNormalization z ∈ U ∧ U ≤ ⊤ :=
    TopologicalSpace.Opens.isBasis_iff_nbhd.mp Y.isBasis_affineOpens
      (show f.fromNormalization z ∈ (⊤ : Y.Opens) from trivial)
  have hV : IsAffineOpen (f.fromNormalization ⁻¹ᵁ U) := hU.preimage _
  have : Nonempty (f.fromNormalization ⁻¹ᵁ U) := ⟨⟨z, hzU⟩⟩
  have : Nonempty (f ⁻¹ᵁ U) := by
    obtain ⟨x, hx⟩ := f.toNormalization.denseRange.exists_mem_open
      (f.fromNormalization ⁻¹ᵁ U).isOpen ⟨z, hzU⟩
    refine ⟨⟨x, ?_⟩⟩
    change f x ∈ U
    rw [← f.toNormalization_fromNormalization, Scheme.Hom.comp_apply]
    exact hx
  let _ := (f.app U).hom.toAlgebra
  have : IsIntegrallyClosed Γ(X, f ⁻¹ᵁ U) := isIntegrallyClosed_sections _
  have : IsIntegrallyClosed (integralClosure Γ(Y, U) Γ(X, f ⁻¹ᵁ U)) :=
    isIntegrallyClosed_integralClosure _ _
  have : IsIntegrallyClosed Γ(f.normalization, f.fromNormalization ⁻¹ᵁ U) :=
    .of_equiv (f.normalizationObjIso hU).symm.commRingCatIsoToRingEquiv
  exact isIntegrallyClosed_stalk_of_isAffineOpen hV hzU

end Normal

section Connected

/-- A topological space with a continuous closed surjection onto a connected space, all of whose
fibres are connected, is connected. -/
theorem connectedSpace_of_isClosedMap {A B : Type*} [TopologicalSpace A] [TopologicalSpace B]
    [ConnectedSpace B] (p : A → B) (hc : Continuous p) (hcl : IsClosedMap p)
    (hs : Function.Surjective p) (hf : ∀ b, IsConnected (p ⁻¹' {b})) : ConnectedSpace A := by
  obtain ⟨b⟩ : Nonempty B := inferInstance
  obtain ⟨a, -⟩ := hs b
  refine connectedSpace_iff_connectedComponent.mpr ⟨a, ?_⟩
  rw [← (hcl.isQuotientMap hc hs).isCoinducing.preimage_connectedComponent hf a,
    PreconnectedSpace.connectedComponent_eq_univ, Set.preimage_univ]

/-- Zariski's connectedness theorem, transported along an immersion: let `h : X ⟶ Z` be proper with
`𝒪_Z ≅ h_* 𝒪_X`, over a locally noetherian `Z`, and `j : W ⟶ Z` an immersion with `W`
connected. Then `X ×_Z W` is connected: its projection to `W` is closed and surjective, with
fibres the fibres of `h`, which are connected. -/
theorem connectedSpace_pullback_of_isIso_app_of_isImmersion {X Z W : Scheme.{u}} (h : X ⟶ Z)
    [IsProper h] [IsLocallyNoetherian Z] (hh : ∀ V : Z.Opens, IsIso (h.app V)) (j : W ⟶ Z)
    [IsImmersion j] [ConnectedSpace W] : ConnectedSpace ↥(pullback h j) := by
  have : Surjective h := ⟨fun z ↦ by
    obtain ⟨x, hx⟩ := CohomologyAux.nonempty_preimage_singleton h hh z
    exact ⟨x, hx⟩⟩
  refine connectedSpace_of_isClosedMap (pullback.snd h j) (pullback.snd h j).continuous
    (pullback.snd h j).isClosedMap (pullback.snd h j).surjective fun w ↦ ?_
  have hpre : (pullback.snd h j : _ → _) ⁻¹' {w} =
      (pullback.fst h j : _ → _) ⁻¹' ((h : X → Z) ⁻¹' {j w}) := by
    ext p
    simp only [Set.mem_preimage, Set.mem_singleton_iff]
    rw [← Scheme.Hom.comp_apply, pullback.condition, Scheme.Hom.comp_apply]
    exact ⟨fun hp ↦ hp ▸ rfl, fun hp ↦ j.isEmbedding.injective hp⟩
  have hsub : (h : X → Z) ⁻¹' {j w} ⊆ Set.range (pullback.fst h j) := by
    rw [Scheme.Pullback.range_fst]
    rintro x (hx : h x = j w)
    exact ⟨w, hx.symm⟩
  have hconn := CohomologyAux.isConnected_preimage_singleton h hh (j w)
  rw [hpre]
  rw [← Set.image_preimage_eq_of_subset hsub] at hconn
  exact ⟨by simpa using hconn.nonempty,
    (pullback.fst h j).isEmbedding.isInducing.isPreconnected_image.mp hconn.isPreconnected⟩

end Connected

section Dimension

/-- A closed morphism `π : A ⟶ B` does not raise dimension onto its image:
`dim π(A) ≤ dim A`. -/
theorem topologicalKrullDim_range_le {A B : Scheme.{u}} (π : A ⟶ B) (hπ : IsClosedMap π) :
    topologicalKrullDim (Set.range π) ≤ topologicalKrullDim A := by
  have : QuasiSober (Set.range π) := hπ.isClosed_range.isClosedEmbedding_subtypeVal.quasiSober
  refine Topology.topologicalKrullDim_le_of_surjective_of_specializingMap_or_generalizingMap
    (Set.rangeFactorization π) (π.continuous.subtype_mk _) Set.rangeFactorization_surjective
    (Or.inl fun x y h ↦ ?_)
  have h' : π x ⤳ (y : B) := Topology.IsInducing.subtypeVal.specializes_iff.mpr h
  obtain ⟨x', hxx', hx'⟩ := hπ.specializingMap h'
  exact ⟨x', hxx', Subtype.ext hx'⟩

end Dimension

section Hyperplane

attribute [local instance] MvPolynomial.gradedAlgebra

variable (k : Type u) [Field k] {r : ℕ}

/-- The structure morphism `ℙʳ_k = Proj k[T₀, …, T_r] ⟶ Spec k`. -/
noncomputable abbrev projectiveSpaceToSpec (k : Type u) [Field k] (r : ℕ) :
    AlgebraicGeometry.Proj (MvPolynomial.homogeneousSubmodule (Fin (r + 1)) k) ⟶
      Spec (.of k) :=
  Proj.toSpecZero (MvPolynomial.homogeneousSubmodule (Fin (r + 1)) k) ≫
    Spec.map (CommRingCat.ofHom (algebraMap k
      ↥(MvPolynomial.homogeneousSubmodule (Fin (r + 1)) k 0)))

instance isProper_projectiveSpaceToSpec : IsProper (projectiveSpaceToSpec k r) := by
  have : IsFinite (Spec.map (CommRingCat.ofHom (algebraMap k
      ↥(MvPolynomial.homogeneousSubmodule (Fin (r + 1)) k 0)))) :=
    (IsFinite.SpecMap_iff _).mpr (RingHom.Finite.of_surjective _
      (MvPolynomial.algebraMap_homogeneousSubmodule_zero_surjective (Fin (r + 1)) k))
  infer_instance

variable {X : Scheme.{u}} (f : X ⟶ Spec (.of k)) [IsProper f]
  (g : X ⟶ AlgebraicGeometry.Proj (MvPolynomial.homogeneousSubmodule (Fin (r + 1)) k))
  (l : MvPolynomial.homogeneousSubmodule (Fin (r + 1)) k 1)

include f in
/-- X.2.10, first assertion, for every `k`-morphism `g`: let `X` be a normal integral scheme,
proper over a field `k`, `g : X ⟶ ℙʳ_k` a `k`-morphism with `dim g(X) ≥ 2`, and `H` the
hyperplane of a linear form `l`. Then `Y = X ×_{ℙʳ} H` is connected.

The proof is by the Stein factorization `X ⟶ Z ⟶ ℙʳ_k` of `g`: `Z` is normal and integral
(`isNormal_normalization`), finite over `ℙʳ_k` with image `g(X)`, so of dimension `≥ 2`, hence
`Z ×_{ℙʳ} H` is connected (`connectedSpace_hyperplaneSection`), and `X ×_{ℙʳ} H ⟶ Z ×_{ℙʳ} H`
is closed and surjective with connected fibres (Zariski's connectedness theorem). SGA's proof
goes through Bertini's theorem for the generic hyperplane instead.

Compared with SGA: `k` is any field (SGA: algebraically closed). -/
theorem connectedSpace_hyperplaneSection_of_range (hg : g ≫ projectiveSpaceToSpec k r = f)
    [IsIntegral X] (hX : ExposeI.IsNormalScheme X)
    (h2 : 2 ≤ topologicalKrullDim (Set.range g)) :
    ConnectedSpace ↥(pullback g (Stacks.ProjectiveSpace.hyperplane l).subschemeι) := by
  have : IsProper (g ≫ projectiveSpaceToSpec k r) := hg ▸ ‹IsProper f›
  have : IsProper g := IsProper.of_comp g (projectiveSpaceToSpec k r)
  have : IsNormal X := (ExposeI.isNormal_iff_isNormalScheme X).mpr hX
  have : IsFinite g.fromNormalization := CohomologyAux.isFinite_fromNormalization g
  have : IsNormal g.normalization := isNormal_normalization g
  have : IsLocallyNoetherian g.normalization :=
    LocallyOfFiniteType.isLocallyNoetherian g.fromNormalization
  have : IsProper (g.toNormalization ≫ g.fromNormalization) := by
    rwa [g.toNormalization_fromNormalization]
  have : IsProper g.toNormalization := IsProper.of_comp _ g.fromNormalization
  have hiso := CohomologyAux.isIso_toNormalization_app g
  -- the image of `Z` in `ℙʳ_k` is `g(X)`
  have hrange : Set.range g.fromNormalization = Set.range g := by
    refine le_antisymm (fun _ ⟨z, hz⟩ ↦ ?_) (fun _ ⟨x, hx⟩ ↦ ⟨g.toNormalization x, ?_⟩)
    · obtain ⟨x, hx⟩ := CohomologyAux.nonempty_preimage_singleton g.toNormalization hiso z
      refine ⟨x, ?_⟩
      rw [← hz, ← hx.out, ← Scheme.Hom.comp_apply, g.toNormalization_fromNormalization]
    · rw [← Scheme.Hom.comp_apply, g.toNormalization_fromNormalization, hx]
  have h2Z : 2 ≤ topologicalKrullDim g.normalization :=
    h2.trans (hrange ▸ topologicalKrullDim_range_le _ g.fromNormalization.isClosedMap)
  -- `Z ×_{ℙʳ} H` is connected
  have := connectedSpace_hyperplaneSection k
    (g.fromNormalization ≫ projectiveSpaceToSpec k r) g.fromNormalization l
    ((ExposeI.isNormal_iff_isNormalScheme _).mp inferInstance) h2Z
  -- hence so is `X ×_Z (Z ×_{ℙʳ} H) ≅ X ×_{ℙʳ} H`
  have := connectedSpace_pullback_of_isIso_app_of_isImmersion g.toNormalization hiso
    (pullback.fst g.fromNormalization (Stacks.ProjectiveSpace.hyperplane l).subschemeι)
  let e := pullbackRightPullbackFstIso g.fromNormalization
    (Stacks.ProjectiveSpace.hyperplane l).subschemeι g.toNormalization ≪≫
    pullback.congrHom g.toNormalization_fromNormalization rfl
  exact (Scheme.homeoOfIso e).surjective.connectedSpace (Scheme.homeoOfIso e).continuous

include f in
/-- X.2.11, for every `k`-morphism `g`: let `X` be a normal integral scheme, proper over a field
`k`, `g : X ⟶ ℙʳ_k` a `k`-morphism with `dim g(X) ≥ 2`, `H` the hyperplane of a linear form `l`
and `Y = X ×_{ℙʳ} H`. For every connected étale covering `X'` of `X`, the induced covering
`Y' = X' ×_X Y` of `Y` is connected.

As in SGA, `X'` is normal and integral, with the same image in `ℙʳ_k`, so the first assertion
of X.2.10 (`connectedSpace_hyperplaneSection_of_range`) applies to `X' ⟶ ℙʳ_k`.

Compared with SGA: `k` is any field (SGA: algebraically closed). -/
theorem connectedSpace_pullback_hyperplaneSection_of_range
    (hg : g ≫ projectiveSpaceToSpec k r = f) [IsIntegral X] (hX : ExposeI.IsNormalScheme X)
    (h2 : 2 ≤ topologicalKrullDim (Set.range g)) (X' : FEt X) [ConnectedSpace X'.left] :
    ConnectedSpace
      ↥(pullback X'.hom (pullback.fst g (Stacks.ProjectiveSpace.hyperplane l).subschemeι)) := by
  let p : X'.left ⟶ X := X'.hom
  have : IsFinite p := X'.prop.1
  have : Etale p := X'.prop.2
  have : IsNormal X := (ExposeI.isNormal_iff_isNormalScheme X).mpr hX
  have : IsIntegral X'.left := ExposeI.isIntegral_of_isFinite_of_etale_of_connectedSpace p
  have hsurj : Function.Surjective p := by
    rw [← Set.range_eq_univ]
    obtain ⟨x'⟩ : Nonempty X'.left := inferInstance
    exact IsClopen.eq_univ ⟨p.isClosedMap.isClosed_range, p.isOpenMap.isOpen_range⟩
      ⟨_, x', rfl⟩
  have hrange : Set.range (p ≫ g) = Set.range g := by
    rw [Scheme.Hom.comp_base, TopCat.coe_comp, Set.range_comp, hsurj.range_eq, Set.image_univ]
  have := connectedSpace_hyperplaneSection_of_range k (p ≫ f) (p ≫ g) l
    (by rw [Category.assoc, hg]) (ExposeI.isNormalScheme_of_etale p hX) (hrange ▸ h2)
  let e := pullbackRightPullbackFstIso g (Stacks.ProjectiveSpace.hyperplane l).subschemeι p
  exact (Scheme.homeoOfIso e.symm).surjective.connectedSpace (Scheme.homeoOfIso e.symm).continuous

include f in
/-- X.2.10, second assertion, for every `k`-morphism `g`: let `X` be a normal integral scheme,
proper over a field `k`, `g : X ⟶ ℙʳ_k` a `k`-morphism with `dim g(X) ≥ 2`, `H` the hyperplane
of a linear form `l` and `i : Y = X ×_{ℙʳ} H ⟶ X` the projection. Then for every geometric point
`y` of `Y`, `π₁(Y, y) → π₁(X, i(y))` is surjective. As in SGA, this follows from X.2.11
(`connectedSpace_pullback_hyperplaneSection_of_range`).

Compared with SGA: `k` is any field (SGA: algebraically closed). -/
theorem surjective_map_hyperplaneSection_of_range (hg : g ≫ projectiveSpaceToSpec k r = f)
    [IsIntegral X] (hX : ExposeI.IsNormalScheme X) (h2 : 2 ≤ topologicalKrullDim (Set.range g))
    (Ω : Type u) [Field Ω] [IsSepClosed Ω]
    (y : Spec (.of Ω) ⟶ pullback g (Stacks.ProjectiveSpace.hyperplane l).subschemeι) :
    Function.Surjective (etaleFundamentalGroup.map Ω (pullback.fst g _) y) := by
  have := connectedSpace_hyperplaneSection_of_range k f g l hg hX h2
  have : PreGaloisCategory.PreservesIsConnected
      (FEt.pullback (pullback.fst g (Stacks.ProjectiveSpace.hyperplane l).subschemeι)) :=
    ⟨fun {X'} _ ↦ by
      have : ConnectedSpace X'.left := FEt.connectedSpace_of_isConnected X'
      have : ConnectedSpace ((FEt.pullback _).obj X').left :=
        connectedSpace_pullback_hyperplaneSection_of_range k f g l hg hX h2 X'
      exact FEt.isConnected_of_connectedSpace ((FEt.pullback _).obj X')⟩
  exact autMap_surjective _ _ fun _ _ ↦ PreGaloisCategory.PreservesIsConnected.preserves

end Hyperplane

end SGA.SGA1.ExposeX
