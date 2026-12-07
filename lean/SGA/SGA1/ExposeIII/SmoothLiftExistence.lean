/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeIII.LiftCechGluing
import SGA.SGA1.ExposeIII.AffineLift
import SGA.Foundations.Cohomology.AffineOpenVanishing
import StacksFrontier.AlgebraicGeometry.Thickenings.Affine
import StacksFrontier.AlgebraicGeometry.Thickenings.BaseChange
import StacksFrontier.AlgebraicGeometry.Coherent.SheafHomQuasicoherent
import StacksFrontier.AlgebraicGeometry.Morphisms.Smooth.DifferentialsLocallyFree
import StacksFrontier.AlgebraicGeometry.Modules.FiniteLocallyFreeDescent.FlatFinitePresentation
import StacksFrontier.AlgebraicGeometry.ConormalAlgebra.Sheaf
import StacksFrontier.Topology.Sheaves.Modules.Quasicoherent

/-!
# Existence of smooth lifts when the Čech obstruction vanishes (III.6.3, III.6.7)

SGA 1 III.6.3: let `S₀ ⊆ S'` be a first order thickening, `X` a smooth `S₀`-scheme. Choose local
smooth lifts `Xⁱ` of the members `Uᵢ` of an affine cover of `X` (III.6.8) and isomorphisms
`f_{ji} : Xⁱ|U_{ij} ≅ Xʲ|U_{ij}` (III.6.8, uniqueness, `U_{ij}` being affine since `X` is
separated); the defect `f_{ijk}` of the cocycle condition is a Čech `2`-cocycle of the band `𝒢`;
if it is a coboundary, the `f_{ji}` can be corrected so as to satisfy the cocycle condition, and
the `Xⁱ` glue to a smooth lift of `X`. III.6.7: this is the case when `H²(X, 𝒢) = 0` (Leray).

* `exists_smooth_flatDeformation_of_isAffineOpen`: local smooth lifts of affine opens lying over
  affine opens of `S'` (III.6.8, existence, over an open of the base);
* `nonempty_iso_localLift`: two smooth lifts are isomorphic over affine opens (III.6.8,
  uniqueness, with Stacks' Tag 06AD for the affineness of the lift);
* `exists_smooth_lift_of_exactAt`: III.6.3 (existence part) for a finite affine cover: if the Čech
  complex of the band `liftBandPresheaf` is exact in degree `2`, a smooth lift exists;
* `exists_smooth_lift_of_iso_presheaf`, `exists_smooth_lift_of_subsingleton_H`: III.6.7
  (existence) given a quasi-coherent module whose presheaf of sections is identified with the
  band: `H²(X, 𝒢) = 0` suffices, by Leray's theorem (`X` quasi-compact with affine diagonal;
  `exists_finite_affine_cover_over_affines` provides the cover);
* `liftBandModule f t`: SGA's `𝒢 = ℋom(Ω_{X/S₀}, f^*𝒞_{S₀/S'})` (Stacks' `sheafHomModules`),
  quasi-coherent for smooth `X` (`isQuasicoherent_liftBandModule`);
* `exists_smooth_lift_of_liftBandSheafHomStatement`: III.6.7 (existence) with the hypothesis
  `H²(X, 𝒢) = 0` on SGA's `𝒢`, assuming `LiftBandSheafHomStatement`.

`LiftBandSheafHomStatement`, the natural identification of `liftBandPresheaf` with the sections of
`liftBandModule` (III.6.1 as an isomorphism of sheaves), is proved in `LiftBandSheafHom.lean`
(`liftBandSheafHomStatement`), which states III.6.7 without it.
-/

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TopologicalSpace
open Stacks.Thickenings

namespace SGA.SGA1.ExposeIII

variable {X S S' : Scheme.{u}} {t : S ⟶ S'} [IsClosedImmersion t] (hst : t.ker ^ 2 = ⊥)
  {f : X ⟶ S}

include hst in
/-- III.6.8 (existence) over an affine open of the base: an affine open `U` of a smooth
`S₀`-scheme `X` lying over an affine open `W` of `S'` has a smooth flat lift to `S'`. -/
theorem exists_smooth_flatDeformation_of_isAffineOpen [Smooth f] {U : X.Opens}
    (hU : IsAffineOpen U) {W : S'.Opens} (hW : IsAffineOpen W) (hUW : U ≤ f ⁻¹ᵁ (t ⁻¹ᵁ W)) :
    ∃ D : FlatDeformation t (U.ι ≫ f), Smooth D.f' := by
  have hpb := isPullback_morphismRestrict t W
  have : IsClosedImmersion (t ∣_ W) := MorphismProperty.of_isPullback hpb.flip inferInstance
  have hnil : IsNilpotent (t ∣_ W).ker :=
    ⟨2, (ker_pow_eq_bot_of_isPullback hpb inferInstance hst).trans rfl⟩
  have : IsAffine W.toScheme := hW
  have : IsAffine U.toScheme := hU
  have : Smooth (f.resLE (t ⁻¹ᵁ W) U hUW) := inferInstance
  obtain ⟨Y, g, hg, -, k, hk⟩ :=
    exists_smooth_lift_of_isAffine (t ∣_ W) hnil (f.resLE (t ⁻¹ᵁ W) U hUW)
  have hk' := hk.paste_vert hpb
  rw [Scheme.Hom.resLE_comp_ι] at hk'
  exact ⟨{ X' := Y, f' := g ≫ W.ι, i := k, isPullback := hk' }, inferInstance⟩

section Local

variable {ι : Type*} {U : ι → X.Opens} (D : ∀ i, FlatDeformation t ((U i).ι ≫ f))

lemma smooth_localLift_f' [∀ i, Smooth (D i).f'] {i : ι} {V : X.Opens} (hV : V ≤ U i) :
    Smooth (localLift hst D hV).f' := by
  change Smooth ((localOpen hst D hV).ι ≫ (D i).f')
  infer_instance

/-- III.6.8 (uniqueness) for local lifts: over an affine open `V ≤ Uₐ ∩ U_b`, the restrictions
of two smooth local lifts are isomorphic. -/
lemma nonempty_iso_localLift [IsLocallyNoetherian S'] [∀ i, Smooth (D i).f'] {a b : ι}
    {V : X.Opens} (ha : V ≤ U a) (hb : V ≤ U b) (hV : IsAffineOpen V) :
    Nonempty (FlatDeformation.Iso (localLift hst D ha) (localLift hst D hb)) := by
  have : IsAffine V.toScheme := hV
  have := isClosedImmersion_flatDeformation_i (localLift hst D ha)
  have : IsAffine (localLift hst D ha).X' :=
    isAffine_of_isThickening (i := (localLift hst D ha).i)
      ⟨inferInstance, ((localLift hst D ha).surjective hst).surj⟩
  have hsurj : Function.Surjective t := (IsFirstOrderThickening.isThickening ⟨inferInstance, hst⟩).2
  have := smooth_localLift_f' hst D ha
  have := smooth_localLift_f' hst D hb
  obtain ⟨φ, h₁, h₂⟩ := exists_iso_of_smooth_of_isAffine t hsurj (localLift hst D ha).f'
    (localLift hst D hb).f' (localLift hst D ha).isPullback (localLift hst D hb).isPullback
    (CategoryTheory.Iso.refl _) (Category.id_comp _)
  exact ⟨⟨φ, h₂.trans (Category.id_comp _), h₁⟩⟩

end Local

include hst in
/-- III.6.3 (existence part), for a finite affine cover: let `S₀ ⊆ S'` be a first order
thickening with `S'` locally noetherian, `X` a smooth `S₀`-scheme with affine diagonal (e.g.
separated), and `U₁, …, Uₙ` an affine open cover of `X` whose members lie over affine opens of
`S'`. If the Čech complex of the band `𝒢 = ℋom(Ω_{X/S₀}, f^*𝒞_{S₀/S'})` (`liftBandPresheaf`) for
this cover is exact in degree `2`, then `X` lifts to a smooth `S'`-scheme: there is a smooth
`Y ⟶ S'` with a cartesian square `X ⟶ Y`, `X ⟶ S₀`, `Y ⟶ S'`, `S₀ ⟶ S'`.

Differences from SGA: SGA states that the obstruction class lies in `H²(X, 𝒢)` and vanishes iff a
lift exists; this is the implication "the Čech class vanishes ⇒ a lift exists", for the Čech
cohomology of a finite affine cover (the class itself is `CechBand.cocycle`); the cover is
assumed to lie over affine opens of `S'` (such covers exist when `X` is quasi-compact). -/
theorem exists_smooth_lift_of_exactAt [IsLocallyNoetherian S'] [Smooth f]
    [IsAffineHom (pullback.diagonal (terminal.from X))] {n : ℕ} (U : Fin n → X.Opens)
    (hU : ∀ i, IsAffineOpen (U i)) (hcov : ⨆ i, U i = ⊤)
    (hUW : ∀ i, ∃ W : S'.Opens, IsAffineOpen W ∧ U i ≤ f ⁻¹ᵁ (t ⁻¹ᵁ W))
    (h : (TopCat.Presheaf.cechComplex U (liftBandPresheaf hst f)).ExactAt 2) :
    ∃ (Y : Scheme.{u}) (g : Y ⟶ S') (_ : Smooth g) (k : X ⟶ Y), IsPullback k f g t := by
  choose W hW hUW using hUW
  choose D hD using fun i ↦ exists_smooth_flatDeformation_of_isAffineOpen hst (hU i) (hW i) (hUW i)
  have hα : ∀ x : Fin 2 → Fin n, Nonempty (FlatDeformation.Iso
      (localLift hst D (TopCat.Presheaf.cechOpen_le U x 0))
      (localLift hst D (TopCat.Presheaf.cechOpen_le U x 1))) := fun x ↦
    nonempty_iso_localLift hst D _ _ (Scheme.Modules.isAffineOpen_cechOpen hU x)
  let α : (liftCechBand hst D).Transitions := fun x ↦ (hα x).some
  obtain ⟨g, hg⟩ := CechBand.exists_cocycleCondition_of_exactAt α h
  exact exists_smooth_lift_of_cocycleCondition hst D hg hcov

include hst in
/-- III.6.7 (existence), Leray form: under the hypotheses of `exists_smooth_lift_of_exactAt`, let
`F` be a quasi-coherent `𝒪_X`-module whose presheaf of sections is isomorphic to the band
`liftBandPresheaf` (SGA's `𝒢`). If `H²(X, F) = 0`, `X` lifts to a smooth `S'`-scheme.

Differences from SGA: the identification of the band with the sections of a quasi-coherent
module (SGA's `𝒢 = ℋom(Ω_{X/S₀}, f^*𝒞)`) is a hypothesis; the cover is a finite affine cover
lying over affine opens of `S'`. -/
theorem exists_smooth_lift_of_iso_presheaf [IsLocallyNoetherian S'] [Smooth f]
    [IsAffineHom (pullback.diagonal (terminal.from X))] {n : ℕ} (U : Fin n → X.Opens)
    (hU : ∀ i, IsAffineOpen (U i)) (hcov : ⨆ i, U i = ⊤)
    (hUW : ∀ i, ∃ W : S'.Opens, IsAffineOpen W ∧ U i ≤ f ⁻¹ᵁ (t ⁻¹ᵁ W))
    (F : X.Modules) [F.IsQuasicoherent] (e : liftBandPresheaf hst f ≅ F.presheaf)
    (hF : Subsingleton (F.H 2)) :
    ∃ (Y : Scheme.{u}) (g : Y ⟶ S') (_ : Smooth g) (k : X ⟶ Y), IsPullback k f g t := by
  refine exists_smooth_lift_of_exactAt hst U hU hcov hUW ?_
  have hH : Subsingleton (F.toAbSheaf.H' (1 + 1) (⨆ i, U i)) := by
    rw [hcov]
    exact hF
  exact ((F.cechComplex_exactAt_iff_subsingleton_H' U hU 1).mpr hH).of_iso
    ((TopCat.Presheaf.cechComplexFunctor U).mapIso e.symm)

/-- A quasi-compact scheme `X` over `S₀ ⊆ S'` has a finite affine open cover whose members lie
over affine opens of `S'`. -/
lemma exists_finite_affine_cover_over_affines [CompactSpace X] (f : X ⟶ S) (t : S ⟶ S') :
    ∃ (n : ℕ) (U : Fin n → X.Opens), (∀ i, IsAffineOpen (U i)) ∧ ⨆ i, U i = ⊤ ∧
      ∀ i, ∃ W : S'.Opens, IsAffineOpen W ∧ U i ≤ f ⁻¹ᵁ (t ⁻¹ᵁ W) := by
  have key : ∀ x : X, ∃ V : X.Opens, IsAffineOpen V ∧ x ∈ V ∧
      ∃ W : S'.Opens, IsAffineOpen W ∧ V ≤ f ⁻¹ᵁ (t ⁻¹ᵁ W) := by
    intro x
    obtain ⟨_, ⟨W, hW, rfl⟩, hxW, -⟩ := S'.isBasis_affineOpens.exists_subset_of_mem_open
      (Set.mem_univ (t (f x))) isOpen_univ
    obtain ⟨_, ⟨V, hV, rfl⟩, hxV, hVW⟩ := X.isBasis_affineOpens.exists_subset_of_mem_open
      (show x ∈ f ⁻¹ᵁ (t ⁻¹ᵁ W) from hxW) (f ⁻¹ᵁ (t ⁻¹ᵁ W)).2
    exact ⟨V, hV, hxV, W, hW, hVW⟩
  choose V hV hxV hVW using key
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover (fun x ↦ (V x : Set X))
    (fun x ↦ (V x).2) (fun x _ ↦ Set.mem_iUnion.mpr ⟨x, hxV x⟩)
  refine ⟨s.card, fun i ↦ V (s.equivFin.symm i), fun i ↦ hV _, ?_, fun i ↦ hVW _⟩
  refine eq_top_iff.mpr fun x _ ↦ ?_
  obtain ⟨y, hy, hxy⟩ := Set.mem_iUnion₂.mp (hs (Set.mem_univ x))
  exact TopologicalSpace.Opens.mem_iSup.mpr ⟨s.equivFin ⟨y, hy⟩, by simpa using hxy⟩

include hst in
/-- III.6.7 (existence): let `S₀ ⊆ S'` be a first order thickening with `S'` locally noetherian
and `X` a quasi-compact smooth `S₀`-scheme with affine diagonal (e.g. separated). Let `F` be a
quasi-coherent `𝒪_X`-module whose presheaf of sections is isomorphic to the band
`liftBandPresheaf` (SGA's `𝒢 = ℋom(Ω_{X/S₀}, f^*𝒞_{S₀/S'})`). If `H²(X, F) = 0`, then `X` lifts
to a smooth `S'`-scheme: there is a smooth `Y ⟶ S'` with a cartesian square `X ⟶ Y`, `X ⟶ S₀`,
`Y ⟶ S'`, `S₀ ⟶ S'`.

Differences from SGA: SGA writes `𝒢 = 𝔤_{X₀/S₀} ⊗ gr^{n+1}` and assumes `X` separated (and, as
everywhere in III.6, the quasi-compactness needed for Leray's theorem is implicit in the use of
a finite affine cover); here the identification of `𝒢` with the sections of a quasi-coherent
module is a hypothesis (`e`), see the module docstring. -/
theorem exists_smooth_lift_of_subsingleton_H [IsLocallyNoetherian S'] [Smooth f] [CompactSpace X]
    [IsAffineHom (pullback.diagonal (terminal.from X))]
    (F : X.Modules) [F.IsQuasicoherent] (e : liftBandPresheaf hst f ≅ F.presheaf)
    (hF : Subsingleton (F.H 2)) :
    ∃ (Y : Scheme.{u}) (g : Y ⟶ S') (_ : Smooth g) (k : X ⟶ Y), IsPullback k f g t := by
  obtain ⟨n, U, hU, hcov, hUW⟩ := exists_finite_affine_cover_over_affines f t
  exact exists_smooth_lift_of_iso_presheaf hst U hU hcov hUW F e hF

section SheafHom

/-- SGA's `𝒢 = ℋom(Ω_{X/S₀}, f^*𝒞_{S₀/S'})` as an `𝒪_X`-module (Stacks' internal hom
`sheafHomModules`, whose sections over `V` are the maps `Ω|_V ⟶ f^*𝒞|_V`). -/
noncomputable abbrev liftBandModule {X S S' : Scheme.{u}} (f : X ⟶ S) (t : S ⟶ S')
    [IsClosedImmersion t] : X.Modules :=
  Stacks.AlgebraicGeometry.InternalHomModules.sheafHomModules
    (Scheme.Hom.relativeDifferentials f) (pullbackConormalModule f t)

/-- `𝒢 = ℋom(Ω_{X/S₀}, f^*𝒞_{S₀/S'})` is quasi-coherent for smooth `X`: `Ω_{X/S₀}` is finite
locally free, hence of finite presentation, and `f^*𝒞_{S₀/S'}` is quasi-coherent (Stacks'
`isQuasicoherent_sheafHomModules`, Tag 01R2 for the conormal sheaf). -/
instance isQuasicoherent_liftBandModule [Smooth f] : (liftBandModule f t).IsQuasicoherent := by
  have : (pullbackConormalModule f t).IsQuasicoherent :=
    SheafOfModules.modulePullback_isQuasicoherent _ _
  exact Stacks.AlgebraicGeometry.InternalHomModules.isQuasicoherent_sheafHomModules _ _
    (SheafOfModules.isFinitePresentation_of_isFiniteLocallyFree _
      (Scheme.Hom.isFiniteLocallyFree_relativeDifferentials f))

/-- III.6.1 as an isomorphism of sheaves (proved: `liftBandSheafHomStatement` in
`LiftBandSheafHom.lean`): the band `liftBandPresheaf`
(`V ↦ Hom(Ω_{V/S₀}, (V.ι ≫ f)^*𝒞_{S₀/S'})`, restriction `pullHom`) is isomorphic to the presheaf of
sections of `ℋom(Ω_{X/S₀}, f^*𝒞_{S₀/S'})`. This is the identification of `Ω_{V/S₀}` and
`(V.ι ≫ f)^*𝒞` with the restrictions of `Ω_{X/S₀}` and `f^*𝒞` to `V`, natural in `V`; it is a
prerequisite (not an item of SGA 1), recorded here as the hypothesis of
`exists_smooth_lift_of_liftBandSheafHomStatement`. -/
def LiftBandSheafHomStatement : Prop :=
  ∀ {X S S' : Scheme.{u}} {t : S ⟶ S'} [IsClosedImmersion t] (hst : t.ker ^ 2 = ⊥) (f : X ⟶ S),
    Nonempty (liftBandPresheaf hst f ≅ (liftBandModule f t).presheaf)

include hst in
/-- III.6.7 (existence): let `S₀ ⊆ S'` be a first order thickening with `S'` locally noetherian
and `X` a quasi-compact smooth `S₀`-scheme with affine diagonal (e.g. separated). If
`H²(X, 𝒢) = 0` for `𝒢 = ℋom(Ω_{X/S₀}, f^*𝒞_{S₀/S'})`, then `X` lifts to a smooth `S'`-scheme.

Differences from SGA: SGA writes `𝒢 = 𝔤_{X₀/S₀} ⊗ gr^{n+1}`; this proof uses the identification
`LiftBandSheafHomStatement` of the band with the sections of `𝒢` as a hypothesis (it is proved in
`LiftBandSheafHom.lean`, see `exists_smooth_lift_of_subsingleton_H_liftBandModule`); `X` is assumed
quasi-compact (for Leray's theorem). -/
theorem exists_smooth_lift_of_liftBandSheafHomStatement (hband : LiftBandSheafHomStatement.{u})
    [IsLocallyNoetherian S'] [Smooth f] [CompactSpace X]
    [IsAffineHom (pullback.diagonal (terminal.from X))]
    (hF : Subsingleton ((liftBandModule f t).H 2)) :
    ∃ (Y : Scheme.{u}) (g : Y ⟶ S') (_ : Smooth g) (k : X ⟶ Y), IsPullback k f g t :=
  exists_smooth_lift_of_subsingleton_H hst (liftBandModule f t) (hband hst f).some hF

end SheafHom

end SGA.SGA1.ExposeIII
