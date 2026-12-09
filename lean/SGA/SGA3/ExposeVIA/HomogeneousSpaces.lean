/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import Mathlib.CategoryTheory.Monoidal.Cartesian.Mod
import SGA.Foundations.GroupScheme.Points
import SGA.SGA3.ExposeVIA.ConnectedComponents
import SGA.SGA3.ExposeVIB.OpenMorphisms
import StacksFrontier.AlgebraicGeometry.Groupoids.Stabilizer.ModObj

/-!
# SGA 3, Exposé VI_A, 2.5.3–2.5.4: homogeneous spaces over a field

Let `G` be a group scheme locally of finite type over a field, which acts on a scheme `X` locally of finite type, such that the morphism
`G × X ⟶ X × X`, `(g, x) ↦ (g x, x)` is surjective.

* `universallyOpen_orbitMap`: over an algebraically closed field, the map `g ↦ g x` is universally open, for every rational point `x`.
* `isOpen_orbit`: the orbits of the rational points under the neutral component `G⁰` are open; they are the connected components of `X`
  (`orbit_eq_connectedComponent`).
* `isIrreducible_connectedComponent_of_action`, `isCompact_connectedComponent_of_action`: 2.5.4 (i), over any field: the connected components
  of `X` are irreducible and quasi-compact.

SGA works over an artinian local ring. The dimensions in 2.5.4 are in `HomogeneousSpaceDimension`.
-/

set_option backward.isDefEq.respectTransparency.types false

universe u

open CategoryTheory Limits AlgebraicGeometry AlgebraicGeometry.GroupScheme MonoidalCategory
open CartesianMonoidalCategory MonObj Topology

namespace SGA.SGA3.ExposeVIA

section Orbit

variable {S : Scheme.{u}} {G X : Over S} [GrpObj G] [ModObj G X]

/-- The map `g ↦ g x`, for a section `x` of `X`. -/
noncomputable def orbitMap (G : Over S) [GrpObj G] [ModObj G X] (x : 𝟙_ (Over S) ⟶ X) : G ⟶ X := 𝟙 G • (toUnit G ≫ x)

lemma comp_orbitMap (x : 𝟙_ (Over S) ⟶ X) {T : Over S} (g : T ⟶ G) : g ≫ orbitMap G x = g • (toUnit T ≫ x) := by
  rw [orbitMap, ModObj.comp_smul, Category.comp_id, ← Category.assoc, toUnit_unique (g ≫ toUnit G) (toUnit T)]

/-- The translation `y ↦ g y` of `X`, for a section `g` of `G`. -/
noncomputable def translation (X : Over S) [ModObj G X] (g : 𝟙_ (Over S) ⟶ G) : X ≅ X where
  hom := (toUnit X ≫ g) • 𝟙 X
  inv := (toUnit X ≫ g)⁻¹ • 𝟙 X
  hom_inv_id := by
    rw [ModObj.comp_smul, GrpObj.comp_inv, Category.comp_id, ← Category.assoc, toUnit_unique (_ ≫ toUnit X) (toUnit X), inv_smul_smul]
  inv_hom_id := by
    rw [ModObj.comp_smul, Category.comp_id, ← Category.assoc, toUnit_unique (_ ≫ toUnit X) (toUnit X), smul_inv_smul]

lemma comp_translation (g : 𝟙_ (Over S) ⟶ G) {T : Over S} (y : T ⟶ X) : y ≫ (translation X g).hom = (toUnit T ≫ g) • y := by
  rw [translation, ModObj.comp_smul, Category.comp_id, ← Category.assoc, toUnit_unique (y ≫ toUnit X) (toUnit T)]

lemma leftTranslation_orbitMap (x : 𝟙_ (Over S) ⟶ X) (g : 𝟙_ (Over S) ⟶ G) :
    (leftTranslation g).hom ≫ orbitMap G x = orbitMap G x ≫ (translation X g).hom := by
  rw [comp_orbitMap, comp_translation, GroupScheme.leftTranslation, orbitMap, mul_smul]

lemma rightTranslation_orbitMap (x : 𝟙_ (Over S) ⟶ X) (g : 𝟙_ (Over S) ⟶ G) :
    (rightTranslation g).hom ≫ orbitMap G x = orbitMap G (g • x) := by
  rw [comp_orbitMap, orbitMap, ModObj.comp_smul, GroupScheme.rightTranslation, mul_smul]

lemma leftTranslation_map_orbitMap {R : Over S} [GrpObj R] (j : R ⟶ G) [IsMonHom j] (x : 𝟙_ (Over S) ⟶ X) (g : 𝟙_ (Over S) ⟶ R) :
    (leftTranslation g).hom ≫ j ≫ orbitMap G x = j ≫ orbitMap G x ≫ (translation X (g ≫ j)).hom := by
  rw [← leftTranslation_orbitMap, ← Category.assoc, leftTranslation_hom_comp, Category.assoc]

end Orbit

section AlgClosed

variable {K : Type u} [Field K] [IsAlgClosed K] {G X : Over (Spec (.of K))} [GrpObj G] [ModObj G X]
  [LocallyOfFiniteType G.hom] [LocallyOfFiniteType X.hom]

/-- VI_A 2.5.3 and 2.5.4, over an algebraically closed field: if a generic point of `X` is in the orbit of the rational point `x`, the map
`g ↦ g x` is universally open. -/
theorem universallyOpen_orbitMap (x : 𝟙_ (Over (Spec (.of K))) ⟶ X) {g : G.left} (hg : (orbitMap G x).left g ∈ genericPoints X.left) :
    UniversallyOpen (orbitMap G x).left := by
  obtain ⟨R, _, j, _, _, _, _⟩ := ExposeVIB.exists_reduced G
  let I := Scheme.IdealSheafData.vanishingIdeal (⊤ : TopologicalSpace.Closeds X.left)
  let Y : Over (Spec (.of K)) := Over.mk (I.subschemeι ≫ X.hom)
  let i : Y ⟶ X := Over.homMk I.subschemeι
  have hi1 : IsClosedImmersion i.left := inferInstanceAs (IsClosedImmersion I.subschemeι)
  have hi2 : Surjective i.left := ⟨by
    rw [← Set.range_eq_univ]
    exact (Scheme.IdealSheafData.range_subschemeι I).trans (by
      rw [Scheme.IdealSheafData.coe_support_vanishingIdeal]
      rfl)⟩
  have hYr : IsReduced Y.left := Scheme.IdealSheafData.isReduced_subscheme_vanishingIdeal ⊤
  have him : Mono i := (Over.forget _).mono_of_mono_map (inferInstanceAs (Mono i.left))
  obtain ⟨v, hv⟩ := ExposeVIB.exists_fac_of_isReduced i (j ≫ orbitMap G x)
  have hRl : LocallyOfFiniteType R.hom := by
    rw [← Over.w j]
    infer_instance
  have hYl : LocallyOfFiniteType Y.hom := by
    rw [← Over.w i]
    infer_instance
  have hYn : IsLocallyNoetherian Y.left := LocallyOfFiniteType.isLocallyNoetherian Y.hom
  have hvl : LocallyOfFiniteType v.left := ExposeVIB.locallyOfFiniteType_left v
  have hvp : LocallyOfFinitePresentation v.left := inferInstance
  -- `v` is flat at one point
  obtain ⟨y, hy⟩ := j.left.surjective g
  have hvy : v.left y ∈ genericPoints Y.left := by
    have h1 : i.left (v.left y) = (orbitMap G x).left g := by
      rw [← hy, ← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, ← Over.comp_left, hv, Over.comp_left]
    have ho : IsOpenEmbedding i.left := by
      have := ExposeVIB.universallyOpen_of_isClosedImmersion i.left
      exact .of_continuous_injective_isOpenMap i.left.continuous i.left.isClosedEmbedding.injective i.left.isOpenMap
    change closure {v.left y} ∈ irreducibleComponents Y.left
    rw [ho.isEmbedding.closure_eq_preimage_closure_image, Set.image_singleton, h1]
    exact preimage_mem_irreducibleComponents hg ho ⟨_, subset_closure rfl, ⟨_, h1⟩⟩
  have hfl : (v.left.stalkMap y).hom.Flat := by
    have hF := isField_stalk_of_closure_mem_irreducibleComponents Y.left (v.left y) hvy
    algebraize [(v.left.stalkMap y).hom]
    let _ := hF.toField
    exact (inferInstance : Module.Flat (Y.left.presheaf.stalk (v.left y)) (R.left.presheaf.stalk y))
  -- so it is flat everywhere
  have hH : HoldsAt @Flat v.left y := by
    let W : R.left.Opens := ⟨{z | IsFlatAt v.left.toLRSHom.toShHom z}, isOpen_setOf_isFlatAt v.left⟩
    refine ⟨W, hfl, Flat.of_stalkMap _ fun z ↦ ?_⟩
    rw [Scheme.Hom.stalkMap_comp]
    exact RingHom.Flat.comp z.2 (RingHom.Flat.of_bijective
      (ConcreteCategory.bijective_of_isIso (W.ι.stalkMap z)))
  have htr : {z | HoldsAt @Flat v.left z} = Set.univ := by
    refine eq_univ_of_translation HoldsAt.isOpen_setOf ⟨y, hH⟩ fun h z hz ↦ ?_
    have hl : IsIso (leftTranslation h).hom.left := (Over.forget _).map_isIso (leftTranslation h).hom
    obtain ⟨β, hβ⟩ := ExposeVIB.exists_fac_of_isReduced i (i ≫ (translation X (h ≫ j)).hom)
    obtain ⟨β', hβ'⟩ := ExposeVIB.exists_fac_of_isReduced i (i ≫ (translation X (h ≫ j)).inv)
    have hββ : β ≫ β' = 𝟙 _ := by
      rw [← cancel_mono i, Category.assoc, hβ', reassoc_of% hβ, Iso.hom_inv_id, Category.comp_id, Category.id_comp]
    have hββ' : β' ≫ β = 𝟙 _ := by
      rw [← cancel_mono i, Category.assoc, hβ, reassoc_of% hβ', Iso.inv_hom_id, Category.comp_id, Category.id_comp]
    have hβi : IsIso β := ⟨β', hββ, hββ'⟩
    have hβl : IsIso β.left := (Over.forget _).map_isIso β
    refine HoldsAt.of_isIso (β := β.left) ?_ hz
    rw [← Over.comp_left, ← Over.comp_left]
    congr 1
    rw [← cancel_mono i, Category.assoc, hv, Category.assoc, hβ, reassoc_of% hv, leftTranslation_map_orbitMap]
  have hvf : Flat v.left := HoldsAt.forall_iff.mp fun z ↦ htr.ge (Set.mem_univ z)
  have hvo : UniversallyOpen v.left := inferInstance
  have hio : UniversallyOpen i.left := ExposeVIB.universallyOpen_of_isClosedImmersion _
  have h1 : UniversallyOpen (j.left ≫ (orbitMap G x).left) := by
    rw [← Over.comp_left, ← hv, Over.comp_left]
    infer_instance
  exact ExposeVIB.universallyOpen_of_comp_surjective j.left (orbitMap G x).left

variable [Surjective (ModObj.leftSMul G X).left]

omit [IsAlgClosed K] [LocallyOfFiniteType G.hom] [LocallyOfFiniteType X.hom] in
/-- The orbit of a rational point is everything. -/
lemma surjective_orbitMap (x : 𝟙_ (Over (Spec (.of K))) ⟶ X) : Surjective (orbitMap G x).left := by
  refine ⟨fun y ↦ ?_⟩
  obtain ⟨w, hw⟩ := (ModObj.leftSMul G X).left.surjective ((lift (𝟙 X) (toUnit X ≫ x)).left y)
  have hsq : IsPullback (lift (𝟙 G) (toUnit G ≫ x)).left (toUnit G).left (snd G X).left x.left := by
    have : IsPullback (lift (𝟙 G) (toUnit G ≫ x)) (toUnit G) (snd G X) x := by
      refine IsPullback.of_isLimit' ⟨lift_snd _ _⟩ (PullbackCone.IsLimit.mk _ (fun s ↦ s.fst ≫ fst _ _) (fun s ↦ ?_)
        (fun s ↦ toUnit_unique _ _) (fun s m h₁ h₂ ↦ ?_))
      · refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
        · rw [Category.assoc, lift_fst, Category.comp_id]
        · rw [Category.assoc, lift_snd, s.condition, ← Category.assoc, toUnit_unique (_ ≫ toUnit G) s.snd]
      · rw [← h₁, Category.assoc, lift_fst, Category.comp_id]
    exact this.map (Over.forget _)
  have hsub : Subsingleton (𝟙_ (Over (Spec (.of K)))).left := inferInstanceAs (Subsingleton (PrimeSpectrum K))
  have hw2 : (snd G X).left w = x.left ((toUnit X).left y) := by
    rw [← ModObj.leftSMul_snd, Over.comp_left, Scheme.Hom.comp_apply, hw, ← Scheme.Hom.comp_apply, ← Over.comp_left, lift_snd,
      Over.comp_left, Scheme.Hom.comp_apply]
  obtain ⟨g, rfl, -⟩ := AlgebraicGeometry.Scheme.exists_preimage_of_isPullback hsq w _ hw2
  refine ⟨g, ?_⟩
  have h1 : lift (𝟙 G) (toUnit G ≫ x) ≫ ModObj.leftSMul G X ≫ fst X X = orbitMap G x := by
    rw [ModObj.leftSMul_fst, orbitMap, Hom.smul_def]
  rw [← h1, Over.comp_left, Scheme.Hom.comp_apply, Over.comp_left, Scheme.Hom.comp_apply, hw, ← Scheme.Hom.comp_apply,
    ← Over.comp_left, lift_fst]
  rfl

/-- VI_A 2.5.4, over an algebraically closed field: the map `g ↦ g x` is universally open. -/
theorem universallyOpen_orbitMap_of_surjective (x : 𝟙_ (Over (Spec (.of K))) ⟶ X) : UniversallyOpen (orbitMap G x).left := by
  have hs := surjective_orbitMap (G := G) x
  let C := (⟨irreducibleComponent (pt x), irreducibleComponent_mem_irreducibleComponents _⟩ : irreducibleComponents X.left)
  obtain ⟨g, hg⟩ := (orbitMap G x).left.surjective (genericPoints.ofComponent C).1
  exact universallyOpen_orbitMap x (g := g) (hg ▸ (genericPoints.ofComponent C).2)

/-- The neutral component of `G`, as a subset. -/
abbrev neutralSet {k : Type u} [Field k] (G : Over (Spec (.of k))) [GrpObj G] : Set G.left :=
  connectedComponent (identityPoint k (Grp.mk G))

variable (G) in
/-- The orbit of a rational point under the neutral component. -/
def orbit (x : 𝟙_ (Over (Spec (.of K))) ⟶ X) : Set X.left := (orbitMap G x).left '' neutralSet G

lemma isOpen_orbit (x : 𝟙_ (Over (Spec (.of K))) ⟶ X) : IsOpen (orbit G x) := by
  have := universallyOpen_orbitMap_of_surjective (G := G) x
  exact (orbitMap G x).left.isOpenMap _ (isOpen_connectedComponent G _)

omit [LocallyOfFiniteType X.hom] [Surjective (ModObj.leftSMul G X).left] in
lemma isIrreducible_orbit (x : 𝟙_ (Over (Spec (.of K))) ⟶ X) : IsIrreducible (orbit G x) :=
  (isIrreducible_connectedComponent_of_isAlgClosed (Grp.mk G) _).image _ (orbitMap G x).left.continuous.continuousOn

omit [LocallyOfFiniteType X.hom] [Surjective (ModObj.leftSMul G X).left] in
lemma isCompact_orbit (x : 𝟙_ (Over (Spec (.of K))) ⟶ X) : IsCompact (orbit G x) :=
  (isCompact_connectedComponent_of_isAlgClosed (Grp.mk G) _).image (orbitMap G x).left.continuous

omit [IsAlgClosed K] [LocallyOfFiniteType G.hom] [LocallyOfFiniteType X.hom] [Surjective (ModObj.leftSMul G X).left] in
/-- The right translation by a rational point sends the neutral component to the component of this point. -/
lemma image_rightTranslation_eq (g : 𝟙_ (Over (Spec (.of K))) ⟶ G) :
    (rightTranslation g).hom.left '' neutralSet G = connectedComponent (pt g) := by
  have : IsIso (rightTranslation g).hom.left := (Over.forget _).map_isIso (rightTranslation g).hom
  have h3 := (rightTranslation g).hom.left.homeomorph.isQuotientMap.image_connectedComponent
    (fun y ↦ by
      rw [← Homeomorph.image_symm, Set.image_singleton]
      exact isConnected_singleton) (identityPoint K (Grp.mk G))
  refine h3.trans ?_
  have h1 : (rightTranslation g).hom.left (identityPoint K (Grp.mk G)) = pt g := by
    have h2 : identityPoint K (Grp.mk G) = pt η[G] := rfl
    have : (η[G] : 𝟙_ _ ⟶ G) = 1 := by rw [Hom.one_def, toUnit_unit, Category.id_comp]
    rw [h2, ← pt_comp, comp_rightTranslation_hom, this, _root_.one_mul]
  change connectedComponent ((rightTranslation g).hom.left (identityPoint K (Grp.mk G))) = _
  rw [h1]

omit [IsAlgClosed K] [LocallyOfFiniteType G.hom] [LocallyOfFiniteType X.hom] [Surjective (ModObj.leftSMul G X).left] in
/-- The right translation by a rational point of the neutral component preserves the neutral component. -/
lemma image_rightTranslation {g : 𝟙_ (Over (Spec (.of K))) ⟶ G} (hg : pt g ∈ neutralSet G) :
    (rightTranslation g).hom.left '' neutralSet G = neutralSet G :=
  (image_rightTranslation_eq g).trans (connectedComponent_eq hg).symm

omit [IsAlgClosed K] [LocallyOfFiniteType G.hom] [LocallyOfFiniteType X.hom] [Surjective (ModObj.leftSMul G X).left] in
lemma orbit_smul (x : 𝟙_ (Over (Spec (.of K))) ⟶ X) {g : 𝟙_ (Over (Spec (.of K))) ⟶ G} (hg : pt g ∈ neutralSet G) :
    orbit G (g • x) = orbit G x := by
  rw [orbit, ← rightTranslation_orbitMap, Over.comp_left]
  conv_rhs => rw [orbit, ← image_rightTranslation hg, Set.image_image]
  rfl

omit [Surjective (ModObj.leftSMul G X).left] in
/-- A rational point in the orbit of `x` has the form `g x` for a rational point `g` of the neutral component. -/
lemma exists_smul_eq {x z : 𝟙_ (Over (Spec (.of K))) ⟶ X} (hz : pt z ∈ orbit G x) : ∃ g : 𝟙_ (Over (Spec (.of K))) ⟶ G,
    pt g ∈ neutralSet G ∧ g • x = z := by
  have hJ : JacobsonSpace G.left := LocallyOfFiniteType.jacobsonSpace G.hom
  have hXJ : JacobsonSpace X.left := LocallyOfFiniteType.jacobsonSpace X.hom
  have hsub : Subsingleton (𝟙_ (Over (Spec (.of K)))).left := inferInstanceAs (Subsingleton (PrimeSpectrum K))
  have hzi : IsImmersion z.left := by
    have : IsImmersion (z.left ≫ X.hom) := by
      rw [Over.w]
      exact inferInstanceAs (IsImmersion (𝟙 _))
    exact IsImmersion.of_comp z.left X.hom
  have hr : Set.range z.left = {pt z} := by
    refine subset_antisymm ?_ (Set.singleton_subset_iff.mpr ⟨_, rfl⟩)
    rintro _ ⟨y, rfl⟩
    exact congrArg z.left (hsub.elim _ _)
  have hlc : IsLocallyClosed ({pt z} : Set X.left) := hr ▸ z.left.isLocallyClosed_range
  have hzc : IsClosed ({pt z} : Set X.left) := by
    obtain ⟨c, hcz, hc⟩ := jacobsonSpace_iff_locallyClosed.mp hXJ {pt z} ⟨pt z, rfl⟩ hlc
    exact (hcz : c = pt z) ▸ hc
  obtain ⟨g₀, hg₀, hg₁⟩ := hz
  obtain ⟨c, ⟨hc1, hc2⟩, hc⟩ := jacobsonSpace_iff_locallyClosed.mp hJ
    ((orbitMap G x).left ⁻¹' {pt z} ∩ neutralSet G) ⟨g₀, hg₁, hg₀⟩
    ((hlc.preimage (orbitMap G x).left.continuous).inter (isOpen_connectedComponent G _).isLocallyClosed)
  obtain ⟨g, rfl⟩ := exists_pt_eq (G := G) hc
  refine ⟨g, hc2, ?_⟩
  -- two rational points with the same image are equal
  have h1 : pt (g • x) = pt z := by
    have h2 : g ≫ orbitMap G x = g • x := by rw [comp_orbitMap, toUnit_unique (toUnit _) (𝟙 _), Category.id_comp]
    rw [← h2, pt_comp]
    exact hc1
  have h2 (y : 𝟙_ (Over (Spec (.of K))) ⟶ X) (hy : pt y = pt z) : y.left = pointOfClosedPoint X.hom (pt z) hzc := by
    have h3 := AlgebraicGeometry.eq_comp_pointOfClosedPoint X.hom hzc y.left ((congrArg y.left (hsub.elim _ _)).trans hy)
    rw [Over.w] at h3
    exact h3.trans (Category.id_comp _)
  exact Over.OverMorphism.ext ((h2 _ h1).trans (h2 _ rfl).symm)

variable (G) in
/-- Two orbits which meet are equal. -/
lemma orbit_eq_of_mem {x y : 𝟙_ (Over (Spec (.of K))) ⟶ X} {p : X.left} (hx : p ∈ orbit G x) (hy : p ∈ orbit G y) :
    orbit G x = orbit G y := by
  obtain ⟨z, hzx, hzy⟩ := exists_pt_mem (G := X) ((isOpen_orbit (G := G) x).inter (isOpen_orbit y)) ⟨p, hx, hy⟩
  obtain ⟨g, hg, rfl⟩ := exists_smul_eq hzx
  obtain ⟨h, hh, hgh⟩ := exists_smul_eq hzy
  rw [← orbit_smul x hg, ← hgh, orbit_smul y hh]

variable (G) in
/-- Every point is in the orbit of a rational point. -/
lemma exists_mem_orbit (p : X.left) : ∃ x : 𝟙_ (Over (Spec (.of K))) ⟶ X, p ∈ orbit G x := by
  obtain ⟨x, -⟩ := exists_pt_mem (G := X) isOpen_univ ⟨p, trivial⟩
  have hs := surjective_orbitMap (G := G) x
  obtain ⟨c, rfl⟩ := (orbitMap G x).left.surjective p
  obtain ⟨g, hg⟩ := exists_pt_mem (isOpen_connectedComponent G c) ⟨c, mem_connectedComponent⟩
  have hc : c ∈ (rightTranslation g).hom.left '' neutralSet G := by
    rw [image_rightTranslation_eq, ← connectedComponent_eq hg]
    exact mem_connectedComponent
  obtain ⟨h, hh, rfl⟩ := hc
  refine ⟨g • x, h, hh, ?_⟩
  rw [← rightTranslation_orbitMap]
  rfl

variable (G) in
lemma isClosed_orbit (x : 𝟙_ (Over (Spec (.of K))) ⟶ X) : IsClosed (orbit G x) := by
  rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
  intro p hp
  obtain ⟨y, hy⟩ := exists_mem_orbit G p
  exact ⟨orbit G y, fun q hq hqx ↦ hp (orbit_eq_of_mem G hqx hq ▸ hy), isOpen_orbit y, hy⟩

variable (G) in
/-- VI_A 2.5.4, over an algebraically closed field: the orbits of the rational points under the neutral component are the connected components
of `X`. -/
theorem orbit_eq_connectedComponent {x : 𝟙_ (Over (Spec (.of K))) ⟶ X} {p : X.left} (hp : p ∈ orbit G x) :
    orbit G x = connectedComponent p :=
  subset_antisymm ((isIrreducible_orbit (G := G) x).isPreirreducible.isPreconnected.subset_connectedComponent hp)
    (isPreconnected_connectedComponent.subset_isClopen ⟨isClosed_orbit G x, isOpen_orbit x⟩ ⟨p, mem_connectedComponent, hp⟩)

end AlgClosed

section BaseChange

variable {S S' : Scheme.{u}} (f : S' ⟶ S) (G X : Over S) [GrpObj G] [ModObj G X]

/-- The base change of an action. -/
@[instance_reducible]
noncomputable def modObjPullback : ModObj ((Over.pullback f).obj G) ((Over.pullback f).obj X) :=
  Functor.LaxMonoidal.modObj (Over.pullback f) (M := G) (X := X) inferInstance (by rfl) (by rfl)

/-- The map `G_{S'} × X_{S'} ⟶ G × X`. -/
noncomputable def pairFst : ((Over.pullback f).obj G ⊗ (Over.pullback f).obj X).left ⟶ (G ⊗ X).left :=
  (Functor.LaxMonoidal.μ (Over.pullback f) G X).left ≫ pullback.fst (G ⊗ X).hom f

omit [GrpObj G] [ModObj G X] in
lemma pairFst_fst : pairFst f G X ≫ (fst G X).left =
    (fst ((Over.pullback f).obj G) ((Over.pullback f).obj X)).left ≫ pullback.fst G.hom f := by
  rw [pairFst, Category.assoc, (isPullback_pullback_map_left f (fst G X)).w, ← Category.assoc, ← Over.comp_left,
    Functor.Monoidal.μ_fst]

omit [GrpObj G] [ModObj G X] in
lemma pairFst_snd : pairFst f G X ≫ (snd G X).left =
    (snd ((Over.pullback f).obj G) ((Over.pullback f).obj X)).left ≫ pullback.fst X.hom f := by
  rw [pairFst, Category.assoc, (isPullback_pullback_map_left f (snd G X)).w, ← Category.assoc, ← Over.comp_left,
    Functor.Monoidal.μ_snd]

lemma pairFst_smul : letI := modObjPullback f G X
    pairFst f G X ≫ (γ[G, X]).left = (γ[(Over.pullback f).obj G, (Over.pullback f).obj X]).left ≫ pullback.fst X.hom f := by
  have h : pullback.fst (G ⊗ X).hom f ≫ (γ[G, X]).left = ((Over.pullback f).map γ[G, X]).left ≫ pullback.fst X.hom f :=
    (isPullback_pullback_map_left f (X := G ⊗ X) (Q := X) γ[G, X]).w
  rw [pairFst, Category.assoc, h, ← Category.assoc]
  rfl

instance surjective_leftSMul_pullback [Surjective (ModObj.leftSMul G X).left] : letI := modObjPullback f G X
    Surjective (ModObj.leftSMul ((Over.pullback f).obj G) ((Over.pullback f).obj X)).left := by
  have h := Functor.LaxMonoidal.mapModObj_leftSMul (Over.pullback f) (M := G) (X := X) inferInstance (by rfl) (by rfl)
  have h1 : Surjective ((Over.pullback f).map (ModObj.leftSMul G X)).left :=
    MorphismProperty.of_isPullback (isPullback_pullback_map_left f (ModObj.leftSMul G X)) ‹_›
  have h2 := congrArg (fun m ↦ m.left) h
  rw [h2, Over.comp_left, Over.comp_left]
  have h3 : IsIso (prodComparisonIso (Over.pullback f) G X).inv.left :=
    (Over.forget _).map_isIso (prodComparisonIso (Over.pullback f) G X).inv
  have h4 : IsIso (prodComparisonIso (Over.pullback f) X X).hom.left :=
    (Over.forget _).map_isIso (prodComparisonIso (Over.pullback f) X X).hom
  infer_instance

end BaseChange

section Field

variable {k : Type u} [Field k] {G X : Over (Spec (.of k))} [GrpObj G] [ModObj G X] [LocallyOfFiniteType G.hom] [LocallyOfFiniteType X.hom]

/-- For `K` algebraic over `k`, the image in `X` of a connected component of `X_K` is a connected component. -/
lemma image_connectedComponent_pullback_fst (X : Over (Spec (.of k))) [LocallyOfFiniteType X.hom] (K : Type u) [Field K] [Algebra k K]
    [Algebra.IsAlgebraic k K] (y : ↥(pullback X.hom (Spec.map (CommRingCat.ofHom (algebraMap k K))))) :
    pullback.fst X.hom (Spec.map (CommRingCat.ofHom (algebraMap k K))) '' connectedComponent y =
      connectedComponent (pullback.fst X.hom (Spec.map (CommRingCat.ofHom (algebraMap k K))) y) := by
  let p := pullback.fst X.hom (Spec.map (CommRingCat.ofHom (algebraMap k K)))
  have hlft : LocallyOfFiniteType ((Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap k K)))).obj X).hom :=
    inferInstanceAs (LocallyOfFiniteType (pullback.snd X.hom _))
  have hopen : IsOpen (p '' connectedComponent y) :=
    p.isOpenMap _ (isOpen_connectedComponent ((Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap k K)))).obj X) y)
  have hclosed : IsClosed (p '' connectedComponent y) := isClosedMap_pullback_fst X K _ isClosed_connectedComponent
  refine subset_antisymm (p.continuous.image_connectedComponent_subset y) ?_
  exact isPreconnected_connectedComponent.subset_isClopen ⟨hclosed, hopen⟩ ⟨p y, mem_connectedComponent, y, mem_connectedComponent, rfl⟩

variable (G) in
/-- VI_A 2.5.4 (i), over a field: let `G` be a group scheme locally of finite type, which acts on a scheme `X` locally of finite type such that
`(g, x) ↦ (g x, x)` is surjective. The connected components of `X` are irreducible. -/
theorem isIrreducible_connectedComponent_of_action [Surjective (ModObj.leftSMul G X).left] (x : X.left) :
    IsIrreducible (connectedComponent x) := by
  let K := AlgebraicClosure k
  let f : Spec (.of K) ⟶ Spec (.of k) := Spec.map (CommRingCat.ofHom (algebraMap k K))
  let _ := modObjPullback f G X
  have hG : LocallyOfFiniteType ((Over.pullback f).obj G).hom := inferInstanceAs (LocallyOfFiniteType (pullback.snd G.hom f))
  have hX : LocallyOfFiniteType ((Over.pullback f).obj X).hom := inferInstanceAs (LocallyOfFiniteType (pullback.snd X.hom f))
  have hs : Surjective (ModObj.leftSMul ((Over.pullback f).obj G) ((Over.pullback f).obj X)).left := surjective_leftSMul_pullback f G X
  obtain ⟨y, rfl⟩ := (pullback.fst X.hom f).surjective x
  obtain ⟨z, hz⟩ := exists_mem_orbit (X := (Over.pullback f).obj X) ((Over.pullback f).obj G) y
  rw [← image_connectedComponent_pullback_fst, ← orbit_eq_connectedComponent _ hz]
  exact (isIrreducible_orbit (G := (Over.pullback f).obj G) z).image _ (pullback.fst X.hom f).continuous.continuousOn

variable (G) in
/-- VI_A 2.5.4 (i), over a field: the connected components of `X` are quasi-compact, so of finite type. -/
theorem isCompact_connectedComponent_of_action [Surjective (ModObj.leftSMul G X).left] (x : X.left) :
    IsCompact (connectedComponent x) := by
  let K := AlgebraicClosure k
  let f : Spec (.of K) ⟶ Spec (.of k) := Spec.map (CommRingCat.ofHom (algebraMap k K))
  let _ := modObjPullback f G X
  have hG : LocallyOfFiniteType ((Over.pullback f).obj G).hom := inferInstanceAs (LocallyOfFiniteType (pullback.snd G.hom f))
  have hX : LocallyOfFiniteType ((Over.pullback f).obj X).hom := inferInstanceAs (LocallyOfFiniteType (pullback.snd X.hom f))
  have hs : Surjective (ModObj.leftSMul ((Over.pullback f).obj G) ((Over.pullback f).obj X)).left := surjective_leftSMul_pullback f G X
  obtain ⟨y, rfl⟩ := (pullback.fst X.hom f).surjective x
  obtain ⟨z, hz⟩ := exists_mem_orbit (X := (Over.pullback f).obj X) ((Over.pullback f).obj G) y
  rw [← image_connectedComponent_pullback_fst, ← orbit_eq_connectedComponent _ hz]
  exact (isCompact_orbit (G := (Over.pullback f).obj G) z).image (pullback.fst X.hom f).continuous

variable (G) in
/-- The orbit of a point `x` of `X` under the neutral component contains a nonempty open subset of `X`. -/
theorem exists_isOpen_subset_orbit [Surjective (ModObj.leftSMul G X).left] (x : X.left) :
    ∃ O : Set X.left, IsOpen O ∧ O.Nonempty ∧ ∀ y ∈ O, ∃ w : (G ⊗ X).left, (snd G X).left w = x ∧ (fst G X).left w ∈ neutralSet G ∧
      (γ[G, X]).left w = y := by
  let K := AlgebraicClosure (X.left.residueField x)
  let i : CommRingCat.of k ⟶ X.left.residueField x := Spec.preimage (X.left.fromSpecResidueField x ≫ X.hom)
  let _ : Algebra k K := ((algebraMap (X.left.residueField x) K).comp i.hom).toAlgebra
  let f : Spec (.of K) ⟶ Spec (.of k) := Spec.map (CommRingCat.ofHom (algebraMap k K))
  let xb : Spec (.of K) ⟶ X.left := Spec.map (CommRingCat.ofHom (algebraMap (X.left.residueField x) K)) ≫ X.left.fromSpecResidueField x
  have hxb : xb ≫ X.hom = f := by
    rw [Category.assoc, ← Spec.map_preimage (X.left.fromSpecResidueField x ≫ X.hom), ← Spec.map_comp]
    rfl
  let _ := modObjPullback f G X
  have hG : LocallyOfFiniteType ((Over.pullback f).obj G).hom := inferInstanceAs (LocallyOfFiniteType (pullback.snd G.hom f))
  have hX : LocallyOfFiniteType ((Over.pullback f).obj X).hom := inferInstanceAs (LocallyOfFiniteType (pullback.snd X.hom f))
  have hs : Surjective (ModObj.leftSMul ((Over.pullback f).obj G) ((Over.pullback f).obj X)).left := surjective_leftSMul_pullback f G X
  let z : 𝟙_ (Over (Spec (.of K))) ⟶ (Over.pullback f).obj X :=
    Over.homMk (pullback.lift xb (𝟙 _) (hxb.trans (Category.id_comp _).symm)) (pullback.lift_snd _ _ _)
  have hz : z.left ≫ pullback.fst X.hom f = xb := pullback.lift_fst _ _ _
  refine ⟨pullback.fst X.hom f '' orbit ((Over.pullback f).obj G) z, (pullback.fst X.hom f).isOpenMap _ (isOpen_orbit z),
    (isIrreducible_orbit (G := (Over.pullback f).obj G) z).nonempty.image _, ?_⟩
  rintro _ ⟨_, ⟨c, hc, rfl⟩, rfl⟩
  let l : (Over.pullback f).obj G ⟶ (Over.pullback f).obj G ⊗ (Over.pullback f).obj X := lift (𝟙 _) (toUnit _ ≫ z)
  refine ⟨pairFst f G X (l.left c), ?_, ?_, ?_⟩
  · rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, pairFst_snd, ← Category.assoc, ← Over.comp_left, lift_snd,
      Over.comp_left, Category.assoc, hz, Scheme.Hom.comp_apply, Scheme.Hom.comp_apply]
    exact X.left.fromSpecResidueField_apply x _
  · rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, pairFst_fst, ← Category.assoc, ← Over.comp_left, lift_fst]
    have h1 := preimage_connectedComponent (Grp.mk G) K
    exact h1.ge hc
  · rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, pairFst_smul, ← Category.assoc, ← Over.comp_left]
    rfl

end Field

end SGA.SGA3.ExposeVIA
