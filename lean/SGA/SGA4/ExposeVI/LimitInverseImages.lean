/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import StacksFrontier.CategoryTheory.Sites.Cohomology.FilteredColimits.SectionsOnALocallySmallSite
import SGA.SGA4.ExposeVI.LimitCohomology

/-!
# SGA 4 VI 8.7.7: inverse images of a sheaf on one fibre

Let `p : C ⥤ I` be a fibred site over a cofiltered category, with limit site `Q : C ⥤ L`. Let `M` be an abelian sheaf on the fibre of
`i`. Its inverse image on the total site is written `M'` here.

* The inverse image of `M'` on the limit site is the inverse image of `M` (`inverseImageExtendIso`).
* If `i` is a final object of `I`, then the restriction of `M'` to the fibre of `j` is `f^* M`, for `f : j ⟶ i`
  (`restrictExtendIso`). Together with `exists_limitExt` this is 8.7.7.1: the cohomology of the inverse image of `M` on the limit is the colimit of
  the cohomology of the `f^* M`.
* 8.7.7: the cohomology functors of the limit site commute with filtered colimits (`isIso_colimit_post_limit`).
-/

universe w w₃ w₄ v₁ u₁

open CategoryTheory CategoryTheory.Abelian Limits Functor Opposite SGA.SGA1.ExposeVI

namespace SGA.SGA4.ExposeVI

variable {I : Type u₁} [Category.{v₁} I] {C : Type w} [SmallCategory C] {p : C ⥤ I} (A : FibredSite p)

namespace FibredSite

/-- The inverse image on the total site of an abelian sheaf on one fibre. -/
noncomputable abbrev extend (i : I) : Sheaf (A.topology i) AddCommGrpCat.{w} ⥤ Sheaf A.totalTopology AddCommGrpCat.{w} :=
  have := A.isContinuous_fiberInclusion i
  (Fiber.fiberInclusion : Fiber p i ⥤ C).sheafPullback AddCommGrpCat.{w} (A.topology i) A.totalTopology

/-- The inverse image on the total site is left adjoint to the restriction to the fibre. -/
noncomputable abbrev extendAdjunction (i : I) : A.extend i ⊣ A.restrict i :=
  have := A.isContinuous_fiberInclusion i
  (Fiber.fiberInclusion : Fiber p i ⥤ C).sheafAdjunctionContinuous AddCommGrpCat.{w} (A.topology i) A.totalTopology

/-- The inverse image functor `f^*` for abelian sheaves on the fibres. -/
noncomputable abbrev fibreInverseImage {i j : I} (f : j ⟶ i) :
    Sheaf (A.topology i) AddCommGrpCat.{w} ⥤ Sheaf (A.topology j) AddCommGrpCat.{w} :=
  have := A.isContinuous f
  (A.cleavage.pullback f).sheafPullback AddCommGrpCat.{w} (A.topology i) (A.topology j)

/-- The direct image functor `f_*` for abelian sheaves on the fibres. -/
noncomputable abbrev fibreDirectImage {i j : I} (f : j ⟶ i) :
    Sheaf (A.topology j) AddCommGrpCat.{w} ⥤ Sheaf (A.topology i) AddCommGrpCat.{w} :=
  have := A.isContinuous f
  (A.cleavage.pullback f).sheafPushforwardContinuous AddCommGrpCat.{w} (A.topology i) (A.topology j)

/-- The functors `f^*` and `f_*` are adjoint. -/
noncomputable abbrev fibreAdjunction {i j : I} (f : j ⟶ i) : A.fibreInverseImage f ⊣ A.fibreDirectImage f :=
  have := A.isContinuous f
  (A.cleavage.pullback f).sheafAdjunctionContinuous AddCommGrpCat.{w} (A.topology i) (A.topology j)

/-- The right adjoint of the restriction to a fibre. -/
noncomputable abbrev coextend (i : I) : Sheaf (A.topology i) AddCommGrpCat.{w} ⥤ Sheaf A.totalTopology AddCommGrpCat.{w} :=
  have := A.isCocontinuous_fiberInclusion i
  (Fiber.fiberInclusion : Fiber p i ⥤ C).sheafPushforwardCocontinuous AddCommGrpCat.{w} (A.topology i) A.totalTopology

/-- The restriction to a fibre has a right adjoint. -/
noncomputable abbrev coextendAdjunction (i : I) : A.restrict i ⊣ A.coextend i :=
  have := A.isContinuous_fiberInclusion i
  have := A.isCocontinuous_fiberInclusion i
  (Fiber.fiberInclusion : Fiber p i ⥤ C).sheafAdjunctionCocontinuous AddCommGrpCat.{w} (A.topology i) A.totalTopology

/-- The maps `G(X) → G(f^* X)`. -/
noncomputable def restrictTransport {i j : I} (f : j ⟶ i) : A.restrict i ⟶ A.restrict j ⋙ A.fibreDirectImage f where
  app G := ⟨whiskerRight (NatTrans.op (A.cleavage.transportNatTrans f)) G.obj⟩
  naturality G G' φ := by
    refine (sheafToPresheaf _ _).map_injective ?_
    ext X s
    exact congrArg (fun k => (ConcreteCategory.hom k) s) (φ.hom.naturality (A.cleavage.transport f X.unop).op).symm

/-- The comparison map for the right adjoints. -/
noncomputable def coextendRestrict {i j : I} (f : j ⟶ i) : A.coextend j ⋙ A.restrict i ⟶ A.fibreDirectImage f :=
  whiskerLeft (A.coextend j) (A.restrictTransport f) ≫
    whiskerRight (A.coextendAdjunction j).counit (A.fibreDirectImage f)

/-- If `i` is a final object of the base, then an arrow from an object of the fibre of `j` to `X` factors in one way through
`f^* X`. -/
theorem existsUnique_factor_of_isTerminal {i j : I} (hi : IsTerminal i) (f : j ⟶ i) (X : Fiber p i) (Z : Fiber p j)
    (h : Z.val ⟶ X.val) : ∃! l : Z ⟶ (A.cleavage.pullback f).obj X, l.val ≫ A.cleavage.transport f X = h := by
  obtain ⟨b, hb⟩ := exists_isHomLift Z X h
  obtain rfl : b = f := hi.hom_ext _ _
  refine ⟨vertical A.cleavage b h, vertical_transport A.cleavage b h, fun l hl => ?_⟩
  refine Subtype.ext (IsCartesian.ext p b (A.cleavage.transport b X) _ _ ?_)
  rw [vertical_transport]
  exact hl

/-- The arrow `f^* X ⟶ X` is initial among the arrows from `op X` to the fibre of `j`. -/
noncomputable def isInitialTransport {i j : I} (hi : IsTerminal i) (f : j ⟶ i) (X : Fiber p i) :
    IsInitial (StructuredArrow.mk (S := op X.val) (T := (Fiber.fiberInclusion : Fiber p j ⥤ C).op)
      (Y := op ((A.cleavage.pullback f).obj X)) (A.cleavage.transport f X).op) :=
  have key (b : StructuredArrow (op X.val) (Fiber.fiberInclusion : Fiber p j ⥤ C).op) :=
    A.existsUnique_factor_of_isTerminal hi f X b.right.unop b.hom.unop
  IsInitial.ofUniqueHom
    (fun b => StructuredArrow.homMk (key b).choose.op (Quiver.Hom.unop_inj (key b).choose_spec.1))
    (fun b m => by
      refine StructuredArrow.hom_ext _ _ (Quiver.Hom.unop_inj ?_)
      refine (key b).choose_spec.2 m.right.unop ?_
      exact congrArg Quiver.Hom.unop (StructuredArrow.w m))

/-- If `i` is a final object of the base, the comparison map for the right adjoints is an isomorphism. -/
theorem isIso_coextendRestrict {i j : I} (hi : IsTerminal i) (f : j ⟶ i) : IsIso (A.coextendRestrict f) := by
  have := A.isContinuous_fiberInclusion j
  have := A.isCocontinuous_fiberInclusion j
  have key : ∀ (N : Sheaf (A.topology j) AddCommGrpCat.{w}) (X : (Fiber p i)ᵒᵖ),
      IsIso (((A.coextendRestrict f).app N).hom.app X) := by
    intro N X
    let u : (Fiber p j)ᵒᵖ ⥤ Cᵒᵖ := (Fiber.fiberInclusion : Fiber p j ⥤ C).op
    have hlim := u.isPointwiseRightKanExtensionRanCounit N.obj (op X.unop.val)
    have h1 := hlim.isIso_π_app_of_isInitial _ (A.isInitialTransport hi f X.unop)
    have e : ((A.coextendRestrict f).app N).hom.app X =
        (u.ran.obj N.obj).map (A.cleavage.transport f X.unop).op ≫
          (u.ranCounit.app N.obj).app (op ((A.cleavage.pullback f).obj X.unop)) := by
      have h2 := (Fiber.fiberInclusion : Fiber p j ⥤ C).sheafAdjunctionCocontinuous_counit_app_hom AddCommGrpCat.{w}
        (A.topology j) A.totalTopology N
      have h3 := congrArg (fun k => k.app (op ((A.cleavage.pullback f).obj X.unop))) h2
      exact congrArg (fun k => (u.ran.obj N.obj).map (A.cleavage.transport f X.unop).op ≫ k) h3
    rw [e]
    exact h1
  have key2 : ∀ N : Sheaf (A.topology j) AddCommGrpCat.{w}, IsIso ((A.coextendRestrict f).app N) := by
    intro N
    have hN : IsIso ((A.coextendRestrict f).app N).hom := by
      have := key N
      exact NatIso.isIso_of_isIso_app _
    have hN' : IsIso ((sheafToPresheaf (A.topology i) AddCommGrpCat.{w}).map ((A.coextendRestrict f).app N)) := hN
    exact isIso_of_fully_faithful (sheafToPresheaf (A.topology i) AddCommGrpCat.{w}) _
  exact NatIso.isIso_of_isIso_app _

/-- If `i` is a final object of the base, then the restriction to the fibre of `j` of the inverse image of a sheaf `M` on the fibre of `i` is
`f^* M`. SGA uses this section `f ↦ f^* M` in 8.7.5 and 8.7.7. -/
noncomputable def restrictExtendIso {i j : I} (hi : IsTerminal i) (f : j ⟶ i) :
    A.extend i ⋙ A.restrict j ≅ A.fibreInverseImage f :=
  have := A.isIso_coextendRestrict hi f
  Adjunction.leftAdjointUniq ((A.extendAdjunction i).comp (A.coextendAdjunction j))
    ((A.fibreAdjunction f).ofNatIsoRight (asIso (A.coextendRestrict f)).symm)

variable {L : Type w} [SmallCategory L] (Q : C ⥤ L) [Q.IsLocalization (cartesianArrows p)] [p.IsFibered] [IsCofiltered I]

/-- The functors from the fibres to the limit site are continuous. -/
theorem isContinuous_fibreLimit (i : I) :
    ((Fiber.fiberInclusion : Fiber p i ⥤ C) ⋙ Q).IsContinuous (A.topology i) (A.limitTopology Q) := by
  have := A.isContinuous_fiberInclusion i
  have := A.isContinuous_limitTopology Q
  exact Functor.isContinuous_comp _ _ (A.topology i) A.totalTopology (A.limitTopology Q)

/-- The inverse image on the limit site of an abelian sheaf on one fibre (`μ_i^*` in SGA). -/
noncomputable abbrev fibreToLimit (i : I) :
    Sheaf (A.topology i) AddCommGrpCat.{w} ⥤ Sheaf (A.limitTopology Q) AddCommGrpCat.{w} :=
  have := A.isContinuous_fibreLimit Q i
  ((Fiber.fiberInclusion : Fiber p i ⥤ C) ⋙ Q).sheafPullback AddCommGrpCat.{w} (A.topology i) (A.limitTopology Q)

/-- The inverse image on the limit site goes through the total site. -/
noncomputable def inverseImageExtendIso (i : I) : A.extend i ⋙ A.inverseImage Q ≅ A.fibreToLimit Q i :=
  have := A.isContinuous_fiberInclusion i
  have := A.isContinuous_limitTopology Q
  have := A.isContinuous_fibreLimit Q i
  Adjunction.leftAdjointUniq ((A.extendAdjunction i).comp (A.imageAdjunction Q))
    ((((Fiber.fiberInclusion : Fiber p i ⥤ C) ⋙ Q).sheafAdjunctionContinuous AddCommGrpCat.{w} (A.topology i)
      (A.limitTopology Q)).ofNatIsoRight (Functor.sheafPushforwardContinuousComp (Fiber.fiberInclusion : Fiber p i ⥤ C) Q
        AddCommGrpCat.{w} (A.topology i) A.totalTopology (A.limitTopology Q)).symm)

end FibredSite

/-! ### Filtered colimits -/

section Colimits

attribute [local instance] Stacks.Cohomology.hasSheafify_largeCoefficients Stacks.Cohomology.enoughInjectives_largeCoefficients

/-- If a site has fibre products and finite covering families, then its cohomology functors commute with filtered colimits
(Stacks 0739). -/
theorem isIso_colimit_post_of_finite_coverings {D : Type w} [SmallCategory D] [HasPullbacks D] {J : GrothendieckTopology D}
    (hJ : HasFiniteCoverings J) (q : ℕ) (U : D) {K : Type w} [SmallCategory K] [IsFiltered K]
    (F : K ⥤ Sheaf J AddCommGrpCat.{w}) :
    IsIso (colimit.post F (((sheafSections J AddCommGrpCat.{w}).obj (op U)).rightDerived q)) :=
  Stacks.Cohomology.isIso_colimit_post_rightDerived_sheafSections_largeCoefficients.{w} J Set.univ
    (fun U => {E : PreZeroHypercover.{w} U | Finite E.I₀ ∧ E.sieve₀ ∈ J U}) (fun _ _ hE => hE.2)
    (fun U E hE => ⟨hE.1, trivial, fun _ => trivial, fun n a =>
      Stacks.Cohomology.exists_widePullback_in Set.univ
        (fun f g _ _ _ => ⟨pullback.cone f g, ⟨pullback.isLimit f g⟩, trivial⟩) trivial (n + 1)
        (fun i => E.X (a i)) (fun i => E.f (a i)) (fun _ => trivial)⟩)
    (fun U _ R hR => by
      obtain ⟨E, h1, h2, h3⟩ := exists_finite_preZeroHypercover hJ R hR
      exact ⟨E, ⟨h1, h2⟩, h3⟩) q U trivial F

variable {L : Type w} [SmallCategory L] (Q : C ⥤ L) [Q.IsLocalization (cartesianArrows p)] [p.IsFibered] [IsCofiltered I]

/-- VI.8.7.7, second sentence: the functors `H^q(Z, -)` commute with filtered colimits, for all objects `Z` of the limit site. The fibres
have fibre products and finite covering families, and the functors `f^*` are flat. (SGA says this for `Z = μ_i^*(X)`, if the functors
`H^q(X, -)` commute with filtered colimits. This is true here, by `isIso_colimit_post_of_finite_coverings`.) -/
theorem isIso_colimit_post_limit [∀ i, HasPullbacks (Fiber p i)]
    (hflat : ∀ ⦃i j : I⦄ (f : i ⟶ j), RepresentablyFlat (A.cleavage.pullback f))
    (hfin : ∀ i, HasFiniteCoverings (A.topology i)) (q : ℕ) (Z : L) {K : Type w} [SmallCategory K] [IsFiltered K]
    (F : K ⥤ Sheaf (A.limitTopology Q) AddCommGrpCat.{w}) :
    IsIso (colimit.post F (((sheafSections (A.limitTopology Q) AddCommGrpCat.{w}).obj (op Z)).rightDerived q)) := by
  have := hasPullbacks_limit Q A.cleavage hflat
  exact isIso_colimit_post_of_finite_coverings (A.hasFiniteCoverings_limit hfin Q) q Z F

end Colimits

/-! ### The colimit over the stages -/

namespace FibredSite

variable {L : Type w} [SmallCategory L] (Q : C ⥤ L) [Q.IsLocalization (cartesianArrows p)] [p.IsFibered] [IsCofiltered I]
  [∀ i, HasPullbacks (Fiber p i)]
  (hlex : ∀ ⦃i j : I⦄ (f : i ⟶ j), PreservesLimitsOfShape WalkingCospan (A.cleavage.pullback f))
  (hfin : ∀ i, HasFiniteCoverings (A.topology i))
  [HasExt.{w₃} (Sheaf (A.limitTopology Q) AddCommGrpCat.{w})] [HasExt.{w₄} (Sheaf A.totalTopology AddCommGrpCat.{w})]

include hlex hfin in
/-- VI.8.7.7, first half, over the stages: let `X` be an object of the fibre of `i`, and `G` an abelian sheaf on the total site. Every
class in `H^q(Q(X), Q^* G)` comes from `H^q(f^* X, G)` for some `f : j ⟶ i`. -/
theorem exists_limitExt_stage {G : Sheaf A.totalTopology AddCommGrpCat.{w}} {i : I} (X : Fiber p i) {q : ℕ}
    (x : Ext.{w₃} ((freeSheaf (A.limitTopology Q)).obj (Q.obj X.val)) ((A.inverseImage Q).obj G) q) :
    ∃ (j : I) (f : j ⟶ i) (y : Ext.{w₄} ((freeSheaf A.totalTopology).obj ((A.cleavage.pullback f).obj X).val) G q),
      A.limitExt Q y = (Ext.mk₀ ((freeSheaf (A.limitTopology Q)).map (Q.map (A.cleavage.transport f X)))).comp x (zero_add q) := by
  obtain ⟨X', t, y, ht, hy⟩ := A.exists_limitExt.{w, w₃, w₄} Q hlex hfin (X := X.val) x
  obtain ⟨γ, hγ⟩ := FibredSite.exists_isHomLift (⟨X', rfl⟩ : Fiber p (p.obj X')) X t
  obtain ⟨u, hu⟩ := exists_factor_over (Z := (A.cleavage.pullback γ).obj X) (Y := X) t ht γ hγ (𝟙 _) (A.cleavage.transport γ X) (by
    rw [Category.id_comp]
    exact (A.cleavage.transport_isCartesian γ X).toIsHomLift)
  refine ⟨_, γ, (Ext.mk₀ ((freeSheaf A.totalTopology).map u)).comp y (zero_add q), ?_⟩
  refine (A.limitExt_restrict Q u y).trans ?_
  rw [hy, ← Ext.comp_assoc_of_second_deg_zero, Ext.mk₀_comp_mk₀, ← Functor.map_comp, ← Q.map_comp, hu]

include hlex hfin in
/-- VI.8.7.7, second half, over the stages: a class in `H^q(f^* X, G)` that becomes `0` in `H^q(Q(f^* X), Q^* G)` becomes `0` in
`H^q((m ≫ f)^* X, G)` for some `m : k ⟶ j`. -/
theorem exists_stageMap_eq_zero {G : Sheaf A.totalTopology AddCommGrpCat.{w}} {i j : I} (f : j ⟶ i) (X : Fiber p i) {q : ℕ}
    (y : Ext.{w₄} ((freeSheaf A.totalTopology).obj ((A.cleavage.pullback f).obj X).val) G q)
    (hy : A.limitExt.{w, w₃, w₄} Q y = 0) :
    ∃ (k : I) (m : k ⟶ j), (Ext.mk₀ ((freeSheaf A.totalTopology).map (A.stageMap f m X))).comp y (zero_add q) = 0 := by
  obtain ⟨X', t, ht, h⟩ := A.exists_restrict_limitExt_eq_zero.{w, w₃, w₄} Q hlex hfin y hy
  obtain ⟨γ, hγ⟩ := FibredSite.exists_isHomLift (⟨X', rfl⟩ : Fiber p (p.obj X')) ((A.cleavage.pullback f).obj X) t
  obtain ⟨u, hu⟩ := exists_factor_over (Z := (A.cleavage.pullback (γ ≫ f)).obj X) (Y := (A.cleavage.pullback f).obj X) t ht γ hγ
    (𝟙 _) (A.stageMap f γ X) (by
      rw [Category.id_comp]
      exact A.stageMap_isHomLift f γ X)
  refine ⟨_, γ, ?_⟩
  have h1 : (freeSheaf A.totalTopology).map (A.stageMap f γ X) =
      (freeSheaf A.totalTopology).map u ≫ (freeSheaf A.totalTopology).map t := by rw [← Functor.map_comp, hu]
  rw [h1, ← Ext.mk₀_comp_mk₀, Ext.comp_assoc_of_second_deg_zero, h, Ext.comp_zero]

end FibredSite

end SGA.SGA4.ExposeVI
