/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA4.ExposeIII.AlgebraicStructures
import SGA.SGA4.ExposeVI.FibreCohomology
import SGA.SGA4.ExposeVI.LimitGlobalSections

/-!
# SGA 4 VI 8.5.7 for abelian sheaves

Let `p : C ⥤ I` be a fibred site over a cofiltered category, with limit site `Q : C ⥤ L`. The fibres have fibre products, the
functors `f^*` keep them, and every covering sieve of a fibre contains a finite covering family.

Let `G` be an abelian sheaf on the total site, with inverse image `Q^* G`. Then the sections of `Q^* G` over `Q(X)` are the colimit
of the `G(X')`, over the cartesian arrows `X' ⟶ X`. This is said with elements:

* every section of `Q^* G` over `Q(X)` comes from `G(X')`, after restriction to some `X'` (`exists_limitSection`);
* a section of `G` over `X` that becomes `0` in `Q^* G` becomes `0` on some `X'` (`exists_restrict_eq_zero`).
-/

universe w v₁ u₁

open CategoryTheory CategoryTheory.Abelian Limits Functor Opposite SGA.SGA1.ExposeVI

namespace SGA.SGA4.ExposeVI

variable {I : Type u₁} [Category.{v₁} I] {C : Type w} [SmallCategory C] {p : C ⥤ I} {L : Type w} [SmallCategory L]
  [p.IsFibered] [IsCofiltered I] (A : FibredSite p) (Q : C ⥤ L) [Q.IsLocalization (cartesianArrows p)]

namespace FibredSite

/-- The inverse image of a sheaf of sets on the total site. -/
noncomputable abbrev inverseImageSets : Sheaf A.totalTopology (Type w) ⥤ Sheaf (A.limitTopology Q) (Type w) :=
  have := A.isContinuous_limitTopology Q
  Q.sheafPullback (Type w) A.totalTopology (A.limitTopology Q)

/-- The inverse image of an abelian sheaf on the total site. -/
noncomputable abbrev inverseImage : Sheaf A.totalTopology AddCommGrpCat.{w} ⥤ Sheaf (A.limitTopology Q) AddCommGrpCat.{w} :=
  have := A.isContinuous_limitTopology Q
  Q.sheafPullback AddCommGrpCat.{w} A.totalTopology (A.limitTopology Q)

/-- The direct image of a sheaf of sets on the limit site. -/
noncomputable abbrev directImageSets : Sheaf (A.limitTopology Q) (Type w) ⥤ Sheaf A.totalTopology (Type w) :=
  have := A.isContinuous_limitTopology Q
  Q.sheafPushforwardContinuous (Type w) A.totalTopology (A.limitTopology Q)

/-- Inverse and direct image of sheaves of sets. -/
noncomputable abbrev imageAdjunctionSets : A.inverseImageSets Q ⊣ A.directImageSets Q :=
  have := A.isContinuous_limitTopology Q
  Q.sheafAdjunctionContinuous (Type w) A.totalTopology (A.limitTopology Q)

/-- Inverse and direct image of abelian sheaves. -/
noncomputable abbrev imageAdjunction : A.inverseImage Q ⊣ A.abelianDirectImage Q :=
  have := A.isContinuous_limitTopology Q
  Q.sheafAdjunctionContinuous AddCommGrpCat.{w} A.totalTopology (A.limitTopology Q)

/-- The inverse image of abelian sheaves keeps finite limits. -/
theorem preservesFiniteLimits_inverseImage : PreservesFiniteLimits (A.inverseImage Q) := by
  have := A.isContinuous_limitTopology Q
  have : RepresentablyFlat Q := representablyFlat_of_fractions (cartesianArrows p) Q
  exact ExposeIII.sheafPullback_preservesFiniteLimits A.totalTopology (A.limitTopology Q) Q

omit [p.IsFibered] [IsCofiltered I] in
/-- The inverse image of abelian sheaves keeps finite colimits. -/
theorem preservesFiniteColimits_inverseImage [p.IsFibered] [IsCofiltered I] :
    PreservesFiniteColimits (A.inverseImage Q) := by
  have : PreservesColimitsOfSize.{0, 0} (A.inverseImage Q) := (A.imageAdjunction Q).leftAdjoint_preservesColimits
  exact PreservesColimitsOfSize.preservesFiniteColimits _

section Sets

variable (T : Sheaf A.totalTopology (Type w)) (hlan : Presieve.IsSheaf (A.limitTopology Q) (Q.op.lan.obj T.obj))

/-- The sheaf `Q_! T`. -/
noncomputable def lanSheaf : Sheaf (A.limitTopology Q) (Type w) :=
  ⟨Q.op.lan.obj T.obj, (isSheaf_iff_isSheaf_of_type _ _).2 hlan⟩

/-- The map `T ⟶ Q_* Q_! T`. -/
noncomputable def lanSheafUnit : T ⟶ (A.directImageSets Q).obj (A.lanSheaf Q T hlan) := ⟨Q.op.lanUnit.app T.obj⟩

/-- The map `Q^* T ⟶ Q_! T`. -/
noncomputable def toLanSheaf : (A.inverseImageSets Q).obj T ⟶ A.lanSheaf Q T hlan :=
  ((A.imageAdjunctionSets Q).homEquiv _ _).symm (A.lanSheafUnit Q T hlan)

theorem unit_toLanSheaf : (A.imageAdjunctionSets Q).unit.app T ≫ (A.directImageSets Q).map (A.toLanSheaf Q T hlan) =
    A.lanSheafUnit Q T hlan := by
  exact ((A.imageAdjunctionSets Q).homEquiv_unit (f := A.toLanSheaf Q T hlan)).symm.trans (Equiv.apply_symm_apply _ _)

/-- The map `Q_! T ⟶ Q^* T`. -/
noncomputable def ofLanSheaf : A.lanSheaf Q T hlan ⟶ (A.inverseImageSets Q).obj T :=
  ⟨((Q.op.lanAdjunction (Type w)).homEquiv T.obj _).symm ((A.imageAdjunctionSets Q).unit.app T).hom⟩

theorem lanSheafUnit_ofLanSheaf : A.lanSheafUnit Q T hlan ≫ (A.directImageSets Q).map (A.ofLanSheaf Q T hlan) =
    (A.imageAdjunctionSets Q).unit.app T := by
  refine (sheafToPresheaf _ _).map_injective ?_
  have h := (Q.op.lanAdjunction (Type w)).homEquiv_unit
    (f := ((Q.op.lanAdjunction (Type w)).homEquiv T.obj _).symm ((A.imageAdjunctionSets Q).unit.app T).hom)
  exact h.symm.trans (Equiv.apply_symm_apply _ _)

theorem toLanSheaf_ofLanSheaf : A.toLanSheaf Q T hlan ≫ A.ofLanSheaf Q T hlan = 𝟙 _ := by
  refine ((A.imageAdjunctionSets Q).homEquiv _ _).injective ?_
  refine ((A.imageAdjunctionSets Q).homEquiv_unit _ _ _).trans (Eq.trans ?_ ((A.imageAdjunctionSets Q).homEquiv_unit _ _ _).symm)
  refine (congrArg (fun k => (A.imageAdjunctionSets Q).unit.app T ≫ k) ((A.directImageSets Q).map_comp _ _)).trans ?_
  refine (Category.assoc _ _ _).symm.trans ?_
  refine (congrArg (fun k => k ≫ (A.directImageSets Q).map (A.ofLanSheaf Q T hlan)) (A.unit_toLanSheaf Q T hlan)).trans ?_
  refine (A.lanSheafUnit_ofLanSheaf Q T hlan).trans (Eq.trans (Category.comp_id _).symm ?_)
  exact congrArg (fun k => (A.imageAdjunctionSets Q).unit.app T ≫ k) ((A.directImageSets Q).map_id _).symm

theorem toLanSheaf_injective (Z : L) : Function.Injective ((A.toLanSheaf Q T hlan).hom.app (op Z)) := by
  refine Function.LeftInverse.injective (g := (A.ofLanSheaf Q T hlan).hom.app (op Z)) fun x => ?_
  exact congrArg (fun k => (ConcreteCategory.hom (k.hom.app (op Z))) x) (A.toLanSheaf_ofLanSheaf Q T hlan)

theorem toLanSheaf_unit {X : C} (s : T.obj.obj (op X)) :
    (A.toLanSheaf Q T hlan).hom.app (op (Q.obj X)) (((A.imageAdjunctionSets Q).unit.app T).hom.app (op X) s) =
      (Q.op.lanUnit.app T.obj).app (op X) s :=
  congrArg (fun k => (ConcreteCategory.hom (k.hom.app (op X))) s) (A.unit_toLanSheaf Q T hlan)

omit [IsCofiltered I] in
theorem cartesianElement_id (G : Cᵒᵖ ⥤ Type w) {X : C} (s : G.obj (op X)) :
    cartesianElement Q G (𝟙 X) ((cartesianArrows p).id_mem X) s = (Q.op.lanUnit.app G).app (op X) s := by
  have h : inv (Q.map (𝟙 X)) = 𝟙 _ := by
    rw [IsIso.inv_eq_of_hom_inv_id]
    rw [Category.comp_id, Q.map_id]
  rw [cartesianElement, h, Functor.lanElement, op_id]
  exact Functor.map_id_apply (Q.op.lan.obj G) _ _

include hlan in
/-- VI.8.5.7.2 for the sheaf `Q^* T`, first half. -/
theorem exists_limitSection_sets {X : C} (x : ((A.inverseImageSets Q).obj T).obj.obj (op (Q.obj X))) :
    ∃ (X' : C) (t : X' ⟶ X) (s : T.obj.obj (op X')), cartesianArrows p t ∧
      ((A.inverseImageSets Q).obj T).obj.map (Q.map t).op x = ((A.imageAdjunctionSets Q).unit.app T).hom.app (op X') s := by
  obtain ⟨X', t, ht, s, hs⟩ := exists_cartesianElement (p := p) Q T.obj
    ((A.toLanSheaf Q T hlan).hom.app (op (Q.obj X)) x)
  refine ⟨X', t, s, ht, A.toLanSheaf_injective Q T hlan _ ?_⟩
  rw [A.toLanSheaf_unit Q T hlan]
  have h1 : (A.toLanSheaf Q T hlan).hom.app (op (Q.obj X')) (((A.inverseImageSets Q).obj T).obj.map (Q.map t).op x) =
      (Q.op.lan.obj T.obj).map (Q.map t).op ((A.toLanSheaf Q T hlan).hom.app (op (Q.obj X)) x) :=
    congrArg (fun k => (ConcreteCategory.hom k) x) ((A.toLanSheaf Q T hlan).hom.naturality (Q.map t).op)
  rw [h1, hs]
  refine (map_cartesianElement Q T.obj t ht (𝟙 X') ((cartesianArrows p).id_mem X') t (𝟙 X') rfl s).trans ?_
  rw [cartesianElement_id, op_id, Functor.map_id_apply]

include hlan in
/-- VI.8.5.7.2 for the sheaf `Q^* T`, second half. -/
theorem exists_restrict_eq_sets {X : C} (s s' : T.obj.obj (op X))
    (h : ((A.imageAdjunctionSets Q).unit.app T).hom.app (op X) s = ((A.imageAdjunctionSets Q).unit.app T).hom.app (op X) s') :
    ∃ (X' : C) (t : X' ⟶ X), cartesianArrows p t ∧ T.obj.map t.op s = T.obj.map t.op s' := by
  refine (cartesianElement_eq_iff Q T.obj (𝟙 X) ((cartesianArrows p).id_mem X) s s').1 ?_
  rw [cartesianElement_id, cartesianElement_id, ← A.toLanSheaf_unit Q T hlan, ← A.toLanSheaf_unit Q T hlan, h]

end Sets

section Abelian

variable (G : Sheaf A.totalTopology AddCommGrpCat.{w})

/-- The underlying sheaf of sets on the total site. -/
noncomputable abbrev underlyingTotal : Sheaf A.totalTopology AddCommGrpCat.{w} ⥤ Sheaf A.totalTopology (Type w) :=
  sheafCompose A.totalTopology (forget AddCommGrpCat.{w})

/-- The underlying sheaf of sets on the limit site. -/
noncomputable abbrev underlyingLimit : Sheaf (A.limitTopology Q) AddCommGrpCat.{w} ⥤ Sheaf (A.limitTopology Q) (Type w) :=
  sheafCompose (A.limitTopology Q) (forget AddCommGrpCat.{w})

/-- The comparison of the inverse images of sheaves of sets and of abelian sheaves. -/
noncomputable def underlyingComparison :
    (A.inverseImageSets Q).obj (A.underlyingTotal.obj G) ⟶ (A.underlyingLimit Q).obj ((A.inverseImage Q).obj G) :=
  ((mateEquiv (A.imageAdjunction Q) (A.imageAdjunctionSets Q)).symm
    (TwoSquare.mk (A.abelianDirectImage Q) (A.underlyingLimit Q) A.underlyingTotal (A.directImageSets Q) (𝟙 _))).natTrans.app G

theorem isIso_underlyingComparison : IsIso (A.underlyingComparison Q G) := by
  have := A.isContinuous_limitTopology Q
  have : RepresentablyFlat Q := representablyFlat_of_fractions (cartesianArrows p) Q
  have h := ExposeIII.isIso_inverseImage_comparison Q A.totalTopology (A.limitTopology Q) (forget AddCommGrpCat.{w})
  exact NatIso.isIso_app_of_isIso _ G

/-- The map `G ⟶ Q_* Q^* G` on sections. -/
noncomputable def limitUnit {X : C} (s : G.obj.obj (op X)) : ((A.inverseImage Q).obj G).obj.obj (op (Q.obj X)) :=
  ((A.imageAdjunction Q).unit.app G).hom.app (op X) s

theorem underlyingComparison_unit {X : C} (s : G.obj.obj (op X)) :
    (A.underlyingComparison Q G).hom.app (op (Q.obj X))
      (((A.imageAdjunctionSets Q).unit.app (A.underlyingTotal.obj G)).hom.app (op X) s) = A.limitUnit Q G s := by
  have h := unit_mateEquiv_symm (A.imageAdjunction Q) (A.imageAdjunctionSets Q)
    (TwoSquare.mk (A.abelianDirectImage Q) (A.underlyingLimit Q) A.underlyingTotal (A.directImageSets Q) (𝟙 _)) G
  exact (congrArg (fun k => (ConcreteCategory.hom (k.hom.app (op X))) s) h).symm

theorem limitUnit_map {X Y : C} (t : Y ⟶ X) (s : G.obj.obj (op X)) :
    ((A.inverseImage Q).obj G).obj.map (Q.map t).op (A.limitUnit Q G s) = A.limitUnit Q G (G.obj.map t.op s) :=
  (congrArg (fun k => (ConcreteCategory.hom k) s) (((A.imageAdjunction Q).unit.app G).hom.naturality t.op)).symm

theorem limitUnit_zero {X : C} : A.limitUnit Q G (0 : G.obj.obj (op X)) = 0 :=
  map_zero (ConcreteCategory.hom (((A.imageAdjunction Q).unit.app G).hom.app (op X)))

variable [∀ i, HasPullbacks (Fiber p i)]
  (hlex : ∀ ⦃i j : I⦄ (f : i ⟶ j), PreservesLimitsOfShape WalkingCospan (A.cleavage.pullback f))
  (hfin : ∀ i, HasFiniteCoverings (A.topology i))

include hlex hfin in
/-- VI.8.5.7.2 for abelian sheaves, first half: every section of `Q^* G` over `Q(X)` comes from `G`, after restriction along a
cartesian arrow `X' ⟶ X`. -/
theorem exists_limitSection {X : C} (x : ((A.inverseImage Q).obj G).obj.obj (op (Q.obj X))) :
    ∃ (X' : C) (t : X' ⟶ X) (s : G.obj.obj (op X')), cartesianArrows p t ∧
      ((A.inverseImage Q).obj G).obj.map (Q.map t).op x = A.limitUnit Q G s := by
  have hiso := A.isIso_underlyingComparison Q G
  have hlan : Presieve.IsSheaf (A.limitTopology Q) (Q.op.lan.obj (A.underlyingTotal.obj G).obj) :=
    isSheaf_lan Q _ A ((isSheaf_iff_isSheaf_of_type _ _).1 (A.underlyingTotal.obj G).property) hlex hfin
  have happ : IsIso ((A.underlyingComparison Q G).hom.app (op (Q.obj X))) := by
    have : IsIso (A.underlyingComparison Q G).hom :=
      inferInstanceAs (IsIso ((sheafToPresheaf (A.limitTopology Q) (Type w)).map (A.underlyingComparison Q G)))
    infer_instance
  obtain ⟨x', hx'⟩ := ((isIso_iff_bijective _).1 happ).2 x
  obtain ⟨X', t, s, ht, h⟩ := A.exists_limitSection_sets Q (A.underlyingTotal.obj G) hlan x'
  refine ⟨X', t, s, ht, ?_⟩
  refine Eq.trans ?_ ((congrArg _ h).trans (A.underlyingComparison_unit Q G s))
  have h1 : (A.underlyingComparison Q G).hom.app (op (Q.obj X'))
      (((A.inverseImageSets Q).obj (A.underlyingTotal.obj G)).obj.map (Q.map t).op x') =
        ((A.inverseImage Q).obj G).obj.map (Q.map t).op ((A.underlyingComparison Q G).hom.app (op (Q.obj X)) x') :=
    congrArg (fun k => (ConcreteCategory.hom k) x') ((A.underlyingComparison Q G).hom.naturality (Q.map t).op)
  rw [h1, hx']

include hlex hfin in
/-- VI.8.5.7.2 for abelian sheaves, second half: a section of `G` over `X` that becomes `0` in `Q^* G` becomes `0` after
restriction along a cartesian arrow `X' ⟶ X`. -/
theorem exists_restrict_eq_zero {X : C} (s : G.obj.obj (op X)) (h : A.limitUnit Q G s = 0) :
    ∃ (X' : C) (t : X' ⟶ X), cartesianArrows p t ∧ G.obj.map t.op s = 0 := by
  have hiso := A.isIso_underlyingComparison Q G
  have hlan : Presieve.IsSheaf (A.limitTopology Q) (Q.op.lan.obj (A.underlyingTotal.obj G).obj) :=
    isSheaf_lan Q _ A ((isSheaf_iff_isSheaf_of_type _ _).1 (A.underlyingTotal.obj G).property) hlex hfin
  have happ : IsIso ((A.underlyingComparison Q G).hom.app (op (Q.obj X))) := by
    have : IsIso (A.underlyingComparison Q G).hom :=
      inferInstanceAs (IsIso ((sheafToPresheaf (A.limitTopology Q) (Type w)).map (A.underlyingComparison Q G)))
    infer_instance
  let z : (A.underlyingTotal.obj G).obj.obj (op X) := (0 : G.obj.obj (op X))
  obtain ⟨X', t, ht, h1⟩ := A.exists_restrict_eq_sets Q (A.underlyingTotal.obj G) hlan s z
    (((isIso_iff_bijective _).1 happ).1 (by
      refine (A.underlyingComparison_unit Q G s).trans (Eq.trans ?_ (A.underlyingComparison_unit Q G z).symm)
      rw [h]
      exact (A.limitUnit_zero Q G).symm))
  exact ⟨X', t, ht, Eq.trans h1 (map_zero (ConcreteCategory.hom (G.obj.map t.op)))⟩

end Abelian

end FibredSite

end SGA.SGA4.ExposeVI
