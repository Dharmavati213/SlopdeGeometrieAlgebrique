/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA3.ExposeIV.EffectiveRelations
import SGA.SGA3.ExposeIV.SheafGroupQuotients

/-!
# SGA 3, Exposé IV, 5.2.2 and 5.2.4: quotients of groups in a category

Let `G` be a group in a category `C`, `K` a subgroup functor of `G`, and `p : G ⟶ Y` a universal effective
epimorphism such that `x`, `y` have the same image iff `x⁻¹ y` is in `K`. So `Y = G / K`, and the action of `K` on
`G` is universal effective.

* 5.2.2: `G` acts on `Y` in exactly one way that is compatible with `p`.
* 5.2.4: if `K` is invariant, `Y` has exactly one group structure such that `p` is a homomorphism.

Both follow from 5.2.1 and 5.2.3 for the canonical topology.
-/

universe v u

open CategoryTheory Limits Opposite MonoidalCategory CartesianMonoidalCategory MonObj

namespace SGA.SGA3.ExposeIV

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C] {G Y : C} [GrpObj G]

/-- A universal effective epimorphism covers for the canonical topology. -/
theorem isLocallySurjective_yoneda_map {X Y : C} {p : X ⟶ Y} (hp : IsUniversalEffectiveEpi p) :
    Presheaf.IsLocallySurjective (Sheaf.canonicalTopology C) (yoneda.map p) := by
  refine ⟨fun {U} s ↦ ?_⟩
  refine (Sheaf.canonicalTopology C).superset_covering ?_ ((Sheaf.canonicalTopology C).pullback_stable s
    ((isUniversalEffectiveEpi_iff hp.quarrable).mp hp))
  rintro V f ⟨e, he⟩
  exact ⟨e, he⟩

/-- The quotient `Y = G / K` in `C` is a quotient sheaf for the canonical topology. -/
theorem isQuotientSheaf_yoneda (K : SubgroupFunctor (yonedaGrpObj G)) {p : G ⟶ Y} (hp : IsUniversalEffectiveEpi p)
    (h : ∀ ⦃T : C⦄ (x y : T ⟶ G), x ≫ p = y ≫ p ↔ x⁻¹ * y ∈ K.obj (op T)) :
    (SectionRelation.cosetRelation K).IsQuotientSheaf (Sheaf.canonicalTopology C) (Q := yoneda.obj Y) (yoneda.map p) where
  isSheaf := Sheaf.isSheaf_yoneda_obj Y
  isLocallySurjective := isLocallySurjective_yoneda_map hp
  eq_iff U x y := (h x y).trans (SectionRelation.cosetRelation_rel K x y).symm

/-- IV 5.2.2: let `p : G ⟶ Y` be a universal effective quotient of `G` by `K`. There is exactly one action of `G` on `Y`
(on points) such that `p` is compatible with the actions, where `G` acts on itself by left translations. -/
theorem existsUnique_action_of_isUniversalEffectiveEpi (K : SubgroupFunctor (yonedaGrpObj G)) {p : G ⟶ Y}
    (hp : IsUniversalEffectiveEpi p) (h : ∀ ⦃T : C⦄ (x y : T ⟶ G), x ≫ p = y ≫ p ↔ x⁻¹ * y ∈ K.obj (op T)) :
    ∃! a : PresheafAction (yonedaGrpObj G) (yoneda.obj Y), ∀ (T : C) (g x : T ⟶ G),
      a.smul (op T) g (x ≫ p) = (g * x) ≫ p := by
  obtain ⟨a, ha, huniq⟩ := existsUnique_action (isQuotientSheaf_yoneda K hp h)
  exact ⟨a, fun T g x ↦ ha (op T) g x, fun b hb ↦ huniq b fun U g x ↦ hb U.unop g x⟩

/-- IV 5.2.4: let `p : G ⟶ Y` be a universal effective quotient of `G` by an invariant subgroup `K`. There is exactly one
group structure on `Y` (on points) such that `p` is a homomorphism. -/
theorem existsUnique_group_of_isUniversalEffectiveEpi (K : SubgroupFunctor (yonedaGrpObj G)) (hK : K.IsNormal)
    {p : G ⟶ Y} (hp : IsUniversalEffectiveEpi p)
    (h : ∀ ⦃T : C⦄ (x y : T ⟶ G), x ≫ p = y ≫ p ↔ x⁻¹ * y ∈ K.obj (op T)) :
    ∃! m : SectionGroups (yoneda.obj Y), ∀ (T : C) (x y : T ⟶ G),
      (x * y) ≫ p = (m.group (op T)).mul (x ≫ p) (y ≫ p) := by
  obtain ⟨m, hm, huniq⟩ := existsUnique_group hK (isQuotientSheaf_yoneda K hp h)
  exact ⟨m, fun T x y ↦ hm (op T) x y, fun m' hm' ↦ huniq m' fun U x y ↦ hm' U.unop x y⟩

/-- The presheaf of groups given by a group structure on sections. -/
def SectionGroups.toGrp {Q : Cᵒᵖ ⥤ Type v} (m : SectionGroups Q) : Cᵒᵖ ⥤ GrpCat.{v} where
  obj U := @GrpCat.of (Q.obj U) (m.group U)
  map {U V} f :=
    letI := m.group U
    letI := m.group V
    GrpCat.ofHom (MonoidHom.mk' (fun x ↦ Q.map f x) fun x y ↦ m.map_mul f x y)
  map_id U := by
    let := m.group U
    ext x
    exact map_op_id_apply Q x
  map_comp {U V W} f g := by
    let := m.group U
    let := m.group V
    let := m.group W
    ext x
    exact map_op_comp_apply Q f.unop g.unop x

/-- IV 5.2.4, as a group object: the quotient of `G` by an invariant subgroup has a group structure such that `p` is a
homomorphism. -/
theorem exists_grpObj_of_isUniversalEffectiveEpi (K : SubgroupFunctor (yonedaGrpObj G)) (hK : K.IsNormal)
    {p : G ⟶ Y} (hp : IsUniversalEffectiveEpi p)
    (h : ∀ ⦃T : C⦄ (x y : T ⟶ G), x ≫ p = y ≫ p ↔ x⁻¹ * y ∈ K.obj (op T)) :
    ∃ _ : GrpObj Y, IsMonHom p := by
  obtain ⟨m, hm, -⟩ := existsUnique_group_of_isUniversalEffectiveEpi K hK hp h
  let α : (m.toGrp ⋙ forget GrpCat).RepresentableBy Y :=
    { homEquiv := Equiv.refl _
      homEquiv_comp := fun f g ↦ rfl }
  letI : GrpObj Y := GrpObj.ofRepresentableBy Y m.toGrp α
  refine ⟨inferInstance, ?_⟩
  have key {T : C} (x y : T ⟶ Y) : x * y = (m.group (op T)).mul x y :=
    map_mul ((yonedaGrpObjIsoOfRepresentableBy Y m.toGrp α).hom.app (op T)).hom x y
  have hmul {T : C} (x y : T ⟶ G) : (x * y) ≫ p = (x ≫ p) * (y ≫ p) := by
    rw [key]
    exact hm T x y
  refine ⟨?_, ?_⟩
  · rw [MonObj.one_eq_one, MonObj.one_eq_one]
    have := hmul (1 : 𝟙_ C ⟶ G) 1
    rw [_root_.mul_one] at this
    exact (left_eq_mul.mp this)
  · rw [MonObj.mul_eq_mul, hmul, MonObj.mul_eq_mul, MonObj.comp_mul, tensorHom_fst, tensorHom_snd]

end SGA.SGA3.ExposeIV
