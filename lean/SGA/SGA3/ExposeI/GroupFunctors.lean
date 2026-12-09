/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import Mathlib.CategoryTheory.Monoidal.Cartesian.Normal
import SGA.Foundations.GroupScheme.GroupFunctorAction

/-!
# SGA 3, Exposé I, §2: group functors and groups with operators

SGA's `Ĉ`-groups are presheaves of groups `Cᵒᵖ ⥤ GrpCat`. The constructions are in
`SGA.Foundations.GroupScheme.GroupFunctor` and `GroupFunctorAction`; this file records them under
SGA's numbers, with the facts that SGA states about them.

The functor `Aut(E)` and the morphism `G ⟶ Aut(E)` attached to an action (2.3.1) are in
`AutomorphismFunctors`.
-/

universe w v u

open CategoryTheory Opposite Limits MonoidalCategory CartesianMonoidalCategory MonObj

namespace SGA.SGA3.ExposeI

variable {C : Type u} [Category.{v} C]

section Representable

variable [CartesianMonoidalCategory C]

/-- I.2.1.2: the functor from `C`-groups to `Ĉ`-groups is fully faithful. -/
alias groupFunctorFullyFaithful := CategoryTheory.yonedaGrpFullyFaithful

/-- I.2.1.2: a group structure on the functor `h_X` defines a group structure on `X`. -/
alias groupOfRepresentable := CategoryTheory.GrpObj.ofRepresentableBy

/-- I.2.1.2: the `Ĉ`-groups which come from a `C`-group are those whose underlying presheaf of
sets is representable. -/
theorem essImage_groupFunctor :
    (yonedaGrp (C := C)).essImage = fun F ↦ (F ⋙ forget _).IsRepresentable :=
  essImage_yonedaGrp

/-- I.2.3.6: a subgroup `H ⟶ G` of a `C`-group is invariant iff `H(S)` is invariant in `G(S)` for
every `S` (mathlib's `IsMonHom.Normal` is the condition on `C`-groups). -/
alias normal_iff := CategoryTheory.IsMonHom.normal_iff_normal_monoidHom

/-- I.2.3.6.1: the kernel of a morphism of `C`-groups `u : G ⟶ H` is represented by the fibre
product of `u` and the unit section of `H`. -/
alias kernelRepresentableBy := CategoryTheory.kerRepresentableBy

end Representable

variable {G H W : Cᵒᵖ ⥤ GrpCat.{w}} {E : Cᵒᵖ ⥤ Type w}

/-- I.2.3.1: an action of a `Ĉ`-group on an object of `Ĉ`. -/
alias GroupFunctorAction := CategoryTheory.PresheafAction

/-- I.2.3.2: the invariants of an action, with SGA's definition. -/
theorem mem_invariants (a : PresheafAction G E) {U : Cᵒᵖ} (x : E.obj U) :
    x ∈ a.invariants.obj U ↔
      ∀ ⦃V : Cᵒᵖ⦄ (f : U ⟶ V) (g : G.obj V), a.smul V g (E.map f x) = E.map f x := Iff.rfl

/-- I.2.3.2: `E^G` is the largest subobject of `E` on which `G` acts trivially. -/
theorem le_invariants_iff (a : PresheafAction G E) (F : Subfunctor E) :
    F ≤ a.invariants ↔
      ∀ (U : Cᵒᵖ) (g : G.obj U) (x : E.obj U), x ∈ F.obj U → a.smul U g x = x := by
  refine ⟨fun h U g x hx ↦ ?_, fun h U x hx V f g ↦ h V g _ (F.map f hx)⟩
  simpa only [E.map_id, types_id_apply] using h U hx (𝟙 U) g

/-- I.2.3.3: the normalizer of a subobject `F`: `ρ(g) F(S') = F(S')` for every `S' → S`. -/
theorem mem_normalizer (a : PresheafAction G E) (F : Subfunctor E) {U : Cᵒᵖ} (g : G.obj U) :
    g ∈ (a.normalizer F).obj U ↔
      ∀ ⦃V : Cᵒᵖ⦄ (f : U ⟶ V), a.smul V ((G.map f).hom g) '' F.obj V = F.obj V := by
  refine ⟨fun h V f ↦ ?_, fun h V f x ↦ ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩⟩
  · refine Set.Subset.antisymm ?_ fun y hy ↦ ?_
    · rintro _ ⟨x, hx, rfl⟩
      exact (h f x).mpr hx
    · refine ⟨a.smul V ((G.map f).hom g)⁻¹ y, (h f _).mp ?_, a.smul_inv_smul _ _ _⟩
      rwa [a.smul_inv_smul]
  · rw [← h f] at hx
    obtain ⟨y, hy, hyx⟩ := hx
    have := congrArg (a.smul V ((G.map f).hom g)⁻¹) hyx
    rw [a.inv_smul_smul, a.inv_smul_smul] at this
    rwa [← this]
  · rw [← h f]
    exact ⟨x, hx, rfl⟩

/-- I.2.3.3: the centralizer of a subobject `F`: `ρ(g)` is the identity on `F(S')` for every
`S' → S`. -/
theorem mem_centralizer (a : PresheafAction G E) (F : Subfunctor E) {U : Cᵒᵖ} (g : G.obj U) :
    g ∈ (a.centralizer F).obj U ↔ ∀ ⦃V : Cᵒᵖ⦄ (f : U ⟶ V) (x : E.obj V), x ∈ F.obj V →
      a.smul V ((G.map f).hom g) x = x := Iff.rfl

/-- I.2.3.3.1: the normalizer and the centralizer of a global section `x` both are its
stabilizer. -/
theorem normalizer_eq_centralizer_of_section (a : PresheafAction G E) (x : ∀ U : Cᵒᵖ, E.obj U)
    (hx : ∀ ⦃U V : Cᵒᵖ⦄ (f : U ⟶ V), E.map f (x U) = x V) :
    a.normalizer (PresheafAction.subfunctorOfSection x hx) =
      a.centralizer (PresheafAction.subfunctorOfSection x hx) :=
  (a.stabilizer_eq_normalizer x hx).symm.trans (a.stabilizer_eq_centralizer x hx)

/-- I.2.3.3.2: the formation of invariants commutes with base change. -/
alias mem_invariants_over := CategoryTheory.PresheafAction.mem_invariants_over_obj

/-- I.2.3.3.2: the formation of normalizers commutes with base change. -/
alias mem_normalizer_over := CategoryTheory.PresheafAction.mem_normalizer_over_obj

/-- I.2.3.3.2: the formation of centralizers commutes with base change. -/
alias mem_centralizer_over := CategoryTheory.PresheafAction.mem_centralizer_over_obj

/-- I.2.3.5 a): an action of a `Ĉ`-group on a `Ĉ`-group by group automorphisms. -/
alias GroupFunctorGroupAction := CategoryTheory.PresheafGroupAction

/-- I.2.3.5 b): the semidirect product of `Ĉ`-groups. -/
alias semidirectProduct := CategoryTheory.PresheafGroupAction.semidirect

/-- I.2.3.6: the centre of a `Ĉ`-group. -/
alias center := CategoryTheory.SubgroupFunctor.center

/-- I.2.3.6: `G` is commutative iff its centre is `G`. -/
theorem center_eq_top_iff :
    SubgroupFunctor.center G = ⊤ ↔ ∀ (U : Cᵒᵖ) (g h : G.obj U), g * h = h * g := by
  refine ⟨fun h U g g' ↦ ?_, fun h ↦ SubgroupFunctor.ext fun U ↦ ?_⟩
  · have hg : g ∈ (SubgroupFunctor.center G).obj U := by
      rw [h]
      exact Subgroup.mem_top g
    have := (SubgroupFunctor.mem_center_obj g).mp hg (𝟙 U) g'
    rwa [G.map_id, GrpCat.hom_id, MonoidHom.id_apply] at this
  · refine eq_top_iff.mpr fun g _ ↦ (SubgroupFunctor.mem_center_obj g).mpr fun V f x ↦ h V _ _

/-- I.2.3.6: a subgroup functor is invariant (its normalizer is `G`) iff `H(S)` is invariant in
`G(S)` for every `S`. -/
theorem normalizer_eq_top_iff (K : SubgroupFunctor G) :
    K.normalizer = ⊤ ↔ ∀ U, (K.obj U).Normal := K.isNormal_iff_normalizer_eq_top.symm

/-- I.2.3.6.1: the kernel of a morphism of `Ĉ`-groups is invariant. -/
theorem ker_normal (φ : G ⟶ H) (U : Cᵒᵖ) : ((SubgroupFunctor.ker φ).obj U).Normal :=
  SubgroupFunctor.ker_isNormal φ U

/-- I.2.3.6.2: faithful actions. -/
alias IsFaithful := CategoryTheory.PresheafAction.IsFaithful

/-- I.2.3.7: if `f : W ⟶ G` has a section `u`, then `W` is the semidirect product of `ker f` by
`G`, for the action `(g, h) ↦ u(g) h u(g)⁻¹`. -/
alias semidirectProductIsoOfSection := CategoryTheory.PresheafGroupAction.isoOfSection

/-- I.2.3.7: a section of a morphism of `Ĉ`-groups is a monomorphism. -/
theorem mono_of_section (f : W ⟶ G) (u : G ⟶ W) (hu : u ≫ f = 𝟙 G) : Mono u :=
  have : Mono (u ≫ f) := hu ▸ inferInstance
  mono_of_mono u f

end SGA.SGA3.ExposeI
