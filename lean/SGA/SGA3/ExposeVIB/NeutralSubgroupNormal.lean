/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA3.ExposeVIB.IdentityComponent

/-!
# SGA 3, Exposé VI_B, 3.4: the identity component is invariant

* `conj_mem_connectedComponent`: over a field, for `G` locally of finite type, the connected
  component of the unit is stable under conjugation by points with values in any scheme, pointwise
  (from VI_A 2.3.1, `exists_fac_neutralComponent_conj`, at the residue field of the point).
* `conj_mem_neutralLocus`, `mul_mul_inv_mem_neutralSubgroup`: over any base, for `G` locally of
  finite type, `G⁰` is a normal subgroup functor of `G`, checked fibre by fibre. With
  `ExposeVIA.exists_opens_neutralSubgroup_of_isArtinianRing` this gives VI_A 2.3.1, "invariant",
  over an artinian local ring.
-/

set_option backward.isDefEq.respectTransparency.types false

universe u

open CategoryTheory Limits Opposite AlgebraicGeometry AlgebraicGeometry.GroupScheme MonoidalCategory
open CartesianMonoidalCategory MonObj

namespace SGA.SGA3.ExposeVIB

section Field

variable {k : Type u} [Field k] (G : Grp (Over (Spec (.of k)))) [LocallyOfFiniteType G.X.hom]

/-- Over a field, for points `c`, `d` of `G` with values in a `k`-scheme `T`, if `d(t)` lies in the
connected component of the neutral element, so does `(c d c⁻¹)(t)`. -/
lemma conj_mem_connectedComponent {T : Over (Spec (.of k))} (c d : T ⟶ G.X) (t : T.left)
    (hd : d.left t ∈ connectedComponent (identityPoint k G)) :
    (c * d * c⁻¹).left t ∈ connectedComponent (identityPoint k G) := by
  let i : (ExposeVIA.neutralComponent G).carrier.X ⟶ G.X :=
    (ExposeVIA.neutralComponent G).ι.hom.hom
  have hi : IsOpenImmersion i.left := ExposeVIA.isOpenImmersion_neutralComponent G
  have hir : Set.range i.left = connectedComponent (identityPoint k G) :=
    ExposeVIA.range_neutralComponent G
  let P : Over (Spec (.of k)) := Over.mk (T.left.fromSpecResidueField t ≫ T.hom)
  let jt : P ⟶ T := Over.homMk (T.left.fromSpecResidueField t)
  let p₀ : P.left := (⊥ : PrimeSpectrum (T.left.residueField t))
  have hp₀ : jt.left p₀ = t := T.left.fromSpecResidueField_apply t _
  have hsub : Subsingleton P.left := inferInstanceAs (Subsingleton (PrimeSpectrum _))
  have hr : Set.range (jt ≫ d).left ⊆ Set.range i.left := by
    rintro _ ⟨p, rfl⟩
    rw [hir, Subsingleton.elim p p₀, Over.comp_left, Scheme.Hom.comp_apply, hp₀]
    exact hd
  let h' : P ⟶ (ExposeVIA.neutralComponent G).carrier.X :=
    Over.homMk (IsOpenImmersion.lift i.left (jt ≫ d).left hr) (by
      rw [← Over.w i, ← Category.assoc, IsOpenImmersion.lift_fac, Over.w])
  have hh' : h' ≫ i = jt ≫ d := Over.OverMorphism.ext (IsOpenImmersion.lift_fac _ _ _)
  obtain ⟨l, hl⟩ := ExposeVIA.exists_fac_neutralComponent_conj G (jt ≫ c) h'
  have hl' : l ≫ i = jt ≫ (c * d * c⁻¹) := by
    rw [hl, hh', MonObj.comp_mul, MonObj.comp_mul, GrpObj.comp_inv]
  rw [← hp₀, ← Scheme.Hom.comp_apply, ← Over.comp_left, ← hl', Over.comp_left,
    Scheme.Hom.comp_apply, ← hir]
  exact ⟨_, rfl⟩

end Field

variable {S : Scheme.{u}} (G : Over S) [GrpObj G]

/-- VI_B 3.4: if `G` is locally of finite type, `neutralLocus G` is stable under conjugation by
any point of `G`. -/
theorem conj_mem_neutralLocus [LocallyOfFiniteType G.hom] {T : Over S} (a b : T ⟶ G)
    (t : T.left) (hb : b.left t ∈ neutralLocus G) : (a * b * a⁻¹).left t ∈ neutralLocus G := by
  obtain ⟨t', ht'⟩ := exists_fibreFst_eq T t
  rw [← ht', mem_neutralLocus_iff_fibrePoint] at hb ⊢
  have : LocallyOfFiniteType (fibreGrp G (T.hom t)).X.hom :=
    inferInstanceAs (LocallyOfFiniteType (pullback.snd G.hom _))
  rw [fibrePoint_mul, fibrePoint_mul, fibrePoint_inv, ← Hom.inv_def]
  exact conj_mem_connectedComponent (fibreGrp G (T.hom t)) _ _ t' hb

/-- **VI_B 3.4** (and **VI_A 2.3.1**, "invariant"): for `G` locally of finite type, the identity
component `G⁰` is a normal subgroup functor of `G`. -/
theorem mul_mul_inv_mem_neutralSubgroup [LocallyOfFiniteType G.hom] {T : Over S} (a b : T ⟶ G)
    (hb : b ∈ (neutralSubgroup G).obj (op T)) :
    a * b * a⁻¹ ∈ (neutralSubgroup G).obj (op T) :=
  fun t ↦ conj_mem_neutralLocus G a b t (hb t)

end SGA.SGA3.ExposeVIB
