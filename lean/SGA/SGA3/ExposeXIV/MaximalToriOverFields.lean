/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import Mathlib.AlgebraicGeometry.Morphisms.FormallyUnramified
import SGA.Foundations.Etale.SectionsPointwiseSepClosed
import SGA.SGA3.ExposeXII.ConnectedCentralizers
import SGA.SGA3.ExposeXII.WithoutBorelHypothesis

/-!
# SGA 3, Exposé XIV, 1.1: maximal tori over separably closed fields

* `exists_section_of_etale`: an étale morphism to the spectrum of a separably closed field has a section through every point.
* `exists_maximalTorus_of_isSepClosed`: XIV 1.1 for separably closed fields. A smooth affine group over such a field has a maximal torus.
* `exists_cartanSubgroup_of_isSepClosed`: it has a Cartan subgroup.

Over an arbitrary field, 1.1 is deeper. This case follows from XII 1.7 b).
-/

set_option backward.isDefEq.respectTransparency.types false

universe u

open CategoryTheory Limits Opposite AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory IsLocalRing
open MonObj SGA.SGA3.ExposeXI SGA.SGA3.ExposeXII GroupScheme

namespace SGA.SGA3.ExposeXIV

variable {k : Type u} [Field k] [IsSepClosed k]

omit [IsSepClosed k] in
/-- The spectrum of the residue field of the point of `Spec k` is `Spec k`. -/
lemma isIso_fromSpecResidueField (s : Spec (.of k)) : IsIso ((Spec (.of k)).fromSpecResidueField s) := by
  have h1 : Set.range ((Spec (.of k)).fromSpecResidueField s) = Set.univ := by
    rw [Scheme.range_fromSpecResidueField]
    exact Set.eq_univ_of_forall fun x ↦ Subsingleton.elim (α := PrimeSpectrum k) x s
  have h2 : IsClosedImmersion ((Spec (.of k)).fromSpecResidueField s) := IsClosedImmersion.of_isPreimmersion _ (by
    rw [h1]
    exact isClosed_univ)
  have h3 : Surjective ((Spec (.of k)).fromSpecResidueField s) := ⟨Set.range_eq_univ.mp h1⟩
  exact isIso_of_isClosedImmersion_of_surjective _

/-- An étale morphism to the spectrum of a separably closed field has a section through every point. -/
theorem exists_section_of_etale {V : Scheme.{u}} (f : V ⟶ Spec (.of k)) [Etale f] (v : V) : ∃ p : Spec (.of k) ⟶ V, p ≫ f = 𝟙 _ := by
  let s := f v
  have h1 := isIso_fromSpecResidueField (k := k) s
  let j : CommRingCat.of k ⟶ (Spec (.of k)).residueField s := Spec.preimage ((Spec (.of k)).fromSpecResidueField s)
  have hj : Spec.map j = (Spec (.of k)).fromSpecResidueField s := Spec.map_preimage _
  have hjb : Function.Bijective j.hom := isIso_SpecMap_iff.mp (by
    rw [hj]
    exact h1)
  have hsep : IsSepClosed ((Spec (.of k)).residueField s) := IsSepClosed.of_bijective_ringHom j.hom hjb
  -- the residue field extension is trivial
  let := (f.residueFieldMap v).hom.toAlgebra
  have h2 : Algebra.IsSeparable ((Spec (.of k)).residueField s) (V.residueField v) := inferInstance
  have h3 : Function.Bijective (f.residueFieldMap v).hom := IsSepClosed.algebraMap_bijective (k := (Spec (.of k)).residueField s) (K := V.residueField v)
  have h4 : IsIso (f.residueFieldMap v) := (ConcreteCategory.isIso_iff_bijective _).mpr h3
  have h5 : V.fromSpecResidueField v ≫ f = Spec.map (f.residueFieldMap v) ≫ (Spec (.of k)).fromSpecResidueField s :=
    (Scheme.Hom.SpecMap_residueFieldMap_fromSpecResidueField f v).symm
  have h6 : IsIso (V.fromSpecResidueField v ≫ f) := by
    rw [h5]
    infer_instance
  exact ⟨inv (V.fromSpecResidueField v ≫ f) ≫ V.fromSpecResidueField v, by rw [Category.assoc, IsIso.inv_hom_id]⟩

variable (G : Grp (Over (Spec (.of k)))) [IsAffineHom G.X.hom] [Smooth G.X.hom]

/-- XIV 1.1 for separably closed fields: a smooth affine group over such a field has a maximal torus. (SGA: every field, and `G` need not be affine.) -/
theorem exists_maximalTorus_of_isSepClosed : ∃ K : SubgroupSections G (Over.mk (𝟙 (Spec (.of k)))), IsMaximalTorus K := by
  have hr : IsLocallyConstant (reductiveRank G) := (IsLocallyConstant.iff_exists_open _).mpr fun x ↦
    ⟨Set.univ, isOpen_univ, trivial, fun y _ ↦ congrArg _ (Subsingleton.elim (α := PrimeSpectrum k) y x)⟩
  have htorus : ∀ s : Spec (.of k), ∃ (V : Scheme.{u}) (f : V ⟶ Spec (.of k)), Etale f ∧ s ∈ Set.range f ∧
      ∃ K : SubgroupSections G (Over.mk f), IsMaximalTorus K := ((Unconditional.locallyConstant_reductiveRank_tfae G).out 1 2).mp hr
  obtain ⟨V, f, hf, ⟨v, -⟩, K, hK⟩ := htorus (closedPoint k)
  obtain ⟨p, hp⟩ := exists_section_of_etale f v
  exact ⟨K.res (Over.homMk p hp : Over.mk (𝟙 (Spec (.of k))) ⟶ Over.mk f), hK.res _⟩

/-- XIV 1.1 for separably closed fields: a smooth affine group over such a field has a Cartan subgroup, the centralizer of a maximal torus. (SGA: every field, and
`G` need not be affine.) -/
theorem exists_cartanSubgroup_of_isSepClosed : ∃ (C : Grp (Over (Spec (.of k)))) (c : C ⟶ G), IsCartanSubgroup c := by
  obtain ⟨K, hK⟩ := exists_maximalTorus_of_isSepClosed G
  obtain ⟨C, c, hc, -⟩ := exists_isCartanSubgroup hK
  exact ⟨C, c, hc⟩

end SGA.SGA3.ExposeXIV
