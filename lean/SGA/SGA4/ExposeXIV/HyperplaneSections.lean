/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Basic
import SGA.SGA4.ExposeXIV.AffineLefschetz
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.ArtinSchreierSequence.CoverExtensionByZero
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.CohomologicalDimension.MorphismReduction
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.ExtensionByZero.OpenClosedSequence
import StacksFrontier.CategoryTheory.Abelian.ExtAdjunction

/-!
# SGA 4, Exposé XIV, 3.3: hyperplane sections

Let `X` be a projective scheme of dimension `n` over a separably closed field, and `Y` a hyperplane
section. For a torsion sheaf `F`, the map `H^q_Y(X, F) → H^q(X, F)` is bijective for `q > n + 1` and
surjective for `q = n + 1` (`bijective_supportedToCohomology`, `surjective_supportedToCohomology`).

The group `H^q_Y(X, F)` is `Ext^q(i_* i^* ℤ, F)`, as in V 6.3. The proof is SGA's: the complement `U`
of `Y` is affine, so `H^q(U, F) = 0` for `q > n`.
-/

universe u

open CategoryTheory Limits Abelian AlgebraicGeometry Stacks.EtaleCohomology

namespace SGA.SGA4.ExposeXIV

open Stacks.ArtinSchreier (etaleConstantInt etaleRestrictionConstantIso)

variable {Z U X : Scheme.{u}} (i : Z ⟶ X) (j : U ⟶ X) [IsOpenImmersion j]

/-- V.6.3: the cohomology groups `H^q_Z(X, F) = Ext^q(i_* i^* ℤ, F)` with supports in a closed
subscheme `i : Z → X`, for abelian étale sheaves. -/
noncomputable abbrev cohomologyWithSupport (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u + 1})
    (q : ℕ) : Type (u + 1) :=
  Ext.{u + 1} ((etaleAbelianDirectImage.{u, 0} i).obj
    ((etaleAbelianInverseImage.{u, 0} i).obj (etaleConstantInt X))) F q

/-- The map `H^q_Z(X, F) → H^q(X, F)`. -/
noncomputable def supportedToCohomology (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u + 1})
    (q : ℕ) (c : cohomologyWithSupport i F q) : Sheaf.H.{u + 1} F q :=
  (Ext.mk₀ ((etaleAbelianInverseImageDirectImageAdj.{u, 0} i).unit.app
    (etaleConstantInt X))).comp c (zero_add q)

/-- `Ext^q(j_! j^* ℤ, F)` is `H^q(U, F)`, so it vanishes if `H^q(U, F)` does. -/
theorem subsingleton_ext_extensionByZero (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u + 1})
    (q : ℕ) (h : Subsingleton (Sheaf.H.{u + 1} ((etaleRestriction.{u, 0} j).obj F) q)) :
    Subsingleton (Ext.{u + 1} ((extensionByZero.{u, 0} j).obj
      ((etaleRestriction.{u, 0} j).obj (etaleConstantInt X))) F q) := by
  have h1 := Stacks.ExtAdjunction.extMap_bijective (extensionByZeroAdj.{u, 0} j)
    ((etaleRestriction.{u, 0} j).obj (etaleConstantInt X)) F q
  have h2 := Stacks.ExtAdjunction.precomp_mk₀_bijective_of_isIso
    (Z := (etaleRestriction.{u, 0} j).obj F)
    (etaleRestrictionConstantIso j (AddCommGrpCat.of (ULift ℤ))).hom q
  have : Subsingleton (Ext.{u + 1} ((etaleRestriction.{u, 0} j).obj (etaleConstantInt X))
      ((etaleRestriction.{u, 0} j).obj F) q) := (Equiv.ofBijective _ h2).symm.subsingleton
  exact (Equiv.ofBijective _ h1).symm.subsingleton

variable [IsClosedImmersion i] (hij : Set.range j.base = (Set.range i.base)ᶜ)

include hij

/-- V.6.5.4, in part: if `H^q(U, F) = 0` for `q > n`, then `H^q_Z(X, F) → H^q(X, F)` is surjective
for `q > n`. -/
theorem surjective_of_vanishing (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u + 1}) (q : ℕ)
    (h : Subsingleton (Sheaf.H.{u + 1} ((etaleRestriction.{u, 0} j).obj F) q)) :
    Function.Surjective (supportedToCohomology i F q) := by
  obtain ⟨w, hS⟩ := shortExact_extensionByZero_etaleAbelianDirectImage.{u, 0} i j hij
    (etaleConstantInt X)
  intro x
  have := subsingleton_ext_extensionByZero j F q h
  exact Ext.contravariant_sequence_exact₂ hS F x (@Subsingleton.elim _ this _ _)

/-- V.6.5.4, in part: if `H^q(U, F) = 0` in degrees `q` and `q + 1`, then
`H^{q+1}_Z(X, F) → H^{q+1}(X, F)` is bijective. -/
theorem bijective_of_vanishing (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u + 1}) (q : ℕ)
    (h : Subsingleton (Sheaf.H.{u + 1} ((etaleRestriction.{u, 0} j).obj F) q))
    (h' : Subsingleton (Sheaf.H.{u + 1} ((etaleRestriction.{u, 0} j).obj F) (q + 1))) :
    Function.Bijective (supportedToCohomology i F (q + 1)) := by
  refine ⟨?_, surjective_of_vanishing i j hij F (q + 1) h'⟩
  obtain ⟨w, hS⟩ := shortExact_extensionByZero_etaleAbelianDirectImage.{u, 0} i j hij
    (etaleConstantInt X)
  have := subsingleton_ext_extensionByZero j F q h
  intro x y hxy
  rw [← sub_eq_zero]
  have h0 := map_sub ((Ext.mk₀ ((etaleAbelianInverseImageDirectImageAdj.{u, 0} i).unit.app
    (etaleConstantInt X))).precomp F (zero_add (q + 1))) x y
  obtain ⟨z, hz⟩ := Ext.contravariant_sequence_exact₃ hS F (x - y)
    (h0.trans (sub_eq_zero.2 hxy)) (add_comm 1 q)
  rw [← hz, @Subsingleton.elim _ this z 0, Ext.comp_zero]

omit hij [IsClosedImmersion i] in
/-- The vanishing used below: XIV.3.2 for the complement `U`. -/
theorem subsingleton_sheafH_restriction (k : Type u) [Field k] [IsSepClosed k]
    (p : X ⟶ Spec (.of k)) [LocallyOfFiniteType p] [IsAffine U] (n : ℕ)
    (hX : topologicalKrullDim X ≤ n) (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u + 1})
    (hF : Stacks.Torsion.torsionSheafProperty X.smallEtaleTopology F) (q : ℕ) (hq : n < q) :
    Subsingleton (Sheaf.H.{u + 1} ((etaleRestriction.{u, 0} j).obj F) q) := by
  refine subsingleton_sheafH_of_isAffine_of_isSepClosed k U (j ≫ p) n
    ((j.isOpenEmbedding.isInducing.topologicalKrullDim_le).trans hX) _
    (AlgebraicGeometry.Scheme.Hom.torsionSheafProperty_etaleRestriction j F hF) q hq

/-- XIV.3.3, surjectivity: let `X` be locally of finite type and of dimension `≤ n` over a separably
closed field, and let `Z ⊂ X` be closed with affine complement. Then `H^q_Z(X, F) → H^q(X, F)` is
surjective for every torsion sheaf `F` and every `q ≥ n + 1`.

SGA has a hyperplane section of a projective scheme; see `exists_isAffine_complement`. -/
theorem surjective_supportedToCohomology (k : Type u) [Field k] [IsSepClosed k]
    (p : X ⟶ Spec (.of k)) [LocallyOfFiniteType p] [IsAffine U] (n : ℕ)
    (hX : topologicalKrullDim X ≤ n) (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u + 1})
    (hF : Stacks.Torsion.torsionSheafProperty X.smallEtaleTopology F) (q : ℕ) (hq : n + 1 ≤ q) :
    Function.Surjective (supportedToCohomology i F q) :=
  surjective_of_vanishing i j hij F q (subsingleton_sheafH_restriction j k p n hX F hF q hq)

/-- XIV.3.3, bijectivity: in the same situation, `H^q_Z(X, F) → H^q(X, F)` is bijective for
`q > n + 1`. -/
theorem bijective_supportedToCohomology (k : Type u) [Field k] [IsSepClosed k]
    (p : X ⟶ Spec (.of k)) [LocallyOfFiniteType p] [IsAffine U] (n : ℕ)
    (hX : topologicalKrullDim X ≤ n) (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u + 1})
    (hF : Stacks.Torsion.torsionSheafProperty X.smallEtaleTopology F) (q : ℕ) (hq : n + 1 < q) :
    Function.Bijective (supportedToCohomology i F q) := by
  obtain ⟨q, rfl⟩ : ∃ q', q = q' + 1 := ⟨q - 1, by omega⟩
  exact bijective_of_vanishing i j hij F q
    (subsingleton_sheafH_restriction j k p n hX F hF q (by omega))
    (subsingleton_sheafH_restriction j k p n hX F hF (q + 1) (by omega))

omit hij [IsClosedImmersion i] [IsOpenImmersion j] in
/-- The complement of a hyperplane section is affine: if `ι : X → Proj 𝒜` is a closed immersion (or
any affine morphism), `f` is homogeneous of degree `m > 0` and `Z ⊂ X` is the closed set `f = 0`, then
the complement of `Z` in `X` is affine. For projective space and `m = 1` this is SGA's hyperplane
section. -/
theorem exists_isAffine_complement {σ : Type*} {R : Type u} [CommRing R] [SetLike σ R]
    [AddSubgroupClass σ R] (𝒜 : ℕ → σ) [GradedRing 𝒜] (ι : X ⟶ Proj 𝒜) [IsAffineHom ι] {m : ℕ}
    {f : R} (hf : f ∈ 𝒜 m) (hm : 0 < m)
    (hZ : Set.range i.base = (ι ⁻¹ᵁ Proj.basicOpen 𝒜 f : Set X)ᶜ) :
    ∃ (U : Scheme.{u}) (j : U ⟶ X), IsOpenImmersion j ∧ IsAffine U ∧
      Set.range j.base = (Set.range i.base)ᶜ :=
  ⟨_, (ι ⁻¹ᵁ Proj.basicOpen 𝒜 f).ι, inferInstance,
    (Proj.isAffineOpen_basicOpen 𝒜 f hf hm).preimage ι, by
      rw [hZ, compl_compl]; exact Scheme.Opens.range_ι _⟩

end SGA.SGA4.ExposeXIV
