/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA4.ExposeIX.CurveRootsOfUnity
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.ExtensionByZero.OpenClosedSequence
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.TorsionSheavesCurves.FinitePointsCohomology

/-!
# SGA 4, Exposé XVIII, 1.1.3: the trace of a smooth curve

Let `X` be a smooth proper curve over an algebraically closed field `k`, `j : U → X` an open part and
`i : Z → X` the closed complement, a finite set of points. Put `H²_c(U, F) = H²(X, j_! F)`. Then
`H²_c(U, F|U) → H²(X, F)` is bijective (1.1.3.1, `bijective_compactSupportToProper`). For `F = μ_n`,
with `n` invertible in `k`, this gives the trace `H²_c(U, μ_n) ≅ ℤ/n` (`curveTrace`).

Differences with SGA: the curve is smooth and connected, so there is one component and no
multiplicity. The compactification `X` is given, and is smooth. Independence of it is not proved.
-/

universe u

open CategoryTheory Limits Abelian AlgebraicGeometry Stacks.EtaleCohomology

namespace SGA.SGA4.ExposeXVIII

variable {k : Type u} [Field k] {X Z U : Scheme.{u}} (p : X ⟶ Spec (.of k)) (i : Z ⟶ X)
  [IsClosedImmersion i] (j : U ⟶ X) [IsOpenImmersion j]
  (hij : Set.range j.base = (Set.range i.base)ᶜ)

/-- The map `H^q(X, j_! j^* F) → H^q(X, F)`. If `X` is proper, the source is `H^q_c(U, F|U)`. -/
noncomputable def compactSupportToProper (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u + 1})
    (q : ℕ) : Sheaf.H.{u + 1} ((extensionByZero.{u, 0} j).obj ((etaleRestriction.{u, 0} j).obj F)) q
      →+ Sheaf.H.{u + 1} F q :=
  Sheaf.H.map.{u + 1} ((extensionByZeroAdj.{u, 0} j).counit.app F) q

include p hij

/-- A sheaf on finitely many points has no higher cohomology. -/
theorem subsingleton_sheafH_closedPart [IsSepClosed k] [LocallyOfFiniteType p] [Finite Z]
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u + 1}) (q : ℕ) (hq : 0 < q) :
    Subsingleton (Sheaf.H.{u + 1} ((etaleAbelianDirectImage.{u, 0} i).obj
      ((etaleAbelianInverseImage.{u, 0} i).obj F)) q) := by
  have hfin : IsFinite i := inferInstance
  have hi : LocallyOfFiniteType i :=
    ((IsFinite.iff_isIntegralHom_and_locallyOfFiniteType i).1 hfin).2
  have hip : LocallyOfFiniteType (i ≫ p) :=
    MorphismProperty.comp_mem @LocallyOfFiniteType i p hi ‹_›
  obtain ⟨h1, h2, h3⟩ := isAffine_and_isClosed_and_isSepClosed_of_finite (i ≫ p)
  exact subsingleton_sheafH_of_isZero_etaleRestriction.{u, 0, u + 1} i j hij h2 h3 _
    (isZero_etaleRestriction_etaleAbelianDirectImage.{u, 0} i j hij _) q hq

/-- XVIII.1.1.3.1: if the complement of `U` in `X` is finite, then `H^q_c(U, F|U) → H^q(X, F)` is
bijective for `q ≥ 2`. SGA: `q = 2`, `F = μ_n`, `X` a complete curve. -/
theorem bijective_compactSupportToProper [IsSepClosed k] [LocallyOfFiniteType p] [Finite Z]
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u + 1}) (q : ℕ) (hq : 2 ≤ q) :
    Function.Bijective (compactSupportToProper j F q) := by
  obtain ⟨q, rfl⟩ : ∃ q', q = q' + 1 := ⟨q - 1, by omega⟩
  obtain ⟨w, hS⟩ := shortExact_extensionByZero_etaleAbelianDirectImage.{u, 0} i j hij F
  have h1 := subsingleton_sheafH_closedPart p i j hij F q (by omega)
  have h2 := subsingleton_sheafH_closedPart p i j hij F (q + 1) (by omega)
  constructor
  · rw [injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨y, hy⟩ := Ext.covariant_sequence_exact₁ _ hS x hx rfl
    rw [← hy, @Subsingleton.elim _ h1 y 0, Ext.zero_comp]
  · intro x
    exact Ext.covariant_sequence_exact₂ _ hS x (@Subsingleton.elim _ h2 _ _)

/-- XVIII.1.1.3.3, for a smooth connected curve: the trace `H²_c(U, μ_n) ≅ ℤ/n`. -/
noncomputable def curveTrace [IsAlgClosed k] [IsCurve k p] [Smooth p] [IsProper p] [Finite Z] {n : ℕ}
    (hn : IsUnit (n : k)) :
    Sheaf.H.{u + 1} ((extensionByZero.{u, 0} j).obj ((etaleRestriction.{u, 0} j).obj
      (Stacks.Kummer.rootsOfUnitySheaf.{u, u + 1} X n))) 2 ≃+ ZMod n :=
  (AddEquiv.ofBijective _ (bijective_compactSupportToProper p i j hij _ 2 le_rfl)).trans
    (SGA.SGA4.ExposeIX.rootsOfUnityH2AddEquivZMod p hn)

end SGA.SGA4.ExposeXVIII
