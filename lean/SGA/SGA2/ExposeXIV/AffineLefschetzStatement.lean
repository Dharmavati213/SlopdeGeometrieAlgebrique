/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.Etale.AbelianSheaves
import SGA.SGA2.ExposeXIV.DimensionFunction
import StacksFrontier.RingTheory.Excellent.Basic
import StacksFrontier.AlgebraicGeometry.Variety.CompleteLocal.StrictlyHenselian
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.CohomologicalDimension.AffineHigherDirectImageSupport

/-!
# SGA 2, XIV.3.1 and XIV.3.7 (ii) ⇒ (i) for one sheaf

XIV.3.1 recalls the affine Lefschetz theorem of SGA 4 XIX 6.1 bis: over a strictly local excellent base `S` of
characteristic zero, an affine scheme `X` of finite type over `S` and a torsion sheaf `F` on `X` have `Hᵠ(X, F) = 0`
for `q > δ(F)`. SGA 4 proves it with resolution of singularities, so here it is the hypothesis
`AffineLefschetzStatement`. Over a separably closed field it is proved (SGA 4 XIV 3.1 and 3.2,
`SGA.SGA4.ExposeXIV.smallEtaleSupport_etaleHigherDirectImage_subset`, from [Stacks, Tag 0F0X]).

* `AffineLefschetzStatement`: XIV.3.1, as SGA states it.
* `subsingleton_sheafH_of_pointDelta_le`: XIV.3.7, (ii) ⇒ (i), for one torsion sheaf (a complex in degree `0`), from
  `AffineLefschetzStatement`.
* `pointTrdeg_comp_of_etale`, `pointDelta_comp_of_etale`: the numbers `δ(x)` of XIV.2 do not change along an étale
  morphism.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry

namespace SGA.SGA2.ExposeXIV

/-- XIV.3.1 (SGA 4 XIX 6.1 bis; statement only, SGA 4 uses resolution of singularities): let `S = Spec A` be strictly
local (`A` strictly henselian), excellent, of characteristic zero (`A` contains `ℚ`), let `f : X ⟶ S` be affine and of
finite type, and let `F` be a torsion abelian sheaf on `X_ét`. If `δ(x) ≤ d` at every point `x` where a geometric stalk
of `F` is not zero (that is, `δ(F) ≤ d`), then `Hᵠ(X, F) = 0` for `q > d`. Here
`δ(x) = deg.tr. k(x)/k(s) + dim \overline{\{s\}}`, `s = f(x)` (`pointDelta`). -/
def AffineLefschetzStatement : Prop :=
  ∀ (A : CommRingCat.{u}) [StrictlyHenselianLocalRing A] [Algebra ℚ A], IsExcellent A →
    ∀ (X : Scheme.{u}) (f : X ⟶ Spec A) [IsAffineHom f] [LocallyOfFiniteType f]
      (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u + 1}),
      Stacks.Torsion.torsionSheafProperty X.smallEtaleTopology F →
      ∀ d : ℕ, (∀ x ∈ Stacks.EtaleCohomology.smallEtaleSupport F, pointDelta f x ≤ d) →
        ∀ q : ℕ, d < q → Subsingleton (Sheaf.H.{u + 1} F q)

/-- The transcendence degree `deg.tr. k(x)/k(f x)` does not change when one goes up along an étale morphism: the
residue field extensions of an étale morphism are separable, hence algebraic. -/
theorem pointTrdeg_comp_of_etale {X₁ X S : Scheme.{u}} (g : X₁ ⟶ X) [Etale g] (f : X ⟶ S) (x : X₁) :
    pointTrdeg (g ≫ f) x = pointTrdeg f (g x) := by
  let : Algebra (S.residueField (f (g x))) (X.residueField (g x)) :=
    (f.residueFieldMap (g x)).hom.toAlgebra
  let : Algebra (X.residueField (g x)) (X₁.residueField x) := (g.residueFieldMap x).hom.toAlgebra
  let : Algebra (S.residueField (f (g x))) (X₁.residueField x) :=
    ((g ≫ f).residueFieldMap x).hom.toAlgebra
  have : IsScalarTower (S.residueField (f (g x))) (X.residueField (g x)) (X₁.residueField x) :=
    IsScalarTower.of_algebraMap_eq fun r => by
      change ((g ≫ f).residueFieldMap x).hom r = _
      rw [Scheme.residueFieldMap_comp]
      rfl
  have hsep : Algebra.IsSeparable (X.residueField (g x)) (X₁.residueField x) := inferInstance
  have halg : Algebra.trdeg (X.residueField (g x)) (X₁.residueField x) = 0 :=
    trdeg_eq_zero_iff.mpr inferInstance
  have : FaithfulSMul (S.residueField (f (g x))) (X.residueField (g x)) :=
    (faithfulSMul_iff_algebraMap_injective _ _).mpr (RingHom.injective _)
  have : FaithfulSMul (X.residueField (g x)) (X₁.residueField x) :=
    (faithfulSMul_iff_algebraMap_injective _ _).mpr (RingHom.injective _)
  have h := trdeg_add_eq (A := X₁.residueField x) (S.residueField (f (g x))) (X.residueField (g x))
  rw [halg, add_zero] at h
  change Cardinal.toENat (Algebra.trdeg (S.residueField (f (g x))) (X₁.residueField x)) =
    Cardinal.toENat (Algebra.trdeg (S.residueField (f (g x))) (X.residueField (g x)))
  rw [h]

/-- The number `δ(x)` of XIV.2 does not change when one goes up along an étale morphism. -/
theorem pointDelta_comp_of_etale {A : CommRingCat.{u}} {X₁ X : Scheme.{u}} (g : X₁ ⟶ X) [Etale g]
    (f : X ⟶ Spec A) (x : X₁) : pointDelta (g ≫ f) x = pointDelta f (g x) := by
  rw [pointDelta_def, pointDelta_def, pointTrdeg_comp_of_etale]
  rfl

/-- XIV.3.7, (ii) ⇒ (i), for one sheaf, assuming the affine Lefschetz theorem XIV.3.1: let `S = Spec A` be strictly
local, excellent, of characteristic zero, `f : X ⟶ S` locally of finite type, `F` a torsion sheaf on `X` with
`δ(x) ≤ n` wherever a geometric stalk of `F` is not zero. Then `Hⁱ(X₁, F) = 0` for `i > n` and every affine scheme `X₁`
étale over `X`. SGA states this for a bounded below complex of `ℤ/mℤ`-modules with constructible cohomology; here the
complex is one sheaf, which may be any torsion sheaf. -/
theorem subsingleton_sheafH_of_pointDelta_le (hL : AffineLefschetzStatement.{u}) (A : CommRingCat.{u})
    [StrictlyHenselianLocalRing A] [Algebra ℚ A] (hA : IsExcellent A) {X : Scheme.{u}} (f : X ⟶ Spec A)
    [LocallyOfFiniteType f] (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u + 1})
    (hF : Stacks.Torsion.torsionSheafProperty X.smallEtaleTopology F) (n : ℕ)
    (hn : ∀ x ∈ Stacks.EtaleCohomology.smallEtaleSupport F, pointDelta f x ≤ n)
    {X₁ : Scheme.{u}} [IsAffine X₁] (g : X₁ ⟶ X) [Etale g] (i : ℕ) (hi : n < i) :
    Subsingleton (Sheaf.H.{u + 1} ((Stacks.EtaleCohomology.smallEtalePullbackAb g).obj F) i) := by
  refine hL A hA X₁ (g ≫ f) _ (torsionSheafProperty_smallEtalePullbackAb g F hF) n (fun x hx => ?_) i hi
  -- the support of the restriction lies over the support of `F`
  have hsupp : Stacks.EtaleCohomology.smallEtaleSupport
      ((Stacks.EtaleCohomology.smallEtalePullbackAb g).obj F) ⊆
        g ⁻¹' Stacks.EtaleCohomology.smallEtaleSupport F := by
    rw [Stacks.EtaleCohomology.smallEtaleSupport_subset_iff]
    intro s hs
    exact ((Stacks.EtaleCohomology.smallEtaleSupport_subset_iff F _).1 le_rfl
      ⟨s.residueField, s.hom ≫ g⟩ hs).of_iso
      ((Stacks.EtaleCohomology.smallEtaleStalkPullbackAbIso g s.hom).app F)
  rw [pointDelta_comp_of_etale]
  exact hn _ (hsupp hx)

end SGA.SGA2.ExposeXIV
