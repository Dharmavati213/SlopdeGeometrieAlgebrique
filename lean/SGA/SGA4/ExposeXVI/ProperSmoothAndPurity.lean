/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.Etale.EtaleModules
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.SmoothProperHigherDirectImageLocallyConstant
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Purity.GlobalPurity

/-!
# SGA 4 XVI 2.2 and 3.7: proper smooth morphisms; cohomological purity over `k̄`

* XVI 2.2: for `f : X ⟶ S` proper and smooth and `F` a locally constant constructible sheaf of
  `Λ`-modules with torsion prime to the residue characteristics, every `R^i f_* F` is locally
  constant constructible (`isFiniteTypeLocallyConstant_rightDerived_of_smooth_of_isProper`,
  Stacks 0GLI), for `Λ : Type` commutative noetherian.
* XVI 3.7 (cohomological purity), for a smooth pair over an algebraically closed field and the
  constant coefficients `ℤ/ℓ` (`exists_isPurityClass_of_smooth`, Stacks): for `Y` smooth of
  dimension `d + c` and `T ⊆ Y` closed, smooth of dimension `d`, there is a class
  `γ ∈ Ext^{2c}_Y(i_* ℤ/ℓ, ℤ/ℓ)` with `Ext^q_T(G, ℤ/ℓ) ≅ Ext^{q + 2c}_Y(i_* G, ℤ/ℓ)` (cup with
  `γ`) and `Ext^q_Y(i_* G, ℤ/ℓ) = 0` for `q < 2c`. This is the form `Ri^! ℤ/ℓ ≅ ℤ/ℓ[-2c]` of purity;
  SGA's statement about the sheaves `ℋ^q_T(ℤ/ℓ)` is not deduced from it here.

Missing: XVI 2.1 for proper locally acyclic `f` (Stacks 0GJW is the derived form), 2.2 for sheaves
of sets and groups; XVI 3.7 over a general base, with locally constant coefficients and the
canonical twist; 3.8–3.10.
-/

universe u

open CategoryTheory Limits CategoryTheory.Abelian AlgebraicGeometry Stacks.EtaleCohomology
open Stacks.EtaleCohomology.ExtensionTorsor

namespace SGA.SGA4.ExposeXVI

/-- XVI.2.2, for sheaves of modules (Stacks 0GLI): let `f : X ⟶ S` be smooth and proper, `Λ` a
commutative noetherian ring and `F` a locally constant sheaf of `Λ`-modules of finite type on
`X_ét` whose stalk at every geometric point `x̄` is killed by an integer `n > 0` prime to the
characteristic of `κ(x̄)`. Then every `R^i f_* F` is locally constant of finite type. SGA takes
abelian sheaves of torsion prime to the residue characteristics of the base (also sheaves of sets
for `q = 0` and of ind-`L`-groups for `q ≤ 1`), and adds the computation of the stalks,
`(R^q f_* F)_ȳ ≅ H^q(X_ȳ, F)` (for proper `f` see `ExposeXII`, XII 5.2 (iii)). SGA 2.2 prints
"constructible" where 2.1 has "constructible and locally constant"; local constancy of `F` is
needed. -/
theorem isFiniteTypeLocallyConstant_rightDerived_of_smooth_of_isProper {X S : Scheme.{u}}
    (f : X ⟶ S) [Smooth f] [IsProper f] (Λ : Type) [CommRing Λ] [IsNoetherianRing Λ]
    (F : EtaleModules.{u, 0} Λ X)
    (hF : Stacks.ConstantSheaf.IsFiniteTypeLocallyConstantModuleSheaf.{u, u + 1, 0}
      X.smallEtaleTopology Λ F)
    (htors : ∀ x : GeometricPoint X, ∃ n : ℕ, 0 < n ∧
      (ringChar x.residueField = 0 ∨ n.Coprime (ringChar x.residueField)) ∧
      ∀ a : (smallEtaleStalkAb x.hom).obj ((etaleModuleForget Λ X).obj F), n • a = 0)
    (i : ℕ) :
    Stacks.ConstantSheaf.IsFiniteTypeLocallyConstantModuleSheaf.{u, u + 1, 0}
      S.smallEtaleTopology Λ (((etaleModuleDirectImage.{u, 0} Λ f).rightDerived i).obj F) :=
  isFiniteTypeLocallyConstantModuleSheaf_rightDerived_of_smooth_of_isProper f Λ F hF htors i

/-- XVI.3.7 (cohomological purity) for a smooth pair over an algebraically closed field `k` and
`Λ = ℤ/ℓ` (Stacks, `Purity.exists_isPurityClass_of_smooth`): let `ℓ` be a prime invertible in `k`,
`Y` smooth over `k` of relative dimension `d + c` and `i : T ⟶ Y` a closed immersion with `T`
quasi-compact and smooth over `k` of relative dimension `d`. Then `i` has a purity class
`γ ∈ Ext^{2c}_Y(i_* Λ_T, Λ_Y)`: `y ↦ i_* y ∘ γ`, `Ext^q_T(G, Λ_T) → Ext^{q + 2c}_Y(i_* G, Λ_Y)`, is
bijective, and `Ext^q_Y(i_* G, Λ_Y) = 0` for `q < 2c`. Special case of SGA (base a field, `k`
algebraically closed, constant coefficients, twist trivialised). -/
theorem exists_isPurityClass_of_smooth (k : Type u) [Field k] [IsAlgClosed k] (ℓ : ℕ)
    [Fact ℓ.Prime] (hℓ : IsUnit (ℓ : k)) (Y T : Scheme.{u}) (p : Y ⟶ Spec (.of k))
    (i : T ⟶ Y) [IsClosedImmersion i] (d c : ℕ) [SmoothOfRelativeDimension (d + c) p]
    [SmoothOfRelativeDimension d (i ≫ p)] [CompactSpace T] :
    ∃ γ : Ext ((etaleModuleDirectImage.{u, 0} (ZMod ℓ) i).obj (unitSheaf (X := T) ℓ))
        (unitSheaf (X := Y) ℓ) (2 * c),
      IsPurityClass i _ γ :=
  Stacks.EtaleCohomology.Purity.exists_isPurityClass_of_smooth k ℓ hℓ Y T p i d c

end SGA.SGA4.ExposeXVI
