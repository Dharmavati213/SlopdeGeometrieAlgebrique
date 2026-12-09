/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA3.ExposeVIIA.FrobeniusIterates
import SGA.SGA3.ExposeIX.LocalForm

/-!
# SGA 3, Exposé VII_A, 4.1.4 a): the Frobenius of a diagonalizable group

Let `S` be of characteristic `p` and `G = D_S(M)`. Since `G` comes from `D(M)` over `ℤ`, its twist
`G^{(p)}` is `G` again (`baseChangeDiagonalizableGroupIso` along the absolute Frobenius), and
through this identification the Frobenius homomorphism is `x ↦ x ^ p` (`exists_twist_iso_diagonalizable`):
on characters, the point `x ≫ Fr` corresponds to `x` composed with the absolute Frobenius of the
test scheme, which raises functions to the `p`-th power. The kernel (`x ^ p = 1`) is
`comp_relativeFrobenius_diagonalizable_iff` (`FrobeniusIterates`).
-/

set_option backward.isDefEq.respectTransparency.types false

universe u

open CategoryTheory Limits AlgebraicGeometry AlgebraicGeometry.GroupScheme MonoidalCategory
open CartesianMonoidalCategory MonObj Stacks.Frobenius Opposite SGA.SGA3.ExposeVIII

namespace SGA.SGA3.ExposeVIIA

variable {S : Scheme.{u}} (p : ℕ) [Fact p.Prime] (hS : IsInCharacteristic S p)
  {M : Type u} [CommGroup M]

/-- **VII_A 4.1.4 a)**: for `G = D_S(M)`, the twist `G^{(p)}` is `G` again, and through this
identification the Frobenius homomorphism `G ⟶ G^{(p)}` is `x ↦ x ^ p`. -/
theorem exists_twist_iso_diagonalizable :
    ∃ e : (frobeniusTwist S p hS).obj (diagonalizableGroup S M) ≅ diagonalizableGroup S M,
      ∀ {T : Over S} (x : T ⟶ diagonalizableGroup S M),
        x ≫ relativeFrobenius S p hS (diagonalizableGroup S M) ≫ e.hom = x ^ p := by
  let F := absoluteFrobenius S p hS
  let e₀ := baseChangeDiagonalizableGroupIso (M := M) F
  refine ⟨(Grp.forget _).mapIso e₀, fun {T} x ↦ ?_⟩
  refine (diagonalizableGroupPoints T).injective ?_
  have h1 := SGA.SGA3.ExposeIX.diagonalizableGroupPoints_baseChange F
    (x ≫ relativeFrobenius S p hS (diagonalizableGroup S M))
  let FT := absoluteFrobenius T.left p (isInCharacteristic_of_hom T.hom p hS)
  let φ : (Over.map F).obj T ⟶ T :=
    Over.homMk FT (absoluteFrobenius_naturality T.hom p _ hS)
  have h2 : GroupScheme.pointsMulEquiv F (diagonalizableGroup S M) T
      (x ≫ relativeFrobenius S p hS (diagonalizableGroup S M)) = φ ≫ x := by
    ext1
    rw [GroupScheme.pointsMulEquiv_apply_left, Over.comp_left, Category.assoc,
      relativeFrobenius_fst, Over.comp_left]
    exact (absoluteFrobenius_naturality x.left p (isInCharacteristic_of_hom T.hom p hS) _).symm
  have hF (a : Γ(T.left, ⊤)) : FT.appTop.hom a = a ^ p :=
    absoluteFrobenius_app_apply T.left p _ ⊤ a
  rw [← Category.assoc]
  change diagonalizableGroupPoints T
    ((x ≫ relativeFrobenius S p hS (diagonalizableGroup S M)) ≫ e₀.hom.hom.hom) = _
  rw [h1, h2, diagonalizableGroupPoints_comp, map_pow]
  refine MonoidHom.ext fun m ↦ Units.ext ?_
  exact hF _

end SGA.SGA3.ExposeVIIA
