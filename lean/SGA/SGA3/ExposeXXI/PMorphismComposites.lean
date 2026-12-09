/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA3.ExposeXXI.PMorphismPinned

/-!
# SGA 3, Exposé XXI, 7.5.2, last remark: composites of special `p`-morphisms

* `PMorphism.q_comp_eq`: the composite `g ∘ f` of two `p`-morphisms of irreducible reduced root
  data whose `q` are not constant has constant `q`, so it is of the form of 6.8.6 (SGA:
  `f₁ ∘ f₂`, `f₂ ∘ f₁`, `g ∘ g`, `h ∘ h`). From 7.5.1 (`q_sq_mul_ell`): `ℓ'(u(α))` is proportional
  to `q_g(α)`, while `q_f ℓ'` is constant (`q_mul_rootForm_eq`).
-/

namespace SGA.SGA3.ExposeXXI

variable {ι M M' : Type*} [AddCommGroup M] [AddCommGroup M'] {P : RootDatum ι M M'}
  [Finite ι] [P.IsReduced] [Module.Free ℤ M] [Module.Free ℤ M'] [Module.Finite ℤ M]
  [Module.Finite ℤ M']
  {ι₁ M₁ N₁ : Type*} [AddCommGroup M₁] [AddCommGroup N₁] {R₁ : RootDatum ι₁ M₁ N₁}
  [Finite ι₁] [R₁.IsReduced] [Module.Free ℤ M₁] [Module.Free ℤ N₁] [Module.Finite ℤ M₁]
  [Module.Finite ℤ N₁]
  {ι₀ M₀ N₀ : Type*} [AddCommGroup M₀] [AddCommGroup N₀] {R₀ : RootDatum ι₀ M₀ N₀}
  [Finite ι₀] [Module.Free ℤ M₀] [Module.Free ℤ N₀] {p : ℕ}

/-- **XXI 7.5.2**, last remark: the composite of two `p`-morphisms of irreducible reduced data
whose `q` are not constant (`f₁ ∘ f₂`, `f₂ ∘ f₁`, `g ∘ g`, `h ∘ h`) has constant `q`: it is of the
form of 6.8.6. -/
theorem PMorphism.q_comp_eq (g : PMorphism R₁ P p) (f : PMorphism R₀ R₁ p) (hp : 0 < p)
    (hP : IsIrreducibleDatum P) (hR₁ : IsIrreducibleDatum R₁) {i₀ j₀ : ι}
    (hg : g.q i₀ ≠ g.q j₀) {k₀ k₁ : ι₁} (hf : f.q k₀ ≠ f.q k₁) (i j : ι) :
    (g.comp f).q i = (g.comp f).q j := by
  have := Fintype.ofFinite ι
  have := Fintype.ofFinite ι₁
  rw [PMorphism.q_comp, PMorphism.q_comp]
  set L : ι → ℤ := fun i ↦ R₁.RootForm (R₁.root (g.indexEquiv i)) (R₁.root (g.indexEquiv i))
  have hL (i : ι) : 0 < L i := ell_root_pos R₁ _
  have h1 : (g.q i : ℤ) * L j = g.q j * L i := by
    have e := g.q_sq_mul_ell hP i j
    have c := (g.q_mul_rootForm_eq hp hP hg i).trans (g.q_mul_rootForm_eq hp hP hg j).symm
    have hC : (0 : ℤ) < g.q j * P.RootForm (P.root j) (P.root j) :=
      mul_pos (by exact_mod_cast g.q_pos hp j) (ell_root_pos P j)
    refine mul_left_cancel₀ hC.ne' ?_
    calc (g.q j * P.RootForm (P.root j) (P.root j)) * ((g.q i : ℤ) * L j)
        = (g.q i * P.RootForm (P.root i) (P.root i)) * ((g.q i : ℤ) * L j) := by rw [c]
      _ = (g.q i : ℤ) ^ 2 * P.RootForm (P.root i) (P.root i) * L j := by ring
      _ = (g.q j : ℤ) ^ 2 * P.RootForm (P.root j) (P.root j) * L i := e
      _ = (g.q j * P.RootForm (P.root j) (P.root j)) * (g.q j * L i) := by ring
  have h2 : (f.q (g.indexEquiv i) : ℤ) * L i = f.q (g.indexEquiv j) * L j :=
    (f.q_mul_rootForm_eq hp hR₁ hf _).trans (f.q_mul_rootForm_eq hp hR₁ hf _).symm
  have key : ((g.q i * f.q (g.indexEquiv i) : ℕ) : ℤ) * (L i * L j) =
      ((g.q j * f.q (g.indexEquiv j) : ℕ) : ℤ) * (L i * L j) := by
    push_cast
    calc (g.q i : ℤ) * f.q (g.indexEquiv i) * (L i * L j)
        = ((g.q i : ℤ) * L j) * (f.q (g.indexEquiv i) * L i) := by ring
      _ = (g.q j * L i) * (f.q (g.indexEquiv j) * L j) := by rw [h1, h2]
      _ = (g.q j : ℤ) * f.q (g.indexEquiv j) * (L i * L j) := by ring
  exact_mod_cast mul_right_cancel₀ (mul_pos (hL i) (hL j)).ne' key

end SGA.SGA3.ExposeXXI
