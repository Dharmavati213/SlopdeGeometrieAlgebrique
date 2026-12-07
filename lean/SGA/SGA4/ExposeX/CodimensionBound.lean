/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA4.ExposeX.CohomologyBoundByPoints

/-!
# SGA 4, Exposé X, 4.2, for every prime `ℓ`

Let `X` be a noetherian scheme, `ℓ` a prime and `n` a natural number. Write `c(y)` for the codimension of a point `y`, that is the dimension of the
local ring at `y` (`Order.coheight y`). Suppose that

* (i) `cd_ℓ k(y) ≤ n - 2c(y)` for every point `y`;
* (ii) if `y ≠ x` is in the closure of `x`, then `cd_ℓ K ≤ c(y) - c(x)`, where `Spec K = Spec k(x) ×_X Spec 𝒪^sh` and `𝒪^sh` is the strict localization of
  `X` at `y`.

Then `cd_ℓ X ≤ n`. More precisely: if an `ℓ`-torsion sheaf `F` is zero at every point of codimension `< s`, then `H^q(X, F) = 0` for `q > n - 2s`
(`subsingleton_sheafH_of_codimension`).

SGA's (ii) says `cd_ℓ R(A) ≤ dim A`, where `A` is a strict localization at `y` of the closure `Y` of `x`. Since `dim A = dim 𝒪_{Y, y} ≤ c(y) - c(x)`,
SGA's (ii) gives ours, once `Spec R(A)` is identified with `Spec k(x) ×_X Spec 𝒪^sh` (this identification is not in Lean). The proof is SGA's: apply
4.1 with `φ(y) = n - 2c(y)`.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry AlgebraicGeometry.Scheme Stacks.EtaleCohomology

namespace SGA.SGA4.ExposeX

variable {X : Scheme.{u}}

/-- If `y ≠ x` is in the closure of `x`, then the codimension of `y` is larger than that of `x`. -/
theorem coheight_add_one_le_of_specializes {x y : X} (h : x ⤳ y) (hne : x ≠ y) : Order.coheight x + 1 ≤ Order.coheight y :=
  Order.coheight_add_one_le ⟨h, fun h' => hne (h.antisymm h').eq⟩

/-- X.4.2, for every prime `ℓ`: let `X` be a noetherian scheme, `n` a natural number, and suppose (i) `cd_ℓ k(y) + 2c(y) ≤ n` for every point `y`, and
(ii) `cd_ℓ K + c(x) ≤ c(y)` if `y ≠ x` is in the closure of `x`, where `Spec K = Spec k(x) ×_X Spec 𝒪^sh`. Let `F` be an `ℓ`-torsion sheaf which is zero
at every point of codimension `< s`. Then `H^q(X, F) = 0` for `q > n - 2s`. With `s = 0`, this says `cd_ℓ X ≤ n`. (Our (ii) follows from SGA's, once
`Spec K` is identified with the spectrum of the ring of rational functions of a strict localization of the closure of `x`; this is not in Lean.) -/
theorem subsingleton_sheafH_of_codimension [IsNoetherian X] (B : BigEtaleSite.{u}) (hX : B.Contains X) {ℓ n : ℕ}
    (h₁ : ∀ y : X, etaleCohomologicalDimensionAt ℓ (Spec (X.residueField y)) + 2 * Order.coheight y ≤ n)
    (h₂ : ∀ (x : X) (s : GeometricPoint X), x ⤳ underlyingPoint s → x ≠ underlyingPoint s →
      etaleCohomologicalDimensionAt ℓ (strictHenselizationBaseChange B hX (X.fromSpecResidueField x) s) + Order.coheight x ≤
        Order.coheight (underlyingPoint s))
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u + 1}) (hF : ExposeIX.IsTorsionFor {ℓ} F) (sdim : ℕ)
    (hFs : ∀ t : GeometricPoint X, ¬ IsZero ((smallEtaleStalkAb t.hom).obj F) → (sdim : ℕ∞) ≤ Order.coheight (underlyingPoint t))
    (q : ℕ) (hq : n < q + 2 * sdim) : Subsingleton (Sheaf.H.{u + 1} F q) := by
  -- every point has finite codimension `c y ≤ n / 2`
  have hc : ∀ y : X, ∃ c : ℕ, Order.coheight y = c ∧ 2 * c ≤ n := by
    intro y
    have h := le_trans le_add_self (h₁ y)
    obtain ⟨c, hc⟩ := ENat.ne_top_iff_exists.1 (show Order.coheight y ≠ ⊤ from fun ht => by
      rw [ht, ENat.mul_top (show (2 : ℕ∞) ≠ 0 by norm_num)] at h
      exact ENat.natCast_ne_top n (top_le_iff.1 h))
    refine ⟨c, hc.symm, ?_⟩
    rw [← hc] at h
    exact_mod_cast h
  choose c hcy hcn using hc
  let φ : X → ℕ := fun y => n - 2 * c y
  refine subsingleton_sheafH_of_pointFunction (B := B) (hX := hX) (φ := φ) ⟨fun y => ?_, fun x s hs hne => ?_⟩ F hF q fun t ht => ?_
  · have h := h₁ y
    rw [hcy y] at h
    obtain ⟨a, ha⟩ := ENat.ne_top_iff_exists.1 (ne_top_of_le_ne_top (ENat.natCast_ne_top n) (le_trans le_self_add h))
    rw [← ha] at h ⊢
    have h' : a + 2 * c y ≤ n := by exact_mod_cast h
    exact_mod_cast (by omega : a ≤ n - 2 * c y)
  · have h := h₂ x s hs hne
    have hlt := coheight_add_one_le_of_specializes hs hne
    rw [hcy x, hcy (underlyingPoint s)] at h hlt
    obtain ⟨d, hd⟩ := ENat.ne_top_iff_exists.1 (ne_top_of_le_ne_top (ENat.natCast_ne_top (c (underlyingPoint s))) (le_trans le_self_add h))
    rw [← hd] at h ⊢
    have h' : d + c x ≤ c (underlyingPoint s) := by exact_mod_cast h
    have hlt' : c x + 1 ≤ c (underlyingPoint s) := by exact_mod_cast hlt
    have := hcn (underlyingPoint s)
    exact_mod_cast (by omega : d + (n - 2 * c (underlyingPoint s)) < n - 2 * c x)
  · have h := hFs t ht
    rw [hcy] at h
    have h' : sdim ≤ c (underlyingPoint t) := by exact_mod_cast h
    have := hcn (underlyingPoint t)
    show n - 2 * c (underlyingPoint t) < q
    omega

end SGA.SGA4.ExposeX
