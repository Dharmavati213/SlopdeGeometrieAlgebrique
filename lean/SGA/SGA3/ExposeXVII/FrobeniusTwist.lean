/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import StacksFrontier.AlgebraicGeometry.GroupScheme.BaseChange
import Mathlib.Algebra.CharP.Frobenius

/-!
# SGA 3, Exposé XVII, 4.3.2: Frobenius twists and radicial extensions

Let `k'` be an extension of `k` with `k'^(pⁿ) ⊂ k`, and `φ : k' → k`, `x ↦ x^(pⁿ)`. Write
`X^(pⁿ)` for the base change of a `k`-scheme along `Fⁿ : k → k`.

* `nonempty_iso_frobeniusTwist`: **4.3.2**, if `X_{k'} ≅ Y_{k'}` over `k'`, then
  `X^(pⁿ) ≅ Y^(pⁿ)` over `k`, since `(X_{k'})_φ = X^(pⁿ)` (`Over.pullbackComp`).
* `nonempty_grpIso_frobeniusTwist`: the same for group schemes and isomorphisms of group schemes
  (mathlib's `mapGrpNatIso`; natural transformations between functors preserving products are
  monoidal).

The hypothesis on `k'` is `φ ∘ (k → k') = Fⁿ`.
-/

set_option backward.isDefEq.respectTransparency.types false

universe u

open CategoryTheory Limits AlgebraicGeometry AlgebraicGeometry.GroupScheme

namespace SGA.SGA3.ExposeXVII

variable {k k' : Type u} [Field k] [Field k'] [Algebra k k'] (p n : ℕ) [ExpChar k p]
  (φ : k' →+* k) (hφ : φ.comp (algebraMap k k') = iterateFrobenius k p n)

include hφ in
/-- `k → k' → k` is `Fⁿ`, on spectra. -/
lemma spec_comp_eq_frobenius :
    Spec.map (CommRingCat.ofHom φ) ≫ Spec.map (CommRingCat.ofHom (algebraMap k k')) =
      Spec.map (CommRingCat.ofHom (iterateFrobenius k p n)) := by
  rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, hφ]

include hφ in
/-- **XVII 4.3.2**: let `k'` be a radicial extension of `k` with `k'^(pⁿ) ⊂ k`, and
`φ : k' → k`, `x ↦ x^(pⁿ)`. If `X_{k'} ≅ Y_{k'}` over `k'`, then `X^(pⁿ) ≅ Y^(pⁿ)` over `k`, where
`X^(pⁿ)` is the base change along `Fⁿ : k → k`: indeed `(X_{k'})_φ = X^(pⁿ)`, since
`k → k' → k` is `Fⁿ`. -/
theorem nonempty_iso_frobeniusTwist {X Y : Over (Spec (.of k))}
    (e : (Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap k k')))).obj X ≅
      (Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap k k')))).obj Y) :
    Nonempty ((Over.pullback (Spec.map (CommRingCat.ofHom (iterateFrobenius k p n)))).obj X ≅
      (Over.pullback (Spec.map (CommRingCat.ofHom (iterateFrobenius k p n)))).obj Y) := by
  rw [← spec_comp_eq_frobenius p n φ hφ]
  let c := Over.pullbackComp (Spec.map (CommRingCat.ofHom φ))
    (Spec.map (CommRingCat.ofHom (algebraMap k k')))
  exact ⟨c.app X ≪≫ (Over.pullback _).mapIso e ≪≫ (c.app Y).symm⟩

include hφ in
/-- **XVII 4.3.2** for group schemes: if `u' : G_{k'} ≅ H_{k'}` is an isomorphism of group schemes,
then `G^(pⁿ) ≅ H^(pⁿ)` as group schemes over `k`. -/
theorem nonempty_grpIso_frobeniusTwist {G H : Grp (Over (Spec (.of k)))}
    (e : (baseChange (Spec.map (CommRingCat.ofHom (algebraMap k k')))).obj G ≅
      (baseChange (Spec.map (CommRingCat.ofHom (algebraMap k k')))).obj H) :
    Nonempty ((baseChange (Spec.map (CommRingCat.ofHom (iterateFrobenius k p n)))).obj G ≅
      (baseChange (Spec.map (CommRingCat.ofHom (iterateFrobenius k p n)))).obj H) := by
  rw [← spec_comp_eq_frobenius p n φ hφ]
  let c : baseChange (Spec.map (CommRingCat.ofHom φ) ≫
        Spec.map (CommRingCat.ofHom (algebraMap k k'))) ≅
      baseChange (Spec.map (CommRingCat.ofHom (algebraMap k k'))) ⋙
        baseChange (Spec.map (CommRingCat.ofHom φ)) :=
    Functor.mapGrpNatIso (Over.pullbackComp _ _) ≪≫ Functor.mapGrpCompIso
  exact ⟨c.app G ≪≫ (baseChange _).mapIso e ≪≫ (c.app H).symm⟩

end SGA.SGA3.ExposeXVII
