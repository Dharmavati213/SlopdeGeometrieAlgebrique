/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Purity.AffineLineKummerValuation

/-!
# A uniformizer is not an `N`-th power after inverting it

Let `j : U ⟶ S` be an open immersion and `π` a function on `S` that is invertible exactly on (a part of)
the image of `j`. Let `f : W ⟶ S` be a morphism and `w` a point of `W` where the image of `π` has order of
vanishing one. If a function `a` on `W ×_S U` satisfies `a^N = π^n`, then `N ∣ n`
(`AlgebraicGeometry.dvd_of_pow_eq_pow_pullback_of_ord_eq_one`).

Proof: the localization `B = 𝒪_{W,w}[1/π]` maps to `W ×_S U`, since `π` is invertible on `Spec B`. Read
`a^N = π^n` in `B` and clear denominators (`Stacks.EtaleCohomology.Purity.dvd_of_pow_eq_algebraMap_pow`).

For an étale `f`, the order-one hypothesis follows from the same hypothesis at `f(w)`
(`AlgebraicGeometry.ord_germ_appTop_of_etale`). This is the valuation step of SGA 4 X (2.2.2), in the form
used by Stacks for `𝐆_m ⊆ 𝐀¹`.
-/

noncomputable section

universe u

open CategoryTheory Limits Opposite IsLocalRing
open scoped nonZeroDivisors

namespace AlgebraicGeometry

variable {S W U : Scheme.{u}} (f : W ⟶ S) (j : U ⟶ S) [IsOpenImmersion j] (π : Γ(S, ⊤))

/-- If `π` has order of vanishing one at `w`, then `π` is not an `N`-th power on `W ×_S U` unless
`N ∣ n`: from `a^N = π^n` on `W ×_S U` follows `N ∣ n`. Here `j : U ⟶ S` is an open immersion whose image
contains the locus where `π` is invertible. -/
theorem dvd_of_pow_eq_pow_pullback_of_ord_eq_one
    (hπ : (S.basicOpen π : Set S) ⊆ Set.range j.base) (w : W)
    (hτ0 : W.presheaf.germ ⊤ w trivial (f.appTop π) ∈ (W.presheaf.stalk w)⁰)
    (hτ1 : Ring.ord (W.presheaf.stalk w) (W.presheaf.germ ⊤ w trivial (f.appTop π)) = 1)
    (a : Γ(pullback f j, ⊤)) {N n : ℕ} (hN : N ≠ 0)
    (h : a ^ N = ((pullback.fst f j ≫ f).appTop π) ^ n) : N ∣ n := by
  set ϖ := W.presheaf.germ ⊤ w trivial (f.appTop π)
  let B := Localization.Away ϖ
  let g : Spec (.of B) ⟶ W :=
    Spec.map (CommRingCat.ofHom (algebraMap (W.presheaf.stalk w) B)) ≫ W.fromSpecStalk w
  have hg : ∀ c : Γ(W, ⊤), (Scheme.ΓSpecIso (.of B)).hom (g.appTop c) =
      algebraMap (W.presheaf.stalk w) B (W.presheaf.germ ⊤ w trivial c) := by
    intro c
    have e2 : ∀ y, (Scheme.ΓSpecIso (.of B)).hom
        ((Spec.map (CommRingCat.ofHom (algebraMap (W.presheaf.stalk w) B))).appTop y) =
          algebraMap (W.presheaf.stalk w) B ((Scheme.ΓSpecIso (W.presheaf.stalk w)).hom y) :=
      fun y => congrArg (fun ψ => ψ.hom y)
        (Scheme.ΓSpecIso_naturality (CommRingCat.ofHom (algebraMap (W.presheaf.stalk w) B)))
    simp only [g, Scheme.Hom.comp_appTop, Scheme.fromSpecStalk_appTop, CommRingCat.comp_apply]
    erw [CategoryTheory.Functor.map_id]
    rw [CommRingCat.id_apply, e2, Iso.inv_hom_id_apply]
  have hunit : IsUnit ((g ≫ f).appTop π) := by
    rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply]
    have hu : IsUnit ((Scheme.ΓSpecIso (.of B)).hom (g.appTop (f.appTop π))) := by
      rw [hg]
      exact IsLocalization.Away.algebraMap_isUnit ϖ
    simpa using hu.map (Scheme.ΓSpecIso (.of B)).inv.hom
  have hrange : Set.range (g ≫ f).base ⊆ Set.range j.base := by
    rintro _ ⟨p, rfl⟩
    apply hπ
    have hp : p ∈ (g ≫ f) ⁻¹ᵁ S.basicOpen π := by
      rw [Scheme.preimage_basicOpen_top, Scheme.basicOpen_of_isUnit _ hunit]
      trivial
    exact hp
  let l : Spec (.of B) ⟶ pullback f j :=
    pullback.lift g (IsOpenImmersion.lift j (g ≫ f) hrange) (IsOpenImmersion.lift_fac _ _ _).symm
  have hl : l ≫ pullback.fst f j = g := pullback.lift_fst _ _ _
  refine Stacks.EtaleCohomology.Purity.dvd_of_pow_eq_algebraMap_pow (B := B) ϖ (RingHom.id _) hτ0 hτ1
    ((Scheme.ΓSpecIso (.of B)).hom (l.appTop a)) hN ?_
  have h2 : l.appTop ((pullback.fst f j ≫ f).appTop π) = g.appTop (f.appTop π) := by
    have := congrArg (fun φ => (Scheme.Hom.appTop φ).hom π)
      (show l ≫ (pullback.fst f j ≫ f) = g ≫ f by rw [← Category.assoc, hl])
    simpa only [Scheme.Hom.comp_appTop, CommRingCat.comp_apply] using this
  have e := congrArg (fun c => (Scheme.ΓSpecIso (.of B)).hom (l.appTop c)) h
  simp only [map_pow] at e
  rw [e, map_pow, h2, hg]

/-- For an étale `f : W ⟶ S` and `w ∈ W`, a function `π` on `S` which generates the maximal ideal of
`𝒪_{S,f(w)}` and is a nonzerodivisor there has the same two properties at `w`: it is a nonzerodivisor of
order of vanishing one in `𝒪_{W,w}`. -/
theorem ord_germ_appTop_of_etale [Etale f] (w : W)
    (hm : maximalIdeal (S.presheaf.stalk (f.base w)) =
      Ideal.span {S.presheaf.germ ⊤ (f.base w) trivial π})
    (hnz : S.presheaf.germ ⊤ (f.base w) trivial π ∈ (S.presheaf.stalk (f.base w))⁰) :
    W.presheaf.germ ⊤ w trivial (f.appTop π) ∈ (W.presheaf.stalk w)⁰ ∧
      Ring.ord (W.presheaf.stalk w) (W.presheaf.germ ⊤ w trivial (f.appTop π)) = 1 := by
  have hg : W.presheaf.germ ⊤ w trivial (f.appTop π) =
      (f.stalkMap w).hom (S.presheaf.germ ⊤ (f.base w) trivial π) :=
    (Scheme.Hom.germ_stalkMap_apply f ⊤ w trivial π).symm
  rw [hg]
  refine ⟨stalkMap_mem_nonZeroDivisors_of_flat f w hnz, Stacks.Chow.ord_eq_one_of_isMaximal ?_⟩
  have h := map_maximalIdeal_stalkMap_of_etale f w
  rw [hm, Ideal.map_span, Set.image_singleton] at h
  rw [h]
  exact maximalIdeal.isMaximal _

end AlgebraicGeometry
