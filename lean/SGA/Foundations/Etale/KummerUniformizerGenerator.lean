/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSES/Apache-2.0.txt.
Authors: Axiom Math, SlopdeGeometrieAlgebrique contributors
-/
-- Parts of this file are adapted from the Stacks Project in Lean by Axiom Math (Apache-2.0):
-- https://github.com/AxiomMath/Stacks/blob/012108f61d7f92a6ffc35ec3f263b6da5d438125/StacksFrontier/AlgebraicGeometry/EtaleCohomology/Purity/AffineLineKummerGeneratorProof.lean
-- They were changed for this repository.
import SGA.Foundations.Etale.KummerUniformizerValuation
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Purity.AffineLineKummerOrder
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Purity.KummerGeneratorSheaf

/-!
# The Kummer class of a uniformizer has order `N` in the stalks of `R¹j_*μ_N`

Let `j : U ⟶ S` be an open immersion, `π` a function on `S` that is invertible on `U`, and `N` invertible
on `U`. The Kummer coboundary of `π` is a global section `∂π` of `R¹j_*μ_N`. Let `x` be a geometric point of
`S` over a point whose local ring has maximal ideal `(π)`, with `π` a nonzerodivisor there, and suppose that
every point where `π` is invertible lies in `j(U)`. Then:

* `AlgebraicGeometry.dvd_of_nsmul_germ_localKummerClass_eq_zero_of_maximalIdeal_eq_span`: if
  `n • (∂π)_x = 0`, then `N ∣ n`;
* `AlgebraicGeometry.bijective_nsmul_germ_localKummerClass_of_natCard`: if moreover the stalk of `R¹j_*μ_N`
  at `x` has `N` elements, then `n ↦ n • (∂π)_x` is a bijection `ℤ/N ≃ (R¹j_*μ_N)_x`.

This generalizes Stacks' proof for `𝐆_m ⊆ 𝐀¹` (`Stacks.EtaleCohomology.Purity.affineLineKummerGenerator`):
if `n • (∂π)_x = 0`, then `π^n` is an `N`-th power on `W ×_S U` for an étale neighbourhood `W` of `x`, which
the valuation at the image of `x` in `W` forbids (`AlgebraicGeometry.dvd_of_pow_eq_pow_pullback_of_ord_eq_one`).
For a discrete valuation ring this is SGA 4 X (2.2.2) read on a stalk: the class of `π` generates
`H¹(K^{sh}, μ_N)`.
-/

noncomputable section

universe w u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry.Scheme TopologicalSpace Opposite
  IsLocalRing Stacks.EtaleCohomology Stacks.EtaleCohomology.Purity Stacks.Kummer
open scoped nonZeroDivisors

namespace AlgebraicGeometry

attribute [-instance] CategoryTheory.catToReflQuiver

variable {U S : Scheme.{u}} (j : U ⟶ S) (π : Γ(S, ⊤))

/-- The function `π`, restricted to the base change `W ×_S U` of an étale `W`, is the pullback of `π`
along `W ×_S U ⟶ S`. -/
theorem appTop_baseChange_map_puncturedFunction_top {W : S.Etale}
    (g : W ⟶ (opensToEtale S).obj ⊤) :
    ((Stacks.EtaleCohomology.smallEtaleBaseChange j).map g).left.appTop (puncturedFunction j ⊤ π) =
      (pullback.fst W.hom j ≫ W.hom).appTop π := by
  have h1 : ((Stacks.EtaleCohomology.smallEtaleBaseChange j).map g).left ≫
      pullback.fst ((opensToEtale S).obj ⊤).hom j = pullback.fst W.hom j ≫ g.left :=
    pullback.lift_fst _ _ _
  have hw : g.left ≫ ((opensToEtale S).obj ⊤).hom = W.hom :=
    Over.w ((Scheme.Etale.forget S).map g)
  have hc : ((Stacks.EtaleCohomology.smallEtaleBaseChange j).map g).left ≫ puncturedOpenHom j ⊤ =
      pullback.fst W.hom j ≫ W.hom :=
    (Category.assoc _ _ _).symm.trans ((h1 =≫ ((opensToEtale S).obj ⊤).hom).trans
      ((Category.assoc _ _ _).trans (congrArg (pullback.fst W.hom j ≫ ·) hw)))
  have key : (puncturedOpenHom j ⊤).appLE ⊤ ⊤ (top_le_preimage_puncturedOpenHom j ⊤) ≫
      ((Stacks.EtaleCohomology.smallEtaleBaseChange j).map g).left.appLE ⊤ ⊤ le_top =
      (pullback.fst W.hom j ≫ W.hom).appLE ⊤ ⊤ le_top :=
    (Scheme.Hom.appLE_comp_appLE _ _ ⊤ ⊤ ⊤ _ _).trans (appLE_eq_of_eq hc ⊤ ⊤ _ _)
  rw [← Stacks.AlgebraicGeometry.GlobalSectionsBaseChange.appLE_top_top _ le_top,
    ← Stacks.AlgebraicGeometry.GlobalSectionsBaseChange.appLE_top_top
      (pullback.fst W.hom j ≫ W.hom) le_top]
  exact congrArg (fun φ => φ.hom π) key

variable [IsOpenImmersion j]
  [HasDerivedCategory.{w} (Sheaf (smallEtaleTopology U) Ab.{u + 1})]
  [HasDerivedCategory.{w} (Sheaf (smallEtaleTopology S) Ab.{u + 1})] {N : ℕ}

/-- **The Kummer class of a uniformizer has order `N` at a geometric point over its zero locus.** Let `x`
be a geometric point of `S` over a point where `π` generates the maximal ideal of the local ring and is a
nonzerodivisor, and suppose every point where `π` is invertible lies in `j(U)`. If `n • (∂π)_x = 0`, then
`N ∣ n`. -/
theorem dvd_of_nsmul_germ_localKummerClass_eq_zero_of_maximalIdeal_eq_span (hN0 : N ≠ 0)
    (hN : IsUnit ((N : ℕ) : Γ(U, ⊤))) (hπ : (S.basicOpen π : Set S) ⊆ Set.range j.base)
    (ht : IsUnit (puncturedFunction j ⊤ π))
    {Ω : Type u} [Field Ω] [IsSepClosed Ω] (x : Spec (.of Ω) ⟶ S)
    (hx : ∀ p, maximalIdeal (S.presheaf.stalk (x.base p)) =
        Ideal.span {S.presheaf.germ ⊤ (x.base p) trivial π} ∧
      S.presheaf.germ ⊤ (x.base p) trivial π ∈ (S.presheaf.stalk (x.base p))⁰)
    (y : (Scheme.pointSmallEtale x).fiber.obj ((opensToEtale S).obj ⊤)) (n : ℕ)
    (h : n • (Scheme.pointSmallEtale x).toPresheafFiber ((opensToEtale S).obj ⊤) y
        (kummerTarget j N).obj (localKummerClass j hN0 hN ⊤ π ht) = 0) : N ∣ n := by
  have : PreservesFilteredColimitsOfSize.{u, u} (forget Ab.{u + 1}) :=
    preservesFilteredColimitsOfSize_of_univLE.{u + 1, u + 1, u, u} (forget Ab.{u + 1})
  let Φ := Scheme.pointSmallEtale x
  let T := (opensToEtale S).obj ⊤
  let P := smallEtalePushforwardAb j
  let G := multiplicativeSheaf.{u, 0} U
  have ht' : IsUnit (M := Γ(((Stacks.EtaleCohomology.smallEtaleBaseChange j).obj T).left, ⊤))
      (puncturedFunction j ⊤ π) := ht
  have hpow : (ofUnit.{u, 0} (X := U) (U := puncturedOpen j ⊤) (ht'.unit ^ n)) =
      n • ofUnit.{u, 0} (X := U) (U := puncturedOpen j ⊤) ht'.unit :=
    congrArg ULift.up (ofMul_pow n ht'.unit)
  have h1 : Φ.toPresheafFiber T y (kummerTarget j N).obj
      ((kummerDirectImageδ j hN0 hN).hom.app (op T)
        (ofUnit.{u, 0} (X := U) (U := puncturedOpen j ⊤) (ht'.unit ^ n))) = 0 := by
    have e1 := ((kummerDirectImageδ j hN0 hN).hom.app (op T)).hom.map_nsmul n
        (ofUnit.{u, 0} (X := U) (U := puncturedOpen j ⊤) ht'.unit)
    have e2 := (Φ.toPresheafFiber T y (kummerTarget j N).obj).hom.map_nsmul n
        (((kummerDirectImageδ j hN0 hN).hom.app (op T)
        (ofUnit.{u, 0} (X := U) (U := puncturedOpen j ⊤) ht'.unit)))
    rw [hpow]
    exact (congrArg (ConcreteCategory.hom (Φ.toPresheafFiber T y (kummerTarget j N).obj)) e1).trans
      (e2.trans h)
  have h2 : (smallEtaleStalkAb x).map (kummerDirectImageδ j hN0 hN)
      (Φ.toPresheafFiber T y (P.obj G).obj
        (ofUnit.{u, 0} (X := U) (U := puncturedOpen j ⊤) (ht'.unit ^ n))) = 0 :=
    (Φ.toPresheafFiber_naturality_apply (kummerDirectImageδ j hN0 hN).hom T y _).trans h1
  obtain ⟨z, hz⟩ := exists_stalk_powMap_eq_of_kummerDirectImageδ j hN0 hN x _ h2
  obtain ⟨V, v, σ, rfl⟩ := Φ.toPresheafFiber_jointly_surjective (P := (P.obj G).obj) z
  obtain ⟨a, rfl⟩ := ofUnit_surjective.{u, 0} (X := U) (U := (Stacks.EtaleCohomology.smallEtaleBaseChange j).obj V) σ
  let g : V ⟶ T := (isTerminal_opensToEtale_top S).from V
  have hy : Φ.fiber.map g v = y := Subsingleton.elim _ _
  have hz2 : Φ.toPresheafFiber V v (P.obj G).obj (ofUnit.{u, 0} (a ^ N)) =
      Φ.toPresheafFiber V v (P.obj G).obj ((P.obj G).obj.map g.op
        (ofUnit.{u, 0} (X := U) (U := puncturedOpen j ⊤) (ht'.unit ^ n))) := by
    refine Eq.trans ?_ (hz.trans ?_)
    · rw [← powMap_app_ofUnit.{u, 0}]
      exact (Φ.toPresheafFiber_naturality_apply
        ((smallEtalePushforwardAb j).map (powMap.{u, 0} _ N)).hom V v _).symm
    · rw [← hy]
      exact (Φ.toPresheafFiber_w_apply g v _ _).symm
  obtain ⟨W, e, w, -, hW⟩ := (Φ.toPresheafFiber_eq_iff' V v _ _).1 hz2
  have hW' : ((Stacks.EtaleCohomology.smallEtaleBaseChange j).map e).left.appTop
      ((a : Γ(((Stacks.EtaleCohomology.smallEtaleBaseChange j).obj V).left, ⊤)) ^ N) =
      ((Stacks.EtaleCohomology.smallEtaleBaseChange j).map e).left.appTop (((Stacks.EtaleCohomology.smallEtaleBaseChange j).map g).left.appTop
        ((ht'.unit : Γ(((Stacks.EtaleCohomology.smallEtaleBaseChange j).obj T).left, ⊤)) ^ n)) :=
    congrArg (fun z => (Additive.toMul z.down).val) hW
  have hcomp : ((Stacks.EtaleCohomology.smallEtaleBaseChange j).map e).left.appTop
      (((Stacks.EtaleCohomology.smallEtaleBaseChange j).map g).left.appTop (puncturedFunction j ⊤ π)) =
      (pullback.fst W.hom j ≫ W.hom).appTop π := by
    rw [← appTop_baseChange_map_puncturedFunction_top j π (e ≫ g), CategoryTheory.Functor.map_comp]
    rfl
  rw [map_pow, map_pow, map_pow] at hW'
  change (((Stacks.EtaleCohomology.smallEtaleBaseChange j).map e).left.appTop
      (a : Γ(((Stacks.EtaleCohomology.smallEtaleBaseChange j).obj V).left, ⊤))) ^ N =
    (((Stacks.EtaleCohomology.smallEtaleBaseChange j).map e).left.appTop
      (((Stacks.EtaleCohomology.smallEtaleBaseChange j).map g).left.appTop (puncturedFunction j ⊤ π))) ^ n at hW'
  rw [hcomp] at hW'
  have : Etale W.hom := W.prop
  let wl := (show Over.mk x ⟶ (Scheme.Etale.forget S).obj W from w).left
  have hwl : wl ≫ W.hom = x := Over.w (show Over.mk x ⟶ (Scheme.Etale.forget S).obj W from w)
  obtain ⟨pt⟩ : Nonempty (Spec (.of Ω)) := inferInstance
  have hpt : W.hom.base (wl.base pt) = x.base pt := by rw [← hwl]; rfl
  obtain ⟨hm, hnz⟩ := hx pt
  rw [← hpt] at hm hnz
  obtain ⟨hτ0, hτ1⟩ := ord_germ_appTop_of_etale W.hom π (wl.base pt) hm hnz
  exact dvd_of_pow_eq_pow_pullback_of_ord_eq_one W.hom j π hπ (wl.base pt) hτ0 hτ1 _ hN0 hW'

/-- **The Kummer class of a uniformizer generates the stalk** when the stalk has `N` elements: under the
hypotheses of `dvd_of_nsmul_germ_localKummerClass_eq_zero_of_maximalIdeal_eq_span`, if the stalk of
`R¹j_*μ_N` at `x` has `N` elements, then `n ↦ n • (∂π)_x` is a bijection from `ℤ/N`. -/
theorem bijective_nsmul_germ_localKummerClass_of_natCard (hN0 : N ≠ 0)
    (hN : IsUnit ((N : ℕ) : Γ(U, ⊤))) (hπ : (S.basicOpen π : Set S) ⊆ Set.range j.base)
    (ht : IsUnit (puncturedFunction j ⊤ π))
    {Ω : Type u} [Field Ω] [IsSepClosed Ω] (x : Spec (.of Ω) ⟶ S)
    (hx : ∀ p, maximalIdeal (S.presheaf.stalk (x.base p)) =
        Ideal.span {S.presheaf.germ ⊤ (x.base p) trivial π} ∧
      S.presheaf.germ ⊤ (x.base p) trivial π ∈ (S.presheaf.stalk (x.base p))⁰)
    (hcard : Nat.card ((smallEtaleStalkAb x).obj (kummerTarget j N)) = N)
    (y : (Scheme.pointSmallEtale x).fiber.obj ((opensToEtale S).obj ⊤)) :
    Function.Bijective (fun n : ZMod N => n.val •
      (Scheme.pointSmallEtale x).toPresheafFiber ((opensToEtale S).obj ⊤) y
        (kummerTarget j N).obj (localKummerClass j hN0 hN ⊤ π ht)) := by
  have : NeZero N := ⟨hN0⟩
  set g := (Scheme.pointSmallEtale x).toPresheafFiber ((opensToEtale S).obj ⊤) y
    (kummerTarget j N).obj (localKummerClass j hN0 hN ⊤ π ht) with hg
  have hinj : Function.Injective (fun n : ZMod N => n.val • g) := by
    have key : ∀ a b : ZMod N, a.val ≤ b.val → a.val • g = b.val • g → a = b := by
      intro a b hab h
      have h0 := dvd_of_nsmul_germ_localKummerClass_eq_zero_of_maximalIdeal_eq_span j π hN0 hN hπ ht
        x hx y (b.val - a.val) (by rw [sub_nsmul _ hab, ← hg, h]; simp)
      exact ZMod.val_injective N (le_antisymm hab (Nat.sub_eq_zero_iff_le.1
        (Nat.eq_zero_of_dvd_of_lt h0 ((Nat.sub_le _ _).trans_lt (ZMod.val_lt b)))))
    intro a b h
    rcases le_total a.val b.val with hab | hab
    · exact key a b hab h
    · exact (key b a hab h.symm).symm
  have : Finite (ToType ((Scheme.pointSmallEtale x).presheafFiber.obj (kummerTarget j N).obj)) :=
    Nat.finite_of_card_ne_zero (ne_of_eq_of_ne hcard hN0)
  refine hinj.bijective_of_nat_card_le ?_
  rw [Nat.card_zmod]
  exact hcard.le

end AlgebraicGeometry
