/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeIII.GradedFormalLift

/-!
# Extending morphisms, for an ideal with locally free graded pieces (III.5.6)

Let `A` be a ring, `I` an ideal such that the `Iⁿ⁺¹/Iⁿ⁺²` are finitely generated projective over
`A/I` (that is, locally free of finite rank), and `Sₙ = Spec (A/Iⁿ⁺¹)`.

* `conormalSheafIsoGradedOfFlat`: for `Y' ⟶ Sₙ₊₁` flat and `Y = Y' ×_{Sₙ₊₁} Sₙ`, the conormal sheaf
  of `Y ⊂ Y'` is the direct image of `q₀^*(grⁿ⁺¹)^~` from `Y₀ = Y' ×_{Sₙ₊₁} S₀`, for every ideal `I`
  (SGA's `gr(𝒪_Y) = gr(𝒪_S) ⊗ 𝒪_{Y₀}` before III.5.6).
* `exists_homTower_of_projective`: III.5.6 for the system of truncations: if
  `H¹(Y₀, ℋom(g₀^* Ω_{X₀/S₀}, 𝒪)) = 0`, a morphism `gₘ : Yₘ ⟶ Xₘ` extends to all the `Yₘ₊ₖ`.

`FormalIsomorphismFlat.lean` has the case of the maximal ideal of a local ring.
-/

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open Stacks.Thickenings

namespace SGA.SGA1.ExposeIII

variable (A : Type u) [CommRing A] (I : Ideal A) (n : ℕ)

section Step

variable {Y Y' Y₀ : Scheme.{u}} {q : Y ⟶ adicThickening A I n}
  {q' : Y' ⟶ adicThickening A I (n + 1)} [Flat q'] {kY : Y ⟶ Y'} [IsClosedImmersion kY]
  (hY : IsPullback kY q q' (adicThickeningSucc A I n))
  {q₀ : Y₀ ⟶ adicThickening A I 0} {jY : Y₀ ⟶ Y}
  (hjY : IsPullback jY q₀ q (adicThickeningZeroTo A I n))

include hY hjY in
/-- III.5.3–III.5.6: for `Y'` flat over `Sₙ₊₁`, the conormal sheaf of `Y ⊂ Y'` is the direct image
of `q₀^*(grⁿ⁺¹)^~` from `Y₀`. -/
lemma nonempty_conormalSheafIso_graded_of_flat :
    Nonempty (Stacks.Conormal.conormalSheaf kY ≅
      (Scheme.Modules.pushforward jY).obj
        ((Scheme.Modules.pullback q₀).obj (adicGradedSheaf A I n))) := by
  obtain ⟨e⟩ := nonempty_conormalSheafIso_adicGraded A I n
  let D : FlatDeformation (adicThickeningSucc A I n) q :=
    { X' := Y', f' := q', i := kY, isPullback := hY }
  have := (isFirstOrderThickening_adicThickeningSucc A I n).1
  exact ⟨D.conormalIso.symm ≪≫
    pullbackConormalModuleIsoGraded (adicThickeningSucc A I n) (adicGradedSheaf A I n) hjY e⟩

variable [Module.Finite (A ⧸ I ^ (0 + 1)) (AdicGraded A I n)]
  [Module.Projective (A ⧸ I ^ (0 + 1)) (AdicGraded A I n)]
  {X X' X₀ : Scheme.{u}} {p : X ⟶ adicThickening A I n} {p' : X' ⟶ adicThickening A I (n + 1)}
  [Smooth p'] {kX : X ⟶ X'} (hX : IsPullback kX p p' (adicThickeningSucc A I n))
  {p₀ : X₀ ⟶ adicThickening A I 0} {jX : X₀ ⟶ X}
  (hjX : IsPullback jX p₀ p (adicThickeningZeroTo A I n))

include hY hjY hX hjX in
/-- III.5.6, one step: a morphism `g : Y ⟶ X` over `Sₙ` extends to `Y' ⟶ X'` over `Sₙ₊₁` when
`H¹(Y₀, ℋom(g₀^* Ω_{X₀/S₀}, 𝒪)) = 0`. -/
lemma exists_hom_lift_of_projective (g : Y ⟶ X) (hg : g ≫ p = q) (g₀ : Y₀ ⟶ X₀)
    (hg₀ : g₀ ≫ jX = jY ≫ g)
    (h : Subsingleton ((Stacks.AlgebraicGeometry.InternalHomModules.sheafHomModules
      ((Scheme.Modules.pullback g₀).obj (Scheme.Hom.relativeDifferentials p₀))
      (SheafOfModules.unit Y₀.ringCatSheaf)).H 1)) :
    ∃ g' : Y' ⟶ X', g' ≫ p' = q' ∧ kY ≫ g' = g ≫ kX := by
  obtain ⟨e⟩ := nonempty_conormalSheafIso_graded_of_flat A I n hY hjY
  have hth := isFirstOrderThickening_adicThickeningSucc A I n
  have := hth.1
  have : IsClosedImmersion jY := MorphismProperty.of_isPullback hjY.flip inferInstance
  have hX₀ : IsPullback (jX ≫ kX) p₀ p' (adicThickeningZeroTo A I (n + 1)) := by
    rw [← adicThickeningZeroTo_comp_succ]
    exact hjX.paste_horiz hX
  -- `g₀^* Ω_{X₀/S₀}` is the inverse image of `Ω_{X'/Sₙ₊₁}`
  have hc : g₀ ≫ jX ≫ kX = jY ≫ g ≫ kX := by rw [← Category.assoc, hg₀, Category.assoc]
  let E : (Scheme.Modules.pullback (jY ≫ g ≫ kX)).obj (Scheme.Hom.relativeDifferentials p') ≅
      (Scheme.Modules.pullback g₀).obj (Scheme.Hom.relativeDifferentials p₀) :=
    (Scheme.Modules.pullbackCongr hc.symm).app _ ≪≫
      ((Scheme.Modules.pullbackComp g₀ (jX ≫ kX)).app _).symm ≪≫
      (Scheme.Modules.pullback g₀).mapIso (pullbackRelativeDifferentialsIsoOfIsPullback hX₀)
  have h' : Subsingleton ((Stacks.AlgebraicGeometry.InternalHomModules.sheafHomModules
      ((Scheme.Modules.pullback (jY ≫ g ≫ kX)).obj (Scheme.Hom.relativeDifferentials p'))
      (SheafOfModules.unit Y₀.ringCatSheaf)).H 1) :=
    @Equiv.subsingleton _ _ ((Scheme.Modules.H.addEquivSheafH _ 1).trans <|
      (Stacks.Thickenings.cohomologyEquivOfIso
        ((SheafOfModules.toSheaf Y₀.ringCatSheaf).mapIso
          (AlgebraicGeometry.SheafHom.objIsoOfIsoLeft E
            (Stacks.SheafOfModules.canonicalSheafHom _ (SheafOfModules.unit Y₀.ringCatSheaf))
            (Stacks.SheafOfModules.canonicalSheafHom _
              (SheafOfModules.unit Y₀.ringCatSheaf)))) 1).trans <|
      (Scheme.Modules.H.addEquivSheafH _ 1).symm).toEquiv h
  have hP := subsingleton_H_hom_pullback_tilde (R := CommRingCat.of (A ⧸ I ^ (0 + 1))) q₀
    ((Scheme.Modules.pullback (jY ≫ g ≫ kX)).obj (Scheme.Hom.relativeDifferentials p')) 1
    (ModuleCat.of _ (AdicGraded A I n)) h'
  refine exists_extension_of_conormalSheafIso p' kY (g ≫ kX) jY
    ((Scheme.Modules.pullback q₀).obj (adicGradedSheaf A I n)) q'
    (ker_pow_eq_bot_of_isPullback hY inferInstance hth.2)
    (by rw [Category.assoc, hX.w, ← Category.assoc, hg, hY.w]) e
    (Stacks.SheafOfModules.canonicalSheafHom _ _) fun y ↦ ?_
  exact (@Equiv.subsingleton _ _ (Scheme.Modules.H.addEquivSheafH _ 1).symm.toEquiv hP).elim _ _

end Step

section Tower

/-- The closed subscheme `X₀` of the first term of a system of schemes over the `Sₘ₊ₖ` with
cartesian transition squares is the reduction of every term. -/
lemma exists_isPullback_of_tower (m : ℕ) {X : ℕ → Scheme.{u}}
    {p : ∀ k, X k ⟶ adicThickening A I (m + k)} {i : ∀ k, X k ⟶ X (k + 1)}
    (hi : ∀ k, IsPullback (i k) (p k) (p (k + 1)) (adicThickeningSucc A I (m + k)))
    {X₀ : Scheme.{u}} {p₀ : X₀ ⟶ adicThickening A I 0} (j : X₀ ⟶ X 0)
    (hj : IsPullback j p₀ (p 0) (adicThickeningZeroTo A I m)) :
    ∃ jk : ∀ k, X₀ ⟶ X k, jk 0 = j ∧ (∀ k, jk (k + 1) = jk k ≫ i k) ∧
      ∀ k, IsPullback (jk k) p₀ (p k) (adicThickeningZeroTo A I (m + k)) := by
  let jk : ∀ k, X₀ ⟶ X k := fun k ↦ Nat.rec j (fun k a ↦ a ≫ i k) k
  refine ⟨jk, rfl, fun _ ↦ rfl, fun k ↦ ?_⟩
  induction k with
  | zero => exact hj
  | succ k ih =>
    have := ih.paste_horiz (hi k)
    rwa [adicThickeningZeroTo_comp_succ] at this

variable [∀ n, Module.Finite (A ⧸ I ^ (0 + 1)) (AdicGraded A I n)]
  [∀ n, Module.Projective (A ⧸ I ^ (0 + 1)) (AdicGraded A I n)]

/-- III.5.6: let `A` be a ring, `I` an ideal, `Sₙ = Spec (A/Iⁿ⁺¹)`, and assume that the
`Iⁿ⁺¹/Iⁿ⁺²` are finitely generated projective (= locally free of finite rank) over `A/I`. Let
`(Xₘ₊ₖ)` be smooth and `(Yₘ₊ₖ)` flat schemes over the `Sₘ₊ₖ`, with cartesian transition squares, and
`X₀`, `Y₀` their reductions over `S₀`. Let `gₘ : Yₘ ⟶ Xₘ` be an `Sₘ`-morphism, with reduction
`g₀ : Y₀ ⟶ X₀`. If `H¹(Y₀, 𝒢₀) = 0`, `𝒢₀ = ℋom(g₀^* Ω_{X₀/S₀}, 𝒪_{Y₀})`, then `gₘ` extends to a
compatible system of `Sₘ₊ₖ`-morphisms `gₘ₊ₖ : Yₘ₊ₖ ⟶ Xₘ₊ₖ`.

Differences from SGA: `X` and `Y` are given by the systems of their truncations (formal schemes; for
ordinary `X`, `Y` take `Xₙ = X ×_S Sₙ`), and so is the morphism `Ŷ ⟶ X̂`. `𝒢₀` is SGA's
`g₀^* 𝔤_{X₀/S₀}`, written as an internal hom. `A` need not be noetherian. The first assertion of
III.5.6 (the obstruction lies in `H¹(Y₀, 𝒢₀) ⊗ grⁿ⁺¹`) is not stated; only the vanishing is used. -/
theorem exists_homTower_of_projective (m : ℕ) {X Y : ℕ → Scheme.{u}}
    {p : ∀ k, X k ⟶ adicThickening A I (m + k)} {q : ∀ k, Y k ⟶ adicThickening A I (m + k)}
    [∀ k, Smooth (p k)] [∀ k, Flat (q k)] {iX : ∀ k, X k ⟶ X (k + 1)} {iY : ∀ k, Y k ⟶ Y (k + 1)}
    (hX : ∀ k, IsPullback (iX k) (p k) (p (k + 1)) (adicThickeningSucc A I (m + k)))
    (hY : ∀ k, IsPullback (iY k) (q k) (q (k + 1)) (adicThickeningSucc A I (m + k)))
    {X₀ Y₀ : Scheme.{u}} {p₀ : X₀ ⟶ adicThickening A I 0} {q₀ : Y₀ ⟶ adicThickening A I 0}
    {jX : X₀ ⟶ X 0} {jY : Y₀ ⟶ Y 0}
    (hjX : IsPullback jX p₀ (p 0) (adicThickeningZeroTo A I m))
    (hjY : IsPullback jY q₀ (q 0) (adicThickeningZeroTo A I m))
    (gm : Y 0 ⟶ X 0) (hgm : gm ≫ p 0 = q 0) (g₀ : Y₀ ⟶ X₀) (hg₀ : g₀ ≫ jX = jY ≫ gm)
    (h : Subsingleton ((Stacks.AlgebraicGeometry.InternalHomModules.sheafHomModules
      ((Scheme.Modules.pullback g₀).obj (Scheme.Hom.relativeDifferentials p₀))
      (SheafOfModules.unit Y₀.ringCatSheaf)).H 1)) :
    ∃ g : ∀ k, Y k ⟶ X k, g 0 = gm ∧ (∀ k, g k ≫ p k = q k) ∧
      ∀ k, iY k ≫ g (k + 1) = g k ≫ iX k := by
  obtain ⟨jXk, hX0, hXs, hXp⟩ := exists_isPullback_of_tower A I m hX jX hjX
  obtain ⟨jYk, hY0, hYs, hYp⟩ := exists_isPullback_of_tower A I m hY jY hjY
  have step (k : ℕ) (g : {g : Y k ⟶ X k // g ≫ p k = q k ∧ g₀ ≫ jXk k = jYk k ≫ g}) :
      ∃ g' : {g' : Y (k + 1) ⟶ X (k + 1) // g' ≫ p (k + 1) = q (k + 1) ∧
        g₀ ≫ jXk (k + 1) = jYk (k + 1) ≫ g'}, iY k ≫ g'.1 = g.1 ≫ iX k := by
    have := (isFirstOrderThickening_adicThickeningSucc A I (m + k)).1
    have : IsClosedImmersion (iY k) := MorphismProperty.of_isPullback (hY k).flip inferInstance
    have : Smooth (p (k + 1)) := inferInstance
    have : Flat (q (k + 1)) := inferInstance
    obtain ⟨g', h₁, h₂⟩ := exists_hom_lift_of_projective A I (m + k) (hY k) (hYp k) (hX k) (hXp k)
      g.1 g.2.1 g₀ g.2.2 h
    refine ⟨⟨g', h₁, ?_⟩, h₂⟩
    rw [hXs, hYs, Category.assoc, h₂, ← Category.assoc, ← Category.assoc]
    exact congrArg (· ≫ iX k) g.2.2
  choose G hG using step
  let seq : ∀ k, {g : Y k ⟶ X k // g ≫ p k = q k ∧ g₀ ≫ jXk k = jYk k ≫ g} := fun k ↦
    Nat.rec ⟨gm, hgm, by rw [hX0, hY0, hg₀]⟩ (fun k g ↦ G k g) k
  exact ⟨fun k ↦ (seq k).1, rfl, fun k ↦ (seq k).2.1, fun k ↦ hG k (seq k)⟩

end Tower

end SGA.SGA1.ExposeIII
