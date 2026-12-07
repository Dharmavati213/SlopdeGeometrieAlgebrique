/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import StacksFrontier.AlgebraicGeometry.MoreMorphisms.DeformationFiniteOrder.Smooth
import SGA.SGA1.ExposeIII.FormalIsomorphismFlat

/-!
# SGA 1, Exposé III, 5.6 and 5.8, if only the closed fibre is smooth

III.5.8 is about two formal schemes `𝔛`, `𝔜` which are flat over a complete local ring `A`. Only the
closed fibre `X₀` of `𝔛` is smooth. `FormalIsomorphismFlat` proves it if all the `Xₙ` are smooth.
Here we show that this follows (`smooth_tower`): a flat scheme `X'` over `S'`, whose base change to
a closed subscheme `S` of `S'` defined by a nilpotent ideal is smooth, is smooth. No condition of
finiteness on `X'` is needed. The results:

* `exists_isoSeq_of_smooth_closedFibre`: III.5.8, existence;
* `existsUnique_isoSeq_of_smooth_closedFibre`: III.5.8, existence and uniqueness;
* `exists_homSeq_of_smooth_closedFibre`: III.5.6 for these formal schemes.
-/

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TopologicalSpace
open RingedSpaceModuleAdjunction IsLocalRing Stacks.Thickenings

namespace SGA.SGA1.ExposeIII

attribute [local instance] Stacks.Thickenings.hasExtAbelianSheaf

/-- Let `S ⟶ S'` be a closed subscheme with ideal of square zero, and `X'` a flat scheme over `S'`. If
`X = X' ×_{S'} S` is smooth over `S`, then `X'` is smooth over `S'`. -/
theorem smooth_of_flat_of_isFirstOrderThickening {X X' S S' : Scheme.{u}} {i : X ⟶ X'} {f : X ⟶ S}
    {f' : X' ⟶ S'} {j : S ⟶ S'} (hj : IsFirstOrderThickening j) (h : IsPullback i f f' j)
    [Flat f'] [Smooth f] : Smooth f' := by
  have hj' : IsThickening j := hj.isThickening
  have := hj.1
  have hi : IsThickening i := by
    have : Surjective j := ⟨hj'.2⟩
    have : Surjective i := MorphismProperty.of_isPullback h.flip ‹Surjective j›
    exact ⟨MorphismProperty.of_isPullback h.flip ‹IsClosedImmersion j›, i.surjective⟩
  let D : CartesianFiniteOrderDeformationDiagram.{u} :=
    { S := S, S' := S', iS := j, iS_finiteOrder := ⟨hj.1, 1, hj.2⟩, X := X, X' := X', iX := i
      iX_thickening := hi, Y := S, Y' := S', iY := j, iY_thickening := hj', pX := f, pX' := f'
      pY := 𝟙 S, pY' := 𝟙 S', f := f, f' := f', f_over_S := Category.comp_id _
      f'_over_S' := Category.comp_id _, f_thickening_comm := h.w.symm, X_cartesian := h
      Y_cartesian := IsPullback.id_horiz j |>.flip
      X'_flat := inferInstance }
  exact D.smooth_iff.mp ‹Smooth f›

/-- Let `(Xₙ)` be a tower of flat schemes over the rings `A ⧸ Iⁿ⁺¹`, with cartesian transition
squares. If `X₀` is smooth over `A ⧸ I`, then every `Xₙ` is smooth. -/
theorem smooth_tower_of_flat {A : Type u} [CommRing A] {I : Ideal A} {X : ℕ → Scheme.{u}}
    {p : ∀ n, X n ⟶ adicThickening A I n} {iX : ∀ n, X n ⟶ X (n + 1)}
    (hX : ∀ n, IsPullback (iX n) (p n) (p (n + 1)) (adicThickeningSucc A I n))
    [∀ n, Flat (p n)] [Smooth (p 0)] (n : ℕ) : Smooth (p n) := by
  induction n with
  | zero => infer_instance
  | succ n _ =>
    exact smooth_of_flat_of_isFirstOrderThickening
      (isFirstOrderThickening_adicThickeningSucc A I n) (hX n)

section Tower

variable {A : Type u} [CommRing A] [IsLocalRing A] [IsNoetherianRing A]
  {X Y : ℕ → Scheme.{u}} {p : ∀ n, X n ⟶ adicThickening A (maximalIdeal A) n}
  {q : ∀ n, Y n ⟶ adicThickening A (maximalIdeal A) n}
  {iX : ∀ n, X n ⟶ X (n + 1)} {iY : ∀ n, Y n ⟶ Y (n + 1)}
  (hX : ∀ n, IsPullback (iX n) (p n) (p (n + 1)) (adicThickeningSucc A (maximalIdeal A) n))
  (hY : ∀ n, IsPullback (iY n) (q n) (q (n + 1)) (adicThickeningSucc A (maximalIdeal A) n))

include hX hY

/-- III.5.6 for formal schemes over a noetherian local ring: let `(Xₙ)` and `(Yₙ)` be formal schemes
flat over `A`, such that `X₀` is smooth over `k`. If `g₀ : Y₀ ⟶ X₀` is a `k`-morphism with
`H¹(Y₀, 𝒢₀) = 0`, where `𝒢₀ = ℋom(g₀^* Ω_{X₀/k}, 𝒪_{Y₀})`, then `g₀` extends to a morphism of formal
schemes over `A`. -/
theorem exists_homSeq_of_smooth_closedFibre [Smooth (p 0)] [∀ n, Flat (p n)] [∀ n, Flat (q n)]
    (g₀ : Y 0 ⟶ X 0) (hg₀ : g₀ ≫ p 0 = q 0)
    (h1 : ∀ y : CategoryTheory.Sheaf.H.{u}
      ((SheafOfModules.toSheaf (Y 0).ringCatSheaf).obj (pullbackTangentSheafHom (p 0) g₀).obj) 1,
        y = 0) :
    ∃ g : ∀ n, Y n ⟶ X n, g 0 = g₀ ∧ (∀ n, g n ≫ p n = q n) ∧
      ∀ n, iY n ≫ g (n + 1) = g n ≫ iX n := by
  have : ∀ n, Smooth (p n) := smooth_tower_of_flat hX
  exact exists_homSeq_of_flat hX hY g₀ hg₀ h1

/-- III.5.8, existence: let `A` be a noetherian local ring with residue field `k`, and let `(Xₙ)` and
`(Yₙ)` be formal schemes flat over `A`. Suppose that `X₀` is smooth over `k` and that
`H¹(X₀, 𝔤_{X₀/k}) = 0`. Then every `k`-isomorphism `Y₀ ≅ X₀` extends to an `A`-isomorphism of formal
schemes.

As in `exists_isoSeq_of_flat`: a formal scheme is a tower of schemes over the rings `A ⧸ 𝔪ⁿ⁺¹`, and `A` need
not be complete. -/
theorem exists_isoSeq_of_smooth_closedFibre [Smooth (p 0)] [∀ n, Flat (p n)] [∀ n, Flat (q n)]
    (h1 : ∀ y : CategoryTheory.Sheaf.H.{u}
      ((SheafOfModules.toSheaf (X 0).ringCatSheaf).obj (tangentSheafHom (p 0)).obj) 1, y = 0)
    (e₀ : Y 0 ≅ X 0) (he₀ : e₀.hom ≫ p 0 = q 0) :
    ∃ e : ∀ n, Y n ≅ X n, e 0 = e₀ ∧ (∀ n, (e n).hom ≫ p n = q n) ∧
      ∀ n, iY n ≫ (e (n + 1)).hom = (e n).hom ≫ iX n := by
  have : ∀ n, Smooth (p n) := smooth_tower_of_flat hX
  exact exists_isoSeq_of_flat hX hY h1 e₀ he₀

/-- III.5.8: with the notation of `exists_isoSeq_of_smooth_closedFibre`, if moreover
`H⁰(X₀, 𝔤_{X₀/k}) = 0`, the extension is unique. -/
theorem existsUnique_isoSeq_of_smooth_closedFibre [Smooth (p 0)] [∀ n, Flat (p n)]
    [∀ n, Flat (q n)]
    (h1 : ∀ y : CategoryTheory.Sheaf.H.{u}
      ((SheafOfModules.toSheaf (X 0).ringCatSheaf).obj (tangentSheafHom (p 0)).obj) 1, y = 0)
    (h0 : Subsingleton ((tangentSheafHom (p 0)).obj.val.obj (op ⊤)))
    (e₀ : Y 0 ≅ X 0) (he₀ : e₀.hom ≫ p 0 = q 0) :
    ∃! e : ∀ n, Y n ≅ X n, e 0 = e₀ ∧ (∀ n, (e n).hom ≫ p n = q n) ∧
      ∀ n, iY n ≫ (e (n + 1)).hom = (e n).hom ≫ iX n := by
  obtain ⟨e, he, hep, hec⟩ := exists_isoSeq_of_smooth_closedFibre hX hY h1 e₀ he₀
  refine ⟨e, ⟨he, hep, hec⟩, fun e' ⟨he', hep', hec'⟩ ↦ ?_⟩
  exact isoSeq_eq_of_flat hX hY h0 e' e hep' hep hec' hec (he'.trans he.symm)

end Tower

end SGA.SGA1.ExposeIII
