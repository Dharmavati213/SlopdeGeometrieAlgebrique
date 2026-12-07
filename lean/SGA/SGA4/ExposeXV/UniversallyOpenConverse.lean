/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA4.ExposeXV.UniversallyOpenMorphisms
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.SmallEtaleStalkBaseChange

/-!
# SGA 4, Exposé XV, 1.14: the converse, for universal local `(-1)`-acyclicity

SGA says: let `f : X → S` be locally of finite presentation, with `S` locally noetherian. Then `f` is locally `(-1)`-acyclic if and only if it
is universally open. The direction "universally open ⟹ universally locally `(-1)`-acyclic" is in `UniversallyOpenMorphisms`.

Here is a converse:

* `generalizingMap_of_isLocallyAcyclicFor_nonempty`: if the Milnor fibres of `f` are not empty, then generizations lift along `f`.
* `universallyOpen_of_isUniversallyLocallyAcyclicFor_nonempty`: XV.1.14, converse. If `f` is locally of finite presentation and universally
  locally `(-1)`-acyclic, then `f` is universally open (Stacks 01U1 for each base change). Any base `S` is allowed. SGA asks only that `f`
  itself be locally `(-1)`-acyclic, and then uses EGA IV 14.4.9 and a noetherian `S`; that form is not proved here.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry IsLocalRing

namespace SGA.SGA4.ExposeXV

/-- The geometric point `Spec κ(t)^sep → T` at a point `t` lies over `t`. -/
theorem imagePoint_residueGeometricPoint (T : Scheme.{u}) (t : T) :
    (Stacks.EtaleCohomology.residueGeometricPoint T t).imagePoint = t :=
  congrArg Sigma.fst (Equiv.apply_symm_apply (Scheme.SpecToEquivOfField _ T)
    ⟨t, CommRingCat.ofHom (algebraMap (T.residueField t) (SeparableClosure (T.residueField t)))⟩)

/-- The geometric point `Spec κ(t)^sep → T` at a point `t` is algebraic: `κ(t)^sep` is algebraic over `κ(t)`. -/
theorem isAlgebraicPoint_residueGeometricPoint (T : Scheme.{u}) (t : T) :
    (Stacks.EtaleCohomology.residueGeometricPoint T t).IsAlgebraicPoint := by
  have h : Scheme.SpecToEquivOfField _ T (Stacks.EtaleCohomology.residueGeometricPoint T t) =
      ⟨t, CommRingCat.ofHom (algebraMap (T.residueField t) (SeparableClosure (T.residueField t)))⟩ :=
    Equiv.apply_symm_apply _ _
  unfold Scheme.Hom.IsAlgebraicPoint Scheme.Hom.residueFieldEmbedding Scheme.Hom.imagePoint
  rw [h]
  exact fun x => Algebra.IsIntegral.isIntegral x

variable {X S : Scheme.{u}}

/-- If every Milnor fibre of `f` is not empty, then generizations lift along `f`: if `s'` is a generization of `f x`, then `s' = f x'` for some
generization `x'` of `x`. -/
theorem generalizingMap_of_isLocallyAcyclicFor_nonempty (f : X ⟶ S) (h : f.IsLocallyAcyclicFor fun Z => Nonempty Z) :
    GeneralizingMap f := by
  intro x s' hs'
  let ξ := Stacks.EtaleCohomology.residueGeometricPoint X x
  have hξ : ξ.imagePoint = x := imagePoint_residueGeometricPoint X x
  -- the closed point of the strict localization of `S` lies over `f x`
  have hc : (ξ ≫ f).fromSpecStrictLocalization (closedPoint (ξ ≫ f).strictLocalization) = f x := by
    rw [Scheme.Hom.fromSpecStrictLocalization_closedPoint, Scheme.Hom.imagePoint_comp]
    exact congrArg f hξ
  have hflat : Flat (ξ ≫ f).fromSpecStrictLocalization := (inferInstance : WeaklyEtale _).flat
  obtain ⟨t, -, ht⟩ := Flat.generalizingMap (ξ ≫ f).fromSpecStrictLocalization (hc ▸ hs')
  -- an algebraic geometric point over `t`, and a point of the Milnor fibre over it
  let τ := Stacks.EtaleCohomology.residueGeometricPoint (Spec (ξ ≫ f).strictLocalization) t
  obtain ⟨z⟩ := h _ ξ _ τ (isAlgebraicPoint_residueGeometricPoint _ t)
  let w := pullback.fst (f.strictLocalizationMap ξ) τ z
  refine ⟨ξ.fromSpecStrictLocalization w, ?_, ?_⟩
  · have h₀ := (specializes_closedPoint w).map ξ.fromSpecStrictLocalization.continuous
    rwa [Scheme.Hom.fromSpecStrictLocalization_closedPoint, hξ] at h₀
  · have h₁ : f (ξ.fromSpecStrictLocalization w) =
        (ξ ≫ f).fromSpecStrictLocalization (f.strictLocalizationMap ξ w) := by
      have h₀ := congrArg (fun m => m w) (Scheme.Hom.strictLocalizationMap_fromSpecStrictLocalization ξ f)
      rw [Scheme.Hom.comp_apply, Scheme.Hom.comp_apply] at h₀
      exact h₀.symm
    have h₂ : f.strictLocalizationMap ξ w = τ (pullback.snd (f.strictLocalizationMap ξ) τ z) := by
      have h₀ := congrArg (fun m => m z) (pullback.condition (f := f.strictLocalizationMap ξ) (g := τ))
      rw [Scheme.Hom.comp_apply, Scheme.Hom.comp_apply] at h₀
      exact h₀
    rw [h₁, h₂, Stacks.EtaleCohomology.residueGeometricPoint_apply, ht]

/-- XV.1.14, the converse: let `f : X → S` be locally of finite presentation and universally locally `(-1)`-acyclic (all Milnor fibres of all
base changes of `f` are not empty). Then `f` is universally open. (SGA: it is enough that `f` itself be locally `(-1)`-acyclic, if `S` is
locally noetherian; this uses EGA IV 14.4.9. Here `S` is any scheme.) -/
theorem universallyOpen_of_isUniversallyLocallyAcyclicFor_nonempty (f : X ⟶ S) [LocallyOfFinitePresentation f]
    (h : f.IsUniversallyLocallyAcyclicFor fun Z => Nonempty Z) : UniversallyOpen f :=
  ⟨MorphismProperty.universally_mk' _ _ fun g _ => isOpenMap_of_generalizingMap _
    (generalizingMap_of_isLocallyAcyclicFor_nonempty _ (h g _ _ (IsPullback.of_hasPullback g f).flip))⟩

end SGA.SGA4.ExposeXV
