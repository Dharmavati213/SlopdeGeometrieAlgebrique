/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import StacksFrontier.AlgebraicGeometry.Chow.MinusAdamsOperator
import StacksFrontier.AlgebraicGeometry.DerivedVarieties.ExternalTensor.DualHomAdditive
import StacksFrontier.AlgebraicGeometry.FiniteLocallyFree.Sheaf
import StacksFrontier.AlgebraicGeometry.InvertibleClasses.Basic
import StacksFrontier.AlgebraicGeometry.Morphisms.Differentials.CotangentSheafComparison
import StacksFrontier.AlgebraicGeometry.Morphisms.Smooth.DifferentialsLocallyFree
import SGA.SGA1.ExposeIII.AutomorphismsThickening

/-!
# SGA 1, Exposé III, 5.2 and 6.1, with the tangent sheaf

For `X` smooth over `S`, SGA writes the sheaf `𝒢 = ℋom(g₀^* Ω_{X/S}, 𝒥)` as `g₀^* 𝔤_{X/S} ⊗ 𝒥`, where the
tangent sheaf `𝔤_{X/S}` is the dual of `Ω_{X/S}`. Here this is proved for global sections. It applies to every
open subscheme.

* `homEquivTensorTangent`: `Hom(g₀^* Ω_{X/S}, F) ≅ Γ(Y₀, F ⊗ g₀^* 𝔤_{X/S})`, an isomorphism of groups;
* `extensionsEquivTensorTangent`: III.5.2, if `g₀` has an extension, the set of extensions is in bijection
  with `Γ(Y₀, 𝒥 ⊗ g₀^* 𝔤_{X/S})`;
* `autThickeningEquivTensorTangent`: III.6.1, the group of automorphisms.

A global section of a module `M` is a morphism `𝒪 ⟶ M`. The ideal `𝒥` appears as the conormal sheaf.
-/

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open Stacks.Thickenings Stacks.AlgebraicGeometry.ReflexiveModules

namespace SGA.SGA1.ExposeIII

/-- The tangent sheaf `𝔤_{X/S}`: the dual of `Ω_{X/S}`. -/
noncomputable abbrev tangentModule {X S : Scheme.{u}} (f : X ⟶ S) : X.Modules :=
  dualSheaf (Stacks.Smooth.cotangentSheaf f)

/-- The group of global sections of `F ⊗ a^* 𝔤_{X/S}`, for a module `F` on `T` and `a : T ⟶ X`. -/
abbrev TensorTangentSections {X S T : Scheme.{u}} (f : X ⟶ S) (a : T ⟶ X) (F : T.Modules) : Type u :=
  Stacks.UnitStalk.unitModule T ⟶ Scheme.Modules.tensorObjRingedSpace T F
    ((Scheme.Modules.pullback a).obj (tangentModule f))

section Hom

variable {X S T : Scheme.{u}} (f : X ⟶ S) [Smooth f] (a : T ⟶ X) (F : T.Modules)

/-- `Ω_{X/S}` is finite locally free, for `X` smooth over `S`. -/
theorem isFiniteLocallyFree_cotangentSheaf :
    Stacks.FiniteLocallyFree.IsFiniteLocallyFree.{u, u, u} (R := X.ringCatSheaf)
      (Stacks.Smooth.cotangentSheaf f) :=
  (Stacks.FiniteLocallyFree.isFiniteLocallyFree_iff_algebraicGeometry _).mpr
    (AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFree.of_iso (Scheme.Hom.cotangentSheafIso f)
      (h := Scheme.Hom.isFiniteLocallyFree_relativeDifferentials f))

/-- The dual of `a^* Ω_{X/S}` is `a^* 𝔤_{X/S}`, for `X` smooth over `S`. -/
noncomputable def dualPullbackCotangentSheafIso :
    dualSheaf ((Scheme.Modules.pullback a).obj (Stacks.Smooth.cotangentSheaf f)) ≅
      (Scheme.Modules.pullback a).obj (tangentModule f) :=
  (VectorBundleKZero.pullbackDualSheafIso a _ (isFiniteLocallyFree_cotangentSheaf f)).symm

/-- Composition with an isomorphism, as an isomorphism of groups of morphisms. -/
def homAddEquivOfIso {C : Type*} [Category* C] [Preadditive C] {A B B' : C} (e : B ≅ B') :
    (A ⟶ B) ≃+ (A ⟶ B') where
  toFun s := s ≫ e.hom
  invFun s := s ≫ e.inv
  left_inv s := (Category.assoc _ _ _).trans (by rw [e.hom_inv_id, Category.comp_id])
  right_inv s := (Category.assoc _ _ _).trans (by rw [e.inv_hom_id, Category.comp_id])
  map_add' s t := Preadditive.add_comp _ _ _ _ _ _

/-- III.5.2: `Hom(a^* Ω_{X/S}, F)` is the group of global sections of `F ⊗ a^* 𝔤_{X/S}`, for `X` smooth over
`S`. -/
noncomputable def homEquivTensorTangent :
    (Stacks.Smooth.pullbackCotangentSheaf f a ⟶ F) ≃+ TensorTangentSections f a F :=
  have hP := VectorBundleKZero.isFiniteLocallyFree_pullback a _
    (isFiniteLocallyFree_cotangentSheaf f)
  (AddEquiv.mk' (dualTensorHomEquiv T ((Scheme.Modules.pullback a).obj
    (Stacks.Smooth.cotangentSheaf f)) F hP) (dualTensorHomEquiv_add T _ F hP)).trans
    (homAddEquivOfIso (((Stacks.SheafOfModules.Tensor.sheafTensor
      ⟨T.toRingedSpace.presheaf, T.toRingedSpace.IsSheaf⟩).obj F).mapIso
        (dualPullbackCotangentSheafIso f a)))

end Hom

section Extensions

variable {S X Y Y₀ : Scheme.{u}} (f : X ⟶ S) [Smooth f] (p : Y ⟶ S) (i : Y₀ ⟶ Y)
  [IsClosedImmersion i] (g₀ : Y₀ ⟶ X)

/-- III.5.2: let `X` be smooth over `S`, `i : Y₀ ⟶ Y` a closed subscheme with ideal `𝒥` of square zero, and
`g₀ : Y₀ ⟶ X` an `S`-morphism. If `g₀` has an extension `b₀ : Y ⟶ X`, then the set of all extensions is in
bijection with the group `Γ(Y₀, 𝒥 ⊗ g₀^* 𝔤_{X/S})`. It is the bijection of 5.1, given by the action on `b₀`. -/
noncomputable def extensionsEquivTensorTangent (hsq : i.ker ^ 2 = ⊥) (b₀ : Y ⟶ X)
    (hb₀ : b₀ ≫ f = p) (hib₀ : i ≫ b₀ = g₀) :
    TensorTangentSections f g₀ (conormalModules i) ≃ {b : Y ⟶ X // b ≫ f = p ∧ i ≫ b = g₀} :=
  (homEquivTensorTangent f g₀ (conormalModules i)).symm.toEquiv.trans
    ((derivationActionGlobalEquivOfBase (a := g₀) (a' := b₀) (j := 𝟙 X) (h := f) (h' := f)
      (k := 𝟙 S) (g' := p) hsq (IsPullback.id_horiz f)
      (by rw [Category.comp_id, ← hib₀, Category.assoc, hb₀])
      (by rw [Category.comp_id, hib₀]) hb₀).trans
      (Equiv.subtypeEquivRight fun b ↦ by rw [Category.comp_id]))

end Extensions

section Automorphisms

variable {X X' Z Z' : Scheme.{u}} {i : X ⟶ X'} {k : Z ⟶ Z'} [IsClosedImmersion i] [IsImmersion k]
  {h : X ⟶ Z} [Smooth h] {p : X' ⟶ Z'}

/-- III.6.1, with the tangent sheaf: let `k : Sₙ ⟶ Sₙ₊₁` be an immersion and `Xₙ = Xₙ₊₁ ×_{Sₙ₊₁} Sₙ`
(`sq`), with `i : Xₙ ⟶ Xₙ₊₁` a closed immersion with ideal `𝒥` of square zero, and `Xₙ` smooth over `Sₙ`. The
group of `Sₙ₊₁`-automorphisms of `Xₙ₊₁` which induce the identity on `Xₙ` is `Γ(Xₙ, 𝒥 ⊗ 𝔤_{Xₙ/Sₙ})`.

SGA writes the sheaf as `𝔤_{X₀/S₀} ⊗ gr^{n+1}(𝒪_S)`. For `Xₙ₊₁` flat over `Sₙ₊₁`, the ideal `𝒥` is
`gr^{n+1}(𝒪_S) ⊗ 𝒪_{X₀}` (`nonempty_conormalSheafIso_graded_of_flat`). -/
noncomputable def autThickeningEquivTensorTangent (hsq : i.ker ^ 2 = ⊥) (sq : IsPullback i h p k) :
    autThickening i p ≃* Multiplicative (TensorTangentSections h (𝟙 X) (conormalModules i)) :=
  (autThickeningEquivHom hsq sq).trans
    (AddEquiv.toMultiplicative (homEquivTensorTangent h (𝟙 X) (conormalModules i)))

end Automorphisms

end SGA.SGA1.ExposeIII
