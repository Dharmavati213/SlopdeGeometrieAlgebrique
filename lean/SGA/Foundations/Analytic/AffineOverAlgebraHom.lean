/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import StacksFrontier.AlgebraicGeometry.AffineAlgebraEquivalence2.Equivalence

/-!
# Morphisms of affine `X`-schemes from morphisms of direct image algebras

For affine morphisms `f : Y ⟶ X`, `f' : Z ⟶ X`, a compatible family of ring homomorphisms
`Γ(Z, f'⁻¹ U) → Γ(Y, f⁻¹ U)` (`U ⊆ X` open) under `𝒪_X` comes from an `X`-morphism `Y ⟶ Z`
(`AlgebraicGeometry.exists_hom_over_of_sectionsRingHom`). This is the fullness of `Y ↦ f_* 𝒪_Y` on
affine `X`-schemes (EGA II 1.2.7; Stacks 01SA, in the Stacks Project in Lean
`Stacks.AffineAlgebraEquivalence.fullyFaithfulAffineQuasicoherentPushforwardFunctor`) written in
terms of sections.
-/

universe u

noncomputable section

open CategoryTheory Opposite TopologicalSpace

namespace AlgebraicGeometry

variable {X Y Z : Scheme.{u}} {f : Y ⟶ X} {f' : Z ⟶ X}

/-- A compatible family of ring homomorphisms `Γ(Z, f'⁻¹ U) → Γ(Y, f⁻¹ U)` under `𝒪_X` as a
morphism `f'_* 𝒪_Z ⟶ f_* 𝒪_Y` of `𝒪_X`-algebras. -/
def pushforwardAlgebraHomOfSections (ρ : ∀ U : X.Opens, Γ(Z, f' ⁻¹ᵁ U) →+* Γ(Y, f ⁻¹ᵁ U))
    (hρ : ∀ (U V : X.Opens) (j : V ⟶ U) (r : Γ(Z, f' ⁻¹ᵁ U)),
      ρ V (Z.presheaf.map ((Opens.map f'.base).map j).op r) =
        Y.presheaf.map ((Opens.map f.base).map j).op (ρ U r))
    (hs : ∀ (U : X.Opens) (a : Γ(X, U)), ρ U (f'.app U a) = f.app U a) :
    Stacks.AffineAlgebraEquivalence.pushforwardAlgebra f' ⟶
      Stacks.AffineAlgebraEquivalence.pushforwardAlgebra f :=
  Under.homMk
    (show (TopCat.Sheaf.pushforward CommRingCat f'.base).obj Z.sheaf ⟶
        (TopCat.Sheaf.pushforward CommRingCat f.base).obj Y.sheaf from
      ObjectProperty.homMk
        { app U := CommRingCat.ofHom (ρ U.unop)
          naturality U V j := by
            refine CommRingCat.hom_ext (RingHom.ext fun r ↦ ?_)
            exact hρ U.unop V.unop j.unop r })
    (by
      apply Sheaf.hom_ext
      refine NatTrans.ext (funext fun U ↦ CommRingCat.hom_ext (RingHom.ext fun a ↦ ?_))
      exact hs U.unop a)

/-- **Morphisms of affine `X`-schemes** (EGA II 1.2.7; Stacks 01SA): for `f : Y ⟶ X` and
`f' : Z ⟶ X` affine, a family of ring homomorphisms `ρ U : Γ(Z, f'⁻¹ U) → Γ(Y, f⁻¹ U)`,
compatible with restrictions and with the structure maps from `Γ(X, U)`, is induced by a morphism
`g : Y ⟶ Z` over `X`. -/
theorem exists_hom_over_of_sectionsRingHom [IsAffineHom f] [IsAffineHom f']
    (ρ : ∀ U : X.Opens, Γ(Z, f' ⁻¹ᵁ U) →+* Γ(Y, f ⁻¹ᵁ U))
    (hρ : ∀ (U V : X.Opens) (j : V ⟶ U) (r : Γ(Z, f' ⁻¹ᵁ U)),
      ρ V (Z.presheaf.map ((Opens.map f'.base).map j).op r) =
        Y.presheaf.map ((Opens.map f.base).map j).op (ρ U r))
    (hs : ∀ (U : X.Opens) (a : Γ(X, U)), ρ U (f'.app U a) = f.app U a) :
    ∃ (g : Y ⟶ Z), g ≫ f' = f ∧
      ∀ (U : X.Opens) (e : f ⁻¹ᵁ U ≤ g ⁻¹ᵁ (f' ⁻¹ᵁ U)),
        g.appLE (f' ⁻¹ᵁ U) (f ⁻¹ᵁ U) e = CommRingCat.ofHom (ρ U) := by
  let A : AffineOver X := ⟨Over.mk f, ‹IsAffineHom f›⟩
  let A' : AffineOver X := ⟨Over.mk f', ‹IsAffineHom f'›⟩
  let m := pushforwardAlgebraHomOfSections ρ hρ hs
  let m' : (Stacks.AffineAlgebraEquivalence.affineQuasicoherentPushforwardFunctor X).obj (op A') ⟶
      (Stacks.AffineAlgebraEquivalence.affineQuasicoherentPushforwardFunctor X).obj (op A) :=
    ObjectProperty.homMk m
  let FF := Stacks.AffineAlgebraEquivalence.fullyFaithfulAffineQuasicoherentPushforwardFunctor X
  let v : A ⟶ A' := (FF.preimage m').unop
  have hv : Stacks.AffineAlgebraEquivalence.pushforwardAlgebraMap v.hom = m :=
    congrArg (Stacks.AffineAlgebraEquivalence.IsQuasicoherentAlgebra X).ι.map (FF.map_preimage m')
  refine ⟨v.hom.left, Over.w v.hom, fun U e ↦ ?_⟩
  have h := Stacks.AffineAlgebraEquivalence.pushforwardAlgebraMap_app v.hom U e
  rw [hv] at h
  exact h.symm

end AlgebraicGeometry
