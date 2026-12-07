/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.DerivedTensorHom.InverseImageBaseChangeSquare
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.DerivedTensorHom.ShiftedConstantTensor
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.ProperProjectionFormula.TorsionProjectionFormula
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.DerivedLowerShriek.CompositionIsoUnbounded
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.DerivedLowerShriek.ProperBaseChangeUnbounded
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.DerivedLowerShriek.TorsionProjectionFormula

/-!
# SGA 4, Exposé XVII, 5.4: the Künneth arrow

In a commutative square of schemes, with sides `f : X → S`, `g : Y → S`, `p : W → X` and
`q : W → Y`, there is a natural arrow

`Rf_* E ⊗ Rg_* K ⟶ Rg_* Rq_* (p^* E ⊗ q^* K)`.

It is obtained by adjunction from `f^* Rf_* E → E` and `g^* Rg_* K → K`. We define it
(`kunnethArrow`), and the variant with a base change on each side (`relativeKunnethArrow`, SGA's
5.4.1.4). We prove that they are isomorphisms when `f` and `g` are proper, the squares are
cartesian and the coefficients are torsion. Through compactifications this gives SGA's 5.4.2.2 and
5.4.3 (`isIso_lowerShriekKunnethArrow`).
-/

universe u

open CategoryTheory Limits AlgebraicGeometry Stacks.EtaleCohomology
open scoped CategoryTheory.Prod

namespace SGA.SGA4.ExposeXVII

/-! ### The formal part -/

section Formal

variable {DS DX DY DW : Type*} [Category* DS] [Category* DX] [Category* DY] [Category* DW]
  (TS : DS × DS ⥤ DS) (TY : DY × DY ⥤ DY) (TW : DW × DW ⥤ DW)
  {fL : DS ⥤ DX} {fR : DX ⥤ DS} (adjf : fL ⊣ fR) {gL : DS ⥤ DY} {gR : DY ⥤ DS} (adjg : gL ⊣ gR)
  {qL : DY ⥤ DW} {qR : DW ⥤ DY} (adjq : qL ⊣ qR) (pL : DX ⥤ DW)
  (μg : TS ⋙ gL ⟶ gL.prod gL ⋙ TY) (μq : TY ⋙ qL ⟶ qL.prod qL ⋙ TW)
  (σ : gL ⋙ qL ≅ fL ⋙ pL)

/-- The arrow `q^* g^* f_* E → p^* E` of a commutative square. -/
def squareCounit (E : DX) : qL.obj (gL.obj (fR.obj E)) ⟶ pL.obj E :=
  σ.hom.app (fR.obj E) ≫ pL.map (adjf.counit.app E)

/-- The Künneth arrow `f_* E ⊗ g_* K ⟶ g_* q_* (p^* E ⊗ q^* K)` of a square, for inverse images
which commute with tensor products. It corresponds by adjunction to
`q^* g^* (f_* E ⊗ g_* K) ≅ q^* g^* f_* E ⊗ q^* g^* g_* K ⟶ p^* E ⊗ q^* K`. -/
def formalKunnethArrow (E : DX) (K : DY) :
    TS.obj (fR.obj E, gR.obj K) ⟶ gR.obj (qR.obj (TW.obj (pL.obj E, qL.obj K))) :=
  adjg.homEquiv _ _ (adjq.homEquiv _ _ (qL.map (μg.app (fR.obj E, gR.obj K)) ≫
    μq.app (gL.obj (fR.obj E), gL.obj (gR.obj K)) ≫
      TW.map (squareCounit adjf pL σ E ×ₘ qL.map (adjg.counit.app K))))

/-- The projection arrow `A ⊗ g_* K ⟶ g_* (g^* A ⊗ K)`. -/
def projectionArrow (A : DS) (K : DY) :
    TS.obj (A, gR.obj K) ⟶ gR.obj (TY.obj (gL.obj A, K)) :=
  adjg.homEquiv _ _ (μg.app (A, gR.obj K) ≫ TY.map (𝟙 (gL.obj A) ×ₘ adjg.counit.app K))

/-- The Künneth arrow is the projection arrow of `g`, then the base change arrow
`g^* f_* E → q_* p^* E`, then the projection arrow of `q`. -/
theorem formalKunnethArrow_eq (E : DX) (K : DY) :
    formalKunnethArrow TS TY TW adjf adjg adjq pL μg μq σ E K =
      projectionArrow TS TY adjg μg (fR.obj E) K ≫
        gR.map (TY.map (adjq.homEquiv _ _ (squareCounit adjf pL σ E) ×ₘ 𝟙 K) ≫
          adjunctionTensorMap adjq TY TW μq (pL.obj E) K) := by
  unfold formalKunnethArrow projectionArrow adjunctionTensorMap
  rw [← Adjunction.homEquiv_naturality_right]
  congr 1
  rw [Adjunction.homEquiv_naturality_left, Category.assoc]
  congr 1
  rw [← Adjunction.homEquiv_naturality_left, ← Adjunction.homEquiv_naturality_left]
  congr 1
  have h1 := μq.naturality (adjq.homEquiv _ _ (squareCounit adjf pL σ E) ×ₘ 𝟙 K)
  have h2 := μq.naturality (𝟙 (gL.obj (fR.obj E)) ×ₘ adjg.counit.app K)
  simp only [Functor.comp_map, Functor.prod_map, Functor.comp_obj, Functor.prod_obj] at h1 h2
  rw [reassoc_of% h1, reassoc_of% h2, ← TW.map_comp, ← TW.map_comp]
  congr 2
  ext
  · refine Eq.trans ?_ ((congrArg (· ≫ _) (qL.map_id _)).trans (Category.id_comp _)).symm
    exact ((adjq.homEquiv_counit (g := adjq.homEquiv _ _ (squareCounit adjf pL σ E))).symm.trans
      (Equiv.symm_apply_apply _ _)).symm
  · simp

/-- The Künneth arrow is an isomorphism if its three factors are. -/
theorem isIso_formalKunnethArrow (E : DX) (K : DY)
    (h₁ : IsIso (projectionArrow TS TY adjg μg (fR.obj E) K))
    (h₂ : IsIso (adjq.homEquiv _ _ (squareCounit adjf pL σ E)))
    (h₃ : IsIso (adjunctionTensorMap adjq TY TW μq (pL.obj E) K)) :
    IsIso (formalKunnethArrow TS TY TW adjf adjg adjq pL μg μq σ E K) := by
  rw [formalKunnethArrow_eq]
  have : IsIso (adjq.homEquiv _ _ (squareCounit adjf pL σ E) ×ₘ 𝟙 K) :=
    (isIso_prod_iff (C := DY) (D := DY)).2 ⟨h₂, inferInstance⟩
  infer_instance

/-- The projection arrow in one order is an isomorphism if it is one in the other order. -/
theorem isIso_projectionArrow (βS : ∀ A B : DS, TS.obj (A, B) ≅ TS.obj (B, A))
    (βY : ∀ A B : DY, TY.obj (A, B) ≅ TY.obj (B, A))
    (hβY : ∀ (A : DY) {B B' : DY} (b : B ⟶ B'),
      TY.map (𝟙 A ×ₘ b) ≫ (βY A B').hom = (βY A B).hom ≫ TY.map (b ×ₘ 𝟙 A))
    (hμ : ∀ A B : DS, gL.map (βS A B).hom ≫ μg.app (B, A) =
      μg.app (A, B) ≫ (βY (gL.obj A) (gL.obj B)).hom)
    (A : DS) (K : DY) (h : IsIso (adjunctionTensorMap adjg TS TY μg K A)) :
    IsIso (projectionArrow TS TY adjg μg A K) := by
  have e : projectionArrow TS TY adjg μg A K ≫ gR.map (βY _ _).hom =
      (βS A (gR.obj K)).hom ≫ adjunctionTensorMap adjg TS TY μg K A := by
    unfold projectionArrow adjunctionTensorMap
    rw [← Adjunction.homEquiv_naturality_right, ← Adjunction.homEquiv_naturality_left,
      Category.assoc, hβY, reassoc_of% (hμ A (gR.obj K))]
  have : projectionArrow TS TY adjg μg A K = ((βS A (gR.obj K)).hom ≫
      adjunctionTensorMap adjg TS TY μg K A) ≫ inv (gR.map (βY _ _).hom) := by
    rw [← e, Category.assoc, IsIso.hom_inv_id, Category.comp_id]
  rw [this]
  infer_instance

end Formal

/-! ### Étale sheaves -/

attribute [local instance] HasDerivedCategory.standard

section Etale

variable (Λ : Type) [CommRing Λ]

/-- XVII.5.4.1.4: the Künneth arrow `Rf_* E ⊗ Rg_* K ⟶ Rg_* Rq_* (p^* E ⊗ q^* K)` of a commutative
square of schemes, in `D(S, Λ)`.

Differences with SGA. The ring `Λ` is constant and commutative. The complexes may be unbounded. Here
`X`, `Y` and `S` have the same base `S`; see `relativeKunnethArrow` for the general case. The target
is written `Rg_* Rq_*`, not `R(g ∘ q)_*`. SGA builds the arrow with resolutions; we build it by
adjunction, from `f^* Rf_* E → E` and `g^* Rg_* K → K`. -/
noncomputable def kunnethArrow {S X Y W : Scheme.{u}} (f : X ⟶ S) (g : Y ⟶ S) (p : W ⟶ X)
    (q : W ⟶ Y) (w : p ≫ f = q ≫ g) (E : DerivedCategory (EtaleModules.{u, 0} Λ X))
    (K : DerivedCategory (EtaleModules.{u, 0} Λ Y)) :
    ((etaleDerivedTensor.{u, 0} Λ S).obj
        ((etaleModuleDerivedDirectImageUnbounded.{u, 0} Λ f).obj E)).obj
        ((etaleModuleDerivedDirectImageUnbounded.{u, 0} Λ g).obj K) ⟶
      (etaleModuleDerivedDirectImageUnbounded.{u, 0} Λ g).obj
        ((etaleModuleDerivedDirectImageUnbounded.{u, 0} Λ q).obj
          (((etaleDerivedTensor.{u, 0} Λ W).obj
            ((etaleModuleDerivedInverseImage.{u, 0} Λ p).obj E)).obj
            ((etaleModuleDerivedInverseImage.{u, 0} Λ q).obj K))) :=
  formalKunnethArrow (Functor.uncurry.obj (etaleDerivedTensor.{u, 0} Λ S))
    (Functor.uncurry.obj (etaleDerivedTensor.{u, 0} Λ Y))
    (Functor.uncurry.obj (etaleDerivedTensor.{u, 0} Λ W))
    (etaleModuleDerivedInverseImageAdj.{u, 0} Λ f) (etaleModuleDerivedInverseImageAdj.{u, 0} Λ g)
    (etaleModuleDerivedInverseImageAdj.{u, 0} Λ q) (etaleModuleDerivedInverseImage.{u, 0} Λ p)
    (etaleDerivedInverseImageTensorIso.{u, 0} Λ g).hom
    (etaleDerivedInverseImageTensorIso.{u, 0} Λ q).hom
    (etaleModuleDerivedInverseImageSquareIso Λ f g q p w) E K

/-- The projection arrow `A ⊗ Rg_* K ⟶ Rg_* (g^* A ⊗ K)` is an isomorphism for `g` proper and
torsion coefficients. This is XVII.5.2.9 for proper morphisms, with the factors in the other
order. -/
theorem isIso_projectionArrow_of_isProper (hΛ : IsAddTorsion Λ) {Y S : Scheme.{u}}
    (g : Y ⟶ S) [IsProper g] (A : DerivedCategory (EtaleModules.{u, 0} Λ S))
    (K : DerivedCategory (EtaleModules.{u, 0} Λ Y)) :
    IsIso (projectionArrow (Functor.uncurry.obj (etaleDerivedTensor.{u, 0} Λ S))
      (Functor.uncurry.obj (etaleDerivedTensor.{u, 0} Λ Y))
      (etaleModuleDerivedInverseImageAdj.{u, 0} Λ g)
      (etaleDerivedInverseImageTensorIso.{u, 0} Λ g).hom A K) :=
  isIso_projectionArrow _ _ _ _ (fun A B => etaleDerivedTensorBraidingIso.{u, 0} Λ S A B)
    (fun A B => etaleDerivedTensorBraidingIso.{u, 0} Λ Y A B)
    (fun A _ _ b => by simpa using etaleDerivedTensorBraidingIso_naturality Λ Y A b)
    (fun A B => etaleDerivedInverseImageTensorIso_braiding Λ g A B) A K
    (isIso_etalePushforwardProjectionMap_of_isProper Λ hΛ g K A)

/-- XVII.5.4.3 for proper morphisms with the same base: if `f` and `g` are proper, the square is
cartesian and `Λ` is a torsion ring, then the Künneth arrow is an isomorphism. -/
theorem isIso_kunnethArrow (hΛ : IsAddTorsion Λ) {S X Y W : Scheme.{u}} (f : X ⟶ S)
    (g : Y ⟶ S) (p : W ⟶ X) (q : W ⟶ Y) (sq : IsPullback p q f g) [IsProper f] [IsProper g]
    (E : DerivedCategory (EtaleModules.{u, 0} Λ X))
    (K : DerivedCategory (EtaleModules.{u, 0} Λ Y)) :
    IsIso (kunnethArrow Λ f g p q sq.w E K) := by
  have : IsProper q := MorphismProperty.of_isPullback sq ‹_›
  refine isIso_formalKunnethArrow _ _ _ _ _ _ _ _ _ _ E K
    (isIso_projectionArrow_of_isProper Λ hΛ g _ K) ?_
    (isIso_etalePushforwardProjectionMap_of_isProper Λ hΛ q _ K)
  have h := isIso_etaleModuleDerivedSquareBaseChange_of_isProper Λ f g q p hΛ sq E
  rw [etaleModuleDerivedSquareBaseChange, Stacks.CategoryTheory.BaseChange.map_eq] at h
  simpa [squareCounit] using h

/-- XVII.5.4.1.4: the Künneth arrow
`p^* Rf_* E ⊗ q^* Rg_* K ⟶ Rg₁_* Rb_* (a^* p₁^* E ⊗ b^* q₁^* K)` of a diagram

`W₁ --p₁--> X'`, `W₂ --q₁--> Y'`, `Z' --a--> W₁`, `Z' --b--> W₂`,
`W₁ --f₁--> Z --p--> X`, `W₂ --g₁--> Z --q--> Y`, `f : X' → X`, `g : Y' → Y`.

It is the base change arrow in each factor, followed by the Künneth arrow of the square
`(a, b, f₁, g₁)`. In SGA's diagram 5.4.1.1 we have `h = g₁ ∘ b`, `p' = p₁ ∘ a` and `q' = q₁ ∘ b`;
the schemes `W₁` and `W₂` stand for `X' ×_X Z` and `Y' ×_Y Z`.

The other differences with SGA are those of `kunnethArrow`. -/
noncomputable def relativeKunnethArrow {X Y Z X' Y' W₁ W₂ Z' : Scheme.{u}} {f : X' ⟶ X}
    {g : Y' ⟶ Y} {p : Z ⟶ X} {q : Z ⟶ Y} {p₁ : W₁ ⟶ X'} {f₁ : W₁ ⟶ Z} {q₁ : W₂ ⟶ Y'} {g₁ : W₂ ⟶ Z}
    {a : Z' ⟶ W₁} {b : Z' ⟶ W₂} (hX : p₁ ≫ f = f₁ ≫ p) (hY : q₁ ≫ g = g₁ ≫ q)
    (hZ : a ≫ f₁ = b ≫ g₁) (E : DerivedCategory (EtaleModules.{u, 0} Λ X'))
    (K : DerivedCategory (EtaleModules.{u, 0} Λ Y')) :
    ((etaleDerivedTensor.{u, 0} Λ Z).obj
        ((etaleModuleDerivedInverseImage.{u, 0} Λ p).obj
          ((etaleModuleDerivedDirectImageUnbounded.{u, 0} Λ f).obj E))).obj
        ((etaleModuleDerivedInverseImage.{u, 0} Λ q).obj
          ((etaleModuleDerivedDirectImageUnbounded.{u, 0} Λ g).obj K)) ⟶
      (etaleModuleDerivedDirectImageUnbounded.{u, 0} Λ g₁).obj
        ((etaleModuleDerivedDirectImageUnbounded.{u, 0} Λ b).obj
          (((etaleDerivedTensor.{u, 0} Λ Z').obj
            ((etaleModuleDerivedInverseImage.{u, 0} Λ a).obj
              ((etaleModuleDerivedInverseImage.{u, 0} Λ p₁).obj E))).obj
            ((etaleModuleDerivedInverseImage.{u, 0} Λ b).obj
              ((etaleModuleDerivedInverseImage.{u, 0} Λ q₁).obj K)))) :=
  ((etaleDerivedTensor.{u, 0} Λ Z).map
      (etaleModuleDerivedSquareBaseChange Λ f p f₁ p₁ hX E)).app _ ≫
    ((etaleDerivedTensor.{u, 0} Λ Z).obj _).map
      (etaleModuleDerivedSquareBaseChange Λ g q g₁ q₁ hY K) ≫
    kunnethArrow Λ f₁ g₁ a b hZ _ _

/-- XVII.5.4.3 for proper morphisms. Let `f : X' → X` and `g : Y' → Y` be proper, let
`Z → X`, `Z → Y` be any two morphisms, `W₁ = X' ×_X Z`, `W₂ = Y' ×_Y Z` and `Z' = W₁ ×_Z W₂`. If `Λ`
is a torsion ring, then the Künneth arrow is an isomorphism.

In SGA, `Z = X ×_S Y` and `Z' = X' ×_S Y'`. Then `Z' = W₁ ×_Z W₂`, so SGA's case is contained in
this one. The other differences with SGA are those of `kunnethArrow`. -/
theorem isIso_relativeKunnethArrow (hΛ : IsAddTorsion Λ) {X Y Z X' Y' W₁ W₂ Z' : Scheme.{u}}
    {f : X' ⟶ X} {g : Y' ⟶ Y} {p : Z ⟶ X} {q : Z ⟶ Y} {p₁ : W₁ ⟶ X'} {f₁ : W₁ ⟶ Z} {q₁ : W₂ ⟶ Y'}
    {g₁ : W₂ ⟶ Z} {a : Z' ⟶ W₁} {b : Z' ⟶ W₂} (hX : IsPullback p₁ f₁ f p)
    (hY : IsPullback q₁ g₁ g q) (hZ : IsPullback a b f₁ g₁) [IsProper f] [IsProper g]
    (E : DerivedCategory (EtaleModules.{u, 0} Λ X'))
    (K : DerivedCategory (EtaleModules.{u, 0} Λ Y')) :
    IsIso (relativeKunnethArrow Λ hX.w hY.w hZ.w E K) := by
  have : IsProper f₁ := MorphismProperty.of_isPullback hX ‹_›
  have : IsProper g₁ := MorphismProperty.of_isPullback hY ‹_›
  have := isIso_etaleModuleDerivedSquareBaseChange_of_isProper Λ f p f₁ p₁ hΛ hX E
  have := isIso_etaleModuleDerivedSquareBaseChange_of_isProper Λ g q g₁ q₁ hΛ hY K
  have := isIso_kunnethArrow Λ hΛ f₁ g₁ a b hZ
    ((etaleModuleDerivedInverseImage.{u, 0} Λ p₁).obj E)
    ((etaleModuleDerivedInverseImage.{u, 0} Λ q₁).obj K)
  unfold relativeKunnethArrow
  infer_instance

/-- XVII.5.4.2, the Künneth arrow for `Rf_!`. Let `f : X' → X` and `g : Y' → Y` have
compactifications `X' ⊂ X̄' → X` and `Y' ⊂ Ȳ' → Y`, with open immersions `j₁`, `j₂` and proper maps
`f̄`, `ḡ`. For any `Z → X` and `Z → Y` put `W₁ = X̄' ×_X Z`, `W₂ = Ȳ' ×_Y Z` and `Z̄' = W₁ ×_Z W₂`.
The arrow is

`p^* Rf_! E ⊗ q^* Rg_! K ⟶ Rg₁_* Rb_* (a^* p₁^* j₁_! E ⊗ b^* q₁^* j₂_! K)`,

the Künneth arrow of `j₁_! E` and `j₂_! K`. SGA continues with the isomorphism 5.4.2.1 between
`a^* p₁^* j₁_! E ⊗ b^* q₁^* j₂_! K` and the extension by zero of `p'^* E ⊗ q'^* K`; that one is
`nonempty_kunnethIso` for `j₁` and `j₂`. The other differences are those of `kunnethArrow`. -/
noncomputable def lowerShriekKunnethArrow {X Y Z X' Y' W₁ W₂ Z' : Scheme.{u}} {f : X' ⟶ X}
    {g : Y' ⟶ Y} (jf : CompactificationOf (Over.mk f)) (jg : CompactificationOf (Over.mk g))
    {p : Z ⟶ X} {q : Z ⟶ Y} {p₁ : W₁ ⟶ jf.space} {f₁ : W₁ ⟶ Z} {q₁ : W₂ ⟶ jg.space} {g₁ : W₂ ⟶ Z}
    {a : Z' ⟶ W₁} {b : Z' ⟶ W₂} (hX : p₁ ≫ jf.toBase = f₁ ≫ p) (hY : q₁ ≫ jg.toBase = g₁ ≫ q)
    (hZ : a ≫ f₁ = b ≫ g₁) (E : DerivedCategory (EtaleModules.{u, 0} Λ X'))
    (K : DerivedCategory (EtaleModules.{u, 0} Λ Y')) :
    ((etaleDerivedTensor.{u, 0} Λ Z).obj
        ((etaleModuleDerivedInverseImage.{u, 0} Λ p).obj
          ((derivedLowerShriekUnbounded.{u, 0} f jf Λ).obj E))).obj
        ((etaleModuleDerivedInverseImage.{u, 0} Λ q).obj
          ((derivedLowerShriekUnbounded.{u, 0} g jg Λ).obj K)) ⟶
      (etaleModuleDerivedDirectImageUnbounded.{u, 0} Λ g₁).obj
        ((etaleModuleDerivedDirectImageUnbounded.{u, 0} Λ b).obj
          (((etaleDerivedTensor.{u, 0} Λ Z').obj
            ((etaleModuleDerivedInverseImage.{u, 0} Λ a).obj
              ((etaleModuleDerivedInverseImage.{u, 0} Λ p₁).obj
                ((etaleModuleDerivedExtensionByZeroUnbounded.{u, 0} Λ jf.immersion).obj E)))).obj
            ((etaleModuleDerivedInverseImage.{u, 0} Λ b).obj
              ((etaleModuleDerivedInverseImage.{u, 0} Λ q₁).obj
                ((etaleModuleDerivedExtensionByZeroUnbounded.{u, 0} Λ jg.immersion).obj K))))) :=
  relativeKunnethArrow Λ hX hY hZ _ _

/-- XVII.5.4.3: the Künneth arrow for `Rf_!` is an isomorphism, for a torsion ring `Λ` and cartesian
squares. The differences with SGA are those of `lowerShriekKunnethArrow`. -/
theorem isIso_lowerShriekKunnethArrow (hΛ : IsAddTorsion Λ)
    {X Y Z X' Y' W₁ W₂ Z' : Scheme.{u}} {f : X' ⟶ X}
    {g : Y' ⟶ Y} (jf : CompactificationOf (Over.mk f)) (jg : CompactificationOf (Over.mk g))
    {p : Z ⟶ X} {q : Z ⟶ Y} {p₁ : W₁ ⟶ jf.space} {f₁ : W₁ ⟶ Z} {q₁ : W₂ ⟶ jg.space} {g₁ : W₂ ⟶ Z}
    {a : Z' ⟶ W₁} {b : Z' ⟶ W₂} (hX : IsPullback p₁ f₁ jf.toBase p)
    (hY : IsPullback q₁ g₁ jg.toBase q) (hZ : IsPullback a b f₁ g₁)
    (E : DerivedCategory (EtaleModules.{u, 0} Λ X'))
    (K : DerivedCategory (EtaleModules.{u, 0} Λ Y')) :
    IsIso (lowerShriekKunnethArrow Λ jf jg hX.w hY.w hZ.w E K) :=
  isIso_relativeKunnethArrow Λ hΛ hX hY hZ _ _

end Etale

end SGA.SGA4.ExposeXVII
