/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeIX.EtaleCoveringsClosedFibreProper
import SGA.SGA1.ExposeX.SpecializationSurjective

/-!
# X.2.1–X.2.4 for every proper morphism

SGA proves X.2.1–X.2.4 from IX.1.10 (Grothendieck's existence theorem). This repo proved them
for `X` projective over the base, and for every proper `X` with IX.1.10 as a hypothesis
(`CompleteLocalBaseStatement`, `ExposeIX.EtaleCoveringsOfClosedFibreStatement`). IX.1.10 is now
proved for every proper `X` (`ExposeIX.etaleCoveringsOfClosedFibreStatement`, from the Stacks
Project in Lean, Tag 0A48), so the conditional theorems become unconditional; this file records
them under their SGA numbers.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry MorphismProperty PreGaloisCategory IsLocalRing

namespace SGA.SGA1.ExposeX

/-- X.2.1, in the form IX.1.10: for `X` proper over a complete noetherian local ring `A`,
`X' ↦ X' ×_X X₀` is an equivalence from the étale coverings of `X` to those of the closed fibre
`X₀`. -/
theorem completeLocalBaseStatement : CompleteLocalBaseStatement.{u} :=
  completeLocalBaseStatement_iff.mpr ExposeIX.etaleCoveringsOfClosedFibreStatement

/-- X.2.1, on fundamental groups: for `X` proper over a complete noetherian local ring `A` with
closed fibre `X₀`, the map `π₁(X₀) → π₁(X)` induced by the inclusion is bijective, for every
geometric point of `X₀`. -/
theorem bijective_map_closedFibreInclusion (A : Type u) [CommRing A] [IsLocalRing A]
    [IsNoetherianRing A] [IsAdicComplete (IsLocalRing.maximalIdeal A) A] {X : Scheme.{u}}
    (f : X ⟶ Spec (.of A)) [IsProper f] (Ω : Type u) [Field Ω]
    (t : Spec (.of Ω) ⟶ pullback f (Spec.map
      (CommRingCat.ofHom (algebraMap A (IsLocalRing.ResidueField A))))) :
    Function.Bijective (ExposeV.etaleFundamentalGroup.map Ω (closedFibreInclusion A f) t) :=
  bijective_map_of_completeLocal completeLocalBaseStatement A f Ω t

/-- X.2.1, for fibre functors: for `X` proper over a complete noetherian local ring `A` with closed
fibre `X₀`, and fibre functors `F` on the étale coverings of `X` and `F₀` on those of `X₀`
identified along the restriction functor, the induced map of automorphism groups is bijective. -/
theorem bijective_autWhiskerLeft_closedFibreInclusion (A : Type u) [CommRing A] [IsLocalRing A]
    [IsNoetherianRing A] [IsAdicComplete (IsLocalRing.maximalIdeal A) A] {X : Scheme.{u}}
    (f : X ⟶ Spec (.of A)) [IsProper f] {F : FEt X ⥤ FintypeCat.{u}}
    {F₀ : FEt (pullback f (Spec.map (CommRingCat.ofHom
      (algebraMap A (IsLocalRing.ResidueField A))))) ⥤ FintypeCat.{u}}
    [FiberFunctor F] [FiberFunctor F₀] (e : FEt.pullback (closedFibreInclusion A f) ⋙ F₀ ≅ F) :
    Function.Bijective (autWhiskerLeft _ e) :=
  bijective_autWhiskerLeft_of_completeLocal completeLocalBaseStatement A f e

section CompleteLocal

variable (R : Type u) [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
  [IsAdicComplete (maximalIdeal R) R] {X : Scheme.{u}} (f : X ⟶ Spec (.of R)) [IsProper f]

/-- X.2.2: for `f : X ⟶ Spec R` proper over a complete noetherian local ring, with geometrically
connected closed fibre, the sequence `π₁(X̄₀) → π₁(X) → π₁(Spec R) = 1` is exact on the left and in
the middle: `π₁(X̄₀) → π₁(X)` is injective and its image is the kernel of the map to `π₁` of the
base (stated for an arbitrary fibre functor `F''` on the geometric closed fibre `X̄₀`). -/
theorem exactSequence_of_completeLocal_of_isProper
    (hg : GeometricallyConnected (f.fiberToSpecResidueField (closedPoint R)))
    (F'' : MorphismProperty.Over ExposeV.finiteEtaleHom ⊤ (ExposeIX.geometricFiber f (closedPoint R)) ⥤
      FintypeCat.{u})
    [FiberFunctor F'']
    [FiberFunctor (MorphismProperty.Over.pullback ExposeV.finiteEtaleHom ⊤
      (ExposeIX.geometricFiberι f (closedPoint R)) ⋙ F'')]
    [FiberFunctor (MorphismProperty.Over.pullback ExposeV.finiteEtaleHom ⊤ f ⋙
      MorphismProperty.Over.pullback ExposeV.finiteEtaleHom ⊤ (ExposeIX.geometricFiberι f (closedPoint R)) ⋙
        F'')] :
    Function.Injective
        (ExposeIX.autMap (MorphismProperty.Over.pullback ExposeV.finiteEtaleHom ⊤
          (ExposeIX.geometricFiberι f (closedPoint R))) F'') ∧
      (ExposeIX.autMap (MorphismProperty.Over.pullback ExposeV.finiteEtaleHom ⊤
          (ExposeIX.geometricFiberι f (closedPoint R))) F'').range =
        (ExposeIX.autMap (MorphismProperty.Over.pullback ExposeV.finiteEtaleHom ⊤ f)
          (MorphismProperty.Over.pullback ExposeV.finiteEtaleHom ⊤
            (ExposeIX.geometricFiberι f (closedPoint R)) ⋙ F'')).ker :=
  ExposeIX.exactSequence_of_completeLocal_of_statement R f
    ExposeIX.etaleCoveringsOfClosedFibreStatement hg F''

end CompleteLocal

/-- X.2.4: for `f : X ⟶ Y` proper and separable with geometrically connected fibres over a locally
noetherian `Y`, and a specialization `y₁ ⤳ y₀` with geometric points over them and over their
geometric fibres, there is a continuous surjective homomorphism `π₁(X̄₁) → π₁(X̄₀)` (the
specialization homomorphism). -/
theorem specializationSurjectiveStatement : SpecializationSurjectiveStatement.{u} :=
  specializationSurjectiveStatement_of_etaleCoveringsOfClosedFibreStatement
    ExposeIX.etaleCoveringsOfClosedFibreStatement

end SGA.SGA1.ExposeX
