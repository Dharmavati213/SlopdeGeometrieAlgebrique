/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeXII.RiemannHigherNormal
import SGA.SGA4.ExposeXI.GoodCoordinates

/-!
# SGA 4, Exposé XI, 4.3 (iii), for spaces in `Type 1`

`exists_finiteEtale_of_covering`: a finite covering of `X(ℂ)`, `X = Spec A`, comes from a finite étale `A`-algebra. This
is SGA 1 XII.5.1 (`SGA.SGA1.ExposeXII.riemannExistenceStatement`), with the covering space allowed to be in `Type 1`.
-/

open CategoryTheory Topology Set TopologicalSpace
open SGA.SGA1.ExposeXII CommAlgCat

namespace SGA.SGA4.ExposeXI

/-- The points of a `ℂ`-algebra, as a space in `Type 1`. -/
noncomputable abbrev An (A : Type) [CommRing A] [Algebra ℂ A] : TopCat.{1} := TopCat.of (ULift.{1} (Points ℂ A))

/-- The map on points given by a map of algebras. -/
noncomputable abbrev anMap {A B : Type} [CommRing A] [Algebra ℂ A] [CommRing B] [Algebra ℂ B] (φ : A →ₐ[ℂ] B) :
    An B ⟶ An A := upMap (Points.map φ) (Points.continuous_map φ)

/-- The structure map `Y(ℂ) → X(ℂ)` of an algebra. -/
noncomputable abbrev anProj (A B : Type) [CommRing A] [Algebra ℂ A] [CommRing B] [Algebra ℂ B] [Algebra A B]
    [IsScalarTower ℂ A B] : An B ⟶ An A := anMap (IsScalarTower.toAlgHom ℂ A B)

/-- A finite étale algebra, with its structure as a `ℂ`-algebra. -/
structure EtaleAlg (A : Type) [CommRing A] [Algebra ℂ A] where
  /-- The algebra. -/
  B : Type
  [commRing : CommRing B]
  [algebra : Algebra A B]
  [algebraC : Algebra ℂ B]
  [tower : IsScalarTower ℂ A B]
  [etale : Algebra.Etale A B]

attribute [instance] EtaleAlg.commRing EtaleAlg.algebra EtaleAlg.algebraC EtaleAlg.tower EtaleAlg.etale

/-- SGA 4 XI 4.3 (iii), affine case (SGA 1 XII.5.1): a finite covering of `X(ℂ)` comes from an étale `A`-algebra.
SGA's algebra is finite; here only étaleness is recorded, because it is all that is used. -/
theorem exists_etale_of_covering (A : Type) [CommRing A] [Algebra ℂ A] [Algebra.FiniteType ℂ A] {E : TopCat.{1}}
    (p : E ⟶ An A) (hp : IsCoveringMap p) (hfin : ∀ x, (p ⁻¹' {x}).Finite) :
    ∃ (B : EtaleAlg A) (e : An B.B ≅ E), e.hom ≫ p = anProj A B.B := by
  -- `E` is small
  have hsmall : Small.{0} E := by
    have h1 : ∀ x, Small.{0} {e : E // p e = x} := fun x => by
      have : Finite {e : E // p e = x} := (hfin x).to_subtype
      infer_instance
    have : Small.{0} (Σ x : An A, {e : E // p e = x}) := inferInstance
    exact (small_congr (Equiv.sigmaFiberEquiv (p : E → An A))).1 this
  let E₀ : Type := Shrink.{0} E
  let _ : TopologicalSpace E₀ := TopologicalSpace.induced (equivShrink.{0} E).symm inferInstance
  let s : E₀ ≃ₜ E :=
    { toEquiv := (equivShrink.{0} E).symm
      continuous_toFun := continuous_induced_dom
      continuous_invFun := continuous_induced_rng.2 (by
        have : ((equivShrink.{0} E).symm ∘ (equivShrink.{0} E).symm.invFun) = id := by
          funext x
          exact (equivShrink.{0} E).symm_apply_apply x
        rw [this]
        exact continuous_id) }
  let p₀ : E₀ → Points ℂ A := fun x => (p (s x)).down
  have hp₀ : IsCoveringMap p₀ := by
    have h1 : IsCoveringMap (Homeomorph.ulift ∘ (p ∘ s)) :=
      isCoveringMap_homeomorph_comp (fun x => ((hp x).comp_homeomorph s).to_isEvenlyCovered_preimage)
        Homeomorph.ulift
    exact h1
  have hfin₀ : ∀ x, (p₀ ⁻¹' {x}).Finite := fun x => by
    refine ((hfin ⟨x⟩).preimage s.injective.injOn).subset ?_
    intro e he
    exact ULift.ext _ _ he
  let X₀ : TopCat.FiniteCovering (TopCat.of (Points ℂ A)) :=
    ⟨Over.mk (TopCat.ofHom ⟨p₀, hp₀.continuous⟩), hp₀, hfin₀⟩
  have := riemannExistenceStatement A
  let S := ((pointsFunctor ℂ A).objPreimage X₀).unop
  let i : (pointsFunctor ℂ A).obj (Opposite.op S) ≅ X₀ := (pointsFunctor ℂ A).objObjPreimageIso X₀
  let _ : Algebra ℂ S := algebraOfFiniteEtale ℂ A S
  have : IsScalarTower ℂ A S := isScalarTower_of_finiteEtale ℂ A S
  let j : ((pointsFunctor ℂ A).obj (Opposite.op S)).obj ≅ X₀.obj :=
    (ObjectProperty.ι _).mapIso i
  let h₀ : Points ℂ S ≃ₜ E₀ := TopCat.homeoOfIso ((Over.forget _).mapIso j)
  have hh₀ : ∀ ψ, p₀ (h₀ ψ) = Points.proj A S ψ := fun ψ => congr($(Over.w j.hom) ψ)
  refine ⟨⟨S⟩, TopCat.isoOfHomeo (Homeomorph.ulift.trans (h₀.trans s)), ?_⟩
  exact ConcreteCategory.hom_ext _ _ fun ψ => ULift.ext _ _ (hh₀ ψ.down)

end SGA.SGA4.ExposeXI
