/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.UniverseChange.Small
import SGA.SGA1.ExposeV.FundamentalGroupBasePoint
import SGA.SGA1.ExposeV.FundamentalGroupFunctoriality
import SGA.SGA1.ExposeV.GaloisEquivalence

/-!
# SGA 1, Exposé V: the fundamental group does not depend on the universe

Let `X' : Scheme.{max u v}` be a copy of a scheme `X : Scheme.{u}` in a larger universe
(`Scheme.UniverseIso`).

* `upFEt`: the functor from étale coverings of `X` to étale coverings of `Scheme.up X`; it is an
  equivalence (`isEquivalence_upFEt`);
* `nonempty_etaleFundamentalGroup_universeIso`: if `X` is connected, `π₁(X)` and `π₁(X')` are
  isomorphic as topological groups, at any geometric points.

SGA 1 does not discuss this. It is used to pass from theorems in universe `0` to all universes.
-/

universe u v

open CategoryTheory Limits AlgebraicGeometry AlgebraicGeometry.Scheme PreGaloisCategory

namespace SGA.SGA1.ExposeV

section Functor

variable (X : Scheme.{u})

variable {X} in
private lemma isFinite_up (V : FEt X) : IsFinite (upFunctor.{u, v}.map V.hom) :=
  have : IsFinite V.hom := V.prop.1
  isFinite_of_universeIso (upIso.{u, v} V.left) (upIso.{u, v} X) rfl

variable {X} in
private lemma etale_up (V : FEt X) : Etale (upFunctor.{u, v}.map V.hom) :=
  have : Etale V.hom := V.prop.2
  etale_of_universeIso (upIso.{u, v} V.left) (upIso.{u, v} X) rfl

/-- The functor from étale coverings of `X` to étale coverings of the copy of `X` in a larger
universe. -/
noncomputable def upFEt : FEt X ⥤ FEt (up.{u, v} X) where
  obj V := MorphismProperty.Over.mk ⊤ (upFunctor.{u, v}.map V.hom)
    ⟨isFinite_up V, etale_up V⟩
  map {V W} φ := MorphismProperty.Over.homMk (upFunctor.{u, v}.map φ.left)
    ((upFunctor.{u, v}.map_comp _ _).symm.trans
      (congrArg (fun g ↦ upFunctor.{u, v}.map g) (MorphismProperty.Over.w φ)))
  map_id V := by
    ext1
    exact upFunctor.{u, v}.map_id V.left
  map_comp φ ψ := by
    ext1
    exact upFunctor.{u, v}.map_comp φ.left ψ.left

lemma upFEt_map_left {V W : FEt X} (φ : V ⟶ W) :
    ((upFEt.{u, v} X).map φ).left = upFunctor.{u, v}.map φ.left := rfl

instance faithful_upFEt : (upFEt.{u, v} X).Faithful where
  map_injective {V W} φ ψ h := by
    ext1
    have h' : ((upFEt.{u, v} X).map φ).left = ((upFEt.{u, v} X).map ψ).left :=
      congrArg (fun g ↦ g.left) h
    rw [upFEt_map_left, upFEt_map_left] at h'
    exact upFunctor.{u, v}.map_injective h'

instance full_upFEt : (upFEt.{u, v} X).Full where
  map_surjective {V W} g := by
    let l : V.left ⟶ W.left := upFunctor.{u, v}.preimage g.left
    have hl : upFunctor.{u, v}.map l = g.left := upFunctor.{u, v}.map_preimage _
    have hw : l ≫ W.hom = V.hom := by
      apply upFunctor.{u, v}.map_injective
      rw [Functor.map_comp, hl]
      exact MorphismProperty.Over.w g
    refine ⟨MorphismProperty.Over.homMk l hw, ?_⟩
    ext1
    rw [upFEt_map_left]
    exact hl

/-- Every étale covering of the copy of `X` comes from an étale covering of `X`. -/
instance essSurj_upFEt : (upFEt.{u, v} X).EssSurj where
  mem_essImage V' := by
    have hf : IsFinite V'.hom := V'.prop.1
    have he : Etale V'.hom := V'.prop.2
    have hX : IsSmall.{u} (up.{u, v} X) := (upIso.{u, v} X).isSmall
    have hV : IsSmall.{u} V'.left := IsSmall.of_locallyOfFiniteType V'.hom hX
    obtain ⟨W, ⟨ε⟩⟩ := hV.exists_universeIso
    let q : W ⟶ X := (ε.homEquiv (upIso.{u, v} X)).symm V'.hom
    have hq : ε.homEquiv (upIso.{u, v} X) q = V'.hom := Equiv.apply_symm_apply _ _
    have hq' : Scheme.UniverseIso.homEquiv ε.symm ((upIso.{u, v} X).symm) V'.hom = q := rfl
    have : IsFinite q := isFinite_of_universeIso ε.symm ((upIso.{u, v} X).symm) hq'
    have : Etale q := etale_of_universeIso ε.symm ((upIso.{u, v} X).symm) hq'
    let W' : FEt X := MorphismProperty.Over.mk ⊤ q ⟨‹_›, ‹_›⟩
    let δ : (up.{u, v} W).UniverseIso V'.left :=
      AlgebraicGeometry.UniverseIso.trans (upIso.{u, v} W).symm ε
    refine ⟨W', ⟨MorphismProperty.Over.isoMk δ.toIso ?_⟩⟩
    change δ.toIso.hom ≫ V'.hom = (upIso.{u, v} W).homEquiv (upIso.{u, v} X) q
    apply Hom.universeHom_injective
    rw [Hom.universeHom_comp, Scheme.UniverseIso.universeHom_toIso_hom,
      Scheme.UniverseIso.universeHom_homEquiv]
    rw [Scheme.UniverseIso.homEquiv_eq_iff] at hq
    rw [hq]
    exact UniverseHom.comp_assoc _ _ _

instance isEquivalence_upFEt : (upFEt.{u, v} X).IsEquivalence where

end Functor

/-- The fundamental groups of a connected scheme and of its copy in a larger universe are
isomorphic, at any geometric points. -/
theorem nonempty_etaleFundamentalGroup_up (X : Scheme.{u}) [ConnectedSpace X] {Ω : Type u} [Field Ω]
    [IsSepClosed Ω] (x : Spec (.of Ω) ⟶ X) {Ω' : Type (max u v)} [Field Ω'] [IsSepClosed Ω']
    (x' : Spec (.of Ω') ⟶ up.{u, v} X) :
    Nonempty (etaleFundamentalGroup Ω x ≃ₜ* etaleFundamentalGroup Ω' x') := by
  have : ConnectedSpace (up.{u, v} X) :=
    (upIso.{u, v} X).homeo.surjective.connectedSpace (upIso.{u, v} X).homeo.continuous
  let E := (upFEt.{u, v} X).asEquivalence
  let G := FintypeCat.uSwitch.{u, max u v}
  have : FiberFunctor (upFEt.{u, v} X ⋙ FEt.fiber Ω' x') :=
    fiberFunctor_comp_of_equivalence E (FEt.fiber Ω' x')
  have : FiberFunctor (FEt.fiber Ω x ⋙ G) := FiberFunctor.comp_right _
  obtain ⟨φ⟩ := nonempty_iso_of_fiberFunctor (upFEt.{u, v} X ⋙ FEt.fiber Ω' x')
    (FEt.fiber Ω x ⋙ G)
  exact ⟨(autEquivAutWhiskerRight (FEt.fiber Ω x)
    FintypeCat.uSwitchEquivalence.{u, max u v}.fullyFaithfulFunctor).trans
      (autContinuousMulEquiv (upFEt.{u, v} X) φ).symm⟩

/-- The fundamental groups of two connected schemes which are isomorphic across universes are
isomorphic, at any geometric points. -/
theorem nonempty_etaleFundamentalGroup_universeIso {X : Scheme.{u}} {X' : Scheme.{max u v}}
    (e : X.UniverseIso X') [ConnectedSpace X] {Ω : Type u} [Field Ω]
    [IsSepClosed Ω] (x : Spec (.of Ω) ⟶ X) {Ω' : Type (max u v)} [Field Ω'] [IsSepClosed Ω']
    (x' : Spec (.of Ω') ⟶ X') :
    Nonempty (etaleFundamentalGroup Ω x ≃ₜ* etaleFundamentalGroup Ω' x') := by
  let δ : X' ≅ up.{u, v} X :=
    Scheme.UniverseIso.toIso (AlgebraicGeometry.UniverseIso.trans e.symm (upIso.{u, v} X))
  have : ConnectedSpace X' := e.homeo.surjective.connectedSpace e.homeo.continuous
  obtain ⟨E⟩ := nonempty_etaleFundamentalGroup_up.{u, v} X x (x' ≫ δ.hom)
  exact ⟨E.trans
    (autContinuousMulEquiv (FEt.pullback δ.hom) (FEt.pullbackFiberIso Ω' δ.hom x')).symm⟩

end SGA.SGA1.ExposeV
