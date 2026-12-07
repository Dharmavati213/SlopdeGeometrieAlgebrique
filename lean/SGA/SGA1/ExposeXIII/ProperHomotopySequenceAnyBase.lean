/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeXIII.ProperHomotopySequence
import StacksFrontier.AlgebraicGeometry.FundamentalGroup.HomotopySequenceExactness

/-!
# SGA 1, Exposé XIII, 4.4, first part, over any base

Let `f : X ⟶ S` be proper, flat and of finite presentation, with geometrically connected and geometrically reduced fibres, and `S` connected. In
`ProperHomotopySequence`, `S` is locally noetherian. Here `S` is any connected scheme.

* `exists_covering_of_section`: an étale covering of `X` which has a section over one geometric fibre comes from `S` (Stacks 0C0J).
* `isExact_of_isProper_of_flat`: the sequence `π₁(X_s) → π₁(X) → π₁(S) → 1` is exact.
* `isProLExact_of_isProper_of_flat`: XIII 4.4, first part.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry PreGaloisCategory

-- See the comment in `SGA.Foundations.Etale.Functoriality`.
set_option backward.isDefEq.respectTransparency false

namespace SGA.SGA1.ExposeXIII

variable {X S : Scheme.{u}} (f : X ⟶ S) [IsProper f] [Flat f] [LocallyOfFinitePresentation f] [GeometricallyConnected f] [GeometricallyReduced f]

/-- A connected étale covering of `X` which has a section over one geometric fibre of `f` is the inverse image of an étale covering of `S`. -/
theorem exists_covering_of_section (Ω₀ : Type u) [Field Ω₀] [IsAlgClosed Ω₀] (s : Spec (.of Ω₀) ⟶ S) (Z : ExposeV.FEt X) [IsConnected Z]
    (σ : pullback f s ⟶ pullback Z.hom (pullback.fst f s)) (hσ : σ ≫ pullback.snd Z.hom (pullback.fst f s) = 𝟙 _) :
    ∃ Y : ExposeV.FEt S, Nonempty (Z ≅ (ExposeV.FEt.pullback f).obj Y) := by
  have hfp : FinitePresentation f := ⟨inferInstance, inferInstance, inferInstance⟩
  have : IsFinite Z.hom := Z.prop.1
  have : Etale Z.hom := Z.prop.2
  have : ConnectedSpace ((𝟭 Scheme.{u}).obj Z.left) := ExposeX.FEt.connectedSpace_of_isConnected Z
  have : ConnectedSpace ↥(pullback f s) := GeometricallyConnected.geometrically_connectedSpace (f := f) s _ _ (IsPullback.of_hasPullback f s)
  obtain ⟨z₀⟩ : Nonempty ↥(pullback f s) := inferInstance
  let z : GeometricPoint (pullback f s) := ⟨AlgebraicClosure ((pullback f s).residueField z₀), ExposeX.geometricPoint _ z₀⟩
  have hiso : IsIso (steinComparison f hfp Z.hom) := isIso_steinComparison_of_section f hfp Z.hom ⟨Ω₀, s⟩ z σ hσ
  let Y : ExposeV.FEt S := MorphismProperty.Over.mk ⊤ (steinImage f hfp Z.hom).hom (steinImage f hfp Z.hom).prop
  exact ⟨Y, ⟨MorphismProperty.Over.isoMk (asIso (steinComparison f hfp Z.hom)) (steinComparison_comp_snd f hfp Z.hom)⟩⟩

/-- X.1.4 over any connected base: let `f : X ⟶ S` be proper, flat and of finite presentation, with geometrically connected and geometrically reduced
fibres, and `S` connected. Then `π₁(X_s) → π₁(X) → π₁(S) → 1` is exact, for every geometric point `s` of `S` (with values in an algebraically closed field) and
every geometric point `a` of `X_s`. -/
theorem isExact_of_isProper_of_flat [ConnectedSpace S] (Ω₀ : Type u) [Field Ω₀] [IsAlgClosed Ω₀] (s : Spec (.of Ω₀) ⟶ S) (Ω : Type u) [Field Ω]
    [IsSepClosed Ω] (a : Spec (.of Ω) ⟶ pullback f s) :
    (FundamentalGroup.map f (a ≫ pullback.fst f s)).comp (FundamentalGroup.map (pullback.fst f s) a) = 1 ∧
      Function.Surjective (FundamentalGroup.map f (a ≫ pullback.fst f s)) ∧
      (FundamentalGroup.map (pullback.fst f s) a).range = (FundamentalGroup.map f (a ≫ pullback.fst f s)).ker := by
  have hcomp := FundamentalGroup.map_comp_map_fst_eq_one f s Ω a
  have hsurj : Function.Surjective (FundamentalGroup.map f (a ≫ pullback.fst f s)) := ExposeIX.surjective_etaleFundamentalGroup_map_of_isProper f Ω _
  refine ⟨hcomp, hsurj, le_antisymm ((MonoidHom.range_le_ker_iff _ _).mpr hcomp) ?_⟩
  have : ExposeIX.Submersive f := inferInstance
  have : ConnectedSpace X := ExposeIX.connectedSpace_of_submersive f
  have : ConnectedSpace ↥(pullback f s) := GeometricallyConnected.geometrically_connectedSpace (f := f) s _ _ (IsPullback.of_hasPullback f s)
  refine (ker_autHom_le_range_iff (ExposeV.FEt.pullback f) (fiberPullbackIso f _) (ExposeV.FEt.pullback (pullback.fst f s))
    (fiberPullbackIso _ a)).mpr fun Z _ ⟨t⟩ ↦ ?_
  let T : ExposeV.FEt (pullback f s) := MorphismProperty.Over.mk ⊤ (𝟙 _) (ExposeV.finiteEtaleHom.id_mem _)
  let τ : T ⟶ (ExposeV.FEt.pullback (pullback.fst f s)).obj Z := terminal.from T ≫ t
  have hτ : τ.left ≫ pullback.snd Z.hom (pullback.fst f s) = 𝟙 _ := MorphismProperty.Over.w τ
  obtain ⟨Y, ⟨e⟩⟩ := exists_covering_of_section f Ω₀ s Z τ.left hτ
  exact ⟨Y, e.hom, inferInstance⟩

/-- **XIII 4.4**, first part: let `f : X ⟶ S` be proper, flat and of finite presentation, with separable connected geometric fibres, and `S` connected. For
every set `L` of primes, every geometric point `s` of `S` (with values in an algebraically closed field) and every geometric point `a` of `X_s`, the sequence
`π₁^L(X_s, a) → π'₁(X, a) → π₁(S, a) → 1` of XIII 4.1 is exact (see `isProLExact_iff`). There is no noetherian hypothesis. -/
theorem isProLExact_of_isProper_of_flat (L : Set ℕ) [ConnectedSpace S] (Ω₀ : Type u) [Field Ω₀] [IsAlgClosed Ω₀] (s : Spec (.of Ω₀) ⟶ S) (Ω : Type u)
    [Field Ω] [IsSepClosed Ω] (a : Spec (.of Ω) ⟶ pullback f s) :
    IsProLExact L (FundamentalGroup.map (pullback.fst f s) a) (FundamentalGroup.map f (a ≫ pullback.fst f s)) := by
  obtain ⟨hcomp, hs, hex⟩ := isExact_of_isProper_of_flat f Ω₀ s Ω a
  exact ⟨hcomp, hs, hex ▸ le_sup_left⟩

end SGA.SGA1.ExposeXIII
