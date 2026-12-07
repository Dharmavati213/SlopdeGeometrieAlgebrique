/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeXIII.ProperHomotopySequenceAnyBase

/-!
# SGA 1, Exposé XIII, 4.4, first part, at geometric points with values in a separably closed field

In `ProperHomotopySequenceAnyBase`, the geometric point `s` of `S` has values in an algebraically closed field. Here its field is only separably closed,
as in SGA.

* `exists_covering_of_section_of_field`: an étale covering of `X` which has a section over the fibre at `s` comes from `S`, for `s` with values in any
  field. The section moves to the fibre at an algebraic closure of the field of `s`.
* `isProLExact_of_isProper_of_flat_of_isSepClosed`: XIII 4.4, first part.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry PreGaloisCategory

-- See the comment in `SGA.Foundations.Etale.Functoriality`.
set_option backward.isDefEq.respectTransparency false

namespace SGA.SGA1.ExposeXIII

variable {X S : Scheme.{u}} (f : X ⟶ S) [IsProper f] [Flat f] [LocallyOfFinitePresentation f] [GeometricallyConnected f] [GeometricallyReduced f]

/-- A connected étale covering of `X` which has a section over the fibre of `f` at a point `Spec Ω₀ ⟶ S`, for any field `Ω₀`, is the inverse image of
an étale covering of `S`. -/
theorem exists_covering_of_section_of_field (Ω₀ : Type u) [Field Ω₀] (s : Spec (.of Ω₀) ⟶ S) (Z : ExposeV.FEt X) [IsConnected Z]
    (σ : pullback f s ⟶ pullback Z.hom (pullback.fst f s)) (hσ : σ ≫ pullback.snd Z.hom (pullback.fst f s) = 𝟙 _) :
    ∃ Y : ExposeV.FEt S, Nonempty (Z ≅ (ExposeV.FEt.pullback f).obj Y) := by
  let K := AlgebraicClosure Ω₀
  let ι : Spec (.of K) ⟶ Spec (.of Ω₀) := Spec.map (CommRingCat.ofHom (algebraMap Ω₀ K))
  let s' : Spec (.of K) ⟶ S := ι ≫ s
  let m : pullback f s' ⟶ pullback f s := pullback.map f s' f s (𝟙 X) ι (𝟙 S) (by simp) (by simp [s'])
  have hm : m ≫ pullback.fst f s = pullback.fst f s' := by simp [m]
  have hw : (m ≫ σ ≫ pullback.fst Z.hom (pullback.fst f s)) ≫ Z.hom = 𝟙 _ ≫ pullback.fst f s' := by
    rw [Category.assoc, Category.assoc, pullback.condition, ← Category.assoc σ, hσ, Category.id_comp, hm, Category.id_comp]
  let σ' : pullback f s' ⟶ pullback Z.hom (pullback.fst f s') := pullback.lift (m ≫ σ ≫ pullback.fst Z.hom (pullback.fst f s)) (𝟙 _) hw
  exact exists_covering_of_section f K s' Z σ' (pullback.lift_snd _ _ _)

/-- X.1.4 over any connected base, at a geometric point `s` of `S` with values in a separably closed field: let `f : X ⟶ S` be proper, flat and of finite
presentation, with geometrically connected and geometrically reduced fibres, and `S` connected. Then `π₁(X_s) → π₁(X) → π₁(S) → 1` is exact. -/
theorem isExact_of_isProper_of_flat_of_isSepClosed [ConnectedSpace S] (Ω₀ : Type u) [Field Ω₀] [IsSepClosed Ω₀] (s : Spec (.of Ω₀) ⟶ S) (Ω : Type u)
    [Field Ω] [IsSepClosed Ω] (a : Spec (.of Ω) ⟶ pullback f s) :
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
  obtain ⟨Y, ⟨e⟩⟩ := exists_covering_of_section_of_field f Ω₀ s Z τ.left hτ
  exact ⟨Y, e.hom, inferInstance⟩

/-- **XIII 4.4**, first part, as SGA states it: let `f : X ⟶ S` be proper, flat and of finite presentation, with separable connected geometric fibres, and
`S` connected. For every set `L` of primes, every geometric point `s` of `S` with values in a separably closed field and every geometric point `a` of `X_s`,
the sequence `π₁^L(X_s, a) → π'₁(X, a) → π₁(S, a) → 1` of XIII 4.1 is exact (see `isProLExact_iff`). -/
theorem isProLExact_of_isProper_of_flat_of_isSepClosed (L : Set ℕ) [ConnectedSpace S] (Ω₀ : Type u) [Field Ω₀] [IsSepClosed Ω₀] (s : Spec (.of Ω₀) ⟶ S)
    (Ω : Type u) [Field Ω] [IsSepClosed Ω] (a : Spec (.of Ω) ⟶ pullback f s) :
    IsProLExact L (FundamentalGroup.map (pullback.fst f s) a) (FundamentalGroup.map f (a ≫ pullback.fst f s)) := by
  obtain ⟨hcomp, hs, hex⟩ := isExact_of_isProper_of_flat_of_isSepClosed f Ω₀ s Ω a
  exact ⟨hcomp, hs, hex ▸ le_sup_left⟩

end SGA.SGA1.ExposeXIII
