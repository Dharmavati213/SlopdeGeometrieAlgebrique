/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.Analytic.OkaRelations
import SGA.Foundations.Analytic.Modules

/-!
# Finite relations of the structure sheaf (germ form): invariance and locality

For a locally ringed space `X`, `LocallyRingedSpace.HasLocallyFiniteRelations X` says that the
relations between finitely many sections `s₁, …, s_p` of `𝒪_X` over an open `W` are locally of
finite type: near every point of `W` there are finitely many vectors `r_k ∈ 𝒪_X(W')^p` whose germs
generate, at every point `y` of `W'`, the module of relations `∑ aᵢ (sᵢ)_y = 0` in `𝒪_{X,y}^p`.
This is Serre's coherence of `𝒪_X` as a module over itself (*Faisceaux algébriques cohérents*,
§2, no. 13), written with the rings of sections and stalks only.

The condition is invariant under isomorphisms of locally ringed spaces
(`HasLocallyFiniteRelations.of_iso`) and local on `X`
(`hasLocallyFiniteRelations_of_restrict`). The ring-level step is
`AnalyticGeometry.relationModule_map_eq_span`: a ring isomorphism carries a generating family
of relations to a generating family of relations.

References: J.-P. Serre, *Faisceaux algébriques cohérents*, Ann. of Math. 61 (1955), §2;
Grauert–Remmert, *Coherent analytic sheaves*, 2.5; Stacks Project, Tag 01BV.
-/

noncomputable section

universe u

open CategoryTheory Limits TopologicalSpace Opposite

namespace AnalyticGeometry

/-- A ring isomorphism `φ` carries generators `r_k` of the module of relations of `a₁, …, a_p` to
generators `φ(r_k)` of the module of relations of `φ(a₁), …, φ(a_p)`. -/
lemma relationModule_map_eq_span {A B : Type*} [CommRing A] [CommRing B] (φ : A ≃+* B)
    {p m : ℕ} (a : Fin p → A) (r : Fin m → Fin p → A)
    (h : relationModule a = Submodule.span A (Set.range r)) :
    relationModule (fun i ↦ φ (a i)) = Submodule.span B (Set.range fun k i ↦ φ (r k i)) := by
  ext v
  rw [mem_relationModule, Submodule.mem_span_range_iff_exists_fun]
  constructor
  · intro hv
    have hmem : (fun i ↦ φ.symm (v i)) ∈ relationModule a := by
      rw [mem_relationModule]
      apply φ.injective
      simpa [map_sum, map_mul] using hv
    rw [h, Submodule.mem_span_range_iff_exists_fun] at hmem
    obtain ⟨c, hc⟩ := hmem
    refine ⟨fun k ↦ φ (c k), funext fun i ↦ ?_⟩
    have := congrArg (fun w ↦ φ (w i)) hc
    simpa [Finset.sum_apply, map_sum] using this
  · rintro ⟨c, rfl⟩
    have hmem : (fun i ↦ ∑ k, φ.symm (c k) * r k i) ∈ relationModule a := by
      rw [h, Submodule.mem_span_range_iff_exists_fun]
      exact ⟨fun k ↦ φ.symm (c k), funext fun i ↦ by simp [Finset.sum_apply]⟩
    rw [mem_relationModule] at hmem
    have := congrArg φ hmem
    simp only [map_sum, map_mul, RingEquiv.apply_symm_apply, map_zero] at this
    simpa [Finset.sum_apply, Finset.sum_mul] using this

end AnalyticGeometry

namespace AlgebraicGeometry.LocallyRingedSpace

open AnalyticGeometry

variable (X : LocallyRingedSpace.{u})

/-- **The relations of `𝒪_X` are locally of finite type** (Serre's coherence of `𝒪_X`, germ
form): for finitely many sections `s₁, …, s_p` of `𝒪_X` over an open `W` and `x ∈ W`, there are an
open `W' ∋ x` in `W` and finitely many `r_k ∈ 𝒪_X(W')^p` whose germs generate, at every `y ∈ W'`,
the module of relations `∑ aᵢ (sᵢ)_y = 0`, `aᵢ ∈ 𝒪_{X,y}`. -/
def HasLocallyFiniteRelations : Prop :=
  ∀ (W : Opens X) (p : ℕ) (s : Fin p → X.presheaf.obj (op W)) (x : X) (_ : x ∈ W),
    ∃ (W' : Opens X) (h : W' ≤ W) (_ : x ∈ W') (m : ℕ)
      (r : Fin m → Fin p → X.presheaf.obj (op W')),
      ∀ (y : X) (hy : y ∈ W'),
        relationModule (fun i ↦ X.presheaf.germ W y (h hy) (s i)) =
          Submodule.span (X.presheaf.stalk y)
            (Set.range fun k i ↦ X.presheaf.germ W' y hy (r k i))

variable {X}

/-- Finite relations of the structure sheaf are invariant under isomorphisms of locally ringed
spaces. -/
theorem HasLocallyFiniteRelations.of_iso {Y : LocallyRingedSpace.{u}} (e : X ≅ Y)
    (hY : Y.HasLocallyFiniteRelations) : X.HasLocallyFiniteRelations := by
  intro W p s x hx
  have hgf : ∀ y : X, e.inv.base (e.hom.base y) = y := fun y ↦ by simp
  -- `V = e(W)`, and `W₁ = e⁻¹(V)` is `W`
  let V : Opens Y := (Opens.map e.inv.base).obj W
  let W₁ : Opens X := (Opens.map e.hom.base).obj V
  have hW₁ : W₁ ≤ W := fun y hy ↦ by
    have : e.inv.base (e.hom.base y) ∈ W := hy
    rwa [hgf] at this
  have hsurj : Function.Surjective (e.hom.c.app (op V)) := by
    have : IsIso e.hom.toShHom.hom :=
      (SheafedSpace.forgetToPresheafedSpace).map_isIso e.hom.toShHom
    have : IsIso e.hom.toHom.c := PresheafedSpace.c_isIso_of_iso e.hom.toShHom.hom
    exact (ConcreteCategory.bijective_of_isIso (e.hom.c.app (op V))).2
  choose t ht using fun i ↦ hsurj (X.presheaf.map (homOfLE hW₁).op (s i))
  have hxV : e.hom.base x ∈ V := by
    change e.inv.base (e.hom.base x) ∈ W
    rwa [hgf]
  obtain ⟨W'Y, hW'Y, hxW'Y, m, rY, hrY⟩ := hY V p t (e.hom.base x) hxV
  refine ⟨(Opens.map e.hom.base).obj W'Y, fun y hy ↦ hW₁ (hW'Y hy), hxW'Y, m,
    fun k i ↦ e.hom.c.app (op W'Y) (rY k i), fun y hy ↦ ?_⟩
  let φ := (asIso (e.hom.stalkMap y)).commRingCatIsoToRingEquiv
  have h1 : (fun i ↦ X.presheaf.germ W y (hW₁ (hW'Y hy)) (s i)) =
      fun i ↦ φ (Y.presheaf.germ V (e.hom.base y) (hW'Y hy) (t i)) := funext fun i ↦ by
    change _ = e.hom.stalkMap y _
    rw [stalkMap_germ_apply, ht i]
    exact (TopCat.Presheaf.germ_res_apply _ _ _ _ _).symm
  have h2 : (fun k i ↦ X.presheaf.germ ((Opens.map e.hom.base).obj W'Y) y hy
      (e.hom.c.app (op W'Y) (rY k i))) =
      fun k i ↦ φ (Y.presheaf.germ W'Y (e.hom.base y) hy (rY k i)) := funext fun k ↦
    funext fun i ↦ (stalkMap_germ_apply e.hom W'Y y hy (rY k i)).symm
  rw [h1, h2]
  exact relationModule_map_eq_span φ _ _ (hrY (e.hom.base y) hy)

/-- Finite relations of the structure sheaf are a local property: if every point has an open
neighbourhood `U` such that the open subspace `U` has locally finite relations, then so has
`X`. -/
theorem hasLocallyFiniteRelations_of_restrict
    (h : ∀ x : X, ∃ U : Opens X, x ∈ U ∧ (X.restrict U.isOpenEmbedding).HasLocallyFiniteRelations) :
    X.HasLocallyFiniteRelations := by
  intro W p s x hx
  obtain ⟨U, hxU, hU⟩ := h x
  let V : Opens (X.restrict U.isOpenEmbedding) := (Opens.map U.inclusion').obj W
  have hV : U.isOpenEmbedding.isOpenMap.functor.obj V ≤ W := by
    rintro _ ⟨y, hy, rfl⟩
    exact hy
  obtain ⟨W'U, hW'U, hxW'U, m, rU, hrU⟩ :=
    hU V p (fun i ↦ X.presheaf.map (homOfLE hV).op (s i)) ⟨x, hxU⟩ hx
  refine ⟨U.isOpenEmbedding.isOpenMap.functor.obj W'U,
    (U.isOpenEmbedding.isOpenMap.functor.monotone hW'U).trans hV, ⟨⟨x, hxU⟩, hxW'U, rfl⟩, m, rU,
    ?_⟩
  rintro _ ⟨y, hy, rfl⟩
  let φ := (X.restrictStalkIso U.isOpenEmbedding y).commRingCatIsoToRingEquiv
  have h1 : (fun i ↦ X.presheaf.germ W (U.inclusion' y)
      ((U.isOpenEmbedding.isOpenMap.functor.monotone hW'U).trans hV ⟨y, hy, rfl⟩) (s i)) =
      fun i ↦ φ ((X.restrict U.isOpenEmbedding).presheaf.germ V y (hW'U hy)
        (X.presheaf.map (homOfLE hV).op (s i))) := funext fun i ↦ by
    change _ = (X.restrictStalkIso U.isOpenEmbedding y).hom _
    refine Eq.trans ?_
      (restrictStalkIso_hom_eq_germ_apply X U.isOpenEmbedding V y (hW'U hy) _).symm
    exact (TopCat.Presheaf.germ_res_apply _ _ _ _ _).symm
  have h2 : (fun k i ↦ X.presheaf.germ (U.isOpenEmbedding.isOpenMap.functor.obj W'U)
      (U.inclusion' y) ⟨y, hy, rfl⟩ (rU k i)) =
      fun k i ↦ φ ((X.restrict U.isOpenEmbedding).presheaf.germ W'U y hy (rU k i)) :=
    funext fun k ↦ funext fun i ↦
      (restrictStalkIso_hom_eq_germ_apply X U.isOpenEmbedding W'U y hy (rU k i)).symm
  rw [h1, h2]
  exact relationModule_map_eq_span φ _ _ (hrU y hy)

end AlgebraicGeometry.LocallyRingedSpace
