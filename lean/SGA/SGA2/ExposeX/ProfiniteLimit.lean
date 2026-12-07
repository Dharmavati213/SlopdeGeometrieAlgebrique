/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA2.ExposeX.LefschetzCondition
import SGA.SGA1.ExposeV.QuotientHasQuotients
import Mathlib.CategoryTheory.Galois.Topology

/-!
# SGA 2, Exposé X, 2.6: `π₁(Y) ≅ lim_U π₁(U)` under `Leff(X, Y)`

SGA 2 X.2.6, second assertion: if `Leff(X, Y)` and `Y` is connected, then for every geometric
point `y` of `Y` the homomorphism `π₁(Y, y) → lim_U π₁(U, y)`, `U` running over the open
neighbourhoods of `Y`, is an isomorphism. The statement is `ProfiniteLimitStatement`; it is proved
here (`profiniteLimitStatement`).

Injectivity is `Leff.eq_one_of_forall_map_eq_one`. Surjectivity is a compactness argument, as in
SGA ("par passage à la limite"): `π₁(Y, y)` is compact (it is profinite, `Y` being connected), each
`π₁(Y, y) → π₁(U, y)` is continuous and surjective (`Lef.surjective_map`, X.2.6 first
assertion), so the preimages of the members `σ_U` of a compatible family form a directed family
of nonempty closed subsets, decreasing because `π₁(Y) → π₁(U') → π₁(U)` is `π₁(Y) → π₁(U)`
(`map_map_heq`); their intersection is nonempty.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry

namespace SGA.SGA2.ExposeX

open SGA.SGA1.ExposeV
open Stacks.FundamentalGroup (Neighborhood)

section MapComp

variable {T S R : Scheme.{u}} (Ω : Type u) [Field Ω]

/-- Elements of the fundamental groups at two equal geometric points `s = s'` which act in the
same way on the geometric points of every étale covering are equal, as elements of types that
are only propositionally equal. -/
theorem heq_of_fiberPoint_eq {s s' : Spec (.of Ω) ⟶ S} (h : s = s')
    (a : etaleFundamentalGroup Ω s) (b : etaleFundamentalGroup Ω s')
    (hab : ∀ (X : FEt S) (x : (FEt.fiber Ω s).obj X),
      FEt.fiberPoint Ω (a.hom.app X x) =
        FEt.fiberPoint Ω (b.hom.app X ((FEt.fiberCongr Ω h).hom.app X x))) :
    HEq a b := by
  subst h
  refine heq_of_eq (Iso.ext (NatTrans.ext (funext fun X => ?_)))
  ext x
  exact FEt.fiber_ext_point Ω (hab X x)

omit [Field Ω] in
private lemma hom_inv_app_apply {C : Type*} [Category C] {F G : C ⥤ FintypeCat.{u}} (e : F ≅ G)
    (Z : C) (w : G.obj Z) : e.hom.app Z (e.inv.app Z w) = w :=
  FintypeCat.inv_hom_id_apply (e.app Z) w

omit [Field Ω] in
private lemma inv_hom_app_apply {C : Type*} [Category C] {F G : C ⥤ FintypeCat.{u}} (e : F ≅ G)
    (Z : C) (w : F.obj Z) : e.inv.app Z (e.hom.app Z w) = w :=
  FintypeCat.hom_inv_id_apply (e.app Z) w

omit [Field Ω] in
/-- The projections of iterated base changes compose to the projection of the base change along
the composite. -/
private lemma pullbackComp_left_proj (f : T ⟶ S) (g : S ⟶ R) (X : FEt R) :
    ((MorphismProperty.Over.pullbackComp f g).hom.app X).left ≫
        FEt.proj f ((FEt.pullback g).obj X) ≫ FEt.proj g X = FEt.proj (f ≫ g) X :=
  MorphismProperty.Over.pullbackComp_left_fst_fst f g X

/-- V.7, functoriality of `π₁`: `π₁(g; f t̄) ∘ π₁(f; t̄) = π₁(f ≫ g; t̄)`, up to the
identification of the base points `g (f t̄) = (g f) t̄`. -/
theorem map_map_heq (f : T ⟶ S) (g : S ⟶ R) (t : Spec (.of Ω) ⟶ T)
    (τ : etaleFundamentalGroup Ω t) :
    HEq (etaleFundamentalGroup.map Ω g (t ≫ f) (etaleFundamentalGroup.map Ω f t τ))
      (etaleFundamentalGroup.map Ω (f ≫ g) t τ) := by
  refine heq_of_fiberPoint_eq Ω (Category.assoc t f g) _ _ fun X x => ?_
  -- the two points of the fibre of `f^• g^• X` over `x`
  have hu : (FEt.fiber Ω t).map ((MorphismProperty.Over.pullbackComp f g).hom.app X)
      ((FEt.pullbackFiberIso Ω (f ≫ g) t).inv.app X
        ((FEt.fiberCongr Ω (Category.assoc t f g)).hom.app X x)) =
      (FEt.pullbackFiberIso Ω f t).inv.app _ ((FEt.pullbackFiberIso Ω g (t ≫ f)).inv.app X x) := by
    rw [← inv_hom_app_apply (FEt.pullbackFiberIso Ω f t) _
      ((FEt.fiber Ω t).map ((MorphismProperty.Over.pullbackComp f g).hom.app X) _)]
    congr 1
    refine FEt.fiber_ext_pullback Ω g ?_
    rw [FEt.fiberPoint_pullbackFiberIso, FEt.fiberPoint_map,
      ← FEt.fiberPoint_pullbackFiberIso, hom_inv_app_apply, Category.assoc, Category.assoc,
      pullbackComp_left_proj, ← FEt.fiberPoint_pullbackFiberIso,
      hom_inv_app_apply, FEt.fiberPoint_fiberCongr]
  simp only [etaleFundamentalGroup.map, autMap_hom_app, FintypeCat.comp_apply]
  rw [FEt.fiberPoint_pullbackFiberIso, FEt.fiberPoint_pullbackFiberIso,
    FEt.fiberPoint_pullbackFiberIso, ← hu, NatTrans.naturality_apply, FEt.fiberPoint_map,
    Category.assoc, Category.assoc, pullbackComp_left_proj]

end MapComp

/-! ### X.2.6 -/

section Limit

variable {X : Scheme.{u}} [IsNoetherian X] {Y : X.IdealSheafData}

/-- X.2.6, second assertion, surjectivity half: if `Leff(X, Y)` and `Y` is connected, every family
`(σ_U)` of elements of the `π₁(U, y)`, `U` running over the open neighbourhoods of `Y`, compatible
with the maps `π₁(U', y) → π₁(U, y)` for `U' ⊆ U`, comes from an element of `π₁(Y, y)`. -/
theorem Leff.exists_map_eq (h : Leff X Y) [ConnectedSpace Y.subscheme] (Ω : Type u) [Field Ω]
    [IsSepClosed Ω] (y : Spec (.of Ω) ⟶ Y.subscheme)
    (σ : ∀ U : Neighborhood X Y, etaleFundamentalGroup Ω (y ≫ Neighborhood.toSchemeHom X Y U))
    (hσ : ∀ (U U' : Neighborhood X Y) (i : U ⟶ U'),
      HEq (etaleFundamentalGroup.map Ω (X.homOfLE i.le)
        (y ≫ Neighborhood.toSchemeHom X Y U') (σ U')) (σ U)) :
    ∃ τ : etaleFundamentalGroup Ω y, ∀ U : Neighborhood X Y,
      etaleFundamentalGroup.map Ω (Neighborhood.toSchemeHom X Y U) y τ = σ U := by
  let C : Neighborhood X Y → Set (etaleFundamentalGroup Ω y) := fun U =>
    etaleFundamentalGroup.map Ω (Neighborhood.toSchemeHom X Y U) y ⁻¹' {σ U}
  have hne : ∀ U, (C U).Nonempty := fun U => (h.lef.surjective_map U Ω y).2 (σ U)
  have hcl : ∀ U, IsClosed (C U) := fun U =>
    isClosed_singleton.preimage (etaleFundamentalGroup.continuous_map Ω _ y)
  have hanti : ∀ (U U' : Neighborhood X Y) (_ : U ⟶ U'), C U' ⊆ C U := by
    intro U U' i τ hτ
    have hτ' : etaleFundamentalGroup.map Ω (Neighborhood.toSchemeHom X Y U') y τ = σ U' := hτ
    have h1 := map_map_heq Ω (Neighborhood.toSchemeHom X Y U') (X.homOfLE i.le) y τ
    rw [hτ'] at h1
    have h2 : ∀ (g : Y.subscheme ⟶ (Neighborhood.open X Y U).toScheme)
        (_ : Neighborhood.toSchemeHom X Y U' ≫ X.homOfLE i.le = g),
        HEq (etaleFundamentalGroup.map Ω (Neighborhood.toSchemeHom X Y U' ≫ X.homOfLE i.le) y τ)
          (etaleFundamentalGroup.map Ω g y τ) := by
      rintro g rfl
      rfl
    exact eq_of_heq ((h2 _ (Neighborhood.toSchemeHom_comp X Y i)).symm.trans
      (h1.symm.trans (hσ U U' i)))
  have hdir : Directed (· ⊇ ·) C := fun U V =>
    ⟨IsFiltered.max U V, hanti _ _ (IsFiltered.leftToMax U V),
      hanti _ _ (IsFiltered.rightToMax U V)⟩
  have : Nonempty (Neighborhood X Y) := IsFiltered.nonempty
  obtain ⟨τ, hτ⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed C hdir hne
    (fun U => (hcl U).isCompact) hcl
  exact ⟨τ, fun U => Set.mem_iInter.mp hτ U⟩

/-- X.2.6, second assertion: if `Leff(X, Y)` and `Y` is connected, then for every geometric
point `y` of `Y`, `π₁(Y, y) → lim_U π₁(U, y)` is bijective (`U` running over the open
neighbourhoods of `Y`): injective by `Leff.eq_one_of_forall_map_eq_one`, surjective by
`Leff.exists_map_eq`. -/
theorem profiniteLimitStatement : ProfiniteLimitStatement.{u} := by
  intro X _ Y h hY Ω _ _ y
  have := hY
  exact ⟨fun σ hσ => h.eq_one_of_forall_map_eq_one Ω y σ hσ, fun σ hσ => h.exists_map_eq Ω y σ hσ⟩

end Limit

end SGA.SGA2.ExposeX
