/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.GroupScheme.LieFunctor
import SGA.Foundations.GroupScheme.LieConstructions

/-!
# SGA 3, Exposé II, 5.2.1 (i), (ii): exact sequences of group functors and Lie algebras

Let `1 → G' → G → G'' → 1` be an exact sequence of group functors (exact on the points with values
in every `T`). Then `1 → Lie(G', M) → Lie(G, M) → Lie(G'', M) → 1` is exact:

* injectivity is `Lie.mapHom_injective`;
* `lie_exact_middle`: exactness in the middle;
* `lie_surjective`: surjectivity (only the surjectivity of `G → G''` is used).

The first sequence of 5.2.1 (i), on tangent bundles `T_{G/S}(M)(T) = G(I(T, M))`, is the
hypothesis at `I(T, M)`.

* `isPointwiseExact_prod_iff`: **5.2.1 (ii)**, given an exact sequence of `G`s, a sequence of
  `H`s is exact iff the product sequence is (`IsPointwiseExact`, `prodGroupMap`).

5.2.1 (iii) is in `ConditionEExactSequences`, (iv) and (v) in `GoodExactSequences`.
-/

universe s w v u

open CategoryTheory Opposite SquareZero

namespace SGA.SGA3.ExposeII

variable {C : Type u} [Category.{v} C] {O : Cᵒᵖ ⥤ CommRingCat.{w}} [SquareZero O]
  {G' G G'' : Cᵒᵖ ⥤ GrpCat.{s}} {T : C} {M : Type w} [AddCommGroup M] [Module (O.obj (op T)) M]

/-- A morphism of group functors commutes with restriction. -/
lemma app_gres (φ : G ⟶ G'') {T T' : C} (f : T' ⟶ T) (g : G.obj (op T)) :
    (φ.app _).hom (gres G f g) = gres G'' f ((φ.app _).hom g) :=
  ConcreteCategory.congr_hom (φ.naturality f.op) g

/-- **II 5.2.1 (i)**, exactness in the middle: let `G' → G → G''` be exact (pointwise: the kernel of
`p` is the image of the injective `i`). Then `Lie(G', M) → Lie(G, M) → Lie(G'', M)` is exact. -/
theorem lie_exact_middle (i : G' ⟶ G) (p : G ⟶ G'') (hi : ∀ U, Function.Injective (i.app U))
    (hex : ∀ U (g : G.obj U), (p.app U).hom g = 1 ↔ ∃ g', (i.app U).hom g' = g)
    (x : Lie O G T M) :
    Lie.mapHom p x = 0 ↔ ∃ y : Lie O G' T M, Lie.mapHom i y = x := by
  constructor
  · intro hx
    have h1 : (p.app _).hom x.val = 1 := congrArg Lie.val hx
    obtain ⟨g', hg'⟩ := (hex _ x.val).mp h1
    have hres : gres G' (zero O T M) g' = 1 := by
      apply hi
      change (i.app _).hom (gres G' (zero O T M) g') = (i.app _).hom 1
      rw [app_gres, hg', Lie.res_zero_val, map_one]
    exact ⟨Lie.mk g' hres, Lie.ext hg'⟩
  · rintro ⟨y, rfl⟩
    refine Lie.ext ?_
    change (p.app _).hom ((i.app _).hom y.val) = 1
    exact (hex _ _).mpr ⟨y.val, rfl⟩

/-- **II 5.2.1 (i)**, surjectivity: if `G → G''` is surjective on points, so is
`Lie(G, M) → Lie(G'', M)`. Lift `y` to `g`, and correct `g` by the inverse of the image in
`G(I(T, M))` of its restriction `g₀` to `T`. -/
theorem lie_surjective (p : G ⟶ G'') (hp : ∀ U, Function.Surjective (p.app U)) :
    Function.Surjective (Lie.mapHom (O := O) (T := T) (M := M) p) := by
  intro y
  obtain ⟨g, hg⟩ := hp _ y.val
  let g₀ := gres G (zero O T M) g
  have hg₀ : (p.app _).hom g₀ = 1 := by
    rw [app_gres, hg]
    exact Lie.res_zero_val y
  let x := g * (gres G (ρ O T M) g₀)⁻¹
  have hx : gres G (zero O T M) x = 1 := by
    rw [map_mul, map_inv, ← gres_comp, zero_ρ, gres_id, mul_inv_cancel]
  refine ⟨Lie.mk x hx, Lie.ext ?_⟩
  change (p.app _).hom (g * (gres G (ρ O T M) g₀)⁻¹) = y.val
  rw [map_mul, map_inv, app_gres, hg₀, map_one, inv_one, mul_one]
  exact hg

section Products

/-- A sequence `1 → G' → G → G'' → 1` of group functors is exact if it is exact on the points with
values in every object. -/
structure IsPointwiseExact {G' G G'' : Cᵒᵖ ⥤ GrpCat.{s}} (i : G' ⟶ G) (p : G ⟶ G'') : Prop where
  injective : ∀ U, Function.Injective (i.app U)
  exact : ∀ U (g : G.obj U), (p.app U).hom g = 1 ↔ ∃ g', (i.app U).hom g' = g
  surjective : ∀ U, Function.Surjective (p.app U)

/-- The product of two morphisms of group functors. -/
def prodGroupMap {G H G' H' : Cᵒᵖ ⥤ GrpCat.{s}} (φ : G ⟶ G') (ψ : H ⟶ H') :
    prodGroup G H ⟶ prodGroup G' H' where
  app U := GrpCat.ofHom ((φ.app U).hom.prodMap (ψ.app U).hom)
  naturality _ _ f := GrpCat.hom_ext <| MonoidHom.ext fun x ↦
    Prod.ext (ConcreteCategory.congr_hom (φ.naturality f) x.1)
      (ConcreteCategory.congr_hom (ψ.naturality f) x.2)

/-- **II 5.2.1 (ii)**: if `1 → G' → G → G'' → 1` is exact, a second sequence
`1 → H' → H → H'' → 1` is exact iff `1 → G' × H' → G × H → G'' × H'' → 1` is exact. -/
theorem isPointwiseExact_prod_iff {G' G G'' H' H H'' : Cᵒᵖ ⥤ GrpCat.{s}} {i : G' ⟶ G} {p : G ⟶ G''}
    (hG : IsPointwiseExact i p) (i' : H' ⟶ H) (p' : H ⟶ H'') :
    IsPointwiseExact (prodGroupMap i i') (prodGroupMap p p') ↔ IsPointwiseExact i' p' := by
  constructor
  · intro h
    refine ⟨fun U a b hab ↦ ?_, fun U g ↦ ⟨fun hg ↦ ?_, ?_⟩, fun U g ↦ ?_⟩
    · have := h.injective U (a₁ := ((1 : G'.obj U), a)) (a₂ := ((1 : G'.obj U), b))
        (Prod.ext rfl hab)
      exact congrArg Prod.snd this
    · obtain ⟨⟨g₁, g₂⟩, hg'⟩ :=
        (h.exact U ((1 : G.obj U), g)).mp (Prod.ext (map_one (p.app U).hom) hg)
      exact ⟨g₂, congrArg Prod.snd hg'⟩
    · rintro ⟨g', rfl⟩
      have := (h.exact U ((1 : G.obj U), (i'.app U).hom g')).mpr
        ⟨((1 : G'.obj U), g'), Prod.ext (map_one (i.app U).hom) rfl⟩
      exact congrArg Prod.snd this
    · obtain ⟨⟨a, b⟩, hab⟩ := h.surjective U ((1 : G''.obj U), g)
      exact ⟨b, congrArg Prod.snd hab⟩
  · intro h
    refine ⟨fun U a b hab ↦ Prod.ext (hG.injective U (congrArg Prod.fst hab))
      (h.injective U (congrArg Prod.snd hab)), fun U g ↦ ⟨fun hg ↦ ?_, ?_⟩, fun U g ↦ ?_⟩
    · obtain ⟨a, ha⟩ := (hG.exact U g.1).mp (congrArg Prod.fst hg)
      obtain ⟨b, hb⟩ := (h.exact U g.2).mp (congrArg Prod.snd hg)
      exact ⟨(a, b), Prod.ext ha hb⟩
    · rintro ⟨⟨a, b⟩, rfl⟩
      exact Prod.ext ((hG.exact U _).mpr ⟨a, rfl⟩) ((h.exact U _).mpr ⟨b, rfl⟩)
    · obtain ⟨a, ha⟩ := hG.surjective U g.1
      obtain ⟨b, hb⟩ := h.surjective U g.2
      exact ⟨(a, b), Prod.ext ha hb⟩

end Products

end SGA.SGA3.ExposeII
