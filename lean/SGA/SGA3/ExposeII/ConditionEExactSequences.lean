/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA3.ExposeII.ConditionELie
import SGA.SGA3.ExposeII.LieExactSequences
import Mathlib.Algebra.FiveLemma

/-!
# SGA 3, Exposé II, 5.2.1 (iii): condition (E) in exact sequences

Let `1 → G' → G → G'' → 1` be an exact sequence of group functors (`IsPointwiseExact`). If two of
`G'`, `G`, `G''` satisfy (E), so does the third (`conditionE_left`, `conditionE_middle`,
`conditionE_right`). As in SGA: by 4.1.1.2 a) (`conditionE_iff_lie`), (E) is the bijectivity of
`Lie(M × N) → Lie(M) × Lie(N)` (`liePairHom`); the Lie algebras form exact sequences (5.2.1 (i)),
and two out of three of these maps are bijective, so the third is (the five lemma,
`bijective_left_of_bijective` etc.).
-/

universe s w v u

open CategoryTheory Opposite SquareZero

namespace SGA.SGA3.ExposeII

variable {C : Type u} [Category.{v} C] {O : Cᵒᵖ ⥤ CommRingCat.{w}} [SquareZero O]

section Pair

variable (G : Cᵒᵖ ⥤ GrpCat.{s}) (T : C) (M N : Type w) [AddCommGroup M] [Module (O.obj (op T)) M]
  [AddCommGroup N] [Module (O.obj (op T)) N]

/-- The map `Lie(G, M × N) → Lie(G, M) × Lie(G, N)` of 4.1.1.2 a). -/
def liePairHom : Lie O G T (M × N) →+ Lie O G T M × Lie O G T N :=
  (Lie.map (LinearMap.fst (O.obj (op T)) M N)).prod (Lie.map (LinearMap.snd (O.obj (op T)) M N))

end Pair

variable {G' G G'' : Cᵒᵖ ⥤ GrpCat.{s}} {T : C} {M N : Type w} [AddCommGroup M]
  [Module (O.obj (op T)) M] [AddCommGroup N] [Module (O.obj (op T)) N]

/-- `Lie(G, M × N) → Lie(G, M) × Lie(G, N)` is natural in `G`. -/
lemma liePairHom_comp_mapHom (φ : G ⟶ G'') :
    (liePairHom G'' T M N).comp (Lie.mapHom (O := O) φ) =
      ((Lie.mapHom φ).prodMap (Lie.mapHom φ)).comp (liePairHom G T M N) := by
  refine AddMonoidHom.ext fun x ↦ Prod.ext ?_ ?_
  · exact (Lie.mapHom_map φ (LinearMap.fst (O.obj (op T)) M N) x).symm
  · exact (Lie.mapHom_map φ (LinearMap.snd (O.obj (op T)) M N) x).symm

/-- 5.2.1 (i), exactness in the middle, in the form `Function.Exact`. -/
lemma exact_mapHom {i : G' ⟶ G} {p : G ⟶ G''} (h : IsPointwiseExact i p) {P : Type w}
    [AddCommGroup P] [Module (O.obj (op T)) P] :
    Function.Exact (Lie.mapHom (O := O) (T := T) (M := P) i) (Lie.mapHom p) :=
  fun x ↦ (lie_exact_middle i p h.injective h.exact x).trans (by simp)

section TwoOutOfThree

variable {A B Cg A' B' C' : Type*} [AddGroup A] [AddGroup B] [AddGroup Cg]
  [AddGroup A'] [AddGroup B'] [AddGroup C'] {f : A →+ B} {g : B →+ Cg}
  {f' : A' →+ B'} {g' : B' →+ C'} {α : A →+ A'} {β : B →+ B'} {γ : Cg →+ C'}

/-- A product of exact sequences is exact. -/
lemma exact_prodMap {A₂ B₂ C₂ : Type*} [AddGroup A₂] [AddGroup B₂] [AddGroup C₂]
    {f₂ : A₂ →+ B₂} {g₂ : B₂ →+ C₂} (h : Function.Exact f g) (h₂ : Function.Exact f₂ g₂) :
    Function.Exact (f.prodMap f₂) (g.prodMap g₂) := by
  rintro ⟨b, b₂⟩
  constructor
  · intro hb
    obtain ⟨a, ha⟩ := (h b).mp (congrArg Prod.fst hb)
    obtain ⟨a₂, ha₂⟩ := (h₂ b₂).mp (congrArg Prod.snd hb)
    exact ⟨(a, a₂), Prod.ext ha ha₂⟩
  · rintro ⟨⟨a, a₂⟩, hab⟩
    exact Prod.ext ((h _).mpr ⟨a, congrArg Prod.fst hab⟩) ((h₂ _).mpr ⟨a₂, congrArg Prod.snd hab⟩)

variable (hc₁ : f'.comp α = β.comp f) (hc₂ : g'.comp β = γ.comp g)
  (hfg : Function.Exact f g) (hfg' : Function.Exact f' g')
  (hf : Function.Injective f) (hf' : Function.Injective f')
  (hg : Function.Surjective g) (hg' : Function.Surjective g')

include hc₁ hc₂ hfg hfg' hf hf' in
/-- Two out of three for a morphism of short exact sequences: the left map. -/
lemma bijective_left_of_bijective (hβ : Function.Bijective β) (hγ : Function.Bijective γ) :
    Function.Bijective α :=
  AddMonoidHom.bijective_of_bijective_of_injective_of_left_exact f g f' g' α β γ hc₁ hc₂ hfg hfg'
    hβ hγ.1 hf hf'

include hc₁ hc₂ hfg hfg' hg hg' in
/-- Two out of three for a morphism of short exact sequences: the right map. -/
lemma bijective_right_of_bijective (hα : Function.Bijective α) (hβ : Function.Bijective β) :
    Function.Bijective γ :=
  AddMonoidHom.bijective_of_surjective_of_bijective_of_right_exact f g f' g' α β γ hc₁ hc₂ hfg
    hfg' hα.2 hβ hg hg'

include hc₁ hc₂ hfg hfg' hf' hg in
/-- Two out of three for a morphism of short exact sequences: the middle map. -/
lemma bijective_middle_of_bijective (hα : Function.Bijective α) (hγ : Function.Bijective γ) :
    Function.Bijective β := by
  have e₁ : ∀ a, f' (α a) = β (f a) := fun a ↦ DFunLike.congr_fun hc₁ a
  have e₂ : ∀ b, g' (β b) = γ (g b) := fun b ↦ DFunLike.congr_fun hc₂ b
  refine ⟨(injective_iff_map_eq_zero β).mpr fun b hb ↦ ?_, fun b' ↦ ?_⟩
  · have : g b = 0 := hγ.1 (by rw [← e₂, hb, map_zero, map_zero])
    obtain ⟨a, rfl⟩ := (hfg b).mp this
    have : α a = 0 := hf' (by rw [e₁, hb, map_zero])
    rw [(injective_iff_map_eq_zero α).mp hα.1 a this, map_zero]
  · obtain ⟨c, hc⟩ := hγ.2 (g' b')
    obtain ⟨b, rfl⟩ := hg c
    have : g' (-β b + b') = 0 := by rw [map_add, map_neg, ← hc, e₂, neg_add_cancel]
    obtain ⟨a', ha'⟩ := (hfg' _).mp this
    obtain ⟨a, rfl⟩ := hα.2 a'
    refine ⟨b + f a, ?_⟩
    rw [map_add, ← e₁, ha', add_neg_cancel_left]

end TwoOutOfThree

section ConditionE

variable (i : G' ⟶ G) (p : G ⟶ G'') (h : IsPointwiseExact i p)

include h in
/-- **II 5.2.1 (iii)**: let `1 → G' → G → G'' → 1` be exact. If `G` and `G''` satisfy (E), so does
`G'`. -/
theorem conditionE_left (hG : ConditionE O (G ⋙ forget GrpCat))
    (hG'' : ConditionE O (G'' ⋙ forget GrpCat)) : ConditionE O (G' ⋙ forget GrpCat) := by
  rw [conditionE_iff_lie] at hG hG'' ⊢
  intro T M N _ _ _ _ _ _ _ _
  have c₁ := (liePairHom_comp_mapHom (O := O) (T := T) (M := M) (N := N) i).symm
  have c₂ := (liePairHom_comp_mapHom (O := O) (T := T) (M := M) (N := N) p).symm
  have e := exact_mapHom (O := O) (T := T) (P := M × N) h
  have e' := exact_prodMap (exact_mapHom (O := O) (T := T) (P := M) h)
    (exact_mapHom (O := O) (T := T) (P := N) h)
  have hf := Lie.mapHom_injective (O := O) (T := T) (M := M × N) i h.injective
  have hf' := Prod.map_injective.mpr ⟨Lie.mapHom_injective (O := O) (T := T) (M := M) i h.injective,
    Lie.mapHom_injective (O := O) (T := T) (M := N) i h.injective⟩
  exact bijective_left_of_bijective c₁ c₂ e e' hf hf' (hG T M N) (hG'' T M N)

include h in
/-- **II 5.2.1 (iii)**: if `G'` and `G''` satisfy (E), so does `G`. -/
theorem conditionE_middle (hG' : ConditionE O (G' ⋙ forget GrpCat))
    (hG'' : ConditionE O (G'' ⋙ forget GrpCat)) : ConditionE O (G ⋙ forget GrpCat) := by
  rw [conditionE_iff_lie] at hG' hG'' ⊢
  intro T M N _ _ _ _ _ _ _ _
  have c₁ := (liePairHom_comp_mapHom (O := O) (T := T) (M := M) (N := N) i).symm
  have c₂ := (liePairHom_comp_mapHom (O := O) (T := T) (M := M) (N := N) p).symm
  have e := exact_mapHom (O := O) (T := T) (P := M × N) h
  have e' := exact_prodMap (exact_mapHom (O := O) (T := T) (P := M) h)
    (exact_mapHom (O := O) (T := T) (P := N) h)
  have hf' := Prod.map_injective.mpr ⟨Lie.mapHom_injective (O := O) (T := T) (M := M) i h.injective,
    Lie.mapHom_injective (O := O) (T := T) (M := N) i h.injective⟩
  have hg := lie_surjective (O := O) (T := T) (M := M × N) p h.surjective
  exact bijective_middle_of_bijective c₁ c₂ e e' hf' hg (hG' T M N) (hG'' T M N)

include h in
/-- **II 5.2.1 (iii)**: if `G'` and `G` satisfy (E), so does `G''`. -/
theorem conditionE_right (hG' : ConditionE O (G' ⋙ forget GrpCat))
    (hG : ConditionE O (G ⋙ forget GrpCat)) : ConditionE O (G'' ⋙ forget GrpCat) := by
  rw [conditionE_iff_lie] at hG' hG ⊢
  intro T M N _ _ _ _ _ _ _ _
  have c₁ := (liePairHom_comp_mapHom (O := O) (T := T) (M := M) (N := N) i).symm
  have c₂ := (liePairHom_comp_mapHom (O := O) (T := T) (M := M) (N := N) p).symm
  have e := exact_mapHom (O := O) (T := T) (P := M × N) h
  have e' := exact_prodMap (exact_mapHom (O := O) (T := T) (P := M) h)
    (exact_mapHom (O := O) (T := T) (P := N) h)
  have hg := lie_surjective (O := O) (T := T) (M := M × N) p h.surjective
  have hg' := Prod.map_surjective.mpr ⟨lie_surjective (O := O) (T := T) (M := M) p h.surjective,
    lie_surjective (O := O) (T := T) (M := N) p h.surjective⟩
  exact bijective_right_of_bijective c₁ c₂ e e' hg hg' (hG' T M N) (hG T M N)

end ConditionE

end SGA.SGA3.ExposeII
