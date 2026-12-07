/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.Cohomology.ClosedEmbeddingCohomology
import SGA.Foundations.Cohomology.CechComparison

/-!
# Cohomology over open subsets along a closed embedding

For a closed embedding `i : X ⟶ P` of topological spaces, an abelian sheaf `G` on `X` and an open
`V ⊆ P`, the canonical map `Hⁿ(V, i_* G) → Hⁿ(i⁻¹ V, G)` (`TopCat.Sheaf.cohomologyPullbackMap` of
the counit `i⁻¹ i_* G ⟶ G`, EGA 0_III 12.1.3.1) is bijective
(`TopCat.Sheaf.bijective_cohomologyPullbackMap_counit`), giving
`TopCat.Sheaf.closedEmbeddingH'AddEquiv : Hⁿ(V, i_* G) ≃+ Hⁿ(i⁻¹ V, G)`. This is the version over
an arbitrary open of `TopCat.Sheaf.bijective_globalCohomologyPullbackMap_counit` (the case
`V = P`), with the same proof: in degree `0` both sides are `G(i⁻¹ V)`, and the induction is
dimension shifting, `i_*` being exact and preserving injectives (Godement, *Théorie des
faisceaux*, II.4.9.1; Hartshorne III.2.10).
-/

universe u

noncomputable section

open CategoryTheory Limits TopologicalSpace Opposite Abelian Topology

namespace TopCat.Sheaf

variable {X P : TopCat.{u}} {i : X ⟶ P}

/-- In degree `0`, `Hⁿ(V, i_* G) → Hⁿ(i⁻¹ V, G)` is bijective: both sides are `G(i⁻¹ V)`. -/
lemma bijective_cohomologyPullbackMap_counit_zero
    (G : CategoryTheory.Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}) (V : Opens P) :
    Function.Bijective
      (cohomologyPullbackMap ((abAdjunction i).counit.app G)
        (le_refl ((Opens.map i).obj V)) 0) := by
  have hadj : pullbackAdjoint ((abAdjunction i).counit.app G) = 𝟙 _ := by
    rw [pullbackAdjoint, Adjunction.homEquiv_unit, Adjunction.right_triangle_components]
    rfl
  have key : ∀ x, CategoryTheory.Sheaf.H'.equiv₀ G ((Opens.map i).obj V)
      (cohomologyPullbackMap ((abAdjunction i).counit.app G) (le_refl ((Opens.map i).obj V)) 0 x) =
        CategoryTheory.Sheaf.H'.equiv₀ ((abPushforward i).obj G) V x := fun x ↦ by
    rw [H'_equiv₀_cohomologyPullbackMap]
    change G.obj.map _ ((pullbackAdjoint ((abAdjunction i).counit.app G)).app (op V) _) = _
    rw [hadj]
    erw [show (homOfLE (le_refl ((Opens.map i).obj V))).op = 𝟙 (op ((Opens.map i).obj V)) from rfl,
      CategoryTheory.Functor.map_id]
    rfl
  refine ⟨fun x y hxy ↦ ?_, fun y ↦ ?_⟩
  · apply (CategoryTheory.Sheaf.H'.equiv₀ ((abPushforward i).obj G) V).injective
    rw [← key, ← key, hxy]
  · refine ⟨(CategoryTheory.Sheaf.H'.equiv₀ ((abPushforward i).obj G) V).symm
      (CategoryTheory.Sheaf.H'.equiv₀ G ((Opens.map i).obj V) y), ?_⟩
    apply (CategoryTheory.Sheaf.H'.equiv₀ G ((Opens.map i).obj V)).injective
    rw [key]
    exact AddEquiv.apply_symm_apply _ _

/-- The inductive step: dimension shifting along a short exact sequence with injective middle
term. -/
lemma bijective_cohomologyPullbackMap_counit_succ (hi : IsClosedEmbedding i)
    {S : ShortComplex (CategoryTheory.Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u})}
    (hS : S.ShortExact) [Injective S.X₂] (V : Opens P) (n : ℕ)
    (h₂ : Function.Bijective (cohomologyPullbackMap ((abAdjunction i).counit.app S.X₂)
      (le_refl ((Opens.map i).obj V)) n))
    (h₃ : Function.Bijective (cohomologyPullbackMap ((abAdjunction i).counit.app S.X₃)
      (le_refl ((Opens.map i).obj V)) n)) :
    Function.Bijective (cohomologyPullbackMap ((abAdjunction i).counit.app S.X₁)
      (le_refl ((Opens.map i).obj V)) (n + 1)) := by
  have hS' := shortExact_map_abPushforward hi hS
  have : Injective (S.map (abPushforward i)).X₂ := injective_abPushforward_obj S.X₂
  have hδ : ∀ (p : ℕ) (x : (S.map (abPushforward i)).X₃.H' p V),
      cohomologyPullbackMap ((abAdjunction i).counit.app S.X₁) (le_refl ((Opens.map i).obj V))
          (p + 1) (x.comp hS'.extClass rfl) =
        (cohomologyPullbackMap ((abAdjunction i).counit.app S.X₃)
          (le_refl ((Opens.map i).obj V)) p x).comp hS.extClass rfl :=
    fun p x ↦ cohomologyPullbackMap_H'δ hS' hS (counitShortComplex i S) (le_refl _) p x
  have hnat (x : ((abPushforward i).obj S.X₂).H' n V) :
      cohomologyPullbackMap ((abAdjunction i).counit.app S.X₃) (le_refl ((Opens.map i).obj V)) n
          (x.comp (Ext.mk₀ ((abPushforward i).map S.g)) (add_zero n)) =
        (cohomologyPullbackMap ((abAdjunction i).counit.app S.X₂)
          (le_refl ((Opens.map i).obj V)) n x).comp (Ext.mk₀ S.g) (add_zero n) :=
    cohomologyPullbackMap_naturality ((abPushforward i).map S.g) S.g _ _
      ((abAdjunction i).counit.naturality S.g) (le_refl _) x
  constructor
  · rw [injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨z, rfl⟩ := Ext.covariant_sequence_exact₁ _ hS' x (Ext.eq_zero_of_injective _)
      (n₀ := n) rfl
    have hx' := (hδ n z).symm.trans hx
    obtain ⟨w', hw'⟩ := Ext.covariant_sequence_exact₃ _ hS
      (cohomologyPullbackMap ((abAdjunction i).counit.app S.X₃)
        (le_refl ((Opens.map i).obj V)) n z) rfl hx'
    obtain ⟨w, rfl⟩ := h₂.2 w'
    have hw'' := (hnat w).trans hw'
    rw [← h₃.1 hw'']
    erw [Ext.comp_assoc_of_second_deg_zero, hS'.comp_extClass, Ext.comp_zero]
    rfl
  · intro y
    obtain ⟨z', rfl⟩ := Ext.covariant_sequence_exact₁ _ hS y (Ext.eq_zero_of_injective _)
      (n₀ := n) rfl
    obtain ⟨z, rfl⟩ := h₃.2 z'
    exact ⟨z.comp hS'.extClass rfl, hδ n z⟩

/-- **Cohomology over an open subset along a closed embedding.** For a closed embedding
`i : X ⟶ P`, an abelian sheaf `G` on `X` and an open `V ⊆ P`, the map
`Hⁿ(V, i_* G) → Hⁿ(i⁻¹ V, G)` induced by the counit `i⁻¹ i_* G ⟶ G` is bijective. -/
theorem bijective_cohomologyPullbackMap_counit (hi : IsClosedEmbedding i) (n : ℕ)
    (G : CategoryTheory.Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}) (V : Opens P) :
    Function.Bijective
      (cohomologyPullbackMap ((abAdjunction i).counit.app G)
        (le_refl ((Opens.map i).obj V)) n) := by
  induction n generalizing G with
  | zero => exact bijective_cohomologyPullbackMap_counit_zero G V
  | succ n ih =>
    let S := ShortComplex.cokernelSequence (Injective.ι G)
    have hS : S.ShortExact :=
      { exact := ShortComplex.cokernelSequence_exact _
        mono_f := by change Mono (Injective.ι G); infer_instance
        epi_g := by change Epi (cokernel.π (Injective.ι G)); infer_instance }
    have : Injective S.X₂ := inferInstanceAs (Injective (Injective.under G))
    exact bijective_cohomologyPullbackMap_counit_succ hi hS V n (ih _) (ih _)

/-- **Cohomology along a closed embedding**: `Hⁿ(V, i_* G) ≃+ Hⁿ(i⁻¹ V, G)` for a closed
embedding `i : X ⟶ P`, an abelian sheaf `G` on `X` and an open `V ⊆ P`. -/
def closedEmbeddingH'AddEquiv (hi : IsClosedEmbedding i)
    (G : CategoryTheory.Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}) (n : ℕ)
    (V : Opens P) : ((abPushforward i).obj G).H' n V ≃+ G.H' n ((Opens.map i).obj V) :=
  AddEquiv.ofBijective
    (cohomologyPullbackMap ((abAdjunction i).counit.app G) (le_refl ((Opens.map i).obj V)) n).hom
    (bijective_cohomologyPullbackMap_counit hi n G V)

lemma closedEmbeddingH'AddEquiv_apply (hi : IsClosedEmbedding i)
    (G : CategoryTheory.Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}) (n : ℕ)
    (V : Opens P) (x : ((abPushforward i).obj G).H' n V) :
    closedEmbeddingH'AddEquiv hi G n V x =
      cohomologyPullbackMap ((abAdjunction i).counit.app G) (le_refl ((Opens.map i).obj V)) n x :=
  rfl

/-! ### Compatibility with restriction -/

section Restriction

variable {Z : TopCat.{u}}

/-- The morphism `ℤ_{U'} ⟶ ℤ_U` of free abelian sheaves for `U' ≤ U`. -/
private noncomputable abbrev freeYonedaMap {U' U : Opens Z} (h : U' ≤ U) :
    freeYoneda U' ⟶ freeYoneda U :=
  (presheafToSheaf _ _).map (Functor.whiskerRight (yoneda.map (homOfLE h)) AddCommGrpCat.free)

private lemma freeYonedaSheafHomAddEquiv_freeYonedaMap_comp
    (F : CategoryTheory.Sheaf (Opens.grothendieckTopology Z) AddCommGrpCat.{u})
    {U' U : Opens Z} (h : U' ≤ U) (φ : freeYoneda U ⟶ F) :
    CategoryTheory.Sheaf.freeYonedaSheafHomAddEquiv F U' (freeYonedaMap h ≫ φ) =
      F.obj.map (homOfLE h).op (CategoryTheory.Sheaf.freeYonedaSheafHomAddEquiv F U φ) := by
  simp only [CategoryTheory.Sheaf.freeYonedaSheafHomAddEquiv, AddEquiv.trans_apply,
    Adjunction.homAddEquiv_apply, CategoryTheory.Sheaf.freeYonedaHomAddEquiv_apply,
    Adjunction.homEquiv_naturality_left]
  set ψ := (sheafificationAdjunction (Opens.grothendieckTopology Z) AddCommGrpCat.{u}).homEquiv
    _ _ φ
  have e := NatTrans.naturality_apply ψ (homOfLE h).op (FreeAbelianGroup.of (𝟙 U))
  refine Eq.trans ?_ e
  change ψ.app (op U') ((Functor.whiskerRight (yoneda.map (homOfLE h)) AddCommGrpCat.free).app
    (op U') (FreeAbelianGroup.of (𝟙 U'))) = ψ.app (op U')
      ((yoneda.obj U ⋙ AddCommGrpCat.free).map (homOfLE h).op (FreeAbelianGroup.of (𝟙 U)))
  congr 1


private lemma freeYonedaSheafHomAddEquiv_eq_app
    (K : CategoryTheory.Sheaf (Opens.grothendieckTopology Z) AddCommGrpCat.{u}) (W : Opens Z)
    (φ : freeYoneda W ⟶ K) :
    CategoryTheory.Sheaf.freeYonedaSheafHomAddEquiv K W φ =
      φ.hom.app (op W) (freeYonedaSection W) := by
  have := CategoryTheory.Sheaf.freeYonedaSheafHomAddEquiv_comp W (𝟙 _) φ
  rwa [Category.id_comp] at this

private lemma sheaf_map_map
    (K : CategoryTheory.Sheaf (Opens.grothendieckTopology Z) AddCommGrpCat.{u})
    {U V W : (Opens Z)ᵒᵖ} (i : U ⟶ V) (j : V ⟶ W) (k : U ⟶ W) (x : K.obj.obj U) :
    K.obj.map j (K.obj.map i x) = K.obj.map k x := by
  rw [← ConcreteCategory.comp_apply, ← K.obj.map_comp,
    show i ≫ j = k from Quiver.Hom.unop_inj (Subsingleton.elim _ _)]

variable {A B : TopCat.{u}} {f : A ⟶ B}

private lemma freeYonedaPullback_comp_map {W W₁ : Opens B} {W' W'₁ : Opens A}
    (h : W' ≤ (Opens.map f).obj W) (h₁ : W'₁ ≤ (Opens.map f).obj W₁) (hW : W₁ ≤ W)
    (hW' : W'₁ ≤ W') :
    freeYonedaPullback h₁ ≫ (abPullback f).map (freeYonedaMap hW) =
      freeYonedaMap hW' ≫ freeYonedaPullback h := by
  apply (CategoryTheory.Sheaf.freeYonedaSheafHomAddEquiv _ W'₁).injective
  rw [freeYonedaSheafHomAddEquiv_freeYonedaMap_comp,
    CategoryTheory.Sheaf.freeYonedaSheafHomAddEquiv_comp, freeYonedaSheafHomAddEquiv_eq_app,
    freeYonedaSheafHomAddEquiv_eq_app, freeYonedaPullback_app, freeYonedaPullback_app]
  have e1 := NatTrans.naturality_apply ((abPullback f).map (freeYonedaMap hW)).hom (homOfLE h₁).op
    (((abAdjunction f).unit.app (freeYoneda W₁)).hom.app (op W₁) (freeYonedaSection W₁))
  have e2 := congrArg (fun φ ↦ φ.hom.app (op W₁) (freeYonedaSection W₁))
    ((abAdjunction f).unit.naturality (freeYonedaMap hW))
  simp only [Functor.id_map, ObjectProperty.FullSubcategory.comp_hom, NatTrans.comp_app,
    ConcreteCategory.comp_apply] at e2
  have e3 : (freeYonedaMap hW).hom.app (op W₁) (freeYonedaSection W₁) =
      (freeYoneda W).obj.map (homOfLE hW).op (freeYonedaSection W) := by
    rw [← freeYonedaSheafHomAddEquiv_eq_app, ← Category.comp_id (freeYonedaMap hW),
      freeYonedaSheafHomAddEquiv_freeYonedaMap_comp]
    rfl
  have e4 := NatTrans.naturality_apply ((abAdjunction f).unit.app (freeYoneda W)).hom
    (homOfLE hW).op (freeYonedaSection W)
  erw [e1, ← e2, e3, e4]
  exact (sheaf_map_map _ _ _ (homOfLE (hW'.trans h)).op _).trans
    (sheaf_map_map _ _ _ _ _).symm


variable {F : CategoryTheory.Sheaf (Opens.grothendieckTopology B) AddCommGrpCat.{u}}
  {G : CategoryTheory.Sheaf (Opens.grothendieckTopology A) AddCommGrpCat.{u}}

/-- `cohomologyPullbackMap` commutes with the restriction maps of cohomology. -/
lemma cohomologyPullbackMap_restrict (g : (abPullback f).obj F ⟶ G) {W W₁ : Opens B}
    {W' W'₁ : Opens A} (h : W' ≤ (Opens.map f).obj W) (h₁ : W'₁ ≤ (Opens.map f).obj W₁)
    (hW : W₁ ≤ W) (hW' : W'₁ ≤ W') {p : ℕ} (x : F.H' p W) :
    cohomologyPullbackMap g h₁ p ((F.cohomologyPresheaf p).map (homOfLE hW).op x) =
      (G.cohomologyPresheaf p).map (homOfLE hW').op (cohomologyPullbackMap g h p x) := by
  have key (y : Ext (freeYoneda W) F p) :
      (Ext.mk₀ (freeYonedaPullback h₁)).comp ((Ext.mapExactFunctor (abPullback f)
        ((Ext.mk₀ (freeYonedaMap hW)).comp y (zero_add p))).comp (Ext.mk₀ g) (add_zero p))
          (zero_add p) =
      (Ext.mk₀ (freeYonedaMap hW')).comp ((Ext.mk₀ (freeYonedaPullback h)).comp
        ((Ext.mapExactFunctor (abPullback f) y).comp (Ext.mk₀ g) (add_zero p)) (zero_add p))
          (zero_add p) := by
    rw [Ext.mapExactFunctor_comp, Ext.mapExactFunctor_mk₀, Ext.comp_assoc_of_third_deg_zero,
      Ext.mk₀_comp_mk₀_assoc, Ext.mk₀_comp_mk₀_assoc, freeYonedaPullback_comp_map h h₁ hW hW']
  exact key x

end Restriction

/-- `closedEmbeddingH'AddEquiv` is compatible with the restriction maps of cohomology: for opens
`V' ≤ V` of `P`, restricting from `V` to `V'` corresponds to restricting from `i⁻¹ V` to
`i⁻¹ V'`. -/
lemma closedEmbeddingH'AddEquiv_restrict (hi : IsClosedEmbedding i)
    (G : CategoryTheory.Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}) (n : ℕ)
    {V V' : Opens P} (h : V' ≤ V) (x : ((abPushforward i).obj G).H' n V) :
    closedEmbeddingH'AddEquiv hi G n V'
        ((((abPushforward i).obj G).cohomologyPresheaf n).map (homOfLE h).op x) =
      (G.cohomologyPresheaf n).map (homOfLE ((Opens.map i).monotone h)).op
        (closedEmbeddingH'AddEquiv hi G n V x) :=
  cohomologyPullbackMap_restrict _ _ _ h _ x

end TopCat.Sheaf
