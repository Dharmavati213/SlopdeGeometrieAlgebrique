/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.Cohomology.RestrictOpen

/-!
# Cohomology along an open embedding

Let `j : Z ⟶ X` be an open embedding of topological spaces (for instance a homeomorphism), `F` an
abelian sheaf on `X` and `W` an open subset of `Z`. The cohomology `Hⁿ(j(W), F)` of the repository
(`CategoryTheory.Sheaf.H'`, i.e. `Extⁿ(ℤ_{j(W)}, F)` in abelian sheaves on `X`) is isomorphic to
the cohomology `Hⁿ(W, j⁻¹F)` of the restriction `j⁻¹F : W ↦ F(j(W))`
(`Topology.IsOpenEmbedding.sheafPullback`), computed in abelian sheaves on `Z`
(`TopCat.Sheaf.openEmbeddingH'AddEquiv`). Hence, for an abelian sheaf `G` on `Z` with isomorphisms
`G(W) ≅ F(j(W))` natural in `W`, `Hⁿ(W, G) ≅ Hⁿ(j(W), F)`
(`TopCat.Sheaf.H'AddEquivOfIsOpenEmbedding`, `TopCat.Sheaf.subsingleton_H'_iff_of_isOpenEmbedding`).

This generalizes `SGA.Foundations.Cohomology.RestrictOpen` (the inclusion of an open subspace),
with the same proof: the restriction functor is exact, the comparison map
`TopCat.Sheaf.openEmbeddingExt` (restrict an extension class and pull it back along
`ℤ_W ⟶ j⁻¹ ℤ_{j(W)}`) is bijective in degree `0`, and the induction on the degree is dimension
shifting along `0 → F → I → Q → 0` with `I` injective, where `Hⁿ⁺¹(W, j⁻¹I) = 0` by Cartan's
criterion (`j⁻¹I` is a retract of a Godement sheaf on `Z`).

## Main results

* `TopCat.Sheaf.openEmbeddingRestrict`: the restriction functor `j⁻¹` of abelian sheaves, with its
  adjunction to `j_*` and its exactness;
* `TopCat.Sheaf.openEmbeddingExt`, `TopCat.Sheaf.openEmbeddingExt_bijective`,
  `TopCat.Sheaf.openEmbeddingH'AddEquiv`: `Hⁿ(j(W), F) ≃+ Hⁿ(W, j⁻¹F)`;
* `TopCat.Sheaf.H'AddEquivOfIsOpenEmbedding`: `Hⁿ(W, G) ≃+ Hⁿ(j(W), F)` when `G(W) ≅ F(j(W))`
  naturally in `W`; `TopCat.Sheaf.subsingleton_H'_iff_of_isOpenEmbedding` and
  `TopCat.Sheaf.subsingleton_H'_of_isOpenEmbedding` (with the open of `X` given up to equality)
  for the vanishing;
* `TopCat.Sheaf.subsingleton_H'_openEmbeddingRestrict_of_injective`: restrictions of injective
  sheaves along open embeddings are acyclic on all opens.
-/

universe w w' u

noncomputable section

open CategoryTheory Limits TopologicalSpace Opposite Abelian Topology

namespace TopCat.Sheaf

variable {Z X : TopCat.{u}} {j : Z ⟶ X} (hj : IsOpenEmbedding j)

/-- Restriction of abelian sheaves along an open embedding `j : Z ⟶ X`: the sheaf
`W ↦ F(j(W))` on `Z`. -/
abbrev openEmbeddingRestrict :
    CategoryTheory.Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u} ⥤
      CategoryTheory.Sheaf (Opens.grothendieckTopology Z) AddCommGrpCat.{u} :=
  hj.sheafPullback AddCommGrpCat.{u}

/-- Restriction along an open embedding `j` is left adjoint to the direct image along `j`: it is
isomorphic to the inverse image (`Topology.IsOpenEmbedding.sheafPullbackIso`). -/
def openEmbeddingRestrictAdjunction :
    openEmbeddingRestrict hj ⊣ TopCat.Sheaf.pushforward AddCommGrpCat.{u} j :=
  (TopCat.Sheaf.pullbackPushforwardAdjunction AddCommGrpCat.{u} _).ofNatIsoLeft
    (hj.sheafPullbackIso AddCommGrpCat.{u})

instance : PreservesFiniteColimits (openEmbeddingRestrict hj) := by
  have := (openEmbeddingRestrictAdjunction hj).leftAdjoint_preservesColimits
  infer_instance

instance : PreservesFiniteLimits (openEmbeddingRestrict hj) := by
  have := hj.functor_isContinuous
  have : (openEmbeddingRestrict hj).IsRightAdjoint :=
    inferInstanceAs (hj.functor.sheafPushforwardContinuous AddCommGrpCat.{u} _ _).IsRightAdjoint
  infer_instance

instance : (openEmbeddingRestrict hj).Additive :=
  Functor.additive_of_preserves_binary_products _

/-- The canonical morphism `ℤ_W ⟶ j⁻¹ ℤ_{j(W)}` for an open `W` of `Z`: it sends the generator to
the generator. -/
def openEmbeddingFreeHom (W : Opens Z) :
    freeSheaf W ⟶ (openEmbeddingRestrict hj).obj (freeSheaf (hj.functor.obj W)) :=
  (CategoryTheory.Sheaf.freeYonedaSheafHomAddEquiv _ W).symm (freeSheafGen (hj.functor.obj W))

lemma freeYonedaSheafHomAddEquiv_openEmbeddingFreeHom (W : Opens Z) :
    CategoryTheory.Sheaf.freeYonedaSheafHomAddEquiv _ W (openEmbeddingFreeHom hj W) =
      freeSheafGen (hj.functor.obj W) :=
  AddEquiv.apply_symm_apply _ _

/-- On morphisms out of the free sheaves, the comparison is the identity of `F(j(W))`. -/
lemma freeYonedaSheafHomAddEquiv_openEmbeddingFreeHom_comp
    {F : CategoryTheory.Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}} {W : Opens Z}
    (f : freeSheaf (hj.functor.obj W) ⟶ F) :
    CategoryTheory.Sheaf.freeYonedaSheafHomAddEquiv ((openEmbeddingRestrict hj).obj F) W
      (openEmbeddingFreeHom hj W ≫ (openEmbeddingRestrict hj).map f) =
      CategoryTheory.Sheaf.freeYonedaSheafHomAddEquiv F (hj.functor.obj W) f := by
  rw [CategoryTheory.Sheaf.freeYonedaSheafHomAddEquiv_comp,
    freeYonedaSheafHomAddEquiv_openEmbeddingFreeHom, freeYonedaSheafHomAddEquiv_eq_app_gen]
  rfl

/-! ### Restrictions of injective sheaves are acyclic -/

/-- The restriction along `j` of the Godement sheaf of `A` maps to the Godement presheaf of
`A ∘ j` on `Z` (an isomorphism, of which only the retraction is needed). -/
def openEmbeddingGodementToGodement (A : X → AddCommGrpCat.{u}) :
    ((openEmbeddingRestrict hj).obj (godement A)).obj ⟶
      Presheaf.godement (X := Z) (fun z ↦ A (j z)) where
  app W := AddCommGrpCat.ofHom (AddMonoidHom.pi fun z ↦
    Pi.evalAddMonoidHom (fun x : hj.functor.obj W.unop ↦ A x) ⟨j z.1, ⟨z.1, z.2, rfl⟩⟩)
  naturality _ _ _ := rfl

lemma exists_apply_eq_of_mem_functor_obj {W : Opens Z} {x : X} (hx : x ∈ hj.functor.obj W) :
    ∃ z, j z = x := by
  obtain ⟨z, -, rfl⟩ := hx
  exact ⟨z, rfl⟩

lemma choose_mem_of_mem_functor_obj {W : Opens Z} {x : X} (hx : x ∈ hj.functor.obj W) :
    (exists_apply_eq_of_mem_functor_obj hj hx).choose ∈ W := by
  have h := (exists_apply_eq_of_mem_functor_obj hj hx).choose_spec
  have hx' := hx
  obtain ⟨z, hz, hzx⟩ := hx'
  rwa [hj.injective (h.trans hzx.symm)]

/-- The inverse of `TopCat.Sheaf.openEmbeddingGodementToGodement`. -/
def godementToOpenEmbeddingGodement (A : X → AddCommGrpCat.{u}) :
    Presheaf.godement (X := Z) (fun z ↦ A (j z)) ⟶
      ((openEmbeddingRestrict hj).obj (godement A)).obj where
  app W := AddCommGrpCat.ofHom (AddMonoidHom.pi fun x ↦
    (eqToHom (congrArg A (exists_apply_eq_of_mem_functor_obj hj x.2).choose_spec)).hom.comp
      (Pi.evalAddMonoidHom (fun z : W.unop ↦ A (j z.1))
        ⟨(exists_apply_eq_of_mem_functor_obj hj x.2).choose,
          choose_mem_of_mem_functor_obj hj x.2⟩))
  naturality _ _ _ := rfl

lemma eqToHom_apply_godement (A : X → AddCommGrpCat.{u}) {V : Opens X}
    (s : (Presheaf.godement A).obj (op V)) {x y : X} (h : y = x) (hy : y ∈ V) (hx : x ∈ V) :
    (eqToHom (congrArg A h)).hom (s ⟨y, hy⟩) = s ⟨x, hx⟩ := by
  subst h
  rfl

lemma openEmbeddingGodementToGodement_comp (A : X → AddCommGrpCat.{u}) :
    openEmbeddingGodementToGodement hj A ≫ godementToOpenEmbeddingGodement hj A = 𝟙 _ := by
  ext W s
  funext x
  exact eqToHom_apply_godement A s (exists_apply_eq_of_mem_functor_obj hj x.2).choose_spec _ x.2

/-- The Čech complexes of the restriction of an injective sheaf along an open embedding, for
families of opens of `Z`, are exact in positive degrees. -/
theorem cechComplex_openEmbeddingRestrict_exactAt_of_injective
    (I : CategoryTheory.Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}) [Injective I]
    {ι : Type*} (𝒱 : ι → Opens Z) (n : ℕ) :
    (Presheaf.cechComplex 𝒱 ((openEmbeddingRestrict hj).obj I).obj).ExactAt (n + 1) := by
  let i := toGodement I
  let r := Injective.factorThru (𝟙 I) i
  have hir : ((openEmbeddingRestrict hj).map i).hom ≫ ((openEmbeddingRestrict hj).map r).hom =
      𝟙 _ :=
    congrArg (fun φ ↦ φ.hom)
      (show (openEmbeddingRestrict hj).map i ≫ (openEmbeddingRestrict hj).map r = 𝟙 _ by
        rw [← Functor.map_comp, Injective.comp_factorThru, CategoryTheory.Functor.map_id])
  refine Presheaf.cechComplex_exactAt_of_retract 𝒱
    (((openEmbeddingRestrict hj).map i).hom ≫ openEmbeddingGodementToGodement hj _)
    (godementToOpenEmbeddingGodement hj _ ≫ ((openEmbeddingRestrict hj).map r).hom) ?_
    (Presheaf.cechComplex_godement_exactAt (X := Z) _ 𝒱 n)
  rw [Category.assoc, ← Category.assoc (openEmbeddingGodementToGodement hj _),
    openEmbeddingGodementToGodement_comp, Category.id_comp, hir]

variable [HasExt.{w} (CategoryTheory.Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u})]
  [HasExt.{w'} (CategoryTheory.Sheaf (Opens.grothendieckTopology Z) AddCommGrpCat.{u})]

/-- The comparison map on `Ext` groups: restrict an extension class along `j`
(`Ext.mapExactFunctor`) and pull it back along `ℤ_W ⟶ j⁻¹ ℤ_{j(W)}`. -/
def openEmbeddingExt (F : CategoryTheory.Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u})
    (n : ℕ) (W : Opens Z) :
    Ext (freeSheaf (hj.functor.obj W)) F n →+
      Ext (freeSheaf W) ((openEmbeddingRestrict hj).obj F) n :=
  ((Ext.mk₀ (openEmbeddingFreeHom hj W)).precomp _ (zero_add n)).comp
    ((openEmbeddingRestrict hj).mapExtAddHom _ _ n)

lemma openEmbeddingExt_apply
    (F : CategoryTheory.Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u})
    {n : ℕ} {W : Opens Z} (x : Ext (freeSheaf (hj.functor.obj W)) F n) :
    openEmbeddingExt hj F n W x = (Ext.mk₀ (openEmbeddingFreeHom hj W)).comp
      (x.mapExactFunctor (openEmbeddingRestrict hj)) (zero_add n) :=
  rfl

lemma openEmbeddingExt_mk₀
    {F : CategoryTheory.Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}}
    {W : Opens Z} (f : freeSheaf (hj.functor.obj W) ⟶ F) :
    openEmbeddingExt hj F 0 W (Ext.mk₀ f) =
      Ext.mk₀ (openEmbeddingFreeHom hj W ≫ (openEmbeddingRestrict hj).map f) := by
  rw [openEmbeddingExt_apply, Ext.mapExactFunctor_mk₀, Ext.mk₀_comp_mk₀]

lemma openEmbeddingExt_bijective_zero
    (F : CategoryTheory.Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}) (W : Opens Z) :
    Function.Bijective (openEmbeddingExt hj F 0 W) := by
  let g : (freeSheaf (hj.functor.obj W) ⟶ F) →
      (freeSheaf W ⟶ (openEmbeddingRestrict hj).obj F) :=
    fun f ↦ openEmbeddingFreeHom hj W ≫ (openEmbeddingRestrict hj).map f
  have hg : Function.Bijective g := by
    have hcomp :
        (CategoryTheory.Sheaf.freeYonedaSheafHomAddEquiv ((openEmbeddingRestrict hj).obj F) W) ∘
          g = CategoryTheory.Sheaf.freeYonedaSheafHomAddEquiv F (hj.functor.obj W) :=
      funext (freeYonedaSheafHomAddEquiv_openEmbeddingFreeHom_comp hj)
    refine (Function.Bijective.of_comp_iff'
      (CategoryTheory.Sheaf.freeYonedaSheafHomAddEquiv
        ((openEmbeddingRestrict hj).obj F) W).bijective g).mp ?_
    rw [hcomp]
    exact (CategoryTheory.Sheaf.freeYonedaSheafHomAddEquiv F (hj.functor.obj W)).bijective
  have h : ⇑(openEmbeddingExt hj F 0 W) = Ext.mk₀ ∘ g ∘ Ext.homEquiv₀ := by
    funext x
    obtain ⟨f, rfl⟩ := (Ext.mk₀_bijective _ _).2 x
    simp only [Function.comp_apply]
    rw [openEmbeddingExt_mk₀]
    have : Ext.homEquiv₀ (Ext.mk₀ f) = f := by
      rw [← Ext.homEquiv₀_symm_apply, Equiv.apply_symm_apply]
    rw [this]
  rw [h]
  exact (Ext.mk₀_bijective _ _).comp (hg.comp Ext.homEquiv₀.bijective)

/-- The comparison map is natural in the sheaf. -/
lemma openEmbeddingExt_comp_mk₀
    {F G : CategoryTheory.Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}}
    (f : F ⟶ G) {n : ℕ} {W : Opens Z} (x : Ext (freeSheaf (hj.functor.obj W)) F n) :
    openEmbeddingExt hj G n W (x.comp (Ext.mk₀ f) (add_zero n)) =
      (openEmbeddingExt hj F n W x).comp (Ext.mk₀ ((openEmbeddingRestrict hj).map f))
        (add_zero n) := by
  rw [openEmbeddingExt_apply, openEmbeddingExt_apply, Ext.mapExactFunctor_comp,
    Ext.mapExactFunctor_mk₀, Ext.comp_assoc_of_third_deg_zero]

/-- The comparison map is compatible with the connecting maps of a short exact sequence. -/
lemma openEmbeddingExt_comp_extClass
    {S : ShortComplex (CategoryTheory.Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u})}
    (hS : S.ShortExact) {n : ℕ} {W : Opens Z} (x : Ext (freeSheaf (hj.functor.obj W)) S.X₃ n) :
    openEmbeddingExt hj S.X₁ (n + 1) W (x.comp hS.extClass rfl) =
      (openEmbeddingExt hj S.X₃ n W x).comp
        (hS.map_of_exact (openEmbeddingRestrict hj)).extClass rfl := by
  rw [openEmbeddingExt_apply, openEmbeddingExt_apply, Ext.mapExactFunctor_comp,
    Ext.mapExactFunctor_extClass]
  exact (Ext.comp_assoc _ _ _ _ _ (by lia)).symm

omit [HasExt.{w} (CategoryTheory.Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u})] in
/-- The restriction along an open embedding `j : Z ⟶ X` of an injective sheaf on `X` has no
cohomology in positive degrees on the opens of `Z` (Cartan's criterion,
`TopCat.Sheaf.H'_subsingleton_of_forall_cech`). -/
theorem subsingleton_H'_openEmbeddingRestrict_of_injective
    (I : CategoryTheory.Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}) [Injective I]
    (n : ℕ) (W : Opens Z) : Subsingleton (((openEmbeddingRestrict hj).obj I).H' (n + 1) W) :=
  H'_subsingleton_of_forall_cech ((openEmbeddingRestrict hj).obj I)
    (fun _ 𝒱 p ↦ cechComplex_openEmbeddingRestrict_exactAt_of_injective hj I 𝒱 p) n W

/-- The inductive step: dimension shifting along a short exact sequence with injective middle
term. -/
lemma openEmbeddingExt_bijective_succ_of_shortExact
    {S : ShortComplex (CategoryTheory.Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u})}
    (hS : S.ShortExact) [Injective S.X₂] (n : ℕ) (W : Opens Z)
    (h₂ : Function.Bijective (openEmbeddingExt hj S.X₂ n W))
    (h₃ : Function.Bijective (openEmbeddingExt hj S.X₃ n W)) :
    Function.Bijective (openEmbeddingExt hj S.X₁ (n + 1) W) := by
  let hS' := hS.map_of_exact (openEmbeddingRestrict hj)
  have hI : Subsingleton (Ext (freeSheaf W) ((openEmbeddingRestrict hj).obj S.X₂) (n + 1)) :=
    subsingleton_H'_openEmbeddingRestrict_of_injective hj S.X₂ n W
  constructor
  · rw [injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨z, rfl⟩ := Ext.covariant_sequence_exact₁ _ hS x (Ext.eq_zero_of_injective _)
      (n₀ := n) rfl
    rw [openEmbeddingExt_comp_extClass] at hx
    obtain ⟨w', hw'⟩ := Ext.covariant_sequence_exact₃ _ hS' (openEmbeddingExt hj S.X₃ n W z) rfl hx
    obtain ⟨w, rfl⟩ := h₂.2 w'
    have hw'' : openEmbeddingExt hj S.X₃ n W (w.comp (Ext.mk₀ S.g) (add_zero n)) =
        openEmbeddingExt hj S.X₃ n W z :=
      (openEmbeddingExt_comp_mk₀ hj S.g w).trans hw'
    rw [← h₃.1 hw'', Ext.comp_assoc_of_second_deg_zero, hS.comp_extClass, Ext.comp_zero]
  · intro y
    obtain ⟨z', rfl⟩ := Ext.covariant_sequence_exact₁ _ hS' y (@Subsingleton.elim _ hI _ _)
      (n₀ := n) rfl
    obtain ⟨z, rfl⟩ := h₃.2 z'
    exact ⟨z.comp hS.extClass rfl, openEmbeddingExt_comp_extClass hj hS z⟩

/-- **Cohomology along an open embedding**: for an open embedding `j : Z ⟶ X` and an open `W` of
`Z`, the comparison map `Hⁿ(j(W), F) → Hⁿ(W, j⁻¹F)` is bijective. -/
theorem openEmbeddingExt_bijective
    (F : CategoryTheory.Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}) (n : ℕ)
    (W : Opens Z) : Function.Bijective (openEmbeddingExt hj F n W) := by
  induction n generalizing F with
  | zero => exact openEmbeddingExt_bijective_zero hj F W
  | succ n ih =>
    let S := ShortComplex.cokernelSequence (Injective.ι F)
    have hS : S.ShortExact :=
      { exact := ShortComplex.cokernelSequence_exact _
        mono_f := by change Mono (Injective.ι F); infer_instance
        epi_g := by change Epi (cokernel.π (Injective.ι F)); infer_instance }
    have : Injective S.X₂ := inferInstanceAs (Injective (Injective.under F))
    exact openEmbeddingExt_bijective_succ_of_shortExact hj hS n W (ih _) (ih _)

/-- `Hⁿ(j(W), F) ≃+ Hⁿ(W, j⁻¹F)` for an open embedding `j : Z ⟶ X` and an open `W` of `Z`. -/
def openEmbeddingH'AddEquiv
    (F : CategoryTheory.Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}) (n : ℕ)
    (W : Opens Z) :
    F.H' n (hj.functor.obj W) ≃+ ((openEmbeddingRestrict hj).obj F).H' n W :=
  AddEquiv.ofBijective (openEmbeddingExt hj F n W) (openEmbeddingExt_bijective hj F n W)

lemma openEmbeddingH'AddEquiv_apply
    (F : CategoryTheory.Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}) (n : ℕ)
    (W : Opens Z) (x : F.H' n (hj.functor.obj W)) :
    openEmbeddingH'AddEquiv hj F n W x = openEmbeddingExt hj F n W x :=
  rfl

omit [HasExt.{w} (CategoryTheory.Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u})] in
/-- Isomorphic sheaves have isomorphic cohomology. -/
def H'AddEquivOfIso {G G' : CategoryTheory.Sheaf (Opens.grothendieckTopology Z) AddCommGrpCat.{u}}
    (e : G ≅ G') (n : ℕ) (W : Opens Z) : G.H' n W ≃+ G'.H' n W where
  toFun := CategoryTheory.Sheaf.H'.map e.hom n W
  invFun := CategoryTheory.Sheaf.H'.map e.inv n W
  left_inv x := by
    rw [← CategoryTheory.Sheaf.H'.map_comp_apply, e.hom_inv_id,
      CategoryTheory.Sheaf.H'.map_id_apply]
  right_inv x := by
    rw [← CategoryTheory.Sheaf.H'.map_comp_apply, e.inv_hom_id,
      CategoryTheory.Sheaf.H'.map_id_apply]
  map_add' := map_add _

/-- A sheaf `G` on `Z` with isomorphisms `G(W) ≅ F(j(W))` natural in `W` is isomorphic to the
restriction of `F` along the open embedding `j`. -/
def isoOpenEmbeddingRestrict
    {F : CategoryTheory.Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}}
    {G : CategoryTheory.Sheaf (Opens.grothendieckTopology Z) AddCommGrpCat.{u}}
    (e : G.obj ≅ hj.functor.op ⋙ F.obj) : G ≅ (openEmbeddingRestrict hj).obj F :=
  (fullyFaithfulSheafToPresheaf _ _).preimageIso e

/-- **Cohomology along an open embedding**: let `j : Z ⟶ X` be an open embedding, `F` an abelian
sheaf on `X` and `G` an abelian sheaf on `Z` with isomorphisms `G(W) ≅ F(j(W))` natural in the
open `W` of `Z`. Then `Hⁿ(W, G) ≃+ Hⁿ(j(W), F)`. -/
def H'AddEquivOfIsOpenEmbedding
    {F : CategoryTheory.Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}}
    {G : CategoryTheory.Sheaf (Opens.grothendieckTopology Z) AddCommGrpCat.{u}}
    (e : G.obj ≅ hj.functor.op ⋙ F.obj) (n : ℕ) (W : Opens Z) :
    G.H' n W ≃+ F.H' n (hj.functor.obj W) :=
  (H'AddEquivOfIso (isoOpenEmbeddingRestrict hj e) n W).trans
    (openEmbeddingH'AddEquiv hj F n W).symm

/-- Along an open embedding `j : Z ⟶ X`, with `G(W) ≅ F(j(W))` naturally in `W`: `Hⁿ(W, G) = 0`
if and only if `Hⁿ(j(W), F) = 0`. -/
lemma subsingleton_H'_iff_of_isOpenEmbedding
    {F : CategoryTheory.Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}}
    {G : CategoryTheory.Sheaf (Opens.grothendieckTopology Z) AddCommGrpCat.{u}}
    (e : G.obj ≅ hj.functor.op ⋙ F.obj) (n : ℕ) (W : Opens Z) :
    Subsingleton (G.H' n W) ↔ Subsingleton (F.H' n (hj.functor.obj W)) :=
  (H'AddEquivOfIsOpenEmbedding hj e n W).toEquiv.subsingleton_congr

/-- Along an open embedding `j : Z ⟶ X`, with `G(W) ≅ F(j(W))` naturally in `W`: if
`Hⁿ(W, G) = 0` then `Hⁿ(V, F) = 0` for the open `V = j(W)` of `X` (given up to equality of
sets). -/
lemma subsingleton_H'_of_isOpenEmbedding
    {F : CategoryTheory.Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}}
    {G : CategoryTheory.Sheaf (Opens.grothendieckTopology Z) AddCommGrpCat.{u}}
    (e : G.obj ≅ hj.functor.op ⋙ F.obj) (n : ℕ) (W : Opens Z) (V : Opens X)
    (hV : (V : Set X) = j '' W) (h : Subsingleton (G.H' n W)) : Subsingleton (F.H' n V) := by
  obtain rfl : V = hj.functor.obj W := Opens.ext hV
  exact (subsingleton_H'_iff_of_isOpenEmbedding hj e n W).mp h

end TopCat.Sheaf
