/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeXIII.RelativeAbhyankarMaximalFibre
import SGA.SGA1.ExposeXIII.CohomologicalProperness
import SGA.Foundations.Etale.SectionMapTorsor
import SGA.Foundations.Etale.InverseImageMap
import SGA.Foundations.Etale.LocallyConstant

/-!
# A model of a sheaf of groups, from a model of its underlying sheaf of sets

This file is a tool for XIII 2.9 over a base which is not noetherian.

Let `m : T' ⟶ T₁` and `n : T₁ ⟶ T₀`, and let `F` be a sheaf of groups on `T'` whose underlying sheaf of sets is represented by
`W ×_{T₀} T'`, for a finite étale `T₀`-scheme `W`. A section of `F` over an étale `X ×_{T₁} T'` "comes from `T₁`" if it is given by a
`T₀`-morphism `X ⟶ W`. Suppose that these sections form a subgroup for every `X` (`IsModelGroup`). Then they form a sheaf of groups
`modelGroup` on `T₁`:

* its underlying sheaf of sets is represented by `W ×_{T₀} T₁` (`modelGroupIso`), if every maximal point of `T₁` comes from `T'`
  (two morphisms `X ⟶ W` which agree on `X ×_{T₁} T'` are equal: `eq_of_pullback_fst_comp_eq`);
* `F` is its inverse image, as a sheaf of groups (`isInverseImage_modelSectionMap`, `isGroupMap_modelSectionMap`).

The three conditions of `IsModelGroup` follow from three "universal" sections over some stage `T_a` between `T₁` and `T₀`
(`one_mem_modelSet_of_section`, `inv_mem_modelSet_of_section`, `mul_mem_modelSet_of_section`). In the application, `T₁` is a finite stage of a
limit `T' = lim T_i`, and the universal sections come from a finite stage by Stacks 01ZC.
-/

universe u

open CategoryTheory Limits Opposite AlgebraicGeometry
open AlgebraicGeometry.Scheme (etaleYoneda SectionMap)

-- See the comment in `SGA.Foundations.Etale.Functoriality`.
set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace SGA.SGA1.ExposeXIII

section MaximalPoints

/-- The generic point of an irreducible component has no strict generization. -/
lemma isMaximalPointOf_of_mem_genericPoints {Z : Type*} [TopologicalSpace Z] [T0Space Z] {x : Z}
    (hx : x ∈ genericPoints Z) : IsMaximalPointOf Set.univ x := by
  have hx' : Maximal IsIrreducible (closure {x}) := hx
  refine ⟨trivial, fun z _ hz ↦ ?_⟩
  have h₁ : closure {x} ⊆ closure {z} := specializes_iff_closure_subset.1 hz
  have h₂ : closure {z} ⊆ closure {x} := hx'.2 isIrreducible_singleton.closure h₁
  exact (hz.antisymm (specializes_iff_closure_subset.2 h₂)).eq

end MaximalPoints

section Agreement

variable {X Q T : Scheme.{u}} (π : Q ⟶ T) [Etale π] {a b : X ⟶ Q} (h : a ≫ π = b ≫ π)

/-- The open subscheme where two `T`-morphisms `a b : X ⟶ Q` to an étale `T`-scheme agree: the inverse image of the diagonal of `Q`, which
is open. -/
def agreementOpens : X.Opens :=
  ⟨pullback.lift a b h ⁻¹' Set.range (pullback.diagonal π),
    (pullback.diagonal π).isOpenEmbedding.isOpen_range.preimage (pullback.lift a b h).continuous⟩

variable {π}

lemma mem_agreementOpens {Z : Scheme.{u}} (z : Z ⟶ X) (hz : z ≫ a = z ≫ b) (p : Z) : z p ∈ agreementOpens π h := by
  change pullback.lift a b h (z p) ∈ Set.range (pullback.diagonal π)
  refine ⟨(z ≫ a) p, ?_⟩
  have e : (z ≫ a) ≫ pullback.diagonal π = z ≫ pullback.lift a b h := by
    apply pullback.hom_ext <;> simp [hz]
  have := congrArg (fun φ ↦ φ p) e
  simp only [Scheme.Hom.comp_apply] at this
  exact this

lemma agreementOpens_ι_comp_eq : (agreementOpens π h).ι ≫ a = (agreementOpens π h).ι ≫ b := by
  let U := agreementOpens π h
  have hU : Set.range (U.ι ≫ pullback.lift a b h) ⊆ Set.range (pullback.diagonal π) := by
    rintro _ ⟨x, rfl⟩
    exact x.2
  let l := IsOpenImmersion.lift (pullback.diagonal π) (U.ι ≫ pullback.lift a b h) hU
  have hl : l ≫ pullback.diagonal π = U.ι ≫ pullback.lift a b h := IsOpenImmersion.lift_fac _ _ _
  have h₁ := congrArg (· ≫ pullback.fst π π) hl
  have h₂ := congrArg (· ≫ pullback.snd π π) hl
  simp only [Category.assoc, pullback.diagonal_fst, pullback.diagonal_snd, Category.comp_id, pullback.lift_fst,
    pullback.lift_snd] at h₁ h₂
  rw [← h₁, h₂]

lemma isClosed_agreementOpens [IsSeparated π] : IsClosed (agreementOpens π h : Set X) :=
  (pullback.diagonal π).isClosedEmbedding.isClosed_range.preimage (pullback.lift a b h).continuous

lemma eq_of_forall_mem_agreementOpens (hall : ∀ x, x ∈ agreementOpens π h) : a = b := by
  have hU : Set.range (pullback.lift a b h) ⊆ Set.range (pullback.diagonal π) := by
    rintro _ ⟨x, rfl⟩
    exact hall x
  let l := IsOpenImmersion.lift (pullback.diagonal π) (pullback.lift a b h) hU
  have hl : l ≫ pullback.diagonal π = pullback.lift a b h := IsOpenImmersion.lift_fac _ _ _
  have h₁ := congrArg (· ≫ pullback.fst π π) hl
  have h₂ := congrArg (· ≫ pullback.snd π π) hl
  simp only [Category.assoc, pullback.diagonal_fst, pullback.diagonal_snd, Category.comp_id, pullback.lift_fst,
    pullback.lift_snd] at h₁ h₂
  rw [← h₁, h₂]

include h in
/-- Let `m : T' ⟶ T₁` meet every maximal point of `T₁`, and `w : X ⟶ T₁` be flat. Two `T`-morphisms `a b : X ⟶ Q` to an étale separated
`T`-scheme which agree on `X ×_{T₁} T'` are equal: the set where they agree is open and closed, and it contains the generic points of
`X`. -/
theorem eq_of_pullback_fst_comp_eq [IsSeparated π] {T₁ T' : Scheme.{u}} (w : X ⟶ T₁) [Flat w] (m : T' ⟶ T₁)
    (hm : ∀ t : T₁, IsMaximalPointOf Set.univ t → t ∈ Set.range m)
    (hab : pullback.fst w m ≫ a = pullback.fst w m ≫ b) : a = b := by
  refine eq_of_forall_mem_agreementOpens h fun p ↦ ?_
  have hsub : genericPoints X ⊆ agreementOpens π h := by
    intro g hg
    obtain ⟨t, ht⟩ := hm _ (isMaximalPointOf_of_flat w (isMaximalPointOf_of_mem_genericPoints hg))
    obtain ⟨z, hz, -⟩ := Scheme.Pullback.exists_preimage_pullback (f := w) (g := m) g t ht.symm
    rw [← hz]
    exact mem_agreementOpens h (pullback.fst w m) hab z
  have hcl := (isClosed_agreementOpens h).closure_subset_iff.2 hsub
  rw [genericPoints.closure] at hcl
  exact hcl (Set.mem_univ p)

end Agreement

section Sections

variable {T' T₀ : Scheme.{u}} (q : T' ⟶ T₀) (W : T₀.Etale) {F : T'.Etaleᵒᵖ ⥤ GrpCat.{u}}
  {hF : Presieve.IsSheaf T'.smallEtaleTopology (F ⋙ forget GrpCat)}
  (ε : (etaleYoneda T').obj ((Scheme.Etale.pullback q).obj W) ≅ groupSheaf hF)

/-- The section of `F` over `P` given by a `T₀`-morphism `α : P ⟶ W`. -/
def modelSection (P : T'.Etale) (α : P.left ⟶ W.left) (hα : α ≫ W.hom = P.hom ≫ q) : F.obj (op P) :=
  ε.hom.hom.app (op P) (MorphismProperty.Over.homMk (pullback.lift α P.hom hα) (pullback.lift_snd _ _ _))

variable {q W ε}

lemma modelSection_congr {P : T'.Etale} {α α' : P.left ⟶ W.left} (hα : α ≫ W.hom = P.hom ≫ q) (hα' : α' ≫ W.hom = P.hom ≫ q)
    (h : α = α') : modelSection q W ε P α hα = modelSection q W ε P α' hα' := by
  subst h
  rfl

lemma map_modelSection {P P' : T'.Etale} (φ : P' ⟶ P) (α : P.left ⟶ W.left) (hα : α ≫ W.hom = P.hom ≫ q) :
    F.map φ.op (modelSection q W ε P α hα) =
      modelSection q W ε P' (φ.left ≫ α) (by rw [Category.assoc, hα, ← Category.assoc, MorphismProperty.Over.w φ]) := by
  let s : P ⟶ (Scheme.Etale.pullback q).obj W :=
    MorphismProperty.Over.homMk (pullback.lift α P.hom hα) (pullback.lift_snd _ _ _)
  have h₁ := NatTrans.naturality_apply ε.hom.hom φ.op s
  refine h₁.symm.trans (congrArg (ε.hom.hom.app (op P')) ?_)
  change φ ≫ s = _
  apply MorphismProperty.Over.Hom.ext
  apply pullback.hom_ext
  · change (φ.left ≫ pullback.lift α P.hom hα) ≫ pullback.fst W.hom q = _
    simp
  · change (φ.left ≫ pullback.lift α P.hom hα) ≫ pullback.snd W.hom q = _
    simp [MorphismProperty.Over.w φ]

lemma modelSection_injective {P : T'.Etale} {α α' : P.left ⟶ W.left} (hα : α ≫ W.hom = P.hom ≫ q)
    (hα' : α' ≫ W.hom = P.hom ≫ q) (h : modelSection q W ε P α hα = modelSection q W ε P α' hα') : α = α' := by
  have hinv (s : P ⟶ (Scheme.Etale.pullback q).obj W) : ε.inv.hom.app (op P) (ε.hom.hom.app (op P) s) = s :=
    congrArg (fun ψ ↦ ψ.hom.app (op P) s) ε.hom_inv_id
  have h₁ := congrArg (ε.inv.hom.app (op P)) h
  unfold modelSection at h₁
  rw [hinv, hinv] at h₁
  have h₂ := congrArg (fun s : P ⟶ (Scheme.Etale.pullback q).obj W ↦ s.left ≫ pullback.fst W.hom q) h₁
  simpa using h₂

lemma exists_modelSection_eq (P : T'.Etale) (g : F.obj (op P)) :
    ∃ (α : P.left ⟶ W.left) (hα : α ≫ W.hom = P.hom ≫ q), modelSection q W ε P α hα = g := by
  let s : P ⟶ (Scheme.Etale.pullback q).obj W := ε.inv.hom.app (op P) g
  have hs : s.left ≫ pullback.snd W.hom q = P.hom := MorphismProperty.Over.w s
  have hα : (s.left ≫ pullback.fst W.hom q) ≫ W.hom = P.hom ≫ q := by
    rw [Category.assoc, pullback.condition, reassoc_of% hs]
  refine ⟨_, hα, ?_⟩
  have hhom : (MorphismProperty.Over.homMk (pullback.lift _ P.hom hα) (pullback.lift_snd _ _ _) :
      P ⟶ (Scheme.Etale.pullback q).obj W) = s := by
    apply MorphismProperty.Over.Hom.ext
    apply pullback.hom_ext
    · simp
    · simp [hs]
  unfold modelSection
  rw [hhom]
  exact congrArg (fun ψ ↦ ψ.hom.app (op P) g) ε.inv_hom_id

end Sections

section Stage

variable {T' T₀ T₁ : Scheme.{u}} (q : T' ⟶ T₀) (W : T₀.Etale) {F : T'.Etaleᵒᵖ ⥤ GrpCat.{u}}
  {hF : Presieve.IsSheaf T'.smallEtaleTopology (F ⋙ forget GrpCat)}
  (ε : (etaleYoneda T').obj ((Scheme.Etale.pullback q).obj W) ≅ groupSheaf hF) (n : T₁ ⟶ T₀) (m : T' ⟶ T₁) (hmn : m ≫ n = q)

include hmn in
lemma modelSection_cond {X : T₁.Etale} {α : X.left ⟶ W.left} (hα : α ≫ W.hom = X.hom ≫ n) :
    (pullback.fst X.hom m ≫ α) ≫ W.hom = ((Scheme.Etale.pullback m).obj X).hom ≫ q := by
  change _ = pullback.snd X.hom m ≫ q
  rw [Category.assoc, hα, pullback.condition_assoc, hmn]

/-- The sections of `F` over `X ×_{T₁} T'` which come from a `T₀`-morphism `X ⟶ W`. -/
def modelSet (X : T₁.Etale) : Set (F.obj (op ((Scheme.Etale.pullback m).obj X))) :=
  {g | ∃ (α : X.left ⟶ W.left) (hα : α ≫ W.hom = X.hom ≫ n),
    modelSection q W ε _ (pullback.fst X.hom m ≫ α) (modelSection_cond q W n m hmn hα) = g}

/-- The sections which come from `T₁` form a subgroup, for every étale `T₁`-scheme. -/
structure IsModelGroup : Prop where
  one_mem (X : T₁.Etale) : 1 ∈ modelSet q W ε n m hmn X
  inv_mem (X : T₁.Etale) {g : F.obj (op ((Scheme.Etale.pullback m).obj X))} :
    g ∈ modelSet q W ε n m hmn X → g⁻¹ ∈ modelSet q W ε n m hmn X
  mul_mem (X : T₁.Etale) {g g' : F.obj (op ((Scheme.Etale.pullback m).obj X))} :
    g ∈ modelSet q W ε n m hmn X → g' ∈ modelSet q W ε n m hmn X → g * g' ∈ modelSet q W ε n m hmn X

variable {q W ε n m hmn}

lemma map_mem_modelSet {X Y : T₁.Etale} (φ : Y ⟶ X) {g : F.obj (op ((Scheme.Etale.pullback m).obj X))}
    (hg : g ∈ modelSet q W ε n m hmn X) : F.map ((Scheme.Etale.pullback m).map φ).op g ∈ modelSet q W ε n m hmn Y := by
  obtain ⟨α, hα, rfl⟩ := hg
  refine ⟨φ.left ≫ α, by rw [Category.assoc, hα, ← Category.assoc, MorphismProperty.Over.w φ], ?_⟩
  rw [map_modelSection]
  exact modelSection_congr _ _ (by rw [Scheme.Etale.pullback_map_left_fst_assoc])

variable (H : IsModelGroup q W ε n m hmn)

/-- The subgroup of the sections which come from `T₁`. -/
def modelSubgroup (X : T₁.Etale) : Subgroup (F.obj (op ((Scheme.Etale.pullback m).obj X))) where
  carrier := modelSet q W ε n m hmn X
  one_mem' := H.one_mem X
  mul_mem' := H.mul_mem X
  inv_mem' := H.inv_mem X

/-- The sheaf of groups on `T₁` given by the sections which come from `T₁`. -/
def modelGroup : T₁.Etaleᵒᵖ ⥤ GrpCat.{u} where
  obj X := GrpCat.of (modelSubgroup H X.unop)
  map {X Y} φ := GrpCat.ofHom (MonoidHom.codRestrict
    ((F.map ((Scheme.Etale.pullback m).map φ.unop).op).hom.comp (modelSubgroup H X.unop).subtype)
    (modelSubgroup H Y.unop) fun g ↦ map_mem_modelSet (hmn := hmn) φ.unop g.2)
  map_id X := by
    ext g
    change F.map ((Scheme.Etale.pullback m).map (𝟙 X.unop)).op g.1 = g.1
    rw [CategoryTheory.Functor.map_id, op_id, CategoryTheory.Functor.map_id]
    rfl
  map_comp {X Y Z} φ ψ := by
    ext g
    change F.map ((Scheme.Etale.pullback m).map (ψ.unop ≫ φ.unop)).op g.1 =
      F.map ((Scheme.Etale.pullback m).map ψ.unop).op (F.map ((Scheme.Etale.pullback m).map φ.unop).op g.1)
    rw [CategoryTheory.Functor.map_comp, op_comp, CategoryTheory.Functor.map_comp]
    rfl

/-- The value in `F` of a section of `modelGroup`. -/
def modelGroupVal {X : T₁.Etale} (g : (modelGroup H).obj (op X)) : F.obj (op ((Scheme.Etale.pullback m).obj X)) :=
  (show modelSubgroup H X from g).1

lemma modelGroupVal_mem {X : T₁.Etale} (g : (modelGroup H).obj (op X)) : modelGroupVal H g ∈ modelSet q W ε n m hmn X :=
  (show modelSubgroup H X from g).2

/-- The section of `modelGroup` given by a section of `F` which comes from `T₁`. -/
def modelGroupMk {X : T₁.Etale} (g : F.obj (op ((Scheme.Etale.pullback m).obj X))) (hg : g ∈ modelSet q W ε n m hmn X) :
    (modelGroup H).obj (op X) :=
  (⟨g, hg⟩ : modelSubgroup H X)

lemma modelGroupVal_mk {X : T₁.Etale} (g : F.obj (op ((Scheme.Etale.pullback m).obj X))) (hg : g ∈ modelSet q W ε n m hmn X) :
    modelGroupVal H (modelGroupMk H g hg) = g :=
  rfl

lemma modelGroupVal_injective {X : T₁.Etale} {g g' : (modelGroup H).obj (op X)} (h : modelGroupVal H g = modelGroupVal H g') :
    g = g' := by
  change (show modelSubgroup H X from g) = show modelSubgroup H X from g'
  exact Subtype.ext h

lemma modelGroupVal_map {X Y : T₁.Etale} (φ : Y ⟶ X) (g : (modelGroup H).obj (op X)) :
    modelGroupVal H ((modelGroup H).map φ.op g) = F.map ((Scheme.Etale.pullback m).map φ).op (modelGroupVal H g) :=
  rfl

lemma modelGroupVal_mul {X : T₁.Etale} (g g' : (modelGroup H).obj (op X)) :
    modelGroupVal H (g * g') = modelGroupVal H g * modelGroupVal H g' :=
  rfl

/-- The map of sections from `modelGroup` to `F`: the inclusion. -/
def modelSectionMap : SectionMap m (modelGroup H ⋙ forget GrpCat) (F ⋙ forget GrpCat) :=
  SectionMap.ofFamily (fun _ g ↦ modelGroupVal H g) fun _ _ φ g ↦ (modelGroupVal_map H φ g).symm

lemma modelSectionMap_app {X : T₁.Etale} {V : T'.Etale} (k : V.left ⟶ X.left) (hk : k ≫ X.hom = V.hom ≫ m)
    (g : (modelGroup H).obj (op X)) :
    (modelSectionMap H).app k hk g = F.map (Scheme.Etale.toPullback k hk).op (modelGroupVal H g) :=
  rfl

lemma isGroupMap_modelSectionMap : (modelSectionMap H).IsGroupMap := fun X V k hk g g' ↦ by
  change F.map (Scheme.Etale.toPullback k hk).op (modelGroupVal H (g * g')) =
    F.map (Scheme.Etale.toPullback k hk).op (modelGroupVal H g) * F.map (Scheme.Etale.toPullback k hk).op (modelGroupVal H g')
  rw [modelGroupVal_mul, map_mul]

lemma modelSectionMap_app_eq {X : T₁.Etale} {V : T'.Etale} (k : V.left ⟶ X.left) (hk : k ≫ X.hom = V.hom ≫ m)
    (α : X.left ⟶ W.left) (hα : α ≫ W.hom = X.hom ≫ n) :
    F.map (Scheme.Etale.toPullback k hk).op
        (modelSection q W ε _ (pullback.fst X.hom m ≫ α) (modelSection_cond q W n m hmn hα)) =
      modelSection q W ε V (k ≫ α) (by rw [Category.assoc, hα, reassoc_of% hk, hmn]) := by
  rw [map_modelSection]
  refine modelSection_congr _ _ ?_
  rw [← Category.assoc, Scheme.Etale.toPullback_left_fst]

theorem isInverseImage_modelSectionMap : (modelSectionMap H).IsInverseImage where
  exists_local V x' v := by
    obtain ⟨β, hβ, rfl⟩ := exists_modelSection_eq (ε := ε) V x'
    let W₁ : T₁.Etale := (Scheme.Etale.pullback n).obj W
    have hk : pullback.lift β (V.hom ≫ m) (by rw [hβ, Category.assoc, hmn]) ≫ W₁.hom = V.hom ≫ m :=
      pullback.lift_snd _ _ _
    have hα : pullback.fst W.hom n ≫ W.hom = W₁.hom ≫ n := pullback.condition
    let x : (modelGroup H).obj (op W₁) := modelGroupMk H _ ⟨pullback.fst W.hom n, hα, rfl⟩
    refine ⟨V, 𝟙 V, W₁, _, hk, x, ⟨v, rfl⟩, ?_⟩
    rw [op_id, FunctorToTypes.map_id_apply, modelSectionMap_app, modelGroupVal_mk]
    exact (modelSection_congr _ _ (pullback.lift_fst _ _ _).symm).trans
      (modelSectionMap_app_eq (hmn := hmn) _ hk _ hα).symm
  eq_local X x y V k hk h v := by
    obtain ⟨α, hα, hx⟩ := modelGroupVal_mem H x
    obtain ⟨α', hα', hy⟩ := modelGroupVal_mem H y
    have h₁ : k ≫ α = k ≫ α' := by
      rw [modelSectionMap_app, modelSectionMap_app, ← hx, ← hy, modelSectionMap_app_eq (hmn := hmn) k hk α hα,
        modelSectionMap_app_eq (hmn := hmn) k hk α' hα'] at h
      exact modelSection_injective _ _ h
    have hw : α ≫ W.hom = α' ≫ W.hom := by rw [hα, hα']
    have hXe : Etale X.hom := X.prop
    let O := agreementOpens W.hom hw
    let X' : T₁.Etale := Scheme.Etale.mk (O.ι ≫ X.hom)
    let b : X' ⟶ X := MorphismProperty.Over.homMk O.ι rfl trivial
    refine ⟨X', b, ⟨k v, mem_agreementOpens hw k h₁ v⟩, rfl, ?_⟩
    apply modelGroupVal_injective H
    change modelGroupVal H ((modelGroup H).map b.op x) = modelGroupVal H ((modelGroup H).map b.op y)
    rw [modelGroupVal_map, modelGroupVal_map, ← hx, ← hy, map_modelSection, map_modelSection]
    refine modelSection_congr _ _ ?_
    rw [Scheme.Etale.pullback_map_left_fst_assoc, Scheme.Etale.pullback_map_left_fst_assoc]
    change pullback.fst _ _ ≫ O.ι ≫ α = pullback.fst _ _ ≫ O.ι ≫ α'
    rw [agreementOpens_ι_comp_eq]

variable [IsFinite W.hom]

/-- The morphisms `X ⟶ W ×_{T₀} T₁` give the sections of `modelGroup`. -/
def modelYonedaHom : ((etaleYoneda T₁).obj ((Scheme.Etale.pullback n).obj W)).obj ⟶ modelGroup H ⋙ forget GrpCat where
  app X := ↾fun (t : X.unop ⟶ (Scheme.Etale.pullback n).obj W) ↦ modelGroupMk H _ ⟨t.left ≫ pullback.fst W.hom n,
    by
      rw [Category.assoc, pullback.condition, ← Category.assoc]
      exact congrArg (· ≫ n) (MorphismProperty.Over.w t), rfl⟩
  naturality X Y φ := by
    ext t
    apply modelGroupVal_injective H
    refine Eq.trans ?_ (map_modelSection (ε := ε) ((Scheme.Etale.pullback m).map φ.unop)
      (pullback.fst X.unop.hom m ≫ t.left ≫ pullback.fst W.hom n) _).symm
    exact modelSection_congr _ _ (by rw [Scheme.Etale.pullback_map_left_fst_assoc]; rfl)

include H in
lemma bijective_modelYonedaHom_app (hm : ∀ t : T₁, IsMaximalPointOf Set.univ t → t ∈ Set.range m) (X : T₁.Etaleᵒᵖ) :
    Function.Bijective ((modelYonedaHom H).app X) := by
  have hWe : Etale W.hom := W.prop
  have hXe : Etale X.unop.hom := X.unop.prop
  refine ⟨fun t t' htt' ↦ ?_, fun g ↦ ?_⟩
  · have hα (s : X.unop ⟶ (Scheme.Etale.pullback n).obj W) :
        (s.left ≫ pullback.fst W.hom n) ≫ W.hom = X.unop.hom ≫ n := by
      rw [Category.assoc, pullback.condition, ← Category.assoc]
      exact congrArg (· ≫ n) (MorphismProperty.Over.w s)
    have h₁ : modelSection q W ε _ _ (modelSection_cond q W n m hmn (hα t)) =
        modelSection q W ε _ _ (modelSection_cond q W n m hmn (hα t')) :=
      congrArg (modelGroupVal H) htt'
    have h₂ := modelSection_injective _ _ h₁
    have h₃ : t.left ≫ pullback.fst W.hom n = t'.left ≫ pullback.fst W.hom n :=
      eq_of_pullback_fst_comp_eq ((hα t).trans (hα t').symm) X.unop.hom m hm h₂
    apply MorphismProperty.Over.Hom.ext
    exact pullback.hom_ext h₃ ((MorphismProperty.Over.w t).trans (MorphismProperty.Over.w t').symm)
  · obtain ⟨α, hα, hg⟩ := modelGroupVal_mem H g
    refine ⟨MorphismProperty.Over.homMk (pullback.lift α X.unop.hom hα) (pullback.lift_snd _ _ _),
      modelGroupVal_injective H ?_⟩
    refine Eq.trans ?_ hg
    refine modelSection_congr _ _ ?_
    change pullback.fst _ _ ≫ pullback.lift α X.unop.hom hα ≫ pullback.fst W.hom n = _
    rw [pullback.lift_fst]

include H in
lemma isSheaf_modelGroup (hm : ∀ t : T₁, IsMaximalPointOf Set.univ t → t ∈ Set.range m) :
    Presieve.IsSheaf T₁.smallEtaleTopology (modelGroup H ⋙ forget GrpCat) := by
  have : IsIso (modelYonedaHom H) := by
    have (X : T₁.Etaleᵒᵖ) : IsIso ((modelYonedaHom H).app X) :=
      (isIso_iff_bijective _).2 (bijective_modelYonedaHom_app H hm X)
    exact NatIso.isIso_of_isIso_app _
  exact Presieve.isSheaf_iso _ (asIso (modelYonedaHom H))
    ((isSheaf_iff_isSheaf_of_type _ _).1 ((etaleYoneda T₁).obj ((Scheme.Etale.pullback n).obj W)).property)

/-- The underlying sheaf of sets of `modelGroup` is represented by `W ×_{T₀} T₁`. -/
noncomputable def modelGroupIso (hm : ∀ t : T₁, IsMaximalPointOf Set.univ t → t ∈ Set.range m) :
    (etaleYoneda T₁).obj ((Scheme.Etale.pullback n).obj W) ≅ groupSheaf (isSheaf_modelGroup H hm) :=
  have : IsIso (modelYonedaHom H) := by
    have (X : T₁.Etaleᵒᵖ) : IsIso ((modelYonedaHom H).app X) :=
      (isIso_iff_bijective _).2 (bijective_modelYonedaHom_app H hm X)
    exact NatIso.isIso_of_isIso_app _
  (fullyFaithfulSheafToPresheaf _ _).preimageIso (asIso (modelYonedaHom H))

lemma isLocallyConstantFiniteSheaf_modelGroup (hm : ∀ t : T₁, IsMaximalPointOf Set.univ t → t ∈ Set.range m) :
    Scheme.IsLocallyConstantFiniteSheaf (groupSheaf (isSheaf_modelGroup H hm)) :=
  haveI : IsFinite ((Scheme.Etale.pullback n).obj W).hom := inferInstanceAs (IsFinite (pullback.snd W.hom n))
  (Scheme.isLocallyConstantFiniteSheaf_etaleYoneda _).of_iso (modelGroupIso H hm)

end Stage

section Universal

variable {T' T₀ T₁ T₂ : Scheme.{u}} {q : T' ⟶ T₀} {W : T₀.Etale} {F : T'.Etaleᵒᵖ ⥤ GrpCat.{u}}
  {hF : Presieve.IsSheaf T'.smallEtaleTopology (F ⋙ forget GrpCat)}
  {ε : (etaleYoneda T').obj ((Scheme.Etale.pullback q).obj W) ≅ groupSheaf hF} {n : T₁ ⟶ T₀} {m : T' ⟶ T₁} (hmn : m ≫ n = q)
  {m₂ : T' ⟶ T₂} {n₂ : T₂ ⟶ T₀} (hmn₂ : m₂ ≫ n₂ = q) {r : T₁ ⟶ T₂} (hr : r ≫ n₂ = n) (hmr : m ≫ r = m₂)

include hr hmr in
/-- The unit comes from `T₁` if it comes from a stage `T₂` below `T₁`. -/
theorem one_mem_modelSet_of_section (s : T₂ ⟶ W.left) (hs : s ≫ W.hom = n₂)
    (h1 : ∀ (P : T'.Etale) (β : P.left ⟶ T₂) (hβ : β = P.hom ≫ m₂),
      modelSection q W ε P (β ≫ s) (by rw [Category.assoc, hs, hβ, Category.assoc, hmn₂]) = 1)
    (X : T₁.Etale) : 1 ∈ modelSet q W ε n m hmn X := by
  refine ⟨X.hom ≫ r ≫ s, by rw [Category.assoc, Category.assoc, hs, hr], ?_⟩
  have hβ : pullback.fst X.hom m ≫ X.hom ≫ r = ((Scheme.Etale.pullback m).obj X).hom ≫ m₂ := by
    change _ = pullback.snd X.hom m ≫ m₂
    rw [pullback.condition_assoc, hmr]
  refine Eq.trans ?_ (h1 _ _ hβ)
  exact modelSection_congr _ _ (by simp)

include hr hmr in
/-- Inverses come from `T₁` if the inverse of the universal section `W ⟶ W` comes from a stage `T₂` below `T₁`. Here `R` plays the role of
`W ×_{T₀} T₂`. -/
theorem inv_mem_modelSet_of_section {R : Scheme.{u}} (ρ : R ⟶ W.left) (σ : R ⟶ T₂) (hρσ : ρ ≫ W.hom = σ ≫ n₂)
    (hR : ∀ (Z : Scheme.{u}) (a : Z ⟶ W.left) (t : Z ⟶ T₂), a ≫ W.hom = t ≫ n₂ → ∃ β : Z ⟶ R, β ≫ ρ = a ∧ β ≫ σ = t)
    (s : R ⟶ W.left) (hs : s ≫ W.hom = σ ≫ n₂)
    (hinv : ∀ (P : T'.Etale) (β : P.left ⟶ R) (hβ : β ≫ σ = P.hom ≫ m₂),
      modelSection q W ε P (β ≫ s) (by rw [Category.assoc, hs, reassoc_of% hβ, hmn₂]) =
        (modelSection q W ε P (β ≫ ρ) (by rw [Category.assoc, hρσ, reassoc_of% hβ, hmn₂]))⁻¹)
    (X : T₁.Etale) {g : F.obj (op ((Scheme.Etale.pullback m).obj X))} (hg : g ∈ modelSet q W ε n m hmn X) :
    g⁻¹ ∈ modelSet q W ε n m hmn X := by
  obtain ⟨α, hα, rfl⟩ := hg
  obtain ⟨β, hβ₁, hβ₂⟩ := hR X.left α (X.hom ≫ r) (by rw [hα, Category.assoc, hr])
  refine ⟨β ≫ s, by rw [Category.assoc, hs, reassoc_of% hβ₂, hr], ?_⟩
  have hβ : (pullback.fst X.hom m ≫ β) ≫ σ = ((Scheme.Etale.pullback m).obj X).hom ≫ m₂ := by
    change _ = pullback.snd X.hom m ≫ m₂
    rw [Category.assoc, hβ₂, pullback.condition_assoc, hmr]
  refine (modelSection_congr _ _ (Category.assoc _ _ _).symm).trans ((hinv _ _ hβ).trans ?_)
  exact congrArg (·⁻¹) (modelSection_congr _ _ (by rw [Category.assoc, hβ₁]))

include hr hmr in
/-- Products come from `T₁` if the product of the two universal sections `W ×_{T₀} W ⟶ W` comes from a stage `T₂` below `T₁`. Here `R`
plays the role of `W ×_{T₀} W ×_{T₀} T₂`. -/
theorem mul_mem_modelSet_of_section {R : Scheme.{u}} (ρ₁ ρ₂ : R ⟶ W.left) (σ : R ⟶ T₂) (hρσ₁ : ρ₁ ≫ W.hom = σ ≫ n₂)
    (hρσ₂ : ρ₂ ≫ W.hom = σ ≫ n₂)
    (hR : ∀ (Z : Scheme.{u}) (a₁ a₂ : Z ⟶ W.left) (t : Z ⟶ T₂), a₁ ≫ W.hom = t ≫ n₂ → a₂ ≫ W.hom = t ≫ n₂ →
      ∃ β : Z ⟶ R, β ≫ ρ₁ = a₁ ∧ β ≫ ρ₂ = a₂ ∧ β ≫ σ = t)
    (s : R ⟶ W.left) (hs : s ≫ W.hom = σ ≫ n₂)
    (hmul : ∀ (P : T'.Etale) (β : P.left ⟶ R) (hβ : β ≫ σ = P.hom ≫ m₂),
      modelSection q W ε P (β ≫ s) (by rw [Category.assoc, hs, reassoc_of% hβ, hmn₂]) =
        modelSection q W ε P (β ≫ ρ₁) (by rw [Category.assoc, hρσ₁, reassoc_of% hβ, hmn₂]) *
          modelSection q W ε P (β ≫ ρ₂) (by rw [Category.assoc, hρσ₂, reassoc_of% hβ, hmn₂]))
    (X : T₁.Etale) {g g' : F.obj (op ((Scheme.Etale.pullback m).obj X))} (hg : g ∈ modelSet q W ε n m hmn X)
    (hg' : g' ∈ modelSet q W ε n m hmn X) : g * g' ∈ modelSet q W ε n m hmn X := by
  obtain ⟨α, hα, rfl⟩ := hg
  obtain ⟨α', hα', rfl⟩ := hg'
  obtain ⟨β, hβ₁, hβ₂, hβ₃⟩ := hR X.left α α' (X.hom ≫ r) (by rw [hα, Category.assoc, hr]) (by rw [hα', Category.assoc, hr])
  refine ⟨β ≫ s, by rw [Category.assoc, hs, reassoc_of% hβ₃, hr], ?_⟩
  have hβ : (pullback.fst X.hom m ≫ β) ≫ σ = ((Scheme.Etale.pullback m).obj X).hom ≫ m₂ := by
    change _ = pullback.snd X.hom m ≫ m₂
    rw [Category.assoc, hβ₃, pullback.condition_assoc, hmr]
  refine (modelSection_congr _ _ (Category.assoc _ _ _).symm).trans ((hmul _ _ hβ).trans ?_)
  exact congrArg₂ (· * ·) (modelSection_congr _ _ (by rw [Category.assoc, hβ₁]))
    (modelSection_congr _ _ (by rw [Category.assoc, hβ₂]))

end Universal

end SGA.SGA1.ExposeXIII
