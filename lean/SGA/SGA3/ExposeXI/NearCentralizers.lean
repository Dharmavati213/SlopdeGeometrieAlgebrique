/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.Limits.PropertiesLimitSeparated
import SGA.SGA3.ExposeXI.Centralizers
import SGA.SGA3.ExposeXI.FibreCriterion
import SGA.SGA3.ExposeXI.OpenCharts

/-!
# SGA 3, Exposé XI, §4: two homomorphisms that agree on a subgroup

Let `G` be a smooth and separated group scheme over `S`, and `w : H' ⟶ H` a homomorphism of groups of multiplicative type. A homomorphism
`u : H ⟶ G` is determined near a point `s ∈ S` by its restriction to `H'`, if the centralizers of `u` and of `w ≫ u` agree near the unit section.

* `CentralizersAgreeNear`: near the unit point over `s`, the points of `G` that commute with `w ≫ u` commute with `u`.
* `centralizersAgreeNear_of_fibre`: this holds if the centralizers agree over the fibre at `s`.
* `exists_agreeOver_of_centralizersAgreeNear`: if so, a homomorphism `v` with `w ≫ u = w ≫ v` that agrees with `u` over `s` agrees with `u` over a
  neighbourhood of `s`.

This replaces the infinitesimal computations with Lie algebras in the proof of 4.5 and in condition d') of 3.8.
-/

set_option backward.isDefEq.respectTransparency.types false

universe u

open CategoryTheory Limits Opposite AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
open MonObj SGA.SGA3.ExposeVIII SGA.SGA3.ExposeIX SGA.SGA3.ExposeX GroupScheme

namespace SGA.SGA3.ExposeXI

variable {S : Scheme.{u}} {H H' G : Grp (Over S)}

/-- The unit section of `G`, as a map of schemes. -/
noncomputable abbrev unitSection (G : Grp (Over S)) : S ⟶ G.X.left := (η[G.X] : 𝟙_ (Over S) ⟶ G.X).left

/-- The points of `G` in a neighbourhood of the unit point over `s` that commute with `w ≫ u` commute with `u`. -/
def CentralizersAgreeNear (w : H' ⟶ H) (u : H ⟶ G) (s : S) : Prop :=
  ∃ O : G.X.left.Opens, unitSection G s ∈ O ∧ ∀ ⦃Z : Over S⦄ (g : Z ⟶ G.X), Set.range g.left ⊆ O →
    g ∈ (centralizerFunctor (w ≫ u)).obj (op Z) → g ∈ (centralizerFunctor u).obj (op Z)

/-- A point of the transporter of `u₁, u₂` is a point of the transporter of `w ≫ u₁, w ≫ u₂`. -/
lemma mem_transporter_precomp (w : H' ⟶ H) {u₁ u₂ : H ⟶ G} {Z : Over S} {g : Z ⟶ G.X} (h : g ∈ (transporter u₁ u₂).obj (op Z)) :
    g ∈ (transporter (w ≫ u₁) (w ≫ u₂)).obj (op Z) := by
  rw [mem_transporter_iff] at h ⊢
  intro W f x
  have h1 := h f (x ≫ w.hom.hom)
  rw [Category.assoc, Category.assoc] at h1
  exact h1

lemma one_mem_transporter_iff {u v : H ⟶ G} {Z : Over S} : (1 : Z ⟶ G.X) ∈ (transporter u v).obj (op Z) ↔ AgreeOver u v Z := by
  rw [mem_transporter_iff]
  refine forall₂_congr fun W f ↦ forall_congr' fun x ↦ ?_
  rw [MonObj.comp_one, inv_one, _root_.mul_one, _root_.one_mul]

/-- Two homomorphisms that agree over `Z`: the transporter of `u, v` is the centralizer of `u` on points with values in `Z`-schemes. -/
lemma mem_transporter_of_agreeOver {u v : H ⟶ G} {Z : Over S} (h : AgreeOver u v Z) {g : Z ⟶ G.X} (hg : g ∈ (centralizerFunctor u).obj (op Z)) :
    g ∈ (transporter u v).obj (op Z) := by
  rw [mem_transporter_iff] at hg ⊢
  intro W f x
  rw [hg f x]
  exact h f x

/-- The structure map of a `T`-scheme that factors through the point `s` of `S`. -/
lemma nonempty_hom_fibreOver {s : S} {Z : Over S} (b : Z.left ⟶ Spec (S.residueField s)) (hb : b ≫ S.fromSpecResidueField s = Z.hom) :
    Nonempty (Z ⟶ fibreOver s) := ⟨Over.homMk b hb⟩

section Fibre

variable (hH : IsMultiplicativeType H) (hH' : IsMultiplicativeType H') [Smooth G.X.hom] [IsSeparated G.X.hom]

omit [Smooth G.X.hom] [IsSeparated G.X.hom] in
/-- The closed subscheme of `G` that represents a transporter, as a closed subscheme of another one. -/
lemma exists_closed_of_le {X C : Over S} (x : X ⟶ G.X) (c : C ⟶ G.X) [IsClosedImmersion x.left] [IsClosedImmersion c.left] [Smooth X.hom]
    [Smooth C.hom] (h : ∃ j : X ⟶ C, j ≫ c = x) : ∃ j : X ⟶ C, j ≫ c = x ∧ IsClosedImmersion j.left ∧ LocallyOfFinitePresentation j.left := by
  obtain ⟨j, hj⟩ := h
  have hj' : j.left ≫ c.left = x.left := congrArg CommaMorphism.left hj
  refine ⟨j, hj, ?_, ?_⟩
  · have : IsClosedImmersion (j.left ≫ c.left) := hj' ▸ inferInstance
    exact IsClosedImmersion.of_comp j.left c.left
  · have : LocallyOfFinitePresentation (j.left ≫ C.hom) := by
      rw [Over.w]
      infer_instance
    exact LocallyOfFinitePresentation.of_comp j.left C.hom

include hH hH' in
/-- If the centralizers of `u` and of `w ≫ u` agree over the fibre at `s`, they agree near the unit point over `s`. -/
theorem centralizersAgreeNear_of_fibre (w : H' ⟶ H) (u : H ⟶ G) (s : S) (h : ∀ ⦃Z : Over S⦄ (_ : Z ⟶ fibreOver s) (g : Z ⟶ G.X),
    g ∈ (centralizerFunctor (w ≫ u)).obj (op Z) → g ∈ (centralizerFunctor u).obj (op Z)) : CentralizersAgreeNear w u s := by
  obtain ⟨C, c, hc, hC, hCiff⟩ := exists_transporter hH' (w ≫ u) (w ≫ u)
  obtain ⟨X, x, hx, hX, hXiff⟩ := exists_transporter hH u u
  obtain ⟨j, hj, hj₁, hj₂⟩ := exists_closed_of_le x c ((hCiff x).mp (mem_transporter_precomp w ((hXiff x).mpr ⟨𝟙 X, Category.id_comp _⟩)))
  obtain ⟨e, he⟩ := (hCiff (1 : 𝟙_ (Over S) ⟶ G.X)).mp (one_mem_transporter_iff.mpr fun _ _ _ ↦ rfl)
  have he' : e.left ≫ c.left = unitSection G := by
    have h1 : (1 : 𝟙_ (Over S) ⟶ G.X) = η[G.X] := by
      rw [Hom.one_def, toUnit_unit, Category.id_comp]
    rw [h1] at he
    exact congrArg CommaMorphism.left he
  have hflat : Flat (j.left ≫ C.hom) := by
    rw [Over.w]
    infer_instance
  obtain ⟨O, hO, k, hk⟩ := exists_opens_factor C.hom j.left (e.left s) s (by
    rw [← Scheme.Hom.comp_apply, Over.w e]
    rfl) fun T a b hab ↦ by
    let a' : Over.mk (a ≫ C.hom) ⟶ C := Over.homMk a rfl
    obtain ⟨z⟩ := nonempty_hom_fibreOver (Z := Over.mk (a ≫ C.hom)) b hab.symm
    obtain ⟨y, hy⟩ := (hXiff (a' ≫ c)).mp (h z (a' ≫ c) ((hCiff _).mpr ⟨a', rfl⟩))
    refine ⟨y.left, ?_⟩
    have : IsClosedImmersion c.left := hc
    rw [← cancel_mono c.left, Category.assoc]
    have e1 : j.left ≫ c.left = x.left := congrArg CommaMorphism.left hj
    rw [e1]
    exact congrArg CommaMorphism.left hy
  -- `O` is the trace of an open subset of `G`
  obtain ⟨O', hO', hOO'⟩ := (c.left.isClosedEmbedding.isInducing.isOpen_iff (s := (O : Set C.left))).mp O.isOpen
  refine ⟨⟨O', hO'⟩, ?_, fun Z g hg hgc ↦ ?_⟩
  · have h1 : e.left s ∈ c.left ⁻¹' O' := by
      rw [hOO']
      exact hO
    rw [← he', Scheme.Hom.comp_apply]
    exact h1
  · obtain ⟨g', rfl⟩ := (hCiff g).mp hgc
    have hr : Set.range g'.left ⊆ Set.range O.ι := by
      rw [Scheme.Opens.range_ι, ← hOO']
      rintro _ ⟨z, rfl⟩
      have h1 := hg ⟨z, rfl⟩
      exact h1
    let l : Z.left ⟶ (O : Scheme.{u}) := IsOpenImmersion.lift O.ι g'.left hr
    have hl : l ≫ O.ι = g'.left := IsOpenImmersion.lift_fac _ _ _
    have hl' : (l ≫ k) ≫ j.left = g'.left := by rw [Category.assoc, hk, hl]
    let m : Z ⟶ X := Over.homMk (l ≫ k) (by
      rw [← Over.w j, ← Category.assoc, hl', Over.w g'])
    refine (hXiff _).mpr ⟨m, ?_⟩
    rw [← hj, ← Category.assoc]
    congr 1
    exact Over.OverMorphism.ext hl'

include hH hH' in
/-- Let `u, v : H ⟶ G` be two homomorphisms that agree on `H'` and over the fibre at `s`. If the centralizers of `u` and of `w ≫ u` agree near the
unit point over `s`, then `u` and `v` agree over a neighbourhood of `s`. -/
theorem exists_agreeOver_of_centralizersAgreeNear (w : H' ⟶ H) (u v : H ⟶ G) (s : S) (hw : w ≫ u = w ≫ v) (hs : AgreeOver u v (fibreOver s))
    (h : CentralizersAgreeNear w u s) : ∃ W : S.Opens, s ∈ W ∧ AgreeOver u v (Over.mk W.ι) := by
  obtain ⟨O, hO, hOiff⟩ := h
  obtain ⟨C, c, hc, hC, hCiff⟩ := exists_transporter hH' (w ≫ u) (w ≫ u)
  obtain ⟨X, x, hx, hX, hXiff⟩ := exists_transporter hH u v
  obtain ⟨j, hj, hj₁, hj₂⟩ := exists_closed_of_le x c ((hCiff x).mp (by
    have h1 := mem_transporter_precomp w ((hXiff x).mpr ⟨𝟙 X, Category.id_comp _⟩)
    rwa [← hw] at h1))
  obtain ⟨e, he⟩ := (hCiff (1 : 𝟙_ (Over S) ⟶ G.X)).mp (one_mem_transporter_iff.mpr fun _ _ _ ↦ rfl)
  have he' : e.left ≫ c.left = unitSection G := by
    have h1 : (1 : 𝟙_ (Over S) ⟶ G.X) = η[G.X] := by
      rw [Hom.one_def, toUnit_unit, Category.id_comp]
    rw [h1] at he
    exact congrArg CommaMorphism.left he
  have hew : e.left ≫ C.hom = 𝟙 S := Over.w e
  let V : C.left.Opens := c.left ⁻¹ᵁ O
  have hsV : e.left s ∈ V := by
    change c.left (e.left s) ∈ O
    rw [← Scheme.Hom.comp_apply, he']
    exact hO
  have hflat : Flat ((j.left ∣_ V) ≫ V.ι ≫ C.hom) := by
    rw [morphismRestrict_ι_assoc, Over.w]
    infer_instance
  obtain ⟨O₁, hO₁, k, hk⟩ := exists_opens_factor (V.ι ≫ C.hom) (j.left ∣_ V) ⟨e.left s, hsV⟩ s (by
    rw [Scheme.Hom.comp_apply]
    change C.hom (e.left s) = s
    rw [← Scheme.Hom.comp_apply, hew]
    rfl) fun T a b hab ↦ by
    let a' : Over.mk (a ≫ V.ι ≫ C.hom) ⟶ C := Over.homMk (a ≫ V.ι) (Category.assoc _ _ _)
    obtain ⟨z⟩ := nonempty_hom_fibreOver (Z := Over.mk (a ≫ V.ι ≫ C.hom)) b hab.symm
    have hg : a' ≫ c ∈ (centralizerFunctor u).obj (op _) := hOiff (a' ≫ c) (by
      rintro _ ⟨t, rfl⟩
      exact (a t).2) ((hCiff _).mpr ⟨a', rfl⟩)
    obtain ⟨y, hy⟩ := (hXiff (a' ≫ c)).mp (mem_transporter_of_agreeOver (hs.of_hom z) hg)
    have : IsClosedImmersion c.left := hc
    have hm : Mono c := (Over.forget S).mono_of_mono_map (inferInstanceAs (Mono c.left))
    have hyj : y ≫ j = a' := by
      rw [← cancel_mono c, Category.assoc, hj, hy]
    have hyj' : y.left ≫ j.left = a ≫ V.ι := congrArg CommaMorphism.left hyj
    exact ⟨(isPullback_morphismRestrict j.left V).lift a y.left hyj'.symm, (isPullback_morphismRestrict j.left V).lift_fst _ _ _⟩
  -- the neighbourhood of `s`
  let O₂ : C.left.Opens := V.ι ''ᵁ O₁
  let W : S.Opens := e.left ⁻¹ᵁ O₂
  have hsW : s ∈ W := ⟨⟨e.left s, hsV⟩, hO₁, rfl⟩
  refine ⟨W, hsW, ?_⟩
  have hr : Set.range (W.ι ≫ e.left) ⊆ Set.range (O₁.ι ≫ V.ι) := by
    rintro _ ⟨t, rfl⟩
    obtain ⟨y, hy, hy'⟩ : (W.ι ≫ e.left) t ∈ O₂ := t.2
    exact ⟨⟨y, hy⟩, hy'⟩
  let l : (W : Scheme.{u}) ⟶ (O₁ : Scheme.{u}) := IsOpenImmersion.lift (O₁.ι ≫ V.ι) (W.ι ≫ e.left) hr
  have hl : l ≫ O₁.ι ≫ V.ι = W.ι ≫ e.left := IsOpenImmersion.lift_fac _ _ _
  have hl' : (l ≫ k ≫ (j.left ⁻¹ᵁ V).ι) ≫ j.left = W.ι ≫ e.left := by
    rw [Category.assoc, Category.assoc, ← morphismRestrict_ι, reassoc_of% hk, hl]
  let m : Over.mk W.ι ⟶ X := Over.homMk (l ≫ k ≫ (j.left ⁻¹ᵁ V).ι) (by
    rw [← Over.w j, ← Category.assoc, hl', Category.assoc, hew, Category.comp_id]
    rfl)
  rw [← one_mem_transporter_iff, hXiff]
  refine ⟨m, ?_⟩
  have h1 : m ≫ x = (Over.homMk W.ι (Category.comp_id _) : Over.mk W.ι ⟶ 𝟙_ (Over S)) ≫ (1 : 𝟙_ (Over S) ⟶ G.X) := by
    rw [← he, ← hj, ← Category.assoc, ← Category.assoc]
    congr 1
    exact Over.OverMorphism.ext hl'
  rw [h1, MonObj.comp_one]

omit [Smooth G.X.hom] [IsSeparated G.X.hom] in
/-- The condition holds in a neighbourhood. -/
lemma CentralizersAgreeNear.exists_opens {w : H' ⟶ H} {u : H ⟶ G} {s : S} (h : CentralizersAgreeNear w u s) :
    ∃ W : S.Opens, s ∈ W ∧ ∀ t ∈ W, CentralizersAgreeNear w u t := by
  obtain ⟨O, hO, h⟩ := h
  exact ⟨unitSection G ⁻¹ᵁ O, hO, fun t ht ↦ ⟨O, ht, h⟩⟩

end Fibre

section Sections

variable {T T' : Over S}

/-- The point `g` of `G` over `f : Z ⟶ T` commutes with the values of the homomorphism `φ` over `T`. -/
def Centralizes (φ : HomSections H G T) {Z : Over S} (f : Z ⟶ T) (g : Z ⟶ G.X) : Prop :=
  conjSections g (φ.res f) = φ.res f

lemma Centralizes.comp {φ : HomSections H G T} {Z Z' : Over S} {f : Z ⟶ T} {g : Z ⟶ G.X} (h : Centralizes φ f g) (k : Z' ⟶ Z) :
    Centralizes φ (k ≫ f) (k ≫ g) := by
  have h' := congrArg (HomSections.res k) h
  rw [res_conjSections] at h'
  exact h'

lemma centralizes_res_iff {φ : HomSections H G T} (a : T' ⟶ T) {Z : Over S} (f : Z ⟶ T') (g : Z ⟶ G.X) :
    Centralizes (φ.res a) f g ↔ Centralizes φ (f ≫ a) g := Iff.rfl

lemma Centralizes.precomp {φ : HomSections H G T} {Z : Over S} {f : Z ⟶ T} {g : Z ⟶ G.X} (h : Centralizes φ f g) (w : H' ⟶ H) :
    Centralizes (precompSections w φ) f g := by
  have h' := congrArg (precompSections w) h
  exact h'

/-- The unit section of `T ⊗ G` over `T`. -/
noncomputable abbrev unitOver (G : Grp (Over S)) (T : Over S) : T ⟶ T ⊗ G.X := lift (𝟙 T) 1

/-- For a homomorphism `φ` over `T`: the points of `G` near the unit point over `t ∈ T` that commute with the restriction of `φ` to `H'` commute
with `φ`. -/
def CentralizersAgreeAt (w : H' ⟶ H) (φ : HomSections H G T) (t : T.left) : Prop :=
  ∃ O : (T ⊗ G.X).left.Opens, (unitOver G T).left t ∈ O ∧ ∀ ⦃Z : Over S⦄ (a : Z ⟶ T ⊗ G.X), Set.range a.left ⊆ O →
    Centralizes (precompSections w φ) (a ≫ fst T G.X) (a ≫ snd T G.X) → Centralizes φ (a ≫ fst T G.X) (a ≫ snd T G.X)

/-- The condition is stable under base change. -/
lemma CentralizersAgreeAt.res {w : H' ⟶ H} {φ : HomSections H G T} {t : T.left} (h : CentralizersAgreeAt w φ t) (f : T' ⟶ T) {t' : T'.left}
    (ht : f.left t' = t) : CentralizersAgreeAt w (φ.res f) t' := by
  obtain ⟨O, hO, h⟩ := h
  refine ⟨(f ▷ G.X).left ⁻¹ᵁ O, ?_, fun Z a ha hc ↦ ?_⟩
  · have e : unitOver G T' ≫ f ▷ G.X = f ≫ unitOver G T := by
      ext1 <;> simp
    have e' : (f ▷ G.X).left ((unitOver G T').left t') = (unitOver G T).left (f.left t') := by
      rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply]
      exact congrArg (fun q : T' ⟶ T ⊗ G.X ↦ q.left t') e
    change (f ▷ G.X).left ((unitOver G T').left t') ∈ O
    rw [e', ht]
    exact hO
  · have h1 := h (a ≫ f ▷ G.X) (by
      rintro _ ⟨z, rfl⟩
      exact ha ⟨z, rfl⟩)
    simp only [Category.assoc, whiskerRight_fst, whiskerRight_snd] at h1
    rw [centralizes_res_iff, Category.assoc]
    refine h1 ?_
    rw [← Category.assoc]
    exact hc

/-- The condition holds in a neighbourhood. -/
lemma CentralizersAgreeAt.exists_opens {w : H' ⟶ H} {φ : HomSections H G T} {t : T.left} (h : CentralizersAgreeAt w φ t) :
    ∃ W : T.left.Opens, t ∈ W ∧ ∀ t' ∈ W, CentralizersAgreeAt w φ t' := by
  obtain ⟨O, hO, h⟩ := h
  exact ⟨(unitOver G T).left ⁻¹ᵁ O, hO, fun t' ht ↦ ⟨O, ht, h⟩⟩

/-- The condition for `H' ⟶ H` gives the condition for `H' ⟶ H₁`, if `H' ⟶ H` factors through `H₁`. -/
lemma CentralizersAgreeAt.precomp {H₁ : Grp (Over S)} {w₁ : H' ⟶ H₁} {w₂ : H₁ ⟶ H} {φ : HomSections H G T} {t : T.left}
    (h : CentralizersAgreeAt (w₁ ≫ w₂) φ t) : CentralizersAgreeAt w₁ (precompSections w₂ φ) t := by
  obtain ⟨O, hO, h⟩ := h
  refine ⟨O, hO, fun Z a ha hc ↦ (h a ha ?_).precomp w₂⟩
  have e : precompSections w₁ (precompSections w₂ φ) = precompSections (w₁ ≫ w₂) φ := HomSections.ext_app fun Z f x ↦ by
    simp only [precompSections_app]
    exact congrArg (φ.app f) (Category.assoc _ _ _)
  rwa [e] at hc

/-- A conjugate of a point of the base change to `T`. -/
lemma pointsMulEquiv_conj {W : Over T.left} (a b : W ⟶ ((GroupScheme.baseChange T.hom).obj G).X) :
    GroupScheme.pointsMulEquiv T.hom G.X W (a * b * a⁻¹) = GroupScheme.pointsMulEquiv T.hom G.X W a * GroupScheme.pointsMulEquiv T.hom G.X W b *
      (GroupScheme.pointsMulEquiv T.hom G.X W a)⁻¹ :=
  (map_mul (GroupScheme.pointsMulEquiv T.hom G.X W) _ _).trans (congrArg₂ (· * ·) (map_mul (GroupScheme.pointsMulEquiv T.hom G.X W) _ _)
    (map_inv (GroupScheme.pointsMulEquiv T.hom G.X W) _))

/-- A point of the centralizer, in terms of the base change to `T`. -/
lemma mem_centralizerFunctor_homOfSectionsOver (φ : HomSections H G T) {Z : Over T.left} (g : Z ⟶ ((GroupScheme.baseChange T.hom).obj G).X) :
    g ∈ (centralizerFunctor (homOfSectionsOver φ)).obj (op Z) ↔ Centralizes φ (mapHom Z) (GroupScheme.pointsMulEquiv T.hom G.X Z g) := by
  rw [mem_transporter_iff]
  constructor
  · intro h
    refine HomSections.ext_app fun W k x ↦ ?_
    rw [conjSections_app, HomSections.res_app]
    -- `W` as a scheme over `T`
    let W' : Over T.left := Over.mk (k.left ≫ Z.hom)
    let k' : W' ⟶ Z := Over.homMk k.left rfl
    let i : (Over.map T.hom).obj W' ⟶ W := Over.homMk (𝟙 _) (by
      change 𝟙 _ ≫ W.hom = (k.left ≫ Z.hom) ≫ T.hom
      rw [Category.id_comp, Category.assoc, ← Over.w k]
      rfl)
    have hi : IsIso i := by
      have : IsIso ((Over.forget S).map i) := inferInstanceAs (IsIso (𝟙 _))
      exact isIso_of_reflects_iso i (Over.forget S)
    have hik : i ≫ k = (Over.map T.hom).map k' := Over.OverMorphism.ext (Category.id_comp _)
    have h1 := congrArg (GroupScheme.pointsMulEquiv T.hom G.X W') (h k' ((GroupScheme.pointsMulEquiv T.hom H.X W').symm (i ≫ x)))
    have h2 := comp_homOfSectionsOver φ ((GroupScheme.pointsMulEquiv T.hom H.X W').symm (i ≫ x))
    have h2' : GroupScheme.pointsMulEquiv T.hom G.X W' ((GroupScheme.pointsMulEquiv T.hom H.X W').symm (i ≫ x) ≫ (homOfSectionsOver φ).hom.hom) =
        i ≫ φ.app (k ≫ mapHom Z) x := by
      refine h2.trans ?_
      rw [MulEquiv.apply_symm_apply, ← HomSections.app_comp, ← Category.assoc, hik]
      congr 1
    have h3 : GroupScheme.pointsMulEquiv T.hom G.X W' (k' ≫ g) = i ≫ k ≫ GroupScheme.pointsMulEquiv T.hom G.X Z g := by
      refine (GroupScheme.pointsMulEquiv_comp T.hom G.X k' g).trans ?_
      rw [← hik, Category.assoc]
    rw [← cancel_epi i, MonObj.comp_mul, MonObj.comp_mul, GrpObj.comp_inv]
    rw [← h3, ← h2']
    exact (pointsMulEquiv_conj _ _).symm.trans h1
  · intro h W k x
    refine (GroupScheme.pointsMulEquiv T.hom G.X W).injective ?_
    have h1 := congrArg (fun ψ : HomSections H G ((Over.map T.hom).obj Z) ↦ ψ.app ((Over.map T.hom).map k) (GroupScheme.pointsMulEquiv T.hom H.X W x)) h
    simp only [conjSections_app, HomSections.res_app] at h1
    have h2 := comp_homOfSectionsOver φ x
    have h3 := GroupScheme.pointsMulEquiv_comp T.hom G.X k g
    have h4 : (Over.map T.hom).map k ≫ mapHom Z = mapHom W := Over.OverMorphism.ext (Over.w k)
    rw [h4, ← h2, ← h3] at h1
    exact (pointsMulEquiv_conj _ _).trans h1

/-- A point of the centralizer over a `T`-scheme, in terms of the base change to `T`. -/
lemma mem_centralizerFunctor_leftPoints (ψ : HomSections H G T) {Z : Over S} (f : Z ⟶ T) (g : Z ⟶ G.X)
    (x : overLeft f ⟶ ((GroupScheme.baseChange T.hom).obj G).X) (hx : x = leftPoints G f g) :
    x ∈ (centralizerFunctor (homOfSectionsOver ψ)).obj (op (overLeft f)) ↔ Centralizes ψ f g := by
  rw [mem_centralizerFunctor_homOfSectionsOver]
  have h1 : GroupScheme.pointsMulEquiv T.hom G.X (overLeft f) x = (overLeftIso f).hom ≫ g := by
    rw [hx]
    exact pointsMulEquiv_leftPoints (H := G) f g
  have e : mapHom (overLeft f) = (overLeftIso f).hom ≫ f := Over.OverMorphism.ext (Category.id_comp _).symm
  rw [h1, e]
  refine ⟨fun h ↦ ?_, fun h ↦ h.comp _⟩
  have h' := h.comp (overLeftIso f).inv
  rwa [Iso.inv_hom_id_assoc, Iso.inv_hom_id_assoc] at h'

lemma homOfSectionsOver_precompSections (w : H' ⟶ H) (φ : HomSections H G T) :
    homOfSectionsOver (precompSections w φ) = (GroupScheme.baseChange T.hom).map w ≫ homOfSectionsOver φ := by
  refine Grp.hom_ext _ _ ((GroupScheme.pointsMulEquiv T.hom G.X _).injective ?_)
  have h1 := comp_homOfSectionsOver (precompSections w φ) (𝟙 ((GroupScheme.baseChange T.hom).obj H').X)
  have h2 := comp_homOfSectionsOver φ ((GroupScheme.baseChange T.hom).map w).hom.hom
  have h3 := GroupScheme.pointsMulEquiv_comp_map T.hom w (𝟙 ((GroupScheme.baseChange T.hom).obj H').X)
  rw [Category.id_comp] at h1
  refine h1.trans (Eq.trans ?_ h2.symm)
  rw [precompSections_app]
  refine congrArg (φ.app _) (h3.symm.trans ?_)
  exact congrArg (GroupScheme.pointsMulEquiv T.hom H.X _) (Category.id_comp ((GroupScheme.baseChange T.hom).map w).hom.hom)

/-- The condition over `T`, in terms of the base change to `T`. -/
lemma centralizersAgreeAt_iff (w : H' ⟶ H) (φ : HomSections H G T) (t : T.left) :
    CentralizersAgreeAt w φ t ↔ CentralizersAgreeNear ((GroupScheme.baseChange T.hom).map w) (homOfSectionsOver φ) t := by
  let GT := (GroupScheme.baseChange T.hom).obj G
  constructor
  · rintro ⟨O, hO, h⟩
    -- the base change of `G`, as a product
    let κ : (Over.map T.hom).obj GT.X ⟶ T ⊗ G.X := lift (mapHom GT.X) (GroupScheme.pointsMulEquiv T.hom G.X GT.X (𝟙 _))
    refine ⟨(κ.left : GT.X.left ⟶ _) ⁻¹ᵁ O, ?_, fun Z g hg hgc ↦ ?_⟩
    · let i : (Over.map T.hom).obj (𝟙_ (Over T.left)) ⟶ T := Over.homMk (𝟙 _) (by
        change 𝟙 _ ≫ T.hom = 𝟙 _ ≫ T.hom
        rfl)
      have h1 : (Over.map T.hom).map (1 : 𝟙_ (Over T.left) ⟶ GT.X) ≫ κ = i ≫ unitOver G T := by
        refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
        · rw [Category.assoc, lift_fst, Category.assoc, lift_fst, Category.comp_id]
          exact Over.OverMorphism.ext (Over.w (1 : 𝟙_ (Over T.left) ⟶ GT.X))
        · rw [Category.assoc, lift_snd, Category.assoc, lift_snd, MonObj.comp_one]
          refine (GroupScheme.pointsMulEquiv_comp T.hom G.X _ _).symm.trans ?_
          refine (congrArg _ (Category.comp_id _)).trans ?_
          exact map_one (GroupScheme.pointsMulEquiv T.hom G.X (𝟙_ (Over T.left)))
      have h2 : (1 : 𝟙_ (Over T.left) ⟶ GT.X).left ≫ κ.left = (unitOver G T).left := by
        refine (congrArg CommaMorphism.left h1).trans ?_
        exact Category.id_comp _
      have h3 : (1 : 𝟙_ (Over T.left) ⟶ GT.X) = η[GT.X] := by
        rw [Hom.one_def, toUnit_unit, Category.id_comp]
      rw [h3] at h2
      change κ.left ((unitSection GT) t) ∈ O
      rw [← Scheme.Hom.comp_apply, h2]
      exact hO
    · rw [mem_centralizerFunctor_homOfSectionsOver]
      rw [← homOfSectionsOver_precompSections, mem_centralizerFunctor_homOfSectionsOver] at hgc
      have h1 : ((Over.map T.hom).map g ≫ κ) ≫ fst _ _ = mapHom Z := by
        rw [Category.assoc, lift_fst]
        exact Over.OverMorphism.ext (Over.w g)
      have h2 : ((Over.map T.hom).map g ≫ κ) ≫ snd _ _ = GroupScheme.pointsMulEquiv T.hom G.X Z g := by
        rw [Category.assoc, lift_snd]
        refine (GroupScheme.pointsMulEquiv_comp T.hom G.X _ _).symm.trans ?_
        exact congrArg _ (Category.comp_id _)
      have h3 := h ((Over.map T.hom).map g ≫ κ) (by
        rintro _ ⟨z, rfl⟩
        exact hg ⟨z, rfl⟩)
      rw [h1, h2] at h3
      exact h3 hgc
  · rintro ⟨O, hO, h⟩
    let l := leftPoints G (fst T G.X) (snd T G.X)
    refine ⟨l.left ⁻¹ᵁ O, ?_, fun Z a ha hc ↦ ?_⟩
    · have h1 := leftPoints_comp (H := G) (fst T G.X) (unitOver G T) (snd T G.X)
      rw [lift_snd] at h1
      have h2 : (leftPoints G (unitOver G T ≫ fst T G.X) (1 : T ⟶ G.X)).left = unitSection GT := by
        rw [map_one]
        have h4 : (1 : overLeft (unitOver G T ≫ fst T G.X) ⟶ GT.X) = toUnit _ ≫ η[GT.X] := Hom.one_def
        refine (congrArg CommaMorphism.left h4).trans ?_
        change (toUnit (overLeft (unitOver G T ≫ fst T G.X))).left ≫ (η[GT.X] : 𝟙_ (Over T.left) ⟶ GT.X).left = _
        have h5 : (toUnit (overLeft (unitOver G T ≫ fst T G.X))).left = 𝟙 _ := by
          change (unitOver G T ≫ fst T G.X).left = 𝟙 _
          rw [lift_fst]
          rfl
        rw [h5]
        exact Category.id_comp _
      have h3 : unitSection GT = (unitOver G T).left ≫ l.left := h2.symm.trans (congrArg CommaMorphism.left h1)
      change l.left ((unitOver G T).left t) ∈ O
      rw [← Scheme.Hom.comp_apply, ← h3]
      exact hO
    · let f := a ≫ fst T G.X
      have h1 : leftPoints G f (a ≫ snd T G.X) = overLeftMap (fst T G.X) a ≫ l := leftPoints_comp (H := G) (fst T G.X) a (snd T G.X)
      refine (mem_centralizerFunctor_leftPoints φ f (a ≫ snd T G.X) _ rfl).mp (h _ ?_ ?_)
      · rw [h1]
        rintro _ ⟨z, rfl⟩
        exact ha ⟨z, rfl⟩
      · rw [← homOfSectionsOver_precompSections]
        exact (mem_centralizerFunctor_leftPoints _ f (a ≫ snd T G.X) _ rfl).mpr hc

/-- A homomorphism over `T` commutes with a point over `Z`, if this holds over an fpqc covering of `Z`. -/
lemma Centralizes.of_fpqc {φ : HomSections H G T} {Z Z' : Over S} {f : Z ⟶ T} {g : Z ⟶ G.X} (k : Z' ⟶ Z) [Flat k.left] [Surjective k.left]
    [QuasiCompact k.left] (h : Centralizes φ (k ≫ f) (k ≫ g)) : Centralizes φ f g := by
  refine HomSections.ext_of_sieve (Sieve.generate (Presieve.singleton k)) (SGA.SGA1.ExposeXI.generate_singleton_mem_fpqc k) fun W m hm ↦ ?_
  obtain ⟨V, a, _, ⟨⟩, rfl⟩ := hm
  have h1 := congrArg (HomSections.res a) h
  rw [res_conjSections] at h1
  rw [res_conjSections]
  simp only [Category.assoc] at h1 ⊢
  exact h1

variable (hH : IsMultiplicativeType H) (hH' : IsMultiplicativeType H') [Smooth G.X.hom] [IsSeparated G.X.hom]

include hH hH' in
/-- If the centralizers of `φ` and of its restriction to `H'` agree over the fibre at `t`, the condition holds at `t`. -/
theorem centralizersAgreeAt_of_fibre (w : H' ⟶ H) (φ : HomSections H G T) (t : T.left)
    (h : ∀ ⦃Z : Over S⦄ (f : Z ⟶ Over.mk (T.left.fromSpecResidueField t ≫ T.hom)) (g : Z ⟶ G.X),
      Centralizes (precompSections w φ) (f ≫ residuePoint t) g → Centralizes φ (f ≫ residuePoint t) g) : CentralizersAgreeAt w φ t := by
  rw [centralizersAgreeAt_iff]
  have hG : Smooth ((GroupScheme.baseChange T.hom).obj G).X.hom := inferInstanceAs (Smooth (pullback.snd G.X.hom T.hom))
  have hG' : IsSeparated ((GroupScheme.baseChange T.hom).obj G).X.hom := inferInstanceAs (IsSeparated (pullback.snd G.X.hom T.hom))
  refine centralizersAgreeNear_of_fibre (hH.baseChange T.hom) (hH'.baseChange T.hom) _ _ t fun Z b g hg ↦ ?_
  rw [mem_centralizerFunctor_homOfSectionsOver]
  rw [← homOfSectionsOver_precompSections, mem_centralizerFunctor_homOfSectionsOver] at hg
  let b' : (Over.map T.hom).obj Z ⟶ Over.mk (T.left.fromSpecResidueField t ≫ T.hom) := Over.homMk b.left (by
    change b.left ≫ T.left.fromSpecResidueField t ≫ T.hom = Z.hom ≫ T.hom
    rw [← Category.assoc]
    exact congrArg (· ≫ T.hom) (Over.w b))
  have e : b' ≫ residuePoint t = mapHom Z := Over.OverMorphism.ext (Over.w b)
  have h1 := h b' (GroupScheme.pointsMulEquiv T.hom G.X Z g)
  rw [e] at h1
  exact h1 hg

include hH hH' in
/-- Let `φ, ψ` be two homomorphisms over `T` that agree on `H'` and over the residue field of `t`. If the condition holds for `φ` at `t`, they agree
over a neighbourhood of `t`. -/
theorem exists_res_eq_of_centralizersAgreeAt (w : H' ⟶ H) (φ ψ : HomSections H G T) (t : T.left)
    (hw : precompSections w φ = precompSections w ψ) (ht : φ.res (residuePoint t) = ψ.res (residuePoint t))
    (h : CentralizersAgreeAt w φ t) : ∃ W : T.left.Opens, t ∈ W ∧ φ.res (openIncl W) = ψ.res (openIncl W) := by
  have hG : Smooth ((GroupScheme.baseChange T.hom).obj G).X.hom := inferInstanceAs (Smooth (pullback.snd G.X.hom T.hom))
  have hG' : IsSeparated ((GroupScheme.baseChange T.hom).obj G).X.hom := inferInstanceAs (IsSeparated (pullback.snd G.X.hom T.hom))
  -- agreement over a `T`-scheme
  have key (P : Over T.left) (i : (Over.map T.hom).obj P ⟶ T) (hi : i.left = P.hom) :
      AgreeOver (homOfSectionsOver φ) (homOfSectionsOver ψ) P ↔ φ.res i = ψ.res i := by
    have hi' : i = mapHom P := Over.OverMorphism.ext hi
    subst hi'
    constructor
    · intro hP
      refine HomSections.ext_app fun Z f x ↦ ?_
      rw [HomSections.res_app, HomSections.res_app]
      refine (leftPoints G (f ≫ mapHom P)).injective ?_
      rw [← leftPoints_app, ← leftPoints_app]
      exact hP (Over.homMk f.left rfl : overLeft (f ≫ mapHom P) ⟶ P) _
    · intro hP Q q x
      refine (GroupScheme.pointsMulEquiv T.hom G.X Q).injective ?_
      refine (comp_homOfSectionsOver φ x).trans (Eq.trans ?_ (comp_homOfSectionsOver ψ x).symm)
      have e : mapHom Q = (Over.map T.hom).map q ≫ mapHom P := Over.OverMorphism.ext (Over.w q).symm
      rw [e]
      exact congrArg (fun χ : HomSections H G ((Over.map T.hom).obj P) ↦ χ.app ((Over.map T.hom).map q) _) hP
  obtain ⟨W, hW, hagree⟩ := exists_agreeOver_of_centralizersAgreeNear (hH.baseChange T.hom) (hH'.baseChange T.hom)
    ((GroupScheme.baseChange T.hom).map w) (homOfSectionsOver φ) (homOfSectionsOver ψ) t (by
      rw [← homOfSectionsOver_precompSections, ← homOfSectionsOver_precompSections, hw])
    ((key (fibreOver t) (residuePoint t) rfl).mpr ht) ((centralizersAgreeAt_iff w φ t).mp h)
  exact ⟨W, hW, (key (Over.mk W.ι) (openIncl W) rfl).mp hagree⟩

end Sections

end SGA.SGA3.ExposeXI
