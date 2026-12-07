/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import Mathlib.CategoryTheory.Adjunction.Triple
import SGA.SGA4.ExposeIV.SubtopoiTopologies

/-!
# SGA 4, Exposé IV, 9.5.4: gluing an open and a closed subtopos

Let `U` be an open of the topos `E` of sheaves on a small site, with `j : E/U → E`, and let
`i : Z → E` be an embedding whose image is the closed complement of `U`. An object of `E` is the
same as a triple: an object `A` of `Z`, an object `B` of `E/U`, and a map `A → i^* j_* B`.
This is `gluingStatement`.

## How the proof goes

* `isIso_of_open_closed`: a map of `E` is an isomorphism if its restrictions by `i^*` and `j^*` are.
* `gluingPullback`: from a triple we make the fibre product of `i_* A` and `j_* B` over
  `i_* i^* j_* B`. Its restrictions are `A` and `B`.
* Every `F` in `E` is the fibre product of its own triple.
-/

universe w v u

open CategoryTheory Limits Opposite

namespace SGA.SGA4.ExposeIV

section Abstract

variable {E : Type u} [Category.{v} E] {U : Type u} [Category.{v} U] {Z : Type u}
  [Category.{v} Z] [HasFiniteLimits E] (j : MorphismOfTopoi U E) (i : MorphismOfTopoi Z E)

/-- What the proof of the gluing theorem uses: `i^* i_* = 1`, `j^* j_* = 1`, the functor `j^* i_*`
sends all maps to isomorphisms, and `i^*`, `j^*` together detect isomorphisms. -/
structure IsGluing : Prop where
  isIso_counit_i (A : Z) : IsIso (i.adj.counit.app A)
  isIso_counit_j (B : U) : IsIso (j.adj.counit.app B)
  isIso_map {A A' : Z} (φ : A ⟶ A') : IsIso (j.inverseImage.map (i.pushforward.map φ))
  isIso_of_isIso {F G : E} (f : F ⟶ G) (_ : IsIso (i.inverseImage.map f))
    (_ : IsIso (j.inverseImage.map f)) : IsIso f

/-- The map `F → f_* f^* F`. -/
def unitMap {X : Type u} [Category.{v} X] (f : MorphismOfTopoi X E) (F : E) :
    F ⟶ f.pushforward.obj (f.inverseImage.obj F) :=
  f.adj.unit.app F

/-- The map `f^* f_* A → A`. -/
def counitMap {X : Type u} [Category.{v} X] (f : MorphismOfTopoi X E) (A : X) :
    f.inverseImage.obj (f.pushforward.obj A) ⟶ A :=
  f.adj.counit.app A

section Units

variable {X : Type u} [Category.{v} X] (f : MorphismOfTopoi X E)

omit [HasFiniteLimits E]

theorem unitMap_naturality {F G : E} (a : F ⟶ G) :
    unitMap f F ≫ f.pushforward.map (f.inverseImage.map a) = a ≫ unitMap f G :=
  f.adj.unit_naturality a

theorem counitMap_naturality {A B : X} (a : A ⟶ B) :
    f.inverseImage.map (f.pushforward.map a) ≫ counitMap f B = counitMap f A ≫ a :=
  f.adj.counit_naturality a

theorem map_unitMap_counitMap (F : E) :
    f.inverseImage.map (unitMap f F) ≫ counitMap f (f.inverseImage.obj F) = 𝟙 _ :=
  f.adj.left_triangle_components F

theorem unitMap_map_counitMap (A : X) :
    unitMap f (f.pushforward.obj A) ≫ f.pushforward.map (counitMap f A) = 𝟙 _ :=
  f.adj.right_triangle_components A

/-- A map out of `f^* F` is known from its partner `F → f_* A`. -/
theorem hom_ext_unitMap {F : E} {A : X} {a b : f.inverseImage.obj F ⟶ A}
    (h : unitMap f F ≫ f.pushforward.map a = unitMap f F ≫ f.pushforward.map b) : a = b :=
  (f.adj.homEquiv F A).injective (by
    rw [f.adj.homEquiv_unit, f.adj.homEquiv_unit]
    exact h)

end Units

variable {j i}

/-- The object made from a triple: the fibre product of `i_* A` and `j_* B` over `i_* i^* j_* B`. -/
noncomputable abbrev gluingPullback {A : Z} {B : U}
    (φ : A ⟶ i.inverseImage.obj (j.pushforward.obj B)) : E :=
  pullback (i.pushforward.map φ) (unitMap i (j.pushforward.obj B))

/-- The map from the restriction to the closed part to `A`. -/
noncomputable def gluingPullbackClosed {A : Z} {B : U}
    (φ : A ⟶ i.inverseImage.obj (j.pushforward.obj B)) :
    i.inverseImage.obj (gluingPullback φ) ⟶ A :=
  i.inverseImage.map (pullback.fst _ _) ≫ counitMap i A

/-- The map from the restriction to the open part to `B`. -/
noncomputable def gluingPullbackOpen {A : Z} {B : U}
    (φ : A ⟶ i.inverseImage.obj (j.pushforward.obj B)) :
    j.inverseImage.obj (gluingPullback φ) ⟶ B :=
  j.inverseImage.map (pullback.snd _ _) ≫ counitMap j B

theorem isIso_gluingPullbackClosed (h : IsGluing j i) {A : Z} {B : U}
    (φ : A ⟶ i.inverseImage.obj (j.pushforward.obj B)) : IsIso (gluingPullbackClosed φ) := by
  have := i.preservesFiniteLimits
  have : IsIso (counitMap i A) := h.isIso_counit_i A
  have hη : IsIso (i.inverseImage.map (unitMap i (j.pushforward.obj B))) := by
    have : IsIso (counitMap i (i.inverseImage.obj (j.pushforward.obj B))) := h.isIso_counit_i _
    have ht : IsIso (i.inverseImage.map (unitMap i (j.pushforward.obj B)) ≫
        counitMap i (i.inverseImage.obj (j.pushforward.obj B))) := by
      rw [map_unitMap_counitMap]
      infer_instance
    exact IsIso.of_isIso_comp_right _ (counitMap i (i.inverseImage.obj (j.pushforward.obj B)))
  have : IsIso (i.inverseImage.map (pullback.fst (i.pushforward.map φ)
      (unitMap i (j.pushforward.obj B)))) :=
    ((IsPullback.of_hasPullback _ _).map i.inverseImage).isIso_fst_of_isIso
  exact IsIso.comp_isIso

theorem isIso_gluingPullbackOpen (h : IsGluing j i) {A : Z} {B : U}
    (φ : A ⟶ i.inverseImage.obj (j.pushforward.obj B)) : IsIso (gluingPullbackOpen φ) := by
  have := j.preservesFiniteLimits
  have : IsIso (counitMap j B) := h.isIso_counit_j B
  have := h.isIso_map φ
  have : IsIso (j.inverseImage.map (pullback.snd (i.pushforward.map φ)
      (unitMap i (j.pushforward.obj B)))) :=
    ((IsPullback.of_hasPullback _ _).map j.inverseImage).isIso_snd_of_isIso
  exact IsIso.comp_isIso

/-- The two restrictions of the fibre product are glued as they should be. -/
theorem gluingPullback_w {A : Z} {B : U} (φ : A ⟶ i.inverseImage.obj (j.pushforward.obj B)) :
    i.inverseImage.map (unitMap j (gluingPullback φ)) ≫
      i.inverseImage.map (j.pushforward.map (gluingPullbackOpen φ)) =
      gluingPullbackClosed φ ≫ φ := by
  have h₁ : unitMap j (gluingPullback φ) ≫ j.pushforward.map (gluingPullbackOpen φ) =
      pullback.snd _ _ := by
    rw [gluingPullbackOpen, Functor.map_comp, ← Category.assoc, unitMap_naturality, Category.assoc,
      unitMap_map_counitMap, Category.comp_id]
  rw [← Functor.map_comp, h₁, gluingPullbackClosed, Category.assoc, ← counitMap_naturality,
    ← Functor.map_comp_assoc, pullback.condition, Functor.map_comp, Category.assoc,
    map_unitMap_counitMap, Category.comp_id]

/-- The map from an object to the fibre product of its triple. -/
noncomputable def toGluingPullback (j : MorphismOfTopoi U E) (i : MorphismOfTopoi Z E) (F : E) :
    F ⟶ gluingPullback (i.inverseImage.map (unitMap j F)) :=
  pullback.lift (unitMap i F) (unitMap j F) (unitMap_naturality i (unitMap j F))

/-- Every object is the fibre product of its triple. -/
theorem isIso_toGluingPullback (h : IsGluing j i) (F : E) : IsIso (toGluingPullback j i F) := by
  have h₁ : i.inverseImage.map (toGluingPullback j i F) ≫ gluingPullbackClosed _ = 𝟙 _ := by
    rw [gluingPullbackClosed, ← Functor.map_comp_assoc, toGluingPullback, pullback.lift_fst,
      map_unitMap_counitMap]
  have h₂ : j.inverseImage.map (toGluingPullback j i F) ≫ gluingPullbackOpen _ = 𝟙 _ := by
    rw [gluingPullbackOpen, ← Functor.map_comp_assoc, toGluingPullback, pullback.lift_snd,
      map_unitMap_counitMap]
  have := isIso_gluingPullbackClosed h (i.inverseImage.map (unitMap j F))
  have := isIso_gluingPullbackOpen h (i.inverseImage.map (unitMap j F))
  refine h.isIso_of_isIso _ ?_ ?_
  · have : IsIso (i.inverseImage.map (toGluingPullback j i F) ≫
        gluingPullbackClosed (i.inverseImage.map (unitMap j F))) := by
      rw [h₁]
      infer_instance
    exact IsIso.of_isIso_comp_right _ (gluingPullbackClosed (i.inverseImage.map (unitMap j F)))
  · have : IsIso (j.inverseImage.map (toGluingPullback j i F) ≫
        gluingPullbackOpen (i.inverseImage.map (unitMap j F))) := by
      rw [h₂]
      infer_instance
    exact IsIso.of_isIso_comp_right _ (gluingPullbackOpen (i.inverseImage.map (unitMap j F)))

/-- Two maps with the same restrictions to the two parts are equal. -/
theorem IsGluing.hom_ext (h : IsGluing j i) {F G : E} {f g : F ⟶ G}
    (h₁ : i.inverseImage.map f = i.inverseImage.map g)
    (h₂ : j.inverseImage.map f = j.inverseImage.map g) : f = g := by
  have := isIso_toGluingPullback h G
  rw [← cancel_mono (toGluingPullback j i G)]
  refine pullback.hom_ext ?_ ?_
  · rw [Category.assoc, Category.assoc, toGluingPullback, pullback.lift_fst,
      ← unitMap_naturality, ← unitMap_naturality, h₁]
  · rw [Category.assoc, Category.assoc, toGluingPullback, pullback.lift_snd,
      ← unitMap_naturality, ← unitMap_naturality, h₂]

/-- Two maps of the parts that fit together come from a map. -/
theorem IsGluing.exists_map (h : IsGluing j i) {F G : E}
    (a : i.inverseImage.obj F ⟶ i.inverseImage.obj G)
    (b : j.inverseImage.obj F ⟶ j.inverseImage.obj G)
    (hw : a ≫ i.inverseImage.map (unitMap j G) =
      i.inverseImage.map (unitMap j F) ≫ i.inverseImage.map (j.pushforward.map b)) :
    ∃ f : F ⟶ G, i.inverseImage.map f = a ∧ j.inverseImage.map f = b := by
  have := isIso_toGluingPullback h G
  have hg : (unitMap i F ≫ i.pushforward.map a) ≫
      i.pushforward.map (i.inverseImage.map (unitMap j G)) =
      (unitMap j F ≫ j.pushforward.map b) ≫ unitMap i _ := by
    rw [Category.assoc, ← Functor.map_comp, hw, ← Functor.map_comp, unitMap_naturality]
  let g : F ⟶ gluingPullback (i.inverseImage.map (unitMap j G)) := pullback.lift _ _ hg
  let f : F ⟶ G := g ≫ inv (toGluingPullback j i G)
  have hf : f ≫ toGluingPullback j i G = g := by
    rw [Category.assoc, IsIso.inv_hom_id, Category.comp_id]
  have e₁ : f ≫ unitMap i G = unitMap i F ≫ i.pushforward.map a := by
    have := congrArg (fun s => s ≫ pullback.fst _ _) hf
    rw [Category.assoc, toGluingPullback, pullback.lift_fst, pullback.lift_fst] at this
    exact this
  have e₂ : f ≫ unitMap j G = unitMap j F ≫ j.pushforward.map b := by
    have := congrArg (fun s => s ≫ pullback.snd _ _) hf
    rw [Category.assoc, toGluingPullback, pullback.lift_snd, pullback.lift_snd] at this
    exact this
  exact ⟨f, hom_ext_unitMap i ((unitMap_naturality i f).trans e₁),
    hom_ext_unitMap j ((unitMap_naturality j f).trans e₂)⟩

/-- The gluing functor is an equivalence. -/
theorem IsGluing.isEquivalence (h : IsGluing j i) : (gluingFunctor j i).IsEquivalence := by
  have hfaithful : (gluingFunctor j i).Faithful := ⟨fun {F G f g} hfg =>
    h.hom_ext (congrArg (fun t => t.left) hfg) (congrArg (fun t => t.right) hfg)⟩
  have hfull : (gluingFunctor j i).Full := ⟨fun {F G} t => by
    obtain ⟨f, h₁, h₂⟩ := h.exists_map (F := F) (G := G) t.left t.right t.w
    exact ⟨f, CommaMorphism.ext h₁ h₂⟩⟩
  have hess : (gluingFunctor j i).EssSurj := ⟨fun T => by
    let φ : T.left ⟶ i.inverseImage.obj (j.pushforward.obj T.right) := T.hom
    let e₁ : i.inverseImage.obj (gluingPullback φ) ≅ T.left :=
      @asIso _ _ _ _ (gluingPullbackClosed φ) (isIso_gluingPullbackClosed h φ)
    let e₂ : j.inverseImage.obj (gluingPullback φ) ≅ T.right :=
      @asIso _ _ _ _ (gluingPullbackOpen φ) (isIso_gluingPullbackOpen h φ)
    exact ⟨gluingPullback φ, ⟨Comma.isoMk e₁ e₂ (gluingPullback_w φ).symm⟩⟩⟩
  exact { }

end Abstract

section Sheaves

variable {C : Type w} [SmallCategory C] {J : GrothendieckTopology C} (U : Sheaf J (Type w))

/-- The sieve of the arrows `W → V` such that `U` has a section on `W`. -/
def supportSieve (V : C) : Sieve V where
  arrows W _ := Nonempty (U.obj.obj (op W))
  downward_closed := fun ⟨x⟩ g => ⟨U.obj.map g.op x⟩

/-- The topology of the closed complement of `U`: a sieve is covering if it is covering for `J` once
we add the arrows `W → V` such that `U` has a section on `W`. -/
def complementTopology : GrothendieckTopology C where
  sieves V := {S | S ⊔ supportSieve U V ∈ J V}
  top_mem' V := J.superset_covering le_sup_left (J.top_mem V)
  pullback_stable' V W S g hS := by
    refine J.superset_covering ?_ (J.pullback_stable g hS)
    rintro X f (hf | hf)
    · exact Or.inl hf
    · exact Or.inr hf
  transitive' V S hS R hR := by
    refine J.transitive hS _ fun W g hg => ?_
    obtain hg | hg := hg
    · refine J.superset_covering ?_ (hR hg)
      rintro X f (hf | hf)
      · exact Or.inl hf
      · exact Or.inr hf
    · refine J.superset_covering (fun X f _ => Or.inr ?_) (J.top_mem W)
      exact ⟨U.obj.map f.op hg.some⟩

/-- An object is in the closed complement of `U` if and only if every object with a map to `U` has
exactly one map to it. -/
theorem closedComplement_iff (G : Sheaf J (Type w)) : closedComplement U G ↔
    ∀ T : Sheaf J (Type w), (T ⟶ U) → Nonempty (Unique (T ⟶ G)) := by
  change IsIso (prod.fst : U ⨯ G ⟶ U) ↔ _
  constructor
  · intro h T t
    let s : T ⟶ G := t ≫ inv (prod.fst : U ⨯ G ⟶ U) ≫ prod.snd
    refine ⟨⟨⟨s⟩, fun g => ?_⟩⟩
    have hg : prod.lift t g = t ≫ inv (prod.fst : U ⨯ G ⟶ U) := by
      rw [IsIso.eq_comp_inv, prod.lift_fst]
    change g = t ≫ inv (prod.fst : U ⨯ G ⟶ U) ≫ prod.snd
    rw [← Category.assoc, ← hg, prod.lift_snd]
  · intro h
    obtain ⟨⟨s, -⟩⟩ := h U (𝟙 U)
    refine ⟨prod.lift (𝟙 U) s.default, ?_, prod.lift_fst _ _⟩
    obtain ⟨hu⟩ := h (U ⨯ G) prod.fst
    refine Limits.prod.hom_ext ?_ ?_
    · rw [Category.assoc, prod.lift_fst, Category.comp_id, Category.id_comp]
    · exact (hu.uniq _).trans (hu.uniq _).symm

/-- The sheaves for the topology of the closed complement are in the closed complement. -/
theorem closedComplement_of_isSheaf {G : Sheaf J (Type w)}
    (hG : Presheaf.IsSheaf (complementTopology U) G.obj) : closedComplement U G := by
  rw [closedComplement_iff]
  intro T t
  -- `G` has exactly one section wherever `T` has one
  have hone {V : Cᵒᵖ} (x : T.obj.obj V) : Nonempty (Unique (G.obj.obj V)) := by
    have hbot : (⊥ : Sieve V.unop) ∈ complementTopology U V.unop :=
      J.superset_covering (fun X f _ => Or.inr ⟨U.obj.map f.op (t.hom.app V x)⟩)
        (J.top_mem V.unop)
    have h := (isSheaf_iff_isSheaf_of_type _ _).1 hG _ hbot
    obtain ⟨y, -, hy⟩ := h (fun _ _ hf => hf.elim) (fun _ _ _ _ _ _ _ hf => hf.elim)
    exact ⟨⟨⟨y⟩, fun z => hy z fun _ _ hf => hf.elim⟩⟩
  have hsub {V : Cᵒᵖ} (x : T.obj.obj V) (y z : G.obj.obj V) : y = z := by
    obtain ⟨u⟩ := hone x
    exact (u.uniq y).trans (u.uniq z).symm
  let s : T.obj ⟶ G.obj :=
    { app := fun V => ↾fun x => (hone x).some.default
      naturality := fun V W f => by
        ext x
        exact hsub (T.obj.map f x) _ _ }
  refine ⟨⟨⟨⟨s⟩⟩, fun g => ?_⟩⟩
  ext V x
  exact hsub x _ _

theorem le_complementTopology : J ≤ complementTopology U := fun _ _ hS =>
  J.superset_covering le_sup_left hS

variable {U}

/-- A map whose restriction to the open part is an isomorphism is bijective on the sections over
every `V` on which `U` has a section. -/
theorem bijective_app_of_open (j : MorphismOfTopoi (Over U) (Sheaf J (Type w)))
    (adj : Over.forget U ⊣ j.inverseImage) {F G : Sheaf J (Type w)} (f : F ⟶ G)
    [IsIso (j.inverseImage.map f)] (V : C) (hV : Nonempty (U.obj.obj (op V))) :
    Function.Bijective (f.hom.app (op V)) := by
  -- the sheaf of the object `V`, and its map to `U`
  let T : Sheaf J (Type w) := (presheafToSheaf J (Type w)).obj (yoneda.obj V)
  let e (H : Sheaf J (Type w)) : (T ⟶ H) ≃ H.obj.obj (op V) :=
    ((sheafificationAdjunction J (Type w)).homEquiv _ H).trans yonedaEquiv
  let X : Over U := Over.mk ((e U).symm hV.some)
  let e' (H : Sheaf J (Type w)) : (X ⟶ j.inverseImage.obj H) ≃ H.obj.obj (op V) :=
    (adj.homEquiv X H).symm.trans (e H)
  have h : (fun x => f.hom.app (op V) x) ∘ e' F = e' G ∘ fun t => t ≫ j.inverseImage.map f := by
    funext t
    change f.hom.app (op V) (yonedaEquiv ((sheafificationAdjunction J (Type w)).homEquiv _ F
        ((adj.homEquiv X F).symm t))) =
      yonedaEquiv ((sheafificationAdjunction J (Type w)).homEquiv _ G
        ((adj.homEquiv X G).symm (t ≫ j.inverseImage.map f)))
    rw [adj.homEquiv_naturality_right_symm, Adjunction.homEquiv_naturality_right]
    rfl
  have hb : Function.Bijective fun t : X ⟶ j.inverseImage.obj F => t ≫ j.inverseImage.map f :=
    ⟨fun _ _ ht => (cancel_mono (j.inverseImage.map f)).1 ht,
      fun t => ⟨t ≫ inv (j.inverseImage.map f), by simp⟩⟩
  have := (e' G).bijective.comp hb
  rw [← h] at this
  exact (Function.Bijective.of_comp_iff _ (e' F).bijective).1 this

/-- A map of sheaves is an isomorphism if its restriction to an open is, and if its restriction to
the closed complement is. -/
theorem isIso_of_open_closed (j : MorphismOfTopoi (Over U) (Sheaf J (Type w)))
    (adj : Over.forget U ⊣ j.inverseImage) {D : Type w} [SmallCategory D]
    {K : GrothendieckTopology D} (i : MorphismOfTopoi (Sheaf K (Type w)) (Sheaf J (Type w)))
    (hi : i.IsEmbedding) (hess : i.pushforward.essImage = closedComplement U)
    {F G : Sheaf J (Type w)} (f : F ⟶ G) [IsIso (i.inverseImage.map f)]
    [IsIso (j.inverseImage.map f)] : IsIso f := by
  have := hi.full
  have := hi.faithful
  have := i.preservesFiniteLimits
  let a := presheafToSheaf J (Type w)
  let adjL := (sheafificationAdjunction J (Type w)).comp i.adj
  have : PreservesFiniteLimits (a ⋙ i.inverseImage) := comp_preservesFiniteLimits _ _
  let Ji := LeftExactLocalization.topology adjL
  -- the topology of the closed part is coarser than the one of the complement
  have hle : Ji ≤ complementTopology U := by
    refine le_topology_of_closedSieves_isSheaf ?_
    rw [← isSheaf_iff_isSheaf_of_type, LeftExactLocalization.isSheaf_iff_essImage adjL]
    have hcs : Presheaf.IsSheaf (complementTopology U)
        (Functor.closedSieves (complementTopology U)).toFunctor :=
      (isSheaf_iff_isSheaf_of_type _ _).2 (classifier_isSheaf _)
    let G' : Sheaf J (Type w) := ⟨_, hcs.of_le (le_complementTopology U)⟩
    have hG' : i.pushforward.essImage G' := by
      rw [hess]
      exact closedComplement_of_isSheaf U hcs
    obtain ⟨A, ⟨e⟩⟩ := hG'
    exact ⟨A, ⟨(sheafToPresheaf J (Type w)).mapIso e⟩⟩
  -- so `f` is bijective for the topology of the complement
  have hL : IsIso ((a ⋙ i.inverseImage).map f.hom) := by
    let ε := sheafificationAdjunction J (Type w)
    have hn : a.map f.hom ≫ ε.counit.app G = ε.counit.app F ≫ f := ε.counit.naturality f
    have hF : IsIso (ε.counit.app F) := inferInstance
    have hG : IsIso (ε.counit.app G) := inferInstance
    have h : i.inverseImage.map (a.map f.hom) ≫ i.inverseImage.map (ε.counit.app G) =
        i.inverseImage.map (ε.counit.app F) ≫ i.inverseImage.map f := by
      rw [← Functor.map_comp, hn, Functor.map_comp]
    have h₁ : IsIso (i.inverseImage.map (a.map f.hom) ≫ i.inverseImage.map (ε.counit.app G)) := by
      rw [h]
      infer_instance
    have h₂ : IsIso (i.inverseImage.map (ε.counit.app G)) := inferInstance
    exact @IsIso.of_isIso_comp_right _ _ _ _ _ (i.inverseImage.map (a.map f.hom))
      (i.inverseImage.map (ε.counit.app G)) h₂ h₁
  let R := i.pushforward ⋙ sheafToPresheaf J (Type w)
  have hu : f.hom ≫ adjL.unit.app G.obj =
      adjL.unit.app F.obj ≫ R.map ((a ⋙ i.inverseImage).map f.hom) :=
    adjL.unit.naturality f.hom
  have hinj : Presheaf.IsLocallyInjective Ji (f.hom ≫ adjL.unit.app G.obj) := by
    rw [hu]
    infer_instance
  have hsurj : Presheaf.IsLocallySurjective Ji (f.hom ≫ adjL.unit.app G.obj) := by
    rw [hu]
    infer_instance
  have hinj' : Presheaf.IsLocallyInjective Ji f.hom :=
    Presheaf.isLocallyInjective_of_isLocallyInjective Ji f.hom (adjL.unit.app G.obj)
  have hsurj' : Presheaf.IsLocallySurjective Ji f.hom :=
    Presheaf.isLocallySurjective_of_isLocallySurjective_of_isLocallyInjective Ji f.hom
      (adjL.unit.app G.obj)
  have hb := bijective_app_of_open j adj f
  refine (Sheaf.isLocallyBijective_iff_isIso f).1 ⟨⟨fun {V} x y hxy => ?_⟩, ⟨fun {V} t => ?_⟩⟩
  · refine J.superset_covering (sup_le le_rfl ?_)
      (hle _ (Presheaf.equalizerSieve_mem Ji f.hom x y hxy))
    intro W g hg
    refine (hb W hg).injective ?_
    have hx := congrArg (fun s => s x) (f.hom.naturality g.op)
    have hy := congrArg (fun s => s y) (f.hom.naturality g.op)
    change f.hom.app _ (F.obj.map g.op x) = f.hom.app _ (F.obj.map g.op y)
    exact hx.trans ((congrArg (G.obj.map g.op) hxy).trans hy.symm)
  · refine J.superset_covering (sup_le le_rfl ?_) (hle _ (Presheaf.imageSieve_mem Ji f.hom t))
    intro W g hg
    exact (hb W hg).surjective _

/-- The gluing theorem needs these facts about an open and its closed complement. -/
theorem isGluing (hU : Mono (terminal.from U))
    (j : MorphismOfTopoi (Over U) (Sheaf J (Type w))) (adj : Over.forget U ⊣ j.inverseImage)
    {D : Type w} [SmallCategory D] {K : GrothendieckTopology D}
    (i : MorphismOfTopoi (Sheaf K (Type w)) (Sheaf J (Type w))) (hi : i.IsEmbedding)
    (hess : i.pushforward.essImage = closedComplement U) : IsGluing j i := by
  have hclosed (A : Sheaf K (Type w)) (T : Sheaf J (Type w)) (t : T ⟶ U) :
      Nonempty (Unique (T ⟶ i.pushforward.obj A)) := by
    refine (closedComplement_iff U _).1 ?_ T t
    rw [← hess]
    exact i.pushforward.obj_mem_essImage A
  -- `j^* i_* A` has exactly one map from any object
  have hterm (A : Sheaf K (Type w)) (T : Over U) :
      Nonempty (Unique (T ⟶ j.inverseImage.obj (i.pushforward.obj A))) := by
    obtain ⟨h⟩ := hclosed A T.left T.hom
    have h' : Unique ((Over.forget U).obj T ⟶ i.pushforward.obj A) := h
    exact ⟨(adj.homEquiv T _).symm.unique⟩
  have hsub : Over.forget U ⊣ j.inverseImage := adj
  refine ⟨fun A => ?_, fun B => ?_, fun {A A'} φ => ?_, fun {F G} f hf₁ hf₂ => ?_⟩
  · exact (MorphismOfTopoi.isEmbedding_iff_isIso_counit_app i).1 hi A
  · -- `Over.forget` is fully faithful because `U` is an open
    have hfull : (Over.forget U).Full := ⟨fun {X Y} g => ⟨Over.homMk g (by
      rw [← cancel_mono (terminal.from U)]
      exact Subsingleton.elim _ _), rfl⟩⟩
    let T : Adjunction.Triple (Over.forget U) j.inverseImage j.pushforward := ⟨adj, j.adj⟩
    have h₁ : IsIso adj.unit := inferInstance
    have h₂ : IsIso j.adj.counit := (T.isIso_unit_iff_isIso_counit).1 h₁
    infer_instance
  · let g : j.inverseImage.obj (i.pushforward.obj A') ⟶ j.inverseImage.obj (i.pushforward.obj A) :=
      (hterm A _).some.default
    refine ⟨g, ?_, ?_⟩
    · obtain ⟨_⟩ := hterm A (j.inverseImage.obj (i.pushforward.obj A))
      exact Subsingleton.elim _ _
    · obtain ⟨_⟩ := hterm A' (j.inverseImage.obj (i.pushforward.obj A'))
      exact Subsingleton.elim _ _
  · exact isIso_of_open_closed j adj i hi hess f

/-- IV.9.5.4 (gluing theorem): let `U` be an open of `E = Sh(C)`, with `j : E/U → E`, and let
`i : Z → E` be an embedding whose image is the closed complement of `U`. Then `E` is equivalent to
the category of triples `(A, B, A → i^* j_* B)`. -/
theorem gluingStatement : GluingStatement.{w} := by
  intro C _ J U hU j ⟨adj⟩ D _ K i hi hess
  exact (isGluing hU j adj i hi hess).isEquivalence

end Sheaves

end SGA.SGA4.ExposeIV
