/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import Mathlib.AlgebraicGeometry.Sites.EtalePoint
import SGA.Foundations.Etale.HigherDirectImage

/-!
# SGA 4, Exposé XII, 3.3: `H¹` can be killed

Let `F` be a sheaf of groups on the small étale site of `X`. Choose a geometric point over each point of `X`. Let `G(W)` be the
group of functions that send a geometric point of `W`, over one of the chosen points, to an element of the stalk of `F` there
(Godement). Then:

* `G` is a sheaf of groups, and `F → G` is injective (`isSheaf_godement`, `injective_toGodement`);
* every `G`-torsor over every étale `X`-scheme is trivial (`subsingleton_H1_godement`), so `R¹f_* G` is trivial for every
  morphism `f : X → Y` (`subsingleton_etaleR1Pushforward`).

This is the first half of XII.3.3 (`exists_embedding_subsingleton_H1`). The torsor part is done for any site with a family of points. The second
half, about constructible sheaves of ind-`L`-groups on a noetherian scheme, is not here.
-/

universe w t v u

open CategoryTheory Limits Opposite

namespace SGA.SGA4.ExposeXII

/-! ### Functors with the properties of a point -/

/-- The properties of the fibre functor of a point of a site that are needed below. Unlike a point, such a functor may send the final
object to a set with many elements. -/
structure IsPointLike {C : Type u} [Category.{v} C] (J : GrothendieckTopology C) (φ : C ⥤ Type w) : Prop where
  /-- Two elements with the same image come from one element. -/
  exists_cospan {X Y Z : C} (f : X ⟶ Z) (g : Y ⟶ Z) (x : φ.obj X) (y : φ.obj Y) (h : φ.map f x = φ.map g y) :
    ∃ (W : C) (a : W ⟶ X) (b : W ⟶ Y) (c : φ.obj W), φ.map a c = x ∧ φ.map b c = y ∧ a ≫ f = b ≫ g
  /-- Two arrows that agree on an element become equal. -/
  exists_equalizer {X Y : C} (f g : X ⟶ Y) (x : φ.obj X) (h : φ.map f x = φ.map g x) :
    ∃ (W : C) (a : W ⟶ X) (c : φ.obj W), φ.map a c = x ∧ a ≫ f = a ≫ g
  /-- Elements lift along covering sieves. -/
  exists_lift {X : C} (R : Sieve X) (hR : R ∈ J X) (x : φ.obj X) : ∃ (Y : C) (f : Y ⟶ X) (y : φ.obj Y), R f ∧ φ.map f y = x

/-- The fibre functor of a point. -/
theorem isPointLike_fiber {C : Type u} [Category.{v} C] {J : GrothendieckTopology C} (Φ : J.Point) : IsPointLike J Φ.fiber where
  exists_cospan {X Y Z} f g x y h := by
    let A : Φ.fiber.Elements := ⟨X, x⟩
    let B : Φ.fiber.Elements := ⟨Y, y⟩
    let D : Φ.fiber.Elements := ⟨Z, Φ.fiber.map f x⟩
    let a : A ⟶ D := ⟨f, rfl⟩
    let b : B ⟶ D := ⟨g, h.symm⟩
    obtain ⟨W, p, q, hpq⟩ := IsCofiltered.cospan a b
    exact ⟨W.1, p.1, q.1, W.2, p.2, q.2, congrArg Subtype.val hpq⟩
  exists_equalizer {X Y} f g x h := by
    let A : Φ.fiber.Elements := ⟨X, x⟩
    let D : Φ.fiber.Elements := ⟨Y, Φ.fiber.map f x⟩
    let a : A ⟶ D := ⟨f, rfl⟩
    let b : A ⟶ D := ⟨g, h.symm⟩
    exact ⟨(IsCofiltered.eq a b).1, (IsCofiltered.eqHom a b).1, (IsCofiltered.eq a b).2, (IsCofiltered.eqHom a b).2,
      congrArg Subtype.val (IsCofiltered.eq_condition a b)⟩
  exists_lift {X} R hR x := by
    obtain ⟨Y, f, hf, y, hy⟩ := Φ.jointly_surjective R hR x
    exact ⟨Y, f, y, hf, hy⟩

/-- The properties pass to the category of objects over `U`. -/
theorem IsPointLike.over {C : Type u} [Category.{v} C] {J : GrothendieckTopology C} {φ : C ⥤ Type w} (h : IsPointLike J φ) (U : C) :
    IsPointLike (J.over U) (Over.forget U ⋙ φ) where
  exists_cospan {X Y Z} f g x y e := by
    obtain ⟨W, a, b, c, ha, hb, hab⟩ := h.exists_cospan f.left g.left x y e
    let W' : Over U := Over.mk (a ≫ X.hom)
    have hb' : b ≫ Y.hom = a ≫ X.hom := by
      rw [← Over.w f, ← Over.w g, ← Category.assoc, ← Category.assoc, hab]
    exact ⟨W', Over.homMk a rfl, Over.homMk b hb', c, ha, hb, Over.OverMorphism.ext hab⟩
  exists_equalizer {X Y} f g x e := by
    obtain ⟨W, a, c, ha, hab⟩ := h.exists_equalizer f.left g.left x e
    exact ⟨Over.mk (a ≫ X.hom), Over.homMk a rfl, c, ha, Over.OverMorphism.ext hab⟩
  exists_lift {X} R hR x := by
    obtain ⟨Y, f, y, hf, hy⟩ := h.exists_lift (Sieve.overEquiv X R) (GrothendieckTopology.mem_over_iff J R |>.1 hR) x
    exact ⟨Over.mk (f ≫ X.hom), Over.homMk f rfl, y, (Sieve.overEquiv_iff R f).1 hf, hy⟩

/-! ### The sheaf of Godement -/

section Godement

variable {C : Type u} [Category.{v} C] (J : GrothendieckTopology C) {ι : Type w} (φ : ι → C ⥤ Type w) (M : ι → Type w) [∀ i, Group (M i)]

/-- The presheaf of groups `W ↦ ∏_i Map(φ_i(W), M_i)`. -/
def godement : Cᵒᵖ ⥤ GrpCat.{w} where
  obj W := GrpCat.of (∀ i, (φ i).obj W.unop → M i)
  map f := GrpCat.ofHom
    { toFun := fun g i x => g i ((φ i).map f.unop x)
      map_one' := rfl
      map_mul' := fun _ _ => rfl }
  map_id W := by
    ext g i x
    exact congrArg (g i) (Functor.map_id_apply (φ i) _ x)
  map_comp f h := by
    ext g i x
    exact congrArg (g i) (Functor.map_comp_apply (φ i) h.unop f.unop x)

variable {J φ}

/-- The presheaf of Godement is a sheaf. -/
theorem isSheaf_godement (hφ : ∀ i, IsPointLike J (φ i)) :
    Presieve.IsSheaf J (godement φ M ⋙ CategoryTheory.forget GrpCat) := by
  intro X R hR x hx
  let y {Y : C} (f : Y ⟶ X) (hf : R f) : ∀ i, (φ i).obj Y → M i := x f hf
  -- The value at an element does not depend on the lift.
  have key : ∀ (i : ι) {Y Y' : C} (f : Y ⟶ X) (hf : R f) (f' : Y' ⟶ X) (hf' : R f') (a : (φ i).obj Y) (a' : (φ i).obj Y'),
      (φ i).map f a = (φ i).map f' a' → y f hf i a = y f' hf' i a' := by
    intro i Y Y' f hf f' hf' a a' h
    obtain ⟨W, p, q, c, hp, hq, hpq⟩ := (hφ i).exists_cospan f f' a a' h
    have h1 : (fun j r => y f hf j ((φ j).map p r)) = fun j r => y f' hf' j ((φ j).map q r) := hx p q hf hf' hpq
    have h2 := congrFun (congrFun h1 i) c
    rw [← hp, ← hq]
    exact h2
  choose Y f a hf ha using fun (i : ι) (z : (φ i).obj X) => (hφ i).exists_lift R hR z
  refine ⟨(fun i z => y (f i z) (hf i z) i (a i z) : ∀ i, (φ i).obj X → M i), fun Z g hg => ?_, fun s hs => ?_⟩
  · funext i z
    exact key i _ _ g hg _ z (ha i _)
  · funext i z
    have h1 : (fun j r => (s : ∀ i, (φ i).obj X → M i) j ((φ j).map (f i z) r)) = y (f i z) (hf i z) := hs (f i z) (hf i z)
    have h2 := congrFun (congrFun h1 i) (a i z)
    rw [ha] at h2
    exact h2

/-- Every torsor under the sheaf of Godement is trivial, if the site has a final object. -/
theorem nonempty_section_of_torsor_godement (hφ : ∀ i, IsPointLike J (φ i)) {T : C} (hT : IsTerminal T) (P : Torsor J (godement φ M)) :
    Nonempty (P.obj.obj (op T)) := by
  obtain ⟨R, hR, hP⟩ := P.locallyNonempty T
  -- A base point of the torsor at each element over `T`.
  choose W f₀ a₀ hf₀ ha₀ using fun (i : ι) (t : (φ i).obj T) => (hφ i).exists_lift R hR t
  let p₀ (i : ι) (t : (φ i).obj T) : P.obj.obj (op (W i t)) := (hP (f₀ i t) (hf₀ i t)).some
  let ev {Z : C} (g : (godement φ M).obj (op Z)) (i : ι) (z : (φ i).obj Z) : M i := (g : ∀ i, (φ i).obj Z → M i) i z
  have ev_map : ∀ {Z Z' : C} (r : Z' ⟶ Z) (g : (godement φ M).obj (op Z)) (i : ι) (z : (φ i).obj Z'),
      ev ((godement φ M).map r.op g) i z = ev g i ((φ i).map r z) := fun _ _ _ _ => rfl
  -- Comparison of a section with the base point.
  have key : ∀ (i : ι) {V : C} (x : (φ i).obj V) (p : P.obj.obj (op V)) {Z Z' : C} (a : Z ⟶ V) (b : Z ⟶ W i ((φ i).map (hT.from V) x))
      (z : (φ i).obj Z) (a' : Z' ⟶ V) (b' : Z' ⟶ W i ((φ i).map (hT.from V) x)) (z' : (φ i).obj Z'), (φ i).map a z = x →
      (φ i).map b z = a₀ i _ → (φ i).map a' z' = x → (φ i).map b' z' = a₀ i _ →
      ev (P.diff (P.obj.map a.op p) (P.obj.map b.op (p₀ i _))) i z = ev (P.diff (P.obj.map a'.op p) (P.obj.map b'.op (p₀ i _))) i z' := by
    intro i V x p Z Z' a b z a' b' z' ha hb ha' hb'
    obtain ⟨Z₁, r, r', z₁, hr, hr', hrr⟩ := (hφ i).exists_cospan a a' z z' (ha.trans ha'.symm)
    obtain ⟨Z₂, s, z₂, hs, hss⟩ := (hφ i).exists_equalizer (r ≫ b) (r' ≫ b') z₁ (by
      rw [Functor.map_comp_apply, Functor.map_comp_apply, hr, hr', hb, hb'])
    have e1 : (φ i).map (s ≫ r) z₂ = z := by rw [Functor.map_comp_apply, hs, hr]
    have e2 : (φ i).map (s ≫ r') z₂ = z' := by rw [Functor.map_comp_apply, hs, hr']
    rw [← e1, ← e2, ← ev_map, ← ev_map, P.map_diff, P.map_diff]
    have h1 : P.obj.map (s ≫ r).op (P.obj.map a.op p) = P.obj.map (s ≫ r').op (P.obj.map a'.op p) := by
      rw [← Functor.map_comp_apply, ← Functor.map_comp_apply, ← op_comp, ← op_comp, Category.assoc, Category.assoc, hrr]
    have h2 : P.obj.map (s ≫ r).op (P.obj.map b.op (p₀ i ((φ i).map (hT.from V) x))) =
        P.obj.map (s ≫ r').op (P.obj.map b'.op (p₀ i ((φ i).map (hT.from V) x))) := by
      rw [← Functor.map_comp_apply, ← Functor.map_comp_apply, ← op_comp, ← op_comp, Category.assoc, Category.assoc, hss]
    rw [h1, h2]
  -- The section agrees with the base point at an element.
  let Good {V : C} (p : P.obj.obj (op V)) : Prop := ∀ (i : ι) (x : (φ i).obj V) {Z : C} (a : Z ⟶ V)
    (b : Z ⟶ W i ((φ i).map (hT.from V) x)) (z : (φ i).obj Z), (φ i).map a z = x → (φ i).map b z = a₀ i _ →
      ev (P.diff (P.obj.map a.op p) (P.obj.map b.op (p₀ i _))) i z = 1
  have hlift : ∀ (i : ι) {V : C} (x : (φ i).obj V), ∃ (Z : C) (a : Z ⟶ V) (b : Z ⟶ W i ((φ i).map (hT.from V) x)) (z : (φ i).obj Z),
      (φ i).map a z = x ∧ (φ i).map b z = a₀ i _ := by
    intro i V x
    obtain ⟨Z, a, b, z, h1, h2, -⟩ := (hφ i).exists_cospan (hT.from V) (f₀ i ((φ i).map (hT.from V) x)) x (a₀ i _) (ha₀ i _).symm
    exact ⟨Z, a, b, z, h1, h2⟩
  have hgood : ∀ {V : C}, Nonempty (P.obj.obj (op V)) → ∃ p : P.obj.obj (op V), Good p := by
    rintro V ⟨p⟩
    choose Z a b z h1 h2 using fun (i : ι) (x : (φ i).obj V) => hlift i x
    let g : (godement φ M).obj (op V) :=
      (fun i x => ev (P.diff (P.obj.map (a i x).op p) (P.obj.map (b i x).op (p₀ i _))) i (z i x) : ∀ i, (φ i).obj V → M i)
    refine ⟨g • p, fun i x Z' a' b' z' ha' hb' => ?_⟩
    rw [P.map_smul', P.diff_smul_left]
    have e1 : ev (P.diff (P.obj.map a'.op p) (P.obj.map b'.op (p₀ i _))) i z' = ev g i x :=
      key i x p a' b' z' _ _ _ ha' hb' (h1 i x) (h2 i x)
    have e2 : ev ((godement φ M).map a'.op g) i z' = ev g i x := by rw [ev_map, ha']
    change ev (P.diff (P.obj.map a'.op p) (P.obj.map b'.op (p₀ i _))) i z' * (ev ((godement φ M).map a'.op g) i z')⁻¹ = 1
    rw [e1, e2, mul_inv_cancel]
  have huniq : ∀ {V : C} (p p' : P.obj.obj (op V)), Good p → Good p' → p = p' := by
    intro V p p' hp hp'
    obtain ⟨g, rfl⟩ : ∃ g : (godement φ M).obj (op V), g • p = p' := (P.existsUnique_smul' p p').exists
    have hg : g = 1 := by
      funext i x
      obtain ⟨Z, a, b, z, h1, h2⟩ := hlift i x
      have e1 := hp i x a b z h1 h2
      have e2 := hp' i x a b z h1 h2
      rw [P.map_smul', P.diff_smul_left] at e2
      have e3 : ev (P.diff (P.obj.map a.op p) (P.obj.map b.op (p₀ i _))) i z * (ev ((godement φ M).map a.op g) i z)⁻¹ = 1 := e2
      rw [e1, one_mul, inv_eq_one, ev_map, h1] at e3
      exact e3
    rw [hg, one_smul]
  have hres : ∀ {V V' : C} (r : V' ⟶ V) (p : P.obj.obj (op V)), Good p → Good (P.obj.map r.op p) := by
    intro V V' r p hp i x Z a b z ha hb
    have ht : (φ i).map (hT.from V) ((φ i).map r x) = (φ i).map (hT.from V') x := by
      rw [← Functor.map_comp_apply]
      exact congrArg (fun k => (φ i).map k x) (hT.hom_ext _ _)
    -- Transport the base point along the equality of the two elements over `T`.
    have gen : ∀ (τ : (φ i).obj T) (hτ : τ = (φ i).map (hT.from V) ((φ i).map r x)) (b : Z ⟶ W i τ), (φ i).map b z = a₀ i τ →
        ev (P.diff (P.obj.map a.op (P.obj.map r.op p)) (P.obj.map b.op (p₀ i τ))) i z = 1 := by
      rintro τ rfl b hb
      have e := hp i ((φ i).map r x) (a ≫ r) b z (by rw [Functor.map_comp_apply, ha]) hb
      rw [op_comp, Functor.map_comp_apply] at e
      exact e
    exact gen _ ht.symm b hb
  -- Glue the good sections.
  choose q hq using fun {V : C} (f : V ⟶ T) (hf : R f) => hgood (hP f hf)
  obtain ⟨s, -, -⟩ := P.isSheaf R hR (fun V f hf => q f hf) fun V₁ V₂ V' r₁ r₂ f₁ f₂ h₁ h₂ _ =>
    huniq _ _ (hres r₁ _ (hq f₁ h₁)) (hres r₂ _ (hq f₂ h₂))
  exact ⟨s⟩

/-- XII.3.3: the sets `H¹(U, G)` are trivial for the sheaf `G` of Godement, for every object `U` of the site. -/
theorem subsingleton_H1_godement (hφ : ∀ i, IsPointLike J (φ i)) (U : C) :
    Subsingleton (H1 (J.over U) (PresheafOfGroups.over (godement φ M) U)) := by
  have hφ' : ∀ i, IsPointLike (J.over U) (Over.forget U ⋙ φ i) := fun i => (hφ i).over U
  have hG := isSheaf_godement M hφ'
  have key : ∀ c : H1 (J.over U) (godement (fun i => Over.forget U ⋙ φ i) M), c = H1.trivialClass _ _ hG := by
    intro c
    obtain ⟨P, rfl⟩ := H1.mk_surjective c
    rw [Torsor.class_eq_trivialClass_iff hG P]
    obtain ⟨s⟩ := nonempty_section_of_torsor_godement M hφ' (Over.mkIdTerminal : IsTerminal (Over.mk (𝟙 U))) P
    exact ⟨⟨fun V => P.obj.map ((Over.mkIdTerminal).from V.unop).op s, fun {V V'} f => by
      refine (Functor.map_comp_apply P.obj _ f s).symm.trans ?_
      exact congrArg (fun k => P.obj.map k s) (Quiver.Hom.unop_inj (Over.mkIdTerminal.hom_ext _ _))⟩⟩
  exact ⟨fun c c' => (key c).trans (key c').symm⟩

end Godement

/-! ### The embedding of a sheaf of groups -/

section Embedding

variable {C : Type u} [Category.{v} C] [LocallySmall.{w} C] {J : GrothendieckTopology C}

/-- Groups have colimits over the filtered categories that define stalks. -/
theorem hasColimitsOfShape_elements (Ψ : GrothendieckTopology.Point.{w} J) : HasColimitsOfShape Ψ.fiber.Elementsᵒᵖ GrpCat.{w} := by
  have : HasColimitsOfShape (FinallySmall.FilteredFinalModel.{w} Ψ.fiber.Elementsᵒᵖ) GrpCat.{w} :=
    ⟨fun D => ⟨⟨{ cocone := GrpCat.FilteredColimits.colimitCocone.{w, w} D
                  isColimit := GrpCat.FilteredColimits.colimitCoconeIsColimit.{w, w} D }⟩⟩⟩
  exact Functor.Final.hasColimitsOfShape_of_final (FinallySmall.fromFilteredFinalModel.{w} Ψ.fiber.Elementsᵒᵖ)

/-- The underlying set of such a colimit of groups is the colimit of the underlying sets. -/
theorem preservesColimitsOfShape_elements (Ψ : GrothendieckTopology.Point.{w} J) :
    PreservesColimitsOfShape Ψ.fiber.Elementsᵒᵖ (CategoryTheory.forget GrpCat.{w}) :=
  Functor.Final.preservesColimitsOfShape_of_final (FinallySmall.fromFilteredFinalModel.{w} Ψ.fiber.Elementsᵒᵖ) _

attribute [local instance] hasColimitsOfShape_elements preservesColimitsOfShape_elements

/-- The stalk of a presheaf of groups. -/
noncomputable def groupStalk (Ψ : GrothendieckTopology.Point.{w} J) (F : Cᵒᵖ ⥤ GrpCat.{w}) : GrpCat.{w} :=
  colimit ((CategoryOfElements.π Ψ.fiber).op ⋙ F)

/-- The germ of a section. -/
noncomputable def germ (Ψ : GrothendieckTopology.Point.{w} J) (F : Cᵒᵖ ⥤ GrpCat.{w}) {W : C} (x : Ψ.fiber.obj W) :
    F.obj (op W) ⟶ groupStalk Ψ F :=
  colimit.ι ((CategoryOfElements.π Ψ.fiber).op ⋙ F) (op ⟨W, x⟩)

theorem map_germ (Ψ : GrothendieckTopology.Point.{w} J) (F : Cᵒᵖ ⥤ GrpCat.{w}) {W V : C} (f : V ⟶ W) (y : Ψ.fiber.obj V) :
    F.map f.op ≫ germ Ψ F y = germ Ψ F (Ψ.fiber.map f y) := by
  let A : Ψ.fiber.Elements := ⟨V, y⟩
  let B : Ψ.fiber.Elements := ⟨W, Ψ.fiber.map f y⟩
  let a : A ⟶ B := ⟨f, rfl⟩
  exact colimit.w ((CategoryOfElements.π Ψ.fiber).op ⋙ F) a.op

/-- Two sections with the same germ agree on a neighbourhood. -/
theorem exists_restrict_eq_of_germ_eq (Ψ : GrothendieckTopology.Point.{w} J) (F : Cᵒᵖ ⥤ GrpCat.{w}) {W : C} (x : Ψ.fiber.obj W)
    (s t : F.obj (op W)) (h : germ Ψ F x s = germ Ψ F x t) :
    ∃ (Y : C) (f : Y ⟶ W) (y : Ψ.fiber.obj Y), Ψ.fiber.map f y = x ∧ F.map f.op s = F.map f.op t := by
  let D := (CategoryOfElements.π Ψ.fiber).op ⋙ F
  have hc := isColimitOfPreserves (CategoryTheory.forget GrpCat.{w}) (colimit.isColimit D)
  obtain ⟨k, a, b, hab⟩ := (Types.FilteredColimit.isColimit_eq_iff (D ⋙ CategoryTheory.forget GrpCat.{w}) hc (i := op ⟨W, x⟩) (j := op ⟨W, x⟩)
    (xi := s) (xj := t)).1 h
  -- Make the two arrows equal.
  let c := IsFiltered.coeqHom a b
  refine ⟨(IsFiltered.coeq a b).unop.1, (a ≫ c).unop.1, (IsFiltered.coeq a b).unop.2, (a ≫ c).unop.2, ?_⟩
  have e : a ≫ c = b ≫ c := IsFiltered.coeq_condition a b
  have h1 : D.map c (D.map a s) = D.map c (D.map b t) := congrArg (D.map c) hab
  have h2 : D.map (a ≫ c) s = D.map (b ≫ c) t := by
    rw [D.map_comp, D.map_comp, GrpCat.comp_apply, GrpCat.comp_apply]
    exact h1
  rw [← e] at h2
  exact h2

variable {ι : Type w} (Φ : ι → GrothendieckTopology.Point.{w} J) (F : Cᵒᵖ ⥤ GrpCat.{w})

/-- The stalks of a presheaf of groups. -/
noncomputable abbrev stalkGroup (i : ι) : Type w := groupStalk (Φ i) F

/-- The map from `F` to its sheaf of Godement: a section goes to all its germs. -/
noncomputable def toGodement : F ⟶ godement (fun i => (Φ i).fiber) (stalkGroup Φ F) where
  app W := GrpCat.ofHom
    { toFun := fun s i x => germ (Φ i) F x s
      map_one' := by
        funext i x
        exact map_one (germ (Φ i) F x).hom
      map_mul' := fun s t => by
        funext i x
        exact map_mul (germ (Φ i) F x).hom s t }
  naturality W W' f := by
    refine ConcreteCategory.hom_ext _ _ fun s => funext fun i => funext fun x => ?_
    exact congrArg (fun k => (ConcreteCategory.hom k) s) (map_germ (Φ i) F f.unop x)

/-- A conservative family of points sees the coverings. -/
theorem mem_of_isConservativeFamilyOfPoints [HasSheafify J (Type w)] [J.WEqualsLocallyBijective (Type w)]
    (hΦ : (ObjectProperty.ofObj Φ).IsConservativeFamilyOfPoints) ⦃X : C⦄ (R : Sieve X)
    (h : ∀ (i : ι) (x : (Φ i).fiber.obj X), ∃ (Y : C) (f : Y ⟶ X) (y : (Φ i).fiber.obj Y), R f ∧ (Φ i).fiber.map f y = x) : R ∈ J X := by
  obtain ⟨κ, Y, g, rfl⟩ := R.exists_eq_ofArrows
  refine (hΦ.jointly_reflect_ofArrows_mem_of_small g).2 ?_
  rintro ⟨_, ⟨i⟩⟩ t
  obtain ⟨Z, f, z, hf, hz⟩ := h i t
  obtain ⟨k, a, rfl⟩ := (Sieve.mem_ofArrows_iff _ _ _).1 hf
  exact ⟨k, (Φ i).fiber.map a z, ((Functor.map_comp_apply (Φ i).fiber a (g k) z).symm).trans hz⟩

/-- XII.3.3: the map from a sheaf of groups `F` to its sheaf of Godement is injective, if the points see the coverings. -/
theorem injective_toGodement
    (hΦ : ∀ ⦃X : C⦄ (R : Sieve X), (∀ (i : ι) (x : (Φ i).fiber.obj X), ∃ (Y : C) (f : Y ⟶ X) (y : (Φ i).fiber.obj Y), R f ∧ (Φ i).fiber.map f y = x) →
      R ∈ J X)
    (hF : Presieve.IsSheaf J (F ⋙ CategoryTheory.forget GrpCat)) (W : C) : Function.Injective ((toGodement Φ F).app (op W)) := by
  intro s t hst
  have hst' : ∀ (i : ι) (x : (Φ i).fiber.obj W), germ (Φ i) F x s = germ (Φ i) F x t := fun i x =>
    congrFun (congrFun hst i) x
  let R : Sieve W :=
    { arrows := fun V f => F.map f.op s = F.map f.op t
      downward_closed := by
        intro Y Z f hf g
        rw [op_comp, F.map_comp, GrpCat.comp_apply, GrpCat.comp_apply, hf] }
  refine (hF R (hΦ R fun i x => ?_)).isSeparatedFor.ext fun V f hf => hf
  obtain ⟨Y, f, y, hy, hyst⟩ := exists_restrict_eq_of_germ_eq (Φ i) F x s t (hst' i x)
  exact ⟨Y, f, y, hyst, hy⟩

end Embedding

/-! ### Schemes -/

section Schemes

open AlgebraicGeometry

variable {X : Scheme.{u}}

/-- A geometric point over each point of `X`, with separably closed residue field, as a point of the small étale site. -/
noncomputable def chosenPoint (x : X) : GrothendieckTopology.Point.{u} X.smallEtaleTopology :=
  Scheme.pointSmallEtale ((Scheme.SpecToEquivOfField (SeparableClosure (X.residueField x)) X).2
    ⟨x, CommRingCat.ofHom (algebraMap (X.residueField x) (SeparableClosure (X.residueField x)))⟩)

/-- The chosen points see the coverings. -/
theorem mem_of_forall_chosenPoint ⦃W : X.Etale⦄ (R : Sieve W) (h : ∀ (x : X) (t : (chosenPoint x).fiber.obj W),
    ∃ (Y : X.Etale) (f : Y ⟶ W) (y : (chosenPoint x).fiber.obj Y), R f ∧ (chosenPoint x).fiber.map f y = t) :
    R ∈ X.smallEtaleTopology W :=
  mem_of_isConservativeFamilyOfPoints (J := X.smallEtaleTopology) (fun x : X => chosenPoint x)
    (Scheme.isConservativeFamilyOfPoints_pointSmallEtale' X) R h

variable (F : X.Etaleᵒᵖ ⥤ GrpCat.{u})

/-- The sheaf of Godement of a sheaf of groups on the small étale site of a scheme. -/
noncomputable abbrev etaleGodement : X.Etaleᵒᵖ ⥤ GrpCat.{u} := godement (fun x : X => (chosenPoint x).fiber) (stalkGroup chosenPoint F)

/-- XII.3.3, first half. Let `F` be a sheaf of groups on the small étale site of a scheme `X`. There is a sheaf of groups `G` and an
injective map `F → G` such that `H¹(X', G)` is trivial for every étale `X`-scheme `X'`. -/
theorem exists_embedding_subsingleton_H1 (hF : Presieve.IsSheaf X.smallEtaleTopology (F ⋙ CategoryTheory.forget GrpCat)) :
    ∃ (G : X.Etaleᵒᵖ ⥤ GrpCat.{u}) (u : F ⟶ G), Presieve.IsSheaf X.smallEtaleTopology (G ⋙ CategoryTheory.forget GrpCat) ∧
      (∀ W : X.Etale, Function.Injective (u.app (op W))) ∧
      ∀ W : X.Etale, Subsingleton (H1 (X.smallEtaleTopology.over W) (PresheafOfGroups.over G W)) :=
  have hφ := fun x : X => isPointLike_fiber (chosenPoint x)
  ⟨etaleGodement F, toGodement chosenPoint F, isSheaf_godement _ hφ, injective_toGodement chosenPoint F mem_of_forall_chosenPoint hF,
    fun W => subsingleton_H1_godement _ hφ W⟩

/-- XII.3.3: if `H¹(X', G)` is trivial for every étale `X`-scheme `X'`, then `R¹f_* G` is trivial, for every morphism `f : X → Y`. So the sheaf `G` of
`exists_embedding_subsingleton_H1` has a trivial `R¹f_* G`, for every `f`. -/
theorem subsingleton_etaleR1Pushforward {Y : Scheme.{u}} (f : X ⟶ Y) {G : X.Etaleᵒᵖ ⥤ GrpCat.{u}}
    (hG : ∀ W : X.Etale, Subsingleton (H1 (X.smallEtaleTopology.over W) (PresheafOfGroups.over G W))) (V : Y.Etale) :
    Subsingleton ((Scheme.etaleR1Pushforward f G).obj.obj (op V)) := by
  have hP : ∀ V : Y.Etale, Subsingleton ((Scheme.etaleR1PushforwardPresheaf f G).obj (op V)) := fun V => hG _
  refine ⟨fun a b => ?_⟩
  have hs : Presieve.IsSheaf Y.smallEtaleTopology (Scheme.etaleR1Pushforward f G).obj :=
    (isSheaf_iff_isSheaf_of_type _ _).1 (Scheme.etaleR1Pushforward f G).property
  have hsurj : Presheaf.IsLocallySurjective Y.smallEtaleTopology
      (toSheafify Y.smallEtaleTopology (Scheme.etaleR1PushforwardPresheaf f G)) := inferInstance
  -- Both sections come from the presheaf, locally.
  have ha := Presheaf.imageSieve_mem Y.smallEtaleTopology (toSheafify Y.smallEtaleTopology (Scheme.etaleR1PushforwardPresheaf f G)) (U := op V) a
  have hb := Presheaf.imageSieve_mem Y.smallEtaleTopology (toSheafify Y.smallEtaleTopology (Scheme.etaleR1PushforwardPresheaf f G)) (U := op V) b
  refine (hs _ (Y.smallEtaleTopology.intersection_covering ha hb)).isSeparatedFor.ext ?_
  rintro V' r ⟨⟨s, hs⟩, ⟨t, ht⟩⟩
  refine hs.symm.trans (Eq.trans ?_ ht)
  have := hP V'
  exact congrArg _ (Subsingleton.elim s t)

end Schemes

end SGA.SGA4.ExposeXII
