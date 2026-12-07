/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.Etale.InverseImageGroup
import SGA.Foundations.Etale.LocallyConstant

/-!
# Constant sheaves of groups and their torsors

Let `C` be a group. A sheaf of groups `G` on the étale site of `X` is constant with value `C` when there are maps
`C → G(W)` such that every section of `G` comes locally from `C`, and different elements of `C` give different
sections over every nonempty `W` (`Scheme.ConstantGroup`).

* `ConstantGroup.isLocallyConstantFiniteSheaf`: if `C` is finite, `G` is locally constant with finite values.
* `ConstantGroup.inverseImage`: the inverse image of a constant group is constant with the same value.
* `ConstantGroup.torsor`: an étale `E ⟶ X` on which `C` acts, simply transitively locally, defines a `G`-torsor.
-/

universe u

open CategoryTheory Limits Opposite

-- See the comment in `SGA.Foundations.Etale.Functoriality`.
set_option backward.isDefEq.respectTransparency false

namespace AlgebraicGeometry.Scheme

/-- `G` is a constant sheaf of groups with value `C`. -/
structure ConstantGroup {X : Scheme.{u}} (G : X.Etaleᵒᵖ ⥤ GrpCat.{u}) (C : Type u) [Group C] where
  /-- The section of `G` defined by an element of `C`. -/
  γ (W : X.Etale) : C →* G.obj (op W)
  map_γ {W W' : X.Etale} (a : W' ⟶ W) (c : C) : G.map a.op (γ W c) = γ W' c
  exists_local (W : X.Etale) (g : G.obj (op W)) (w : W.left) :
    ∃ (V : X.Etale) (a : V ⟶ W) (c : C), w ∈ Set.range a.left ∧ G.map a.op g = γ V c
  eq_one (W : X.Etale) (_ : W.left) (c : C) (h : γ W c = 1) : c = 1

namespace ConstantGroup

variable {X : Scheme.{u}} {G : X.Etaleᵒᵖ ⥤ GrpCat.{u}} {C : Type u} [Group C] (γ : ConstantGroup G C)

include γ in
lemma γ_injective (W : X.Etale) (w : W.left) : Function.Injective (γ.γ W) :=
  (injective_iff_map_eq_one _).2 fun c hc ↦ γ.eq_one W w c hc

include γ in
/-- A constant sheaf of finite groups is locally constant with finite values. -/
theorem isLocallyConstantFiniteSheaf [Finite C]
    (hG : Presieve.IsSheaf X.smallEtaleTopology (G ⋙ CategoryTheory.forget GrpCat)) :
    IsLocallyConstantFiniteSheaf (⟨G ⋙ CategoryTheory.forget GrpCat, (isSheaf_iff_isSheaf_of_type _ _).2 hG⟩ :
      Sheaf X.smallEtaleTopology (Type u)) := by
  let GS : Sheaf X.smallEtaleTopology (Type u) :=
    ⟨G ⋙ CategoryTheory.forget GrpCat, (isSheaf_iff_isSheaf_of_type _ _).2 hG⟩
  let φ : (Functor.const X.Etaleᵒᵖ).obj C ⟶ GS.obj :=
    { app U := ↾fun c ↦ γ.γ U.unop c
      naturality U V f := by
        ext c
        exact (γ.map_γ f.unop c).symm }
  have h₁ : Presheaf.IsLocallyInjective X.smallEtaleTopology φ := by
    refine ⟨fun {U} x y hxy ↦ (mem_smallEtaleTopology_iff _ _).2 fun u ↦ ?_⟩
    have : x = y := γ.γ_injective U.unop u hxy
    subst this
    exact ⟨U.unop, 𝟙 _, u, rfl, rfl⟩
  have h₂ : Presheaf.IsLocallySurjective X.smallEtaleTopology φ := by
    refine ⟨fun {U} g ↦ (mem_smallEtaleTopology_iff _ _).2 fun u ↦ ?_⟩
    obtain ⟨V, a, c, ⟨v, hv⟩, hc⟩ := γ.exists_local U g u
    exact ⟨V, a, v, ⟨c, hc.symm⟩, hv⟩
  have hW : X.smallEtaleTopology.W φ := GrothendieckTopology.W_of_isLocallyBijective _ φ
  have h₃ : IsIso ((presheafToSheaf X.smallEtaleTopology (Type u)).map φ) := (GrothendieckTopology.W_iff _ φ).1 hW
  let e : (constantSheaf X.smallEtaleTopology (Type u)).obj C ≅ GS :=
    asIso ((presheafToSheaf X.smallEtaleTopology (Type u)).map φ) ≪≫
      asIso ((sheafificationAdjunction X.smallEtaleTopology (Type u)).counit.app GS)
  exact (isLocallyConstantFiniteSheaf_constantSheaf X C).of_iso e

/-- The map from an étale `X'`-scheme to the inverse image of `X`. -/
noncomputable def toPullbackTop {X' : Scheme.{u}} (m : X' ⟶ X) (W : X'.Etale) :
    W ⟶ (Etale.pullback m).obj (Etale.top X) :=
  MorphismProperty.Over.homMk (pullback.lift (W.hom ≫ m) W.hom (Category.comp_id _)) (pullback.lift_snd _ _ _)

lemma hom_pullbackTop_ext {X' : Scheme.{u}} {m : X' ⟶ X} {W : X'.Etale}
    (a b : W ⟶ (Etale.pullback m).obj (Etale.top X)) : a = b := by
  have ha : a.left ≫ pullback.snd (Etale.top X).hom m = W.hom := MorphismProperty.Over.w a
  have hb : b.left ≫ pullback.snd (Etale.top X).hom m = W.hom := MorphismProperty.Over.w b
  have hc : pullback.fst (Etale.top X).hom m = pullback.snd (Etale.top X).hom m ≫ m :=
    (Category.comp_id _).symm.trans pullback.condition
  refine MorphismProperty.Over.Hom.ext (pullback.hom_ext ?_ (ha.trans hb.symm))
  rw [hc, reassoc_of% ha, reassoc_of% hb]

/-- The inverse image of a constant group is constant with the same value. -/
noncomputable def inverseImage {X' : Scheme.{u}} {m : X' ⟶ X} {G' : X'.Etaleᵒᵖ ⥤ GrpCat.{u}}
    {α : ∀ W : X.Etale, G.obj (op W) →* G'.obj (op ((Etale.pullback m).obj W))}
    (H : IsInverseImageMap m (G ⋙ CategoryTheory.forget GrpCat) (G' ⋙ CategoryTheory.forget GrpCat)
      fun W g ↦ α W g) : ConstantGroup G' C :=
  have key {W : X.Etale} {V : X'.Etale} (k : V ⟶ (Etale.pullback m).obj W) (c : C) :
      G'.map k.op (α W (γ.γ W c)) = G'.map (toPullbackTop m V).op (α _ (γ.γ (Etale.top X) c)) := by
    have h₁ : G'.map ((Etale.pullback m).map ((Etale.isTerminalTop X).from W)).op (α _ (γ.γ (Etale.top X) c)) =
        α W (G.map ((Etale.isTerminalTop X).from W).op (γ.γ (Etale.top X) c)) := H.naturality _ _
    rw [← γ.map_γ ((Etale.isTerminalTop X).from W) c, ← h₁, ← Functor.map_comp_apply, ← op_comp]
    exact congrArg (fun r : V ⟶ _ ↦ G'.map r.op (α _ (γ.γ (Etale.top X) c))) (hom_pullbackTop_ext _ _)
  { γ W := (G'.map (toPullbackTop m W).op).hom.comp ((α (Etale.top X)).comp (γ.γ (Etale.top X)))
    map_γ {W W'} a c := by
      change G'.map a.op (G'.map (toPullbackTop m W).op (α _ (γ.γ _ c))) =
        G'.map (toPullbackTop m W').op (α _ (γ.γ _ c))
      rw [← Functor.map_comp_apply, ← op_comp]
      exact congrArg (fun r : W' ⟶ _ ↦ G'.map r.op (α _ (γ.γ (Etale.top X) c))) (hom_pullbackTop_ext _ _)
    exists_local W g w := by
      obtain ⟨V, a, U, k, x, ⟨v, rfl⟩, hx⟩ := H.exists_local W g w
      obtain ⟨N, b, c, ⟨n, hn⟩, hc⟩ := γ.exists_local U x (pullback.fst U.hom m (k.left v))
      obtain ⟨V', d, l, ⟨v', rfl⟩, hl⟩ := exists_etale_lift_of_left_eq k b v n hn
      refine ⟨V', d ≫ a, c, ⟨v', Scheme.Hom.comp_apply d.left a.left v'⟩, ?_⟩
      have hx' : G'.map a.op g = G'.map k.op (α U x) := hx
      have h₁ : G'.map ((Etale.pullback m).map b).op (α U x) = α N (G.map b.op x) := H.naturality b x
      change _ = G'.map (toPullbackTop m V').op (α _ (γ.γ (Etale.top X) c))
      rw [← key l c, ← hc, ← h₁, op_comp, Functor.map_comp_apply, hx', ← Functor.map_comp_apply,
        ← Functor.map_comp_apply, ← op_comp, ← op_comp, hl]
    eq_one W w c h := by
      have h₁ : (G' ⋙ CategoryTheory.forget GrpCat).map (toPullbackTop m W).op (α _ (γ.γ (Etale.top X) c)) =
          (G' ⋙ CategoryTheory.forget GrpCat).map (toPullbackTop m W).op (α _ 1) := by
        have h₂ : G'.map (toPullbackTop m W).op (α _ (γ.γ (Etale.top X) c)) = 1 := h
        change G'.map _ _ = G'.map _ _
        rw [h₂, map_one, map_one]
      obtain ⟨V, a, v, -, hv⟩ := H.eq_local _ _ _ W _ h₁ w
      have hv' : G.map a.op (γ.γ (Etale.top X) c) = G.map a.op 1 := hv
      refine γ.eq_one V v c ?_
      rw [← γ.map_γ a, hv', map_one] }

section Torsor

variable {γ} (E : X.Etale) (ρ : C → (E ⟶ E))

/-- An action of `C` on an étale `X`-scheme `E`, simply transitive on the sections (locally), with `E ⟶ X`
surjective. -/
structure IsTorsorAction : Prop where
  one : ρ 1 = 𝟙 E
  mul (c d : C) : ρ (c * d) = ρ d ≫ ρ c
  exists_local {U : X.Etale} (x y : U ⟶ E) (u : U.left) :
    ∃ (V : X.Etale) (a : V ⟶ U) (c : C), u ∈ Set.range a.left ∧ a ≫ y = a ≫ x ≫ ρ c
  eq_one {U : X.Etale} (_ : U.left) (x : U ⟶ E) (c : C) (h : x ≫ ρ c = x) : c = 1
  surjective : Surjective E.hom

variable {E ρ} (hρ : IsTorsorAction E ρ)

include hρ in
lemma IsTorsorAction.eq {U : X.Etale} (u : U.left) (x : U ⟶ E) (c d : C) (h : x ≫ ρ c = x ≫ ρ d) : c = d := by
  have h₁ : x ≫ ρ (d⁻¹ * c) = x := by
    rw [hρ.mul, reassoc_of% h, ← hρ.mul, inv_mul_cancel, hρ.one, Category.comp_id]
  exact (inv_mul_eq_one.1 (hρ.eq_one u x _ h₁)).symm

variable (γ ρ) in
/-- `y = g x`, where `g` is a section of the constant group and `x`, `y` are sections of `E`. -/
def Rel {U : X.Etale} (g : G.obj (op U)) (x y : U ⟶ E) : Prop :=
  ∀ u : U.left, ∃ (V : X.Etale) (a : V ⟶ U) (c : C), u ∈ Set.range a.left ∧ G.map a.op g = γ.γ V c ∧
    a ≫ y = a ≫ x ≫ ρ c

/-- Two local conditions at a point hold on a common neighbourhood. -/
lemma Rel.common {U : X.Etale} {g g' : G.obj (op U)} {x y x' y' : U ⟶ E} (h : Rel γ ρ g x y)
    (h' : Rel γ ρ g' x' y') (u : U.left) :
    ∃ (V : X.Etale) (a : V ⟶ U) (c d : C), u ∈ Set.range a.left ∧ (G.map a.op g = γ.γ V c ∧ a ≫ y = a ≫ x ≫ ρ c) ∧
      (G.map a.op g' = γ.γ V d ∧ a ≫ y' = a ≫ x' ≫ ρ d) := by
  obtain ⟨V, a, c, ⟨v, hv⟩, h₁, h₂⟩ := h u
  obtain ⟨V', a', d, ⟨v', hv'⟩, h₃, h₄⟩ := h' u
  obtain ⟨W, p, q, z, hpq, hp, -⟩ := Etale.exists_fibreProd_of_left_eq a a' v v' (hv.trans hv'.symm)
  refine ⟨W, p ≫ a, c, d, ⟨z, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩
  · exact (Scheme.Hom.comp_apply p.left a.left z).trans ((congrArg _ hp).trans hv)
  · rw [op_comp, Functor.map_comp_apply, h₁, γ.map_γ]
  · rw [Category.assoc, h₂, Category.assoc]
  · rw [hpq, op_comp, Functor.map_comp_apply, h₃, γ.map_γ]
  · rw [hpq, Category.assoc, h₄, Category.assoc]

lemma Rel.map {U V : X.Etale} (b : V ⟶ U) {g : G.obj (op U)} {x y : U ⟶ E} (h : Rel γ ρ g x y) :
    Rel γ ρ (G.map b.op g) (b ≫ x) (b ≫ y) := fun v ↦ by
  obtain ⟨N, a, c, ⟨n, hn⟩, h₁, h₂⟩ := h (b.left v)
  obtain ⟨W, p, q, z, hpq, hp, hq⟩ := Etale.exists_fibreProd_of_left_eq a b n v hn
  refine ⟨W, q, c, ⟨z, hq⟩, ?_, ?_⟩
  · rw [← Functor.map_comp_apply, ← op_comp, ← hpq, op_comp, Functor.map_comp_apply, h₁, γ.map_γ]
  · rw [← Category.assoc, ← hpq, Category.assoc, h₂, reassoc_of% hpq, Category.assoc]

include hρ in
lemma Rel.one {U : X.Etale} (x : U ⟶ E) : Rel γ ρ 1 x x := fun u ↦
  ⟨U, 𝟙 U, 1, ⟨u, rfl⟩, by rw [map_one, map_one], by rw [hρ.one, Category.comp_id]⟩

include hρ in
lemma Rel.mul {U : X.Etale} {g h : G.obj (op U)} {x y z : U ⟶ E} (h₁ : Rel γ ρ h x y) (h₂ : Rel γ ρ g y z) :
    Rel γ ρ (g * h) x z := fun u ↦ by
  obtain ⟨V, a, c, d, hu, ⟨e₁, e₂⟩, e₃, e₄⟩ := h₁.common h₂ u
  refine ⟨V, a, d * c, hu, by rw [map_mul, map_mul, e₁, e₃], ?_⟩
  rw [e₄, hρ.mul, reassoc_of% e₂]

/-- Sections of `E` that agree locally are equal. -/
lemma etale_hom_ext_of_local {U : X.Etale} {y z : U ⟶ E}
    (h : ∀ u : U.left, ∃ (V : X.Etale) (a : V ⟶ U), u ∈ Set.range a.left ∧ a ≫ y = a ≫ z) : y = z := by
  let R : Sieve U :=
    { arrows V a := a ≫ y = a ≫ z
      downward_closed := fun {_ _ _} ha b ↦ by rw [Category.assoc, ha, Category.assoc] }
  have hR : R ∈ X.smallEtaleTopology U := (mem_smallEtaleTopology_iff _ _).2 fun u ↦ by
    obtain ⟨V, a, ⟨v, hv⟩, hy⟩ := h u
    exact ⟨V, a, v, hy, hv⟩
  exact ((GrothendieckTopology.Subcanonical.isSheaf_of_isRepresentable _ :
    Presieve.IsSheaf X.smallEtaleTopology (yoneda.obj E)) R hR).isSeparatedFor.ext fun V a ha ↦ ha

lemma Rel.unique_right {U : X.Etale} {g : G.obj (op U)} {x y z : U ⟶ E} (h₁ : Rel γ ρ g x y)
    (h₂ : Rel γ ρ g x z) : y = z := etale_hom_ext_of_local fun u ↦ by
  obtain ⟨V, a, c, d, ⟨v, hv⟩, ⟨e₁, e₂⟩, e₃, e₄⟩ := h₁.common h₂ u
  have hcd : c = d := γ.γ_injective V v (e₁.symm.trans e₃)
  exact ⟨V, a, ⟨v, hv⟩, by rw [e₂, e₄, hcd]⟩

include hρ in
lemma Rel.unique_left (hG : Presieve.IsSheaf X.smallEtaleTopology (G ⋙ CategoryTheory.forget GrpCat)) {U : X.Etale}
    {g g' : G.obj (op U)} {x y : U ⟶ E} (h₁ : Rel γ ρ g x y) (h₂ : Rel γ ρ g' x y) : g = g' := by
  let R : Sieve U :=
    { arrows V a := G.map a.op g = G.map a.op g'
      downward_closed := fun {_ _ _} ha b ↦ by
        rw [op_comp, Functor.map_comp_apply, Functor.map_comp_apply, ha] }
  have hR : R ∈ X.smallEtaleTopology U := (mem_smallEtaleTopology_iff _ _).2 fun u ↦ by
    obtain ⟨V, a, c, d, ⟨v, hv⟩, ⟨e₁, e₂⟩, e₃, e₄⟩ := h₁.common h₂ u
    have hcd : c = d := hρ.eq v (a ≫ x) c d (by rw [Category.assoc, Category.assoc, ← e₂, e₄])
    exact ⟨V, a, v, by change _ = _; rw [e₁, e₃, hcd], hv⟩
  exact (hG R hR).isSeparatedFor.ext fun V a ha ↦ ha

include hρ in
lemma exists_rel_right {U : X.Etale} (g : G.obj (op U)) (x : U ⟶ E) : ∃ y, Rel γ ρ g x y := by
  let R : Sieve U :=
    { arrows V a := ∃ y : V ⟶ E, Rel γ ρ (G.map a.op g) (a ≫ x) y
      downward_closed := by
        rintro V W a ⟨y, hy⟩ b
        refine ⟨b ≫ y, ?_⟩
        rw [op_comp, Functor.map_comp_apply, Category.assoc]
        exact hy.map b }
  have hR : R ∈ X.smallEtaleTopology U := (mem_smallEtaleTopology_iff _ _).2 fun u ↦ by
    obtain ⟨V, a, c, ⟨v, hv⟩, hc⟩ := γ.exists_local U g u
    refine ⟨V, a, v, ⟨a ≫ x ≫ ρ c, fun v ↦ ⟨V, 𝟙 V, c, ⟨v, rfl⟩, ?_, ?_⟩⟩, hv⟩
    · rw [hc, γ.map_γ]
    · rw [Category.id_comp, Category.id_comp, Category.assoc]
  choose y hy using fun (V : X.Etale) (a : V ⟶ U) (ha : R a) ↦
    (show ∃ y : V ⟶ E, Rel γ ρ (G.map a.op g) (a ≫ x) y from ha)
  let fam : Presieve.FamilyOfElements (yoneda.obj E) R.arrows := fun V a ha ↦ y V a ha
  have hfam : fam.Compatible := by
    intro Y₁ Y₂ Z g₁ g₂ f₁ f₂ h₁ h₂ w
    have key {Y : X.Etale} (b : Z ⟶ Y) (a : Y ⟶ U) (ha) : Rel γ ρ (G.map (b ≫ a).op g) ((b ≫ a) ≫ x)
        (b ≫ y Y a ha) := by
      rw [op_comp, Functor.map_comp_apply, Category.assoc]
      exact (hy Y a ha).map b
    have h₃ := key g₁ f₁ h₁
    have h₄ := key g₂ f₂ h₂
    rw [← w] at h₄
    exact h₃.unique_right h₄
  obtain ⟨t, ht, -⟩ := (GrothendieckTopology.Subcanonical.isSheaf_of_isRepresentable _ :
    Presieve.IsSheaf X.smallEtaleTopology (yoneda.obj E)) R hR fam hfam
  refine ⟨t, fun u ↦ ?_⟩
  obtain ⟨V, a, v, ha, hv⟩ := (mem_smallEtaleTopology_iff _ _).1 hR u
  obtain ⟨W, b, c, ⟨w, hw⟩, h₁, h₂⟩ := hy V a ha v
  have hta : a ≫ t = y V a ha := ht a ha
  refine ⟨W, b ≫ a, c, ⟨w, (Scheme.Hom.comp_apply b.left a.left w).trans ((congrArg _ hw).trans hv)⟩, ?_, ?_⟩
  · rw [op_comp, Functor.map_comp_apply, h₁]
  · rw [Category.assoc, hta, h₂]
    simp only [Category.assoc]

include hρ in
lemma exists_rel_left (hG : Presieve.IsSheaf X.smallEtaleTopology (G ⋙ CategoryTheory.forget GrpCat)) {U : X.Etale}
    (x y : U ⟶ E) : ∃ g : G.obj (op U), Rel γ ρ g x y := by
  let R : Sieve U :=
    { arrows V a := ∃ g : G.obj (op V), Rel γ ρ g (a ≫ x) (a ≫ y)
      downward_closed := by
        rintro V W a ⟨g, hg⟩ b
        refine ⟨G.map b.op g, ?_⟩
        rw [Category.assoc, Category.assoc]
        exact hg.map b }
  have hR : R ∈ X.smallEtaleTopology U := (mem_smallEtaleTopology_iff _ _).2 fun u ↦ by
    obtain ⟨V, a, c, ⟨v, hv⟩, hc⟩ := hρ.exists_local x y u
    refine ⟨V, a, v, ⟨γ.γ V c, fun v ↦ ⟨V, 𝟙 V, c, ⟨v, rfl⟩, γ.map_γ _ _, ?_⟩⟩, hv⟩
    rw [Category.id_comp, Category.id_comp, hc, Category.assoc]
  choose g hg using fun (V : X.Etale) (a : V ⟶ U) (ha : R a) ↦
    (show ∃ g : G.obj (op V), Rel γ ρ g (a ≫ x) (a ≫ y) from ha)
  let fam : Presieve.FamilyOfElements (G ⋙ CategoryTheory.forget GrpCat) R.arrows := fun V a ha ↦ g V a ha
  have hfam : fam.Compatible := by
    intro Y₁ Y₂ Z g₁ g₂ f₁ f₂ h₁ h₂ w
    have key {Y : X.Etale} (b : Z ⟶ Y) (a : Y ⟶ U) (ha) : Rel γ ρ (G.map b.op (g Y a ha)) ((b ≫ a) ≫ x)
        ((b ≫ a) ≫ y) := by
      rw [Category.assoc, Category.assoc]
      exact (hg Y a ha).map b
    have h₃ := key g₁ f₁ h₁
    have h₄ := key g₂ f₂ h₂
    rw [← w] at h₄
    exact h₃.unique_left hρ hG h₄
  obtain ⟨t, ht, -⟩ := hG R hR fam hfam
  refine ⟨t, fun u ↦ ?_⟩
  obtain ⟨V, a, v, ha, hv⟩ := (mem_smallEtaleTopology_iff _ _).1 hR u
  obtain ⟨W, b, c, ⟨w, hw⟩, h₁, h₂⟩ := hg V a ha v
  have hta : G.map a.op t = g V a ha := ht a ha
  refine ⟨W, b ≫ a, c, ⟨w, (Scheme.Hom.comp_apply b.left a.left w).trans ((congrArg _ hw).trans hv)⟩, ?_, ?_⟩
  · rw [op_comp, Functor.map_comp_apply, hta, h₁]
  · rw [Category.assoc, h₂]
    simp only [Category.assoc]

variable (γ) in
/-- An étale `E ⟶ X` on which `C` acts, simply transitively locally, defines a torsor under the constant group. -/
noncomputable def torsor (hG : Presieve.IsSheaf X.smallEtaleTopology (G ⋙ CategoryTheory.forget GrpCat)) :
    Torsor X.smallEtaleTopology G where
  obj := yoneda.obj E
  isSheaf := GrothendieckTopology.Subcanonical.isSheaf_of_isRepresentable _
  smul U g x := Classical.choose (exists_rel_right (γ := γ) hρ (U := U.unop) g x)
  one_smul U x := (Classical.choose_spec (exists_rel_right (γ := γ) hρ (U := U.unop) 1 x)).unique_right
    (Rel.one hρ x)
  mul_smul U g h x := (Classical.choose_spec (exists_rel_right (γ := γ) hρ (U := U.unop) (g * h) x)).unique_right
    ((Classical.choose_spec (exists_rel_right (γ := γ) hρ (U := U.unop) h x)).mul hρ
      (Classical.choose_spec (exists_rel_right (γ := γ) hρ (U := U.unop) g _)))
  map_smul {U V} f g x := ((Classical.choose_spec (exists_rel_right (γ := γ) hρ (U := U.unop) g x)).map
    f.unop).unique_right (Classical.choose_spec (exists_rel_right (γ := γ) hρ (U := V.unop) _ _))
  existsUnique_smul U x y := by
    obtain ⟨g, hg⟩ := exists_rel_left (γ := γ) hρ hG (U := U.unop) x y
    refine ⟨g, (Classical.choose_spec (exists_rel_right (γ := γ) hρ (U := U.unop) g x)).unique_right hg,
      fun g' hg' ↦ ?_⟩
    have h₁ := Classical.choose_spec (exists_rel_right (γ := γ) hρ (U := U.unop) g' x)
    have h₂ : Classical.choose (exists_rel_right (γ := γ) hρ (U := U.unop) g' x) = y := hg'
    rw [h₂] at h₁
    exact h₁.unique_left hρ hG hg
  locallyNonempty U := by
    let R : Sieve U := { arrows V _ := Nonempty (V ⟶ E), downward_closed := fun ⟨y⟩ b ↦ ⟨b ≫ y⟩ }
    refine ⟨R, (mem_smallEtaleTopology_iff _ _).2 fun u ↦ ?_, fun _ _ h ↦ h⟩
    have := hρ.surjective
    obtain ⟨z, hz⟩ := E.hom.surjective (U.hom u)
    obtain ⟨t, ht, -⟩ := Pullback.exists_preimage_pullback (f := U.hom) (g := E.hom) u z hz.symm
    exact ⟨Etale.fibreProd U E, Etale.fibreFst U E, t, ⟨Etale.fibreSnd U E⟩, ht⟩

lemma torsor_rel (hG : Presieve.IsSheaf X.smallEtaleTopology (G ⋙ CategoryTheory.forget GrpCat)) {U : X.Etale}
    (g : G.obj (op U)) (x : U ⟶ E) :
    Rel γ ρ g x (show U ⟶ E from g • (show (torsor γ hρ hG).obj.obj (op U) from x)) :=
  Classical.choose_spec (exists_rel_right (γ := γ) hρ (U := U) g x)

end Torsor

end ConstantGroup

end AlgebraicGeometry.Scheme
