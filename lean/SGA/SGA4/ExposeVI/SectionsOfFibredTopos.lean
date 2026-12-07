/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA4.ExposeVI.TotalSite

/-!
# SGA 4 VI 7.4.5–7.4.7: sheaves on the total site are sections of the fibred topos

Let `p : C ⥤ I` be a fibred site, with inverse image functors `f^*` between the fibres. A section of the fibred topos is a
family of sheaves `F_i` on the fibres, with maps `γ_f : F_j ⟶ f_* F_i` for `f : i ⟶ j`, such that `γ` of a composite is the
composite of the `γ`.

* 7.4.6: a sheaf on the total site gives a section (`FibredSite.toSections`).
* 7.4.7: this is an equivalence of categories (`FibredSite.isEquivalence_toSections`).
-/

universe v₁ u₁ v₂ u₂ t

open CategoryTheory Limits Functor Opposite SGA.SGA1.ExposeVI

namespace SGA.SGA4.ExposeVI

variable {I : Type u₁} {C : Type u₂} [Category.{v₁} I] [Category.{v₂} C] {p : C ⥤ I}

namespace FibredSite

variable (p) in
/-- An object of `C`, as an object of its fibre. -/
abbrev toFibre (X : C) : Fiber p (p.obj X) := ⟨X, rfl⟩

/-- VI.7.4.6: a section of the fibred topos: a sheaf `F_i` on each fibre, and for each `f : i ⟶ j` a map
`γ_f : F_j ⟶ f_* F_i`, with the compatibilities 7.4.5.8. -/
structure Sections (A : FibredSite p) where
  /-- The sheaf on a fibre. -/
  sheaf (i : I) : Sheaf (A.topology i) (Type t)
  /-- The map `γ_f`. -/
  γ {i j : I} (f : i ⟶ j) : (sheaf j).obj ⟶ (A.cleavage.pullback f).op ⋙ (sheaf i).obj
  /-- `γ` of an identity. -/
  γ_id (i : I) (X : Fiber p i) (s : (sheaf i).obj.obj (op X)) :
    (γ (𝟙 i)).app (op X) s = (sheaf i).obj.map (A.cleavage.transportId i X).op s
  /-- `γ` of a composite. -/
  γ_comp {k i j : I} (g : k ⟶ i) (f : i ⟶ j) (X : Fiber p j) (s : (sheaf j).obj.obj (op X)) :
    (sheaf k).obj.map (A.cleavage.comparison f g X).op ((γ (g ≫ f)).app (op X) s) =
      (γ g).app (op ((A.cleavage.pullback f).obj X)) ((γ f).app (op X) s)

namespace Sections

variable {A : FibredSite p}

/-- A morphism of sections. -/
@[ext]
structure Hom (σ τ : Sections.{v₁, u₁, v₂, u₂, t} A) where
  /-- The map of sheaves on a fibre. -/
  app (i : I) : σ.sheaf i ⟶ τ.sheaf i
  /-- The maps are compatible with `γ`. -/
  comm {i j : I} (f : i ⟶ j) (X : Fiber p j) (s : (σ.sheaf j).obj.obj (op X)) :
    (app i).hom.app (op ((A.cleavage.pullback f).obj X)) ((σ.γ f).app (op X) s) =
      (τ.γ f).app (op X) ((app j).hom.app (op X) s)

instance : Category (Sections.{v₁, u₁, v₂, u₂, t} A) where
  Hom := Hom
  id σ := ⟨fun i => 𝟙 _, fun _ _ _ => rfl⟩
  comp α β := ⟨fun i => α.app i ≫ β.app i, fun f X s => by
    have h1 := congrArg ((β.app _).hom.app _) (α.comm f X s)
    exact h1.trans (β.comm f X _)⟩
  id_comp α := Hom.ext (funext fun i => Category.id_comp _)
  comp_id α := Hom.ext (funext fun i => Category.comp_id _)
  assoc α β γ := Hom.ext (funext fun i => Category.assoc _ _ _)

variable (σ : Sections.{v₁, u₁, v₂, u₂, t} A)

/-- The action of an arrow of the total category: first `γ`, then the vertical part. -/
noncomputable def act {i k : I} {Z : Fiber p k} {X : Fiber p i} (b : k ⟶ i) (f : Z.val ⟶ X.val) [p.IsHomLift b f]
    (s : (σ.sheaf i).obj.obj (op X)) : (σ.sheaf k).obj.obj (op Z) :=
  (σ.sheaf k).obj.map (vertical A.cleavage b f).op ((σ.γ b).app (op X) s)

theorem act_congr {i k : I} {Z : Fiber p k} {X : Fiber p i} {b b' : k ⟶ i} {f f' : Z.val ⟶ X.val} [p.IsHomLift b f]
    [p.IsHomLift b' f'] (hb : b = b') (hf : f = f') (s : (σ.sheaf i).obj.obj (op X)) :
    σ.act b f s = σ.act b' f' s := by
  subst hb hf
  rfl

theorem act_comp {i j k : I} {Z : Fiber p k} {Y : Fiber p j} {X : Fiber p i} (a : k ⟶ j) (b : j ⟶ i)
    (f : Z.val ⟶ Y.val) (g : Y.val ⟶ X.val) [p.IsHomLift a f] [p.IsHomLift b g] [p.IsHomLift (a ≫ b) (f ≫ g)]
    (s : (σ.sheaf i).obj.obj (op X)) : σ.act (a ≫ b) (f ≫ g) s = σ.act a f (σ.act b g s) := by
  have h1 : vertical A.cleavage (a ≫ b) (f ≫ g) =
      vertical A.cleavage a f ≫ (A.cleavage.pullback a).map (vertical A.cleavage b g) ≫ A.cleavage.comparison b a X := by
    refine Subtype.ext ?_
    have hl : ∀ q : Z ⟶ (A.cleavage.pullback (a ≫ b)).obj X, p.IsHomLift (𝟙 k) q.val := fun q => q.2
    have hl₁ := hl (vertical A.cleavage (a ≫ b) (f ≫ g))
    have hl₂ := hl (vertical A.cleavage a f ≫ (A.cleavage.pullback a).map (vertical A.cleavage b g) ≫
      A.cleavage.comparison b a X)
    refine IsCartesian.ext p (a ≫ b) (A.cleavage.transport (a ≫ b) X) _ _ ?_
    rw [vertical_transport, fiber_comp_val, fiber_comp_val, Category.assoc, Category.assoc,
      A.cleavage.comparison_fac, ← Category.assoc (((A.cleavage.pullback a).map _).val),
      A.cleavage.transport_natural, Category.assoc, vertical_transport, ← Category.assoc, vertical_transport]
  have h2 : (σ.sheaf k).obj.map (vertical A.cleavage a f).op ((σ.γ a).app (op Y)
      ((σ.sheaf j).obj.map (vertical A.cleavage b g).op ((σ.γ b).app (op X) s))) =
      (σ.sheaf k).obj.map (vertical A.cleavage a f).op ((σ.sheaf k).obj.map
        ((A.cleavage.pullback a).map (vertical A.cleavage b g)).op
          ((σ.γ a).app (op ((A.cleavage.pullback b).obj X)) ((σ.γ b).app (op X) s))) := by
    refine congrArg _ ?_
    exact congrArg (fun r => (ConcreteCategory.hom r) ((σ.γ b).app (op X) s))
      ((σ.γ a).naturality (vertical A.cleavage b g).op)
  refine Eq.trans ?_ h2.symm
  rw [← σ.γ_comp a b X s, ← Functor.map_comp_apply, ← Functor.map_comp_apply, ← op_comp, ← op_comp, act, h1,
    Category.assoc]

/-- The action of a vertical arrow. -/
theorem act_vertical {i : I} {Z X : Fiber p i} (u : Z ⟶ X) [p.IsHomLift (𝟙 i) u.val]
    (s : (σ.sheaf i).obj.obj (op X)) : σ.act (𝟙 i) u.val s = (σ.sheaf i).obj.map u.op s := by
  have h1 : vertical A.cleavage (𝟙 i) u.val ≫ A.cleavage.transportId i X = u :=
    Subtype.ext (vertical_transport A.cleavage (𝟙 i) u.val)
  rw [act, σ.γ_id, ← Functor.map_comp_apply, ← op_comp, h1]

/-- The action of a transport arrow is `γ`. -/
theorem act_transport {i j : I} (f : i ⟶ j) (X : Fiber p j)
    [p.IsHomLift f (A.cleavage.transport f X)] (s : (σ.sheaf j).obj.obj (op X)) :
    σ.act (Z := (A.cleavage.pullback f).obj X) f (A.cleavage.transport f X) s = (σ.γ f).app (op X) s := by
  have h1 : vertical A.cleavage (Z := (A.cleavage.pullback f).obj X) f (A.cleavage.transport f X) = 𝟙 _ := by
    refine Subtype.ext ?_
    have hl : ∀ q : (A.cleavage.pullback f).obj X ⟶ (A.cleavage.pullback f).obj X, p.IsHomLift (𝟙 i) q.val :=
      fun q => q.2
    have hl₁ := hl (vertical A.cleavage (Z := (A.cleavage.pullback f).obj X) f (A.cleavage.transport f X))
    have hl₂ := hl (𝟙 _)
    refine IsCartesian.ext p f (A.cleavage.transport f X) _ _ ?_
    rw [vertical_transport]
    exact (Category.id_comp _).symm
  rw [act, h1, op_id, Functor.map_id_apply]

/-- VI.7.4.7: the presheaf on the total category defined by a section. -/
noncomputable def presheaf : Cᵒᵖ ⥤ Type t where
  obj X := (σ.sheaf (p.obj X.unop)).obj.obj (op (toFibre p X.unop))
  map {Y X} m := ↾fun s =>
    have : p.IsHomLift (p.map m.unop) m.unop := IsHomLift.map p m.unop
    σ.act (Z := toFibre p X.unop) (X := toFibre p Y.unop) (p.map m.unop) m.unop s
  map_id X := by
    ext s
    have h0 : p.IsHomLift (𝟙 (p.obj X.unop)) (𝟙 (toFibre p X.unop) : toFibre p X.unop ⟶ toFibre p X.unop).val :=
      Subtype.property _
    have h1 : p.IsHomLift (p.map (𝟙 X.unop)) (𝟙 X.unop) := IsHomLift.map p _
    refine (σ.act_congr (Z := toFibre p X.unop) (X := toFibre p X.unop) (p.map_id X.unop)
      (f' := (𝟙 (toFibre p X.unop) : toFibre p X.unop ⟶ toFibre p X.unop).val) rfl s).trans ?_
    rw [σ.act_vertical, op_id, Functor.map_id_apply]
    rfl
  map_comp {Z Y X} m n := by
    ext s
    have h1 : p.IsHomLift (p.map m.unop) m.unop := IsHomLift.map p _
    have h2 : p.IsHomLift (p.map n.unop) n.unop := IsHomLift.map p _
    have h3 : p.IsHomLift (p.map (m ≫ n).unop) (m ≫ n).unop := IsHomLift.map p _
    have h4 : p.IsHomLift (p.map n.unop ≫ p.map m.unop) (n.unop ≫ m.unop) := inferInstance
    refine (σ.act_congr (Z := toFibre p X.unop) (X := toFibre p Z.unop) (b := p.map (m ≫ n).unop)
      (p.map_comp n.unop m.unop) (f := (m ≫ n).unop) (f' := n.unop ≫ m.unop) rfl s).trans ?_
    exact σ.act_comp (Z := toFibre p X.unop) (Y := toFibre p Y.unop) (X := toFibre p Z.unop) (p.map n.unop)
      (p.map m.unop) n.unop m.unop s

theorem presheaf_map {Y X : C} (m : X ⟶ Y) (s : σ.presheaf.obj (op Y)) (b : p.obj X ⟶ p.obj Y) [p.IsHomLift b m] :
    σ.presheaf.map m.op s = σ.act (Z := toFibre p X) (X := toFibre p Y) b m s := by
  have h1 : p.IsHomLift (p.map m) m := IsHomLift.map p _
  exact σ.act_congr (Z := toFibre p X) (X := toFibre p Y) (f := m) (f' := m)
    (IsHomLift.eq_of_isHomLift p b m).symm rfl s

theorem act_id (X : C) [p.IsHomLift (𝟙 (p.obj X)) (𝟙 X)] (s : (σ.sheaf (p.obj X)).obj.obj (op (toFibre p X))) :
    σ.act (Z := toFibre p X) (X := toFibre p X) (𝟙 (p.obj X)) (𝟙 X) s = s := by
  have h0 : p.IsHomLift (𝟙 (p.obj X)) (𝟙 (toFibre p X) : toFibre p X ⟶ toFibre p X).val := Subtype.property _
  refine (σ.act_vertical (𝟙 (toFibre p X)) s).trans ?_
  rw [op_id, Functor.map_id_apply]

/-- The values of the presheaf on an object of a fibre. -/
noncomputable def value {i : I} (X : Fiber p i) : (σ.sheaf i).obj.obj (op X) → σ.presheaf.obj (op X.val) := fun s =>
  have : p.IsHomLift (eqToHom X.2) (𝟙 X.val) := by
    obtain ⟨X, rfl⟩ := X
    exact IsHomLift.id rfl
  σ.act (Z := toFibre p X.val) (X := X) (eqToHom X.2) (𝟙 X.val) s

theorem value_toFibre (X : C) (s : (σ.sheaf (p.obj X)).obj.obj (op (toFibre p X))) : σ.value (toFibre p X) s = s := by
  have h : p.IsHomLift (𝟙 (p.obj X)) (𝟙 X) := IsHomLift.id rfl
  exact σ.act_id X s

theorem value_bijective {i : I} (X : Fiber p i) : Function.Bijective (σ.value X) := by
  obtain ⟨X, rfl⟩ := X
  have h : σ.value (toFibre p X) = id := funext fun s => σ.value_toFibre X s
  change Function.Bijective (σ.value (toFibre p X))
  rw [h]
  exact Function.bijective_id

/-- An arrow between objects of fibres acts in the same way in the presheaf and in the section. -/
theorem map_value {i k : I} {Z : Fiber p k} {X : Fiber p i} (b : k ⟶ i) (f : Z.val ⟶ X.val) [p.IsHomLift b f]
    (s : (σ.sheaf i).obj.obj (op X)) : σ.presheaf.map f.op (σ.value X s) = σ.value Z (σ.act b f s) := by
  obtain ⟨Z, rfl⟩ := Z
  obtain ⟨X, rfl⟩ := X
  have h1 := σ.value_toFibre X s
  have h2 := σ.value_toFibre Z (σ.act (Z := toFibre p Z) (X := toFibre p X) b f s)
  exact (congrArg (σ.presheaf.map f.op) h1).trans ((σ.presheaf_map f s b).trans h2.symm)

theorem value_map {i : I} {Z X : Fiber p i} (u : Z ⟶ X) (s : (σ.sheaf i).obj.obj (op X)) :
    σ.value Z ((σ.sheaf i).obj.map u.op s) = σ.presheaf.map u.val.op (σ.value X s) := by
  have h : p.IsHomLift (𝟙 i) u.val := u.2
  rw [σ.map_value (𝟙 i) u.val s, σ.act_vertical]

/-- VI.7.4.7: the presheaf defined by a section is a sheaf. -/
theorem isSheaf_presheaf : Presieve.IsSheaf A.totalTopology σ.presheaf := by
  rw [A.isSheaf_totalTopology_iff]
  intro i
  -- On a fibre it is isomorphic to the given sheaf.
  let e : (σ.sheaf i).obj ≅ (Fiber.fiberInclusion : Fiber p i ⥤ C).op ⋙ σ.presheaf :=
    NatIso.ofComponents (fun X => (Equiv.ofBijective _ (σ.value_bijective X.unop)).toIso) (fun {X Y} u => by
      ext s
      exact σ.value_map u.unop s)
  exact Presieve.isSheaf_iso _ e ((isSheaf_iff_isSheaf_of_type _ _).1 (σ.sheaf i).property)

end Sections

variable (A : FibredSite p)

/-- VI.7.4.6: the section defined by a sheaf on the total site. -/
noncomputable def section' (G : Sheaf A.totalTopology (Type t)) : Sections.{v₁, u₁, v₂, u₂, t} A where
  sheaf i := ⟨(Fiber.fiberInclusion : Fiber p i ⥤ C).op ⋙ G.obj, (isSheaf_iff_isSheaf_of_type _ _).2
    ((A.isSheaf_totalTopology_iff _).1 ((isSheaf_iff_isSheaf_of_type _ _).1 G.property) i)⟩
  γ f :=
    { app := fun X => G.obj.map (A.cleavage.transport f X.unop).op
      naturality := fun X Y u => by
        change G.obj.map u.unop.val.op ≫ G.obj.map (A.cleavage.transport f Y.unop).op =
          G.obj.map (A.cleavage.transport f X.unop).op ≫ G.obj.map ((A.cleavage.pullback f).map u.unop).val.op
        rw [← G.obj.map_comp, ← G.obj.map_comp, ← op_comp, ← op_comp, A.cleavage.transport_natural] }
  γ_id i X s := rfl
  γ_comp g f X s := by
    change G.obj.map (A.cleavage.comparison f g X).val.op (G.obj.map (A.cleavage.transport (g ≫ f) X).op s) =
      G.obj.map (A.cleavage.transport g _).op (G.obj.map (A.cleavage.transport f X).op s)
    exact (presheaf_map_map G.obj (A.cleavage.comparison f g X).val _ s).trans
      ((congrArg (fun r : ((A.cleavage.pullback g).obj ((A.cleavage.pullback f).obj X)).val ⟶ X.val => G.obj.map r.op s)
        (A.cleavage.comparison_fac f g X)).trans (presheaf_map_map G.obj _ _ s).symm)

/-- VI.7.4.6.1: the functor `Θ` from the sheaves on the total site to the sections of the fibred topos. -/
noncomputable def toSections : Sheaf A.totalTopology (Type t) ⥤ Sections.{v₁, u₁, v₂, u₂, t} A where
  obj G := A.section' G
  map τ := ⟨fun i => ⟨whiskerLeft (Fiber.fiberInclusion : Fiber p i ⥤ C).op τ.hom⟩, fun f X s =>
    congrArg (fun r => (ConcreteCategory.hom r) s) (τ.hom.naturality (A.cleavage.transport f X).op)⟩
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The value of a sheaf at an arrow, in terms of its section. -/
theorem map_eq_section' (G : Sheaf A.totalTopology (Type t)) {X Y : C} (m : X ⟶ Y) (s : G.obj.obj (op Y))
    [p.IsHomLift (p.map m) m] : G.obj.map m.op s =
      (A.section' G).act (Z := toFibre p X) (X := toFibre p Y) (p.map m) m s := by
  refine Eq.trans ?_ (presheaf_map_map G.obj (vertical A.cleavage (Z := toFibre p X) (X := toFibre p Y) (p.map m) m).val
    (A.cleavage.transport (p.map m) (toFibre p Y)) s).symm
  exact congrArg (fun r : X ⟶ Y => G.obj.map r.op s)
    (vertical_transport A.cleavage (Z := toFibre p X) (X := toFibre p Y) (p.map m) m).symm

/-- VI.7.4.7: the sheaves on the total site are the same as the sections of the fibred topos. -/
theorem isEquivalence_toSections : (A.toSections : Sheaf A.totalTopology (Type t) ⥤ _).IsEquivalence where
  faithful := ⟨fun {G G'} τ τ' h => by
    refine (sheafToPresheaf _ _).map_injective ?_
    ext X s
    have h1 := congrArg (fun r : Sections.Hom _ _ => (r.app (p.obj X.unop)).hom.app (op (toFibre p X.unop))) h
    exact congrArg (fun r => (ConcreteCategory.hom r) s) h1⟩
  full := ⟨fun {G G'} τ => by
    let τ' : G.obj ⟶ G'.obj :=
      { app := fun X => ((Sections.Hom.app τ) (p.obj X.unop)).hom.app (op (toFibre p X.unop))
        naturality := fun Y X m => by
          ext s
          have hm : p.IsHomLift (p.map m.unop) m.unop := IsHomLift.map p _
          let X₀ := toFibre p X.unop
          let Y₀ := toFibre p Y.unop
          let v := vertical A.cleavage (Z := X₀) (X := Y₀) (p.map m.unop) m.unop
          have h1 := congrArg ((A.section' G').sheaf (p.obj X.unop) |>.obj.map v.op)
            (Sections.Hom.comm τ (p.map m.unop) Y₀ s)
          have h2 := congrArg (fun r => (ConcreteCategory.hom r) (((A.section' G).γ (p.map m.unop)).app (op Y₀) s))
            ((Sections.Hom.app τ (p.obj X.unop)).hom.naturality v.op)
          have h3 := A.map_eq_section' G m.unop s
          have h4 := A.map_eq_section' G' m.unop
            (((Sections.Hom.app τ) (p.obj Y.unop)).hom.app (op Y₀) s)
          refine Eq.trans (congrArg (((Sections.Hom.app τ) (p.obj X.unop)).hom.app (op X₀)) h3) ?_
          exact (h2.trans h1).trans h4.symm }
    refine ⟨⟨τ'⟩, Sections.Hom.ext (funext fun i => (sheafToPresheaf _ _).map_injective ?_)⟩
    ext X s
    obtain ⟨⟨X, rfl⟩⟩ := X
    rfl⟩
  essSurj := ⟨fun σ => by
    let G : Sheaf A.totalTopology (Type t) := ⟨σ.presheaf, (isSheaf_iff_isSheaf_of_type _ _).2 σ.isSheaf_presheaf⟩
    let e (i : I) : (σ.sheaf i).obj ≅ ((A.section' G).sheaf i).obj :=
      NatIso.ofComponents (fun X => (Equiv.ofBijective _ (σ.value_bijective X.unop)).toIso) (fun {X Y} u => by
        ext s
        exact σ.value_map u.unop s)
    have he : ∀ {i j : I} (f : i ⟶ j) (X : Fiber p j) (s : (σ.sheaf j).obj.obj (op X)),
        (e i).hom.app (op ((A.cleavage.pullback f).obj X)) ((σ.γ f).app (op X) s) =
          ((A.section' G).γ f).app (op X) ((e j).hom.app (op X) s) := by
      intro i j f X s
      have hf : p.IsHomLift f (A.cleavage.transport f X) := (A.cleavage.transport_isCartesian f X).toIsHomLift
      have h1 := σ.map_value (Z := (A.cleavage.pullback f).obj X) f (A.cleavage.transport f X) s
      rw [σ.act_transport] at h1
      exact h1.symm
    let α : σ ⟶ A.toSections.obj G := ⟨fun i => ⟨(e i).hom⟩, he⟩
    let β : A.toSections.obj G ⟶ σ := ⟨fun i => ⟨(e i).inv⟩, fun {i j} f X s => by
      obtain ⟨s, rfl⟩ : ∃ s', s = (e j).hom.app (op X) s' :=
        ⟨(e j).inv.app (op X) s, (congrArg (fun r => (ConcreteCategory.hom (r.app (op X))) s) (e j).inv_hom_id).symm⟩
      have h1 := congrArg ((e i).inv.app (op ((A.cleavage.pullback f).obj X))) (he f X s)
      have h2 : ∀ (i : I) (X : Fiber p i) (s : (σ.sheaf i).obj.obj (op X)),
          (e i).inv.app (op X) ((e i).hom.app (op X) s) = s := fun i X s =>
        congrArg (fun r => (ConcreteCategory.hom (r.app (op X))) s) (e i).hom_inv_id
      refine h1.symm.trans ?_
      refine (h2 i _ _).trans (congrArg ((σ.γ f).app (op X)) ?_)
      exact (h2 j X s).symm⟩
    refine ⟨G, ⟨⟨β, α, ?_, ?_⟩⟩⟩
    · refine Sections.Hom.ext (funext fun i => (sheafToPresheaf _ _).map_injective ?_)
      exact (e i).inv_hom_id
    · refine Sections.Hom.ext (funext fun i => (sheafToPresheaf _ _).map_injective ?_)
      exact (e i).hom_inv_id⟩

end FibredSite

end SGA.SGA4.ExposeVI
