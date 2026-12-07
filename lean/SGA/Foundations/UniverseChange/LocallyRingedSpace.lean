/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import Mathlib.AlgebraicGeometry.Scheme

/-!
# Morphisms between locally ringed spaces in two universes

mathlib's morphisms relate two locally ringed spaces in the same universe. Here we define
morphisms `UniverseHom X Y` for `X : LocallyRingedSpace.{u}` and `Y : LocallyRingedSpace.{v}`:
a continuous map together with ring homomorphisms `Γ(Y, U) → Γ(X, W)` for every open `W` that is
mapped into `U`, compatible with restriction and local at every point.

* `UniverseHom.id`, `UniverseHom.comp`: identity and composition, associative and unital;
* `UniverseHom.toHom`, `UniverseHom.ofHom`: for `u = v` these are the usual morphisms;
* `UniverseIso X Y`: an isomorphism between `X` and `Y`; `UniverseIso.ofHomeo` makes one from a
  homeomorphism and compatible isomorphisms of rings of sections;
* `UniverseIso.homEquiv`: if `X ≃ X'` and `Y ≃ Y'` across universes, then morphisms `X ⟶ Y` and
  `X' ⟶ Y'` are the same thing.
-/

open CategoryTheory TopologicalSpace Opposite

universe u v w t

-- The proofs identify `x ∈ W → f x ∈ U` with `W ≤ f⁻¹ U` and unfold compositions.
set_option backward.isDefEq.respectTransparency false

namespace AlgebraicGeometry

namespace LocallyRingedSpace

/-- The restriction map of sections, as a ring homomorphism. -/
abbrev res (X : LocallyRingedSpace.{u}) {U V : Opens X} (h : V ≤ U) :
    X.presheaf.obj (op U) →+* X.presheaf.obj (op V) :=
  (X.presheaf.map (homOfLE h).op).hom

variable (X : LocallyRingedSpace.{u})

lemma res_res {U V W : Opens X} (h : V ≤ U) (h' : W ≤ V) (s : X.presheaf.obj (op U)) :
    X.res h' (X.res h s) = X.res (h'.trans h) s := by
  rw [← ConcreteCategory.comp_apply, ← Functor.map_comp]
  rfl

lemma res_self {U : Opens X} (s : X.presheaf.obj (op U)) : X.res le_rfl s = s := by
  simp [res]

lemma germ_res_eq {U V : Opens X} (h : V ≤ U) (x : X) (hx : x ∈ V) (s : X.presheaf.obj (op U)) :
    X.presheaf.germ V x hx (X.res h s) = X.presheaf.germ U x (h hx) s :=
  X.presheaf.germ_res_apply (homOfLE h) x hx s

/-- A germ is a unit if and only if the section is a unit near the point. -/
lemma isUnit_germ_iff_exists {U : Opens X} {x : X} (hx : x ∈ U) (s : X.presheaf.obj (op U)) :
    IsUnit (X.presheaf.germ U x hx s) ↔
      ∃ (V : Opens X) (h : V ≤ U), x ∈ V ∧ IsUnit (X.res h s) := by
  refine ⟨fun h ↦ ?_, fun ⟨V, hV, hxV, h⟩ ↦ ?_⟩
  · obtain ⟨V, i, hxV, h⟩ := X.toRingedSpace.isUnit_res_of_isUnit_germ U s x hx h
    exact ⟨V, i.le, hxV, h⟩
  · rw [← X.germ_res_eq hV x hxV]
    exact h.map _

end LocallyRingedSpace

/-- A morphism between locally ringed spaces in two universes: a continuous map and ring
homomorphisms `Γ(Y, U) → Γ(X, W)` for every open `W` that is mapped into `U`, compatible with
restriction, and local: if the image of `s` is a unit on `W ∋ x`, then `s` is a unit near the image
of `x`. -/
structure UniverseHom (X : LocallyRingedSpace.{u}) (Y : LocallyRingedSpace.{v}) where
  /-- The continuous map. -/
  base : C(X, Y)
  /-- The ring homomorphisms. -/
  app (U : Opens Y) (W : Opens X) (h : ∀ x ∈ W, base x ∈ U) :
    Y.presheaf.obj (op U) →+* X.presheaf.obj (op W)
  naturality {U U' : Opens Y} {W W' : Opens X} (h : ∀ x ∈ W, base x ∈ U)
    (h' : ∀ x ∈ W', base x ∈ U') (hU : U' ≤ U) (hW : W' ≤ W) (s : Y.presheaf.obj (op U)) :
    app U' W' h' (Y.res hU s) = X.res hW (app U W h s)
  exists_isUnit {U : Opens Y} {W : Opens X} (h : ∀ x ∈ W, base x ∈ U)
    (s : Y.presheaf.obj (op U)) (x : X) (hx : x ∈ W) (hs : IsUnit (app U W h s)) :
    ∃ (V : Opens Y) (hV : V ≤ U), base x ∈ V ∧ IsUnit (Y.res hV s)

namespace UniverseHom

variable {X : LocallyRingedSpace.{u}} {Y : LocallyRingedSpace.{v}} {Z : LocallyRingedSpace.{w}}
  {T : LocallyRingedSpace.{t}}

/-- The preimage of an open set. -/
abbrev preimage (f : UniverseHom X Y) (U : Opens Y) : Opens X := Opens.comap f.base U

lemma mem_preimage {f : UniverseHom X Y} {U : Opens Y} {x : X} :
    x ∈ f.preimage U ↔ f.base x ∈ U := Iff.rfl

@[ext (iff := false)]
lemma ext {f g : UniverseHom X Y} (h : ∀ x, f.base x = g.base x)
    (h' : ∀ U W hf hg s, f.app U W hf s = g.app U W hg s) : f = g := by
  obtain ⟨f, f', _, _⟩ := f
  obtain ⟨g, g', _, _⟩ := g
  obtain rfl : f = g := ContinuousMap.ext h
  congr
  funext U W hW
  ext s
  exact h' U W hW hW s

lemma app_congr {f g : UniverseHom X Y} (h : f = g) (U : Opens Y) (W : Opens X)
    (hf : ∀ x ∈ W, f.base x ∈ U) (hg : ∀ x ∈ W, g.base x ∈ U) (s : Y.presheaf.obj (op U)) :
    f.app U W hf s = g.app U W hg s := by
  subst h
  rfl

/-- The identity. -/
def id (X : LocallyRingedSpace.{u}) : UniverseHom X X where
  base := .id X
  app U W h := X.res h
  naturality h h' hU hW s := by rw [X.res_res, X.res_res]
  exists_isUnit {U W} h s x hx hs := ⟨W, h, hx, hs⟩

@[simp] lemma id_base (x : X) : (id X).base x = x := rfl

lemma id_app (U W : Opens X) (h) (s) : (id X).app U W h s = X.res h s := rfl

/-- The composition. -/
def comp (f : UniverseHom X Y) (g : UniverseHom Y Z) : UniverseHom X Z where
  base := g.base.comp f.base
  app U W h := (f.app (g.preimage U) W h).comp (g.app U (g.preimage U) fun _ hy ↦ hy)
  naturality h h' hU hW s := by
    simp only [RingHom.comp_apply]
    rw [g.naturality (U := _) (W := g.preimage _) (W' := g.preimage _) (fun _ hy ↦ hy)
      (fun _ hy ↦ hy) hU (show g.preimage _ ≤ g.preimage _ from fun _ hy ↦ hU hy),
      f.naturality _ _ _ hW]
  exists_isUnit {U W} h s x hx hs := by
    obtain ⟨V, hV, hxV, hVs⟩ := f.exists_isUnit (U := g.preimage U) h _ x hx hs
    have : IsUnit (g.app U V (fun y hy ↦ hV hy) s) := by
      have := g.naturality (U := U) (W := g.preimage U) (W' := V) (fun _ hy ↦ hy)
        (fun y hy ↦ hV hy) le_rfl hV s
      rw [Z.res_self] at this
      rwa [this]
    exact g.exists_isUnit _ s _ hxV this

@[simp] lemma comp_base (f : UniverseHom X Y) (g : UniverseHom Y Z) (x : X) :
    (f.comp g).base x = g.base (f.base x) := rfl

lemma app_eq_res (f : UniverseHom X Y) {U : Opens Y} {W : Opens X} (h : ∀ x ∈ W, f.base x ∈ U)
    (s : Y.presheaf.obj (op U)) :
    f.app U W h s =
      X.res (show W ≤ f.preimage U from h) (f.app U (f.preimage U) (fun _ h ↦ h) s) := by
  rw [← f.naturality (U := U) (U' := U) (W := f.preimage U) (W' := W) (fun _ h ↦ h) h le_rfl,
    Y.res_self]

lemma app_res (f : UniverseHom X Y) {U V : Opens Y} {W : Opens X} (hV : V ≤ U)
    (h : ∀ x ∈ W, f.base x ∈ V) (s : Y.presheaf.obj (op U)) :
    f.app V W h (Y.res hV s) = f.app U W (fun x hx ↦ hV (h x hx)) s := by
  rw [f.naturality (fun x hx ↦ hV (h x hx)) h hV le_rfl, X.res_self]

lemma res_app (f : UniverseHom X Y) {U : Opens Y} {W W' : Opens X} (hW : W' ≤ W)
    (h : ∀ x ∈ W, f.base x ∈ U) (s : Y.presheaf.obj (op U)) :
    X.res hW (f.app U W h s) = f.app U W' (fun x hx ↦ h x (hW hx)) s := by
  rw [← f.naturality h (fun x hx ↦ h x (hW hx)) le_rfl hW, Y.res_self]

/-- The composition, computed through any open set in the middle. -/
lemma comp_app (f : UniverseHom X Y) (g : UniverseHom Y Z) (U : Opens Z) (V : Opens Y)
    (W : Opens X) (hg : ∀ y ∈ V, g.base y ∈ U) (hf : ∀ x ∈ W, f.base x ∈ V)
    (h : ∀ x ∈ W, (f.comp g).base x ∈ U) (s : Z.presheaf.obj (op U)) :
    (f.comp g).app U W h s = f.app V W hf (g.app U V hg s) := by
  change f.app _ _ _ (g.app _ _ _ s) = _
  rw [g.app_eq_res hg, f.app_res]

@[simp] lemma id_comp (f : UniverseHom X Y) : (id X).comp f = f := by
  ext U W hf hg s
  · rfl
  · rw [comp_app (id X) f U (f.preimage U) W (fun _ h ↦ h) hg hf, id_app, f.res_app]

@[simp] lemma comp_id (f : UniverseHom X Y) : f.comp (id Y) = f := by
  ext U W hf hg s
  · rfl
  · rw [comp_app f (id Y) U U W (fun _ h ↦ h) hg hf, id_app, Y.res_self]

lemma comp_assoc (f : UniverseHom X Y) (g : UniverseHom Y Z) (h : UniverseHom Z T) :
    (f.comp g).comp h = f.comp (g.comp h) := by
  ext U W hf hg s
  · rfl
  · rw [comp_app (f.comp g) h U (h.preimage U) W (fun _ h ↦ h) hg,
      comp_app f g (h.preimage U) (g.preimage (h.preimage U)) W (fun _ h ↦ h) hg,
      comp_app f (g.comp h) U (g.preimage (h.preimage U)) W (fun _ h ↦ h) hg,
      comp_app g h U (h.preimage U) (g.preimage (h.preimage U)) (fun _ h ↦ h) fun _ h ↦ h]

/-! ### One universe -/

section Hom

variable {X Y Z : LocallyRingedSpace.{u}}

/-- In one universe, the morphism of ringed spaces given by a `UniverseHom`. -/
def toPresheafedSpaceHom (f : UniverseHom X Y) : X.toPresheafedSpace ⟶ Y.toPresheafedSpace where
  base := TopCat.ofHom f.base
  c :=
    { app U := CommRingCat.ofHom (f.app U.unop (f.preimage U.unop) fun _ h ↦ h)
      naturality U V i := by
        ext s
        exact f.naturality _ _ i.unop.le (fun _ h ↦ i.unop.le h) s }

lemma toPresheafedSpaceHom_stalkMap_germ (f : UniverseHom X Y) (U : Opens Y) (x : X)
    (hx : f.base x ∈ U) (s : Y.presheaf.obj (op U)) :
    f.toPresheafedSpaceHom.stalkMap x (Y.presheaf.germ U (f.base x) hx s) =
      X.presheaf.germ (f.preimage U) x hx (f.app U (f.preimage U) (fun _ h ↦ h) s) :=
  ConcreteCategory.congr_hom (PresheafedSpace.stalkMap_germ f.toPresheafedSpaceHom U x hx) s

/-- In one universe, a `UniverseHom` is a morphism of locally ringed spaces. -/
def toHom (f : UniverseHom X Y) : X ⟶ Y where
  toHom := f.toPresheafedSpaceHom
  prop x := by
    refine ⟨fun a ha ↦ ?_⟩
    obtain ⟨U, hU, s, rfl⟩ := Y.presheaf.exists_germ_eq a
    erw [f.toPresheafedSpaceHom_stalkMap_germ U x hU s] at ha
    obtain ⟨V, hV, hxV, h⟩ := (X.isUnit_germ_iff_exists _ _).mp ha
    have h' : IsUnit (f.app U V (fun x hx ↦ hV hx) s) := by
      rw [f.app_eq_res]
      exact h
    obtain ⟨W, hW, hxW, hs⟩ := f.exists_isUnit _ s x hxV h'
    exact (Y.isUnit_germ_iff_exists hU s).mpr ⟨W, hW, hxW, hs⟩

/-- A morphism of locally ringed spaces as a `UniverseHom`. -/
def ofHom (f : X ⟶ Y) : UniverseHom X Y where
  base := f.base.hom
  app U W h := (X.res (show W ≤ (Opens.map f.base).obj U from h)).comp (f.c.app (op U)).hom
  naturality {U U' W W'} h h' hU hW s := by
    have := ConcreteCategory.congr_hom (f.c.naturality (homOfLE hU).op) s
    refine (congrArg _ this).trans ?_
    exact (X.res_res (show (Opens.map f.base).obj U' ≤ (Opens.map f.base).obj U from
      fun _ h ↦ hU h) h' _).trans (X.res_res h hW _).symm
  exists_isUnit {U W} h s x hx hs := by
    refine (Y.isUnit_germ_iff_exists (h x hx) s).mp ?_
    refine (f.prop x).map_nonunit _ ?_
    have := ConcreteCategory.congr_hom (PresheafedSpace.stalkMap_germ f.toHom U x (h x hx)) s
    refine (congrArg IsUnit this).mpr ?_
    exact (X.isUnit_germ_iff_exists (U := (Opens.map f.base).obj U) (h x hx) _).mpr
      ⟨W, h, hx, hs⟩

@[simp] lemma ofHom_base (f : X ⟶ Y) (x : X) : (ofHom f).base x = f.base x := rfl

lemma ofHom_app (f : X ⟶ Y) (U W h) (s : Y.presheaf.obj (op U)) :
    (ofHom f).app U W h s =
      X.res (show W ≤ (Opens.map f.base).obj U from h) (f.c.app (op U) s) := rfl

@[simp] lemma ofHom_toHom (f : UniverseHom X Y) : ofHom f.toHom = f := by
  ext U W hf hg s
  · rfl
  · rw [ofHom_app, f.app_eq_res]
    rfl

@[simp] lemma toHom_ofHom (f : X ⟶ Y) : (ofHom f).toHom = f := by
  apply LocallyRingedSpace.Hom.ext'
  refine PresheafedSpace.ext _ _ rfl ?_
  ext U s
  refine Eq.trans ?_ (X.res_self (f.c.app (op U) s))
  rw [NatTrans.comp_app]
  erw [Functor.whiskerRight_app]
  rw [ConcreteCategory.comp_apply]
  refine Eq.trans ?_ (X.res_self _)
  rfl

lemma ofHom_comp (f : X ⟶ Y) (g : Y ⟶ Z) : ofHom (f ≫ g) = (ofHom f).comp (ofHom g) := by
  ext U W hf hg s
  · rfl
  · rw [comp_app (ofHom f) (ofHom g) U ((Opens.map g.base).obj U) W (fun _ h ↦ h) hg hg,
      ofHom_app, ofHom_app, ofHom_app, Y.res_self, LocallyRingedSpace.comp_c_app]
    rfl

lemma ofHom_id : ofHom (𝟙 X) = id X := by
  ext U W hf hg s
  · rfl
  · rfl

/-- In one universe, `UniverseHom` is the same as `⟶`. -/
@[simps]
def equivHom : UniverseHom X Y ≃ (X ⟶ Y) where
  toFun := toHom
  invFun := ofHom
  left_inv := ofHom_toHom
  right_inv := toHom_ofHom

lemma toHom_comp (f : UniverseHom X Y) (g : UniverseHom Y Z) :
    (f.comp g).toHom = f.toHom ≫ g.toHom :=
  equivHom.symm.injective (by simp [ofHom_comp])

lemma toHom_id : (id X).toHom = 𝟙 X := equivHom.symm.injective (by simp [ofHom_id])

end Hom

end UniverseHom

/-- An isomorphism between locally ringed spaces in two universes. -/
structure UniverseIso (X : LocallyRingedSpace.{u}) (Y : LocallyRingedSpace.{v}) where
  /-- The morphism from `X` to `Y`. -/
  hom : UniverseHom X Y
  /-- The morphism from `Y` to `X`. -/
  inv : UniverseHom Y X
  hom_inv : hom.comp inv = .id X
  inv_hom : inv.comp hom = .id Y

namespace UniverseIso

attribute [simp] hom_inv inv_hom

variable {X : LocallyRingedSpace.{u}} {Y : LocallyRingedSpace.{v}} {Z : LocallyRingedSpace.{w}}

/-- The inverse. -/
@[simps]
def symm (e : UniverseIso X Y) : UniverseIso Y X where
  hom := e.inv
  inv := e.hom
  hom_inv := e.inv_hom
  inv_hom := e.hom_inv

/-- The identity. -/
@[simps]
def refl (X : LocallyRingedSpace.{u}) : UniverseIso X X where
  hom := .id X
  inv := .id X
  hom_inv := by simp
  inv_hom := by simp

@[simp] lemma hom_inv_assoc {T : LocallyRingedSpace.{t}} (e : UniverseIso X Y)
    (f : UniverseHom X T) : e.hom.comp (e.inv.comp f) = f := by
  rw [← UniverseHom.comp_assoc, e.hom_inv, UniverseHom.id_comp]

@[simp] lemma inv_hom_assoc {T : LocallyRingedSpace.{t}} (e : UniverseIso X Y)
    (f : UniverseHom Y T) : e.inv.comp (e.hom.comp f) = f :=
  e.symm.hom_inv_assoc f

/-- The composition. -/
@[simps]
def trans (e : UniverseIso X Y) (e' : UniverseIso Y Z) : UniverseIso X Z where
  hom := e.hom.comp e'.hom
  inv := e'.inv.comp e.inv
  hom_inv := by simp [UniverseHom.comp_assoc]
  inv_hom := by simp [UniverseHom.comp_assoc]

/-- In one universe, a `UniverseIso` is an isomorphism. -/
@[simps]
def toIso {X Y : LocallyRingedSpace.{u}} (e : UniverseIso X Y) : X ≅ Y where
  hom := e.hom.toHom
  inv := e.inv.toHom
  hom_inv_id := by rw [← UniverseHom.toHom_comp, e.hom_inv, UniverseHom.toHom_id]
  inv_hom_id := by rw [← UniverseHom.toHom_comp, e.inv_hom, UniverseHom.toHom_id]

/-- An isomorphism as a `UniverseIso`. -/
@[simps]
def ofIso {X Y : LocallyRingedSpace.{u}} (e : X ≅ Y) : UniverseIso X Y where
  hom := .ofHom e.hom
  inv := .ofHom e.inv
  hom_inv := by rw [← UniverseHom.ofHom_comp, e.hom_inv_id, UniverseHom.ofHom_id]
  inv_hom := by rw [← UniverseHom.ofHom_comp, e.inv_hom_id, UniverseHom.ofHom_id]

/-- The homeomorphism of the underlying spaces. -/
@[simps!]
def homeo (e : UniverseIso X Y) : X ≃ₜ Y where
  toFun := e.hom.base
  invFun := e.inv.base
  left_inv x := congr($(e.hom_inv).base x)
  right_inv x := congr($(e.inv_hom).base x)
  continuous_toFun := e.hom.base.continuous
  continuous_invFun := e.inv.base.continuous

@[simp] lemma inv_hom_base (e : UniverseIso X Y) (x : X) : e.inv.base (e.hom.base x) = x :=
  e.homeo.left_inv x

@[simp] lemma hom_inv_base (e : UniverseIso X Y) (x : Y) : e.hom.base (e.inv.base x) = x :=
  e.homeo.right_inv x

lemma app_inv_app {f : UniverseHom X Y} {g : UniverseHom Y X} (hfg : f.comp g = .id X)
    (U : Opens Y) (W : Opens X) (h : ∀ x ∈ W, f.base x ∈ U) (h' : ∀ y ∈ U, g.base y ∈ W)
    (s : X.presheaf.obj (op W)) : f.app U W h (g.app W U h' s) = s := by
  have h₀ : ∀ x ∈ W, (f.comp g).base x ∈ W := fun x hx ↦ h' _ (h x hx)
  rw [← UniverseHom.comp_app f g W U W h' h h₀]
  have : ∀ (k : UniverseHom X X) (_ : k = .id X) (h₀ : ∀ x ∈ W, k.base x ∈ W),
      k.app W W h₀ s = s := by
    rintro _ rfl h₀
    rw [UniverseHom.id_app, X.res_self]
  exact this _ hfg h₀

/-- The isomorphisms of rings of sections. -/
@[simps]
def sections (e : UniverseIso X Y) (U : Opens Y) (W : Opens X)
    (h : ∀ x, x ∈ W ↔ e.hom.base x ∈ U) :
    Y.presheaf.obj (op U) ≃+* X.presheaf.obj (op W) where
  __ := e.hom.app U W fun x hx ↦ (h x).mp hx
  invFun := e.inv.app W U fun y hy ↦ (h _).mpr (by simpa using hy)
  left_inv s := app_inv_app e.inv_hom _ _ _ _ s
  right_inv s := app_inv_app e.hom_inv _ _ _ _ s

/-- A homeomorphism and compatible isomorphisms of rings of sections give an isomorphism. -/
def ofHomeo (e : X ≃ₜ Y)
    (φ : ∀ U : Opens Y, Y.presheaf.obj (op U) ≃+* X.presheaf.obj (op (Opens.comap (e : C(X, Y)) U)))
    (hφ : ∀ (U V : Opens Y) (h : V ≤ U) (s : Y.presheaf.obj (op U)),
      φ V (Y.res h s) = X.res (fun _ hx ↦ h hx) (φ U s)) : UniverseIso X Y where
  hom :=
    { base := (e : C(X, Y))
      app U W h := (X.res (U := Opens.comap (e : C(X, Y)) U) (V := W) h).comp (φ U)
      naturality {U U' W W'} h h' hU hW s := by
        simp only [RingHom.comp_apply, RingHom.coe_coe, hφ, X.res_res]
      exists_isUnit {U W} h s x hx hs := by
        let V : Opens Y := Opens.comap (e.symm : C(Y, X)) W
        have hV : V ≤ U := fun y hy ↦ by simpa using h (e.symm y) hy
        have hVW : Opens.comap (e : C(X, Y)) V ≤ W := fun x hx ↦ by
          have : e.symm (e x) ∈ W := hx
          simpa using this
        refine ⟨V, hV, ?_, ?_⟩
        · change e.symm (e x) ∈ W
          simpa using hx
        · rw [← MulEquiv.isUnit_map (φ V), hφ]
          have := hs.map (X.res hVW)
          rwa [RingHom.comp_apply, X.res_res] at this }
  inv :=
    { base := (e.symm : C(Y, X))
      app W U h := ((φ U).symm : _ →+* _).comp
        (X.res (U := W) (V := Opens.comap (e : C(X, Y)) U) fun x hx ↦ by simpa using h (e x) hx)
      naturality {W W' U U'} h h' hW hU s := by
        simp only [RingHom.comp_apply, RingHom.coe_coe]
        rw [RingEquiv.symm_apply_eq, hφ, RingEquiv.apply_symm_apply, X.res_res, X.res_res]
      exists_isUnit {W U} h s y hy hs := by
        refine ⟨Opens.comap (e : C(X, Y)) U, fun x hx ↦ by simpa using h (e x) hx, ?_, ?_⟩
        · change e (e.symm y) ∈ U
          simpa using hy
        · rw [RingHom.comp_apply] at hs
          exact (MulEquiv.isUnit_map (φ U).symm).mp hs }
  hom_inv := by
    refine UniverseHom.ext (fun x ↦ e.symm_apply_apply x) fun U W hf hg s ↦ ?_
    simp only [UniverseHom.comp, UniverseHom.id, RingHom.comp_apply, RingHom.coe_coe,
      RingEquiv.apply_symm_apply, X.res_res]
  inv_hom := by
    refine UniverseHom.ext (fun x ↦ e.apply_symm_apply x) fun U W hf hg s ↦ ?_
    refine (RingEquiv.symm_apply_eq (φ W)).mpr ?_
    exact (X.res_res _ _ _).trans (hφ _ _ _ _).symm

/-- If `X ≃ X'` and `Y ≃ Y'` across universes, morphisms `X ⟶ Y` and `X' ⟶ Y'` correspond. -/
@[simps]
def homEquiv {X Y : LocallyRingedSpace.{u}} {X' Y' : LocallyRingedSpace.{v}}
    (e : UniverseIso X X') (e' : UniverseIso Y Y') : (X ⟶ Y) ≃ (X' ⟶ Y') where
  toFun f := (e.inv.comp ((UniverseHom.ofHom f).comp e'.hom)).toHom
  invFun f := (e.hom.comp ((UniverseHom.ofHom f).comp e'.inv)).toHom
  left_inv f := UniverseHom.equivHom.symm.injective (by simp [UniverseHom.comp_assoc])
  right_inv f := UniverseHom.equivHom.symm.injective (by simp [UniverseHom.comp_assoc])

lemma homEquiv_comp {X Y Z : LocallyRingedSpace.{u}} {X' Y' Z' : LocallyRingedSpace.{v}}
    (e : UniverseIso X X') (e' : UniverseIso Y Y') (e'' : UniverseIso Z Z') (f : X ⟶ Y)
    (g : Y ⟶ Z) : e.homEquiv e'' (f ≫ g) = e.homEquiv e' f ≫ e'.homEquiv e'' g :=
  UniverseHom.equivHom.symm.injective (by
    simp [UniverseHom.comp_assoc, UniverseHom.ofHom_comp])

lemma homEquiv_id {X : LocallyRingedSpace.{u}} {X' : LocallyRingedSpace.{v}}
    (e : UniverseIso X X') : e.homEquiv e (𝟙 X) = 𝟙 X' :=
  UniverseHom.equivHom.symm.injective (by simp [UniverseHom.ofHom_id])

end UniverseIso

end AlgebraicGeometry
