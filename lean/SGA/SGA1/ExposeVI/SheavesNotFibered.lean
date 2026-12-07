/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeVI.CatOverOver
import Mathlib.Topology.Sheaves.SheafOfFunctions
import Mathlib.Topology.Sheaves.SheafCondition.UniqueGluing

/-!
# SGA 1, Exposé VI, VI.11 b): sheaves are not a fibered subcategory of presheaves

SGA: "the inverse image of a presheaf which is a sheaf is in general not a sheaf … `ℱ` is a cofibered
subcategory of `𝒫`, but not a fibered subcategory, i.e. the inclusion functor `ℱ → 𝒫` is not
fibrant". The proof here: let `X` have two points, with the discrete topology, let `f` be the map from
`X` to a point and `A` the constant sheaf with two elements on the point. The inverse image of `A` as
a presheaf takes the value `A` on every non-empty open set of `X`. The inverse image as a sheaf takes
the value `A × A` on `X`.
-/

universe w v v₂ u u₂

namespace SGA.SGA1.ExposeVI

open CategoryTheory CategoryTheory.Functor Opposite TopologicalSpace TopCat

section Grothendieck

variable {E : Type u} [Category.{v} E] (Φ : E ⥤ Cat.{v₂, u₂})

/-- If the arrow `(f, u) : (S, x) ⟶ (T, y)` of a Grothendieck construction is cartesian, then
`v ↦ f_*(v) ≫ u` is a bijection from the maps `x' ⟶ x` to the maps `f_* x' ⟶ y`. -/
theorem grothendieck_bijective_of_isCartesian {S T : E} (f : S ⟶ T) {x : Φ.obj S} {y : Φ.obj T}
    (u : (Φ.map f).toFunctor.obj x ⟶ y)
    [IsCartesian (CategoryTheory.Grothendieck.forget Φ) f
      (⟨f, u⟩ : (⟨S, x⟩ : CategoryTheory.Grothendieck Φ) ⟶ ⟨T, y⟩)] (x' : Φ.obj S) :
    Function.Bijective fun v : x' ⟶ x ↦ (Φ.map f).toFunctor.map v ≫ u := by
  have hid : (Φ.map (𝟙 S)).toFunctor.obj x' = x' := by
    rw [CategoryTheory.Functor.map_id]
    rfl
  let φ : (⟨S, x⟩ : CategoryTheory.Grothendieck Φ) ⟶ ⟨T, y⟩ := ⟨f, u⟩
  -- the vertical arrow defined by `v`
  let vert (v : x' ⟶ x) : (⟨S, x'⟩ : CategoryTheory.Grothendieck Φ) ⟶ ⟨S, x⟩ :=
    ⟨𝟙 S, eqToHom hid ≫ v⟩
  have hvert (v : x' ⟶ x) : vert v ≫ φ = ⟨f, (Φ.map f).toFunctor.map v ≫ u⟩ := by
    refine CategoryTheory.Grothendieck.ext _ _ (Category.id_comp _) ?_
    dsimp only [vert, φ, CategoryTheory.Grothendieck.comp_fiber]
    simp only [CategoryTheory.Functor.map_comp, eqToHom_map, Category.assoc]
    erw [eqToHom_trans_assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
  have hlift (v : x' ⟶ x) : IsHomLift (CategoryTheory.Grothendieck.forget Φ) (𝟙 S) (vert v) :=
    CategoryTheory.IsHomLift.map (CategoryTheory.Grothendieck.forget Φ) (vert v)
  have hlift' (w : (Φ.map f).toFunctor.obj x' ⟶ y) :
      IsHomLift (CategoryTheory.Grothendieck.forget Φ) f
        (⟨f, w⟩ : (⟨S, x'⟩ : CategoryTheory.Grothendieck Φ) ⟶ ⟨T, y⟩) :=
    CategoryTheory.IsHomLift.map (CategoryTheory.Grothendieck.forget Φ)
      (⟨f, w⟩ : (⟨S, x'⟩ : CategoryTheory.Grothendieck Φ) ⟶ ⟨T, y⟩)
  constructor
  · intro v v' h
    have h₁ : vert v ≫ φ = vert v' ≫ φ := by
      rw [hvert, hvert]
      exact congrArg (fun w ↦ (⟨f, w⟩ : (⟨S, x'⟩ : CategoryTheory.Grothendieck Φ) ⟶ ⟨T, y⟩)) h
    have h₂ : vert v = vert v' :=
      IsCartesian.ext (CategoryTheory.Grothendieck.forget Φ) f φ (vert v) (vert v') h₁
    have h₃ := CategoryTheory.Grothendieck.congr h₂
    simp only [eqToHom_refl, Category.id_comp, vert] at h₃
    exact (cancel_epi (eqToHom hid)).mp h₃
  · intro w
    let ψ : (⟨S, x'⟩ : CategoryTheory.Grothendieck Φ) ⟶ ⟨T, y⟩ := ⟨f, w⟩
    obtain ⟨χ, ⟨hχ, hfac⟩, -⟩ :=
      IsCartesian.universal_property (p := CategoryTheory.Grothendieck.forget Φ) (f := f) (φ := φ) ψ
    obtain ⟨χb, χf⟩ := χ
    change S ⟶ S at χb
    obtain rfl : 𝟙 S = χb := @IsHomLift.eq_of_isHomLift _ _ _ _
      (CategoryTheory.Grothendieck.forget Φ) ⟨S, x'⟩ ⟨S, x⟩ (𝟙 S) _ hχ
    have hv : vert (eqToHom hid.symm ≫ χf) = ⟨𝟙 S, χf⟩ := by
      refine CategoryTheory.Grothendieck.ext _ _ rfl ?_
      simp [vert]
    refine ⟨eqToHom hid.symm ≫ χf, ?_⟩
    rw [← hv, hvert] at hfac
    have h₃ := CategoryTheory.Grothendieck.congr hfac
    simpa using h₃

end Grothendieck

/-! ### The counterexample -/

section Counterexample

/-- The set with two elements. -/
abbrev Two : Type w := ULift.{w} Bool

/-- The space with two points and the discrete topology. -/
abbrev twoPoints : TopCat.{w} := TopCat.of Two.{w}

/-- The space with one point. -/
abbrev onePoint : TopCat.{w} := TopCat.of PUnit.{w + 1}

/-- The map from the space with two points to the space with one point. -/
def toOnePoint : twoPoints.{w} ⟶ onePoint.{w} := TopCat.ofHom (ContinuousMap.const _ PUnit.unit)

/-- The constant sheaf with two elements on the point: functions with values in `Two`. -/
noncomputable def twoSheaf : onePoint.{w}.Sheaf (Type w) := sheafToType onePoint.{w} Two.{w}

lemma presheaf_map_map {X : TopCat.{w}} (P : X.Presheaf (Type w)) {U V W : (Opens X)ᵒᵖ} (i : U ⟶ V)
    (j : V ⟶ W) (k : U ⟶ W) (x : P.obj U) : P.map j (P.map i x) = P.map k x := by
  rw [Subsingleton.elim k (i ≫ j)]
  exact (ConcreteCategory.congr_hom (P.map_comp i j) x).symm

/-- The presheaf `U ↦ {functions on the set of proofs of W ≤ U}` for an open set `W`: it is `Two` on the
open sets which contain `W` and a point on the others. -/
def testPresheaf (W : Opens twoPoints.{w}) : twoPoints.{w}.Presheaf (Type w) where
  obj U := W ≤ U.unop → Two.{w}
  map {U V} i := ↾fun g h ↦ g (h.trans i.unop.le)

/-- A map from a presheaf `B` to `testPresheaf W` is a function on `B(W)`. -/
def toTestPresheaf (B : twoPoints.{w}.Presheaf (Type w)) (W : Opens twoPoints.{w})
    (β : B.obj (op W) → Two.{w}) : B ⟶ testPresheaf W where
  app U := ↾fun s h ↦ β (B.map (homOfLE h).op s)
  naturality U V i := by
    ext s
    funext h
    change β (B.map (homOfLE h).op (B.map i s)) = β (B.map (homOfLE (h.trans i.unop.le)).op s)
    rw [presheaf_map_map B i _ (homOfLE (h.trans i.unop.le)).op]

/-- The map `A ⟶ f_* Q`, `Q = testPresheaf W`, which evaluates functions at the point. -/
def evalTestPresheaf (W : Opens twoPoints.{w}) (hW : (W : Set twoPoints.{w}).Nonempty) :
    twoSheaf.{w}.obj ⟶ (Presheaf.pushforward (Type w) toOnePoint).obj (testPresheaf W) where
  app U := ↾fun (s : U.unop → Two.{w}) (h : W ≤ (Opens.map toOnePoint).obj U.unop) ↦
    s ⟨PUnit.unit, by
      obtain ⟨x, hx⟩ := hW
      exact h hx⟩
  naturality U V i := by
    ext s
    rfl

/-- No sheaf on the space with two points is the inverse image, as a presheaf, of the constant sheaf
with two elements on the point. -/
theorem not_bijective_comp_pushforward (B : twoPoints.{w}.Sheaf (Type w))
    (η : twoSheaf.{w}.obj ⟶ (Presheaf.pushforward (Type w) toOnePoint).obj B.obj)
    (h : ∀ Q : twoPoints.{w}.Presheaf (Type w), Function.Bijective fun v : B.obj ⟶ Q ↦
      η ≫ (Presheaf.pushforward (Type w) toOnePoint).map v) : False := by
  -- the image in `B(W)` of a function on the point
  let c (W : Opens twoPoints.{w}) (t : Two.{w}) : B.obj.obj (op W) :=
    B.obj.map (homOfLE (le_top : W ≤ ⊤)).op (η.app (op ⊤) fun _ ↦ t)
  have hc {W W' : Opens twoPoints.{w}} (i : W ⟶ W') (t : Two.{w}) :
      B.obj.map i.op (c W' t) = c W t :=
    presheaf_map_map B.obj _ _ _ _
  -- injectivity: the two elements stay different on every non-empty open set
  have hinj (W : Opens twoPoints.{w}) (hW : (W : Set twoPoints.{w}).Nonempty) :
      Function.Injective (c W) := by
    obtain ⟨v, hv⟩ := (h (testPresheaf W)).2 (evalTestPresheaf W hW)
    intro t t' htt
    have key (t : Two.{w}) : v.app (op W) (c W t) le_rfl = t := by
      have h₁ : v.app (op W) (c W t) =
          (testPresheaf W).map (homOfLE (le_top : W ≤ ⊤)).op (v.app (op ⊤) (η.app (op ⊤) fun _ ↦ t)) :=
        ConcreteCategory.congr_hom (v.naturality (homOfLE (le_top : W ≤ ⊤)).op)
          (η.app (op ⊤) fun _ ↦ t)
      have h₂ := ConcreteCategory.congr_hom (NatTrans.congr_app hv (op ⊤)) (fun _ ↦ t)
      rw [h₁]
      exact congrFun h₂ le_top
    rw [← key t, ← key t', htt]
  -- surjectivity on the whole space
  have hsurj : Function.Surjective (c ⊤) := by
    by_contra hs
    simp only [Function.Surjective, not_forall, not_exists] at hs
    obtain ⟨b, hb⟩ := hs
    classical
    let β : B.obj.obj (op ⊤) → Two.{w} := fun b' ↦ ⟨decide (b' = b)⟩
    let β' : B.obj.obj (op ⊤) → Two.{w} := fun _ ↦ ⟨false⟩
    have hββ : toTestPresheaf B.obj ⊤ β = toTestPresheaf B.obj ⊤ β' := by
      refine (h (testPresheaf ⊤)).1 (NatTrans.ext (funext fun U ↦ ?_))
      ext s
      funext hU
      change β (B.obj.map (homOfLE hU).op (η.app U s)) = ⟨false⟩
      obtain rfl : U = op ⊤ := by
        have : (Opens.map toOnePoint).obj U.unop = ⊤ := top_le_iff.mp hU
        have h₁ : PUnit.unit ∈ U.unop := by
          have : (⟨false⟩ : Two.{w}) ∈ (Opens.map toOnePoint).obj U.unop := hU trivial
          exact this
        exact congrArg op (top_unique fun x _ ↦ h₁)
      have hne : B.obj.map (homOfLE hU).op (η.app (op ⊤) s) ≠ b := by
        have := hb (s ⟨PUnit.unit, trivial⟩)
        have hs : s = fun _ ↦ s ⟨PUnit.unit, trivial⟩ := rfl
        exact this
      exact congrArg ULift.up (decide_eq_false hne)
    have h₁ := congrFun (ConcreteCategory.congr_hom (NatTrans.congr_app hββ (op ⊤)) b) le_rfl
    have h₂ : β (B.obj.map (homOfLE (le_refl (⊤ : Opens twoPoints.{w}))).op b) = ⟨false⟩ := h₁
    have h₃ : B.obj.map (homOfLE (le_refl (⊤ : Opens twoPoints.{w}))).op b = b :=
      ConcreteCategory.congr_hom (B.obj.map_id (op ⊤)) b
    rw [h₃] at h₂
    have h₄ := congrArg ULift.down h₂
    simp [β] at h₄
  -- glue the first element on one point and the second on the other
  let U (b : Two.{w}) : Opens twoPoints.{w} := ⟨{b}, isOpen_discrete _⟩
  have hempty {b b' : Two.{w}} (hbb : b ≠ b') : U b ⊓ U b' = ⊥ := by
    ext x
    constructor
    · rintro ⟨h₁, h₂⟩
      exact hbb ((show x = b from h₁).symm.trans h₂)
    · exact False.elim
  have hcompat : TopCat.Presheaf.IsCompatible B.1 U fun b ↦ c (U b) b := by
    intro b b'
    by_cases hbb : b = b'
    · subst hbb
      rfl
    · have ht := B.isTerminalOfEqEmpty (hempty hbb)
      have : Subsingleton (B.obj.obj (op (U b ⊓ U b'))) :=
        ⟨fun x y ↦ ConcreteCategory.congr_hom
          (ht.hom_ext (↾fun _ : PUnit.{w + 1} ↦ x) (↾fun _ : PUnit.{w + 1} ↦ y)) PUnit.unit⟩
      exact Subsingleton.elim _ _
  obtain ⟨s, hs, -⟩ := B.existsUnique_gluing' U ⊤ (fun b ↦ homOfLE le_top)
    (fun x _ ↦ Opens.mem_iSup.mpr ⟨x, rfl⟩) (fun b ↦ c (U b) b) hcompat
  obtain ⟨t, rfl⟩ := hsurj s
  have ht (b : Two.{w}) : t = b := by
    refine hinj (U b) ⟨b, rfl⟩ ?_
    exact (hc _ t).symm.trans (hs b)
  have := congrArg ULift.down ((ht ⟨true⟩).symm.trans (ht ⟨false⟩))
  exact Bool.noConfusion this

/-- VI.11 b): sheaves on variable spaces are not a fibered subcategory of presheaves (for sheaves of
sets): the inclusion does not send all cartesian arrows to cartesian arrows. -/
theorem not_forall_isCartesian_sheafCatInclusion_map :
    ¬ ∀ {R S : TopCat.{w}} (f : R ⟶ S) {a b : SheafCat.{w} (Type w)} (φ : a ⟶ b)
      [IsCartesian (CategoryTheory.Grothendieck.forget (sheafFunctor.{w} (Type w))) f φ],
      IsCartesian (CategoryTheory.Grothendieck.forget (presheafFunctor.{w} (Type w))) f
        ((sheafCatInclusion.{w} (Type w)).map φ) := by
  intro h
  let adj := (Sheaf.pullbackPushforwardAdjunction (Type w) toOnePoint.{w}).op
  have h₁ := grothendieck_isCartesian_counit (sheafFunctor.{w} (Type w)) toOnePoint adj
    (op twoSheaf.{w})
  have h₂ := @h _ _ toOnePoint _ _ _ h₁
  let B : twoPoints.{w}.Sheaf (Type w) :=
    (Sheaf.pullback (Type w) toOnePoint.{w}).obj twoSheaf.{w}
  let η : twoSheaf.{w}.obj ⟶ (Presheaf.pushforward (Type w) toOnePoint).obj B.obj :=
    ((Sheaf.pullbackPushforwardAdjunction (Type w) toOnePoint.{w}).unit.app twoSheaf.{w}).hom
  let ψ : (⟨twoPoints, op B.obj⟩ : PresheafCat.{w} (Type w)) ⟶ ⟨onePoint, op twoSheaf.{w}.obj⟩ :=
    ⟨toOnePoint, η.op⟩
  have hψ : (sheafCatInclusion.{w} (Type w)).map
      (⟨toOnePoint, adj.counit.app (op twoSheaf.{w})⟩ :
        (⟨twoPoints, op B⟩ : SheafCat.{w} (Type w)) ⟶ ⟨onePoint, op twoSheaf.{w}⟩) = ψ := by
    refine CategoryTheory.Grothendieck.ext _ _ rfl ?_
    refine (Category.id_comp _).trans ?_
    exact Category.id_comp _
  have h₃ : IsCartesian (CategoryTheory.Grothendieck.forget (presheafFunctor.{w} (Type w))) toOnePoint
      ψ := hψ ▸ h₂
  refine not_bijective_comp_pushforward B η fun Q ↦ ?_
  have h₄ := grothendieck_bijective_of_isCartesian (presheafFunctor.{w} (Type w)) toOnePoint
    (x := op B.obj) (y := op twoSheaf.{w}.obj) η.op (op Q)
  constructor
  · intro v v' hv
    exact Quiver.Hom.op_inj (h₄.1 (Quiver.Hom.unop_inj hv))
  · intro u
    obtain ⟨v, hv⟩ := h₄.2 u.op
    exact ⟨v.unop, congrArg Quiver.Hom.unop hv⟩

end Counterexample

end SGA.SGA1.ExposeVI
