/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import Mathlib.CategoryTheory.Comma.Over.Basic
import Mathlib.CategoryTheory.Elements
import SGA.SGA4.ExposeI.DiscreteFibrations
import SGA.SGA4.ExposeI.SliceKanExtension

/-!
# SGA 4, Exposé I, 6.5 (iii) and (iv): fibred categories with discrete fibres, as slices

Let `p : X → S` be a functor. Condition (i) of 6.5 is: `p` is fibred, faithful and conservative.

* (iii): for every object `a` of `X`, the functor `X/a → S/p(a)` is an equivalence, and it is
  surjective on objects. Then (i) holds if and only if (iii) holds **and** `p` is faithful
  (`isFibered_faithful_conservative_iff`). SGA leaves out "`p` is faithful". Without it the claim is
  false: take a group `G ≠ 1`, seen as a category with one object, and its functor to a point
  (`exists_sliceEquivalence_not_faithful`).
* (iv): there are a presheaf `F` on `S` and an equivalence over `S` from `X` to the category of the
  objects of `S` with a section of `F`. This is the same as (i)
  (`isFibered_faithful_conservative_iff_exists`).
-/

universe w v₁ v₂ u₁ u₂

open CategoryTheory Functor Opposite

namespace SGA.SGA4.ExposeI

variable {X : Type u₁} [Category.{v₁} X] {S : Type u₂} [Category.{v₂} S] (p : X ⥤ S)

/-- Condition (iii) of I.6.5: for every object `a` of `X`, the functor `X/a → S/p(a)` is an
equivalence, and it is surjective on objects. -/
def SliceEquivalence : Prop := ∀ a : X, (Over.post (X := a) p).IsEquivalence ∧
  Function.Surjective (Over.post (X := a) p).obj

variable {p}

/-- In a fibred category with discrete fibres, arrows can be divided. -/
theorem exists_fac_of_isFibered [p.IsFibered] [p.ReflectsIsomorphisms] {a b c : X} (g : a ⟶ c)
    (h : b ⟶ c) (u : p.obj a ⟶ p.obj b) (hu : u ≫ p.map h = p.map g) :
    ∃ χ : a ⟶ b, p.map χ = u ∧ χ ≫ h = g := by
  let φ := IsPreFibered.pullbackMap (p := p) (a := b) rfl u
  have hφ : p.IsCartesian u φ := inferInstance
  let ψ := IsPreFibered.pullbackMap (p := p) (a := c) rfl (p.map g)
  have hψ : p.IsCartesian (p.map g) ψ := inferInstance
  have hh : p.IsHomLift (p.map g) (φ ≫ h) := by
    rw [← hu]
    infer_instance
  obtain ⟨χ₁, hχ₁, -⟩ := IsCartesian.universal_property (p := p) (f := p.map g) (φ := ψ) g
  obtain ⟨χ₂, hχ₂, -⟩ := IsCartesian.universal_property (p := p) (f := p.map g) (φ := ψ) (φ ≫ h)
  have h₁ := hχ₁.1
  have h₂ := hχ₂.1
  have : IsIso (p.map χ₂) := by
    rw [IsHomLift.fac' p (𝟙 (p.obj a)) χ₂]
    infer_instance
  have : IsIso χ₂ := isIso_of_reflects_iso χ₂ p
  have : p.IsHomLift (𝟙 (p.obj a)) (inv χ₂) := IsHomLift.lift_id_inv_isIso p _ χ₂
  have h₃ : p.IsHomLift (𝟙 (p.obj a)) (χ₁ ≫ inv χ₂) := inferInstance
  have h₄ : p.IsHomLift u ((χ₁ ≫ inv χ₂) ≫ φ) := inferInstance
  refine ⟨(χ₁ ≫ inv χ₂) ≫ φ, (IsHomLift.eq_of_isHomLift p u _).symm, ?_⟩
  rw [Category.assoc, Category.assoc, ← hχ₂.2, IsIso.inv_hom_id_assoc, hχ₁.2]

/-- I.6.5, (i) ⇒ (iii). -/
theorem SliceEquivalence.of_isFibered [p.IsFibered] [p.Faithful] [p.ReflectsIsomorphisms] :
    SliceEquivalence p := by
  intro a
  have hs : Function.Surjective (Over.post (X := a) p).obj := by
    intro y
    obtain ⟨b, φ, hφ⟩ := IsPreFibered.exists_isCartesian p rfl y.hom
    have key : ∀ {R : S} (f : R ⟶ p.obj a), p.IsHomLift f φ →
        ∃ z, (Over.post (X := a) p).obj z = Over.mk f := by
      intro R f hf
      obtain rfl : p.obj b = R := IsHomLift.domain_eq p f φ
      refine ⟨Over.mk φ, ?_⟩
      rw [IsHomLift.eq_of_isHomLift p f φ]
      rfl
    exact key y.hom hφ.toIsHomLift
  refine ⟨{ faithful := ⟨fun {y z} f g hfg => ?_⟩
            full := ⟨fun {y z} f => ?_⟩
            essSurj := ⟨fun y => ?_⟩ }, hs⟩
  · exact Over.OverMorphism.ext (p.map_injective (congrArg (fun c => c.left) hfg))
  · obtain ⟨χ, hχ, hχ'⟩ := exists_fac_of_isFibered (p := p) y.hom z.hom f.left (Over.w f)
    exact ⟨Over.homMk χ hχ', Over.OverMorphism.ext hχ⟩
  · obtain ⟨z, rfl⟩ := hs y
    exact ⟨z, ⟨Iso.refl _⟩⟩

theorem SliceEquivalence.exists_fac (h : SliceEquivalence p) {a b c : X} (g : a ⟶ c)
    (k : b ⟶ c) (u : p.obj a ⟶ p.obj b) (hu : u ≫ p.map k = p.map g) :
    ∃ χ : a ⟶ b, p.map χ = u ∧ χ ≫ k = g := by
  have := (h c).1
  let f : (Over.post (X := c) p).obj (Over.mk g) ⟶ (Over.post (X := c) p).obj (Over.mk k) :=
    Over.homMk u hu
  obtain ⟨χ, hχ⟩ := (Over.post (X := c) p).map_surjective f
  exact ⟨χ.left, congrArg (fun d => d.left) hχ, Over.w χ⟩

theorem SliceEquivalence.isStronglyCartesian (h : SliceEquivalence p) [p.Faithful] {a b : X}
    (φ : a ⟶ b) : p.IsStronglyCartesian (p.map φ) φ where
  universal_property' {c} g ψ hψ := by
    have hu : g ≫ p.map φ = p.map ψ := IsHomLift.eq_of_isHomLift p (g ≫ p.map φ) ψ
    obtain ⟨χ, hχ, hχ'⟩ := h.exists_fac ψ φ g hu
    refine ⟨χ, ⟨?_, hχ'⟩, fun χ' hχ'' => p.map_injective ?_⟩
    · rw [← hχ]
      infer_instance
    · have := hχ''.1
      rw [hχ, ← IsHomLift.eq_of_isHomLift p g χ']

theorem SliceEquivalence.isFibered (h : SliceEquivalence p) [p.Faithful] : p.IsFibered := by
  refine IsFibered.of_exists_isStronglyCartesian fun a R f => ?_
  have key : ∀ y : Over (p.obj a), ∃ (b : X) (φ : b ⟶ a), p.IsStronglyCartesian y.hom φ := by
    intro y
    obtain ⟨z, rfl⟩ := (h a).2 y
    exact ⟨z.left, z.hom, h.isStronglyCartesian z.hom⟩
  exact key (Over.mk f)

theorem SliceEquivalence.reflectsIsomorphisms (h : SliceEquivalence p) :
    p.ReflectsIsomorphisms where
  reflects {a b} f hf := by
    have := (h b).1
    let g : Over.mk f ⟶ Over.mk (𝟙 b) := Over.homMk f
    have : IsIso ((Over.forget (p.obj b)).map ((Over.post (X := b) p).map g)) := hf
    have : IsIso ((Over.post (X := b) p).map g) :=
      isIso_of_reflects_iso _ (Over.forget _)
    have hg : IsIso g := isIso_of_reflects_iso g (Over.post (X := b) p)
    exact inferInstanceAs (IsIso ((Over.forget b).map g))

/-- I.6.5, (i) ⇔ (iii): a functor `p` is fibred, faithful and conservative if and only if it is
faithful and satisfies (iii). SGA does not say "faithful" in (iii), see
`exists_sliceEquivalence_not_faithful`. -/
theorem isFibered_faithful_conservative_iff :
    (p.IsFibered ∧ p.Faithful ∧ p.ReflectsIsomorphisms) ↔ p.Faithful ∧ SliceEquivalence p :=
  ⟨fun ⟨_, _, _⟩ => ⟨inferInstance, .of_isFibered⟩,
    fun ⟨_, h⟩ => ⟨h.isFibered, inferInstance, h.reflectsIsomorphisms⟩⟩

/-- I.6.5, (iii) ⇒ (i) is false as printed: the functor from the group with two elements to a point
satisfies (iii), and it is not faithful. -/
theorem exists_sliceEquivalence_not_faithful : ∃ (X S : Type) (_ : SmallCategory X)
    (_ : SmallCategory S) (p : X ⥤ S), SliceEquivalence p ∧ ¬ p.Faithful := by
  let u : SingleObj (ℤˣ) ⥤ Discrete PUnit.{1} :=
    (Functor.const (SingleObj (ℤˣ))).obj (Discrete.mk PUnit.unit)
  have hu : ¬ u.Faithful := fun h => by
    have h' : (1 : ℤˣ) = -1 :=
      u.map_injective (X := SingleObj.star (ℤˣ)) (Y := SingleObj.star (ℤˣ)) rfl
    exact absurd h' (by decide)
  refine ⟨SingleObj (ℤˣ), Discrete PUnit.{1}, inferInstance, inferInstance, u, fun a => ?_, hu⟩
  have hs : Function.Surjective (Over.post (X := a) u).obj := fun y => by
    refine ⟨Over.mk (𝟙 a), ?_⟩
    obtain ⟨⟨⟨⟩⟩, ⟨⟨⟩⟩, g⟩ := y
    exact congrArg Over.mk (Subsingleton.elim _ _)
  obtain ⟨h₁, h₂⟩ := fullyFaithfulOnSlices_singleObj (ℤˣ) a
  exact ⟨{ faithful := h₂, full := h₁, essSurj := ⟨fun y => by
    obtain ⟨z, rfl⟩ := hs y
    exact ⟨z, ⟨Iso.refl _⟩⟩⟩ }, hs⟩

section Presheaf

variable (p) [p.IsFibered] [p.Faithful] [p.ReflectsIsomorphisms]

/-- Two objects over `R` are isomorphic over `R` as soon as they have arrows to isomorphic objects,
over the same arrow of `S`. -/
theorem nonempty_iso_fiber {R T : S} (f : R ⟶ T) {a a' : p.Fiber R} {b b' : p.Fiber T}
    (e : b ≅ b') (φ : a.1 ⟶ b.1) (φ' : a'.1 ⟶ b'.1) (hφ : p.IsHomLift f φ)
    (hφ' : p.IsHomLift f φ') : Nonempty (a ≅ a') := by
  have he := e.hom.2
  let g : a.1 ⟶ b'.1 := φ ≫ e.hom.1
  have hg : p.IsHomLift f g := inferInstance
  have hg' : p.IsHomLift (p.map φ') φ' := inferInstance
  let u : p.obj a.1 ⟶ p.obj a'.1 := eqToHom (a.2.trans a'.2.symm)
  have hu : u ≫ p.map φ' = p.map g := by
    rw [IsHomLift.fac' p f φ', IsHomLift.fac' p f g]
    simp [u]
  obtain ⟨χ, hχ, -⟩ := exists_fac_of_isFibered (p := p) g φ' u hu
  have hl : p.IsHomLift (𝟙 R) χ := IsHomLift.of_fac' p _ _ a.2 a'.2 (by simp [hχ, u])
  let k : a ⟶ a' := ⟨χ, hl⟩
  have hk : IsIso k := ((faithful_and_reflectsIsomorphisms_iff p).1 ⟨inferInstance, inferInstance⟩
    R).1 k
  exact ⟨asIso k⟩

omit [p.Faithful] [p.ReflectsIsomorphisms] in
theorem isHomLift_pullbackMap {R T : S} (b : p.Fiber T) (f : R ⟶ T) :
    p.IsHomLift f (IsPreFibered.pullbackMap b.2 f) := inferInstance

/-- The presheaf of isomorphism classes of objects in the fibres. -/
noncomputable def fiberClasses : Sᵒᵖ ⥤ Type u₁ where
  obj R := Quotient (isIsomorphicSetoid (p.Fiber R.unop))
  map {T R} f := ↾Quotient.map
    (fun b => Fiber.mk (IsPreFibered.pullbackObj_proj b.2 f.unop)) fun b b' ⟨e⟩ =>
      nonempty_iso_fiber p f.unop e (IsPreFibered.pullbackMap b.2 f.unop)
        (IsPreFibered.pullbackMap b'.2 f.unop) (isHomLift_pullbackMap p b f.unop)
        (isHomLift_pullbackMap p b' f.unop)
  map_id T := by
    ext x
    obtain ⟨b, rfl⟩ := Quotient.exists_rep x
    exact Quotient.sound (nonempty_iso_fiber p (𝟙 T.unop) (Iso.refl b)
      (IsPreFibered.pullbackMap b.2 (𝟙 T.unop)) (𝟙 b.1)
      (isHomLift_pullbackMap p b (𝟙 T.unop)) (IsHomLift.id b.2))
  map_comp {T R Q} f g := by
    ext x
    obtain ⟨b, rfl⟩ := Quotient.exists_rep x
    have h₁ := isHomLift_pullbackMap p b f.unop
    have h₂ := isHomLift_pullbackMap p
      (Fiber.mk (IsPreFibered.pullbackObj_proj b.2 f.unop)) g.unop
    exact Quotient.sound (nonempty_iso_fiber p (g.unop ≫ f.unop) (Iso.refl b)
      (IsPreFibered.pullbackMap b.2 (g.unop ≫ f.unop))
      (IsPreFibered.pullbackMap (IsPreFibered.pullbackObj_proj b.2 f.unop) g.unop ≫
        IsPreFibered.pullbackMap b.2 f.unop) (isHomLift_pullbackMap p b (g.unop ≫ f.unop))
      (@IsHomLift.comp _ _ _ _ p _ _ _ _ _ _ g.unop f.unop _ _ h₂ h₁))

theorem fiberClasses_map_eq {R T : S} (f : R ⟶ T) {a : p.Fiber R} {b : p.Fiber T}
    (φ : a.1 ⟶ b.1) (hφ : p.IsHomLift f φ) :
    (fiberClasses p).map f.op (Quotient.mk _ b) = Quotient.mk _ a :=
  Quotient.sound (nonempty_iso_fiber p f (Iso.refl b) (IsPreFibered.pullbackMap b.2 f) φ
    (isHomLift_pullbackMap p b f) hφ)

/-- The functor from `X` to the category of the objects of `S` with a section of `fiberClasses`. -/
noncomputable def toFiberClasses : X ⥤ (fiberClasses p).Elementsᵒᵖ where
  obj a := op ⟨op (p.obj a), Quotient.mk _ (Fiber.mk rfl)⟩
  map φ := Quiver.Hom.op ⟨(p.map φ).op, fiberClasses_map_eq p (p.map φ)
    (a := Fiber.mk rfl) (b := Fiber.mk rfl) φ (IsHomLift.map p φ)⟩
  map_id a := Quiver.Hom.unop_inj (Subtype.ext (congrArg Quiver.Hom.op (p.map_id a)))
  map_comp f g := Quiver.Hom.unop_inj (Subtype.ext (congrArg Quiver.Hom.op (p.map_comp f g)))

instance : (toFiberClasses p).Faithful where
  map_injective h := p.map_injective
    (congrArg ((CategoryOfElements.π (fiberClasses p)).leftOp.map) h)

instance : (toFiberClasses p).Full where
  map_surjective {a b} g := by
    let u : p.obj a ⟶ p.obj b := g.unop.1.unop
    let φ : IsPreFibered.pullbackObj (p := p) (a := b) rfl u ⟶ b :=
      IsPreFibered.pullbackMap (p := p) (a := b) rfl u
    have hφ : p.IsHomLift u φ := isHomLift_pullbackMap p (Fiber.mk rfl) u
    have h : Quotient.mk (isIsomorphicSetoid _) (Fiber.mk (p := p)
        (IsPreFibered.pullbackObj_proj (p := p) (a := b) rfl u)) =
        Quotient.mk _ (Fiber.mk (p := p) (a := a) rfl) :=
      (fiberClasses_map_eq p u (a := Fiber.mk (IsPreFibered.pullbackObj_proj rfl u))
        (b := Fiber.mk rfl) φ hφ).symm.trans g.unop.2
    obtain ⟨e⟩ := Quotient.exact h
    let χ : a ⟶ IsPreFibered.pullbackObj (p := p) (a := b) rfl u := e.inv.1
    have he : p.IsHomLift (𝟙 (p.obj a)) χ := e.inv.2
    have hl : p.IsHomLift u (χ ≫ φ) := inferInstance
    refine ⟨χ ≫ φ, Quiver.Hom.unop_inj (Subtype.ext (Quiver.Hom.unop_inj ?_))⟩
    exact (IsHomLift.eq_of_isHomLift p u (χ ≫ φ)).symm

theorem toFiberClasses_surjective : Function.Surjective (toFiberClasses p).obj := by
  intro z
  obtain ⟨b, hb⟩ := Quotient.exists_rep z.unop.2
  have key : ∀ (R : S) (b : p.Fiber R), (toFiberClasses p).obj b.1 =
      op ⟨op R, Quotient.mk (isIsomorphicSetoid (p.Fiber R)) b⟩ := by
    rintro R ⟨b, rfl⟩
    rfl
  refine ⟨b.1, (key _ b).trans ?_⟩
  refine congrArg op ?_
  exact congrArg (Sigma.mk z.unop.1) hb

end Presheaf

/-- I.6.5, (iv) ⇒ (iii), and `p` is faithful. -/
theorem faithful_and_sliceEquivalence_of_elements (F : Sᵒᵖ ⥤ Type w) (G : X ⥤ F.Elementsᵒᵖ)
    [G.Full] [G.Faithful] (hG : Function.Surjective G.obj) :
    (G ⋙ (CategoryOfElements.π F).leftOp).Faithful ∧
      SliceEquivalence (G ⋙ (CategoryOfElements.π F).leftOp) := by
  have hπ : (CategoryOfElements.π F).leftOp.Faithful := inferInstance
  refine ⟨inferInstance, fun a => ?_⟩
  have hs : Function.Surjective (Over.post (X := a) (G ⋙ (CategoryOfElements.π F).leftOp)).obj := by
    intro y
    let z : F.Elementsᵒᵖ := op ⟨op y.left, F.map (Quiver.Hom.op y.hom) (G.obj a).unop.2⟩
    let q : z ⟶ G.obj a := Quiver.Hom.op ⟨Quiver.Hom.op y.hom, rfl⟩
    obtain ⟨b, hb⟩ := hG z
    have key : ∀ (z : F.Elementsᵒᵖ) (q : z ⟶ G.obj a), G.obj b = z →
        ∃ φ : b ⟶ a, (Over.post (X := a) (G ⋙ (CategoryOfElements.π F).leftOp)).obj (Over.mk φ) =
          Over.mk ((CategoryOfElements.π F).leftOp.map q) := by
      rintro _ q rfl
      obtain ⟨φ, rfl⟩ := G.map_surjective q
      exact ⟨φ, rfl⟩
    obtain ⟨φ, hφ⟩ := key z q hb
    exact ⟨Over.mk φ, hφ⟩
  refine ⟨{ faithful := ⟨fun {y z} f g hfg => ?_⟩
            full := ⟨fun {y z} f => ?_⟩
            essSurj := ⟨fun y => ?_⟩ }, hs⟩
  · exact Over.OverMorphism.ext ((G ⋙ (CategoryOfElements.π F).leftOp).map_injective
      (congrArg (fun c => c.left) hfg))
  · have hw := Over.w f
    let k : G.obj y.left ⟶ G.obj z.left := Quiver.Hom.op ⟨Quiver.Hom.op f.left, by
      have h₁ := (G.map z.hom).unop.2
      have h₂ := (G.map y.hom).unop.2
      rw [← h₁, ← h₂, ← ConcreteCategory.comp_apply, ← F.map_comp]
      exact congrArg (fun t => F.map t _) (congrArg Quiver.Hom.op hw)⟩
    obtain ⟨χ, hχ⟩ := G.map_surjective k
    have hχ' : χ ≫ z.hom = y.hom := by
      refine (G ⋙ (CategoryOfElements.π F).leftOp).map_injective ?_
      rw [Functor.map_comp]
      refine Eq.trans ?_ hw
      exact congrArg (fun t => (CategoryOfElements.π F).leftOp.map t ≫ _) hχ
    exact ⟨Over.homMk χ hχ', Over.OverMorphism.ext
      (congrArg (fun t => (CategoryOfElements.π F).leftOp.map t) hχ)⟩
  · obtain ⟨z, rfl⟩ := hs y
    exact ⟨z, ⟨Iso.refl _⟩⟩

/-- I.6.5, (i) ⇔ (iv): a functor `p : X → S` is fibred, faithful and conservative if and only if
there are a presheaf `F` on `S` and a functor `G` over `S` from `X` to the category `S/F` of the
objects of `S` with a section of `F`, which is fully faithful and surjective on objects. The fibres
of `S/F` are sets, so this is the same as SGA's "equivalence over `S`". The sets `F(R)` are in the
universe of the objects of `X`. -/
theorem isFibered_faithful_conservative_iff_exists :
    (p.IsFibered ∧ p.Faithful ∧ p.ReflectsIsomorphisms) ↔
      ∃ (F : Sᵒᵖ ⥤ Type u₁) (G : X ⥤ F.Elementsᵒᵖ), G.Full ∧ G.Faithful ∧
        Function.Surjective G.obj ∧ G ⋙ (CategoryOfElements.π F).leftOp = p := by
  constructor
  · rintro ⟨_, _, _⟩
    exact ⟨fiberClasses p, toFiberClasses p, inferInstance, inferInstance,
      toFiberClasses_surjective p, rfl⟩
  · rintro ⟨F, G, _, _, hG, rfl⟩
    exact isFibered_faithful_conservative_iff.2 (faithful_and_sliceEquivalence_of_elements F G hG)

end SGA.SGA4.ExposeI
