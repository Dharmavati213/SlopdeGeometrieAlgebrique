/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import Mathlib.CategoryTheory.Subobject.Basic
import SGA.SGA3.ExposeIV.UniversalEffectiveEpimorphisms

/-!
# SGA 3, Exposé IV, 2.2–2.5: descent morphisms

Let `f : S' ⟶ S` be a morphism of an arbitrary category.

* 2.2: `f` is a descent morphism if the morphisms `X ⟶ Y` over `S` are the same as the morphisms `X' ⟶ Y'`
  over `S'` that are compatible with the gluing data.
* 2.3: universal effective epimorphisms are descent morphisms; the converse if `S` has products with all objects.
* 2.4: isomorphisms, monomorphisms and inclusions of subobjects can be checked after base change by `f`.
* 2.5: a criterion for monomorphisms.

"Compatible with the gluing data" is written with points: let `a`, `b` be two points of `X' = X ×_S S'` with the
same component in `X`. Then the images of `a` and `b` in `Y' = Y ×_S S'` have the same component in `Y`. This says
that the two base changes of `X' ⟶ Y'` to `S' ×_S S'` are equal, and `S' ×_S S'` need not exist.
-/

universe v u

open CategoryTheory Limits

namespace SGA.SGA3.ExposeIV

variable {C : Type u} [Category.{v} C]

/-- A morphism `e : X' ⟶ Z` does not change if one changes the second component of a point of `X' = X ×_S S'`. -/
def IsCompatibleWithGluing {X' X Z : C} (x : X' ⟶ X) (e : X' ⟶ Z) : Prop :=
  ∀ ⦃T : C⦄ (a b : T ⟶ X'), a ≫ x = b ≫ x → a ≫ e = b ≫ e

/-- IV.2.2: descent morphisms, as morphisms for which the diagrams (x) of SGA are exact. -/
structure IsDescentMorphism {S' S : C} (f : S' ⟶ S) : Prop where
  quarrable : Quarrable f
  existsUnique : ∀ ⦃X Y : Over S⦄ ⦃X' Y' : C⦄ ⦃x : X' ⟶ X.left⦄ ⦃x' : X' ⟶ S'⦄ ⦃y : Y' ⟶ Y.left⦄
    ⦃y' : Y' ⟶ S'⦄, IsPullback x x' X.hom f → IsPullback y y' Y.hom f → ∀ φ : X' ⟶ Y', φ ≫ y' = x' →
    IsCompatibleWithGluing x (φ ≫ y) → ∃! ψ : X ⟶ Y, x ≫ ψ.left = φ ≫ y

section

variable {S' S : C} {f : S' ⟶ S}

/-- The exactness of the diagram (xx) in IV.2.2. -/
theorem IsDescentMorphism.existsUnique_desc (hf : IsDescentMorphism f) {X Y : Over S} {X' : C} {x : X' ⟶ X.left}
    {x' : X' ⟶ S'} (hX : IsPullback x x' X.hom f) (e : X' ⟶ Y.left) (he : e ≫ Y.hom = x ≫ X.hom)
    (hc : IsCompatibleWithGluing x e) : ∃! ψ : X ⟶ Y, x ≫ ψ.left = e := by
  have := hf.quarrable Y.hom
  have hY := IsPullback.of_hasPullback Y.hom f
  have := hf.existsUnique hX hY (hY.lift e x' (he.trans hX.w)) (hY.lift_snd _ _ _)
    (by rwa [hY.lift_fst])
  rwa [hY.lift_fst] at this

/-- A descent morphism, from the exactness of the diagrams (xx). -/
theorem IsDescentMorphism.of_existsUnique (hf : Quarrable f)
    (h : ∀ ⦃X Y : Over S⦄ ⦃X' : C⦄ ⦃x : X' ⟶ X.left⦄ ⦃x' : X' ⟶ S'⦄, IsPullback x x' X.hom f →
      ∀ e : X' ⟶ Y.left, e ≫ Y.hom = x ≫ X.hom → IsCompatibleWithGluing x e → ∃! ψ : X ⟶ Y, x ≫ ψ.left = e) :
    IsDescentMorphism f where
  quarrable := hf
  existsUnique X Y X' Y' x x' y y' hX hY φ hφ hc :=
    h hX (φ ≫ y) (by rw [Category.assoc, hY.w, reassoc_of% hφ, hX.w]) hc

/-- IV.2.3, first half: a universal effective epimorphism is a descent morphism. -/
theorem IsUniversalEffectiveEpi.isDescentMorphism (hf : IsUniversalEffectiveEpi f) : IsDescentMorphism f := by
  refine .of_existsUnique hf.quarrable fun X Y X' x x' hX e he hc ↦ ?_
  have := hf.effectiveEpi hX.flip
  have hd : x ≫ EffectiveEpi.desc x e (fun a b ↦ hc a b) = e := EffectiveEpi.fac _ _ _
  refine ⟨Over.homMk (EffectiveEpi.desc x e fun a b ↦ hc a b) ?_, hd, fun ψ hψ ↦ ?_⟩
  · rw [← cancel_epi x, reassoc_of% hd, he]
  · ext
    rw [← cancel_epi x]
    exact hψ.trans hd.symm

/-- IV.2.3, second half: if `S` has products with all objects, a descent morphism to `S` is a universal effective
epimorphism. -/
theorem IsDescentMorphism.isUniversalEffectiveEpi (hf : IsDescentMorphism f)
    (hS : ∀ Z : C, HasBinaryProduct S Z) : IsUniversalEffectiveEpi f where
  quarrable := hf.quarrable
  effectiveEpi X' X x' q x hp := by
    refine effectiveEpi_of_existsUnique _ fun Z e he ↦ ?_
    have := hS Z
    obtain ⟨e', he'⟩ := exists_toProd (prodIsProd S Z) (W := Over.mk (x ≫ q)) e
    obtain ⟨ψ, hψ, huniq⟩ := hf.existsUnique_desc (X := Over.mk q) (Y := Over.mk prod.fst) hp.flip e'.left
      (Over.w e') (fun T a b hab ↦ BinaryFan.IsLimit.hom_ext (prodIsProd S Z)
        (by
          have h₁ : e'.left ≫ prod.fst = x ≫ q := Over.w e'
          change (a ≫ e'.left) ≫ prod.fst = (b ≫ e'.left) ≫ prod.fst
          rw [Category.assoc, Category.assoc, h₁]
          exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ q) hab).trans (Category.assoc _ _ _)))
        (by
          change (a ≫ e'.left) ≫ prod.snd = (b ≫ e'.left) ≫ prod.snd
          have h₂ : e'.left ≫ prod.snd = e := he'
          rw [Category.assoc, Category.assoc, h₂]
          exact he a b hab))
    refine ⟨ψ.left ≫ prod.snd, ?_, fun m hm ↦ ?_⟩
    · have h₂ : e'.left ≫ prod.snd = e := he'
      change x ≫ ψ.left ≫ prod.snd = e
      rw [← h₂, ← hψ]
      exact (Category.assoc _ _ _).symm
    · obtain ⟨m', hm'⟩ := exists_toProd (prodIsProd S Z) (W := Over.mk q) m
      have : m' = ψ := huniq m' (by
        refine BinaryFan.IsLimit.hom_ext (prodIsProd S Z) ?_ ?_
        · have h₁ : e'.left ≫ prod.fst = x ≫ q := Over.w e'
          have h₂ : m'.left ≫ prod.fst = q := Over.w m'
          change (x ≫ m'.left) ≫ prod.fst = e'.left ≫ prod.fst
          rw [h₁, Category.assoc, h₂]
        · have h₂ : e'.left ≫ prod.snd = e := he'
          have h₃ : m'.left ≫ prod.snd = m := hm'
          change (x ≫ m'.left) ≫ prod.snd = e'.left ≫ prod.snd
          rw [h₂, Category.assoc, h₃]
          exact hm)
      rw [← this]
      exact hm'.symm

/-- IV.2.3: if `S` has products with all objects, descent morphisms are the universal effective epimorphisms. -/
theorem isDescentMorphism_iff (hS : ∀ Z : C, HasBinaryProduct S Z) :
    IsDescentMorphism f ↔ IsUniversalEffectiveEpi f :=
  ⟨fun h ↦ h.isUniversalEffectiveEpi hS, fun h ↦ h.isDescentMorphism⟩

variable {X Y : Over S} {X' Y' : C} {x : X' ⟶ X.left} {x' : X' ⟶ S'} {y : Y' ⟶ Y.left} {y' : Y' ⟶ S'}

/-- IV.2.4 a), for monomorphisms: let `u'` be the base change of `u : X ⟶ Y` by a descent morphism. Then `u` is a
monomorphism iff `u'` is one. -/
theorem IsDescentMorphism.mono_iff (hf : IsDescentMorphism f) (hX : IsPullback x x' X.hom f)
    (hY : IsPullback y y' Y.hom f) (u : X ⟶ Y) (u' : X' ⟶ Y') (h₁ : u' ≫ y = x ≫ u.left) (h₂ : u' ≫ y' = x') :
    Mono u ↔ Mono u' := by
  constructor
  · refine fun hu ↦ ⟨fun {T} a b hab ↦ ?_⟩
    have e₂ : a ≫ x' = b ≫ x' := by rw [← h₂, reassoc_of% hab]
    refine hX.hom_ext ?_ e₂
    let a' : Over.mk (a ≫ x ≫ X.hom) ⟶ X := Over.homMk (a ≫ x) (Category.assoc _ _ _)
    let b' : Over.mk (a ≫ x ≫ X.hom) ⟶ X := Over.homMk (b ≫ x) (by
      change (b ≫ x) ≫ X.hom = a ≫ x ≫ X.hom
      rw [Category.assoc, hX.w, reassoc_of% e₂])
    have : a' ≫ u = b' ≫ u := by
      ext
      change (a ≫ x) ≫ u.left = (b ≫ x) ≫ u.left
      rw [Category.assoc, Category.assoc, ← h₁, reassoc_of% hab]
    rw [cancel_mono] at this
    exact congrArg Over.Hom.left this
  · refine fun hu' ↦ ⟨fun {T} a b hab ↦ ?_⟩
    have := hf.quarrable T.hom
    have hT := IsPullback.of_hasPullback T.hom f
    have hwa : (pullback.fst T.hom f ≫ a.left) ≫ X.hom = pullback.snd T.hom f ≫ f := by
      rw [Category.assoc, Over.w a, hT.w]
    have hwb : (pullback.fst T.hom f ≫ b.left) ≫ X.hom = pullback.snd T.hom f ≫ f := by
      rw [Category.assoc, Over.w b, hT.w]
    have key : hX.lift _ _ hwa = hX.lift _ _ hwb := by
      rw [← cancel_mono u']
      refine hY.hom_ext ?_ ?_
      · rw [Category.assoc, Category.assoc, h₁, hX.lift_fst_assoc, hX.lift_fst_assoc, Category.assoc,
          Category.assoc, ← Over.comp_left, ← Over.comp_left, hab]
      · rw [Category.assoc, Category.assoc, h₂, hX.lift_snd, hX.lift_snd]
    have hfst := congrArg (· ≫ x) key
    simp only [hX.lift_fst] at hfst
    exact (hf.existsUnique_desc hT (pullback.fst T.hom f ≫ a.left) (by rw [Category.assoc, Over.w a])
      (fun _ c d hcd ↦ by rw [reassoc_of% hcd])).unique rfl hfst.symm

/-- IV.2.4 a), for isomorphisms. -/
theorem IsDescentMorphism.isIso_iff (hf : IsDescentMorphism f) (hX : IsPullback x x' X.hom f)
    (hY : IsPullback y y' Y.hom f) (u : X ⟶ Y) (u' : X' ⟶ Y') (h₁ : u' ≫ y = x ≫ u.left) (h₂ : u' ≫ y' = x') :
    IsIso u ↔ IsIso u' := by
  constructor
  · intro hu
    have hw : (y ≫ (inv u).left) ≫ X.hom = y' ≫ f := by rw [Category.assoc, Over.w (inv u), hY.w]
    refine ⟨hX.lift _ _ hw, hX.hom_ext ?_ ?_, hY.hom_ext ?_ ?_⟩
    · rw [Category.assoc, hX.lift_fst, ← Category.assoc, h₁, Category.assoc, ← Over.comp_left, IsIso.hom_inv_id,
        Over.id_left, Category.comp_id, Category.id_comp]
    · rw [Category.assoc, hX.lift_snd, h₂, Category.id_comp]
    · rw [Category.assoc, h₁, hX.lift_fst_assoc, Category.assoc, ← Over.comp_left, IsIso.inv_hom_id,
        Over.id_left, Category.comp_id, Category.id_comp]
    · rw [Category.assoc, h₂, hX.lift_snd, Category.id_comp]
  · intro hu'
    have hmono : Mono u := (hf.mono_iff hX hY u u' h₁ h₂).mpr inferInstance
    have hx : (inv u' ≫ x) ≫ u.left = y := by rw [Category.assoc, ← h₁, IsIso.inv_hom_id_assoc]
    have hx' : inv u' ≫ x' = y' := by rw [IsIso.inv_comp_eq, h₂]
    have hw : (inv u' ≫ x) ≫ X.hom = y ≫ Y.hom := by rw [← Over.w u, ← Category.assoc, hx]
    obtain ⟨ψ, hψ, -⟩ := hf.existsUnique_desc hY (inv u' ≫ x) hw (fun T a b hab ↦ by
      let a' : Over.mk ((a ≫ inv u' ≫ x) ≫ X.hom) ⟶ X := Over.homMk (a ≫ inv u' ≫ x) rfl
      let b' : Over.mk ((a ≫ inv u' ≫ x) ≫ X.hom) ⟶ X := Over.homMk (b ≫ inv u' ≫ x) (by
        change (b ≫ inv u' ≫ x) ≫ X.hom = (a ≫ inv u' ≫ x) ≫ X.hom
        rw [Category.assoc, hw, Category.assoc, hw, reassoc_of% hab])
      have : a' ≫ u = b' ≫ u := by
        ext
        change (a ≫ inv u' ≫ x) ≫ u.left = (b ≫ inv u' ≫ x) ≫ u.left
        rw [Category.assoc, hx, Category.assoc, hx, hab]
      rw [cancel_mono] at this
      exact congrArg Over.Hom.left this)
    have hinv : ψ ≫ u = 𝟙 Y := by
      refine (hf.existsUnique_desc hY y rfl (fun _ _ _ h ↦ h)).unique ?_ ?_
      · change y ≫ ψ.left ≫ u.left = y
        rw [reassoc_of% hψ, ← h₁, IsIso.inv_hom_id_assoc]
      · exact Category.comp_id _
    refine ⟨ψ, ?_, hinv⟩
    rw [← cancel_mono u, Category.assoc, hinv, Category.comp_id, Category.id_comp]

/-- IV.2.4 b) and the text after it: let `Y` be a subobject of `S`. If `X' ⟶ S'` factors through `Y'`, then
`X ⟶ S` factors through `Y`. -/
theorem IsDescentMorphism.nonempty_hom_iff (hf : IsDescentMorphism f) (hX : IsPullback x x' X.hom f)
    (hY : IsPullback y y' Y.hom f) [Mono Y.hom] :
    Nonempty (X ⟶ Y) ↔ ∃ φ : X' ⟶ Y', φ ≫ y' = x' := by
  constructor
  · rintro ⟨u⟩
    exact ⟨hY.lift (x ≫ u.left) x' (by rw [Category.assoc, Over.w u, hX.w]), hY.lift_snd _ _ _⟩
  · rintro ⟨φ, hφ⟩
    have hw : (φ ≫ y) ≫ Y.hom = x ≫ X.hom := by rw [Category.assoc, hY.w, reassoc_of% hφ, hX.w]
    obtain ⟨ψ, -, -⟩ := hf.existsUnique_desc hX (φ ≫ y) hw (fun T a b hab ↦ by
      rw [← cancel_mono Y.hom, Category.assoc, hw, Category.assoc, hw, reassoc_of% hab])
    exact ⟨ψ⟩

end

/-- IV.2.4 b), as printed, for the order on subobjects: `X ≤ Y` and `X = Y` can be checked over `S'`. -/
theorem IsDescentMorphism.subobject_le_iff [HasPullbacks C] {S' S : C} {f : S' ⟶ S} (hf : IsDescentMorphism f)
    (X Y : Subobject S) :
    (X ≤ Y ↔ (Subobject.pullback f).obj X ≤ (Subobject.pullback f).obj Y) ∧
      (X = Y ↔ (Subobject.pullback f).obj X = (Subobject.pullback f).obj Y) := by
  have key (X Y : Subobject S) (h : (Subobject.pullback f).obj X ≤ (Subobject.pullback f).obj Y) : X ≤ Y := by
    have : Mono (Over.mk Y.arrow).hom := inferInstanceAs (Mono Y.arrow)
    obtain ⟨ψ⟩ := (hf.nonempty_hom_iff (X := Over.mk X.arrow) (Y := Over.mk Y.arrow)
      (Subobject.isPullback f X) (Subobject.isPullback f Y)).mpr ⟨Subobject.ofLE _ _ h, Subobject.ofLE_arrow h⟩
    exact Subobject.le_of_comm ψ.left (Over.w ψ)
  refine ⟨⟨fun h ↦ (Subobject.pullback f).monotone h, key X Y⟩, ⟨fun h ↦ by rw [h], fun h ↦ ?_⟩⟩
  exact le_antisymm (key X Y h.le) (key Y X h.ge)

/-- IV.2.5: let `f : S' ⟶ S` be a universal epimorphism and `g : S ⟶ T` such that `S' ×_S S'` is also the fibre
product of `S'` with itself over `T`. Then `g` is a monomorphism. SGA asks that `f` is a universal effective
epimorphism, and that `S ×_T S` exists. -/
theorem mono_of_isKernelPair {S' S T : C} {f : S' ⟶ S} (hf : IsUniversalEpi f) (g : S ⟶ T)
    (h : ∀ ⦃Z : C⦄ (a b : Z ⟶ S'), a ≫ f ≫ g = b ≫ f ≫ g → a ≫ f = b ≫ f) : Mono g := by
  refine ⟨fun {Z} a b hab ↦ ?_⟩
  have := hf.quarrable a
  have h₁ : IsPullback (pullback.snd a f) (pullback.fst a f) f a := (IsPullback.of_hasPullback a f).flip
  have := hf.quarrable (pullback.fst a f ≫ b)
  have h₂ : IsPullback (pullback.snd (pullback.fst a f ≫ b) f) (pullback.fst (pullback.fst a f ≫ b) f) f
    (pullback.fst a f ≫ b) := (IsPullback.of_hasPullback _ f).flip
  have := hf.epi h₁
  have := hf.epi h₂
  rw [← cancel_epi (pullback.fst a f), ← cancel_epi (pullback.fst (pullback.fst a f ≫ b) f)]
  rw [← h₁.w, ← h₂.w, ← Category.assoc]
  refine h _ _ ?_
  rw [Category.assoc, reassoc_of% h₁.w, reassoc_of% h₂.w, hab]

end SGA.SGA3.ExposeIV
