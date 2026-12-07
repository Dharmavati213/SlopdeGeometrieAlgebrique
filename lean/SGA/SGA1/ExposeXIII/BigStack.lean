/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import Mathlib.AlgebraicGeometry.Morphisms.Etale
import StacksCore.CategoryTheory.FiberedInGroupoids

/-!
# SGA 1, Exposé XIII, 1.1: cohomological properness for stacks

SGA takes a stack `F` on the étale site of `X` and extends it to a stack `𝓕` on the category of all `X`-schemes (end of XIII 0).
The inverse image of `F` by `X' ⟶ X` is the part of `𝓕` over the schemes that are étale over `X'`.

Here a stack is given by `𝓕`. So let `p : 𝓕 ⥤ Over X` be a category fibred in groupoids, and `s : X ⟶ S`. The condition that `𝓕`
comes from the étale site of `X`, for the base changes of `S`, has three parts:

* `IsFaithfulUnder s p`: two arrows between objects over étale `X`-schemes that become equal over an étale `X'`-scheme are equal near
  it, for every base change `X'` of `X`;
* `IsFullUnder s p`: an arrow over an étale `X'`-scheme between two such objects comes locally from an étale `X`-scheme;
* `IsEssSurjUnder s p`: an object over an étale `X'`-scheme comes locally from an étale `X`-scheme.

The direct image of `𝓕` by `f : X ⟶ Y` is `Pushforward f p`: its objects over `V ⟶ Y` are the objects of `𝓕` over `X ×_Y V`.

* `IsCohomologicallyProperStackLENegOne`, `…LEZero`, `…LEOne`: XIII 1.1.
* `isCohomologicallyProperStackLEOne_comp_iff`: XIII 1.6 in dimension `≤ 1`.

No descent is needed for these definitions and for 1.6.
-/

universe w₂ v₂ w v u

open CategoryTheory Limits AlgebraicGeometry

-- See the comment in `SGA.Foundations.Etale.Functoriality`.
set_option backward.isDefEq.respectTransparency false

namespace SGA.SGA1.ExposeXIII.BigStack

variable {X Y Z S : Scheme.{u}} {𝓕 : Type w} [Category.{v} 𝓕]

section Local

variable (p : 𝓕 ⥤ Over X)

/-- A property of the arrows to `t` holds étale locally on the base of `t`. -/
def EtaleLocally (t : 𝓕) (P : ∀ s : 𝓕, (s ⟶ t) → Prop) : Prop :=
  ∀ y : (p.obj t).left, ∃ (s : 𝓕) (ρ : s ⟶ t), Etale (p.map ρ).left ∧ y ∈ Set.range (p.map ρ).left ∧ P s ρ

variable {p}

lemma EtaleLocally.mono {t : 𝓕} {P Q : ∀ s : 𝓕, (s ⟶ t) → Prop} (h : EtaleLocally p t P)
    (hPQ : ∀ s ρ, P s ρ → Q s ρ) : EtaleLocally p t Q := fun y ↦ by
  obtain ⟨s, ρ, h₁, h₂, h₃⟩ := h y
  exact ⟨s, ρ, h₁, h₂, hPQ s ρ h₃⟩

lemma etaleLocally_of_self {t : 𝓕} {P : ∀ s : 𝓕, (s ⟶ t) → Prop} (h : P t (𝟙 t)) : EtaleLocally p t P := fun y ↦
  ⟨t, 𝟙 t, by rw [p.map_id]; exact (inferInstance : Etale (𝟙 (p.obj t).left)), ⟨y, by rw [p.map_id]; rfl⟩, h⟩

/-- A property that holds locally on a covering holds locally. -/
lemma EtaleLocally.trans {t : 𝓕} {P Q : ∀ s : 𝓕, (s ⟶ t) → Prop} (h : EtaleLocally p t P)
    (hPQ : ∀ s ρ, Etale (p.map ρ).left → P s ρ → EtaleLocally p s fun s' ρ' ↦ Q s' (ρ' ≫ ρ)) : EtaleLocally p t Q := fun y ↦ by
  obtain ⟨s, ρ, h₁, ⟨y', rfl⟩, h₃⟩ := h y
  obtain ⟨s', ρ', h₁', ⟨y'', rfl⟩, h₃'⟩ := hPQ s ρ h₁ h₃ y'
  refine ⟨s', ρ' ≫ ρ, ?_, ⟨y'', ?_⟩, h₃'⟩
  · rw [p.map_comp, Over.comp_left]
    infer_instance
  · rw [p.map_comp, Over.comp_left, Scheme.Hom.comp_apply]

/-- Every morphism to the base of an object lifts. -/
lemma exists_lift (hp : p.IsFiberedInGroupoids) {x : 𝓕} {V : Over X} (f : V ⟶ p.obj x) :
    ∃ (y : 𝓕) (e : p.obj y ≅ V) (φ : y ⟶ x), p.map φ = e.hom ≫ f := by
  obtain ⟨y, φ, h⟩ := hp.exists_lift f x rfl
  exact ⟨y, eqToIso (IsHomLift.domain_eq p f φ), φ, by simpa using IsHomLift.fac' p f φ⟩

/-- A property that holds locally on `t` holds locally on every `s ⟶ t`. -/
lemma EtaleLocally.pullback (hp : p.IsFiberedInGroupoids) {t s : 𝓕} {P : ∀ s : 𝓕, (s ⟶ t) → Prop} (h : EtaleLocally p t P) (τ : s ⟶ t) :
    EtaleLocally p s fun s' σ ↦ ∃ (t' : 𝓕) (ρ : t' ⟶ t) (ω : s' ⟶ t'), P t' ρ ∧ ω ≫ ρ = σ ≫ τ := fun y ↦ by
  obtain ⟨t', ρ, h₁, ⟨y', hy'⟩, h₃⟩ := h ((p.map τ).left y)
  let W : Over X := Over.mk (pullback.fst (p.map τ).left (p.map ρ).left ≫ (p.obj s).hom)
  let a : W ⟶ p.obj s := Over.homMk (pullback.fst (p.map τ).left (p.map ρ).left) rfl
  let b : W ⟶ p.obj t' := Over.homMk (pullback.snd (p.map τ).left (p.map ρ).left) (by
    change _ ≫ (p.obj t').hom = pullback.fst _ _ ≫ (p.obj s).hom
    rw [← Over.w (p.map ρ), ← pullback.condition_assoc, Over.w])
  have hab : a ≫ p.map τ = b ≫ p.map ρ := Over.OverMorphism.ext pullback.condition
  obtain ⟨s', e, σ, hσ⟩ := exists_lift hp a
  obtain ⟨ω, ⟨-, hω⟩, -⟩ := hp.unique_lift ρ (σ ≫ τ) (e.hom ≫ b) (by rw [p.map_comp, hσ, Category.assoc, Category.assoc, hab])
  obtain ⟨z, hz, -⟩ := Scheme.Pullback.exists_preimage_pullback (f := (p.map τ).left) (g := (p.map ρ).left) y y' hy'.symm
  have he : IsIso e.hom.left := inferInstanceAs (IsIso ((Over.forget X).map e.hom))
  have hσ' : (p.map σ).left = e.hom.left ≫ pullback.fst (p.map τ).left (p.map ρ).left := by rw [hσ]; rfl
  refine ⟨s', σ, ?_, ⟨e.inv.left z, ?_⟩, t', ρ, ω, h₃, hω⟩
  · rw [hσ']
    infer_instance
  · rw [hσ', Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply e.inv.left, ← Over.comp_left, e.inv_hom_id]
    exact hz

end Local

section BaseChange

lemma left_hom_inv_apply {T T' : Over X} (i : T ≅ T') (y : T'.left) : i.hom.left (i.inv.left y) = y := by
  rw [← Scheme.Hom.comp_apply, ← Over.comp_left, i.inv_hom_id]
  rfl

/-- `T` is étale over a base change `X ×_S S'` of `X`. -/
def EtaleOverBaseChange (s : X ⟶ S) (T : Over X) : Prop :=
  ∃ (S' X' : Scheme.{u}) (t : S' ⟶ S) (h : X' ⟶ X) (s' : X' ⟶ S') (e : T.left ⟶ X'), IsPullback h s' s t ∧ Etale e ∧ e ≫ h = T.hom

lemma EtaleOverBaseChange.of_etale {s : X ⟶ S} {T T' : Over X} (h : EtaleOverBaseChange s T) (a : T' ⟶ T) [Etale a.left] :
    EtaleOverBaseChange s T' := by
  obtain ⟨S', X', t, h, s', e, hsq, he, hT⟩ := h
  exact ⟨S', X', t, h, s', a.left ≫ e, hsq, inferInstance, by rw [Category.assoc, hT, Over.w]⟩

lemma etaleOverBaseChange_self (s : X ⟶ S) (T : Over X) [Etale T.hom] : EtaleOverBaseChange s T :=
  ⟨S, X, 𝟙 S, 𝟙 X, s, T.hom, IsPullback.of_horiz_isIso ⟨by simp⟩, inferInstance, Category.comp_id _⟩

variable (s : X ⟶ S) (p : 𝓕 ⥤ Over X)

/-- The functor `F' ⟵ h^* F` is faithful, for every base change of `S`: see the module docstring. -/
def IsFaithfulUnder : Prop :=
  ∀ ⦃x y : 𝓕⦄ (φ ψ : x ⟶ y), Etale (p.obj x).hom → Etale (p.obj y).hom → p.map φ = p.map ψ →
    ∀ ⦃t : 𝓕⦄ (τ : t ⟶ x), EtaleOverBaseChange s (p.obj t) → τ ≫ φ = τ ≫ ψ →
      EtaleLocally p t fun t' ρ ↦ ∃ (z : 𝓕) (i : z ⟶ x) (ω : t' ⟶ z), Etale (p.obj z).hom ∧ i ≫ φ = i ≫ ψ ∧ ω ≫ i = ρ ≫ τ

/-- The functor `F' ⟵ h^* F` is full, for every base change of `S`: see the module docstring. -/
def IsFullUnder : Prop :=
  ∀ ⦃x y : 𝓕⦄, Etale (p.obj x).hom → Etale (p.obj y).hom →
    ∀ ⦃t : 𝓕⦄ (τ : t ⟶ x) (σ : t ⟶ y), EtaleOverBaseChange s (p.obj t) →
      EtaleLocally p t fun t' ρ ↦ ∃ (z : 𝓕) (i : z ⟶ x) (j : z ⟶ y) (ω : t' ⟶ z),
        Etale (p.obj z).hom ∧ ω ≫ i = ρ ≫ τ ∧ ω ≫ j = ρ ≫ σ

/-- Every object of `F'` comes locally from `F`, for every base change of `S`: see the module docstring. -/
def IsEssSurjUnder : Prop :=
  ∀ ⦃t : 𝓕⦄, EtaleOverBaseChange s (p.obj t) → EtaleLocally p t fun t' _ ↦ ∃ x : 𝓕, Etale (p.obj x).hom ∧ Nonempty (t' ⟶ x)

variable {s p}

/-- The conditions pass to an equivalent category over `X`. -/
lemma transfer {𝓖 : Type w₂} [Category.{v₂} 𝓖] {q : 𝓖 ⥤ Over X} (E : 𝓖 ⥤ 𝓕) (e : E ⋙ p ≅ q) [E.Full] [E.Faithful] [E.EssSurj] :
    (IsFaithfulUnder s q → IsFaithfulUnder s p) ∧ (IsFullUnder s q → IsFullUnder s p) ∧ (IsEssSurjUnder s q → IsEssSurjUnder s p) := by
  -- étale maps and points
  have hiso {T T' : Over X} (i : T ≅ T') : IsIso i.hom.left := inferInstanceAs (IsIso ((Over.forget X).map i.hom))
  have het {x : 𝓖} {x' : 𝓕} (i : E.obj x ≅ x') (h : Etale (p.obj x').hom) : Etale (q.obj x).hom := by
    have := hiso (p.mapIso i)
    have := hiso (e.app x).symm
    have h₁ : (q.obj x).hom = ((e.app x).symm.hom ≫ (p.mapIso i).hom).left ≫ (p.obj x').hom := (Over.w _).symm
    rw [h₁, Over.comp_left]
    infer_instance
  have het' {x : 𝓖} (h : Etale (q.obj x).hom) : Etale (p.obj (E.obj x)).hom := by
    have := hiso (e.app x)
    have h₁ : (p.obj (E.obj x)).hom = (e.app x).hom.left ≫ (q.obj x).hom := (Over.w _).symm
    rw [h₁]
    infer_instance
  have hbc {x : 𝓖} {x' : 𝓕} (i : E.obj x ≅ x') (h : EtaleOverBaseChange s (p.obj x')) : EtaleOverBaseChange s (q.obj x) := by
    have := hiso ((e.app x).symm ≪≫ p.mapIso i)
    exact h.of_etale ((e.app x).symm ≪≫ p.mapIso i).hom
  have hmap {x y : 𝓖} (φ : x ⟶ y) : (p.map (E.map φ)) = (e.app x).hom ≫ q.map φ ≫ (e.app y).inv := by
    have h₁ := e.hom.naturality φ
    rw [← Category.assoc, Iso.eq_comp_inv]
    exact h₁
  have hloc {x : 𝓖} {x' : 𝓕} (i : E.obj x ≅ x') {P : ∀ t, (t ⟶ x) → Prop} {Q : ∀ t, (t ⟶ x') → Prop} (h : EtaleLocally q x P)
      (hPQ : ∀ t ρ, P t ρ → Q (E.obj t) (E.map ρ ≫ i.hom)) : EtaleLocally p x' Q := fun y ↦ by
    have hi := hiso ((e.app x).symm ≪≫ p.mapIso i)
    let j := (e.app x).symm ≪≫ p.mapIso i
    obtain ⟨t, ρ, h₁, ⟨y', hy'⟩, h₃⟩ := h (j.inv.left y)
    have := hiso (e.app t)
    have h₄ : (p.map (E.map ρ ≫ i.hom)).left = (e.app t).hom.left ≫ (q.map ρ).left ≫ j.hom.left := by
      rw [p.map_comp, hmap, Category.assoc, Category.assoc, Over.comp_left, Over.comp_left]
      rfl
    refine ⟨E.obj t, E.map ρ ≫ i.hom, ?_, ⟨(e.app t).inv.left y', ?_⟩, hPQ t ρ h₃⟩
    · rw [h₄]
      infer_instance
    · rw [h₄, Scheme.Hom.comp_apply, Scheme.Hom.comp_apply]
      refine (congrArg (fun z ↦ j.hom.left ((q.map ρ).left z)) (left_hom_inv_apply (e.app t) y')).trans ?_
      exact (congrArg j.hom.left hy').trans (left_hom_inv_apply j y)
  refine ⟨fun H ↦ ?_, fun H ↦ ?_, fun H ↦ ?_⟩
  · intro x y φ ψ hx hy hφψ t τ ht hτ
    let ix := E.objObjPreimageIso x
    let iy := E.objObjPreimageIso y
    let it := E.objObjPreimageIso t
    let φ₀ := E.preimage (ix.hom ≫ φ ≫ iy.inv)
    let ψ₀ := E.preimage (ix.hom ≫ ψ ≫ iy.inv)
    let τ₀ := E.preimage (it.hom ≫ τ ≫ ix.inv)
    have h₀ : q.map φ₀ = q.map ψ₀ := by
      have h₁ : p.map (E.map φ₀) = p.map (E.map ψ₀) := by simp only [φ₀, ψ₀, E.map_preimage, p.map_comp, hφψ]
      rw [hmap, hmap] at h₁
      rw [← cancel_epi (e.app _).hom, ← cancel_mono (e.app _).inv, Category.assoc, Category.assoc]
      exact h₁
    have h₁ := H φ₀ ψ₀ (het ix hx) (het iy hy) h₀ τ₀ (hbc it ht) (E.map_injective (by simp [φ₀, ψ₀, τ₀, reassoc_of% hτ]))
    refine hloc it h₁ ?_
    rintro t' ρ ⟨z, i, ω, hz, h₂, h₃⟩
    refine ⟨E.obj z, E.map i ≫ ix.hom, E.map ω, het' hz, ?_, ?_⟩
    · have h₄ := congrArg E.map h₂
      simp only [E.map_comp, φ₀, ψ₀, E.map_preimage] at h₄
      rw [← cancel_mono iy.inv]
      simpa using h₄
    · have h₄ := congrArg E.map h₃
      simp only [E.map_comp, τ₀, E.map_preimage] at h₄
      rw [← cancel_mono ix.inv]
      simpa using h₄
  · intro x y hx hy t τ σ ht
    let ix := E.objObjPreimageIso x
    let iy := E.objObjPreimageIso y
    let it := E.objObjPreimageIso t
    refine hloc it (H (het ix hx) (het iy hy) (E.preimage (it.hom ≫ τ ≫ ix.inv)) (E.preimage (it.hom ≫ σ ≫ iy.inv)) (hbc it ht)) ?_
    rintro t' ρ ⟨z, i, j, ω, hz, h₂, h₃⟩
    refine ⟨E.obj z, E.map i ≫ ix.hom, E.map j ≫ iy.hom, E.map ω, het' hz, ?_, ?_⟩
    · have h₄ := congrArg E.map h₂
      simp only [E.map_comp, E.map_preimage] at h₄
      rw [← cancel_mono ix.inv]
      simpa using h₄
    · have h₄ := congrArg E.map h₃
      simp only [E.map_comp, E.map_preimage] at h₄
      rw [← cancel_mono iy.inv]
      simpa using h₄
  · intro t ht
    let it := E.objObjPreimageIso t
    refine hloc it (H (hbc it ht)) ?_
    rintro t' ρ ⟨x, hx, ⟨a⟩⟩
    exact ⟨E.obj x, het' hx, ⟨E.map a⟩⟩

end BaseChange

section DirectImage

/-- The direct image `f_* 𝓕`: an object over `V ⟶ Y` is an object of `𝓕` over `X ×_Y V`. -/
structure Pushforward (f : X ⟶ Y) (p : 𝓕 ⥤ Over X) where
  /-- The `Y`-scheme `V`. -/
  base : Over Y
  /-- The object of `𝓕`. -/
  obj : 𝓕
  /-- The projection `X ×_Y V ⟶ V`. -/
  proj : (p.obj obj).left ⟶ base.left
  isPullback : IsPullback (p.obj obj).hom proj f base.hom

namespace Pushforward

variable {f : X ⟶ Y} {p : 𝓕 ⥤ Over X}

/-- A morphism of `f_* 𝓕`. -/
@[ext]
structure Hom (A B : Pushforward f p) where
  /-- The map of `Y`-schemes. -/
  base : A.base ⟶ B.base
  /-- The arrow of `𝓕`. -/
  hom : A.obj ⟶ B.obj
  comm : (p.map hom).left ≫ B.proj = A.proj ≫ base.left

instance : Category (Pushforward f p) where
  Hom := Hom
  id A := ⟨𝟙 _, 𝟙 _, by simp⟩
  comp a b := ⟨a.base ≫ b.base, a.hom ≫ b.hom, by
    rw [p.map_comp, Over.comp_left, Category.assoc, b.comm, reassoc_of% a.comm, Over.comp_left]⟩
  id_comp _ := Hom.ext (Category.id_comp _) (Category.id_comp _)
  comp_id _ := Hom.ext (Category.comp_id _) (Category.comp_id _)
  assoc _ _ _ := Hom.ext (Category.assoc _ _ _) (Category.assoc _ _ _)

/-- The map of `Y`-schemes of an arrow. -/
abbrev baseHom {A B : Pushforward f p} (a : A ⟶ B) : A.base ⟶ B.base := Hom.base a

/-- The arrow of `𝓕` of an arrow. -/
abbrev objHom {A B : Pushforward f p} (a : A ⟶ B) : A.obj ⟶ B.obj := Hom.hom a

lemma comm {A B : Pushforward f p} (a : A ⟶ B) : (p.map (objHom a)).left ≫ B.proj = A.proj ≫ (baseHom a).left := Hom.comm a

@[ext]
lemma hom_ext {A B : Pushforward f p} {a b : A ⟶ B} (h₁ : baseHom a = baseHom b) (h₂ : objHom a = objHom b) : a = b :=
  Hom.ext h₁ h₂

@[simp] lemma comp_base {A B C : Pushforward f p} (a : A ⟶ B) (b : B ⟶ C) : baseHom (a ≫ b) = baseHom a ≫ baseHom b := rfl
@[simp] lemma comp_hom {A B C : Pushforward f p} (a : A ⟶ B) (b : B ⟶ C) : objHom (a ≫ b) = objHom a ≫ objHom b := rfl
@[simp] lemma id_base (A : Pushforward f p) : baseHom (𝟙 A) = 𝟙 A.base := rfl
@[simp] lemma id_hom (A : Pushforward f p) : objHom (𝟙 A) = 𝟙 A.obj := rfl

variable (f p)

/-- The structure functor of the direct image. -/
@[simps]
def proj' : Pushforward f p ⥤ Over Y where
  obj A := A.base
  map a := baseHom a

/-- The functor to `𝓕`. -/
@[simps]
def toTotal : Pushforward f p ⥤ 𝓕 where
  obj A := A.obj
  map a := objHom a

variable {f p}

/-- The square of the bases of an arrow is cartesian. -/
lemma isPullback_hom {A B : Pushforward f p} (a : A ⟶ B) :
    IsPullback (p.map (objHom a)).left A.proj B.proj (baseHom a).left := by
  refine IsPullback.of_right (h₁₂ := (p.obj B.obj).hom) (h₂₂ := B.base.hom) (v₁₃ := f) ?_ (comm a) B.isPullback.flip.flip
  rw [Over.w, Over.w]
  exact A.isPullback

lemma isFiberedInGroupoids (hp : p.IsFiberedInGroupoids) : (proj' f p).IsFiberedInGroupoids where
  exists_lift {V U} a A hA := by
    subst hA
    revert a
    intro (a : V ⟶ A.base)
    let T : Over X := Over.mk (pullback.fst A.proj a.left ≫ (p.obj A.obj).hom)
    let c : T ⟶ p.obj A.obj := Over.homMk (pullback.fst A.proj a.left) rfl
    obtain ⟨x, e, φ, hφ⟩ := exists_lift hp c
    have he : IsIso e.hom.left := inferInstanceAs (IsIso ((Over.forget X).map e.hom))
    have hφ' : (p.map φ).left = e.hom.left ≫ pullback.fst A.proj a.left := by rw [hφ]; rfl
    have h₁ : IsPullback (p.map φ).left (e.hom.left ≫ pullback.snd A.proj a.left) A.proj a.left := by
      rw [hφ']
      exact IsPullback.of_iso_pullback ⟨by rw [Category.assoc, Category.assoc, pullback.condition]⟩ (asIso e.hom.left) rfl rfl
    have h₂ := h₁.paste_horiz A.isPullback
    rw [Over.w, Over.w] at h₂
    let B : Pushforward f p := ⟨V, x, _, h₂⟩
    let β : B ⟶ A := (⟨a, φ, h₁.w⟩ : Hom B A)
    exact ⟨B, β, IsHomLift.map (proj' f p) β⟩
  unique_lift {C A B} φ ψ a ha := by
    revert a
    intro (a : B.base ⟶ A.base) (ha' : a ≫ baseHom φ = baseHom ψ)
    have hsq := isPullback_hom φ
    have h₁ : (p.map (objHom ψ)).left ≫ C.proj = (B.proj ≫ a.left) ≫ (baseHom φ).left := by
      rw [comm ψ, ← ha', Over.comp_left, Category.assoc]
    let c : p.obj B.obj ⟶ p.obj A.obj := Over.homMk (hsq.lift _ _ h₁) (by
      rw [← Over.w (p.map (objHom φ)), hsq.lift_fst_assoc, Over.w])
    obtain ⟨χ, ⟨hχ, hχ'⟩, hu⟩ := hp.unique_lift (objHom φ) (objHom ψ) c (Over.OverMorphism.ext (hsq.lift_fst _ _ _))
    refine ⟨(⟨a, χ, by rw [hχ]; exact hsq.lift_snd _ _ _⟩ : Hom B A), ⟨rfl, hom_ext ha' hχ'⟩, ?_⟩
    rintro χ' ⟨h₂, h₃⟩
    have h₂' : baseHom χ' = a := h₂
    refine hom_ext h₂' (hu _ ⟨Over.OverMorphism.ext (hsq.hom_ext ?_ ?_), congrArg objHom h₃⟩)
    · refine Eq.trans ?_ (hsq.lift_fst _ _ h₁).symm
      rw [← Over.comp_left, ← p.map_comp, ← h₃, comp_hom]
    · refine Eq.trans ?_ (hsq.lift_snd _ _ h₁).symm
      rw [comm χ', h₂']

section Comp

variable (g : Y ⟶ Z)

/-- The arrow of `𝓕` of an arrow of `g_* f_* 𝓕`. -/
abbrev objHom₂ {A B : Pushforward g (proj' f p)} (a : A ⟶ B) : A.obj.obj ⟶ B.obj.obj :=
  objHom (A := A.obj) (B := B.obj) (objHom a)

/-- The map of `Y`-schemes of an arrow of `g_* f_* 𝓕`. -/
abbrev baseHom₂ {A B : Pushforward g (proj' f p)} (a : A ⟶ B) : A.obj.base ⟶ B.obj.base :=
  baseHom (A := A.obj) (B := B.obj) (objHom a)

variable {g} in
lemma comm₂ {A B : Pushforward g (proj' f p)} (a : A ⟶ B) : (baseHom₂ g a).left ≫ B.proj = A.proj ≫ (baseHom a).left := comm a

variable {g} in
lemma comm₂' {A B : Pushforward g (proj' f p)} (a : A ⟶ B) : (p.map (objHom₂ g a)).left ≫ B.obj.proj = A.obj.proj ≫ (baseHom₂ g a).left :=
  comm (A := A.obj) (B := B.obj) (objHom a)

variable {g} in
lemma isPullback₂ (A : Pushforward g (proj' f p)) : IsPullback A.obj.base.hom A.proj g A.base.hom := A.isPullback

variable (f p) in
/-- The direct image in two steps and in one step, on objects. -/
abbrev compObj (A : Pushforward g (proj' f p)) : Pushforward (f ≫ g) p :=
  ⟨A.base, A.obj.obj, A.obj.proj ≫ A.proj, A.obj.isPullback.paste_vert (isPullback₂ A)⟩

variable (f p) in
/-- The direct image in two steps and in one step, on arrows. -/
abbrev compMap {A B : Pushforward g (proj' f p)} (a : A ⟶ B) : compObj f p g A ⟶ compObj f p g B :=
  (⟨baseHom (A := A) (B := B) a, objHom₂ g a, by rw [reassoc_of% comm₂' a, comm₂ a, Category.assoc]⟩ :
    Hom (compObj f p g A) (compObj f p g B))

variable (f p) in
/-- The direct image in two steps and in one step. -/
def compFunctor : Pushforward g (proj' f p) ⥤ Pushforward (f ≫ g) p where
  obj A := compObj f p g A
  map a := compMap f p g a
  map_id A := hom_ext (A := compObj f p g A) (B := compObj f p g A) rfl rfl
  map_comp {A _ C} _ _ := hom_ext (A := compObj f p g A) (B := compObj f p g C) rfl rfl

instance : (compFunctor f p g).Faithful where
  map_injective {A B a b} h := by
    change compMap f p g a = compMap f p g b at h
    have h₁ : baseHom (A := A) (B := B) a = baseHom (A := A) (B := B) b :=
      congrArg (baseHom (A := compObj f p g A) (B := compObj f p g B)) h
    have h₂ : objHom₂ g a = objHom₂ g b := congrArg (objHom (A := compObj f p g A) (B := compObj f p g B)) h
    refine hom_ext h₁ (hom_ext (Over.OverMorphism.ext ((isPullback₂ B).hom_ext ?_ ?_)) h₂)
    · exact (Over.w (baseHom₂ g a)).trans (Over.w (baseHom₂ g b)).symm
    · exact (comm₂ a).trans (Eq.trans (by rw [h₁]) (comm₂ b).symm)

instance : (compFunctor f p g).Full where
  map_surjective {A B} a := by
    revert a
    intro (a : compObj f p g A ⟶ compObj f p g B)
    have hA := isPullback₂ A
    have hB := isPullback₂ B
    let v : A.base ⟶ B.base := baseHom (A := compObj f p g A) (B := compObj f p g B) a
    let φ : A.obj.obj ⟶ B.obj.obj := objHom (A := compObj f p g A) (B := compObj f p g B) a
    have hφ : (p.map φ).left ≫ B.obj.proj ≫ B.proj = (A.obj.proj ≫ A.proj) ≫ v.left :=
      comm (A := compObj f p g A) (B := compObj f p g B) a
    have h₁ : A.obj.base.hom ≫ g = (A.proj ≫ v.left) ≫ B.base.hom := by rw [Category.assoc, Over.w, hA.w]
    let w : A.obj.base ⟶ B.obj.base := Over.homMk (hB.lift _ _ h₁) (hB.lift_fst _ _ _)
    have hw : w.left ≫ B.proj = A.proj ≫ v.left := hB.lift_snd _ _ _
    have h₂ : (p.map φ).left ≫ B.obj.proj = A.obj.proj ≫ w.left := by
      apply hB.hom_ext
      · rw [Category.assoc, Category.assoc, Over.w, ← B.obj.isPullback.w, ← A.obj.isPullback.w, ← Category.assoc, Over.w]
      · rw [Category.assoc, hφ, Category.assoc, Category.assoc, hw]
    let ω : A.obj ⟶ B.obj := (⟨w, φ, h₂⟩ : Hom A.obj B.obj)
    exact ⟨(⟨v, ω, hw⟩ : Hom A B), hom_ext (A := compObj f p g A) (B := compObj f p g B) rfl rfl⟩

instance : (compFunctor f p g).EssSurj where
  mem_essImage A := by
    have hW := IsPullback.of_hasPullback g A.base.hom
    have hA : IsPullback (p.obj A.obj).hom A.proj (f ≫ g) A.base.hom := A.isPullback
    let b := hW.lift ((p.obj A.obj).hom ≫ f) A.proj (by rw [Category.assoc, hA.w])
    have hb : b ≫ pullback.fst g A.base.hom = (p.obj A.obj).hom ≫ f := hW.lift_fst _ _ _
    have hb' : b ≫ pullback.snd g A.base.hom = A.proj := hW.lift_snd _ _ _
    let B : Pushforward f p := ⟨Over.mk (pullback.fst g A.base.hom), A.obj, b, IsPullback.of_bot (by rw [hb']; exact hA) hb.symm hW⟩
    let C : Pushforward g (proj' f p) := ⟨A.base, B, pullback.snd g A.base.hom, hW⟩
    have h₁ : (p.map (𝟙 A.obj)).left ≫ A.proj = (b ≫ pullback.snd g A.base.hom) ≫ (𝟙 A.base : A.base ⟶ A.base).left := by
      rw [hb', p.map_id, Over.id_left, Over.id_left, Category.id_comp, Category.comp_id]
    have h₂ : (p.map (𝟙 A.obj)).left ≫ (b ≫ pullback.snd g A.base.hom) = A.proj ≫ (𝟙 A.base : A.base ⟶ A.base).left := by
      rw [hb', p.map_id, Over.id_left, Over.id_left, Category.id_comp, Category.comp_id]
    let i : compObj f p g C ⟶ A := (⟨𝟙 A.base, 𝟙 A.obj, h₁⟩ : Hom (compObj f p g C) A)
    let j : A ⟶ compObj f p g C := (⟨𝟙 A.base, 𝟙 A.obj, h₂⟩ : Hom A (compObj f p g C))
    exact ⟨C, ⟨⟨i, j, hom_ext (Category.id_comp _) (Category.id_comp _), hom_ext (Category.id_comp _) (Category.id_comp _)⟩⟩⟩

end Comp

end Pushforward

variable (s : Y ⟶ S) (f : X ⟶ Y) (p : 𝓕 ⥤ Over X)

/-- **XIII 1.1**, dimension `≤ -1`: the functor `g^* f_* F ⟶ f'_* h^* F` is faithful for every base change `S' ⟶ S`. (In SGA, `F` is a
stack on the étale site of `X` and `𝓕` is its extension to all `X`-schemes. Here `𝓕` is given, and its arrows over identities are
isomorphisms as soon as `p.IsFiberedInGroupoids`. A stack in SGA can have other arrows.) -/
def IsCohomologicallyProperStackLENegOne : Prop :=
  IsFaithfulUnder s (Pushforward.proj' f p)

/-- **XIII 1.1**, dimension `≤ 0`: the functor `g^* f_* F ⟶ f'_* h^* F` is fully faithful for every base change `S' ⟶ S`. See
`IsCohomologicallyProperStackLENegOne`. -/
def IsCohomologicallyProperStackLEZero : Prop :=
  IsFaithfulUnder s (Pushforward.proj' f p) ∧ IsFullUnder s (Pushforward.proj' f p)

/-- **XIII 1.1**, dimension `≤ 1`: the functor `g^* f_* F ⟶ f'_* h^* F` is an equivalence for every base change `S' ⟶ S`. See
`IsCohomologicallyProperStackLENegOne`. -/
def IsCohomologicallyProperStackLEOne : Prop :=
  IsFaithfulUnder s (Pushforward.proj' f p) ∧ IsFullUnder s (Pushforward.proj' f p) ∧ IsEssSurjUnder s (Pushforward.proj' f p)

variable {s f p}

lemma IsCohomologicallyProperStackLEOne.leZero (h : IsCohomologicallyProperStackLEOne s f p) : IsCohomologicallyProperStackLEZero s f p :=
  ⟨h.1, h.2.1⟩

lemma IsCohomologicallyProperStackLEZero.leNegOne (h : IsCohomologicallyProperStackLEZero s f p) :
    IsCohomologicallyProperStackLENegOne s f p :=
  h.1

/-- The direct image in one step, as a functor with an inverse. -/
noncomputable def Pushforward.compEquivalence (f : X ⟶ Y) (g : Y ⟶ Z) (p : 𝓕 ⥤ Over X) :
    Pushforward g (Pushforward.proj' f p) ≌ Pushforward (f ≫ g) p :=
  have : (Pushforward.compFunctor f p g).IsEquivalence := { }
  (Pushforward.compFunctor f p g).asEquivalence

lemma Pushforward.transfer_comp {sZ : Z ⟶ S} {g : Y ⟶ Z} :
    (IsFaithfulUnder sZ (proj' g (proj' f p)) ↔ IsFaithfulUnder sZ (proj' (f ≫ g) p)) ∧
      (IsFullUnder sZ (proj' g (proj' f p)) ↔ IsFullUnder sZ (proj' (f ≫ g) p)) ∧
      (IsEssSurjUnder sZ (proj' g (proj' f p)) ↔ IsEssSurjUnder sZ (proj' (f ≫ g) p)) := by
  let E := compEquivalence f g p
  have h₁ := transfer (s := sZ) (p := proj' (f ≫ g) p) (q := proj' g (proj' f p)) E.functor (Iso.refl _)
  have h₂ := transfer (s := sZ) (p := proj' g (proj' f p)) (q := proj' (f ≫ g) p) E.inverse
    (Functor.isoWhiskerRight E.counitIso (proj' (f ≫ g) p))
  exact ⟨⟨h₁.1, h₂.1⟩, ⟨h₁.2.1, h₂.2.1⟩, ⟨h₁.2.2, h₂.2.2⟩⟩

/-- **XIII 1.6** in dimension `≤ 1`: `(f_* 𝓕, g)` is cohomologically proper if and only if `(𝓕, f ≫ g)` is. (SGA assumes that `(𝓕, f)` is
cohomologically proper in dimension `≤ 1` for one direction, and `≤ 0` for the other. In dimension `≤ 1` this says that the category
`f_* 𝓕` over the base changes of `S` is the extension of the stack `f_* F` on the étale site of `Y`. Here `f_* 𝓕` is already this
category, so the hypothesis is only needed to compare the two.) -/
theorem isCohomologicallyProperStackLEOne_comp_iff {sZ : Z ⟶ S} {g : Y ⟶ Z} :
    IsCohomologicallyProperStackLEOne sZ g (Pushforward.proj' f p) ↔ IsCohomologicallyProperStackLEOne sZ (f ≫ g) p := by
  obtain ⟨h₁, h₂, h₃⟩ := Pushforward.transfer_comp (f := f) (p := p) (sZ := sZ) (g := g)
  rw [IsCohomologicallyProperStackLEOne, IsCohomologicallyProperStackLEOne, h₁, h₂, h₃]

end DirectImage

end SGA.SGA1.ExposeXIII.BigStack
