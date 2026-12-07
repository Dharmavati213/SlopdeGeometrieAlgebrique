/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import Mathlib.CategoryTheory.EquivalenceRelation
import Mathlib.CategoryTheory.Limits.Shapes.DisjointCoproduct
import Mathlib.CategoryTheory.Limits.VanKampen

/-!
# Exactness in a category with Giraud's conditions

Let `E` be a category with finite limits and small sums. Suppose that sums are disjoint and
universal, and that equivalence relations are universally effective (SGA 4 IV 1.1.2 a), b), c)).
We show that in `E`:

* every arrow is a universally effective epimorphism followed by a monomorphism
  (`Exactness.exists_factorization`);
* an arrow that is a monomorphism and an epimorphism is an isomorphism (`Exactness.isIso`);
* every epimorphism is universally effective (`Exactness.universally_effectiveEpi`).

This is the first half of Giraud's theorem; the second half is in `GiraudSite.lean`.

## How the second point is proved

Let `m : Q → Y` be a monomorphism and an epimorphism. Glue two copies of `Y` along `Q`. This is a
quotient of `Y ⊔ Y` by an equivalence relation, so it exists. The two maps from `Y` to it agree on
`Q`, so they are equal. But they agree exactly on `Q`. So `Q = Y`.
-/

universe w v u

open CategoryTheory Limits

namespace CategoryTheory.Giraud

/-- Giraud's exactness conditions on a category `E` (SGA 4 IV 1.1.2 a)–c)): finite limits; small
sums, disjoint and universal; equivalence relations are universally effective. -/
structure Exactness (E : Type u) [Category.{v} E] : Prop where
  hasFiniteLimits : HasFiniteLimits E
  hasCoproducts : HasCoproducts.{w} E
  disjoint : ∀ {ι : Type w} (X : ι → E), CoproductDisjoint X
  universal : ∀ {ι : Type w} (X : ι → E) (c : Cofan X), IsColimit c → IsUniversalColimit c
  effective : ∀ ⦃R A : E⦄ (p₁ p₂ : R ⟶ A), IsEquivalenceRelation p₁ p₂ →
    IsUniversallyEffectiveEquivalenceRelation p₁ p₂

namespace Exactness

variable {E : Type u} [Category.{v} E] (hE : Exactness.{w} E)

include hE

/-- A map to a sum cuts its source into pieces: the source is the sum of the fibre products with
the summands. -/
theorem nonempty_isColimit_pullback {ι : Type w} (A : ι → E) [HasCoproduct A] {Z : E}
    (g : Z ⟶ ∐ A) (W : ι → E) (t : ∀ i, W i ⟶ Z) (s : ∀ i, W i ⟶ A i)
    (h : ∀ i, IsPullback (t i) (s i) g (Sigma.ι A i)) :
    Nonempty (IsColimit (Cofan.mk Z t)) :=
  hE.universal A (Cofan.mk _ (Sigma.ι A)) (coproductIsCoproduct A) (Cofan.mk Z t)
    (Discrete.natTrans fun i => s i.as) g
    (by
      ext ⟨i⟩
      exact (h i).w.symm)
    (NatTrans.Equifibered.of_discrete _) fun ⟨i⟩ => h i

/-- Two maps out of `Z` are equal if they are equal on the pieces of `Z`, for a map from `Z` to a
sum. -/
theorem hom_ext_of_sigma {ι : Type w} (A : ι → E) [HasCoproduct A] {Z X : E} (g : Z ⟶ ∐ A)
    {h h' : Z ⟶ X} (H : ∀ (i : ι) ⦃W : E⦄ (t : W ⟶ Z) (s : W ⟶ A i), t ≫ g = s ≫ Sigma.ι A i →
      t ≫ h = t ≫ h') : h = h' := by
  have := hE.hasFiniteLimits
  obtain ⟨hc⟩ := hE.nonempty_isColimit_pullback A g _ _ _
    fun i => IsPullback.of_hasPullback g (Sigma.ι A i)
  exact Cofan.IsColimit.hom_ext hc _ _ fun i => H i _ _ pullback.condition

/-- A map `Z → Y` lifts through `M → Y` if it lifts on the pieces of `Z`, for a map from `Z` to a
sum. -/
theorem exists_lift_of_sigma {ι : Type w} (A : ι → E) [HasCoproduct A] {Z Y M : E}
    (g : Z ⟶ ∐ A) (m : M ⟶ Y) (h : Z ⟶ Y)
    (H : ∀ (i : ι) ⦃W : E⦄ (t : W ⟶ Z) (s : W ⟶ A i), t ≫ g = s ≫ Sigma.ι A i →
      ∃ l : W ⟶ M, l ≫ m = t ≫ h) : ∃ l : Z ⟶ M, l ≫ m = h := by
  have := hE.hasFiniteLimits
  obtain ⟨hc⟩ := hE.nonempty_isColimit_pullback A g _ _ _
    fun i => IsPullback.of_hasPullback g (Sigma.ι A i)
  choose l hl using fun i => H i (pullback.fst g (Sigma.ι A i)) _ pullback.condition
  refine ⟨Cofan.IsColimit.desc hc l, Cofan.IsColimit.hom_ext hc _ _ fun i => ?_⟩
  rw [Cofan.IsColimit.fac_assoc]
  exact hl i

/-- An object with a map to an initial object is initial. -/
theorem nonempty_isInitial_of_hom {W I : E} (hI : IsInitial I) (f : W ⟶ I) :
    Nonempty (IsInitial W) := by
  let A : PEmpty.{w + 1} → E := PEmpty.elim
  have hA : IsColimit (Cofan.mk I (fun i => i.elim) : Cofan A) :=
    Cofan.IsColimit.mk _ (fun s => hI.to _) (fun _ i => i.elim) fun _ _ _ => hI.hom_ext _ _
  obtain ⟨hc⟩ := hE.universal A _ hA (Cofan.mk W (fun i => i.elim) : Cofan A)
    (Discrete.natTrans fun i => i.as.elim) f (by ext ⟨i⟩; exact i.elim)
    (NatTrans.Equifibered.of_discrete _) fun ⟨i⟩ => i.elim
  exact ⟨IsInitial.ofUniqueHom (fun X => Cofan.IsColimit.desc hc fun i => i.elim)
    fun X m => Cofan.IsColimit.hom_ext hc _ _ fun i => i.elim⟩

/-- If a map goes to two different summands of a sum, then its source is initial. -/
theorem nonempty_isInitial_of_ne {ι : Type w} (A : ι → E) [HasCoproduct A] {i j : ι} (hij : i ≠ j)
    {W : E} (a : W ⟶ A i) (b : W ⟶ A j) (h : a ≫ Sigma.ι A i = b ≫ Sigma.ι A j) :
    Nonempty (IsInitial W) := by
  have := hE.hasFiniteLimits
  have := hE.disjoint A
  exact hE.nonempty_isInitial_of_hom (IsInitial.ofCoproductDisjoint hij) (pullback.lift a b h)

/-- Every arrow is a universally effective epimorphism followed by a monomorphism. -/
theorem exists_factorization {X Y : E} (f : X ⟶ Y) : ∃ (Q : E) (π : X ⟶ Q) (m : Q ⟶ Y),
    MorphismProperty.universally (fun _ _ f => EffectiveEpi f) π ∧ Mono m ∧ π ≫ m = f := by
  have := hE.hasFiniteLimits
  obtain ⟨⟨e⟩⟩ := hE.effective (pullback.fst f f) (pullback.snd f f)
    ⟨⟨IsKernelPair.equivalenceRelation f _ _
      (pullback.isLimit (pullback.snd f f) (pullback.fst f f)) (IsPullback.of_hasPullback f f)⟩⟩
  have hπ {T : E} (a : T ⟶ e.B) : EffectiveEpi (pullback.snd e.π a) :=
    e.universally_effectiveEpi_π _ _ _ (IsPullback.of_hasPullback e.π a).flip
  refine ⟨e.B, e.π, e.isPushout.desc f f pullback.condition, e.universally_effectiveEpi_π,
    ⟨fun {T} a b hab => ?_⟩, e.isPushout.inl_desc _ _ _⟩
  -- lift `a` and `b` to `X` after two base changes
  have h₁ := hπ a
  have h₂ := hπ (pullback.snd e.π a ≫ b)
  let q := pullback.snd e.π (pullback.snd e.π a ≫ b)
  let x := q ≫ pullback.fst e.π a
  let y := pullback.fst e.π (pullback.snd e.π a ≫ b)
  have hx : x ≫ e.π = q ≫ pullback.snd e.π a ≫ a := by
    rw [Category.assoc, pullback.condition]
  have hy : y ≫ e.π = q ≫ pullback.snd e.π a ≫ b := pullback.condition
  have hf : e.π ≫ e.isPushout.desc f f pullback.condition = f := e.isPushout.inl_desc _ _ _
  have hxy : x ≫ f = y ≫ f := by
    have h : q ≫ pullback.snd e.π a ≫ a ≫ e.isPushout.desc f f pullback.condition =
      q ≫ pullback.snd e.π a ≫ b ≫ e.isPushout.desc f f pullback.condition := by rw [hab]
    rw [← reassoc_of% hx, ← reassoc_of% hy, hf] at h
    exact h
  have h : x ≫ e.π = y ≫ e.π := by
    have h : pullback.lift x y hxy ≫ pullback.fst f f ≫ e.π =
      pullback.lift x y hxy ≫ pullback.snd f f ≫ e.π := by rw [e.isPushout.w]
    rw [pullback.lift_fst_assoc, pullback.lift_snd_assoc] at h
    exact h
  rw [hx, hy, cancel_epi, cancel_epi] at h
  exact h

section Gluing

variable {Q Y : E} (m : Q ⟶ Y)

/-- The pieces of the equivalence relation on `Y ⊔ Y` that glues the two copies along `Q`. -/
def piece (_ : Q ⟶ Y) : Bool × Bool → E
  | (true, true) => Y
  | (true, false) => Q
  | (false, true) => Q
  | (false, false) => Y

/-- The map from a piece to `Y`. -/
def pieceMap : ∀ s, piece m s ⟶ Y
  | (true, true) => 𝟙 Y
  | (true, false) => m
  | (false, true) => m
  | (false, false) => 𝟙 Y

omit hE in
theorem mono_pieceMap [Mono m] : ∀ s, Mono (pieceMap m s)
  | (true, true) => inferInstanceAs (Mono (𝟙 Y))
  | (true, false) => inferInstanceAs (Mono m)
  | (false, true) => inferInstanceAs (Mono m)
  | (false, false) => inferInstanceAs (Mono (𝟙 Y))

omit hE in
/-- If `y` factors through the pieces `(i, j)` and `(j, k)`, then it factors through `(i, k)`. -/
theorem exists_fac_piece {W : E} (y : W ⟶ Y) : ∀ i j k : Bool,
    (∃ a, a ≫ pieceMap m (i, j) = y) → (∃ b, b ≫ pieceMap m (j, k) = y) →
      ∃ c, c ≫ pieceMap m (i, k) = y
  | true, _, true, _, _ => ⟨y, Category.comp_id y⟩
  | false, _, false, _, _ => ⟨y, Category.comp_id y⟩
  | true, true, false, _, h => h
  | true, false, false, h, _ => h
  | false, true, true, h, _ => h
  | false, false, true, _, h => h

/-- An arrow that is a monomorphism and an epimorphism is an isomorphism. -/
theorem isIso [Mono m] [Epi m] : IsIso m := by
  have := hE.hasFiniteLimits
  have := hE.hasCoproducts
  have := mono_pieceMap m
  -- `S` is `Y ⊔ Y`, and `R` is the relation
  let B := ULift.{w} Bool
  let i (b : Bool) : Y ⟶ ∐ fun _ : B => Y := Sigma.ι (fun _ : B => Y) ⟨b⟩
  have hi (b : Bool) : Mono (i b) := by
    have := hE.disjoint fun _ : B => Y
    exact Mono.ι_of_coproductDisjoint (X := fun _ : B => Y) _
  let A := fun s : ULift.{w} (Bool × Bool) => piece m s.down
  let p₁ : ∐ A ⟶ ∐ fun _ : B => Y := Sigma.desc fun s => pieceMap m s.down ≫ i s.down.1
  let p₂ : ∐ A ⟶ ∐ fun _ : B => Y := Sigma.desc fun s => pieceMap m s.down ≫ i s.down.2
  have hp₁ (s) : Sigma.ι A s ≫ p₁ = pieceMap m s.down ≫ i s.down.1 := Sigma.ι_desc _ _
  have hp₂ (s) : Sigma.ι A s ≫ p₂ = pieceMap m s.down ≫ i s.down.2 := Sigma.ι_desc _ _
  -- if two maps to `Y` agree in `Y ⊔ Y`, they agree, or the source is empty
  have hcase {W : E} (b b' : Bool) (y y' : W ⟶ Y) (h : y ≫ i b = y' ≫ i b') :
      (b = b' ∧ y = y') ∨ Nonempty (IsInitial W) := by
    by_cases hb : b = b'
    · subst hb
      exact Or.inl ⟨rfl, (cancel_mono (i b)).1 h⟩
    · exact Or.inr (hE.nonempty_isInitial_of_ne (fun _ : B => Y)
        (i := ⟨b⟩) (j := ⟨b'⟩) (fun h => hb (congrArg ULift.down h)) y y' h)
  have hjoint : JointlyMono₂ p₁ p₂ := ⟨fun W a b h₁ h₂ => by
    refine hE.hom_ext_of_sigma A a fun s W₁ t₁ u hu => ?_
    refine hE.hom_ext_of_sigma A (t₁ ≫ b) fun s' W₂ t₂ u' hu' => ?_
    have e₁ : (t₂ ≫ u ≫ pieceMap m s.down) ≫ i s.down.1 =
        (u' ≫ pieceMap m s'.down) ≫ i s'.down.1 := by
      rw [Category.assoc, Category.assoc, Category.assoc, ← hp₁, ← hp₁, ← reassoc_of% hu,
        ← reassoc_of% hu', h₁]
    have e₂ : (t₂ ≫ u ≫ pieceMap m s.down) ≫ i s.down.2 =
        (u' ≫ pieceMap m s'.down) ≫ i s'.down.2 := by
      rw [Category.assoc, Category.assoc, Category.assoc, ← hp₂, ← hp₂, ← reassoc_of% hu,
        ← reassoc_of% hu', h₂]
    obtain ⟨hs₁, hy⟩ | ⟨⟨hI⟩⟩ := hcase _ _ _ _ e₁
    swap
    · exact hI.hom_ext _ _
    obtain ⟨hs₂, -⟩ | ⟨⟨hI⟩⟩ := hcase _ _ _ _ e₂
    swap
    · exact hI.hom_ext _ _
    obtain rfl : s = s' := ULift.ext _ _ (Prod.ext hs₁ hs₂)
    rw [← Category.assoc, cancel_mono] at hy
    rw [hu, hu', reassoc_of% hy]⟩
  -- a lift to the relation, piece by piece
  have hlift {W : E} (y : W ⟶ Y) (b b' : Bool) (h : ∃ c, c ≫ pieceMap m (b, b') = y) :
      ∃ l : W ⟶ ∐ A, l ≫ prod.lift p₁ p₂ = prod.lift (y ≫ i b) (y ≫ i b') := by
    obtain ⟨c, hc⟩ := h
    refine ⟨c ≫ Sigma.ι A ⟨(b, b')⟩, ?_⟩
    ext
    · rw [Category.assoc, prod.lift_fst, prod.lift_fst, Category.assoc, hp₁, reassoc_of% hc]
    · rw [Category.assoc, prod.lift_snd, prod.lift_snd, Category.assoc, hp₂, reassoc_of% hc]
  have hself : ∀ b : Bool, ∃ c, c ≫ pieceMap m (b, b) = 𝟙 Y
    | true => ⟨𝟙 Y, Category.comp_id _⟩
    | false => ⟨𝟙 Y, Category.comp_id _⟩
  have hswap : ∀ s : Bool × Bool, ∃ c, c ≫ pieceMap m (s.2, s.1) = pieceMap m s
    | (true, true) => ⟨𝟙 _, Category.id_comp _⟩
    | (true, false) => ⟨𝟙 _, Category.id_comp _⟩
    | (false, true) => ⟨𝟙 _, Category.id_comp _⟩
    | (false, false) => ⟨𝟙 _, Category.id_comp _⟩
  -- it is an equivalence relation
  obtain ⟨r, hr⟩ : ∃ r, r ≫ prod.lift p₁ p₂ = prod.lift (𝟙 (∐ fun _ : B => Y)) (𝟙 _) := by
    refine hE.exists_lift_of_sigma (fun _ : B => Y) (𝟙 _) _ _ fun b W t u hu => ?_
    rw [Category.comp_id] at hu
    obtain ⟨c, hc⟩ := hself b.down
    obtain ⟨l, hl⟩ := hlift u b.down b.down ⟨u ≫ c, by rw [Category.assoc, hc, Category.comp_id]⟩
    refine ⟨l, hl.trans ?_⟩
    rw [prod.comp_lift, Category.comp_id, hu]
  obtain ⟨σ, hσ⟩ : ∃ σ, σ ≫ prod.lift p₁ p₂ = prod.lift p₂ p₁ := by
    refine hE.exists_lift_of_sigma A (𝟙 _) _ _ fun s W t u hu => ?_
    rw [Category.comp_id] at hu
    obtain ⟨c, hc⟩ := hswap s.down
    obtain ⟨l, hl⟩ := hlift (u ≫ pieceMap m s.down) s.down.2 s.down.1
      ⟨u ≫ c, by rw [Category.assoc, hc]⟩
    refine ⟨l, hl.trans ?_⟩
    rw [prod.comp_lift, hu, Category.assoc, Category.assoc, Category.assoc, Category.assoc, hp₁,
      hp₂]
  obtain ⟨τ, hτ⟩ : ∃ τ, τ ≫ prod.lift p₁ p₂ =
      prod.lift (pullback.fst p₂ p₁ ≫ p₁) (pullback.snd p₂ p₁ ≫ p₂) := by
    refine hE.exists_lift_of_sigma A (pullback.fst p₂ p₁) _ _ fun s W t u hu => ?_
    have : ∃ l : W ⟶ ∐ A, l ≫ prod.lift p₁ p₂ =
        prod.lift (t ≫ pullback.fst p₂ p₁ ≫ p₁) (t ≫ pullback.snd p₂ p₁ ≫ p₂) := by
      refine hE.exists_lift_of_sigma A (t ≫ pullback.snd p₂ p₁) _ _ fun s' W' t' u' hu' => ?_
      have e : (t' ≫ u ≫ pieceMap m s.down) ≫ i s.down.2 =
          (u' ≫ pieceMap m s'.down) ≫ i s'.down.1 := by
        rw [Category.assoc, Category.assoc, Category.assoc, ← hp₁, ← hp₂, ← reassoc_of% hu,
          ← reassoc_of% hu', pullback.condition]
      obtain ⟨hs, hy⟩ | ⟨⟨hI⟩⟩ := hcase _ _ _ _ e
      swap
      · exact ⟨hI.to _, hI.hom_ext _ _⟩
      obtain ⟨⟨j, k⟩⟩ := s'
      dsimp only at hs hy u' hu' ⊢
      subst hs
      obtain ⟨l, hl⟩ := hlift (u' ≫ pieceMap m (s.down.2, k)) s.down.1 k
        (exists_fac_piece m _ s.down.1 s.down.2 k
          ⟨t' ≫ u, by rw [Category.assoc, hy]⟩ ⟨u', rfl⟩)
      refine ⟨l, hl.trans ?_⟩
      rw [prod.comp_lift]
      congr 1
      · rw [reassoc_of% hu, hp₁, ← hy, Category.assoc, Category.assoc]
      · rw [reassoc_of% hu', hp₂, Category.assoc]
    obtain ⟨l, hl⟩ := this
    exact ⟨l, by rw [hl, prod.comp_lift]⟩
  have hτ₁ : τ ≫ p₁ = pullback.fst p₂ p₁ ≫ p₁ := by
    simpa using congrArg (fun t => t ≫ prod.fst) hτ
  have hτ₂ : τ ≫ p₂ = pullback.snd p₂ p₁ ≫ p₂ := by
    simpa using congrArg (fun t => t ≫ prod.snd) hτ
  have he : EquivalenceRelation p₁ p₂ :=
    { hjoint with
      r := r
      reflexivity₁ := by simpa using congrArg (fun t => t ≫ prod.fst) hr
      reflexivity₂ := by simpa using congrArg (fun t => t ≫ prod.snd) hr
      s := σ
      symmetry₁ := by simpa using congrArg (fun t => t ≫ prod.fst) hσ
      symmetry₂ := by simpa using congrArg (fun t => t ≫ prod.snd) hσ
      c := pullback.cone p₂ p₁
      isLimit := pullback.isLimit p₂ p₁
      t := τ
      transitivity₁ := hτ₁
      transitivity₂ := hτ₂ }
  obtain ⟨⟨e⟩⟩ := hE.effective p₁ p₂ he.isEquivalenceRelation
  -- the two maps from `Y` to the quotient agree on `Q`, so they are equal
  have hQ : m ≫ i true ≫ e.π = m ≫ i false ≫ e.π := by
    have h₁ : Sigma.ι A ⟨(true, false)⟩ ≫ p₁ = m ≫ i true := hp₁ _
    have h₂ : Sigma.ι A ⟨(true, false)⟩ ≫ p₂ = m ≫ i false := hp₂ _
    have k₁ : Sigma.ι A ⟨(true, false)⟩ ≫ p₁ ≫ e.π = m ≫ i true ≫ e.π :=
      (Category.assoc _ _ _).symm.trans
        ((congrArg (fun t : Q ⟶ _ => t ≫ e.π) h₁).trans (Category.assoc _ _ _))
    have k₂ : Sigma.ι A ⟨(true, false)⟩ ≫ p₂ ≫ e.π = m ≫ i false ≫ e.π :=
      (Category.assoc _ _ _).symm.trans
        ((congrArg (fun t : Q ⟶ _ => t ≫ e.π) h₂).trans (Category.assoc _ _ _))
    exact k₁.symm.trans ((congrArg (fun t => Sigma.ι A ⟨(true, false)⟩ ≫ t) e.isPushout.w).trans k₂)
  have hY : i true ≫ e.π = i false ≫ e.π := (cancel_epi m).1 hQ
  let ρ : Y ⟶ ∐ A := e.isKernelPair.lift (i true) (i false) hY
  have hρ₁ : ρ ≫ p₁ = i true := e.isKernelPair.lift_fst _ _ _
  have hρ₂ : ρ ≫ p₂ = i false := e.isKernelPair.lift_snd _ _ _
  obtain ⟨l, hl⟩ : ∃ l, l ≫ m = 𝟙 Y := by
    refine hE.exists_lift_of_sigma A ρ m _ fun s W t u hu => ?_
    have e₁ : t ≫ i true = (u ≫ pieceMap m s.down) ≫ i s.down.1 := by
      rw [Category.assoc, ← hp₁, ← reassoc_of% hu, hρ₁]
    have e₂ : t ≫ i false = (u ≫ pieceMap m s.down) ≫ i s.down.2 := by
      rw [Category.assoc, ← hp₂, ← reassoc_of% hu, hρ₂]
    obtain ⟨hs₁, hy⟩ | ⟨⟨hI⟩⟩ := hcase _ _ _ _ e₁
    swap
    · exact ⟨hI.to _, hI.hom_ext _ _⟩
    obtain ⟨hs₂, -⟩ | ⟨⟨hI⟩⟩ := hcase _ _ _ _ e₂
    swap
    · exact ⟨hI.to _, hI.hom_ext _ _⟩
    obtain ⟨⟨a, b⟩⟩ := s
    dsimp only at hs₁ hs₂
    subst hs₁ hs₂
    exact ⟨u, hy.symm.trans (Category.comp_id t).symm⟩
  exact ⟨l, by rw [← cancel_mono m, Category.assoc, hl, Category.comp_id, Category.id_comp], hl⟩

end Gluing

/-- Every epimorphism is effective, and stays so after any base change. -/
theorem universally_effectiveEpi {X Y : E} (f : X ⟶ Y) [Epi f] :
    MorphismProperty.universally (fun _ _ f => EffectiveEpi f) f := by
  obtain ⟨Q, π, m, hπ, hm, rfl⟩ := hE.exists_factorization f
  have : Epi m := epi_of_epi π m
  have : IsIso m := hE.isIso m
  intro X' Y' i₁ i₂ f' h
  refine hπ i₁ (i₂ ≫ inv m) f' ⟨⟨?_⟩, ⟨PullbackCone.IsLimit.mk _
    (fun s => h.lift s.fst s.snd ?_) (fun s => ?_) (fun s => ?_) fun s l h₁ h₂ => ?_⟩⟩
  · rw [reassoc_of% h.w, IsIso.hom_inv_id, Category.comp_id]
  · rw [← Category.assoc, ← s.condition, Category.assoc, Category.assoc, IsIso.inv_hom_id,
      Category.comp_id]
  · exact h.lift_fst _ _ _
  · exact h.lift_snd _ _ _
  · exact h.hom_ext (h₁.trans (h.lift_fst _ _ _).symm) (h₂.trans (h.lift_snd _ _ _).symm)

theorem effectiveEpi {X Y : E} (f : X ⟶ Y) [Epi f] : EffectiveEpi f :=
  hE.universally_effectiveEpi f (𝟙 X) (𝟙 Y) f (IsPullback.id_vert f)

/-- Epimorphisms are stable under base change. -/
theorem epi_of_isPullback {P X Y Z : E} {fst : P ⟶ X} {snd : P ⟶ Y} {f : X ⟶ Z} {g : Y ⟶ Z}
    (h : IsPullback fst snd f g) [Epi f] : Epi snd := by
  have : EffectiveEpi snd := hE.universally_effectiveEpi f _ _ _ h.flip
  infer_instance

end Exactness

end CategoryTheory.Giraud
