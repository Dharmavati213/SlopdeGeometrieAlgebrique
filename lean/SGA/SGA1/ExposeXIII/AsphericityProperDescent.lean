/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeIX.EffectiveDescentGeneral

/-!
# SGA 1, Exposé XIII, 3.3: descent of a covering of the generic fibre

Let `j : V ⟶ Z` be a morphism (in 3.3, the inclusion of the generic fibre), and `p : Y ⟶ Z` proper, surjective and of finite presentation.
Let `E` be an étale covering of `V` such that `E ×_Z Y` is the restriction of an étale covering `Q` of `Y`.

If the sections of étale coverings extend uniquely from the part over `V` to the whole of `Y`, `Y ×_Z Y` and `Y ×_Z Y ×_Z Y`, then `Q` has a
descent datum, so it comes from a covering `X` of `Z` (IX 4.12). If `X` has a section, `E` has a section (`exists_section_of_isPullback`).

In SGA, this is the diagram at the end of the proof of 3.3, written with stacks.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry

-- See the comment in `SGA.Foundations.Etale.Functoriality`.
set_option backward.isDefEq.respectTransparency false

namespace SGA.SGA1.ExposeXIII

open SGA.SGA1.ExposeIX (DescentDatum etaleCovering)

section Extends

variable {TV T : Scheme.{u}} {i : TV ⟶ T}

/-- The sections over `TV` of the étale coverings of `T` extend uniquely to `T`. -/
def ExtendsCoveringSections (i : TV ⟶ T) : Prop :=
  ∀ (E : Scheme.{u}) (e : E ⟶ T) [IsFinite e] [Etale e] (s' : TV ⟶ E), s' ≫ e = i → ∃! s : T ⟶ E, s ≫ e = 𝟙 T ∧ i ≫ s = s'

/-- The maps from `TV` to an étale covering of a `T`-scheme extend uniquely to `T`. -/
lemma ExtendsCoveringSections.existsUnique (h : ExtendsCoveringSections i) {Q Y : Scheme.{u}} (q : Q ⟶ Y) [IsFinite q] [Etale q] (y : T ⟶ Y)
    (φ : TV ⟶ Q) (hφ : φ ≫ q = i ≫ y) : ∃! ψ : T ⟶ Q, ψ ≫ q = y ∧ i ≫ ψ = φ := by
  obtain ⟨s, ⟨hs₁, hs₂⟩, hs⟩ := h (pullback q y) (pullback.snd q y) (pullback.lift φ i hφ) (pullback.lift_snd _ _ _)
  refine ⟨s ≫ pullback.fst q y, ⟨?_, ?_⟩, fun ψ ⟨hψ₁, hψ₂⟩ ↦ ?_⟩
  · rw [Category.assoc, pullback.condition, reassoc_of% hs₁]
  · rw [reassoc_of% hs₂, pullback.lift_fst]
  · have h₁ : ψ ≫ q = 𝟙 T ≫ y := by rw [hψ₁, Category.id_comp]
    have h₂ : pullback.lift ψ (𝟙 T) h₁ = s := hs _ ⟨pullback.lift_snd _ _ _, by
      apply pullback.hom_ext
      · rw [Category.assoc, pullback.lift_fst, pullback.lift_fst, hψ₂]
      · rw [Category.assoc, pullback.lift_snd, pullback.lift_snd, Category.comp_id]⟩
    rw [← h₂, pullback.lift_fst]

end Extends

section Descent

variable {V Z Y Q E : Scheme.{u}} {j : V ⟶ Z} {p : Y ⟶ Z} {q : Q ⟶ Y} {e : E ⟶ V} {w : pullback (e ≫ j) p ⟶ Q}

variable (p q e j w) in
/-- The point `x` of `Q` corresponds to the point `ε` of `E`. -/
def Corresponds {T : Scheme.{u}} (ε : T ⟶ E) (x : T ⟶ Q) : Prop :=
  ∃ h : ε ≫ e ≫ j = (x ≫ q) ≫ p, pullback.lift ε (x ≫ q) h ≫ w = x

lemma Corresponds.comp {T T' : Scheme.{u}} {ε : T ⟶ E} {x : T ⟶ Q} (h : Corresponds j p q e w ε x) (t : T' ⟶ T) :
    Corresponds j p q e w (t ≫ ε) (t ≫ x) := by
  obtain ⟨h₁, h₂⟩ := h
  have h₃ : (t ≫ ε) ≫ e ≫ j = ((t ≫ x) ≫ q) ≫ p := by
    rw [Category.assoc, h₁]
    simp only [Category.assoc]
  have h₄ : pullback.lift (t ≫ ε) ((t ≫ x) ≫ q) h₃ = t ≫ pullback.lift ε (x ≫ q) h₁ := by
    apply pullback.hom_ext
    · simp
    · simp
  exact ⟨h₃, by rw [h₄, Category.assoc, h₂]⟩

lemma Corresponds.eq_right {T : Scheme.{u}} {ε : T ⟶ E} {x x' : T ⟶ Q} (h : Corresponds j p q e w ε x) (h' : Corresponds j p q e w ε x')
    (hx : x ≫ q = x' ≫ q) : x = x' := by
  obtain ⟨h₁, h₂⟩ := h
  obtain ⟨h₁', h₂'⟩ := h'
  rw [← h₂, ← h₂']
  congr 1
  apply pullback.hom_ext
  · simp
  · simpa using hx

variable (hw₁ : w ≫ q = pullback.snd (e ≫ j) p) (hw₂ : IsPullback w (pullback.fst (e ≫ j) p ≫ e) (q ≫ p) j)

include hw₂ in
lemma Corresponds.eq_left {T : Scheme.{u}} {ε ε' : T ⟶ E} {x : T ⟶ Q} (h : Corresponds j p q e w ε x) (h' : Corresponds j p q e w ε' x)
    (hx : ε ≫ e = ε' ≫ e) : ε = ε' := by
  obtain ⟨h₁, h₂⟩ := h
  obtain ⟨h₁', h₂'⟩ := h'
  have h₃ : pullback.lift ε (x ≫ q) h₁ = pullback.lift ε' (x ≫ q) h₁' := by
    apply hw₂.hom_ext
    · rw [h₂, h₂']
    · simpa using hx
  have h₄ := congrArg (· ≫ pullback.fst (e ≫ j) p) h₃
  simpa using h₄

include hw₁ hw₂ in
lemma exists_corresponds_left {T : Scheme.{u}} (x : T ⟶ Q) (v : T ⟶ V) (h : x ≫ q ≫ p = v ≫ j) :
    ∃ ε : T ⟶ E, ε ≫ e = v ∧ Corresponds j p q e w ε x := by
  have h₁ : hw₂.lift x v h ≫ w = x := hw₂.lift_fst _ _ _
  have h₂ : hw₂.lift x v h ≫ pullback.fst (e ≫ j) p ≫ e = v := hw₂.lift_snd _ _ _
  have h₃ : hw₂.lift x v h ≫ pullback.snd (e ≫ j) p = x ≫ q := by rw [← hw₁, reassoc_of% h₁]
  refine ⟨hw₂.lift x v h ≫ pullback.fst (e ≫ j) p, by rw [Category.assoc, h₂], ?_, ?_⟩
  · rw [Category.assoc, reassoc_of% h₂, Category.assoc, h]
  · refine Eq.trans ?_ h₁
    congr 1
    apply pullback.hom_ext
    · simp
    · rw [pullback.lift_snd, h₃]

include hw₁ in
lemma exists_corresponds_right {T : Scheme.{u}} (ε : T ⟶ E) (y : T ⟶ Y) (h : ε ≫ e ≫ j = y ≫ p) :
    ∃ x : T ⟶ Q, x ≫ q = y ∧ Corresponds j p q e w ε x := by
  have h₁ : (pullback.lift ε y h ≫ w) ≫ q = y := by rw [Category.assoc, hw₁, pullback.lift_snd]
  refine ⟨pullback.lift ε y h ≫ w, h₁, by rw [h₁, h], ?_⟩
  congr 1
  apply pullback.hom_ext
  · simp
  · rw [pullback.lift_snd, pullback.lift_snd, h₁]

variable [IsFinite q] [Etale q]

include hw₁ hw₂ in
/-- The descent datum on `Q`. -/
theorem exists_descentDatum_corresponds (h₁ : ExtendsCoveringSections (pullback.fst (q ≫ p) j))
    (h₂ : ExtendsCoveringSections (pullback.fst (pullback.snd (q ≫ p) p ≫ p) j))
    (h₃ : ExtendsCoveringSections (pullback.fst (pullback.snd (pullback.snd (q ≫ p) p ≫ p) p ≫ p) j)) :
    ∃ D : DescentDatum p q, ∀ (T : Scheme.{u}) (k : T ⟶ pullback (q ≫ p) p) (ε : T ⟶ E), Corresponds j p q e w ε (k ≫ pullback.fst (q ≫ p) p) →
      Corresponds j p q e w ε (k ≫ D.act) := by
  let R := pullback (q ≫ p) p
  let r : R ⟶ Z := pullback.snd (q ≫ p) p ≫ p
  have hcond : pullback.fst (q ≫ p) p ≫ q ≫ p = pullback.snd (q ≫ p) p ≫ p := pullback.condition
  -- the action over `V`
  obtain ⟨ε₀, hε₀, hx₀⟩ := exists_corresponds_left hw₁ hw₂ (pullback.fst r j ≫ pullback.fst (q ≫ p) p) (pullback.snd r j) (by
    rw [Category.assoc, hcond]
    exact pullback.condition)
  obtain ⟨φ, hφ, hφ'⟩ := exists_corresponds_right hw₁ ε₀ (pullback.fst r j ≫ pullback.snd (q ≫ p) p) (by
    rw [reassoc_of% hε₀, Category.assoc]
    exact pullback.condition.symm)
  obtain ⟨act, ⟨hact₁, hact₂⟩, -⟩ := h₂.existsUnique q (pullback.snd (q ≫ p) p) φ hφ
  -- it keeps the point of `E`
  have key (T : Scheme.{u}) (k : T ⟶ R) (ε : T ⟶ E) (h : Corresponds j p q e w ε (k ≫ pullback.fst (q ≫ p) p)) :
      Corresponds j p q e w ε (k ≫ act) := by
    have hv : k ≫ r = (ε ≫ e) ≫ j := by
      have h₄ : ε ≫ e ≫ j = ((k ≫ pullback.fst (q ≫ p) p) ≫ q) ≫ p := h.1
      rw [Category.assoc, h₄]
      simp only [Category.assoc, hcond, r]
    let kV : T ⟶ pullback r j := pullback.lift k (ε ≫ e) hv
    have hk₁ : kV ≫ pullback.fst r j = k := pullback.lift_fst _ _ _
    have hk₂ : kV ≫ pullback.snd r j = ε ≫ e := pullback.lift_snd _ _ _
    have h₅ : kV ≫ ε₀ = ε := by
      have h₆ := hx₀.comp kV
      rw [reassoc_of% hk₁] at h₆
      exact h₆.eq_left hw₂ h (by rw [Category.assoc, hε₀, hk₂])
    have h₇ := hφ'.comp kV
    rwa [h₅, ← hact₂, reassoc_of% hk₁] at h₇
  refine ⟨⟨act, hact₁, ?_, ?_⟩, key⟩
  · -- the unit
    let i := pullback.fst (q ≫ p) j
    obtain ⟨ε, hε, hx⟩ := exists_corresponds_left hw₁ hw₂ i (pullback.snd (q ≫ p) j) pullback.condition
    let l : Q ⟶ R := pullback.lift (𝟙 Q) q (by simp)
    have hl : l ≫ pullback.fst (q ≫ p) p = 𝟙 Q := pullback.lift_fst _ _ _
    have hl' : l ≫ pullback.snd (q ≫ p) p = q := pullback.lift_snd _ _ _
    have h₄ : Corresponds j p q e w ε ((i ≫ l) ≫ act) := key _ (i ≫ l) ε (by rwa [Category.assoc, hl, Category.comp_id])
    have hq : (l ≫ act) ≫ q = q := by rw [Category.assoc, hact₁, hl']
    have h₅ : i ≫ l ≫ act = i := by
      rw [← Category.assoc]
      exact h₄.eq_right hx (by rw [Category.assoc, Category.assoc, hact₁, hl'])
    exact (h₁.existsUnique q q i rfl).unique ⟨hq, h₅⟩ ⟨Category.id_comp q, Category.comp_id i⟩
  · -- the associativity
    let R₂ := pullback (pullback.snd (q ≫ p) p ≫ p) p
    let i : pullback (pullback.snd (pullback.snd (q ≫ p) p ≫ p) p ≫ p) j ⟶ R₂ := pullback.fst _ _
    have hcond₂ : pullback.fst (pullback.snd (q ≫ p) p ≫ p) p ≫ pullback.snd (q ≫ p) p ≫ p = pullback.snd (pullback.snd (q ≫ p) p ≫ p) p ≫ p :=
      pullback.condition
    have hcondj : i ≫ pullback.snd (pullback.snd (q ≫ p) p ≫ p) p ≫ p = pullback.snd _ _ ≫ j := pullback.condition
    let x := i ≫ pullback.fst (pullback.snd (q ≫ p) p ≫ p) p ≫ pullback.fst (q ≫ p) p
    obtain ⟨ε, hε, hx⟩ := exists_corresponds_left hw₁ hw₂ x (pullback.snd _ _) (by
      rw [Category.assoc, Category.assoc, hcond, hcond₂, hcondj])
    let l₁ : R₂ ⟶ R := pullback.lift (f := q ≫ p) (g := p) (pullback.fst (pullback.snd (q ≫ p) p ≫ p) p ≫ act)
      (pullback.snd (pullback.snd (q ≫ p) p ≫ p) p) (by rw [Category.assoc, reassoc_of% hact₁, hcond₂])
    let l₂ : R₂ ⟶ R := pullback.lift (f := q ≫ p) (g := p) (pullback.fst (pullback.snd (q ≫ p) p ≫ p) p ≫ pullback.fst (q ≫ p) p)
      (pullback.snd (pullback.snd (q ≫ p) p ≫ p) p) (by rw [Category.assoc, hcond, hcond₂])
    have hl₁ : l₁ ≫ pullback.fst (q ≫ p) p = pullback.fst (pullback.snd (q ≫ p) p ≫ p) p ≫ act := pullback.lift_fst _ _ _
    have hl₁' : l₁ ≫ pullback.snd (q ≫ p) p = pullback.snd (pullback.snd (q ≫ p) p ≫ p) p := pullback.lift_snd _ _ _
    have hl₂ : l₂ ≫ pullback.fst (q ≫ p) p = pullback.fst (pullback.snd (q ≫ p) p ≫ p) p ≫ pullback.fst (q ≫ p) p := pullback.lift_fst _ _ _
    have hl₂' : l₂ ≫ pullback.snd (q ≫ p) p = pullback.snd (pullback.snd (q ≫ p) p ≫ p) p := pullback.lift_snd _ _ _
    have e₁ : Corresponds j p q e w ε ((i ≫ pullback.fst (pullback.snd (q ≫ p) p ≫ p) p) ≫ act) := key _ _ ε (by rwa [Category.assoc])
    have e₂ : Corresponds j p q e w ε ((i ≫ l₁) ≫ act) := key _ _ ε (by rwa [Category.assoc, hl₁, ← Category.assoc])
    have e₃ : Corresponds j p q e w ε ((i ≫ l₂) ≫ act) := key _ _ ε (by rwa [Category.assoc, hl₂])
    have hq₁ : (l₁ ≫ act) ≫ q = pullback.snd (pullback.snd (q ≫ p) p ≫ p) p := by rw [Category.assoc, hact₁, hl₁']
    have hq₂ : (l₂ ≫ act) ≫ q = pullback.snd (pullback.snd (q ≫ p) p ≫ p) p := by rw [Category.assoc, hact₁, hl₂']
    have h₄ : i ≫ l₁ ≫ act = i ≫ l₂ ≫ act := by
      rw [← Category.assoc, ← Category.assoc]
      refine e₂.eq_right e₃ ?_
      rw [Category.assoc, Category.assoc, Category.assoc, Category.assoc, hact₁, hl₁', hl₂']
    exact (h₃.existsUnique q (pullback.snd (pullback.snd (q ≫ p) p ≫ p) p) (i ≫ l₂ ≫ act)
      (by rw [Category.assoc, hq₂])).unique ⟨hq₁, h₄⟩ ⟨hq₂, rfl⟩

include hw₁ hw₂ in
/-- Suppose that the sections of étale coverings extend uniquely, and that each surjective étale covering of `Z` has a section. If the étale
covering `E` of `V` becomes over `Y` the restriction of a surjective covering of `Y`, it has a section. -/
theorem exists_section_of_isPullback [Etale e] [IsProper p] [Surjective p] [LocallyOfFinitePresentation p] (hq : Surjective q)
    (h₁ : ExtendsCoveringSections (pullback.fst (q ≫ p) j))
    (h₂ : ExtendsCoveringSections (pullback.fst (pullback.snd (q ≫ p) p ≫ p) j))
    (h₃ : ExtendsCoveringSections (pullback.fst (pullback.snd (pullback.snd (q ≫ p) p ≫ p) p ≫ p) j))
    (hsec : ∀ (X : Scheme.{u}) (b : X ⟶ Z) [IsFinite b] [Etale b] [Surjective b], ∃ σ : Z ⟶ X, σ ≫ b = 𝟙 Z) : ∃ s : V ⟶ E, s ≫ e = 𝟙 V := by
  obtain ⟨D, hD⟩ := exists_descentDatum_corresponds hw₁ hw₂ h₁ h₂ h₃
  obtain ⟨X, b, v, hb, hv, hact⟩ := (ExposeIX.isEffectiveDescentMorphism_of_isProper_of_locallyOfFinitePresentation p).2 q D
    ⟨inferInstance, inferInstance⟩
  have hbf : IsFinite b := hb.1
  have hbe : Etale b := hb.2
  have hbs : Surjective b := by
    have h₄ : Surjective (v ≫ b) := by rw [hv.w]; infer_instance
    exact Surjective.of_comp v b
  obtain ⟨σ, hσ⟩ := hsec X b
  let τ : Y ⟶ Q := hv.lift (p ≫ σ) (𝟙 Y) (by rw [Category.assoc, hσ, Category.comp_id, Category.id_comp])
  have hτ₁ : τ ≫ v = p ≫ σ := hv.lift_fst _ _ _
  have hτ₂ : τ ≫ q = 𝟙 Y := hv.lift_snd _ _ _
  -- the section over `Y`
  let g : pullback p j ⟶ V := pullback.snd p j
  let y : pullback (𝟙 V) g ⟶ Y := pullback.snd (𝟙 V) g ≫ pullback.fst p j
  have hy : y ≫ p = pullback.fst (𝟙 V) g ≫ j := by
    have h₄ : pullback.fst (𝟙 V) g ≫ 𝟙 V = pullback.snd (𝟙 V) g ≫ pullback.snd p j := pullback.condition
    rw [Category.comp_id] at h₄
    rw [Category.assoc, pullback.condition, h₄, Category.assoc]
  obtain ⟨φ, hφ, hφx⟩ := exists_corresponds_left hw₁ hw₂ (y ≫ τ) (pullback.fst (𝟙 V) g) (by rw [Category.assoc, reassoc_of% hτ₂, hy])
  -- it does not depend on the point of `Y`
  let K := pullback (pullback.fst (𝟙 V) g) (pullback.fst (𝟙 V) g)
  let a₁ : K ⟶ pullback (𝟙 V) g := pullback.fst _ _
  let a₂ : K ⟶ pullback (𝟙 V) g := pullback.snd _ _
  have ha : a₁ ≫ pullback.fst (𝟙 V) g = a₂ ≫ pullback.fst (𝟙 V) g := pullback.condition
  have hay : (a₁ ≫ y) ≫ p = (a₂ ≫ y) ≫ p := by
    have h₄ (a : K ⟶ pullback (𝟙 V) g) : (a ≫ y) ≫ p = (a ≫ pullback.fst (𝟙 V) g) ≫ j :=
      (Category.assoc _ _ _).trans ((congrArg (a ≫ ·) hy).trans (Category.assoc _ _ _).symm)
    rw [h₄, h₄, ha]
  have hker : a₁ ≫ φ = a₂ ≫ φ := by
    let k : K ⟶ pullback (q ≫ p) p := pullback.lift (a₁ ≫ y ≫ τ) (a₂ ≫ y) (by
      rw [← hay]
      simp only [Category.assoc]
      rw [reassoc_of% hτ₂])
    have hk₁ : k ≫ pullback.fst (q ≫ p) p = a₁ ≫ y ≫ τ := pullback.lift_fst _ _ _
    have hk₂ : k ≫ pullback.snd (q ≫ p) p = a₂ ≫ y := pullback.lift_snd _ _ _
    have h₄ : k ≫ D.act = a₂ ≫ y ≫ τ := by
      apply hv.hom_ext
      · rw [Category.assoc, hact, reassoc_of% hk₁]
        simp only [Category.assoc, hτ₁]
        simpa only [Category.assoc] using congrArg (· ≫ σ) hay
      · rw [Category.assoc, D.act_comp, hk₂]
        simp only [Category.assoc, hτ₂, Category.comp_id]
    have h₅ : Corresponds j p q e w (a₁ ≫ φ) (k ≫ D.act) := hD K k _ (by rw [hk₁]; exact hφx.comp a₁)
    rw [h₄] at h₅
    exact h₅.eq_left hw₂ (hφx.comp a₂) (by rw [Category.assoc, Category.assoc, hφ, ha])
  have hgd : ExposeIX.IsDescentMorphism etaleCovering g := ExposeIX.isDescentMorphism_of_isProper
  have hgd' : ExposeIX.IsDescentMorphism @Etale g := ExposeIX.isDescentMorphism_etale g
  obtain ⟨s, ⟨hs, -⟩, -⟩ := hgd' (𝟙 V) e inferInstance inferInstance φ (by rw [hφ, Category.comp_id]) hker
  exact ⟨s, hs⟩

end Descent

end SGA.SGA1.ExposeXIII
