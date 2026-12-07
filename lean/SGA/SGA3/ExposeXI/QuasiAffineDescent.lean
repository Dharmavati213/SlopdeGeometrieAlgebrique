/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeVIII.FiniteDescent
import SGA.SGA1.ExposeXI.Representability

/-!
# Descent of representability, for schemes covered by quasi-affine open subschemes

* `isEffective_of_quasiAffine_opens`: let `g : S' ⟶ S` be a faithfully flat morphism of finite presentation between affine schemes, and `X'` a
  scheme over `S'` all of whose quasi-compact open subschemes are quasi-affine. Every descent datum on `X'` is effective.
* `exists_descend_of_quasiAffine`: an fpqc sheaf which is represented over `S'` by such a scheme `X'` is represented over `S`.

This is used for the schemes of homomorphisms `Hom(H, G)` (SGA 3 XI 4.2 and 3.11).
-/

universe u

open CategoryTheory Limits Opposite AlgebraicGeometry MorphismProperty
open SGA.SGA1.ExposeXI
open SGA.SGA1

namespace SGA.SGA3.ExposeXI

section Effective

variable {S S' : Scheme.{u}} {g : S' ⟶ S}

/-- The saturation of an open subset. -/
def saturation (D : ExposeVIII.DescentDatum g) (W : Set D.X') : Set D.X' := D.q₂ '' (D.q₁ ⁻¹' W)

lemma subset_saturation (D : ExposeVIII.DescentDatum g) (W : Set D.X') : W ⊆ saturation D W := by
  intro x hx
  obtain ⟨r, h₁, h₂⟩ := D.refl (𝟙 D.X')
  refine ⟨r x, ?_, ?_⟩
  · rw [Set.mem_preimage, ← Scheme.Hom.comp_apply, h₁]
    exact hx
  · rw [← Scheme.Hom.comp_apply, h₂]
    rfl

/-- Two points of `X''` such that the second point of the first pair is the first point of the second pair can be composed. -/
lemma exists_trans_point (D : ExposeVIII.DescentDatum g) (x y : D.X'') (h : D.q₂ x = D.q₁ y) :
    ∃ z : D.X'', D.q₁ z = D.q₁ x ∧ D.q₂ z = D.q₂ y := by
  obtain ⟨w, hw₁, hw₂⟩ := AlgebraicGeometry.Scheme.Pullback.exists_preimage_pullback (f := D.q₂) (g := D.q₁) x y h
  obtain ⟨r, h₁, h₂⟩ := D.trans (pullback.fst D.q₂ D.q₁) (pullback.snd D.q₂ D.q₁) pullback.condition
  refine ⟨r w, ?_, ?_⟩
  · rw [← Scheme.Hom.comp_apply, h₁, Scheme.Hom.comp_apply, hw₁]
  · rw [← Scheme.Hom.comp_apply, h₂, Scheme.Hom.comp_apply, hw₂]

lemma exists_symm_point (D : ExposeVIII.DescentDatum g) (x : D.X'') : ∃ y : D.X'', D.q₁ y = D.q₂ x ∧ D.q₂ y = D.q₁ x := by
  obtain ⟨r, h₁, h₂⟩ := D.symm (𝟙 D.X'')
  refine ⟨r x, ?_, ?_⟩
  · rw [← Scheme.Hom.comp_apply, h₁, Category.id_comp]
  · rw [← Scheme.Hom.comp_apply, h₂, Category.id_comp]

lemma isStable_saturation (D : ExposeVIII.DescentDatum g) (W : Set D.X') : D.IsStable (saturation D W) := by
  ext x
  constructor
  · rintro ⟨y, hy, hyx⟩
    obtain ⟨z, h₁, h₂⟩ := exists_trans_point D y x hyx
    exact ⟨z, by rw [Set.mem_preimage, h₁]; exact hy, h₂⟩
  · rintro ⟨y, hy, hyx⟩
    obtain ⟨x', hx₁, hx₂⟩ := exists_symm_point D x
    obtain ⟨z, h₁, h₂⟩ := exists_trans_point D y x' (hyx.trans hx₁.symm)
    exact ⟨z, by rw [Set.mem_preimage, h₁]; exact hy, h₂.trans hx₂⟩

variable [Surjective g] [Flat g] [LocallyOfFinitePresentation g] [IsAffine S] [IsAffine S']

/-- Let `g : S' ⟶ S` be a faithfully flat morphism of finite presentation between affine schemes, and `X'` a scheme over `S'` all of whose
quasi-compact open subschemes are quasi-affine. Every descent datum on `X'` is effective. -/
theorem isEffective_of_quasiAffine_opens (D : ExposeVIII.DescentDatum g)
    (hqa : ∀ W : D.X'.Opens, IsCompact (W : Set D.X') → W.toScheme.IsQuasiAffine) : D.IsEffective := by
  have hg : QuasiCompact g := inferInstance
  have hop₂ : IsOpenMap D.q₂ := by
    have h1 : UniversallyOpen D.q₂ := MorphismProperty.of_isPullback (P := @UniversallyOpen) D.isPullback₂.flip inferInstance
    exact D.q₂.isOpenMap
  have hqc₁ : QuasiCompact D.q₁ := MorphismProperty.of_isPullback (P := @QuasiCompact) D.isPullback₁.flip inferInstance
  have hopen (W : D.X'.Opens) : IsOpen (saturation D (W : Set D.X')) := hop₂ _ (W.isOpen.preimage D.q₁.continuous)
  have hcomp (W : D.X'.Opens) (hW : IsCompact (W : Set D.X')) : IsCompact (saturation D (W : Set D.X')) :=
    (D.q₁.isCompact_preimage (U := W) hW).image D.q₂.continuous
  let U (x : D.X') : D.X'.Opens := ⟨saturation D (D.X'.affineCover.f (D.X'.affineCover.idx x)).opensRange, hopen _⟩
  have hUc (x : D.X') : IsCompact (U x : Set D.X') := hcomp _ (isAffineOpen_opensRange _).isCompact
  have hUs (x : D.X') : D.IsStable (U x) := isStable_saturation D _
  refine (D.isEffective_iff_forall_isEffective_restrict U hUs ?_).mpr fun x ↦ ?_
  · refine top_unique fun x _ ↦ TopologicalSpace.Opens.mem_iSup.mpr ⟨x, subset_saturation D _ ?_⟩
    exact D.X'.affineCover.covers x
  · have : (D.restrict (hUs x)).X'.IsQuasiAffine := hqa (U x) (hUc x)
    exact (D.restrict (hUs x)).isEffective_of_isQuasiAffine_of_isAffine

end Effective

section Descend

variable {S : Scheme.{u}} {F : (Over S)ᵒᵖ ⥤ Type u} (hF : Presieve.IsSheaf (fpqc S) F)
include hF

set_option backward.isDefEq.respectTransparency.types false in
/-- Let `g : S' ⟶ V` be a faithfully flat morphism of finite presentation between affine `S`-schemes. If the restriction of an fpqc sheaf `F` to the
`S`-schemes over `S'` is represented by a scheme `X'` all of whose quasi-compact open subschemes are quasi-affine, then the restriction of `F` to
the `S`-schemes over `V` is represented by a scheme `X`, and `X' = X ×_V S'`. (`RepresentsOver.descend` is the case where `X'` is affine over
`S'`. The proof is the same, with SGA 1 VIII.7.2 and VIII.7.9 instead of VIII.2.1.) -/
theorem exists_descend_of_quasiAffine {V S' X' : Over S} (g : S' ⟶ V) [Surjective g.left]
    [Flat g.left] [LocallyOfFinitePresentation g.left] [IsAffine V.left] [IsAffine S'.left] {a : X' ⟶ S'}
    (hqa : ∀ W : X'.left.Opens, IsCompact (W : Set X'.left) → W.toScheme.IsQuasiAffine)
    {u' : F.obj (op X')} (h : RepresentsOver F a u') :
    ∃ (X : Over S) (f : X ⟶ V) (u : F.obj (op X)) (k : X' ⟶ X),
      RepresentsOver F f u ∧ IsPullback k.left a.left f.left g.left ∧ F.map k.op u = u' := by
  have hgq : QuasiCompact g.left := inferInstance
  -- The descent datum `q₁, q₂ : X'' ⇉ X'` over `S' ×_V S' ⇉ S'`.
  let p₁ := pullback.fst g.left g.left
  let p₂ := pullback.snd g.left g.left
  let X'' := pullback a.left p₁
  let q₁ : X'' ⟶ X'.left := pullback.fst a.left p₁
  let b : X'' ⟶ pullback g.left g.left := pullback.snd a.left p₁
  have hga : g.left ≫ V.hom = S'.hom := Over.w g
  have haS : a.left ≫ S'.hom = X'.hom := Over.w a
  have hq₁b : q₁ ≫ a.left = b ≫ p₁ := pullback.condition
  have hp : p₁ ≫ g.left = p₂ ≫ g.left := pullback.condition
  have hb' : b ≫ p₂ ≫ S'.hom = q₁ ≫ a.left ≫ S'.hom := by
    rw [← hga, ← reassoc_of% hp, reassoc_of% hq₁b]
  have hb : (b ≫ p₂) ≫ S'.hom = q₁ ≫ X'.hom := by
    rw [Category.assoc, hb', haS]
  let X''ₒ : Over S := Over.mk (q₁ ≫ X'.hom)
  let q₁ₒ : X''ₒ ⟶ X' := CategoryTheory.Over.homMk q₁ rfl
  obtain ⟨q₂ₒ, hq₂a, hq₂u⟩ := h.exists_eq (CategoryTheory.Over.homMk (U := X''ₒ) (b ≫ p₂) hb) (F.map q₁ₒ.op u')
  let q₂ : X'' ⟶ X'.left := q₂ₒ.left
  have hq₂ : q₂ ≫ a.left = b ≫ p₂ := by
    simpa using congrArg CommaMorphism.left hq₂a
  -- Two morphisms to `X'` over `S'` with the same inverse image of `u'` agree.
  have uniq : ∀ {T : Scheme.{u}} (z : T ⟶ S) (x y : T ⟶ X'.left) (hx : x ≫ X'.hom = z)
      (hy : y ≫ X'.hom = z), x ≫ a.left = y ≫ a.left →
      F.map (CategoryTheory.Over.homMk (U := Over.mk z) (V := X') x hx).op u' =
        F.map (CategoryTheory.Over.homMk (U := Over.mk z) (V := X') y hy).op u' → x = y :=
    fun z x y hx hy e e' ↦ congrArg CommaMorphism.left
      (h.ext (Over.OverMorphism.ext (by simpa using e)) e')
  -- The inverse images of `u'` by `q₁` and `q₂` agree.
  have key : ∀ {T : Scheme.{u}} (z : T ⟶ S) (r : T ⟶ X'') (h₁ : (r ≫ q₁) ≫ X'.hom = z)
      (h₂ : (r ≫ q₂) ≫ X'.hom = z),
      F.map (CategoryTheory.Over.homMk (U := Over.mk z) (V := X') (r ≫ q₂) h₂).op u' =
        F.map (CategoryTheory.Over.homMk (U := Over.mk z) (V := X') (r ≫ q₁) h₁).op u' := by
    intro T z r h₁ h₂
    have hr : r ≫ X''ₒ.hom = (Over.mk z).hom := by
      change r ≫ q₁ ≫ X'.hom = z
      rw [← h₁, Category.assoc]
    have e₂ : CategoryTheory.Over.homMk (U := Over.mk z) (V := X') (r ≫ q₂) h₂ =
        CategoryTheory.Over.homMk (U := Over.mk z) (V := X''ₒ) r hr ≫ q₂ₒ := by
      ext; simp [q₂]
    have e₁ : CategoryTheory.Over.homMk (U := Over.mk z) (V := X') (r ≫ q₁) h₁ =
        CategoryTheory.Over.homMk (U := Over.mk z) (V := X''ₒ) r hr ≫ q₁ₒ := by
      ext; simp [q₁ₒ]
    rw [e₂, e₁, map_comp_op_apply, map_comp_op_apply, hq₂u]
  -- `q₂` is characterized by these two properties.
  have char : ∀ {T : Scheme.{u}} (z : T ⟶ S) (r : T ⟶ X'') (y : T ⟶ X'.left)
      (h₁ : (r ≫ q₁) ≫ X'.hom = z) (hy : y ≫ X'.hom = z), y ≫ a.left = r ≫ b ≫ p₂ →
      F.map (CategoryTheory.Over.homMk (U := Over.mk z) (V := X') y hy).op u' =
        F.map (CategoryTheory.Over.homMk (U := Over.mk z) (V := X') (r ≫ q₁) h₁).op u' → r ≫ q₂ = y := by
    intro T z r y h₁ hy e e'
    have h₂ : (r ≫ q₂) ≫ X'.hom = z := by
      rw [← h₁, ← haS]
      simp only [Category.assoc]
      rw [reassoc_of% hq₂, hb']
    exact uniq z _ _ h₂ hy (by rw [Category.assoc, hq₂, e]) ((key z r h₁ h₂).trans e'.symm)
  -- The universal property of the square `q₂, b` (so `q₂` is a base change of `a` along `p₂`).
  have hlift : ∀ {T : Scheme.{u}} (x : T ⟶ X'.left) (c : T ⟶ pullback g.left g.left),
      x ≫ a.left = c ≫ p₂ → ∃ r : T ⟶ X'', r ≫ q₂ = x ∧ r ≫ b = c ∧
        ∀ r' : T ⟶ X'', r' ≫ q₂ = x → r' ≫ b = c → r' = r := by
    intro T x c e
    have hc : (c ≫ p₁) ≫ S'.hom = x ≫ X'.hom := by
      rw [← haS, ← hga]
      simp only [Category.assoc]
      rw [reassoc_of% hp, reassoc_of% e]
    obtain ⟨y, hya, hyu⟩ := h.exists_eq (CategoryTheory.Over.homMk (U := Over.mk (x ≫ X'.hom)) (c ≫ p₁) hc)
      (F.map (CategoryTheory.Over.homMk (U := Over.mk (x ≫ X'.hom)) (V := X') x rfl).op u')
    have hya' : y.left ≫ a.left = c ≫ p₁ := by simpa using congrArg CommaMorphism.left hya
    have hy : y.left ≫ X'.hom = x ≫ X'.hom := Over.w y
    have hy₀ : CategoryTheory.Over.homMk (U := Over.mk (x ≫ X'.hom)) (V := X') y.left hy = y := by ext; rfl
    let r := pullback.lift y.left c hya'
    have hr₁ : r ≫ q₁ = y.left := pullback.lift_fst _ _ _
    have hr₂ : r ≫ b = c := pullback.lift_snd _ _ _
    refine ⟨r, ?_, hr₂, fun r' h₂ hb₂ ↦ ?_⟩
    · have hy' : CategoryTheory.Over.homMk (U := Over.mk (x ≫ X'.hom)) (V := X') (r ≫ q₁)
          (by rw [hr₁, hy]; rfl) = y := by ext; simp [hr₁]
      exact char (x ≫ X'.hom) r x (by rw [hr₁, hy]) rfl (by rw [reassoc_of% hr₂, e])
        (by rw [hy', hyu])
    · have h₁ : (r' ≫ q₁) ≫ X'.hom = x ≫ X'.hom := by
        rw [← hc, ← haS]
        simp only [Category.assoc]
        rw [reassoc_of% hq₁b, reassoc_of% hb₂]
      have h₂' : (r' ≫ q₂) ≫ X'.hom = x ≫ X'.hom := by rw [h₂]
      have e₁ : r' ≫ q₁ = y.left := by
        refine uniq (x ≫ X'.hom) _ _ h₁ hy (by rw [Category.assoc, hq₁b, reassoc_of% hb₂, hya'])
          ?_
        rw [← key (x ≫ X'.hom) r' h₁ h₂', hy₀, hyu]
        congr 2
        ext
        simp [h₂]
      exact pullback.hom_ext (e₁.trans hr₁.symm) (hb₂.trans hr₂.symm)
  have isPullback₂ : IsPullback q₂ b a.left p₂ :=
    IsPullback.of_isLimit (c := PullbackCone.mk q₂ b hq₂) (PullbackCone.IsLimit.mk hq₂
      (fun s ↦ (hlift s.fst s.snd s.condition).choose)
      (fun s ↦ (hlift s.fst s.snd s.condition).choose_spec.1)
      (fun s ↦ (hlift s.fst s.snd s.condition).choose_spec.2.1)
      (fun s m h₁ h₂ ↦ (hlift s.fst s.snd s.condition).choose_spec.2.2 m h₁ h₂))
  have refl : ∀ ⦃T : Scheme.{u}⦄ (x : T ⟶ X'.left), ∃ r : T ⟶ X'', r ≫ q₁ = x ∧ r ≫ q₂ = x := by
    intro T x
    let r := pullback.lift (f := a.left) (g := p₁) x (x ≫ a.left ≫ pullback.diagonal g.left)
      (by simp [p₁])
    have hr₁ : r ≫ q₁ = x := pullback.lift_fst _ _ _
    have hr₂ : r ≫ b = x ≫ a.left ≫ pullback.diagonal g.left := pullback.lift_snd _ _ _
    refine ⟨r, hr₁, char (x ≫ X'.hom) r x (by rw [hr₁]) rfl (by rw [reassoc_of% hr₂]; simp [p₂]) ?_⟩
    congr 2
    ext
    simp [hr₁]
  have trans : ∀ ⦃T : Scheme.{u}⦄ (r r' : T ⟶ X''), r ≫ q₂ = r' ≫ q₁ →
      ∃ r'' : T ⟶ X'', r'' ≫ q₁ = r ≫ q₁ ∧ r'' ≫ q₂ = r' ≫ q₂ := by
    intro T r r' e
    have hc : (r ≫ b ≫ p₁) ≫ g.left = (r' ≫ b ≫ p₂) ≫ g.left := by
      simp only [Category.assoc]
      rw [hp, ← reassoc_of% hq₂, reassoc_of% e, reassoc_of% hq₁b, hp, reassoc_of% hq₂]
    let c := pullback.lift _ _ hc
    let r'' := pullback.lift (f := a.left) (g := p₁) (r ≫ q₁) c (by
      rw [Category.assoc, hq₁b]
      exact (pullback.lift_fst _ _ _).symm)
    have hr₁ : r'' ≫ q₁ = r ≫ q₁ := pullback.lift_fst _ _ _
    have hr₂ : r'' ≫ b = c := pullback.lift_snd _ _ _
    have hq₁₂ : q₂ ≫ X'.hom = q₁ ≫ X'.hom := by rw [← haS, reassoc_of% hq₂, hb']
    have hz₁ : (r' ≫ q₁) ≫ X'.hom = (r ≫ q₁) ≫ X'.hom := by
      rw [← e, Category.assoc, Category.assoc, hq₁₂]
    have hz₂ : (r' ≫ q₂) ≫ X'.hom = (r ≫ q₁) ≫ X'.hom := by
      rw [Category.assoc, hq₁₂, ← Category.assoc, hz₁]
    have hz₃ : (r ≫ q₂) ≫ X'.hom = (r ≫ q₁) ≫ X'.hom := by
      rw [Category.assoc, hq₁₂, Category.assoc]
    refine ⟨r'', hr₁, char ((r ≫ q₁) ≫ X'.hom) r'' (r' ≫ q₂) (by rw [hr₁]) hz₂ ?_ ?_⟩
    · rw [Category.assoc, hq₂, reassoc_of% hr₂]
      exact (pullback.lift_snd _ _ _).symm
    · rw [key _ r' hz₁ hz₂]
      have e₁ : CategoryTheory.Over.homMk (U := Over.mk ((r ≫ q₁) ≫ X'.hom)) (V := X') (r' ≫ q₁) hz₁ =
          CategoryTheory.Over.homMk (r ≫ q₂) hz₃ := by ext; exact e.symm
      have e₂ : CategoryTheory.Over.homMk (U := Over.mk ((r ≫ q₁) ≫ X'.hom)) (V := X') (r'' ≫ q₁)
          (by rw [hr₁]; rfl) = CategoryTheory.Over.homMk (r ≫ q₁) rfl := by ext; exact hr₁
      rw [e₁, key _ r rfl hz₃, e₂]
  -- VIII.2.1: the descent datum is effective.
  let D : ExposeVIII.DescentDatum g.left :=
    { X' := X'.left, a := a.left, X'' := X'', b := b, q₁ := q₁, q₂ := q₂,
      isPullback₁ := IsPullback.of_hasPullback a.left p₁, isPullback₂ := isPullback₂,
      refl := refl,
      symm := ExposeVIII.symm_of_refl_of_trans (IsPullback.of_hasPullback a.left p₁) isPullback₂
        refl trans,
      trans := trans }
  obtain ⟨X₀, f₀, k₀, hpb, hk⟩ := isEffective_of_quasiAffine_opens D hqa
  have hq : IsPullback q₁ q₂ k₀ k₀ := D.isPullback_q₁_q₂ hpb hk
  have hk₀f : k₀ ≫ f₀ = a.left ≫ g.left := hpb.w
  have hfpqc : (@Surjective ⊓ @Flat ⊓ @QuasiCompact : MorphismProperty Scheme.{u}) k₀ :=
    MorphismProperty.of_isPullback hpb.flip ⟨⟨‹_›, ‹_›⟩, ‹_›⟩
  have : Surjective k₀ := hfpqc.1.1
  have : Flat k₀ := hfpqc.1.2
  have : QuasiCompact k₀ := hfpqc.2
  let X : Over S := Over.mk (f₀ ≫ V.hom)
  let f : X ⟶ V := CategoryTheory.Over.homMk f₀ rfl
  let k : X' ⟶ X := CategoryTheory.Over.homMk k₀ (by
    change k₀ ≫ f₀ ≫ V.hom = X'.hom
    rw [reassoc_of% hk₀f, hga, haS])
  have : Surjective k.left := ‹Surjective k₀›
  have : Flat k.left := ‹Flat k₀›
  have : QuasiCompact k.left := ‹QuasiCompact k₀›
  -- The universal section descends to `X`.
  obtain ⟨u, hu⟩ := exists_descend_of_fpqc hF k u' fun Z φ ψ e ↦ by
    have e' : φ.left ≫ k₀ = ψ.left ≫ k₀ := by simpa [k] using congrArg CommaMorphism.left e
    let r := hq.lift φ.left ψ.left e'
    have hr : r ≫ X''ₒ.hom = Z.hom := by
      change r ≫ q₁ ≫ X'.hom = Z.hom
      rw [hq.lift_fst_assoc, Over.w φ]
    have e₁ : φ = CategoryTheory.Over.homMk r hr ≫ q₁ₒ := by ext; simp [q₁ₒ, r]
    have e₂ : ψ = CategoryTheory.Over.homMk r hr ≫ q₂ₒ := by
      ext
      exact (hq.lift_snd φ.left ψ.left e').symm
    rw [e₁, e₂, map_comp_op_apply, map_comp_op_apply, hq₂u]
  have hX'k : ∀ {T : Scheme.{u}} (y : T ⟶ X'.left), y ≫ X'.hom = (y ≫ k₀) ≫ X.hom := by
    intro T y
    rw [Category.assoc]
    exact congrArg (y ≫ ·) (Over.w k).symm
  -- Injectivity.
  have hinj : ∀ ⦃Z : Over S⦄ (φ ψ : Z ⟶ X), φ ≫ f = ψ ≫ f →
      F.map φ.op u = F.map ψ.op u → φ = ψ := by
    intro Z φ ψ e e'
    have ef : φ.left ≫ f₀ = ψ.left ≫ f₀ := by simpa [f] using congrArg CommaMorphism.left e
    let π := pullback.fst (φ.left ≫ f₀) g.left
    let t' := pullback.snd (φ.left ≫ f₀) g.left
    have hπ : (@Surjective ⊓ @Flat ⊓ @QuasiCompact : MorphismProperty Scheme.{u}) π :=
      MorphismProperty.pullback_fst _ _ ⟨⟨‹_›, ‹_›⟩, ‹_›⟩
    have : Surjective π := hπ.1.1
    have : Flat π := hπ.1.2
    have : QuasiCompact π := hπ.2
    have hφ : (π ≫ φ.left) ≫ f₀ = t' ≫ g.left := by
      rw [Category.assoc]
      exact pullback.condition
    have hψ : (π ≫ ψ.left) ≫ f₀ = t' ≫ g.left := by
      rw [Category.assoc, ← ef]
      exact pullback.condition
    let φ' := hpb.lift (π ≫ φ.left) t' hφ
    let ψ' := hpb.lift (π ≫ ψ.left) t' hψ
    have hφZ : φ' ≫ X'.hom = π ≫ Z.hom := by
      rw [hX'k, hpb.lift_fst, Category.assoc, Over.w φ]
    have hψZ : ψ' ≫ X'.hom = π ≫ Z.hom := by
      rw [hX'k, hpb.lift_fst, Category.assoc, Over.w ψ]
    let πₒ : Over.mk (π ≫ Z.hom) ⟶ Z := CategoryTheory.Over.homMk π rfl
    have hφk : CategoryTheory.Over.homMk (U := Over.mk (π ≫ Z.hom)) (V := X') φ' hφZ ≫ k = πₒ ≫ φ := by
      ext
      exact hpb.lift_fst _ _ _
    have hψk : CategoryTheory.Over.homMk (U := Over.mk (π ≫ Z.hom)) (V := X') ψ' hψZ ≫ k = πₒ ≫ ψ := by
      ext
      exact hpb.lift_fst _ _ _
    have hφψ : φ' = ψ' := uniq (π ≫ Z.hom) φ' ψ' hφZ hψZ
      (by rw [hpb.lift_snd, hpb.lift_snd]) (by
        rw [← hu, ← map_comp_op_apply, ← map_comp_op_apply, hφk, hψk, map_comp_op_apply,
          map_comp_op_apply, e'])
    ext
    rw [← cancel_epi π, ← hpb.lift_fst (π ≫ φ.left) t' hφ, ← hpb.lift_fst (π ≫ ψ.left) t' hψ]
    exact congrArg (· ≫ k₀) hφψ
  refine ⟨X, f, u, k, ?_, hpb, hu⟩
  intro Z t
  refine ⟨fun φ ψ e ↦ Subtype.ext (hinj φ.1 ψ.1 (φ.2.trans ψ.2.symm) e), fun s ↦ ?_⟩
  -- Surjectivity.
  let π := pullback.fst t.left g.left
  let t' := pullback.snd t.left g.left
  have hπ : (@Surjective ⊓ @Flat ⊓ @QuasiCompact : MorphismProperty Scheme.{u}) π :=
    MorphismProperty.pullback_fst _ _ ⟨⟨‹_›, ‹_›⟩, ‹_›⟩
  have : Surjective π := hπ.1.1
  have : Flat π := hπ.1.2
  have : QuasiCompact π := hπ.2
  let Z' : Over S := Over.mk (π ≫ Z.hom)
  let πₒ : Z' ⟶ Z := CategoryTheory.Over.homMk π rfl
  have : Surjective πₒ.left := ‹Surjective π›
  have : Flat πₒ.left := ‹Flat π›
  have : QuasiCompact πₒ.left := ‹QuasiCompact π›
  have hπt : π ≫ t.left = t' ≫ g.left := pullback.condition
  have ht' : t' ≫ S'.hom = Z'.hom := by
    change t' ≫ S'.hom = π ≫ Z.hom
    rw [← hga, ← reassoc_of% hπt, Over.w t]
  obtain ⟨x, hxa, hxu⟩ := h.exists_eq (CategoryTheory.Over.homMk (U := Z') t' ht') (F.map πₒ.op s)
  have hxa' : x.left ≫ a.left = t' := by simpa using congrArg CommaMorphism.left hxa
  obtain ⟨y, hydef⟩ : ∃ y, x.left ≫ k₀ = y := ⟨_, rfl⟩
  have hy : y ≫ f₀ = π ≫ t.left := by
    rw [← hydef, Category.assoc, hk₀f, reassoc_of% hxa', hπt]
  have hyX : y ≫ X.hom = π ≫ Z.hom := by
    rw [← hydef, ← hX'k]
    exact Over.w x
  have hdesc : ∀ {T : Scheme.{u}} (α β : T ⟶ Z'.left), α ≫ π = β ≫ π → α ≫ y = β ≫ y := by
    intro T α β e
    have hα : (α ≫ y) ≫ X.hom = α ≫ π ≫ Z.hom := by rw [Category.assoc, hyX]
    have hβ : (β ≫ y) ≫ X.hom = α ≫ π ≫ Z.hom := by rw [Category.assoc, hyX, reassoc_of% e]
    have hα' : α ≫ Z'.hom = α ≫ π ≫ Z.hom := rfl
    have hβ' : β ≫ Z'.hom = α ≫ π ≫ Z.hom := by
      change β ≫ π ≫ Z.hom = _
      rw [reassoc_of% e]
    have eα : CategoryTheory.Over.homMk (U := Over.mk (α ≫ π ≫ Z.hom)) (V := X) (α ≫ y) hα =
        CategoryTheory.Over.homMk (U := Over.mk (α ≫ π ≫ Z.hom)) (V := Z') α hα' ≫ x ≫ k := by
      ext; simp [← hydef, k]
    have eβ : CategoryTheory.Over.homMk (U := Over.mk (α ≫ π ≫ Z.hom)) (V := X) (β ≫ y) hβ =
        CategoryTheory.Over.homMk (U := Over.mk (α ≫ π ≫ Z.hom)) (V := Z') β hβ' ≫ x ≫ k := by
      ext; simp [← hydef, k]
    have eπ : CategoryTheory.Over.homMk (U := Over.mk (α ≫ π ≫ Z.hom)) (V := Z') α hα' ≫ πₒ =
        CategoryTheory.Over.homMk (U := Over.mk (α ≫ π ≫ Z.hom)) (V := Z') β hβ' ≫ πₒ := by
      ext; exact e
    have hf : CategoryTheory.Over.homMk (U := Over.mk (α ≫ π ≫ Z.hom)) (V := X) (α ≫ y) hα ≫ f =
        CategoryTheory.Over.homMk (U := Over.mk (α ≫ π ≫ Z.hom)) (V := X) (β ≫ y) hβ ≫ f := by
      ext
      change (α ≫ y) ≫ f₀ = (β ≫ y) ≫ f₀
      rw [Category.assoc, Category.assoc, hy, reassoc_of% e]
    have hu' : F.map (CategoryTheory.Over.homMk (U := Over.mk (α ≫ π ≫ Z.hom)) (V := X)
        (α ≫ y) hα).op u = F.map (CategoryTheory.Over.homMk (U := Over.mk (α ≫ π ≫ Z.hom))
        (V := X) (β ≫ y) hβ).op u := by
      rw [eα, eβ, map_comp_op_apply, map_comp_op_apply, map_comp_op_apply, map_comp_op_apply, hu,
        hxu, ← map_comp_op_apply, ← map_comp_op_apply, eπ]
    exact congrArg CommaMorphism.left (hinj _ _ hf hu')
  let φ₀ := EffectiveEpi.desc π y hdesc
  have hφ₀ : π ≫ φ₀ = y := EffectiveEpi.fac π y hdesc
  have hφ₀f : φ₀ ≫ f₀ = t.left := by rw [← cancel_epi π, reassoc_of% hφ₀, hy]
  let φ : Z ⟶ X := CategoryTheory.Over.homMk φ₀ (by
    change φ₀ ≫ f₀ ≫ V.hom = Z.hom
    rw [reassoc_of% hφ₀f, Over.w t])
  refine ⟨⟨φ, by ext; exact hφ₀f⟩, ?_⟩
  apply eq_of_map_eq_of_fpqc hF πₒ
  have hπφ : πₒ ≫ φ = x ≫ k := by ext; exact hφ₀.trans hydef.symm
  change F.map πₒ.op (F.map φ.op u) = _
  rw [← map_comp_op_apply, hπφ, map_comp_op_apply, hu, hxu]

end Descend

end SGA.SGA3.ExposeXI
