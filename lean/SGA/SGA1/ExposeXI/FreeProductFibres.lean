/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import Mathlib.AlgebraicGeometry.AlgClosed.Basic
import Mathlib.AlgebraicGeometry.Geometrically.Connected
import SGA.SGA1.ExposeXI.FreeProductQuotient

/-!
# The quotient of a product by a finite group: fibres and coverings

We keep the notations of `FreeProductQuotient`: `X = (V' ×_S W)/G` is a scheme over `B`.

* `geometricallyConnected_toBase`: the fibres of `X ⟶ B` are geometrically connected if `V'` is, and if
  `G` permutes the points of the fibres of `W ⟶ B` transitively.
* `isPullback_special`: a point `s₀` of `W` over `S` that is fixed by `G` gives a morphism `V ⟶ X`. The
  inverse image of the covering `V' ×_S W ⟶ X` is `V' ⟶ V`.
* `not_exists_section`: if `V'` is connected and `G` is not trivial, `V' ⟶ V` has no section.
* `not_exists_iso_pullback`: so the covering `V' ×_S W ⟶ X` does not come from a covering of `B`, if `S`
  is the spectrum of a separably closed field.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry

namespace SGA.SGA1.ExposeXI.FreeProduct

open ExposeV

/-- A finite surjective morphism has points over every point with values in an algebraically closed
field. -/
lemma exists_lift_of_isFinite {W B : Scheme.{u}} (w : W ⟶ B) [IsFinite w] [Surjective w]
    {L : Type u} [Field L] [IsAlgClosed L] (t : Spec (.of L) ⟶ B) :
    ∃ s : Spec (.of L) ⟶ W, s ≫ w = t := by
  let P := pullback w t
  have hne : Nonempty P := ⟨((pullback.snd w t).surjective default).choose⟩
  have hc : CompactSpace P := QuasiCompact.compactSpace_of_compactSpace (pullback.snd w t)
  obtain ⟨x, -, hx⟩ := (isClosed_univ (X := P)).exists_closed_singleton Set.univ_nonempty
  have hσ := pointOfClosedPoint_comp (pullback.snd w t) x hx
  exact ⟨pointOfClosedPoint (pullback.snd w t) x hx ≫ pullback.fst w t, by
    rw [Category.assoc, pullback.condition, ← Category.assoc, hσ, Category.id_comp]⟩

section Construction

variable {G : Type*} [Group G] {S V' V W B : Scheme.{u}} {v : V ⟶ S} {b : B ⟶ S}
  {q : V' ⟶ V} {w : W ⟶ B} {T : G → (V' ⟶ V')} {R : G → (W ⟶ W)}
  (hT : IsRightAction T) (hTq : ∀ g, T g ≫ q = q) (hR : IsRightAction R) (hRw : ∀ g, R g ≫ w = w)
  [Finite G] [IsFinite q] [IsFinite w]

include hT hR in
/-- The fibres of `X ⟶ B` are geometrically connected. -/
theorem geometricallyConnected_toBase [GeometricallyConnected (q ≫ v)] [Surjective w]
    (htrans : ∀ (Ω : Type u) [Field Ω] (z z' : Spec (.of Ω) ⟶ W),
      z ≫ w = z' ≫ w → ∃ g, z ≫ R g = z') : GeometricallyConnected (toBase v b hTq hRw) := by
  refine ⟨fun K _ t Z fst snd h ↦ ?_⟩
  let L := AlgebraicClosure K
  let c : Spec (.of L) ⟶ Spec (.of K) := Spec.map (CommRingCat.ofHom (algebraMap K L))
  obtain ⟨s, hs⟩ := exists_lift_of_isFinite w (c ≫ t)
  have hcov : ConnectedSpace (fibreCover v b q w s) :=
    GeometricallyConnected.geometrically_connectedSpace (f := q ≫ v) _ _ _
      (IsPullback.of_hasPullback (q ≫ v) (s ≫ w ≫ b))
  have hsurj := surjective_fibreMap (v := v) (b := b) hT hTq hR hRw (c ≫ t) s hs htrans
  have hL : ConnectedSpace ↥(pullback (toBase v b hTq hRw) (c ≫ t)) :=
    (fibreMap v b hTq hRw (c ≫ t) s hs).surjective.connectedSpace
      (fibreMap v b hTq hRw (c ≫ t) s hs).continuous
  let r : pullback (toBase v b hTq hRw) (c ≫ t) ⟶ Z :=
    h.lift (pullback.fst _ _) (pullback.snd _ _ ≫ c) (by rw [pullback.condition, Category.assoc])
  have hr : IsPullback r (pullback.snd _ _) snd c := by
    refine IsPullback.of_right (h₁₂ := fst) (v₁₃ := toBase v b hTq hRw) (h₂₂ := t) ?_
      (h.lift_snd _ _ _) h
    rw [h.lift_fst]
    exact IsPullback.of_hasPullback _ _
  have hcs : Surjective c := ⟨fun x ↦ ⟨default, Subsingleton.elim _ _⟩⟩
  have hrs : Surjective r := MorphismProperty.of_isPullback hr.flip hcs
  exact hrs.surj.connectedSpace r.continuous

section Special

variable (s₀ : S ⟶ W) (hs₀ : s₀ ≫ w ≫ b = 𝟙 S) (hs₀R : ∀ g, s₀ ≫ R g = s₀)

variable (v b q w) in
/-- The morphism `V' ⟶ V' ×_S W` given by a point of `W`. -/
noncomputable def specialCover : V' ⟶ prod v b q w :=
  pullback.lift (𝟙 V') (q ≫ v ≫ s₀) (by
    rw [Category.id_comp, Category.assoc, Category.assoc, hs₀, Category.comp_id])

lemma specialCover_fst : specialCover v b q w s₀ hs₀ ≫ pullback.fst _ _ = 𝟙 V' :=
  pullback.lift_fst _ _ _

lemma specialCover_snd : specialCover v b q w s₀ hs₀ ≫ pullback.snd _ _ = q ≫ v ≫ s₀ :=
  pullback.lift_snd _ _ _

include hTq hs₀R in
lemma specialCover_prodAction (g : G) :
    specialCover v b q w s₀ hs₀ ≫ prodAction v b hTq hRw g = T g ≫ specialCover v b q w s₀ hs₀ := by
  apply pullback.hom_ext
  · rw [Category.assoc, prodAction_fst, reassoc_of% specialCover_fst (v := v) (b := b) s₀ hs₀,
      Category.assoc, specialCover_fst, Category.comp_id]
  · rw [Category.assoc, prodAction_snd, reassoc_of% specialCover_snd (v := v) (b := b) s₀ hs₀,
      Category.assoc, specialCover_snd, reassoc_of% hTq g, hs₀R]

variable (hq : IsQuotient T q)

variable (v b) in
/-- The morphism `V ⟶ X` given by a point of `W` that is fixed by `G`. -/
noncomputable def special : V ⟶ total v b hTq hRw :=
  hq.desc (specialCover v b q w s₀ hs₀ ≫ proj v b hTq hRw) fun g ↦ by
    rw [← Category.assoc, ← specialCover_prodAction hTq hRw s₀ hs₀ hs₀R, Category.assoc,
      prodAction_proj]

@[reassoc]
lemma q_special : q ≫ special v b hTq hRw s₀ hs₀ hs₀R hq =
    specialCover v b q w s₀ hs₀ ≫ proj v b hTq hRw := hq.fac _ _

/-- The morphism `V ⟶ X` lies over the point `s₀ ≫ w` of `B`. -/
lemma special_toBase : special v b hTq hRw s₀ hs₀ hs₀R hq ≫ toBase v b hTq hRw = v ≫ s₀ ≫ w := by
  refine hq.hom_ext ?_
  rw [q_special_assoc, proj_toBase, ← Category.assoc, specialCover_snd]
  simp only [Category.assoc]

include hT hR in
/-- The inverse image of the covering `V' ×_S W ⟶ X` by `V ⟶ X` is `V' ⟶ V`. -/
theorem isPullback_special (hfree : ∀ x g, g ∈ inertiaGroup T x → g = 1)
    (hsec : ∀ U, SectionsAreInvariant T q hTq U) :
    IsPullback (specialCover v b q w s₀ hs₀) q (proj v b hTq hRw)
      (special v b hTq hRw s₀ hs₀ hs₀R hq) := by
  have hT' := isRightAction_prodAction (v := v) (b := b) hT hTq hR hRw
  have het := etale_proj (v := v) (b := b) hT hTq hR hRw hfree
  let j := special v b hTq hRw s₀ hs₀ hs₀R hq
  let Z := pullback (proj v b hTq hRw) j
  let R' (g : G) : Z ⟶ Z := pullback.lift (pullback.fst _ _ ≫ prodAction v b hTq hRw g)
    (pullback.snd _ _) (by rw [Category.assoc, prodAction_proj, pullback.condition])
  have hR'₁ (g : G) : R' g ≫ pullback.fst _ _ = pullback.fst _ _ ≫ prodAction v b hTq hRw g :=
    pullback.lift_fst _ _ _
  have hR'₂ (g : G) : R' g ≫ pullback.snd _ _ = pullback.snd _ _ := pullback.lift_snd _ _ _
  let θ : V' ⟶ Z := pullback.lift (specialCover v b q w s₀ hs₀) q
    (q_special hTq hRw s₀ hs₀ hs₀R hq).symm
  have hθ₁ : θ ≫ pullback.fst _ _ = specialCover v b q w s₀ hs₀ := pullback.lift_fst _ _ _
  have hθ₂ : θ ≫ pullback.snd _ _ = q := pullback.lift_snd _ _ _
  have hiso : IsIso θ := by
    refine isIso_of_equivariant (Z := Z) hT hTq hsec hfree (R := R')
      (r := pullback.snd (proj v b hTq hRw) j) (fun Ω _ z g hz ↦ ?_) (fun Ω _ z z' hz ↦ ?_)
      θ hθ₂ fun g ↦ ?_
    · refine eq_one_of_comp_eq hT hfree (z ≫ pullback.fst _ _ ≫ pullback.fst _ _) g ?_
      have h₁ := congrArg (· ≫ pullback.fst (proj v b hTq hRw) j ≫ pullback.fst _ _) hz
      simp only [Category.assoc] at h₁
      rw [reassoc_of% hR'₁ g, prodAction_fst] at h₁
      simpa only [Category.assoc] using h₁
    · obtain ⟨g, hg⟩ := exists_comp_eq_of_comp_eq hT' (prodAction_proj hTq hRw)
        (sectionsAreInvariant_proj hTq hRw) (z ≫ pullback.fst _ _) (z' ≫ pullback.fst _ _) (by
          rw [Category.assoc, Category.assoc, pullback.condition, ← Category.assoc, hz,
            Category.assoc])
      refine ⟨g, ?_⟩
      apply pullback.hom_ext
      · rw [Category.assoc, hR'₁, ← Category.assoc, hg]
      · rw [Category.assoc, hR'₂, hz]
    · apply pullback.hom_ext
      · rw [Category.assoc, hθ₁, Category.assoc, hR'₁, reassoc_of% hθ₁,
          specialCover_prodAction hTq hRw s₀ hs₀ hs₀R]
      · rw [Category.assoc, hθ₂, Category.assoc, hR'₂, hθ₂, hTq]
  exact IsPullback.of_iso_pullback ⟨(q_special hTq hRw s₀ hs₀ hs₀R hq).symm⟩ (asIso θ) hθ₁ hθ₂

end Special

include hT in
/-- If `V'` is connected and `G` acts freely and is not trivial, `V' ⟶ V` has no section. -/
theorem not_exists_section [ConnectedSpace V'] [Nontrivial G]
    (hfree : ∀ x g, g ∈ inertiaGroup T x → g = 1) (hsec : ∀ U, SectionsAreInvariant T q hTq U) :
    ¬ ∃ σ : V ⟶ V', σ ≫ q = 𝟙 V := by
  rintro ⟨σ, hσ⟩
  have het : Etale q := etale_of_inertiaGroup_eq hT hTq hsec hfree
  have : IsOpenImmersion σ := ExposeI.isOpenImmersion_of_section q hσ
  have : IsClosedImmersion σ := by
    have : IsClosedImmersion (σ ≫ q) := by rw [hσ]; infer_instance
    exact IsClosedImmersion.of_comp σ q
  have hne : Nonempty V := ⟨q (Classical.arbitrary V')⟩
  have hsurj : Surjective σ := by
    have hcl : IsClopen (Set.range σ) := ⟨σ.isClosedMap.isClosed_range, σ.isOpenEmbedding.isOpen_range⟩
    exact ⟨Set.range_eq_univ.mp ((isClopen_iff.mp hcl).resolve_left
      (Set.nonempty_iff_ne_empty.mp (Set.range_nonempty _)))⟩
  have : IsIso σ := (isIso_iff_isOpenImmersion_and_surjective σ).mpr ⟨inferInstance, hsurj⟩
  have hq' : q ≫ σ = 𝟙 V' := by rw [← cancel_epi σ, reassoc_of% hσ, Category.comp_id]
  obtain ⟨g, hg⟩ := exists_ne (1 : G)
  refine hg (hfree (Classical.arbitrary V') g ?_)
  have h₁ : T g = 𝟙 V' := by
    rw [← Category.comp_id (T g), ← hq', reassoc_of% hTq g]
  change _ ≫ T g = _
  rw [h₁, Category.comp_id]

end Construction

end SGA.SGA1.ExposeXI.FreeProduct
