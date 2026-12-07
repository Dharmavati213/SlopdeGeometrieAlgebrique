/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.GroupScheme.Quotient
import SGA.Foundations.GroupScheme.Translation

/-!
# The quotient of a group scheme by a normal subgroup scheme

Let `j : F ⟶ G` be a homomorphism of group schemes over `S`, and let `p : G ⟶ Q` be an fppf quotient of `G`
by the right translations by `F`: `p` is an fppf covering, and `(g, f) ↦ (g f, g)` is an isomorphism
`G × F ≅ G ×_Q G`.

* `GroupScheme.quotientGrpObj`: if `F` is invariant under conjugation, `Q` is a group scheme, and `p` is a
  homomorphism (`GroupScheme.isMonHom_quotient`).
* `GroupScheme.isPullback_kernel_quotient`: `F` is the kernel of `p`. So `1 ⟶ F ⟶ G ⟶ Q ⟶ 1` is exact.
* `GroupScheme.grpObj_quotient_unique`: the group structure on `Q` is unique.

## References

* SGA 3, Exposé VI_A, 3.2 (iv) d).
-/

set_option backward.isDefEq.respectTransparency.types false

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj

namespace AlgebraicGeometry

variable {S : Scheme.{u}}

namespace IsFppfCoequalizer

variable {R X Q : Over S} {d₀ d₁ : R ⟶ X} {q : X ⟶ Q} (h : IsFppfCoequalizer d₀ d₁ q)

include h

/-- The product of an fppf quotient with an `S`-scheme is an fppf quotient. -/
lemma whiskerRight (Y : Over S) : IsFppfCoequalizer (d₀ ▷ Y) (d₁ ▷ Y) (q ▷ Y) := by
  have hsq := GroupScheme.isPullback_fst_left q Y
  have := h.flat
  have := h.locallyOfFinitePresentation
  have := h.surjective
  refine ⟨MorphismProperty.of_isPullback (P := @Flat) hsq inferInstance,
    MorphismProperty.of_isPullback (P := @LocallyOfFinitePresentation) hsq inferInstance,
    MorphismProperty.of_isPullback (P := @Surjective) hsq inferInstance, ?_⟩
  refine IsPullback.of_isLimit' ⟨?_⟩ (PullbackCone.IsLimit.mk _
    (fun s ↦ lift (h.isPullback.lift (s.fst ≫ fst _ _) (s.snd ≫ fst _ _) ?_) (s.fst ≫ snd _ _))
    (fun s ↦ ?_) (fun s ↦ ?_) (fun s m h₁ h₂ ↦ ?_))
  · rw [← comp_whiskerRight, ← comp_whiskerRight, h.w]
  · rw [Category.assoc, Category.assoc, ← whiskerRight_fst, reassoc_of% s.condition,
      whiskerRight_fst]
  · refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · rw [Category.assoc, whiskerRight_fst d₀ Y, lift_fst_assoc, IsPullback.lift_fst]
    · rw [Category.assoc, whiskerRight_snd d₀ Y, lift_snd]
  · have h3 : s.fst ≫ snd X Y = s.snd ≫ snd X Y := by
      rw [← whiskerRight_snd q Y, reassoc_of% s.condition, whiskerRight_snd]
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · rw [Category.assoc, whiskerRight_fst d₁ Y, lift_fst_assoc, IsPullback.lift_snd]
    · rw [Category.assoc, whiskerRight_snd d₁ Y, lift_snd, h3]
  · refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · rw [lift_fst]
      refine h.isPullback.hom_ext ?_ ?_
      · rw [IsPullback.lift_fst, ← h₁, Category.assoc, Category.assoc, whiskerRight_fst]
      · rw [IsPullback.lift_snd, ← h₂, Category.assoc, Category.assoc, whiskerRight_fst]
    · rw [lift_snd, ← h₁, Category.assoc, whiskerRight_snd]

/-- The product of an `S`-scheme with an fppf quotient is an fppf quotient. -/
lemma whiskerLeft (Y : Over S) : IsFppfCoequalizer (Y ◁ d₀) (Y ◁ d₁) (Y ◁ q) := by
  have h1 := h.whiskerRight Y
  have e : ∀ {A B : Over S} (f : A ⟶ B), Y ◁ f = (β_ Y A).hom ≫ f ▷ Y ≫ (β_ B Y).hom := by
    intro A B f
    rw [← Category.assoc, ← BraidedCategory.braiding_naturality_right, Category.assoc,
      SymmetricCategory.symmetry, Category.comp_id]
  have hi : ∀ A B : Over S, IsIso (β_ A B).hom.left := fun A B ↦
    (Over.forget S).map_isIso (β_ A B).hom
  have := h1.flat
  have := h1.locallyOfFinitePresentation
  have := h1.surjective
  have := hi Y X
  have := hi Q Y
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [e, Over.comp_left, Over.comp_left]
    infer_instance
  · rw [e, Over.comp_left, Over.comp_left]
    infer_instance
  · rw [e, Over.comp_left, Over.comp_left]
    infer_instance
  · refine h1.isPullback.of_iso (β_ R Y) (β_ X Y) (β_ X Y) (β_ Q Y) ?_ ?_ ?_ ?_
    all_goals exact BraidedCategory.braiding_naturality_left _ _

/-- The morphisms out of an fppf quotient are determined by their restriction. -/
lemma epi : Epi q := ⟨fun _ _ hfg ↦ h.hom_ext hfg⟩

end IsFppfCoequalizer

namespace GroupScheme

variable {F G Q : Over S} [GrpObj F] [GrpObj G] {j : F ⟶ G} [IsMonHom j] {p : G ⟶ Q}

/-- A subgroup `j : F ⟶ G` is invariant under conjugation: for points `g` of `G` and `f` of `F`, the point
`g⁻¹ f g` is a point of `F`. -/
def IsInvariant (j : F ⟶ G) : Prop :=
  ∀ ⦃T : Over S⦄ (g : T ⟶ G) (f : T ⟶ F), ∃ f' : T ⟶ F, f' ≫ j = g⁻¹ * (f ≫ j) * g

variable (h : IsFppfCoequalizer (G ◁ j ≫ μ[G]) (fst G F) p)

omit [GrpObj F] [IsMonHom j] in
include h in
/-- The quotient map is invariant under right translations by points of `F`. -/
lemma quotient_mul {T : Over S} (g : T ⟶ G) (f : T ⟶ F) : (g * (f ≫ j)) ≫ p = g ≫ p := by
  have h1 : lift g f ≫ G ◁ j ≫ μ[G] = g * (f ≫ j) := by
    rw [← Category.assoc, lift_whiskerLeft]
    rfl
  rw [← h1, Category.assoc, h.w, lift_fst_assoc]

omit [GrpObj F] [IsMonHom j] in
include h in
/-- Two points of `G` have the same image in the quotient iff they differ by a point of `F`. -/
lemma quotient_eq_iff {T : Over S} (g g' : T ⟶ G) :
    g ≫ p = g' ≫ p ↔ ∃ f : T ⟶ F, g = g' * (f ≫ j) := by
  constructor
  · intro hg
    refine ⟨h.isPullback.lift g g' hg ≫ snd G F, ?_⟩
    have h1 := h.isPullback.lift_fst g g' hg
    have h2 := h.isPullback.lift_snd g g' hg
    conv_lhs => rw [← h1]
    rw [← Category.assoc (h.isPullback.lift g g' hg)]
    have h3 : h.isPullback.lift g g' hg ≫ G ◁ j =
        lift g' ((h.isPullback.lift g g' hg ≫ snd G F) ≫ j) := by
      refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
      · rw [Category.assoc, whiskerLeft_fst, lift_fst, h2]
      · rw [Category.assoc, whiskerLeft_snd, lift_snd, Category.assoc]
    rw [h3]
    rfl
  · rintro ⟨f, rfl⟩
    exact quotient_mul h g' f

omit [GrpObj F] [IsMonHom j] in
include h in
lemma quotient_mul_eq (hj : IsInvariant j) {T : Over S} {g₁ g₁' g₂ g₂' : T ⟶ G}
    (h₁ : g₁ ≫ p = g₁' ≫ p) (h₂ : g₂ ≫ p = g₂' ≫ p) : (g₁ * g₂) ≫ p = (g₁' * g₂') ≫ p := by
  obtain ⟨f₁, rfl⟩ := (quotient_eq_iff h _ _).mp h₁
  obtain ⟨f₂, rfl⟩ := (quotient_eq_iff h _ _).mp h₂
  obtain ⟨f, hf⟩ := hj g₂' f₁
  have e : g₁' * (f₁ ≫ j) * (g₂' * (f₂ ≫ j)) = g₁' * g₂' * (f ≫ j) * (f₂ ≫ j) := by
    rw [hf]
    group
  rw [e, quotient_mul h, quotient_mul h]

omit [GrpObj F] [IsMonHom j] in
lemma comp_mul_eq {A : Over S} (a : A ⟶ G ⊗ G) : a ≫ μ[G] = (a ≫ fst G G) * (a ≫ snd G G) := by
  rw [Hom.mul_def, lift_comp_fst_snd]

variable (hj : IsInvariant j)

/-- The multiplication `Q × G ⟶ Q` of the quotient by an invariant subgroup. -/
noncomputable def quotientMulAux : Q ⊗ G ⟶ Q :=
  (h.whiskerRight G).desc (μ[G] ≫ p) (by
    have e1 := comp_mul_eq ((G ◁ j ≫ μ[G]) ▷ G)
    have e2 := comp_mul_eq (fst G F ▷ G)
    rw [whiskerRight_fst, whiskerRight_snd] at e1 e2
    rw [← Category.assoc, ← Category.assoc, e1, e2]
    exact quotient_mul_eq h hj (by
      simpa only [Category.assoc] using congrArg (fst (G ⊗ F) G ≫ ·) h.w) rfl)

omit [GrpObj F] [IsMonHom j] in
lemma quotientMulAux_fac : p ▷ G ≫ quotientMulAux h hj = μ[G] ≫ p := (h.whiskerRight G).fac _ _

/-- The multiplication of the quotient by an invariant subgroup. -/
noncomputable def quotientMul : Q ⊗ Q ⟶ Q :=
  (h.whiskerLeft Q).desc (quotientMulAux h hj) (by
    have := (h.whiskerRight (G ⊗ F)).epi
    rw [← cancel_epi (p ▷ (G ⊗ F)), ← whisker_exchange_assoc, ← whisker_exchange_assoc,
      quotientMulAux_fac, ← Category.assoc, ← Category.assoc]
    have e1 := comp_mul_eq (G ◁ (G ◁ j ≫ μ[G]))
    have e2 := comp_mul_eq (G ◁ fst G F)
    rw [whiskerLeft_fst, whiskerLeft_snd] at e1 e2
    rw [e1, e2]
    exact quotient_mul_eq h hj rfl (by
      simpa only [Category.assoc] using congrArg (snd G (G ⊗ F) ≫ ·) h.w))

omit [GrpObj F] [IsMonHom j] in
lemma quotientMul_fac : (p ⊗ₘ p) ≫ quotientMul h hj = μ[G] ≫ p := by
  rw [MonoidalCategory.tensorHom_def, Category.assoc, quotientMul, (h.whiskerLeft Q).fac,
    quotientMulAux_fac]

omit [GrpObj F] [IsMonHom j] in
/-- The multiplication of points of the quotient. -/
lemma lift_comp_quotientMul {T : Over S} (a b : T ⟶ G) :
    lift (a ≫ p) (b ≫ p) ≫ quotientMul h hj = (a * b) ≫ p := by
  rw [← lift_map, Category.assoc, quotientMul_fac, ← Category.assoc]
  rfl

omit [GrpObj F] [IsMonHom j] in
include h in
lemma epi_tensorHom : Epi (p ⊗ₘ p) := by
  have := (h.whiskerLeft Q).epi
  have := (h.whiskerRight G).epi
  rw [MonoidalCategory.tensorHom_def]
  exact epi_comp _ _

omit [GrpObj F] [IsMonHom j] in
include h in
lemma epi_tensorHom₃ : Epi ((p ⊗ₘ p) ⊗ₘ p) := by
  have := ((h.whiskerRight G).whiskerRight G).epi
  have := ((h.whiskerLeft Q).whiskerRight G).epi
  have := (h.whiskerLeft (Q ⊗ Q)).epi
  rw [MonoidalCategory.tensorHom_def (p ⊗ₘ p), MonoidalCategory.tensorHom_def p p,
    comp_whiskerRight, Category.assoc]
  exact epi_comp _ _

/-- The inverse of the quotient by an invariant subgroup. -/
noncomputable def quotientInv : Q ⟶ Q :=
  h.desc (ι[G] ≫ p) (by
    have e : G ◁ j ≫ μ[G] = fst G F * (snd G F ≫ j) := by
      have : (G ◁ j : G ⊗ F ⟶ G ⊗ G) = lift (fst G F) (snd G F ≫ j) := by
        refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
        · rw [whiskerLeft_fst, lift_fst]
        · rw [whiskerLeft_snd, lift_snd]
      rw [this]
      rfl
    rw [← Category.assoc, ← Category.assoc, e, ← Hom.inv_def, ← Hom.inv_def, mul_inv_rev]
    -- `(g f)⁻¹ = f⁻¹ g⁻¹ = g⁻¹ (g f⁻¹ g⁻¹)`
    obtain ⟨f, hf⟩ := hj (fst G F)⁻¹ (snd G F)⁻¹
    have e2 : (snd G F ≫ j)⁻¹ * (fst G F)⁻¹ = (fst G F)⁻¹ * (f ≫ j) := by
      rw [hf, GrpObj.inv_comp]
      group
    rw [e2, quotient_mul h])

lemma quotientInv_fac : p ≫ quotientInv h hj = ι[G] ≫ p := h.fac _ _

/-- The group structure on the quotient by an invariant subgroup. -/
@[instance_reducible]
noncomputable def quotientGrpObj : GrpObj Q where
  one := η[G] ≫ p
  mul := quotientMul h hj
  inv := quotientInv h hj
  one_mul := by
    have hu : Epi (𝟙_ (Over S) ◁ p) := (h.whiskerLeft (𝟙_ (Over S))).epi
    rw [← cancel_epi (𝟙_ (Over S) ◁ p), leftUnitor_naturality, ← MonObj.one_mul G, Category.assoc,
      ← quotientMul_fac h hj, ← Category.assoc, ← Category.assoc]
    congr 1
    rw [MonoidalCategory.tensorHom_def, comp_whiskerRight, whisker_exchange_assoc, whisker_exchange]
  mul_one := by
    have hu : Epi (p ▷ 𝟙_ (Over S)) := (h.whiskerRight (𝟙_ (Over S))).epi
    rw [← cancel_epi (p ▷ 𝟙_ (Over S)), rightUnitor_naturality, ← MonObj.mul_one G, Category.assoc,
      ← quotientMul_fac h hj, ← Category.assoc, ← Category.assoc]
    congr 1
    rw [MonoidalCategory.tensorHom_def', MonoidalCategory.whiskerLeft_comp, ← whisker_exchange_assoc,
      ← whisker_exchange]
  mul_assoc := by
    have h3 := epi_tensorHom₃ h
    have e1 : ((p ⊗ₘ p) ⊗ₘ p) ≫ quotientMul h hj ▷ Q = μ[G] ▷ G ≫ (p ⊗ₘ p) := by
      rw [← tensorHom_id, ← tensorHom_id, tensorHom_comp_tensorHom, tensorHom_comp_tensorHom,
        quotientMul_fac, Category.comp_id, Category.id_comp]
    have e2 : (p ⊗ₘ (p ⊗ₘ p)) ≫ Q ◁ quotientMul h hj = G ◁ μ[G] ≫ (p ⊗ₘ p) := by
      rw [← id_tensorHom, ← id_tensorHom, tensorHom_comp_tensorHom, tensorHom_comp_tensorHom,
        quotientMul_fac, Category.comp_id, Category.id_comp]
    rw [← cancel_epi ((p ⊗ₘ p) ⊗ₘ p), reassoc_of% e1, quotientMul_fac, associator_naturality_assoc,
      reassoc_of% e2, quotientMul_fac, MonObj.mul_assoc_assoc]
  left_inv := by
    have h1 := h.epi
    rw [← cancel_epi p, comp_lift_assoc, Category.comp_id, quotientInv_fac]
    have e : lift (ι[G] ≫ p) p = lift ι[G] (𝟙 G) ≫ (p ⊗ₘ p) := by
      rw [lift_map, Category.id_comp]
    rw [e, Category.assoc, quotientMul_fac, GrpObj.left_inv_assoc, ← Category.assoc p,
      toUnit_unique (p ≫ toUnit Q) (toUnit G)]
  right_inv := by
    have h1 := h.epi
    rw [← cancel_epi p, comp_lift_assoc, Category.comp_id, quotientInv_fac]
    have e : lift p (ι[G] ≫ p) = lift (𝟙 G) ι[G] ≫ (p ⊗ₘ p) := by
      rw [lift_map, Category.id_comp]
    rw [e, Category.assoc, quotientMul_fac, GrpObj.right_inv_assoc, ← Category.assoc p,
      toUnit_unique (p ≫ toUnit Q) (toUnit G)]

/-- The quotient map by an invariant subgroup is a homomorphism. -/
lemma isMonHom_quotient :
    letI := quotientGrpObj h hj
    IsMonHom p :=
  letI := quotientGrpObj h hj
  { one_hom := rfl
    mul_hom := (quotientMul_fac h hj).symm }

omit [GrpObj F] [IsMonHom j] in
include h in
/-- Two group structures on the quotient for which the quotient map is a homomorphism have the same
multiplication and the same unit. -/
lemma grpObj_quotient_unique (g₁ g₂ : GrpObj Q) (h₁ : @IsMonHom _ _ _ G Q _ g₁.toMonObj p)
    (h₂ : @IsMonHom _ _ _ G Q _ g₂.toMonObj p) :
    @MonObj.mul _ _ _ Q g₁.toMonObj = @MonObj.mul _ _ _ Q g₂.toMonObj ∧
      @MonObj.one _ _ _ Q g₁.toMonObj = @MonObj.one _ _ _ Q g₂.toMonObj := by
  have h2 := epi_tensorHom h
  constructor
  · rw [← cancel_epi (p ⊗ₘ p)]
    have e1 := h₁.mul_hom
    have e2 := h₂.mul_hom
    exact e1.symm.trans e2
  · exact (h₁.one_hom).symm.trans h₂.one_hom

omit [GrpObj F] [IsMonHom j] in
include h in
/-- The subgroup is the kernel of the quotient homomorphism. With `IsFppfCoequalizer`, this says that the
sequence `1 ⟶ F ⟶ G ⟶ Q ⟶ 1` is exact for the fppf topology. -/
lemma isPullback_kernel_quotient [GrpObj Q] [IsMonHom p] [Mono j] :
    IsPullback j (toUnit F) p η[Q] := by
  have hu : ∀ {T : Over S} (g : T ⟶ G) (t : T ⟶ 𝟙_ (Over S)), g ≫ p = t ≫ η[Q] ↔
      ∃ f : T ⟶ F, f ≫ j = g := by
    intro T g t
    have e : t ≫ η[Q] = (1 : T ⟶ G) ≫ p := by
      rw [MonObj.one_comp, Hom.one_def, toUnit_unique t (toUnit T)]
    rw [e, quotient_eq_iff h]
    simp only [_root_.one_mul, eq_comm]
  refine IsPullback.of_isLimit' ⟨(hu j (toUnit F)).mpr ⟨𝟙 F, Category.id_comp j⟩⟩
    (PullbackCone.IsLimit.mk _ (fun s ↦ ((hu s.fst s.snd).mp s.condition).choose)
    (fun s ↦ ((hu s.fst s.snd).mp s.condition).choose_spec) (fun s ↦ toUnit_unique _ _)
    (fun s m h₁ _ ↦ ?_))
  rw [← cancel_mono j, h₁, ((hu s.fst s.snd).mp s.condition).choose_spec]

end GroupScheme

end AlgebraicGeometry
