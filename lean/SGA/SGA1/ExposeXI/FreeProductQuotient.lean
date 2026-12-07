/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeI.Fundamental
import SGA.SGA1.ExposeV.QuotientPrincipal
import SGA.SGA1.ExposeV.RelativeQuotient
import StacksFrontier.AlgebraicGeometry.Descent.MorphismProperty.LocalFiniteness
import StacksFrontier.AlgebraicGeometry.Descent.SmoothDescent
import StacksFrontier.AlgebraicGeometry.Morphisms.Flat.Descent

/-!
# The quotient of a product by a finite group

Let a finite group `G` act freely on a scheme `V'` over `S`, and let `q : V' ⟶ V` be finite and
invariant. Let `G` also act on a scheme `W`, finite over `B`, by automorphisms over `B` (with `B` over
`S`). Then `G` acts freely on `V' ×_S W`. The quotient `X = (V' ×_S W)/G` is a scheme over `B`.

* `V' ×_S W ⟶ X` is étale, finite and surjective, with group `G`.
* `X ⟶ B` is proper if `V ⟶ S` is proper, flat if `V' ⟶ S` and `W ⟶ B` are flat, and smooth over `S`
  if `V'` and `W` are.
* `isIso_of_equivariant`: a criterion for an equivariant morphism to be an isomorphism.

This is used for Zariski's example in XI.3.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry

namespace SGA.SGA1.ExposeXI.FreeProduct

open ExposeV

section Equivariant

variable {G : Type*} [Group G] {X Y Z : Scheme.{u}} {T : G → (X ⟶ X)} {p : X ⟶ Y}

/-- Let `p : X ⟶ Y` be a quotient by a free action of a finite group `G`, and `r : Z ⟶ Y` étale with
an action of `G` that is free, and transitive on the points of each fibre with values in a field. An
equivariant `Y`-morphism from `X` to `Z` is an isomorphism. -/
theorem isIso_of_equivariant [Finite G] (hT : IsRightAction T) (hTp : ∀ g, T g ≫ p = p)
    [IsAffineHom p] (hsec : ∀ U, SectionsAreInvariant T p hTp U)
    (hfree : ∀ x g, g ∈ inertiaGroup T x → g = 1) {R : G → (Z ⟶ Z)} {r : Z ⟶ Y} [Etale r]
    (hRfree : ∀ (Ω : Type u) [Field Ω] (z : Spec (.of Ω) ⟶ Z) (g : G), z ≫ R g = z → g = 1)
    (hRtrans : ∀ (Ω : Type u) [Field Ω] (z z' : Spec (.of Ω) ⟶ Z), z ≫ r = z' ≫ r →
      ∃ g, z ≫ R g = z')
    (θ : X ⟶ Z) (hθ : θ ≫ r = p) (hθe : ∀ g, T g ≫ θ = θ ≫ R g) : IsIso θ := by
  have : Etale p := etale_of_inertiaGroup_eq hT hTp hsec hfree
  have : Etale (θ ≫ r) := by rw [hθ]; infer_instance
  have : Etale θ := Etale.of_comp θ r
  have : UniversallyInjective θ := by
    refine ((tfae_universallyInjective θ).out 1 2 rfl rfl).mpr ?_
    intro Ω _ x₁ x₂ h
    obtain ⟨g, hg⟩ := exists_comp_eq_of_comp_eq hT hTp hsec x₁ x₂ (by
      have h' : x₁ ≫ θ = x₂ ≫ θ := h
      rw [← hθ, ← Category.assoc, h', Category.assoc])
    have h₁ : g = 1 := by
      refine hRfree Ω (x₁ ≫ θ) g ?_
      have h' : x₁ ≫ θ = x₂ ≫ θ := h
      rw [Category.assoc, ← hθe, ← Category.assoc, hg, h']
    rw [← hg, h₁, hT.map_one, Category.comp_id]
  have : IsOpenImmersion θ := ExposeI.isOpenImmersion_of_etale_of_universallyInjective θ
  have hsurj : Surjective θ := by
    refine ⟨fun z ↦ ?_⟩
    obtain ⟨x, hx⟩ := (surjective_and_orbit_of_sectionsAreInvariant hT fun U _ ↦ hsec U).1 (r z)
    -- a field that contains the residue fields of `x` and `z`
    obtain ⟨w, hw₁, hw₂⟩ := Scheme.Pullback.exists_preimage_pullback (f := p) (g := r) x z hx
    let Ω := (pullback p r).residueField w
    let ω : Spec (.of Ω) ⟶ pullback p r := (pullback p r).fromSpecResidueField w
    obtain ⟨g, hg⟩ := hRtrans Ω (ω ≫ pullback.fst p r ≫ θ) (ω ≫ pullback.snd p r) (by
      rw [Category.assoc, Category.assoc, Category.assoc, hθ, pullback.condition])
    let t : Spec (.of Ω) := IsLocalRing.closedPoint Ω
    have hω : ω t = w := Scheme.fromSpecResidueField_apply _ _
    refine ⟨T g x, ?_⟩
    have h₁ : ((ω ≫ pullback.fst p r ≫ θ) ≫ R g) t = (ω ≫ pullback.snd p r) t := congr($hg t)
    have h₂ : (ω ≫ pullback.fst p r ≫ θ) ≫ R g = ω ≫ pullback.fst p r ≫ T g ≫ θ := by
      rw [Category.assoc, Category.assoc, hθe]
    rw [h₂, Scheme.Hom.comp_apply, Scheme.Hom.comp_apply, Scheme.Hom.comp_apply,
      Scheme.Hom.comp_apply, hω, hw₁, hw₂] at h₁
    exact h₁
  exact (isIso_iff_isOpenImmersion_and_surjective θ).mpr ⟨inferInstance, hsurj⟩

end Equivariant

section Construction

variable {G : Type*} [Group G] {S V' V W B : Scheme.{u}} {v : V ⟶ S} {b : B ⟶ S}
  {q : V' ⟶ V} {w : W ⟶ B} {T : G → (V' ⟶ V')} {R : G → (W ⟶ W)}
  (hT : IsRightAction T) (hTq : ∀ g, T g ≫ q = q) (hR : IsRightAction R) (hRw : ∀ g, R g ≫ w = w)

variable (v b q w) in
/-- The product `V' ×_S W`. -/
noncomputable abbrev prod : Scheme.{u} := pullback (q ≫ v) (w ≫ b)

variable (v b) in
/-- The action of `G` on `V' ×_S W`. -/
noncomputable def prodAction (g : G) : prod v b q w ⟶ prod v b q w :=
  pullback.map _ _ _ _ (T g) (R g) (𝟙 S) (by rw [Category.comp_id, reassoc_of% hTq g])
    (by rw [Category.comp_id, reassoc_of% hRw g])

@[reassoc]
lemma prodAction_fst (g : G) :
    prodAction v b hTq hRw g ≫ pullback.fst _ _ = pullback.fst _ _ ≫ T g :=
  pullback.lift_fst _ _ _

@[reassoc]
lemma prodAction_snd (g : G) :
    prodAction v b hTq hRw g ≫ pullback.snd _ _ = pullback.snd _ _ ≫ R g :=
  pullback.lift_snd _ _ _

include hT hR in
lemma isRightAction_prodAction : IsRightAction (prodAction v b hTq hRw) where
  map_one := by
    apply pullback.hom_ext
    · rw [prodAction_fst, hT.map_one, Category.comp_id, Category.id_comp]
    · rw [prodAction_snd, hR.map_one, Category.comp_id, Category.id_comp]
  map_mul g h := by
    apply pullback.hom_ext
    · rw [Category.assoc, prodAction_fst, prodAction_fst, prodAction_fst_assoc, hT.map_mul]
    · rw [Category.assoc, prodAction_snd, prodAction_snd, prodAction_snd_assoc, hR.map_mul]

variable (v b q w) in
/-- The invariant morphism `V' ×_S W ⟶ V ×_S B`. -/
noncomputable def prodMap : prod v b q w ⟶ pullback v b :=
  pullback.map _ _ _ _ q w (𝟙 S) (by rw [Category.comp_id]) (by rw [Category.comp_id])

@[reassoc]
lemma prodMap_fst : prodMap v b q w ≫ pullback.fst v b = pullback.fst _ _ ≫ q :=
  pullback.lift_fst _ _ _

@[reassoc]
lemma prodMap_snd : prodMap v b q w ≫ pullback.snd v b = pullback.snd _ _ ≫ w :=
  pullback.lift_snd _ _ _

lemma prodAction_prodMap (g : G) : prodAction v b hTq hRw g ≫ prodMap v b q w = prodMap v b q w := by
  apply pullback.hom_ext
  · rw [Category.assoc, prodMap_fst, prodAction_fst_assoc, hTq]
  · rw [Category.assoc, prodMap_snd, prodAction_snd_assoc, hRw]

instance [IsFinite q] [IsFinite w] : IsFinite (prodMap v b q w) :=
  MorphismProperty.pullbackMap (P := @IsFinite) ‹_› ‹_› rfl rfl

include hT in
/-- A point with values in a field that is fixed by `T g`, for a free action: `g = 1`. -/
lemma eq_one_of_comp_eq (hfree : ∀ x g, g ∈ inertiaGroup T x → g = 1) {Ω : Type u} [Field Ω]
    (z : Spec (.of Ω) ⟶ V') (g : G) (hz : z ≫ T g = z) : g = 1 := by
  let t : Spec (.of Ω) := IsLocalRing.closedPoint Ω
  refine hfree (z t) g ?_
  have h := z.SpecMap_residueFieldMap_fromSpecResidueField t
  have hepi : Epi (Spec.map (z.residueFieldMap t)) := by
    have : Flat (Spec.map (z.residueFieldMap t)) := inferInstance
    have : Surjective (Spec.map (z.residueFieldMap t)) :=
      ⟨fun x ↦ ⟨Classical.arbitrary _, Subsingleton.elim _ _⟩⟩
    exact Flat.epi_of_flat_of_surjective _
  change V'.fromSpecResidueField (z t) ≫ T g = V'.fromSpecResidueField (z t)
  rw [← cancel_epi (Spec.map (z.residueFieldMap t)), ← Category.assoc, h, Category.assoc, hz]

include hT in
/-- The action on the product is free. -/
lemma eq_one_of_mem_inertiaGroup_prodAction
    (hfree : ∀ x g, g ∈ inertiaGroup T x → g = 1) (z : prod v b q w) (g : G)
    (hg : g ∈ inertiaGroup (prodAction v b hTq hRw) z) : g = 1 := by
  let z' : Spec (.of ((prod v b q w).residueField z)) ⟶ prod v b q w :=
    (prod v b q w).fromSpecResidueField z
  have hg' : z' ≫ prodAction v b hTq hRw g = z' := hg
  refine eq_one_of_comp_eq hT hfree (z' ≫ pullback.fst _ _) g ?_
  rw [Category.assoc, ← prodAction_fst hTq hRw g, ← Category.assoc, hg']

variable [Finite G] [IsFinite q] [IsFinite w]

variable (v b) in
/-- The quotient `X = (V' ×_S W)/G`. -/
noncomputable def total : Scheme.{u} := quotientScheme (prodAction_prodMap (v := v) (b := b) hTq hRw)

variable (v b) in
/-- The covering `V' ×_S W ⟶ X`. -/
noncomputable def proj : prod v b q w ⟶ total v b hTq hRw := toQuotient _

variable (v b) in
/-- The morphism `X ⟶ V ×_S B`. -/
noncomputable def toProd : total v b hTq hRw ⟶ pullback v b := fromQuotient _

variable (v b) in
/-- The structure morphism `X ⟶ B`. -/
noncomputable def toBase : total v b hTq hRw ⟶ B := toProd v b hTq hRw ≫ pullback.snd v b

instance : IsAffineHom (proj v b hTq hRw) := inferInstanceAs (IsAffineHom (toQuotient _))

instance : IsAffineHom (toProd v b hTq hRw) := inferInstanceAs (IsAffineHom (fromQuotient _))

@[reassoc]
lemma proj_toProd : proj v b hTq hRw ≫ toProd v b hTq hRw = prodMap v b q w :=
  toQuotient_fromQuotient _

@[reassoc]
lemma proj_toBase : proj v b hTq hRw ≫ toBase v b hTq hRw = pullback.snd _ _ ≫ w := by
  rw [toBase, proj_toProd_assoc, prodMap_snd]

@[reassoc]
lemma prodAction_proj (g : G) :
    prodAction v b hTq hRw g ≫ proj v b hTq hRw = proj v b hTq hRw :=
  comp_toQuotient _ g

lemma sectionsAreInvariant_proj (U : (total v b hTq hRw).Opens) :
    SectionsAreInvariant (prodAction v b hTq hRw) (proj v b hTq hRw) (prodAction_proj hTq hRw) U :=
  sectionsAreInvariant_toQuotient _ U

include hT hR in
lemma surjective_proj : Surjective (proj v b hTq hRw) :=
  ⟨(surjective_and_orbit_of_sectionsAreInvariant (isRightAction_prodAction hT hTq hR hRw)
    fun U _ ↦ sectionsAreInvariant_proj hTq hRw U).1⟩

include hT hR in
/-- `V' ×_S W ⟶ X` is étale. -/
lemma etale_proj (hfree : ∀ x g, g ∈ inertiaGroup T x → g = 1) : Etale (proj v b hTq hRw) :=
  etale_of_inertiaGroup_eq (isRightAction_prodAction hT hTq hR hRw) (prodAction_proj hTq hRw)
    (sectionsAreInvariant_proj hTq hRw) (eq_one_of_mem_inertiaGroup_prodAction hT hTq hRw hfree)

instance isFinite_proj : IsFinite (proj v b hTq hRw) := by
  have : IsFinite (proj v b hTq hRw ≫ toProd v b hTq hRw) := by
    rw [proj_toProd]
    infer_instance
  exact IsFinite.of_comp _ (toProd v b hTq hRw)

include hT hR in
/-- `X ⟶ B` is proper if `V ⟶ S` is proper. -/
lemma isProper_toBase [IsProper v] (hfree : ∀ x g, g ∈ inertiaGroup T x → g = 1) :
    IsProper (toBase v b hTq hRw) := by
  have := surjective_proj (v := v) (b := b) hT hTq hR hRw
  have := etale_proj (v := v) (b := b) hT hTq hR hRw hfree
  have hfin : IsFinite (proj v b hTq hRw ≫ toProd v b hTq hRw) := by
    rw [proj_toProd]
    infer_instance
  have : LocallyOfFiniteType (toProd v b hTq hRw) :=
    locallyOfFiniteType_of_comp_of_fppf (proj v b hTq hRw) _
  have : UniversallyClosed (toProd v b hTq hRw) :=
    UniversallyClosed.of_comp_surjective (proj v b hTq hRw) _
  have : IsProper (toProd v b hTq hRw) := { }
  unfold toBase
  infer_instance

include hT hR in
/-- `X ⟶ B` is flat if `V' ⟶ S` and `W ⟶ B` are. -/
lemma flat_toBase [Flat (q ≫ v)] [Flat w] (hfree : ∀ x g, g ∈ inertiaGroup T x → g = 1) :
    Flat (toBase v b hTq hRw) := by
  have := surjective_proj (v := v) (b := b) hT hTq hR hRw
  have := etale_proj (v := v) (b := b) hT hTq hR hRw hfree
  have : Flat (proj v b hTq hRw ≫ toBase v b hTq hRw) := by
    rw [proj_toBase]
    infer_instance
  exact flat_of_comp_of_surjective_flat (proj v b hTq hRw) _

include hT hR in
/-- `X` is smooth over `S` if `V'` and `W` are. -/
lemma smooth_toBase_comp [Smooth (q ≫ v)] [Smooth (w ≫ b)]
    (hfree : ∀ x g, g ∈ inertiaGroup T x → g = 1) : Smooth (toBase v b hTq hRw ≫ b) := by
  have := surjective_proj (v := v) (b := b) hT hTq hR hRw
  have := etale_proj (v := v) (b := b) hT hTq hR hRw hfree
  have : Smooth (proj v b hTq hRw ≫ toBase v b hTq hRw ≫ b) := by
    rw [proj_toBase_assoc]
    infer_instance
  exact Stacks.Smooth.smooth_of_comp_surjective_smooth (proj v b hTq hRw) _

section Fibre

variable {K : Type u} [Field K] (t : Spec (.of K) ⟶ B) (s : Spec (.of K) ⟶ W) (hs : s ≫ w = t)

variable (v b q w) in
/-- `V' ×_S Spec K`, for a point of `W` with values in `K`. -/
noncomputable abbrev fibreCover : Scheme.{u} := pullback (q ≫ v) (s ≫ w ≫ b)

variable (v b q w) in
/-- The morphism `V' ×_S Spec K ⟶ V' ×_S W` given by a point of `W`. -/
noncomputable def fibreCoverToProd : fibreCover v b q w s ⟶ prod v b q w :=
  pullback.map _ _ _ _ (𝟙 V') s (𝟙 S) (by simp) (by simp)

variable (v b) in
/-- The morphism from `V' ×_S Spec K` to the fibre of `X` at the image of the point. -/
noncomputable def fibreMap : fibreCover v b q w s ⟶ pullback (toBase v b hTq hRw) t :=
  pullback.lift (fibreCoverToProd v b q w s ≫ proj v b hTq hRw) (pullback.snd _ _) (by
    rw [Category.assoc, proj_toBase, fibreCoverToProd, pullback.lift_snd_assoc, Category.assoc, hs])

lemma fibreMap_fst : fibreMap v b hTq hRw t s hs ≫ pullback.fst (toBase v b hTq hRw) t =
    fibreCoverToProd v b q w s ≫ proj v b hTq hRw := pullback.lift_fst _ _ _

lemma fibreMap_snd : fibreMap v b hTq hRw t s hs ≫ pullback.snd (toBase v b hTq hRw) t =
    pullback.snd (q ≫ v) (s ≫ w ≫ b) :=
  pullback.lift_snd _ _ _

include hT hR in
/-- The fibre of `X` is the image of `V' ×_S Spec K`, if `G` permutes the points of the fibres of
`W ⟶ B` transitively. -/
lemma surjective_fibreMap (htrans : ∀ (Ω : Type u) [Field Ω] (z z' : Spec (.of Ω) ⟶ W),
    z ≫ w = z' ≫ w → ∃ g, z ≫ R g = z') : Surjective (fibreMap v b hTq hRw t s hs) := by
  have hsurj := surjective_proj (v := v) (b := b) hT hTq hR hRw
  refine ⟨fun x ↦ ?_⟩
  obtain ⟨y₀, hy₀⟩ := hsurj.surj (pullback.fst (toBase v b hTq hRw) t x)
  -- a point with values in a field above `x` and `y₀`
  obtain ⟨y, hy₁, hy₂⟩ := Scheme.Pullback.exists_preimage_pullback
    (f := proj v b hTq hRw) (g := pullback.fst (toBase v b hTq hRw) t) y₀ x hy₀
  let Ω := (pullback (proj v b hTq hRw) (pullback.fst (toBase v b hTq hRw) t)).residueField y
  let ω : Spec (.of Ω) ⟶ _ :=
    (pullback (proj v b hTq hRw) (pullback.fst (toBase v b hTq hRw) t)).fromSpecResidueField y
  let c : Spec (.of Ω) := IsLocalRing.closedPoint Ω
  have hω : ω c = y := Scheme.fromSpecResidueField_apply _ _
  let y₁ : Spec (.of Ω) ⟶ prod v b q w := ω ≫ pullback.fst _ _
  let x₁ : Spec (.of Ω) ⟶ pullback (toBase v b hTq hRw) t := ω ≫ pullback.snd _ _
  have hyx : y₁ ≫ proj v b hTq hRw = x₁ ≫ pullback.fst _ _ := by
    simp only [y₁, x₁, Category.assoc, pullback.condition]
  let κ : Spec (.of Ω) ⟶ Spec (.of K) := x₁ ≫ pullback.snd _ _
  obtain ⟨g, hg⟩ := htrans Ω (y₁ ≫ pullback.snd _ _) (κ ≫ s) (by
    rw [Category.assoc, ← proj_toBase hTq hRw, ← Category.assoc, hyx, Category.assoc,
      pullback.condition, Category.assoc κ s w, hs]
    simp only [κ, Category.assoc])
  let y₂ := y₁ ≫ prodAction v b hTq hRw g
  have hy₂' : y₂ ≫ pullback.snd _ _ = κ ≫ s := by
    rw [Category.assoc, prodAction_snd, ← Category.assoc, hg]
  let z : Spec (.of Ω) ⟶ fibreCover v b q w s := pullback.lift (y₂ ≫ pullback.fst _ _) κ (by
    rw [Category.assoc, pullback.condition, ← Category.assoc, hy₂', Category.assoc])
  have hz : z ≫ fibreCoverToProd v b q w s = y₂ := by
    apply pullback.hom_ext
    · rw [Category.assoc, fibreCoverToProd, pullback.lift_fst, Category.comp_id, pullback.lift_fst]
    · rw [Category.assoc, fibreCoverToProd, pullback.lift_snd, pullback.lift_snd_assoc, hy₂']
  have hzx : z ≫ fibreMap v b hTq hRw t s hs = x₁ := by
    apply pullback.hom_ext
    · rw [Category.assoc, fibreMap_fst, ← Category.assoc, hz, Category.assoc, prodAction_proj, hyx]
    · rw [Category.assoc, fibreMap_snd, pullback.lift_snd]
  refine ⟨z c, ?_⟩
  rw [← Scheme.Hom.comp_apply, hzx, Scheme.Hom.comp_apply, hω, hy₂]

include hT hR in
/-- If `W ⟶ B` is étale over the point, and `G` acts freely on its fibre, the fibre of `X` is
`V' ×_S Spec K`. -/
lemma isIso_fibreMap (hfree : ∀ x g, g ∈ inertiaGroup T x → g = 1)
    (htrans : ∀ (Ω : Type u) [Field Ω] (z z' : Spec (.of Ω) ⟶ W),
      z ≫ w = z' ≫ w → ∃ g, z ≫ R g = z') [Etale (pullback.snd w t)]
    (hRfree : ∀ (Ω : Type u) [Field Ω] (κ : Spec (.of Ω) ⟶ Spec (.of K)) (g : G),
      κ ≫ s ≫ R g = κ ≫ s → g = 1) : IsIso (fibreMap v b hTq hRw t s hs) := by
  have hT' := isRightAction_prodAction (v := v) (b := b) hT hTq hR hRw
  have hsurj := surjective_fibreMap (v := v) (b := b) hT hTq hR hRw t s hs htrans
  have het := etale_proj (v := v) (b := b) hT hTq hR hRw hfree
  have hinj : UniversallyInjective (fibreMap v b hTq hRw t s hs) := by
    refine ((tfae_universallyInjective _).out 1 2 rfl rfl).mpr ?_
    intro Ω _ x₁ x₂ h
    have h' : x₁ ≫ fibreMap v b hTq hRw t s hs = x₂ ≫ fibreMap v b hTq hRw t s hs := h
    have h₁ : x₁ ≫ pullback.snd (q ≫ v) (s ≫ w ≫ b) = x₂ ≫ pullback.snd (q ≫ v) (s ≫ w ≫ b) := by
      rw [← fibreMap_snd hTq hRw t s hs, ← Category.assoc, h', Category.assoc]
    obtain ⟨g, hg⟩ := exists_comp_eq_of_comp_eq hT' (prodAction_proj hTq hRw)
      (sectionsAreInvariant_proj hTq hRw) (x₁ ≫ fibreCoverToProd v b q w s)
      (x₂ ≫ fibreCoverToProd v b q w s) (by
        rw [Category.assoc, Category.assoc, ← fibreMap_fst hTq hRw t s hs, ← Category.assoc, h',
          Category.assoc])
    have hsnd : fibreCoverToProd v b q w s ≫ pullback.snd _ _ = pullback.snd _ _ ≫ s :=
      pullback.lift_snd _ _ _
    have hfst : fibreCoverToProd v b q w s ≫ pullback.fst _ _ = pullback.fst _ _ :=
      (pullback.lift_fst _ _ _).trans (Category.comp_id _)
    have hg1 : g = 1 := by
      refine hRfree Ω (x₁ ≫ pullback.snd _ _) g ?_
      have h₂ := congrArg (· ≫ pullback.snd (q ≫ v) (w ≫ b)) hg
      simp only [Category.assoc, prodAction_snd] at h₂
      rw [reassoc_of% hsnd, hsnd] at h₂
      rw [Category.assoc, h₂, ← Category.assoc, ← h₁, Category.assoc]
    rw [hg1, hT'.map_one, Category.comp_id] at hg
    apply pullback.hom_ext
    · have h₂ := congrArg (· ≫ pullback.fst (q ≫ v) (w ≫ b)) hg
      simp only [Category.assoc] at h₂
      rwa [hfst] at h₂
    · exact h₁
  -- the section of the fibre of `W` given by `s`
  let σ : Spec (.of K) ⟶ pullback w t := pullback.lift s (𝟙 _) (by rw [hs, Category.id_comp])
  have hσ : σ ≫ pullback.snd w t = 𝟙 _ := pullback.lift_snd _ _ _
  have hσe : Etale σ := by
    have : Etale (σ ≫ pullback.snd w t) := by rw [hσ]; infer_instance
    exact Etale.of_comp σ (pullback.snd w t)
  have hetf : Etale (fibreMap v b hTq hRw t s hs) := by
    -- through the fibre of the product
    let P := pullback (proj v b hTq hRw) (pullback.fst (toBase v b hTq hRw) t)
    let l : fibreCover v b q w s ⟶ P := pullback.lift (fibreCoverToProd v b q w s)
      (fibreMap v b hTq hRw t s hs) (fibreMap_fst hTq hRw t s hs).symm
    have hl : l ≫ pullback.snd _ _ = fibreMap v b hTq hRw t s hs := pullback.lift_snd _ _ _
    let m : P ⟶ pullback w t := pullback.lift (pullback.fst _ _ ≫ pullback.snd _ _)
      (pullback.snd _ _ ≫ pullback.snd _ _) (by
        rw [Category.assoc, ← proj_toBase hTq hRw, pullback.condition_assoc, pullback.condition,
          Category.assoc])
    have hsq : IsPullback l (pullback.snd _ _) m σ := by
      have hl₁ : l ≫ pullback.fst _ _ = fibreCoverToProd v b q w s := pullback.lift_fst _ _ _
      have hl₂ : l ≫ pullback.snd _ _ = fibreMap v b hTq hRw t s hs := hl
      have hm₁ : m ≫ pullback.fst _ _ = pullback.fst _ _ ≫ pullback.snd _ _ :=
        pullback.lift_fst _ _ _
      have hm₂ : m ≫ pullback.snd _ _ = pullback.snd _ _ ≫ pullback.snd _ _ :=
        pullback.lift_snd _ _ _
      have hσ₁ : σ ≫ pullback.fst w t = s := pullback.lift_fst _ _ _
      have hf : fibreCoverToProd v b q w s ≫ pullback.fst _ _ = pullback.fst _ _ :=
        (pullback.lift_fst _ _ _).trans (Category.comp_id _)
      have hf₂ : fibreCoverToProd v b q w s ≫ pullback.snd _ _ = pullback.snd _ _ ≫ s :=
        pullback.lift_snd _ _ _
      refine ⟨⟨?_⟩, ⟨PullbackCone.IsLimit.mk _ (fun c ↦ pullback.lift
        (c.fst ≫ pullback.fst _ _ ≫ pullback.fst _ _) c.snd ?_) (fun c ↦ ?_) (fun c ↦ ?_)
        fun c e he₁ he₂ ↦ ?_⟩⟩
      · apply pullback.hom_ext
        · rw [Category.assoc, Category.assoc, hm₁, hσ₁, reassoc_of% hl₁, hf₂]
        · rw [Category.assoc, Category.assoc, hm₂, hσ, reassoc_of% hl₂, fibreMap_snd,
            Category.comp_id]
      · have h₁ := congrArg (· ≫ pullback.fst w t) c.condition
        simp only [Category.assoc, hm₁, hσ₁] at h₁
        rw [Category.assoc, Category.assoc, pullback.condition, reassoc_of% h₁]
      · have h₁ := congrArg (· ≫ pullback.fst w t) c.condition
        have h₂ := congrArg (· ≫ pullback.snd w t) c.condition
        simp only [Category.assoc, hm₁, hσ₁] at h₁
        simp only [Category.assoc, hm₂, hσ, Category.comp_id] at h₂
        have h₃ : pullback.lift (c.fst ≫ pullback.fst _ _ ≫ pullback.fst _ _) c.snd (by
            rw [Category.assoc, Category.assoc, pullback.condition, reassoc_of% h₁]) ≫
            fibreCoverToProd v b q w s = c.fst ≫ pullback.fst _ _ := by
          apply pullback.hom_ext
          · rw [Category.assoc, hf, pullback.lift_fst, Category.assoc]
          · rw [Category.assoc, hf₂, pullback.lift_snd_assoc, Category.assoc, h₁]
        apply pullback.hom_ext
        · rw [Category.assoc, hl₁, h₃]
        · apply pullback.hom_ext
          · rw [Category.assoc, Category.assoc, reassoc_of% hl₂, fibreMap_fst, ← Category.assoc, h₃,
              Category.assoc, pullback.condition, Category.assoc]
          · rw [Category.assoc, Category.assoc, reassoc_of% hl₂, fibreMap_snd, pullback.lift_snd, ← h₂,
              Category.assoc]
      · exact pullback.lift_snd _ _ _
      · apply pullback.hom_ext
        · rw [pullback.lift_fst, ← he₁, Category.assoc, reassoc_of% hl₁, hf]
        · rw [pullback.lift_snd, ← he₂]
    have : Etale l := MorphismProperty.of_isPullback hsq.flip hσe
    rw [← hl]
    infer_instance
  have : IsOpenImmersion (fibreMap v b hTq hRw t s hs) :=
    ExposeI.isOpenImmersion_of_etale_of_universallyInjective _
  exact (isIso_iff_isOpenImmersion_and_surjective _).mpr ⟨inferInstance, hsurj⟩

end Fibre

end Construction

end SGA.SGA1.ExposeXI.FreeProduct
