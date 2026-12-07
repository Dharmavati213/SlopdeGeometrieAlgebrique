/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.GroupScheme.LocalPropertyDescent

/-!
# SGA 3, Exposé VI_B, 2.1–2.4: open subgroups defined by open properties

Let `u : G ⟶ H` be a homomorphism of group schemes over any scheme `S`.

* `IsOpenSubgroup V`: the open subset `V` of `G` has an open image `U` in `S`, and is stable under
  `(g, h) ↦ g h⁻¹`. Then `V` is an open subgroup scheme of `G` over `U` (`IsOpenSubgroup.one_mem`,
  `inv_mem`, `mul_mem`).
* `locus P f`: the largest open subset on which `f` has property `P`.
* 2.2: `isOpenSubgroup_flatLocus`, `isOpenSubgroup_smoothLocus`, `isOpenSubgroup_etaleLocus`,
  `isOpenSubgroup_universallyOpenLocus`.
* 2.3: the same for `G` over `S`, without any assumption on `G`.
* 2.4: if `G` has one of these properties near the unit section, there is an open subgroup scheme of
  `G`, over all of `S`, with this property.
* 2.1: `isOpenSubgroup_preimage`, for a property which is local on the target for the fpqc topology.
-/

set_option backward.isDefEq.respectTransparency.types false

universe u

open CategoryTheory Limits AlgebraicGeometry AlgebraicGeometry.GroupScheme MonoidalCategory
open CartesianMonoidalCategory MonObj Topology

namespace SGA.SGA3.ExposeVIB

/-- The largest open subset on which `f` has property `P`. -/
def locus (P : MorphismProperty Scheme.{u}) {X Y : Scheme.{u}} (f : X ⟶ Y) : X.Opens :=
  ⟨{x | HoldsAt P f x}, HoldsAt.isOpen_setOf⟩

lemma mem_locus {P : MorphismProperty Scheme.{u}} {X Y : Scheme.{u}} {f : X ⟶ Y} {x : X} :
    x ∈ locus P f ↔ HoldsAt P f x := Iff.rfl

/-- `f` has property `P` on its locus. -/
lemma locus_prop (P : MorphismProperty Scheme.{u}) [IsZariskiLocalAtSource P] {X Y : Scheme.{u}}
    (f : X ⟶ Y) : P ((locus P f).ι ≫ f) :=
  HoldsAt.forall_iff.mp fun x ↦ (HoldsAt.comp_ι_iff _ x).mpr x.2

/-- The locus is the largest open subset on which `f` has property `P`. -/
lemma le_locus {P : MorphismProperty Scheme.{u}} {X Y : Scheme.{u}} {f : X ⟶ Y} {U : X.Opens}
    (hU : P (U.ι ≫ f)) : U ≤ locus P f := fun _ hx ↦ ⟨U, hx, hU⟩

variable {S : Scheme.{u}} {G H : Over S} [GrpObj G] [GrpObj H]

/-- An open subset `V` of a group scheme `G` over `S` is an open subgroup scheme over an open
subscheme of `S`: its image in `S` is open, and `V` is stable under `(g, h) ↦ g h⁻¹`. -/
structure IsOpenSubgroup (V : G.left.Opens) : Prop where
  isOpen_image : IsOpen (G.hom '' V)
  mul_inv_mem (p : (G ⊗ G).left) (h₁ : (fst G G).left p ∈ V) (h₂ : (snd G G).left p ∈ V) :
    (fst G G * (snd G G)⁻¹).left p ∈ V

namespace IsOpenSubgroup

variable {V : G.left.Opens} (hV : IsOpenSubgroup V)

include hV

/-- An open subgroup contains the unit section over its image in `S`. -/
lemma one_mem {s : S} (hs : s ∈ G.hom '' V) : (η[G] : 𝟙_ (Over S) ⟶ G).left s ∈ V := by
  obtain ⟨x, hx, rfl⟩ := hs
  have h := hV.mul_inv_mem ((lift (𝟙 G) (𝟙 G)).left x)
    (by rw [← Scheme.Hom.comp_apply, ← Over.comp_left, lift_fst]; exact hx)
    (by rw [← Scheme.Hom.comp_apply, ← Over.comp_left, lift_snd]; exact hx)
  have e : lift (𝟙 G) (𝟙 G) ≫ (fst G G * (snd G G)⁻¹) = toUnit G ≫ η[G] := by
    rw [MonObj.comp_mul, GrpObj.comp_inv, lift_fst, lift_snd, mul_inv_cancel, Hom.one_def]
  rw [← Scheme.Hom.comp_apply, ← Over.comp_left, e, Over.comp_left, Scheme.Hom.comp_apply] at h
  have e2 : (toUnit G).left = G.hom := (Category.comp_id _).symm.trans (Over.w (toUnit G))
  rwa [e2] at h

/-- An open subgroup is stable under inversion. -/
lemma inv_mem {x : G.left} (hx : x ∈ V) : (ι[G] : G ⟶ G).left x ∈ V := by
  have e2 : (toUnit G).left = G.hom := (Category.comp_id _).symm.trans (Over.w (toUnit G))
  have h := hV.mul_inv_mem ((lift (toUnit G ≫ η[G]) (𝟙 G)).left x)
    (by
      rw [← Scheme.Hom.comp_apply, ← Over.comp_left, lift_fst, Over.comp_left,
        Scheme.Hom.comp_apply, e2]
      exact hV.one_mem ⟨x, hx, rfl⟩)
    (by rw [← Scheme.Hom.comp_apply, ← Over.comp_left, lift_snd]; exact hx)
  have e : lift (toUnit G ≫ η[G]) (𝟙 G) ≫ (fst G G * (snd G G)⁻¹) = ι[G] := by
    rw [MonObj.comp_mul, GrpObj.comp_inv, lift_fst, lift_snd, ← Hom.one_def, _root_.one_mul,
      Hom.inv_def, Category.id_comp]
  rwa [← Scheme.Hom.comp_apply, ← Over.comp_left, e] at h

/-- An open subgroup is stable under multiplication. -/
lemma mul_mem (p : (G ⊗ G).left) (h₁ : (fst G G).left p ∈ V) (h₂ : (snd G G).left p ∈ V) :
    (fst G G * snd G G).left p ∈ V := by
  have h := hV.mul_inv_mem ((lift (fst G G) (snd G G)⁻¹).left p)
    (by rw [← Scheme.Hom.comp_apply, ← Over.comp_left, lift_fst]; exact h₁)
    (by
      rw [← Scheme.Hom.comp_apply, ← Over.comp_left, lift_snd, Hom.inv_def, Over.comp_left,
        Scheme.Hom.comp_apply]
      exact hV.inv_mem h₂)
  have e : lift (fst G G) (snd G G)⁻¹ ≫ (fst G G * (snd G G)⁻¹) = fst G G * snd G G := by
    rw [MonObj.comp_mul, GrpObj.comp_inv, lift_fst, lift_snd, inv_inv]
  rwa [← Scheme.Hom.comp_apply, ← Over.comp_left, e] at h

end IsOpenSubgroup

section General

omit [GrpObj G] in
/-- The square of the second projections `G × T ⟶ T` and `G × G ⟶ G` is cartesian. -/
lemma isPullback_whiskerLeft_left {T : Over S} (a : T ⟶ G) :
    IsPullback (G ◁ a).left (snd G T).left (snd G G).left a.left := by
  have : IsPullback (G ◁ a) (snd G T) (snd G G) a := by
    refine IsPullback.of_isLimit' ⟨whiskerLeft_snd _ _⟩ (PullbackCone.IsLimit.mk _
      (fun s ↦ lift (s.fst ≫ fst G G) s.snd) (fun s ↦ ?_) (fun s ↦ lift_snd _ _)
      (fun s m h₁ h₂ ↦ ?_))
    · refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
      · rw [Category.assoc, whiskerLeft_fst, lift_fst]
      · rw [Category.assoc, whiskerLeft_snd, lift_snd_assoc, s.condition]
    · refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
      · rw [lift_fst, ← h₁, Category.assoc, whiskerLeft_fst]
      · rw [h₂, lift_snd]
  exact this.map (Over.forget _)

variable (u : G ⟶ H) [IsMonHom u]

/-- Let `Φ` be a condition on points which is compatible with the base changes of `u` along morphisms
with property `Q`. If the points of `G` which satisfy it for `u` form an open subset `V`, and
`V ⟶ S` has property `Q`, then `V` is stable under `(g, h) ↦ g h⁻¹`. -/
theorem mul_inv_mem_of_locus (Q : MorphismProperty Scheme.{u}) [Q.IsStableUnderBaseChange]
    (Φ : ∀ {X Y : Scheme.{u}}, (X ⟶ Y) → Set X)
    (hΦ : ∀ {X' Y' : Scheme.{u}} {p : X' ⟶ G.left} {f' : X' ⟶ Y'} {q : Y' ⟶ H.left},
      IsPullback p f' u.left q → Q q → ∀ x' : X', x' ∈ Φ f' ↔ p x' ∈ Φ u.left)
    (V : G.left.Opens) (hV : ∀ x, x ∈ V ↔ x ∈ Φ u.left) (hQ : Q (V.ι ≫ G.hom))
    (p : (G ⊗ G).left) (h₁ : (fst G G).left p ∈ V) (h₂ : (snd G G).left p ∈ V) :
    (fst G G * (snd G G)⁻¹).left p ∈ V := by
  let T : Over S := Over.mk (V.ι ≫ G.hom)
  let a : T ⟶ G := Over.homMk V.ι
  obtain ⟨p', hp', -⟩ := AlgebraicGeometry.Scheme.exists_preimage_of_isPullback
    (isPullback_whiskerLeft_left a) p ⟨_, h₂⟩ rfl
  have e1 : (fst G T).left p' = (fst G G).left p := by
    rw [← hp', ← Scheme.Hom.comp_apply, ← Over.comp_left, whiskerLeft_fst]
  have e2 : (GroupScheme.translate a⁻¹).left p' = (fst G G * (snd G G)⁻¹).left p := by
    rw [← hp', ← Scheme.Hom.comp_apply, ← Over.comp_left, MonObj.comp_mul, GrpObj.comp_inv,
      whiskerLeft_fst, whiskerLeft_snd, GroupScheme.translate, GrpObj.comp_inv]
  rw [hV, ← e2, ← mem_locus_translate_iff u Q Φ hΦ hQ a⁻¹, e1, ← hV]
  exact h₁

end General

section Loci

variable (u : G ⟶ H) [IsMonHom u]

/-- "Flat and locally of finite presentation". -/
abbrev flatLfp : MorphismProperty Scheme.{u} := @Flat ⊓ @LocallyOfFinitePresentation

omit [GrpObj G] [GrpObj H] [IsMonHom u] in
/-- If `G` or `H` is flat, and `G` or `H` is locally of finite presentation, then so is the flat locus
of `u` over `S`. -/
lemma flatLfp_of_le {V : G.left.Opens} (hV : flatLfp (V.ι ≫ u.left))
    (hf : Flat G.hom ∨ Flat H.hom)
    (hl : LocallyOfFinitePresentation G.hom ∨ LocallyOfFinitePresentation H.hom) :
    flatLfp (V.ι ≫ G.hom) := by
  have hw : V.ι ≫ G.hom = (V.ι ≫ u.left) ≫ H.hom := by rw [Category.assoc, Over.w]
  have := hV.1
  have := hV.2
  refine ⟨?_, ?_⟩
  · rcases hf with h | h
    · infer_instance
    · rw [hw]
      infer_instance
  · rcases hl with h | h
    · infer_instance
    · rw [hw]
      infer_instance

omit [GrpObj G] in
lemma isOpen_image_of_flatLfp {V : G.left.Opens} (hV : flatLfp (V.ι ≫ G.hom)) :
    IsOpen (G.hom '' V) := by
  have := hV.1
  have := hV.2
  have h1 : G.hom '' V = Set.range (V.ι ≫ G.hom) := by
    ext s
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨⟨x, hx⟩, rfl⟩
    · rintro ⟨x, rfl⟩
      exact ⟨x.1, x.2, rfl⟩
  rw [h1]
  exact (V.ι ≫ G.hom).isOpenMap.isOpen_range

instance : IsZariskiLocalAtSource flatLfp.{u} :=
  inferInstanceAs (IsZariskiLocalAtSource (@Flat ⊓ @LocallyOfFinitePresentation))

/-- VI_B 2.2 (i): suppose that `G` or `H` is flat over `S`, and that `G` or `H` is locally of finite
presentation. The largest open subset of `G` on which `u` is flat and locally of finite presentation
is an open subgroup over an open subscheme of `S`. -/
theorem isOpenSubgroup_flatLocus (hf : Flat G.hom ∨ Flat H.hom)
    (hl : LocallyOfFinitePresentation G.hom ∨ LocallyOfFinitePresentation H.hom) :
    IsOpenSubgroup (locus flatLfp u.left) := by
  have hQ := flatLfp_of_le u (locus_prop flatLfp u.left) hf hl
  exact ⟨isOpen_image_of_flatLfp hQ, mul_inv_mem_of_locus u flatLfp
    (fun {X Y} f ↦ {x | HoldsAt flatLfp f x}) (fun h hq x' ↦ HoldsAt.flat_iff h hq x') _
    (fun _ ↦ Iff.rfl) hQ⟩

/-- VI_B 2.2 (i), "smooth": suppose that `G` or `H` is flat over `S`, and that `G` or `H` is locally of
finite presentation. The largest open subset of `G` on which `u` is smooth is an open subgroup over an
open subscheme of `S`. -/
theorem isOpenSubgroup_smoothLocus (hf : Flat G.hom ∨ Flat H.hom)
    (hl : LocallyOfFinitePresentation G.hom ∨ LocallyOfFinitePresentation H.hom) :
    IsOpenSubgroup (locus @Smooth u.left) := by
  have hQ := flatLfp_of_le u (HoldsAt.smooth_le _ _ _ (locus_prop @Smooth u.left)) hf hl
  exact ⟨isOpen_image_of_flatLfp hQ, mul_inv_mem_of_locus u flatLfp
    (fun {X Y} f ↦ {x | HoldsAt @Smooth f x}) (fun h hq x' ↦ HoldsAt.smooth_iff h hq x') _
    (fun _ ↦ Iff.rfl) hQ⟩

/-- VI_B 2.2 (i), "étale": suppose that `G` or `H` is flat over `S`, and that `G` or `H` is locally of
finite presentation. The largest open subset of `G` on which `u` is étale is an open subgroup over an
open subscheme of `S`. -/
theorem isOpenSubgroup_etaleLocus (hf : Flat G.hom ∨ Flat H.hom)
    (hl : LocallyOfFinitePresentation G.hom ∨ LocallyOfFinitePresentation H.hom) :
    IsOpenSubgroup (locus @Etale u.left) := by
  have hQ := flatLfp_of_le u (HoldsAt.etale_le _ _ _ (locus_prop @Etale u.left)) hf hl
  exact ⟨isOpen_image_of_flatLfp hQ, mul_inv_mem_of_locus u flatLfp
    (fun {X Y} f ↦ {x | HoldsAt @Etale f x}) (fun h hq x' ↦ HoldsAt.etale_iff h hq x') _
    (fun _ ↦ Iff.rfl) hQ⟩

/-- VI_B 2.2 (ii): suppose that `G` or `H` is universally open over `S`. The largest open subset of
`G` on which `u` is universally open is an open subgroup over an open subscheme of `S`. -/
theorem isOpenSubgroup_universallyOpenLocus (hG : UniversallyOpen G.hom ∨ UniversallyOpen H.hom) :
    IsOpenSubgroup (locus @UniversallyOpen u.left) := by
  let V := locus @UniversallyOpen u.left
  have hV : UniversallyOpen (V.ι ≫ u.left) := locus_prop @UniversallyOpen u.left
  have hQ : UniversallyOpen (V.ι ≫ G.hom) := by
    rcases hG with h | h
    · infer_instance
    · have hw : V.ι ≫ G.hom = (V.ι ≫ u.left) ≫ H.hom := by rw [Category.assoc, Over.w]
      rw [hw]
      infer_instance
  refine ⟨?_, mul_inv_mem_of_locus u @UniversallyOpen
    (fun {X Y} f ↦ {x | HoldsAt @UniversallyOpen f x})
    (fun h hq x' ↦ HoldsAt.universallyOpen_iff h hq x') _ (fun _ ↦ Iff.rfl) hQ⟩
  have h1 : G.hom '' V = Set.range (V.ι ≫ G.hom) := by
    ext s
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨⟨x, hx⟩, rfl⟩
    · rintro ⟨x, rfl⟩
      exact ⟨x.1, x.2, rfl⟩
  rw [h1]
  exact (V.ι ≫ G.hom).isOpenMap.isOpen_range

end Loci

section Structure

variable (G)

omit [GrpObj G] in
lemma toUnit_left_eq : (toUnit G).left = G.hom :=
  (Category.comp_id _).symm.trans (Over.w (toUnit G))

lemma isMonHom_toUnit' : IsMonHom (toUnit G) where
  one_hom := toUnit_unique _ _
  mul_hom := toUnit_unique _ _

/-- VI_B 2.3: the largest open subset of `G` which is flat and locally of finite presentation over
`S` is an open subgroup over an open subscheme of `S`. -/
theorem isOpenSubgroup_flat : IsOpenSubgroup (locus flatLfp G.hom) := by
  have := isMonHom_toUnit' G
  have h := isOpenSubgroup_flatLocus (toUnit G) (Or.inr (inferInstanceAs (Flat (𝟙 S))))
    (Or.inr (inferInstanceAs (LocallyOfFinitePresentation (𝟙 S))))
  rwa [toUnit_left_eq] at h

/-- VI_B 2.3, "smooth": the largest open subset of `G` which is smooth over `S` is an open subgroup
over an open subscheme of `S`. -/
theorem isOpenSubgroup_smooth : IsOpenSubgroup (locus @Smooth G.hom) := by
  have := isMonHom_toUnit' G
  have h := isOpenSubgroup_smoothLocus (toUnit G) (Or.inr (inferInstanceAs (Flat (𝟙 S))))
    (Or.inr (inferInstanceAs (LocallyOfFinitePresentation (𝟙 S))))
  rwa [toUnit_left_eq] at h

/-- VI_B 2.3, "étale": the largest open subset of `G` which is étale over `S` is an open subgroup over
an open subscheme of `S`. -/
theorem isOpenSubgroup_etale : IsOpenSubgroup (locus @Etale G.hom) := by
  have := isMonHom_toUnit' G
  have h := isOpenSubgroup_etaleLocus (toUnit G) (Or.inr (inferInstanceAs (Flat (𝟙 S))))
    (Or.inr (inferInstanceAs (LocallyOfFinitePresentation (𝟙 S))))
  rwa [toUnit_left_eq] at h

/-- VI_B 2.3, "universally open": the largest open subset of `G` which is universally open over `S`
is an open subgroup over an open subscheme of `S`. -/
theorem isOpenSubgroup_universallyOpen : IsOpenSubgroup (locus @UniversallyOpen G.hom) := by
  have := isMonHom_toUnit' G
  have h := isOpenSubgroup_universallyOpenLocus (toUnit G)
    (Or.inr (inferInstanceAs (UniversallyOpen (𝟙 S))))
  rwa [toUnit_left_eq] at h

variable {G}

/-- VI_B 2.4, for a property `P` as in 2.3: if `G` has property `P` on an open neighbourhood `X` of
the unit section, then there is an open subgroup scheme of `G` with property `P`, which contains `X`.
Its image in `S` is `S`. -/
theorem exists_isOpenSubgroup {P : MorphismProperty Scheme.{u}} [IsZariskiLocalAtSource P]
    (hP : IsOpenSubgroup (locus P G.hom)) (X : G.left.Opens)
    (hX : ∀ s : S, (η[G] : 𝟙_ (Over S) ⟶ G).left s ∈ X) (h : P (X.ι ≫ G.hom)) :
    ∃ V : G.left.Opens, IsOpenSubgroup V ∧ X ≤ V ∧ G.hom '' V = Set.univ ∧ P (V.ι ≫ G.hom) := by
  refine ⟨locus P G.hom, hP, le_locus h, Set.eq_univ_of_forall fun s ↦ ?_, locus_prop P G.hom⟩
  refine ⟨_, le_locus h (hX s), ?_⟩
  rw [← Scheme.Hom.comp_apply, Over.w]
  rfl

/-- VI_B 2.4, "flat and locally of finite presentation". -/
theorem exists_isOpenSubgroup_flat (X : G.left.Opens)
    (hX : ∀ s : S, (η[G] : 𝟙_ (Over S) ⟶ G).left s ∈ X) (h : flatLfp (X.ι ≫ G.hom)) :
    ∃ V : G.left.Opens, IsOpenSubgroup V ∧ X ≤ V ∧ G.hom '' V = Set.univ ∧
      flatLfp (V.ι ≫ G.hom) :=
  exists_isOpenSubgroup (isOpenSubgroup_flat G) X hX h

/-- VI_B 2.4, "smooth". -/
theorem exists_isOpenSubgroup_smooth (X : G.left.Opens)
    (hX : ∀ s : S, (η[G] : 𝟙_ (Over S) ⟶ G).left s ∈ X) (h : Smooth (X.ι ≫ G.hom)) :
    ∃ V : G.left.Opens, IsOpenSubgroup V ∧ X ≤ V ∧ G.hom '' V = Set.univ ∧
      Smooth (V.ι ≫ G.hom) :=
  exists_isOpenSubgroup (P := @Smooth) (isOpenSubgroup_smooth G) X hX h

/-- VI_B 2.4, "étale". -/
theorem exists_isOpenSubgroup_etale (X : G.left.Opens)
    (hX : ∀ s : S, (η[G] : 𝟙_ (Over S) ⟶ G).left s ∈ X) (h : Etale (X.ι ≫ G.hom)) :
    ∃ V : G.left.Opens, IsOpenSubgroup V ∧ X ≤ V ∧ G.hom '' V = Set.univ ∧
      Etale (V.ι ≫ G.hom) :=
  exists_isOpenSubgroup (P := @Etale) (isOpenSubgroup_etale G) X hX h

/-- VI_B 2.4, "universally open". -/
theorem exists_isOpenSubgroup_universallyOpen (X : G.left.Opens)
    (hX : ∀ s : S, (η[G] : 𝟙_ (Over S) ⟶ G).left s ∈ X) (h : UniversallyOpen (X.ι ≫ G.hom)) :
    ∃ V : G.left.Opens, IsOpenSubgroup V ∧ X ≤ V ∧ G.hom '' V = Set.univ ∧
      UniversallyOpen (V.ι ≫ G.hom) :=
  exists_isOpenSubgroup (P := @UniversallyOpen) (isOpenSubgroup_universallyOpen G) X hX h

end Structure

section Target

/-- "Flat and universally open". -/
abbrev flatOpen : MorphismProperty Scheme.{u} := @Flat ⊓ @UniversallyOpen

/-- A property which is local on the target and descends along faithfully flat quasi-compact morphisms
descends along faithfully flat universally open morphisms. -/
lemma descendsAlong_flatOpen (P : MorphismProperty Scheme.{u}) [IsZariskiLocalAtTarget P]
    [P.DescendsAlong (@Surjective ⊓ @Flat ⊓ @QuasiCompact)] :
    P.DescendsAlong (@Surjective ⊓ @Flat ⊓ @UniversallyOpen) := by
  apply IsZariskiLocalAtTarget.descendsAlong
  rintro R X Y f g ⟨⟨h₁, h₂⟩, h₃⟩ H
  obtain ⟨V, hV, e⟩ := f.isOpenMap.exists_opens_image_eq_of_prespectralSpace
    f.continuous (by simp) isOpen_univ isCompact_univ
  refine MorphismProperty.of_isPullback_of_descendsAlong (Q := @Surjective ⊓ @Flat ⊓ @QuasiCompact)
    (.paste_vert (.of_hasPullback (Scheme.Opens.ι (X := X) V) _) (.of_hasPullback f g))
      ⟨⟨?_, inferInstance⟩,
      (quasiCompact_iff_compactSpace _).mpr (isCompact_iff_compactSpace.mp hV)⟩ ?_
  · exact ⟨fun x ↦ have ⟨y, hyV, e⟩ := e.ge (Set.mem_univ x); ⟨⟨y, hyV⟩, e⟩⟩
  · exact IsZariskiLocalAtTarget.of_isPullback (.flip <| .of_hasPullback _ _) H

/-- The morphism `f` has property `P` over an open neighbourhood of `y`. -/
def HoldsOver (P : MorphismProperty Scheme.{u}) {X Y : Scheme.{u}} (f : X ⟶ Y) (y : Y) : Prop :=
  ∃ W : Y.Opens, y ∈ W ∧ P (pullback.snd f W.ι)

lemma HoldsOver.isOpen_setOf {P : MorphismProperty Scheme.{u}} {X Y : Scheme.{u}} {f : X ⟶ Y} :
    IsOpen {y | HoldsOver P f y} := by
  rw [isOpen_iff_forall_mem_open]
  rintro y ⟨W, hyW, hW⟩
  exact ⟨W, fun z hz ↦ ⟨W, hz, hW⟩, W.isOpen, hyW⟩

/-- VI_B 2.1.1: let `P` be a property which is local for the fpqc topology. The largest open subset
over which `f` has property `P` is compatible with flat universally open base changes. -/
theorem HoldsOver.iff_of_isPullback {P : MorphismProperty Scheme.{u}} [P.IsStableUnderBaseChange]
    [IsZariskiLocalAtTarget P] [P.DescendsAlong (@Surjective ⊓ @Flat ⊓ @QuasiCompact)]
    {X Y X' Y' : Scheme.{u}} {p : X' ⟶ X} {f' : X' ⟶ Y'} {f : X ⟶ Y} {q : Y' ⟶ Y}
    (h : IsPullback p f' f q) (hq : flatOpen q) (y' : Y') :
    HoldsOver P f' y' ↔ HoldsOver P f (q y') := by
  have := descendsAlong_flatOpen P
  constructor
  · rintro ⟨W', hyW', hW'⟩
    have := hq.1
    have := hq.2
    let W : Y.Opens := ⟨q '' W', q.isOpenMap _ W'.isOpen⟩
    have hr : Set.range (W'.ι ≫ q) ⊆ Set.range W.ι := by
      rw [Scheme.Opens.range_ι]
      rintro _ ⟨z, rfl⟩
      exact ⟨z.1, z.2, rfl⟩
    let g : W'.toScheme ⟶ W := IsOpenImmersion.lift W.ι (W'.ι ≫ q) hr
    have hg : g ≫ W.ι = W'.ι ≫ q := IsOpenImmersion.lift_fac _ _ _
    have hgQ : flatOpen g := MorphismProperty.of_isPullback (P := flatOpen)
      (isPullback_lift_opens (W'.ι ≫ q) W hr) ⟨inferInstance, inferInstance⟩
    have hgs : Surjective g := by
      refine ⟨fun y ↦ ?_⟩
      obtain ⟨z, hz, hzy⟩ := y.2
      refine ⟨⟨z, hz⟩, W.ι.injective ?_⟩
      rw [← Scheme.Hom.comp_apply, hg]
      exact hzy
    refine ⟨W, ⟨y', hyW', rfl⟩, ?_⟩
    have h1 : IsPullback (pullback.fst f' W'.ι ≫ p) (pullback.snd f' W'.ι) f (W'.ι ≫ q) :=
      (IsPullback.of_hasPullback f' W'.ι).paste_horiz h
    rw [← hg] at h1
    have h2 := IsPullback.of_right' h1 (IsPullback.of_hasPullback f W.ι)
    exact MorphismProperty.of_isPullback_of_descendsAlong
      (Q := (@Surjective ⊓ @Flat ⊓ @UniversallyOpen : MorphismProperty Scheme.{u})) h2.flip
      ⟨⟨hgs, hgQ.1⟩, hgQ.2⟩ hW'
  · rintro ⟨W, hyW, hW⟩
    refine ⟨q ⁻¹ᵁ W, hyW, ?_⟩
    have h1 : IsPullback (pullback.fst f' (q ⁻¹ᵁ W).ι ≫ p) (pullback.snd f' (q ⁻¹ᵁ W).ι) f
        ((q ⁻¹ᵁ W).ι ≫ q) := (IsPullback.of_hasPullback f' (q ⁻¹ᵁ W).ι).paste_horiz h
    rw [← morphismRestrict_ι] at h1
    have h2 := IsPullback.of_right' h1 (IsPullback.of_hasPullback f W.ι)
    exact MorphismProperty.of_isPullback h2 hW

variable (u : G ⟶ H) [IsMonHom u]

/-- VI_B 2.1: let `P` be a property which is local for the fpqc topology, and suppose that `G` is flat
and universally open over `S`. Let `W` be the largest open subset of `H` over which `u` has property
`P`. Then the inverse image of `W` in `G` is an open subgroup over an open subscheme of `S`. -/
theorem isOpenSubgroup_preimage (P : MorphismProperty Scheme.{u}) [P.IsStableUnderBaseChange]
    [IsZariskiLocalAtTarget P] [P.DescendsAlong (@Surjective ⊓ @Flat ⊓ @QuasiCompact)]
    [Flat G.hom] [UniversallyOpen G.hom] :
    IsOpenSubgroup (u.left ⁻¹ᵁ ⟨{y | HoldsOver P u.left y}, HoldsOver.isOpen_setOf⟩) := by
  refine ⟨G.hom.isOpenMap _ (TopologicalSpace.Opens.isOpen _), mul_inv_mem_of_locus u flatOpen
    (fun {X Y} f ↦ {x | HoldsOver P f (f x)}) (fun {X' Y' p f' q} h hq x' ↦ ?_) _
    (fun _ ↦ Iff.rfl) ⟨inferInstance, inferInstance⟩⟩
  change HoldsOver P f' (f' x') ↔ HoldsOver P u.left (u.left (p x'))
  rw [HoldsOver.iff_of_isPullback h hq, ← Scheme.Hom.comp_apply, ← h.w, Scheme.Hom.comp_apply]

end Target

end SGA.SGA3.ExposeVIB
