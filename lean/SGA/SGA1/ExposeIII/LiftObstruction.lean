/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeIII.CechObstructionClass
import SGA.SGA1.ExposeIII.LiftGlueCharts
import SGA.SGA1.ExposeIII.LiftBandSheafHom
import SGA.Foundations.Cohomology.LerayTransfer

/-!
# The obstruction class in `H²` to lifting a smooth scheme (III.6.3, first half)

Let `t : S ⟶ S'` be a first order thickening, `f : X ⟶ S` smooth with `X` of affine diagonal (for
example separated), and `𝒢 = ℋom(Ω_{X/S}, f^*𝒞_{S/S'})` (`liftBandModule f t`).

* `localLiftBand hst f`: all flat lifts of all open subschemes of `X`, as a `CechBand` for the sheaf
  `𝒢` (the "local category" of Remark III.6.4).
* `nonempty_hom_of_isAffineOpen`: two smooth lifts are isomorphic over an affine open (III.6.8).
* `liftObstruction hst f ∈ H²(X, 𝒢)`: the obstruction class of III.6.3.
* `obstructionClass_eq_liftObstruction`: it is the class of the cocycle `f_{ijk}` for every affine
  cover, all smooth lifts of its members and all isomorphisms between them on the overlaps.
* `liftObstruction_eq_zero_iff`: it vanishes iff `X` lifts to a smooth `S'`-scheme.
-/

universe w u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TopologicalSpace
open Stacks.Thickenings

namespace SGA.SGA1.ExposeIII

variable {X S S' : Scheme.{u}} {t : S ⟶ S'} [IsClosedImmersion t] (hst : t.ker ^ 2 = ⊥)
  (f : X ⟶ S)

/-- The index set of the local category of III.6.3: an open `U` of `X` and a flat lift of `U`. -/
abbrev LocalLiftIndex {X S S' : Scheme.{u}} (f : X ⟶ S) (t : S ⟶ S') : Type (u + 1) :=
  Σ U : X.Opens, FlatDeformation t (U.ι ≫ f)

/-- All flat lifts of all open subschemes of `X`, with their isomorphisms, as a band for the sheaf
`𝒢 = ℋom(Ω_{X/S}, f^*𝒞_{S/S'})` (III.6.1–III.6.2, Remark III.6.4). -/
noncomputable abbrev localLiftBand :
    CechBand.{u} (fun j : LocalLiftIndex f t ↦ j.1) (liftBandModule f t).toAbSheaf.obj :=
  (liftCechBand hst (fun j : LocalLiftIndex f t ↦ j.2)).ofIso (liftBandSheafHomIso f hst).symm

section Affine

include hst in
/-- A morphism over `S'` from a lift of an affine scheme to a smooth lift, compatible with the
closed immersions (III.5.5). -/
lemma exists_hom_of_smooth_of_isAffine {Z : Scheme.{u}} [IsAffine Z] {g : Z ⟶ S}
    (A B : FlatDeformation t g) [Smooth B.f'] :
    ∃ h : A.X' ⟶ B.X', h ≫ B.f' = A.f' ∧ A.i ≫ h = B.i := by
  have := isClosedImmersion_flatDeformation_i A
  have : IsAffine A.X' := isAffine_of_isThickening (i := A.i)
    ⟨inferInstance, (A.surjective hst).surj⟩
  exact exists_extension_of_isNilpotent B.f' A.f' A.i ⟨2, (A.ker_sq hst).trans rfl⟩ B.i
    (B.isPullback.w.trans A.isPullback.w.symm)

include hst in
/-- Two lifts with morphisms in both directions (over `S'`, compatible with the closed immersions)
are isomorphic: every endomorphism of a flat lift is an automorphism (III.6.1). -/
lemma nonempty_iso_of_hom_of_hom {Z : Scheme.{u}} {g : Z ⟶ S} {A B : FlatDeformation t g}
    (h : A.X' ⟶ B.X') (h₁ : h ≫ B.f' = A.f') (h₂ : A.i ≫ h = B.i)
    (k : B.X' ⟶ A.X') (k₁ : k ≫ A.f' = B.f') (k₂ : B.i ≫ k = A.i) :
    Nonempty (FlatDeformation.Iso A B) := by
  have := isClosedImmersion_flatDeformation_i A
  have := isClosedImmersion_flatDeformation_i B
  have i₁ : IsIso (h ≫ k) := isIso_of_comm_of_isPullback (A.ker_sq hst) hst A.isPullback (h ≫ k)
    (by rw [Category.assoc, k₁, h₁]) (by rw [← Category.assoc, h₂, k₂])
  have i₂ : IsIso (k ≫ h) := isIso_of_comm_of_isPullback (B.ker_sq hst) hst B.isPullback (k ≫ h)
    (by rw [Category.assoc, h₁, k₁]) (by rw [← Category.assoc, k₂, h₂])
  have : Mono h := mono_of_mono h k
  have : IsSplitEpi h := IsSplitEpi.mk' ⟨inv (k ≫ h) ≫ k, by
    rw [Category.assoc, IsIso.inv_hom_id]⟩
  have : IsIso h := isIso_of_mono_of_isSplitEpi h
  exact ⟨⟨asIso h, h₂, h₁⟩⟩

include hst in
/-- III.6.8 (uniqueness): two smooth lifts of an affine scheme are isomorphic. -/
lemma nonempty_iso_of_smooth_of_isAffine {Z : Scheme.{u}} [IsAffine Z] {g : Z ⟶ S}
    (A B : FlatDeformation t g) [Smooth A.f'] [Smooth B.f'] :
    Nonempty (FlatDeformation.Iso A B) := by
  obtain ⟨h, h₁, h₂⟩ := exists_hom_of_smooth_of_isAffine hst A B
  obtain ⟨k, k₁, k₂⟩ := exists_hom_of_smooth_of_isAffine hst B A
  exact nonempty_iso_of_hom_of_hom hst h h₁ h₂ k k₁ k₂

variable {f} in
/-- III.6.8 (uniqueness) in the local category: over an affine open, two smooth lifts are
isomorphic. -/
lemma nonempty_hom_of_isAffineOpen (a b : LocalLiftIndex f t) [Smooth a.2.f'] [Smooth b.2.f']
    {V : X.Opens} (ha : V ≤ a.1) (hb : V ≤ b.1) (hV : IsAffineOpen V) :
    Nonempty ((localLiftBand hst f).Hom a b V ha hb) := by
  have : IsAffine V.toScheme := hV
  have : Smooth (localLift hst (fun j : LocalLiftIndex f t ↦ j.2) ha).f' := by
    change Smooth ((localOpen hst (fun j : LocalLiftIndex f t ↦ j.2) ha).ι ≫ a.2.f')
    infer_instance
  have : Smooth (localLift hst (fun j : LocalLiftIndex f t ↦ j.2) hb).f' := by
    change Smooth ((localOpen hst (fun j : LocalLiftIndex f t ↦ j.2) hb).ι ≫ b.2.f')
    infer_instance
  exact nonempty_iso_of_smooth_of_isAffine hst
    (localLift hst (fun j : LocalLiftIndex f t ↦ j.2) ha)
    (localLift hst (fun j : LocalLiftIndex f t ↦ j.2) hb)

end Affine

section Families

/-- A family of smooth lifts of the members of an affine open cover of `X`. -/
structure AffineLiftFamily {X S S' : Scheme.{u}} (f : X ⟶ S) (t : S ⟶ S') (κ : Type w) where
  /-- The members of the cover, with their lifts. -/
  lift : κ → LocalLiftIndex f t
  smooth : ∀ k, Smooth (lift k).2.f'
  isAffineOpen : ∀ k, IsAffineOpen (lift k).1
  iSup_eq : ⨆ k, (lift k).1 = ⊤

attribute [instance] AffineLiftFamily.smooth

variable {f} {κ : Type w} (D : AffineLiftFamily f t κ)

namespace AffineLiftFamily

/-- The band of an affine family of smooth lifts. -/
noncomputable abbrev band :
    CechBand.{u} (fun k ↦ (D.lift k).1) (liftBandModule f t).toAbSheaf.obj :=
  (localLiftBand hst f).reindex D.lift (fun k ↦ (D.lift k).1) fun _ ↦ le_rfl

/-- On a scheme with affine diagonal, the lifts of an affine family are isomorphic on the overlaps
(III.6.3, the choice of the `f_{ji}`). -/
lemma nonempty_transitions [IsAffineHom (pullback.diagonal (terminal.from X))] :
    Nonempty (D.band hst).Transitions :=
  ⟨fun x ↦ (nonempty_hom_of_isAffineOpen hst (D.lift (x 0)) (D.lift (x 1)) _ _
    (CohomologyAux.isAffineOpen_cechOpen _ D.isAffineOpen x)).some⟩

end AffineLiftFamily

include hst in
variable (f) in
/-- A smooth `S`-scheme has an affine open cover whose members have smooth lifts (III.4.1). -/
lemma exists_affineLiftFamily [Smooth f] :
    ∃ κ : Type u, Nonempty (AffineLiftFamily f t κ) := by
  let κ : Type u := {p : X.affineOpens × S'.affineOpens // p.1.1 ≤ f ⁻¹ᵁ (t ⁻¹ᵁ p.2.1)}
  choose D hD using fun p : κ ↦ exists_smooth_flatDeformation_of_isAffineOpen hst
    (f := f) p.1.1.2 p.1.2.2 p.2
  refine ⟨κ, ⟨⟨fun p ↦ ⟨p.1.1.1, D p⟩, hD, fun p ↦ p.1.1.2, eq_top_iff.mpr fun x _ ↦ ?_⟩⟩⟩
  obtain ⟨_, ⟨W, hW, rfl⟩, hxW, -⟩ := S'.isBasis_affineOpens.exists_subset_of_mem_open
    (Set.mem_univ (t (f x))) isOpen_univ
  obtain ⟨_, ⟨V, hV, rfl⟩, hxV, hVW⟩ := X.isBasis_affineOpens.exists_subset_of_mem_open
    (show x ∈ f ⁻¹ᵁ (t ⁻¹ᵁ W) from hxW) (f ⁻¹ᵁ (t ⁻¹ᵁ W)).2
  exact TopologicalSpace.Opens.mem_iSup.mpr ⟨⟨(⟨V, hV⟩, ⟨W, hW⟩), hVW⟩, hxV⟩

end Families

section Charts

variable {f}

omit [IsClosedImmersion t] in
/-- A flat lift of `X` covered by smooth charts is smooth. -/
lemma smooth_of_charts {κ : Type*} {U : κ → X.Opens} (hU : ⨆ k, U k = ⊤)
    (D : ∀ k, FlatDeformation t ((U k).ι ≫ f)) [∀ k, Smooth (D k).f'] (B : FlatDeformation t f)
    (hB : Function.Surjective B.i) (c : ∀ k, (D k).X' ⟶ B.X') [∀ k, IsOpenImmersion (c k)]
    (hcf : ∀ k, c k ≫ B.f' = (D k).f') (hci : ∀ k, (D k).i ≫ c k = (U k).ι ≫ B.i) :
    Smooth B.f' := by
  have : IsZariskiLocalAtSource @Smooth.{u} := HasRingHomProperty.instIsZariskiLocalAtSource
  refine IsZariskiLocalAtSource.of_iSup_eq_top (fun k ↦ (c k).opensRange) ?_ fun k ↦ ?_
  · refine eq_top_iff.mpr fun y _ ↦ ?_
    obtain ⟨x, rfl⟩ := hB y
    obtain ⟨k, hk⟩ := Opens.mem_iSup.mp (hU.ge (Set.mem_univ x))
    let z : (U k).toScheme := ⟨x, hk⟩
    refine Opens.mem_iSup.mpr ⟨k, (D k).i z, ?_⟩
    have e : ((D k).i ≫ c k) z = ((U k).ι ≫ B.i) z := by rw [hci]
    rw [Scheme.Hom.comp_apply, Scheme.Hom.comp_apply] at e
    exact e
  · have e : (c k).opensRange.ι ≫ B.f' = (c k).isoOpensRange.inv ≫ (D k).f' := by
      rw [← hcf, ← Category.assoc, Scheme.Hom.isoOpensRange_inv_comp]
    rw [e]
    infer_instance

end Charts

section Class

variable {f}

/-- III.6.3: the class in `H²(X, 𝒢)` of the cocycle `f_{ijk}` of an affine family of smooth lifts
and of isomorphisms between them on the overlaps. -/
noncomputable def AffineLiftFamily.obstruction {κ : Type w} (D : AffineLiftFamily f t κ)
    (α : (D.band hst).Transitions) : (liftBandModule f t).H 2 :=
  CechBand.obstructionClass (F := (liftBandModule f t).toAbSheaf) α D.iSup_eq

variable [IsAffineHom (pullback.diagonal (terminal.from X))]

/-- III.6.3: the class does not depend on the affine cover, the lifts and the isomorphisms. -/
theorem AffineLiftFamily.obstruction_eq {κ₁ : Type w} {κ₂ : Type*} (D₁ : AffineLiftFamily f t κ₁)
    (D₂ : AffineLiftFamily f t κ₂) (α₁ : (D₁.band hst).Transitions)
    (α₂ : (D₂.band hst).Transitions) : D₁.obstruction hst α₁ = D₂.obstruction hst α₂ :=
  CechBand.obstructionClass_reindex_eq (F := (liftBandModule f t).toAbSheaf) (localLiftBand hst f)
    α₁ α₂ D₁.iSup_eq D₂.iSup_eq fun k l ↦ nonempty_hom_of_isAffineOpen hst (D₁.lift k) (D₂.lift l)
      _ _ ((D₁.isAffineOpen k).inf (D₂.isAffineOpen l))

variable (f) [Smooth f]

/-- III.6.3: the obstruction class in `H²(X, 𝒢)`, `𝒢 = ℋom(Ω_{X/S}, f^*𝒞_{S/S'})`, to lifting the
smooth `S`-scheme `X` along the first order thickening `S ⟶ S'`. It is the class of the cocycle
`f_{ijk}` of any affine family of smooth lifts (`obstruction_eq_liftObstruction`). -/
noncomputable def liftObstruction : (liftBandModule f t).H 2 :=
  (exists_affineLiftFamily hst f).choose_spec.some.obstruction hst
    ((exists_affineLiftFamily hst f).choose_spec.some.nonempty_transitions hst).some

variable {f} in
/-- III.6.3: the obstruction class is the class of the cocycle `f_{ijk}` for every affine open cover
of `X`, all smooth lifts of its members and all isomorphisms between them on the overlaps. -/
theorem AffineLiftFamily.obstruction_eq_liftObstruction {κ : Type w} (D : AffineLiftFamily f t κ)
    (α : (D.band hst).Transitions) : D.obstruction hst α = liftObstruction hst f :=
  D.obstruction_eq hst _ α _

/-- III.6.3: the obstruction class vanishes if and only if `X` lifts to a smooth `S'`-scheme.

Differences from SGA: `S ⟶ S'` is any first order thickening (SGA: `Sₙ ⟶ Sₙ₊₁`, the infinitesimal
neighbourhoods of a closed subscheme), and `𝒢` is written `ℋom(Ω_{X/S}, f^*𝒞_{S/S'})` on `X = Xₙ`
(SGA: `𝔤_{X₀/S₀} ⊗ gr^{n+1}` on `X₀`). `X` is only assumed to have affine diagonal (SGA:
separated). -/
theorem liftObstruction_eq_zero_iff :
    liftObstruction hst f = 0 ↔
      ∃ (Y : Scheme.{u}) (g : Y ⟶ S') (_ : Smooth g) (k : X ⟶ Y), IsPullback k f g t := by
  obtain ⟨κ, ⟨D⟩⟩ := exists_affineLiftFamily hst f
  obtain ⟨α⟩ := D.nonempty_transitions hst
  rw [← D.obstruction_eq_liftObstruction hst α]
  constructor
  · intro h
    obtain ⟨β, hβ⟩ := (CechBand.obstructionClass_eq_zero_iff α D.iSup_eq fun k ↦
      (liftBandModule f t).H'_subsingleton_of_isAffineOpen (D.isAffineOpen k) 0).mp h
    obtain ⟨B, c, hc, hcf, hci, -⟩ := exists_flatDeformation_of_cocycleCondition hst
      (fun k ↦ (D.lift k).2) (β := β) hβ D.iSup_eq
    exact ⟨B.X', B.f', smooth_of_charts D.iSup_eq (fun k ↦ (D.lift k).2) B
      (B.surjective hst).surj c hcf hci, B.i, B.isPullback⟩
  · rintro ⟨Y, g, hg, k, hk⟩
    let A : FlatDeformation t f := { X' := Y, f' := g, i := k, isPullback := hk }
    let s : LocalLiftIndex f t := ⟨⊤, atTop A⟩
    have hs : Smooth s.2.f' := hg
    refine CechBand.obstructionClass_eq_zero (F := (liftBandModule f t).toAbSheaf)
      (localLiftBand hst f) (τ := D.lift) α D.iSup_eq s le_rfl ?_ fun k ↦
        (nonempty_hom_of_isAffineOpen hst s (D.lift k) _ _ (D.isAffineOpen k)).some
    exact ⟨CategoryTheory.Iso.refl _, Category.comp_id _, Category.id_comp _⟩

end Class

end SGA.SGA1.ExposeIII
