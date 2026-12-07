/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeIII.GerbeClass
import SGA.SGA1.ExposeIII.LiftTorsor
import SGA.SGA1.ExposeIII.ObstructionGroupTensor

/-!
# The obstruction to lifting a smooth scheme, with no condition on the diagonal (III.6.3)

Let `t : S ⟶ S'` be a first order thickening, `f : X ⟶ S` smooth and `𝒢 = ℋom(Ω_{X/S},
f^*𝒞_{S/S'})`. `LiftObstruction.lean` has the obstruction class in `H²(X, 𝒢)` for `X` with affine
diagonal. The footnote of III.6.3 says that no such condition is needed. This file proves that.

* `smoothLiftObstruction hst f ∈ H²(X, 𝒢)`: the class. `gerbeClass_eq_smoothLiftObstruction`: it can
  be computed with any affine cover and any smooth lifts of its members.
  `obstruction_eq_smoothLiftObstruction`, `smoothLiftObstruction_eq_liftObstruction`: it is the old
  class when the old class is defined.
* `smoothLiftObstruction_eq_zero_iff`: it vanishes iff `X` lifts to a smooth `S'`-scheme.
* `exists_smoothLift_of_subsingleton_H`: III.6.7 (existence) for every `X`.
* `reducedLiftObstruction`, `reducedLiftObstruction_eq_zero_iff`, `reducedLiftClassesAddTorsor`: the
  same with SGA's group, which lives on `X₀`.
-/

universe w u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TopologicalSpace
open Stacks.Thickenings TensorProduct
open Stacks.AlgebraicGeometry.InternalHomModules (sheafHomModules)

namespace SGA.SGA1.ExposeIII

variable {X S S' : Scheme.{u}} {t : S ⟶ S'} [IsClosedImmersion t] (hst : t.ker ^ 2 = ⊥)
  (f : X ⟶ S)

section Local

variable {f}

/-- III.6.8: two smooth lifts are isomorphic near every point. -/
lemma exists_hom_localLiftBand (a b : LocalLiftIndex f t) [Smooth a.2.f'] [Smooth b.2.f'] (x : X)
    (hxa : x ∈ a.1) (hxb : x ∈ b.1) : ∃ (V : X.Opens) (ha : V ≤ a.1) (hb : V ≤ b.1), x ∈ V ∧
      Nonempty ((localLiftBand hst f).Hom a b V ha hb) := by
  obtain ⟨_, ⟨V, hV, rfl⟩, hxV, hVW⟩ := X.isBasis_affineOpens.exists_subset_of_mem_open
    (show x ∈ ((a.1 ⊓ b.1 : X.Opens) : Set X) from ⟨hxa, hxb⟩) (a.1 ⊓ b.1).2
  have hVW' : V ≤ a.1 ⊓ b.1 := hVW
  exact ⟨V, hVW'.trans inf_le_left, hVW'.trans inf_le_right, hxV,
    nonempty_hom_of_isAffineOpen hst a b _ _ hV⟩

/-- The band of a family of smooth lifts is locally isomorphic. -/
lemma isLocallyIso_of_smooth {κ : Type w} (D : κ → LocalLiftIndex f t) [∀ k, Smooth (D k).2.f']
    (V : κ → X.Opens) (hV : ∀ k, V k ≤ (D k).1) :
    ((localLiftBand hst f).reindex D V hV).IsLocallyIso := fun a b x hxa hxb ↦ by
  obtain ⟨W, ha, hb, hxW, ⟨α⟩⟩ := exists_hom_localLiftBand hst (D a) (D b) x (hV a hxa) (hV b hxb)
  exact ⟨W ⊓ (V a ⊓ V b), inf_le_right.trans inf_le_left, inf_le_right.trans inf_le_right,
    ⟨hxW, hxa, hxb⟩, ⟨(localLiftBand hst f).res inf_le_left α⟩⟩

/-- The restriction of a lift to a smaller open, as an object of the local category. -/
noncomputable abbrev restrictTo (a : LocalLiftIndex f t) {O : X.Opens} (hO : O ≤ a.1) :
    LocalLiftIndex f t :=
  ⟨O, localLift hst (fun j : LocalLiftIndex f t ↦ j.2) hO⟩

/-- The restriction of a lift to `O` is isomorphic to the lift over `O`. -/
lemma nonempty_restrictTo (a : LocalLiftIndex f t) {O : X.Opens} (hO : O ≤ a.1) :
    Nonempty ((localLiftBand hst f).Hom (restrictTo hst a hO) a O le_rfl hO) := by
  obtain ⟨φ, -⟩ := exists_iso_of_chart hst (fun j : LocalLiftIndex f t ↦ j.2)
    (a := restrictTo hst a hO) (b := a) hO
    (localOpen hst (fun j : LocalLiftIndex f t ↦ j.2) hO).ι rfl
    (localLift_i_ι hst (fun j : LocalLiftIndex f t ↦ j.2) hO) le_rfl
  exact ⟨φ⟩

/-- III.6.2: isomorphisms of two local lifts over the members of an open cover of `O` that agree on
the overlaps imply that the lifts are isomorphic over `O`. -/
lemma nonempty_hom_of_compatible (a b : LocalLiftIndex f t) (O : X.Opens) (ha : O ≤ a.1)
    (hb : O ≤ b.1) {κ : Type u} (V : κ → X.Opens) (hV : ∀ k, V k ≤ O) (hcov : O ≤ ⨆ k, V k)
    (φ : ∀ k, (localLiftBand hst f).Hom a b (V k) ((hV k).trans ha) ((hV k).trans hb))
    (hφ : ∀ (k l : κ) (W : X.Opens) (hk : W ≤ V k) (hl : W ≤ V l),
      (localLiftBand hst f).res hk (φ k) = (localLiftBand hst f).res hl (φ l)) :
    Nonempty ((localLiftBand hst f).Hom a b O ha hb) := by
  let B := localLiftBand hst f
  obtain ⟨ρa⟩ := nonempty_restrictTo hst a ha
  obtain ⟨ρb⟩ := nonempty_restrictTo hst b hb
  let ρb' : B.Hom b (restrictTo hst b hb) O hb le_rfl := isoSymm ρb
  let θ (k : κ) : B.Hom (restrictTo hst a ha) (restrictTo hst b hb) (V k) (hV k) (hV k) :=
    B.comp (B.res (hV k) ρa) (B.comp (φ k) (B.res (hV k) ρb'))
  have hθ (k l : κ) {W : X.Opens} (hk : W ≤ V k) (hl : W ≤ V l) :
      B.res hk (θ k) = B.res hl (θ l) := by
    change B.res hk (B.comp _ (B.comp _ _)) = B.res hl (B.comp _ (B.comp _ _))
    rw [B.res_comp, B.res_comp, B.res_res, B.res_res, B.res_comp, B.res_comp, B.res_res, B.res_res,
      hφ k l W hk hl]
  let D := fun j : LocalLiftIndex f t ↦ j.2
  obtain ⟨g, hg, hgi⟩ := exists_hom_of_compatible hst D (a := restrictTo hst a ha)
    (b := restrictTo hst b hb) le_rfl hV hcov θ fun k l W hk hl ↦ hθ k l hk hl
  obtain ⟨h, hh, hhi⟩ := exists_hom_of_compatible hst D (a := restrictTo hst b hb)
    (b := restrictTo hst a ha) le_rfl hV hcov (fun k ↦ isoSymm (θ k)) fun k l W hk hl ↦ by
      exact (isoRestrict_isoSymm hst D hk (θ k)).trans ((congrArg isoSymm (hθ k l hk hl)).trans
        (isoRestrict_isoSymm hst D hl (θ l)).symm)
  rw [Scheme.homOfLE_rfl, Category.id_comp] at hgi hhi
  exact nonempty_iso_of_hom_of_hom hst g hg hgi h hh hhi

end Local

section Class

variable {f} {κ : Type w}

/-- III.6.3: the class in `H²(X, 𝒢)` of a family of smooth lifts of the members of an open cover. -/
noncomputable def AffineLiftFamily.gerbeClass (D : AffineLiftFamily f t κ) :
    (liftBandModule f t).H 2 :=
  CechBand.gerbeClass (F := (liftBandModule f t).toAbSheaf)
    (isLocallyIso_of_smooth hst D.lift (fun k ↦ (D.lift k).1) fun _ ↦ le_rfl) D.iSup_eq

/-- III.6.3: the class does not depend on the cover and on the lifts. -/
theorem AffineLiftFamily.gerbeClass_eq {κ' : Type*} (D : AffineLiftFamily f t κ)
    (D' : AffineLiftFamily f t κ') : D.gerbeClass hst = D'.gerbeClass hst :=
  CechBand.gerbeClass_reindex_eq (F := (liftBandModule f t).toAbSheaf) (localLiftBand hst f)
    (isLocallyIso_of_smooth hst D.lift (fun k ↦ (D.lift k).1) fun _ ↦ le_rfl)
    (isLocallyIso_of_smooth hst D'.lift (fun k ↦ (D'.lift k).1) fun _ ↦ le_rfl) D.iSup_eq D'.iSup_eq
    (fun k l x hxk hxl ↦ exists_hom_localLiftBand hst (D.lift k) (D'.lift l) x hxk hxl)
    fun k l x hxk hxl ↦ by
      obtain ⟨V, h₁, h₂, hxV, h⟩ := exists_hom_localLiftBand hst (D'.lift l) (D.lift k) x hxl hxk
      exact ⟨V, h₂, h₁, hxV, h⟩

/-- If the lifts are isomorphic over the overlaps, the class is the class of the cocycle `f_{ijk}`.
-/
theorem AffineLiftFamily.obstruction_eq_gerbeClass (D : AffineLiftFamily f t κ)
    (α : (D.band hst).Transitions) : D.obstruction hst α = D.gerbeClass hst :=
  CechBand.obstructionClass_eq_gerbeClass (F := (liftBandModule f t).toAbSheaf) _ α D.iSup_eq

variable (f) [Smooth f]

/-- III.6.3: the obstruction class in `H²(X, 𝒢)`, `𝒢 = ℋom(Ω_{X/S}, f^*𝒞_{S/S'})`, to lifting the
smooth `S`-scheme `X` along the first order thickening `S ⟶ S'`. No condition on the diagonal of
`X`. -/
noncomputable def smoothLiftObstruction : (liftBandModule f t).H 2 :=
  (exists_affineLiftFamily hst f).choose_spec.some.gerbeClass hst

variable {f} in
/-- III.6.3: the class can be computed with any affine cover and any smooth lifts of its members. -/
theorem gerbeClass_eq_smoothLiftObstruction (D : AffineLiftFamily f t κ) :
    D.gerbeClass hst = smoothLiftObstruction hst f :=
  D.gerbeClass_eq hst _

variable {f} in
/-- III.6.3: the class is the class of the cocycle `f_{ijk}`, for every affine cover, all smooth
lifts of its members and all isomorphisms between the lifts over the overlaps. -/
theorem AffineLiftFamily.obstruction_eq_smoothLiftObstruction (D : AffineLiftFamily f t κ)
    (α : (D.band hst).Transitions) : D.obstruction hst α = smoothLiftObstruction hst f :=
  (D.obstruction_eq_gerbeClass hst α).trans (gerbeClass_eq_smoothLiftObstruction hst D)

/-- For `X` with affine diagonal (e.g. separated), the class is the one defined by cocycles. -/
theorem smoothLiftObstruction_eq_liftObstruction
    [IsAffineHom (pullback.diagonal (terminal.from X))] :
    smoothLiftObstruction hst f = liftObstruction hst f := by
  obtain ⟨κ, ⟨D⟩⟩ := exists_affineLiftFamily hst f
  obtain ⟨α⟩ := D.nonempty_transitions hst
  rw [← D.obstruction_eq_smoothLiftObstruction hst α, D.obstruction_eq_liftObstruction hst α]

/-- III.6.3: the obstruction class vanishes if and only if `X` lifts to a smooth `S'`-scheme.

Differences from SGA: `S ⟶ S'` is any first order thickening (SGA: `Sₙ ⟶ Sₙ₊₁`), and `𝒢` is written
`ℋom(Ω_{X/S}, f^*𝒞_{S/S'})` on `X = Xₙ`; `reducedLiftObstruction_eq_zero_iff` has SGA's group on
`X₀`. `X` need not be separated, as SGA says in the footnote. -/
theorem smoothLiftObstruction_eq_zero_iff :
    smoothLiftObstruction hst f = 0 ↔
      ∃ (Y : Scheme.{u}) (g : Y ⟶ S') (_ : Smooth g) (k : X ⟶ Y), IsPullback k f g t := by
  obtain ⟨κ, ⟨D⟩⟩ := exists_affineLiftFamily hst f
  rw [← gerbeClass_eq_smoothLiftObstruction hst D]
  constructor
  · intro h
    obtain ⟨β, hβ⟩ := (CechBand.gerbeClass_eq_zero_iff
      (F := (liftBandModule f t).toAbSheaf) _ D.iSup_eq
      (fun k ↦ (liftBandModule f t).H'_subsingleton_of_isAffineOpen (D.isAffineOpen k) 0)
      fun a b O ha hb {κ} V hV hcov φ hφ ↦
        nonempty_hom_of_compatible hst (D.lift a) (D.lift b) O ha hb V hV hcov φ hφ).mp h
    obtain ⟨B, c, hc, hcf, hci, -⟩ := exists_flatDeformation_of_cocycleCondition hst
      (fun k ↦ (D.lift k).2) (β := β) hβ D.iSup_eq
    exact ⟨B.X', B.f', smooth_of_charts D.iSup_eq (fun k ↦ (D.lift k).2) B
      (B.surjective hst).surj c hcf hci, B.i, B.isPullback⟩
  · rintro ⟨Y, g, hg, k, hk⟩
    let A : FlatDeformation t f := { X' := Y, f' := g, i := k, isPullback := hk }
    let s : LocalLiftIndex f t := ⟨⊤, atTop A⟩
    have hs : Smooth s.2.f' := hg
    refine CechBand.gerbeClass_eq_zero (F := (liftBandModule f t).toAbSheaf) (localLiftBand hst f)
      (τ := D.lift) _ D.iSup_eq s le_rfl
      (isLocallyIso_of_smooth hst (fun _ : PUnit.{1} ↦ s) (fun _ ↦ ⊤) fun _ ↦ le_rfl)
      (fun k x hx ↦ exists_hom_localLiftBand hst (D.lift k) s x hx trivial) fun k x hx ↦ ?_
    obtain ⟨V, h₁, h₂, hxV, h⟩ := exists_hom_localLiftBand hst s (D.lift k) x trivial hx
    exact ⟨V, h₂, h₁, hxV, h⟩

/-- III.6.3: a smooth lift exists iff the obstruction class vanishes. The isomorphism classes of
smooth lifts then form a principal homogeneous space under `H¹(X, 𝒢)`
(`smoothLiftClassesAddTorsor`). -/
theorem nonempty_smoothLift_iff_smoothLiftObstruction :
    Nonempty (SmoothLift f t) ↔ smoothLiftObstruction hst f = 0 := by
  rw [smoothLiftObstruction_eq_zero_iff]
  exact ⟨fun ⟨A⟩ ↦ ⟨A.1.X', A.1.f', A.2, A.1.i, A.1.isPullback⟩, fun ⟨Y, g, hg, k, hk⟩ ↦
    ⟨⟨{ X' := Y, f' := g, i := k, isPullback := hk }, hg⟩⟩⟩

include hst in
/-- III.6.7 (existence), for every smooth `X`: if `H²(X, 𝒢) = 0`, then `X` lifts to a smooth
`S'`-scheme. -/
theorem exists_smoothLift_of_subsingleton_H (h : Subsingleton ((liftBandModule f t).H 2)) :
    Nonempty (SmoothLift f t) :=
  (nonempty_smoothLift_iff_smoothLiftObstruction hst f).mpr (Subsingleton.elim _ _)

end Class

section Reduction

variable {S₀ X₀ : Scheme.{u}} {w : S₀ ⟶ S} [IsClosedImmersion w] {f₀ : X₀ ⟶ S₀} {j : X₀ ⟶ X}
  (hj : IsPullback j f₀ f w) (hmul : (w ≫ t).ker * t.ker = ⊥)

omit [IsClosedImmersion w] in
variable (t w) in
lemma isQuasicoherent_conormalOnReduction :
    (conormalOnReduction t w).IsQuasicoherent :=
  haveI := Stacks.AlgebraicGeometry.ClosedImmersionTFAE.isQuasicoherent_idealSheaf t
  SheafOfModules.modulePullback_isQuasicoherent _ _

/-- III.6.3: SGA's group. `Hⁱ(X, 𝒢) ≅ Hⁱ(X₀, ℋom(Ω_{X₀/S₀}, f₀^* gr))`, where `gr`
(`conormalOnReduction`) is the module on `S₀` defined by the ideal of `S` in `S'`, for a closed
subscheme `S₀` of `S` whose ideal kills the ideal of `S`. For `S₀ ⊂ Sₙ ⊂ Sₙ₊₁` it is SGA's
`grⁿ⁺¹(𝒪_S)`. -/
noncomputable def liftBandCohomologyReductionEquiv (i : ℕ) :
    (liftBandModule f t).H i ≃+
      (sheafHomModules (Scheme.Hom.relativeDifferentials f₀)
        ((Scheme.Modules.pullback f₀).obj (conormalOnReduction t w))).H i :=
  haveI : IsClosedImmersion j := MorphismProperty.of_isPullback hj.flip inferInstance
  haveI := isQuasicoherent_conormalOnReduction t w
  sheafHAddEquivGraded t (conormalOnReduction t w) hj (conormalSheafIsoOnReduction t w hst hmul) i

variable [Smooth f]

/-- III.6.3: the obstruction class in `H²(X₀, ℋom(Ω_{X₀/S₀}, f₀^* gr))`. -/
noncomputable def reducedLiftObstruction :
    (sheafHomModules (Scheme.Hom.relativeDifferentials f₀)
      ((Scheme.Modules.pullback f₀).obj (conormalOnReduction t w))).H 2 :=
  liftBandCohomologyReductionEquiv hst f hj hmul 2 (smoothLiftObstruction hst f)

/-- III.6.3: let `S₀ ⊂ S ⊂ S'` be closed subschemes, the ideal of `S` in `S'` of square zero and
killed by the ideal of `S₀` (SGA: `S₀ ⊂ Sₙ ⊂ Sₙ₊₁`). Let `X` be smooth over `S` and `X₀ = X ×_S S₀`.
The class in `H²(X₀, ℋom(Ω_{X₀/S₀}, f₀^* gr))` vanishes iff `X` lifts to a smooth `S'`-scheme.

Differences from SGA: SGA writes the module `𝔤_{X₀/S₀} ⊗ grⁿ⁺¹(𝒪_S)`, which is this one because
`Ω_{X₀/S₀}` is locally free of finite rank. `X` need not be separated (SGA's footnote) and no scheme
need be noetherian. -/
theorem reducedLiftObstruction_eq_zero_iff :
    reducedLiftObstruction hst f hj hmul = 0 ↔
      ∃ (Y : Scheme.{u}) (g : Y ⟶ S') (_ : Smooth g) (k : X ⟶ Y), IsPullback k f g t := by
  rw [reducedLiftObstruction, EmbeddingLike.map_eq_zero_iff]
  exact smoothLiftObstruction_eq_zero_iff hst f

/-- III.6.3: if `X` lifts to a smooth `S'`-scheme, the isomorphism classes of its lifts form a
principal homogeneous space under `H¹(X₀, ℋom(Ω_{X₀/S₀}, f₀^* gr))`. -/
@[implicit_reducible]
noncomputable def reducedLiftClassesAddTorsor (h : Nonempty (SmoothLift f t)) :
    AddTorsor ((sheafHomModules (Scheme.Hom.relativeDifferentials f₀)
      ((Scheme.Modules.pullback f₀).obj (conormalOnReduction t w))).H 1) (SmoothLiftClasses f t) :=
  addTorsorOfAddEquiv (liftBandCohomologyReductionEquiv hst f hj hmul 1)
    (smoothLiftClassesAddTorsor hst h)

end Reduction

section Affine

variable (A : Type u) [CommRing A] (I : Ideal A) (n : ℕ)
  [Module.Finite (A ⧸ I ^ (0 + 1)) (AdicGraded A I n)]
  [Module.Projective (A ⧸ I ^ (0 + 1)) (AdicGraded A I n)]
  {X₀ Xn : Scheme.{u}} (f₀ : X₀ ⟶ adicThickening A I 0) (fn : Xn ⟶ adicThickening A I n)
  (j : X₀ ⟶ Xn) (hj : IsPullback j f₀ fn (adicThickeningZeroTo A I n)) [Smooth fn]

/-- III.6.9: the obstruction class in `H²(X₀, 𝔤) ⊗ grⁿ⁺¹`, with no condition on the diagonal of
`Xₙ`. -/
noncomputable def gradedSmoothLiftObstruction :
    letI := homUnitCohomologyModule (R := CommRingCat.of (A ⧸ I ^ (0 + 1))) f₀
      (Scheme.Hom.relativeDifferentials f₀) 2
    (sheafHomModules (Scheme.Hom.relativeDifferentials f₀)
      (SheafOfModules.unit X₀.ringCatSheaf)).H 2 ⊗[A ⧸ I ^ (0 + 1)] AdicGraded A I n :=
  haveI := (isFirstOrderThickening_adicThickeningSucc A I n).1
  liftBandCohomologyTensorEquiv A I n f₀ fn j hj 2
    (smoothLiftObstruction (isFirstOrderThickening_adicThickeningSucc A I n).2 fn)

/-- III.6.9: let `grⁿ⁺¹ = Iⁿ⁺¹/Iⁿ⁺²` be a finitely generated projective `A/I`-module and `Xₙ` smooth
over `Sₙ = Spec (A/Iⁿ⁺¹)`. The class in `H²(X₀, 𝔤) ⊗ grⁿ⁺¹` vanishes if and only if `Xₙ` is the
reduction of a smooth scheme over `Sₙ₊₁`. No condition on the diagonal of `Xₙ`. -/
theorem gradedSmoothLiftObstruction_eq_zero_iff :
    gradedSmoothLiftObstruction A I n f₀ fn j hj = 0 ↔
      ∃ (Y : Scheme.{u}) (g : Y ⟶ adicThickening A I (n + 1)) (_ : Smooth g) (k : Xn ⟶ Y),
        IsPullback k fn g (adicThickeningSucc A I n) := by
  have := (isFirstOrderThickening_adicThickeningSucc A I n).1
  rw [gradedSmoothLiftObstruction, EmbeddingLike.map_eq_zero_iff]
  exact smoothLiftObstruction_eq_zero_iff (isFirstOrderThickening_adicThickeningSucc A I n).2 fn

end Affine

end SGA.SGA1.ExposeIII
