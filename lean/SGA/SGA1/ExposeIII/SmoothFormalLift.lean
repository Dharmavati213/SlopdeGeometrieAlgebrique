/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeIII.LiftBandSheafHom
import SGA.SGA1.ExposeIII.LiftBandModuleAdic
import SGA.SGA1.ExposeIII.SmoothProjectiveLift

/-!
# Formal smooth lifts (III.6.10) and smooth projective lifts (III.7.3)

SGA 1 III.6.10: let `A` be a noetherian ring, `𝔪` an ideal, `Sₙ = Spec(A/𝔪ⁿ⁺¹)` and `X₀` a smooth
`S₀`-scheme with `H²(X₀, 𝔤_{X₀/S₀}) = 0`. Then `X₀` extends to a compatible system of smooth
`Sₙ`-schemes `Xₙ` (a formal smooth lift). SGA lifts step by step with III.6.7: the obstruction to
lifting `Xₙ` to `Sₙ₊₁` lies in `H²(Xₙ, 𝒢ₙ)`, `𝒢ₙ = ℋom(Ω_{Xₙ/Sₙ}, fₙ^*𝒞_{Sₙ/Sₙ₊₁})`, and SGA
identifies `𝒢ₙ` with `𝔤_{X₀/S₀} ⊗ grⁿ⁺¹`.

* `exists_smooth_tower_of_subsingleton_H`: III.6.10 (existence) for quasi-compact `X₀` with affine
  diagonal, the vanishing of the obstruction groups `H²(Xₙ, 𝒢ₙ)` of the successive lifts being a
  hypothesis;
* `exists_smooth_tower_of_subsingleton_H_relativeTangentModule`: III.6.10 (existence) with SGA's
  hypothesis `H²(X₀, 𝔤_{X₀/S₀}) = 0`, for `𝔪` maximal (`𝒢ₙ = 𝔤 ⊗ grⁿ⁺¹`,
  `subsingleton_H_liftBandModule_of_adic` in `LiftBandModuleAdic.lean`);
* `exists_smooth_isProjectiveMorphism_lift_of_subsingleton_H_relativeTangentModule`: III.7.3,
  `H²(X₀, 𝔤) = H²(X₀, 𝒪) = 0`, the algebraization being III.7.2 (`ProjectiveAlgebraization.lean`);
  `exists_smooth_isProjectiveMorphism_lift_of_subsingleton_H` is the same with the vanishing of the
  obstruction groups as hypothesis.

Along the way: a thickening of a scheme with affine diagonal has affine diagonal
(`isAffineHom_diagonal_of_isThickening`, Stacks Tag 06AD).
-/

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry IsLocalRing
open Stacks.Thickenings

namespace SGA.SGA1.ExposeIII

/-- A thickening `X ⟶ Y` (surjective closed immersion) of a scheme with affine diagonal has affine
diagonal: if `U, V ⊆ Y` are affine, `U ∩ V` is a thickening of the affine `(U ∩ V) ∩ X`
(Stacks, Tag 06AD). -/
lemma isAffineHom_diagonal_of_isThickening {X Y : Scheme.{u}} (k : X ⟶ Y) [IsClosedImmersion k]
    (hk : Function.Surjective k) [IsAffineHom (pullback.diagonal (terminal.from X))] :
    IsAffineHom (pullback.diagonal (terminal.from Y)) := by
  refine isAffineHom_diagonal_iff.mpr fun _ _ V₁ _ V₂ _ hV₁ hV₂ ↦ ?_
  have h₁ : IsAffineOpen (k ⁻¹ᵁ V₁) := hV₁.preimage k
  have h₂ : IsAffineOpen (k ⁻¹ᵁ V₂) := hV₂.preimage k
  have h : IsAffineOpen (k ⁻¹ᵁ (V₁ ⊓ V₂)) := by
    rw [Scheme.Hom.preimage_inf]
    exact h₁.inf h₂
  have : IsAffine (k ⁻¹ᵁ (V₁ ⊓ V₂)).toScheme := h
  have hsurj : Function.Surjective (k ∣_ (V₁ ⊓ V₂)) := by
    rintro ⟨y, hy⟩
    obtain ⟨x, rfl⟩ := hk y
    exact ⟨⟨x, hy⟩, Subtype.ext (morphismRestrict_base_coe k (V₁ ⊓ V₂) ⟨x, hy⟩)⟩
  exact isAffine_of_isThickening (i := k ∣_ (V₁ ⊓ V₂)) ⟨inferInstance, hsurj⟩

variable (A : Type u) [CommRing A] (𝔪 : Ideal A)

/-- The closed immersion `S₀ = Spec(A/𝔪) ⟶ Sₙ = Spec(A/𝔪ⁿ⁺¹)`. -/
noncomputable abbrev adicThickeningZeroTo (n : ℕ) :
    adicThickening A 𝔪 0 ⟶ adicThickening A 𝔪 n :=
  Spec.map (CommRingCat.ofHom (Ideal.Quotient.factorPow 𝔪 (Nat.succ_le_succ (Nat.zero_le n))))

lemma adicThickeningZeroTo_comp_succ (n : ℕ) :
    adicThickeningZeroTo A 𝔪 n ≫ adicThickeningSucc A 𝔪 n = adicThickeningZeroTo A 𝔪 (n + 1) := by
  rw [adicThickeningSucc, ← Spec.map_comp]
  congr 1
  ext x
  rfl

lemma adicThickeningZeroTo_zero : adicThickeningZeroTo A 𝔪 0 = 𝟙 _ := by
  rw [← Spec.map_id]
  exact congrArg Spec.map (by ext x; rfl)

variable [IsNoetherianRing A]

/-- One step of III.6.10: a smooth `Sₙ`-scheme `Xₙ` reducing to `X₀`, quasi-compact with affine
diagonal and with `H²(Xₙ, 𝒢ₙ) = 0`, lifts to a smooth `Sₙ₊₁`-scheme with the same properties. -/
lemma exists_smooth_lift_adicThickeningSucc {X₀ : Scheme.{u}} (f₀ : X₀ ⟶ adicThickening A 𝔪 0)
    (n : ℕ) {X : Scheme.{u}} (q : X ⟶ adicThickening A 𝔪 n) [Smooth q] [CompactSpace X]
    [IsAffineHom (pullback.diagonal (terminal.from X))] (j : X₀ ⟶ X)
    (hj : IsPullback j f₀ q (adicThickeningZeroTo A 𝔪 n))
    (hH : Subsingleton ((liftBandModule q (adicThickeningSucc A 𝔪 n)).H 2)) :
    ∃ (Y : Scheme.{u}) (g : Y ⟶ adicThickening A 𝔪 (n + 1)) (k : X ⟶ Y), Smooth g ∧
      IsPullback k q g (adicThickeningSucc A 𝔪 n) ∧ CompactSpace Y ∧
      IsAffineHom (pullback.diagonal (terminal.from Y)) ∧
      IsPullback (j ≫ k) f₀ g (adicThickeningZeroTo A 𝔪 (n + 1)) := by
  have h := isFirstOrderThickening_adicThickeningSucc A 𝔪 n
  have := h.1
  obtain ⟨Y, g, hg, k, hk⟩ :=
    exists_smooth_lift_of_subsingleton_H_liftBandModule (f := q) h.2 hH
  have hsurj : Surjective (adicThickeningSucc A 𝔪 n) :=
    ⟨(IsFirstOrderThickening.isThickening h).2⟩
  have : IsClosedImmersion k := MorphismProperty.of_isPullback hk.flip inferInstance
  have hks : Surjective k := MorphismProperty.of_isPullback hk.flip hsurj
  have : CompactSpace Y := hks.surj.compactSpace k.continuous
  have := isAffineHom_diagonal_of_isThickening k hks.surj
  refine ⟨Y, g, k, hg, hk, inferInstance, inferInstance, ?_⟩
  rw [← adicThickeningZeroTo_comp_succ]
  exact hj.paste_horiz hk

/-- III.6.10 (existence): let `A` be a noetherian ring, `𝔪` an ideal, `Sₙ = Spec(A/𝔪ⁿ⁺¹)`, and
`X₀` a smooth `S₀`-scheme, quasi-compact with affine diagonal (e.g. separated). Assume that for
every smooth `Sₙ`-scheme `Xₙ` reducing to `X₀` (`X₀ = Xₙ ×_{Sₙ} S₀`) the group
`H²(Xₙ, ℋom(Ω_{Xₙ/Sₙ}, fₙ^*𝒞_{Sₙ/Sₙ₊₁}))` vanishes. Then `X₀` extends to a system of smooth
`Sₙ`-schemes `Xₙ` with cartesian transition squares `Xₙ = Xₙ₊₁ ×_{Sₙ₊₁} Sₙ` (a formal smooth
lift of `X₀`).

Differences from SGA: SGA assumes `H²(X₀, 𝔤_{X₀/S₀}) = 0` and identifies the obstruction groups
with `H²(X₀, 𝔤 ⊗ grⁿ⁺¹)`; here the vanishing of the obstruction groups is the hypothesis. `X₀`
is assumed quasi-compact with affine diagonal (SGA's III.6 tacitly uses a finite affine cover of
a separated `X₀`). -/
theorem exists_smooth_tower_of_subsingleton_H {X₀ : Scheme.{u}} (f₀ : X₀ ⟶ adicThickening A 𝔪 0)
    [Smooth f₀] [CompactSpace X₀] [IsAffineHom (pullback.diagonal (terminal.from X₀))]
    (hH : ∀ (n : ℕ) {X : Scheme.{u}} (q : X ⟶ adicThickening A 𝔪 n) [Smooth q] (j : X₀ ⟶ X),
      IsPullback j f₀ q (adicThickeningZeroTo A 𝔪 n) →
        Subsingleton ((liftBandModule q (adicThickeningSucc A 𝔪 n)).H 2)) :
    ∃ (X : ℕ → Scheme.{u}) (q : ∀ n, X n ⟶ adicThickening A 𝔪 n) (i : ∀ n, X n ⟶ X (n + 1))
      (e : X 0 = X₀), (∀ n, Smooth (q n)) ∧ q 0 = eqToHom e ≫ f₀ ∧
        ∀ n, IsPullback (i n) (q n) (q (n + 1)) (adicThickeningSucc A 𝔪 n) := by
  have step (n : ℕ) (X : Scheme.{u}) (q : X ⟶ adicThickening A 𝔪 n) (_ : Smooth q)
      (_ : CompactSpace X) (_ : IsAffineHom (pullback.diagonal (terminal.from X))) (j : X₀ ⟶ X)
      (hj : IsPullback j f₀ q (adicThickeningZeroTo A 𝔪 n)) :=
    exists_smooth_lift_adicThickeningSucc A 𝔪 f₀ n q j hj (hH n q j hj)
  choose Y g k hg hk hY hdY hj using step
  let seq : ∀ n, Σ X : Scheme.{u}, Σ' (q : X ⟶ adicThickening A 𝔪 n) (_ : Smooth q)
      (_ : CompactSpace X) (_ : IsAffineHom (pullback.diagonal (terminal.from X)))
      (j : X₀ ⟶ X), IsPullback j f₀ q (adicThickeningZeroTo A 𝔪 n) := fun n ↦
    Nat.rec ⟨X₀, f₀, inferInstance, inferInstance, inferInstance, 𝟙 X₀, by
        rw [adicThickeningZeroTo_zero]
        exact IsPullback.of_horiz_isIso ⟨by rw [Category.id_comp, Category.comp_id]⟩⟩
      (fun n d ↦ ⟨Y n d.1 d.2.1 d.2.2.1 d.2.2.2.1 d.2.2.2.2.1 d.2.2.2.2.2.1 d.2.2.2.2.2.2,
        g n _ _ _ _ _ _ _, hg n _ _ _ _ _ _ _, hY n _ _ _ _ _ _ _, hdY n _ _ _ _ _ _ _,
        _, hj n _ _ _ _ _ _ _⟩) n
  exact ⟨fun n ↦ (seq n).1, fun n ↦ (seq n).2.1,
    fun n ↦ k n _ _ (seq n).2.2.1 (seq n).2.2.2.1 (seq n).2.2.2.2.1 (seq n).2.2.2.2.2.1
      (seq n).2.2.2.2.2.2, rfl, fun n ↦ (seq n).2.2.1, (Category.id_comp _).symm,
    fun n ↦ hk n _ _ _ _ _ _ _⟩

/-- III.7.3: let `A` be a complete noetherian local ring with maximal ideal `𝔪`, and `X₀` a smooth
projective scheme over `k = A/𝔪` with `H²(X₀, 𝒪_{X₀}) = 0` and such that the obstruction groups of
III.6.10 vanish. Then there is a smooth projective `A`-scheme `X` with `X ×_A k = X₀`.

Differences from SGA: SGA's hypothesis `H²(X₀, 𝔤_{X₀/k}) = 0` is replaced by the vanishing of the
obstruction groups `H²(Xₙ, ℋom(Ω_{Xₙ/Sₙ}, fₙ^*𝒞_{Sₙ/Sₙ₊₁}))` for all smooth `Xₙ` over
`Sₙ = Spec(A/𝔪ⁿ⁺¹)` reducing to `X₀` (SGA identifies them with `H²(X₀, 𝔤) ⊗ grⁿ⁺¹`). The residue
field is `A ⧸ 𝔪 ^ (0 + 1)`. "Projective" is `AlgebraicGeometry.IsProjectiveMorphism` and `H²` is
`CategoryTheory.Sheaf.H`, as in `exists_isProjectiveMorphism_algebraization`. -/
theorem exists_smooth_isProjectiveMorphism_lift_of_subsingleton_H (A : Type u) [CommRing A]
    [IsLocalRing A] [IsNoetherianRing A] [IsAdicComplete (maximalIdeal A) A] {X₀ : Scheme.{u}}
    (f₀ : X₀ ⟶ adicThickening A (maximalIdeal A) 0) [Smooth f₀]
    (hproj : IsProjectiveMorphism f₀)
    (hH : ∀ (n : ℕ) {X : Scheme.{u}} (q : X ⟶ adicThickening A (maximalIdeal A) n) [Smooth q]
      (j : X₀ ⟶ X), IsPullback j f₀ q (adicThickeningZeroTo A (maximalIdeal A) n) →
        Subsingleton ((liftBandModule q (adicThickeningSucc A (maximalIdeal A) n)).H 2))
    (h0 : ∀ y : CategoryTheory.Sheaf.H.{u} ((SheafOfModules.toSheaf X₀.ringCatSheaf).obj
      (SheafOfModules.unit X₀.ringCatSheaf)) 2, y = 0) :
    ∃ (X : Scheme.{u}) (f : X ⟶ Spec (.of A)), Smooth f ∧ IsProjectiveMorphism f ∧
      ∃ k : X₀ ⟶ X, IsPullback k f₀ f (adicThickeningι A (maximalIdeal A) 0) := by
  -- `X₀` is quasi-compact and separated
  have : IsProper f₀ := isProper_of_isProjectiveMorphism f₀ hproj
  have : CompactSpace X₀ := QuasiCompact.compactSpace_of_compactSpace f₀
  have : IsSeparated (terminal.from X₀) := by
    rw [Subsingleton.elim (terminal.from X₀) (f₀ ≫ terminal.from _)]
    infer_instance
  -- the formal lift
  obtain ⟨X, q, i, rfl, hsm, hq0, hcart⟩ :=
    exists_smooth_tower_of_subsingleton_H A (maximalIdeal A) f₀ hH
  rw [eqToHom_refl, Category.id_comp] at hq0
  subst hq0
  have hfl : ∀ n, Flat (q n) := fun n ↦ by
    have := hsm n
    infer_instance
  -- its algebraization
  obtain ⟨Y, f, hf, k, -, hkcart⟩ :=
    exists_isProjectiveMorphism_algebraization A q i hcart hproj h0
  have : IsProper f := isProper_of_isProjectiveMorphism f hf
  -- which is flat, because its truncations are
  have : Flat f :=
    AlgebraicGeometry.C1590Private.ContractionDeformation.flat_of_flat_adicBaseChange f fun n ↦ by
      rw [← (hkcart n).isoPullback_inv_snd]
      infer_instance
  -- hence smooth, because its closed fibre is
  have : LocallyOfFinitePresentation f := locallyOfFinitePresentation_of_isLocallyNoetherian f
  have hmax : (RingHom.ker (Ideal.Quotient.mk (maximalIdeal A ^ (0 + 1)))).IsMaximal := by
    rw [Ideal.mk_ker, zero_add, pow_one]
    infer_instance
  have hsmooth : Smooth f :=
    CurveLift.smooth_of_isPullback (R := .of A) (R₀ := .of (A ⧸ maximalIdeal A ^ (0 + 1))) f
      (CommRingCat.ofHom (Ideal.Quotient.mk (maximalIdeal A ^ (0 + 1))))
      Ideal.Quotient.mk_surjective hmax (hkcart 0)
  exact ⟨Y, f, hsmooth, hf, k 0, hkcart 0⟩

/-- III.6.10 (existence): let `A` be a noetherian ring, `𝔪` a maximal ideal, `Sₙ = Spec(A/𝔪ⁿ⁺¹)`
and `X₀` a smooth `S₀`-scheme, quasi-compact with affine diagonal (e.g. separated), with
`H²(X₀, 𝔤_{X₀/S₀}) = 0`, `𝔤 = ℋom(Ω_{X₀/S₀}, 𝒪_{X₀})`. Then `X₀` extends to a system of smooth
`Sₙ`-schemes `Xₙ` with cartesian transition squares `Xₙ = Xₙ₊₁ ×_{Sₙ₊₁} Sₙ`.

Differences from SGA: `𝔪` is maximal (SGA: any ideal of a noetherian ring, `grⁿ⁺¹` being then
locally free over `S₀` only in the cases SGA uses); `X₀` is quasi-compact with affine diagonal
(SGA's III.6 tacitly uses a finite affine cover of a separated `X₀`). -/
theorem exists_smooth_tower_of_subsingleton_H_relativeTangentModule (A : Type u) [CommRing A]
    [IsNoetherianRing A] (𝔪 : Ideal A) [𝔪.IsMaximal] {X₀ : Scheme.{u}}
    (f₀ : X₀ ⟶ adicThickening A 𝔪 0) [Smooth f₀] [CompactSpace X₀]
    [IsAffineHom (pullback.diagonal (terminal.from X₀))]
    (h𝔤 : Subsingleton ((Stacks.AlgebraicGeometry.InternalHomModules.sheafHomModules
      (Scheme.Hom.relativeDifferentials f₀) (SheafOfModules.unit X₀.ringCatSheaf)).H 2)) :
    ∃ (X : ℕ → Scheme.{u}) (q : ∀ n, X n ⟶ adicThickening A 𝔪 n) (i : ∀ n, X n ⟶ X (n + 1))
      (e : X 0 = X₀), (∀ n, Smooth (q n)) ∧ q 0 = eqToHom e ≫ f₀ ∧
        ∀ n, IsPullback (i n) (q n) (q (n + 1)) (adicThickeningSucc A 𝔪 n) :=
  exists_smooth_tower_of_subsingleton_H A 𝔪 f₀ fun n _ q _ j hj ↦
    subsingleton_H_liftBandModule_of_adic A 𝔪 n f₀ q j hj h𝔤

/-- III.7.3: let `A` be a complete noetherian local ring with maximal ideal `𝔪` and residue field
`k = A/𝔪`, and `X₀` a smooth projective `k`-scheme with `H²(X₀, 𝔤_{X₀/k}) = 0` and
`H²(X₀, 𝒪_{X₀}) = 0`, `𝔤 = ℋom(Ω_{X₀/k}, 𝒪_{X₀})`. Then there is a smooth projective `A`-scheme `X`
with `X ×_A k = X₀`.

Differences from SGA: none in substance. The residue field is `A ⧸ 𝔪 ^ (0 + 1)`, the base of the
first adic thickening; "projective" is `AlgebraicGeometry.IsProjectiveMorphism`; `H²(X₀, 𝔤)` is the
cohomology of Stacks' `sheafHomModules Ω 𝒪` and `H²(X₀, 𝒪)` is `CategoryTheory.Sheaf.H`, as in
`exists_isProjectiveMorphism_algebraization`. -/
theorem exists_smooth_isProjectiveMorphism_lift_of_subsingleton_H_relativeTangentModule
    (A : Type u) [CommRing A] [IsLocalRing A] [IsNoetherianRing A]
    [IsAdicComplete (maximalIdeal A) A] {X₀ : Scheme.{u}}
    (f₀ : X₀ ⟶ adicThickening A (maximalIdeal A) 0) [Smooth f₀] (hproj : IsProjectiveMorphism f₀)
    (h𝔤 : Subsingleton ((Stacks.AlgebraicGeometry.InternalHomModules.sheafHomModules
      (Scheme.Hom.relativeDifferentials f₀) (SheafOfModules.unit X₀.ringCatSheaf)).H 2))
    (h0 : ∀ y : CategoryTheory.Sheaf.H.{u} ((SheafOfModules.toSheaf X₀.ringCatSheaf).obj
      (SheafOfModules.unit X₀.ringCatSheaf)) 2, y = 0) :
    ∃ (X : Scheme.{u}) (f : X ⟶ Spec (.of A)), Smooth f ∧ IsProjectiveMorphism f ∧
      ∃ k : X₀ ⟶ X, IsPullback k f₀ f (adicThickeningι A (maximalIdeal A) 0) :=
  exists_smooth_isProjectiveMorphism_lift_of_subsingleton_H A f₀ hproj
    (fun n _ q _ j hj ↦ subsingleton_H_liftBandModule_of_adic A (maximalIdeal A) n f₀ q j hj h𝔤) h0

end SGA.SGA1.ExposeIII
