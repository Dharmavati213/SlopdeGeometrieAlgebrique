/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeIII.CurveLiftSmooth
import SGA.SGA1.ExposeIII.ProjectiveAlgebraization
import SGA.SGA1.ExposeIII.TwoChartLift
import StacksFrontier.AlgebraicGeometry.FundamentalGroup.FiniteEtaleProperComplete
import StacksFrontier.AlgebraicGeometry.Quot.C1590Private.ContractionDeformationComplete

/-!
# Smooth projective lifts over a complete local ring (III.7.3)

SGA 1 III.7.3: let `A` be a complete local ring with residue field `k` and `X₀` a projective and
smooth `k`-scheme with `H²(X₀, 𝔤_{X₀/k}) = H²(X₀, 𝒪_{X₀}) = 0`. Then there is a smooth and
projective `A`-scheme `X` reducing to `X₀`. SGA combines III.6.10 (the formal smooth lift, from
`H²(X₀, 𝔤) = 0`) with III.7.2 (its algebraization, from `H²(X₀, 𝒪) = 0`).

This file proves III.7.3 for `X₀` a union of two affine opens with affine intersection
(`TwoChartLift.lean`), where the obstructions vanish with no cohomological hypothesis; the general
case, with SGA's hypothesis `H²(X₀, 𝔤) = 0`, is
`exists_smooth_isProjectiveMorphism_lift_of_subsingleton_H_relativeTangentModule`
(`SmoothFormalLift.lean`). Here (`exists_smooth_isProjectiveMorphism_lift`) the formal lift is
`exists_smooth_tower_of_isUnionOfTwoAffines`, the algebraization is III.7.2
(`exists_isProjectiveMorphism_algebraization`), it is flat over `A` because its truncations are
(Stacks Project, Tag 0D4G), hence smooth because its closed fibre is
(`CurveLift.smooth_of_isPullback`).
-/

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry IsLocalRing

namespace SGA.SGA1.ExposeIII

attribute [local implicit_reducible]
  TopCat.Sheaf
  structureSheafRing
  SheafOfModules.toSheaf

attribute [local instance] Stacks.Thickenings.hasExtAbelianSheaf

/-- A morphism locally of finite type to a locally noetherian scheme is locally of finite
presentation. -/
lemma locallyOfFinitePresentation_of_isLocallyNoetherian {X S : Scheme.{u}} (f : X ⟶ S)
    [LocallyOfFiniteType f] [IsLocallyNoetherian S] : LocallyOfFinitePresentation f := by
  rw [HasRingHomProperty.iff_appLE (P := @LocallyOfFinitePresentation)]
  intro U V e
  have : IsNoetherianRing Γ(S, U.1) := IsLocallyNoetherian.component_noetherian U
  exact RingHom.FinitePresentation.of_finiteType.mp
    (HasRingHomProperty.appLE @LocallyOfFiniteType f inferInstance U V e)

section

variable (A : Type u) [CommRing A] [IsNoetherianRing A] (𝔪 : Ideal A)

/-- A smooth scheme over `Spec (A ⧸ 𝔪)` which is the union of two affine opens with affine
intersection extends to a tower of smooth schemes over the `Spec (A ⧸ 𝔪ⁿ⁺¹)`, with cartesian
transition squares (III.6.10 for such schemes, over the adic thickenings of the Stacks Project). -/
theorem exists_smooth_tower_of_isUnionOfTwoAffines {X₀ : Scheme.{u}}
    (f₀ : X₀ ⟶ adicThickening A 𝔪 0) [Smooth f₀] (hX₀ : IsUnionOfTwoAffines X₀) :
    ∃ (X : ℕ → Scheme.{u}) (q : ∀ n, X n ⟶ adicThickening A 𝔪 n) (i : ∀ n, X n ⟶ X (n + 1))
      (e : X 0 = X₀), (∀ n, Smooth (q n)) ∧ q 0 = eqToHom e ≫ f₀ ∧
        ∀ n, IsPullback (i n) (q n) (q (n + 1)) (adicThickeningSucc A 𝔪 n) := by
  have step (n : ℕ) (X : Scheme.{u}) (q : X ⟶ adicThickening A 𝔪 n) (_ : Smooth q)
      (hX : IsUnionOfTwoAffines X) :
      ∃ (X' : Scheme.{u}) (q' : X' ⟶ adicThickening A 𝔪 (n + 1)) (_ : Smooth q')
        (k : X ⟶ X'), IsPullback k q q' (adicThickeningSucc A 𝔪 n) ∧
          IsUnionOfTwoAffines X' := by
    have h := isFirstOrderThickening_adicThickeningSucc A 𝔪 n
    have := h.1
    exact exists_smooth_lift_of_isUnionOfTwoAffines (adicThickeningSucc A 𝔪 n) ⟨2, h.2⟩ q hX
  choose X' q' hq' k hk hX' using step
  let seq : ∀ n, Σ X : Scheme.{u}, Σ' (q : X ⟶ adicThickening A 𝔪 n),
      Smooth q ∧ IsUnionOfTwoAffines X := fun n ↦
    Nat.rec ⟨X₀, f₀, inferInstance, hX₀⟩
      (fun n d ↦ ⟨X' n d.1 d.2.1 d.2.2.1 d.2.2.2, q' n _ _ d.2.2.1 d.2.2.2,
        hq' n _ _ _ _, hX' n _ _ _ _⟩) n
  exact ⟨fun n ↦ (seq n).1, fun n ↦ (seq n).2.1,
    fun n ↦ k n (seq n).1 (seq n).2.1 (seq n).2.2.1 (seq n).2.2.2, rfl,
    fun n ↦ (seq n).2.2.1, (Category.id_comp _).symm,
    fun n ↦ hk n (seq n).1 (seq n).2.1 (seq n).2.2.1 (seq n).2.2.2⟩

end

/-- III.7.3, for `X₀` a union of two affine opens with affine intersection: let `A` be a complete
noetherian local ring with maximal ideal `𝔪`, and `X₀` a smooth projective scheme over `A ⧸ 𝔪`
which is the union of two affine opens with affine intersection, with `H²(X₀, 𝒪_{X₀}) = 0`. Then
there is a smooth projective `A`-scheme `X` with `X ×_A (A ⧸ 𝔪) = X₀`.

Differences from SGA. SGA's hypothesis `H²(X₀, 𝔤_{X₀/k}) = 0` is replaced by the hypothesis on the
two affine opens, under which the obstructions of III.6.3 vanish; so this is the special case of
III.7.3 for such `X₀` (for them both of SGA's `H²` vanish, the cohomology of quasi-coherent sheaves
being computed by a Čech complex of length two; this is not used). The residue field is
`A ⧸ 𝔪 ^ (0 + 1)`, the base of the first adic thickening. "Projective" is
`AlgebraicGeometry.IsProjectiveMorphism` and `H²` is `CategoryTheory.Sheaf.H`, as in
`exists_isProjectiveMorphism_algebraization`. -/
theorem exists_smooth_isProjectiveMorphism_lift (A : Type u) [CommRing A] [IsLocalRing A]
    [IsNoetherianRing A] [IsAdicComplete (maximalIdeal A) A] {X₀ : Scheme.{u}}
    (f₀ : X₀ ⟶ adicThickening A (maximalIdeal A) 0) [Smooth f₀]
    (hproj : IsProjectiveMorphism f₀) (hX₀ : IsUnionOfTwoAffines X₀)
    (h0 : ∀ y : CategoryTheory.Sheaf.H.{u} ((SheafOfModules.toSheaf X₀.ringCatSheaf).obj
      (SheafOfModules.unit X₀.ringCatSheaf)) 2, y = 0) :
    ∃ (X : Scheme.{u}) (f : X ⟶ Spec (.of A)), Smooth f ∧ IsProjectiveMorphism f ∧
      ∃ k : X₀ ⟶ X, IsPullback k f₀ f (adicThickeningι A (maximalIdeal A) 0) := by
  -- the formal lift
  obtain ⟨X, q, i, rfl, hsm, hq0, hcart⟩ :=
    exists_smooth_tower_of_isUnionOfTwoAffines A (maximalIdeal A) f₀ hX₀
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

end SGA.SGA1.ExposeIII
