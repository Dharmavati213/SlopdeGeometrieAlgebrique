/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeXII.GAGASerre
import SGA.Foundations.Cohomology.TwistClosedImmersion
import StacksFrontier.RingTheory.MvPolynomial.LinearSubspaceDimension

/-!
# SGA 1, Exposé XII, 4.4: algebraic inputs of Serre's proof of essential surjectivity

Serre's proof that every coherent analytic sheaf on `X^an` is algebraic, for `X` projective over
`ℂ` (GAGA, no. 15–16, théorème 3; SGA 1 XII.4.4, essential surjectivity), embeds `X` in some
`ℙⁿ_ℂ = Proj ℂ[x₀, …, xₙ]` and uses, besides the analytic theory, the following algebraic facts:

* `exists_closedImmersion_projectiveSpace`: a non-empty `X`, H-projective over `ℂ`, admits a
  closed immersion `i : X ⟶ ℙⁿ_ℂ` over `ℂ` (renumbering the coordinates of the projective space
  `ℙ(σ; Spec ℂ)` of `IsHProjective`);
* `twistBundleOf i = i^* 𝒪(1)` (the line bundle `L_X`), and for `G` coherent on `X`:
  `exists_subsingleton_H'_analytification_twist`, the analytic Serre vanishing
  `Hᵠ(X^an, (G ⊗ L_X^{⊗d})^an) = 0` for `q > 0` and `d ≫ 0` (algebraic Serre vanishing on `X`,
  EGA III 2.2.1 (ii), Hartshorne III.5.2 (b), then XII.4.3), and
  `exists_epi_free_analytification_twist`, the analytic global generation: `(G ⊗ L_X^{⊗d})^an`
  is a quotient of `𝒪_{X^an}^N` for `d ≫ 0` (EGA III 2.2.1 (i), Hartshorne II.5.17, then
  `F ↦ F^an = φ^* F` preserves epimorphisms and `φ^* 𝒪_X^N = 𝒪_{X^an}^N`);
* `linearSection i c`: the section of `L_X` given by the linear form `∑ⱼ cⱼ xⱼ`
  (`Stacks.LinearSubspace.linearForm c`).

The point model of `X^an` by linear forms is in `SGA.SGA1.ExposeXII.GAGALinearPoints`.
-/

noncomputable section

open CategoryTheory Limits AlgebraicGeometry MvPolynomial

namespace SGA.SGA1.ExposeXII

open AnalyticGluing LocallyRingedSpace.Modules IndexedProjectiveSpace

attribute [local instance] MvPolynomial.gradedAlgebra

/-! ### Embedding into `ℙⁿ` -/

/-- An H-projective `ℂ`-scheme is empty or a closed subscheme of some `ℙⁿ_ℂ = Proj ℂ[x₀, …, xₙ]`,
over `ℂ` (Hartshorne II.5.16; EGA II 5.5.4). `IsHProjective` provides a closed immersion into
`ℙ(σ; Spec ℂ) ≅ Proj ℂ[xᵢ : i ∈ σ]` (`IndexedProjectiveSpace.isoProj`); renumber `σ ≃ Fin (n + 1)`
(`IndexedProjectiveSpace.projRenameIso`); for `σ = ∅` the scheme `X` is empty. -/
theorem exists_closedImmersion_projectiveSpace (X : Scheme.{0}) [X.Over (Spec (.of ℂ))]
    [IsHProjective (X ↘ Spec (.of ℂ))] :
    IsEmpty X ∨ ∃ (n : ℕ) (i : X ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) ℂ)),
      IsClosedImmersion i ∧ i.IsOver (Spec (.of ℂ)) := by
  obtain ⟨σ, hσ, j, hj, hjo⟩ := IsHProjective.exists_isClosedImmersion (f := X ↘ Spec (.of ℂ))
  rcases isEmpty_or_nonempty σ with hσe | hσn
  · have : IsEmpty (Proj (grading σ ℂ)) := isEmpty_proj_of_isEmpty
    exact Or.inl ⟨fun x ↦ isEmptyElim ((isoProj σ ℂ).inv.base (j.base x))⟩
  · obtain ⟨n, hn⟩ : ∃ n, Nat.card σ = n + 1 :=
      ⟨Nat.card σ - 1, by have := Nat.card_pos (α := σ); omega⟩
    let e : Fin (n + 1) ≃ σ := ((Finite.equivFin σ).trans (finCongr hn)).symm
    let k : X ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) ℂ) :=
      j ≫ (isoProj σ ℂ).inv ≫ (projRenameIso e).inv
    have hk : IsClosedImmersion k := by
      have h₁ : IsClosedImmersion ((isoProj σ ℂ).inv ≫ (projRenameIso (R := ℂ) e).inv) :=
        IsClosedImmersion.comp _ _
      exact @IsClosedImmersion.comp _ _ _ j _ hj h₁
    refine Or.inr ⟨n, k, hk, ⟨?_⟩⟩
    change k ≫ projToSpec (Fin (n + 1)) ℂ = X ↘ Spec (.of ℂ)
    have e1 : (projRenameIso (R := ℂ) e).inv ≫ projToSpec (Fin (n + 1)) ℂ =
        projToSpec σ ℂ := by
      rw [Iso.inv_comp_eq, projRenameIso_hom_projToSpec]
    have e2 : (isoProj σ ℂ).inv ≫ projToSpec σ ℂ = ℙ(σ; Spec (.of ℂ)) ↘ Spec (.of ℂ) := by
      rw [Iso.inv_comp_eq, isoProj_hom_over]
    change (j ≫ (isoProj σ ℂ).inv ≫ (projRenameIso e).inv) ≫ projToSpec (Fin (n + 1)) ℂ = _
    rw [Category.assoc, Category.assoc, e1, e2, hjo]

/-! ### The line bundle `L_X = i^* 𝒪(1)` -/

section TwistBundle

variable {X : Scheme.{0}} {n : ℕ} (i : X ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) ℂ))

/-- The line bundle `L_X = i^* 𝒪(1)` on `X`, for `i : X ⟶ ℙⁿ_ℂ` (EGA II 4.1.1): the inverse
image of Serre's twisting bundle `projectiveSpace.twistingBundle`. -/
abbrev twistBundleOf : X.LineBundle :=
  (projectiveSpace.twistingBundle (Fin (n + 1)) ℂ).pullback i

/-- Twists of coherent modules by `L_X` are coherent (the instance
`Scheme.LineBundle.isCoherent_twist`). -/
lemma isCoherent_twist_twistBundleOf (G : X.Modules) [G.IsCoherent] (d : ℤ) :
    ((twistBundleOf i).twist G d).IsCoherent :=
  inferInstance

variable [X.Over (Spec (.of ℂ))] [IsHProjective (X ↘ Spec (.of ℂ))] [IsClosedImmersion i]

/-- **Serre vanishing on `X^an`** (Serre, GAGA, no. 15, from FAC §66 and GAGA no. 12; EGA III
2.2.1 (ii), Hartshorne III.5.2 (b), for the algebraic side): for `i : X ⟶ ℙⁿ_ℂ` a closed
immersion and `G` coherent on `X`, `Hᵠ(X^an, (G ⊗ L_X^{⊗d})^an) = 0` for all `q > 0` and
`d ≫ 0`. Algebraic vanishing on `X` (projection formula along `i` and Serre on `ℙⁿ`), then XII.4.3
for H-projective `X` (`projectiveCohomologyComparisonStatement`). -/
theorem exists_subsingleton_H'_analytification_twist (G : X.Modules) [G.IsCoherent] :
    ∃ d₀ : ℤ, ∀ d ≥ d₀, ∀ q : ℕ, Subsingleton
      (((analytification X).obj ((twistBundleOf i).twist G d)).toAbSheaf.H' (q + 1) ⊤) := by
  obtain ⟨d₀, hd₀⟩ := projectiveSpace.exists_H_twist_pullback_subsingleton i G
  refine ⟨d₀, fun d hd q ↦ ?_⟩
  let M := (twistBundleOf i).twist G d
  have h₁ : Subsingleton (LocallyRingedSpace.Modules.H (X := X.toLocallyRingedSpace) M (q + 1)) :=
    have := hd₀ d hd q
    (CategoryTheory.Sheaf.H'.addEquivH isTerminalTop M.toAbSheaf (q + 1)).symm.subsingleton
  have hb := projectiveCohomologyComparisonStatement X M (q + 1)
  have h₂ : Subsingleton (((analytification X).obj M).H (q + 1)) :=
    ⟨fun a b ↦ by
      obtain ⟨a', rfl⟩ := hb.2 a
      obtain ⟨b', rfl⟩ := hb.2 b
      rw [h₁.elim a' b']⟩
  exact (CategoryTheory.Sheaf.H'.addEquivH isTerminalTop _ (q + 1)).subsingleton

/-- An epimorphism from a finite biproduct of copies of `𝒪_X` gives one from the free module. -/
lemma epi_sigmaDesc_of_epi_biproductDesc {Y : Scheme.{0}} {k : ℕ} {M : Y.Modules}
    (g : Fin k → (CohomologyAux.unitModule Y ⟶ M)) (hg : Epi (biproduct.desc g)) :
    Epi (Sigma.desc g) := by
  have h : biproduct.desc g = (biproduct.isoCoproduct _).hom ≫ Sigma.desc g := by
    rw [biproduct.isoCoproduct_hom]
    refine biproduct.hom_ext' _ _ fun l ↦ ?_
    simp
  rw [h] at hg
  exact @epi_of_epi _ _ _ _ _ _ _ hg

set_option backward.isDefEq.respectTransparency.types false in
/-- **Global generation on `X^an`** (Serre, GAGA, no. 15; EGA III 2.2.1 (i), Hartshorne II.5.17,
for the algebraic side): for `i : X ⟶ ℙⁿ_ℂ` a closed immersion and `G` coherent on `X`, the
analytic sheaf `(G ⊗ L_X^{⊗d})^an` is a quotient of `𝒪_{X^an}^N` for some `N`, for all `d ≫ 0`.
Finitely many global sections generate `G ⊗ L_X^{⊗d}` (from `ℙⁿ`, through `i_*`); then
`F ↦ F^an = φ^* F` is a left adjoint and `φ^* 𝒪_X^N ≅ 𝒪_{X^an}^N`. -/
theorem exists_epi_free_analytification_twist (G : X.Modules) [G.IsCoherent] :
    ∃ d₀ : ℤ, ∀ d ≥ d₀, ∃ (N : ℕ) (π : SheafOfModules.free (Fin N) ⟶
      (analytification X).obj ((twistBundleOf i).twist G d)), Epi π := by
  obtain ⟨m₀, hm₀⟩ := projectiveSpace.exists_epi_twist_pullback i G
  refine ⟨m₀, fun d hd ↦ ?_⟩
  obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le (le_trans (Int.natCast_nonneg m₀) hd)
  obtain ⟨k, t, ht⟩ := hm₀ m (by omega)
  have hψ := epi_sigmaDesc_of_epi_biproductDesc _ ht
  let ψ : SheafOfModules.free (Fin k) ⟶ (twistBundleOf i).twist G m :=
    Sigma.desc fun l ↦ CohomologyAux.homOfSection _ (t l)
  refine ⟨k, (SheafOfModules.pullbackObjFreeIso _ (Fin k)).inv ≫ (analytification X).map ψ, ?_⟩
  have : Epi ((analytification X).map ψ) :=
    @Functor.map_epi _ _ _ _ (analytification X) _ _ _ ψ hψ
  exact @epi_comp _ _ _ _ _ _ inferInstance _ this

end TwistBundle

/-! ### Linear forms -/

section LinearForm

variable {n : ℕ}

open Stacks.LinearSubspace (linearForm linearForm_apply)

/-- The linear form `∑ⱼ cⱼ xⱼ` (`Stacks.LinearSubspace.linearForm c`) is homogeneous of
degree `1`. -/
lemma linearForm_mem (c : Fin (n + 1) → ℂ) :
    linearForm c ∈ MvPolynomial.homogeneousSubmodule (Fin (n + 1)) ℂ 1 :=
  linearForm_apply c ▸ Submodule.sum_mem _ fun j _ ↦ by
    have := Submodule.smul_mem _ (c j) (projectiveSpace.X_mem (A := ℂ) j)
    rwa [smul_eq_C_mul] at this

/-- The section of `𝒪(1)` on `ℙⁿ_ℂ` defined by the linear form `∑ⱼ cⱼ xⱼ` (EGA II 2.6.3). -/
def linearSectionProj (c : Fin (n + 1) → ℂ) :
    (projectiveSpace.twistingBundle (Fin (n + 1)) ℂ).sections 1 :=
  Proj.twistingSheaf.homogeneousSection _ _ _ (linearForm_mem c)

/-- The non-vanishing locus of the section `∑ⱼ cⱼ xⱼ` of `𝒪(1)` is `D₊(∑ⱼ cⱼ xⱼ)`. -/
lemma nonvanishingLocus_linearSectionProj (c : Fin (n + 1) → ℂ) :
    (projectiveSpace.twistingBundle (Fin (n + 1)) ℂ).nonvanishingLocus (linearSectionProj c) =
      Proj.basicOpen _ (linearForm c) :=
  Proj.twistingSheaf.nonvanishingLocus_homogeneousSection _ _ _ _

variable {X : Scheme.{0}} (i : X ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) ℂ))

/-- The section `ℓ_c = i^*(∑ⱼ cⱼ xⱼ)` of `L_X = i^* 𝒪(1)` defined by a linear form (Serre, GAGA,
no. 16). -/
def linearSection (c : Fin (n + 1) → ℂ) : (twistBundleOf i).sections 1 :=
  (linearSectionProj c).pullback _ i

/-- `ℓ_c` does not vanish at `p` iff `∑ⱼ cⱼ xⱼ` does not vanish at `i(p)`. -/
lemma mem_nonvanishingLocus_linearSection_iff (c : Fin (n + 1) → ℂ) {p : X} :
    p ∈ (twistBundleOf i).nonvanishingLocus (linearSection i c) ↔
      i.base p ∈ Proj.basicOpen _ (linearForm c) := by
  rw [linearSection, Scheme.LineBundle.nonvanishingLocus_pullback,
    nonvanishingLocus_linearSectionProj]
  rfl

end LinearForm

end SGA.SGA1.ExposeXII
