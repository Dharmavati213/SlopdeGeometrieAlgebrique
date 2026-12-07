/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeXII.GAGAProjectiveChartData
import SGA.Foundations.Analytic.ModulesGenerator

/-!
# SGA 1, Exposé XII, 4.3 on `ℙⁿ`: the sections of `𝒪(d)^an` over the `φ⁻¹(D₊(x_I))`

Let `ℙⁿ = Proj ℂ[x₀, …, xₙ]`, `φ : (ℙⁿ)^an → ℙⁿ` (`AnalyticGluing.toScheme`), `𝒪(d)` the twisting
sheaves (`projectiveSpace.twist`) and `𝒪(d)^an = φ^* 𝒪(d)`. Serre's proof of GAGA for `𝒪(d)`
(SGA 1 XII.4.3; Serre, GAGA, no. 12) compares the Čech complexes of `𝒪(d)` for the standard
cover `D₊(xᵢ)` and of `𝒪(d)^an` for its inverse image. Given the analytic chart data
`D : ProjectiveSpaceChartData n` (values of analytic functions on the torus, their description on
`φ⁻¹(D₊(x_I))`, Theorem B for `𝒪` there), we describe the analytic side:

* `𝒪(d)` is free on `D₊(xᵢ)` with generator `eᵢ` (`twistGenerator`, the section whose `i`-th
  component is `1`), and `eₗ = (xₗ / xₖ)^d eₖ` on `D₊(xₖ xₗ)` (`twistGenerator_res_eq`);
* hence `𝒪(d)^an` is free on `φ⁻¹(D₊(xᵢ))` with generator `êᵢ` (`twistAnGenerator`, the image of
  `eᵢ` under the unit `𝒪(d) → φ_* φ^* 𝒪(d)`; `bijective_smul_twistAnGenerator`, from
  `LocallyRingedSpace.Modules.bijective_smul_unitSections`);
* `twistAnalyticEmbedding D d x`: the sections of `𝒪(d)^an` over `φ⁻¹(D₊(x_I))` (`I` the image of
  `x`) embed into the functions on the torus `(ℂ*)^{n+1}`, `b • êᵢ ↦ b · zᵢ^d`
  (`injective_twistAnalyticEmbedding`), compatibly with restrictions
  (`twistAnalyticEmbedding_map`), with image the homogeneous holomorphic functions of degree `d`
  on the cone `{zᵢ ≠ 0, i ∈ I}` (`range_twistAnalyticEmbedding`), and sending the image of an
  algebraic section `s` to the values of its Laurent polynomial `projectiveSpace.twistToLaurent s`
  (`twistAnalyticEmbedding_unit`, in the form produced by `TopCat.Presheaf.cechPullbackCochainMap`);
* `isLerayAcyclic_twist`, `isLerayAcyclic_analytification_twist`: `𝒪(d)` and `𝒪(d)^an` have no
  higher cohomology on the `D₊(x_I)`, resp. `φ⁻¹(D₊(x_I))` (Serre's vanishing; Theorem B for `𝒪`
  transported along `𝒪 ≅ 𝒪(d)^an` on `φ⁻¹(D₊(xᵢ))`, `subsingleton_H'_iff_of_bijective_smul`).

These are the hypotheses of `LocallyRingedSpace.Modules.bijective_pullbackCohomologyMap_iff_cech`
for `𝒪(d)` and the standard cover, with `M := twistModule n d` (`= projectiveSpace.twist`).
-/

noncomputable section

open CategoryTheory TopologicalSpace Opposite AlgebraicGeometry AnalyticGeometry

namespace SGA.SGA1.ExposeXII

open AnalyticGluing LocallyRingedSpace.Modules

attribute [local instance] MvPolynomial.gradedAlgebra

/-! ### Generators of `L^{⊗n}` -/

section LineBundle

variable {X : Scheme.{0}} (L : X.LineBundle) (n : ℤ)

/-- Restriction of the section of `L^{⊗n}` with `k`-th component `t`. -/
lemma lineBundle_resHom_ofUnit (k : L.ι) {V V' : X.Opens} (hV : V ≤ L.U k) (h : V' ≤ V)
    (t : Γ(X, V)) :
    L.resHom n h (L.ofUnit n k hV t) =
      L.ofUnit n k (h.trans hV) (X.presheaf.map (homOfLE h).op t) := by
  ext i
  simp only [Scheme.LineBundle.resHom_apply, Scheme.LineBundle.ofUnit_apply, map_mul,
    CohomologyAux.presheaf_map_map]

/-- On `Uₖ ∩ Uₗ`, the section of `L^{⊗n}` with `l`-th component `1` is the section with `k`-th
component `gₖₗⁿ`. -/
lemma lineBundle_resHom_ofUnit_one (k l : L.ι) :
    L.resHom n (inf_le_right : L.U k ⊓ L.U l ≤ L.U l) (L.ofUnit n l le_rfl 1) =
      L.ofUnit n k inf_le_left (L.trans n k l) := by
  ext j
  rw [Scheme.LineBundle.resHom_apply, Scheme.LineBundle.ofUnit_apply,
    Scheme.LineBundle.ofUnit_apply, map_one, mul_one, CohomologyAux.presheaf_map_map]
  exact (L.trans_cocycle n j k l (W := (L.U k ⊓ L.U l) ⊓ L.U j)
    (le_inf (le_inf inf_le_right (inf_le_left.trans inf_le_left))
      (inf_le_left.trans inf_le_right))).symm

end LineBundle

section Homogeneous

variable {σ : Type} [Fintype σ] [DecidableEq σ]

/-- `xₖ^b` evaluated on the torus is `zₖ^b`. -/
lemma laurentEval_xPow (k : σ) (b : ℤ) (z : coordTorus σ) :
    laurentEval σ (projectiveSpace.xPow ℂ k b) z = (z : σ → ℂ) k ^ b := by
  rw [projectiveSpace.xPow, laurentEval_single, one_mul, Finset.prod_eq_single k]
  · simp
  · intro i _ hik
    simp [hik]
  · simp

/-- `zₖ^b · zₖ^{-b} = 1` on the torus. -/
lemma laurentEval_xPow_mul_neg (k : σ) (b : ℤ) :
    laurentEval σ (projectiveSpace.xPow ℂ k b) * laurentEval σ (projectiveSpace.xPow ℂ k (-b)) =
      1 := by
  rw [← map_mul, projectiveSpace.xPow_mul_xPow_neg, map_one]

/-- Multiplication by `zₖ^b`, `k ∈ I`, maps homogeneous analytic functions of degree `a` on the
cone `{zᵢ ≠ 0, i ∈ I}` to homogeneous analytic functions of degree `a + b`. -/
lemma mul_laurentEval_xPow_mem {I : Finset σ} {k : σ} (hk : k ∈ I) {a : ℤ} (b : ℤ)
    {g : coordTorus σ → ℂ} (hg : g ∈ homogeneousAnalytic σ a I) :
    g * laurentEval σ (projectiveSpace.xPow ℂ k b) ∈ homogeneousAnalytic σ (a + b) I := by
  obtain ⟨F, hF, hFd, hFg⟩ := hg
  refine ⟨fun z ↦ F z * z k ^ b, fun z hz ↦ (hF z hz).mul ?_, fun c hc z hz ↦ ?_, fun z ↦ ?_⟩
  · exact ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : σ ↦ ℂ) k).analyticAt z).fun_zpow
      (hz k hk)
  · simp only [hFd c hc z hz, Pi.smul_apply, smul_eq_mul, mul_zpow, zpow_add₀ hc]
    ring
  · simp only [Pi.mul_apply, laurentEval_xPow, hFg]

/-- For `k ∈ I`: the homogeneous analytic functions of degree `d` are those of degree `0` times
`zₖ^d`. -/
lemma homogeneousAnalytic_eq_mul {I : Finset σ} {k : σ} (hk : k ∈ I) (d : ℤ) :
    (homogeneousAnalytic σ d I : Set (coordTorus σ → ℂ)) =
      (· * laurentEval σ (projectiveSpace.xPow ℂ k d)) '' homogeneousAnalytic σ 0 I := by
  ext h
  refine ⟨fun hh ↦ ⟨h * laurentEval σ (projectiveSpace.xPow ℂ k (-d)), ?_, ?_⟩, ?_⟩
  · simpa using mul_laurentEval_xPow_mem hk (-d) hh
  · simp only
    rw [mul_assoc, mul_comm (laurentEval σ _), laurentEval_xPow_mul_neg, mul_one]
  · rintro ⟨g, hg, rfl⟩
    simpa using mul_laurentEval_xPow_mem hk d hg

end Homogeneous

section Twist

variable {n : ℕ}

local notation "ℙ" => Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) ℂ)

local notation "𝔇" => projectiveSpace.stdCover (Fin (n + 1)) ℂ

local notation "𝓛" => projectiveSpace.twistingBundle (Fin (n + 1)) ℂ

local notation "φ" => toScheme (Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) ℂ))

/-- `𝒪(d)` on `ℙⁿ = Proj ℂ[x₀, …, xₙ]` (`projectiveSpace.twist`), as a module on the locally
ringed space of `ℙⁿ`. This reducible abbreviation only changes the type (`Scheme.Modules` and
`LocallyRingedSpace.Modules` agree by definition, `LocallyRingedSpace.modules_scheme`, but not
reducibly); with it, `(LocallyRingedSpace.Modules.pullback φ).obj (twistModule n d)` is
type-correct at reducible transparency, so that `rw` works. -/
abbrev twistModule (n : ℕ) (d : ℤ) :
    (Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) ℂ)).toLocallyRingedSpace.Modules :=
  projectiveSpace.twist (Fin (n + 1)) ℂ d

/-- The section of `𝒪(d)` on `D₊(xᵢ)` whose `i`-th component is `1`. -/
def twistGen (d : ℤ) (i : Fin (n + 1)) : (𝓛).sectionsAddSubgroup d (𝔇 i) :=
  (𝓛).ofUnit d (projectiveSpace.idx _ ℂ i) (V := 𝔇 i) le_rfl 1

/-- The free generator `eᵢ` of `𝒪(d)` on `D₊(xᵢ)`: the section whose `i`-th component is `1`. -/
def twistGenerator (d : ℤ) (i : Fin (n + 1)) : (twistModule n d).presheaf.obj (op (𝔇 i)) :=
  twistGen d i

/-- On `D₊(xₖ) ∩ D₊(xₗ)`, `eₗ = (xₗ / xₖ)^d eₖ`, on components. -/
lemma resHom_twistGen (d : ℤ) (k l : Fin (n + 1)) :
    (𝓛).resHom d (inf_le_right : 𝔇 k ⊓ 𝔇 l ≤ 𝔇 l) (twistGen d l) =
      (𝓛).ofUnit d (projectiveSpace.idx _ ℂ k) inf_le_left
        (projectiveSpace.transStd (Fin (n + 1)) ℂ d k l) := by
  exact lineBundle_resHom_ofUnit_one (𝓛) d (projectiveSpace.idx _ ℂ k) (projectiveSpace.idx _ ℂ l)

/-- `a • eᵢ|_V` is the section of `𝒪(d)` with `i`-th component `a`. -/
lemma smul_twistGenerator (d : ℤ) (i : Fin (n + 1)) (V : Opens (ℙ).toPresheafedSpace)
    (hV : V ≤ 𝔇 i) (a : (ℙ).presheaf.obj (op V)) :
    a • (twistModule n d).presheaf.map (homOfLE hV).op (twistGenerator d i) =
      (𝓛).ofUnit d (projectiveSpace.idx _ ℂ i) hV a := by
  change a • (𝓛).resHom d hV (twistGenerator d i) = _
  refine (congrArg (a • ·) (lineBundle_resHom_ofUnit (𝓛) d
    (projectiveSpace.idx _ ℂ i) (V := 𝔇 i) le_rfl hV 1)).trans ?_
  rw [map_one, ← LinearMap.map_smul, smul_eq_mul, mul_one]

/-- `eᵢ` freely generates `𝒪(d)` on `D₊(xᵢ)`. -/
lemma bijective_smul_twistGenerator (d : ℤ) (i : Fin (n + 1)) (V : Opens (ℙ).toPresheafedSpace)
    (hV : V ≤ projectiveSpace.stdCover (Fin (n + 1)) ℂ i) :
    Function.Bijective fun a : (ℙ).presheaf.obj (op V) ↦
      a • (twistModule n d).presheaf.map (homOfLE hV).op (twistGenerator d i) := by
  rw [funext (smul_twistGenerator d i V hV)]
  exact ((projectiveSpace.twistingBundle (Fin (n + 1)) ℂ).unitEquiv
    (n := d) (projectiveSpace.idx _ ℂ i) hV).symm.bijective

/-- On `D₊(xₖ) ∩ D₊(xₗ)`, `eₗ = (xₗ / xₖ)^d eₖ`. -/
lemma twistGenerator_res_eq (d : ℤ) (k l : Fin (n + 1)) :
    (twistModule n d).presheaf.map (homOfLE (inf_le_right : 𝔇 k ⊓ 𝔇 l ≤ 𝔇 l)).op
        (twistGenerator d l) =
      projectiveSpace.transStd (Fin (n + 1)) ℂ d k l •
        (twistModule n d).presheaf.map (homOfLE inf_le_left).op (twistGenerator d k) := by
  rw [smul_twistGenerator]
  exact resHom_twistGen d k l

/-! ### The analytic generators -/

/-- `𝒪(d)^an = φ^* 𝒪(d)` on `(ℙⁿ)^an`. -/
abbrev twistAn (n : ℕ) (d : ℤ) :
    (analyticSpace (Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) ℂ))).Modules :=
  (LocallyRingedSpace.Modules.pullback
    (toScheme (Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) ℂ)))).obj (twistModule n d)

/-- The free generator `êᵢ` of `𝒪(d)^an` on `φ⁻¹(D₊(xᵢ))`: the image of `eᵢ` under the unit
`𝒪(d) → φ_* φ^* 𝒪(d)`. -/
def twistAnGenerator (d : ℤ) (i : Fin (n + 1)) :
    (twistAn n d).presheaf.obj (op ((Opens.map (φ).base).obj (𝔇 i))) :=
  unitSections φ (twistModule n d) (𝔇 i) (twistGenerator d i)

/-- `êᵢ` freely generates `𝒪(d)^an` on `φ⁻¹(D₊(xᵢ))`. -/
lemma bijective_smul_twistAnGenerator (d : ℤ) (i : Fin (n + 1))
    (W : Opens (analyticSpace ℙ).toPresheafedSpace) (hW : W ≤ (Opens.map (φ).base).obj (𝔇 i)) :
    Function.Bijective fun b : (analyticSpace ℙ).presheaf.obj (op W) ↦
      b • (twistAn n d).presheaf.map (homOfLE hW).op (twistAnGenerator d i) :=
  bijective_smul_unitSections φ (twistModule n d) (twistGenerator d i)
    (bijective_smul_twistGenerator d i) W hW

/-- The coefficient of a section of `𝒪(d)^an` over `W ⊆ φ⁻¹(D₊(xᵢ))` with respect to `êᵢ`. -/
def twistCoeff (d : ℤ) (i : Fin (n + 1)) (W : Opens (analyticSpace ℙ).toPresheafedSpace)
    (hW : W ≤ (Opens.map (φ).base).obj (𝔇 i)) :
    (twistAn n d).presheaf.obj (op W) ≃+ (analyticSpace ℙ).presheaf.obj (op W) :=
  (AddEquiv.ofBijective (smulRes _ hW (twistAnGenerator d i))
    (bijective_smul_twistAnGenerator d i W hW)).symm

/-- The coefficient of `b • êᵢ` is `b`. -/
lemma twistCoeff_smul (d : ℤ) (i : Fin (n + 1)) (W : Opens (analyticSpace ℙ).toPresheafedSpace)
    (hW : W ≤ (Opens.map (φ).base).obj (𝔇 i)) (b : (analyticSpace ℙ).presheaf.obj (op W)) :
    twistCoeff d i W hW (b • (twistAn n d).presheaf.map (homOfLE hW).op (twistAnGenerator d i)) =
      b :=
  (AddEquiv.ofBijective (smulRes _ hW (twistAnGenerator d i))
    (bijective_smul_twistAnGenerator d i W hW)).symm_apply_apply b

/-- Every section is its coefficient times `êᵢ`. -/
lemma smul_twistCoeff (d : ℤ) (i : Fin (n + 1)) (W : Opens (analyticSpace ℙ).toPresheafedSpace)
    (hW : W ≤ (Opens.map (φ).base).obj (𝔇 i)) (s : (twistAn n d).presheaf.obj (op W)) :
    twistCoeff d i W hW s • (twistAn n d).presheaf.map (homOfLE hW).op (twistAnGenerator d i) =
      s :=
  (AddEquiv.ofBijective (smulRes _ hW (twistAnGenerator d i))
    (bijective_smul_twistAnGenerator d i W hW)).apply_symm_apply s

/-- The transition function `(xₗ / xₖ)^d`, as an analytic function on `W ⊆ φ⁻¹(D₊(xₖ xₗ))`. -/
def transAn (d : ℤ) (k l : Fin (n + 1)) (W : Opens (analyticSpace ℙ).toPresheafedSpace)
    (hk : W ≤ (Opens.map (φ).base).obj (𝔇 k)) (hl : W ≤ (Opens.map (φ).base).obj (𝔇 l)) :
    (analyticSpace ℙ).presheaf.obj (op W) :=
  (analyticSpace ℙ).presheaf.map (homOfLE (fun _ hx ↦ ⟨hk hx, hl hx⟩ :
    W ≤ (Opens.map (φ).base).obj (𝔇 k ⊓ 𝔇 l))).op
      (sectionsRingHom φ (𝔇 k ⊓ 𝔇 l) (projectiveSpace.transStd (Fin (n + 1)) ℂ d k l))

/-- On `W ⊆ φ⁻¹(D₊(xₖ xₗ))`, `êₗ = (xₗ / xₖ)^d êₖ`. -/
lemma twistAnGenerator_res (d : ℤ) (k l : Fin (n + 1))
    (W : Opens (analyticSpace ℙ).toPresheafedSpace)
    (hk : W ≤ (Opens.map (φ).base).obj (𝔇 k)) (hl : W ≤ (Opens.map (φ).base).obj (𝔇 l)) :
    (twistAn n d).presheaf.map (homOfLE hl).op (twistAnGenerator d l) =
      transAn d k l W hk hl •
        (twistAn n d).presheaf.map (homOfLE hk).op (twistAnGenerator d k) := by
  have hkl : W ≤ (Opens.map (φ).base).obj (𝔇 k ⊓ 𝔇 l) := fun _ hx ↦ ⟨hk hx, hl hx⟩
  rw [← map_map_homOfLE _ ((Opens.map (φ).base).monotone inf_le_right) hkl, twistAnGenerator,
    ← unitSections_map (h := (inf_le_right : 𝔇 k ⊓ 𝔇 l ≤ 𝔇 l)), twistGenerator_res_eq,
    unitSections_smul, unitSections_map, map_smul_map]
  rfl

/-- Change of generator: the coefficients with respect to `êₖ` and `êₗ` differ by the
transition function `(xₗ / xₖ)^d`. -/
lemma twistCoeff_trans (d : ℤ) (k l : Fin (n + 1)) (W : Opens (analyticSpace ℙ).toPresheafedSpace)
    (hk : W ≤ (Opens.map (φ).base).obj (𝔇 k)) (hl : W ≤ (Opens.map (φ).base).obj (𝔇 l))
    (s : (twistAn n d).presheaf.obj (op W)) :
    twistCoeff d k W hk s = twistCoeff d l W hl s * transAn d k l W hk hl := by
  conv_lhs => rw [← smul_twistCoeff d l W hl s, twistAnGenerator_res d k l W hk hl, ← mul_smul,
    twistCoeff_smul]

/-- The coefficients are compatible with restriction. -/
lemma twistCoeff_map (d : ℤ) (k : Fin (n + 1)) {W W' : Opens (analyticSpace ℙ).toPresheafedSpace}
    (hk : W ≤ (Opens.map (φ).base).obj (𝔇 k)) (h : W' ≤ W) (s : (twistAn n d).presheaf.obj (op W)) :
    twistCoeff d k W' (h.trans hk) ((twistAn n d).presheaf.map (homOfLE h).op s) =
      (analyticSpace ℙ).presheaf.map (homOfLE h).op (twistCoeff d k W hk s) := by
  conv_lhs => rw [← smul_twistCoeff d k W hk s, map_smul_map, twistCoeff_smul]

/-- The values on the torus of a section of `𝒪(d)^an` over `φ⁻¹(V)`, `V ⊇ D₊(x₀ ⋯ xₙ)`, computed
with the generator `êₖ`: `b • êₖ ↦ b · zₖ^d`. -/
def twistEval (D : ProjectiveSpaceChartData n) (d : ℤ) (V : (ℙ).Opens)
    (hV : projectiveSpace.torus (Fin (n + 1)) ℂ ≤ V) (k : Fin (n + 1))
    (hk : (Opens.map (φ).base).obj V ≤ (Opens.map (φ).base).obj (𝔇 k)) :
    (twistAn n d).presheaf.obj (op ((Opens.map (φ).base).obj V)) →+
      (coordTorus (Fin (n + 1)) → ℂ) :=
  (AddMonoidHom.mulRight (laurentEval (Fin (n + 1)) (projectiveSpace.xPow ℂ k d))).comp
    ((D.eval V hV).toAddMonoidHom.comp (twistCoeff d k _ hk).toAddMonoidHom)

lemma twistEval_apply (D : ProjectiveSpaceChartData n) (d : ℤ) (V : (ℙ).Opens)
    (hV : projectiveSpace.torus (Fin (n + 1)) ℂ ≤ V) (k : Fin (n + 1))
    (hk : (Opens.map (φ).base).obj V ≤ (Opens.map (φ).base).obj (𝔇 k))
    (s : (twistAn n d).presheaf.obj (op ((Opens.map (φ).base).obj V))) :
    twistEval D d V hV k hk s =
      D.eval V hV (twistCoeff d k _ hk s) *
        laurentEval (Fin (n + 1)) (projectiveSpace.xPow ℂ k d) :=
  rfl

/-- The values of the transition function `(xₗ / xₖ)^d` on the torus are those of the Laurent
monomial `xₗ^d xₖ^{-d}`. -/
lemma eval_transAn (D : ProjectiveSpaceChartData n) (d : ℤ) (k l : Fin (n + 1)) (V : (ℙ).Opens)
    (hV : projectiveSpace.torus (Fin (n + 1)) ℂ ≤ V)
    (hk : (Opens.map (φ).base).obj V ≤ (Opens.map (φ).base).obj (𝔇 k))
    (hl : (Opens.map (φ).base).obj V ≤ (Opens.map (φ).base).obj (𝔇 l)) :
    D.eval V hV (transAn d k l _ hk hl) = laurentEval (Fin (n + 1))
      (projectiveSpace.xPow ℂ l d * projectiveSpace.xPow ℂ k (-d)) := by
  have hV'' : projectiveSpace.torus (Fin (n + 1)) ℂ ≤ V ⊓ (𝔇 k ⊓ 𝔇 l) :=
    le_inf hV (le_inf (projectiveSpace.torus_le_stdCover k) (projectiveSpace.torus_le_stdCover l))
  rw [← D.eval_map V _ hV hV'' inf_le_left, transAn, ← ConcreteCategory.comp_apply,
    ← Functor.map_comp, ← op_comp]
  erw [← sectionsRingHom_map φ (inf_le_right : V ⊓ (𝔇 k ⊓ 𝔇 l) ≤ 𝔇 k ⊓ 𝔇 l)]
  erw [D.eval_toScheme]
  rw [projectiveSpace.sectionToLaurent_map (le_inf (projectiveSpace.torus_le_stdCover k)
    (projectiveSpace.torus_le_stdCover l)) hV'', projectiveSpace.sectionToLaurent_trans]

/-- `twistEval` does not depend on the generator used. -/
lemma twistEval_indep (D : ProjectiveSpaceChartData n) (d : ℤ) (V : (ℙ).Opens)
    (hV : projectiveSpace.torus (Fin (n + 1)) ℂ ≤ V) (k l : Fin (n + 1))
    (hk : (Opens.map (φ).base).obj V ≤ (Opens.map (φ).base).obj (𝔇 k))
    (hl : (Opens.map (φ).base).obj V ≤ (Opens.map (φ).base).obj (𝔇 l)) :
    twistEval D d V hV k hk = twistEval D d V hV l hl := by
  ext s
  rw [twistEval_apply, twistEval_apply, twistCoeff_trans d k l _ hk hl, map_mul, eval_transAn,
    mul_assoc, ← map_mul, mul_assoc, mul_comm (projectiveSpace.xPow ℂ k (-d)),
    projectiveSpace.xPow_mul_xPow_neg, mul_one]

/-- `twistEval` is compatible with restriction. -/
lemma twistEval_map (D : ProjectiveSpaceChartData n) (d : ℤ) {V V' : (ℙ).Opens}
    (hV : projectiveSpace.torus (Fin (n + 1)) ℂ ≤ V)
    (hV' : projectiveSpace.torus (Fin (n + 1)) ℂ ≤ V')
    (h : V' ≤ V) (k : Fin (n + 1))
    (hk : (Opens.map (φ).base).obj V ≤ (Opens.map (φ).base).obj (𝔇 k))
    (s : (twistAn n d).presheaf.obj (op ((Opens.map (φ).base).obj V))) :
    twistEval D d V' hV' k (((Opens.map (φ).base).monotone h).trans hk)
        ((twistAn n d).presheaf.map (homOfLE ((Opens.map (φ).base).monotone h)).op s) =
      twistEval D d V hV k hk s := by
  rw [twistEval_apply, twistEval_apply, twistCoeff_map, D.eval_map V V' hV hV' h]

/-- On sections of `𝒪(d)` over `V ⊆ D₊(xₖ)`, `twistEval` is the evaluation on the torus of the
Laurent polynomial `twistToLaurent`. -/
lemma twistEval_unitSections (D : ProjectiveSpaceChartData n) (d : ℤ) (V : (ℙ).Opens)
    (hV : projectiveSpace.torus (Fin (n + 1)) ℂ ≤ V) (k : Fin (n + 1)) (hVk : V ≤ 𝔇 k)
    (a : (twistModule n d).presheaf.obj (op V)) :
    twistEval D d V hV k ((Opens.map (φ).base).monotone hVk) (unitSections φ _ V a) =
      laurentEval (Fin (n + 1)) (projectiveSpace.twistToLaurent d V hV a) := by
  let c := (𝓛).toUnit (projectiveSpace.idx _ ℂ k) hVk a
  have ha : a = c • (twistModule n d).presheaf.map (homOfLE hVk).op (twistGenerator d k) := by
    rw [smul_twistGenerator]
    exact ((𝓛).ofUnit_toUnit _ _ a).symm
  have hunit : unitSections φ _ V a = sectionsRingHom φ V c •
      (twistAn n d).presheaf.map (homOfLE ((Opens.map (φ).base).monotone hVk)).op
        (twistAnGenerator d k) := by
    conv_lhs => rw [ha]
    rw [unitSections_smul, unitSections_map]
    rfl
  rw [twistEval_apply, hunit, twistCoeff_smul]
  erw [D.eval_toScheme]
  rw [projectiveSpace.twistToLaurent_eq d hV a k, map_mul, mul_comm]
  congr 2

/-! ### The embedding of the analytic Čech cochains into functions on the torus -/

/-- **The sections of `𝒪(d)^an` over `φ⁻¹(D₊(x_I))` as functions on the torus**, for the Čech
complex of the cover `φ⁻¹(D₊(xᵢ))` of `(ℙⁿ)^an`: a section `b • êᵢ` (`i = x 0`, `b` analytic on
`φ⁻¹(D₊(x_I))`) goes to `b · zᵢ^d`, where `b` is evaluated on the torus by `D.eval`. -/
def twistAnalyticEmbedding (D : ProjectiveSpaceChartData n) (d : ℤ) {m : ℕ}
    (x : Fin (m + 1) → Fin (n + 1)) :
    ((LocallyRingedSpace.Modules.pullback φ).obj
      (twistModule n d)).toAbSheaf.obj.obj
        (op (TopCat.Presheaf.cechOpen (fun i ↦ (Opens.map (φ).base).obj (𝔇 i)) x)) →+
      (coordTorus (Fin (n + 1)) → ℂ) :=
  (twistEval D d (TopCat.Presheaf.cechOpen 𝔇 x) (projectiveSpace.torus_le_cechOpen x) (x 0)
    ((Opens.map (φ).base).monotone (TopCat.Presheaf.cechOpen_le _ x 0))).comp
    ((twistAn n d).presheaf.map (homOfLE (TopCat.Presheaf.cechOpen_map (φ).base 𝔇 x).ge).op).hom

lemma twistAnalyticEmbedding_apply (D : ProjectiveSpaceChartData n) (d : ℤ) {m : ℕ}
    (x : Fin (m + 1) → Fin (n + 1))
    (s : ((LocallyRingedSpace.Modules.pullback φ).obj (twistModule n d)).toAbSheaf.obj.obj
        (op (TopCat.Presheaf.cechOpen (fun i ↦ (Opens.map (φ).base).obj (𝔇 i)) x))) :
    twistAnalyticEmbedding D d x s =
      twistEval D d (TopCat.Presheaf.cechOpen 𝔇 x) (projectiveSpace.torus_le_cechOpen x) (x 0)
        ((Opens.map (φ).base).monotone (TopCat.Presheaf.cechOpen_le _ x 0))
        ((twistAn n d).presheaf.map
          (homOfLE (TopCat.Presheaf.cechOpen_map (φ).base 𝔇 x).ge).op s) :=
  rfl

/-- `twistAnalyticEmbedding` is compatible with the restriction maps of the Čech complex. -/
lemma twistAnalyticEmbedding_map (D : ProjectiveSpaceChartData n) (d : ℤ) {m m' : ℕ}
    (x : Fin (m + 1) → Fin (n + 1)) (y : Fin (m' + 1) → Fin (n + 1))
    (h : TopCat.Presheaf.cechOpen (fun i ↦ (Opens.map (φ).base).obj (𝔇 i)) x ≤
      TopCat.Presheaf.cechOpen (fun i ↦ (Opens.map (φ).base).obj (𝔇 i)) y)
    (s : ((LocallyRingedSpace.Modules.pullback φ).obj
      (twistModule n d)).toAbSheaf.obj.obj
        (op (TopCat.Presheaf.cechOpen (fun i ↦ (Opens.map (φ).base).obj (𝔇 i)) y))) :
    twistAnalyticEmbedding D d x
        (((LocallyRingedSpace.Modules.pullback φ).obj
          (twistModule n d)).toAbSheaf.obj.map (homOfLE h).op s) =
      twistAnalyticEmbedding D d y s := by
  have hx := projectiveSpace.torus_le_cechOpen (σ := Fin (n + 1)) (A := ℂ) x
  have hy := projectiveSpace.torus_le_cechOpen (σ := Fin (n + 1)) (A := ℂ) y
  rw [twistAnalyticEmbedding_apply, twistAnalyticEmbedding_apply,
    ← twistEval_map D d hx (le_inf hx hy) inf_le_left,
    ← twistEval_map D d hy (le_inf hx hy) inf_le_right,
    twistEval_indep D d _ (le_inf hx hy) (x 0) (y 0) _
      (fun _ hz ↦ TopCat.Presheaf.cechOpen_le 𝔇 y 0 hz.2)]
  congr 1
  change (twistAn n d).presheaf.map _ ((twistAn n d).presheaf.map _
    ((twistAn n d).presheaf.map (homOfLE h).op s)) = _
  rw [map_map_homOfLE]
  exact presheaf_map_map (twistAn n d) _ _ _ _ s

/-- On `φ⁻¹(V)` with `V ⊆ D₊(xₖ)`, `twistEval` is injective. -/
lemma injective_twistEval (D : ProjectiveSpaceChartData n) (d : ℤ) (V : (ℙ).Opens)
    (hV : projectiveSpace.torus (Fin (n + 1)) ℂ ≤ V) (k : Fin (n + 1)) (hVk : V ≤ 𝔇 k)
    (hk : (Opens.map (φ).base).obj V ≤ (Opens.map (φ).base).obj (𝔇 k)) :
    Function.Injective (twistEval D d V hV k hk) := by
  intro s t hst
  rw [twistEval_apply, twistEval_apply] at hst
  have h := congrArg (· * laurentEval (Fin (n + 1)) (projectiveSpace.xPow ℂ k (-d))) hst
  simp only [mul_assoc, laurentEval_xPow_mul_neg, mul_one] at h
  exact (twistCoeff d k _ hk).injective (D.eval_injective V hV k hVk h)

/-- On `φ⁻¹(D₊(x_I))`, `k ∈ I`, the image of `twistEval` is the space of homogeneous holomorphic
functions of degree `d` on the cone `{zᵢ ≠ 0, i ∈ I}`. -/
lemma range_twistEval (D : ProjectiveSpaceChartData n) (d : ℤ) (V : (ℙ).Opens)
    (hV : projectiveSpace.torus (Fin (n + 1)) ℂ ≤ V) (I : Finset (Fin (n + 1))) {k : Fin (n + 1)}
    (hkI : k ∈ I) (hVI : V = Proj.basicOpen _ (projectiveSpace.prodX (Fin (n + 1)) ℂ I))
    (hk : (Opens.map (φ).base).obj V ≤ (Opens.map (φ).base).obj (𝔇 k)) :
    Set.range (twistEval D d V hV k hk) = homogeneousAnalytic (Fin (n + 1)) d I := by
  rw [homogeneousAnalytic_eq_mul hkI, ← D.range_eval V hV I ⟨k, hkI⟩ hVI, ← Set.range_comp]
  ext h
  refine ⟨fun ⟨s, hs⟩ ↦ ⟨twistCoeff d k _ hk s, hs⟩,
    fun ⟨c, hc⟩ ↦ ⟨(twistCoeff d k _ hk).symm c, ?_⟩⟩
  rw [twistEval_apply, AddEquiv.apply_symm_apply]
  exact hc

/-- `twistAnalyticEmbedding` is injective. -/
lemma injective_twistAnalyticEmbedding (D : ProjectiveSpaceChartData n) (d : ℤ) {m : ℕ}
    (x : Fin (m + 1) → Fin (n + 1)) : Function.Injective (twistAnalyticEmbedding D d x) :=
  (injective_twistEval D d _ _ (x 0) (TopCat.Presheaf.cechOpen_le _ x 0) _).comp
    (presheaf_map_bijective_of_eq (twistAn n d) _
      (TopCat.Presheaf.cechOpen_map (φ).base 𝔇 x).symm).1

/-- The image of `twistAnalyticEmbedding` is the space of (restrictions to the torus of) the
holomorphic functions on the cone `{zᵢ ≠ 0, i ∈ I}` homogeneous of degree `d`, `I` the image of
`x`. -/
lemma range_twistAnalyticEmbedding (D : ProjectiveSpaceChartData n) (d : ℤ) {m : ℕ}
    (x : Fin (m + 1) → Fin (n + 1)) :
    Set.range (twistAnalyticEmbedding D d x) =
      homogeneousAnalytic (Fin (n + 1)) d (Finset.univ.image x) := by
  rw [← range_twistEval D d _ (projectiveSpace.torus_le_cechOpen x) (Finset.univ.image x)
    (Finset.mem_image_of_mem x (Finset.mem_univ 0)) (projectiveSpace.cechOpen_stdCover x)]
  exact (presheaf_map_bijective_of_eq (twistAn n d)
    (homOfLE (TopCat.Presheaf.cechOpen_map (φ).base 𝔇 x).ge)
    (TopCat.Presheaf.cechOpen_map (φ).base 𝔇 x).symm).2.range_comp
      (twistEval D d (TopCat.Presheaf.cechOpen 𝔇 x) (projectiveSpace.torus_le_cechOpen x) (x 0)
        ((Opens.map (φ).base).monotone (TopCat.Presheaf.cechOpen_le _ x 0)))

/-- The Čech cochain map induced by the unit `𝒪(d) → φ_* 𝒪(d)^an`, followed by
`twistAnalyticEmbedding`, is the evaluation on the torus of the Laurent polynomials of the
algebraic sections. -/
lemma twistAnalyticEmbedding_unit (D : ProjectiveSpaceChartData n) (d : ℤ) {m : ℕ}
    (x : Fin (m + 1) → Fin (n + 1))
    (s : (twistModule n d).toAbSheaf.obj.obj (op (TopCat.Presheaf.cechOpen 𝔇 x))) :
    twistAnalyticEmbedding D d x
        (((LocallyRingedSpace.Modules.pullback φ).obj (twistModule n d)).toAbSheaf.obj.map
          (homOfLE (TopCat.Presheaf.cechOpen_map (φ).base _ x).le).op
          ((TopCat.Sheaf.pullbackAdjoint (f := (φ).base)
            (LocallyRingedSpace.Modules.abPullbackToPullback φ (twistModule n d))).app
              (op (TopCat.Presheaf.cechOpen 𝔇 x)) s)) =
      laurentEval (Fin (n + 1))
        (projectiveSpace.twistToLaurent d _ (projectiveSpace.torus_le_cechOpen x) s) := by
  have hadj := congrArg (fun g ↦ g.app (op (TopCat.Presheaf.cechOpen 𝔇 x)) s)
    (pullbackAdjoint_abPullbackToPullback φ (twistModule n d))
  simp only at hadj
  rw [hadj, twistAnalyticEmbedding_apply]
  change twistEval D d _ _ (x 0) _ ((twistAn n d).presheaf.map _ ((twistAn n d).presheaf.map _
    (unitSections φ (twistModule n d) _ s))) = _
  rw [map_map_homOfLE, map_homOfLE_self]
  exact twistEval_unitSections D d _ _ (x 0) (TopCat.Presheaf.cechOpen_le _ x 0) s

/-! ### Leray acyclicity -/

/-- `𝒪(d)` has no higher cohomology on the finite intersections `D₊(x_I)` of the standard affine
cover of `ℙⁿ` (Serre's vanishing theorem on affine opens). -/
theorem isLerayAcyclic_twist (d : ℤ) :
    TopCat.Sheaf.IsLerayAcyclic (X := (ℙ).carrier) 𝔇 (twistModule n d).toAbSheaf :=
  ⟨fun x q ↦ (projectiveSpace.twist (Fin (n + 1)) ℂ d).H'_subsingleton_of_isAffineOpen (by
    rw [projectiveSpace.cechOpen_stdCover]
    exact Proj.isAffineOpen_basicOpen _ _ (projectiveSpace.prodX_mem _)
      (projectiveSpace.image_nonempty x).card_pos) q⟩

/-- **Theorem B for `𝒪(d)^an` on the `φ⁻¹(D₊(x_I))`**, from Theorem B for `𝒪` there
(`ProjectiveSpaceChartData.subsingleton_H'`): `𝒪(d)^an` is free of rank one on `φ⁻¹(D₊(xᵢ))`
(generated by `êᵢ`), so its cohomology on `φ⁻¹(D₊(x_I)) ⊆ φ⁻¹(D₊(xᵢ))` is that of `𝒪`. -/
theorem isLerayAcyclic_analytification_twist (D : ProjectiveSpaceChartData n) (d : ℤ) :
    TopCat.Sheaf.IsLerayAcyclic (fun i ↦ (Opens.map (φ).base).obj (𝔇 i))
      ((analytification ℙ).obj (projectiveSpace.twist (Fin (n + 1)) ℂ d)).toAbSheaf := by
  refine ⟨fun x q ↦ ?_⟩
  change Subsingleton ((twistAn n d).toAbSheaf.H' (q + 1) _)
  rw [subsingleton_H'_iff_of_bijective_smul (twistAn n d) (twistAnGenerator d (x 0))
    (bijective_smul_twistAnGenerator d (x 0)) (q + 1) (TopCat.Presheaf.cechOpen_le _ x 0),
    TopCat.Presheaf.cechOpen_map, projectiveSpace.cechOpen_stdCover]
  exact D.subsingleton_H' _ (projectiveSpace.image_nonempty x) q

end Twist

end SGA.SGA1.ExposeXII
