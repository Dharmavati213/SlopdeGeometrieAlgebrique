/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA2.ExposeXII.ChartCechDegrees
import SGA.SGA2.ExposeXII.GradedCechAnnihilation
import SGA.SGA2.ExposeXII.CohomologyVanishingAllDegrees
import SGA.SGA2.ExposeXII.RelativeDepthVanishing
import StacksFrontier.AlgebraicGeometry.Algebraization.LefschetzCone.FiniteSheaves
import StacksFrontier.AlgebraicGeometry.FormalGeometry.SectionPowerConeDepth
import StacksFrontier.AlgebraicGeometry.ProperAmpleCohomology.Basic
import StacksFrontier.AlgebraicGeometry.AmpleSectionConnected.GlobalSectionsBijective

/-!
# The cohomology of the cone is of finite type

Let `X` be proper over a noetherian ring, `L` ample on `X`, `A = ⨁ Γ(X, L^{⊗ m})` and `M = ⨁ Γ(X, F(m))` (`m ≥ 0`),
where `F` is coherent. On the cone `Spec A` without its vertex, the cohomology of the sheaf of `M` is the sum of the
`Hⁱ(X, F(m))` over all integers `m`. This is proved here degree by degree, with the Čech complex.

* `finite_localCohomologyWithSupportIn_twistModule`: if `H⁰(X, F(-m)) = H¹(X, F(-m)) = 0` for `m` large, then the
  cohomology of `M` with support in the vertex is of finite type over `A` in the degrees `≤ 2`.
-/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory MonoidalCategory Opposite TopologicalSpace Limits
open Stacks.TensorPowers (natTensorPow)
open Stacks.GradedSections (powSections mul sectionRing)
open Stacks.TwistedSections (twistPow twistSections twistModule moduleGrading twistModuleLinearMap)
open Stacks.AmpleFiniteAvoidance (nvOpen grading)
open Stacks.SectionRingChartCech Stacks.SectionPowerCechComparison
open Stacks.LocalCohomology (cechTermLinearMap localizedModuleMap)
open Stacks.SectionRingProjTheta (twistShiftLinearMap)

attribute [local instance] instVAddNatIntGradedLocalizedModule HasDerivedCategory.standard

namespace SGA.SGA2.ExposeXII

section Shift

variable {R : Type u} [CommRing R] {r : ℕ} (𝒜 : ℕ → AddSubgroup R) [GradedRing 𝒜] {M N : Type u}
  [AddCommGroup M] [Module R M] (ℳ : ℤ → AddSubgroup M) [DirectSum.Decomposition ℳ] [SetLike.GradedSMul 𝒜 ℳ]
  [AddCommGroup N] [Module R N] (𝒩 : ℤ → AddSubgroup N) [DirectSum.Decomposition 𝒩] [SetLike.GradedSMul 𝒜 𝒩]
  (f : Fin r → R) {c : Fin r → ℕ} (hc : ∀ i, f i ∈ 𝒜 (c i)) (hpos : ∀ i, 0 < c i)
  (φ : M →ₗ[R] N) (m : ℕ)

/-- The map of Čech terms, in one coordinate. -/
theorem cechTermLinearMap_apply (p : ℕ) (z : Cech.cechTerm f M p) (s : {s : Finset (Fin r) // s.card = p}) :
    cechTermLinearMap f φ p z s = localizedModuleMap (Cech.cechSub f s.1) φ (z s) :=
  DirectSum.lmap_apply _ _ _

/-- The map of Čech terms of an injective map is injective. -/
theorem cechTermLinearMap_injective (hinj : Function.Injective φ) (p : ℕ) :
    Function.Injective (cechTermLinearMap f φ p) := by
  intro x y hxy
  refine DirectSum.ext fun s ↦ ?_
  have h := congrArg (fun z ↦ z s) hxy
  simp only [cechTermLinearMap_apply] at h
  exact IsLocalizedModule.map_injective (Cech.cechSub f s.1)
    (LocalizedModule.mkLinearMap (Cech.cechSub f s.1) M) (LocalizedModule.mkLinearMap (Cech.cechSub f s.1) N)
    φ hinj h

include hc hpos in
omit [DirectSum.Decomposition ℳ] [SetLike.GradedSMul 𝒜 ℳ] [DirectSum.Decomposition 𝒩] in
/-- Let `φ : M → N` raise degrees by `m` and be surjective in the degrees `≥ m` of `N`. Then every Čech cochain of `N`
of degree `e + m` comes from a cochain of `M` of degree `e`, except at the place `0`. -/
theorem exists_mem_gradedCechTerm_cechTermLinearMap_eq
    (hsurj : ∀ j : ℤ, 0 ≤ j → ∀ y ∈ 𝒩 (j + m), ∃ x ∈ ℳ j, φ x = y) {e : ℤ} {p : ℕ}
    {z : Cech.cechTerm f N (p + 1)} (hz : z ∈ Cech.gradedCechTerm 𝒜 𝒩 f (e + m) (p + 1)) :
    ∃ w ∈ Cech.gradedCechTerm 𝒜 ℳ f e (p + 1), cechTermLinearMap f φ (p + 1) w = z := by
  classical
  have key : ∀ s : {s : Finset (Fin r) // s.card = p + 1}, ∃ w : Cech.cechMod f M s.1,
      w ∈ Stacks.GradedLocalization.gradedPiece 𝒜 ℳ (∏ i ∈ s.1, f i) e ∧
        localizedModuleMap (Cech.cechSub f s.1) φ w = z s := by
    intro s
    have hg : (∏ i ∈ s.1, f i) ∈ 𝒜 (∑ i ∈ s.1, c i) := SetLike.prod_mem_graded 𝒜 c f fun i _ ↦ hc i
    set d := ∑ i ∈ s.1, c i with hd
    have hdpos : 0 < d := by
      obtain ⟨i, hi⟩ := Finset.card_pos.1 (by rw [s.2]; omega : 0 < s.1.card)
      exact (hpos i).trans_le (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hi)
    obtain ⟨n, y, hy, hzs⟩ := (Stacks.GradedLocalization.mem_gradedPiece_iff 𝒜 𝒩 hg (e + m) (z s)).1
      (Cech.mem_gradedCechTerm.1 hz s)
    obtain ⟨y', hy', hyy'⟩ := Stacks.GradedLocalization.exists_eq_mk_of_le 𝒜 𝒩 hg
      (Nat.le_add_right n e.natAbs) hy
    have hdeg : e + m + (n + e.natAbs) • (d : ℤ) = (e + (n + e.natAbs) • (d : ℤ)) + m := by ring
    have hnn : 0 ≤ e + (n + e.natAbs) • (d : ℤ) := by
      have h1 : (e.natAbs : ℤ) ≤ (n + e.natAbs) • (d : ℤ) := by
        rw [nsmul_eq_mul]
        exact_mod_cast (Nat.le_add_left e.natAbs n).trans (Nat.le_mul_of_pos_right _ hdpos)
      have h2 : -(e.natAbs : ℤ) ≤ e := by omega
      omega
    rw [hdeg] at hy'
    obtain ⟨x, hx, rfl⟩ := hsurj _ hnn y' hy'
    refine ⟨LocalizedModule.mk x (⟨_, n + e.natAbs, rfl⟩ : Submonoid.powers (∏ i ∈ s.1, f i)),
      Stacks.GradedLocalization.mk_mem_gradedPiece 𝒜 ℳ hg hx, ?_⟩
    rw [hzs, hyy']
    exact Stacks.LocalCohomology.localizedModuleMap_mk _ φ x _
  choose w hw hwz using key
  refine ⟨∑ s, DirectSum.lof R {t : Finset (Fin r) // t.card = p + 1} (fun t ↦ Cech.cechMod f M t.1) s (w s),
    AddSubgroup.sum_mem _ fun s _ ↦ Cech.lof_mem_gradedCechTerm s (hw s), ?_⟩
  refine DirectSum.ext fun s ↦ ?_
  rw [cechTermLinearMap_apply, ← hwz s]
  congr 1
  rw [DirectSum.sum_apply, Finset.sum_eq_single s]
  · rw [DirectSum.lof_eq_of, DirectSum.of_eq_same]
  · intro t _ hts
    rw [DirectSum.lof_eq_of, DirectSum.of_eq_of_ne _ _ _ hts.symm]
  · intro h
    exact absurd (Finset.mem_univ s) h

omit [GradedRing 𝒜] [DirectSum.Decomposition ℳ] [SetLike.GradedSMul 𝒜 ℳ] [DirectSum.Decomposition 𝒩]
  [SetLike.GradedSMul 𝒜 𝒩] in
/-- If `φ` raises degrees by `m`, so does the map of Čech terms. -/
theorem cechTermLinearMap_mem_gradedCechTerm (hφ : ∀ j : ℤ, ∀ x ∈ ℳ j, φ x ∈ 𝒩 (j + m)) {e : ℤ} {p : ℕ}
    {z : Cech.cechTerm f M p} (hz : z ∈ Cech.gradedCechTerm 𝒜 ℳ f e p) :
    cechTermLinearMap f φ p z ∈ Cech.gradedCechTerm 𝒜 𝒩 f (e + m) p := by
  rw [Cech.mem_gradedCechTerm] at hz ⊢
  intro s
  rw [cechTermLinearMap_apply]
  have h := hz s
  revert h
  generalize z s = y
  intro h
  induction h using AddSubgroup.closure_induction with
  | mem y hy =>
    obtain ⟨d, n, hf, x, hx, rfl⟩ := hy
    rw [show localizedModuleMap (Cech.cechSub f s.1) φ (LocalizedModule.mk x _) =
      LocalizedModule.mk (φ x) (⟨_, n, rfl⟩ : Submonoid.powers (∏ i ∈ s.1, f i)) from
        Stacks.LocalCohomology.localizedModuleMap_mk _ φ x _]
    refine Stacks.GradedLocalization.mk_mem_gradedPiece 𝒜 𝒩 hf ?_
    rw [show e + m + n • (d : ℤ) = e + n • (d : ℤ) + m by ring]
    exact hφ _ x hx
  | zero => rw [map_zero]; exact zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | neg x _ hx => rw [map_neg]; exact neg_mem hx

/-- Every Čech cocycle of degree `e` at the place `p + 1` is a coboundary. -/
def CechExactAt (e : ℤ) (p : ℕ) : Prop :=
  ∀ z ∈ Cech.gradedCechTerm 𝒜 ℳ f e (p + 1), Cech.cechD f M (p + 1) z = 0 → ∃ w, Cech.cechD f M p w = z

variable {𝒜 ℳ 𝒩 f φ m}

include hc hpos in
omit [DirectSum.Decomposition ℳ] [SetLike.GradedSMul 𝒜 ℳ] in
/-- Exactness in degree `e + m` for `N` gives exactness in degree `e` for `M`, at the places `≥ 2`. -/
theorem CechExactAt.of_shift (hinj : Function.Injective φ) (hφ : ∀ j : ℤ, ∀ x ∈ ℳ j, φ x ∈ 𝒩 (j + m))
    (hsurj : ∀ j : ℤ, 0 ≤ j → ∀ y ∈ 𝒩 (j + m), ∃ x ∈ ℳ j, φ x = y) {e : ℤ} {p : ℕ}
    (h : CechExactAt 𝒜 𝒩 f (e + m) (p + 1)) : CechExactAt 𝒜 ℳ f e (p + 1) := by
  intro z hz hdz
  have hz' := cechTermLinearMap_mem_gradedCechTerm 𝒜 ℳ 𝒩 f φ m hφ hz
  obtain ⟨w, hw⟩ := h _ hz' (by rw [← Stacks.LocalCohomology.cechTermLinearMap_cechD, hdz, map_zero])
  obtain ⟨w', hw', hdw⟩ := Cech.exists_eq_cechD_mem_gradedCechTerm 𝒜 𝒩 f hc (e + m) (p + 1) hz' hw
  obtain ⟨v, -, rfl⟩ := exists_mem_gradedCechTerm_cechTermLinearMap_eq 𝒜 ℳ 𝒩 f hc hpos φ m hsurj hw'
  refine ⟨v, cechTermLinearMap_injective f φ hinj (p + 2) ?_⟩
  rw [Stacks.LocalCohomology.cechTermLinearMap_cechD, hdw]

include hc hpos in
omit [DirectSum.Decomposition ℳ] [SetLike.GradedSMul 𝒜 ℳ] [DirectSum.Decomposition 𝒩] in
/-- Exactness in degree `e` for `M` gives exactness in degree `e + m` for `N`. -/
theorem CechExactAt.shift (hinj : Function.Injective φ)
    (hsurj : ∀ j : ℤ, 0 ≤ j → ∀ y ∈ 𝒩 (j + m), ∃ x ∈ ℳ j, φ x = y) {e : ℤ} {p : ℕ}
    (h : CechExactAt 𝒜 ℳ f e p) : CechExactAt 𝒜 𝒩 f (e + m) p := by
  intro z hz hdz
  obtain ⟨v, hv, rfl⟩ := exists_mem_gradedCechTerm_cechTermLinearMap_eq 𝒜 ℳ 𝒩 f hc hpos φ m hsurj hz
  rw [← Stacks.LocalCohomology.cechTermLinearMap_cechD] at hdz
  obtain ⟨w, hw⟩ := h v hv (cechTermLinearMap_injective f φ hinj (p + 2) (hdz.trans (map_zero _).symm))
  exact ⟨cechTermLinearMap f φ p w, by rw [← Stacks.LocalCohomology.cechTermLinearMap_cechD, hw]⟩

end Shift

section Monoidal

attribute [local instance] Stacks.SheafOfModules.monoidalCategoryPresheafOfModules
  Stacks.SheafOfModules.symmetricCategoryPresheafOfModules
  Stacks.SheafInternalHom.isMonoidal_localIso
  Stacks.SheafInternalHom.isLocalization_sheafify Stacks.SheafInternalHom.monoidalCategory
  Stacks.SheafInternalHom.sheafifyMonoidal Stacks.SheafInternalHom.braidedCategory
  Stacks.SheafInternalHom.schemeMonoidalCategory
  Stacks.SectionRingGeometric.schemeBraidedCategory
  Stacks.SectionRingGeometric.schemePreadditive
  Stacks.SectionRingGeometric.schemeTensorRightAdditive

variable {X : Scheme.{u}} (L : X.Modules) [Stacks.Ample.IsInvertibleModule X L]

section Charts

variable (hL : Stacks.Ample.IsAmple X L) (F : X.Modules)
  {r : ℕ} {d : Fin r → ℕ} (hd : ∀ i, 0 < d i) (α : ∀ i, powSections L (d i)) (hcov : ⨆ i, nvOpen L (α i) = ⊤)

/-- The shift of degrees `⨁ Γ(X, F(m)(n)) → ⨁ Γ(X, F(n))` is injective. -/
theorem twistShiftLinearMap_injective (m : ℕ) : Function.Injective (twistShiftLinearMap F L m) := by
  classical
  rw [injective_iff_map_eq_zero]
  intro x hx
  by_contra hne
  obtain ⟨n, hn⟩ : ∃ n, x n ≠ 0 := by
    by_contra h
    push Not at h
    exact hne (DFinsupp.ext h)
  refine hn ?_
  have key : ∀ y : twistModule (twistPow F L m) L, ∀ n,
      (twistShiftLinearMap F L m y) (m + n) = Stacks.SectionRingProjTheta.twistShiftSectionHom m n (y n) := by
    intro y n
    induction y using DirectSum.induction_on with
    | zero => rw [map_zero, DirectSum.zero_apply, DirectSum.zero_apply, map_zero]
    | of k t =>
      rw [Stacks.SectionRingProjTheta.twistShiftLinearMap_apply, Stacks.SectionRingProjTheta.twistShiftHom_of]
      by_cases hk : k = n
      · subst hk
        rw [DirectSum.of_eq_same, DirectSum.of_eq_same]
        rfl
      · rw [DirectSum.of_eq_of_ne _ _ _ (by omega), DirectSum.of_eq_of_ne _ _ _ (Ne.symm hk), map_zero]
    | add y y' hy hy' => rw [map_add, DirectSum.add_apply, DirectSum.add_apply, map_add, hy, hy']
  have h1 := key x n
  rw [hx, DirectSum.zero_apply] at h1
  exact (Stacks.SectionRingProjTheta.twistShiftSection_eq_zero_iff m n (x n)).1 h1.symm

/-- The shift of degrees is surjective in the degrees `≥ m`. -/
theorem exists_twistShiftLinearMap_eq (m : ℕ) (j : ℤ) (hj : 0 ≤ j) (y : twistModule F L)
    (hy : y ∈ moduleGrading F L (j + m)) :
    ∃ x ∈ moduleGrading (twistPow F L m) L j, twistShiftLinearMap F L m x = y :=
  Stacks.SectionRingProjTheta.exists_mem_twistShiftLinearMap_eq m j hj y hy

include hL hd hcov in
/-- In the degrees `m ≥ 0` the Čech complex of `⨁ Γ(X, F(n))` is exact at the place `1`. -/
theorem cechExactAt_zero_natCast (m : ℕ) [(twistPow F L m : X.Modules).IsQuasicoherent] :
    CechExactAt (grading L) (moduleGrading F L) (gen L α) (m : ℤ) 0 := by
  have hc (i) : gen L α i ∈ grading L (d i) := Stacks.ExternalGrading.of_mem_summand (d i) (α i)
  have h0 : CechExactAt (grading L) (moduleGrading (twistPow F L m) L) (gen L α) 0 0 := fun z hz hdz ↦
    (exists_cechD_zero_eq L hL (twistPow F L m) hd α hcov z hz hdz).1
  have h := h0.shift (φ := twistShiftLinearMap F L m) (m := m) (𝒩 := moduleGrading F L) hc hd
    (twistShiftLinearMap_injective L F m) (exists_twistShiftLinearMap_eq L F m)
  rwa [zero_add] at h

include hL hd hcov in
/-- If `H¹(X, F(m)) = 0`, the Čech complex of `⨁ Γ(X, F(n))` is exact in degree `m ≥ 0` at the place `2`. -/
theorem cechExactAt_one_natCast (haff : ∀ (e : ℕ) (β : powSections L e), 0 < e → IsAffineOpen (nvOpen L β))
    (m : ℕ) [(twistPow F L m : X.Modules).IsQuasicoherent]
    (h : IsZero (Hgroup X.ringCatSheaf ⊤ 1 (twistPow F L m : X.Modules))) :
    CechExactAt (grading L) (moduleGrading F L) (gen L α) (m : ℤ) 1 := by
  have hc (i) : gen L α i ∈ grading L (d i) := Stacks.ExternalGrading.of_mem_summand (d i) (α i)
  have h0 : CechExactAt (grading L) (moduleGrading (twistPow F L m) L) (gen L α) 0 1 := fun z hz hdz ↦ by
    obtain ⟨w, -, hw⟩ := exists_cechD_eq_of_isZero_Hgroup L hL (twistPow F L m) hd α hcov haff 0 h z hz hdz
    exact ⟨w, hw⟩
  have h := h0.shift (φ := twistShiftLinearMap F L m) (m := m) (𝒩 := moduleGrading F L) hc hd
    (twistShiftLinearMap_injective L F m) (exists_twistShiftLinearMap_eq L F m)
  rwa [zero_add] at h

variable {F} (G : X.Modules) [G.IsQuasicoherent] (m : ℕ) (ψ : F ≅ twistPow G L m)

/-- If `F = G(m)`, the map `⨁ Γ(X, F(n)) → ⨁ Γ(X, G(n))`, which raises degrees by `m`. -/
def negativeShift : twistModule F L →ₗ[sectionRing L] twistModule G L :=
  twistShiftLinearMap G L m ∘ₗ twistModuleLinearMap ψ.hom

omit [Stacks.Ample.IsInvertibleModule X L] [G.IsQuasicoherent] in
theorem twistModuleHom_inv_hom (x : twistModule F L) :
    Stacks.TwistedSections.twistModuleHom (L := L) ψ.inv
      (Stacks.TwistedSections.twistModuleHom (L := L) ψ.hom x) = x := by
  have h := Stacks.TwistedSections.twistModuleHom_comp (L := L) ψ.hom ψ.inv
  rw [ψ.hom_inv_id, Stacks.TwistedSections.twistModuleHom_id] at h
  exact (DFunLike.congr_fun h x).symm

omit [Stacks.Ample.IsInvertibleModule X L] [G.IsQuasicoherent] in
theorem twistModuleHom_hom_inv (x : twistModule (twistPow G L m) L) :
    Stacks.TwistedSections.twistModuleHom (L := L) ψ.hom
      (Stacks.TwistedSections.twistModuleHom (L := L) ψ.inv x) = x := by
  have h := Stacks.TwistedSections.twistModuleHom_comp (L := L) ψ.inv ψ.hom
  rw [ψ.inv_hom_id, Stacks.TwistedSections.twistModuleHom_id] at h
  exact (DFunLike.congr_fun h x).symm

omit [G.IsQuasicoherent] in
theorem negativeShift_injective : Function.Injective (negativeShift L G m ψ) :=
  (twistShiftLinearMap_injective L G m).comp (Function.LeftInverse.injective (twistModuleHom_inv_hom L G m ψ))

omit [G.IsQuasicoherent] in
theorem negativeShift_mem (j : ℤ) (x : twistModule F L) (hx : x ∈ moduleGrading F L j) :
    negativeShift L G m ψ x ∈ moduleGrading G L (j + m) :=
  Stacks.SectionRingProjTheta.twistShiftLinearMap_mem m j _
    (Stacks.TwistedSections.twistModuleHom_mem_moduleGrading ψ.hom j x hx)

omit [G.IsQuasicoherent] in
theorem exists_negativeShift_eq (j : ℤ) (hj : 0 ≤ j) (y : twistModule G L) (hy : y ∈ moduleGrading G L (j + m)) :
    ∃ x ∈ moduleGrading F L j, negativeShift L G m ψ x = y := by
  obtain ⟨x, hx, rfl⟩ := exists_twistShiftLinearMap_eq L G m j hj y hy
  exact ⟨_, Stacks.TwistedSections.twistModuleHom_mem_moduleGrading ψ.inv j x hx,
    congrArg (twistShiftLinearMap G L m) (twistModuleHom_hom_inv L G m ψ x)⟩

include hL hd hcov ψ in
/-- If `F = G(m)` and `H¹(X, G) = 0`, the Čech complex of `⨁ Γ(X, F(n))` is exact in degree `-m` at the place `2`. -/
theorem cechExactAt_one_neg (haff : ∀ (e : ℕ) (β : powSections L e), 0 < e → IsAffineOpen (nvOpen L β))
    (h : IsZero (Hgroup X.ringCatSheaf ⊤ 1 G)) :
    CechExactAt (grading L) (moduleGrading F L) (gen L α) (-(m : ℤ)) 1 := by
  have hc (i) : gen L α i ∈ grading L (d i) := Stacks.ExternalGrading.of_mem_summand (d i) (α i)
  have h0 : CechExactAt (grading L) (moduleGrading G L) (gen L α) (-(m : ℤ) + m) 1 := by
    rw [neg_add_cancel]
    intro z hz hdz
    obtain ⟨w, -, hw⟩ := exists_cechD_eq_of_isZero_Hgroup L hL G hd α hcov haff 0 h z hz hdz
    exact ⟨w, hw⟩
  exact h0.of_shift hc hd (negativeShift_injective L G m ψ) (negativeShift_mem L G m ψ)
    (exists_negativeShift_eq L G m ψ)

include hL hd hcov ψ in
/-- If `F = G(m)` and `H⁰(X, G) = 0`, the Čech complex of `⨁ Γ(X, F(n))` is exact in degree `-m` at the place `1`. -/
theorem cechExactAt_zero_neg (h : Subsingleton Γ(G, ⊤)) :
    CechExactAt (grading L) (moduleGrading F L) (gen L α) (-(m : ℤ)) 0 := by
  intro z hz hdz
  have hz' := cechTermLinearMap_mem_gradedCechTerm (grading L) (moduleGrading F L) (moduleGrading G L) (gen L α)
    (negativeShift L G m ψ) m (negativeShift_mem L G m ψ) hz
  rw [neg_add_cancel] at hz'
  have h1 := (exists_cechD_zero_eq L hL G hd α hcov _ hz'
    (by rw [← Stacks.LocalCohomology.cechTermLinearMap_cechD, hdz, map_zero])).2 h
  exact ⟨0, (map_zero _).trans (cechTermLinearMap_injective (gen L α) _ (negativeShift_injective L G m ψ) 1
    (h1.trans (map_zero _).symm)).symm⟩

end Charts

section Compare

/-- Two ways to write `G(m)`, for `m ≥ 0`. -/
def twistPowCompareIso (G : X.Modules) (m : ℕ) : (twistPow G L m : X.Modules) ≅ Stacks.Divisors.twistPow L G m :=
  Stacks.AlgebraicGeometry.ProperAmpleCohomology.twistPowIsoTensor G L m ≪≫
    Stacks.AlgebraicGeometry.ProperAmpleCohomology.tensorObjIsoTensorModules X G (natTensorPow L m) ≪≫
    ((Stacks.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u} X.sheaf).obj G).mapIso
      (Stacks.AmplePullbackPart1.natTensorPowIsoTensorPowModule X L m ≪≫ (tensorPowSchemeIso L m).symm)

/-- `F = F(-m)(m)`. -/
def twistPowNegCompareIso (F : X.Modules) (m : ℕ) :
    F ≅ (twistPow (Stacks.Divisors.twistPow L F (-(m : ℤ))) L m : X.Modules) :=
  (twistPowNegIso L F m : F ≅ Stacks.Divisors.twistPow L (Stacks.Divisors.twistPow L F (-(m : ℤ))) m) ≪≫
    (twistPowCompareIso L _ m).symm

end Compare

/-- Let `X` be proper over a noetherian ring, `L` ample and `F` coherent. If `H⁰(X, F(m)) = H¹(X, F(m)) = 0` for all
`m` below some bound, then the cohomology of `⨁ Γ(X, F(n))` (`n ≥ 0`) with support in the vertex of the cone is of finite
type over `⨁ Γ(X, L^{⊗ n})`, in the degrees `≤ 2`. -/
theorem finite_localCohomologyWithSupportIn_twistModule {R : Type u} [CommRing R] [IsNoetherianRing R]
    (f : X ⟶ Spec (.of R)) [IsProper f] (hL : Stacks.Ample.IsAmple X L) (F : X.Modules)
    [SheafOfModules.IsCoherent F]
    (hvan : ∃ m₀ : ℤ, ∀ m ≤ m₀, ∀ i ≤ 1, IsZero (Hgroup X.ringCatSheaf ⊤ i (Stacks.Divisors.twistPow L F m)))
    (j : ℤ) (hj : j ≤ 2) :
    Module.Finite (sectionRing L) (Stacks.LocalCohomology.localCohomologyWithSupportIn.{u, u} (sectionRing L)
      (PrimeSpectrum.zeroLocus ((HomogeneousIdeal.irrelevant (grading L)).toIdeal : Set (sectionRing L)))
      ((DerivedCategory.singleFunctor (ModuleCat.{u} (sectionRing L)) 0).obj
        (ModuleCat.of (sectionRing L) (twistModule F L))) j) := by
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  have : IsNoetherianRing (sectionRing L) := Stacks.LefschetzCone.isNoetherianRing_sectionRing f L hL
  have : IsIso (Stacks.SectionRingProjMorphism.projHomOfIsAmple L hL) :=
    Stacks.SectionRingProjIso.isIso_projHomOfIsAmple_of_isProper L hL f
  have : Module.Finite (sectionRing L) (twistModule F L) :=
    Stacks.AlgebraicGeometry.ProperAmpleCohomology.moduleFinite_twistModule_of_isCoherent f F L hL
  have haff : ∀ (e : ℕ) (β : powSections L e), 0 < e → IsAffineOpen (nvOpen L β) := by
    intro e β he
    rw [← Stacks.SectionRingProjMorphism.projHomOfIsAmple_preimage_projBasicOpen L hL β he]
    exact (Proj.isAffineOpen_basicOpen (grading L) _ (Stacks.ExternalGrading.of_mem_summand e β)
      he).preimage_of_isIso _
  obtain ⟨r, d, α, hd, hspan, hcov⟩ := Stacks.SectionPowerConeDepth.exists_charts L hL
  have hc (i) : gen L α i ∈ grading L (d i) := Stacks.ExternalGrading.of_mem_summand (d i) (α i)
  obtain ⟨m₀, hm₀⟩ := hvan
  obtain ⟨d₀, hd₀⟩ :=
    Stacks.AlgebraicGeometry.ProperAmpleCohomology.exists_isZero_Hgroup_tensorPowTwist f F L hL
  have hqcpow : ∀ m : ℕ, (twistPow F L m : X.Modules).IsQuasicoherent := fun m ↦
    have := Stacks.AlgebraicGeometry.ProperAmpleCohomology.isCoherent_twistPow F L inferInstance m
    _root_.isQuasicoherent_of_isCoherent (twistPow F L m : X.Modules)
  have hqcneg : ∀ m : ℤ, (Stacks.Divisors.twistPow L F m).IsQuasicoherent := fun m ↦
    Stacks.Divisors.isQuasicoherent_twistPow L F m
  -- the degrees `< -a` and `> d₀` are exact
  let a : ℕ := m₀.natAbs
  have key : ∀ p < 2, ∀ e : ℤ, (e < -(a : ℤ) ∨ (d₀ : ℤ) < e) →
      CechExactAt (grading L) (moduleGrading F L) (gen L α) e p := by
    intro p hp e he
    rcases he with he | he
    · obtain ⟨m, rfl⟩ : ∃ m : ℕ, e = -(m : ℤ) := ⟨(-e).toNat, by omega⟩
      have hle : -(m : ℤ) ≤ m₀ := by omega
      interval_cases p
      · refine cechExactAt_zero_neg L hL hd α hcov _ m (twistPowNegCompareIso L F m) ?_
        exact AddCommGrpCat.subsingleton_of_isZero
          (Stacks.AmpleSectionConnected.isZero_secF_of_isZero_hgroup_zero _ _ _ (hm₀ _ hle 0 zero_le_one))
      · exact cechExactAt_one_neg L hL hd α hcov _ m (twistPowNegCompareIso L F m) haff (hm₀ _ hle 1 le_rfl)
    · obtain ⟨m, rfl⟩ : ∃ m : ℕ, e = (m : ℤ) := ⟨e.toNat, by omega⟩
      interval_cases p
      · exact cechExactAt_zero_natCast L hL F hd α hcov m
      · exact cechExactAt_one_natCast L hL F hd α hcov haff m
          (Stacks.AlgebraicGeometry.ProperAmpleCohomology.isZero_Hgroup_twistPow X F L 1 m
            (hd₀ m 1 (by omega) one_pos))
  exact finite_localCohomologyWithSupportIn_of_cechD (twistModule F L) (gen L α) _ hspan 2 (a + d₀ + 1)
    (fun p hp i z hz ↦ exists_cechD_eq_pow_smul (grading L) (moduleGrading F L) (gen L α) hc p a d₀
      (fun e he z hz hdz ↦ key p hp e he z hz hdz) i (hd i) z hz) j (by exact_mod_cast hj)

end Monoidal

end SGA.SGA2.ExposeXII
