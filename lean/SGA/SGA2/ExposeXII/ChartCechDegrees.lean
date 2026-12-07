/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import StacksFrontier.AlgebraicGeometry.FormalGeometry.SectionPowerCechComparison
import StacksFrontier.AlgebraicGeometry.FormalGeometry.OrderedCechHgroup
import StacksFrontier.AlgebraicGeometry.SectionRingProjTheta.TwistShift
import StacksFrontier.RingTheory.LocalCohomology.LowDegree.CechSectionsComparison
import StacksFrontier.RingTheory.LocalCohomology.HigherDegree.CechModelComparison

/-!
# The Čech complex of `⨁ Γ(X, F(m))` in degree `0`

Let `L` be an ample invertible module on `X`, let `A = ⨁ Γ(X, L^{⊗ m})` (`m ≥ 0`), let `F` be quasi-coherent, and let
`M = ⨁ Γ(X, F(m))` (`m ≥ 0`). Take sections `αᵢ` of positive powers of `L` such that the open sets `αᵢ ≠ 0` cover `X`.
The part of degree `0` of the Čech complex of `M` is the Čech complex of `F` for this covering (this is in Stacks). So:

* `exists_cechD_eq_of_isZero_Hgroup`: if `H^{p+1}(X, F) = 0`, the part of degree `0` is exact at the place `p + 2`;
* `exists_cechD_zero_eq`: the part of degree `0` is exact at the place `1`;
* `eq_zero_of_subsingleton_sections`: if `Γ(X, F) = 0`, there is no nonzero cocycle of degree `0` at the place `1`.
-/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory MonoidalCategory Opposite TopologicalSpace Limits
open Stacks.TensorPowers (natTensorPow)
open Stacks.GradedSections (powSections mul sectionRing)
open Stacks.TwistedSections (twistPow twistSections twistModule moduleGrading)
open Stacks.AmpleFiniteAvoidance (nvOpen grading)
open Stacks.SectionRingProjQuasicoherent (localDivision unitSec)
open Stacks.SectionRingChartCech Stacks.SectionPowerCechComparison
open Stacks.LocalCohomology (ordIndexEquiv cechComponent cechTermZeroEquiv)
open Stacks.Cohomology.CechSheaf (abSections)

attribute [local instance] instVAddNatIntGradedLocalizedModule

namespace SGA.SGA2.ExposeXII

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
  (hL : Stacks.Ample.IsAmple X L) (F : X.Modules) [F.IsQuasicoherent]
  {r : ℕ} {d : Fin r → ℕ} (hd : ∀ i, 0 < d i) (α : ∀ i, powSections L (d i))

section Chart

variable {e : ℕ} (he : 0 < e) (β : powSections L e)

/-- The restriction to `β ≠ 0` of a global section `t` of `F` is the fraction `t / 1`. -/
theorem chartLift_unitSec {x : sectionRing L} (hx : DirectSum.of (powSections L) e β = x)
    (t : twistSections F L 0) :
    chartLift L hL F he β hx (unitSec t (nvOpen L β)) =
      LocalizedModule.mk (DirectSum.of (twistSections F L) 0 t) (1 : Submonoid.powers x) := by
  subst hx
  have h0 : DirectSum.of (twistSections F L) (0 * e) (Stacks.TwistedSections.twistCongr (Nat.zero_mul e).symm t) =
      DirectSum.of (twistSections F L) 0 t :=
    Stacks.SectionRingProjTheta.of_twistCongr (Nat.zero_mul e).symm t
  set t' : twistSections F L (0 * e) := Stacks.TwistedSections.twistCongr (Nat.zero_mul e).symm t with ht'
  let z : GradedModuleDegreeZeroLocalization (grading L) (moduleGrading F L)
      (DirectSum.of (powSections L) e β) :=
    ⟨LocalizedModule.mk (S := Submonoid.powers (DirectSum.of (powSections L) e β))
      (DirectSum.of (twistSections F L) (0 * e) t')
      ⟨DirectSum.of (powSections L) e β ^ 0, 0, rfl⟩,
      Stacks.SheafOfModules.mk_mem_degreeZeroLocalization_of_degree (grading L)
        (moduleGrading F L) (Stacks.ExternalGrading.of_mem_summand e β) 0 _ ⟨t', rfl⟩⟩
  have hz : divisionEquiv L hL F he β z = unitSec t (nvOpen L β) := by
    have h := Stacks.SectionRingProjQuasicoherent.powMul_app_localDivision L F β le_rfl z 0 t' rfl
    have h1 : (Stacks.SectionRingProjQuasicoherent.powMul L F β 0).app (nvOpen L β)
        (localDivision L F β le_rfl z) = localDivision L F β le_rfl z := rfl
    rw [h1] at h
    refine h.trans ?_
    rw [ht']
    simp only [Stacks.TwistedSections.twistCongr, Category.assoc, eqToHom_trans]
    rfl
  have hz' : (divisionEquiv L hL F he β).symm (unitSec t (nvOpen L β)) = z :=
    (AddEquiv.symm_apply_eq _).2 hz.symm
  change localizedEquivOfEq rfl ((divisionEquiv L hL F he β).symm (unitSec t (nvOpen L β)) :
    LocalizedModule.Away (DirectSum.of (powSections L) e β) (twistModule F L)) = _
  rw [hz']
  change LocalizedModule.mk (S := Submonoid.powers (DirectSum.of (powSections L) e β))
      (DirectSum.of (twistSections F L) (0 * e) t')
      ⟨DirectSum.of (powSections L) e β ^ 0, 0, rfl⟩ = _
  rw [h0]
  congr 1

end Chart

/-- If an additive map kills `x - y`, written as an alternating sum, then it takes the same value on `x` and `y`. -/
theorem eq_of_map_alternating_eq_zero {A B : Type*} [AddCommGroup A] [AddCommGroup B] (φ : A →+ B) (x y : A)
    (h : φ ((-1 : ℤ) ^ ((0 : Fin 2) : ℕ) • x + (-1 : ℤ) ^ ((1 : Fin 2) : ℕ) • y) = 0) : φ x = φ y := by
  rw [map_add, map_zsmul, map_zsmul] at h
  simp only [Fin.val_zero, pow_zero, one_smul, Fin.val_one, pow_one, neg_smul] at h
  exact add_neg_eq_zero.1 h

omit [F.IsQuasicoherent] in
/-- Restricting twice is restricting once. -/
theorem presheaf_map_map {U V W : X.Opens} (h : V ≤ U) (h' : W ≤ V) (x : Γ(F, U)) :
    F.presheaf.map (homOfLE h').op (F.presheaf.map (homOfLE h).op x) =
      F.presheaf.map (homOfLE (h'.trans h)).op x := by
  rw [← ConcreteCategory.comp_apply, ← Functor.map_comp]
  rfl

/-- The differential of `m ∈ M = C⁰` is `m / 1` in each coordinate. -/
theorem cechComponent_cechD_zero {R : Type u} [CommRing R] {r : ℕ} (f : Fin r → R) (M : ModuleCat.{u} R)
    (m : M) (T : {t : Finset (Fin r) // t.card = 0 + 1}) :
    cechComponent f M (0 + 1) T (Cech.cechD f (M : Type u) 0 ((cechTermZeroEquiv f M).symm m)) =
      LocalizedModule.mkLinearMap (Cech.cechSub f T.1) (M : Type u) m := by
  obtain ⟨T, hT⟩ := T
  obtain ⟨i, rfl⟩ := Finset.card_eq_one.1 hT
  exact Stacks.LocalCohomology.cechComponentOne_cechD_zero f M m i

include hL hd in
/-- The part of degree `0` of the Čech complex of `M = ⨁ Γ(X, F(m))` is exact at the place `1`. -/
theorem exists_cechD_zero_eq (hcov : ⨆ i, nvOpen L (α i) = ⊤)
    (z : Cech.cechTerm (gen L α) (twistModule F L) (0 + 1))
    (hz : z ∈ Cech.gradedCechTerm (grading L) (moduleGrading F L) (gen L α) 0 (0 + 1))
    (hdz : Cech.cechD (gen L α) (twistModule F L) (0 + 1) z = 0) :
    (∃ w, Cech.cechD (gen L α) (twistModule F L) 0 w = z) ∧
      (Subsingleton Γ(F, ⊤) → z = 0) := by
  obtain ⟨s, rfl⟩ := (mem_range_ordCochainLift L hL F hd α 0 z).2 hz
  have hs : CechCochains.ordD (chartOpen L α) (abSections F) 0 s = 0 := by
    apply ordCochainLift_injective L hL F hd α 1
    rw [ordCochainLift_ordD, hdz, map_zero]
  -- glue the values of `s`
  let a : ULift.{u} (Fin r) → CechCochains.OrdIndex (I := ULift.{u} (Fin r)) 0 :=
    fun i ↦ ⟨fun _ ↦ i, fun p q hpq ↦ absurd hpq (by omega)⟩
  have hinter : ∀ i, chartOpen L α i ≤ CechCochains.inter (X := TopCat.of X) (chartOpen L α) (a i).1 :=
    fun i ↦ le_iInf fun _ ↦ le_rfl
  let sf : ∀ i, Γ(F, chartOpen L α i) := fun i ↦ F.presheaf.map (homOfLE (hinter i)).op (s (a i))
  have hlt : ∀ i j : ULift.{u} (Fin r), i < j →
      F.presheaf.map (homOfLE (inf_le_left : chartOpen L α i ⊓ chartOpen L α j ≤ _)).op (sf i) =
      F.presheaf.map (homOfLE (inf_le_right : chartOpen L α i ⊓ chartOpen L α j ≤ _)).op (sf j) := by
    intro i j hij
    let σ : CechCochains.OrdIndex (I := ULift.{u} (Fin r)) 1 := ⟨![i, j], by
      intro p q hpq
      fin_cases p <;> fin_cases q <;> simp at hpq ⊢
      exact hij⟩
    have h := congrFun hs σ
    have h' : CechCochains.ordD (chartOpen L α) (abSections F) 0 s σ =
        ∑ j : Fin 2, ((-1 : ℤ) ^ (j : ℕ)) •
          CechCochains.restr (abSections F) (CechCochains.inter_le_omit (chartOpen L α) σ.1 j)
            (s ⟨σ.1 ∘ j.succAbove, CechCochains.strictMono_omit σ.2 j⟩) := rfl
    rw [h', Fin.sum_univ_two] at h
    have e0 : (⟨σ.1 ∘ (0 : Fin 2).succAbove, CechCochains.strictMono_omit σ.2 0⟩ :
        CechCochains.OrdIndex (I := ULift.{u} (Fin r)) 0) = a j :=
      Subtype.ext (funext fun k ↦ by fin_cases k; rfl)
    have e1 : (⟨σ.1 ∘ (1 : Fin 2).succAbove, CechCochains.strictMono_omit σ.2 1⟩ :
        CechCochains.OrdIndex (I := ULift.{u} (Fin r)) 0) = a i :=
      Subtype.ext (funext fun k ↦ by fin_cases k; rfl)
    have hle : chartOpen L α i ⊓ chartOpen L α j ≤
        CechCochains.inter (X := TopCat.of X) (chartOpen L α) σ.1 :=
      le_iInf fun k ↦ by fin_cases k; exacts [inf_le_left, inf_le_right]
    have hcongr : ∀ {b c : CechCochains.OrdIndex (I := ULift.{u} (Fin r)) 0} (hbc : b = c) {V : X.Opens}
        (h1 : V ≤ CechCochains.inter (X := TopCat.of X) (chartOpen L α) b.1)
        (h2 : V ≤ CechCochains.inter (X := TopCat.of X) (chartOpen L α) c.1),
        F.presheaf.map (homOfLE h1).op (s b) = F.presheaf.map (homOfLE h2).op (s c) := by
      rintro b _ rfl V h1 h2
      rfl
    have h2 := congrArg (F.presheaf.map (homOfLE hle).op) h
    have h3 : F.presheaf.map (homOfLE hle).op
        (CechCochains.restr (abSections F) (CechCochains.inter_le_omit (chartOpen L α) σ.1 0)
          (s ⟨σ.1 ∘ (0 : Fin 2).succAbove, CechCochains.strictMono_omit σ.2 0⟩)) =
        F.presheaf.map (homOfLE (inf_le_right : chartOpen L α i ⊓ chartOpen L α j ≤ _)).op (sf j) := by
      exact (presheaf_map_map F _ _ _).trans
        ((hcongr e0 (hle.trans (CechCochains.inter_le_omit (chartOpen L α) σ.1 0))
        (inf_le_right.trans (hinter j))).trans (presheaf_map_map F _ _ _).symm)
    have h4 : F.presheaf.map (homOfLE hle).op
        (CechCochains.restr (abSections F) (CechCochains.inter_le_omit (chartOpen L α) σ.1 1)
          (s ⟨σ.1 ∘ (1 : Fin 2).succAbove, CechCochains.strictMono_omit σ.2 1⟩)) =
        F.presheaf.map (homOfLE (inf_le_left : chartOpen L α i ⊓ chartOpen L α j ≤ _)).op (sf i) := by
      exact (presheaf_map_map F _ _ _).trans
        ((hcongr e1 (hle.trans (CechCochains.inter_le_omit (chartOpen L α) σ.1 1))
        (inf_le_left.trans (hinter i))).trans (presheaf_map_map F _ _ _).symm)
    have h5 := eq_of_map_alternating_eq_zero (F.presheaf.map (homOfLE hle).op).hom _ _
      (h2.trans (map_zero (F.presheaf.map (homOfLE hle).op).hom))
    exact h4.symm.trans (h5.symm.trans h3)
  have hcompat : TopCat.Presheaf.IsCompatible F.presheaf (chartOpen L α) sf := by
    intro i j
    change F.presheaf.map (homOfLE inf_le_left).op (sf i) = F.presheaf.map (homOfLE inf_le_right).op (sf j)
    rcases lt_trichotomy i j with h | rfl | h
    · exact hlt i j h
    · rfl
    · have h1 := (hlt j i h).symm
      have hle : chartOpen L α i ⊓ chartOpen L α j ≤ chartOpen L α j ⊓ chartOpen L α i := inf_comm _ _ |>.le
      have h2 := congrArg (F.presheaf.map (homOfLE hle).op) h1
      exact (presheaf_map_map F _ _ _).symm.trans (h2.trans (presheaf_map_map F _ _ _))
  obtain ⟨σ₀, hσ₀, -⟩ := TopCat.Sheaf.existsUnique_gluing' (F := ⟨F.presheaf, F.isSheaf⟩) (chartOpen L α) ⊤
    (fun i ↦ homOfLE le_top) (top_eq_iSup_chartOpen L α hcov).le sf hcompat
  have hσs : ∀ σ : CechCochains.OrdIndex (I := ULift.{u} (Fin r)) 0,
      s σ = F.presheaf.map (homOfLE le_top).op σ₀ := by
    intro σ
    have hσa : σ = a (σ.1 0) := Subtype.ext (funext fun k ↦ by fin_cases k; rfl)
    have hle : CechCochains.inter (X := TopCat.of X) (chartOpen L α) σ.1 ≤ chartOpen L α (σ.1 0) :=
      iInf_le _ 0
    have h1 := congrArg (F.presheaf.map (homOfLE hle).op) (hσ₀ (σ.1 0))
    refine Eq.trans ?_ (h1.symm.trans (presheaf_map_map F _ _ _))
    refine Eq.trans ?_ (presheaf_map_map F _ _ _).symm
    have hcongr : ∀ {b c : CechCochains.OrdIndex (I := ULift.{u} (Fin r)) 0} (hbc : b = c)
        (h2 : CechCochains.inter (X := TopCat.of X) (chartOpen L α) b.1 ≤
          CechCochains.inter (X := TopCat.of X) (chartOpen L α) c.1),
        s b = F.presheaf.map (homOfLE h2).op (s c) := by
      rintro b _ rfl h2
      have : (homOfLE h2).op = 𝟙 _ := Subsingleton.elim _ _
      rw [this, F.presheaf.map_id]
      rfl
    exact hcongr hσa (hle.trans (hinter _))
  refine ⟨?_, fun hsub ↦ ?_⟩
  · let t : twistSections F L 0 := (Stacks.SectionRingGeometric.schemeGlobalSectionsAddEquiv X F).symm σ₀
    have ht : ∀ V : X.Opens, unitSec t V = F.presheaf.map (homOfLE le_top).op σ₀ := fun V ↦
      (Stacks.SectionRingProjQuasicoherent.unitSec_eq_map_globalSection t V).trans (congrArg _
        ((Stacks.SectionRingGeometric.schemeGlobalSectionsAddEquiv X F).apply_symm_apply σ₀))
    refine ⟨(cechTermZeroEquiv (gen L α) (ModuleCat.of (sectionRing L) (twistModule F L))).symm
      (DirectSum.of (twistSections F L) 0 t), ?_⟩
    refine DirectSum.ext fun T ↦ ?_
    obtain ⟨σ, rfl⟩ := (ordIndexEquiv 0).surjective T
    refine (cechComponent_cechD_zero (gen L α) (ModuleCat.of (sectionRing L) (twistModule F L))
      (DirectSum.of (twistSections F L) 0 t) (ordIndexEquiv 0 σ)).trans ?_
    refine Eq.trans ?_ (cechComponent_ordCochainLift L hL F hd α 0 s σ).symm
    rw [hσs σ]
    refine ((congrArg (chartLift L hL F _ _ _) ?_).trans (chartLift_unitSec L hL F _ _ _ t)).symm
    rw [ht]
    exact presheaf_map_map F _ (inter_eq_nvOpen_prodSec L α σ).symm.le _
  · have h0 : s = 0 := by
      funext σ
      rw [hσs σ, Subsingleton.elim σ₀ 0, map_zero]
      rfl
    rw [h0, map_zero]

include hL hd in
/-- If `H^{p+1}(X, F) = 0`, the part of degree `0` of the Čech complex of `M = ⨁ Γ(X, F(m))` is exact at the place
`p + 2`. -/
theorem exists_cechD_eq_of_isZero_Hgroup (hcov : ⨆ i, nvOpen L (α i) = ⊤)
    (haff : ∀ (e : ℕ) (β : powSections L e), 0 < e → IsAffineOpen (nvOpen L β)) (p : ℕ)
    (h : IsZero (Hgroup X.ringCatSheaf ⊤ (p + 1) F))
    (z : Cech.cechTerm (gen L α) (twistModule F L) (p + 2))
    (hz : z ∈ Cech.gradedCechTerm (grading L) (moduleGrading F L) (gen L α) 0 (p + 2))
    (hdz : Cech.cechD (gen L α) (twistModule F L) (p + 2) z = 0) :
    ∃ w ∈ Cech.gradedCechTerm (grading L) (moduleGrading F L) (gen L α) 0 (p + 1),
      Cech.cechD (gen L α) (twistModule F L) (p + 1) w = z := by
  have hW := top_eq_iSup_chartOpen L α hcov
  have haffT : ∀ (q : ℕ) (τ : Fin (q + 1) → ULift.{u} (Fin r)), IsAffineOpen (⨅ k, chartOpen L α (τ k)) := by
    intro q τ
    rw [iInf_chartOpen_eq]
    exact haff _ _ (prodDeg_pos L hd α _ _)
  obtain ⟨s, rfl⟩ := (mem_range_ordCochainLift L hL F hd α (p + 1) z).2 hz
  have hs : CechCochains.ordD (chartOpen L α) (abSections F) (p + 1) s = 0 := by
    apply ordCochainLift_injective L hL F hd α (p + 2)
    rw [ordCochainLift_ordD, hdz, map_zero]
  let K := Stacks.Cohomology.CechSheaf.orderedModuleComplex ⊤ (chartOpen L α) hW F
  have hK : IsZero (K.homology (p + 1)) := (Stacks.LocalCohomology.isZero_forget₂_iff _).1
    (h.of_iso (Stacks.Algebraization.hgroupIsoOrderedCechHomology X (chartOpen L α) hW haffT F (p + 1)).symm)
  have hex : K.ExactAt (p + 1) := (HomologicalComplex.exactAt_iff_isZero_homology K (p + 1)).2 hK
  rw [K.exactAt_iff' p (p + 1) (p + 2) (by simp) (by simp), ShortComplex.moduleCat_exact_iff] at hex
  have hg : (K.sc' p (p + 1) (p + 2)).g =
      Stacks.Cohomology.CechSheaf.ordModuleDiff ⊤ (chartOpen L α) hW F (p + 1) :=
    Stacks.Cohomology.CechSheaf.orderedModuleComplex_d ⊤ (chartOpen L α) hW F (p + 1)
  have hf : (K.sc' p (p + 1) (p + 2)).f =
      Stacks.Cohomology.CechSheaf.ordModuleDiff ⊤ (chartOpen L α) hW F p :=
    Stacks.Cohomology.CechSheaf.orderedModuleComplex_d ⊤ (chartOpen L α) hW F p
  obtain ⟨t, ht⟩ := hex s (by rw [hg]; exact hs)
  rw [hf] at ht
  let t' : CechCochains.OrdCochain (X := TopCat.of X) (chartOpen L α) (abSections F) p := t
  have ht' : CechCochains.ordD (chartOpen L α) (abSections F) p t' = s := ht
  refine ⟨ordCochainLift L hL F hd α p t', (mem_range_ordCochainLift L hL F hd α p _).1 ⟨t', rfl⟩, ?_⟩
  rw [← ordCochainLift_ordD, ht']

end Monoidal

end SGA.SGA2.ExposeXII
