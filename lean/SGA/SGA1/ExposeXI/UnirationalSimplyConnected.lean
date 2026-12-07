/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeXI.UnirationalChartsExistence
import SGA.SGA1.ExposeXI.UnirationalDlogCocycle
import SGA.SGA1.ExposeXI.SerreUnirationalProjective
import SGA.Foundations.NormalizationFiniteDimension
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis

/-!
# Smooth projective unirational varieties are simply connected (XI.1.4)

SGA 1 XI.1.4 (Serre): a smooth projective unirational variety over an algebraically closed field of
characteristic `0` is simply connected. Serre's proof uses Hodge symmetry. The proof here is
algebraic.

* `subsingleton_H_of_isUnirational`: `H^q(X, 𝒪_X) = 0` for `q > 0`. The steps:
  1. `X` has homogeneous coordinates in its function field `F` (`exists_chartData`).
  2. `exists_linearForms_no_cocycles` gives linear forms `ℓ₀, …, ℓ_{n+1}`. The open sets `ℓ_s ≠ 0`
     are affine and cover `X`.
  3. If `H^q(X, 𝒪_X) ≠ 0`, Serre duality with Čech cocycles (`exists_cocycle_forall_eq_awCochain`)
     writes the cocycle `dlog(ℓ₁/ℓ₀) ∧ … ∧ dlog(ℓ_n/ℓ_{n-1})` as a product of a cocycle of functions
     of degree `q` and a cocycle of `n`-forms, up to a coboundary. This contradicts step 2.
* `serreUnirationalProjectiveStatement`: XI.1.4. Serre's argument with Euler characteristics
  (`isSimplyConnected_of_forall_subsingleton_H`) needs the vanishing for `X` and for its finite
  étale coverings, which are again smooth, projective and unirational.

Hodge symmetry, complex analysis and the passage from `ℂ` to other fields are not used.
-/

universe u

open CategoryTheory TopologicalSpace AlgebraicGeometry Opposite KaehlerDifferential Limits
open AlgebraicGeometry.Scheme.Hom (relativeDifferentialForms)
open AlgebraicGeometry.FunctionFieldCharts AlgebraicGeometry.CechDuality
open Stacks.Cohomology.CechSheaf (abSections)

namespace SGA.SGA1.ExposeXI

section Value

variable {X : Scheme.{u}} {I : Type u} (U : I → X.Opens) (F : X.Modules) {G : Type*}
  [AddCommGroup G]
  (val : ∀ {m : ℕ} (x : Fin (m + 1) → I), Γ(F, CechCochains.inter U x) →+ G)
  (hval : ∀ {m : ℕ} (x : Fin (m + 2) → I) (j : Fin (m + 2))
    (s : Γ(F, CechCochains.inter U (x ∘ j.succAbove))),
    val x (F.presheaf.map (homOfLE (CechCochains.inter_le_omit U x j)).op s) =
      val (x ∘ j.succAbove) s)

include hval in
/-- The values of a Čech differential. -/
lemma val_cechD {m : ℕ} (c : CechCochains.Cochain U (abSections F) m) (x : Fin (m + 2) → I) :
    val x (CechCochains.cechD U (abSections F) m c x) = cechAt (fun y ↦ val y (c y)) x := by
  have h1 : (CechCochains.cechD U (abSections F) m c x : Γ(F, CechCochains.inter U x)) =
      ∑ j : Fin (m + 2), (-1 : ℤ) ^ (j : ℕ) •
        (F.presheaf.map (homOfLE (CechCochains.inter_le_omit U x j)).op
          (c (x ∘ j.succAbove)) : Γ(F, CechCochains.inter U x)) := rfl
  rw [h1, map_sum, cechAt]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_zsmul]
  exact congrArg _ (hval x j (c (x ∘ j.succAbove)))

end Value

section FunctionField

variable {k : Type u} [Field k] {X : Scheme.{u}} [IsIntegral X] (f : X ⟶ Spec (.of k))
  {I : Type u} (U : I → X.Opens)
  (hη : ∀ {m : ℕ} (x : Fin (m + 1) → I), genericPoint X ∈ CechCochains.inter U x)
  (hUa : ∀ {m : ℕ} (x : Fin (m + 1) → I), IsAffineOpen (CechCochains.inter U x))

/-- The values in the function field of the sections of `Ωⁿ` over the intersections. -/
noncomputable def formValHom (n : ℕ) {m : ℕ} (x : Fin (m + 1) → I) :
    letI := (functionFieldMap f).toAlgebra
    Γ(relativeDifferentialForms f (n : ℤ), CechCochains.inter U x) →+
      ⋀[X.functionField]^n Ω[X.functionField⁄k] :=
  letI := (functionFieldMap f).toAlgebra
  AddMonoidHom.mk' (formVal f (hUa x) (hη x) n) (formVal_add f (hUa x) (hη x) n)

lemma formValHom_apply (n : ℕ) {m : ℕ} (x : Fin (m + 1) → I)
    (y : Γ(relativeDifferentialForms f (n : ℤ), CechCochains.inter U x)) :
    formValHom f U hη hUa n x y = formVal f (hUa x) (hη x) n y := by
  unfold formValHom
  exact congrFun (AddMonoidHom.mk'_apply _ _) y

/-- The values of the Čech differential of a cochain of forms. -/
lemma formVal_cechD (n : ℕ) {m : ℕ}
    (c : CechCochains.Cochain U (abSections (relativeDifferentialForms f (n : ℤ))) m)
    (x : Fin (m + 2) → I) :
    letI := (functionFieldMap f).toAlgebra
    formVal f (hUa x) (hη x) n
        (CechCochains.cechD U (abSections (relativeDifferentialForms f (n : ℤ))) m c x) =
      cechAt (fun y ↦ formVal f (hUa y) (hη y) n (c y)) x := by
  let _ := (functionFieldMap f).toAlgebra
  have h1 : (CechCochains.cechD U (abSections (relativeDifferentialForms f (n : ℤ))) m c x :
      Γ(relativeDifferentialForms f (n : ℤ), CechCochains.inter U x)) =
      ∑ j : Fin (m + 2), (-1 : ℤ) ^ (j : ℕ) •
        ((relativeDifferentialForms f (n : ℤ)).presheaf.map
          (homOfLE (CechCochains.inter_le_omit U x j)).op (c (x ∘ j.succAbove)) :
            Γ(relativeDifferentialForms f (n : ℤ), CechCochains.inter U x)) := rfl
  have h2 : formVal f (hUa x) (hη x) n
      (CechCochains.cechD U (abSections (relativeDifferentialForms f (n : ℤ))) m c x) =
      formValHom f U hη hUa n x (∑ j : Fin (m + 2), (-1 : ℤ) ^ (j : ℕ) •
        ((relativeDifferentialForms f (n : ℤ)).presheaf.map
          (homOfLE (CechCochains.inter_le_omit U x j)).op (c (x ∘ j.succAbove)) :
            Γ(relativeDifferentialForms f (n : ℤ), CechCochains.inter U x))) := by
    rw [← h1]
    exact (formValHom_apply f U hη hUa n x _).symm
  rw [h2, map_sum, cechAt]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_zsmul]
  refine congrArg ((-1 : ℤ) ^ (j : ℕ) • ·) ((formValHom_apply f U hη hUa n x _).trans ?_)
  exact (formVal_restrict f (hUa (x ∘ j.succAbove))
    (hη (x ∘ j.succAbove)) n (hUa x) (hη x) (CechCochains.inter_le_omit U x j)
      (c (x ∘ j.succAbove)))

/-- The values of the Čech differential of a cochain of functions. -/
lemma germ_cechD {m : ℕ} (c : CechCochains.Cochain U (abSections (unitMod X)) m)
    (x : Fin (m + 2) → I) :
    X.presheaf.germ (CechCochains.inter U x) (genericPoint X) (hη x)
        (CechCochains.cechD U (abSections (unitMod X)) m c x) =
      cechAt (fun y ↦ X.presheaf.germ (CechCochains.inter U y) (genericPoint X) (hη y) (c y)) x :=
  val_cechD U (unitMod X)
    (fun x ↦ (X.presheaf.germ (CechCochains.inter U x) (genericPoint X) (hη x)).hom.toAddMonoidHom)
    (fun x j s ↦ TopCat.Presheaf.germ_res_apply X.presheaf
      (homOfLE (CechCochains.inter_le_omit U x j)) (genericPoint X) (hη x) s) c x

/-- The value of a product of a form and a function. -/
lemma formVal_awCochain (n : ℕ) {r s : ℕ}
    (b : CechCochains.Cochain U (abSections (relativeDifferentialForms f (n : ℤ))) r)
    (a : CechCochains.Cochain U (abSections (unitMod X)) s) (x : Fin (r + s + 1) → I)
    (y : Fin (s + 1) → I) (hy : x ∘ Stacks.Cech.LinearCupProduct.backIdx r s (r + s) le_rfl = y)
    (z : Fin (r + 1) → I)
    (hz : x ∘ Stacks.Cech.LinearCupProduct.frontIdx r (r + s) (by omega) = z) :
    letI := (functionFieldMap f).toAlgebra
    formVal f (hUa x) (hη x) n (awCochain U (relativeDifferentialForms f (n : ℤ)) b a x) =
      X.presheaf.germ (CechCochains.inter U y) (genericPoint X) (hη y) (a y) •
        formVal f (hUa z) (hη z) n (b z) := by
  let _ := (functionFieldMap f).toAlgebra
  subst hy hz
  have hby : CechCochains.inter U x ≤ CechCochains.inter U
      (x ∘ Stacks.Cech.LinearCupProduct.backIdx r s (r + s) le_rfl) :=
    Stacks.Cech.Hypercohomology.cechInter_le_reindex U x _
  have hbz : CechCochains.inter U x ≤ CechCochains.inter U
      (x ∘ Stacks.Cech.LinearCupProduct.frontIdx r (r + s) (by omega)) :=
    Stacks.Cech.Hypercohomology.cechInter_le_reindex U x _
  have h1 : (awCochain U (relativeDifferentialForms f (n : ℤ)) b a x :
      Γ(relativeDifferentialForms f (n : ℤ), CechCochains.inter U x)) =
      (X.presheaf.map (homOfLE hby).op (show Γ(X, _) from a
        (x ∘ Stacks.Cech.LinearCupProduct.backIdx r s (r + s) le_rfl)) :
          Γ(X, CechCochains.inter U x)) •
      ((relativeDifferentialForms f (n : ℤ)).presheaf.map (homOfLE hbz).op (b
        (x ∘ Stacks.Cech.LinearCupProduct.frontIdx r (r + s) (by omega)))) := rfl
  rw [h1, formVal_smul, TopCat.Presheaf.germ_res_apply]
  exact congrArg (_ • ·) (formVal_restrict f (hUa _) (hη _) n (hUa x) (hη x) hbz (b _))

end FunctionField

lemma cechAt_zsmul {G : Type*} [AddCommGroup G] {m : ℕ} {T : Type*} (z : ℤ) (g : (Fin m → T) → G)
    (y : Fin (m + 1) → T) : cechAt (fun x ↦ z • g x) y = z • cechAt g y := by
  rw [cechAt, cechAt, Finset.smul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ smul_comm _ _ _

/-- A unirational function field of transcendence degree `n` lies in `k(w₁, …, w_n)`. -/
lemma exists_algHom_ratN {k : Type u} [Field k] {F : Type u} [Field F] [Algebra k F]
    [Algebra.EssFiniteType k F] (h : IsUnirational k F) :
    ∃ (n : ℕ) (φ : F →ₐ[k] RatN k n),
      (letI := φ.toRingHom.toAlgebra; Algebra.IsAlgebraic F (RatN k n)) ∧
      Algebra.trdeg k F = n := by
  obtain ⟨σ, _, ι, hfin⟩ := exists_algHom_fractionRing_of_isUnirational h
  let _ := Fintype.ofFinite σ
  let e : σ ≃ ULift.{u} (Fin (Fintype.card σ)) := (Fintype.equivFin σ).trans Equiv.ulift.symm
  let E : FractionRing (MvPolynomial σ k) ≃ₐ[k] RatN k (Fintype.card σ) :=
    IsFractionRing.algEquivOfAlgEquiv (MvPolynomial.renameEquiv k e)
  let φ : F →ₐ[k] RatN k (Fintype.card σ) := (E : _ →ₐ[k] _).comp ι
  have halg : letI := φ.toRingHom.toAlgebra; Algebra.IsAlgebraic F (RatN k (Fintype.card σ)) := by
    let _ := ι.toRingHom.toAlgebra
    let _ := φ.toRingHom.toAlgebra
    let E' : FractionRing (MvPolynomial σ k) ≃ₐ[F] RatN k (Fintype.card σ) :=
      { E with commutes' := fun _ ↦ rfl }
    have : Algebra.IsAlgebraic F (FractionRing (MvPolynomial σ k)) := inferInstance
    exact E'.isAlgebraic
  refine ⟨Fintype.card σ, φ, halg, ?_⟩
  let _ := φ.toRingHom.toAlgebra
  have : IsScalarTower k F (RatN k (Fintype.card σ)) :=
    IsScalarTower.of_algebraMap_eq fun c ↦ (φ.commutes c).symm
  have h1 := trdeg_add_eq k F (A := RatN k (Fintype.card σ))
  have h2 := trdeg_add_eq k (PolN k (Fintype.card σ)) (A := RatN k (Fintype.card σ))
  have : Algebra.IsAlgebraic (PolN k (Fintype.card σ)) (RatN k (Fintype.card σ)) :=
    IsLocalization.isAlgebraic _ (nonZeroDivisors (PolN k (Fintype.card σ)))
  rw [trdeg_eq_zero (R := F), add_zero] at h1
  rw [trdeg_eq_zero (R := PolN k (Fintype.card σ)), add_zero] at h2
  rw [h1, ← h2, MvPolynomial.trdeg_of_isDomain]
  simp

open CechCochains (inter) in
/-- The contradiction: cohomology of `𝒪_X` in degree `q + 1` gives Čech cocycles that do not
exist. -/
theorem subsingleton_hypercohomology_of_isUnirational {k : Type u} [Field k] [IsAlgClosed k]
    [CharZero k] {X : Scheme.{u}} [IsIntegral X] (f : X ⟶ Spec (.of k)) [IsProper f]
    [IsQuasiProjectiveMorphism f] [Smooth f]
    (h : letI := (functionFieldMap f).toAlgebra; IsUnirational k X.functionField) (q : ℕ) :
    Subsingleton (Stacks.Cech.Hypercohomology.hypercohomology X.sheaf
      (Stacks.Cech.Hypercohomology.singlePlus X.sheaf (unitMod X) 0) ((q + 1 : ℕ) : ℤ)) := by
  let _ := (functionFieldMap f).toAlgebra
  have : Algebra.EssFiniteType k X.functionField := essFiniteType_functionFieldMap f
  obtain ⟨n, φ, halg, htr⟩ := exists_algHom_ratN h
  have hdim : topologicalKrullDim X = (n : WithBot ℕ∞) := by
    rw [topologicalKrullDim_eq_trdeg_functionField f rfl, htr]
    simp
  rcases lt_or_ge n (q + 1) with hlt | hge
  · exact subsingleton_of_lt f n hdim (q + 1) hlt
  by_contra hne
  obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le' hge
  obtain ⟨ι, J, _, Λ, e, V, hch⟩ := exists_chartData f
  obtain ⟨j₀, -⟩ := hch.cover (genericPoint X)
  obtain ⟨C, hC, hcov, hno⟩ := exists_linearForms_no_cocycles (by omega) φ halg htr
    ⟨e j₀, hch.ne_zero j₀⟩ hch.adjoin_div_eq_top
  have hcenter : ∀ O : ValuationSubring X.functionField,
      (∀ c : k, algebraMap k X.functionField c ∈ O) → ∃ x : X, localRingAt x ≤ O.toSubring := by
    intro O hO
    obtain ⟨x, hx⟩ := exists_germ_mem_of_valuationSubring f O hO
    refine ⟨x, ?_⟩
    rintro _ ⟨a, rfl⟩
    exact hx a
  -- the covering
  let U (i : ULift.{u} (Fin (n + 2))) : X.Opens := hch.chartOpen (hC i.down)
  let ℓ (i : ULift.{u} (Fin (n + 2))) : X.functionField := linComb Λ (C i.down)
  have hU : ⊤ = ⨆ i, U i := by
    refine (eq_top_iff.2 fun x _ ↦ ?_).symm
    obtain ⟨s, hs⟩ := hch.exists_mem_chartOpen hC hcov x
    exact Opens.mem_iSup.2 ⟨⟨s⟩, hs⟩
  have hUa (i) : IsAffineOpen (U i) := hch.isAffineOpen_chartOpen (hC i.down) hcenter
  have : IsAffineHom (pullback.diagonal (terminal.from X)) :=
    CohomologyAux.isAffineHom_diagonal_of_isSeparated f
  have hinter {m : ℕ} (x : Fin (m + 1) → ULift.{u} (Fin (n + 2))) : IsAffineOpen (inter U x) :=
    IsAffineOpen.iInf fun l ↦ hUa (x l)
  have hmem {m : ℕ} (x : Fin (m + 1) → ULift.{u} (Fin (n + 2))) (y : X) :
      y ∈ inter U x ↔ ∀ l, y ∈ U (x l) := by
    rw [inter, ← SetLike.mem_coe, Opens.coe_iInf]
    exact Set.mem_iInter
  have hη {m : ℕ} (x : Fin (m + 1) → ULift.{u} (Fin (n + 2))) : genericPoint X ∈ inter U x :=
    (hmem x _).2 fun l ↦ hch.genericPoint_mem_chartOpen (hC (x l).down)
  have hquot (a b) (y : X) (hy : y ∈ U b) : ℓ a / ℓ b ∈ localRingAt y := hch.linComb_div_mem hy _
  have hk : Function.Surjective (Stacks.Duality.globalRingHom f) := by
    have := ExposeX.isIso_app_of_isProper f ⊤
    have : IsIso ((Scheme.ΓSpecIso (.of k)).inv ≫ f.appTop) :=
      inferInstanceAs (IsIso ((Scheme.ΓSpecIso (.of k)).inv ≫ f.app ⊤))
    exact (ConcreteCategory.bijective_of_isIso ((Scheme.ΓSpecIso (.of k)).inv ≫ f.appTop)).2
  subst hr
  obtain ⟨b, hb, hdual⟩ := exists_cocycle_forall_eq_awCochain f hdim hk hne U hU hUa
  obtain ⟨c, hc, hcval⟩ := exists_dlog_cocycle f U ℓ (fun i ↦ hC i.down) hquot hη hinter
    (r + (q + 1))
  obtain ⟨a, ha, γ, hγ⟩ := hdual c hc
  -- the values in the function field
  let up {m : ℕ} (z : Fin m → Fin (r + (q + 1) + 2)) :
    Fin m → ULift.{u} (Fin (r + (q + 1) + 2)) := fun l ↦ ⟨z l⟩
  have hring {m : ℕ} (x : Fin (m + 1) → Fin (r + (q + 1) + 2))
      (s : Γ(X, inter U (up (x ∘ Fin.rev)))) :
      X.presheaf.germ _ (genericPoint X) (hη (up (x ∘ Fin.rev))) s ∈
        chartRing Λ C (Finset.univ.image x) :=
    (hch.mem_chartRing_iff hcenter hC x).2 fun y hy ↦
      germ_mem_localRingAt ((hmem _ _).2 fun l ↦ hy l.rev) _ s
  let α (y : Fin (q + 2) → Fin (r + (q + 1) + 2)) : X.functionField :=
    X.presheaf.germ _ (genericPoint X) (hη (up (y ∘ Fin.rev))) (a (up (y ∘ Fin.rev)))
  let β (y : Fin (r + 1) → Fin (r + (q + 1) + 2)) :
      ⋀[X.functionField]^(r + (q + 1)) Ω[X.functionField⁄k] :=
    formVal f (hinter _) (hη (up (y ∘ Fin.rev))) (r + (q + 1)) (b (up (y ∘ Fin.rev)))
  let g (y : Fin (r + q + 1) → Fin (r + (q + 1) + 2)) :
      ⋀[X.functionField]^(r + (q + 1)) Ω[X.functionField⁄k] :=
    formVal f (hinter _) (hη (up y)) (r + (q + 1)) (γ (up y))
  let γ' (y : Fin (r + q + 1) → Fin (r + (q + 1) + 2)) :
      ⋀[X.functionField]^(r + (q + 1)) Ω[X.functionField⁄k] :=
    (-1 : ℤ) ^ (r + q + 1) • g (y ∘ Fin.rev)
  have hα (x) : α x ∈ chartRing Λ C (Finset.univ.image x) := hring x _
  have hβ (x) : β x ∈ regForms k (r + (q + 1)) (chartRing Λ C (Finset.univ.image x)) :=
    formVal_mem_regForms f (hinter _) (hη _) _ _ (hring x) _
  have hγ' (x) : γ' x ∈ regForms k (r + (q + 1)) (chartRing Λ C (Finset.univ.image x)) :=
    zsmul_mem (formVal_mem_regForms f (hinter _) (hη _) _ _ (hring x) _) _
  -- the differentials
  have hupα (w : Fin (q + 3) → Fin (r + (q + 1) + 2)) :
      cechAt (fun z : Fin (q + 2) → Fin (r + (q + 1) + 2) ↦
        X.presheaf.germ _ (genericPoint X) (hη (up z)) (a (up z))) w = 0 := by
    have h1 := germ_cechD U hη a (up w)
    rw [ha] at h1
    exact h1.symm.trans (map_zero _)
  have hupβ (w : Fin (r + 2) → Fin (r + (q + 1) + 2)) :
      cechAt (fun z : Fin (r + 1) → Fin (r + (q + 1) + 2) ↦
        formVal f (hinter _) (hη (up z)) (r + (q + 1)) (b (up z))) w = 0 := by
    have h1 := formVal_cechD f U hη hinter (r + (q + 1)) b (up w)
    rw [hb] at h1
    exact h1.symm.trans (formVal_zero f _ _ _)
  have hdα (x) : cechAt α x = 0 :=
    (cechAt_comp_rev (fun z : Fin (q + 2) → Fin (r + (q + 1) + 2) ↦
      X.presheaf.germ _ (genericPoint X) (hη (up z)) (a (up z))) x).trans
        (by rw [hupα, smul_zero])
  have hdβ (x) : cechAt β x = 0 :=
    (cechAt_comp_rev (fun z : Fin (r + 1) → Fin (r + (q + 1) + 2) ↦
      formVal f (hinter _) (hη (up z)) (r + (q + 1)) (b (up z))) x).trans
        (by rw [hupβ, smul_zero])
  refine hno q r (Nat.add_comm r (q + 1)) α β γ' hα hdα hβ hdβ hγ' ?_
  -- the relation
  let x₀ (i : Fin (r + (q + 1) + 1)) : Fin (r + (q + 1) + 2) := finIdx (r + (q + 1)) i
  have hrel := congrArg (formVal f (hinter _) (hη (up (x₀ ∘ Fin.rev))) (r + (q + 1)))
    (congrFun hγ (up (x₀ ∘ Fin.rev)))
  have hleft := hcval (up (x₀ ∘ Fin.rev))
  have hdlog : dlogForm (k := k) (fun i ↦ ℓ (up (x₀ ∘ Fin.rev) i.rev)) =
      dlogForm (k := k) (linForms Λ C) := by
    congr 1
    funext i
    change linComb Λ (C (x₀ i.rev.rev)) = linComb Λ (C i.castSucc)
    congr 2
    apply Fin.ext
    rw [Fin.rev_rev, val_finIdx (by omega)]
    rfl
  have hγ'val : cechAt γ' x₀ =
      formVal f (hinter _) (hη (up (x₀ ∘ Fin.rev))) (r + (q + 1)) (CechCochains.cechD U
        (abSections (relativeDifferentialForms f ((r + (q + 1) : ℕ) : ℤ))) (r + q) γ
          (up (x₀ ∘ Fin.rev))) := by
    have h1 : cechAt γ' x₀ = (-1 : ℤ) ^ (r + q + 1) • cechAt (fun z ↦ g (z ∘ Fin.rev)) x₀ :=
      cechAt_zsmul _ _ _
    have h2 := cechAt_comp_rev g x₀
    rw [h1, h2, smul_smul, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_smul]
    exact (formVal_cechD f U hη hinter (r + (q + 1)) γ (up (x₀ ∘ Fin.rev))).symm
  have haw := formVal_awCochain f U hη hinter (r + (q + 1)) b a (up (x₀ ∘ Fin.rev))
    (up ((fun i : Fin (q + 2) ↦ finIdx (r + (q + 1)) i) ∘ Fin.rev)) (by
      funext l
      have hl := l.2
      refine congrArg ULift.up (congrArg (finIdx (r + (q + 1))) ?_)
      rw [Fin.val_rev, Fin.val_rev]
      change r + (q + 1) + 1 - (r + l + 1) = q + 2 - (l + 1)
      omega)
    (up ((fun i : Fin (r + 1) ↦ finIdx (r + (q + 1)) (q + 1 + i)) ∘ Fin.rev)) (by
      funext l
      have hl := l.2
      refine congrArg ULift.up (congrArg (finIdx (r + (q + 1))) ?_)
      rw [Fin.val_rev, Fin.val_rev]
      change r + (q + 1) + 1 - (l + 1) = q + 1 + (r + 1 - (l + 1))
      omega)
  have hsplit : formVal f (hinter _) (hη (up (x₀ ∘ Fin.rev))) (r + (q + 1))
      (c (up (x₀ ∘ Fin.rev))) = _ := hrel.trans (formVal_add f _ _ _ _ _)
  rw [hleft, hdlog, haw] at hsplit
  exact hsplit.trans (congrArg (_ + ·) hγ'val.symm)

/-- **Serre's vanishing theorem**: a smooth projective unirational variety over an algebraically
closed field of characteristic `0` has `H^q(X, 𝒪_X) = 0` for `q > 0`. -/
theorem subsingleton_H_of_isUnirational {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    {X : Scheme.{u}} [IsIntegral X] (f : X ⟶ Spec (.of k)) [IsProper f]
    [IsQuasiProjectiveMorphism f] [Smooth f]
    (h : letI := (functionFieldMap f).toAlgebra; IsUnirational k X.functionField) (q : ℕ) :
    Subsingleton ((CohomologyAux.unitModule X).H (q + 1)) :=
  (subsingleton_hypercohomology_iff (unitMod X) (q + 1)).1
    (subsingleton_hypercohomology_of_isUnirational f h q)

/-- **XI.1.4 (Serre)**, as stated in SGA: a smooth projective unirational variety over an
algebraically closed field of characteristic `0` is simply connected. "Projective" is written as
proper and quasi-projective (a relatively ample line bundle), which includes the closed subschemes
of a projective space. "Variety" is written as integral scheme. No other difference from SGA. -/
theorem serreUnirationalProjectiveStatement : SerreUnirationalProjectiveStatement.{u} := by
  intro k _ _ _ X _ f _ _ _ h
  refine isSimplyConnected_of_forall_subsingleton_H f fun Y π _ _ _ q ↦ ?_
  have : IsQuasiProjectiveMorphism (π ≫ f) := IsQuasiProjectiveMorphism.comp_of_isAffineHom π f
  exact subsingleton_H_of_isUnirational (π ≫ f) (isUnirational_of_isFinite_of_etale f π h) q

end SGA.SGA1.ExposeXI
