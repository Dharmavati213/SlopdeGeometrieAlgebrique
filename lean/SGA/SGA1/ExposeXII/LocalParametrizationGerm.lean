/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.Analytic.FiniteMapLift
import SGA.SGA1.ExposeXII.FiniteMapSheets
import SGA.SGA1.ExposeXII.PrimitiveElement

/-!
# A finite map is étale off a hypersurface

Let `q : Z(D') → Z(D)` be a finite map of local models, and `y₀` the only point over `x₀ = q(y₀)`. Suppose that the local ring of `Z(D')` at `y₀` is a
domain, that the local ring of `Z(D)` at `x₀` is an integrally closed domain, and that the map of local rings is injective. Then there is a function
`δ ≠ 0` on `Z(D)` near `x₀`, such that `q` is a local isomorphism at the points over which `δ` is not zero. One can also make a given function
`≠ 0` on `Z(D')` nonzero at these points (`exists_etale_off_hypersurface`).
-/

noncomputable section

open CategoryTheory Opposite TopologicalSpace AlgebraicGeometry Topology Filter AnalyticGeometry AnalyticGeometry.LocalModelData
  IsLocalRing Polynomial

namespace SGA.SGA1.ExposeXII.FiniteMapSheets

open LocallyRingedSpace

variable {n e : ℕ} {D' : LocalModelData ℂ (Fin n → ℂ)} {D : LocalModelData ℂ (Fin e → ℂ)} (Ψ : AnalyticMap D' D)

/-- The stalk map at a point, in terms of the local rings of the models. -/
lemma stalkIso_fiberHom (y : D'.zeroSet) (t : D.toLocallyRingedSpace.presheaf.stalk (Ψ.pointMap y)) :
    D'.stalkIso y (LocallyRingedSpace.fiberHom Ψ.toHom (Ψ.pointMap y) t ⟨y, rfl⟩) = Ψ.fiberMap y (D.stalkIso (Ψ.pointMap y) t) := by
  have h1 : LocallyRingedSpace.fiberHom Ψ.toHom (Ψ.pointMap y) t ⟨y, rfl⟩ = Ψ.toHom.stalkMap y t := by
    change (Ψ.toHom.stalkMap y).hom ((D.toLocallyRingedSpace.presheaf.stalkSpecializes (specializes_of_eq rfl)).hom t) = _
    rw [TopCat.Presheaf.stalkSpecializes_refl]
    rfl
  rw [h1]
  exact Ψ.stalkToFiber_stalkMap y t

lemma charZero_stalk (x : D.zeroSet) : CharZero (D.toLocallyRingedSpace.presheaf.stalk x) := by
  have hnt : Nontrivial (D.toLocallyRingedSpace.presheaf.stalk x) := inferInstance
  let f : ℂ →+* D.toLocallyRingedSpace.presheaf.stalk x := ((D.stalkIso x).symm : D.Fiber x →+* _).comp (D.constFiber x)
  exact charZero_of_injective_ringHom f.injective

/-- **A finite map is étale off a hypersurface**, near the only point of a fibre, if the local ring there is a domain. -/
theorem exists_etale_off_hypersurface (hfin : IsFiniteMap Ψ.toHom) {y₀ : D'.zeroSet}
    (hfib : ∀ y : D'.zeroSet, Ψ.pointMap y = Ψ.pointMap y₀ → y = y₀) [IsDomain (D'.Fiber y₀)]
    [IsDomain (D.toLocallyRingedSpace.presheaf.stalk (Ψ.pointMap y₀))]
    [IsIntegrallyClosed (D.toLocallyRingedSpace.presheaf.stalk (Ψ.pointMap y₀))] (hinj : Function.Injective (Ψ.fiberMap y₀))
    (G : D'.presheaf.obj (op ⊤)) (hG : G.1 ⟨y₀, trivial⟩ ≠ 0) :
    ∃ (W : Opens D.toLocallyRingedSpace) (hx₀ : Ψ.pointMap y₀ ∈ W) (δ : D.toLocallyRingedSpace.presheaf.obj (op W)),
      D.toLocallyRingedSpace.presheaf.germ W (Ψ.pointMap y₀) hx₀ δ ≠ 0 ∧
      ∀ (y : D'.zeroSet) (hy : Ψ.pointMap y ∈ W), value D (Ψ.pointMap y) hy δ ≠ 0 → D'.evalFiber y (G.1 ⟨y, trivial⟩) ≠ 0 ∧
        ∃ (N : Opens D'.toLocallyRingedSpace) (_ : y ∈ N),
          LocallyRingedSpace.IsOpenImmersion (D'.toLocallyRingedSpace.ofRestrict N.isOpenEmbedding ≫ Ψ.toHom) := by
  classical
  have hT2 : T2Space D'.toLocallyRingedSpace.toPresheafedSpace := inferInstanceAs (T2Space D'.zeroSet)
  let x₀ : D.zeroSet := Ψ.pointMap y₀
  let q := Ψ.toHom
  let A := D.toLocallyRingedSpace.presheaf.stalk x₀
  let B := ∀ y : q.base ⁻¹' {x₀}, D'.toLocallyRingedSpace.presheaf.stalk y.1
  let p₀ : q.base ⁻¹' {x₀} := ⟨y₀, rfl⟩
  have hp₀ (y : q.base ⁻¹' {x₀}) : y = p₀ := Subtype.ext (hfib y.1 y.2)
  have hcoh := isDirectImageCoherentAt_localModel (D₀ := D) hfin (isAnalyticSpaceOver_toHom Ψ) x₀
  have hclosed : IsClosedMap q.base := hfin.1.isClosedMap
  -- the fibre algebra is a finite extension of domains
  let ev : B →+* D'.Fiber y₀ := (D'.stalkIso y₀ : _ →+* _).comp (Pi.evalRingHom _ p₀)
  have hev : Function.Injective ev := by
    intro u v huv
    have h1 : u p₀ = v p₀ := (D'.stalkIso y₀).injective huv
    funext y
    obtain rfl := hp₀ y
    exact h1
  have hBd : IsDomain B := Function.Injective.isDomain ev hev
  let φ : A →+* B := LocallyRingedSpace.fiberHom q x₀
  have hφ : Function.Injective φ := by
    intro s t hst
    have h1 := congrArg ev hst
    have h2 (s : A) : ev (φ s) = Ψ.fiberMap y₀ (D.stalkIso x₀ s) := stalkIso_fiberHom Ψ y₀ s
    rw [h2, h2] at h1
    exact (D.stalkIso x₀).injective (hinj h1)
  let _ : Algebra A B := φ.toAlgebra
  have hfinite : Module.Finite A B := (isAnalyticSpaceOver_toHom Ψ).finite_fiberHom x₀ (hfin.2 x₀)
  have hfaith : FaithfulSMul A B := (faithfulSMul_iff_algebraMap_injective A B).mpr hφ
  have hchar : CharZero A := charZero_stalk x₀
  have hcharF : CharZero (FractionRing A) := charZero_of_injective_algebraMap (IsFractionRing.injective A (FractionRing A))
  obtain ⟨f, g, hg, hfg⟩ := exists_smul_mem_adjoin A B
  have hfI : IsIntegral A f := Algebra.IsIntegral.isIntegral f
  let p := minpoly A f
  have hp : p.Monic := minpoly.monic hfI
  -- the discriminant of the minimal polynomial
  have hres : p.resultant (derivative p) ≠ 0 := by
    obtain ⟨a, b, h, hh, hab⟩ := exists_bezout_minpoly A B f
    let K := FractionRing A
    have hsep : (p.map (algebraMap A K)).Separable := by
      refine ⟨C (algebraMap A K h)⁻¹ * a.map (algebraMap A K), C (algebraMap A K h)⁻¹ * b.map (algebraMap A K), ?_⟩
      have h1 := congrArg (Polynomial.map (algebraMap A K)) hab
      rw [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_mul, map_C, ← derivative_map] at h1
      have h2 : algebraMap A K h ≠ 0 := fun h0 ↦ hh ((IsFractionRing.injective A K) (by rw [h0, map_zero]))
      rw [mul_assoc, mul_assoc, ← mul_add]
      change C (algebraMap A K h)⁻¹ * (a.map (algebraMap A K) * p.map (algebraMap A K) + b.map (algebraMap A K) * derivative (p.map (algebraMap A K))) = 1
      rw [h1, ← C_mul, inv_mul_cancel₀ h2, C_1]
    have h3 : (p.map (algebraMap A K)).resultant (derivative (p.map (algebraMap A K))) ≠ 0 := by
      rw [Ne, resultant_eq_zero_iff, not_and, not_not]
      exact fun _ ↦ hsep
    intro h0
    refine h3 ?_
    rw [natDegree_derivative, hp.natDegree_map, derivative_map, resultant_map_map, ← natDegree_derivative, h0, map_zero]
  -- the norm of `G`
  let γ : B := fiberGerm q (W := ⊤) (x := x₀) trivial G
  have hγ : γ ≠ 0 := by
    intro h0
    refine hG ?_
    have h1 := congrArg ev h0
    rw [map_zero] at h1
    have h2 : ev γ = G.1 ⟨y₀, trivial⟩ := stalkIso_germ (D := D') _ y₀ _ G
    rw [← h2, h1]
  have hγI : IsIntegral A γ := Algebra.IsIntegral.isIntegral γ
  obtain ⟨N, γ', hN, hNγ⟩ : ∃ (N : A) (γ' : B), N ≠ 0 ∧ φ N = γ * γ' := by
    have h1 : minpoly A γ ≠ 0 := minpoly.ne_zero hγI
    refine ⟨-(minpoly A γ).coeff 0, aeval γ (minpoly A γ).divX, ?_, ?_⟩
    · rw [neg_ne_zero]
      intro h0
      have h2 : minpoly A γ = (minpoly A γ).divX * Polynomial.X := by
        conv_lhs => rw [← Polynomial.divX_mul_X_add (minpoly A γ), h0, C_0, add_zero]
      have h3 : aeval γ (minpoly A γ).divX = 0 := by
        have h4 : aeval γ (minpoly A γ) = 0 := minpoly.aeval A γ
        rw [h2, map_mul, aeval_X] at h4
        exact (mul_eq_zero.mp h4).resolve_right hγ
      have h5 := minpoly.isIntegrallyClosed_dvd hγI h3
      have h6 : (minpoly A γ).divX ≠ 0 := fun h7 ↦ h1 (by rw [h2, h7, zero_mul])
      have h7 := natDegree_le_of_dvd h5 h6
      rw [natDegree_divX_eq_natDegree_tsub_one] at h7
      have h8 := minpoly.natDegree_pos hγI
      omega
    · have h2 : aeval γ (minpoly A γ) = 0 := minpoly.aeval A γ
      rw [← Polynomial.divX_mul_X_add (minpoly A γ), map_add, map_mul, aeval_X, aeval_C] at h2
      have h3 : φ (-(minpoly A γ).coeff 0) = - algebraMap A B ((minpoly A γ).coeff 0) := map_neg φ _
      rw [h3, mul_comm]
      exact (eq_neg_of_add_eq_zero_left h2).symm
  -- sections near the point
  obtain ⟨W₁, -, hx₁, F, P, Δ, hPm, hPd, hPp, hF, hΔ, hroot⟩ := exists_lift hclosed hcoh (W := ⊤) (x₀ := x₀) trivial f p hp
    (by have h := minpoly.aeval A f; exact h) (g * N)
  obtain ⟨W₂, hW₂, hx₂, hsheets⟩ := exists_sheets Ψ hfin (x₀ := x₀) hx₁ F Δ P hPm hroot (fun u ↦ by
      obtain ⟨R, hR⟩ := (Algebra.adjoin_singleton_eq_range_aeval A f ▸ hfg u : g • u ∈ (aeval f).range)
      have hR' : aeval f (R %ₘ p) = g • u := by
        rw [← hR]
        exact aeval_modByMonic_eq_self_of_root (minpoly.aeval A f)
      have hdeg : (R %ₘ p).natDegree < P.natDegree := by
        rw [hPd]
        refine natDegree_modByMonic_lt R hp fun h1 ↦ ?_
        have h2 := minpoly.aeval A f
        rw [show minpoly A f = 1 from h1, map_one] at h2
        exact one_ne_zero h2
      refine ⟨fun k ↦ N * (R %ₘ p).coeff k, ?_⟩
      have h3 : LocallyRingedSpace.fiberHom q x₀ (D.toLocallyRingedSpace.presheaf.germ W₁ x₀ hx₁ Δ) * u = φ N * (g • u) := by
        rw [hΔ, map_mul, mul_comm (LocallyRingedSpace.fiberHom q x₀ g), mul_assoc]
        rfl
      rw [h3, ← hR', aeval_eq_sum_range' hdeg, Finset.sum_range, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [hF, map_mul, mul_assoc]
      rfl) (fun d hd ↦ by
      have h1 : aeval f (∑ k : Fin P.natDegree, C (d k) * Polynomial.X ^ (k : ℕ)) = 0 := by
        rw [map_sum, ← hd]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [map_mul, aeval_C, map_pow, aeval_X, hF]
        rfl
      have h2 := minpoly.isIntegrallyClosed_dvd hfI h1
      have hdeg : (∑ k : Fin P.natDegree, C (d k) * Polynomial.X ^ (k : ℕ)).degree < p.degree := by
        rw [degree_eq_natDegree hp.ne_zero, ← hPd]
        exact (degree_sum_le _ _).trans_lt ((Finset.sup_lt_iff (WithBot.bot_lt_coe _)).mpr fun i _ ↦
          (degree_C_mul_X_pow_le _ _).trans_lt (WithBot.coe_lt_coe.mpr i.2))
      have h3 : (∑ k : Fin P.natDegree, C (d k) * Polynomial.X ^ (k : ℕ)) = 0 := by
        by_contra h0
        exact absurd hdeg (not_lt.mpr (degree_le_of_dvd h2 h0))
      funext k
      have h4 := congrArg (fun Q : A[X] ↦ Q.coeff k) h3
      simp only [finsetSum_coeff, coeff_C_mul, coeff_X_pow, coeff_zero, mul_ite, mul_one, mul_zero] at h4
      rw [Finset.sum_eq_single k] at h4
      · simpa using h4
      · intro j _ hj
        exact ite_eq_right fun h ↦ hj (Fin.ext h.symm)
      · simp)
  -- the norm, near the point
  obtain ⟨W₃, hW₃, hx₃, Γ', hΓ'⟩ := exists_fiberGerm_eq hcoh hx₂ γ'
  obtain ⟨W₄, hW₄, hx₄, N₁, hN₁⟩ := D.toLocallyRingedSpace.presheaf.exists_le_germ_eq N hx₃
  let GW : D'.toLocallyRingedSpace.presheaf.obj (op ((Opens.map q.base).obj W₄)) :=
    D'.toLocallyRingedSpace.presheaf.map (homOfLE le_top).op G
  let Γ₄ : D'.toLocallyRingedSpace.presheaf.obj (op ((Opens.map q.base).obj W₄)) :=
    D'.toLocallyRingedSpace.presheaf.map ((Opens.map q.base).map (homOfLE hW₄)).op Γ'
  obtain ⟨W₅, hW₅, hx₅, hnorm⟩ := exists_le_forall_fiberGerm_eq hclosed hx₄ (q.c.app (op W₄) N₁) (GW * Γ₄) (by
    have h1 := fiberHom_germ q hx₄ N₁
    rw [← h1, hN₁, map_mul]
    have h2 : fiberGerm q hx₄ GW = γ := funext fun y ↦ D'.toLocallyRingedSpace.presheaf.germ_res_apply (homOfLE le_top) y.1 _ G
    have h3 : fiberGerm q hx₄ Γ₄ = γ' := (fiberGerm_map q hW₄ hx₄ Γ').trans hΓ'
    rw [h2, h3]
    exact hNγ)
  have h51 : W₅ ≤ W₁ := hW₅.trans (hW₄.trans (hW₃.trans hW₂))
  let r₁ (s : D.toLocallyRingedSpace.presheaf.obj (op W₁)) : D.toLocallyRingedSpace.presheaf.obj (op W₅) :=
    D.toLocallyRingedSpace.presheaf.map (homOfLE h51).op s
  let r₄ (s : D.toLocallyRingedSpace.presheaf.obj (op W₄)) : D.toLocallyRingedSpace.presheaf.obj (op W₅) :=
    D.toLocallyRingedSpace.presheaf.map (homOfLE hW₅).op s
  let δ : D.toLocallyRingedSpace.presheaf.obj (op W₅) := r₁ Δ * r₁ (P.resultant (derivative P)) * r₄ N₁
  have hv₁ (x : D.zeroSet) (hx : x ∈ W₅) (s) : value D (W := W₅) x hx (r₁ s) = value D (W := W₁) x (h51 hx) s := rfl
  have hv₄ (x : D.zeroSet) (hx : x ∈ W₅) (s) : value D (W := W₅) x hx (r₄ s) = value D (W := W₄) x (hW₅ hx) s := rfl
  refine ⟨W₅, hx₅, δ, ?_, fun y hy hδ ↦ ?_⟩
  · have h1 : D.toLocallyRingedSpace.presheaf.germ W₅ x₀ hx₅ (r₁ Δ) = g * N :=
      (D.toLocallyRingedSpace.presheaf.germ_res_apply (homOfLE h51) x₀ hx₅ Δ).trans hΔ
    have h2 : D.toLocallyRingedSpace.presheaf.germ W₅ x₀ hx₅ (r₁ (P.resultant (derivative P))) = p.resultant (derivative p) := by
      refine (D.toLocallyRingedSpace.presheaf.germ_res_apply (homOfLE h51) x₀ hx₅ _).trans ?_
      have h3 := resultant_map_map (f := P) (g := derivative P) (m := P.natDegree) (n := (derivative P).natDegree)
        (D.toLocallyRingedSpace.presheaf.germ W₁ x₀ hx₁).hom
      refine h3.symm.trans ?_
      rw [← derivative_map, hPp, hPd]
      congr 1
      have h4 : (derivative P).natDegree ≤ P.natDegree - 1 := natDegree_derivative_le P
      have h5 : (derivative p).natDegree ≤ (derivative P).natDegree := by
        rw [← hPp, derivative_map]
        exact natDegree_map_le
      have h6 : (derivative p).natDegree = p.natDegree - 1 := natDegree_derivative p
      rw [hPd] at h4
      omega
    have h3 : D.toLocallyRingedSpace.presheaf.germ W₅ x₀ hx₅ (r₄ N₁) = N :=
      (D.toLocallyRingedSpace.presheaf.germ_res_apply (homOfLE hW₅) x₀ hx₅ N₁).trans hN₁
    change D.toLocallyRingedSpace.presheaf.germ W₅ x₀ hx₅ (r₁ Δ * r₁ (P.resultant (derivative P)) * r₄ N₁) ≠ 0
    rw [map_mul, map_mul, h1, h2, h3]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero hg hN) hres) hN
  · have hδ' : value D (W := W₁) (Ψ.pointMap y) (h51 hy) Δ * value D (W := W₁) (Ψ.pointMap y) (h51 hy) (P.resultant (derivative P)) *
        value D (W := W₄) (Ψ.pointMap y) (hW₅ hy) N₁ ≠ 0 := by
      have h1 : value D (W := W₅) (Ψ.pointMap y) hy δ = value D (W := W₁) (Ψ.pointMap y) (h51 hy) Δ *
          value D (W := W₁) (Ψ.pointMap y) (h51 hy) (P.resultant (derivative P)) * value D (W := W₄) (Ψ.pointMap y) (hW₅ hy) N₁ := by
        change value D (W := W₅) (Ψ.pointMap y) hy (r₁ Δ * r₁ (P.resultant (derivative P)) * r₄ N₁) = _
        rw [map_mul, map_mul, hv₁, hv₁, hv₄]
      rwa [h1] at hδ
    refine ⟨?_, hsheets.2 y (hW₃ (hW₄ (hW₅ hy))) (left_ne_zero_of_mul (left_ne_zero_of_mul hδ')) (right_ne_zero_of_mul (left_ne_zero_of_mul hδ'))⟩
    intro h0
    refine right_ne_zero_of_mul hδ' ?_
    have h1 := congrFun (hnorm (Ψ.pointMap y) hy) ⟨y, rfl⟩
    have h2 := congrArg (fun z ↦ D'.evalFiber y (D'.stalkIso y z)) h1
    have h3 : D'.evalFiber y (D'.stalkIso y (fiberGerm q (hW₅ hy) (q.c.app (op W₄) N₁) ⟨y, rfl⟩)) =
        value D (W := W₄) (Ψ.pointMap y) (hW₅ hy) N₁ :=
      (congrArg (D'.evalFiber y) (stalkIso_germ (D := D') _ y _ _)).trans (value_pullback Ψ y (hW₅ hy) N₁)
    have h4 : D'.evalFiber y (D'.stalkIso y (fiberGerm q (hW₅ hy) (GW * Γ₄) ⟨y, rfl⟩)) =
        D'.evalFiber y (G.1 ⟨y, trivial⟩) * D'.evalFiber y (Γ₄.1 ⟨y, hW₅ hy⟩) :=
      (congrArg (D'.evalFiber y) (stalkIso_germ (D := D') _ y _ (GW * Γ₄))).trans (map_mul (D'.evalFiber y) _ _)
    rw [← h3]
    refine h2.trans (h4.trans ?_)
    rw [h0, zero_mul]

end SGA.SGA1.ExposeXII.FiniteMapSheets
