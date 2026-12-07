/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.CommAlg.HopfIrreducible
import SGA.SGA3.ExposeXIX.NormalSubgroupRadical

/-!
# SGA 3, Exposé XIX, 1.9: reductive groups and extensions of the field

Let `k ⊆ K` be algebraically closed fields.

* `exists_invariant_vector`: a representation of a unipotent group, given by a matrix, has an invariant vector.
* `IsReductiveGroup.counit_eq_of_extension`: 1.9, for the algebras of functions. If `G` is reductive, every integral normal unipotent subgroup of `G_K` is trivial.
* `IsReductiveGroup.baseChange`: 1.9. If `G` is reductive, so is `G_K`.

The proof. A simple representation of `G` stays simple over `K`. A normal unipotent subgroup of `G_K` acts trivially on it. The subgroup of `G` of the points that act trivially on all
simple representations is normal and unipotent, so it is finite. So the functions of `G` take finitely many values on the subgroup of `G_K`, and they are constant.
-/

set_option backward.isDefEq.respectTransparency.types false

universe u

open CategoryTheory Limits Opposite AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory TensorProduct Matrix
open MonObj SGA.SGA3.ExposeVIII SGA.SGA3.ExposeIX GroupScheme HopfNormal HopfRadical
open SGA.SGA3.ExposeVIA (grpHom baseChangeSpecGrp)
open SGA.SGA3.ExposeXVII (finiteType_of_iso isIso_left_of_grpIso)
open SGA.SGA3.ExposeXII (isDomain_of_specGrp_iso)

namespace SGA.SGA3.ExposeXIX

section Vector

variable {K : Type u} [Field K] {D : Type u} [CommRing D] [HopfAlgebra K D]

/-- A representation of a unipotent group, given by a matrix `d`, has a nonzero vector that is invariant under all points with values in the field. -/
lemma exists_invariant_vector (hD : HopfUnipotent.IsCounipotent K D) {m : Type} [Fintype m] [DecidableEq m] [Nonempty m] {d : Matrix m m D} (hd : IsRep (k := K) d) :
    ∃ v : m → K, v ≠ 0 ∧ ∀ q : Pt K D K, evalMat d q *ᵥ v = v := by
  classical
  let V := m → K
  let e : Module.Basis m K V := Pi.basisFun K m
  let ρ : V →ₗ[K] V ⊗[K] D := e.constr K fun j ↦ ∑ i, e i ⊗ₜ[K] d i j
  have hρe (j : m) : ρ (e j) = ∑ i, e i ⊗ₜ[K] d i j := e.constr_basis K _ j
  have hρ (v : V) : TensorProduct.assoc K V D D (ρ.rTensor D (ρ v)) = (Coalgebra.comul (R := K) (A := D)).lTensor V (ρ v) := by
    have h1 : (TensorProduct.assoc K V D D).toLinearMap ∘ₗ ρ.rTensor D ∘ₗ ρ = (Coalgebra.comul (R := K) (A := D)).lTensor V ∘ₗ ρ := e.ext fun j ↦ by
      rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply, hρe, map_sum, map_sum, map_sum]
      simp only [LinearMap.rTensor_tmul, LinearMap.lTensor_tmul, hρe, hd.comul, TensorProduct.sum_tmul, TensorProduct.tmul_sum, map_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun l _ ↦ TensorProduct.assoc_tmul _ _ _
    exact LinearMap.congr_fun h1 v
  have hρε (v : V) : TensorProduct.rid K V ((Coalgebra.counit (R := K) (A := D)).lTensor V (ρ v)) = v := by
    have h1 : (TensorProduct.rid K V).toLinearMap ∘ₗ (Coalgebra.counit (R := K) (A := D)).lTensor V ∘ₗ ρ = LinearMap.id := e.ext fun j ↦ by
      rw [LinearMap.comp_apply, LinearMap.comp_apply, hρe, map_sum, map_sum, Finset.sum_eq_single_of_mem j (Finset.mem_univ j) fun i _ hi ↦ ?_]
      · rw [LinearMap.lTensor_tmul, hd.counit, ite_eq_left rfl]
        change TensorProduct.rid K V (e j ⊗ₜ[K] (1 : K)) = e j
        rw [TensorProduct.rid_tmul, one_smul]
      · rw [LinearMap.lTensor_tmul, hd.counit, ite_eq_right hi, TensorProduct.tmul_zero, map_zero]
    exact LinearMap.congr_fun h1 v
  have hnt : Nontrivial V := inferInstance
  obtain ⟨v, hv0, hv⟩ := HopfUnipotent.exists_invariant hD ρ hρ hρε
  refine ⟨v, hv0, fun q ↦ ?_⟩
  -- apply the point to the coaction
  let θ : V ⊗[K] D →ₗ[K] V := (TensorProduct.rid K V).toLinearMap ∘ₗ q.ofConv.toLinearMap.lTensor V
  have h1 : θ ∘ₗ ρ = mulVecLin (evalMat d q) := e.ext fun j ↦ by
    rw [LinearMap.comp_apply, hρe, map_sum, mulVecLin_apply]
    funext i
    rw [Finset.sum_apply]
    have h2 (l : m) : θ (e l ⊗ₜ[K] d l j) = q (d l j) • e l := by
      change TensorProduct.rid K V (q.ofConv.toLinearMap.lTensor V (e l ⊗ₜ[K] d l j)) = _
      rw [LinearMap.lTensor_tmul, TensorProduct.rid_tmul]
      rfl
    have h3 (l : m) : e l = Pi.single l 1 := Pi.basisFun_apply K m l
    have h4 (l : m) : θ (e l ⊗ₜ[K] d l j) i = evalMat d q l j * (Pi.single l 1 : m → K) i := by
      rw [h2, h3 l]
      rfl
    rw [Finset.sum_congr rfl fun l _ ↦ h4 l, h3 j, mulVec_single_one, Finset.sum_eq_single i]
    · rw [Pi.single_eq_same, _root_.mul_one]
      rfl
    · intro l _ hl
      rw [Pi.single_eq_of_ne (Ne.symm hl), mul_zero]
    · exact fun h ↦ (h (Finset.mem_univ i)).elim
  have h2 := LinearMap.congr_fun h1 v
  rw [LinearMap.comp_apply, hv, mulVecLin_apply] at h2
  rw [← h2]
  change TensorProduct.rid K V (q.ofConv.toLinearMap.lTensor V (v ⊗ₜ[K] 1)) = v
  rw [LinearMap.lTensor_tmul, TensorProduct.rid_tmul]
  have h3 : q.ofConv.toLinearMap (1 : D) = 1 := map_one q.ofConv
  rw [h3, one_smul]

/-- A torus of unipotent matrices is trivial. -/
lemma torus_eq_one_of_isNilpotent {n : Type} [Fintype n] [DecidableEq n] {r : ℕ} {τ : (Fin r → Kˣ) →* GL n K} (hτ : IsTorusHom τ) {t : Fin r → Kˣ}
    (h : IsNilpotent ((τ t : Matrix n n K) - 1)) : τ t = 1 := by
  obtain ⟨b, χ, hb⟩ := hτ
  obtain ⟨e, he⟩ := h
  have hpw (e : ℕ) (i : n) : ((τ t : Matrix n n K) - 1) ^ e *ᵥ b i = ((torusWeight t (χ i) : K) - 1) ^ e • b i := by
    induction e with
    | zero => rw [pow_zero, pow_zero, one_mulVec, one_smul]
    | succ e ih => rw [pow_succ', ← mulVec_mulVec, ih, mulVec_smul, sub_mulVec, hb, one_mulVec, pow_succ, mul_smul, sub_smul _ _ (b i), one_smul]
  refine Units.ext ?_
  have h3 : mulVecLin (τ t : Matrix n n K) = mulVecLin ((1 : GL n K) : Matrix n n K) := b.ext fun i ↦ by
    have h4 := hpw e i
    rw [he, zero_mulVec] at h4
    have h5 := (smul_eq_zero.mp h4.symm).resolve_right (b.ne_zero i)
    rw [mulVecLin_apply, mulVecLin_apply, hb, Units.val_one, one_mulVec, sub_eq_zero.mp (eq_zero_of_pow_eq_zero h5), one_smul]
  exact Matrix.mulVec_injective (funext fun v ↦ LinearMap.congr_fun h3 v)

end Vector

section Extension

variable {k : Type u} [Field k] [IsAlgClosed k] {G : Grp (Over (Spec (.of k)))} {C : Type u} [CommRing C] [HopfAlgebra k C]

/-- The points that act trivially on all simple representations. -/
def trivialOnSimple (k : Type u) [Field k] (C : Type u) [CommRing C] [HopfAlgebra k C] : Subgroup (Pt k C k) where
  carrier := {p | ∀ (m : Type) [Fintype m] [DecidableEq m] (e : Matrix m m C), IsRep (k := k) e → IsSimpleRep k e → evalMat e p = 1}
  mul_mem' hp hq m _ _ e he hs := by rw [he.evalMat_mul, hp m e he hs, hq m e he hs, _root_.mul_one]
  one_mem' _ _ _ _ he _ := he.evalMat_one
  inv_mem' {p} hp m _ _ e he hs := by
    have h1 := he.evalMat_mul p⁻¹ p
    rw [inv_mul_cancel, he.evalMat_one, hp m e he hs, _root_.mul_one] at h1
    exact h1.symm

omit [IsAlgClosed k] in
lemma conj_mem_trivialOnSimple (g : Pt k C k) {p : Pt k C k} (hp : p ∈ trivialOnSimple k C) : g * p * g⁻¹ ∈ trivialOnSimple k C := fun m _ _ e he hs ↦ by
  rw [he.evalMat_mul, he.evalMat_mul, hp m e he hs, _root_.mul_one, ← he.evalMat_mul, mul_inv_cancel, he.evalMat_one]

/-- The functions on the subgroup of a reductive group, which acts trivially on all simple representations, are algebraic over the field. -/
lemma IsReductiveGroup.exists_monic (hG : IsReductiveGroup G) (eG : G ≅ specGrp k C) (c : C) :
    ∃ f : Polynomial k, f.Monic ∧ ∀ p ∈ trivialOnSimple k C, p (Polynomial.aeval c f) = 0 := by
  have h2 := hG.smooth
  have h3 := hG.connectedSpace
  have hft : Algebra.FiniteType k C := finiteType_of_iso eG
  have hdom : IsDomain C := isDomain_of_specGrp_iso eG
  obtain ⟨W, _, _, σ, hσ, hker, hlift, hsep⟩ := HopfRadical.exists_closure (trivialOnSimple k C)
  have hσn : HopfNormal.IsNormal σ := HopfRadical.isNormal_closure hσ hker hsep fun g p hp ↦ conj_mem_trivialOnSimple g hp
  have hftW : Algebra.FiniteType k W := Algebra.FiniteType.of_surjective (σ : C →ₐ[k] W) hσ
  -- points of `W` act trivially on simple representations
  have hW (q : Pt k W k) : res σ q ∈ trivialOnSimple k C := fun m _ _ e he hs ↦ by
    ext i j
    have h4 : σ (e i j - algebraMap k C ((1 : Matrix m m k) i j)) = 0 := (hker _).mpr fun p hp ↦ by
      have h5 := congrFun (congrFun (hp m e he hs) i) j
      change p.ofConv (e i j - algebraMap k C ((1 : Matrix m m k) i j)) = 0
      rw [map_sub, AlgHom.commutes, sub_eq_zero]
      exact h5
    rw [map_sub, sub_eq_zero, AlgHomClass.commutes] at h4
    rw [evalMat_apply, res_apply, h4]
    exact q.ofConv.commutes _
  obtain ⟨Q, hQ, hQh⟩ := HopfRadical.exists_identityPrime k W
  let τ : W →ₐc[k] W ⧸ Q := Bialgebra.Quotient.mkBialgHom Q
  have hτ : Function.Surjective τ := Ideal.Quotient.mk_surjective
  have hQp : Q.IsPrime := hQ.1.1.1
  have hQd : IsDomain (W ⧸ Q) := Ideal.Quotient.isDomain Q
  have hftQ : Algebra.FiniteType k (W ⧸ Q) := Algebra.FiniteType.of_surjective (τ : W →ₐ[k] W ⧸ Q) hτ
  -- the reduced identity component is unipotent
  have hQu : HopfUnipotent.IsCounipotent k (W ⧸ Q) := by
    obtain ⟨P⟩ := exists_pointMatrices (k := k) C
    let π : C →ₐc[k] W ⧸ Q := τ.comp σ
    have hπ : Function.Surjective π := hτ.comp hσ
    let a : Matrix (Fin P.N) (Fin P.N) (W ⧸ Q) := P.a.map π
    have hΔ (i j) : Coalgebra.comul (R := k) (a i j) = ∑ l, a i l ⊗ₜ[k] a l j := by
      have h4 : Coalgebra.comul (R := k) (π (P.a i j)) = TensorProduct.map (π : C →ₗ[k] W ⧸ Q) (π : C →ₗ[k] W ⧸ Q) (Coalgebra.comul (R := k) (P.a i j)) :=
        (CoalgHomClass.map_comp_comul_apply π (P.a i j)).symm
      change Coalgebra.comul (R := k) (π (P.a i j)) = _
      rw [h4, P.comul, map_sum]
      rfl
    have hε (i j) : Coalgebra.counit (R := k) (a i j) = if i = j then 1 else 0 := by
      change Coalgebra.counit (R := k) (π (P.a i j)) = _
      rw [CoalgHomClass.counit_comp_apply, P.counit]
    have hgen : Algebra.adjoin k (Set.range fun p : Fin P.N × Fin P.N ↦ a p.1 p.2) = ⊤ := by
      refine top_unique fun d _ ↦ ?_
      obtain ⟨c, rfl⟩ := hπ d
      have hle : Algebra.adjoin k (Set.range fun p : Fin P.N × Fin P.N ↦ P.a p.1 p.2) ≤
          (Algebra.adjoin k (Set.range fun p : Fin P.N × Fin P.N ↦ a p.1 p.2)).comap (π : C →ₐ[k] W ⧸ Q) := by
        refine Algebra.adjoin_le ?_
        rintro _ ⟨p, rfl⟩
        exact Algebra.subset_adjoin (Set.mem_range.mpr ⟨p, rfl⟩)
      have hc : c ∈ Algebra.adjoin k (Set.range fun p : Fin P.N × Fin P.N ↦ P.a p.1 p.2) := by
        rw [P.adjoin]
        trivial
      exact hle hc
    obtain ⟨ρ, hρ, hρinj, hρcl⟩ := ExposeXII.exists_matrixHom hΔ hε hgen
    let P' : PointMatrices (k := k) (W ⧸ Q) :=
      { N := P.N
        a := a
        comul := hΔ
        counit := hε
        adjoin := hgen
        ρ := ρ.comp (ptField (W ⧸ Q)).toMonoidHom
        ρ_apply := fun p i j ↦ hρ _ i j
        injective := hρinj.comp (ptField (W ⧸ Q)).injective
        isZariskiClosed := by
          have h1 : (ρ.comp (ptField (W ⧸ Q)).toMonoidHom).range = ρ.range := by
            refine le_antisymm ?_ ?_
            · rintro _ ⟨p, rfl⟩
              exact ⟨_, rfl⟩
            · rintro _ ⟨p, rfl⟩
              obtain ⟨q, rfl⟩ := (ptField (W ⧸ Q)).surjective p
              exact ⟨q, rfl⟩
          rw [h1]
          exact hρcl }
    have hnil (q : Pt k (W ⧸ Q) k) : IsNilpotent ((P'.ρ q : Matrix (Fin P.N) (Fin P.N) k) - 1) := by
      have h4 : (P'.ρ q : Matrix (Fin P.N) (Fin P.N) k) = evalMat P.a (res σ (res τ q)) := by
        ext i j
        exact P'.ρ_apply q i j
      rw [h4]
      exact isNilpotent_of_trivial_on_simple (hW (res τ q)) P.N (Fin P.N) P.a (Fintype.card_fin _) ⟨P.comul, P.counit⟩
    obtain ⟨y, hy, hytop⟩ := Subgroup.exists_unipotent_flag P'.isZariskiClosed P'.isIrreducibleGroup_range fun τ' hτ' hτ'r t ↦ by
      obtain ⟨q, hq⟩ := hτ'r t
      refine torus_eq_one_of_isNilpotent hτ' ?_
      rw [← hq]
      exact hnil q
    have hcard : Fintype.card (Fin P'.N) = P'.N := Fintype.card_fin _
    rw [hcard] at hytop
    exact P'.isCounipotent_of_flag (π := BialgHom.id k (W ⧸ Q)) Function.surjective_id hytop fun q ↦ hy ⟨_, rfl⟩
  -- so it is trivial
  have htriv (w : W) (hw : Coalgebra.counit (R := k) w = 0) : w ∈ Q := by
    obtain ⟨c, rfl⟩ := hσ w
    rw [CoalgHomClass.counit_comp_apply] at hw
    have h4 := hG.sub_counit_mem eG (J := RingHom.ker ((τ.comp σ : C →ₐc[k] W ⧸ Q) : C →+* W ⧸ Q))
      ⟨W ⧸ Q, inferInstance, inferInstance, τ.comp σ, hτ.comp hσ, rfl, hQd, hQu, HopfRadical.isNormal_identityPrime hσ hσn hQ⟩ c
    rw [hw, map_zero, sub_zero] at h4
    exact Ideal.Quotient.eq_zero_iff_mem.mp h4
  have hQk : Q = RingHom.ker (Bialgebra.counitAlgHom k W) := le_antisymm hQ.2 fun w hw ↦ htriv w hw
  have hfin : Module.Finite k W := finite_of_counit_minimal (by
    rw [← hQk]
    exact hQ.1)
  obtain ⟨f, hf, hfc⟩ := Algebra.IsIntegral.isIntegral (R := k) (σ c)
  refine ⟨f, hf, fun p hp ↦ ?_⟩
  have h4 : σ (Polynomial.aeval c f) = 0 := by
    have h5 : (σ : C →ₐ[k] W) (Polynomial.aeval c f) = Polynomial.aeval (σ c) f := (Polynomial.aeval_algHom_apply (σ : C →ₐ[k] W) c f).symm
    refine Eq.trans h5 ?_
    rw [Polynomial.aeval_def]
    exact hfc
  exact (hker _).mp h4 p hp

variable {K : Type u} [Field K] [IsAlgClosed K] [Algebra k K]

/-- XIX 1.9, for the algebras of functions: let `k ⊆ K` be algebraically closed fields, and `G = Spec C` a reductive group over `k`. Every integral normal unipotent subgroup of `G_K` is
trivial. -/
theorem IsReductiveGroup.counit_eq_of_extension (hG : IsReductiveGroup G) (eG : G ≅ specGrp k C) {D : Type u} [CommRing D] [HopfAlgebra K D] [IsDomain D]
    {π : K ⊗[k] C →ₐc[K] D} (hπ : Function.Surjective π) (hDu : HopfUnipotent.IsCounipotent K D) (hDn : HopfNormal.IsNormal π) (x : K ⊗[k] C) :
    π x = algebraMap K D (Coalgebra.counit (R := K) x) := by
  classical
  have h2 := hG.smooth
  have h3 := hG.connectedSpace
  have hft : Algebra.FiniteType k C := finiteType_of_iso eG
  have hdom : IsDomain C := isDomain_of_specGrp_iso eG
  have hftK : Algebra.FiniteType K (K ⊗[k] C) := Algebra.FiniteType.baseChange K
  have hftD : Algebra.FiniteType K D := Algebra.FiniteType.of_surjective (π : K ⊗[k] C →ₐ[K] D) hπ
  let alg : Algebra k D := Algebra.compHom D (algebraMap k K)
  have tower : IsScalarTower k K D := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  let φ : C →ₐ[k] D := ((π : K ⊗[k] C →ₐ[K] D).restrictScalars k).comp Algebra.TensorProduct.includeRight
  have hφ (c : C) : φ c = π ((1 : K) ⊗ₜ[k] c) := rfl
  -- the subgroup acts trivially on the simple representations of `G`
  have hsimple (m : Type) [Fintype m] [DecidableEq m] (e : Matrix m m C) (he : IsRep (k := k) e) (hs : IsSimpleRep k e) (i j : m) :
      φ (e i j) = algebraMap K D ((1 : Matrix m m K) i j) := by
    have hne : Nonempty m := ⟨i⟩
    let eK : Matrix m m (K ⊗[k] C) := Matrix.of fun i j ↦ (1 : K) ⊗ₜ[k] e i j
    let d : Matrix m m D := Matrix.of fun i j ↦ φ (e i j)
    have heK : IsRep (k := K) eK := by
      refine ⟨fun i j ↦ ?_, fun i j ↦ ?_⟩
      · change Coalgebra.comul (R := K) ((1 : K) ⊗ₜ[k] e i j) = _
        rw [TensorProduct.comul_tmul, he.comul, TensorProduct.tmul_sum, map_sum]
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        rw [CommSemiring.comul_apply, TensorProduct.AlgebraTensorModule.tensorTensorTensorComm_tmul]
        rfl
      · change Coalgebra.counit (R := K) ((1 : K) ⊗ₜ[k] e i j) = _
        rw [TensorProduct.counit_tmul, he.counit, CommSemiring.counit_apply]
        split_ifs
        · rw [one_smul]
        · rw [zero_smul]
    have hd : IsRep (k := K) d := by
      refine ⟨fun i j ↦ ?_, fun i j ↦ ?_⟩
      · have h4 : Coalgebra.comul (R := K) (π (eK i j)) = TensorProduct.map (π : K ⊗[k] C →ₗ[K] D) (π : K ⊗[k] C →ₗ[K] D) (Coalgebra.comul (R := K) (eK i j)) :=
          (CoalgHomClass.map_comp_comul_apply π (eK i j)).symm
        change Coalgebra.comul (R := K) (π (eK i j)) = _
        rw [h4, heK.comul, map_sum]
        rfl
      · change Coalgebra.counit (R := K) (π (eK i j)) = _
        rw [CoalgHomClass.counit_comp_apply, heK.counit]
    have hdq (q : Pt K D K) : evalMat d q = evalMat eK (res π q) := rfl
    let F : Submodule K (m → K) :=
      { carrier := {v | ∀ q : Pt K D K, evalMat d q *ᵥ v = v}
        add_mem' := fun {v w} hv hw q ↦ by rw [mulVec_add, hv q, hw q]
        zero_mem' := fun q ↦ mulVec_zero _
        smul_mem' := fun c v hv q ↦ by rw [mulVec_smul, hv q] }
    have hF : F = ⊥ ∨ F = ⊤ := by
      refine eq_bot_or_eq_top_of_irreducible (k := k) (S := Set.range fun p : Pt k C k ↦ evalMat e p) (fun U hU ↦ hs U fun p u hu ↦ hU _ ⟨p, rfl⟩ u hu) F ?_
      rintro _ ⟨p, rfl⟩ v hv q
      -- the point over `K`
      let g : Pt K (K ⊗[k] C) K := WithConv.toConv (Algebra.TensorProduct.lift (Algebra.ofId K K) ((Algebra.ofId k K).comp p.ofConv) fun _ _ ↦ Commute.all _ _)
      have hg : evalMat eK g = (evalMat e p).map (algebraMap k K) := by
        ext i j
        refine (Algebra.TensorProduct.lift_tmul (Algebra.ofId K K) ((Algebra.ofId k K).comp p.ofConv) (fun _ _ ↦ Commute.all _ _) (1 : K) (e i j)).trans ?_
        rw [map_one, _root_.one_mul]
        rfl
      obtain ⟨q', hq'⟩ := hDn K g⁻¹ q
      have h4 : res π q * g = g * res π q' := by
        rw [← hq']
        group
      change evalMat d q *ᵥ ((evalMat e p).map (algebraMap k K) *ᵥ v) = (evalMat e p).map (algebraMap k K) *ᵥ v
      rw [← hg, hdq, mulVec_mulVec, ← heK.evalMat_mul, h4, heK.evalMat_mul, ← mulVec_mulVec, ← hdq, hv q']
    have hFtop : F = ⊤ := by
      rcases hF with h | h
      · obtain ⟨v, hv0, hv⟩ := exists_invariant_vector hDu hd
        have h4 : v ∈ F := hv
        rw [h, Submodule.mem_bot] at h4
        exact (hv0 h4).elim
      · exact h
    by_contra hne'
    obtain ⟨q, hq⟩ := HopfRadical.exists_point (k := K) (sub_ne_zero.mpr hne')
    refine hq ?_
    have h4 : (Pi.single j 1 : m → K) ∈ F := by
      rw [hFtop]
      trivial
    have h5 := congrFun (h4 (WithConv.toConv q)) i
    rw [mulVec_single_one] at h5
    have h6 : q (φ (e i j)) = (Pi.single j 1 : m → K) i := h5
    rw [map_sub, h6, AlgHom.commutes, sub_eq_zero, Matrix.one_apply, Pi.single_apply]
    rfl
  -- the ideal of the subgroup of `G` that acts trivially on the simple representations
  let T : Set C := {t | ∃ (m : Type) (_ : Fintype m) (_ : DecidableEq m) (e : Matrix m m C) (i j : m), IsRep (k := k) e ∧ IsSimpleRep k e ∧
    t = e i j - algebraMap k C ((1 : Matrix m m k) i j)}
  have hTφ : Ideal.span T ≤ RingHom.ker φ := Ideal.span_le.mpr (by
    rintro _ ⟨m, _, _, e, i, j, he, hs, rfl⟩
    change φ _ = 0
    rw [map_sub, hsimple m e he hs, AlgHom.commutes, sub_eq_zero, IsScalarTower.algebraMap_apply k K D]
    congr 1
    rw [Matrix.one_apply, Matrix.one_apply]
    split_ifs
    · rw [map_one]
    · rw [map_zero])
  have hzero (c : C) (hc : ∀ p ∈ trivialOnSimple k C, p c = 0) : φ c = 0 := by
    have h4 : c ∈ (Ideal.span T).radical := by
      rw [Ideal.radical_eq_sInf]
      refine Ideal.mem_sInf.mpr fun {p} ⟨hTp, hp⟩ ↦ ?_
      by_contra hcp
      have hdomp : IsDomain (C ⧸ p) := Ideal.Quotient.isDomain p
      have hftp : Algebra.FiniteType k (C ⧸ p) := Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ k p) Ideal.Quotient.mk_surjective
      obtain ⟨y, hy⟩ := HopfRadical.exists_point (k := k) (e := Ideal.Quotient.mk p c) fun h ↦ hcp (Ideal.Quotient.eq_zero_iff_mem.mp h)
      refine hy (hc (WithConv.toConv (y.comp (Ideal.Quotient.mkₐ k p))) fun m _ _ e he hs ↦ ?_)
      ext i j
      have h5 : Ideal.Quotient.mk p (e i j - algebraMap k C ((1 : Matrix m m k) i j)) = 0 :=
        Ideal.Quotient.eq_zero_iff_mem.mpr (hTp (Ideal.subset_span ⟨m, _, _, e, i, j, he, hs, rfl⟩))
      have h6 : (y.comp (Ideal.Quotient.mkₐ k p)) (e i j - algebraMap k C ((1 : Matrix m m k) i j)) = 0 := by
        change y (Ideal.Quotient.mk p _) = 0
        rw [h5, map_zero]
      rw [map_sub, AlgHom.commutes, sub_eq_zero] at h6
      exact h6
    obtain ⟨a, ha⟩ := h4
    have h5 : φ (c ^ a) = 0 := hTφ ha
    rw [map_pow] at h5
    exact eq_zero_of_pow_eq_zero h5
  -- the functions are constant
  have hconst (c : C) : φ c = algebraMap K D (algebraMap k K (Coalgebra.counit (R := k) c)) := by
    obtain ⟨f, hf, hfp⟩ := hG.exists_monic eG c
    have h4 : Polynomial.aeval (φ c) f = 0 := by
      rw [Polynomial.aeval_algHom_apply]
      exact hzero _ hfp
    have h5 : IsIntegral k (φ c) := ⟨f, hf, by rwa [← Polynomial.aeval_def]⟩
    obtain ⟨r, hr⟩ : ∃ r : k, algebraMap k D r = φ c := by
      let A := Algebra.adjoin k {φ c}
      have hint : Algebra.IsIntegral k A := Algebra.IsIntegral.adjoin (by
        rintro _ rfl
        exact h5)
      obtain ⟨r, hr⟩ := (IsAlgClosed.algebraMap_bijective_of_isIntegral (k := k) (K := A)).2 ⟨φ c, Algebra.subset_adjoin rfl⟩
      exact ⟨r, congrArg Subtype.val hr⟩
    have h6 : Coalgebra.counit (R := K) (φ c) = algebraMap k K (Coalgebra.counit (R := k) c) := by
      rw [hφ, CoalgHomClass.counit_comp_apply, TensorProduct.counit_tmul, CommSemiring.counit_apply, Algebra.smul_def, _root_.mul_one]
    have h7 : Coalgebra.counit (R := K) (φ c) = algebraMap k K r := by
      rw [← hr, IsScalarTower.algebraMap_apply k K D, Bialgebra.counit_algebraMap]
    rw [← hr, IsScalarTower.algebraMap_apply k K D, ← h7, h6]
  induction x using TensorProduct.induction_on with
  | zero => rw [map_zero, map_zero, map_zero]
  | add x y hx hy => rw [map_add, hx, hy, map_add, map_add]
  | tmul a c =>
    have h4 : a ⊗ₜ[k] c = a • ((1 : K) ⊗ₜ[k] c) := by rw [TensorProduct.smul_tmul', smul_eq_mul, _root_.mul_one]
    rw [h4, map_smul, ← hφ, hconst, map_smul, TensorProduct.counit_tmul, CommSemiring.counit_apply, smul_eq_mul, map_mul, Algebra.smul_def, Algebra.smul_def, _root_.mul_one]

/-- XIX 1.9: if `G` is a reductive group over an algebraically closed field `k`, then `G_K` is reductive for every algebraically closed extension `K` of `k`. -/
theorem IsReductiveGroup.baseChange (hG : IsReductiveGroup G) : IsReductiveGroup ((GroupScheme.baseChange (specBase k K)).obj G) := by
  have h1 := hG.isAffineHom
  have h2 := hG.smooth
  have h3 := hG.connectedSpace
  obtain ⟨C, _, _, ⟨eG⟩⟩ := exists_specGrp_iso (R := CommRingCat.of k) G
  have hft : Algebra.FiniteType k C := finiteType_of_iso eG
  have hdom : IsDomain C := isDomain_of_specGrp_iso eG
  let G' := (GroupScheme.baseChange (specBase k K)).obj G
  let eG' : G' ≅ specGrp K (K ⊗[k] C) := (GroupScheme.baseChange (specBase k K)).mapIso eG ≪≫ (baseChangeSpecGrp k K C).symm
  have haff : IsAffineHom G'.X.hom := MorphismProperty.pullback_snd (P := @IsAffineHom) G.X.hom (specBase k K) inferInstance
  have hsm : Smooth G'.X.hom := MorphismProperty.pullback_snd (P := @Smooth) G.X.hom (specBase k K) inferInstance
  have hdomK : IsDomain (K ⊗[k] C) := by
    have h4 : IsDomain (C ⊗[k] K) := HopfRadical.isDomain_tensor
    exact (Algebra.TensorProduct.comm k K C).toMulEquiv.isDomain (C ⊗[k] K)
  have hconn : ConnectedSpace G'.X.left := by
    have h4 : IrreducibleSpace (specGrp K (K ⊗[k] C)).X.left := inferInstanceAs (IrreducibleSpace (PrimeSpectrum (K ⊗[k] C)))
    have i2 : IsIso eG'.inv.hom.hom.left := isIso_left_of_grpIso eG'.symm
    exact eG'.inv.hom.hom.left.homeomorph.surjective.connectedSpace eG'.inv.hom.hom.left.homeomorph.continuous
  refine ⟨haff, hsm, hconn, fun U i hi ↦ ?_⟩
  obtain ⟨E, _, _, eU, ρ, hρ, hρs, E', _, _, ρ', hρ's, hρ'k, hE'd, hE'u, hE'n⟩ := exists_isUnipotentNormal eG' hi
  refine hom_eq_one_of_counit hρ fun b ↦ ?_
  have h5 : b - algebraMap K (K ⊗[k] C) (Coalgebra.counit (R := K) b) ∈ RingHom.ker (ρ : K ⊗[k] C →+* E) := by
    rw [← hρ'k]
    change ρ' (b - algebraMap K (K ⊗[k] C) (Coalgebra.counit (R := K) b)) = 0
    rw [map_sub, hG.counit_eq_of_extension eG hρ's hE'u hE'n, AlgHomClass.commutes, sub_self]
  have h6 : ρ (b - algebraMap K (K ⊗[k] C) (Coalgebra.counit (R := K) b)) = 0 := h5
  rw [map_sub, sub_eq_zero, AlgHomClass.commutes] at h6
  exact h6

end Extension

end SGA.SGA3.ExposeXIX
