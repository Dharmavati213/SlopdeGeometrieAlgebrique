/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA3.ExposeXI.HomCharts

/-!
# SGA 3, Exposé XI, §4: lifting homomorphisms over a complete ring

Let `G = Spec C` be a smooth affine group over `Spec R`, and `q : M → N` a map of commutative groups, which defines `D(N) ⟶ D(M)`.

* `exists_lift_of_surjective`: 2.2 in terms of rings. Along `B → B'` surjective with nilpotent kernel, a homomorphism `D(M) ⟶ G` over `Spec B'`
  lifts to `Spec B`, with a given restriction to `D(N)`.
* `exists_algHom_of_compatible_family`: IX 7.1 for an algebra `B` over the base. If `B` is noetherian and complete for the topology of `I`, a compatible
  family of homomorphisms over the rings `B / I ^ n` comes from a homomorphism over `B`.
* `exists_lift_of_complete`: the same as the first point, for `B` complete.
-/

set_option backward.isDefEq.respectTransparency.types false

universe u

open CategoryTheory Limits Opposite AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
open MonObj SGA.SGA3.ExposeVIII SGA.SGA3.ExposeIX SGA.SGA3.ExposeX GroupScheme GroupPoints
open scoped TensorProduct

namespace SGA.SGA3.ExposeXI

variable {R : Type u} [CommRing R] {C : Type u} [CommRing C] [HopfAlgebra R C] {M N : Type u} [CommGroup M] [CommGroup N]
  {B B' : Type u} [CommRing B] [Algebra R B] [CommRing B'] [Algebra R B']

variable (R M) in
lemma isMultiplicativeType_specGrp : IsMultiplicativeType (specGrp R (MonoidAlgebra R M)) :=
  isMultiplicativeType_of_isDiagonalizable ⟨M, inferInstance, ⟨(diagonalizableGroupSpecIso (M := M) R).symm⟩⟩

lemma exists_res_specHom_eq_of_bijective {b : B →ₐ[R] B'} (hb : Function.Bijective b) (φ : DiagHom M C (specOver R B')) :
    ∃ φ' : DiagHom M C (specOver R B), φ'.res (specHom b) = φ := by
  let e := AlgEquiv.ofBijective b hb
  refine ⟨φ.res (specHom (e.symm : B' →ₐ[R] B)), ?_⟩
  rw [← res_comp, specHom_comp_specHom]
  have h : b.comp (e.symm : B' →ₐ[R] B) = AlgHom.id R B' := AlgHom.ext fun x ↦ e.apply_symm_apply x
  rw [h]
  have h' : specHom (AlgHom.id R B') = 𝟙 (specOver R B') := Over.OverMorphism.ext (Spec.map_id _)
  rw [h', res_id]

/-- XI 2.2, in terms of rings: let `b : B → B'` be surjective with nilpotent kernel. A homomorphism `D(M) ⟶ Spec C` over `Spec B'`, with `Spec C`
smooth, lifts to `Spec B`, with a given restriction to `D(N)`. -/
theorem exists_lift_of_surjective [Smooth (specGrp R C).X.hom] {b : B →ₐ[R] B'} (hb : Function.Surjective b)
    (hker : IsNilpotent (RingHom.ker b.toRingHom)) (q : M →* N) (φ₀ : DiagHom M C (specOver R B')) (ψ : DiagHom N C (specOver R B))
    (h : precompSections (diagMap R q) φ₀ = ψ.res (specHom b)) :
    ∃ φ : DiagHom M C (specOver R B), φ.res (specHom b) = φ₀ ∧ precompSections (diagMap R q) φ = ψ := by
  let J := RingHom.ker b.toRingHom
  let t : Spec (.of B) ⟶ Spec (.of R) := Spec.map (CommRingCat.ofHom (algebraMap R B))
  let e : (B ⧸ J) →+* B' := RingHom.kerLift b.toRingHom
  have he : Function.Bijective e := ⟨RingHom.kerLift_injective _, fun y ↦ by
    obtain ⟨x, rfl⟩ := hb y
    exact ⟨Ideal.Quotient.mk J x, RingHom.kerLift_mk _ _⟩⟩
  let e' : B' →+* B ⧸ J := (RingEquiv.ofBijective e he).symm
  have hee' : e.comp e' = RingHom.id B' := RingHom.ext fun x ↦ (RingEquiv.ofBijective e he).apply_symm_apply x
  have heb : e.comp (Ideal.Quotient.mk J) = b.toRingHom := RingHom.ext fun x ↦ RingHom.kerLift_mk _ _
  have he'b : e'.comp b.toRingHom = Ideal.Quotient.mk J := by
    rw [← heb, ← RingHom.comp_assoc]
    exact RingHom.ext fun x ↦ (RingEquiv.ofBijective e he).symm_apply_apply (Ideal.Quotient.mk J x)
  have halg : b.toRingHom.comp (algebraMap R B) = algebraMap R B' := b.comp_algebraMap
  -- the maps between `Spec (B / J)` and `Spec B'`
  let i : nilOver t J ⟶ specOver R B' := Over.homMk (Spec.map (CommRingCat.ofHom e')) (by
    change Spec.map _ ≫ Spec.map _ = Spec.map _ ≫ Spec.map _
    rw [← Spec.map_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp, ← halg, ← RingHom.comp_assoc, he'b])
  let j : specOver R B' ⟶ nilOver t J := Over.homMk (Spec.map (CommRingCat.ofHom e)) (by
    change Spec.map _ ≫ Spec.map _ ≫ Spec.map _ = Spec.map _
    rw [← Spec.map_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp, ← halg, ← heb, RingHom.comp_assoc])
  have hji : j ≫ i = 𝟙 _ := Over.OverMorphism.ext (by
    change Spec.map _ ≫ Spec.map _ = 𝟙 _
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, hee']
    exact Spec.map_id _)
  have hi : i ≫ specHom b = nilIncl t J := Over.OverMorphism.ext (by
    change Spec.map _ ≫ Spec.map _ = Spec.map _
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
    exact congrArg (fun k ↦ Spec.map (CommRingCat.ofHom k)) he'b)
  have hj : j ≫ nilIncl t J = specHom b := Over.OverMorphism.ext (by
    change Spec.map _ ≫ Spec.map _ = Spec.map _
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
    exact congrArg (fun k ↦ Spec.map (CommRingCat.ofHom k)) heb)
  obtain ⟨φ, hφ, hφψ⟩ := isFormallySmoothHom_precomp (G := specGrp R C) (isMultiplicativeType_specGrp R N) (isMultiplicativeType_specGrp R M)
    (diagMap R q) J hker t (φ₀.res i) ψ (by
      have h1 := congrArg (HomSections.res i) h
      rw [← res_comp, hi] at h1
      exact h1)
  refine ⟨φ, ?_, hφψ⟩
  have h2 : HomSections.res (nilIncl t J) φ = φ₀.res i := hφ
  have h3 := congrArg (HomSections.res j) h2
  rw [← res_comp, ← res_comp, hji, res_id, hj] at h3
  exact h3

/-- IX 7.1 for an algebra `B` over `R` which is noetherian and complete for the topology of an ideal `I`: a compatible family of maps
`C → (B / I ^ n)[M]` that respect the comultiplications comes from a map `C → B[M]`. -/
theorem exists_algHom_of_compatible_family (I : Ideal B) [IsNoetherianRing B] [IsAdicComplete I B]
    (ψ : ∀ n, C →ₐ[R] MonoidAlgebra (B ⧸ I ^ n) M) (hψ : ∀ n, IsGroupAlgHom (ψ n))
    (hcomp : ∀ n c m, Ideal.Quotient.factor (Ideal.pow_le_pow_right n.le_succ) ((ψ (n + 1) c).coeff m) = (ψ n c).coeff m) :
    ∃ Φ : C →ₐ[R] MonoidAlgebra B M, IsGroupAlgHom Φ ∧ ∀ n, (mapCoef M (Ideal.Quotient.mkₐ R (I ^ n))).comp Φ = ψ n := by
  classical
  choose a ha using fun (c : C) (m : M) ↦ exists_of_compatible I (fun n ↦ (ψ n c).coeff m) (fun n ↦ hcomp n c m)
  have hfin (c : C) : (Function.support (a c)).Finite := by
    let r := Coalgebra.Repr.arbitrary R c
    refine finite_support_of_decomposable r.index (a c) (fun i ↦ a (r.left i)) (fun i ↦ a (r.right i)) fun m m' ↦ ?_
    refine eq_of_forall_mk_eq I fun n ↦ ?_
    rw [map_sum]
    simp only [map_mul, ha]
    have h1 := congrArg (fun z : MonoidAlgebra (B ⧸ I ^ n) (M × M) ↦ z.coeff (m, m')) ((isGroupAlgHom_iff (ψ n)).mp (hψ n) c)
    have h2 : (mapChar (R := R) (B ⧸ I ^ n) (diagChar M) (ψ n c)).coeff (m, m') = if m = m' then (ψ n c).coeff m else 0 :=
      MonoidAlgebra.coeff_mapDomain_diag (ψ n c) m m'
    have h3 : (∑ i ∈ r.index, mapChar (R := R) (B ⧸ I ^ n) (MonoidHom.inl M M) (ψ n (r.left i)) *
        mapChar (R := R) (B ⧸ I ^ n) (MonoidHom.inr M M) (ψ n (r.right i))).coeff (m, m') =
        ∑ i ∈ r.index, (ψ n (r.left i)).coeff m * (ψ n (r.right i)).coeff m' := by
      rw [MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
      exact Finset.sum_congr rfl fun i _ ↦ MonoidAlgebra.coeff_mapDomain_inl_mul_mapDomain_inr (ψ n (r.left i)) (ψ n (r.right i)) m m'
    rw [← h3]
    refine Eq.trans ?_ (h2.symm.trans h1)
    split_ifs
    · exact ha c m n
    · exact map_zero _
  let Φ (c : C) : MonoidAlgebra B M := .ofCoeff (Finsupp.ofSupportFinite (a c) (hfin c))
  let π (n : ℕ) : B →ₐ[R] B ⧸ I ^ n := Ideal.Quotient.mkₐ R (I ^ n)
  have hΦ (n : ℕ) (c : C) : mapCoef M (π n) (Φ c) = ψ n c := by
    ext m
    rw [coeff_mapCoef]
    exact ha c m n
  have hext {K : Type u} [CommGroup K] {x y : MonoidAlgebra B K} (h : ∀ n, mapCoef K (π n) x = mapCoef K (π n) y) : x = y :=
    MonoidAlgebra.ext_of_mapRingHom I h
  let Φ' : C →ₐ[R] MonoidAlgebra B M :=
    { toFun := Φ
      map_one' := hext fun n ↦ by rw [hΦ, map_one, map_one]
      map_mul' := fun x y ↦ hext fun n ↦ by rw [hΦ, map_mul, map_mul, hΦ, hΦ]
      map_zero' := hext fun n ↦ by rw [hΦ, map_zero, map_zero]
      map_add' := fun x y ↦ hext fun n ↦ by rw [hΦ, map_add, map_add, hΦ, hΦ]
      commutes' := fun x ↦ hext fun n ↦ by rw [hΦ, AlgHom.commutes, AlgHom.commutes] }
  have hΦ' (n : ℕ) : (mapCoef M (π n)).comp Φ' = ψ n := AlgHom.ext (hΦ n)
  refine ⟨Φ', (isGroupAlgHom_iff Φ').mpr fun c ↦ hext fun n ↦ ?_, hΦ'⟩
  have e (f : M →* M × M) (x : C) : mapCoef (M × M) (π n) (mapChar (R := R) B f (Φ' x)) = mapChar (R := R) (B ⧸ I ^ n) f (ψ n x) := by
    rw [← hΦ' n]
    exact congr($(mapChar_comp_mapCoef (π n) f) (Φ' x)).symm
  rw [map_sum, e]
  refine ((isGroupAlgHom_iff (ψ n)).mp (hψ n) c).trans (Finset.sum_congr rfl fun i _ ↦ ?_)
  rw [map_mul, e, e]

/-- Let `B` be noetherian and complete for the topology of an ideal `I`, and `e : B → K` a surjective map whose kernel is `I`. A homomorphism
`D(M) ⟶ Spec C` over `Spec K`, with `Spec C` smooth, lifts to `Spec B`, with a given restriction to `D(N)`. (In the proof of XI 4.1 this is the
combination of 2.2 bis and 4.4.) -/
theorem exists_lift_of_complete [Smooth (specGrp R C).X.hom] (I : Ideal B) [IsNoetherianRing B] [IsAdicComplete I B] {K : Type u} [CommRing K]
    [Algebra R K] (e : B →ₐ[R] K) (he : Function.Surjective e) (heI : RingHom.ker e.toRingHom = I) (q : M →* N)
    (φ₀ : DiagHom M C (specOver R K)) (ψ : DiagHom N C (specOver R B)) (h : precompSections (diagMap R q) φ₀ = ψ.res (specHom e)) :
    ∃ φ : DiagHom M C (specOver R B), φ.res (specHom e) = φ₀ ∧ precompSections (diagMap R q) φ = ψ := by
  let π (n : ℕ) : B →ₐ[R] B ⧸ I ^ n := Ideal.Quotient.mkₐ R (I ^ n)
  let τ {m n : ℕ} (hmn : m ≤ n) : (B ⧸ I ^ n) →ₐ[R] B ⧸ I ^ m := Ideal.Quotient.factorₐ R (Ideal.pow_le_pow_right hmn)
  have hτ {m n : ℕ} (hmn : m ≤ n) : (τ hmn).comp (π n) = π m := AlgHom.ext fun x ↦ rfl
  have hττ {l m n : ℕ} (hlm : l ≤ m) (hmn : m ≤ n) : (τ hlm).comp (τ hmn) = τ (hlm.trans hmn) :=
    Ideal.Quotient.algHom_ext _ (AlgHom.ext fun x ↦ rfl)
  -- the map to `K`
  let ε (n : ℕ) : (B ⧸ I ^ (n + 1)) →ₐ[R] K := Ideal.Quotient.liftₐ _ e fun x hx ↦ by
    have : x ∈ RingHom.ker e.toRingHom := heI ▸ Ideal.pow_le_self n.succ_ne_zero hx
    exact this
  have hε (n : ℕ) : (ε n).comp (π (n + 1)) = e := Ideal.Quotient.liftₐ_comp _ _ _
  have hετ (n : ℕ) : (ε n).comp (τ (n + 1).le_succ) = ε (n + 1) := Ideal.Quotient.algHom_ext _ (by
    rw [AlgHom.comp_assoc]
    exact (hε n).trans (hε (n + 1)).symm)
  let ψ' (n : ℕ) : DiagHom N C (specOver R (B ⧸ I ^ n)) := ψ.res (specHom (π n))
  have hψ' {m n : ℕ} (hmn : m ≤ n) : (ψ' n).res (specHom (τ hmn)) = ψ' m := by
    rw [← res_comp, specHom_comp_specHom, hτ hmn]
  let P (n : ℕ) (φ : DiagHom M C (specOver R (B ⧸ I ^ (n + 1)))) : Prop := precompSections (diagMap R q) φ = ψ' (n + 1)
  -- the first step
  obtain ⟨F₀, hF₀, hPF₀⟩ : ∃ φ, φ.res (specHom (ε 0)) = φ₀ ∧ P 0 φ := by
    refine exists_lift_of_surjective (fun y ↦ ?_) ⟨1, ?_⟩ q φ₀ (ψ' 1) ?_
    · obtain ⟨x, rfl⟩ := he y
      exact ⟨π 1 x, congr($(hε 0) x)⟩
    · refine (pow_one _).trans (le_bot_iff.mp fun x hx ↦ ?_)
      obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
      have h1 : y ∈ RingHom.ker e.toRingHom := hx
      rw [heI] at h1
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (by rwa [pow_one])
    · rw [← res_comp, specHom_comp_specHom, hε, h]
  -- the other steps
  have hstep (n : ℕ) (φ : {φ // P n φ}) : ∃ φ' : {φ // P (n + 1) φ}, φ'.1.res (specHom (τ (n + 1).le_succ)) = φ.1 := by
    have hk : RingHom.ker (τ (n + 1).le_succ).toRingHom ≤ (I ^ (n + 1)).map (Ideal.Quotient.mk (I ^ (n + 1 + 1))) := fun x hx ↦ by
      obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
      exact Ideal.mem_map_of_mem _ (Ideal.Quotient.eq_zero_iff_mem.mp hx)
    have hnil : IsNilpotent (RingHom.ker (τ (n + 1).le_succ).toRingHom) := by
      refine ⟨2, le_bot_iff.mp ((Ideal.pow_right_mono hk 2).trans ?_)⟩
      rw [← Ideal.map_pow, ← pow_mul, Ideal.map_le_iff_le_comap, ← RingHom.ker_eq_comap_bot, Ideal.mk_ker]
      exact Ideal.pow_le_pow_right (by omega)
    obtain ⟨φ', h1, h2⟩ := exists_lift_of_surjective (b := τ (n + 1).le_succ) (Ideal.Quotient.factor_surjective (Ideal.pow_le_pow_right (n + 1).le_succ)) hnil q φ.1 (ψ' (n + 1 + 1))
      (φ.2.trans (hψ' (n + 1).le_succ).symm)
    exact ⟨⟨φ', h2⟩, h1⟩
  choose next hnext using hstep
  let F (n : ℕ) : {φ // P n φ} := Nat.rec ⟨F₀, hPF₀⟩ (fun n φ ↦ next n φ) n
  have hF (n : ℕ) : (F (n + 1)).1.res (specHom (τ (n + 1).le_succ)) = (F n).1 := hnext n (F n)
  let φ' (n : ℕ) : DiagHom M C (specOver R (B ⧸ I ^ n)) := (F n).1.res (specHom (τ n.le_succ))
  have hφ' (n : ℕ) : (φ' (n + 1)).res (specHom (τ n.le_succ)) = φ' n := by
    change ((F (n + 1)).1.res (specHom (τ (n + 1).le_succ))).res (specHom (τ n.le_succ)) = (F n).1.res _
    rw [hF]
  obtain ⟨Φ, hΦ, hΦ'⟩ := exists_algHom_of_compatible_family I (fun n ↦ coefHom (φ' n)) (fun n ↦ isGroupAlgHom_coefHom _) fun n c m ↦ by
    have h1 := congrArg coefHom (hφ' n)
    rw [coefHom_res] at h1
    exact (coeff_mapCoef (τ n.le_succ) _ _).symm.trans (congrArg (fun z : MonoidAlgebra (B ⧸ I ^ n) M ↦ z.coeff m) congr($h1 c))
  obtain ⟨φ, hφ⟩ := exists_coefHom_eq Φ hΦ
  have hres (n : ℕ) : φ.res (specHom (π n)) = φ' n := coefHom_injective (by rw [coefHom_res, hφ, hΦ'])
  refine ⟨φ, ?_, ?_⟩
  · have h1 : φ' 1 = F₀ := hF 0
    rw [← hF₀, ← h1, ← hres, ← res_comp, specHom_comp_specHom]
    exact congrArg (fun k ↦ φ.res (specHom k)) (hε 0).symm
  · refine coefHom_injective (AlgHom.ext fun c ↦ MonoidAlgebra.ext_of_mapRingHom I fun n ↦ ?_)
    have h1 : (precompSections (diagMap R q) φ).res (specHom (π n)) = ψ.res (specHom (π n)) := by
      rw [res_precompSections, hres]
      change (precompSections (diagMap R q) (F n).1).res (specHom (τ n.le_succ)) = _
      rw [(F n).2]
      exact hψ' n.le_succ
    have h2 := congrArg coefHom h1
    rw [coefHom_res, coefHom_res] at h2
    exact congr($h2 c)

end SGA.SGA3.ExposeXI
