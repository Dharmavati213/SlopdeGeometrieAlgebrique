/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.LinearGroup.TorusNormalizer
import SGA.SGA3.ExposeXII.IntersectionMaximalTori
import SGA.SGA3.ExposeXIX.Radical

/-!
# SGA 3, Exposé XIX, 1.3.2 and 1.6.2 (ii), (iii): Cartan subgroups and the unipotent radical

Let `G` be a smooth connected affine group over an algebraically closed field `k`, and `T` a maximal torus of `G`.

* `MaximalTorusData`: the points of `G` as a closed group of matrices, with the maximal torus in it.
* `exists_mul_of_mem_centralizer`: 1.3.2. Every point of the centralizer of `T` is the product of a point of `T` and a point of the unipotent radical of `G`.
* `IsReductiveGroup.centralizer_eq`: 1.6.2 (ii). If `G` is reductive, `T` is its own centralizer.
* `IsReductiveGroup.mem_maximalTorus_of_central`: 1.6.2 (iii). Central points are in all maximal tori.

SGA deduces 1.3.2 from the Chevalley seminar (solvable groups and Borel subgroups). The proof here is another one, see `Foundations/LinearGroup/CartanUnipotent`.
-/

set_option backward.isDefEq.respectTransparency.types false

universe u

open CategoryTheory Limits Opposite AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory TensorProduct Matrix
open MonObj SGA.SGA3.ExposeVIII SGA.SGA3.ExposeIX SGA.SGA3.ExposeXI SGA.SGA3.ExposeXII GroupScheme HopfNormal
open SGA.SGA3.ExposeVIA (grpHom exists_grpHom_eq ptEquiv ptEquiv_res exists_fac_of_ker_le surjective_of_isClosedImmersion)
open SGA.SGA3.ExposeXVII (finiteType_of_iso isIso_left_of_grpIso)

namespace SGA.SGA3.ExposeXIX

variable {k : Type u} [Field k]

/-- The points of `Spec C` as a group of matrices: the entries are the values of the matrix `a`, which generates `C`. -/
structure PointMatrices (C : Type u) [CommRing C] [HopfAlgebra k C] where
  /-- The size of the matrices. -/
  N : ℕ
  /-- The matrix that generates the algebra. -/
  a : Matrix (Fin N) (Fin N) C
  comul : ∀ i j, Coalgebra.comul (R := k) (a i j) = ∑ l, a i l ⊗ₜ[k] a l j
  counit : ∀ i j, Coalgebra.counit (R := k) (a i j) = if i = j then 1 else 0
  adjoin : Algebra.adjoin k (Set.range fun p : Fin N × Fin N ↦ a p.1 p.2) = ⊤
  /-- The homomorphism to the group of matrices. -/
  ρ : Pt k C k →* GL (Fin N) k
  ρ_apply : ∀ p i j, (ρ p : Matrix (Fin N) (Fin N) k) i j = p (a i j)
  injective : Function.Injective ρ
  isZariskiClosed : ρ.range.IsZariskiClosed

/-- The homomorphism from the points of the Hopf algebra to the points of the spectrum. -/
noncomputable def ptField (C : Type u) [CommRing C] [HopfAlgebra k C] : Pt k C k ≃* FieldPoints k C :=
  MulEquiv.ofBijective (MonoidHom.mk' (fun p : Pt k C k ↦ algPoint p.ofConv) fun p q ↦ by
    rw [algPoint_mul]
    exact congrArg algPoint (AlgHom.ext fun c ↦ AlgHom.convMul_apply p q c)) ⟨fun p q h ↦ WithConv.ofConv_injective (algPoint_injective h), fun p ↦ by
      obtain ⟨x, hx⟩ := exists_algPoint_eq p
      exact ⟨WithConv.toConv x, hx⟩⟩

lemma ptField_apply (C : Type u) [CommRing C] [HopfAlgebra k C] (p : Pt k C k) : ptField C p = algPoint p.ofConv := rfl

lemma ptPoints_eq {G : Grp (Over (Spec (.of k)))} {C : Type u} [CommRing C] [HopfAlgebra k C] (eG : G ≅ specGrp k C) (p : Pt k C k) :
    ptPoints eG p = fieldPointsHom eG (ptField C p) := rfl

lemma exists_pointMatrices (C : Type u) [CommRing C] [HopfAlgebra k C] [Algebra.FiniteType k C] : Nonempty (PointMatrices (k := k) C) := by
  obtain ⟨N, a, ha, hco, hgen⟩ := Bialgebra.exists_comul_matrix (k := k) (C := C)
  obtain ⟨ρ, hρ, hρinj, hρcl⟩ := exists_matrixHom ha hco hgen
  refine ⟨⟨N, a, ha, hco, hgen, ρ.comp (ptField C).toMonoidHom, fun p i j ↦ hρ _ i j, hρinj.comp (ptField C).injective, ?_⟩⟩
  have h1 : (ρ.comp (ptField C).toMonoidHom).range = ρ.range := by
    refine le_antisymm ?_ ?_
    · rintro _ ⟨p, rfl⟩
      exact ⟨_, rfl⟩
    · rintro _ ⟨p, rfl⟩
      obtain ⟨q, rfl⟩ := (ptField C).surjective p
      exact ⟨q, rfl⟩
  rw [h1]
  exact hρcl

namespace PointMatrices

variable {C : Type u} [CommRing C] [HopfAlgebra k C] (P : PointMatrices (k := k) C)

/-- A function on the group gives a regular function on every group of points. -/
lemma exists_regularFunction {Δ : Type*} [Group Δ] (f : Δ →* Pt k C k) (c : C) : (fun g ↦ f g c) ∈ regularFunctions (P.ρ.comp f) := by
  have h1 : c ∈ Algebra.adjoin k (Set.range fun p : Fin P.N × Fin P.N ↦ P.a p.1 p.2) := P.adjoin ▸ Algebra.mem_top
  induction h1 using Algebra.adjoin_induction with
  | mem c h =>
    obtain ⟨p, rfl⟩ := h
    have h1 : (fun g ↦ f g (P.a p.1 p.2)) = fun g ↦ (P.ρ.comp f g : Matrix (Fin P.N) (Fin P.N) k) p.1 p.2 := funext fun g ↦ (P.ρ_apply (f g) p.1 p.2).symm
    rw [h1]
    exact entry_mem_regularFunctions p.1 p.2
  | algebraMap c =>
    have h1 : (fun g ↦ f g (algebraMap k C c)) = algebraMap k (Δ → k) c := funext fun g ↦ (f g).ofConv.commutes c
    rw [h1]
    exact Subalgebra.algebraMap_mem _ c
  | add c c' _ _ hc hc' =>
    have h1 : (fun g ↦ f g (c + c')) = (fun g ↦ f g c) + fun g ↦ f g c' := funext fun g ↦ map_add (f g).ofConv c c'
    rw [h1]
    exact add_mem hc hc'
  | mul c c' _ _ hc hc' =>
    have h1 : (fun g ↦ f g (c * c')) = (fun g ↦ f g c) * fun g ↦ f g c' := funext fun g ↦ map_mul (f g).ofConv c c'
    rw [h1]
    exact mul_mem hc hc'

/-- The points of an integral group of finite type over an algebraically closed field form an irreducible group of matrices. -/
lemma isIrreducibleGroup_range [IsAlgClosed k] [Algebra.FiniteType k C] [IsDomain C] : P.ρ.range.IsIrreducibleGroup := by
  refine ExposeXII.isIrreducibleGroup_range fun f hf f' hf' x _ y _ hx hy ↦ ?_
  -- regular functions come from functions on the group
  have key (f : Pt k C k → k) (hf : f ∈ regularFunctions P.ρ) : ∃ c : C, ∀ p, f p = p c := by
    induction hf using Algebra.adjoin_induction with
    | mem f hf =>
      rcases hf with ⟨p, rfl⟩ | ⟨p, rfl⟩
      · exact ⟨P.a p.1 p.2, fun q ↦ P.ρ_apply q p.1 p.2⟩
      · exact ⟨HopfAlgebra.antipode k (P.a p.1 p.2), fun q ↦ P.ρ_apply q⁻¹ p.1 p.2⟩
    | algebraMap c => exact ⟨algebraMap k C c, fun q ↦ (q.ofConv.commutes c).symm⟩
    | add f f' _ _ hf hf' =>
      obtain ⟨c, hc⟩ := hf
      obtain ⟨c', hc'⟩ := hf'
      exact ⟨c + c', fun q ↦ by rw [Pi.add_apply, hc, hc']; exact (map_add q.ofConv c c').symm⟩
    | mul f f' _ _ hf hf' =>
      obtain ⟨c, hc⟩ := hf
      obtain ⟨c', hc'⟩ := hf'
      exact ⟨c * c', fun q ↦ by rw [Pi.mul_apply, hc, hc']; exact (map_mul q.ofConv c c').symm⟩
  obtain ⟨c, hc⟩ := key f hf
  obtain ⟨c', hc'⟩ := key f' hf'
  rw [hc] at hx
  rw [hc'] at hy
  have hc0 : c ≠ 0 := fun h ↦ hx (by rw [h]; exact map_zero x.ofConv)
  have hc0' : c' ≠ 0 := fun h ↦ hy (by rw [h]; exact map_zero y.ofConv)
  obtain ⟨z, hz⟩ := HopfRadical.exists_point (k := k) (mul_ne_zero hc0 hc0')
  rw [map_mul] at hz
  refine ⟨WithConv.toConv z, trivial, ?_, ?_⟩
  · rw [hc]
    exact left_ne_zero_of_mul hz
  · rw [hc']
    exact right_ne_zero_of_mul hz

/-- The closed subgroup of `Spec C` defined by a closed irreducible group `M` of points that is normal. -/
theorem exists_closedSubgroup [IsAlgClosed k] [Algebra.FiniteType k C] [IsDomain C] {M : Subgroup (GL (Fin P.N) k)} (hMle : M ≤ P.ρ.range) (hMi : M.IsIrreducibleGroup)
    (hM : M.IsZariskiClosed) (hMn : ∀ h ∈ P.ρ.range, ∀ g ∈ M, h * g * h⁻¹ ∈ M) : ∃ (D : Type u) (_ : CommRing D) (_ : HopfAlgebra k D) (π : C →ₐc[k] D),
      Function.Surjective π ∧ IsDomain D ∧ HopfNormal.IsNormal π ∧ (∀ c, π c = 0 ↔ ∀ p, P.ρ p ∈ M → p c = 0) ∧ ∀ p, P.ρ p ∈ M ↔ ∃ q : Pt k D k, res π q = p := by
  let S : Subgroup (Pt k C k) := M.comap P.ρ
  obtain ⟨D, _, _, π, hπ, hker, hlift, hsep⟩ := HopfRadical.exists_closure S
  -- irreducible
  have hdom : IsDomain D := by
    refine HopfRadical.isDomain_of_irreducible hπ hker fun c c' ⟨p, hp, hpc⟩ ⟨p', hp', hpc'⟩ ↦ ?_
    choose f hf using fun g : M ↦ hMle g.2
    let f' : M →* Pt k C k := MonoidHom.mk' f fun g h ↦ P.injective (by rw [map_mul, hf, hf, hf, MulMemClass.coe_mul])
    have hf' (g : M) : P.ρ (f' g) = g := hf g
    have hρ : P.ρ.comp f' = M.subtype := MonoidHom.ext fun g ↦ hf g
    have h1 := P.exists_regularFunction f' c
    have h2 := P.exists_regularFunction f' c'
    rw [hρ] at h1 h2
    have hfp (q : Pt k C k) (hq : P.ρ q ∈ M) : f' ⟨P.ρ q, hq⟩ = q := P.injective (hf' _)
    obtain ⟨z, -, hz, hz'⟩ := hMi _ h1 _ h2 ⟨P.ρ p, hp⟩ trivial ⟨P.ρ p', hp'⟩ trivial (by
      rw [hfp]
      exact hpc) (by
      rw [hfp]
      exact hpc')
    exact ⟨f' z, (by
      change P.ρ (f' z) ∈ M
      rw [hf']
      exact z.2), hz, hz'⟩
  refine ⟨D, inferInstance, inferInstance, π, hπ, hdom, HopfRadical.isNormal_closure hπ hker hsep fun g p hp ↦ ?_, hker, fun p ↦ ⟨fun hp ↦ hlift p hp, ?_⟩⟩
  · change P.ρ (g * p * g⁻¹) ∈ M
    rw [map_mul, map_mul, map_inv]
    exact hMn _ ⟨g, rfl⟩ _ hp
  · -- closed
    rintro ⟨q, rfl⟩
    refine (Subgroup.mem_matrixSet_iff (P.ρ (res π q))).mp (MvPolynomial.isZariskiClosed_iff.mp hM _ fun F hF ↦ ?_)
    let c : C := MvPolynomial.aeval (fun p : Fin P.N × Fin P.N ↦ P.a p.1 p.2) F
    have hc (p : Pt k C k) : MvPolynomial.eval (P.ρ p : Matrix (Fin P.N) (Fin P.N) k).coords F = p c := by
      have h1 : (p.ofConv.comp (MvPolynomial.aeval fun p : Fin P.N × Fin P.N ↦ P.a p.1 p.2)) = MvPolynomial.aeval (P.ρ p : Matrix (Fin P.N) (Fin P.N) k).coords := by
        refine MvPolynomial.algHom_ext fun i ↦ ?_
        rw [AlgHom.comp_apply, MvPolynomial.aeval_X, MvPolynomial.aeval_X]
        exact (P.ρ_apply p i.1 i.2).symm
      rw [← MvPolynomial.aeval_eq_eval]
      exact congr($h1.symm F)
    have h1 : π c = 0 := (hker c).mpr fun p hp ↦ by
      rw [← hc]
      exact MvPolynomial.mem_vanishingIdeal_iff_eval.mp hF _ ((Subgroup.mem_matrixSet_iff (P.ρ p)).mpr hp)
    rw [hc, res_apply, h1]
    exact map_zero q.ofConv

/-- A closed subgroup whose points are unipotent matrices for some flag is unipotent. -/
lemma isCounipotent_of_flag [IsAlgClosed k] {D : Type u} [CommRing D] [HopfAlgebra k D] [IsDomain D] [Algebra.FiniteType k D] {π : C →ₐc[k] D} (hπ : Function.Surjective π)
    {x : ℕ → Fin P.N → k} (hx : flagOf x P.N = ⊤) (h : ∀ q : Pt k D k, P.ρ (res π q) ∈ flagUnipotent x 1) : HopfUnipotent.IsCounipotent k D := by
  let a : Matrix (Fin P.N) (Fin P.N) D := P.a.map π
  have hΔ (i j) : Coalgebra.comul (R := k) (a i j) = ∑ l, a i l ⊗ₜ[k] a l j := by
    have h4 : Coalgebra.comul (R := k) (π (P.a i j)) = TensorProduct.map (π : C →ₗ[k] D) (π : C →ₗ[k] D) (Coalgebra.comul (R := k) (P.a i j)) :=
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
        (Algebra.adjoin k (Set.range fun p : Fin P.N × Fin P.N ↦ a p.1 p.2)).comap (π : C →ₐ[k] D) := by
      refine Algebra.adjoin_le ?_
      rintro _ ⟨p, rfl⟩
      exact Algebra.subset_adjoin (Set.mem_range.mpr ⟨p, rfl⟩)
    have hc : c ∈ Algebra.adjoin k (Set.range fun p : Fin P.N × Fin P.N ↦ P.a p.1 p.2) := by
      rw [P.adjoin]
      trivial
    exact hle hc
  have hmat (y : D →ₐ[k] k) : a.map y = (P.ρ (res π (WithConv.toConv y)) : Matrix (Fin P.N) (Fin P.N) k) := by
    ext i j
    rw [P.ρ_apply]
    rfl
  have huni (y : D →ₐ[k] k) (i : ℕ) (u : Fin P.N → k) (hu : u ∈ flagOf x i) : a.map y *ᵥ u - u ∈ flagOf x (i - 1) := by
    have h1 := (h (WithConv.toConv y)).2 i u hu
    rw [sub_mulVec, one_mulVec] at h1
    rw [hmat]
    exact h1
  obtain ⟨a', h1, h2, h3, h4, h5⟩ := exists_triangular_of_flag hΔ hε hgen hx fun y i u hu ↦ by
    have h1 := add_mem (flagOf_mono x (Nat.sub_le i 1) (huni y i u hu)) hu
    rwa [sub_add_cancel] at h1
  exact HopfUnipotent.isCounipotent_of_unitriangular h1 (h5 huni) (fun i j hij ↦ h3 i j hij) h4

end PointMatrices

section Torus

variable [IsAlgClosed k] {G : Grp (Over (Spec (.of k)))} [IsAffineHom G.X.hom] [Smooth G.X.hom]

/-- A maximal torus `K` of `G`, as a torus of matrices: the points of the torus are the points of `K`, and it is maximal among the tori of matrices in the group. -/
theorem exists_torusHom_of_maximal {K : SubgroupSections G (Over.mk (𝟙 (Spec (.of k))))} (hK : Maximal IsTorusSubgroup K) {C : Type u} [CommRing C] [HopfAlgebra k C]
    (eG : G ≅ specGrp k C) (P : PointMatrices (k := k) C) : ∃ (r : ℕ) (τ : (Fin r → kˣ) →* GL (Fin P.N) k), IsTorusHom τ ∧ (∀ t, τ t ∈ P.ρ.range) ∧
      (∀ p : Pt k C k, P.ρ p ∈ Set.range τ ↔ ptPoints eG p ∈ K.carrier (𝟙 _)) ∧
      ∀ {r' : ℕ} (τ' : (Fin r' → kˣ) →* GL (Fin P.N) k), IsTorusHom τ' → (∀ t, τ' t ∈ P.ρ.range) → (∀ t t', Commute (τ t) (τ' t')) → ∀ t', τ' t' ∈ Set.range τ := by
  have hinf := IsAlgClosed.instInfinite (K := k)
  obtain ⟨r, φ, rfl⟩ := exists_torusSections hK.1
  let ρ : FieldPoints k C →* GL (Fin P.N) k := P.ρ.comp (ptField C).symm.toMonoidHom
  have hρ (x : C →ₐ[k] k) (i j : Fin P.N) : (ρ (algPoint x) : Matrix (Fin P.N) (Fin P.N) k) i j = x (P.a i j) := by
    have h1 : (ptField C).symm (algPoint x) = WithConv.toConv x := (ptField C).symm_apply_eq.mpr rfl
    change (P.ρ ((ptField C).symm (algPoint x)) : Matrix (Fin P.N) (Fin P.N) k) i j = _
    rw [h1, P.ρ_apply]
  have hρ' (x : C →ₐ[k] k) : ρ (algPoint x) = P.ρ (WithConv.toConv x) := by
    have h1 : (ptField C).symm (algPoint x) = WithConv.toConv x := (ptField C).symm_apply_eq.mpr rfl
    change P.ρ ((ptField C).symm (algPoint x)) = _
    rw [h1]
  obtain ⟨τ, hτ, hτρ⟩ := exists_torusHom P.comul ρ hρ _ (isGroupAlgHom_coefHom (toDiagHom eG (torusIso k r) φ))
  let q (t : Fin r → kˣ) : Pt k C k := WithConv.toConv ((torusEval t).comp (coefHom (toDiagHom eG (torusIso k r) φ)))
  have hq (t) : τ t = P.ρ (q t) := (hτρ t).trans (hρ' _)
  have hqK (t) : ptPoints eG (q t) = φ.app (𝟙 _) (torusPoint t) := (app_torusPoint eG φ t).symm
  have hmem (p : Pt k C k) : P.ρ p ∈ Set.range τ ↔ ptPoints eG p ∈ (imageSections φ).carrier (𝟙 _) := by
    constructor
    · rintro ⟨t, ht⟩
      rw [hq] at ht
      rw [← P.injective ht, hqK]
      exact ⟨_, rfl⟩
    · rintro ⟨y, hy⟩
      obtain ⟨t, ht⟩ := exists_app_eq eG (torusIso k r) φ y
      refine ⟨t, ?_⟩
      have h1 : ptPoints eG (q t) = ptPoints eG p := ht.symm.trans hy
      rw [hq, (ptPoints eG).injective h1]
  refine ⟨r, τ, hτ, fun t ↦ ⟨q t, (hq t).symm⟩, hmem, fun {r'} τ' hτ' hτ'ρ hcomm t' ↦ ?_⟩
  -- a torus of matrices that commutes with `τ`
  obtain ⟨ψ, hψ, hτψ⟩ := exists_groupAlgHom_of_torusHom P.comul P.adjoin hρ hτ' fun t ↦ by
    obtain ⟨p, hp⟩ := hτ'ρ t
    refine ⟨ptField C p, ?_⟩
    rw [← hp]
    change P.ρ ((ptField C).symm (ptField C p)) = _
    rw [MulEquiv.symm_apply_apply]
  obtain ⟨φ', hφ'⟩ := exists_homSections_of_groupAlgHom eG ψ hψ
  obtain ⟨L, hL, hval, hepi⟩ := exists_torus_of_homSections φ'
  let q' (t : Fin r' → kˣ) : Pt k C k := WithConv.toConv ((torusEval t).comp ψ)
  have hq' (t) : τ' t = P.ρ (q' t) := (hτψ t).trans (hρ' _)
  have hqL (t) : ptPoints eG (q' t) = φ'.app (𝟙 _) (torusPoint t) := by
    rw [app_torusPoint eG, hφ']
    rfl
  have i1 : Smooth (Grp.mk (diagonalizableGroup (Spec (.of k)) (TorusChar.{u} r))).X.hom := smooth_torusChar _ r
  have i2 : Smooth (Grp.mk (diagonalizableGroup (Spec (.of k)) (TorusChar.{u} r'))).X.hom := smooth_torusChar _ r'
  have hφφ := commute_of_fieldPoints φ' φ fun y y' ↦ by
    obtain ⟨t, ht⟩ := exists_app_eq eG (torusIso k r') φ' y
    obtain ⟨t₂, ht₂⟩ := exists_app_eq eG (torusIso k r) φ y'
    have e1 : φ'.app (𝟙 _) y = ptPoints eG (q' t) := by
      rw [ht, hφ']
      rfl
    have e2 : φ.app (𝟙 _) y' = ptPoints eG (q t₂) := ht₂
    rw [e1, e2, ← map_mul, ← map_mul]
    refine congrArg _ (P.injective ?_)
    rw [map_mul, map_mul, ← hq, ← hq']
    exact (hcomm t₂ t).symm.eq
  have hle : L ≤ imageSections φ := le_of_commute (isMaximalTorus_of_maximal hK) hL fun Z f x y hx hy ↦ by
    obtain ⟨Z', j, z, hj, hz⟩ := hepi f x hx
    obtain ⟨z', rfl⟩ := hy
    rw [← cancel_epi j, MonObj.comp_mul, MonObj.comp_mul, ← hz, ← φ.app_comp]
    exact hφφ (j ≫ f) z (j ≫ z')
  rw [hq', hmem, hqL]
  exact hle _ (hval _ _)

variable [ConnectedSpace G.X.left]

/-- XIX 1.3.2, for the algebras of functions: let `K` be a maximal torus of `G`. There is an integral normal unipotent closed subgroup `C → D`, such that every rational point of `G` that
commutes with `K` is the product of a point of `K` and a point of this subgroup. -/
theorem exists_unipotentNormal_mul {K : SubgroupSections G (Over.mk (𝟙 (Spec (.of k))))} (hK : Maximal IsTorusSubgroup K) {C : Type u} [CommRing C] [HopfAlgebra k C]
    (eG : G ≅ specGrp k C) : ∃ (D : Type u) (_ : CommRing D) (_ : HopfAlgebra k D) (π : C →ₐc[k] D), Function.Surjective π ∧ IsDomain D ∧ HopfUnipotent.IsCounipotent k D ∧
      HopfNormal.IsNormal π ∧ ∀ g : Pt k C k, (∀ p : Pt k C k, ptPoints eG p ∈ K.carrier (𝟙 _) → Commute g p) →
        ∃ (p : Pt k C k) (q : Pt k D k), ptPoints eG p ∈ K.carrier (𝟙 _) ∧ g = p * res π q := by
  have hft : Algebra.FiniteType k C := finiteType_of_iso eG
  have hdom : IsDomain C := isDomain_of_specGrp_iso eG
  obtain ⟨P⟩ := exists_pointMatrices (k := k) C
  obtain ⟨r, τ, hτ, hτρ, hmem, hmax⟩ := exists_torusHom_of_maximal hK eG P
  obtain ⟨M, x, hMle, hMc, hMi, hMn, hMu, hx, hdec⟩ := Subgroup.exists_normal_unipotent P.isZariskiClosed P.isIrreducibleGroup_range hτ hτρ hmax
  obtain ⟨D, _, _, π, hπ, hD, hDn, -, hpt⟩ := P.exists_closedSubgroup hMle hMi hMc hMn
  have hftD : Algebra.FiniteType k D := Algebra.FiniteType.of_surjective (π : C →ₐ[k] D) hπ
  rw [Fintype.card_fin] at hx
  refine ⟨D, inferInstance, inferInstance, π, hπ, hD, P.isCounipotent_of_flag hπ hx fun q ↦ hMu ((hpt _).mpr ⟨q, rfl⟩), hDn, fun g hg ↦ ?_⟩
  obtain ⟨t, ht⟩ := hdec (P.ρ g) ⟨g, rfl⟩ fun t ↦ by
    obtain ⟨p, hp⟩ := hτρ t
    rw [← hp]
    exact (hg p ((hmem p).mp ⟨t, hp.symm⟩)).map P.ρ
  obtain ⟨p, hp⟩ := hτρ t
  rw [← hp, ← map_inv, ← map_mul] at ht
  obtain ⟨q, hq⟩ := (hpt _).mp ht
  refine ⟨p, q, (hmem p).mp ⟨t, hp.symm⟩, ?_⟩
  rw [hq, mul_inv_cancel_left]

/-- XIX 1.3.2: let `G` be a smooth connected affine group over an algebraically closed field, `K` a maximal torus of `G`, and `j : R ⟶ G` the unipotent radical. Every rational point of
the centralizer of `K` is the product of a point of `K` and a point of the unipotent radical. (SGA states this as an equality of group schemes `Centr(T) = T · (Centr(T) ∩ rad^u(G))`;
`Centr(T)` is smooth, so it is determined by its rational points.) -/
theorem exists_mul_of_mem_centralizer {K : SubgroupSections G (Over.mk (𝟙 (Spec (.of k))))} (hK : Maximal IsTorusSubgroup K) {R : Grp (Over (Spec (.of k)))} {j : R ⟶ G}
    (hmax : ∀ (U : Grp (Over (Spec (.of k)))) (i : U ⟶ G), IsConnectedUnipotentNormal i → ∃ v : U ⟶ R, v ≫ j = i) {g : Over.mk (𝟙 (Spec (.of k))) ⟶ G.X}
    (hg : g ∈ (centralizerSections K).carrier (𝟙 _)) : ∃ t ∈ K.carrier (𝟙 _), ∃ u : Over.mk (𝟙 (Spec (.of k))) ⟶ R.X, g = t * (u ≫ j.hom.hom) := by
  obtain ⟨C, _, _, ⟨eG⟩⟩ := exists_specGrp_iso (R := CommRingCat.of k) G
  obtain ⟨D, _, _, π, hπ, hD, hDu, hDn, hdec⟩ := exists_unipotentNormal_mul hK eG
  obtain ⟨D', _, _, π', hπ', hker, hU⟩ := exists_isConnectedUnipotentNormal eG (J := RingHom.ker (π : C →+* D)) ⟨D, inferInstance, inferInstance, π, hπ, rfl, hD, hDu, hDn⟩
  obtain ⟨v, hv⟩ := hmax _ _ hU
  obtain ⟨g, rfl⟩ := (ptPoints eG).surjective g
  obtain ⟨p, q, hp, hpq⟩ := hdec g fun p hp ↦ by
    have h1 := hg (𝟙 _) (ptPoints eG p) (by
      rw [Category.id_comp]
      exact hp)
    rw [Category.id_comp] at h1
    have h2 : ptPoints eG (g * p) = ptPoints eG (p * g) := by
      rw [map_mul, map_mul]
      exact h1
    exact (ptPoints eG).injective h2
  -- the point of the other model of the subgroup
  obtain ⟨q', hq'⟩ : ∃ q' : Pt k D' k, res π' q' = res π q := by
    have hle (c : C) (hc : c ∈ RingHom.ker (π' : C →+* D')) : (res π q).ofConv c = 0 := by
      rw [hker] at hc
      have h2 : π c = 0 := hc
      change q (π c) = 0
      rw [h2]
      exact map_zero q.ofConv
    exact ⟨WithConv.toConv (AlgHom.liftOfSurjective (π' : C →ₐ[k] D') hπ' (res π q).ofConv hle), pt_ext fun c ↦
      AlgHom.liftOfSurjective_apply (π' : C →ₐ[k] D') hπ' (res π q).ofConv hle c⟩
  have hcG : eG.inv ≫ eG.hom = 𝟙 _ := eG.inv_hom_id
  have h1 : ptPoints (Iso.refl (specGrp k D')) q' ≫ (grpHom π' ≫ eG.inv).hom.hom = ptPoints eG (res π' q') := ptPoints_comp eG (Iso.refl _) (by
    rw [Category.assoc, hcG, Category.comp_id]
    exact (Category.id_comp _).symm) q'
  refine ⟨ptPoints eG p, hp, ptPoints (Iso.refl (specGrp k D')) q' ≫ v.hom.hom, ?_⟩
  have h2 : v.hom.hom ≫ j.hom.hom = (grpHom π' ≫ eG.inv).hom.hom := congr(($hv).hom.hom)
  rw [Category.assoc, h2, h1, hq', ← map_mul, ← hpq]

omit [IsAffineHom G.X.hom] [Smooth G.X.hom] [ConnectedSpace G.X.left] in
/-- XIX 1.6.2 (ii), on rational points: in a reductive group, the rational points which commute with a maximal torus are in the torus. -/
theorem IsReductiveGroup.mem_of_mem_centralizer (hG : IsReductiveGroup G) {K : SubgroupSections G (Over.mk (𝟙 (Spec (.of k))))} (hK : Maximal IsTorusSubgroup K)
    {g : Over.mk (𝟙 (Spec (.of k))) ⟶ G.X} (hg : g ∈ (centralizerSections K).carrier (𝟙 _)) : g ∈ K.carrier (𝟙 _) := by
  have h1 := hG.isAffineHom
  have h2 := hG.smooth
  have h3 := hG.connectedSpace
  obtain ⟨R, j, hj, hmax⟩ := exists_unipotentRadical (G := G)
  obtain ⟨t, ht, u, hu⟩ := exists_mul_of_mem_centralizer hK hmax hg
  rw [hG.eq_one R j hj, MonObj.comp_one, _root_.mul_one] at hu
  rw [hu]
  exact ht

omit [IsAffineHom G.X.hom] [Smooth G.X.hom] [ConnectedSpace G.X.left] in
/-- XIX 1.6.2 (ii): in a reductive group over an algebraically closed field, a maximal torus is its own centralizer (as a group scheme). -/
theorem IsReductiveGroup.centralizer_eq (hG : IsReductiveGroup G) {K : SubgroupSections G (Over.mk (𝟙 (Spec (.of k))))} (hK : Maximal IsTorusSubgroup K) :
    centralizerSections K = K := by
  have h1 := hG.isAffineHom
  have h2 := hG.smooth
  have h3 := hG.connectedSpace
  refine le_antisymm ?_ (le_centralizerSections hK.1.1)
  obtain ⟨D, c, ⟨hcl, hsm, -⟩, hcr⟩ := exists_isCartanSubgroup (isMaximalTorus_of_maximal hK)
  obtain ⟨C, _, _, ⟨eG⟩⟩ := exists_specGrp_iso (R := CommRingCat.of k) G
  have haD : IsAffineHom D.X.hom := by
    rw [← Over.w c.hom.hom]
    infer_instance
  obtain ⟨D', _, _, ⟨eD⟩⟩ := exists_specGrp_iso (R := CommRingCat.of k) D
  have hftD : Algebra.FiniteType k D' := finiteType_of_iso eD
  obtain ⟨κ, hκ⟩ := exists_grpHom_eq (eD.inv ≫ c ≫ eG.hom)
  obtain ⟨M, _, ρ, hρ, -, hmem, -⟩ := exists_hopfAlgebra_of_isMultSubgroup eG hK.1.1
  -- the functions that are zero on the torus are zero on the centralizer
  have hker (x : C) (hx : ρ x = 0) : κ x = 0 := by
    have hredD : IsReduced D.X.left := isReduced_of_smooth D.X.hom
    have hred : _root_.IsReduced D' := by
      have i2 : IsIso eD.inv.hom.hom.left := isIso_left_of_grpIso eD.symm
      have h4 : IsReduced (specGrp k D').X.left := isReduced_of_isOpenImmersion eD.inv.hom.hom.left
      have h5 : IsReduced (Spec (.of D')) := h4
      exact (affine_isReduced_iff (.of D')).mp h5
    have hzero (q : D' →ₐ[k] k) : q (κ x) = 0 := by
      let q' : Pt k D' k := WithConv.toConv q
      have h4 : ptPoints eD q' ≫ c.hom.hom = ptPoints eG (res κ q') := ptPoints_comp eG eD hκ q'
      have h5 : ptPoints eG (res κ q') ∈ (centralizerSections K).carrier (𝟙 _) := by
        rw [← hcr, ← h4]
        exact ⟨_, rfl⟩
      have h6 := hG.mem_of_mem_centralizer hK h5
      let t : ExposeXI.specOver k k ⟶ Over.mk (𝟙 (Spec (.of k))) := fieldOverIso.hom
      have h7 : t ≫ ptPoints eG (res κ q') = ptEquiv k (res κ q') ≫ eG.inv.hom.hom := by
        rw [ptPoints_eq, fieldPointsHom_apply, Iso.hom_inv_id_assoc]
        rfl
      have h8 := K.comp_mem (𝟙 _) t _ h6
      rw [h7] at h8
      exact (hmem k (res κ q') (t ≫ 𝟙 _)).mp h8 x hx
    by_contra hne
    -- a nonzero element of a reduced algebra is not zero at some point
    obtain ⟨p, hp, hxp⟩ : ∃ p : Ideal D', p.IsPrime ∧ κ x ∉ p := by
      by_contra hall
      push Not at hall
      have h4 : κ x ∈ nilradical D' := by
        rw [nilradical_eq_sInf]
        exact Ideal.mem_sInf.mpr fun {p} hp ↦ hall p hp
      exact hne ((mem_nilradical.mp h4).eq_zero)
    have hdom : IsDomain (D' ⧸ p) := Ideal.Quotient.isDomain p
    have hft' : Algebra.FiniteType k (D' ⧸ p) := Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ k p) Ideal.Quotient.mk_surjective
    have hne' : Ideal.Quotient.mk p (κ x) ≠ 0 := fun h ↦ hxp (Ideal.Quotient.eq_zero_iff_mem.mp h)
    obtain ⟨y, hy⟩ := HopfRadical.exists_point (k := k) hne'
    exact hy (hzero (y.comp (Ideal.Quotient.mkₐ k p)))
  obtain ⟨v, hv⟩ := exists_fac_of_ker_le ρ hρ κ hker
  have huniv {Z : Over (Spec (.of k))} (f : Z ⟶ baseObj k) (z : Z ⟶ (specGrp k (MonoidAlgebra k M)).X) : z ≫ (grpHom ρ).hom.hom ≫ eG.inv.hom.hom ∈ K.carrier f := by
    let A := MonoidAlgebra k M
    let f₀ : (Spec (.of A)).asOver (Spec (.of k)) ⟶ baseObj k := Over.homMk (Spec.map (CommRingCat.ofHom (algebraMap k A))) (Category.comp_id _)
    have h4 : ptEquiv A (res ρ (gen k A)) ≫ eG.inv.hom.hom ∈ K.carrier f₀ := (hmem A _ f₀).mpr fun x hx ↦ hx
    have h5 : ptEquiv A (gen k A) = 𝟙 (specGrp k A).X := Over.OverMorphism.ext (Spec.map_id _)
    rw [← ptEquiv_res, h5, Category.id_comp] at h4
    have h6 := K.comp_mem f₀ z _ h4
    rwa [hom_baseObj_ext (z ≫ f₀) f] at h6
  intro Z f x hx
  rw [← hcr] at hx
  obtain ⟨y, rfl⟩ := hx
  have hκ' : (grpHom κ).hom.hom = eD.inv.hom.hom ≫ c.hom.hom ≫ eG.hom.hom.hom := congr(($hκ).hom.hom)
  have hv' : v.hom.hom ≫ (grpHom ρ).hom.hom = (grpHom κ).hom.hom := congr(($hv).hom.hom)
  have hcG : eG.hom.hom.hom ≫ eG.inv.hom.hom = 𝟙 _ := congr(($(eG.hom_inv_id)).hom.hom)
  have hcD : eD.hom.hom.hom ≫ eD.inv.hom.hom = 𝟙 _ := congr(($(eD.hom_inv_id)).hom.hom)
  have h4 : y ≫ c.hom.hom = (y ≫ eD.hom.hom.hom ≫ v.hom.hom) ≫ (grpHom ρ).hom.hom ≫ eG.inv.hom.hom := by
    rw [Category.assoc, Category.assoc, reassoc_of% hv', hκ', Category.assoc, Category.assoc, hcG, Category.comp_id, reassoc_of% hcD]
  have h5 : y ≫ c.hom.hom ∈ K.carrier f := by
    rw [h4]
    exact huniv f _
  exact h5

omit [IsAffineHom G.X.hom] [Smooth G.X.hom] [ConnectedSpace G.X.left] in
/-- XIX 1.6.2 (iii): a point of a reductive group, with values in any scheme over the field, that commutes with all points is in every maximal torus. -/
theorem IsReductiveGroup.mem_maximalTorus_of_central (hG : IsReductiveGroup G) {K : SubgroupSections G (Over.mk (𝟙 (Spec (.of k))))} (hK : Maximal IsTorusSubgroup K)
    {Z : Over (Spec (.of k))} (f : Z ⟶ Over.mk (𝟙 (Spec (.of k)))) {x : Z ⟶ G.X} (hx : ∀ ⦃Z' : Over (Spec (.of k))⦄ (h : Z' ⟶ Z) (y : Z' ⟶ G.X), Commute (h ≫ x) y) :
    x ∈ K.carrier f := by
  rw [← hG.centralizer_eq hK]
  exact fun Z' h y _ ↦ hx h y

omit [IsAffineHom G.X.hom] [Smooth G.X.hom] [ConnectedSpace G.X.left] in
/-- XIX 1.6.2 (iii): a central subgroup of a reductive group is diagonalizable. -/
theorem IsReductiveGroup.isDiagonalizable_of_central (hG : IsReductiveGroup G) {Z : Grp (Over (Spec (.of k)))} (i : Z ⟶ G) [IsClosedImmersion i.hom.hom.left]
    (hi : IsCentralHom i) : IsDiagonalizable Z := by
  have h1 := hG.isAffineHom
  have h2 := hG.smooth
  have h3 := hG.connectedSpace
  obtain ⟨L, hL, -⟩ := exists_subtorus_of_isAlgClosed (G := G) _ (𝟙 (Spec (.of k))) rfl
  obtain ⟨K, -, hK⟩ := exists_maximal_subtorus_ge hL
  obtain ⟨C, _, _, ⟨eG⟩⟩ := exists_specGrp_iso (R := CommRingCat.of k) G
  obtain ⟨M, _, ρ, hρ, -, hmem, hlift⟩ := exists_hopfAlgebra_of_isMultSubgroup eG hK.1.1
  let f : Z.X ⟶ baseObj k := Over.homMk Z.X.hom (Category.comp_id _)
  obtain ⟨y, hy⟩ := hlift Z.X f i.hom.hom (hG.mem_maximalTorus_of_central hK f fun Z' h y ↦ (hi h y).symm)
  have hcl₁ : IsClosedImmersion (grpHom ρ).hom.hom.left := IsClosedImmersion.spec_of_surjective _ hρ
  have hm₁ : Mono (grpHom ρ).hom.hom := (Over.forget _).mono_of_mono_map (inferInstanceAs (Mono (grpHom ρ).hom.hom.left))
  have hym : IsMonHom y := ExposeXVII.isMonHom_of_comp_mono (grpHom ρ) (i ≫ eG.hom) y hy
  let y' : Z ⟶ specGrp k (MonoidAlgebra k M) := Grp.ofHom (A := Z.X) (B := (specGrp k (MonoidAlgebra k M)).X) y
  have hycl : IsClosedImmersion y'.hom.hom.left := by
    have i1 := isIso_left_of_grpIso eG
    have h4 : IsClosedImmersion (y.left ≫ (grpHom ρ).hom.hom.left) := by
      have h5 : y.left ≫ (grpHom ρ).hom.hom.left = i.hom.hom.left ≫ eG.hom.hom.hom.left := congr(($hy).left)
      rw [h5]
      infer_instance
    exact IsClosedImmersion.of_comp_isClosedImmersion y.left (grpHom ρ).hom.hom.left
  have haZ : IsAffineHom Z.X.hom := by
    rw [← Over.w i.hom.hom]
    infer_instance
  obtain ⟨E, _, _, ⟨eZ⟩⟩ := exists_specGrp_iso (R := CommRingCat.of k) Z
  have i2 : IsIso eZ.inv.hom.hom.left := isIso_left_of_grpIso eZ.symm
  let y₂ : specGrp k E ⟶ specGrp k (MonoidAlgebra k M) := eZ.inv ≫ y'
  have hy₂ : IsClosedImmersion y₂.hom.hom.left := inferInstanceAs (IsClosedImmersion (eZ.inv.hom.hom.left ≫ y'.hom.hom.left))
  obtain ⟨N', _, hN'⟩ := exists_isSplitBy_of_isClosedImmersion y₂
  exact ⟨N', inferInstance, IsSplitBy.of_iso hN' eZ⟩

end Torus

end SGA.SGA3.ExposeXIX
