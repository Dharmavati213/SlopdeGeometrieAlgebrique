/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.LinearGroup.CentralTorusNilpotent
import SGA.SGA3.ExposeXII.ConnectedCentralizers
import SGA.SGA3.ExposeXIX.CentralizerReductive
import SGA.SGA3.ExposeXIX.SolvableRadical

/-!
# SGA 3, Exposé XIX, 1.6.2 (i) and 1.3.1: centralizers of tori, as group schemes

Let `k` be an algebraically closed field, `G` a smooth connected affine group over `k`, and `K` a subtorus of `G`.

* `exists_unipotent_flag_of_isCounipotent`: XVII 3.4 for a matrix. If `D` is unipotent and `m` is a matrix over `D` with `Δ(m_ij) = ∑ m_il ⊗ m_lj`, there is a complete flag
  on which every point of `D` acts by a unipotent matrix.
* `exists_pointMatrices_unipotent`: the rational points of a smooth connected unipotent closed subgroup of `G` form an irreducible solvable group of unipotent matrices.
* `IsReductiveGroup.isReductiveGroup_centralizer`: 1.6.2 (i). If `G` is reductive, the centralizer of `K` is reductive.
* `exists_fac_of_centralizer`: 1.3.1, the inclusion `rad^u(Centr(K)) ⊆ rad^u(G)`: every smooth connected unipotent normal closed subgroup of `Centr(K)` lies in the unipotent
  radical of `G`, as group schemes.
* `exists_fac_of_le_unipotentRadical`: 1.3.1, the other inclusion: a smooth connected closed subgroup of `Centr(K)` which is normal there and lies in the unipotent radical of `G`
  lies in the unipotent radical of `Centr(K)`.
-/

set_option backward.isDefEq.respectTransparency.types false

universe u

open CategoryTheory Limits Opposite AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory TensorProduct Matrix
open MonObj SGA.SGA3.ExposeVIII SGA.SGA3.ExposeIX SGA.SGA3.ExposeXI SGA.SGA3.ExposeXII GroupScheme HopfNormal
open SGA.SGA3.ExposeVIA (grpHom exists_grpHom_eq surjective_of_isClosedImmersion exists_fac_of_ker_le)
open SGA.SGA3.ExposeXVII (IsUnipotent finiteType_of_iso isIso_left_of_grpIso isUnipotent_iff_isCounipotent)

namespace SGA.SGA3.ExposeXIX

section Flag

variable {k : Type u} [Field k]

/-- The `j`-th column of a matrix, as a sum. -/
lemma sum_smul_single_eq_mulVec {n : ℕ} (A : Matrix (Fin n) (Fin n) k) (j : Fin n) : ∑ i, A i j • (Pi.single i 1 : Fin n → k) = A *ᵥ Pi.single j 1 := by
  ext l
  simp [Finset.sum_apply, Pi.single_apply]

/-- XVII 3.4, for a matrix: let `D` be a unipotent bialgebra over a field (3.5 (vi)), and `m` a matrix over `D` with `Δ(m_ij) = ∑ m_il ⊗ m_lj` and `ε(m_ij) = δ_ij`. There is a
complete flag of `k ^ n` such that every point `y` of `D` moves each step of the flag into the step below: `m(y) u - u` is one step lower than `u`. -/
theorem exists_unipotent_flag_of_isCounipotent {D : Type*} [CommRing D] [Bialgebra k D] (hD : HopfUnipotent.IsCounipotent k D) {n : ℕ} {m : Matrix (Fin n) (Fin n) D}
    (hΔ : ∀ i j, Coalgebra.comul (R := k) (m i j) = ∑ l, m i l ⊗ₜ[k] m l j) (hε : ∀ i j, Coalgebra.counit (R := k) (m i j) = if i = j then 1 else 0) :
    ∃ x : ℕ → Fin n → k, flagOf x n = ⊤ ∧ ∀ (y : D →ₐ[k] k) (i : ℕ), ∀ u ∈ flagOf x i, m.map y *ᵥ u - u ∈ flagOf x (i - 1) := by
  classical
  let V := Fin n → k
  let e : Module.Basis (Fin n) k V := Pi.basisFun k (Fin n)
  -- the representation
  let ρ : V →ₗ[k] V ⊗[k] D := e.constr k fun j ↦ ∑ i, e i ⊗ₜ[k] m i j
  have hρe (j : Fin n) : ρ (e j) = ∑ i, e i ⊗ₜ[k] m i j := e.constr_basis k _ j
  have hρ (v : V) : TensorProduct.assoc k V D D (ρ.rTensor D (ρ v)) = (Coalgebra.comul (R := k) (A := D)).lTensor V (ρ v) := by
    have h1 : (TensorProduct.assoc k V D D).toLinearMap ∘ₗ ρ.rTensor D ∘ₗ ρ = (Coalgebra.comul (R := k) (A := D)).lTensor V ∘ₗ ρ := e.ext fun j ↦ by
      rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply, hρe, map_sum, map_sum, map_sum]
      simp only [LinearMap.rTensor_tmul, LinearMap.lTensor_tmul, hρe, hΔ, TensorProduct.sum_tmul, TensorProduct.tmul_sum, map_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun l _ ↦ TensorProduct.assoc_tmul _ _ _
    exact LinearMap.congr_fun h1 v
  have hρε (v : V) : TensorProduct.rid k V ((Coalgebra.counit (R := k) (A := D)).lTensor V (ρ v)) = v := by
    have h1 : (TensorProduct.rid k V).toLinearMap ∘ₗ (Coalgebra.counit (R := k) (A := D)).lTensor V ∘ₗ ρ = LinearMap.id := e.ext fun j ↦ by
      rw [LinearMap.comp_apply, LinearMap.comp_apply, hρe, map_sum, map_sum, Finset.sum_eq_single_of_mem j (Finset.mem_univ j) fun i _ hi ↦ ?_]
      · rw [LinearMap.lTensor_tmul, hε, ite_eq_left rfl]
        exact (TensorProduct.rid_tmul _ _).trans (one_smul k _)
      · rw [LinearMap.lTensor_tmul, hε, ite_eq_right hi, TensorProduct.tmul_zero, map_zero]
    exact LinearMap.congr_fun h1 v
  obtain ⟨b, hb⟩ := HopfUnipotent.exists_flag hD n ρ hρ hρε (by rw [Module.finrank_fin_fun])
  -- a point acts by the matrix of its values
  have hact (y : D →ₐ[k] k) (v : V) : TensorProduct.rid k V ((y : D →ₗ[k] k).lTensor V (ρ v)) = m.map y *ᵥ v := by
    have h1 : (TensorProduct.rid k V).toLinearMap ∘ₗ (y : D →ₗ[k] k).lTensor V ∘ₗ ρ = Matrix.mulVecLin (m.map y) := e.ext fun j ↦ by
      rw [LinearMap.comp_apply, LinearMap.comp_apply, hρe, map_sum, map_sum]
      have h2 (i : Fin n) : TensorProduct.rid k V ((y : D →ₗ[k] k).lTensor V (e i ⊗ₜ[k] m i j)) = y (m i j) • e i :=
        (congrArg (TensorProduct.rid k V) (LinearMap.lTensor_tmul _ _ _ _)).trans (TensorProduct.rid_tmul _ _)
      have he (i : Fin n) : e i = Pi.single i 1 := Pi.basisFun_apply k (Fin n) i
      refine (Finset.sum_congr rfl fun i _ ↦ h2 i).trans ?_
      show ∑ i, y (m i j) • (e i : Fin n → k) = Matrix.mulVec (m.map y) (e j)
      simp only [he]
      exact sum_smul_single_eq_mulVec (m.map y) j
    exact LinearMap.congr_fun h1 v
  have hstep (y : D →ₐ[k] k) (j : Fin n) : m.map y *ᵥ b j - b j ∈ Submodule.span k (b '' {i | i < j}) := by
    have h1 := HopfUnipotent.rid_lTensor_mem (hb j) (y : D →ₗ[k] k)
    rw [map_sub, map_sub, hact, LinearMap.lTensor_tmul, TensorProduct.rid_tmul, show (y : D →ₗ[k] k) 1 = 1 from map_one y, one_smul] at h1
    exact h1
  -- the flag
  let x : ℕ → Fin n → k := fun i ↦ if h : i < n then b ⟨i, h⟩ else 0
  have hmem (j : Fin n) : b j ∈ flagOf x (j.val + 1) := by
    have h1 : x j.val = b j := by simp [x, j.isLt]
    rw [← h1]
    exact mem_flagOf_succ x j.val
  refine ⟨x, ?_, fun y ↦ ?_⟩
  · refine top_unique ?_
    rw [← b.span_eq]
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨j, rfl⟩
    exact flagOf_mono x (by omega : j.val + 1 ≤ n) (hmem j)
  · let f : V →ₗ[k] V := Matrix.mulVecLin (m.map y) - LinearMap.id
    have hf (u : V) : f u = m.map y *ᵥ u - u := rfl
    have key (i : ℕ) : flagOf x i ≤ (flagOf x (i - 1)).comap f := by
      induction i with
      | zero => exact bot_le
      | succ i ih =>
        rw [flagOf_succ]
        refine sup_le (ih.trans (Submodule.comap_mono (flagOf_mono x (by omega)))) ?_
        rw [Submodule.span_singleton_le_iff_mem, Submodule.mem_comap, hf, Nat.add_sub_cancel]
        by_cases hi : i < n
        · have h1 : x i = b ⟨i, hi⟩ := by simp [x, hi]
          rw [h1]
          refine Submodule.span_le.mpr ?_ (hstep y ⟨i, hi⟩)
          rintro _ ⟨j, hj, rfl⟩
          exact flagOf_mono x (Nat.succ_le_of_lt (show j.val < i from hj)) (hmem j)
        · have h1 : x i = 0 := by simp [x, hi]
          rw [h1, Matrix.mulVec_zero, sub_zero]
          exact zero_mem _
    exact fun i u hu ↦ key i hu

/-- A matrix which moves each step of a flag into the step below is in the unipotent part of the stabilizer of the flag. -/
lemma mem_flagUnipotent_of_sub_mem {n : ℕ} {x : ℕ → Fin n → k} {g : GL (Fin n) k} (h : ∀ i, ∀ u ∈ flagOf x i, (g : Matrix (Fin n) (Fin n) k) *ᵥ u - u ∈ flagOf x (i - 1)) :
    g ∈ flagUnipotent x 1 := by
  refine ⟨mem_flagStabilizer.mpr fun i u hu ↦ ?_, fun i u hu ↦ ?_⟩
  · have h1 := add_mem (flagOf_mono x (Nat.sub_le i 1) (h i u hu)) hu
    rw [sub_add_cancel] at h1
    exact h1
  · rw [Matrix.sub_mulVec, Matrix.one_mulVec]
    exact h i u hu

/-- The elements of the unipotent part of the stabilizer of a complete flag are unipotent matrices. -/
lemma pow_sub_one_eq_zero_of_mem_flagUnipotent {n : ℕ} {x : ℕ → Fin n → k} (hx : flagOf x n = ⊤) {g : GL (Fin n) k} (hg : g ∈ flagUnipotent x 1) :
    ((g : Matrix (Fin n) (Fin n) k) - 1) ^ n = 0 :=
  eq_zero_of_mem_flagShift hx (pow_mem_flagShift hg.2 n)

end Flag

variable {k : Type u} [Field k] [IsAlgClosed k]

section Points

variable {G : Grp (Over (Spec (.of k)))} [IsAffineHom G.X.hom] {C : Type u} [CommRing C] [HopfAlgebra k C]

/-- The rational points of a smooth connected unipotent closed subgroup `j : U ⟶ G`, as matrices: they come from a quotient `π : C → E` of the functions on `G`, and they form
an irreducible solvable group of unipotent matrices. -/
theorem exists_pointMatrices_unipotent (eG : G ≅ specGrp k C) (P : PointMatrices (k := k) C) {U : Grp (Over (Spec (.of k)))} (j : U ⟶ G) [IsClosedImmersion j.hom.hom.left]
    [Smooth U.X.hom] [ConnectedSpace U.X.left] (hU : IsUnipotent U) :
    ∃ (E : Type u) (_ : CommRing E) (_ : HopfAlgebra k E) (eU : U ≅ specGrp k E) (π : C →ₐc[k] E), grpHom π = eU.inv ≫ j ≫ eG.hom ∧ Function.Surjective π ∧
      (P.ρ.comp (res π)).range.IsIrreducibleGroup ∧ Group.IsSolvable (P.ρ.comp (res π)).range ∧
      ∀ h ∈ (P.ρ.comp (res π)).range, ((h : Matrix (Fin P.N) (Fin P.N) k) - 1) ^ P.N = 0 := by
  have haU : IsAffineHom U.X.hom := by
    rw [← Over.w j.hom.hom]
    infer_instance
  obtain ⟨E, _, _, ⟨eU⟩⟩ := exists_specGrp_iso (R := CommRingCat.of k) U
  have hftE : Algebra.FiniteType k E := finiteType_of_iso eU
  have hdomE : IsDomain E := ExposeXII.isDomain_of_specGrp_iso eU
  obtain ⟨π, hπ⟩ := exists_grpHom_eq (eU.inv ≫ j ≫ eG.hom)
  have i1 := isIso_left_of_grpIso eG
  have i2 : IsIso eU.inv.hom.hom.left := isIso_left_of_grpIso eU.symm
  have hcl : IsClosedImmersion (grpHom π).hom.hom.left := by
    rw [hπ]
    change IsClosedImmersion (eU.inv.hom.hom.left ≫ j.hom.hom.left ≫ eG.hom.hom.hom.left)
    infer_instance
  have hsurj : Function.Surjective π := by
    have h1 : IsClosedImmersion (Spec.map (CommRingCat.ofHom (π : C →+* E))) := hcl
    exact surjective_of_isClosedImmersion (CommRingCat.ofHom (π : C →+* E))
  have hcu : HopfUnipotent.IsCounipotent k E := (isUnipotent_iff_isCounipotent eU).mp hU
  -- the matrix over `E`
  let a : Matrix (Fin P.N) (Fin P.N) E := P.a.map π
  have hΔ (i j) : Coalgebra.comul (R := k) (a i j) = ∑ l, a i l ⊗ₜ[k] a l j := by
    have h4 : Coalgebra.comul (R := k) (π (P.a i j)) = TensorProduct.map (π : C →ₗ[k] E) (π : C →ₗ[k] E) (Coalgebra.comul (R := k) (P.a i j)) :=
      (CoalgHomClass.map_comp_comul_apply π (P.a i j)).symm
    change Coalgebra.comul (R := k) (π (P.a i j)) = _
    rw [h4, P.comul, map_sum]
    rfl
  have hε (i j) : Coalgebra.counit (R := k) (a i j) = if i = j then 1 else 0 := by
    change Coalgebra.counit (R := k) (π (P.a i j)) = _
    rw [CoalgHomClass.counit_comp_apply, P.counit]
  have hgen : Algebra.adjoin k (Set.range fun p : Fin P.N × Fin P.N ↦ a p.1 p.2) = ⊤ := by
    refine top_unique fun d _ ↦ ?_
    obtain ⟨c, rfl⟩ := hsurj d
    have hle : Algebra.adjoin k (Set.range fun p : Fin P.N × Fin P.N ↦ P.a p.1 p.2) ≤
        (Algebra.adjoin k (Set.range fun p : Fin P.N × Fin P.N ↦ a p.1 p.2)).comap (π : C →ₐ[k] E) := by
      refine Algebra.adjoin_le ?_
      rintro _ ⟨p, rfl⟩
      exact Algebra.subset_adjoin (Set.mem_range.mpr ⟨p, rfl⟩)
    have hc : c ∈ Algebra.adjoin k (Set.range fun p : Fin P.N × Fin P.N ↦ P.a p.1 p.2) := by
      rw [P.adjoin]
      trivial
    exact hle hc
  -- the points of `E` as matrices
  obtain ⟨ρ, hρ, hρinj, hρcl⟩ := ExposeXII.exists_matrixHom hΔ hε hgen
  let P' : PointMatrices (k := k) E :=
    { N := P.N
      a := a
      comul := hΔ
      counit := hε
      adjoin := hgen
      ρ := ρ.comp (ptField E).toMonoidHom
      ρ_apply := fun p i j ↦ hρ _ i j
      injective := hρinj.comp (ptField E).injective
      isZariskiClosed := by
        have h1 : (ρ.comp (ptField E).toMonoidHom).range = ρ.range := by
          refine le_antisymm ?_ ?_
          · rintro _ ⟨p, rfl⟩
            exact ⟨_, rfl⟩
          · rintro _ ⟨p, rfl⟩
            obtain ⟨q, rfl⟩ := (ptField E).surjective p
            exact ⟨q, rfl⟩
        rw [h1]
        exact hρcl }
  have hP' : P'.ρ = P.ρ.comp (res π) := MonoidHom.ext fun q ↦ Units.ext (Matrix.ext fun i j ↦ by
    rw [P'.ρ_apply, MonoidHom.comp_apply, P.ρ_apply]
    rfl)
  -- the flag
  obtain ⟨x, hx, hflag⟩ := exists_unipotent_flag_of_isCounipotent hcu hΔ hε
  have hle : (P.ρ.comp (res π)).range ≤ flagUnipotent x 1 := by
    rintro _ ⟨q, rfl⟩
    refine mem_flagUnipotent_of_sub_mem fun i u hu ↦ ?_
    have h1 : ((P.ρ.comp (res π) q : GL (Fin P.N) k) : Matrix (Fin P.N) (Fin P.N) k) = a.map q.ofConv := by
      rw [← hP']
      ext i j
      rw [P'.ρ_apply]
      rfl
    rw [h1]
    exact hflag q.ofConv i u hu
  have hnil : Group.IsNilpotent (P.ρ.comp (res π)).range :=
    Subgroup.isNilpotent_of_unipotent_mul_central hx fun b hb ↦ ⟨1, one_mem _, fun a _ ↦ Commute.one_left a, by
      rw [inv_one, _root_.mul_one]
      exact hle hb⟩
  refine ⟨E, inferInstance, inferInstance, eU, π, hπ, hsurj, ?_, inferInstance, fun h hh ↦ pow_sub_one_eq_zero_of_mem_flagUnipotent hx (hle hh)⟩
  rw [← hP']
  exact P'.isIrreducibleGroup_range

end Points

section Centralizer

variable {G : Grp (Over (Spec (.of k)))} [IsAffineHom G.X.hom] [Smooth G.X.hom] {K : SubgroupSections G (Over.mk (𝟙 (Spec (.of k))))} (hK : IsTorusSubgroup K)
  {D : Grp (Over (Spec (.of k)))} (c : D ⟶ G) [IsClosedImmersion c.hom.hom.left] (hc : rangeSections c (Over.mk (𝟙 (Spec (.of k)))) = centralizerSections K)

include hK hc in
/-- The rational points of a smooth connected unipotent normal closed subgroup `i : U ⟶ D` of the centralizer `D` of `K`, as matrices: they form an irreducible solvable group
of unipotent matrices, which commute with `K` and are normalized by every point of `G` that commutes with `K`. These are the hypotheses of `exists_normal_of_centralizer`. -/
theorem exists_pointMatrices_of_centralizer {C : Type u} [CommRing C] [HopfAlgebra k C] (eG : G ≅ specGrp k C) (P : PointMatrices (k := k) C) {U : Grp (Over (Spec (.of k)))}
    (i : U ⟶ D) (hi : IsConnectedUnipotentNormal i) :
    ∃ (E : Type u) (_ : CommRing E) (_ : HopfAlgebra k E) (eU : U ≅ specGrp k E) (π : C →ₐc[k] E), grpHom π = eU.inv ≫ (i ≫ c) ≫ eG.hom ∧ Function.Surjective π ∧
      (P.ρ.comp (res π)).range.IsIrreducibleGroup ∧ Group.IsSolvable (P.ρ.comp (res π)).range ∧
      (∀ h ∈ (P.ρ.comp (res π)).range, ((h : Matrix (Fin P.N) (Fin P.N) k) - 1) ^ P.N = 0) ∧
      (∀ h ∈ (P.ρ.comp (res π)).range, ∀ p : Pt k C k, ptPoints eG p ∈ K.carrier (𝟙 _) → Commute h (P.ρ p)) ∧
      ∀ g : Pt k C k, (∀ p : Pt k C k, ptPoints eG p ∈ K.carrier (𝟙 _) → Commute (P.ρ g) (P.ρ p)) →
        ∀ h ∈ (P.ρ.comp (res π)).range, P.ρ g * h * (P.ρ g)⁻¹ ∈ (P.ρ.comp (res π)).range := by
  have hcl := hi.isClosedImmersion
  have hsm := hi.smooth
  have hcon := hi.connectedSpace
  have hclj : IsClosedImmersion (i ≫ c).hom.hom.left := by
    change IsClosedImmersion (i.hom.hom.left ≫ c.hom.hom.left)
    infer_instance
  obtain ⟨E, _, _, eU, π, hπ, hsurj, hRi, hRs, hRu⟩ := exists_pointMatrices_unipotent eG P (i ≫ c) hi.isUnipotent
  obtain ⟨r, φ, rfl⟩ := exists_torusSections hK
  have hpt (q : Pt k E k) : (ptPoints eU q ≫ i.hom.hom) ≫ c.hom.hom = ptPoints eG (res π q) := by
    rw [Category.assoc]
    exact ptPoints_comp eG eU hπ q
  refine ⟨E, inferInstance, inferInstance, eU, π, hπ, hsurj, hRi, hRs, hRu, ?_, ?_⟩
  · -- the points commute with the torus
    rintro _ ⟨q, rfl⟩ p hp
    have h1 : ptPoints eG (res π q) ∈ (centralizerSections (imageSections φ)).carrier (𝟙 _) := by
      rw [← hc]
      exact ⟨ptPoints eU q ≫ i.hom.hom, hpt q⟩
    have h2 := h1 (𝟙 _) (ptPoints eG p) (by
      rw [Category.id_comp]
      exact hp)
    rw [Category.id_comp] at h2
    have h3 := (h2.map (ptPoints eG).symm).map P.ρ
    simpa only [MulEquiv.symm_apply_apply, MonoidHom.comp_apply] using h3
  · -- the points that commute with the torus normalize the group
    rintro g hg _ ⟨q, rfl⟩
    have h1 : ptPoints eG g ∈ (centralizerSections (imageSections φ)).carrier (𝟙 _) := mem_centralizerSections_of_fieldPoints φ _ fun y ↦ by
      have h2 := hg ((ptPoints eG).symm (φ.app (𝟙 _) y)) (by
        rw [MulEquiv.apply_symm_apply]
        exact ⟨y, rfl⟩)
      have h3 : Commute g ((ptPoints eG).symm (φ.app (𝟙 _) y)) := P.injective (by rw [map_mul, map_mul]; exact h2)
      have h4 := h3.map (ptPoints eG)
      rw [MulEquiv.apply_symm_apply] at h4
      exact h4
    rw [← hc] at h1
    obtain ⟨d, hd⟩ := h1
    have hn : d * (ptPoints eU q ≫ i.hom.hom) * d⁻¹ ∈ (rangeFunctor i.hom.hom).obj (op (Over.mk (𝟙 (Spec (.of k))))) :=
      (hi.isNormal (op (Over.mk (𝟙 (Spec (.of k)))))).conj_mem _ ⟨ptPoints eU q, rfl⟩ d
    obtain ⟨u', hu'⟩ := (mem_rangeFunctor_iff _ _).mp hn
    obtain ⟨q', rfl⟩ := (ptPoints eU).surjective u'
    refine ⟨q', ?_⟩
    rw [MonoidHom.comp_apply, MonoidHom.comp_apply, ← map_inv, ← map_mul, ← map_mul]
    refine congrArg P.ρ ((ptPoints eG).injective ?_)
    rw [map_mul, map_mul, map_inv, ← hpt q', ← hpt q, ← hd, hu', MonObj.mul_comp, MonObj.mul_comp, GrpObj.inv_comp]
    rfl

include hK hc in
/-- XIX 1.6.2 (i): let `G` be a reductive group over an algebraically closed field, and `K` a subtorus. The centralizer of `K` is reductive. (SGA: for every subtorus `Q`,
`Centr(Q)` is reductive. Here the centralizer is a closed subgroup `c : D ⟶ G` whose points are the points of `G` that centralize `K`; smoothness of `D` is a hypothesis. XI 5.3
gives such a smooth `D`, `exists_centralizerScheme`.) -/
theorem IsReductiveGroup.isReductiveGroup_centralizer [ConnectedSpace G.X.left] (hG : IsReductiveGroup G) [Smooth D.X.hom] : IsReductiveGroup D := by
  have haD : IsAffineHom D.X.hom := by
    rw [← Over.w c.hom.hom]
    infer_instance
  refine ⟨haD, inferInstance, connectedSpace_centralizer hK c hc, fun U i hi ↦ ?_⟩
  have hsm := hi.smooth
  obtain ⟨C, _, _, ⟨eG⟩⟩ := exists_specGrp_iso (R := CommRingCat.of k) G
  have hft : Algebra.FiniteType k C := finiteType_of_iso eG
  obtain ⟨P⟩ := exists_pointMatrices (k := k) C
  obtain ⟨E, _, _, eU, π, hπ, -, hRi, hRs, hRu, hRc, hRn⟩ := exists_pointMatrices_of_centralizer hK c hc eG P i hi
  have hR := hG.eq_bot_of_centralizer hK eG P (R := (P.ρ.comp (res π)).range) (fun _ ⟨q, hq⟩ ↦ ⟨res π q, hq⟩) hRc hRn hRi hRs fun h hh ↦ ⟨P.N, hRu h hh⟩
  have hmono : Mono c.hom.hom := Over.mono_of_mono_left _
  have hred : IsReduced U.X.left := isReduced_of_smooth U.X.hom
  refine hom_ext_of_fieldPoints fun p ↦ ?_
  obtain ⟨q, rfl⟩ := (ptPoints eU).surjective p
  rw [MonObj.comp_one]
  refine (cancel_mono c.hom.hom).mp ?_
  have hpt : (ptPoints eU q ≫ i.hom.hom) ≫ c.hom.hom = ptPoints eG (res π q) := by
    rw [Category.assoc]
    exact ptPoints_comp eG eU hπ q
  have h1 : P.ρ (res π q) ∈ (P.ρ.comp (res π)).range := ⟨q, rfl⟩
  rw [hR, Subgroup.mem_bot, ← map_one P.ρ] at h1
  rw [hpt, P.injective h1, map_one, MonObj.one_comp]

include hK hc in
/-- XIX 1.3.1, the inclusion `rad^u(Centr(K)) ⊆ rad^u(G)`, as group schemes: let `j : R ⟶ G` be the unipotent radical of `G`. Every smooth connected unipotent normal closed
subgroup `i : U ⟶ D` of the centralizer `D` of `K` lies in `R`. (SGA: `rad^u(Centr(Q)) = rad^u(G) ∩ Centr(Q)`, and the intersection is smooth and connected by 1.4. This is
the inclusion `⊆`; the other one is `exists_fac_of_le_unipotentRadical`. Here the centralizer is a closed subgroup `c : D ⟶ G` whose points are the points of `G` that
centralize `K`.) -/
theorem exists_fac_of_centralizer [ConnectedSpace G.X.left] {U : Grp (Over (Spec (.of k)))} (i : U ⟶ D) (hi : IsConnectedUnipotentNormal i) {R : Grp (Over (Spec (.of k)))}
    {j : R ⟶ G} (hj : IsConnectedUnipotentNormal j) (hmax : ∀ (U : Grp (Over (Spec (.of k)))) (i : U ⟶ G), IsConnectedUnipotentNormal i → ∃ v : U ⟶ R, v ≫ j = i) :
    ∃ v : U ⟶ R, v ≫ j = i ≫ c := by
  have hsm := hi.smooth
  have hcon := hi.connectedSpace
  have hcl := hi.isClosedImmersion
  have haU : IsAffineHom U.X.hom := by
    rw [← Over.w (i ≫ c).hom.hom]
    change IsAffineHom ((i.hom.hom.left ≫ c.hom.hom.left) ≫ G.X.hom)
    infer_instance
  obtain ⟨C, _, _, ⟨eG⟩⟩ := exists_specGrp_iso (R := CommRingCat.of k) G
  have hft : Algebra.FiniteType k C := finiteType_of_iso eG
  obtain ⟨P⟩ := exists_pointMatrices (k := k) C
  obtain ⟨E, _, _, eU, π, hπ, -, hRi, hRs, hRu, hRc, hRn⟩ := exists_pointMatrices_of_centralizer hK c hc eG P i hi
  have hftE : Algebra.FiniteType k E := finiteType_of_iso eU
  have hdomE : IsDomain E := ExposeXII.isDomain_of_specGrp_iso eU
  obtain ⟨U', i', hi', hpt'⟩ := exists_normal_of_centralizer hK eG P (R := (P.ρ.comp (res π)).range) (fun _ ⟨q, hq⟩ ↦ ⟨res π q, hq⟩) hRc hRn hRi hRs
    fun h hh ↦ ⟨P.N, hRu h hh⟩
  obtain ⟨v', hv'⟩ := hmax U' i' hi'
  obtain ⟨ER, _, _, eR, ρ, hρ, hρs, -⟩ := exists_isUnipotentNormal eG hj
  -- the functions that vanish on `R` vanish on `U`
  obtain ⟨w, hw⟩ := exists_fac_of_ker_le ρ hρs π fun x hx ↦ by
    by_contra hne
    obtain ⟨z, hz⟩ := HopfRadical.exists_point (k := k) hne
    obtain ⟨y, hy⟩ := hpt' (res π (WithConv.toConv z)) ⟨WithConv.toConv z, rfl⟩
    obtain ⟨q'', hq''⟩ := (ptPoints eR).surjective (y ≫ v'.hom.hom)
    have h1 : ptPoints eR q'' ≫ j.hom.hom = ptPoints eG (res ρ q'') := ptPoints_comp eG eR hρ q''
    have h2 : res ρ q'' = res π (WithConv.toConv z) := by
      refine (ptPoints eG).injective ?_
      rw [← h1, hq'', Category.assoc, ← hy]
      exact congrArg (y ≫ ·) congr(($hv').hom.hom)
    have h3 := congrArg (fun p : Pt k C k ↦ p x) h2
    simp only [res_apply, hx, map_zero] at h3
    exact hz h3.symm
  refine ⟨eU.hom ≫ w ≫ eR.inv, ?_⟩
  have h1 : eR.inv ≫ j = grpHom ρ ≫ eG.inv := by
    rw [hρ, Category.assoc, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  rw [Category.assoc, Category.assoc, h1, reassoc_of% hw, hπ, Category.assoc, Category.assoc, Iso.hom_inv_id, Category.comp_id, Iso.hom_inv_id_assoc]

omit [IsAlgClosed k] [IsAffineHom G.X.hom] [Smooth G.X.hom] in
/-- XIX 1.3.1, the inclusion `rad^u(G) ∩ Centr(K) ⊆ rad^u(Centr(K))`, for smooth connected subgroups: a smooth connected closed subgroup `l : V ⟶ D` of the centralizer, normal
in `D`, whose image in `G` lies in the unipotent radical `j : R ⟶ G`, lies in the unipotent radical `jD : RD ⟶ D` of `D`. (SGA applies this to the intersection itself, which is
smooth and connected by 1.4. 1.4 is `exists_invariants` and `connectedSpace_invariants` in `TorusInvariants`, and the equality is
`exists_unipotentRadical_centralizer` in `CentralizerUnipotentRadical`. Nothing about `K` is used: the statement holds for every closed subgroup `D`.) -/
theorem exists_fac_of_le_unipotentRadical {V : Grp (Over (Spec (.of k)))} (l : V ⟶ D) [IsClosedImmersion l.hom.hom.left] [Smooth V.X.hom] [ConnectedSpace V.X.left]
    (hl : (rangeFunctor l.hom.hom).IsNormal) {R : Grp (Over (Spec (.of k)))} {j : R ⟶ G} (hj : IsConnectedUnipotentNormal j) (w : V ⟶ R) (hw : w ≫ j = l ≫ c)
    {RD : Grp (Over (Spec (.of k)))} {jD : RD ⟶ D}
    (hmax : ∀ (U : Grp (Over (Spec (.of k)))) (i : U ⟶ D), IsConnectedUnipotentNormal i → ∃ v : U ⟶ RD, v ≫ jD = i) : ∃ v : V ⟶ RD, v ≫ jD = l := by
  have hjc := hj.isClosedImmersion
  have hcomp : IsClosedImmersion (w.hom.hom.left ≫ j.hom.hom.left) := by
    change IsClosedImmersion (w ≫ j).hom.hom.left
    rw [hw]
    change IsClosedImmersion (l.hom.hom.left ≫ c.hom.hom.left)
    infer_instance
  have hwc : IsClosedImmersion w.hom.hom.left := IsClosedImmersion.of_comp_isClosedImmersion w.hom.hom.left j.hom.hom.left
  exact hmax V l ⟨inferInstance, inferInstance, inferInstance, hj.isUnipotent.subgroup w, hl⟩

end Centralizer

end SGA.SGA3.ExposeXIX
