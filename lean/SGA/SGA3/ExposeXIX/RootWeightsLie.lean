/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA3.ExposeXII.RootsReductiveCentre
import SGA.Foundations.GroupScheme.LieAdjointTorus
import SGA.Foundations.GroupScheme.LieCotangent
import SGA.SGA3.ExposeXIX.RootDecomposition



/-!
# SGA 3, Exposé XIX, 1.10: the weights on `I / I²` are the roots

Let `C` be a commutative Hopf algebra over `R` (`G = Spec C`) and `φ : C → R[M]` a map of
bialgebras (`D(M) ⟶ G`). XII studies the conjugation action of `D(M)` on `C` (`conjAlg`, defined
through points of schemes) and its weights on `I / I²` (`rootWeights`, used for the reductive
centre in XII 4.8). XIX defines the roots by the adjoint action on `Lie(G)`.

* `evalChar_comp_conjAlg`: XII's conjugation is `τ * b * τ⁻¹` in the convolution algebra.
* `component_eq_comp_conjPart`: the component of weight `m` of a derivation `D` at the unit
  (`HopfAdjoint.component`) is `D ∘ conjPart m`. Proved over the dual numbers `R[ε][M]`.
* `mem_rootWeights_iff`: over a field, `m` is a weight on `I / I²` iff `𝔤^m ≠ 0`.
* `closure_rootWeights_eq_groupRoots`: over a field, the weights on `I / I²` and the roots of `G`
  with respect to `j : D(M) ⟶ G` (`groupRoots`) generate the same subgroup of `M`.

* `bialgHomOfIsGroupAlgHom`: XI's `IsGroupAlgHom` maps `C → R[M]` (for example `coefHom`) are maps
  of bialgebras (`R[M] ⊗ R[M] → R[M × M]` has a left inverse; the counit by `ν * ν = ν` in the
  group of points).
* `isReductiveCentre_of_roots_of_field`: **XIX 1.10.3**, XII 4.8 with the roots: for a maximal
  torus `T = D(M)`, the reductive centre is `D(M / ⟨R⟩)`, `R` the `α ≠ 1` with `𝔤^α ≠ 0`. So
  `Centr(G) ∩ T = ⋂_{α ∈ R} Ker(α)`. The torus is given as in XII (`HomSections`), and `𝔤^α` as a
  Hopf weight space.
* `isReductiveCentre_of_groupRoots`: the same with XIX's `j : D(M) ⟶ G` and `groupRoots j`
  (`toAlgHom_comp_j`: XII's `coefHom` of `j` is the map of algebras that XIX uses).
-/

universe u

open CategoryTheory Limits Opposite AlgebraicGeometry TensorProduct WithConv
open MonObj SGA.SGA3.ExposeVIII SGA.SGA3.ExposeIX SGA.SGA3.ExposeX SGA.SGA3.ExposeXI
open SGA.SGA3.ExposeXII GroupScheme GroupPoints

attribute [local instance] AffOver.pointsGroup

namespace SGA.SGA3.ExposeXIX

namespace RootWeightsLie

variable {R : Type u} [CommRing R] {C : Type u} [CommRing C] [HopfAlgebra R C] {M : Type u}
  [CommGroup M]
  {D : Type u} [CommRing D] [Algebra R D]

/-- `specPt` turns the convolution product into the product of points. -/
lemma specPt_convMul (x y : WithConv (C →ₐ[R] D)) :
    (specPt (x * y).ofConv : ExposeXI.specOver R D ⟶ (specGrp R C).X) =
      specPt x.ofConv * specPt y.ofConv := by
  have h := specPt_mul_eq (R := R) x.ofConv y.ofConv
  have e : (pairMap x.ofConv y.ofConv).comp (Bialgebra.comulAlgHom R C) = (x * y).ofConv := by
    refine AlgHom.toLinearMap_injective (toConv_injective ?_)
    rw [AlgHom.toLinearMap_convMul, LinearMap.convMul_def]
    congr 1
    rw [AlgHom.comp_toLinearMap, ← LinearMap.comp_assoc]
    congr 1
    refine TensorProduct.ext' fun a b ↦ ?_
    simp [pairMap]
  rw [← e]
  exact h.symm

omit [CommGroup M] in
lemma group_mul_inv_cancel {G : Type*} [Group G] (g : G) : g * g⁻¹ = 1 := mul_inv_cancel g

/-- `specPt` turns the inverse for the convolution product into the inverse of points. -/
lemma specPt_convInv (x : WithConv (C →ₐ[R] D)) :
    (specPt x⁻¹.ofConv : ExposeXI.specOver R D ⟶ (specGrp R C).X) = (specPt x.ofConv)⁻¹ := by
  refine eq_inv_of_mul_eq_one_right ?_
  rw [← specPt_convMul, group_mul_inv_cancel x]
  exact specPt_counit D

variable (ψ : C →ₐ[R] MonoidAlgebra R M)

/-- XIX 1.10, the conjugation of XII in terms of the convolution product: for a point `b` and a
character `χ` with values in `D`, `evalChar b χ ∘ conjAlg ψ = τ * b * τ⁻¹`, where `τ` is the point
of the torus defined by `χ`. -/
theorem evalChar_comp_conjAlg (b : C →ₐ[R] D) (χ : M →* D) :
    (evalChar b χ).comp (conjAlg ψ) =
      (toConv ((evalChar (Algebra.ofId R D) χ).comp ψ) * toConv b *
        (toConv ((evalChar (Algebra.ofId R D) χ).comp ψ))⁻¹).ofConv := by
  apply specPt_injective (A := C)
  rw [specPt_evalChar_conjAlg, specPt_convMul, specPt_convMul, specPt_convInv]
  rfl

section Component

variable (φ : C →ₐc[R] MonoidAlgebra R M)

omit [HopfAlgebra R C] in
/-- `evalChar (const ∘ x) univChar` is `mapCoef x`. -/
lemma evalChar_const_univChar {C' B : Type u} [CommRing C'] [Algebra R C'] [CommRing B]
    [Algebra R B] (x : C' →ₐ[R] B) :
    evalChar ((constAlg R M B).comp x) (ExposeXII.univChar B M) = mapCoef M x :=
  algHom_ext_single fun m r ↦ by
    simp only [evalChar_single, AlgHom.comp_apply, mapCoef_single, constAlg_apply,
      ExposeXII.univChar, MonoidAlgebra.of_apply, MonoidAlgebra.single_mul_single, _root_.one_mul,
      _root_.mul_one]

/-- Composing `1 + e • X` with an algebra map. -/
lemma algHom_comp_one_add_smul {B B' : Type u} [CommRing B] [Algebra R B] [CommRing B']
    [Algebra R B'] (f : B →ₐ[R] B') (e : B) (X : WithConv (C →ₗ[R] B)) :
    f.toLinearMap ∘ₗ (1 + e • X).ofConv =
      (1 + f e • toConv (f.toLinearMap ∘ₗ X.ofConv)).ofConv := by
  ext c
  simp

omit [CommGroup M] in
/-- The linear map of `τ * b * τ⁻¹`. -/
lemma toLinearMap_conj (τ b : C →ₐ[R] D) :
    toConv ((toConv τ * toConv b * (toConv τ)⁻¹).ofConv).toLinearMap =
      toConv τ.toLinearMap * toConv b.toLinearMap *
        toConv (τ.comp (HopfAlgebra.antipodeAlgHom R C)).toLinearMap := by
  rw [AlgHom.toLinearMap_convMul, AlgHom.toLinearMap_convMul]
  rfl

/-- **XIX 1.10**: the adjoint action of the torus on `Lie(G)` is the transpose of its conjugation
action on the functions of `G`: the component of weight `m` of a derivation `D` at the unit is
`D ∘ conjPart m`. -/
theorem component_eq_comp_conjPart {Dv : C →ₗ[R] R} (hD : Dv ∈ pointDerivations R C R) (m : M)
    (c : C) :
    HopfAdjoint.component φ m Dv c = Dv (conjPart (φ : C →ₐ[R] MonoidAlgebra R M) m c) := by
  set ψ : C →ₐ[R] MonoidAlgebra R M := (φ : C →ₐ[R] MonoidAlgebra R M)
  let xD := HopfAdjoint.dualPointAlgHom hD
  let b : C →ₐ[R] MonoidAlgebra (TrivSqZeroExt R R) M :=
    (constAlg R M (TrivSqZeroExt R R)).comp xD
  let χ := ExposeXII.univChar (TrivSqZeroExt R R) M
  let Φ : MonoidAlgebra R M →ₐ[R] MonoidAlgebra (TrivSqZeroExt R R) M :=
    evalChar (Algebra.ofId R _) χ
  let τ : C →ₐ[R] MonoidAlgebra (TrivSqZeroExt R R) M := Φ.comp ψ
  let e : MonoidAlgebra (TrivSqZeroExt R R) M := MonoidAlgebra.single 1 (TrivSqZeroExt.inr 1)
  have hΦ (r : MonoidAlgebra R M) (m' : M) : (Φ r).coeff m' = TrivSqZeroExt.inl (r.coeff m') := by
    have h := evalChar_const_univChar (R := R) (M := M) (C' := R)
      (Algebra.ofId R (TrivSqZeroExt R R))
    have h' : Φ = mapCoef M (Algebra.ofId R (TrivSqZeroExt R R)) := by
      refine Eq.trans ?_ h
      congr 1
    rw [h', coeff_mapCoef]
    rfl
  have key := evalChar_comp_conjAlg ψ b χ
  rw [evalChar_const_univChar] at key
  have hb : toConv b.toLinearMap = 1 + e •
      toConv (Φ.toLinearMap ∘ₗ Algebra.linearMap R (MonoidAlgebra R M) ∘ₗ Dv) := by
    have h1 : b.toLinearMap = (constAlg R M (TrivSqZeroExt R R)).toLinearMap ∘ₗ
        (toConv (HopfAdjoint.dualPoint Dv)).ofConv := rfl
    rw [h1, HopfAdjoint.toConv_dualPoint, algHom_comp_one_add_smul, toConv_ofConv]
    congr 2
    refine congrArg toConv (LinearMap.ext fun c ↦ ?_)
    refine MonoidAlgebra.ext (Finsupp.ext fun m' ↦ ?_)
    simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply]
    rw [hΦ]
    simp only [constAlg_apply, MonoidAlgebra.coeff_single, Algebra.linearMap_apply,
      MonoidAlgebra.coe_algebraMap, Function.comp_apply]
    classical
    rw [Finsupp.single_apply, Finsupp.single_apply]
    split_ifs <;> simp
  have hR : toConv ((mapCoef M xD).comp (conjAlg ψ)).toLinearMap = 1 +
      e • toConv (Φ.toLinearMap ∘ₗ HopfAdjoint.adjoint φ Dv) := by
    rw [key, toLinearMap_conj, hb, mul_add, add_mul, _root_.mul_one, HopfAdjoint.mul_comp_antipode,
      mul_smul_comm, smul_mul_assoc, HopfAdjoint.adjoint]
    have hc : Φ.toLinearMap ∘ₗ HopfAdjoint.conj ψ (Algebra.linearMap R (MonoidAlgebra R M) ∘ₗ Dv) =
        (toConv τ.toLinearMap *
          toConv (Φ.toLinearMap ∘ₗ Algebra.linearMap R (MonoidAlgebra R M) ∘ₗ Dv) *
          toConv (τ.comp (HopfAlgebra.antipodeAlgHom R C)).toLinearMap).ofConv := by
      change Φ.toLinearMap ∘ₗ (toConv ψ.toLinearMap *
        toConv (Algebra.linearMap R (MonoidAlgebra R M) ∘ₗ Dv) *
          toConv (ψ.comp (HopfAlgebra.antipodeAlgHom R C)).toLinearMap).ofConv = _
      rw [LinearMap.algHom_comp_convMul_distrib, ofConv_toConv,
        LinearMap.algHom_comp_convMul_distrib]
      rfl
    rw [hc, toConv_ofConv]
  have h := congrArg
    (fun F : WithConv (C →ₗ[R] MonoidAlgebra (TrivSqZeroExt R R) M) ↦ ((F.ofConv c).coeff m).snd) hR
  simp only [AlgHom.toLinearMap_apply, AlgHom.comp_apply, coeff_mapCoef,
    ofConv_add, ofConv_smul, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.comp_apply,
    smul_eq_mul, e, MonoidAlgebra.coeff_add, MonoidAlgebra.coeff_single_one_mul, hΦ,
    Finsupp.add_apply, TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_mul, TrivSqZeroExt.fst_inr,
    TrivSqZeroExt.snd_inl, TrivSqZeroExt.fst_inl, TrivSqZeroExt.snd_inr] at h
  have h1 : (((1 : WithConv (C →ₗ[R] MonoidAlgebra (TrivSqZeroExt R R) M)).ofConv c).coeff
      m).snd = 0 := by
    classical
    change ((algebraMap R (MonoidAlgebra (TrivSqZeroExt R R) M)
      (Coalgebra.counit (R := R) c)).coeff m).snd = 0
    rw [MonoidAlgebra.coe_algebraMap, Function.comp_apply, MonoidAlgebra.coeff_single,
      Finsupp.single_apply]
    split_ifs <;> simp [TrivSqZeroExt.algebraMap_eq_inl]
  have h2 : (xD (conjPart ψ m c)).snd = Dv (conjPart ψ m c) :=
    HopfAdjoint.snd_dualPoint Dv _
  change (xD (conjPart ψ m c)).snd = _ at h
  rw [h1, h2, zero_mul, zero_add, op_smul_eq_mul, _root_.one_mul, zero_add] at h
  rw [HopfAdjoint.component_apply, h]

end Component

section Bialg

variable {R : Type u} [CommRing R] {C : Type u} [CommRing C] [HopfAlgebra R C] {M : Type u}
  [CommGroup M]

/-- A map of bialgebras `C → R[M]` respects the comultiplications in the sense of XI
(`IsGroupAlgHom`). -/
lemma isGroupAlgHom_of_bialgHom (φ : C →ₐc[R] MonoidAlgebra R M) :
    IsGroupAlgHom (φ : C →ₐ[R] MonoidAlgebra R M) := by
  let Θ : MonoidAlgebra R M ⊗[R] MonoidAlgebra R M →ₐ[R] MonoidAlgebra R (M × M) :=
    pairMap (mapChar R (MonoidHom.inl M M)) (mapChar R (MonoidHom.inr M M))
  have h1 : mapChar R (diagChar M) = Θ.comp (Bialgebra.comulAlgHom R (MonoidAlgebra R M)) :=
    ExposeXI.algHom_ext_single fun m r ↦ by
      simp [Θ, pairMap, mapChar_single, diagChar, MonoidAlgebra.comul_single,
        MonoidAlgebra.single_mul_single]
  have h2 := BialgHom.map_comp_comulAlgHom φ
  unfold IsGroupAlgHom
  rw [h1, AlgHom.comp_assoc, ← h2, ← AlgHom.comp_assoc]
  congr 1
  refine Algebra.TensorProduct.ext' fun a b ↦ ?_
  simp [Θ, pairMap]

end Bialg

section Field

variable {k : Type u} [Field k] {C : Type u} [CommRing C] [HopfAlgebra k C] [Algebra.FiniteType k C]
  {M : Type u} [CommGroup M] (φ : C →ₐc[k] MonoidAlgebra k M)

omit [Algebra.FiniteType k C] in
/-- A derivation at the unit vanishes on `I²`. -/
lemma pointDerivations_eq_zero_of_mem_sq {Dv : pointDerivations k C k} {y : C}
    (hy : y ∈ augmentationIdeal k C ^ 2) : Dv.1 y = 0 := by
  have hy1 : y ∈ augmentationIdeal k C := Ideal.pow_le_self two_ne_zero hy
  have h := pointDerivationsToCotangent_toCotangent Dv ⟨y, hy1⟩
  rw [(Ideal.toCotangent_eq_zero _ _).2 hy, map_zero] at h
  exact h.symm

/-- **XIX 1.10**: the weights of the torus on `I / I²` (XII's `rootWeights`) are the `α` with
`𝔤^α ≠ 0`. -/
theorem mem_rootWeights_iff {α : M} :
    α ∈ rootWeights (φ : C →ₐ[k] MonoidAlgebra k M) ↔ HopfAdjoint.weightSpace φ α ≠ ⊥ := by
  classical
  set ψ : C →ₐ[k] MonoidAlgebra k M := (φ : C →ₐ[k] MonoidAlgebra k M)
  constructor
  · rintro ⟨c, hc, hcα⟩
    have hmem : conjPart ψ α c ∈ augmentationIdeal k C := conjPart_mem_of_mem hc
    have hx : (augmentationIdeal k C).toCotangent ⟨_, hmem⟩ ≠ 0 := by
      rwa [Ne, Ideal.toCotangent_eq_zero]
    obtain ⟨f, hf⟩ := Module.Projective.exists_dual_ne_zero k hx
    let Dv : pointDerivations k C k := (pointDerivationsEquivCotangent (R := k) (A := C)
      (B := k)).symm (f.restrictScalars k)
    have hDv : pointDerivationsToCotangent Dv = f.restrictScalars k :=
      (pointDerivationsEquivCotangent (R := k) (A := C) (B := k)).apply_symm_apply _
    have hcomp := HopfAdjoint.component_mem φ Dv.2 α
    intro hbot
    have hmemW : (⟨_, hcomp⟩ : pointDerivations k C k) ∈ HopfAdjoint.weightSpace φ α :=
      (HopfAdjoint.mem_weightSpace φ).2 (HopfAdjoint.adjoint_component φ Dv.2 α)
    rw [hbot, Submodule.mem_bot] at hmemW
    have h0 := congrArg (fun E : pointDerivations k C k ↦ E.1 (conjPart ψ α c)) hmemW
    simp only [ZeroMemClass.coe_zero, LinearMap.zero_apply] at h0
    rw [component_eq_comp_conjPart φ Dv.2, conjPart_conjPart (isGroupAlgHom_of_bialgHom φ)] at h0
    simp only [↓reduceIte] at h0
    apply hf
    have := pointDerivationsToCotangent_toCotangent Dv ⟨_, hmem⟩
    rw [hDv] at this
    exact this.trans h0
  · intro hbot
    obtain ⟨Dv, hDv, hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hbot
    have hne' : Dv.1 ≠ 0 := fun h ↦ hne (Subtype.ext h)
    obtain ⟨c, hc⟩ := not_forall.mp fun h ↦ hne' (LinearMap.ext h)
    let c' : C := (subCounit (R := k) c : C)
    have hc' : Dv.1 c' = Dv.1 c := by
      change Dv.1 (c - algebraMap k C (Coalgebra.counit c)) = _
      rw [map_sub, Algebra.algebraMap_eq_smul_one, map_smul, pointDerivations_one Dv.2, smul_zero,
        sub_zero]
    refine ⟨c', (subCounit (R := k) c).2, fun hsq ↦ hc ?_⟩
    have h1 := HopfAdjoint.component_of_mem φ hDv α
    have h2 := congrArg (fun E : C →ₗ[k] k ↦ E c') h1
    simp only [Finsupp.single_eq_same] at h2
    rw [component_eq_comp_conjPart φ Dv.2] at h2
    rw [← hc', ← h2]
    exact pointDerivations_eq_zero_of_mem_sq hsq

/-- **XIX 1.10, 1.10.3**: the weights of the torus on `I / I²` and the roots (the `α ≠ 1` with
`𝔤^α ≠ 0`) generate the same subgroup of `M`. -/
theorem closure_rootWeights_eq :
    Subgroup.closure (rootWeights (φ : C →ₐ[k] MonoidAlgebra k M)) =
      Subgroup.closure {α | α ≠ 1 ∧ HopfAdjoint.weightSpace φ α ≠ ⊥} := by
  refine le_antisymm ((Subgroup.closure_le _).2 fun α hα ↦ ?_)
    ((Subgroup.closure_le _).2 fun α hα ↦ ?_)
  · by_cases h1 : α = 1
    · rw [h1]
      exact Subgroup.one_mem _
    · exact Subgroup.subset_closure ⟨h1, (mem_rootWeights_iff φ).1 hα⟩
  · exact Subgroup.subset_closure ((mem_rootWeights_iff φ).2 hα.2)

end Field

section Roots

open LieAffineScheme

variable {k : Type u} [Field k] {G : Grp (Over (Spec (.of k)))} {M : Type u} [CommGroup M]
  (j : specGrp k (MonoidAlgebra k M) ⟶ G) {C : Type u} [CommRing C] [HopfAlgebra k C]
  (eG : G ≅ specGrp k C) (φ : C →ₐc[k] MonoidAlgebra k M)
  (hφ : ∀ (Z : Over (Spec (.of k))) (t : Z ⟶ group k (MonoidAlgebra k M)),
    toAlgHom (t ≫ j.hom.hom ≫ eG.hom.hom.hom) = (toAlgHom t).comp (φ : C →ₐ[k] MonoidAlgebra k M))

include hφ in
/-- `𝔤^α ≠ 0` for `j` iff the Hopf weight space of `φ` is not zero. -/
lemma weightSubgroup_ne_bot_iff (α : M) :
    weightSubgroup j α ≠ ⊥ ↔ HopfAdjoint.weightSpace φ α ≠ ⊥ := by
  rw [Ne, Ne, AddSubgroup.eq_bot_iff_forall, Submodule.eq_bot_iff, not_iff_not]
  constructor
  · intro h D hD
    have hX : (lieTransport eG).symm D ∈ weightSubgroup j α :=
      (mem_weightSubgroup_iff j eG φ hφ α _).2 (by rwa [AddEquiv.apply_symm_apply])
    have h0 := congrArg (lieTransport eG) (h _ hX)
    rwa [AddEquiv.apply_symm_apply, map_zero] at h0
  · intro h X hX
    have h0 := h _ ((mem_weightSubgroup_iff j eG φ hφ α X).1 hX)
    exact (lieTransport eG).injective (h0.trans (map_zero _).symm)

include hφ in
/-- **XIX 1.10.3**, the missing link: over a field, the weights of `T = D(M)` on `I / I²` (XII's
`rootWeights`, used in XII 4.8 for the reductive centre) and the roots of `G` with respect to `j`
generate the same subgroup of `M`. -/
theorem closure_rootWeights_eq_groupRoots [Algebra.FiniteType k C] :
    Subgroup.closure (rootWeights (φ : C →ₐ[k] MonoidAlgebra k M)) =
      Subgroup.closure (groupRoots j) := by
  rw [closure_rootWeights_eq]
  exact congrArg Subgroup.closure (Set.ext fun α ↦
    and_congr_right fun _ ↦ (weightSubgroup_ne_bot_iff j eG φ hφ α).symm)

end Roots

section BialgUpgrade

variable {R : Type u} [CommRing R] {M : Type u} [CommGroup M]

variable (R M) in
/-- `R[M] ⊗ R[M] → R[M × M]`. -/
noncomputable def prodTensor :
    MonoidAlgebra R M ⊗[R] MonoidAlgebra R M →ₐ[R] MonoidAlgebra R (M × M) :=
  pairMap (mapChar R (MonoidHom.inl M M)) (mapChar R (MonoidHom.inr M M))

variable (R M) in
/-- `R[M × M] → R[M] ⊗ R[M]`, `(m, m') ↦ m ⊗ m'`. -/
noncomputable def prodUntensor :
    MonoidAlgebra R (M × M) →ₐ[R] MonoidAlgebra R M ⊗[R] MonoidAlgebra R M :=
  MonoidAlgebra.lift R (MonoidAlgebra R M ⊗[R] MonoidAlgebra R M) (M × M)
    { toFun := fun x ↦ MonoidAlgebra.single x.1 1 ⊗ₜ MonoidAlgebra.single x.2 1
      map_one' := rfl
      map_mul' := fun x y ↦ by
        simp only [Prod.fst_mul, Prod.snd_mul, Algebra.TensorProduct.tmul_mul_tmul,
          MonoidAlgebra.single_mul_single, _root_.mul_one] }

lemma prodUntensor_comp_prodTensor :
    (prodUntensor R M).comp (prodTensor R M) = AlgHom.id R _ := by
  refine Algebra.TensorProduct.ext ?_ ?_
  · refine ExposeXI.algHom_ext_single fun m r ↦ ?_
    simp only [prodUntensor, prodTensor, pairMap, AlgHom.comp_apply,
      Algebra.TensorProduct.includeLeft_apply, Algebra.TensorProduct.lift_tmul, mapChar_single,
      map_one, _root_.mul_one, AlgHom.id_apply]
    simp [← MonoidAlgebra.one_def, TensorProduct.smul_tmul']
  · refine ExposeXI.algHom_ext_single fun m r ↦ ?_
    simp only [prodUntensor, prodTensor, pairMap, AlgHom.coe_comp, AlgHom.coe_restrictScalars',
      Function.comp_apply, Algebra.TensorProduct.includeRight_apply,
      Algebra.TensorProduct.lift_tmul, map_one, mapChar_single, MonoidHom.inr_apply, _root_.one_mul,
      MonoidAlgebra.lift_single, MonoidHom.coe_mk, OneHom.coe_mk, ← MonoidAlgebra.one_def,
      AlgHom.coe_id, id_eq]
    rw [← TensorProduct.tmul_smul, MonoidAlgebra.smul_single', _root_.mul_one]

variable {C : Type u} [CommRing C] [HopfAlgebra R C]

/-- An `IsGroupAlgHom` map respects the comultiplications. -/
lemma map_comp_comul_of_isGroupAlgHom {ψ : C →ₐ[R] MonoidAlgebra R M} (hψ : IsGroupAlgHom ψ) :
    (Algebra.TensorProduct.map ψ ψ).comp (Bialgebra.comulAlgHom R C) =
      (Bialgebra.comulAlgHom R (MonoidAlgebra R M)).comp ψ := by
  have hdiag : mapChar R (diagChar M) =
      (prodTensor R M).comp (Bialgebra.comulAlgHom R (MonoidAlgebra R M)) :=
    ExposeXI.algHom_ext_single fun m r ↦ by
      simp [prodTensor, pairMap, mapChar_single, diagChar, MonoidAlgebra.comul_single,
        MonoidAlgebra.single_mul_single]
  have hmap : (prodTensor R M).comp (Algebra.TensorProduct.map ψ ψ) =
      pairMap ((mapChar R (MonoidHom.inl M M)).comp ψ) ((mapChar R (MonoidHom.inr M M)).comp ψ) :=
    Algebra.TensorProduct.ext' fun a b ↦ by simp [prodTensor, pairMap]
  have key : (prodTensor R M).comp ((Algebra.TensorProduct.map ψ ψ).comp
      (Bialgebra.comulAlgHom R C)) = (prodTensor R M).comp
        ((Bialgebra.comulAlgHom R (MonoidAlgebra R M)).comp ψ) := by
    rw [← AlgHom.comp_assoc, hmap, ← AlgHom.comp_assoc, ← hdiag]
    exact hψ.symm
  have h := congrArg (prodUntensor R M).comp key
  rwa [← AlgHom.comp_assoc, prodUntensor_comp_prodTensor, AlgHom.id_comp, ← AlgHom.comp_assoc,
    prodUntensor_comp_prodTensor, AlgHom.id_comp] at h

/-- The convolution product of two points is `pairMap` after the comultiplication. -/
lemma pairMap_comp_comul {D : Type u} [CommRing D] [Algebra R D] (x y : C →ₐ[R] D) :
    (pairMap x y).comp (Bialgebra.comulAlgHom R C) = (toConv x * toConv y).ofConv := by
  refine AlgHom.toLinearMap_injective (toConv_injective ?_)
  rw [AlgHom.toLinearMap_convMul, LinearMap.convMul_def]
  congr 1
  rw [AlgHom.comp_toLinearMap, ← LinearMap.comp_assoc]
  congr 1
  refine TensorProduct.ext' fun a b ↦ ?_
  simp [pairMap]

omit [HopfAlgebra R C] in
lemma group_eq_one_of_mul_self {G : Type*} [Group G] (a : G) (h : a * a = a) : a = 1 := by
  simpa using h

/-- An `IsGroupAlgHom` map respects the counits. -/
lemma counit_comp_of_isGroupAlgHom {ψ : C →ₐ[R] MonoidAlgebra R M} (hψ : IsGroupAlgHom ψ) :
    (Bialgebra.counitAlgHom R (MonoidAlgebra R M)).comp ψ = Bialgebra.counitAlgHom R C := by
  set ν : C →ₐ[R] R := (Bialgebra.counitAlgHom R (MonoidAlgebra R M)).comp ψ
  have hεε : (pairMap (Bialgebra.counitAlgHom R (MonoidAlgebra R M))
      (Bialgebra.counitAlgHom R (MonoidAlgebra R M))).comp
        (Bialgebra.comulAlgHom R (MonoidAlgebra R M)) =
      Bialgebra.counitAlgHom R (MonoidAlgebra R M) :=
    ExposeXI.algHom_ext_single fun m r ↦ by
      simp [pairMap, MonoidAlgebra.comul_single, MonoidAlgebra.counit_single]
  have hνν : (pairMap ν ν).comp (Bialgebra.comulAlgHom R C) = ν := by
    have e1 : pairMap ν ν = (pairMap (Bialgebra.counitAlgHom R (MonoidAlgebra R M))
        (Bialgebra.counitAlgHom R (MonoidAlgebra R M))).comp (Algebra.TensorProduct.map ψ ψ) :=
      Algebra.TensorProduct.ext' fun a b ↦ by simp [pairMap, ν]
    rw [e1, AlgHom.comp_assoc, map_comp_comul_of_isGroupAlgHom hψ, ← AlgHom.comp_assoc, hεε]
  rw [pairMap_comp_comul] at hνν
  have h0 : toConv ν * toConv ν = toConv ν := by
    rw [← toConv_ofConv (toConv ν * toConv ν), hνν]
  have h1 := group_eq_one_of_mul_self (toConv ν) h0
  refine AlgHom.ext fun c ↦ ?_
  exact congrArg (fun F : WithConv (C →ₐ[R] R) ↦ F.ofConv c) h1

/-- **XI, XIX**: a map of algebras `C → R[M]` which respects the comultiplications
(`IsGroupAlgHom`) is a map of bialgebras. -/
noncomputable def bialgHomOfIsGroupAlgHom {ψ : C →ₐ[R] MonoidAlgebra R M}
    (hψ : IsGroupAlgHom ψ) : C →ₐc[R] MonoidAlgebra R M :=
  BialgHom.ofAlgHom ψ (counit_comp_of_isGroupAlgHom hψ) (map_comp_comul_of_isGroupAlgHom hψ)

section Centre

open AlgebraicGeometry Limits SGA.SGA3.ExposeVIII SGA.SGA3.ExposeIX SGA.SGA3.ExposeX
  SGA.SGA3.ExposeXII GroupScheme

variable {K : Type u} [Field K] {C : Type u} [CommRing C] [HopfAlgebra K C] {M : Type u}
  [CommGroup M]

/-- **XIX 1.10.3**, XII 4.8 with the roots: let `T = D(M)` be a maximal torus of a smooth affine
group `G` with connected geometric fibres over a field. The reductive centre of `G` is `D(M / N)`,
where `N` is generated by the roots of `G` with respect to `T`, the `α ≠ 1` with `𝔤^α ≠ 0`. So the
centre meets `T` in `⋂_{α ∈ R} Ker(α)`. -/
theorem isReductiveCentre_of_roots_of_field {G : Grp (Over (Spec (.of K)))} [IsAffineHom G.X.hom]
    [Smooth G.X.hom] [Group.FG M] (eG : G ≅ specGrp K C) (hG : HasConnectedGeometricFibres G)
    {φ : HomSections (Grp.mk (diagonalizableGroup (Spec (.of K)) M)) G
      (Over.mk (𝟙 (Spec (.of K))))} (hφ : IsMonoSections φ)
    (hK : IsMaximalTorus (imageSections φ)) :
    IsReductiveCentre (imageSections (compSections φ (constSections (Grp.ofHom
      (diagonalizableMap (Spec (.of K)) (QuotientGroup.mk' (Subgroup.closure
        {α | α ≠ 1 ∧ HopfAdjoint.weightSpace
          (bialgHomOfIsGroupAlgHom (isGroupAlgHom_coefHom (ringDiagHom eG φ))) α ≠ ⊥}))))
      (Over.mk (𝟙 (Spec (.of K))))))) := by
  have := finiteType_of_grpIso eG
  rw [← closure_rootWeights_eq]
  exact isReductiveCentre_of_rootWeights_of_field eG hG hφ hK

end Centre

end BialgUpgrade

section GroupRoots

open AlgebraicGeometry Limits SGA.SGA3.ExposeVIII SGA.SGA3.ExposeIX SGA.SGA3.ExposeX
  SGA.SGA3.ExposeXI SGA.SGA3.ExposeXII GroupScheme LieAffineScheme

variable {K : Type u} [Field K] {C : Type u} [CommRing C] [HopfAlgebra K C] {M : Type u}
  [CommGroup M] {G : Grp (Over (Spec (.of K)))} (eG : G ≅ specGrp K C)
  (j : specGrp K (MonoidAlgebra K M) ⟶ G)

/-- The homomorphism `j : D(M) ⟶ G`, as a homomorphism of XII (`HomSections`). -/
noncomputable abbrev jSections : HomSections (Grp.mk (diagonalizableGroup (Spec (.of K)) M)) G
    (Over.mk (𝟙 (Spec (.of K)))) :=
  constSections ((diagonalizableGroupSpecIso K).hom ≫ j) _

lemma specPt_univAlg_self :
    (specPt (univAlg K M K) : ExposeXI.specOver K (MonoidAlgebra K M) ⟶
      (specGrp K (MonoidAlgebra K M)).X) = 𝟙 _ := by
  apply ptHom_ext
  rw [ptLeft_specPt]
  have : univAlg K M K = AlgHom.id K (MonoidAlgebra K M) :=
    ExposeXI.algHom_ext_single fun m r ↦ by simp [univAlg, mapCoef_single]
  rw [this]
  change _ = (𝟙 _ : ExposeXI.specOver K (MonoidAlgebra K M) ⟶ _).left
  rw [Over.id_left]
  exact Spec.map_id _

lemma specPt_coefHom_jSections :
    (specPt (coefHom (ringDiagHom eG (jSections j))) : ExposeXI.specOver K (MonoidAlgebra K M) ⟶
      (specGrp K C).X) = j.hom.hom ≫ eG.hom.hom.hom := by
  have h := specPt_coefHom (ringDiagHom eG (jSections j))
  erw [ringDiagHom_app, constSections_app] at h
  refine h.trans ?_
  have hi : (diagonalizableGroupSpecIso (M := M) K).inv.hom.hom ≫
      (diagonalizableGroupSpecIso (M := M) K).hom.hom.hom = 𝟙 _ := by
    rw [← Grp.comp_hom_hom, Iso.inv_hom_id]
    rfl
  erw [specPt_univAlg_self, Category.id_comp, Grp.comp_hom_hom, ← Category.assoc, hi,
    Category.id_comp]

/-- XII's map of algebras of `j` is the one of XIX (`mem_weightSubgroup_iff`). -/
lemma toAlgHom_comp_j {Z : Over (Spec (.of K))} (t : Z ⟶ group K (MonoidAlgebra K M)) :
    toAlgHom (t ≫ j.hom.hom ≫ eG.hom.hom.hom) =
      (toAlgHom t).comp (coefHom (ringDiagHom eG (jSections j))) := by
  refine AlgHom.ext fun b ↦ ?_
  rw [toAlgHom_apply, AlgHom.comp_apply, toAlgHom_apply]
  have hl : (j.hom.hom ≫ eG.hom.hom.hom).left =
      Spec.map (CommRingCat.ofHom (coefHom (ringDiagHom eG (jSections j))).toRingHom) :=
    (congrArg (fun f : ExposeXI.specOver K (MonoidAlgebra K M) ⟶ (specGrp K C).X ↦ f.left)
      (specPt_coefHom_jSections eG j)).symm
  change Scheme.Hom.toRingHom (A := .of C)
    ((show Z.left ⟶ Spec (.of (MonoidAlgebra K M)) from t.left) ≫
      (j.hom.hom ≫ eG.hom.hom.hom).left) b = _
  rw [hl, Scheme.Hom.toRingHom_comp_specMap]
  rfl

include eG in
/-- **XIX 1.10.3**: let `j : D(M) ⟶ G` be a maximal torus of a smooth affine group with connected
geometric fibres over a field. The reductive centre of `G` is `D(M / ⟨R⟩)`, `R` the roots of `G`
with respect to `j` (`groupRoots`). So `Centr(G) ∩ T = ⋂_{α ∈ R} Ker(α)`. (The hypotheses on the
torus are those of XII, on `jSections j`.) -/
theorem isReductiveCentre_of_groupRoots [IsAffineHom G.X.hom] [Smooth G.X.hom] [Group.FG M]
    (hG : HasConnectedGeometricFibres G) (hφ : IsMonoSections (jSections j))
    (hK : IsMaximalTorus (imageSections (jSections j))) :
    IsReductiveCentre (imageSections (compSections (jSections j) (constSections (Grp.ofHom
      (diagonalizableMap (Spec (.of K)) (QuotientGroup.mk' (Subgroup.closure (groupRoots j)))))
      (Over.mk (𝟙 (Spec (.of K))))))) := by
  have := finiteType_of_grpIso eG
  set ψ := bialgHomOfIsGroupAlgHom (isGroupAlgHom_coefHom (ringDiagHom eG (jSections j)))
  have hcl : Subgroup.closure (groupRoots j) =
      Subgroup.closure {α | α ≠ 1 ∧ HopfAdjoint.weightSpace ψ α ≠ ⊥} :=
    congrArg Subgroup.closure (Set.ext fun α ↦
      and_congr_right fun _ ↦ weightSubgroup_ne_bot_iff j eG ψ (fun Z t ↦ toAlgHom_comp_j eG j t) α)
  rw [hcl]
  exact isReductiveCentre_of_roots_of_field eG hG hφ hK

end GroupRoots

end RootWeightsLie

end SGA.SGA3.ExposeXIX
