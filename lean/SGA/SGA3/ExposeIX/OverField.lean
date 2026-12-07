/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import Mathlib.RingTheory.Coalgebra.GroupLike
import SGA.SGA3.ExposeIX.Infinitesimal

/-!
# SGA 3, Exposé IX, 8.1: subgroups of groups of multiplicative type over a field

* `isDiagonalizable_of_isClosedImmersion`: over a field, a closed subgroup of a diagonalizable group is diagonalizable.
* `isMultiplicativeType_of_isClosedImmersion`: over a field, a closed subgroup of a group of multiplicative type is of
  multiplicative type.

Our proof is not SGA's. The characters of `G = D(M)` generate the functions on the subgroup `H`. Characters are group-like
elements, and distinct group-like elements are linearly independent over a field. So the functions on `H` are `k[N]`, where `N` is
the group of characters of `H` which come from `G`.
-/

universe u

open CategoryTheory Limits Opposite AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
open MonObj SGA.SGA3.ExposeVIII GroupScheme GroupPoints
open scoped TensorProduct

namespace SGA.SGA3.ExposeIX

variable {k : Type u} [Field k]

section GroupLike

variable {B : Type u} [CommRing B] [HopfAlgebra k B] {N : Type u} [CommGroup N]

/-- A unit `a` with `Δ(a) = a ⊗ a` is group-like. -/
lemma isGroupLikeElem_of_comul {a : Bˣ} (h : Coalgebra.comul (R := k) (a : B) = (a : B) ⊗ₜ[k] (a : B)) :
    IsGroupLikeElem k (a : B) := by
  refine ⟨?_, h⟩
  have h1 : Coalgebra.counit (R := k) (a : B) • (a : B) = (a : B) := by
    have h2 := Coalgebra.rTensor_counit_comul (R := k) (a : B)
    rw [h, LinearMap.rTensor_tmul] at h2
    have h3 := congrArg (TensorProduct.lid k B) h2
    rwa [TensorProduct.lid_tmul, TensorProduct.lid_tmul, one_smul] at h3
  have : Nontrivial B := by
    refine ⟨⟨1, 0, fun h0 ↦ ?_⟩⟩
    have := congrArg (Coalgebra.counit (R := k) (A := B)) h0
    rw [Bialgebra.counit_one, map_zero] at this
    exact one_ne_zero this
  have h4 : algebraMap k B (Coalgebra.counit (R := k) (a : B)) = 1 := by
    rw [Algebra.smul_def] at h1
    have h5 := congrArg (· * ((a⁻¹ : Bˣ) : B)) h1
    simpa only [_root_.mul_assoc, Units.mul_inv, _root_.mul_one] using h5
  exact (algebraMap k B).injective (h4.trans (map_one _).symm)

/-- An injective homomorphism from a group to the group-like units of `B` defines an injection of the group algebra. -/
lemma lift_injective_of_comul (χ : N →* Bˣ) (hχ : Function.Injective χ)
    (h : ∀ n, Coalgebra.comul (R := k) (χ n : B) = (χ n : B) ⊗ₜ[k] (χ n : B)) :
    Function.Injective (MonoidAlgebra.lift k B N ((Units.coeHom B).comp χ)) := by
  let gl : N → GroupLike k B := fun n ↦ ⟨(χ n : B), isGroupLikeElem_of_comul (h n)⟩
  have hgl : Function.Injective gl := fun m n hmn ↦ hχ (Units.ext (congrArg GroupLike.val hmn))
  have hli : LinearIndependent k fun n ↦ (χ n : B) := linearIndep_groupLikeVal.comp gl hgl
  intro x y hxy
  refine (MonoidAlgebra.coeffLinearEquiv k).injective (hli ?_)
  have e (z : MonoidAlgebra k N) : Finsupp.linearCombination k (fun n ↦ (χ n : B)) (MonoidAlgebra.coeffLinearEquiv k z) =
      MonoidAlgebra.lift k B N ((Units.coeHom B).comp χ) z := by
    rw [MonoidAlgebra.lift_apply]
    rfl
  rw [e, e, hxy]

end GroupLike

section Subgroup

variable {B : Type u} [CommRing B] [HopfAlgebra k B] {M : Type u} [CommGroup M]

/-- A closed subgroup `Spec B` of `D(M)`, over a field, is isomorphic to `D(N)` for a quotient `N` of `M`. -/
theorem exists_isSplitBy_of_isClosedImmersion (i : specGrp k B ⟶ specGrp k (MonoidAlgebra k M))
    [IsClosedImmersion i.hom.hom.left] : ∃ (N : Type u) (_ : CommGroup N), IsSplitBy (specGrp k B) N := by
  obtain ⟨φ, hφw⟩ := exists_specPt_eq (homPt i)
  have hwl : i.hom.hom.left = Spec.map (CommRingCat.ofHom φ.toRingHom) := (congrArg ptLeft hφw).symm
  have hφ : Function.Surjective φ := by
    have hc : IsClosedImmersion (Spec.map (CommRingCat.ofHom φ.toRingHom)) := by
      rw [← hwl]
      exact ‹IsClosedImmersion i.hom.hom.left›
    intro b
    obtain ⟨y, hy⟩ := (IsClosedImmersion.isAffine_surjective_of_isAffine
      (Spec.map (CommRingCat.ofHom φ.toRingHom))).2 ((Scheme.ΓSpecIso (.of B)).inv b)
    obtain ⟨x, rfl⟩ := (Scheme.ΓSpecIso (.of (MonoidAlgebra k M))).symm.commRingCatIsoToRingEquiv.surjective y
    refine ⟨x, (Scheme.ΓSpecIso (.of B)).symm.commRingCatIsoToRingEquiv.injective ?_⟩
    exact congr(($(Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom φ.toRingHom))).hom x).trans hy
  let χ : M →* Bˣ := MonoidHom.toHomUnits ((φ : MonoidAlgebra k M →* B).comp (MonoidAlgebra.of k M))
  have hχ (m : M) : (χ m : B) = φ (MonoidAlgebra.single m 1) := rfl
  -- the values of `χ` are group-like
  have hcom (m : M) : Coalgebra.comul (R := k) (χ m : B) = (χ m : B) ⊗ₜ[k] (χ m : B) := by
    have h1 : pt (algPoints (specGrp k (MonoidAlgebra k M)).X) (Bialgebra.comulAlgHom k B) (homPt i) =
        pt (algPoints (specGrp k (MonoidAlgebra k M)).X) Algebra.TensorProduct.includeLeft (homPt i) *
          pt (algPoints (specGrp k (MonoidAlgebra k M)).X) Algebra.TensorProduct.includeRight (homPt i) := by
      let w : (Spec (.of B)).asOver (Spec (.of k)) ⟶ (specGrp k (MonoidAlgebra k M)).X := i.hom.hom
      have hw : IsMonHom w := i.hom.isMonHom_hom
      exact pt_comul_of_isMonHom (R := k) (A := B) (G := (specGrp k (MonoidAlgebra k M)).X) w
    rw [← hφw, pt_specPt, pt_specPt, pt_specPt] at h1
    have h2 : WithConv.toConv ((Bialgebra.comulAlgHom k B).comp φ) =
        WithConv.toConv ((Algebra.TensorProduct.includeLeft : B →ₐ[k] B ⊗[k] B).comp φ) *
          WithConv.toConv ((Algebra.TensorProduct.includeRight : B →ₐ[k] B ⊗[k] B).comp φ) :=
      (Spec.mapMulEquiv (R := k) (S := MonoidAlgebra k M) (T := B ⊗[k] B)).injective
        (h1.trans (map_mul (Spec.mapMulEquiv (R := k) (S := MonoidAlgebra k M) (T := B ⊗[k] B)) _ _).symm)
    have h3 := congr(($h2).ofConv (MonoidAlgebra.single m 1))
    refine h3.trans ((AlgHom.convMul_apply _ _ _).trans ?_)
    rw [MonoidAlgebra.comul_single, CommSemiring.comul_apply, TensorProduct.map_tmul]
    refine (Algebra.TensorProduct.lift_tmul _ _ (fun _ _ ↦ Commute.all _ _) _ _).trans ?_
    change (φ (MonoidAlgebra.lsingle m 1) ⊗ₜ[k] (1 : B)) * ((1 : B) ⊗ₜ[k] φ (MonoidAlgebra.lsingle m 1)) = _
    rw [Algebra.TensorProduct.tmul_mul_tmul, _root_.mul_one, _root_.one_mul]
    rfl
  let N : Type u := M ⧸ χ.ker
  let χ' : N →* Bˣ := QuotientGroup.kerLift χ
  have hχ' (m : M) : χ' (QuotientGroup.mk m) = χ m := rfl
  have hcom' (n : N) : Coalgebra.comul (R := k) (χ' n : B) = (χ' n : B) ⊗ₜ[k] (χ' n : B) := by
    obtain ⟨m, rfl⟩ := QuotientGroup.mk_surjective n
    exact hcom m
  let ψ : MonoidAlgebra k N →ₐ[k] B := MonoidAlgebra.lift k B N ((Units.coeHom B).comp χ')
  have hψ1 : Function.Injective ψ := lift_injective_of_comul χ' (QuotientGroup.kerLift_injective χ) hcom'
  have hψs (n : N) (r : k) : ψ (MonoidAlgebra.single n r) = r • (χ' n : B) := MonoidAlgebra.lift_single _ _ _
  have hψ2 : Function.Surjective ψ := fun b ↦ by
    obtain ⟨x, rfl⟩ := hφ b
    induction x using MonoidAlgebra.induction_linear with
    | zero => exact ⟨0, by rw [map_zero, map_zero]⟩
    | add x y hx hy =>
      obtain ⟨x', hx'⟩ := hx
      obtain ⟨y', hy'⟩ := hy
      exact ⟨x' + y', by rw [map_add, map_add, hx', hy']⟩
    | single m r =>
      refine ⟨MonoidAlgebra.single (QuotientGroup.mk m) r, ?_⟩
      rw [hψs, hχ', hχ, ← map_smul, MonoidAlgebra.smul_single, smul_eq_mul, _root_.mul_one]
  -- the isomorphism with `Spec k[N]`
  let v : (Spec (.of B)).asOver (Spec (.of k)) ⟶ (specGrp k (MonoidAlgebra k N)).X := specPt ψ
  have hvl : v.left = Spec.map (CommRingCat.ofHom ψ.toRingHom) := rfl
  have hvm : IsMonHom v := by
    refine isMonHom_of_pt_comul (R := k) (A := B) (G := (specGrp k (MonoidAlgebra k N)).X) v ?_
    have h2 : WithConv.toConv ((Bialgebra.comulAlgHom k B).comp ψ) =
        WithConv.toConv ((Algebra.TensorProduct.includeLeft : B →ₐ[k] B ⊗[k] B).comp ψ) *
          WithConv.toConv ((Algebra.TensorProduct.includeRight : B →ₐ[k] B ⊗[k] B).comp ψ) := by
      have e (θ θ' : MonoidAlgebra k N →ₐ[k] B ⊗[k] B) (h : ∀ n, θ (MonoidAlgebra.single n 1) =
          θ' (MonoidAlgebra.single n 1)) : θ = θ' := by
        refine AlgHom.ext fun x ↦ ?_
        induction x using MonoidAlgebra.induction_linear with
        | zero => rw [map_zero, map_zero]
        | add x y hx hy => rw [map_add, map_add, hx, hy]
        | single n r =>
          have e1 : MonoidAlgebra.single n r = r • (MonoidAlgebra.single n 1 : MonoidAlgebra k N) := by
            rw [MonoidAlgebra.smul_single, smul_eq_mul, _root_.mul_one]
          rw [e1, map_smul, map_smul, h]
      refine WithConv.ofConv_injective (e _ _ fun n ↦ ?_)
      refine Eq.trans ?_ (AlgHom.convMul_apply _ _ _).symm
      rw [MonoidAlgebra.comul_single, CommSemiring.comul_apply, TensorProduct.map_tmul]
      refine Eq.trans ?_ (Algebra.TensorProduct.lift_tmul _ _ (fun _ _ ↦ Commute.all _ _) _ _).symm
      change Coalgebra.comul (R := k) (ψ (MonoidAlgebra.single n 1)) =
        (ψ (MonoidAlgebra.single n 1) ⊗ₜ[k] (1 : B)) * ((1 : B) ⊗ₜ[k] ψ (MonoidAlgebra.single n 1))
      rw [Algebra.TensorProduct.tmul_mul_tmul, _root_.mul_one, _root_.one_mul, hψs, one_smul, hcom']
    have h3 : specPt ((Bialgebra.comulAlgHom k B).comp ψ) =
        specPt ((Algebra.TensorProduct.includeLeft : B →ₐ[k] B ⊗[k] B).comp ψ) *
          specPt ((Algebra.TensorProduct.includeRight : B →ₐ[k] B ⊗[k] B).comp ψ) :=
      (congrArg (Spec.mapMulEquiv (R := k) (S := MonoidAlgebra k N) (T := B ⊗[k] B)) h2).trans
        (map_mul (Spec.mapMulEquiv (R := k) (S := MonoidAlgebra k N) (T := B ⊗[k] B)) _ _)
    rw [← pt_specPt, ← pt_specPt, ← pt_specPt] at h3
    exact h3
  have hiso : IsIso v.left := by
    let ε : MonoidAlgebra k N ≃+* B := RingEquiv.ofBijective ψ.toRingHom ⟨hψ1, hψ2⟩
    have h6 : IsIso (CommRingCat.ofHom ψ.toRingHom) := inferInstanceAs (IsIso ε.toCommRingCatIso.hom)
    have h7 : IsIso (Spec.map (CommRingCat.ofHom ψ.toRingHom)) :=
      inferInstanceAs (IsIso (Scheme.Spec.map (CommRingCat.ofHom ψ.toRingHom).op))
    rw [hvl]
    exact h7
  have h4 : IsIso ((Over.forget _).map v) := hiso
  have h5 : IsIso v := isIso_of_reflects_iso v (Over.forget _)
  let E : specGrp k B ≅ Grp.mk (specMonoidAlgebra k N) := Grp.mkIso' (asIso v)
  exact ⟨N, inferInstance, ⟨E ≪≫ (diagonalizableGroupSpecIso k).symm⟩⟩

end Subgroup

section Theorem

variable {H G : Grp (Over (Spec (.of k)))}

/-- IX.8.1, diagonalizable groups: over a field, a closed subgroup of a diagonalizable group is diagonalizable. (SGA: every
subgroup scheme. Over a field every quasi-compact subgroup scheme is closed, VI_A 2.5.2. The quotient `G / H` is not treated.) -/
theorem isDiagonalizable_of_isClosedImmersion (hG : IsDiagonalizable G) (i : H ⟶ G) [IsClosedImmersion i.hom.hom.left] :
    IsDiagonalizable H := by
  obtain ⟨M, _, ⟨e⟩⟩ := hG
  have h1 : IsAffineHom G.X.hom := (isMultiplicativeType_of_isDiagonalizable ⟨M, _, ⟨e⟩⟩).isAffineHom
  have h2 : IsAffineHom H.X.hom := by
    rw [← Over.w i.hom.hom]
    infer_instance
  obtain ⟨B, _, _, ⟨e'⟩⟩ := exists_specGrp_iso H
  let j := e ≪≫ diagonalizableGroupSpecIso k
  let i' : specGrp k B ⟶ specGrp k (MonoidAlgebra k M) := e'.inv ≫ i ≫ j.hom
  have hi' : IsClosedImmersion i'.hom.hom.left := by
    let a : H.X.left ≅ (specGrp k B).X.left := (Over.forget _).mapIso ((Grp.forget _).mapIso e')
    let b : G.X.left ≅ (specGrp k (MonoidAlgebra k M)).X.left := (Over.forget _).mapIso ((Grp.forget _).mapIso j)
    have ha : IsClosedImmersion a.inv := inferInstance
    have hb : IsClosedImmersion b.hom := inferInstance
    have h3 : IsClosedImmersion (a.inv ≫ i.hom.hom.left ≫ b.hom) := inferInstance
    exact h3
  obtain ⟨N, _, hN⟩ := exists_isSplitBy_of_isClosedImmersion i'
  exact ⟨N, _, hN.of_iso e'⟩

/-- IX.8.1, groups of multiplicative type: over a field, a closed subgroup of a group of multiplicative type is of multiplicative
type. (The quotient `G / H` is not treated.) -/
theorem isMultiplicativeType_of_isClosedImmersion (hG : IsMultiplicativeType G) (i : H ⟶ G)
    [IsClosedImmersion i.hom.hom.left] : IsMultiplicativeType H := by
  obtain ⟨M, _, K, _, x, -, hM⟩ := hG.exists_hasType (IsLocalRing.closedPoint k)
  let i' := (GroupScheme.baseChange x).map i
  have hi' : IsClosedImmersion i'.hom.hom.left :=
    MorphismProperty.of_isPullback (P := @IsClosedImmersion) (isPullback_pullback_map_left x i.hom.hom) ‹_›
  have h1 := isDiagonalizable_of_isClosedImmersion hM.isDiagonalizable i'
  let φ : k →+* K := (Spec.preimage x).hom
  let : Algebra k K := φ.toAlgebra
  have hx : x = Spec.map (CommRingCat.ofHom (algebraMap k K)) := (Spec.map_preimage x).symm
  have h2 : Flat x := by
    rw [hx]
    exact Flat.SpecMap_iff.mpr (RingHom.Flat.of_isField (Field.toIsField _) _)
  have h3 : Surjective x := ⟨fun y ↦ ⟨IsLocalRing.closedPoint K, Subsingleton.elim (α := PrimeSpectrum k) _ _⟩⟩
  exact isMultiplicativeType_of_baseChange x (isMultiplicativeType_of_isDiagonalizable h1)

end Theorem

end SGA.SGA3.ExposeIX
