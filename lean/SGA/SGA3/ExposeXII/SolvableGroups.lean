/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import Mathlib.RingTheory.HopfAlgebra.Convolution
import Mathlib.RingTheory.Localization.Away.AdjoinRoot
import SGA.Foundations.LinearGroup.FixedLines
import SGA.SGA3.ExposeVIA.OverField
import SGA.SGA3.ExposeXII.CentralTori

/-!
# SGA 3, Exposé XII: connected solvable groups over an algebraically closed field

Let `G` be a smooth connected affine group over an algebraically closed field `Ω`, whose group of points `G(Ω)` is solvable. A representation of `G = Spec C`
is given by a matrix `a` with entries in `C` such that `Δ(a i j) = ∑ l, a i l ⊗ a l j` and `ε(a i j) = δ i j`.

* `exists_flag_of_connected_solvable`: the theorem of Lie and Kolchin. Every representation of `G` stabilizes a complete flag.
* `exists_fixed_line_of_connected_solvable`: Borel's fixed point theorem, for a closed stable set of the projective space of a representation.

SGA 3 quotes both from the Chevalley seminar ("BIBLE", exposés 5 and 6). They are not numbered in SGA 3.
-/

set_option backward.isDefEq.respectTransparency.types false

universe u

open CategoryTheory Limits Opposite AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory TensorProduct Matrix
open MonObj SGA.SGA3.ExposeVIII SGA.SGA3.ExposeIX SGA.SGA3.ExposeX SGA.SGA3.ExposeXI GroupScheme

namespace SGA.SGA3.ExposeXII

variable {Ω : Type u} [Field Ω] {C : Type u} [CommRing C] [HopfAlgebra Ω C]

/-- A nonzero element of a domain of finite type over an algebraically closed field is not zero at some point. -/
lemma exists_algHom_ne_zero [IsAlgClosed Ω] {C : Type u} [CommRing C] [Algebra Ω C] [Algebra.FiniteType Ω C] [IsDomain C] {e : C} (he : e ≠ 0) :
    ∃ x : C →ₐ[Ω] Ω, x e ≠ 0 := by
  let A := Localization.Away e
  have hnt : Nontrivial A := (IsLocalization.injective A (powers_le_nonZeroDivisors_of_noZeroDivisors he)).nontrivial
  have hft : Algebra.FiniteType Ω A := Algebra.FiniteType.trans (S := C) inferInstance inferInstance
  obtain ⟨m, hm⟩ := Ideal.exists_maximal A
  let := Ideal.Quotient.field m
  have hfin : Module.Finite Ω (A ⧸ m) := finite_of_finite_type_of_isJacobsonRing Ω (A ⧸ m)
  have hb : Function.Bijective (algebraMap Ω (A ⧸ m)) := IsAlgClosed.algebraMap_bijective_of_isIntegral
  let ε : Ω ≃ₐ[Ω] A ⧸ m := AlgEquiv.ofBijective (Algebra.ofId Ω (A ⧸ m)) hb
  let x : C →ₐ[Ω] Ω := (ε.symm.toAlgHom.comp (Ideal.Quotient.mkₐ Ω m)).comp (IsScalarTower.toAlgHom Ω C A)
  refine ⟨x, fun h ↦ ?_⟩
  have h1 : IsUnit (x e) := (IsLocalization.map_units A (⟨e, Submonoid.mem_powers e⟩ : Submonoid.powers e)).map (ε.symm.toAlgHom.comp (Ideal.Quotient.mkₐ Ω m))
  rw [h] at h1
  exact not_isUnit_zero h1

/-- The inverse of a point. -/
lemma algPoint_inv (x : C →ₐ[Ω] Ω) : (algPoint x)⁻¹ = algPoint (x.comp (HopfAlgebra.antipodeAlgHom Ω C)) :=
  (map_inv (Spec.mapMulEquiv (R := Ω) (S := C) (T := Ω)) (WithConv.toConv x)).symm

/-- The unit. -/
lemma algPoint_counit : algPoint (Bialgebra.counitAlgHom Ω C) = 1 := by
  refine Eq.trans ?_ (map_one (Spec.mapMulEquiv (R := Ω) (S := C) (T := Ω)))
  refine congrArg (fun x : C →ₐ[Ω] Ω ↦ Spec.mapMulEquiv (R := Ω) (S := C) (T := Ω) (WithConv.toConv x)) ?_
  exact AlgHom.ext fun c ↦ rfl

section Rep

variable {N : ℕ} {a : Matrix (Fin N) (Fin N) C} (ha : ∀ i j, Coalgebra.comul (R := Ω) (a i j) = ∑ l, a i l ⊗ₜ[Ω] a l j)
  (hc : ∀ i j, Coalgebra.counit (R := Ω) (a i j) = if i = j then 1 else 0)

include ha hc in
/-- The representation on the points that is defined by a matrix `a` with `Δ(a i j) = ∑ l, a i l ⊗ a l j` and `ε(a i j) = δ i j`. -/
theorem exists_representation_fieldPoints : ∃ ρ : FieldPoints Ω C →* GL (Fin N) Ω,
    ∀ (x : C →ₐ[Ω] Ω) (i j : Fin N), (ρ (algPoint x) : Matrix (Fin N) (Fin N) Ω) i j = x (a i j) := by
  let r (p : FieldPoints Ω C) : Matrix (Fin N) (Fin N) Ω := fun i j ↦ (exists_algPoint_eq p).choose (a i j)
  have hr (x : C →ₐ[Ω] Ω) (i j : Fin N) : r (algPoint x) i j = x (a i j) := by
    have h1 := algPoint_injective (exists_algPoint_eq (algPoint x)).choose_spec
    change (exists_algPoint_eq (algPoint x)).choose (a i j) = _
    rw [h1]
  let r' : FieldPoints Ω C →* Matrix (Fin N) (Fin N) Ω :=
    { toFun := r
      map_one' := by
        rw [← algPoint_counit]
        ext i j
        rw [hr, Bialgebra.counitAlgHom_apply, hc, Matrix.one_apply]
      map_mul' := fun p q ↦ by
        obtain ⟨x, rfl⟩ := exists_algPoint_eq p
        obtain ⟨y, rfl⟩ := exists_algPoint_eq q
        ext i j
        rw [algPoint_mul, hr, pairMap_comul_apply ha, Matrix.mul_apply]
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        rw [hr, hr] }
  exact ⟨r'.toHomUnits, hr⟩

/-- The regular functions on the points are given by elements of `C`. -/
lemma exists_eq_of_mem_regularFunctions {ρ : FieldPoints Ω C →* GL (Fin N) Ω}
    (hρ : ∀ (x : C →ₐ[Ω] Ω) (i j : Fin N), (ρ (algPoint x) : Matrix (Fin N) (Fin N) Ω) i j = x (a i j)) {f : FieldPoints Ω C → Ω}
    (hf : f ∈ regularFunctions ρ) : ∃ c : C, ∀ x : C →ₐ[Ω] Ω, f (algPoint x) = x c := by
  induction hf using Algebra.adjoin_induction with
  | mem f hf =>
    rcases hf with ⟨p, rfl⟩ | ⟨p, rfl⟩
    · exact ⟨a p.1 p.2, fun x ↦ hρ x _ _⟩
    · refine ⟨HopfAlgebra.antipode Ω (a p.1 p.2), fun x ↦ ?_⟩
      change (ρ (algPoint x)⁻¹ : Matrix (Fin N) (Fin N) Ω) p.1 p.2 = _
      rw [algPoint_inv, hρ]
      rfl
  | algebraMap c => exact ⟨algebraMap Ω C c, fun x ↦ (x.commutes c).symm⟩
  | add f h _ _ hf hh =>
    obtain ⟨c, hc⟩ := hf
    obtain ⟨d, hd⟩ := hh
    exact ⟨c + d, fun x ↦ by rw [Pi.add_apply, hc, hd, map_add]⟩
  | mul f h _ _ hf hh =>
    obtain ⟨c, hc⟩ := hf
    obtain ⟨d, hd⟩ := hh
    exact ⟨c * d, fun x ↦ by rw [Pi.mul_apply, hc, hd, map_mul]⟩

/-- If `C` is a domain of finite type over an algebraically closed field, the group of points is irreducible. -/
lemma isIrreducibleFor_fieldPoints [IsAlgClosed Ω] [Algebra.FiniteType Ω C] [IsDomain C] {ρ : FieldPoints Ω C →* GL (Fin N) Ω}
    (hρ : ∀ (x : C →ₐ[Ω] Ω) (i j : Fin N), (ρ (algPoint x) : Matrix (Fin N) (Fin N) Ω) i j = x (a i j)) :
    IsIrreducibleFor ρ (Set.univ : Set (FieldPoints Ω C)) := by
  intro f hf h hh p _ q _ hfp hhq
  obtain ⟨c, hc⟩ := exists_eq_of_mem_regularFunctions hρ hf
  obtain ⟨d, hd⟩ := exists_eq_of_mem_regularFunctions hρ hh
  obtain ⟨x, rfl⟩ := exists_algPoint_eq p
  obtain ⟨y, rfl⟩ := exists_algPoint_eq q
  have hc0 : c ≠ 0 := fun h0 ↦ hfp (by rw [hc, h0, map_zero])
  have hd0 : d ≠ 0 := fun h0 ↦ hhq (by rw [hd, h0, map_zero])
  obtain ⟨z, hz⟩ := exists_algHom_ne_zero (Ω := Ω) (mul_ne_zero hc0 hd0)
  rw [map_mul] at hz
  exact ⟨algPoint z, Set.mem_univ _, by rw [hc]; exact left_ne_zero_of_mul hz, by rw [hd]; exact right_ne_zero_of_mul hz⟩

end Rep

section Group

variable [IsAlgClosed Ω] {G : Grp (Over (Spec (.of Ω)))} [Smooth G.X.hom] (eG : G ≅ specGrp Ω C)

include eG in
omit [IsAlgClosed Ω] in
/-- The Hopf algebra of a smooth affine group is of finite type. -/
lemma finiteType_of_specGrp_iso : Algebra.FiniteType Ω C := by
  have hiso : IsIso eG.inv.hom.hom.left := by
    have : IsIso eG.inv.hom.hom := inferInstanceAs (IsIso ((Grp.forget _).mapIso eG).inv)
    exact inferInstanceAs (IsIso ((Over.forget _).map eG.inv.hom.hom))
  have h1 : LocallyOfFiniteType (Spec.map (CommRingCat.ofHom (algebraMap Ω C))) := by
    have h2 : eG.inv.hom.hom.left ≫ G.X.hom = (specGrp Ω C).X.hom := Over.w _
    have : LocallyOfFiniteType (specGrp Ω C).X.hom := by
      rw [← h2]
      infer_instance
    exact this
  rw [HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)] at h1
  exact (RingHom.finiteType_algebraMap (A := Ω) (B := C)).mp h1

include eG in
omit [IsAlgClosed Ω] in
/-- The Hopf algebra of a smooth connected affine group over an algebraically closed field is a domain. -/
lemma isDomain_of_specGrp_iso [ConnectedSpace G.X.left] : IsDomain C := by
  have h1 : IrreducibleSpace G.X.left := ExposeVIA.irreducibleSpace_of_connectedSpace G.X
  have h2 : IsReduced G.X.left := isReduced_of_smooth G.X.hom
  have h3 : IsIntegral G.X.left := isIntegral_of_irreducibleSpace_of_isReduced G.X.left
  have hiso : IsIso eG.hom.hom.hom.left := by
    have : IsIso eG.hom.hom.hom := inferInstanceAs (IsIso ((Grp.forget _).mapIso eG).hom)
    exact inferInstanceAs (IsIso ((Over.forget _).map eG.hom.hom.hom))
  let ε : Spec (.of C) ≅ G.X.left := (asIso eG.hom.hom.hom.left).symm
  have hne : Nonempty (Spec (.of C)) := ⟨ε.inv h3.nonempty.some⟩
  have h4 : IsIntegral (Spec (.of C)) := isIntegral_of_isOpenImmersion ε.hom
  exact (affine_isIntegral_iff (.of C)).mp h4

include eG in
omit [IsAlgClosed Ω] [Smooth G.X.hom] in
/-- The group of points of `Spec C` is solvable if the group of points of `G` is so. -/
lemma isSolvable_fieldPoints [Group.IsSolvable (Over.mk (𝟙 (Spec (.of Ω))) ⟶ G.X)] : Group.IsSolvable (FieldPoints Ω C) :=
  Group.isSolvable_of_isSolvable_injective (f := fieldPointsHom eG) (fieldPointsHom_bijective eG).1

include eG in
/-- **Lie–Kolchin**: let `G = Spec C` be a smooth connected affine group over an algebraically closed field, whose group of points is solvable. Every
representation of `G` stabilizes a complete flag. (The representation is given by a matrix `a`, the flag by a sequence of vectors.) -/
theorem exists_flag_of_connected_solvable [ConnectedSpace G.X.left] [Group.IsSolvable (Over.mk (𝟙 (Spec (.of Ω))) ⟶ G.X)] {N : ℕ}
    {a : Matrix (Fin N) (Fin N) C} (ha : ∀ i j, Coalgebra.comul (R := Ω) (a i j) = ∑ l, a i l ⊗ₜ[Ω] a l j)
    (hc : ∀ i j, Coalgebra.counit (R := Ω) (a i j) = if i = j then 1 else 0) :
    ∃ x : ℕ → Fin N → Ω, flagOf x N = ⊤ ∧ ∀ (y : C →ₐ[Ω] Ω) (i : ℕ), ∀ u ∈ flagOf x i, a.map y *ᵥ u ∈ flagOf x i := by
  have i1 := finiteType_of_specGrp_iso eG
  have i2 := isDomain_of_specGrp_iso eG
  have i3 := isSolvable_fieldPoints eG
  obtain ⟨ρ, hρ⟩ := exists_representation_fieldPoints ha hc
  obtain ⟨x, hx, htop⟩ := exists_flag_of_isSolvable (isIrreducibleFor_fieldPoints hρ)
  rw [Fintype.card_fin] at htop
  refine ⟨x, htop, fun y i u hu ↦ ?_⟩
  have h1 : a.map y = ρ (algPoint y) := Matrix.ext fun i j ↦ (hρ y i j).symm
  rw [h1]
  exact mem_flagStabilizer.mp (hx ⟨_, rfl⟩) i u hu

include eG in
/-- **Borel's fixed point theorem**: let `G = Spec C` be a smooth connected affine group over an algebraically closed field, whose group of points is
solvable. Let `a` be the matrix of a representation, and `Z` a closed cone of vectors that is stable under `G`, not only `0`. Then `Z` contains an
eigenvector of `G`. (SGA and BIBLE: `G` has a fixed point on every nonempty complete variety. Here it is a closed set of a projective space on which `G`
acts by a representation.) -/
theorem exists_fixed_line_of_connected_solvable [ConnectedSpace G.X.left] [Group.IsSolvable (Over.mk (𝟙 (Spec (.of Ω))) ⟶ G.X)] {N : ℕ}
    {a : Matrix (Fin N) (Fin N) C} (ha : ∀ i j, Coalgebra.comul (R := Ω) (a i j) = ∑ l, a i l ⊗ₜ[Ω] a l j)
    (hc : ∀ i j, Coalgebra.counit (R := Ω) (a i j) = if i = j then 1 else 0) {Z : Set (Fin N → Ω)} (hZ : MvPolynomial.IsZariskiClosed Z)
    (hcone : ∀ c : Ω, c ≠ 0 → ∀ z ∈ Z, c • z ∈ Z) (hst : ∀ y : C →ₐ[Ω] Ω, ∀ z ∈ Z, a.map y *ᵥ z ∈ Z) (hne : ∃ z ∈ Z, z ≠ 0) :
    ∃ z ∈ Z, z ≠ 0 ∧ ∀ y : C →ₐ[Ω] Ω, ∃ c : Ω, a.map y *ᵥ z = c • z := by
  have i1 := finiteType_of_specGrp_iso eG
  have i2 := isDomain_of_specGrp_iso eG
  have i3 := isSolvable_fieldPoints eG
  obtain ⟨ρ, hρ⟩ := exists_representation_fieldPoints ha hc
  have h1 (y : C →ₐ[Ω] Ω) : a.map y = ρ (algPoint y) := Matrix.ext fun i j ↦ (hρ y i j).symm
  obtain ⟨z, hz, hz0, hzc⟩ := exists_fixed_line (isIrreducibleFor_fieldPoints hρ) hZ hcone (fun g z hz ↦ by
    obtain ⟨y, rfl⟩ := exists_algPoint_eq g
    rw [← h1]
    exact hst y z hz) hne
  exact ⟨z, hz, hz0, fun y ↦ by
    rw [h1]
    exact hzc _⟩

end Group

end SGA.SGA3.ExposeXII
