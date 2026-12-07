/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA4.ExposeXIX.UnitsAwayFromParameter
import SGA.Foundations.Etale.AbelianSheaves
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.KummerTheory.CohomologySequence
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.KummerTheory.RootsOfUnityDegreeZero
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Picard.MultiplicativeFirstCohomology
import StacksFrontier.AlgebraicGeometry.PicardGroup.OpenUFD
import StacksFrontier.RingTheory.RegularLocalRing.UniqueFactorization
import StacksFrontier.RingTheory.RegularLocalRing.RegularParameterFactorization

/-!
# SGA 4, Exposé XIX, 1.3: the cohomology of `μ_n` on `Spec A[1/x]` in degrees 0 and 1

Let `A` be a strictly local regular ring, `x` a prime element and `n` an integer invertible in `A`.
On `U = Spec A[1/x]` the group `H⁰(U, μ_n)` is the group of `n`-th roots of unity of `A`, and
`H¹(U, μ_n)` is `ℤ/n`, with the class of `x` as generator.

The proof. The ring `A[1/x]` is factorial, so `Pic U = 0`, and the Kummer sequence says that
`H¹(U, μ_n)` is the group of units of `A[1/x]` modulo `n`-th powers. `UnitsAwayFromParameter`
computes this group.
-/

universe u

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry

namespace SGA.SGA4.ExposeXIX

section Henselian

/-- In a strictly local ring in which `n` is invertible, every unit is an `n`-th power. -/
theorem exists_pow_eq_of_isUnit_natCast {A : Type u} [CommRing A] [HenselianLocalRing A]
    [IsSepClosed (IsLocalRing.ResidueField A)] {n : ℕ} (hn : IsUnit (n : A)) (a : Aˣ) :
    ∃ b : Aˣ, b ^ n = a := by
  have hn0 : n ≠ 0 := by
    rintro rfl
    simp at hn
  let k := IsLocalRing.ResidueField A
  have hnk : (n : k) ≠ 0 := by
    have := hn.map (IsLocalRing.residue A)
    rw [map_natCast] at this
    exact this.ne_zero
  have : NeZero (n : k) := ⟨hnk⟩
  obtain ⟨z, hz⟩ := IsSepClosed.exists_pow_nat_eq (IsLocalRing.residue A (a : A)) n
  have hz0 : z ≠ 0 := by
    rintro rfl
    rw [zero_pow hn0] at hz
    exact ((a.isUnit.map (IsLocalRing.residue A)).ne_zero) hz.symm
  obtain ⟨z0, rfl⟩ := IsLocalRing.residue_surjective z
  obtain ⟨b, hb, -⟩ := HenselianLocalRing.is_henselian (Polynomial.X ^ n - Polynomial.C (a : A))
    (Polynomial.monic_X_pow_sub_C _ hn0) z0 (by
      rw [← IsLocalRing.residue_eq_zero_iff]
      simp [hz]) (by
      rw [← IsLocalRing.residue_ne_zero_iff_isUnit]
      simp [Polynomial.derivative_X_pow, hz0, hnk])
  have hb' : b ^ n = a := by
    have := hb
    simpa [Polynomial.IsRoot, sub_eq_zero] using this
  have hbu : IsUnit b := isUnit_of_pow_eq_unit hb' hn0
  exact ⟨hbu.unit, Units.ext hb'⟩
where
  isUnit_of_pow_eq_unit {A : Type u} [CommRing A] {b : A} {a : Aˣ} {n : ℕ} (h : b ^ n = a)
      (hn : n ≠ 0) : IsUnit b :=
    (isUnit_pow_iff hn).1 (h ▸ a.isUnit)

end Henselian

section Units

/-- `H⁰(X, 𝔾_m)` is the group of units on `X`. -/
noncomputable def h0MultiplicativeAddEquiv (X : Scheme.{u}) :
    Sheaf.H.{u + 1} (Stacks.Kummer.multiplicativeSheaf.{u, 0} X) 0 ≃+ Additive (Γ(X, ⊤))ˣ :=
  letI : MorphismProperty.ContainsIdentities (@Etale.{u}) := ⟨fun _ => inferInstance⟩
  (Sheaf.H.equiv₀ (Stacks.Kummer.multiplicativeSheaf.{u, 0} X)
    (MorphismProperty.Over.mkIdTerminal _ _ : IsTerminal (Scheme.Etale.mk (𝟙 X)))).trans
      AddEquiv.ulift

/-- The `n`-th power map on `𝔾_m` is the `n`-th power on units. -/
theorem h0MultiplicativeAddEquiv_powMap (X : Scheme.{u}) (n : ℕ)
    (y : Sheaf.H.{u + 1} (Stacks.Kummer.multiplicativeSheaf.{u, 0} X) 0) :
    h0MultiplicativeAddEquiv X (Sheaf.H.map.{u + 1} (Stacks.Kummer.powMap.{u, 0} X n) 0 y) =
      n • h0MultiplicativeAddEquiv X y := by
  let : MorphismProperty.ContainsIdentities (@Etale.{u}) := ⟨fun _ => inferInstance⟩
  have hT : IsTerminal (Scheme.Etale.mk (𝟙 X)) := MorphismProperty.Over.mkIdTerminal _ _
  obtain ⟨a, ha⟩ := Stacks.Kummer.ofUnit_surjective
    (Sheaf.H.equiv₀ (Stacks.Kummer.multiplicativeSheaf.{u, 0} X) hT y)
  change (Sheaf.H.equiv₀ _ hT (Sheaf.H.map.{u + 1} (Stacks.Kummer.powMap.{u, 0} X n) 0 y)).down =
    n • (Sheaf.H.equiv₀ _ hT y).down
  rw [← Sheaf.H.equiv₀_naturality, ← ha, Stacks.Kummer.powMap_app_ofUnit]
  change Additive.ofMul (a ^ n) = n • Additive.ofMul a
  rw [ofMul_pow]

/-- The Kummer class in `H¹(X, μ_n)` of a unit on `X`. -/
noncomputable def kummerClass (X : Scheme.{u}) {n : ℕ} (hn0 : n ≠ 0)
    (hX : IsUnit ((n : ℕ) : Γ(X, ⊤))) :
    Additive (Γ(X, ⊤))ˣ →+ Sheaf.H.{u + 1} (Stacks.Kummer.rootsOfUnitySheaf.{u, 0} X n) 1 :=
  (Stacks.Kummer.kummerδ.{u + 1, u, 0} X hn0 hX 0).comp
    (h0MultiplicativeAddEquiv X).symm.toAddMonoidHom

/-- `kummerClass` through `h0MultiplicativeAddEquiv`. -/
theorem kummerClass_apply (X : Scheme.{u}) {n : ℕ} (hn0 : n ≠ 0)
    (hX : IsUnit ((n : ℕ) : Γ(X, ⊤)))
    (y : Sheaf.H.{u + 1} (Stacks.Kummer.multiplicativeSheaf.{u, 0} X) 0) :
    kummerClass X hn0 hX (h0MultiplicativeAddEquiv X y) =
      Stacks.Kummer.kummerδ.{u + 1, u, 0} X hn0 hX 0 y := by
  unfold kummerClass
  rw [AddMonoidHom.comp_apply]
  congr 1
  exact AddEquiv.symm_apply_apply _ _

/-- The Kummer class of a unit is zero if and only if the unit is an `n`-th power. -/
theorem kummerClass_eq_zero_iff (X : Scheme.{u}) {n : ℕ} (hn0 : n ≠ 0)
    (hX : IsUnit ((n : ℕ) : Γ(X, ⊤))) (a : (Γ(X, ⊤))ˣ) :
    kummerClass X hn0 hX (Additive.ofMul a) = 0 ↔ ∃ b : (Γ(X, ⊤))ˣ, b ^ n = a := by
  refine (Stacks.Kummer.mem_range_sheafH_map_powMap_iff.{u + 1, u, 0} X hn0 hX 0 _).symm.trans ?_
  constructor
  · rintro ⟨y, hy⟩
    refine ⟨(h0MultiplicativeAddEquiv X y).toMul, ?_⟩
    have h := h0MultiplicativeAddEquiv_powMap X n y
    rw [hy] at h
    have h2 := (AddEquiv.apply_symm_apply (h0MultiplicativeAddEquiv X)
      (Additive.ofMul a)).symm.trans h
    exact (congrArg Additive.toMul h2).symm
  · rintro ⟨b, rfl⟩
    refine ⟨(h0MultiplicativeAddEquiv X).symm (Additive.ofMul b), ?_⟩
    apply (h0MultiplicativeAddEquiv X).injective
    rw [h0MultiplicativeAddEquiv_powMap, AddEquiv.apply_symm_apply, ofMul_pow]
    exact (AddEquiv.apply_symm_apply (h0MultiplicativeAddEquiv X) _).symm

/-- If `Pic X = 0`, every class in `H¹(X, μ_n)` is the Kummer class of a unit. -/
theorem kummerClass_surjective (X : Scheme.{u}) {n : ℕ} (hn0 : n ≠ 0)
    (hX : IsUnit ((n : ℕ) : Γ(X, ⊤))) [Subsingleton (Stacks.Picard.ofScheme X)] :
    Function.Surjective (kummerClass X hn0 hX) := by
  have : Subsingleton (Sheaf.H.{u + 1} (Stacks.Kummer.multiplicativeSheaf.{u, 0} X) 1) :=
    (Stacks.Kummer.etaleH1MultiplicativeAddEquivPicard.{u + 1, 0, u} X).toEquiv.subsingleton
  intro x
  obtain ⟨y, hy⟩ := (Stacks.Kummer.mem_range_kummerδ_iff.{u + 1, u, 0} X hn0 hX 0 x).2
    (Subsingleton.elim _ _)
  exact ⟨h0MultiplicativeAddEquiv X y, (kummerClass_apply X hn0 hX y).trans hy⟩

end Units

section Parameter

variable {A : Type u} [CommRing A] {x : A} (S : Type u) [CommRing S] [Algebra A S]
  [IsLocalization.Away x S]

/-- The element `x` as a unit on `Spec A[1/x]`. -/
noncomputable def parameterOnSpec : (Γ(Spec (.of S), ⊤))ˣ :=
  Units.mapEquiv (Scheme.ΓSpecIso (.of S)).commRingCatIsoToRingEquiv.symm.toMulEquiv
    (parameterUnit x S)

/-- A unit on `Spec A[1/x]` is an `n`-th power if and only if it is one in `A[1/x]`. -/
theorem exists_pow_eq_on_spec_iff {n : ℕ} (v : Sˣ) :
    (∃ b : (Γ(Spec (.of S), ⊤))ˣ, b ^ n =
      Units.mapEquiv (Scheme.ΓSpecIso (.of S)).commRingCatIsoToRingEquiv.symm.toMulEquiv v) ↔
      ∃ w : Sˣ, w ^ n = v := by
  let e : Sˣ ≃* (Γ(Spec (.of S), ⊤))ˣ :=
    Units.mapEquiv (Scheme.ΓSpecIso (.of S)).commRingCatIsoToRingEquiv.symm.toMulEquiv
  change (∃ b, b ^ n = e v) ↔ _
  constructor
  · rintro ⟨b, hb⟩
    exact ⟨e.symm b, e.injective (by rw [map_pow, MulEquiv.apply_symm_apply, hb])⟩
  · rintro ⟨w, rfl⟩
    exact ⟨e w, (map_pow e w n).symm⟩

variable [IsRegularLocalRing A] (hx : Prime x) {n : ℕ}

include hx in
/-- The Picard group of `Spec A[1/x]` is zero, if `A` is regular and `x` is prime. -/
theorem subsingleton_picard_away : Subsingleton (Stacks.Picard.ofScheme (Spec (.of S))) := by
  have := IsRegularLocalRing.isDomain A
  have := IsRegularLocalRing.uniqueFactorizationMonoid A
  have hS : IsDomain S := IsLocalization.Away.isDomain S hx.ne_zero
  have : UniqueFactorizationMonoid S :=
    UniqueFactorizationMonoid.of_isLocalization (S := Submonoid.powers x) S
  exact Stacks.PicardGroup.subsingleton_of_iso (Scheme.topIso (Spec (.of S)))
    (Stacks.PicardUFD.subsingleton_picardGroup_open_spectrum S ⊤)

variable [HenselianLocalRing A] [IsSepClosed (IsLocalRing.ResidueField A)]

/-- The Kummer class of `x` in `H¹(Spec A[1/x], μ_n)`. -/
noncomputable def parameterClass (hn0 : n ≠ 0)
    (hX : IsUnit ((n : ℕ) : Γ(Spec (.of S), ⊤))) :
    Sheaf.H.{u + 1} (Stacks.Kummer.rootsOfUnitySheaf.{u, 0} (Spec (.of S)) n) 1 :=
  kummerClass (Spec (.of S)) hn0 hX (Additive.ofMul (parameterOnSpec (x := x) S))

include hx in
/-- Every class in `H¹(Spec A[1/x], μ_n)` is a multiple of the class of `x`. -/
theorem exists_zsmul_parameterClass (hn : IsUnit (n : A)) (hn0 : n ≠ 0)
    (hX : IsUnit ((n : ℕ) : Γ(Spec (.of S), ⊤)))
    (y : Sheaf.H.{u + 1} (Stacks.Kummer.rootsOfUnitySheaf.{u, 0} (Spec (.of S)) n) 1) :
    ∃ m : ℤ, m • parameterClass (x := x) S hn0 hX = y := by
  have := IsRegularLocalRing.isDomain A
  have := subsingleton_picard_away S hx
  obtain ⟨a, rfl⟩ := kummerClass_surjective (Spec (.of S)) hn0 hX y
  let e : Sˣ ≃* (Γ(Spec (.of S), ⊤))ˣ :=
    Units.mapEquiv (Scheme.ΓSpecIso (.of S)).commRingCatIsoToRingEquiv.symm.toMulEquiv
  obtain ⟨v, m, hv⟩ := exists_eq_pow_mul_zpow S hx
    (exists_pow_eq_of_isUnit_natCast hn) (e.symm a.toMul)
  refine ⟨m, ?_⟩
  have ha : a = n • Additive.ofMul (e v) + m • Additive.ofMul (parameterOnSpec (x := x) S) := by
    have h1 : a.toMul = e v ^ n * (parameterOnSpec (x := x) S) ^ m := by
      rw [← map_pow]
      change a.toMul = e (v ^ n) * (e (parameterUnit x S)) ^ m
      rw [← map_zpow, ← map_mul, ← hv, MulEquiv.apply_symm_apply]
    exact h1
  have h0 : kummerClass (Spec (.of S)) hn0 hX (n • Additive.ofMul (e v)) = 0 :=
    (kummerClass_eq_zero_iff (Spec (.of S)) hn0 hX (e v ^ n)).2 ⟨e v, rfl⟩
  rw [ha, map_add, h0, zero_add, map_zsmul, parameterClass]

omit [HenselianLocalRing A] [IsSepClosed (IsLocalRing.ResidueField A)] in
include hx in
/-- A multiple `m` of the class of `x` is zero if and only if `n` divides `m`. -/
theorem zsmul_parameterClass_eq_zero_iff (hn0 : n ≠ 0)
    (hX : IsUnit ((n : ℕ) : Γ(Spec (.of S), ⊤))) (m : ℤ) :
    m • parameterClass (x := x) S hn0 hX = 0 ↔ (n : ℤ) ∣ m := by
  have := IsRegularLocalRing.isDomain A
  rw [parameterClass, ← map_zsmul]
  refine (kummerClass_eq_zero_iff (Spec (.of S)) hn0 hX (parameterOnSpec (x := x) S ^ m)).trans ?_
  rw [← zpow_isPow_iff S hx m, ← exists_pow_eq_on_spec_iff S]
  have h : parameterOnSpec (x := x) S ^ m =
      Units.mapEquiv (Scheme.ΓSpecIso (.of S)).commRingCatIsoToRingEquiv.symm.toMulEquiv
        (parameterUnit x S ^ m) := (map_zpow _ _ _).symm
  rw [h]

/-- The map `m ↦ m · (class of x)`. -/
noncomputable def parameterClassHom (hn0 : n ≠ 0) (hX : IsUnit ((n : ℕ) : Γ(Spec (.of S), ⊤))) :
    ℤ →+ Sheaf.H.{u + 1} (Stacks.Kummer.rootsOfUnitySheaf.{u, 0} (Spec (.of S)) n) 1 :=
  zmultiplesHom _ (parameterClass (x := x) S hn0 hX)

omit [HenselianLocalRing A] [IsSepClosed (IsLocalRing.ResidueField A)] in
include hx in
/-- `n` times the class of `x` is zero. -/
theorem parameterClassHom_natCast (hn0 : n ≠ 0) (hX : IsUnit ((n : ℕ) : Γ(Spec (.of S), ⊤))) :
    parameterClassHom (x := x) S hn0 hX n = 0 :=
  (zsmul_parameterClass_eq_zero_iff S hx hn0 hX n).2 dvd_rfl

/-- XIX.1.3, degree 1: let `A` be a strictly local regular ring, `x` a prime element of `A` (for
example a parameter) and `n` an integer invertible in `A`. On `U = Spec A[1/x]` the group
`H¹(U, μ_n)` is `ℤ/n`, and `1` corresponds to the Kummer class of `x`. -/
noncomputable def zmodAddEquivH1 (hn : IsUnit (n : A)) (hn0 : n ≠ 0)
    (hX : IsUnit ((n : ℕ) : Γ(Spec (.of S), ⊤))) :
    ZMod n ≃+ Sheaf.H.{u + 1} (Stacks.Kummer.rootsOfUnitySheaf.{u, 0} (Spec (.of S)) n) 1 :=
  AddEquiv.ofBijective (ZMod.lift n ⟨parameterClassHom (x := x) S hn0 hX,
      parameterClassHom_natCast S hx hn0 hX⟩) (by
    constructor
    · rw [ZMod.lift_injective]
      intro m hm
      rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
      exact (zsmul_parameterClass_eq_zero_iff S hx hn0 hX m).1 hm
    · intro y
      obtain ⟨m, hm⟩ := exists_zsmul_parameterClass S hx hn hn0 hX y
      exact ⟨(m : ZMod n), (ZMod.lift_coe n _ m).trans hm⟩)

/-- The generator `1` of `ℤ/n` goes to the class of `x`. -/
theorem zmodAddEquivH1_one (hn : IsUnit (n : A)) (hn0 : n ≠ 0)
    (hX : IsUnit ((n : ℕ) : Γ(Spec (.of S), ⊤))) :
    zmodAddEquivH1 S hx hn hn0 hX 1 = parameterClass (x := x) S hn0 hX := by
  have h : ((1 : ℤ) : ZMod n) = 1 := Int.cast_one
  rw [← h]
  have h1 : parameterClassHom (x := x) S hn0 hX 1 = parameterClass (x := x) S hn0 hX :=
    one_zsmul (parameterClass (x := x) S hn0 hX)
  exact (ZMod.lift_coe n ⟨parameterClassHom (x := x) S hn0 hX,
    parameterClassHom_natCast S hx hn0 hX⟩ 1).trans h1

omit [HenselianLocalRing A] [IsSepClosed (IsLocalRing.ResidueField A)] in
include hx in
/-- A root of unity of `A[1/x]` lies in `A`. -/
theorem exists_unitOfBase_eq_of_pow_eq_one (hn0 : n ≠ 0) {v : Sˣ} (hv : v ^ n = 1) :
    ∃ a : Aˣ, a ^ n = 1 ∧ unitOfBase S a = v := by
  have := IsRegularLocalRing.isDomain A
  obtain ⟨a, m, rfl⟩ := exists_unit_eq S hx v
  have h1 : unitOfBase S (a ^ n) * parameterUnit x S ^ (m * n) = 1 := by
    rw [map_pow, zpow_mul, zpow_natCast, ← mul_pow, hv]
  have h2 := eq_zero_of_unit_mul_zpow_eq_one S hx h1
  have hm : m = 0 := (mul_eq_zero.1 h2).resolve_right (by exact_mod_cast hn0)
  subst hm
  refine ⟨a, ?_, by rw [zpow_zero, mul_one]⟩
  rw [zero_mul, zpow_zero, mul_one] at h1
  refine Units.ext (algebraMap_injective S hx ?_)
  simpa using congrArg Units.val h1

omit [HenselianLocalRing A] [IsSepClosed (IsLocalRing.ResidueField A)] in
include hx in
/-- The roots of unity of `A` are those of `A[1/x]`. -/
theorem bijective_rootsOfUnityMap (hn0 : n ≠ 0) :
    Function.Bijective (restrictRootsOfUnity (algebraMap A S) n) := by
  have := IsRegularLocalRing.isDomain A
  constructor
  · intro a b hab
    refine Subtype.ext (Units.ext (algebraMap_injective S hx ?_))
    exact congrArg (fun z => ((z : rootsOfUnity n S) : Sˣ).val) hab
  · rintro ⟨v, hv⟩
    obtain ⟨a, ha, hav⟩ := exists_unitOfBase_eq_of_pow_eq_one S hx hn0 hv
    exact ⟨⟨a, ha⟩, Subtype.ext hav⟩

/-- XIX.1.3, degree 0: in the situation of `zmodAddEquivH1`, the group `H⁰(U, μ_n)` is the group of
`n`-th roots of unity of `A`. (Here `A` need not be strictly local.) -/
noncomputable def rootsOfUnityAddEquivH0 (hn0 : n ≠ 0) :
    Additive (rootsOfUnity n A) ≃+
      Sheaf.H.{u + 1} (Stacks.Kummer.rootsOfUnitySheaf.{u, 0} (Spec (.of S)) n) 0 :=
  (MulEquiv.toAdditive ((MulEquiv.ofBijective _ (bijective_rootsOfUnityMap S hx hn0)).trans
    ((Scheme.ΓSpecIso (.of S)).commRingCatIsoToRingEquiv.symm.restrictRootsOfUnity n))).trans
    (Stacks.EtaleCohomology.h0RootsOfUnityAddEquiv.{u, 0, u + 1} (Spec (.of S)) n).symm

end Parameter

end SGA.SGA4.ExposeXIX
