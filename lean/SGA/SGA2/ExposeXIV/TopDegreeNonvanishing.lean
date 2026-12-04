/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.Etale.CohomologicalDimension
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.GaloisCohomology.MaximalProEllVanishing
import StacksFrontier.Topology.Algebra.Group.ProPGroupMaximalExists
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Colimits.PullbackSystemCohomologyColimit
import StacksFrontier.AlgebraicGeometry.Variety.Geometrically.QuasiCompactOpen
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.CohomologicalDimension.FieldExtensionTorsionBound
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.HenselianPairRestriction

/-!
# SGA 2, XIV.3.2: the top degree of the cohomology of a field

Let `K` be a field with `cd_ℓ K = n`. SGA (following Serre, *Cohomologie galoisienne* II §3 Prop. 4) finds a finite
separable extension `L` with `Hⁿ(L, ℤ/ℓ) ≠ 0`, and then uses that `Hⁿ` is right exact on `ℓ`-torsion sheaves.

* `nontrivial_sheafH_of_epi`: in the top degree, cohomology is right exact. If `A ⟶ B` is an epimorphism, `A` is killed
  by `N`, and `d` bounds the cohomology of sheaves killed by `N`, then `H^d(B) ≠ 0` gives `H^d(A) ≠ 0`.
* `exists_nontrivial_sheafH_of_etaleCohomologicalDimensionAt_eq`: if `cd_ℓ X = n ≥ 1`, some sheaf killed by a power of
  `ℓ` has `Hⁿ ≠ 0`.
* `nontrivial_sheafH_fixedField_of_etaleCohomologicalDimensionAt_eq`: Serre's step. Let `H` be a maximal pro-`ℓ`
  subgroup of the Galois group. Then `Hⁿ(L∞, ℤ/ℓ) ≠ 0` for its fixed field `L∞` (from Stacks 0DV8).
* `exists_finiteDimensional_nontrivial_sheafH_of_isAlgebraic`: a class on `Spec Ω`, `Ω/K` algebraic, comes from a finite
  subextension (Stacks 09YQ).
* `exists_nontrivial_sheafH_of_epi`: XIV.3.2 for a sheaf `F` killed by `ℓ^k` with an epimorphism `F ⟶ ℤ/ℓ`.
* `exists_nontrivial_sheafH_constantSheaf`: XIV.3.2 for a constant sheaf `F`, and `n ≥ 1`.

Missing for XIV.3.2 as SGA states it: a constructible `F` on `Spec K` is constant only on some finite separable `K'`,
and one needs `cd_ℓ K' ≥ cd_ℓ K` (SGA 4 X 2.1). With Shapiro's lemma this follows once the trace `π_* π^* G → G` of
`π : Spec K' → Spec K` is known to be onto (Stacks has the trace, `Stacks.EtaleCohomology.finiteEtaleTrace`, but not
this). The case `n = 0` needs that a nonzero constant sheaf on `Spec K` has a nonzero global section.
-/

universe u

open CategoryTheory Limits Opposite AlgebraicGeometry IntermediateField

namespace SGA.SGA2.ExposeXIV

section RightExact

variable {X : Scheme.{u}}

/-- Sections of a sheaf killed by `N` are killed by `N`; a subsheaf of such a sheaf is killed by `N`. -/
theorem nsmul_eq_zero_of_mono {A B : Sheaf X.smallEtaleTopology AddCommGrpCat.{u + 1}} (i : A ⟶ B) [Mono i]
    {N : ℕ} (hB : ∀ (T : X.Etale) (x : B.obj.obj (op T)), N • x = 0) (T : X.Etale) (x : A.obj.obj (op T)) :
    N • x = 0 := by
  have hmono : Mono (i.hom.app (op T)) := by
    have : Mono i.hom := (Sheaf.Hom.mono_iff_presheaf_mono _ _ _).1 inferInstance
    exact (NatTrans.mono_iff_mono_app _).1 this (op T)
  have hinj : Function.Injective (i.hom.app (op T)) := (AddCommGrpCat.mono_iff_injective _).1 hmono
  apply hinj
  rw [map_nsmul, hB, map_zero]

/-- **Cohomology is right exact in the top degree.** Let `d` be a bound for the cohomology of the sheaves killed by `N`
(`IsTorsionVanishingBound X N d`), and `p : A ⟶ B` an epimorphism with `A` killed by `N`. If `H^d(X, B) ≠ 0`, then
`H^d(X, A) ≠ 0`: the next term of the long exact sequence is `H^{d+1}` of the kernel, which is zero. -/
theorem nontrivial_sheafH_of_epi {N d : ℕ} (hX : Scheme.IsTorsionVanishingBound X N d)
    {A B : Sheaf X.smallEtaleTopology AddCommGrpCat.{u + 1}} (p : A ⟶ B) [Epi p]
    (hA : ∀ (T : X.Etale) (x : A.obj.obj (op T)), N • x = 0) (hB : Nontrivial (Sheaf.H.{u + 1} B d)) :
    Nontrivial (Sheaf.H.{u + 1} A d) := by
  let S := ShortComplex.kernelSequence p
  have hS : S.ShortExact :=
    { exact := ShortComplex.kernelSequence_exact p
      mono_f := inferInstanceAs (Mono (kernel.ι p))
      epi_g := inferInstanceAs (Epi p) }
  obtain ⟨y, hy⟩ := exists_ne (0 : Sheaf.H.{u + 1} B d)
  have hK : Subsingleton (Sheaf.H.{u + 1} (kernel p) (d + 1)) :=
    hX (kernel p) (nsmul_eq_zero_of_mono (kernel.ι p) hA) (d + 1) (by exact_mod_cast Nat.lt_succ_self d)
  obtain ⟨x, hx⟩ := Abelian.Ext.covariant_sequence_exact₃ _ hS y rfl (Subsingleton.elim (α := Sheaf.H.{u + 1}
    (kernel p) (d + 1)) _ _)
  refine ⟨x, 0, fun h0 ↦ hy ?_⟩
  rw [← hx, show x = 0 from h0]
  exact Abelian.Ext.zero_comp _ _ _ _ _

/-- If `cd_ℓ X = n` and `n ≥ 1`, then some sheaf killed by a power of `ℓ` has `Hⁿ(X, G) ≠ 0`. -/
theorem exists_nontrivial_sheafH_of_etaleCohomologicalDimensionAt_eq {ℓ n : ℕ} (hn : 0 < n)
    (hcd : Scheme.etaleCohomologicalDimensionAt ℓ X = n) :
    ∃ (k : ℕ) (G : Sheaf X.smallEtaleTopology AddCommGrpCat.{u + 1}),
      (∀ (T : X.Etale) (x : G.obj.obj (op T)), ℓ ^ k • x = 0) ∧ Nontrivial (Sheaf.H.{u + 1} G n) := by
  by_contra hne
  push Not at hne
  have hle : Scheme.etaleCohomologicalDimensionAt ℓ X ≤ ((n - 1 : ℕ) : ℕ∞) := by
    rw [Scheme.etaleCohomologicalDimensionAt_le_iff]
    intro k G hG p hp
    have hp' : n ≤ p := by
      have : ((n - 1 : ℕ) : WithBot ℕ∞) < (p : WithBot ℕ∞) := hp
      have : n - 1 < p := by exact_mod_cast this
      lia
    rcases hp'.lt_or_eq with hlt | rfl
    · have hb := Scheme.isTorsionVanishingBound_etaleCohomologicalDimensionAt (ℓ := ℓ) (X := X) k
      rw [hcd] at hb
      exact hb G hG p (by exact_mod_cast hlt)
    · exact hne k G hG
  rw [hcd] at hle
  have : n ≤ n - 1 := by exact_mod_cast hle
  lia

end RightExact

section Field

variable (K : Type u) [Field K]

/-- **Serre's step** (*Cohomologie galoisienne* II §3 Prop. 4, through Stacks 0DV8). Let `cd_ℓ K = n ≥ 1`, and let
`H` be a maximal pro-`ℓ` subgroup of `Gal(Kˢᵉᵖ/K)`, with fixed field `L∞`. Then `Hⁿ(L∞, ℤ/ℓ) ≠ 0`. -/
theorem nontrivial_sheafH_fixedField_of_etaleCohomologicalDimensionAt_eq {ℓ n : ℕ} (hℓ : ℓ.Prime) (hn : 0 < n)
    (hcd : Scheme.etaleCohomologicalDimensionAt ℓ (Spec (.of K)) = n)
    {Ksep : Type u} [Field Ksep] [Algebra K Ksep] [IsSepClosure K Ksep]
    {H : Subgroup Gal(Ksep/K)} (hH : IsMaximalProPSubgroup ℓ H) :
    Nontrivial (Sheaf.H.{u + 1} ((constantSheaf (Spec (.of (fixedField H))).smallEtaleTopology
        AddCommGrpCat.{u + 1}).obj (AddCommGrpCat.of (ULift.{u + 1} (ZMod ℓ)))) n) := by
  obtain ⟨k, G, hG, hne⟩ := exists_nontrivial_sheafH_of_etaleCohomologicalDimensionAt_eq hn hcd
  rw [← not_subsingleton_iff_nontrivial]
  intro hsub
  refine not_subsingleton_iff_nontrivial.2 hne
    ((subsingleton_sheafH_iff_of_isMaximalProPSubgroup.{0} K Ksep hℓ n hH).2 hsub G ?_)
  intro U x
  refine ⟨⊤, (Spec (.of K)).smallEtaleTopology.top_mem U, fun V f _ ↦ ⟨k + 1, Nat.succ_pos k, ?_⟩⟩
  rw [pow_succ', mul_smul, hG, smul_zero]

/-- The finite subextensions of `Ω/K` are directed under inclusion. -/
instance isDirected_fExt_le (Ω : Type u) [Field Ω] [Algebra K Ω] : IsDirected (FExt K Ω) (· ≤ ·) where
  directed E F :=
    have := E.2
    have := F.2
    ⟨⟨E.1 ⊔ F.1, IntermediateField.finiteDimensional_sup E.1 F.1⟩,
      show E.1 ≤ E.1 ⊔ F.1 from le_sup_left, show F.1 ≤ E.1 ⊔ F.1 from le_sup_right⟩

/-- **A nonzero class over an algebraic extension comes from a finite subextension** (Stacks 09YQ). Let `Ω/K` be
algebraic and `G` an abelian sheaf on `Spec K`. If `Hᵖ(Spec Ω, G) ≠ 0`, then `Hᵖ(Spec E, G) ≠ 0` for some
subextension `E` of finite degree. -/
theorem exists_finiteDimensional_nontrivial_sheafH_of_isAlgebraic (Ω : Type u) [Field Ω] [Algebra K Ω]
    [Algebra.IsAlgebraic K Ω] (G : Sheaf (Spec (.of K)).smallEtaleTopology AddCommGrpCat.{u + 1}) (p : ℕ)
    (h : Nontrivial (Sheaf.H.{u + 1, u + 1} ((Stacks.EtaleCohomology.etaleAbelianInverseImage.{u, u + 1}
      (Spec.map (CommRingCat.ofHom (algebraMap K Ω)))).obj G) p)) :
    ∃ E : IntermediateField K Ω, FiniteDimensional K E ∧
      Nontrivial (Sheaf.H.{u + 1, u + 1} ((Stacks.EtaleCohomology.etaleAbelianInverseImage.{u, u + 1}
        (Spec.map (CommRingCat.ofHom (algebraMap K E)))).obj G) p) := by
  let D := fextSpecDiagram (k := K) (K := Ω)
  have : ∀ {i j : (FExt K Ω)ᵒᵖ} (a : i ⟶ j), IsAffineHom (D.map a) := fun a ↦
    inferInstanceAs (IsAffineHom (Spec.map _))
  have : ∀ i : (FExt K Ω)ᵒᵖ, CompactSpace (D.obj i) := fun i ↦
    inferInstanceAs (CompactSpace (Spec (CommRingCat.of i.unop.1)))
  have : ∀ i : (FExt K Ω)ᵒᵖ, QuasiSeparatedSpace (D.obj i) := fun i ↦
    inferInstanceAs (QuasiSeparatedSpace (Spec (CommRingCat.of i.unop.1)))
  let s : ∀ i : (FExt K Ω)ᵒᵖ, D.obj i ⟶ Spec (.of K) := fun i ↦
    Spec.map (CommRingCat.ofHom (algebraMap K i.unop.1))
  have hs : ∀ {i j : (FExt K Ω)ᵒᵖ} (a : i ⟶ j), s i = D.map a ≫ s j := fun {i j} a ↦
    (congrArg Spec.map (by ext x; rfl : CommRingCat.ofHom (algebraMap K i.unop.1) =
      CommRingCat.ofHom (algebraMap K j.unop.1) ≫ (fextDiagram K Ω).map a.unop)).trans (Spec.map_comp _ _)
  have hsc : ∀ i : (FExt K Ω)ᵒᵖ, Spec.map (CommRingCat.ofHom (algebraMap K Ω)) =
      Stacks.EtaleCohomology.SmallEtaleLimitCohomology.conePi (fextSpecCone (k := K) (K := Ω)) i ≫ s i :=
    fun i ↦ (congrArg Spec.map (by ext x; rfl : CommRingCat.ofHom (algebraMap K Ω) =
      CommRingCat.ofHom (algebraMap K i.unop.1) ≫ (fextCocone K Ω).ι.app i.unop)).trans (Spec.map_comp _ _)
  obtain ⟨y, hy⟩ := exists_ne (0 : Sheaf.H.{u + 1, u + 1} ((Stacks.EtaleCohomology.etaleAbelianInverseImage.{u, u + 1}
      (Spec.map (CommRingCat.ofHom (algebraMap K Ω)))).obj G) p)
  obtain ⟨i, x, hx⟩ := Stacks.EtaleCohomology.SmallEtaleLimitCohomology.exists_eq_etaleCohomologyMapTo_of_isLimit
    G s hs (fextSpecConeIsLimit (k := K) (K := Ω)) _ hsc p y
  refine ⟨i.unop.1, i.unop.2, x, 0, fun h0 ↦ hy ?_⟩
  rw [← hx, show x = 0 from h0, map_zero]
  rfl

/-- A sheaf with `N • 𝟙 = 0` has all its sections killed by `N`. -/
theorem nsmul_eq_zero_of_nsmul_id_eq_zero {X : Scheme.{u}} {G : Sheaf X.smallEtaleTopology AddCommGrpCat.{u + 1}}
    {N : ℕ} (h : N • 𝟙 G = 0) (T : X.Etale) (x : G.obj.obj (op T)) : N • x = 0 := by
  have h1 : ((sheafToPresheaf _ _).map (N • 𝟙 G)).app (op T) = N • 𝟙 _ := by
    rw [Functor.map_nsmul, NatTrans.app_nsmul, CategoryTheory.Functor.map_id, NatTrans.id_app]
  have h2 := ConcreteCategory.congr_hom h1 x
  rw [h] at h2
  simpa using h2.symm

/-- **XIV.3.2, in the form used by its proof.** Let `cd_ℓ K = n ≥ 1`, and let `F` be a sheaf on `Spec K` killed by
`ℓ^k` with an epimorphism onto `ℤ/ℓ`. Then `Hⁿ(Spec L, F) ≠ 0` for some finite separable extension `L` of `K`. -/
theorem exists_nontrivial_sheafH_of_epi {ℓ n k : ℕ} (hℓ : ℓ.Prime) (hn : 0 < n)
    (hcd : Scheme.etaleCohomologicalDimensionAt ℓ (Spec (.of K)) = n)
    (F : Sheaf (Spec (.of K)).smallEtaleTopology AddCommGrpCat.{u + 1}) (hF : ℓ ^ k • 𝟙 F = 0)
    (π : F ⟶ (constantSheaf (Spec (.of K)).smallEtaleTopology AddCommGrpCat.{u + 1}).obj
      (AddCommGrpCat.of (ULift.{u + 1} (ZMod ℓ)))) [Epi π] :
    ∃ (L : Type u) (_ : Field L) (_ : Algebra K L), FiniteDimensional K L ∧ Algebra.IsSeparable K L ∧
      Nontrivial (Sheaf.H.{u + 1, u + 1} ((Stacks.EtaleCohomology.etaleAbelianInverseImage.{u, u + 1}
        (Spec.map (CommRingCat.ofHom (algebraMap K L)))).obj F) n) := by
  let Ksep := SeparableClosure K
  obtain ⟨H, hH⟩ := exists_isMaximalProPSubgroup ℓ Gal(Ksep/K)
  let Ω := fixedField H
  have hΩ := nontrivial_sheafH_fixedField_of_etaleCohomologicalDimensionAt_eq K hℓ hn hcd hH
  let sc := Spec.map (CommRingCat.ofHom (algebraMap K Ω))
  let I := Stacks.EtaleCohomology.etaleAbelianInverseImage.{u, u + 1} sc
  -- the epimorphism `F|Ω ⟶ ℤ/ℓ`
  let p : I.obj F ⟶ (constantSheaf (Spec (.of Ω)).smallEtaleTopology AddCommGrpCat.{u + 1}).obj
      (AddCommGrpCat.of (ULift.{u + 1} (ZMod ℓ))) :=
    I.map π ≫ (Stacks.EtaleCohomology.etaleAbelianInverseImageConstantIso.{u, u + 1} sc).hom.app _
  have : Epi p := epi_comp _ _
  have hIF : ℓ ^ k • 𝟙 (I.obj F) = 0 := by
    rw [← CategoryTheory.Functor.map_id, ← Functor.map_nsmul, hF, Functor.map_zero]
  -- `cd_ℓ Ω ≤ n`
  have hb : Scheme.IsTorsionVanishingBound (Spec (.of Ω)) (ℓ ^ k) n := by
    have h := Scheme.isTorsionVanishingBound_etaleCohomologicalDimensionAt (ℓ := ℓ) (X := Spec (.of K)) k
    rw [hcd] at h
    exact Scheme.isTorsionVanishingBound_spec_of_isAlgebraic K Ω h
  have hIΩ : Nontrivial (Sheaf.H.{u + 1, u + 1} (I.obj F) n) :=
    nontrivial_sheafH_of_epi hb p (nsmul_eq_zero_of_nsmul_id_eq_zero hIF) hΩ
  obtain ⟨E, hE, hEn⟩ := exists_finiteDimensional_nontrivial_sheafH_of_isAlgebraic K Ω F n hIΩ
  have : Algebra.IsSeparable K E :=
    Algebra.IsSeparable.of_algHom K Ksep ((Ω.val).comp (IsScalarTower.toAlgHom K E Ω))
  exact ⟨E, inferInstance, inferInstance, hE, inferInstance, hEn⟩

/-- A nonzero vector space over `ℤ/ℓ` maps onto `ℤ/ℓ`. -/
theorem exists_surjective_zmod_of_module {ℓ : ℕ} [Fact ℓ.Prime] {Q : Type*} [AddCommGroup Q] [Module (ZMod ℓ) Q]
    {q : Q} (hq : q ≠ 0) : ∃ f : Q →+ ZMod ℓ, Function.Surjective f := by
  obtain ⟨φ, hφ⟩ := Module.Projective.exists_dual_ne_zero (ZMod ℓ) hq
  refine ⟨φ.toAddMonoidHom, fun c ↦ ⟨(c / φ q) • q, ?_⟩⟩
  change φ ((c / φ q) • q) = c
  rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hφ]

/-- A nonzero finite abelian group killed by `ℓ ^ k` maps onto `ℤ/ℓ`. -/
theorem exists_surjective_zmod {M : Type*} [AddCommGroup M] [Finite M] [Nontrivial M] {ℓ k : ℕ}
    (hℓ : ℓ.Prime) (hM : ∀ x : M, ℓ ^ k • x = 0) : ∃ f : M →+ ZMod ℓ, Function.Surjective f := by
  have := Fact.mk hℓ
  let P : AddSubgroup M := (nsmulAddMonoidHom (α := M) ℓ).range
  -- `ℓ • M ≠ M`: otherwise `ℓ ^ k • M = M`, which is `0`
  have hP : ∃ x : M, x ∉ P := by
    by_contra h
    push Not at h
    have hpow : ∀ j : ℕ, ∀ x : M, ∃ y : M, ℓ ^ j • y = x := by
      intro j
      induction j with
      | zero => exact fun x ↦ ⟨x, by simp⟩
      | succ j ih =>
        intro x
        obtain ⟨y, rfl⟩ := ih x
        obtain ⟨z, hz⟩ := h y
        exact ⟨z, by rw [← hz, pow_succ, mul_smul]; rfl⟩
    obtain ⟨x, hx⟩ := exists_ne (0 : M)
    obtain ⟨y, rfl⟩ := hpow k x
    exact hx (hM y)
  obtain ⟨x, hx⟩ := hP
  let Q := M ⧸ P
  have hQ : ∀ q : Q, ℓ • q = 0 := by
    rintro ⟨m⟩
    change ((ℓ • m : M) : Q) = 0
    exact (QuotientAddGroup.eq_zero_iff _).2 ⟨m, rfl⟩
  have hq : (x : Q) ≠ 0 := fun h ↦ hx ((QuotientAddGroup.eq_zero_iff _).1 h)
  obtain ⟨f, hf⟩ := @exists_surjective_zmod_of_module ℓ _ Q _ (AddCommGroup.zmodModule hQ) _ hq
  exact ⟨f.comp (QuotientAddGroup.mk' P), hf.comp (QuotientAddGroup.mk'_surjective P)⟩

/-- **XIV.3.2 for a constant sheaf.** Let `K` be a field, `ℓ` a prime, and suppose `cd_ℓ K = n` with `n ≥ 1`. Let `M`
be a nonzero finite abelian group killed by a power of `ℓ`. Then there is a finite separable extension `L` of `K` with
`Hⁿ(L, M) ≠ 0`.

How this differs from SGA: SGA takes a nonzero constructible `ℓ`-torsion sheaf `F`; on `Spec K` such a sheaf becomes
constant on a finite separable extension `K'`, and SGA then needs `cd_ℓ K' = cd_ℓ K` (SGA 4 X 2.1). Here `F` is constant
on `K` itself. The inequality `cd_ℓ K' ≥ cd_ℓ K` needs the trace `π_* π^* G → G` of `π : Spec K' → Spec K` to be onto,
which is not formalized. The case `n = 0` is left out. SGA's condition `ℓ ≠ char K` is not needed. -/
theorem exists_nontrivial_sheafH_constantSheaf {ℓ n k : ℕ} (hℓ : ℓ.Prime) (hn : 0 < n)
    (hcd : Scheme.etaleCohomologicalDimensionAt ℓ (Spec (.of K)) = n)
    (M : Type (u + 1)) [AddCommGroup M] [Finite M] [Nontrivial M] (hM : ∀ x : M, ℓ ^ k • x = 0) :
    ∃ (L : Type u) (_ : Field L) (_ : Algebra K L), FiniteDimensional K L ∧ Algebra.IsSeparable K L ∧
      Nontrivial (Sheaf.H.{u + 1} ((constantSheaf (Spec (.of L)).smallEtaleTopology AddCommGrpCat.{u + 1}).obj
        (AddCommGrpCat.of M)) n) := by
  obtain ⟨f, hf⟩ := exists_surjective_zmod hℓ hM
  let C := constantSheaf (Spec (.of K)).smallEtaleTopology AddCommGrpCat.{u + 1}
  let g : AddCommGrpCat.of M ⟶ AddCommGrpCat.of (ULift.{u + 1} (ZMod ℓ)) :=
    AddCommGrpCat.ofHom (AddEquiv.ulift.symm.toAddMonoidHom.comp f)
  have : Epi g := (AddCommGrpCat.epi_iff_surjective _).2 (AddEquiv.ulift.symm.surjective.comp hf)
  have : Epi (C.map g) := inferInstance
  have hC : ℓ ^ k • 𝟙 (C.obj (AddCommGrpCat.of M)) = 0 := by
    have h0 : ℓ ^ k • 𝟙 (AddCommGrpCat.of M) = 0 := by
      ext x
      exact hM x
    rw [← CategoryTheory.Functor.map_id, ← Functor.map_nsmul, h0, Functor.map_zero]
  obtain ⟨L, _, _, hL, hsep, hne⟩ := exists_nontrivial_sheafH_of_epi K hℓ hn hcd _ hC (C.map g)
  refine ⟨L, inferInstance, inferInstance, hL, hsep, ?_⟩
  exact ((Abelian.extFunctorObj _ n).mapIso ((Stacks.EtaleCohomology.etaleAbelianInverseImageConstantIso.{u, u + 1}
    (Spec.map (CommRingCat.ofHom (algebraMap K L)))).app _)).addCommGroupIsoToAddEquiv.toEquiv.nontrivial_congr.1 hne

end Field

end SGA.SGA2.ExposeXIV
