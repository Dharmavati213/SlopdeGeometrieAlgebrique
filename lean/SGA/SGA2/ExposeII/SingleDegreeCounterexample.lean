/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA2.ExposeII.KoszulComparisonIsomorphism
import SGA.SGA2.ExposeII.LocalCohomologyZero
import Mathlib.Algebra.TrivSqZeroExt.Basic
import Mathlib.Topology.Instances.AddCircle.Defs

/-!
# SGA 2, Exposé II, 9: (b) ⇒ (a) fails in one degree

II.9 fixes an integer `i > 0` and says that the following are equivalent:

* (a) the map (7.6) `lim Extⁱ(A/(fⁿ), M) → Hⁱ((f), M)` is an isomorphism for every `M`;
* (b) `Hⁱ((f), M) = 0` for `M` injective.

The proof of (b) ⇒ (a) uses (b) in all degrees from `1` to `i`. It is correct for `i = 1`
(`isIso_stableKoszulExtComparison_of_isZero`), and it is false for `i = 2`, even for a family with
only one element (`exists_not_isIso_stableKoszulExtComparison`).

For one element `f` one has `H²((f), M) = 0` for every `M`, so (b) holds for `i = 2`. Let `A = ℤ ⊕ P`,
where `P = ℚ/ℤ` is an ideal of square zero, let `f = 2`, and let `M` be the ideal of the elements of `A`
killed by `f`. Then `lim Ext²(A/(fⁿ), M) ≠ 0`.
-/

noncomputable section

universe u

open CategoryTheory Limits Opposite

namespace SGA.SGA2.ExposeII

variable {R : Type u} [CommRing R]

/-- II.9, (b) ⇒ (a), if (b) holds in the degrees `1, …, i`: then the map (7.6) is an isomorphism in
degree `i`. In particular II.9 is correct for `i = 1`. -/
theorem isIso_stableKoszulExtComparison_of_isZero (fs : List R) (i : ℕ)
    (h : ∀ j, 0 < j → j ≤ i → ∀ (E : ModuleCat.{u} R) [Injective E],
      IsZero (stableKoszulCohomology fs E j)) (E : ModuleCat.{u} R) :
    IsIso (stableKoszulExtComparison fs E i) := by
  induction i generalizing E with
  | zero => infer_instance
  | succ n ih =>
    have ih := ih (fun j h0 hj => h j h0 (hj.trans n.le_succ))
    let F := stableKoszulExtConnectingSequence fs
    let G := stableKoszulConnectingSequence fs
    let φ := stableKoszulExtComparisonConnectingHom fs
    let S := ShortComplex.cokernelSequence (Injective.ι E)
    have hS : S.ShortExact :=
      { exact := ShortComplex.cokernelSequence_exact _
        mono_f := by change Mono (Injective.ι E); infer_instance
        epi_g := by change Epi (cokernel.π (Injective.ι E)); infer_instance }
    have hδF : Epi (F.δ S hS n) := by
      have hz : (F.obj (n + 1)).map S.f = 0 :=
        (stableKoszulExtFunctor_isZero_of_injective fs (Injective.under E) n).eq_of_tgt _ _
      exact (ShortComplex.exact_iff_epi _ hz).mp (F.exact_right S hS n)
    have hδG : Epi (G.δ S hS n) := by
      have hz : (G.obj (n + 1)).map S.f = 0 :=
        (h (n + 1) n.succ_pos le_rfl (Injective.under E)).eq_of_tgt _ _
      exact (ShortComplex.exact_iff_epi _ hz).mp (G.exact_right S hS n)
    let ψ : ComposableArrows.mk₂ ((F.obj n).map S.g) (F.δ S hS n) ⟶
        ComposableArrows.mk₂ ((G.obj n).map S.g) (G.δ S hS n) :=
      ComposableArrows.homMk₂ ((φ.app n).app S.X₂) ((φ.app n).app S.X₃)
        ((φ.app (n + 1)).app S.X₁) ((φ.app n).naturality S.g) (φ.comm S hS n)
    have h2 : IsIso ((φ.app n).app S.X₂) := ih S.X₂
    have h3 : IsIso ((φ.app n).app S.X₃) := ih S.X₃
    exact Abelian.isIso_of_epi_of_isIso ψ
      (F.exact_left S hS n).exact_toComposableArrows
      (G.exact_left S hS n).exact_toComposableArrows
      hδF hδG (show Epi ((φ.app n).app S.X₂) from inferInstance)
        (show IsIso ((φ.app n).app S.X₃) from inferInstance)

/-- For one element, `Hⁱ((f), M) = 0` for `i ≥ 2`. -/
theorem isZero_stableKoszulCohomology_singleton (f : R) (E : ModuleCat.{u} R) (i : ℕ) (hi : 2 ≤ i) :
    IsZero (stableKoszulCohomology [f] E i) := by
  apply isZero_colimit_of_zero_transitions
  intro j
  refine ⟨j, 𝟙 j, IsZero.eq_of_src ?_ _ _⟩
  refine ShortComplex.isZero_homology_of_isZero_X₂ _ ?_
  have hz : IsZero (((koszulSystem (ModuleCat.of R R) [f]).obj j.unop).X i) :=
    koszulComplex_isZero_X (ModuleCat.of R R) ([f].map fun g => g ^ j.unop.unop) i (by simp; omega)
  refine (ModuleCat.isZero_of_iff_subsingleton (M := ModuleCat.of R
    (((koszulSystem (ModuleCat.of R R) [f]).obj j.unop).X i ⟶ E))).2 ⟨fun a b => hz.eq_of_src a b⟩

/-- If the limits of `Hom(Q_n, J) → Hom(Q_n, N)` are surjective, then every map `Q_n → N` lifts to `J`
after passing to some `Q_m`. -/
theorem exists_lift_of_epi_extColimitFunctor_zero (Q : ℕᵒᵖ ⥤ ModuleCat.{u} R)
    {J N : ModuleCat.{u} R} (g : J ⟶ N) (hg : Epi ((extColimitFunctor Q 0).map g)) (n : ℕᵒᵖ)
    (x : Q.obj n ⟶ N) :
    ∃ (m : ℕᵒᵖ) (k : m ⟶ n) (h : Q.obj m ⟶ J), h ≫ g = Q.map k ≫ x := by
  have : PreservesFilteredColimitsOfSize.{0, 0} (forget (ModuleCat.{u} R)) :=
    preservesSmallestFilteredColimits_of_preservesFilteredColimits _
  let D (M : ModuleCat.{u} R) : ℕᵒᵖᵒᵖ ⥤ ModuleCat.{u} R := (extColimitDiagramFunctor Q 0).obj M
  let e (i : ℕᵒᵖᵒᵖ) (M : ModuleCat.{u} R) : (Q.obj i.unop ⟶ M) → (D M).obj i :=
    fun y => ((homToExtZero (R := R)).app (op (Q.obj i.unop))).app M y
  have he : ∀ (i : ℕᵒᵖᵒᵖ) (M : ModuleCat.{u} R), Function.Bijective (e i M) := fun i M =>
    ConcreteCategory.bijective_of_isIso (((homToExtZero (R := R)).app (op (Q.obj i.unop))).app M)
  have hmap : ∀ {i l : ℕᵒᵖᵒᵖ} (k : i ⟶ l) (M : ModuleCat.{u} R) (y : Q.obj i.unop ⟶ M),
      (D M).map k (e i M y) = e l M (Q.map k.unop ≫ y) := fun {i l} k M y =>
    (ConcreteCategory.congr_hom (NatTrans.congr_app
      ((homToExtZero (R := R)).naturality (Q.map k.unop).op) M) y).symm
  have hg' : ∀ (i : ℕᵒᵖᵒᵖ) (y : Q.obj i.unop ⟶ J),
      ((extColimitDiagramFunctor Q 0).map g).app i (e i J y) = e i N (y ≫ g) := fun i y =>
    (ConcreteCategory.congr_hom (((homToExtZero (R := R)).app (op (Q.obj i.unop))).naturality g) y).symm
  obtain ⟨z, hz⟩ := (ModuleCat.epi_iff_surjective _).1 hg (colimit.ι (D N) (op n) (e (op n) N x))
  obtain ⟨i, w, rfl⟩ := Concrete.colimit_exists_rep (D J) z
  obtain ⟨y, rfl⟩ := (he i J).2 w
  have h1 : colimit.ι (D N) i (e i N (y ≫ g)) = colimit.ι (D N) (op n) (e (op n) N x) := by
    rw [← hg' i y, ← hz]
    exact (ConcreteCategory.congr_hom
      (ι_colimMap ((extColimitDiagramFunctor Q 0).map g) i) (e i J y)).symm
  obtain ⟨l, a, b, hab⟩ := Concrete.colimit_exists_of_rep_eq (D N) _ _ h1
  rw [hmap, hmap] at hab
  exact ⟨l.unop, b.unop, Q.map a.unop ≫ y, (Category.assoc _ _ _).trans ((he l N).1 hab)⟩

/-- The computation with elements in `not_isZero_stableKoszulExtFunctor_two`. -/
private theorem false_of_lift (f : R) (x : ℕ → R)
    (hx : ∀ m, f ^ (m + 1) * x m = 0) (hx' : ∀ m, f ^ m * x m ≠ 0)
    (hxc : ∀ m c, f * c = 0 → x m * c = 0) {J N J' : Type u} [AddCommGroup J] [Module R J]
    [AddCommGroup N] [Module R N] [AddCommGroup J'] [Module R J']
    (ι : Submodule.torsionBy R R f →ₗ[R] J) (hι : Function.Injective ι) (π : J →ₗ[R] N)
    (hexact : ∀ t, π t = 0 → ∃ c, ι c = t) (hπ : Function.Surjective π) (ι' : N →ₗ[R] J')
    (hι' : Function.Injective ι') (j : J) (hj : ∀ a : Submodule.torsionBy R R f, (a : R) • j = ι a)
    (y₀ : J') (hy₀ : f • y₀ = ι' (π j)) (y : J') (ν : N) (hν : ι' ν = y - y₀) (n : ℕ)
    (hfy : f ^ (n + 1) • y = 0) : False := by
  obtain ⟨t, rfl⟩ := hπ ν
  have hyeq : y = y₀ + ι' (π t) := by rw [hν]; abel
  have e3 : ι' (π (f ^ n • j + f ^ (n + 1) • t)) = 0 := by
    rw [hyeq, smul_add, pow_succ, mul_smul, hy₀] at hfy
    rw [map_add, map_add, LinearMap.map_smul, LinearMap.map_smul, LinearMap.map_smul,
      LinearMap.map_smul, pow_succ]
    exact hfy
  have e4 : π (f ^ n • j + f ^ (n + 1) • t) = 0 := hι' (e3.trans (map_zero _).symm)
  obtain ⟨c, hc⟩ := hexact _ e4
  have e5 : x n • c = 0 := Subtype.ext (hxc n c.1 c.2)
  have e6 : x n • (f ^ n • j + f ^ (n + 1) • t) = 0 := by
    rw [← hc, ← LinearMap.map_smul, e5, map_zero]
  rw [smul_add, ← mul_smul, ← mul_smul, mul_comm (x n) (f ^ (n + 1)), hx n, zero_smul, add_zero,
    mul_comm (x n)] at e6
  have hmem : f ^ n * x n ∈ Submodule.torsionBy R R f := by
    rw [Submodule.mem_torsionBy_iff, smul_eq_mul, ← mul_assoc, ← pow_succ']
    exact hx n
  rw [hj ⟨_, hmem⟩] at e6
  exact hx' n (congrArg Subtype.val (hι (e6.trans (map_zero _).symm)))

/-- In an injective module `J`, an element killed by everything that kills `f` is a multiple of `f`. -/
private theorem exists_smul_eq (f : R) (J : ModuleCat.{u} R) [Injective J] (z : J)
    (hz : ∀ a : R, f * a = 0 → a • z = 0) : ∃ y : J, f • y = z := by
  let q : (R ⧸ Submodule.torsionBy R R f) →ₗ[R] R :=
    (Submodule.torsionBy R R f).liftQ (LinearMap.lsmul R R f) (fun a ha => ha)
  have hq : Function.Injective q := by
    rw [← LinearMap.ker_eq_bot]
    exact Submodule.ker_liftQ_eq_bot _ _ _ (fun a ha => ha)
  let r : (R ⧸ Submodule.torsionBy R R f) →ₗ[R] J :=
    (Submodule.torsionBy R R f).liftQ (LinearMap.toSpanSingleton R J z) (fun a ha => hz a ha)
  let q' : ModuleCat.of R (R ⧸ Submodule.torsionBy R R f) ⟶ ModuleCat.of R R := ModuleCat.ofHom q
  have : Mono q' := (ModuleCat.mono_iff_injective _).2 hq
  let r' : ModuleCat.of R (R ⧸ Submodule.torsionBy R R f) ⟶ J := ModuleCat.ofHom r
  let s : R →ₗ[R] J := (Injective.factorThru r' q').hom
  refine ⟨s 1, ?_⟩
  have h : s (q (Submodule.Quotient.mk 1)) = r (Submodule.Quotient.mk 1) :=
    ConcreteCategory.congr_hom (Injective.comp_factorThru r' q') (Submodule.Quotient.mk 1)
  have e1 : q (Submodule.Quotient.mk 1) = f := (smul_eq_mul f (1 : R)).trans (mul_one f)
  have e2 : r (Submodule.Quotient.mk 1) = z := one_smul R z
  rw [e1, e2] at h
  rw [← h, ← LinearMap.map_smul, smul_eq_mul, mul_one]

/-- In an injective module `J`, a map to `J` from the module of the elements of `R` killed by `f` is the
multiplication by an element of `J`. -/
private theorem exists_smul_eq_map (f : R) (J : ModuleCat.{u} R) [Injective J]
    (ι : Submodule.torsionBy R R f →ₗ[R] J) :
    ∃ j : J, ∀ a : Submodule.torsionBy R R f, (a : R) • j = ι a := by
  let incl : ModuleCat.of R (Submodule.torsionBy R R f) ⟶ ModuleCat.of R R :=
    ModuleCat.ofHom (Submodule.torsionBy R R f).subtype
  have : Mono incl := (ModuleCat.mono_iff_injective _).2 Subtype.val_injective
  let ι' : ModuleCat.of R (Submodule.torsionBy R R f) ⟶ J := ModuleCat.ofHom ι
  let s : R →ₗ[R] J := (Injective.factorThru ι' incl).hom
  refine ⟨s 1, fun a => ?_⟩
  have h : s (a : R) = ι a := ConcreteCategory.congr_hom (Injective.comp_factorThru ι' incl) a
  rw [← h, ← LinearMap.map_smul, smul_eq_mul, mul_one]

/-- If `lim Ext²(A/(fⁿ), M) = 0`, and `0 → M → J → N → 0` and `0 → N → J' → N' → 0` are exact with `J`
injective, then the limits of `Hom(A/(fⁿ), J') → Hom(A/(fⁿ), N')` are surjective. -/
private theorem epi_of_isZero_two (f : R) {M J N J' N' : ModuleCat.{u} R} [Injective J] {i : M ⟶ J}
    {p : J ⟶ N} {i' : N ⟶ J'} {p' : J' ⟶ N'} (w : i ≫ p = 0) (w' : i' ≫ p' = 0)
    (hS : (ShortComplex.mk i p w).ShortExact) (hS' : (ShortComplex.mk i' p' w').ShortExact)
    (hzero : IsZero ((stableKoszulExtFunctor [f] 2).obj M)) :
    Epi ((extColimitFunctor (koszulQuotientSystem [f]) 0).map p') := by
  let F := stableKoszulExtConnectingSequence [f]
  have h1 : IsZero ((F.obj 1).obj N) := by
    have hJ : IsZero ((F.obj 1).obj J) := stableKoszulExtFunctor_isZero_of_injective [f] J 0
    exact (F.exact_left _ hS 1).isZero_of_both_zeros (hJ.eq_of_src _ _) (hzero.eq_of_tgt _ _)
  exact (ShortComplex.exact_iff_epi _ (h1.eq_of_tgt _ _)).mp (F.exact_left _ hS' 0)

/-- The map `R/I → N` that sends `1` to an element `z` killed by `I`. -/
private def quotientHom (I : Ideal R) (N : ModuleCat.{u} R) (z : N) (h : ∀ a ∈ I, a • z = 0) :
    ModuleCat.of R (R ⧸ I) ⟶ N :=
  ModuleCat.ofHom (Submodule.liftQ I (LinearMap.toSpanSingleton R N z) h)

private theorem quotientHom_one (I : Ideal R) (N : ModuleCat.{u} R) (z : N)
    (h : ∀ a ∈ I, a • z = 0) : (quotientHom I N z h).hom (1 : R ⧸ I) = z :=
  one_smul R z

private theorem pow_smul_hom_one (I : Ideal R) (N : ModuleCat.{u} R) (l : ModuleCat.of R (R ⧸ I) ⟶ N)
    (a : R) (ha : a ∈ I) : a • l.hom (1 : R ⧸ I) = 0 := by
  rw [← LinearMap.map_smul]
  have : a • (1 : R ⧸ I) = 0 := by
    rw [Algebra.smul_def, mul_one]
    exact Ideal.Quotient.eq_zero_iff_mem.2 ha
  rw [this, map_zero]

/-- If `lim Hom(A/(fⁿ), J') → lim Hom(A/(fⁿ), N')` is surjective, then every element of `N'` killed by `f`
is the image of an element of `J'` killed by a power of `f`. -/
private theorem exists_pow_smul_eq_zero (f : R) {J' N' : ModuleCat.{u} R} (p' : J' ⟶ N')
    (h0 : Epi ((extColimitFunctor (koszulQuotientSystem [f]) 0).map p')) (z : N') (hz : f • z = 0) :
    ∃ (n : ℕ) (y : J'), p'.hom y = z ∧ f ^ (n + 1) • y = 0 := by
  have hI : ∀ a ∈ koszulIdeal ([f].map fun g => g ^ 1), a • z = 0 := by
    intro a ha
    have : koszulIdeal ([f].map fun g => g ^ 1) = Ideal.span {f} := by simp [koszulIdeal]
    rw [this, Ideal.mem_span_singleton'] at ha
    obtain ⟨c, rfl⟩ := ha
    rw [mul_smul, hz, smul_zero]
  obtain ⟨m, k, h, hh⟩ := exists_lift_of_epi_extColimitFunctor_zero (koszulQuotientSystem [f]) p' h0
    (op 1) (quotientHom (koszulIdeal ([f].map fun g => g ^ 1)) N' z hI)
  rw [koszulQuotientSystem_map] at hh
  obtain ⟨n, hn⟩ : ∃ n, m.unop = n + 1 := Nat.exists_eq_succ_of_ne_zero
    (Nat.one_le_iff_ne_zero.1 (leOfHom k.unop))
  let l : ModuleCat.of R (R ⧸ koszulIdeal ([f].map fun g => g ^ m.unop)) ⟶ J' := h
  have hl : l ≫ p' = koszulPowerQuotientMap [f] (leOfHom k.unop) ≫
      quotientHom (koszulIdeal ([f].map fun g => g ^ 1)) N' z hI := hh
  refine ⟨n, l.hom (1 : R ⧸ koszulIdeal ([f].map fun g => g ^ m.unop)), ?_, ?_⟩
  · refine (ConcreteCategory.congr_hom hl (1 : R ⧸ koszulIdeal ([f].map fun g => g ^ m.unop))).trans ?_
    have e : (koszulPowerQuotientMap [f] (leOfHom k.unop)).hom
        (1 : R ⧸ koszulIdeal ([f].map fun g => g ^ m.unop)) =
        (1 : R ⧸ koszulIdeal ([f].map fun g => g ^ 1)) :=
      map_one (Ideal.Quotient.factorₐ R (koszulIdeal_pow_antitone [f] (leOfHom k.unop)))
    exact (congrArg (quotientHom (koszulIdeal ([f].map fun g => g ^ 1)) N' z hI).hom e).trans
      (quotientHom_one _ N' z hI)
  · rw [← hn]
    exact pow_smul_hom_one _ J' l _ (Ideal.subset_span (by simp))

private theorem not_isZero_of_exact (f : R) (x : ℕ → R)
    (hx : ∀ m, f ^ (m + 1) * x m = 0) (hx' : ∀ m, f ^ m * x m ≠ 0)
    (hxc : ∀ m c, f * c = 0 → x m * c = 0) {J N J' N' : ModuleCat.{u} R} [Injective J] [Injective J']
    {i : ModuleCat.of R (Submodule.torsionBy R R f) ⟶ J}
    {p : J ⟶ N} {i' : N ⟶ J'} {p' : J' ⟶ N'} (w : i ≫ p = 0) (w' : i' ≫ p' = 0)
    (hS : (ShortComplex.mk i p w).ShortExact) (hS' : (ShortComplex.mk i' p' w').ShortExact) :
    ¬ IsZero ((stableKoszulExtFunctor [f] 2).obj
      (ModuleCat.of R (Submodule.torsionBy R R f))) := by
  intro hzero
  have h0 := epi_of_isZero_two f w w' hS hS' hzero
  let ι : Submodule.torsionBy R R f →ₗ[R] J := i.hom
  have hexS : ∀ t : J, p.hom t = 0 → ∃ c, ι c = t := (ShortComplex.moduleCat_exact_iff _).1 hS.exact
  have hexS' : ∀ t : J', p'.hom t = 0 → ∃ c, i'.hom c = t :=
    (ShortComplex.moduleCat_exact_iff _).1 hS'.exact
  have hgf : ∀ c, p.hom (ι c) = 0 := fun c => ConcreteCategory.congr_hom w c
  have hgf' : ∀ c, p'.hom (i'.hom c) = 0 := fun c => ConcreteCategory.congr_hom w' c
  obtain ⟨j, hj⟩ := exists_smul_eq_map f J ι
  obtain ⟨y₀, hy₀⟩ := exists_smul_eq f J' (i'.hom (p.hom j)) (fun a ha => by
    have h2 : a • j = ι ⟨a, ha⟩ := hj ⟨a, ha⟩
    rw [← LinearMap.map_smul, ← LinearMap.map_smul, h2, hgf, map_zero])
  obtain ⟨n, y, hy, hfy⟩ := exists_pow_smul_eq_zero f p' h0 (p'.hom y₀)
    (by rw [← LinearMap.map_smul, hy₀, hgf'])
  obtain ⟨ν, hν⟩ := hexS' (y - y₀) (by rw [map_sub, hy, sub_self])
  exact false_of_lift f x hx hx' hxc ι ((ModuleCat.mono_iff_injective _).1 hS.mono_f) p.hom hexS
    ((ModuleCat.epi_iff_surjective _).1 hS.epi_g) i'.hom
    ((ModuleCat.mono_iff_injective _).1 hS'.mono_f) j hj y₀ hy₀ y ν hν n hfy

/-- If there are elements `x m` with `f ^ (m + 1) * x m = 0` and `f ^ m * x m ≠ 0` whose product with every
element killed by `f` is zero, then `lim Ext²(A/(fⁿ), M)` is not zero for the module `M` of the elements
of `A` killed by `f`. -/
theorem not_isZero_stableKoszulExtFunctor_two (f : R) (x : ℕ → R)
    (hx : ∀ m, f ^ (m + 1) * x m = 0) (hx' : ∀ m, f ^ m * x m ≠ 0)
    (hxc : ∀ m c, f * c = 0 → x m * c = 0) :
    ¬ IsZero ((stableKoszulExtFunctor [f] 2).obj
      (ModuleCat.of R (Submodule.torsionBy R R f))) := by
  have hS (M : ModuleCat.{u} R) :
      (ShortComplex.mk (Injective.ι M) (cokernel.π (Injective.ι M)) (cokernel.condition _)).ShortExact :=
    { exact := ShortComplex.cokernelSequence_exact _
      mono_f := by change Mono (Injective.ι M); infer_instance
      epi_g := by change Epi (cokernel.π (Injective.ι M)); infer_instance }
  exact not_isZero_of_exact f x hx hx' hxc _ _ (hS _) (hS _)

section Example

/-- The group `ℚ/ℤ`. -/
private abbrev ratModInt : Type := AddCircle (1 : ℚ)

/-- The action of `ℤ` on the right of `ℚ/ℤ`, needed for the ring `ℤ ⊕ ℚ/ℤ`. -/
private local instance : Module ℤᵐᵒᵖ ratModInt :=
  Module.compHom _ (RingEquiv.toOpposite ℤ).symm.toRingHom

private local instance : IsCentralScalar ℤ ratModInt := ⟨fun _ _ => rfl⟩

/-- The ring `ℤ ⊕ ℚ/ℤ`, where `ℚ/ℤ` is an ideal of square zero. -/
private abbrev exampleRing : Type := TrivSqZeroExt ℤ ratModInt

/-- The element `2` of `ℤ ⊕ ℚ/ℤ`. -/
private def exampleTwo : exampleRing := TrivSqZeroExt.inl 2

/-- The element `1/2^(m+1)` of `ℤ ⊕ ℚ/ℤ`. -/
private def exampleSeq (m : ℕ) : exampleRing :=
  TrivSqZeroExt.inr (((1 / 2 ^ (m + 1) : ℚ)) : ratModInt)

private theorem exampleTwo_pow_mul (n : ℕ) (q : ℚ) :
    exampleTwo ^ n * (TrivSqZeroExt.inr ((q : ℚ) : ratModInt) : exampleRing) =
      TrivSqZeroExt.inr (((2 ^ n * q : ℚ)) : ratModInt) := by
  unfold exampleTwo
  rw [TrivSqZeroExt.inl_pow, TrivSqZeroExt.inl_mul_inr]
  congr 1
  rw [← AddCircle.coe_zsmul]
  congr 1
  rw [zsmul_eq_mul]
  push_cast
  rfl

private theorem exampleTwo_pow_succ_mul (m : ℕ) : exampleTwo ^ (m + 1) * exampleSeq m = 0 := by
  unfold exampleSeq
  rw [exampleTwo_pow_mul, mul_one_div_cancel (by positivity)]
  rw [show ((1 : ℚ) : ratModInt) = 0 from AddCircle.coe_period 1]
  exact TrivSqZeroExt.inr_zero ℤ

private theorem exampleTwo_pow_mul_ne_zero (m : ℕ) : exampleTwo ^ m * exampleSeq m ≠ 0 := by
  unfold exampleSeq
  rw [exampleTwo_pow_mul]
  intro h0
  have h1 : (((2 ^ m * (1 / 2 ^ (m + 1)) : ℚ)) : ratModInt) = 0 :=
    TrivSqZeroExt.inr_injective (h0.trans (TrivSqZeroExt.inr_zero ℤ).symm)
  obtain ⟨n, hn⟩ := (AddCircle.coe_eq_zero_iff (1 : ℚ)).1 h1
  have h2 : (2 : ℚ) ^ m * (1 / 2 ^ (m + 1)) = 1 / 2 := by
    rw [pow_succ]
    field_simp
  rw [h2, zsmul_eq_mul, mul_one] at hn
  have h3 : (2 * n : ℤ) = 1 := by
    have : (2 * n : ℚ) = 1 := by rw [hn]; norm_num
    exact_mod_cast this
  omega

private theorem exampleSeq_mul_eq_zero (m : ℕ) (c : exampleRing) (hc : exampleTwo * c = 0) :
    exampleSeq m * c = 0 := by
  have h1 : c.fst = 0 := by
    have h2 : (2 : ℤ) * c.fst = 0 := congrArg TrivSqZeroExt.fst hc
    omega
  have h3 : c = TrivSqZeroExt.inr c.snd := by
    rw [← TrivSqZeroExt.inl_fst_add_inr_snd_eq c, h1, TrivSqZeroExt.inl_zero, zero_add]
    simp
  rw [h3]
  exact TrivSqZeroExt.inr_mul_inr ℤ _ _

/-- II.9, (b) ⇒ (a), is false in degree `2`: there are a ring `A` and an element `f` of `A` such that
`H²((f), M) = 0` for every module `M`, but the map (7.6) in degree `2` is not an isomorphism for every
`M`. -/
theorem exists_not_isIso_stableKoszulExtComparison :
    ∃ (A : Type) (_ : CommRing A) (f : A),
      (∀ M : ModuleCat.{0} A, IsZero (stableKoszulCohomology [f] M 2)) ∧
      ∃ M : ModuleCat.{0} A, ¬ IsIso (stableKoszulExtComparison [f] M 2) := by
  refine ⟨exampleRing, TrivSqZeroExt.commRing, exampleTwo,
    fun M => isZero_stableKoszulCohomology_singleton _ M 2 le_rfl,
    ModuleCat.of exampleRing (Submodule.torsionBy exampleRing exampleRing exampleTwo), fun hiso => ?_⟩
  exact not_isZero_stableKoszulExtFunctor_two exampleTwo exampleSeq exampleTwo_pow_succ_mul
    exampleTwo_pow_mul_ne_zero exampleSeq_mul_eq_zero
    ((isZero_stableKoszulCohomology_singleton exampleTwo _ 2 le_rfl).of_iso
      (@asIso _ _ _ _ (stableKoszulExtComparison [exampleTwo] _ 2) hiso))

end Example

end SGA.SGA2.ExposeII
