/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.Cohomology.FormalFunctions

/-!
# Artin–Rees bounds from the finiteness of the Rees module

Let `A` be noetherian, `I ⊆ A` an ideal, `f : X ⟶ Spec A` separated of finite type and `M`
coherent. The proof of the theorem on formal functions (EGA III 4.1.5) in
`SGA.Foundations.Cohomology.ArtinRees` and `SGA.Foundations.Cohomology.FormalFunctions` uses the
properness of `f` only to know that the graded module `⊕ₘ H^q(X, Iᵐ M)` is finite over the Rees
algebra `B = ⊕ Iᵏ tᵏ`. Here that finiteness is a hypothesis, as in SGA 2 IX.1.1 (EGA 0_III 13.7.7):

* `CohomologyAux.exists_reesComponents`: `⊕ₘ H^q(X, Iᵐ M)`, i.e. `H^q(X_B, ⊕ Iᵐ M tᵐ)`, has
  components `πₘ` with bounded support on which `a tᵏ` acts by multiplication by `a`;
* `CohomologyAux.exists_rees_bound_H_of_finite`, `exists_range_ιPow_le_of_finite`,
  `exists_inclPow_eq_zero_of_finite`: the Artin–Rees bounds of `ArtinRees` under the finiteness
  hypothesis;
* `CohomologyAux.finite_H_of_finite`: `H^q(X, M)`, the degree-zero part of a finite graded
  `B`-module, is a finite `A`-module;
* `CohomologyAux.exists_injective_adicCompletion_formalLimit`: if the filtration of `Hᵖ(X, M)` by
  the images of `Hᵖ(X, Iⁿ⁺¹ M)` is `I`-good, the canonical map extends to an injection
  `Hᵖ(X, M)^ → lim_n Hᵖ(X, M/Iⁿ⁺¹M)`, which is bijective if every component of the limit lifts;
* `CohomologyAux.range_quotMap_eq_of_le`: the systems `Hᵖ(X, M/Iⁿ⁺¹M)` satisfy the uniform
  Mittag-Leffler condition when the kernels of `H^{p+1}(X, Iⁿ M) → H^{p+1}(X, M)` form an
  essentially zero system.
-/

universe u

open CategoryTheory Limits TopologicalSpace Opposite TopCat.Presheaf Polynomial

namespace AlgebraicGeometry.CohomologyAux

section Decomposition

variable {X : Scheme.{u}}

/-- **Decomposing cohomology classes along a decomposition of sections.** Let `eₘ` be
endomorphisms of the abelian sheaf of a quasi-coherent module `F` on a quasi-compact scheme with
affine diagonal, such that every section `s` of `F` over an affine open satisfies
`s = Σ_{m < N'} eₘ s` for all large `N'`. Then every class `h ∈ H^q(X, F)` satisfies
`h = Σ_{m < N} H^q(eₘ) h` for some `N` (computed by a Čech complex of a finite affine cover, on
which only finitely many sections occur). -/
lemma exists_H'_eq_sum [CompactSpace X] [IsAffineHom (pullback.diagonal (terminal.from X))]
    {F : X.Modules} [F.IsQuasicoherent] (e : ℕ → (F.toAbSheaf ⟶ F.toAbSheaf))
    (he : ∀ (V : X.Opens), IsAffineOpen V → ∀ s : Γ(F, V),
      ∃ N, ∀ N', N ≤ N' → @Eq Γ(F, V) s (∑ m ∈ Finset.range N', (e m).hom.app (op V) s))
    (q : ℕ) (h : F.H q) :
    ∃ N, h = ∑ m ∈ Finset.range N, CategoryTheory.Sheaf.H'.map (e m) q ⊤ h := by
  classical
  obtain ⟨n, U, hcov, hU⟩ := exists_cechCover X
  let hLF : TopCat.Sheaf.IsLerayAcyclic (X := X.carrier) U F.toAbSheaf :=
    ⟨fun x q ↦ F.H'_subsingleton_of_isAffineOpen (hU x) q⟩
  let eF := TopCat.Sheaf.cechHomologyIso q F.toAbSheaf hLF
  obtain ⟨h', rfl⟩ : ∃ h' : F.H' q (⨆ i, U i), h = H'CongrOpens F q hcov h' :=
    ⟨(H'CongrOpens F q hcov).symm h, by rw [LinearEquiv.apply_symm_apply]⟩
  obtain ⟨c, rfl⟩ : ∃ c, h' = eF.hom c := ⟨eF.inv h', by rw [← ConcreteCategory.comp_apply,
    Iso.inv_hom_id, ConcreteCategory.id_apply]⟩
  have hπsurj : Function.Surjective
      ((cechComplex U F.toAbSheaf.obj).homologyπ q) :=
    (AddCommGrpCat.epi_iff_surjective _).mp inferInstance
  obtain ⟨z, rfl⟩ := hπsurj c
  let z' : CechCochain U F.toAbSheaf.obj q := (cechComplex U F.toAbSheaf.obj).iCycles q z
  have hN : ∀ x : Fin (q + 1) → Fin n, ∃ N, ∀ N', N ≤ N' →
      z' x = ∑ m ∈ Finset.range N', (e m).hom.app (op (cechOpen U x)) (z' x) :=
    fun x ↦ he _ (hU x) _
  choose N hN using hN
  refine ⟨Finset.univ.sup N, ?_⟩
  -- the cycle `z` is the sum of its images under the `eₘ`
  have hz' : z' = ∑ m ∈ Finset.range (Finset.univ.sup N), cechCochainMap U (e m).hom q z' := by
    funext x
    rw [Finset.sum_apply]
    exact hN x _ (Finset.le_sup (Finset.mem_univ x))
  have hz : z = ∑ m ∈ Finset.range (Finset.univ.sup N),
      HomologicalComplex.cyclesMap (cechComplexMap U (e m).hom) q z := by
    apply (AddCommGrpCat.mono_iff_injective
      ((cechComplex U F.toAbSheaf.obj).iCycles q)).mp inferInstance
    rw [map_sum]
    simp_rw [← ConcreteCategory.comp_apply, HomologicalComplex.cyclesMap_i,
      ConcreteCategory.comp_apply]
    exact hz'
  have hc : (cechComplex U F.toAbSheaf.obj).homologyπ q z =
      ∑ m ∈ Finset.range (Finset.univ.sup N), HomologicalComplex.homologyMap
        (cechComplexMap U (e m).hom) q ((cechComplex U F.toAbSheaf.obj).homologyπ q z) := by
    conv_lhs => rw [hz]
    rw [map_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply,
      HomologicalComplex.homologyπ_naturality]
  conv_lhs => rw [hc]
  rw [map_sum, map_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  have hnat := ConcreteCategory.congr_hom
    (TopCat.Sheaf.cechHomologyIso_naturality q hLF hLF (e m))
    ((cechComplex U F.toAbSheaf.obj).homologyπ q z)
  rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply] at hnat
  rw [hnat, H'CongrOpens_map]

end Decomposition

section ReesSections

variable {A : CommRingCat.{u}} [IsNoetherianRing A] (I : Ideal A) {X : Scheme.{u}}
  (f : X ⟶ Spec A) (M : X.Modules) [M.IsQuasicoherent] {V : X.Opens} (hV : IsAffineOpen V)

lemma coe_reesSecEquiv_reesIotaApp_reesPiApp (m : ℕ) (s : Γ(reesPush I f M, V)) :
    (reesSecEquiv I f M hV (reesIotaApp I f M hV m (reesPiApp I f M hV m s)) :
      PolynomialModule Γ(X, V) Γ(M, V)) =
      PolynomialModule.single Γ(X, V) m
        ((reesSecEquiv I f M hV s : PolynomialModule Γ(X, V) Γ(M, V)).coeff m) := by
  rw [reesSecEquiv_apply, reesSecEquiv_apply, reesSecMap_reesIotaApp, ιPow_reesPiApp]

include hV in
/-- A section of `q_{B*}(⊕ Iᵐ M tᵐ)` over an affine open is the sum of its components. -/
lemma exists_eq_sum_reesIota_reesPi (s : Γ(reesPush I f M, V)) :
    ∃ N, ∀ N', N ≤ N' → @Eq Γ(reesPush I f M, V) s
      (∑ m ∈ Finset.range N', (reesPi I f M m ≫ reesIota I f M m).hom.app (op V) s) := by
  classical
  obtain ⟨N, hN⟩ := exists_reesPi_eq_zero I f M hV s
  refine ⟨N + 1, fun N' hN' ↦ (reesSecEquiv I f M hV).injective ?_⟩
  have hsum : (∑ m ∈ Finset.range N', (reesPi I f M m ≫ reesIota I f M m).hom.app (op V) s :
      Γ(reesPush I f M, V)) =
      ∑ m ∈ Finset.range N', reesIotaApp I f M hV m (reesPiApp I f M hV m s) :=
    Finset.sum_congr rfl fun m _ ↦ by
      rw [toAbSheaf_comp_app_apply, reesPi_app I f M hV, reesIota_app I f M hV]
  rw [hsum, map_sum]
  apply Subtype.ext
  rw [AddSubgroup.val_finsetSum]
  apply PolynomialModule.ext
  ext j
  rw [PolynomialModule.coeff_sum]
  rw [Finsupp.finsetSum_apply]
  simp_rw [coe_reesSecEquiv_reesIotaApp_reesPiApp, PolynomialModule.coeff_single,
    Finsupp.single_apply]
  rw [Finset.sum_ite_eq']
  split_ifs with hj
  · rfl
  · have hj' : N < j := by simp at hj; omega
    have h0 := hN j hj'
    rw [reesPi_app I f M hV] at h0
    rw [reesSecEquiv_apply, ← ιPow_reesPiApp I f M hV, h0]
    exact map_zero _

end ReesSections

section Components

variable {A : CommRingCat.{u}} [IsNoetherianRing A] (I : Ideal A) {X : Scheme.{u}}
  (f : X ⟶ Spec A) [IsSeparated f] [LocallyOfFiniteType f] [QuasiCompact f]
  (M : X.Modules) [M.IsCoherent]

/-- **The components of the cohomology of the Rees module.** `H^q(X_B, ⊕ Iᵐ M tᵐ)` has additive
components `πₘ : H^q(X_B, ⊕ Iᵐ M tᵐ) → H^q(X, Iᵐ M)` such that every class has bounded support,
multiplication by `a tᵏ ∈ B` shifts the degrees by `k` and acts by multiplication by `a`, and every
class of `H^q(X, Iᵐ M)` is the component of a class supported in degree `m` (cohomology commutes
with the direct sum `⊕ Iᵐ M`, EGA III 3.3.1; Leray for the affine morphism `X_B ⟶ X`). -/
theorem exists_reesComponents (q : ℕ) :
    letI := (reesSheaf I f M).moduleOver (reesSnd I f) q ⊤
    ∃ π : ∀ m, (reesSheaf I f M).H q →+ (IPow f I M m).H q,
      (∀ g, ∃ N, ∀ m, N < m → π m g = 0) ∧
      (∀ {k : ℕ} {a : A} (ha : a ∈ I ^ k) (b : reesAlgebra I), (b : A[X]) = monomial k a →
        ∀ j g, π (j + k) (b • g) = Scheme.Modules.H'.map (multPow f I M (n := j) ha) q ⊤
          (π j g)) ∧
      (∀ {k : ℕ} {a : A} (b : reesAlgebra I), (b : A[X]) = monomial k a →
        ∀ m, m < k → ∀ g, π m (b • g) = 0) ∧
      (∀ m (y : (IPow f I M m).H q), ∃ g, π m g = y ∧ ∀ m', m' ≠ m → π m' g = 0) ∧
      (∀ g, (∀ m, π m g = 0) → g = 0) := by
  classical
  have : M.IsQuasicoherent := Scheme.Modules.IsCoherent.isQuasicoherent
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace f
  have : IsAffineHom (pullback.diagonal (terminal.from X)) := isAffineHom_diagonal_of_isSeparated f
  have := isQuasicoherent_reesSheaf I f M
  have := isQuasicoherent_reesPush I f M
  have := isQuasicoherent_IPow I f M
  obtain ⟨N, U, hcov, hU⟩ := exists_cechCover X
  have hacyc : ∀ {m : ℕ} (x : Fin (m + 1) → Fin N) (q : ℕ),
      Subsingleton ((reesSheaf I f M).H' (q + 1) (reesFst I f ⁻¹ᵁ cechOpen U x)) :=
    fun x q ↦ (reesSheaf I f M).H'_subsingleton_of_isAffineOpen ((hU x).preimage _) q
  let E := pushforwardHAddEquiv (reesFst I f) (reesSheaf I f M) U hcov hU hacyc q
  let _ : Module (reesAlgebra I) ((reesSheaf I f M).H q) :=
    (reesSheaf I f M).moduleOver (reesSnd I f) q ⊤
  let π : ∀ m, (reesSheaf I f M).H q →+ (IPow f I M m).H q := fun m ↦
    (CategoryTheory.Sheaf.H'.map (reesPi I f M m) q ⊤).hom.comp E.toAddMonoidHom
  have hπ : ∀ m g, π m g = CategoryTheory.Sheaf.H'.map (reesPi I f M m) q ⊤ (E g) := fun _ _ ↦ rfl
  have hE : ∀ (b : reesAlgebra I) g, E (b • g) =
      CategoryTheory.Sheaf.H'.map (reesMul I f M b) q ⊤ (E g) := fun b g ↦
    pushforwardHAddEquiv_naturality (reesFst I f) U q
      ((reesSheaf I f M).smulEnd ((reesSnd I f).specStructureRingHom b)) hcov hU hacyc hacyc g
  refine ⟨π, fun g ↦ ?_, fun {k a} ha b hb j g ↦ ?_, fun {k a} b hb m hm g ↦ ?_, fun m y ↦ ?_,
    fun g hg ↦ ?_⟩
  · exact exists_H'_map_eq_zero (reesPi I f M) (fun _ hV s ↦ exists_reesPi_eq_zero I f M hV s) q
      (E g)
  · rw [hπ, hπ, hE, ← CategoryTheory.Sheaf.H'.map_comp_apply,
      reesMul_reesPi_monomial I f M ha b hb j, CategoryTheory.Sheaf.H'.map_comp_apply]
    rfl
  · rw [hπ, hE, ← CategoryTheory.Sheaf.H'.map_comp_apply,
      reesMul_reesPi_monomial_of_lt I f M b hb hm, CategoryTheory.Sheaf.H'.map_zero_apply]
  · refine ⟨E.symm (CategoryTheory.Sheaf.H'.map (reesIota I f M m) q ⊤ y), ?_, fun m' hm' ↦ ?_⟩
    · rw [hπ, E.apply_symm_apply, H'_map_reesIota_reesPi_self I f M]
    · rw [hπ, E.apply_symm_apply, H'_map_reesIota_reesPi_ne I f M q (Ne.symm hm')]
  · -- a class with vanishing components vanishes: `⊕ Iᵐ M` is the sum of its pieces
    obtain ⟨N, hN⟩ := exists_H'_eq_sum (fun m ↦ reesPi I f M m ≫ reesIota I f M m)
      (fun _ hV s ↦ exists_eq_sum_reesIota_reesPi I f M hV s) q (E g)
    apply E.injective
    rw [map_zero, hN]
    refine Finset.sum_eq_zero fun m _ ↦ ?_
    rw [CategoryTheory.Sheaf.H'.map_comp_apply, ← hπ, hg, map_zero]

/-- **The Rees bound in cohomology, from the finiteness of the Rees module** (EGA III 4.1.5,
proof; SGA 2 IX.1.1): `CohomologyAux.exists_rees_bound_H` with the properness of `f` replaced by
the hypothesis that `⊕ₘ H^q(X, Iᵐ M) = H^q(X_B, ⊕ Iᵐ M tᵐ)` is finite over the Rees algebra. -/
theorem exists_rees_bound_H_of_finite (q : ℕ)
    (hfin : letI := (reesSheaf I f M).moduleOver (reesSnd I f) q ⊤
      Module.Finite (reesAlgebra I) ((reesSheaf I f M).H q))
    (K : ∀ m, AddSubgroup ((IPow f I M m).H q)) :
    ∃ c, ∀ (n : ℕ) {T : Type u} [AddCommGroup T] (Φ : ∀ m, (IPow f I M m).H q →+ T),
      (∀ (j k : ℕ) (a : A) (ha : a ∈ I ^ k), j + k = n + c → n ≤ k → ∀ y ∈ K j,
        Φ (j + k) (Scheme.Modules.H'.map (multPow f I M (n := j) ha) q ⊤ y) = 0) →
      ∀ y ∈ K (n + c), Φ (n + c) y = 0 := by
  classical
  let _ : Module (reesAlgebra I) ((reesSheaf I f M).H q) :=
    (reesSheaf I f M).moduleOver (reesSnd I f) q ⊤
  obtain ⟨π, hsupp, hmul, hlt, hsec, -⟩ := exists_reesComponents I f M q
  let μ : ∀ (j : ℕ) {k : ℕ} {a : A}, a ∈ I ^ k → (IPow f I M j).H q →+ (IPow f I M (j + k)).H q :=
    fun j _ _ ha ↦ (Scheme.Modules.H'.map (multPow f I M (n := j) ha) q ⊤).toAddMonoidHom
  obtain ⟨c, hc⟩ := exists_rees_bound.{u} I π μ hsupp hmul hlt {g | ∀ m, π m g ∈ K m}
  refine ⟨c, fun n T _ Φ hΦ y hy ↦ ?_⟩
  obtain ⟨s, hs, hs'⟩ := hsec (n + c) y
  have hsS : s ∈ {g | ∀ m, π m g ∈ K m} := by
    intro m
    by_cases hm : m = n + c
    · subst hm
      rw [hs]
      exact hy
    · rw [hs' m hm]
      exact zero_mem _
  have h := hc n Φ (fun j k a ha hjk hnk g hg ↦ hΦ j k a ha hjk hnk _ (hg j)) s
    (Submodule.subset_span hsS)
  rwa [hs] at h

/-- **Artin–Rees for the images, from the finiteness of the Rees module**: if `⊕ₘ Hᵖ(X, Iᵐ M)` is
finite over the Rees algebra, there is `c` with
`Im(Hᵖ(X, Iᵐ M) → Hᵖ(X, M)) ⊆ Iⁿ Hᵖ(X, M)` whenever `n + c ≤ m`. -/
theorem exists_range_ιPow_le_of_finite (p : ℕ)
    (hfin : letI := (reesSheaf I f M).moduleOver (reesSnd I f) p ⊤
      Module.Finite (reesAlgebra I) ((reesSheaf I f M).H p)) :
    letI := M.moduleOver f p ⊤
    ∃ c, ∀ m n, n + c ≤ m → ∀ y : (IPow f I M m).H p,
      Scheme.Modules.H'.map (ιPow f I M m) p ⊤ y ∈ (I ^ n • ⊤ : Submodule A (M.H p)) := by
  let _ := M.moduleOver f p ⊤
  obtain ⟨c, hc⟩ := exists_rees_bound_H_of_finite I f M p hfin (fun _ ↦ ⊤)
  refine ⟨c, fun m n hnm y ↦ ?_⟩
  obtain ⟨n', rfl⟩ : ∃ n', m = n' + c := ⟨m - c, by omega⟩
  refine Submodule.smul_mono_left (Ideal.pow_le_pow_right (show n ≤ n' by omega)) ?_
  let Φ : ∀ m, (IPow f I M m).H p →+ M.H p ⧸ (I ^ n' • ⊤ : Submodule A (M.H p)) := fun m ↦
    (Submodule.mkQ _).toAddMonoidHom.comp (Scheme.Modules.H'.map (ιPow f I M m) p ⊤).toAddMonoidHom
  have key := hc n' Φ (fun j k a ha hjk hnk z _ ↦ ?_) y (AddSubgroup.mem_top y)
  · exact (Submodule.Quotient.mk_eq_zero _).mp key
  · change Submodule.Quotient.mk (Scheme.Modules.H'.map (ιPow f I M (j + k)) p ⊤
      (Scheme.Modules.H'.map (multPow f I M ha) p ⊤ z)) = 0
    rw [Submodule.Quotient.mk_eq_zero, ← Scheme.Modules.H'.map_comp_apply, multPow_ιPow,
      Scheme.Modules.H'.map_comp_apply]
    exact Submodule.smul_mem_smul (Ideal.pow_le_pow_right hnk ha) Submodule.mem_top

/-- **Artin–Rees for the kernels, from the finiteness of the Rees module**: if
`⊕ₘ H^q(X, Iᵐ M)` is finite over the Rees algebra, there is `c` such that every class of
`H^q(X, Iᵐ M)` vanishing in `H^q(X, M)` vanishes in `H^q(X, Iⁿ M)`, whenever `n + c ≤ m`. -/
theorem exists_inclPow_eq_zero_of_finite (q : ℕ)
    (hfin : letI := (reesSheaf I f M).moduleOver (reesSnd I f) q ⊤
      Module.Finite (reesAlgebra I) ((reesSheaf I f M).H q)) :
    ∃ c, ∀ m n (h : n + c ≤ m) (y : (IPow f I M m).H q),
      Scheme.Modules.H'.map (ιPow f I M m) q ⊤ y = 0 →
        Scheme.Modules.H'.map (inclPow f I M (le_of_add_le_left h)) q ⊤ y = 0 := by
  classical
  obtain ⟨c, hc⟩ := exists_rees_bound_H_of_finite I f M q hfin
    (fun m ↦ (Scheme.Modules.H'.map (ιPow f I M m) q ⊤).toAddMonoidHom.ker)
  refine ⟨c, fun m n hnm y hy ↦ ?_⟩
  obtain ⟨n', rfl⟩ : ∃ n', m = n' + c := ⟨m - c, by omega⟩
  let Φ : ∀ m, (IPow f I M m).H q →+ (IPow f I M n').H q := fun m ↦
    if h : n' ≤ m then (Scheme.Modules.H'.map (inclPow f I M h) q ⊤).toAddMonoidHom else 0
  have key := hc n' Φ (fun j k a ha hjk hnk z hz ↦ ?_) y ((AddMonoidHom.mem_ker).mpr hy)
  · have h1 : Φ (n' + c) y = Scheme.Modules.H'.map (inclPow f I M (Nat.le_add_right n' c)) q ⊤ y :=
      by simp only [Φ, Nat.le_add_right n' c, ↓reduceDIte]; rfl
    rw [← inclPow_comp I f M (Nat.le_add_right n' c) (show n ≤ n' by omega),
      Scheme.Modules.H'.map_comp_apply, ← h1, key, map_zero]
  · have h : n' ≤ j + k := by omega
    have ha' : a ∈ I ^ n' := Ideal.pow_le_pow_right hnk ha
    have h1 : Φ (j + k) (Scheme.Modules.H'.map (multPow f I M ha) q ⊤ z) =
        Scheme.Modules.H'.map (inclPow f I M h) q ⊤
          (Scheme.Modules.H'.map (multPow f I M ha) q ⊤ z) :=
      by simp only [Φ, h, ↓reduceDIte]; rfl
    rw [h1, ← Scheme.Modules.H'.map_comp_apply, multPow_inclPow I f M ha ha' h,
      Scheme.Modules.H'.map_comp_apply]
    have hz' : Scheme.Modules.H'.map (ιPow f I M j) q ⊤ z = 0 := (AddMonoidHom.mem_ker).mp hz
    rw [hz', map_zero]

omit [IsSeparated f] [LocallyOfFiniteType f] [QuasiCompact f] [M.IsCoherent] in
/-- `I⁰ M ⟶ M` is an isomorphism: `⊕ M → M`, `(mⱼ) ↦ Σ gⱼ mⱼ`, is split by
`m ↦ (cⱼ m)` for `Σ cⱼ gⱼ = 1`. -/
instance isIso_ιPow_zero : IsIso (ιPow f I M 0) := by
  have h1 : (1 : A) ∈ Ideal.span (Set.range (gens I 0)) := by
    rw [span_gens, pow_zero, Ideal.one_eq_top]
    exact Submodule.mem_top
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun (A : Type u)).mp h1
  have hsplit : biproduct.lift (fun j ↦ smulA M f (c j)) ≫ powMap f I M 0 = 𝟙 M := by
    rw [powMap, biproduct.lift_desc]
    have h1' : smulA M f 1 = 𝟙 M := by
      apply (Scheme.Modules.toAbSheafFunctor X).map_injective
      change M.smulHom _ = _
      rw [map_one, Scheme.Modules.smulHom_one]
      rfl
    rw [← h1', ← hc, smulA_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [smul_eq_mul, smulA_mul']
  have : Epi (powMap f I M 0) := epi_of_epi_fac hsplit
  have : Epi (ιPow f I M 0) := by
    have := Abelian.image.fac (powMap f I M 0)
    have : Epi (Abelian.factorThruImage (powMap f I M 0) ≫ ιPow f I M 0) := by
      rw [this]; infer_instance
    exact epi_of_epi (Abelian.factorThruImage (powMap f I M 0)) _
  exact isIso_of_mono_of_epi _

/-- **The degree-zero part of a finite Rees module** (EGA 0_III 13.7.7): if
`⊕ₘ H^q(X, Iᵐ M)` is finite over the Rees algebra, then `H^q(X, M)` is a finite `A`-module. -/
theorem finite_H_of_finite (q : ℕ)
    (hfin : letI := (reesSheaf I f M).moduleOver (reesSnd I f) q ⊤
      Module.Finite (reesAlgebra I) ((reesSheaf I f M).H q)) :
    letI := M.moduleOver f q ⊤
    Module.Finite A (M.H q) := by
  classical
  let _ : Module (reesAlgebra I) ((reesSheaf I f M).H q) :=
    (reesSheaf I f M).moduleOver (reesSnd I f) q ⊤
  let _ := M.moduleOver f q ⊤
  obtain ⟨π, -, hmul, hlt, hsec, -⟩ := exists_reesComponents I f M q
  obtain ⟨S, hS⟩ := hfin.fg_top
  -- `ψ g = H^q(ι₀)(π₀ g) ∈ H^q(X, M)`
  let ψ : (reesSheaf I f M).H q → M.H q := fun g ↦ Scheme.Modules.H'.map (ιPow f I M 0) q ⊤ (π 0 g)
  have hsmul : ∀ (a : A) (z : (IPow f I M 0).H q),
      Scheme.Modules.H'.map (ιPow f I M 0) q ⊤
        (Scheme.Modules.H'.map (multPow f I M (n := 0) (show a ∈ I ^ 0 by simp)) q ⊤ z) =
      a • Scheme.Modules.H'.map (ιPow f I M 0) q ⊤ z := by
    intro a z
    rw [← Scheme.Modules.H'.map_comp_apply, multPow_ιPow, Scheme.Modules.H'.map_comp_apply]
    rfl
  let N : Submodule A (M.H q) := Submodule.span A (ψ '' (S : Set _))
  have key : ∀ g, ψ g ∈ N := by
    intro g
    have hg : g ∈ Submodule.span (reesAlgebra I) (S : Set _) := hS ▸ Submodule.mem_top
    induction hg using Submodule.span_induction with
    | mem g hg => exact Submodule.subset_span ⟨g, hg, rfl⟩
    | zero => simp [ψ]
    | add g g' _ _ h h' =>
      simp only [ψ, map_add] at h h' ⊢
      exact N.add_mem h h'
    | smul b g _ h =>
      have hterm : ∀ (k : ℕ) (a : A) (ha : a ∈ I ^ k),
          ψ ((⟨monomial k a, reesAlgebra.monomial_mem.mpr ha⟩ : reesAlgebra I) • g) ∈ N := by
        intro k a ha
        rcases Nat.eq_zero_or_pos k with rfl | hk
        · have hmk := hmul ha ⟨monomial 0 a, reesAlgebra.monomial_mem.mpr ha⟩ rfl 0 g
          change Scheme.Modules.H'.map (ιPow f I M 0) q ⊤ (π (0 + 0) _) ∈ N
          rw [hmk, hsmul]
          exact N.smul_mem _ h
        · change Scheme.Modules.H'.map (ιPow f I M 0) q ⊤ (π 0 _) ∈ N
          rw [hlt ⟨monomial k a, reesAlgebra.monomial_mem.mpr ha⟩ rfl 0 hk g, map_zero]
          exact N.zero_mem
      rw [reesAlgebra_eq_sum_monomial I b, Finset.sum_smul]
      simp only [ψ, map_sum]
      exact N.sum_mem fun k _ ↦ hterm k _ ((mem_reesAlgebra_iff I _).mp b.2 k)
  refine ⟨⟨(S.image ψ), ?_⟩⟩
  rw [Finset.coe_image, eq_top_iff]
  intro y _
  obtain ⟨y', rfl⟩ : ∃ y', Scheme.Modules.H'.map (ιPow f I M 0) q ⊤ y' = y := by
    refine ⟨Scheme.Modules.H'.map (inv (ιPow f I M 0)) q ⊤ y, ?_⟩
    rw [← Scheme.Modules.H'.map_comp_apply, IsIso.inv_hom_id]
    exact CategoryTheory.Sheaf.H'.map_id_apply _
  obtain ⟨g, hg, -⟩ := hsec 0 y'
  rw [← hg]
  exact key g

end Components

section FormalLimit

variable {A : CommRingCat.{u}} [IsNoetherianRing A] (I : Ideal A) {X : Scheme.{u}}
  (f : X ⟶ Spec A) (M : X.Modules)

/-- **The comparison map to the formal limit** (EGA III 4.1.7, proof; SGA 2 IX.1.1). If the
filtration of `Hᵖ(X, M)` by the images of `Hᵖ(X, Iᵐ M)` is `I`-good, the canonical map
`Hᵖ(X, M) → lim_n Hᵖ(X, M / I^{n+1} M)` extends to an injective `A`-linear map from the `I`-adic
completion; this map is surjective as soon as every component of every element of the limit lifts
to `Hᵖ(X, M)`. -/
theorem exists_injective_adicCompletion_formalLimit (p : ℕ)
    (hc₁ : letI := M.moduleOver f p ⊤
      ∃ c, ∀ m n, n + c ≤ m → ∀ y : (IPow f I M m).H p,
        Scheme.Modules.H'.map (ιPow f I M m) p ⊤ y ∈ (I ^ n • ⊤ : Submodule A (M.H p))) :
    letI := M.moduleOver f p ⊤
    letI := Module.compHom (M.formalLimit f I p) f.specStructureRingHom
    ∃ φ : AdicCompletion I (M.H p) →ₗ[A] M.formalLimit f I p,
      Function.Injective φ ∧
      (∀ x, φ (AdicCompletion.of I (M.H p) x) = M.toFormalLimit f I p x) ∧
      ((∀ (z : M.formalLimit f I p) (n : ℕ), ∃ y : M.H p,
          Scheme.Modules.H'.map (M.toQuotientIdealPow f I n) p ⊤ y = z.1 n) →
        Function.Surjective φ) := by
  let _ := M.moduleOver f p ⊤
  let _ := Module.compHom (M.formalLimit f I p) f.specStructureRingHom
  let _ : ∀ n, Module A ((M.quotientIdealPow f I n).H p) :=
    fun n ↦ (M.quotientIdealPow f I n).moduleOver f p ⊤
  obtain ⟨c₁, hc₁⟩ := hc₁
  have hS (n : ℕ) := shortExact_quotientIdealPow f I M n
  let φ : ∀ n, M.H p →ₗ[A] (M.quotientIdealPow f I n).H p := fun n ↦
    { toFun := Scheme.Modules.H'.map (M.toQuotientIdealPow f I n) p ⊤
      map_add' := map_add _
      map_smul' := fun a y ↦
        (Scheme.Modules.H'.map (M.toQuotientIdealPow f I n) p ⊤).map_smul
          (f.specStructureRingHom a) y }
  have hφ (n : ℕ) (y : M.H p) :
      φ n y = Scheme.Modules.H'.map (M.toQuotientIdealPow f I n) p ⊤ y := rfl
  have hker (n : ℕ) (y : M.H p) :
      φ n y = 0 ↔ y ∈ Set.range (Scheme.Modules.H'.map (ιPow f I M (n + 1)) p ⊤) :=
    Scheme.Modules.H'.exact_map_map (hS n) p ⊤ y
  have hI (n : ℕ) : (I ^ (n + 1) • ⊤ : Submodule A (M.H p)) ≤ LinearMap.ker (φ n) := by
    rw [Submodule.smul_le]
    intro a ha y _
    rw [LinearMap.mem_ker, hφ]
    change Scheme.Modules.H'.map (M.toQuotientIdealPow f I n) p ⊤
      (Scheme.Modules.H'.map (smulA M f a) p ⊤ y) = 0
    rw [← Scheme.Modules.H'.map_comp_apply, M.smulEnd_toQuotientIdealPow f I a ha,
      Scheme.Modules.H'.map_zero, LinearMap.zero_apply]
  let ψ : ∀ n, (M.H p ⧸ (I ^ (n + 1) • ⊤ : Submodule A (M.H p))) →ₗ[A]
      (M.quotientIdealPow f I n).H p := fun n ↦ Submodule.liftQ _ (φ n) (hI n)
  have hψ (n : ℕ) (y : M.H p) : ψ n (Submodule.Quotient.mk y) = φ n y := rfl
  have hφq {m n : ℕ} (h : n ≤ m) (y : M.H p) :
      Scheme.Modules.H'.map (quotMap I f M h) p ⊤ (φ m y) = φ n y :=
    H'_map_toQuotientIdealPow_quotMap I f M p h y
  have hmem (x : AdicCompletion I (M.H p)) :
      (fun n ↦ ψ n (x.val (n + 1))) ∈ M.formalLimit f I p := by
    intro n
    obtain ⟨y, hy⟩ := Submodule.Quotient.mk_surjective _ (x.val (n + 2))
    have h1 : x.val (n + 1) = Submodule.Quotient.mk y := by
      rw [← x.property (Nat.le_succ (n + 1)), ← hy]
      rfl
    change Scheme.Modules.H'.map (M.quotientIdealPowMap f I n) p ⊤ (ψ (n + 1) (x.val (n + 2))) =
      ψ n (x.val (n + 1))
    rw [h1, ← hy, hψ, hψ, hφ, hφ, ← Scheme.Modules.H'.map_comp_apply,
      Scheme.Modules.toQuotientIdealPow_comp_map]
  let e₀ : AdicCompletion I (M.H p) →ₗ[A] M.formalLimit f I p :=
    { toFun := fun x ↦ ⟨fun n ↦ ψ n (x.val (n + 1)), hmem x⟩
      map_add' := fun x y ↦ Subtype.ext (funext fun n ↦ map_add (ψ n) _ _)
      map_smul' := fun a x ↦ Subtype.ext (funext fun n ↦ (ψ n).map_smul a (x.val (n + 1))) }
  have he₀ (x : AdicCompletion I (M.H p)) (n : ℕ) : (e₀ x).1 n = ψ n (x.val (n + 1)) := rfl
  refine ⟨e₀, ?_, fun x ↦ rfl, fun hlift ↦ ?_⟩
  · rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro x hx
    refine AdicCompletion.ext fun n ↦ ?_
    obtain ⟨y, hy⟩ := Submodule.Quotient.mk_surjective _ (x.val (n + c₁ + 1))
    have h0 : φ (n + c₁) y = 0 := by
      have h := congrArg (fun z : M.formalLimit f I p ↦ z.1 (n + c₁)) hx
      rw [he₀, ← hy, hψ] at h
      exact h
    obtain ⟨w, hw⟩ := (hker _ y).mp h0
    have hyI : y ∈ (I ^ n • ⊤ : Submodule A (M.H p)) := hw ▸ hc₁ (n + c₁ + 1) n (by omega) w
    rw [← x.property (show n ≤ n + c₁ + 1 by omega), ← hy]
    exact (Submodule.Quotient.mk_eq_zero _).mpr hyI
  · intro z
    have hlift' : ∀ n, ∃ y, φ n y = z.1 n := hlift z
    choose y hy using hlift'
    have hyz {m n : ℕ} (h : n ≤ m) : φ n (y m) = z.1 n := by
      rw [← hφq h, hy, formalLimit_quotMap I f M p z h]
    let w : AdicCompletion.AdicCauchySequence I (M.H p) :=
      AdicCompletion.AdicCauchySequence.mk I (M.H p) (fun k ↦ y (k + c₁)) (fun k ↦ by
        rw [SModEq.sub_mem]
        have h0 : φ (k + c₁) (y (k + c₁) - y (k + 1 + c₁)) = 0 := by
          rw [map_sub, hyz le_rfl, hyz (by omega), sub_self]
        obtain ⟨v, hv⟩ := (hker _ _).mp h0
        exact hv ▸ hc₁ (k + c₁ + 1) k (by omega) v)
    refine ⟨AdicCompletion.mk I (M.H p) w, Subtype.ext (funext fun n ↦ ?_)⟩
    change ψ n (Submodule.Quotient.mk (y (n + 1 + c₁))) = z.1 n
    rw [hψ, hyz (by omega)]

/-- **Uniform Mittag-Leffler** (EGA 0_III 13.7.7; SGA 2 IX.1.1 (iii)). Suppose there is `c` such
that every class of `H^{p+1}(X, Iᵐ M)` vanishing in `H^{p+1}(X, M)` vanishes in
`H^{p+1}(X, Iⁿ M)` whenever `n + c ≤ m`. Then for `n + c ≤ m` the image of
`Hᵖ(X, M/I^{m+1}M) → Hᵖ(X, M/I^{n+1}M)` is the image of `Hᵖ(X, M)`. -/
theorem range_quotMap_eq_of_le (p c : ℕ)
    (hc : ∀ m n (h : n + c ≤ m) (y : (IPow f I M m).H (p + 1)),
      Scheme.Modules.H'.map (ιPow f I M m) (p + 1) ⊤ y = 0 →
        Scheme.Modules.H'.map (inclPow f I M (le_of_add_le_left h)) (p + 1) ⊤ y = 0)
    {m n : ℕ} (h : n + c ≤ m) :
    LinearMap.range (Scheme.Modules.H'.map (quotMap I f M (le_of_add_le_left h)) p ⊤) =
      LinearMap.range (Scheme.Modules.H'.map (M.toQuotientIdealPow f I n) p ⊤) := by
  have hS (n : ℕ) := shortExact_quotientIdealPow f I M n
  apply le_antisymm
  · rintro _ ⟨x, rfl⟩
    refine (Scheme.Modules.H'.exact_map_δ (hS n) p ⊤ _).mp ?_
    have hnat := Scheme.Modules.H'.δ_naturality (hS m) (hS n)
      (quotSESMap I f M (le_of_add_le_left h)) p ⊤ x
    refine hnat.trans ?_
    exact hc (m + 1) (n + 1) (by omega) _
      ((Scheme.Modules.H'.exact_δ_map (hS m) p ⊤ _).mpr ⟨x, rfl⟩)
  · rintro _ ⟨y, rfl⟩
    exact ⟨Scheme.Modules.H'.map (M.toQuotientIdealPow f I m) p ⊤ y,
      H'_map_toQuotientIdealPow_quotMap I f M p _ y⟩

end FormalLimit

section Regular

variable {A : CommRingCat.{u}} [IsNoetherianRing A] {X : Scheme.{u}}
  (f : X ⟶ Spec A) [IsSeparated f] [LocallyOfFiniteType f] [QuasiCompact f]
  (M : X.Modules) [M.IsCoherent]

omit [IsNoetherianRing A] [IsSeparated f] [LocallyOfFiniteType f] [QuasiCompact f]
  [M.IsCoherent] in
lemma smulA_one : smulA M f 1 = 𝟙 M := by
  apply (Scheme.Modules.toAbSheafFunctor X).map_injective
  change M.smulHom _ = _
  rw [map_one, Scheme.Modules.smulHom_one]
  rfl

omit [IsNoetherianRing A] [IsSeparated f] [LocallyOfFiniteType f] [QuasiCompact f]
  [M.IsCoherent] in
lemma mono_smulA_pow (t : A) [Mono (smulA M f t)] (m : ℕ) : Mono (smulA M f (t ^ m)) := by
  induction m with
  | zero => rw [pow_zero, smulA_one]; infer_instance
  | succ m ih => rw [pow_succ, smulA_mul']; infer_instance

omit [IsSeparated f] [LocallyOfFiniteType f] [QuasiCompact f] [M.IsCoherent] in
/-- If `t` is `M`-regular, multiplication by `tᵐ` is an isomorphism `M = I⁰ M ≅ Iᵐ M` for
`I = (t)`. -/
lemma isIso_multPow_pow (t : A) [Mono (smulA M f t)] (m : ℕ) :
    IsIso (multPow f (Ideal.span {t}) M (n := 0)
      (Ideal.pow_mem_pow (Ideal.mem_span_singleton_self t) m)) := by
  classical
  set I := Ideal.span {t}
  have := mono_smulA_pow f M t m
  have hfac := multPow_ιPow f I M (n := 0) (Ideal.pow_mem_pow (Ideal.mem_span_singleton_self t) m)
  have : Mono (multPow f I M (n := 0) (Ideal.pow_mem_pow (Ideal.mem_span_singleton_self t) m) ≫
      ιPow f I M (0 + m)) := by rw [hfac]; infer_instance
  have : Mono (multPow f I M (n := 0) (Ideal.pow_mem_pow (Ideal.mem_span_singleton_self t) m)) :=
    mono_of_mono _ (ιPow f I M (0 + m))
  -- `⊕ M → I^{0+m} M` factors through multiplication by `tᵐ`
  have hc : ∀ j, ∃ c : A, c * t ^ m = gens I (0 + m) j := fun j ↦ by
    have h := gens_mem I (0 + m) j
    rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton'] at h
    obtain ⟨c, hc⟩ := h
    exact ⟨c, by rw [← hc, zero_add]⟩
  choose c hc using hc
  let σ : (⨁ fun _ : Fin (numGens I (0 + m)) ↦ M) ⟶ M := biproduct.desc fun j ↦ smulA M f (c j)
  have hσ : σ ≫ smulA M f (t ^ m) = powMap f I M (0 + m) := by
    refine biproduct.hom_ext' _ _ fun j ↦ ?_
    rw [biproduct.ι_desc_assoc, ι_powMap, ← hc, smulA_mul']
  have he : (σ ≫ inv (ιPow f I M 0)) ≫
      multPow f I M (n := 0) (Ideal.pow_mem_pow (Ideal.mem_span_singleton_self t) m) =
      Abelian.factorThruImage (powMap f I M (0 + m)) := by
    rw [← cancel_mono (ιPow f I M (0 + m)), Category.assoc, Category.assoc, hfac,
      IsIso.inv_hom_id_assoc, hσ, Abelian.image.fac]
  have : Epi (multPow f I M (n := 0) (Ideal.pow_mem_pow (Ideal.mem_span_singleton_self t) m)) := by
    have : Epi ((σ ≫ inv (ιPow f I M 0)) ≫
        multPow f I M (n := 0) (Ideal.pow_mem_pow (Ideal.mem_span_singleton_self t) m)) := by
      rw [he]; infer_instance
    exact epi_of_epi (σ ≫ inv (ιPow f I M 0)) _
  exact isIso_of_mono_of_epi _

/-- **The Rees module of a regular element** (SGA 2 IX.1.2; EGA 0_III 13.7.7): let `t ∈ A` be
`M`-regular (multiplication by `t` is a monomorphism of `M`) and suppose `H^q(X, M)` is a finite
`A`-module. Then `⊕ₘ H^q(X, tᵐ M)` is finite over the Rees algebra of `(t)`: multiplication by
`tᵐ` is an isomorphism `M ≅ tᵐ M`, so the graded module is generated by its degree-zero part
`H^q(X, M)`. -/
theorem finite_reesH_of_mono (t : A) [Mono (smulA M f t)] (q : ℕ)
    (hfin : letI := M.moduleOver f q ⊤
      Module.Finite A (M.H q)) :
    letI := (reesSheaf (Ideal.span {t}) f M).moduleOver (reesSnd (Ideal.span {t}) f) q ⊤
    Module.Finite (reesAlgebra (Ideal.span {t})) ((reesSheaf (Ideal.span {t}) f M).H q) := by
  classical
  set I := Ideal.span {t}
  let _ : Module (reesAlgebra I) ((reesSheaf I f M).H q) :=
    (reesSheaf I f M).moduleOver (reesSnd I f) q ⊤
  let _ := M.moduleOver f q ⊤
  obtain ⟨π, hsupp, hmul, hlt, hsec, hinj⟩ := exists_reesComponents I f M q
  have hext : ∀ g g', (∀ m, π m g = π m g') → g = g' := fun g g' h ↦
    sub_eq_zero.mp (hinj _ fun m ↦ by rw [map_sub, h, sub_self])
  -- `ψ₀ = H^q(I⁰ M → M)` and its inverse
  let ψ₀ := Scheme.Modules.H'.map (ιPow f I M 0) q ⊤
  let ψ₀' := Scheme.Modules.H'.map (inv (ιPow f I M 0)) q ⊤
  have hψψ' : ∀ y, ψ₀ (ψ₀' y) = y := fun y ↦ by
    rw [← Scheme.Modules.H'.map_comp_apply, IsIso.inv_hom_id]
    exact CategoryTheory.Sheaf.H'.map_id_apply _
  have hψ'ψ : ∀ z, ψ₀' (ψ₀ z) = z := fun z ↦ by
    rw [← Scheme.Modules.H'.map_comp_apply, IsIso.hom_inv_id]
    exact CategoryTheory.Sheaf.H'.map_id_apply _
  have hsmul : ∀ (a : A) (ha : a ∈ I ^ 0) (z : (IPow f I M 0).H q),
      ψ₀ (Scheme.Modules.H'.map (multPow f I M (n := 0) ha) q ⊤ z) = a • ψ₀ z := by
    intro a ha z
    rw [← Scheme.Modules.H'.map_comp_apply, multPow_ιPow, Scheme.Modules.H'.map_comp_apply]
    rfl
  -- the lifts of `H^q(X, M)` to degree zero
  choose Λ hΛ₀ hΛ using fun y : M.H q ↦ hsec 0 (ψ₀' y)
  obtain ⟨S, hS⟩ := hfin.fg_top
  let G : Set ((reesSheaf I f M).H q) := Λ '' (S : Set (M.H q))
  have h₁ : ∀ y, Λ y ∈ Submodule.span (reesAlgebra I) G := by
    intro y
    have hy : y ∈ Submodule.span A (S : Set (M.H q)) := hS ▸ Submodule.mem_top
    induction hy using Submodule.span_induction with
    | mem y hy => exact Submodule.subset_span ⟨y, hy, rfl⟩
    | zero =>
      have : Λ 0 = 0 := hext _ _ fun m ↦ by
        by_cases hm : m = 0
        · subst hm; rw [hΛ₀, map_zero, map_zero]
        · rw [hΛ 0 m hm, map_zero]
      rw [this]
      exact Submodule.zero_mem _
    | add y y' _ _ h h' =>
      have : Λ (y + y') = Λ y + Λ y' := hext _ _ fun m ↦ by
        by_cases hm : m = 0
        · subst hm; rw [hΛ₀, map_add, map_add, hΛ₀, hΛ₀]
        · rw [hΛ (y + y') m hm, map_add, hΛ y m hm, hΛ y' m hm, add_zero]
      rw [this]
      exact Submodule.add_mem _ h h'
    | smul a y _ h =>
      have ha : a ∈ I ^ 0 := by simp
      let b : reesAlgebra I := ⟨monomial 0 a, reesAlgebra.monomial_mem.mpr ha⟩
      have : Λ (a • y) = b • Λ y := hext _ _ fun m ↦ by
        by_cases hm : m = 0
        · subst hm
          refine Eq.trans ?_ (hmul ha b rfl 0 (Λ y)).symm
          apply (show Function.Injective ψ₀ from fun z z' hzz' ↦ by
            rw [← hψ'ψ z, hzz', hψ'ψ])
          rw [hΛ₀, hψψ', hsmul, hΛ₀, hψψ']
        · refine (hΛ (a • y) m hm).trans (Eq.trans ?_ (hmul ha b rfl m (Λ y)).symm)
          rw [hΛ y m hm, map_zero]
      rw [this]
      exact Submodule.smul_mem _ _ h
  -- the classes supported in a single degree
  have h₂ : ∀ m w, (∀ m', m' ≠ 0 + m → π m' w = 0) → w ∈ Submodule.span (reesAlgebra I) G := by
    intro m w hw
    have htm : t ^ m ∈ I ^ m := Ideal.pow_mem_pow (Ideal.mem_span_singleton_self t) m
    have := isIso_multPow_pow f M t m
    let b : reesAlgebra I := ⟨monomial m (t ^ m), reesAlgebra.monomial_mem.mpr htm⟩
    let z₀ := Scheme.Modules.H'.map (inv (multPow f I M (n := 0) htm)) q ⊤ (π (0 + m) w)
    have : w = b • Λ (ψ₀ z₀) := hext _ _ fun m' ↦ by
      by_cases hm' : m' = 0 + m
      · subst hm'
        rw [hmul htm b rfl 0, hΛ₀, hψ'ψ, ← Scheme.Modules.H'.map_comp_apply, IsIso.inv_hom_id]
        exact (CategoryTheory.Sheaf.H'.map_id_apply _).symm
      · rw [hw m' hm']
        rcases lt_or_gt_of_ne (show m' ≠ m by omega) with hlt' | hgt
        · exact (hlt b rfl m' hlt' _).symm
        · obtain ⟨j, rfl⟩ : ∃ j, m' = j + m := ⟨m' - m, by omega⟩
          rw [hmul htm b rfl j, hΛ (ψ₀ z₀) j (by omega), map_zero]
    rw [this]
    exact Submodule.smul_mem _ _ (h₁ _)
  refine ⟨⟨S.image Λ, ?_⟩⟩
  rw [Finset.coe_image, eq_top_iff]
  intro g _
  obtain ⟨N, hN⟩ := hsupp g
  choose ℓ hℓ hℓ' using hsec
  have : g = ∑ m ∈ Finset.range (N + 1), ℓ m (π m g) := hext _ _ fun j ↦ by
    rw [map_sum]
    rw [Finset.sum_eq_single j (fun m _ hmj ↦ hℓ' m _ j (Ne.symm hmj)) (fun hj ↦ ?_), hℓ]
    rw [Finset.mem_range, not_lt] at hj
    rw [hN j (by omega), hℓ]
  rw [this]
  refine Submodule.sum_mem _ fun m _ ↦ h₂ m _ fun m' hm' ↦ hℓ' m _ m' (by omega)

end Regular

end AlgebraicGeometry.CohomologyAux
