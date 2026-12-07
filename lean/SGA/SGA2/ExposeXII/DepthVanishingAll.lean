/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA2.ExposeXII.DepthVanishing

/-!
# SGA 2, Exposé XII, 1.4, (ii) ⇒ (i): depth at closed points makes `Hⁱ(X, F(-m))` vanish

Let `X` be proper over a field `k`, `L` an ample invertible `𝒪_X`-module and `F` a coherent
`𝒪_X`-module with `depth F_x > n` at every closed point `x`. Then `Hⁱ(X, F ⊗ L^{⊗ m}) = 0` for
`i ≤ n` and `m` small enough (`exists_isZero_cohomologyOverField_twist_of_lt_sheafDepthAt`).

SGA deduces this from Serre duality on `ℙʳ_k` and local duality. The proof here uses no duality. It
goes by induction on `n`, with the argument of [Stacks, Tag 0FD8] (the case `n = 1`) in degree `n`:
a section `σ` of a power of `L` that vanishes at no associated point of `F` acts injectively on `Hⁿ`
in low degrees, because `Hⁿ⁻¹` of the cokernel vanishes there; so the dimensions of `Hⁿ` become
constant along each progression of step `deg σ`; and a second such section that kills `Hⁿ` in one
degree, hence in all lower ones, exists by a dimension count.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry IsLocalRing

namespace SGA.SGA2.ExposeXII

open Stacks.Algebraization (sheafDepthAt)
open Stacks.Divisors (twistPow powSection actionPow associatedPoints)
open Stacks.EnriquesSeveriZariski (cokernelModule vanishingSubmodule twistSectionSpaceEquiv)

attribute [local instance] HasDerivedCategory.standard

variable {X : Scheme.{u}} (L : X.Modules) [Stacks.Ample.IsInvertibleModule X L]

/-- A global section `s` of `L^{⊗ n}` is *regular for* `F` if it vanishes at no associated point of
`F` (for `F` coherent on a locally noetherian scheme, multiplication by `s` on `F ⊗ L^{⊗ j}` is then
injective). -/
def IsRegularSection (F : X.Modules) (n : ℤ) (s : powSection L n) : Prop :=
  ∀ x ∈ associatedPoints F,
    x ∈ Stacks.Ample.nonvanishingLocus (Stacks.Algebraization.tensorPowScheme X L n)
      (AlgebraicGeometry.restrictTerminalTopEquiv _ s)

/-- The depth of the stalk is invariant under isomorphisms of modules. -/
theorem sheafDepthAt_congr {F G : X.Modules} (e : F ≅ G) (y : X) :
    sheafDepthAt F y = sheafDepthAt G y :=
  Module.depth_eq_depth_of_linearEquiv _
    (LinearEquiv.ofBijective (AlgebraicGeometry.stalkLinearMap _ _ e.hom y)
      (Stacks.EnriquesSeveriZariski.bijective_stalkLinearMap_of_inverse _ _
        e.hom_inv_id e.inv_hom_id y))

variable {L} in
/-- The cokernel of multiplication by a regular section has depth `≥ c` where `F` has depth
`≥ c + 1`. -/
theorem le_sheafDepthAt_cokernelModule [IsLocallyNoetherian X] {F : X.Modules}
    [SheafOfModules.IsCoherent F] {n : ℤ} {s : powSection L n} (hs : IsRegularSection L F n s)
    (c : ℕ) {y : X} (h : ((c + 1 : ℕ) : ℕ∞) ≤ sheafDepthAt F y) :
    (c : ℕ∞) ≤ sheafDepthAt (cokernelModule L F n s) y := by
  have hm := Stacks.Divisors.mono_actionPow_of_nonvanishing L F n 0 s hs
  have : Module.Finite (X.presheaf.stalk y) ((twistPow L F (n + 0)).presheaf.stalk y) :=
    AlgebraicGeometry.Scheme.Modules.finite_stalk_of_isCoherent (twistPow L F (n + 0)) y
  obtain ⟨f, g, hf, hfg, hg⟩ := Stacks.SheafOfModules.FlatShortExact.stalkShortExact
    (X := X.toRingedSpace) _ (Stacks.Divisors.shortExact_actionOf_of_mono L F n 0 s) y
  let f' : ↥((twistPow L F 0).presheaf.stalk y) →ₗ[↥(X.presheaf.stalk y)]
      ↥((twistPow L F (n + 0)).presheaf.stalk y) := f
  let g' : ↥((twistPow L F (n + 0)).presheaf.stalk y) →ₗ[↥(X.presheaf.stalk y)]
      ↥((cokernel (actionPow L F n 0 s)).presheaf.stalk y) := g
  have hquot := (Module.min_depth_le_depth_of_exact
    (IsLocalRing.maximalIdeal (X.presheaf.stalk y)) (f := f') (g := g') hfg hf hg).2.1
  have hd : ∀ k, ((c + 1 : ℕ) : ℕ∞) ≤ Module.depth (X.presheaf.stalk y)
      (IsLocalRing.maximalIdeal (X.presheaf.stalk y)) ((twistPow L F k).presheaf.stalk y) :=
    fun k => h.trans_eq (Stacks.Divisors.depth_stalk_twistPow_eq L F k y).symm
  have key : (c : ℕ∞) ≤ sheafDepthAt (cokernel (actionPow L F n 0 s)) y := by
    refine le_trans (le_min (le_trans (by exact_mod_cast Nat.le_succ c) (hd (n + 0))) ?_) hquot
    refine ENat.le_sub_of_add_le_right (by norm_num) ?_
    exact_mod_cast hd 0
  refine key.trans_eq ?_
  exact sheafDepthAt_congr (Stacks.EnriquesSeveriZariski.cokernelModuleIso L F n s) y

variable (k : Type u) [Field k] (f : X ⟶ Spec (.of k))

/-- If `Hᵖ` of the cokernel twists vanishes in low degrees, multiplication by the regular section
`s` is injective on `Hᵖ⁺¹` in low degrees. -/
theorem injective_cohomologyOverFieldMap_actionPow [IsLocallyNoetherian X] {F : X.Modules}
    [SheafOfModules.IsCoherent F] {n : ℤ} {s : powSection L n} (hs : IsRegularSection L F n s)
    (p : ℕ) (j : ℤ)
    (h : IsZero (cohomologyOverField k f (twistPow L (cokernelModule L F n s) j) p)) :
    Function.Injective (cohomologyOverFieldMap k f (actionPow L F n j s) (p + 1)) := by
  have := Stacks.Divisors.mono_actionPow_of_nonvanishing L F n j s hs
  exact injective_cohomologyOverFieldMap_succ_of_isZero k f
    (Stacks.Divisors.shortExact_actionOf_of_mono L F n j s) p
    (h.of_iso (cohomologyOverFieldIso k f (Stacks.Divisors.cokernelActionPowIso L F n j s) p))

/-- Multiplications by two sections commute on cohomology: if `s` kills `Hᵖ` in degree `e + j` and
`σ` (of degree `e`) is injective on `Hᵖ` in degree `d + j`, then `s` kills `Hᵖ` in degree `j`. -/
theorem cohomologyOverFieldMap_actionPow_eq_zero_of_add (F : X.Modules) (p : ℕ) {e d : ℤ}
    (σ : powSection L e) (s : powSection L d) (j : ℤ)
    (hσ : Function.Injective (cohomologyOverFieldMap k f (actionPow L F e (d + j) σ) p))
    (h : cohomologyOverFieldMap k f (actionPow L F d (e + j) s) p = 0) :
    cohomologyOverFieldMap k f (actionPow L F d j s) p = 0 := by
  have h₁ : d + (e + j) = e + d + j := by ring
  have h₂ : e + (d + j) = e + d + j := by ring
  have hsq := Stacks.Cohomology.TwistCohomologyAction.cohomologyOverFieldMap_actionOf_comm
    k f L F p d e j s σ h₁ h₂
  have hγ : Function.Injective (cohomologyOverFieldMap k f
      (Stacks.Cohomology.TwistedGradedModule.reindexTwist X L F h₂) p) :=
    Stacks.EnriquesSeveriZariski.injective_cohomologyOverFieldMap_of_inverse k f _
      (Stacks.SheafOfModules.Invertible.tensorProductIso X.presheaf
        (Stacks.SheafInternalHom.isSheaf_structureRingPresheaf X) (Iso.refl F)
        (Stacks.SheafOfModules.TensorPower.tensorPowerReindex X.presheaf
          (Stacks.SheafInternalHom.isSheaf_structureRingPresheaf X) L h₂)).inv
      (Iso.hom_inv_id _) p
  refine ModuleCat.hom_ext (LinearMap.ext fun z ↦ hσ (hγ ?_))
  have hz := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom hsq.symm) z
  refine Eq.trans hz ?_
  change cohomologyOverFieldMap k f
      (Stacks.Cohomology.TwistedGradedModule.reindexTwist X L F h₁) p
    (cohomologyOverFieldMap k f (actionPow L F d (e + j) s) p
      (cohomologyOverFieldMap k f (actionPow L F e j σ) p z)) = _
  rw [h]
  simp

/-- Iterating `cohomologyOverFieldMap_actionPow_eq_zero_of_add` along `j, j - e, j - 2e, …`. -/
theorem cohomologyOverFieldMap_actionPow_eq_zero_sub (F : X.Modules) (p : ℕ) {e d : ℤ}
    (he : 0 ≤ e) (σ : powSection L e) (s : powSection L d) (j : ℤ)
    (hσ : ∀ i ≤ d + j, Function.Injective (cohomologyOverFieldMap k f (actionPow L F e i σ) p))
    (h : cohomologyOverFieldMap k f (actionPow L F d j s) p = 0) (a : ℕ) :
    cohomologyOverFieldMap k f (actionPow L F d (j - a * e) s) p = 0 := by
  induction a with
  | zero =>
    rw [show j - ((0 : ℕ) : ℤ) * e = j by simp]
    exact h
  | succ a ih =>
    refine cohomologyOverFieldMap_actionPow_eq_zero_of_add L k f F p σ s _
      (hσ _ (by push_cast; nlinarith [Int.natCast_nonneg a])) ?_
    rw [show e + (j - ((a + 1 : ℕ) : ℤ) * e) = j - a * e by push_cast; ring]
    exact ih

/-- Multiplication on `Hᵖ`, as a `k`-linear map in the multiplying section. -/
noncomputable def cohomologyPairing (F : X.Modules) (p : ℕ) (d j : ℤ) :
    globalSectionsOverField k f (Stacks.Algebraization.tensorPowScheme X L d) →ₗ[k]
      (cohomologyOverField k f (twistPow L F j) p →ₗ[k]
        cohomologyOverField k f (twistPow L F (d + j)) p) :=
  (Stacks.Cohomology.TwistCohomologyAction.twistCohomologyAction k f L F p d j).comp
    (twistSectionSpaceEquiv L k f d).symm.toLinearMap

theorem cohomologyPairing_apply (F : X.Modules) (p : ℕ) (d j : ℤ)
    (v : globalSectionsOverField k f (Stacks.Algebraization.tensorPowScheme X L d)) :
    cohomologyPairing L k f F p d j v =
      (cohomologyOverFieldMap k f (actionPow L F d j
        ((AlgebraicGeometry.restrictTerminalTopEquiv
          (Stacks.Algebraization.tensorPowScheme X L d)).symm v)) p).hom := rfl

/-- A section annihilating `Hᵖ` in one degree and vanishing at none of finitely many given points
exists, if the sections vanishing at each of these points have large enough codimension. -/
theorem exists_cohomologyPairing_eq_zero [IsProper f] (F : X.Modules)
    [SheafOfModules.IsCoherent F] (p : ℕ) (d j : ℤ) (t : Finset X)
    (hW : ∀ x ∈ t, t.card + Module.finrank k (cohomologyOverField k f (twistPow L F j) p) *
        Module.finrank k (cohomologyOverField k f (twistPow L F (d + j)) p) +
        Module.finrank k (vanishingSubmodule k f L d x) ≤
      Module.finrank k
        (globalSectionsOverField k f (Stacks.Algebraization.tensorPowScheme X L d))) :
    ∃ v : globalSectionsOverField k f (Stacks.Algebraization.tensorPowScheme X L d),
      cohomologyPairing L k f F p d j v = 0 ∧ ∀ x ∈ t, v ∉ vanishingSubmodule k f L d x := by
  classical
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  have : Stacks.Ample.IsInvertibleModule X (Stacks.Algebraization.tensorPowScheme X L d) :=
    Stacks.Algebraization.isInvertibleModule_tensorPowScheme X L d
  have : SheafOfModules.IsCoherent (Stacks.Algebraization.tensorPowScheme X L d) :=
    Stacks.AlgebraicGeometry.CoherentKernel.isCoherent_of_isInvertible X _
  have : FiniteDimensional k
      (globalSectionsOverField k f (Stacks.Algebraization.tensorPowScheme X L d)) :=
    finiteDimensional_globalSectionsOverField k f _
  have hfd := forall_finiteDimensional_cohomologyOverField_of_isProper k f
  have := hfd (twistPow L F j) (Stacks.Divisors.isCoherent_twistPow L F j) p
  have := hfd (twistPow L F (d + j)) (Stacks.Divisors.isCoherent_twistPow L F (d + j)) p
  have hker := Stacks.LinearAlgebra.finrank_quotient_ker_le k _ _ _
    (cohomologyPairing L k f F p d j)
  set V := LinearMap.ker (cohomologyPairing L k f F p d j) with hV
  have hsplit := Submodule.finrank_quotient_add_finrank V
  obtain ⟨w, hw⟩ := Stacks.LinearAlgebra.exists_notMem_biUnion k V t
    (fun x ↦ (vanishingSubmodule k f L d x).comap V.subtype) fun x hx ↦ by
      have h1 : Module.finrank k ((vanishingSubmodule k f L d x).comap V.subtype) ≤
          Module.finrank k (vanishingSubmodule k f L d x) := by
        rw [(V.equivSubtypeMap _).finrank_eq, Submodule.map_comap_subtype]
        exact Submodule.finrank_mono inf_le_right
      have h2 := hW x hx
      omega
  exact ⟨V.subtype w, w.2, fun x hx hmem ↦ hw x hx hmem⟩

/-- The dimensions of `Hᵖ(F(m - ie))` do not increase with `i` (multiplication by a section of
degree `e` is injective), so they are eventually constant. -/
theorem exists_forall_finrank_eq [IsProper f] (F : X.Modules) [SheafOfModules.IsCoherent F] (p : ℕ)
    {e : ℕ} (σ : powSection L (e : ℤ)) (j₀ m : ℤ) (hm : m ≤ j₀)
    (hinj : ∀ j ≤ j₀, Function.Injective
      (cohomologyOverFieldMap k f (actionPow L F (e : ℤ) j σ) p)) :
    ∃ J N : ℕ, ∀ i : ℕ, J ≤ i →
      Module.finrank k (cohomologyOverField k f (twistPow L F (m - i * e)) p) = N := by
  have hfd := forall_finiteDimensional_cohomologyOverField_of_isProper k f
  refine Stacks.LinearAlgebra.exists_forall_eq_of_antitone
    (fun i ↦ Module.finrank k (cohomologyOverField k f (twistPow L F (m - (i : ℤ) * e)) p))
    fun i ↦ ?_
  have hdeg : (e : ℤ) + (m - ((i + 1 : ℕ) : ℤ) * e) = m - i * e := by push_cast; ring
  have := hfd (twistPow L F (e + (m - ((i + 1 : ℕ) : ℤ) * e)))
    (Stacks.Divisors.isCoherent_twistPow L F _) p
  have hle := LinearMap.finrank_le_finrank_of_injective (f := (cohomologyOverFieldMap k f
      (actionPow L F (e : ℤ) (m - ((i + 1 : ℕ) : ℤ) * e) σ) p).hom)
    (hinj _ (by push_cast; nlinarith [Int.natCast_nonneg i, Int.natCast_nonneg e]))
  have hfin : ∀ a b : ℤ, a = b → Module.finrank k (cohomologyOverField k f (twistPow L F a) p) =
      Module.finrank k (cohomologyOverField k f (twistPow L F b) p) := by
    rintro _ _ rfl; rfl
  exact hle.trans (hfin _ _ hdeg).le

/-- The induction step of XII.1.4, (ii) ⇒ (i): if no associated point of `F` is closed and
multiplication by every `F`-regular section is injective on `Hᵖ` in low degrees, then
`Hᵖ(F(m)) = 0` for `m` small. -/
theorem exists_isZero_cohomologyOverField_twist_of_injective [IsProper f]
    (hL : Stacks.Ample.IsAmple X L) (F : X.Modules) [SheafOfModules.IsCoherent F] (p : ℕ)
    (hass : ∀ x ∈ associatedPoints F, ¬ IsClosed ({x} : Set X))
    (hreg : ∀ (d : ℤ) (s : powSection L d), IsRegularSection L F d s →
      ∃ j₀ : ℤ, ∀ j ≤ j₀, Function.Injective
        (cohomologyOverFieldMap k f (actionPow L F d j s) p)) :
    ∃ m₀ : ℤ, ∀ m ≤ m₀, IsZero (cohomologyOverField k f (twistPow L F m) p) := by
  classical
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  have : CompactSpace X := hL.compactSpace
  have hfd := forall_finiteDimensional_cohomologyOverField_of_isProper k f
  have hz (n : ℤ) : IsZero (cohomologyOverField k f (twistPow L F n) p) ↔
      Module.finrank k (cohomologyOverField k f (twistPow L F n) p) = 0 := by
    have := hfd (twistPow L F n) (Stacks.Divisors.isCoherent_twistPow L F _) p
    rw [ModuleCat.isZero_iff_subsingleton, Module.finrank_zero_iff]
  obtain ⟨e, he, σ, hσ⟩ := Stacks.EnriquesSeveriZariski.exists_regular_powSection L hL F
  obtain ⟨j₀, hj₀⟩ := hreg (e : ℤ) σ hσ
  have hLmod : Scheme.Modules.IsAmple X L := (Stacks.AmpleBridge.isAmple_iff_isAmple X L).1 hL
  set t : Finset X := (associatedPoints_finite F).toFinset with ht
  have hmem (x : X) : x ∈ t ↔ x ∈ associatedPoints F := Set.Finite.mem_toFinset _
  -- one progression
  have hprog (m : ℤ) (hm : m ≤ j₀) : ∃ J : ℕ, ∀ i : ℕ, J ≤ i →
      IsZero (cohomologyOverField k f (twistPow L F (m - i * e)) p) := by
    obtain ⟨J, N, hJN⟩ := exists_forall_finrank_eq L k f F p σ j₀ m hm hj₀
    refine ⟨J, fun i hi ↦ (hz _).2 ((hJN i hi).trans ?_)⟩
    have hex (x : X) : ∃ d₀ : ℕ, x ∈ t → ∀ d : ℕ, d₀ ≤ d →
        t.card + N * N + Module.finrank k (vanishingSubmodule k f L (d : ℤ) x) ≤
          Module.finrank k (globalSectionsOverField k f
            (Stacks.Algebraization.tensorPowScheme X L (d : ℤ))) := by
      by_cases hx : x ∈ t
      · obtain ⟨d₀, hd₀⟩ :=
          Stacks.EnriquesSeveriZariski.exists_forall_le_codim_vanishingSubmodule k f L hLmod x
            (hass x ((hmem x).1 hx)) (t.card + N * N)
        exact ⟨d₀, fun _ ↦ hd₀⟩
      · exact ⟨0, fun h ↦ absurd h hx⟩
    choose D hD using hex
    set A : ℕ := t.sup D
    set d : ℕ := A * e with hd
    set j₁ : ℤ := m - ((J + A : ℕ) : ℤ) * e with hj₁
    have hdj : (d : ℤ) + j₁ = m - J * e := by rw [hd, hj₁]; push_cast; ring
    obtain ⟨v, hv0, hv⟩ := exists_cohomologyPairing_eq_zero L k f F p (d : ℤ) j₁ t fun x hx ↦ by
      rw [hdj, hj₁, hJN (J + A) (by omega), hJN J le_rfl]
      exact hD x hx d ((Finset.le_sup hx).trans (Nat.le_mul_of_pos_right A he))
    set s : powSection L (d : ℤ) := (AlgebraicGeometry.restrictTerminalTopEquiv
      (Stacks.Algebraization.tensorPowScheme X L (d : ℤ))).symm v with hsdef
    have hsreg : IsRegularSection L F d s := fun x hx ↦ by
      have hsv : AlgebraicGeometry.restrictTerminalTopEquiv
          (Stacks.Algebraization.tensorPowScheme X L (d : ℤ)) s = v :=
        (AlgebraicGeometry.restrictTerminalTopEquiv _).apply_symm_apply v
      rw [hsv]
      exact (Stacks.EnriquesSeveriZariski.notMem_vanishingSubmodule_iff k f L (d : ℤ) x v).1
        (hv x ((hmem x).2 hx))
    have hann : cohomologyOverFieldMap k f (actionPow L F (d : ℤ) j₁ s) p = 0 := by
      refine ModuleCat.hom_ext ?_
      rw [ModuleCat.hom_zero]
      exact (cohomologyPairing_apply L k f F p (d : ℤ) j₁ v).symm.trans hv0
    obtain ⟨j₂, hj₂⟩ := hreg d s hsreg
    set a : ℕ := (j₁ - j₂).toNat
    have hzero := cohomologyOverFieldMap_actionPow_eq_zero_sub L k f F p (Int.natCast_nonneg e) σ s
      j₁ (fun i hi ↦ hj₀ i (hi.trans (by rw [hdj]; nlinarith [Int.natCast_nonneg J]))) hann a
    have hinj := hj₂ (j₁ - a * e) (by
      have := Int.self_le_toNat (j₁ - j₂)
      have h1 : (1 : ℤ) ≤ e := by exact_mod_cast he
      nlinarith [Int.natCast_nonneg a])
    have hsub : Subsingleton (cohomologyOverField k f (twistPow L F (j₁ - a * e)) p) := by
      refine ⟨fun x y ↦ hinj ?_⟩
      rw [hzero]
      rfl
    have hfr : Module.finrank k (cohomologyOverField k f (twistPow L F (j₁ - a * e)) p) = 0 :=
      (hz _).1 (ModuleCat.isZero_of_subsingleton _)
    rw [hj₁, show m - ((J + A : ℕ) : ℤ) * e - a * e = m - ((J + A + a : ℕ) : ℤ) * e by
      push_cast; ring, hJN (J + A + a) (by omega)] at hfr
    exact hfr
  -- all progressions
  have hstart (m : ℤ) : ∃ J : ℕ, ∀ j : ℕ, J ≤ j →
      IsZero (cohomologyOverField k f (twistPow L F (m - j * e)) p) := by
    set b : ℕ := (m - j₀).toNat
    have hb : m - b * e ≤ j₀ := by
      have := Int.self_le_toNat (m - j₀)
      have h1 : (1 : ℤ) ≤ e := by exact_mod_cast he
      nlinarith [Int.natCast_nonneg b]
    obtain ⟨J, hJ⟩ := hprog _ hb
    refine ⟨J + b, fun j hj ↦ ?_⟩
    have := hJ (j - b) (by omega)
    rwa [Nat.cast_sub (by omega), show m - b * e - ((j : ℤ) - b) * e = m - j * e by ring] at this
  choose J hJ using fun i : ℕ ↦ hstart (-(i : ℤ))
  exact Stacks.EnriquesSeveriZariski.exists_forall_le_of_forall_residue he
    (fun n ↦ IsZero (cohomologyOverField k f (twistPow L F n) p)) J fun i _ j hij ↦ hJ i j hij

/-- XII.1.4, (ii) ⇒ (i), for every `n`: let `X` be proper over a field `k`, `L` an ample invertible
`𝒪_X`-module and `F` a coherent `𝒪_X`-module with `depth F_x > n` at every closed point `x`. Then
`Hⁱ(X, F ⊗ L^{⊗ m}) = 0` for `i ≤ n` and `m` small enough.

Compared with SGA: `X` is proper with an ample `L` (SGA: `ℙʳ_k`, or projective with `𝒪_X(1)`).
The proof does not use duality: it is the argument of [Stacks, Tag 0FD8] (the case `n = 1`) and an
induction on `n`. -/
theorem exists_isZero_cohomologyOverField_twist_of_lt_sheafDepthAt [IsProper f]
    (hL : Stacks.Ample.IsAmple X L) (n : ℕ) (F : X.Modules) [SheafOfModules.IsCoherent F]
    (hdepth : ∀ x : X, IsClosed ({x} : Set X) → (n : ℕ∞) < sheafDepthAt F x) :
    ∃ m₀ : ℤ, ∀ m : ℤ, m ≤ m₀ → ∀ i ≤ n,
      IsZero (cohomologyOverField k f
        (Stacks.Cohomology.TwistedGradedModule.twist X L F m) i) := by
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  induction n generalizing F with
  | zero =>
    obtain ⟨m₀, h0⟩ := exists_isZero_cohomologyOverField_zero_twist k f L hL F
      fun x hx ↦ by simpa using Order.add_one_le_of_lt (hdepth x hx)
    exact ⟨m₀, fun m hm i hi ↦ by obtain rfl := Nat.le_zero.mp hi; exact h0 m hm⟩
  | succ n ih =>
    have hd (x : X) (hx : IsClosed ({x} : Set X)) : ((n + 1 + 1 : ℕ) : ℕ∞) ≤ sheafDepthAt F x :=
      Order.add_one_le_of_lt (hdepth x hx)
    obtain ⟨m₀, h0⟩ := ih F fun x hx ↦
      lt_of_le_of_lt (by exact_mod_cast Nat.le_succ n) (hdepth x hx)
    obtain ⟨m₁, h1⟩ := exists_isZero_cohomologyOverField_twist_of_injective L k f hL F (n + 1)
      (fun x hx hcl ↦ Stacks.Divisors.notMem_associatedPoints_of_one_le_depth F x
        (le_trans (by exact_mod_cast Nat.succ_le_succ (Nat.zero_le _)) (hd x hcl)) hx)
      fun d s hs ↦ by
        have := Stacks.EnriquesSeveriZariski.isCoherent_cokernelModule L F d s
        obtain ⟨j₀, hj₀⟩ := ih (cokernelModule L F d s) fun x hx ↦
          lt_of_lt_of_le (by exact_mod_cast Nat.lt_succ_self n)
            (le_sheafDepthAt_cokernelModule hs (n + 1) (hd x hx))
        exact ⟨j₀, fun j hj ↦
          injective_cohomologyOverFieldMap_actionPow L k f hs n j (hj₀ j hj n le_rfl)⟩
    refine ⟨min m₀ m₁, fun m hm i hi ↦ ?_⟩
    rcases Nat.le_succ_iff.mp hi with hi | rfl
    · exact h0 m (hm.trans (min_le_left _ _)) i hi
    · exact h1 m (hm.trans (min_le_right _ _))

end SGA.SGA2.ExposeXII
