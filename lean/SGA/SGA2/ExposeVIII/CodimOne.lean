/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA2.ExposeVIII.FinitenessTheorem
import SGA.SGA2.ExposeVIII.ImmediateGeneralization
import SGA.SGA2.ExposeVIII.RegularChart
import StacksFrontier.Topology.Dimension.CatenaryAdditive

/-!
# SGA 2, Exposé VIII, 2.2: the vanishing condition at the points with `c(x) = 1`

This file proves `FinitenessTheoremCodimOneStatement` (SGA 2 VIII.2.2): the vanishing condition a)
of VIII.2.1 is equivalent to the same condition c) at the points with `c(x) = 1`.

Proof of c) ⇒ a). Let `x ∈ U` and let `y ∈ Y ∩ {x}‾` with `codim({y}‾, {x}‾) = c(x) = c`. Choose an
affine open `V` containing `y` whose ring is a quotient of a regular ring `R`, and let
`M = Γ(V, F)` and `E = Ext_R^{e - i}(M, R)` with `e` the dimension of `R` at `y`. By local duality
`H^{i - c}(F_x) = 0` means that `E` is zero at `x`. If it is not, then `E` is nonzero at every
specialization of `x`. Choose `x' ∈ U` with `x ⤳ x' ⤳ y` and `codim({y}‾, {x'}‾) = 1`
(VIII.2.5). Then `c(x') = 1`, and `E` nonzero at `x'` contradicts c).
-/

universe u

open CategoryTheory Limits AlgebraicGeometry IsLocalRing TopologicalSpace
open TopologicalSpace.IrreducibleCloseds (closureSingleton)
open IrreducibleClosedsCodim (topCodim)
open SGA.SGA2.ExposeV (moduleExtValue)

namespace SGA.SGA2.ExposeVIII

section Chart

variable {X : Scheme.{u}} {V : X.Opens} {R : Type u} [CommRing R] (π : R →+* Γ(X, V))

/-- The prime of `R` at a point `x ∈ V`, for a ring map `π : R → Γ(V, 𝒪_X)`. -/
noncomputable def chartPrime (x : X) (hx : x ∈ V) : Ideal R :=
  (maximalIdeal (X.presheaf.stalk x)).comap ((X.presheaf.germ V x hx).hom.comp π)

instance (x : X) (hx : x ∈ V) : (chartPrime π x hx).IsPrime :=
  inferInstanceAs (((maximalIdeal (X.presheaf.stalk x)).comap
    ((X.presheaf.germ V x hx).hom.comp π)).IsPrime)

/-- The `R`-module of sections `Γ(V, F)`, for a ring map `π : R → Γ(V, 𝒪_X)`. -/
noncomputable def chartModule (F : X.Modules) : ModuleCat.{u} R :=
  (ModuleCat.restrictScalars π).obj (ModuleCat.of Γ(X, V) Γ(F, V))

theorem chartModule_finite (hπ : Function.Surjective π) [IsLocallyNoetherian X]
    (hV : IsAffineOpen V) (F : X.Modules) [F.IsCoherent] : Module.Finite R (chartModule π F) := by
  have : Module.Finite Γ(X, V) Γ(F, V) := AlgebraicGeometry.moduleFinite_sections F ⟨V, hV⟩
  exact (SGA.SGA2.ExposeV.restrictScalars_finite_iff_of_surjective π hπ
    (ModuleCat.of Γ(X, V) Γ(F, V))).mpr inferInstance

/-- Elements of the stalk at `x ∈ V` are fractions of elements of `R`, for `π` surjective. -/
theorem exists_germ_mul_eq (hπ : Function.Surjective π) (hV : IsAffineOpen V) (x : X) (hx : x ∈ V)
    (s : X.presheaf.stalk x) : ∃ r t : R, t ∉ chartPrime π x hx ∧
      (X.presheaf.germ V x hx).hom (π t) * s = (X.presheaf.germ V x hx).hom (π r) := by
  let : Algebra Γ(X, V) (X.presheaf.stalk x) := (X.presheaf.germ V x hx).hom.toAlgebra
  have hloc : IsLocalization.AtPrime (X.presheaf.stalk x) (hV.primeIdealOf ⟨x, hx⟩).asIdeal :=
    hV.isLocalization_stalk ⟨x, hx⟩
  obtain ⟨⟨a, b⟩, hab⟩ := IsLocalization.surj (hV.primeIdealOf ⟨x, hx⟩).asIdeal.primeCompl s
  obtain ⟨r, hr⟩ := hπ a
  obtain ⟨t, ht⟩ := hπ b
  refine ⟨r, t, fun htq => ?_, ?_⟩
  · have hu : IsUnit (algebraMap Γ(X, V) (X.presheaf.stalk x) b) := IsLocalization.map_units _ b
    have hm : (X.presheaf.germ V x hx).hom (π t) ∈ maximalIdeal (X.presheaf.stalk x) := htq
    rw [ht] at hm
    exact (mem_maximalIdeal _).mp hm hu
  · rw [ht, hr, mul_comm]
    exact hab

variable [IsRegularRing R]

/-- **Local duality at a point of a chart.** Let `V` be an affine open whose ring is a quotient of
a regular ring `R`, `x ∈ V`, `d = dim R_{q_x}`. For `F` coherent, `H^j(F_x) = 0` if and only if
`j > d` or `Ext_R^{d-j}(Γ(V, F), R)` is zero at the prime of `x`. -/
theorem isZero_localCohomology_stalk_iff [IsLocallyNoetherian X] (hπ : Function.Surjective π)
    (hV : IsAffineOpen V) (F : X.Modules) [F.IsCoherent] (x : X) (hx : x ∈ V) (d : ℕ)
    (hd : ringKrullDim (Localization.AtPrime (chartPrime π x hx)) = d) (j : ℕ) :
    IsZero ((localCohomology (maximalIdeal (X.presheaf.stalk x)) j).obj
        (ModuleCat.of (X.presheaf.stalk x) (F.presheaf.stalk x))) ↔
      d < j ∨ Subsingleton (LocalizedModule (chartPrime π x hx).primeCompl
        (moduleExtValue (chartModule π F) (ModuleCat.of R R) (d - j))) := by
  have hqc : F.IsQuasicoherent :=
    (Stacks.AlgebraicGeometry.CoherentTFAE.isQuasicoherent_isFiniteType_of_isCoherent F).1
  let : Algebra Γ(X, V) (X.presheaf.stalk x) := (X.presheaf.germ V x hx).hom.toAlgebra
  let := Stacks.ModuleStalkSpecialization.stalkModule F x
  let := Stacks.ModuleStalkSpecialization.sectionsStalkModule F hx
  have : IsScalarTower Γ(X, V) (X.presheaf.stalk x) (F.presheaf.stalk x) :=
    Stacks.ModuleStalkSpecialization.isScalarTower_sectionsStalk F hx
  have hloc := Stacks.ModuleStalkSpecialization.isLocalizedModule_germₗ F hV hx
  have hlocR : IsLocalization.AtPrime (X.presheaf.stalk x) (hV.primeIdealOf ⟨x, hx⟩).asIdeal :=
    hV.isLocalization_stalk ⟨x, hx⟩
  let : Algebra R (X.presheaf.stalk x) := ((X.presheaf.germ V x hx).hom.comp π).toAlgebra
  let : Module R (F.presheaf.stalk x) := Module.compHom _ π
  have : IsScalarTower R (X.presheaf.stalk x) (F.presheaf.stalk x) :=
    IsScalarTower.of_algebraMap_smul fun r m => by
      change ((X.presheaf.germ V x hx).hom (π r)) • m = π r • m
      exact (algebraMap_smul (X.presheaf.stalk x) (π r) m)
  let g := Stacks.ModuleStalkSpecialization.germₗ F hx
  let f : chartModule π F →ₗ[R] F.presheaf.stalk x :=
    { toFun := g, map_add' := g.map_add, map_smul' := fun r m => g.map_smul (π r) m }
  -- an element of `R` avoids the prime of `R` iff its image avoids the prime of `Γ(X, V)`
  have hmem : ∀ r : R, r ∈ chartPrime π x hx ↔ π r ∈ (hV.primeIdealOf ⟨x, hx⟩).asIdeal := by
    intro r
    have h1 : π r ∈ (hV.primeIdealOf ⟨x, hx⟩).asIdeal ↔
        algebraMap Γ(X, V) (X.presheaf.stalk x) (π r) ∈ maximalIdeal (X.presheaf.stalk x) := by
      rw [← IsLocalization.AtPrime.to_map_mem_maximal_iff (X.presheaf.stalk x)
        (hV.primeIdealOf ⟨x, hx⟩).asIdeal (π r)]
    exact h1.symm
  have hf : IsLocalizedModule (chartPrime π x hx).primeCompl f := by
    refine ⟨fun r => ?_, fun m => ?_, fun {a b} hab => ?_⟩
    · have hu := IsLocalizedModule.map_units g
        (⟨π r, fun h => r.2 ((hmem r).mpr h)⟩ : (hV.primeIdealOf ⟨x, hx⟩).asIdeal.primeCompl)
      rw [Module.End.isUnit_iff] at hu ⊢
      exact hu
    · obtain ⟨⟨s, t⟩, hst⟩ :=
        IsLocalizedModule.surj (hV.primeIdealOf ⟨x, hx⟩).asIdeal.primeCompl g m
      obtain ⟨t', ht'⟩ := hπ t
      have hst' : (t : Γ(X, V)) • m = g s := hst
      refine ⟨⟨s, ⟨t', fun h => t.2 (by rw [← ht']; exact (hmem t').mp h)⟩⟩, ?_⟩
      change π t' • m = g s
      rw [ht', hst']
    · obtain ⟨t, ht⟩ := IsLocalizedModule.exists_of_eq
        (S := (hV.primeIdealOf ⟨x, hx⟩).asIdeal.primeCompl) (f := g) hab
      obtain ⟨t', ht'⟩ := hπ t
      refine ⟨⟨t', fun h => t.2 (by rw [← ht']; exact (hmem t').mp h)⟩, ?_⟩
      change π t' • (show Γ(F, V) from a) = π t' • (show Γ(F, V) from b)
      rw [ht']
      exact ht
  have hfin := chartModule_finite π hπ hV F
  exact isZero_localCohomology_iff_subsingleton_ext (R := R) (S := X.presheaf.stalk x)
    (M := chartModule π F) (N := F.presheaf.stalk x) (chartPrime π x hx) rfl
    (exists_germ_mul_eq π hπ hV x hx) f d hd j

omit [IsRegularRing R] in
/-- On a chart, the prime of a point is contained in the primes of its specializations. -/
theorem chartPrime_le {x y : X} (h : x ⤳ y) (hx : x ∈ V) (hy : y ∈ V) :
    chartPrime π x hx ≤ chartPrime π y hy := by
  intro r hr
  by_contra hry
  have hu : IsUnit ((X.presheaf.germ V y hy).hom (π r)) := by
    by_contra hnu
    exact hry (Ideal.mem_comap.mpr ((mem_maximalIdeal _).mpr hnu))
  have hu' := hu.map (X.presheaf.stalkSpecializes h).hom
  have he : (X.presheaf.stalkSpecializes h).hom ((X.presheaf.germ V y hy).hom (π r)) =
      (X.presheaf.germ V x hx).hom (π r) :=
    ConcreteCategory.congr_hom (X.presheaf.germ_stalkSpecializes hy h) (π r)
  rw [he] at hu'
  exact (mem_maximalIdeal _).mp (Ideal.mem_comap.mp hr) hu'

/-- On a chart by a regular ring, the codimension of `{y}‾` in `{x}‾` is the difference of the
dimensions of the local rings of `R` at `y` and `x`. -/
theorem ringKrullDim_chartPrime_add_topCodim (hπ : Function.Surjective π)
    (hV : IsAffineOpen V) {x y : X} (h : x ⤳ y) (hx : x ∈ V) (hy : y ∈ V) :
    ringKrullDim (Localization.AtPrime (chartPrime π x hx)) +
      (topCodim (closureSingleton y) (closureSingleton x) : WithBot ℕ∞) =
      ringKrullDim (Localization.AtPrime (chartPrime π y hy)) := by
  rw [topCodim_eq_ringKrullDim_quotient_under h]
  let : Algebra (X.presheaf.stalk y) (X.presheaf.stalk x) :=
    (X.presheaf.stalkSpecializes h).hom.toAlgebra
  let : Algebra R (X.presheaf.stalk y) := ((X.presheaf.germ V y hy).hom.comp π).toAlgebra
  refine ringKrullDim_localization_add_ringKrullDim_quotient (R := R) (S := X.presheaf.stalk y)
    (chartPrime π x hx) (chartPrime π y hy) rfl (exists_germ_mul_eq π hπ hV y hy)
    ((maximalIdeal (X.presheaf.stalk x)).under (X.presheaf.stalk y)) ?_
  ext r
  have he : (X.presheaf.stalkSpecializes h).hom ((X.presheaf.germ V y hy).hom (π r)) =
      (X.presheaf.germ V x hx).hom (π r) :=
    ConcreteCategory.congr_hom (X.presheaf.germ_stalkSpecializes hy h) (π r)
  change (X.presheaf.germ V x hx).hom (π r) ∈ maximalIdeal (X.presheaf.stalk x) ↔
    (X.presheaf.stalkSpecializes h).hom ((X.presheaf.germ V y hy).hom (π r)) ∈
      maximalIdeal (X.presheaf.stalk x)
  rw [he]

/-- The dimension of the local ring of a chart at a point, as a natural number. -/
theorem exists_ringKrullDim_chartPrime_eq (x : X) (hx : x ∈ V) :
    ∃ d : ℕ, ringKrullDim (Localization.AtPrime (chartPrime π x hx)) = d :=
  ⟨_, (IsRegularLocalRing.spanFinrank_maximalIdeal
    (R := Localization.AtPrime (chartPrime π x hx))).symm⟩

end Chart

/-- Let `x ∈ U` specialize to `y ∉ U`. There is `x' ∈ U` with `x ⤳ x' ⤳ y`,
`codim({y}‾, {x'}‾) = 1` and `c(x') = 1` (SGA 2 VIII.2.5 applied to `{x}‾`). -/
theorem exists_specializes_codimInClosure_eq_one {X : Scheme.{u}} [IsLocallyNoetherian X]
    (U : X.Opens) {x y : X} (hx : x ∈ U) (hy : y ∉ U) (h : x ⤳ y) :
    ∃ x' ∈ U, x ⤳ x' ∧ x' ⤳ y ∧ topCodim (closureSingleton y) (closureSingleton x') = 1 ∧
      codimInClosure (U : Set X)ᶜ x' = 1 := by
  let I : X.IdealSheafData := Scheme.IdealSheafData.vanishingIdeal (Closeds.closure {x})
  let ι := I.subschemeι
  have hrange : Set.range ι.base = closure {x} := by
    rw [Scheme.IdealSheafData.range_subschemeι, Scheme.IdealSheafData.coe_support_vanishingIdeal]
    rfl
  have : IsLocallyNoetherian I.subscheme := LocallyOfFiniteType.isLocallyNoetherian ι
  have hemb : Topology.IsClosedEmbedding ι.base := ι.isClosedEmbedding
  obtain ⟨a, ha⟩ : x ∈ Set.range ι.base := hrange ▸ subset_closure rfl
  obtain ⟨b, hb⟩ : y ∈ Set.range ι.base := hrange ▸ specializes_iff_mem_closure.mp h
  have hgen : ∀ z : I.subscheme, a ⤳ z := by
    intro z
    refine hemb.isInducing.specializes_iff.mp ?_
    rw [ha]
    exact specializes_iff_mem_closure.mpr (hrange ▸ ⟨z, rfl⟩)
  have hdense : Dense ((ι ⁻¹ᵁ U : I.subscheme.Opens) : Set I.subscheme) := by
    intro z
    have haU : a ∈ ((ι ⁻¹ᵁ U : I.subscheme.Opens) : Set I.subscheme) := by
      change ι.base a ∈ U
      rw [ha]; exact hx
    exact closure_mono (Set.singleton_subset_iff.mpr haU) (specializes_iff_mem_closure.mp (hgen z))
  obtain ⟨c, hcU, himm⟩ := exists_isImmediateSpecialization_of_dense (ι ⁻¹ᵁ U) hdense (y := b)
    (fun hbU => hy (by have h' : ι.base b ∈ U := hbU; rwa [hb] at h'))
  have hcU' : ι.base c ∈ U := hcU
  have hxc : x ⤳ ι.base c := by
    have := (hgen c).map ι.continuous
    rwa [ha] at this
  have hcy : ι.base c ⤳ y := by
    have := himm.1.map ι.continuous
    rwa [hb] at this
  have hlt : closureSingleton y < closureSingleton (ι.base c) :=
    closureSingleton_lt_closureSingleton_iff_specializes.mpr ⟨hcy, fun he => hy (he ▸ hcU')⟩
  have hcod : topCodim (closureSingleton y) (closureSingleton (ι.base c)) = 1 := by
    refine le_antisymm ?_ (one_le_topCodim_of_lt _ _ hlt)
    refine IrreducibleClosedsCodim.topCodim_le_iff.mpr fun p hph hpl => ?_
    by_contra hlen
    have hlen' : 2 ≤ p.length := by
      by_contra h2
      exact hlen (by exact_mod_cast (show p.length ≤ 1 by omega))
    let i1 : Fin (p.length + 1) := ⟨1, by omega⟩
    obtain ⟨z, hz⟩ := QuasiSober.sober (p i1).isIrreducible (p i1).isClosed
    have hz' : closureSingleton z = p i1 := IrreducibleCloseds.ext (isGenericPoint_def.mp hz)
    have h1 : closureSingleton y < closureSingleton z := by
      rw [hz', ← hph]
      exact p.strictMono (show (0 : Fin (p.length + 1)) < i1 from by
        simp [i1, Fin.lt_def])
    have h2 : closureSingleton z < closureSingleton (ι.base c) := by
      rw [hz', ← hpl]
      exact p.strictMono (show i1 < Fin.last _ from by
        simp only [i1, Fin.lt_def, Fin.val_last]; omega)
    obtain ⟨hzy, hzne⟩ := closureSingleton_lt_closureSingleton_iff_specializes.mp h1
    obtain ⟨hcz, hczne⟩ := closureSingleton_lt_closureSingleton_iff_specializes.mp h2
    obtain ⟨z', rfl⟩ : z ∈ Set.range ι.base :=
      hrange ▸ specializes_iff_mem_closure.mp (hxc.trans hcz)
    rcases himm.2.2 z' (hemb.isInducing.specializes_iff.mp hcz)
      (hemb.isInducing.specializes_iff.mp (by rw [hb]; exact hzy)) with he | he
    · exact hczne (by rw [he])
    · exact hzne (by rw [he, hb])
  refine ⟨ι.base c, hcU', hxc, hcy, hcod, le_antisymm ?_ (one_le_codimInClosure (not_not.mpr hcU'))⟩
  exact (codimInClosure_le hy (specializes_iff_mem_closure.mp hcy)).trans hcod.le

/-- The step c) ⇒ a) of SGA 2 VIII.2.2, for the `Ext` modules of a chart: if `H^{i-1}(F_x') = 0` at
the points `x' ∈ U` with `c(x') = 1`, then `Ext_R^{e-i}(Γ(V, F), R)` is zero at every `x ∈ U`
which specializes to a point `y ∉ U` of the chart with `e = dim R_{q_y} ≥ i`. -/
theorem subsingleton_ext_of_codimInClosure_eq_one {X : Scheme.{u}} [IsLocallyNoetherian X]
    (U : X.Opens) (F : X.Modules) [F.IsCoherent] (i : ℕ) (hi : 1 ≤ i)
    (hc : ∀ x ∈ U, codimInClosure (U : Set X)ᶜ x = 1 →
      IsZero ((localCohomology (maximalIdeal (X.presheaf.stalk x)) (i - 1)).obj
        (ModuleCat.of (X.presheaf.stalk x) (F.presheaf.stalk x))))
    {V : X.Opens} (hV : IsAffineOpen V) {R : Type u} [CommRing R] [IsRegularRing R]
    (π : R →+* Γ(X, V)) (hπ : Function.Surjective π) {x y : X} (hx : x ∈ U) (hy : y ∉ U)
    (h : x ⤳ y) (hxV : x ∈ V) (hyV : y ∈ V) (e : ℕ)
    (he : ringKrullDim (Localization.AtPrime (chartPrime π y hyV)) = e) (hie : i ≤ e) :
    Subsingleton (LocalizedModule (chartPrime π x hxV).primeCompl
      (moduleExtValue (chartModule π F) (ModuleCat.of R R) (e - i))) := by
  by_contra hne
  obtain ⟨x', hx'U, hxx', hx'y, hcod, hcx'⟩ := exists_specializes_codimInClosure_eq_one U hx hy h
  have hx'V : x' ∈ V := hx'y.mem_open V.isOpen hyV
  obtain ⟨d, hd⟩ := exists_ringKrullDim_chartPrime_eq π x' hx'V
  have hdim := ringKrullDim_chartPrime_add_topCodim π hπ hV hx'y hx'V hyV
  rw [hd, he, hcod] at hdim
  have hde : d + 1 = e := by exact_mod_cast hdim
  have h0 := (isZero_localCohomology_stalk_iff π hπ hV F x' hx'V d hd (i - 1)).mp (hc x' hx'U hcx')
  rcases h0 with h0 | h0
  · omega
  · rw [show d - (i - 1) = e - i by omega] at h0
    have hmem : (⟨chartPrime π x hxV, inferInstance⟩ : PrimeSpectrum R) ∈ Module.support R
        (moduleExtValue (chartModule π F) (ModuleCat.of R R) (e - i)) :=
      Module.mem_support_iff.mpr (not_subsingleton_iff_nontrivial.mp hne)
    have hmem' := Module.mem_support_mono (q := ⟨chartPrime π x' hx'V, inferInstance⟩)
      (chartPrime_le π hxx' hxV hx'V) hmem
    exact not_subsingleton_iff_nontrivial.mpr (Module.mem_support_iff.mp hmem') h0

/-- **SGA 2 VIII.2.2.** Let `X` be locally noetherian and locally immersible in a regular scheme,
`U ⊆ X` open with complement `Y`, `F` a coherent `𝒪_X`-module and `i ≥ 1`. Then
`H^{i-c(x)}(F_x) = 0` for every `x ∈ U` (with `c(x) ≤ i`) if and only if `H^{i-1}(F_x) = 0` for
every `x ∈ U` with `c(x) = 1`. (SGA allows any integer `i`; for `i ≤ 0` both conditions are
empty.) -/
theorem finitenessTheoremCodimOneStatement : FinitenessTheoremCodimOneStatement.{u} := by
  intro X _ hX U F _ i hi
  refine ⟨fun h x hx hc => vanishing_of_codimInClosure_eq_one U F i hi h x hx hc,
    fun hc x hx c hcx hci => ?_⟩
  have hne : ((U : Set X)ᶜ ∩ closure ({x} : Set X)).Nonempty := by
    by_contra hemp
    rw [codimInClosure_eq_top (Set.not_nonempty_iff_eq_empty.mp hemp)] at hcx
    exact ENat.top_ne_natCast c hcx
  obtain ⟨y, hyU, hyx, hcod⟩ := exists_codimInClosure_eq hne
  have hxy : x ⤳ y := specializes_iff_mem_closure.mpr hyx
  obtain ⟨V, hV, hyV, R, _, _, π, hπ⟩ := exists_regularChart hX y
  have hxV : x ∈ V := hxy.mem_open V.isOpen hyV
  obtain ⟨d, hd⟩ := exists_ringKrullDim_chartPrime_eq π x hxV
  obtain ⟨e, he⟩ := exists_ringKrullDim_chartPrime_eq π y hyV
  have hdim := ringKrullDim_chartPrime_add_topCodim π hπ hV hxy hxV hyV
  rw [hd, he, hcod, hcx] at hdim
  have hde : d + c = e := by exact_mod_cast hdim
  refine (isZero_localCohomology_stalk_iff π hπ hV F x hxV d hd (i - c)).mpr ?_
  by_cases hie : i ≤ e
  · refine Or.inr ?_
    rw [show d - (i - c) = e - i by omega]
    exact subsingleton_ext_of_codimInClosure_eq_one U F i hi hc hV π hπ hx hyU hxy hxV hyV e he hie
  · exact Or.inl (by omega)

end SGA.SGA2.ExposeVIII
