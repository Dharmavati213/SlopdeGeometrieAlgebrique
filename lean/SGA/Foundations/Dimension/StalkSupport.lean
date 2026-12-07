/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.Dimension.CodimDepth
import StacksFrontier.AlgebraicGeometry.Morphisms.Support.Defs
import StacksFrontier.AlgebraicGeometry.DevissageNoetherian.Support
import StacksFrontier.AlgebraicGeometry.MoreMorphisms.PuncturedSpectrum.ComplementTopology

/-!
# The support of a stalk, and generic points of closures of supports

Let `F` be a quasi-coherent module on a scheme `X` and `x ∈ X`. The primes of `𝒪_{X,x}` are the
points of `X` that specialize to `x`.

* `AlgebraicGeometry.Scheme.Modules.mem_support_stalk_iff`: such a prime is in the support of the
  `𝒪_{X,x}`-module `F_x` exactly when the corresponding point is in the support of `F`.
* `AlgebraicGeometry.Scheme.Modules.topCodim_le_supportDim_stalk`: if `s ⤳ x` is in the support of
  `F`, then `codim({x}‾, {s}‾) ≤ dim F_x`.
* `AlgebraicGeometry.Scheme.Modules.supportDim_stalk_eq_zero`: if `s` is in the support of `F` and
  no other point of the support specializes to `s`, then `dim F_s = 0`.
* `AlgebraicGeometry.Scheme.mem_of_isGenericPoint_irreducibleComponents_closure`: on a locally
  noetherian scheme, if `A` is closed in an open `U`, the generic points of the irreducible
  components of the closure of `A` are in `A`.
-/

universe u

open CategoryTheory IsLocalRing TopologicalSpace
open TopologicalSpace.IrreducibleCloseds (closureSingleton)
open IrreducibleClosedsCodim (topCodim)

namespace AlgebraicGeometry.Scheme

variable {X : Scheme.{u}}

/-- The prime of `𝒪_{X,x}` that corresponds to a generization `z ⤳ x` is the prime of `z`:
`𝔭_z ⊆ 𝒪_{X,x}` is sent to `z` by `Spec 𝒪_{X,x} ⟶ X`. -/
theorem fromSpecStalk_under {x z : X} (h : z ⤳ x) :
    letI : Algebra (X.presheaf.stalk x) (X.presheaf.stalk z) :=
      (X.presheaf.stalkSpecializes h).hom.toAlgebra
    (X.fromSpecStalk x).base
      ⟨(maximalIdeal (X.presheaf.stalk z)).under (X.presheaf.stalk x), inferInstance⟩ = z := by
  have e := congrArg (fun g : Spec (X.presheaf.stalk z) ⟶ X => g.base (closedPoint _))
    (SpecMap_stalkSpecializes_fromSpecStalk h)
  simp only [Scheme.Hom.comp_base, fromSpecStalk_closedPoint] at e
  exact Eq.trans rfl e

/-- A generization of a point of `Spec 𝒪_{X,x}`: every prime of `𝒪_{X,x}` is a point of `X`
that specializes to `x`. -/
theorem fromSpecStalk_specializes {x : X} (q : PrimeSpectrum (X.presheaf.stalk x)) :
    (X.fromSpecStalk x).base q ⤳ x := by
  have : (X.fromSpecStalk x).base q ∈ Set.range (X.fromSpecStalk x).base := ⟨q, rfl⟩
  have h := (Scheme.range_fromSpecStalk (X := X) (x := x)).subset this
  exact h

/-- On a locally noetherian scheme, let `A` be closed in an open `U`. The generic point of an
irreducible component of the closure of `A` belongs to `A`, and it is the only point of `A` that
specializes to it. -/
theorem mem_of_isGenericPoint_irreducibleComponents_closure [IsLocallyNoetherian X]
    (U : X.Opens) {A : Set X} (hAU : A ⊆ U) (hA : closure A ∩ U ⊆ A)
    {S : Set ↥(closure A)} (hS : S ∈ irreducibleComponents ↥(closure A)) {s : X}
    (hs : IsGenericPoint s (Subtype.val '' S)) :
    s ∈ A ∧ ∀ z ∈ A, z ⤳ s → z = s := by
  have hSmax : ∀ z ∈ closure A, z ⤳ s → z = s := by
    intro z hz hzs
    have hle : S ≤ closure ({(⟨z, hz⟩ : ↥(closure A))} : Set ↥(closure A)) := by
      intro t ht
      have hts : s ⤳ t.1 := hs.specializes ⟨t, ht, rfl⟩
      exact specializes_iff_mem_closure.mp
        ((Topology.IsInducing.subtypeVal.specializes_iff).mp (hzs.trans hts))
    have hmem := hS.2 (isIrreducible_singleton.closure) hle (subset_closure rfl)
    exact hzs.antisymm (hs.specializes ⟨⟨z, hz⟩, hmem, rfl⟩) |>.eq
  have hscl : s ∈ closure A := by
    obtain ⟨t, _, hts⟩ := hs.mem
    exact hts ▸ t.2
  -- a point of `A` that specializes to `s`
  obtain ⟨a, haA, has⟩ : ∃ a ∈ A, a ⤳ s := by
    let Z : X.IdealSheafData := Scheme.IdealSheafData.vanishingIdeal (Closeds.closure A)
    have hrange : Set.range Z.subschemeι.base = closure A := by
      rw [Scheme.IdealSheafData.range_subschemeι, Scheme.IdealSheafData.coe_support_vanishingIdeal]
      rfl
    have : IsLocallyNoetherian Z.subscheme := LocallyOfFiniteType.isLocallyNoetherian Z.subschemeι
    obtain ⟨s', hs'⟩ : s ∈ Set.range Z.subschemeι.base := hrange ▸ hscl
    have hemb : Topology.IsClosedEmbedding Z.subschemeι.base := Z.subschemeι.isClosedEmbedding
    have hs'cl : s' ∈ closure ((Z.subschemeι ⁻¹ᵁ U : Z.subscheme.Opens) : Set Z.subscheme) := by
      rw [hemb.isInducing.closure_eq_preimage_closure_image, Set.mem_preimage, hs']
      refine closure_mono ?_ hscl
      intro a ha
      obtain ⟨a', rfl⟩ : a ∈ Set.range Z.subschemeι.base := hrange ▸ subset_closure ha
      exact ⟨a', hAU ha, rfl⟩
    obtain ⟨b, hbU, hbs⟩ := Stacks.PuncturedSpectrum.exists_mem_open_specializes_of_mem_closure
      Z.subscheme (Z.subschemeι ⁻¹ᵁ U) hs'cl
    refine ⟨Z.subschemeι.base b, hA ⟨hrange ▸ ⟨b, rfl⟩, hbU⟩, ?_⟩
    have := hbs.map Z.subschemeι.continuous
    rwa [hs'] at this
  have : a = s := hSmax a (subset_closure haA) has
  exact ⟨this ▸ haA, fun z hz => hSmax z (subset_closure hz)⟩

namespace Modules

variable (F : X.Modules) [F.IsQuasicoherent]

/-- A prime of `𝒪_{X,x}` is in the support of `F_x` exactly when the corresponding point of `X`
is in the support of `F`. -/
theorem mem_support_stalk_iff {x : X} (q : PrimeSpectrum (X.presheaf.stalk x)) :
    q ∈ Module.support (X.presheaf.stalk x) (F.presheaf.stalk x) ↔
      (X.fromSpecStalk x).base q ∈ SheafOfModules.supp F := by
  set z := (X.fromSpecStalk x).base q with hz
  have h : z ⤳ x := fromSpecStalk_specializes q
  let : Algebra (X.presheaf.stalk x) (X.presheaf.stalk z) :=
    (X.presheaf.stalkSpecializes h).hom.toAlgebra
  let := Stacks.ModuleStalkSpecialization.stalkSpecializesModule F h
  have hmod := Stacks.ModuleStalkSpecialization.isLocalizedModule_atPrime_stalkSpecializes F h
  have hq : q = ⟨(maximalIdeal (X.presheaf.stalk z)).under (X.presheaf.stalk x),
      inferInstance⟩ :=
    (X.fromSpecStalk x).isEmbedding.injective (by rw [fromSpecStalk_under h])
  refine Iff.trans ?_ (SheafOfModules.mem_supp_iff_nontrivial_stalk F z).symm
  rw [Module.mem_support_iff]
  have hprime : q.asIdeal = (maximalIdeal (X.presheaf.stalk z)).under (X.presheaf.stalk x) :=
    congrArg PrimeSpectrum.asIdeal hq
  have e : LocalizedModule q.asIdeal.primeCompl (F.presheaf.stalk x) ≃ₗ[X.presheaf.stalk x]
      F.presheaf.stalk z := by
    have : IsLocalizedModule q.asIdeal.primeCompl
        (Stacks.ModuleStalkSpecialization.stalkSpecializesₗ F h) := by
      have hc : q.asIdeal.primeCompl =
          ((maximalIdeal (X.presheaf.stalk z)).under (X.presheaf.stalk x)).primeCompl := by
        ext a
        exact not_congr (by rw [hprime])
      rw [hc]
      exact hmod
    exact IsLocalizedModule.iso q.asIdeal.primeCompl
      (Stacks.ModuleStalkSpecialization.stalkSpecializesₗ F h)
  exact e.toEquiv.nontrivial_congr

/-- The support of a quasi-coherent module is stable under specialization: a generization of a
point outside the support is outside the support. -/
theorem mem_supp_of_specializes {x z : X} (h : z ⤳ x) (hz : z ∈ SheafOfModules.supp F) :
    x ∈ SheafOfModules.supp F := by
  let : Algebra (X.presheaf.stalk x) (X.presheaf.stalk z) :=
    (X.presheaf.stalkSpecializes h).hom.toAlgebra
  have hq := (mem_support_stalk_iff F
    ⟨(maximalIdeal (X.presheaf.stalk z)).under (X.presheaf.stalk x), inferInstance⟩).mpr
    (by rwa [fromSpecStalk_under h])
  have hm : closedPoint (X.presheaf.stalk x) ∈
      Module.support (X.presheaf.stalk x) (F.presheaf.stalk x) :=
    Module.mem_support_mono (IsLocalRing.le_maximalIdeal (Ideal.IsPrime.ne_top inferInstance)) hq
  have := (mem_support_stalk_iff F _).mp hm
  rwa [fromSpecStalk_closedPoint] at this

/-- If `s ⤳ x` and `s` is in the support of `F`, then `codim({x}‾, {s}‾) ≤ dim F_x`: a chain of
points between `s` and `x` is a chain of primes in the support of `F_x`. -/
theorem topCodim_le_supportDim_stalk {s x : X} (hsx : s ⤳ x) (hs : s ∈ SheafOfModules.supp F) :
    (topCodim (closureSingleton x) (closureSingleton s) : WithBot ℕ∞) ≤
      Module.supportDim (X.presheaf.stalk x) (F.presheaf.stalk x) := by
  have hx := mem_supp_of_specializes F hsx hs
  have hnt : Nontrivial (F.presheaf.stalk x) :=
    (SheafOfModules.mem_supp_iff_nontrivial_stalk F x).mp hx
  obtain ⟨d, hd⟩ := WithBot.ne_bot_iff_exists.mp
    (Module.supportDim_ne_bot_of_nontrivial (R := X.presheaf.stalk x) (M := F.presheaf.stalk x))
  rw [← hd, WithBot.coe_le_coe]
  refine IrreducibleClosedsCodim.topCodim_le_iff.mpr fun p hph hpl => ?_
  -- the points of the chain, as primes of `𝒪_{X,x}`
  have hgen : ∀ i : Fin (p.length + 1), ∃ q : PrimeSpectrum (X.presheaf.stalk x),
      closureSingleton ((X.fromSpecStalk x).base q) = p i := by
    intro i
    obtain ⟨z, hz⟩ := QuasiSober.sober (p i).isIrreducible (p i).isClosed
    have hzi : closureSingleton z = p i := IrreducibleCloseds.ext (isGenericPoint_def.mp hz)
    have hzx : z ⤳ x := by
      refine closureSingleton_le_closureSingleton_iff_specializes.mp ?_
      rw [hzi, ← hph]
      exact p.monotone (Fin.zero_le _)
    obtain ⟨q, rfl⟩ : z ∈ Set.range (X.fromSpecStalk x).base := by
      rw [Scheme.range_fromSpecStalk]; exact hzx
    exact ⟨q, hzi⟩
  choose q hq using hgen
  have hemb : Topology.IsEmbedding (X.fromSpecStalk x).base := (X.fromSpecStalk x).isEmbedding
  have hsupp : ∀ i, q i ∈ Module.support (X.presheaf.stalk x) (F.presheaf.stalk x) := by
    intro i
    refine (mem_support_stalk_iff F (q i)).mpr (mem_supp_of_specializes F ?_ hs)
    refine closureSingleton_le_closureSingleton_iff_specializes.mp ?_
    rw [hq, ← hpl]
    exact p.monotone (Fin.le_last _)
  have hanti : StrictAnti q := by
    intro i j hij
    have hlt : closureSingleton ((X.fromSpecStalk x).base (q i)) <
        closureSingleton ((X.fromSpecStalk x).base (q j)) := by
      rw [hq, hq]; exact p.strictMono hij
    obtain ⟨hspec, hne⟩ := closureSingleton_lt_closureSingleton_iff_specializes.mp hlt
    exact lt_of_le_of_ne ((PrimeSpectrum.le_iff_specializes _ _).mpr
      (hemb.specializes_iff.mp hspec)) fun he => hne (congrArg _ he)
  let r : LTSeries (Module.support (X.presheaf.stalk x) (F.presheaf.stalk x)) :=
    LTSeries.mk p.length (fun i => ⟨q (Fin.rev i), hsupp _⟩)
      (fun i j hij => hanti (Fin.rev_lt_rev.mpr hij))
  have := Order.LTSeries.length_le_krullDim r
  change ((p.length : ℕ∞) : WithBot ℕ∞) ≤
    Module.supportDim (X.presheaf.stalk x) (F.presheaf.stalk x) at this
  rw [← hd] at this
  exact_mod_cast this

/-- If `s` is in the support of `F` and no other point of the support specializes to `s`, then
`dim F_s = 0`. -/
theorem supportDim_stalk_eq_zero {s : X} (hs : s ∈ SheafOfModules.supp F)
    (hmin : ∀ z ∈ SheafOfModules.supp F, z ⤳ s → z = s) :
    Module.supportDim (X.presheaf.stalk s) (F.presheaf.stalk s) = 0 := by
  have hnt : Nontrivial (F.presheaf.stalk s) :=
    (SheafOfModules.mem_supp_iff_nontrivial_stalk F s).mp hs
  have hsub : Subsingleton (Module.support (X.presheaf.stalk s) (F.presheaf.stalk s)) := by
    have key : ∀ q ∈ Module.support (X.presheaf.stalk s) (F.presheaf.stalk s),
        (X.fromSpecStalk s).base q = s := fun q hq =>
      hmin _ ((mem_support_stalk_iff F q).mp hq) (fromSpecStalk_specializes q)
    exact ⟨fun a b => Subtype.ext ((X.fromSpecStalk s).isEmbedding.injective
      ((key a.1 a.2).trans (key b.1 b.2).symm))⟩
  have hne : Nonempty (Module.support (X.presheaf.stalk s) (F.presheaf.stalk s)) :=
    Module.nonempty_support_of_nontrivial.to_subtype
  exact Order.krullDim_eq_zero

end Modules

end AlgebraicGeometry.Scheme
