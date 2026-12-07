/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeIII.SmoothLiftExistence
import SGA.SGA1.ExposeIII.ObstructionGroupFree
import StacksFrontier.AlgebraicGeometry.AffineBaseChangeIso.Reduction
import StacksFrontier.AlgebraicGeometry.AffineBaseChange.StructureSheaf
import StacksFrontier.AlgebraicGeometry.Morphisms.Differentials.BaseChange
import StacksFrontier.AlgebraicGeometry.FormalGeometry.FormalClosedSubschemeAlgebraization
import StacksFrontier.AlgebraicGeometry.ClosedImmersionCohomology.GlobalSheafCohomology

/-!
# The obstruction group `𝒢ₙ = 𝔤 ⊗ grⁿ⁺¹` of III.6.10

SGA 1 III.6.10: let `A` be a noetherian ring, `𝔪` a maximal ideal (SGA: an ideal),
`Sₙ = Spec(A/𝔪ⁿ⁺¹)`, `Xₙ` a smooth `Sₙ`-scheme and `X₀ = Xₙ ×_{Sₙ} S₀`. The obstruction to lifting
`Xₙ` to `Sₙ₊₁` lies in `H²(Xₙ, 𝒢ₙ)`, `𝒢ₙ = ℋom(Ω_{Xₙ/Sₙ}, fₙ^*𝒞_{Sₙ/Sₙ₊₁})` (III.6.7), and SGA
identifies `𝒢ₙ` with `𝔤 ⊗ grⁿ⁺¹`, `𝔤 = 𝔤_{X₀/S₀} = ℋom(Ω_{X₀/S₀}, 𝒪_{X₀})`; hence
`H²(X₀, 𝔤) = 0` implies `H²(Xₙ, 𝒢ₙ) = 0`.

* `liftBandModuleIsoPushforward`: for a cartesian square `X₀ ⟶ Xₙ` over `w : S₀ ⟶ Sₙ` (`w`
  affine) and a closed immersion `t : Sₙ ⟶ Sₙ₊₁` with `𝒞_{Sₙ/Sₙ₊₁} ≅ w_*(𝒪_{S₀}^d)`, the module
  `𝒢ₙ = liftBandModule fₙ t` is `j_* ℋom(Ω_{X₀/S₀}, 𝒪_{X₀}^d)` (affine base change, Stacks
  Tag 02KG; base change of `Ω`, Tag 01V0; `ℋom(M, j_* N) = j_* ℋom(j^*M, N)`);
* `sheafHEquiv_liftBandModule`: hence `Hⁱ(Xₙ, 𝒢ₙ) ≃ Hⁱ(X₀, 𝔤)^d` for `j` a closed immersion;
* `nonempty_conormalSheafIso_adicThickeningSucc`: `𝒞_{Sₙ/Sₙ₊₁} ≅ w_*(𝒪_{S₀}^d)`, `d` the
  dimension of `𝔪ⁿ⁺¹/𝔪ⁿ⁺²` over `A/𝔪` (`grⁿ⁺¹ ≅ (A/𝔪)^d`);
* `subsingleton_H_liftBandModule_of_adic`: `H²(X₀, 𝔤) = 0 ⇒ H²(Xₙ, 𝒢ₙ) = 0`.
-/

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open RingedSpaceModuleAdjunction

namespace SGA.SGA1.ExposeIII

open Stacks.Thickenings

attribute [local implicit_reducible]
  TopCat.Sheaf
  structureSheafRing
  SheafOfModules.toSheaf

attribute [local instance] HasFiniteBiproducts.of_hasFiniteProducts

/-! ### Free modules: base change and internal homs -/

section General

variable {X₀ Xn S₀ S : Scheme.{u}} {f₀ : X₀ ⟶ S₀} {fn : Xn ⟶ S} {j : X₀ ⟶ Xn} {w : S₀ ⟶ S}

attribute [local instance] preservesBinaryBiproducts_of_preservesBinaryCoproducts in
/-- The pullback of modules of the Stacks Project in Lean is additive (a left adjoint). -/
lemma additive_modulePullback_scheme {X Y : Scheme.{u}} (f : X ⟶ Y) :
    (modulePullback f.toLRSHom.toShHom).Additive :=
  haveI : (modulePullback f.toLRSHom.toShHom).IsLeftAdjoint :=
    ⟨_, ⟨modulePullbackPushforwardAdjunction _⟩⟩
  Functor.additive_of_preservesBinaryBiproducts _

/-- Affine base change (Stacks, Tag 02KG) for the structure sheaf. -/
lemma isIso_baseChangeNatTrans_app_unit (hj : IsPullback j f₀ fn w) [IsAffineHom w] :
    IsIso ((Stacks.AlgebraicGeometry.AffinePushforward.baseChangeNatTrans hj.flip.w).app
      (SheafOfModules.unit S₀.ringCatSheaf)) :=
  Stacks.AlgebraicGeometry.AffineBaseChangeIso.isIso_baseChangeNatTrans_of_isAffineHom
    hj.flip (SheafOfModules.unit S₀.ringCatSheaf)

/-- `fₙ^* w_* 𝒪_{S₀} ≅ j_* 𝒪_{X₀}` for a cartesian square with `w` affine. -/
noncomputable def pullbackPushforwardUnitIsoOfIsPullback (hj : IsPullback j f₀ fn w)
    [IsAffineHom w] :
    (Scheme.Modules.pullback fn).obj
        ((Scheme.Modules.pushforward w).obj (SheafOfModules.unit S₀.ringCatSheaf)) ≅
      (Scheme.Modules.pushforward j).obj (SheafOfModules.unit X₀.ringCatSheaf) :=
  haveI := isIso_baseChangeNatTrans_app_unit hj
  asIso ((Stacks.AlgebraicGeometry.AffinePushforward.baseChangeNatTrans hj.flip.w).app
      (SheafOfModules.unit S₀.ringCatSheaf)) ≪≫
    (Scheme.Modules.pushforward j).mapIso
      (Stacks.AlgebraicGeometry.AffineBaseChange.pullbackUnitIso f₀)

/-- `pullbackPushforwardUnitIsoOfIsPullback` for the functors of the Stacks Project in Lean. -/
noncomputable def modulePullbackPushforwardUnitIsoOfIsPullback (hj : IsPullback j f₀ fn w)
    [IsAffineHom w] :
    @Iso (SheafOfModules.{u} (structureSheafRing Xn.toSheafedSpace)) _
      ((modulePullback fn.toLRSHom.toShHom).obj ((modulePushforward w.toLRSHom.toShHom).obj
        (SheafOfModules.unit (structureSheafRing S₀.toSheafedSpace))))
      ((modulePushforward j.toLRSHom.toShHom).obj
        (SheafOfModules.unit (structureSheafRing X₀.toSheafedSpace))) :=
  (Scheme.Modules.modulePullbackIso fn).app _ ≪≫ pullbackPushforwardUnitIsoOfIsPullback hj

/-- `fₙ^* w_* (𝒪_{S₀}^d) ≅ j_* (𝒪_{X₀}^d)` for a cartesian square with `w` affine. -/
noncomputable def pullbackPushforwardFreeIso (hj : IsPullback j f₀ fn w) [IsAffineHom w]
    (d : ℕ) :
    (modulePullback fn.toLRSHom.toShHom).obj
        ((modulePushforward w.toLRSHom.toShHom).obj (freeStructureSheaf S₀ d)) ≅
      (modulePushforward j.toLRSHom.toShHom).obj (freeStructureSheaf X₀ d) :=
  haveI := additive_modulePullback_scheme fn
  (modulePullback fn.toLRSHom.toShHom).mapIso
      ((modulePushforward w.toLRSHom.toShHom).mapBiproduct
        (fun _ : Fin d ↦ SheafOfModules.unit (structureSheafRing S₀.toSheafedSpace))) ≪≫
    (modulePullback fn.toLRSHom.toShHom).mapBiproduct
      (fun _ : Fin d ↦ (modulePushforward w.toLRSHom.toShHom).obj
        (SheafOfModules.unit (structureSheafRing S₀.toSheafedSpace))) ≪≫
    biproduct.mapIso (fun _ ↦ modulePullbackPushforwardUnitIsoOfIsPullback hj) ≪≫
    ((modulePushforward j.toLRSHom.toShHom).mapBiproduct
      (fun _ : Fin d ↦ SheafOfModules.unit (structureSheafRing X₀.toSheafedSpace))).symm

variable {S' : Scheme.{u}} (t : S ⟶ S') [IsClosedImmersion t] {d : ℕ}

/-- `fₙ^*𝒞_{S/S'} ≅ j_*(𝒪_{X₀}^d)` when `𝒞_{S/S'} ≅ w_*(𝒪_{S₀}^d)`. -/
noncomputable def pullbackConormalModuleIsoPushforward (hj : IsPullback j f₀ fn w)
    [IsAffineHom w]
    (e : Stacks.Conormal.conormalSheaf t ≅
      (modulePushforward w.toLRSHom.toShHom).obj (freeStructureSheaf S₀ d)) :
    pullbackConormalModule fn t ≅
      (Scheme.Modules.pushforward j).obj (freeStructureSheaf X₀ d) :=
  (modulePullback fn.toLRSHom.toShHom).mapIso e ≪≫ pullbackPushforwardFreeIso hj d

/-- `j^* Ω_{Xₙ/S} ≅ Ω_{X₀/S₀}` for a cartesian square (Stacks, Tag 01V0). -/
noncomputable def pullbackRelativeDifferentialsIsoOfIsPullback (hj : IsPullback j f₀ fn w) :
    (Scheme.Modules.pullback j).obj (Scheme.Hom.relativeDifferentials fn) ≅
      Scheme.Hom.relativeDifferentials f₀ :=
  haveI := Scheme.Hom.isIso_relativeDifferentialsMap_of_isPullback j f₀ fn w hj
  asIso (Scheme.Hom.relativeDifferentialsMap j fn f₀ w hj.w)

/-- III.6.10, `𝒢ₙ` as a direct image: for a cartesian square `X₀ ⟶ Xₙ`, `X₀ ⟶ S₀`, `Xₙ ⟶ S`,
`w : S₀ ⟶ S` with `w` affine, and `𝒞_{S/S'} ≅ w_*(𝒪_{S₀}^d)`, the module
`𝒢 = ℋom(Ω_{Xₙ/S}, fₙ^*𝒞_{S/S'})` is `j_* ℋom(Ω_{X₀/S₀}, 𝒪_{X₀}^d)`. -/
noncomputable def liftBandModuleIsoPushforward (hj : IsPullback j f₀ fn w) [IsAffineHom w]
    (e : Stacks.Conormal.conormalSheaf t ≅
      (modulePushforward w.toLRSHom.toShHom).obj (freeStructureSheaf S₀ d)) :
    liftBandModule fn t ≅ (Scheme.Modules.pushforward j).obj
      (Stacks.AlgebraicGeometry.InternalHomModules.sheafHomModules
        (Scheme.Hom.relativeDifferentials f₀) (freeStructureSheaf X₀ d)) :=
  AlgebraicGeometry.SheafHom.objIsoOfIsoRight (pullbackConormalModuleIsoPushforward t hj e)
      (Stacks.SheafOfModules.canonicalSheafHom _ _)
      (Stacks.SheafOfModules.canonicalSheafHom _ _) ≪≫
    AlgebraicGeometry.SheafHom.objIsoPushforward j (Scheme.Hom.relativeDifferentials fn)
      (freeStructureSheaf X₀ d) (Stacks.SheafOfModules.canonicalSheafHom _ _)
      (Stacks.SheafOfModules.canonicalSheafHom _ _) ≪≫
    (Scheme.Modules.pushforward j).mapIso
      (AlgebraicGeometry.SheafHom.objIsoOfIsoLeft
        (pullbackRelativeDifferentialsIsoOfIsPullback hj)
        (Stacks.SheafOfModules.canonicalSheafHom _ _)
        (Stacks.SheafOfModules.canonicalSheafHom _ _))

/-- The module `𝔤 = ℋom(Ω_{X₀/S₀}, 𝒪_{X₀})` (Stacks' `sheafHomModules`), in the spelling of
`freeStructureSheaf`. -/
noncomputable def relativeTangentModule (f₀ : X₀ ⟶ S₀) :
    SheafOfModules.{u} (structureSheafRing X₀.toSheafedSpace) :=
  Stacks.AlgebraicGeometry.InternalHomModules.sheafHomModules
    (Scheme.Hom.relativeDifferentials f₀) (SheafOfModules.unit X₀.ringCatSheaf)

/-- `ℋom(Ω_{X₀/S₀}, 𝒪_{X₀}^d) ≅ 𝔤^d`. -/
noncomputable def sheafHomModulesFreeIsoBiproduct (f₀ : X₀ ⟶ S₀) (d : ℕ) :
    @Iso (SheafOfModules.{u} (structureSheafRing X₀.toSheafedSpace)) _
      (Stacks.AlgebraicGeometry.InternalHomModules.sheafHomModules
        (Scheme.Hom.relativeDifferentials f₀) (freeStructureSheaf X₀ d))
      (⨁ fun _ : Fin d ↦ relativeTangentModule f₀) :=
  AlgebraicGeometry.SheafHom.objIsoBiproduct (Stacks.SheafOfModules.canonicalSheafHom _ _)
    (Stacks.SheafOfModules.canonicalSheafHom _ _)

/-- III.6.10, `Hⁱ(Xₙ, 𝒢ₙ) = Hⁱ(X₀, 𝔤) ⊗ grⁿ⁺¹`: with the notation of
`liftBandModuleIsoPushforward` and `j` a closed immersion, `Hⁱ(Xₙ, 𝒢) ≃ Hⁱ(X₀, 𝔤)^d`, where
`𝔤 = ℋom(Ω_{X₀/S₀}, 𝒪_{X₀})` (a bijection; the additive structures are not compared). -/
noncomputable def sheafHEquiv_liftBandModule (hj : IsPullback j f₀ fn w) [IsAffineHom w]
    [IsClosedImmersion j]
    (e : Stacks.Conormal.conormalSheaf t ≅
      (modulePushforward w.toLRSHom.toShHom).obj (freeStructureSheaf S₀ d)) (n : ℕ) :
    (liftBandModule fn t).H n ≃ (Fin d → Scheme.Modules.H (relativeTangentModule f₀) n) :=
  (Scheme.Modules.H.addEquivSheafH _ n).toEquiv.trans <|
  (Stacks.Thickenings.cohomologyEquivOfIso
    ((SheafOfModules.toSheaf Xn.ringCatSheaf).mapIso
      (liftBandModuleIsoPushforward t hj e)) n).toEquiv.trans <|
  (Stacks.Cohomology.ClosedImmersion.sheafHAddEquivPushforward j _ n).toEquiv.symm.trans <|
  (Stacks.Thickenings.cohomologyEquivOfIso
    ((SheafOfModules.toSheaf (structureSheafRing X₀.toSheafedSpace)).mapIso
        (sheafHomModulesFreeIsoBiproduct f₀ d) ≪≫
      (SheafOfModules.toSheaf (structureSheafRing X₀.toSheafedSpace)).mapBiproduct
        (fun _ : Fin d ↦ relativeTangentModule f₀)) n).toEquiv.trans <|
  (sheafHBiproductAddEquiv _ d n).toEquiv.trans <|
  Equiv.piCongrRight (fun _ ↦ (Scheme.Modules.H.addEquivSheafH _ n).toEquiv.symm)

end General

/-! ### The conormal sheaf of `Sₙ ⊆ Sₙ₊₁` -/

section Adic

open Module in
/-- An ideal `J ⊆ 𝔪` of a noetherian ring with `𝔪 J = 0`, `𝔪` maximal, has a basis over `R/𝔪`:
elements `a₁, …, a_d` of `J` generating it and linearly independent modulo `𝔪`. -/
lemma exists_basis_of_mul_mem_eq_zero {R : Type u} [CommRing R] [IsNoetherianRing R]
    (𝔪 J : Ideal R) [𝔪.IsMaximal] (hJ : J ≤ 𝔪) (h𝔪J : ∀ r ∈ 𝔪, ∀ s ∈ J, r * s = 0) :
    ∃ (d : ℕ) (a : Fin d → R), (∀ j, a j ∈ 𝔪) ∧ (∀ j, ∀ r ∈ 𝔪, r * a j = 0) ∧
      (∀ c : Fin d → R, ∑ j, c j * a j = 0 → ∀ j, c j ∈ 𝔪) ∧ Ideal.span (Set.range a) = J := by
  have htors : IsTorsionBySet R J (𝔪 : Set R) := fun x r ↦ Subtype.ext (h𝔪J r r.2 x x.2)
  let : Module (R ⧸ 𝔪) J := htors.module
  have : IsScalarTower R (R ⧸ 𝔪) J := htors.isScalarTower
  let : Field (R ⧸ 𝔪) := Ideal.Quotient.field 𝔪
  have : Module.Finite R J := Module.IsNoetherian.finite R J
  have : Module.Finite (R ⧸ 𝔪) J := Module.Finite.of_restrictScalars_finite R (R ⧸ 𝔪) J
  let b := Module.finBasis (R ⧸ 𝔪) J
  have hsmul : ∀ (c : R) (x : J), ((Ideal.Quotient.mk 𝔪 c • x : J) : R) = c * x := fun _ _ ↦ rfl
  refine ⟨_, fun j ↦ (b j : R), fun j ↦ hJ (b j).2, fun j r hr ↦ h𝔪J r hr _ (b j).2, ?_, ?_⟩
  · intro c hc j
    have h : ∑ i, Ideal.Quotient.mk 𝔪 (c i) • b i = 0 := by
      apply Subtype.ext
      rw [Submodule.coe_sum]
      simpa only [hsmul, Submodule.coe_zero] using hc
    exact Ideal.Quotient.eq_zero_iff_mem.mp
      ((Fintype.linearIndependent_iff.mp b.linearIndependent) _ h j)
  · refine le_antisymm ((Ideal.span_le).mpr ?_) fun x hx ↦ ?_
    · rintro _ ⟨j, rfl⟩
      exact (b j).2
    · have hx' : ∑ i, ((b.repr ⟨x, hx⟩ i • b i : J) : R) = x := by
        rw [← Submodule.coe_sum, b.sum_repr]
      rw [← hx']
      refine Ideal.sum_mem _ fun j _ ↦ ?_
      obtain ⟨c, hc⟩ := Ideal.Quotient.mk_surjective (b.repr ⟨x, hx⟩ j)
      rw [← hc, hsmul]
      exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨j, rfl⟩)

variable (A : Type u) [CommRing A] (𝔪 : Ideal A) (n : ℕ)

/-- III.6.10, `grⁿ⁺¹ = 𝔪ⁿ⁺¹/𝔪ⁿ⁺² ≅ (A/𝔪)^d`: for `A` noetherian and `𝔪` maximal, the conormal
sheaf of `Sₙ = Spec(A/𝔪ⁿ⁺¹) ⊆ Sₙ₊₁` is `w_*(𝒪_{S₀}^d)`, `w : S₀ ⟶ Sₙ` the closed immersion. -/
theorem nonempty_conormalSheafIso_adicThickeningSucc [IsNoetherianRing A] [𝔪.IsMaximal] :
    ∃ d : ℕ, Nonempty (Stacks.Conormal.conormalSheaf (adicThickeningSucc A 𝔪 n) ≅
      (modulePushforward (Spec.map (CommRingCat.ofHom (Ideal.Quotient.factorPow 𝔪
        (Nat.succ_le_succ (Nat.zero_le n))))).toLRSHom.toShHom).obj
        (freeStructureSheaf (adicThickening A 𝔪 0) d)) := by
  let ψt : A ⧸ 𝔪 ^ (n + 1 + 1) →+* A ⧸ 𝔪 ^ (n + 1) :=
    Ideal.Quotient.factorPow 𝔪 (Nat.le_succ (n + 1))
  let ψw : A ⧸ 𝔪 ^ (n + 1) →+* A ⧸ 𝔪 ^ (0 + 1) :=
    Ideal.Quotient.factorPow 𝔪 (Nat.succ_le_succ (Nat.zero_le n))
  have hsurjt : Function.Surjective ψt := Ideal.Quotient.factor_surjective _
  have hsurjw : Function.Surjective ψw := Ideal.Quotient.factor_surjective _
  have hsurj0 : Function.Surjective (ψw.comp ψt) := hsurjw.comp hsurjt
  have hmem0 : ∀ x : A, Ideal.Quotient.mk _ x ∈ RingHom.ker (ψw.comp ψt) ↔ x ∈ 𝔪 ^ (0 + 1) :=
    fun x ↦ (RingHom.mem_ker).trans Ideal.Quotient.eq_zero_iff_mem
  have hmemt : ∀ x : A, Ideal.Quotient.mk _ x ∈ RingHom.ker ψt ↔ x ∈ 𝔪 ^ (n + 1) :=
    fun x ↦ (RingHom.mem_ker).trans Ideal.Quotient.eq_zero_iff_mem
  have : (𝔪 ^ (0 + 1)).IsMaximal := by rw [zero_add, pow_one]; infer_instance
  let : Field (A ⧸ 𝔪 ^ (0 + 1)) := Ideal.Quotient.field _
  have : (RingHom.ker (ψw.comp ψt)).IsMaximal := RingHom.ker_isMaximal_of_surjective _ hsurj0
  have hJ : RingHom.ker ψt ≤ RingHom.ker (ψw.comp ψt) := fun x hx ↦ by
    rw [RingHom.mem_ker] at hx ⊢
    rw [RingHom.comp_apply, hx, map_zero]
  have h𝔪J : ∀ r ∈ RingHom.ker (ψw.comp ψt), ∀ s ∈ RingHom.ker ψt, r * s = 0 := by
    intro r hr s hs
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective r
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective s
    rw [hmem0] at hr
    rw [hmemt] at hs
    rw [← map_mul, Ideal.Quotient.eq_zero_iff_mem]
    have hxy := Ideal.mul_mem_mul hr hs
    rw [← pow_add] at hxy
    exact Ideal.pow_le_pow_right (by omega) hxy
  obtain ⟨d, a, ha𝔪, ha0, hind, hspan⟩ :=
    exists_basis_of_mul_mem_eq_zero _ _ hJ h𝔪J
  have : IsClosedImmersion (Spec.map (CommRingCat.ofHom ψw)) :=
    IsClosedImmersion.spec_of_surjective _ hsurjw
  have hcomp : Spec.map (CommRingCat.ofHom ψw) ≫ adicThickeningSucc A 𝔪 n =
      Spec.map (CommRingCat.ofHom (ψw.comp ψt)) := by
    rw [CommRingCat.ofHom_comp, Spec.map_comp]
    rfl
  have hv₀ : (Spec.map (CommRingCat.ofHom ψw) ≫ adicThickeningSucc A 𝔪 n).ker =
      idealSheafOfBase (𝟙 (adicThickening A 𝔪 (n + 1))) (RingHom.ker (ψw.comp ψt)) :=
    ker_eq_idealSheafOfBase_of_isPullback (𝟙 _) hsurj0
      (by rw [hcomp]; exact IsPullback.of_id_snd)
  have hi : (adicThickeningSucc A 𝔪 n).ker =
      idealSheafOfBase (𝟙 (adicThickening A 𝔪 (n + 1))) (Ideal.span (Set.range a)) := by
    rw [hspan]
    exact ker_eq_idealSheafOfBase_of_isPullback (𝟙 _) (ψ := ψt) hsurjt IsPullback.of_id_snd
  exact ⟨d, nonempty_conormalSheafIso_of_flat (R := A ⧸ 𝔪 ^ (n + 1 + 1)) (𝟙 _) _ hv₀ a ha𝔪 ha0
    hind (adicThickeningSucc A 𝔪 n) hi (Spec.map (CommRingCat.ofHom ψw)) rfl⟩

/-- III.6.10, the vanishing of the obstruction groups: let `A` be a noetherian ring, `𝔪` a
maximal ideal, `Sₙ = Spec(A/𝔪ⁿ⁺¹)`, `fₙ : Xₙ ⟶ Sₙ` and `X₀ = Xₙ ×_{Sₙ} S₀` (the cartesian square
`hj`). If `H²(X₀, 𝔤) = 0`, `𝔤 = ℋom(Ω_{X₀/S₀}, 𝒪_{X₀})`, then `H²(Xₙ, 𝒢ₙ) = 0` for
`𝒢ₙ = ℋom(Ω_{Xₙ/Sₙ}, fₙ^*𝒞_{Sₙ/Sₙ₊₁})` (`liftBandModule`): SGA's `𝒢ₙ = 𝔤 ⊗ grⁿ⁺¹`, with
`grⁿ⁺¹ ≅ (A/𝔪)^d`.

Differences from SGA: `𝔪` is maximal (SGA: any ideal, with `grⁿ⁺¹` locally free over `S₀`);
`Xₙ` need not be smooth (SGA's `𝔤 = 𝔤_{X₀/S₀}` is the same module). -/
theorem subsingleton_H_liftBandModule_of_adic [IsNoetherianRing A] [𝔪.IsMaximal]
    {X₀ Xn : Scheme.{u}} (f₀ : X₀ ⟶ adicThickening A 𝔪 0) (fn : Xn ⟶ adicThickening A 𝔪 n)
    (j : X₀ ⟶ Xn)
    (hj : IsPullback j f₀ fn
      (Spec.map (CommRingCat.ofHom
        (Ideal.Quotient.factorPow 𝔪 (Nat.succ_le_succ (Nat.zero_le n))))))
    (h𝔤 : Subsingleton ((Stacks.AlgebraicGeometry.InternalHomModules.sheafHomModules
      (Scheme.Hom.relativeDifferentials f₀) (SheafOfModules.unit X₀.ringCatSheaf)).H 2)) :
    Subsingleton ((liftBandModule fn (adicThickeningSucc A 𝔪 n)).H 2) := by
  obtain ⟨d, ⟨e⟩⟩ := nonempty_conormalSheafIso_adicThickeningSucc A 𝔪 n
  have hsurj : Function.Surjective (Ideal.Quotient.factorPow 𝔪 (Nat.succ_le_succ (Nat.zero_le n)) :
      A ⧸ 𝔪 ^ (n + 1) →+* A ⧸ 𝔪 ^ (0 + 1)) := Ideal.Quotient.factor_surjective _
  have : IsClosedImmersion (Spec.map (CommRingCat.ofHom
      (Ideal.Quotient.factorPow 𝔪 (Nat.succ_le_succ (Nat.zero_le n))))) :=
    IsClosedImmersion.spec_of_surjective _ hsurj
  have : IsClosedImmersion j := MorphismProperty.of_isPullback hj.flip inferInstance
  have : Subsingleton (Scheme.Modules.H (relativeTangentModule f₀) 2) := h𝔤
  exact (sheafHEquiv_liftBandModule (adicThickeningSucc A 𝔪 n) hj e 2).subsingleton

end Adic

end SGA.SGA1.ExposeIII
