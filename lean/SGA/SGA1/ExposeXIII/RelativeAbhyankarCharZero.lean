/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeII.RelativeDimension
import SGA.SGA1.ExposeXIII.RelativeAbhyankarField

/-!
# SGA 1, Exposé XIII, 5.5 over a regular base of characteristic zero

This file proves XIII.5.5 (existence part, `RelativeAbhyankarStatement`) over a locally
noetherian base `S` whose local rings are regular and whose residue fields have characteristic
`0` (`relativeAbhyankarOver_of_isRegular_of_charZero`), e.g. `S = Spec ℚ[t]` or `Spec ℂ⟦t⟧`.

Then `X` is regular at the points of `Y = Supp D` (II.3.1, smooth over a regular base) and the
`fᵢ`, `i ∈ I(x)`, are part of a regular system of parameters of `𝒪_{X,x}`, since
`𝒪_{X,x}/(fᵢ) = 𝒪_{V(f_I),x}` is regular of dimension `dim 𝒪_{X,x} - |I(x)|` (II, formula (3.1)
for the smooth `S`-schemes `X` and `V(f_I)` near `x`). The same holds in
`A = 𝒪^{sh}_{X,x̄}`, which is a `ℚ`-algebra. In residue characteristic `0` every étale covering
is tamely ramified, so the tameness hypothesis of XIII.5.5 is not needed, and XIII.5.5 is the
absolute lemma XIII.5.2 for `A` in equal characteristic
(`relativeAbhyankar_of_isTamelyRamifiedAlong`).

* `isRegularLocalRing_stalk_and_ringKrullDim_of_smooth_of_isRegular`,
  `isPartOfRegularSystemOfParameters_germ_of_isStrictNormalCrossings_of_isRegular`: XIII.5.4
  over a regular base.
* `isTamelyRamifiedAlong_of_charZero`: XIII.2.3 c) holds automatically in residue
  characteristic `0`.
* `relativeAbhyankarOver_of_isRegular_of_charZero`.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry IsLocalRing
open scoped TensorProduct

set_option backward.isDefEq.respectTransparency false

namespace SGA.SGA1.ExposeXIII

section Scheme

variable {X S : Scheme.{u}} [IsLocallyNoetherian S]

/-- II.3.1 and II, formula (3.1), near a point: if `X` is smooth of relative dimension `n` over
`S` near `x` and `S` is locally noetherian with regular local rings, then `𝒪_{X,x}` is regular
and `dim 𝒪_{X,x} + trdeg κ(x)/κ(s) = dim 𝒪_{S,s} + n`, `s = p(x)`. -/
lemma isRegularLocalRing_stalk_and_ringKrullDim_of_smooth_of_isRegular
    (hS : ∀ s : S, IsRegularLocalRing (S.presheaf.stalk s)) (p : X ⟶ S) {n : ℕ} {x : X}
    (h : IsSmoothOfRelativeDimensionAt p n x) :
    IsRegularLocalRing (X.presheaf.stalk x) ∧
      ringKrullDim (X.presheaf.stalk x) + (p.residueFieldTrdeg x).toENat =
        ringKrullDim (S.presheaf.stalk (p x)) + n := by
  obtain ⟨V, hxV, hV⟩ := h
  have : Smooth (V.ι ≫ p) := SmoothOfRelativeDimension.smooth n _
  let e : X.presheaf.stalk x ≃+* (V : Scheme.{u}).presheaf.stalk ⟨x, hxV⟩ :=
    (V.stalkIso ⟨x, hxV⟩).symm.commRingCatIsoToRingEquiv
  have hreg := SGA.SGA1.ExposeII.isRegularLocalRing_stalk_of_smooth (V.ι ≫ p) hS ⟨x, hxV⟩
  refine ⟨IsRegularLocalRing.of_ringEquiv e.symm, ?_⟩
  have hdim := SGA.SGA1.ExposeII.ringKrullDim_stalk_add_residueFieldTrdeg_eq_of_smooth
    (V.ι ≫ p) n ⟨x, hxV⟩
  rw [Scheme.Hom.residueFieldTrdeg_comp, Scheme.Hom.residueFieldTrdeg_eq_zero_of_surjective V.ι _
      (Scheme.Hom.residueFieldMap_surjective _ _), add_zero,
    ← ringKrullDim_eq_of_ringEquiv e] at hdim
  exact hdim

/-- XIII.5.4 over a regular base: let `Z` be a closed subscheme of `X`, `v` a point of `Z` with
image `x` in `X`, such that `𝒪_{Z,v} = 𝒪_{X,x}/(gᵢ)` for global functions `gᵢ` (`i ∈ κ`). If `S`
is locally noetherian with regular local rings, `X` is smooth of relative dimension `n` over `S`
near `x` and `Z` is smooth of relative dimension `m` near `v`, with `m + |κ| = n`, then `𝒪_{X,x}`
is regular and the germs of the `gᵢ` are part of a regular system of parameters. -/
theorem isPartOfRegularSystemOfParameters_germ_of_smooth_of_isRegular
    (hS : ∀ s : S, IsRegularLocalRing (S.presheaf.stalk s)) (p : X ⟶ S) {κ : Type*} [Finite κ]
    (g : κ → Γ(X, ⊤)) (Z : X.IdealSheafData) (v : Z.subscheme)
    (hker : RingHom.ker (Z.subschemeι.stalkMap v).hom =
      Ideal.span (Set.range fun i ↦ X.presheaf.germ ⊤ (Z.subschemeι v) trivial (g i)))
    {n m : ℕ} (hX : IsSmoothOfRelativeDimensionAt p n (Z.subschemeι v))
    (hZ : IsSmoothOfRelativeDimensionAt (Z.subschemeι ≫ p) m v) (hnm : m + Nat.card κ = n) :
    IsRegularLocalRing (X.presheaf.stalk (Z.subschemeι v)) ∧
      IsPartOfRegularSystemOfParameters
        fun i ↦ X.presheaf.germ ⊤ (Z.subschemeι v) trivial (g i) := by
  obtain ⟨hregX, hdimX⟩ := isRegularLocalRing_stalk_and_ringKrullDim_of_smooth_of_isRegular hS p hX
  obtain ⟨hregZ, hdimZ⟩ := isRegularLocalRing_stalk_and_ringKrullDim_of_smooth_of_isRegular hS _ hZ
  rw [Scheme.Hom.residueFieldTrdeg_comp, Scheme.Hom.residueFieldTrdeg_eq_zero_of_surjective
    Z.subschemeι _ (Scheme.Hom.residueFieldMap_surjective _ _), add_zero] at hdimZ
  -- `𝒪_{X,x}/(gᵢ) ≅ 𝒪_{Z,v}`
  let e : X.presheaf.stalk (Z.subschemeι v) ⧸
      Ideal.span (Set.range fun i ↦ X.presheaf.germ ⊤ (Z.subschemeι v) trivial (g i)) ≃+*
        Z.subscheme.presheaf.stalk v :=
    (Ideal.quotEquivOfEq hker.symm).trans
      (RingHom.quotientKerEquivOfSurjective (Z.subschemeι.stalkMap_surjective v))
  have : IsRegularLocalRing (X.presheaf.stalk (Z.subschemeι v) ⧸
      Ideal.span (Set.range fun i ↦ X.presheaf.germ ⊤ (Z.subschemeι v) trivial (g i))) :=
    IsRegularLocalRing.of_ringEquiv e.symm
  refine ⟨hregX, IsPartOfRegularSystemOfParameters.of_isRegularLocalRing_quotient _ ?_⟩
  -- the dimension of `𝒪_{S,s}` is finite
  have hS' := hS (p (Z.subschemeι v))
  set d := Submodule.spanFinrank (maximalIdeal (S.presheaf.stalk (p (Z.subschemeι v))))
  have hd : ringKrullDim (S.presheaf.stalk (p (Z.subschemeι v))) = d :=
    IsRegularLocalRing.spanFinrank_maximalIdeal.symm
  have hdimZ' : ringKrullDim (Z.subscheme.presheaf.stalk v) +
      ((p.residueFieldTrdeg (Z.subschemeι v)).toENat) = ((d + m : ℕ) : WithBot ℕ∞) := by
    rw [hdimZ]
    change ringKrullDim (S.presheaf.stalk (p (Z.subschemeι v))) + _ = _
    rw [hd]
    push_cast
    rfl
  rw [hd] at hdimX
  have hdimX' : ringKrullDim (X.presheaf.stalk (Z.subschemeι v)) +
      ((p.residueFieldTrdeg (Z.subschemeι v)).toENat) = ((d + n : ℕ) : WithBot ℕ∞) := by
    rw [hdimX]
    push_cast
    rfl
  obtain ⟨a, c, ha, hc, hac⟩ := exists_nat_of_ringKrullDim_add_eq hdimX'
  obtain ⟨b, c', hb, hc', hbc⟩ := exists_nat_of_ringKrullDim_add_eq hdimZ'
  have hcc : c = c' := by rw [← ENat.natCast_inj, ← hc, ← hc']
  subst hcc
  rw [ringKrullDim_eq_of_ringEquiv e, hb, ha]
  have : b + Nat.card κ = a := by omega
  rw [← this]
  push_cast
  rfl

/-- XIII.5.4 over a regular base: if `D = Σ div fᵢ` has strictly normal crossings relative to a
locally noetherian `S` with regular local rings, then at every point `x` of `Supp D` the local
ring `𝒪_{X,x}` is regular and the germs of the `fᵢ`, `i ∈ I(x)`, are part of a regular system of
parameters. -/
theorem isPartOfRegularSystemOfParameters_germ_of_isStrictNormalCrossings_of_isRegular
    (hS : ∀ s : S, IsRegularLocalRing (S.presheaf.stalk s)) (p : X ⟶ S) {ι : Type*} [Finite ι]
    (f : ι → Γ(X, ⊤)) (hf : IsStrictNormalCrossings p f) (x : X)
    (hx : x ∈ ⋃ i, X.zeroLocus {f i}) :
    IsRegularLocalRing (X.presheaf.stalk x) ∧
      IsPartOfRegularSystemOfParameters
        fun i : {i | x ∈ X.zeroLocus {f i}} ↦ X.presheaf.germ ⊤ x trivial (f i) := by
  obtain ⟨n, m, hX, hnm, v, hv, hZ⟩ := hf x hx
  have hker : RingHom.ker
      ((zeroSubscheme f {i | x ∈ X.zeroLocus {f i}}).subschemeι.stalkMap v).hom =
      Ideal.span (Set.range fun i : {i | x ∈ X.zeroLocus {f i}} ↦ X.presheaf.germ ⊤
        ((zeroSubscheme f {i | x ∈ X.zeroLocus {f i}}).subschemeι v) trivial (f i)) := by
    have := Scheme.IdealSheafData.ker_stalkMap_subschemeι_ofIdealTop
      (Ideal.span (f '' {i | x ∈ X.zeroLocus {f i}})) v
    refine this.trans ?_
    rw [Ideal.map_span, Set.image_image]
    exact congrArg Ideal.span (Set.image_eq_range _ _)
  have hX' : IsSmoothOfRelativeDimensionAt p n
      ((zeroSubscheme f {i | x ∈ X.zeroLocus {f i}}).subschemeι v) := by
    rw [hv]
    exact hX
  have h := isPartOfRegularSystemOfParameters_germ_of_smooth_of_isRegular hS p
    (fun i : {i | x ∈ X.zeroLocus {f i}} ↦ f i) _ v hker hX' hZ hnm
  rw [hv] at h
  exact h

end Scheme

section Ring

/-- In a local ring whose residue field has characteristic `0`, every positive integer is a
unit. -/
lemma isUnit_natCast_of_charZero {A : Type*} [CommRing A] [IsLocalRing A]
    [CharZero (ResidueField A)] {n : ℕ} (hn : n ≠ 0) : IsUnit (n : A) := by
  rw [← residue_ne_zero_iff_isUnit, map_natCast]
  exact Nat.cast_ne_zero.mpr hn

/-- XIII.2.3 c) in residue characteristic `0`: let `A` be a regular local ring whose residue field
has characteristic `0`, `aᵢ` part of a regular system of parameters, `Aₕ = A[1/∏ aᵢ]` and `B` an
étale `Aₕ`-algebra. Then `B` is tamely ramified along `Σ div aᵢ`: the local rings `A_(aᵢ)` are
discrete valuation rings with residue fields of characteristic `0`, over which every finite étale
algebra is tamely ramified (`isTameAlgebra_of_ringChar_eq_zero`). -/
theorem isTamelyRamifiedAlong_of_charZero (A : Type u) [CommRing A] [IsRegularLocalRing A]
    [CharZero (ResidueField A)] {I : Type} [Fintype I] (a : I → A)
    (ha : IsPartOfRegularSystemOfParameters a) (Aₕ : Type u) [CommRing Aₕ] [Algebra A Aₕ]
    [IsLocalization.Away (∏ i, a i) Aₕ] (B : Type u) [CommRing B] [Algebra A B] [Algebra Aₕ B]
    [IsScalarTower A Aₕ B] [Module.Finite Aₕ B] [Algebra.Etale Aₕ B] :
    IsTamelyRamifiedAlong a B := by
  classical
  intro j Q _ hQ
  obtain ⟨hp, _⟩ := ha.isDiscreteValuationRing_localization j
  set p := Ideal.span {a j}
  let R := Localization.AtPrime p
  -- the field of fractions `K = Frac A` as an `R`-algebra and as an `Aₕ`-algebra
  have hK (t : p.primeCompl) : IsUnit (algebraMap A (FractionRing A) t) :=
    isUnit_iff_ne_zero.mpr ((map_ne_zero_iff _ (IsFractionRing.injective A _)).mpr
      fun h ↦ t.2 (h ▸ zero_mem p))
  let _ : Algebra R (FractionRing A) := (IsLocalization.lift (M := p.primeCompl) hK).toAlgebra
  have _ : IsScalarTower A R (FractionRing A) :=
    .of_algebraMap_eq fun x ↦ (IsLocalization.lift_eq hK x).symm
  have _ : IsFractionRing R (FractionRing A) :=
    IsFractionRing.isFractionRing_of_isDomain_of_isLocalization p.primeCompl _ _
  have hπK : IsUnit (algebraMap A (FractionRing A) (∏ i, a i)) := isUnit_iff_ne_zero.mpr
    ((map_ne_zero_iff _ (IsFractionRing.injective A _)).mpr
      (Finset.prod_ne_zero_iff.mpr fun i _ ↦ ha.ne_zero i))
  let _ : Algebra Aₕ (FractionRing A) := (IsLocalization.Away.lift _ hπK).toAlgebra
  have : IsScalarTower A Aₕ (FractionRing A) :=
    .of_algebraMap_eq fun x ↦ (IsLocalization.Away.lift_eq _ hπK x).symm
  -- `L = Frac A ⊗_A B` is finite étale over `Frac A`
  let eE : FractionRing A ⊗[Aₕ] B ≃ₐ[FractionRing A] FractionRing A ⊗[A] B :=
    AlgEquiv.ofRingEquiv (f := (IsLocalization.algebraTensorEquiv (Submonoid.powers (∏ i, a i))
      Aₕ (FractionRing A) B).toRingEquiv) fun _ ↦ rfl
  have : Algebra.Etale (FractionRing A) (FractionRing A ⊗[A] B) := Algebra.Etale.of_equiv eE
  have : Module.Finite (FractionRing A) (FractionRing A ⊗[A] B) :=
    Module.Finite.equiv eE.toLinearEquiv
  -- the residue field of `R = A_p` has characteristic `0`
  have hchar : ringChar (ResidueField R) = 0 := by
    have : CharZero (ResidueField R) := charZero_of_inj_zero fun n hn ↦ by
      by_contra hn0
      have hu : IsUnit (residue R (algebraMap A R (n : A))) :=
        ((isUnit_natCast_of_charZero hn0).map _).map _
      rw [map_natCast, map_natCast, hn] at hu
      exact not_isUnit_zero hu
    exact ringChar.eq_zero
  have hT : IsTameAlgebra R (K := FractionRing A) (FractionRing A ⊗[A] B) :=
    isTameAlgebra_of_ringChar_eq_zero R hchar _
  exact isTamelyRamifiedAt_of_isTameAlgebra p R (FractionRing A) (FractionRing A ⊗[A] B) hT B
    AlgEquiv.refl Q hQ

end Ring

section Main

open ExposeV

set_option backward.isDefEq.respectTransparency false in
/-- XIII.5.5 at a geometric point, in residue characteristic `0`: if `A = 𝒪^{sh}_{X,x̄}` is a
regular local ring whose residue field has characteristic `0` and the `fᵢ`, `i ∈ I(x)`, are part
of a regular system of parameters, every étale covering `V₁` of `U₁` extends to an étale covering
of `X'₁ = Spec A[Tᵢ]/(Tᵢ^{nᵢ} - fᵢ)` for suitable `nᵢ ≠ 0` (no tameness hypothesis is needed). -/
theorem relativeAbhyankar_of_charZero {X : Scheme.{u}} {Ω : Type u} [Field Ω] {ι : Type}
    [Finite ι] (f : ι → Γ(X, ⊤)) (ξ : Spec (.of Ω) ⟶ X) [IsRegularLocalRing ξ.strictLocalization]
    [CharZero (ResidueField ξ.strictLocalization)]
    (ha : IsPartOfRegularSystemOfParameters
      fun i : {i | ξ.imagePoint ∈ X.zeroLocus {f i}} ↦ toStrictLocalizationTop ξ (f i))
    (V₁ : FEt ((ξ.fromSpecStrictLocalization ⁻¹ᵁ ⨅ i, X.basicOpen (f i) :
      (Spec ξ.strictLocalization).Opens) : Scheme.{u})) :
    ∃ n : {i | ξ.imagePoint ∈ X.zeroLocus {f i}} → ℕ,
      (∀ i, ¬ ringChar (X.residueField ξ.imagePoint) ∣ n i) ∧
      ∃ E : FEt (Spec (.of (relativeAbhyankarRing ξ f _ n))),
        Nonempty ((FEt.pullback ((Spec.map (CommRingCat.ofHom (algebraMap
            ξ.strictLocalization (relativeAbhyankarRing ξ f _ n)))) ⁻¹ᵁ
              (ξ.fromSpecStrictLocalization ⁻¹ᵁ ⨅ i, X.basicOpen (f i))).ι).obj E ≅
          (FEt.pullback (Spec.map (CommRingCat.ofHom (algebraMap ξ.strictLocalization
            (relativeAbhyankarRing ξ f _ n))) ∣_
              (ξ.fromSpecStrictLocalization ⁻¹ᵁ ⨅ i, X.basicOpen (f i)))).obj V₁) := by
  classical
  let _ : Fintype {i | ξ.imagePoint ∈ X.zeroLocus {f i}} := Fintype.ofFinite _
  let A := ξ.strictLocalization
  let a := fun i : {i | ξ.imagePoint ∈ X.zeroLocus {f i}} ↦ toStrictLocalizationTop ξ (f i)
  let U₁ : (Spec A).Opens := ξ.fromSpecStrictLocalization ⁻¹ᵁ ⨅ i, X.basicOpen (f i)
  have hU : U₁ = PrimeSpectrum.basicOpen (∏ i, a i) :=
    fromSpecStrictLocalization_preimage_iInf_basicOpen ξ f
  -- characteristic
  have : CharZero A := (residue A).charZero
  have hchar : ringChar A = ringChar (ResidueField A) := by
    rw [ringChar.eq_zero, ringChar.eq_zero]
  -- `Γ(V₁)` as a finite étale algebra over `A[1/∏ aᵢ]`
  have : IsFinite V₁.hom := V₁.prop.1
  have : Etale V₁.hom := V₁.prop.2
  obtain ⟨e₁, he₁⟩ := exists_iso_spec_away_of_eq_basicOpen (R := A) (∏ i, a i) U₁ hU
  have : IsAffine (U₁ : Scheme.{u}) := .of_isIso e₁.hom
  let v : V₁.left ⟶ (U₁ : Scheme.{u}) := V₁.hom
  have : IsAffine V₁.left := isAffine_of_isAffineHom v
  let ψ : CommRingCat.of A ⟶ Γ(V₁.left, ⊤) :=
    (Scheme.ΓSpecIso (.of A)).inv ≫ (V₁.hom ≫ U₁.ι).appTop
  let ψ₀ : CommRingCat.of (Localization.Away (∏ i, a i)) ⟶ Γ(V₁.left, ⊤) :=
    (Scheme.ΓSpecIso (.of (Localization.Away (∏ i, a i)))).inv ≫ (V₁.hom ≫ e₁.hom).appTop
  let _ : Algebra A Γ(V₁.left, ⊤) := ψ.hom.toAlgebra
  let _ : Algebra (Localization.Away (∏ i, a i)) Γ(V₁.left, ⊤) := ψ₀.hom.toAlgebra
  have hψ : CommRingCat.ofHom (algebraMap A (Localization.Away (∏ i, a i))) ≫ ψ₀ = ψ := by
    simp only [ψ, ψ₀]
    rw [← he₁, Scheme.ΓSpecIso_inv_naturality_assoc, ← Scheme.Hom.comp_appTop, Category.assoc]
  have : IsScalarTower A (Localization.Away (∏ i, a i)) Γ(V₁.left, ⊤) :=
    .of_algebraMap_eq fun x ↦ congr($(hψ.symm).hom x)
  obtain ⟨h₁, h₂⟩ := finite_and_etale_ΓSpecIso_inv_comp_appTop (V₁.hom ≫ e₁.hom)
  have : Module.Finite (Localization.Away (∏ i, a i)) Γ(V₁.left, ⊤) :=
    RingHom.finite_algebraMap.mp h₁
  have : Algebra.Etale (Localization.Away (∏ i, a i)) Γ(V₁.left, ⊤) :=
    RingHom.etale_algebraMap.mp h₂
  have hT := isTamelyRamifiedAlong_of_charZero A a ha (Localization.Away (∏ i, a i))
    Γ(V₁.left, ⊤)
  exact relativeAbhyankar_of_isTamelyRamifiedAlong f ξ hchar ha V₁ hT

set_option backward.isDefEq.respectTransparency false in
/-- XIII.5.5 (relative Abhyankar lemma, existence part) over a locally noetherian base `S` whose
local rings are regular and whose residue fields have characteristic `0`. Then
`A = 𝒪^{sh}_{X,x̄}` is regular with the `fᵢ` (`i ∈ I(x)`) part of a regular system of parameters
(`isPartOfRegularSystemOfParameters_germ_of_isStrictNormalCrossings_of_isRegular`,
`IsPartOfRegularSystemOfParameters.map_of_flat`), its residue field has characteristic `0`, and
`relativeAbhyankar_of_charZero` applies. The tameness hypothesis of XIII.5.5 is not used: in
residue characteristic `0` it always holds. -/
theorem relativeAbhyankarOver_of_isRegular_of_charZero {S : Scheme.{u}} [IsLocallyNoetherian S]
    (hS : ∀ s : S, IsRegularLocalRing (S.presheaf.stalk s))
    (hS₀ : ∀ s : S, CharZero (S.residueField s)) : RelativeAbhyankarOver S := by
  classical
  intro X p ι _ f hf Ω _ _ ξ hξ V₁ _
  obtain ⟨hreg, hrsp⟩ :=
    isPartOfRegularSystemOfParameters_germ_of_isStrictNormalCrossings_of_isRegular
      hS p f hf ξ.imagePoint hξ
  have := isNoetherianRing_strictLocalization ξ
  obtain ⟨hregA, hrspA⟩ := hrsp.map_of_flat (map_maximalIdeal_strictLocalization ξ)
  have ha : IsPartOfRegularSystemOfParameters
      fun i : {i | ξ.imagePoint ∈ X.zeroLocus {f i}} ↦ toStrictLocalizationTop ξ (f i) := by
    convert hrspA using 2 with i
    exact toStrictLocalizationTop_eq ξ (f i)
  -- the residue field of `A` has characteristic `0`
  have := hS₀ (p ξ.imagePoint)
  have h₀ : CharZero (X.residueField ξ.imagePoint) :=
    (RingHom.charZero_iff (p.residueFieldMap ξ.imagePoint).hom.injective).mp inferInstance
  have : CharZero (ResidueField (X.presheaf.stalk ξ.imagePoint)) := h₀
  have : CharZero (ResidueField ξ.strictLocalization) :=
    (RingHom.charZero_iff (IsLocalRing.ResidueField.map (algebraMap
      (X.presheaf.stalk ξ.imagePoint) ξ.strictLocalization)).injective).mp inferInstance
  exact relativeAbhyankar_of_charZero f ξ ha V₁

end Main

end SGA.SGA1.ExposeXIII
