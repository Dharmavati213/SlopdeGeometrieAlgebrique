/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeXIII.RootAdjunctionAnyBase
import SGA.SGA1.ExposeXIII.TameSpread
import SGA.SGA1.ExposeXIII.TameNear

/-!
# SGA 1, Exposé XIII, 5.4: the covering `U'₁` is tame, over any base

Let `p : X ⟶ S` be a morphism, `D = Σ div fᵢ` a divisor with strictly normal crossings relative to `S`, `x` a point of `D`, `I` the set of
the `i` with `fᵢ(x) = 0`, `X₁ = Spec 𝒪_{X,x}`, `U₁` the part of `X₁` over the complement of `D`, and `U'₁ = U₁ ×_X X[Tᵢ]/(Tᵢ^{nᵢ} - fᵢ)`,
`i ∈ I`, with the `nᵢ` prime to the characteristic of `x`.

* `etale_globalKummer_localRing`: `U'₁ ⟶ U₁` is étale.
* `isTamelyRamifiedCovering_globalKummer_localRing`: **XIII 5.4**, last claim: `U'₁` is tamely ramified over `X₁` relative to `S`.

With `connectedSpace_globalKummer_localRing` (`U'₁` is connected) and `exists_smooth_globalKummer` (`X'` is smooth at the points over
`x`), this is all of 5.4, over any base.

The proof. At a maximal point `y` of the divisor in a geometric fibre of `X₁`, the local ring is a discrete valuation ring with fraction
field `K`, and the fibre of `U'₁` over `K` is `Spec K[Tᵢ]/(Tᵢ^{nᵢ} - fᵢ)`. The criterion `isTameAlgebra_of_hasSections_kummer` asks
that this covering becomes trivial over every field `M` over a strict henselization of the local ring in which the `fᵢ` have
`nᵢ`-th roots. Such a field contains an algebraically closed field, hence primitive `nᵢ`-th roots of unity, and then
`M[Tᵢ]/(Tᵢ^{nᵢ} - αᵢ^{nᵢ})` is a product of copies of `M` (`hasSections_specMap_kummerAlgebra_of_isPrimitiveRoot`). The existing form
of the criterion over a ring (`exists_isTameAlgebra_of_hasSections_kummer`) forgets these roots of unity, so it is proved again here
with them (`exists_isTameAlgebra_of_hasSections_kummer_of_isPrimitiveRoot`).
-/

universe u

open CategoryTheory Limits AlgebraicGeometry IsLocalRing TopologicalSpace
open scoped TensorProduct

-- See the comment in `SGA.Foundations.Etale.Functoriality`.
set_option backward.isDefEq.respectTransparency false

namespace SGA.SGA1.ExposeXIII

open SGA.SGA1.ExposeV SGA.SGA1.ExposeIX

section Field

/-- An algebraically closed field has a primitive `n`-th root of unity for every `n` which is not zero in it. -/
lemma exists_isPrimitiveRoot_of_isAlgClosed (Ω : Type u) [Field Ω] [IsAlgClosed Ω] {n : ℕ} (hn : (n : Ω) ≠ 0) :
    ∃ ζ : Ω, IsPrimitiveRoot ζ n := by
  have : NeZero (n : Ω) := ⟨hn⟩
  have hpos : 0 < n := Nat.pos_of_ne_zero fun h ↦ hn (by rw [h, Nat.cast_zero])
  obtain ⟨ζ, hζ⟩ := IsAlgClosed.exists_root (Polynomial.cyclotomic n Ω) (Polynomial.degree_cyclotomic_pos n Ω hpos).ne'
  exact ⟨ζ, Polynomial.isRoot_cyclotomic_iff.mp hζ⟩

/-- Let `M` be a field which contains a primitive `nᵢ`-th root of unity for each `i`, and in which each `cᵢ` has an `nᵢ`-th root. Then
every prime ideal of `M[Tᵢ]/(Tᵢ^{nᵢ} - cᵢ)` is the kernel of a map of `M`-algebras to `M`. -/
lemma exists_ker_eq_kummerAlgebra_of_isPrimitiveRoot {M : Type u} [Field M] {I : Type} (n : I → ℕ) (hn : ∀ i, 0 < n i)
    (c : I → M) (α : I → M) (hα : ∀ i, α i ^ n i = c i) (ζ : I → M) (hζ : ∀ i, IsPrimitiveRoot (ζ i) (n i))
    (P : Ideal (KummerAlgebra n c)) [P.IsPrime] :
    ∃ φ : KummerAlgebra n c →ₐ[M] M, RingHom.ker φ.toRingHom = P := by
  let R := KummerAlgebra n c ⧸ P
  let q : KummerAlgebra n c →ₐ[M] R := Ideal.Quotient.mkₐ M P
  have hinj : Function.Injective (algebraMap M R) := (algebraMap M R).injective
  -- the image of `Tᵢ` in `R` is `αᵢ ζᵢ^k`
  have hk (i : I) : ∃ k : ℕ, q (KummerAlgebra.T n c i) = algebraMap M R (α i * ζ i ^ k) := by
    have hT : q (KummerAlgebra.T n c i) ^ n i = algebraMap M R (α i) ^ n i := by
      rw [← map_pow, KummerAlgebra.T_pow, AlgHom.commutes, ← map_pow, hα]
    by_cases h0 : α i = 0
    · refine ⟨0, ?_⟩
      rw [h0, map_zero, zero_pow (hn i).ne', pow_eq_zero_iff (hn i).ne'] at hT
      rw [hT, h0, zero_mul, map_zero]
    · have : NeZero (n i) := ⟨(hn i).ne'⟩
      have h1 : (q (KummerAlgebra.T n c i) * algebraMap M R (α i)⁻¹) ^ n i = 1 := by
        rw [mul_pow, hT, ← map_pow, ← map_pow, ← map_mul, ← mul_pow, mul_inv_cancel₀ h0, one_pow, map_one]
      obtain ⟨k, -, hk⟩ := ((hζ i).map_of_injective hinj).eq_pow_of_pow_eq_one h1
      refine ⟨k, ?_⟩
      rw [map_mul, map_pow, hk, mul_left_comm, ← map_mul, mul_inv_cancel₀ h0, map_one, mul_one]
  choose k hk using hk
  let β (i : I) : M := α i * ζ i ^ k i
  have hβ (i : I) : β i ^ n i = algebraMap M M (c i) := by
    rw [mul_pow, ← pow_mul, mul_comm (k i), pow_mul, (hζ i).pow_eq_one, one_pow, mul_one, hα, Algebra.algebraMap_self,
      RingHom.id_apply]
  let φ : KummerAlgebra n c →ₐ[M] M := KummerAlgebra.lift β hβ
  have hq : q = (Algebra.ofId M R).comp φ := KummerAlgebra.algHom_ext fun i ↦ by
    rw [AlgHom.comp_apply, KummerAlgebra.lift_T, Algebra.ofId_apply]
    exact hk i
  refine ⟨φ, ?_⟩
  have h₁ : RingHom.ker q.toRingHom = P := Ideal.mk_ker
  rw [← h₁, hq]
  exact (RingHom.ker_comp_of_injective φ.toRingHom hinj).symm

/-- Let `M` be a field which contains a primitive `nᵢ`-th root of unity for each `i`, and in which each `cᵢ` has an `nᵢ`-th root. Then
every point of `Spec M[Tᵢ]/(Tᵢ^{nᵢ} - cᵢ)` lies on a section over `Spec M`. -/
lemma hasSections_specMap_kummerAlgebra_of_isPrimitiveRoot {M : Type u} [Field M] {I : Type} (n : I → ℕ) (hn : ∀ i, 0 < n i)
    (c : I → M) (α : I → M) (hα : ∀ i, α i ^ n i = c i) (ζ : I → M) (hζ : ∀ i, IsPrimitiveRoot (ζ i) (n i)) :
    HasSections (Spec.map (CommRingCat.ofHom (algebraMap M (KummerAlgebra n c)))) := by
  intro v
  obtain ⟨φ, hker⟩ := exists_ker_eq_kummerAlgebra_of_isPrimitiveRoot n hn c α hα ζ hζ (PrimeSpectrum.asIdeal v)
  refine ⟨Spec.map (CommRingCat.ofHom φ.toRingHom), ?_, closedPoint M, ?_⟩
  · rw [← Spec.map_comp, ← Spec.map_id]
    exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext fun x ↦ φ.commutes x))
  · refine PrimeSpectrum.ext ?_
    change Ideal.comap φ.toRingHom (maximalIdeal M) = v.asIdeal
    rw [maximalIdeal_eq_bot, ← RingHom.ker_eq_comap_bot, hker]

end Field

section Criterion

variable {S : Scheme.{u}}

set_option backward.isDefEq.respectTransparency false in
/-- **A criterion for tameness at a point, with roots of unity.** Let `T = Spec A` over `S`, `U₁ ⊆ T` open, `V₁` an étale covering of
`U₁`, `aᵢ ∈ A` without zeros on `U₁` and `nᵢ` invertible in `A`, such that `V₁` becomes trivial over every field over `U₁` in which the
`aᵢ` have `nᵢ`-th roots and which contains a primitive `nᵢ`-th root of unity for each `i`. Then `V₁` is tamely ramified at every point
of a geometric fibre of `T ⟶ S` whose local ring is a discrete valuation ring. This is `exists_isTameAlgebra_of_hasSections_kummer`
with a weaker hypothesis (the fields contain roots of unity); the proof is the same. -/
theorem exists_isTameAlgebra_of_hasSections_kummer_of_isPrimitiveRoot {A : CommRingCat.{u}} {q : Spec A ⟶ S}
    {U₁ : (Spec A).Opens} (V₁ : FEt (U₁ : Scheme.{u})) {I : Type} [Fintype I] (a : I → A)
    (hU : ∀ i, ∀ z ∈ U₁, a i ∉ z.asIdeal) (n : I → ℕ) (hn : ∀ i, IsUnit (n i : A))
    (h : ∀ (M : Type u) [Field M] (θ : A →+* M) (α : I → M), (∀ i, α i ^ n i = θ (a i)) →
      (∀ i, ∃ ζ : M, IsPrimitiveRoot ζ (n i)) →
      ∀ b : Spec (.of M) ⟶ (U₁ : Scheme.{u}), b ≫ U₁.ι = Spec.map (CommRingCat.ofHom θ) →
      HasSections (pullback.snd V₁.hom b))
    {Ω : Type u} [Field Ω] [IsAlgClosed Ω] (s : Spec (.of Ω) ⟶ S) {Ω' : Type u} [Field Ω'] [IsAlgClosed Ω']
    (η : Spec (.of Ω') ⟶ pullback q s)
    (hdvr : ∃ _ : IsDomain ((pullback q s).presheaf.stalk η.imagePoint),
      IsDiscreteValuationRing ((pullback q s).presheaf.stalk η.imagePoint))
    (K : Type u) [Field K] [Algebra ((pullback q s).presheaf.stalk η.imagePoint) K]
    [IsFractionRing ((pullback q s).presheaf.stalk η.imagePoint) K] (κ : Spec (.of K) ⟶ (U₁ : Scheme.{u}))
    (hκ : κ ≫ U₁.ι =
      Spec.map (CommRingCat.ofHom (algebraMap ((pullback q s).presheaf.stalk η.imagePoint) K)) ≫
        (pullback q s).fromSpecStalk η.imagePoint ≫ pullback.fst q s) :
    ∃ (L : Type u) (_ : CommRing L) (_ : Algebra K L) (_ : Algebra.Etale K L)
      (_ : Algebra ((pullback q s).presheaf.stalk η.imagePoint) L)
      (_ : IsScalarTower ((pullback q s).presheaf.stalk η.imagePoint) K L),
      IsTameAlgebra ((pullback q s).presheaf.stalk η.imagePoint) (K := K) L ∧
      ∃ g : Spec (.of L) ⟶ V₁.left,
        IsPullback g (Spec.map (CommRingCat.ofHom (algebraMap K L))) V₁.hom κ := by
  classical
  obtain ⟨L, _, _, _, g, hg⟩ := exists_etale_isPullback_fEt V₁ K κ
  let Z := pullback q s
  let D := Z.presheaf.stalk η.imagePoint
  let _ : Algebra D L := ((algebraMap K L).comp (algebraMap D K)).toAlgebra
  have hst : IsScalarTower D K L := .of_algebraMap_eq fun _ ↦ rfl
  refine ⟨L, inferInstance, inferInstance, inferInstance, inferInstance, hst, ?_, g, hg⟩
  obtain ⟨hdom, hdvr⟩ := hdvr
  -- the strict localization `D'` of the fibre
  let D' := η.strictLocalization
  let _ := η.residueFieldAlgebra
  let _ := η.stalkAlgebra
  have := η.isScalarTower_stalkAlgebra
  have hDD' : Algebra.WeaklyEtale D D' :=
    inferInstanceAs (Algebra.WeaklyEtale (Z.presheaf.stalk η.imagePoint)
      (IsLocalRing.StrictHenselization (Z.presheaf.stalk η.imagePoint) Ω'))
  have hloc : IsLocalHom (algebraMap D D') :=
    ((local_hom_TFAE (algebraMap D D')).out 1 3).mpr (map_maximalIdeal_strictLocalization η).le
  obtain ⟨hdom', hdvr', -⟩ := Algebra.WeaklyEtale.exists_isDiscreteValuationRing (C := D) (D := D')
  let K' := FractionRing D'
  have hff : Module.FaithfullyFlat D D' := .of_flat_of_isLocalHom
  have hinj : Function.Injective ((algebraMap D' K').comp (algebraMap D D')) :=
    (IsFractionRing.injective D' K').comp (FaithfulSMul.algebraMap_injective D D')
  let _ : Algebra K K' := (IsFractionRing.lift (K := K) hinj).toAlgebra
  have t₁ : IsScalarTower D D' K' := inferInstance
  have hKK' (x : D) : algebraMap K K' (algebraMap D K x) = algebraMap D' K' (algebraMap D D' x) :=
    IsFractionRing.lift_algebraMap hinj x
  have t₂ : IsScalarTower D K K' := .of_algebraMap_eq fun x ↦
    (IsScalarTower.algebraMap_apply D D' K' x).trans (hKK' x).symm
  let a' : Spec (.of K') ⟶ Spec (.of K) := Spec.map (CommRingCat.ofHom (algebraMap K K'))
  let k' : Spec (.of K') ⟶ Spec D' := Spec.map (CommRingCat.ofHom (algebraMap D' K'))
  have hk' : k' ≫ η.fromSpecStrictLocalization =
      a' ≫ Spec.map (CommRingCat.ofHom (algebraMap D K)) ≫ Z.fromSpecStalk η.imagePoint := by
    have h₁ : k' ≫ Spec.map η.toStrictLocalization =
        a' ≫ Spec.map (CommRingCat.ofHom (algebraMap D K)) := by
      refine (Spec.map_comp _ _).symm.trans (Eq.trans (congrArg Spec.map (CommRingCat.hom_ext ?_))
        (Spec.map_comp _ _))
      exact RingHom.ext fun x ↦ (hKK' x).symm
    rw [Scheme.Hom.fromSpecStrictLocalization, ← Category.assoc, h₁, Category.assoc]
  -- `A → D'`
  let θ₀ : A ⟶ D' := Spec.preimage (η.fromSpecStrictLocalization ≫ pullback.fst q s)
  have hθ₀ : Spec.map θ₀ = η.fromSpecStrictLocalization ≫ pullback.fst q s := Spec.map_preimage _
  let θ : A →+* K' := (algebraMap D' K').comp θ₀.hom
  have hθ : Spec.map (CommRingCat.ofHom θ) = (a' ≫ κ) ≫ U₁.ι := by
    have h₁ : Spec.map (CommRingCat.ofHom θ) = k' ≫ Spec.map θ₀ :=
      Spec.map_comp θ₀ (CommRingCat.ofHom (algebraMap D' K'))
    calc Spec.map (CommRingCat.ofHom θ) = (k' ≫ η.fromSpecStrictLocalization) ≫ pullback.fst q s := by
          rw [h₁, hθ₀, Category.assoc]
      _ = a' ≫ κ ≫ U₁.ι := by rw [hk', hκ, Category.assoc, Category.assoc]
      _ = (a' ≫ κ) ≫ U₁.ι := (Category.assoc _ _ _).symm
  have hne (i : I) : θ (a i) ≠ 0 := by
    intro h0
    have h₁ := hU i ((a' ≫ κ) (closedPoint K')).1 ((a' ≫ κ) (closedPoint K')).2
    refine h₁ ?_
    have h₂ : Spec.map (CommRingCat.ofHom θ) (closedPoint K') = ((a' ≫ κ) (closedPoint K')).1 :=
      congr($hθ (closedPoint K'))
    rw [← h₂]
    change θ (a i) ∈ maximalIdeal K'
    rw [h0]
    exact zero_mem _
  let ω : CommRingCat.of Ω ⟶ CommRingCat.of K' :=
    Spec.preimage (k' ≫ η.fromSpecStrictLocalization ≫ pullback.snd q s)
  let _ : Algebra Ω K' := ω.hom.toAlgebra
  have hnD' (i : I) : IsUnit (n i : D') := by
    have h₁ := (hn i).map θ₀.hom
    rwa [map_natCast] at h₁
  -- primitive roots of unity in the algebraically closed field `Ω'` over the point, hence in `K'`
  have hroot (i : I) : ∃ ζ : K', IsPrimitiveRoot ζ (n i) := by
    have hK' : (n i : K') ≠ 0 := by
      have h₁ := (hnD' i).map (algebraMap D' K')
      rw [map_natCast] at h₁
      exact h₁.ne_zero
    have hΩ : (n i : Ω) ≠ 0 := fun h0 ↦ hK' (by rw [← map_natCast (algebraMap Ω K'), h0, map_zero])
    obtain ⟨ζ, hζ⟩ := exists_isPrimitiveRoot_of_isAlgClosed Ω hΩ
    exact ⟨_, hζ.map_of_injective (algebraMap Ω K').injective⟩
  refine isTameAlgebra_of_hasSections_kummer (D' := D') (K' := K') (Ω := Ω)
    (fun i ↦ θ (a i)) hne n hnD' fun M _ _ _ _ α hα ↦ ?_
  let bM : Spec (.of M) ⟶ Spec (.of K') := Spec.map (CommRingCat.ofHom (algebraMap K' M))
  have hrootM (i : I) : ∃ ζ : M, IsPrimitiveRoot ζ (n i) := by
    obtain ⟨ζ, hζ⟩ := hroot i
    exact ⟨_, hζ.map_of_injective (algebraMap K' M).injective⟩
  have h₁ := h M ((algebraMap K' M).comp θ) α hα hrootM (bM ≫ a' ≫ κ) (by
    rw [Category.assoc, ← hθ]
    exact (Spec.map_comp _ _).symm)
  refine hasSections_specMap_tensorProduct hg M ?_
  have h₂ : bM ≫ a' ≫ κ = Spec.map (CommRingCat.ofHom (algebraMap K M)) ≫ κ := by
    rw [← Category.assoc]
    congr 1
    refine (Spec.map_comp _ _).symm.trans (congrArg Spec.map (CommRingCat.hom_ext ?_))
    exact (IsScalarTower.algebraMap_eq K K' M).symm
  rwa [h₂] at h₁

end Criterion

section Main

variable {X S : Scheme.{u}} {p : X ⟶ S} {ι : Type} [Finite ι] {f : ι → Γ(X, ⊤)} {Ω : Type u} [Field Ω] [IsSepClosed Ω]
  (ξ : Spec (.of Ω) ⟶ X)

omit [IsSepClosed Ω] in
/-- XIII 5.4: let `ξ` be a geometric point over the point `x` of `X`, `X₁ = Spec 𝒪_{X,x}` and `U₁` the part of `X₁` over the complement of
the divisor. If the `nᵢ` are prime to the characteristic of `x`, the covering `U'₁ = U₁ ×_X X[Tᵢ]/(Tᵢ^{nᵢ} - fᵢ)` of `U₁` is étale. (It is
étale over the strict localization, which is faithfully flat over `𝒪_{X,x}`.) -/
theorem etale_globalKummer_localRing (n : {i | ξ.imagePoint ∈ X.zeroLocus {f i}} → ℕ) (hn : ∀ i, ¬ ringChar Ω ∣ n i) :
    Etale (pullback.snd (globalKummerMap f _ n)
      ((X.fromSpecStalk ξ.imagePoint ⁻¹ᵁ ⨅ i, X.basicOpen (f i)).ι ≫ X.fromSpecStalk ξ.imagePoint)) := by
  let U : X.Opens := ⨅ i, X.basicOpen (f i)
  have hnu (i) : IsUnit (n i : ξ.strictLocalization) := (isUnit_natCast_strictLocalization_iff ξ _).2 (hn i)
  obtain ⟨l, hl⟩ := isPullback_globalKummer f _ n ξ
  have hk : IsPullback ((kummerMap ξ n ⁻¹ᵁ complementOpens ξ f).ι ≫ l) (kummerRestrict ξ n) (globalKummerMap f _ n)
      ((complementOpens ξ f).ι ≫ ξ.fromSpecStrictLocalization) :=
    (isPullback_morphismRestrict (kummerMap ξ n) (complementOpens ξ f)).flip.paste_horiz hl
  -- the map from the strict localization to the local ring is surjective, flat and quasi-compact
  let _ := ξ.stalkAlgebra
  let σ : Spec ξ.strictLocalization ⟶ Spec (X.presheaf.stalk ξ.imagePoint) := Spec.map ξ.toStrictLocalization
  have hσ : Surjective σ := ⟨PrimeSpectrum.comap_surjective_of_faithfullyFlat (A := X.presheaf.stalk ξ.imagePoint) (B := ξ.strictLocalization)⟩
  have hσf : Flat σ := by
    rw [Flat.SpecMap_iff]
    exact RingHom.flat_algebraMap_iff.mpr inferInstance
  have hσq : QuasiCompact σ := inferInstance
  let V : (Spec (X.presheaf.stalk ξ.imagePoint)).Opens := X.fromSpecStalk ξ.imagePoint ⁻¹ᵁ U
  let c : (complementOpens ξ f : Scheme.{u}) ⟶ V := σ ∣_ V
  have hpb := (isPullback_morphismRestrict σ V).flip
  have hc : (Surjective c ∧ Flat c) ∧ QuasiCompact c :=
    ⟨⟨MorphismProperty.of_isPullback hpb hσ, MorphismProperty.of_isPullback hpb hσf⟩, MorphismProperty.of_isPullback hpb hσq⟩
  have hcι : c ≫ V.ι ≫ X.fromSpecStalk ξ.imagePoint = (complementOpens ξ f).ι ≫ ξ.fromSpecStrictLocalization := by
    rw [← Category.assoc, morphismRestrict_ι, Category.assoc]
    rfl
  -- the Kummer covering of `Ū` is the pullback of `U'₁`
  let T := pullback (globalKummerMap f _ n) (V.ι ≫ X.fromSpecStalk ξ.imagePoint)
  let d : kummerOpen ξ n ⟶ T := pullback.lift ((kummerMap ξ n ⁻¹ᵁ complementOpens ξ f).ι ≫ l) (kummerRestrict ξ n ≫ c) (by
    rw [Category.assoc (kummerRestrict ξ n), hcι]
    exact hk.w)
  have hd₁ : d ≫ pullback.fst _ _ = (kummerMap ξ n ⁻¹ᵁ complementOpens ξ f).ι ≫ l := pullback.lift_fst _ _ _
  have hd₂ : d ≫ pullback.snd _ _ = kummerRestrict ξ n ≫ c := pullback.lift_snd _ _ _
  have hd : IsPullback d (kummerRestrict ξ n) (pullback.snd (globalKummerMap f _ n) (V.ι ≫ X.fromSpecStalk ξ.imagePoint)) c := by
    refine IsPullback.of_right (h₁₂ := pullback.fst _ _) (h₂₂ := V.ι ≫ X.fromSpecStalk ξ.imagePoint) (v₁₃ := globalKummerMap f _ n) ?_
      hd₂ (IsPullback.of_hasPullback _ _)
    rw [hd₁, hcι]
    exact hk
  exact MorphismProperty.of_isPullback_of_descendsAlong (P := @Etale) (Q := @Surjective ⊓ @Flat ⊓ @QuasiCompact) hd.flip hc
    (etale_kummerMap_restrict ξ n hnu)

/-- **XIII 5.4**, the last claim, over any base: let `D = Σ div fᵢ` be a divisor with strictly normal crossings relative to `S`, `ξ` a
geometric point over a point `x` of `D`, `X₁ = Spec 𝒪_{X,x}` and `U₁` the part of `X₁` over the complement of `D`. If the `nᵢ` are prime
to the characteristic of `x`, the étale covering `U'₁ = U₁ ×_X X[Tᵢ]/(Tᵢ^{nᵢ} - fᵢ)` of `U₁` (`i` such that `fᵢ(x) = 0`) is tamely
ramified over `X₁` relative to `S`.

Differences with SGA: SGA asks for a divisor with normal crossings whose branches `div fᵢ` are given by global functions, which is
`IsStrictNormalCrossings`; SGA says "relative to `S₁`", the local scheme of `S` at the image of `x`, and this is the same as "relative to
`S`" because `X₁ ⟶ S` factors through `S₁`, which is a subscheme of `S` in the sense that `S₁ ⟶ S` is a monomorphism. The
characteristic of `x` is that of the field of `ξ`. -/
theorem isTamelyRamifiedCovering_globalKummer_localRing (hf : IsStrictNormalCrossings p f)
    (n : {i | ξ.imagePoint ∈ X.zeroLocus {f i}} → ℕ) (hn : ∀ i, ¬ ringChar Ω ∣ n i) :
    haveI := etale_globalKummer_localRing ξ n hn
    IsTamelyRamifiedCovering (X.fromSpecStalk ξ.imagePoint ≫ p) (X.fromSpecStalk ξ.imagePoint ⁻¹' ⋃ i, X.zeroLocus {f i})
      (X.fromSpecStalk ξ.imagePoint ⁻¹ᵁ ⨅ i, X.basicOpen (f i))
      (Scheme.Etale.mk (pullback.snd (globalKummerMap f _ n)
        ((X.fromSpecStalk ξ.imagePoint ⁻¹ᵁ ⨅ i, X.basicOpen (f i)).ι ≫ X.fromSpecStalk ξ.imagePoint))) := by
  classical
  let x := ξ.imagePoint
  let I : Set ι := {i | x ∈ X.zeroLocus {f i}}
  let _ : Fintype I := Fintype.ofFinite _
  let A := X.presheaf.stalk x
  let e : Spec A ⟶ X := X.fromSpecStalk x
  have : WeaklyEtale e := weaklyEtale_fromSpecStalk X x
  let U₁ : (Spec A).Opens := e ⁻¹ᵁ ⨅ i, X.basicOpen (f i)
  let G := globalKummerMap f I n
  have hn0 (i : I) : 0 < n i := Nat.pos_of_ne_zero fun h ↦ hn i (h ▸ dvd_zero _)
  -- the covering, as a finite étale covering
  have hGfin : IsFinite G := by
    have : Algebra.IsIntegral Γ(X, ⊤) (KummerAlgebra n fun i : I ↦ f i) := KummerAlgebra.isIntegral _ hn0
    have hfin : Module.Finite Γ(X, ⊤) (KummerAlgebra n fun i : I ↦ f i) := Algebra.IsIntegral.finite
    have : IsFinite (Spec.map (CommRingCat.ofHom (algebraMap Γ(X, ⊤) (KummerAlgebra n fun i : I ↦ f i)))) :=
      (IsFinite.SpecMap_iff _).mpr (RingHom.finite_algebraMap.mpr hfin)
    exact MorphismProperty.pullback_fst _ _ this
  have hEet : Etale (pullback.snd G (U₁.ι ≫ e)) := etale_globalKummer_localRing ξ n hn
  let V₁ : FEt (U₁ : Scheme.{u}) := MorphismProperty.Over.mk ⊤ (pullback.snd G (U₁.ι ≫ e))
    ⟨MorphismProperty.pullback_snd _ _ hGfin, hEet⟩
  -- the images `aᵢ` of the `fᵢ` in the local ring
  let a (i : I) : A := (Scheme.ΓSpecIso A).hom (e.appTop (f i))
  have hU (i : I) (z : Spec A) (hz : z ∈ U₁) : a i ∉ z.asIdeal := by
    have h₀ : e z ∈ X.basicOpen (f i) := (iInf_le (fun j ↦ X.basicOpen (f j)) (i : ι)) hz
    have h₁ : z ∈ e ⁻¹ᵁ X.basicOpen (f i) := h₀
    rw [Scheme.preimage_basicOpen_top, basicOpen_eq_of_affine'] at h₁
    exact h₁
  have hnA (i : I) : IsUnit (n i : A) := by
    refine isUnit_natCast_of_range_subset e (n i) fun z ↦ ?_
    have hz : e z ∈ Set.range e := ⟨z, rfl⟩
    rw [Scheme.range_fromSpecStalk] at hz
    exact hz.mem_open (X.basicOpen _).isOpen (imagePoint_mem_basicOpen_natCast ξ (n i) (hn i))
  -- over a field with roots of the `aᵢ` and roots of unity, `U'₁` is trivial
  have hsec : ∀ (M : Type u) [Field M] (θ : A →+* M) (α : I → M), (∀ i, α i ^ n i = θ (a i)) →
      (∀ i, ∃ ζ : M, IsPrimitiveRoot ζ (n i)) →
      ∀ b : Spec (.of M) ⟶ (U₁ : Scheme.{u}), b ≫ U₁.ι = Spec.map (CommRingCat.ofHom θ) →
      HasSections (pullback.snd V₁.hom b) := by
    intro M _ θ α hα hζ b hb
    choose ζ hζ using hζ
    obtain ⟨l, hl⟩ := exists_isPullback_globalKummer_affine (f := f) (b ≫ U₁.ι ≫ e) I n
    have hsq : IsPullback (pullback.fst V₁.hom b ≫ pullback.fst G (U₁.ι ≫ e)) (pullback.snd V₁.hom b) G (b ≫ U₁.ι ≫ e) :=
      (IsPullback.of_hasPullback V₁.hom b).paste_horiz (IsPullback.of_hasPullback G (U₁.ι ≫ e))
    have hc (i : I) : (Scheme.ΓSpecIso (.of M)).hom ((b ≫ U₁.ι ≫ e).appTop (f i)) = θ (a i) := by
      rw [← Category.assoc, hb, Scheme.Hom.comp_appTop]
      have h₃ := congr($(Scheme.ΓSpecIso_naturality (CommRingCat.ofHom θ)) (e.appTop (f i)))
      exact h₃
    refine HasSections.of_iso (hsq.isoIsPullback _ _ hl) (hsq.isoIsPullback_hom_snd _ _ hl) ?_
    exact hasSections_specMap_kummerAlgebra_of_isPrimitiveRoot n hn0 _ α (fun i ↦ (hα i).trans (hc i).symm) ζ hζ
  -- the criterion, at each maximal point of the divisor in a geometric fibre
  have hY := isNormalCrossingsSupport_iUnion_zeroLocus hf
  intro Ω' _ _ s y hy K _ _ _ κ hκ
  have hdvr (w : ↥(pullback (e ≫ p) s))
      (hw : IsMaximalPointOf ((pullback.fst (e ≫ p) s) ⁻¹' (e ⁻¹' ⋃ i, X.zeroLocus {f i})) w) :=
    exists_isDiscreteValuationRing_of_weaklyEtale e
      (fun y hy ↦ normalCrossingsLocalRingStatement p _ hY Ω' s y hy.1 hy.2) w hw
  have key (η : Spec (.of (AlgebraicClosure ((pullback (e ≫ p) s).residueField y))) ⟶ pullback (e ≫ p) s) (w)
      (hw : η.imagePoint = w)
      (hdw : ∃ _ : IsDomain ((pullback (e ≫ p) s).presheaf.stalk w), IsDiscreteValuationRing ((pullback (e ≫ p) s).presheaf.stalk w))
      (K : Type u) [Field K] [Algebra ((pullback (e ≫ p) s).presheaf.stalk w) K]
      [IsFractionRing ((pullback (e ≫ p) s).presheaf.stalk w) K] (κ : Spec (.of K) ⟶ (U₁ : Scheme.{u}))
      (hκ : κ ≫ U₁.ι = Spec.map (CommRingCat.ofHom (algebraMap ((pullback (e ≫ p) s).presheaf.stalk w) K)) ≫
        (pullback (e ≫ p) s).fromSpecStalk w ≫ pullback.fst (e ≫ p) s) :
      ∃ (L : Type u) (_ : CommRing L) (_ : Algebra K L) (_ : Algebra.Etale K L)
        (_ : Algebra ((pullback (e ≫ p) s).presheaf.stalk w) L) (_ : IsScalarTower ((pullback (e ≫ p) s).presheaf.stalk w) K L),
        IsTameAlgebra ((pullback (e ≫ p) s).presheaf.stalk w) (K := K) L ∧
        ∃ g : Spec (.of L) ⟶ V₁.left, IsPullback g (Spec.map (CommRingCat.ofHom (algebraMap K L))) V₁.hom κ := by
    subst hw
    exact exists_isTameAlgebra_of_hasSections_kummer_of_isPrimitiveRoot (q := e ≫ p) V₁ a hU n hnA hsec s η hdw K κ hκ
  obtain ⟨L, i₁, i₂, i₃, i₄, i₅, hL, hg⟩ :=
    key (geometricPointAt _ y) y (imagePoint_geometricPointAt y) (hdvr y hy) K κ hκ
  exact ⟨L, i₁, i₂, i₃, i₄, i₅, hL, (nonempty_iso_yoneda_etaleSpec_iff (Scheme.Etale.mk V₁.hom) K L κ).mpr hg⟩

end Main

end SGA.SGA1.ExposeXIII
