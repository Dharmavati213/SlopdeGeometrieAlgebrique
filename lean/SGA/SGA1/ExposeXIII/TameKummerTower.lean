/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.CommAlg.RootsOfUnityStrictlyHenselian
import SGA.SGA1.ExposeXIII.TameStrictlyLocal

/-!
# SGA 1, Exposé XIII, 5.6: the tower of Kummer coverings of `Ū`

Notation of `SGA.SGA1.ExposeXIII.TameStrictlyLocal`: `A = 𝒪^{sh}_{X,x̄}`, `Ū ⊆ Spec A` is the complement of
the divisor `Σ div fᵢ`, and `I(x)` is the set of the `i` with `fᵢ(x) = 0`.

* `kummerFEt`: the Kummer covering `Ū[Tᵢ]/(Tᵢ^{nᵢ} - fᵢ)`, `i ∈ I(x)`, as an étale covering of `Ū`.
* `kummerOpenHom`, `kummerFEtHom`: the morphism of Kummer coverings given by an `A`-algebra map.
* `kummerCoord b i`: the value of `Tᵢ` at a point `b` of a Kummer covering with values in a field. A
  point is known by these values (`kummerOpen_hom_ext`). Two points over the same point of `Ū` differ by
  roots of unity of `A` (`exists_kummerCoord_eq`).
-/

universe u

open CategoryTheory Limits AlgebraicGeometry IsLocalRing TopologicalSpace

namespace SGA.SGA1.ExposeXIII

open SGA.SGA1.ExposeV SGA.SGA1.ExposeIX

variable {X : Scheme.{u}} {Ω : Type u} [Field Ω] [IsSepClosed Ω] (ξ : Spec (.of Ω) ⟶ X)
  {ι : Type} [Finite ι] {f : ι → Γ(X, ⊤)}

section Hom

variable {n m : {i | ξ.imagePoint ∈ X.zeroLocus {f i}} → ℕ}

/-- The morphism between Kummer coverings given by a map of algebras over `𝒪^{sh}_{X,x̄}`. -/
noncomputable def kummerOpenHom
    (φ : relativeAbhyankarRing ξ f _ n →ₐ[ξ.strictLocalization] relativeAbhyankarRing ξ f _ m) :
    kummerOpen ξ m ⟶ kummerOpen ξ n :=
  (isPullback_morphismRestrict (kummerMap ξ n) (complementOpens ξ f)).lift (kummerRestrict ξ m)
    ((kummerMap ξ m ⁻¹ᵁ complementOpens ξ f).ι ≫ Spec.map (CommRingCat.ofHom φ.toRingHom)) (by
      have hφ : Spec.map (CommRingCat.ofHom φ.toRingHom) ≫ kummerMap ξ n = kummerMap ξ m := by
        refine (Spec.map_comp _ _).symm.trans (congrArg Spec.map (CommRingCat.hom_ext ?_))
        exact RingHom.ext fun x ↦ φ.commutes x
      rw [Category.assoc, hφ, morphismRestrict_ι])

variable (φ : relativeAbhyankarRing ξ f _ n →ₐ[ξ.strictLocalization] relativeAbhyankarRing ξ f _ m)

omit [IsSepClosed Ω] [Finite ι] in
@[reassoc (attr := simp)]
lemma kummerOpenHom_kummerRestrict : kummerOpenHom ξ φ ≫ kummerRestrict ξ n = kummerRestrict ξ m :=
  IsPullback.lift_fst _ _ _ _

omit [IsSepClosed Ω] [Finite ι] in
@[reassoc]
lemma kummerOpenHom_ι : kummerOpenHom ξ φ ≫ (kummerMap ξ n ⁻¹ᵁ complementOpens ξ f).ι =
    (kummerMap ξ m ⁻¹ᵁ complementOpens ξ f).ι ≫ Spec.map (CommRingCat.ofHom φ.toRingHom) :=
  IsPullback.lift_snd _ _ _ _

end Hom

section FEt

variable (f) in
/-- The Kummer covering of `Ū`, as an étale covering. -/
noncomputable def kummerFEt (n : {i | ξ.imagePoint ∈ X.zeroLocus {f i}} → ℕ)
    (hn : ∀ i, IsUnit (n i : ξ.strictLocalization)) : FEt (complementOpens ξ f : Scheme.{u}) :=
  MorphismProperty.Over.mk ⊤ (kummerRestrict ξ n) ⟨by
    have hn0 (i) : 0 < n i := Nat.pos_of_ne_zero (IsStrictlyHenselian.natCast_ne_zero (hn i))
    have : Algebra.IsIntegral ξ.strictLocalization (relativeAbhyankarRing ξ f _ n) :=
      KummerAlgebra.isIntegral _ hn0
    have hfin : Module.Finite ξ.strictLocalization (relativeAbhyankarRing ξ f _ n) :=
      Algebra.IsIntegral.finite
    have : IsFinite (kummerMap ξ n) :=
      (IsFinite.SpecMap_iff _).mpr (RingHom.finite_algebraMap.mpr hfin)
    exact MorphismProperty.of_isPullback
      (isPullback_morphismRestrict (kummerMap ξ n) (complementOpens ξ f)).flip ‹_›,
    etale_kummerMap_restrict ξ n hn⟩

variable {n m : {i | ξ.imagePoint ∈ X.zeroLocus {f i}} → ℕ}
  (hn : ∀ i, IsUnit (n i : ξ.strictLocalization)) (hm : ∀ i, IsUnit (m i : ξ.strictLocalization))

/-- The morphism between Kummer coverings given by a map of algebras, as a morphism of étale coverings. -/
noncomputable def kummerFEtHom
    (φ : relativeAbhyankarRing ξ f _ n →ₐ[ξ.strictLocalization] relativeAbhyankarRing ξ f _ m) :
    kummerFEt ξ f m hm ⟶ kummerFEt ξ f n hn :=
  MorphismProperty.Over.homMk (kummerOpenHom ξ φ) (kummerOpenHom_kummerRestrict ξ φ)

lemma isConnected_kummerFEt {S : Scheme.{u}} {p : X ⟶ S} (hf : IsStrictNormalCrossings p f)
    (hξ : ξ.imagePoint ∈ ⋃ i, X.zeroLocus {f i}) :
    PreGaloisCategory.IsConnected (kummerFEt ξ f n hn) := by
  have : ConnectedSpace (kummerFEt ξ f n hn).left :=
    connectedSpace_kummer_complement ξ n hf hξ
      (fun i ↦ Nat.pos_of_ne_zero (IsStrictlyHenselian.natCast_ne_zero (hn i))) hn
  exact FEt.isConnected_of_connectedSpace _

end FEt

section Coord

variable {n m : {i | ξ.imagePoint ∈ X.zeroLocus {f i}} → ℕ} {K : Type u} [Field K]

/-- The ring map `𝒪^{sh}_{X,x̄} → K` of a point of `Ū` with values in a field. -/
noncomputable def complementPointHom (η : Spec (.of K) ⟶ (complementOpens ξ f : Scheme.{u})) :
    ξ.strictLocalization →+* K :=
  (Spec.preimage (η ≫ (complementOpens ξ f).ι)).hom

omit [IsSepClosed Ω] [Finite ι] in
lemma specMap_complementPointHom (η : Spec (.of K) ⟶ (complementOpens ξ f : Scheme.{u})) :
    Spec.map (CommRingCat.ofHom (complementPointHom ξ η)) = η ≫ (complementOpens ξ f).ι :=
  Spec.map_preimage _

omit [IsSepClosed Ω] [Finite ι] in
/-- The `fᵢ` are units at the points of `Ū`. -/
lemma complementPointHom_ne_zero (η : Spec (.of K) ⟶ (complementOpens ξ f : Scheme.{u}))
    (i : {i | ξ.imagePoint ∈ X.zeroLocus {f i}}) :
    complementPointHom ξ η (toStrictLocalizationTop ξ (f i)) ≠ 0 := by
  intro h0
  let z := Spec.map (CommRingCat.ofHom (complementPointHom ξ η)) (closedPoint K)
  have hz : z ∈ complementOpens ξ f := by
    have h₁ : z = (η (closedPoint K)).1 := congr($(specMap_complementPointHom ξ η) (closedPoint K))
    rw [h₁]
    exact (η (closedPoint K)).2
  have h₂ : toStrictLocalizationTop ξ (f i) ∈ z.asIdeal := by
    change complementPointHom ξ η (toStrictLocalizationTop ξ (f i)) ∈ maximalIdeal K
    rw [h0]
    exact zero_mem _
  have h₃ : ξ.fromSpecStrictLocalization z ∈ X.basicOpen (f i) :=
    (iInf_le (fun i ↦ X.basicOpen (f i)) i.1) hz
  exact (toStrictLocalizationTop_notMem_iff ξ z i.1).2 h₃ h₂

/-- The ring map of a point of a Kummer covering with values in a field. -/
noncomputable def kummerPointHom (b : Spec (.of K) ⟶ kummerOpen ξ n) :
    relativeAbhyankarRing ξ f _ n →+* K :=
  (Spec.preimage (b ≫ (kummerMap ξ n ⁻¹ᵁ complementOpens ξ f).ι)).hom

omit [IsSepClosed Ω] [Finite ι] in
lemma specMap_kummerPointHom (b : Spec (.of K) ⟶ kummerOpen ξ n) :
    Spec.map (CommRingCat.ofHom (kummerPointHom ξ b)) =
      b ≫ (kummerMap ξ n ⁻¹ᵁ complementOpens ξ f).ι :=
  Spec.map_preimage _

omit [IsSepClosed Ω] [Finite ι] in
lemma kummerPointHom_algebraMap (b : Spec (.of K) ⟶ kummerOpen ξ n) (a : ξ.strictLocalization) :
    kummerPointHom ξ b (algebraMap _ _ a) = complementPointHom ξ (b ≫ kummerRestrict ξ n) a := by
  have h : CommRingCat.ofHom (algebraMap ξ.strictLocalization (relativeAbhyankarRing ξ f _ n)) ≫
      CommRingCat.ofHom (kummerPointHom ξ b) =
        CommRingCat.ofHom (complementPointHom ξ (b ≫ kummerRestrict ξ n)) := by
    apply Spec.map_injective
    rw [Spec.map_comp, specMap_kummerPointHom, specMap_complementPointHom, Category.assoc,
      Category.assoc, morphismRestrict_ι]
    rfl
  exact congr($h a)

/-- The value of `Tᵢ` at a point of a Kummer covering with values in a field. -/
noncomputable def kummerCoord (b : Spec (.of K) ⟶ kummerOpen ξ n)
    (i : {i | ξ.imagePoint ∈ X.zeroLocus {f i}}) : K :=
  kummerPointHom ξ b (KummerAlgebra.T _ _ i)

omit [IsSepClosed Ω] [Finite ι] in
lemma kummerCoord_pow (b : Spec (.of K) ⟶ kummerOpen ξ n) (i : {i | ξ.imagePoint ∈ X.zeroLocus {f i}}) :
    kummerCoord ξ b i ^ n i =
      complementPointHom ξ (b ≫ kummerRestrict ξ n) (toStrictLocalizationTop ξ (f i)) := by
  rw [← kummerPointHom_algebraMap, kummerCoord, ← map_pow, KummerAlgebra.T_pow]

omit [IsSepClosed Ω] [Finite ι] in
lemma kummerCoord_ne_zero (hn0 : ∀ i, n i ≠ 0) (b : Spec (.of K) ⟶ kummerOpen ξ n)
    (i : {i | ξ.imagePoint ∈ X.zeroLocus {f i}}) : kummerCoord ξ b i ≠ 0 := by
  intro h
  have h₁ := kummerCoord_pow ξ b i
  rw [h, zero_pow (hn0 i)] at h₁
  exact complementPointHom_ne_zero ξ _ i h₁.symm

omit [IsSepClosed Ω] [Finite ι] in
/-- A point of a Kummer covering is known by its image in `Ū` and its coordinates. -/
lemma kummerOpen_hom_ext {b b' : Spec (.of K) ⟶ kummerOpen ξ n}
    (h₁ : b ≫ kummerRestrict ξ n = b' ≫ kummerRestrict ξ n)
    (h₂ : ∀ i, kummerCoord ξ b i = kummerCoord ξ b' i) : b = b' := by
  rw [← cancel_mono (kummerMap ξ n ⁻¹ᵁ complementOpens ξ f).ι, ← specMap_kummerPointHom,
    ← specMap_kummerPointHom]
  congr 2
  let _ : Algebra ξ.strictLocalization K :=
    (complementPointHom ξ (b ≫ kummerRestrict ξ n)).toAlgebra
  let φ : relativeAbhyankarRing ξ f _ n →ₐ[ξ.strictLocalization] K :=
    { kummerPointHom ξ b with commutes' := fun a ↦ kummerPointHom_algebraMap ξ b a }
  let φ' : relativeAbhyankarRing ξ f _ n →ₐ[ξ.strictLocalization] K :=
    { kummerPointHom ξ b' with
      commutes' := fun a ↦ (kummerPointHom_algebraMap ξ b' a).trans congr(complementPointHom ξ $h₁.symm a) }
  have h : φ = φ' := KummerAlgebra.algHom_ext h₂
  exact RingHom.ext fun x ↦ DFunLike.congr_fun h x

omit [IsSepClosed Ω] [Finite ι] in
lemma kummerPointHom_comp_kummerOpenHom
    (φ : relativeAbhyankarRing ξ f _ n →ₐ[ξ.strictLocalization] relativeAbhyankarRing ξ f _ m)
    (b : Spec (.of K) ⟶ kummerOpen ξ m) :
    kummerPointHom ξ (b ≫ kummerOpenHom ξ φ) = (kummerPointHom ξ b).comp φ.toRingHom := by
  have h : CommRingCat.ofHom (kummerPointHom ξ (b ≫ kummerOpenHom ξ φ)) =
      CommRingCat.ofHom φ.toRingHom ≫ CommRingCat.ofHom (kummerPointHom ξ b) := by
    apply Spec.map_injective
    rw [Spec.map_comp, specMap_kummerPointHom, specMap_kummerPointHom, Category.assoc, Category.assoc,
      kummerOpenHom_ι]
  exact congrArg CommRingCat.Hom.hom h

/-- The automorphism `Tᵢ ↦ ζᵢ Tᵢ` of a Kummer covering, `ζᵢ` a root of unity of `𝒪^{sh}_{X,x̄}`. -/
noncomputable abbrev kummerScale (ζ : ∀ i, rootsOfUnity (n i) ξ.strictLocalization) :
    relativeAbhyankarRing ξ f _ n →ₐ[ξ.strictLocalization] relativeAbhyankarRing ξ f _ n :=
  KummerAlgebra.scale n _ ζ

omit [IsSepClosed Ω] [Finite ι] in
lemma kummerCoord_comp_kummerScale (ζ : ∀ i, rootsOfUnity (n i) ξ.strictLocalization)
    (b : Spec (.of K) ⟶ kummerOpen ξ n) (i : {i | ξ.imagePoint ∈ X.zeroLocus {f i}}) :
    kummerCoord ξ (b ≫ kummerOpenHom ξ (kummerScale ξ ζ)) i =
      complementPointHom ξ (b ≫ kummerRestrict ξ n) ((ζ i : ξ.strictLocalizationˣ) : ξ.strictLocalization) *
        kummerCoord ξ b i := by
  rw [kummerCoord, kummerPointHom_comp_kummerOpenHom, ← kummerPointHom_algebraMap]
  exact (congrArg (kummerPointHom ξ b) (KummerAlgebra.scale_T n _ ζ i)).trans (map_mul _ _ _)

/-- For `n ∣ m`, the morphism `Tᵢ ↦ Tᵢ^{mᵢ/nᵢ}` of Kummer coverings. -/
noncomputable abbrev kummerPow (h : ∀ i, n i ∣ m i) :
    relativeAbhyankarRing ξ f _ n →ₐ[ξ.strictLocalization] relativeAbhyankarRing ξ f _ m :=
  KummerAlgebra.lift (fun i ↦ KummerAlgebra.T m _ i ^ (m i / n i)) fun i ↦ by
    rw [← pow_mul, Nat.div_mul_cancel (h i), KummerAlgebra.T_pow]

omit [IsSepClosed Ω] [Finite ι] in
lemma kummerCoord_comp_kummerPow (h : ∀ i, n i ∣ m i) (b : Spec (.of K) ⟶ kummerOpen ξ m)
    (i : {i | ξ.imagePoint ∈ X.zeroLocus {f i}}) :
    kummerCoord ξ (b ≫ kummerOpenHom ξ (kummerPow ξ h)) i = kummerCoord ξ b i ^ (m i / n i) := by
  rw [kummerCoord, kummerPointHom_comp_kummerOpenHom]
  exact (congrArg (kummerPointHom ξ b) (KummerAlgebra.lift_T _ _
    (fun i ↦ KummerAlgebra.T m (fun i ↦ toStrictLocalizationTop ξ (f i)) i ^ (m i / n i)) _ i)).trans
    (map_pow _ _ _)

omit [Finite ι] in
/-- Two points of a Kummer covering over the same point of `Ū` differ by roots of unity of
`𝒪^{sh}_{X,x̄}`. -/
lemma exists_kummerCoord_eq (hn : ∀ i, IsUnit (n i : ξ.strictLocalization))
    {b b' : Spec (.of K) ⟶ kummerOpen ξ n} {η : Spec (.of K) ⟶ (complementOpens ξ f : Scheme.{u})}
    (hb : b ≫ kummerRestrict ξ n = η) (hb' : b' ≫ kummerRestrict ξ n = η) :
    ∃ ζ : ∀ i, rootsOfUnity (n i) ξ.strictLocalization,
      b' = b ≫ kummerOpenHom ξ (kummerScale ξ ζ) ∧
      ∀ i, kummerCoord ξ b' i =
        complementPointHom ξ η ((ζ i : ξ.strictLocalizationˣ) : ξ.strictLocalization) * kummerCoord ξ b i := by
  have h (i) := IsStrictlyHenselian.exists_rootsOfUnity_mul_eq (hn i) (complementPointHom ξ η)
    (x := kummerCoord ξ b i) (y := kummerCoord ξ b' i)
    (kummerCoord_ne_zero ξ (fun i ↦ IsStrictlyHenselian.natCast_ne_zero (hn i)) b i)
    (by rw [kummerCoord_pow, kummerCoord_pow, hb, hb'])
  choose ζ hζ using h
  refine ⟨ζ, kummerOpen_hom_ext ξ ?_ fun i ↦ ?_, fun i ↦ (hζ i).symm⟩
  · rw [Category.assoc, kummerOpenHom_kummerRestrict, hb, hb']
  · rw [kummerCoord_comp_kummerScale, hb, hζ]

end Coord

end SGA.SGA1.ExposeXIII
