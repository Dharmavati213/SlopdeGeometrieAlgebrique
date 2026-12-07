/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeXIII.GaloisQuotientComparison
import SGA.SGA1.ExposeXIII.TameFundamentalGroup

/-!
# SGA 1, Exposé XIII, 2.4: tame coverings of `Ū` and change of base

Let `D = Σ div fᵢ` be a divisor of `X` with strictly normal crossings relative to `S`. Let `g : X' ⟶ X` be a
morphism such that the inverse images `f'ᵢ` of the `fᵢ` define a divisor with strictly normal crossings
relative to some `S'`. For example `X' = X ×_S S'`. Let `x̄'` be a geometric point of `X'` over a point of the
support, `x̄` its image, and `q : Ū' ⟶ Ū` the map between the complements of the divisors in the strict
localizations.

* `complementMap`: the map `q`.
* `tameCharacter_map`: the tame characters of `π₁(Ū')` and `π₁(Ū)` agree.
* `map_mem_tameKernel_iff`, `exists_map_mem_tameKernel`: `π₁(Ū') → π₁(Ū)` induces an isomorphism
  `π₁^tame(Ū') ≅ π₁^tame(Ū)`.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry IsLocalRing TopologicalSpace PreGaloisCategory

namespace SGA.SGA1.ExposeXIII

open SGA.SGA1.ExposeV SGA.SGA1.ExposeIX

variable {X X' : Scheme.{u}} {Ω : Type u} [Field Ω] [IsSepClosed Ω] (g : X' ⟶ X)
  (ξ' : Spec (.of Ω) ⟶ X') {ι : Type} [Finite ι] (f : ι → Γ(X, ⊤))

/-- The inverse images of the functions `fᵢ`. -/
noncomputable abbrev pullbackFunctions (i : ι) : Γ(X', ⊤) := g.appTop (f i)

omit [IsSepClosed Ω] [Finite ι] in
lemma mem_zeroLocus_pullbackFunctions_iff (i : ι) :
    ξ'.imagePoint ∈ X'.zeroLocus {pullbackFunctions g f i} ↔
      (ξ' ≫ g).imagePoint ∈ X.zeroLocus {f i} := by
  rw [mem_zeroLocus_appTop_iff, ← Scheme.Hom.imagePoint_comp]

omit [IsSepClosed Ω] [Finite ι] in
lemma mem_iUnion_zeroLocus_pullbackFunctions (h : (ξ' ≫ g).imagePoint ∈ ⋃ i, X.zeroLocus {f i}) :
    ξ'.imagePoint ∈ ⋃ i, X'.zeroLocus {pullbackFunctions g f i} := by
  obtain ⟨i, hi⟩ := Set.mem_iUnion.mp h
  exact Set.mem_iUnion.mpr ⟨i, (mem_zeroLocus_pullbackFunctions_iff g ξ' f i).mpr hi⟩

/-- `I(x)` and `I(x')` are the same. -/
def indexMap : {i | (ξ' ≫ g).imagePoint ∈ X.zeroLocus {f i}} ≃
    {i | ξ'.imagePoint ∈ X'.zeroLocus {pullbackFunctions g f i}} where
  toFun i := ⟨i.1, (mem_zeroLocus_pullbackFunctions_iff g ξ' f i.1).mpr i.2⟩
  invFun i := ⟨i.1, (mem_zeroLocus_pullbackFunctions_iff g ξ' f i.1).mp i.2⟩

/-- The map of strict localizations. -/
noncomputable abbrev tameComparisonHom : (ξ' ≫ g).strictLocalization ⟶ ξ'.strictLocalization :=
  Spec.preimage (g.strictLocalizationMap ξ')

omit [IsSepClosed Ω] in
lemma specMap_tameComparisonHom : Spec.map (tameComparisonHom g ξ') = g.strictLocalizationMap ξ' :=
  Spec.map_preimage _

omit [IsSepClosed Ω] [Finite ι] in
lemma tameComparisonHom_toStrictLocalizationTop (i : ι) :
    tameComparisonHom g ξ' (toStrictLocalizationTop (ξ' ≫ g) (f i)) =
      toStrictLocalizationTop ξ' (pullbackFunctions g f i) :=
  strictLocalizationMap_toStrictLocalizationTop g ξ' _ (specMap_tameComparisonHom g ξ') (f i)

lemma isLocalHom_tameComparisonHom : IsLocalHom (tameComparisonHom g ξ').hom :=
  isLocalHom_strictLocalizationHom g ξ'

lemma isUnit_natCast_tameComparisonHom_iff (n : ℕ) :
    IsUnit (n : ξ'.strictLocalization) ↔ IsUnit (n : (ξ' ≫ g).strictLocalization) := by
  have := isLocalHom_tameComparisonHom g ξ'
  rw [← isUnit_map_iff (tameComparisonHom g ξ').hom, map_natCast]

omit [IsSepClosed Ω] in
lemma mem_complementOpens_iff (z : Spec ξ'.strictLocalization) :
    g.strictLocalizationMap ξ' z ∈ complementOpens (ξ' ≫ g) f ↔
      z ∈ complementOpens ξ' (pullbackFunctions g f) := by
  change (g.strictLocalizationMap ξ' ≫ (ξ' ≫ g).fromSpecStrictLocalization) z ∈
      (⨅ i, X.basicOpen (f i) : X.Opens) ↔
    ξ'.fromSpecStrictLocalization z ∈ (⨅ i, X'.basicOpen (pullbackFunctions g f i) : X'.Opens)
  rw [Scheme.Hom.strictLocalizationMap_fromSpecStrictLocalization, ← SetLike.mem_coe, ← SetLike.mem_coe,
    Opens.coe_iInf, Opens.coe_iInf, Set.mem_iInter, Set.mem_iInter]
  refine forall_congr' fun i ↦ ?_
  rw [pullbackFunctions, ← Scheme.preimage_basicOpen_top]
  rfl

/-- The map `Ū' ⟶ Ū`. -/
noncomputable def complementMap : (complementOpens ξ' (pullbackFunctions g f) : Scheme.{u}) ⟶
    (complementOpens (ξ' ≫ g) f : Scheme.{u}) :=
  IsOpenImmersion.lift (complementOpens (ξ' ≫ g) f).ι
    ((complementOpens ξ' (pullbackFunctions g f)).ι ≫ g.strictLocalizationMap ξ') (by
      rw [Scheme.Opens.range_ι]
      rintro _ ⟨z, rfl⟩
      exact (mem_complementOpens_iff g ξ' f _).mpr z.2)

omit [IsSepClosed Ω] in
lemma complementMap_ι : complementMap g ξ' f ≫ (complementOpens (ξ' ≫ g) f).ι =
    (complementOpens ξ' (pullbackFunctions g f)).ι ≫ g.strictLocalizationMap ξ' :=
  IsOpenImmersion.lift_fac _ _ _

section Kummer

variable (n : ℕ)

/-- The map of Kummer algebras, `Tᵢ ↦ Tᵢ`. -/
noncomputable def kummerComparisonAlg :
    relativeAbhyankarRing (ξ' ≫ g) f {i | (ξ' ≫ g).imagePoint ∈ X.zeroLocus {f i}} (fun _ ↦ n) →+*
      relativeAbhyankarRing ξ' (pullbackFunctions g f)
        {i | ξ'.imagePoint ∈ X'.zeroLocus {pullbackFunctions g f i}} (fun _ ↦ n) :=
  letI : Algebra (ξ' ≫ g).strictLocalization (relativeAbhyankarRing ξ' (pullbackFunctions g f)
      {i | ξ'.imagePoint ∈ X'.zeroLocus {pullbackFunctions g f i}} (fun _ ↦ n)) :=
    ((algebraMap ξ'.strictLocalization _).comp (tameComparisonHom g ξ').hom).toAlgebra
  (KummerAlgebra.lift (fun i ↦ KummerAlgebra.T (fun _ ↦ n)
    (fun i : {i | ξ'.imagePoint ∈ X'.zeroLocus {pullbackFunctions g f i}} ↦
      toStrictLocalizationTop ξ' (pullbackFunctions g f i)) (indexMap g ξ' f i)) fun i ↦ by
    rw [KummerAlgebra.T_pow]
    exact congrArg (algebraMap ξ'.strictLocalization _)
      (tameComparisonHom_toStrictLocalizationTop g ξ' f i.1).symm).toRingHom

omit [IsSepClosed Ω] [Finite ι] in
lemma kummerComparisonAlg_algebraMap (a : (ξ' ≫ g).strictLocalization) :
    kummerComparisonAlg g ξ' f n (algebraMap _ _ a) = algebraMap _ _ (tameComparisonHom g ξ' a) :=
  letI : Algebra (ξ' ≫ g).strictLocalization (relativeAbhyankarRing ξ' (pullbackFunctions g f)
      {i | ξ'.imagePoint ∈ X'.zeroLocus {pullbackFunctions g f i}} (fun _ ↦ n)) :=
    ((algebraMap ξ'.strictLocalization _).comp (tameComparisonHom g ξ').hom).toAlgebra
  AlgHom.commutes _ a

omit [IsSepClosed Ω] [Finite ι] in
lemma kummerComparisonAlg_T (i : {i | (ξ' ≫ g).imagePoint ∈ X.zeroLocus {f i}}) :
    kummerComparisonAlg g ξ' f n (KummerAlgebra.T _ _ i) =
      KummerAlgebra.T _ _ (indexMap g ξ' f i) :=
  letI : Algebra (ξ' ≫ g).strictLocalization (relativeAbhyankarRing ξ' (pullbackFunctions g f)
      {i | ξ'.imagePoint ∈ X'.zeroLocus {pullbackFunctions g f i}} (fun _ ↦ n)) :=
    ((algebraMap ξ'.strictLocalization _).comp (tameComparisonHom g ξ').hom).toAlgebra
  KummerAlgebra.lift_T _ _ _ _ i

/-- The map of Kummer coverings over `Ū' ⟶ Ū`. -/
noncomputable def kummerComparison :
    kummerOpen ξ' (f := pullbackFunctions g f) (fun _ ↦ n) ⟶ kummerOpen (ξ' ≫ g) (f := f) (fun _ ↦ n) :=
  (isPullback_morphismRestrict (kummerMap (ξ' ≫ g) (f := f) (fun _ ↦ n))
    (complementOpens (ξ' ≫ g) f)).lift (kummerRestrict ξ' (fun _ ↦ n) ≫ complementMap g ξ' f)
    ((kummerMap ξ' (f := pullbackFunctions g f) (fun _ ↦ n) ⁻¹ᵁ
      complementOpens ξ' (pullbackFunctions g f)).ι ≫
        Spec.map (CommRingCat.ofHom (kummerComparisonAlg g ξ' f n))) (by
      have h : Spec.map (CommRingCat.ofHom (kummerComparisonAlg g ξ' f n)) ≫
          kummerMap (ξ' ≫ g) (f := f) (fun _ ↦ n) =
            kummerMap ξ' (f := pullbackFunctions g f) (fun _ ↦ n) ≫ g.strictLocalizationMap ξ' := by
        rw [← specMap_tameComparisonHom]
        refine (Spec.map_comp _ _).symm.trans ((congrArg Spec.map (CommRingCat.hom_ext ?_)).trans
          (Spec.map_comp _ _))
        exact RingHom.ext fun a ↦ kummerComparisonAlg_algebraMap g ξ' f n a
      rw [Category.assoc, Category.assoc, h, complementMap_ι, morphismRestrict_ι_assoc])

omit [IsSepClosed Ω] in
lemma kummerComparison_kummerRestrict : kummerComparison g ξ' f n ≫ kummerRestrict (ξ' ≫ g) (fun _ ↦ n) =
    kummerRestrict ξ' (fun _ ↦ n) ≫ complementMap g ξ' f :=
  IsPullback.lift_fst _ _ _ _

omit [IsSepClosed Ω] in
lemma kummerComparison_ι : kummerComparison g ξ' f n ≫ (kummerMap (ξ' ≫ g) (f := f) (fun _ ↦ n) ⁻¹ᵁ
    complementOpens (ξ' ≫ g) f).ι = (kummerMap ξ' (f := pullbackFunctions g f) (fun _ ↦ n) ⁻¹ᵁ
      complementOpens ξ' (pullbackFunctions g f)).ι ≫
        Spec.map (CommRingCat.ofHom (kummerComparisonAlg g ξ' f n)) :=
  IsPullback.lift_snd _ _ _ _

variable {K : Type u} [Field K]

omit [IsSepClosed Ω] in
/-- The ring maps of a point of `Ū'` and of its image in `Ū`. -/
lemma complementPointHom_comp_complementMap
    (η' : Spec (.of K) ⟶ (complementOpens ξ' (pullbackFunctions g f) : Scheme.{u}))
    (a : (ξ' ≫ g).strictLocalization) :
    complementPointHom (ξ' ≫ g) (η' ≫ complementMap g ξ' f) a =
      complementPointHom ξ' η' (tameComparisonHom g ξ' a) := by
  have h : Spec.preimage ((η' ≫ complementMap g ξ' f) ≫ (complementOpens (ξ' ≫ g) f).ι) =
      tameComparisonHom g ξ' ≫ Spec.preimage (η' ≫ (complementOpens ξ' (pullbackFunctions g f)).ι) := by
    apply Spec.map_injective
    rw [Spec.map_comp, Spec.map_preimage, Spec.map_preimage, specMap_tameComparisonHom,
      Category.assoc, Category.assoc, complementMap_ι]
  exact congr($h a)

omit [IsSepClosed Ω] in
/-- The coordinates do not change along the map of Kummer coverings. -/
lemma kummerCoord_comp_kummerComparison
    (b : Spec (.of K) ⟶ kummerOpen ξ' (f := pullbackFunctions g f) (fun _ ↦ n))
    (i : {i | (ξ' ≫ g).imagePoint ∈ X.zeroLocus {f i}}) :
    kummerCoord (ξ' ≫ g) (b ≫ kummerComparison g ξ' f n) i = kummerCoord ξ' b (indexMap g ξ' f i) := by
  have h : CommRingCat.ofHom (kummerPointHom (ξ' ≫ g) (b ≫ kummerComparison g ξ' f n)) =
      CommRingCat.ofHom (kummerComparisonAlg g ξ' f n) ≫ CommRingCat.ofHom (kummerPointHom ξ' b) := by
    apply Spec.map_injective
    rw [Spec.map_comp, specMap_kummerPointHom, specMap_kummerPointHom, Category.assoc, Category.assoc,
      kummerComparison_ι]
  have h₁ : kummerCoord (ξ' ≫ g) (b ≫ kummerComparison g ξ' f n) i = kummerPointHom ξ' b
      (kummerComparisonAlg g ξ' f n (KummerAlgebra.T _ _ i)) :=
    congr($h (KummerAlgebra.T _ _ i))
  rw [h₁, kummerComparisonAlg_T]
  rfl

end Kummer

section Character

variable {f} {n : ℕ} {Ω' : Type u} [Field Ω'] [IsSepClosed Ω']
  (η' : Spec (.of Ω') ⟶ (complementOpens ξ' (pullbackFunctions g f) : Scheme.{u}))

/-- The map from the fibre of a Kummer covering of `Ū'` to the fibre of the Kummer covering of `Ū`. -/
noncomputable def kummerFiberMap (hn : IsUnit (n : (ξ' ≫ g).strictLocalization))
    (hn' : IsUnit (n : ξ'.strictLocalization))
    (x : (FEt.fiber Ω' η').obj (kummerFEt ξ' (pullbackFunctions g f) (fun _ ↦ n) fun _ ↦ hn')) :
    (FEt.fiber Ω' (η' ≫ complementMap g ξ' f)).obj (kummerFEt (ξ' ≫ g) f (fun _ ↦ n) fun _ ↦ hn) :=
  let α : kummerFEt ξ' (pullbackFunctions g f) (fun _ ↦ n) (fun _ ↦ hn') ⟶
      (FEt.pullback (complementMap g ξ' f)).obj (kummerFEt (ξ' ≫ g) f (fun _ ↦ n) fun _ ↦ hn) :=
    MorphismProperty.Over.homMk (pullback.lift (kummerComparison g ξ' f n) (kummerRestrict ξ' fun _ ↦ n)
      (kummerComparison_kummerRestrict g ξ' f n)) (pullback.lift_snd _ _ _)
  (FEt.pullbackFiberIso Ω' (complementMap g ξ' f) η').hom.app _ ((FEt.fiber Ω' η').map α x)

omit [IsSepClosed Ω'] in
lemma kummerFiberPoint_kummerFiberMap (hn : IsUnit (n : (ξ' ≫ g).strictLocalization))
    (hn' : IsUnit (n : ξ'.strictLocalization))
    (x : (FEt.fiber Ω' η').obj (kummerFEt ξ' (pullbackFunctions g f) (fun _ ↦ n) fun _ ↦ hn')) :
    kummerFiberPoint (ξ' ≫ g) (η' ≫ complementMap g ξ' f) (fun _ ↦ hn) (kummerFiberMap g ξ' η' hn hn' x) =
      kummerFiberPoint ξ' η' (fun _ ↦ hn') x ≫ kummerComparison g ξ' f n := by
  refine (FEt.fiberPoint_pullbackFiberIso Ω' _ _ _ _).trans ?_
  refine (congrArg (· ≫ FEt.proj _ _) (FEt.fiberPoint_map Ω' _ x)).trans ?_
  refine (Category.assoc _ _ _).trans (congrArg (kummerFiberPoint ξ' η' (fun _ ↦ hn') x ≫ ·) ?_)
  exact pullback.lift_fst _ _ _

omit [IsSepClosed Ω'] in
/-- The map of fibres is compatible with the actions of the fundamental groups. -/
lemma kummerFiberMap_smul (hn : IsUnit (n : (ξ' ≫ g).strictLocalization))
    (hn' : IsUnit (n : ξ'.strictLocalization)) (σ : etaleFundamentalGroup Ω' η')
    (x : (FEt.fiber Ω' η').obj (kummerFEt ξ' (pullbackFunctions g f) (fun _ ↦ n) fun _ ↦ hn')) :
    kummerFiberMap g ξ' η' hn hn' (σ • x) =
      etaleFundamentalGroup.map Ω' (complementMap g ξ' f) η' σ • kummerFiberMap g ξ' η' hn hn' x := by
  refine Eq.trans ?_ (autMap_smul_iso _ σ _).symm
  exact congrArg _ (mulAction_naturality _ σ _ x).symm

omit [IsSepClosed Ω'] in
include η' in
/-- The `n`-th roots of unity of the two strictly local rings are the same. -/
lemma bijective_restrictRootsOfUnity_tameComparisonHom (hn : IsUnit (n : (ξ' ≫ g).strictLocalization)) :
    Function.Bijective (restrictRootsOfUnity (tameComparisonHom g ξ').hom n) := by
  have hn' := (isUnit_natCast_tameComparisonHom_iff g ξ' n).mpr hn
  have h₁ := IsStrictlyHenselian.bijective_restrictRootsOfUnity hn
    (complementPointHom (ξ' ≫ g) (η' ≫ complementMap g ξ' f))
  have h₂ := IsStrictlyHenselian.bijective_restrictRootsOfUnity hn' (complementPointHom ξ' η')
  have h₃ : (restrictRootsOfUnity (complementPointHom ξ' η') n) ∘
      (restrictRootsOfUnity (tameComparisonHom g ξ').hom n) =
        restrictRootsOfUnity (complementPointHom (ξ' ≫ g) (η' ≫ complementMap g ξ' f)) n := by
    funext ζ
    refine Subtype.ext (Units.ext ?_)
    exact (complementPointHom_comp_complementMap g ξ' f η' _).symm
  rw [← h₃] at h₁
  exact (Function.Bijective.of_comp_iff' h₂ _).mp h₁

variable {S S' : Scheme.{u}} {p : X ⟶ S} {p' : X' ⟶ S'} (hf : IsStrictNormalCrossings p f)
  (hf' : IsStrictNormalCrossings p' (pullbackFunctions g f))
  (hξ : (ξ' ≫ g).imagePoint ∈ ⋃ i, X.zeroLocus {f i})
  [ConnectedSpace (complementOpens ξ' (pullbackFunctions g f) : Scheme.{u})]
  [ConnectedSpace (complementOpens (ξ' ≫ g) f : Scheme.{u})]

/-- The tame characters of `π₁(Ū')` and `π₁(Ū)` agree: for `σ ∈ π₁(Ū')`, the roots of unity of `σ` are the
images of those of the image of `σ` in `π₁(Ū)`. -/
theorem tameCharacter_map (σ : etaleFundamentalGroup Ω' η')
    (i : {i | (ξ' ≫ g).imagePoint ∈ X.zeroLocus {f i}})
    (hn : IsUnit (n : (ξ' ≫ g).strictLocalization)) (hn' : IsUnit (n : ξ'.strictLocalization)) :
    tameComparisonHom g ξ' ((((tameCharacter (ξ' ≫ g) (η' ≫ complementMap g ξ' f) hf hξ
        (etaleFundamentalGroup.map Ω' (complementMap g ξ' f) η' σ) i).1 ⟨n, hn⟩ :
          (ξ' ≫ g).strictLocalizationˣ)) : (ξ' ≫ g).strictLocalization) =
      (((tameCharacter ξ' η' hf' (mem_iUnion_zeroLocus_pullbackFunctions g ξ' f hξ) σ
        (indexMap g ξ' f i)).1 ⟨n, hn'⟩ : ξ'.strictLocalizationˣ) : ξ'.strictLocalization) := by
  have hξ' := mem_iUnion_zeroLocus_pullbackFunctions g ξ' f hξ
  let I' := {i | ξ'.imagePoint ∈ X'.zeroLocus {pullbackFunctions g f i}}
  obtain ⟨x⟩ := nonempty_fiber_kummerFEt ξ' η' hf' hξ' (n := fun _ : I' ↦ n) (fun _ ↦ hn')
  let ζ : rootsOfUnity n (ξ' ≫ g).strictLocalization :=
    (tameCharacter (ξ' ≫ g) (η' ≫ complementMap g ξ' f) hf hξ
      (etaleFundamentalGroup.map Ω' (complementMap g ξ' f) η' σ) i).1 ⟨n, hn⟩
  have key := kummerCharacter_eq_of_kummerCoord ξ' η' hf' hξ' (n := fun _ : I' ↦ n) (fun _ ↦ hn') σ x
    (indexMap g ξ' f i) (restrictRootsOfUnity (tameComparisonHom g ξ').hom n ζ) (by
      have h₁ := kummerCoord_smul (ξ' ≫ g) (η' ≫ complementMap g ξ' f) hf hξ (fun _ ↦ hn)
        (etaleFundamentalGroup.map Ω' (complementMap g ξ' f) η' σ) (kummerFiberMap g ξ' η' hn hn' x) i
      rw [← kummerFiberMap_smul, kummerFiberPoint_kummerFiberMap, kummerFiberPoint_kummerFiberMap,
        kummerCoord_comp_kummerComparison, kummerCoord_comp_kummerComparison,
        complementPointHom_comp_complementMap] at h₁
      exact h₁)
  exact congr((($key : ξ'.strictLocalizationˣ) : ξ'.strictLocalization)).symm

include hf hf' hξ in
/-- An element of `π₁(Ū')` goes to the kernel of `π₁(Ū) → π₁^tame(Ū)` if and only if it lies in the kernel of
`π₁(Ū') → π₁^tame(Ū')`. -/
theorem map_mem_tameKernel_iff (σ : etaleFundamentalGroup Ω' η') :
    etaleFundamentalGroup.map Ω' (complementMap g ξ' f) η' σ ∈
        tameKernel ((ξ' ≫ g).fromSpecStrictLocalization ≫ p) (complementOpens (ξ' ≫ g) f)
          (η' ≫ complementMap g ξ' f) ↔
      σ ∈ tameKernel (ξ'.fromSpecStrictLocalization ≫ p')
        (complementOpens ξ' (pullbackFunctions g f)) η' := by
  have hξ' := mem_iUnion_zeroLocus_pullbackFunctions g ξ' f hξ
  rw [← ker_tameCharacter (ξ' ≫ g) _ hf hξ, ← ker_tameCharacter ξ' η' hf' hξ', MonoidHom.mem_ker,
    MonoidHom.mem_ker]
  constructor
  · intro h
    refine funext fun i' ↦ PrimeToResidueTateModule.ext' fun n' ↦ Subtype.ext (Units.ext ?_)
    obtain ⟨i, rfl⟩ := (indexMap g ξ' f).surjective i'
    have hn := (isUnit_natCast_tameComparisonHom_iff g ξ' n'.1).mp n'.2
    refine (tameCharacter_map g ξ' η' hf hf' hξ σ i hn n'.2).symm.trans ?_
    rw [h]
    exact map_one (tameComparisonHom g ξ').hom
  · intro h
    refine funext fun i ↦ PrimeToResidueTateModule.ext' fun n' ↦ ?_
    have hn' := (isUnit_natCast_tameComparisonHom_iff g ξ' n'.1).mpr n'.2
    refine (bijective_restrictRootsOfUnity_tameComparisonHom g ξ' η' n'.2).1 (Subtype.ext (Units.ext ?_))
    refine (tameCharacter_map g ξ' η' hf hf' hξ σ i n'.2 hn').trans ?_
    rw [h]
    exact (map_one (tameComparisonHom g ξ').hom).symm

include hf hf' hξ in
/-- `π₁(Ū') → π₁^tame(Ū)` is surjective. -/
theorem exists_map_mem_tameKernel
    (σ : etaleFundamentalGroup Ω' (η' ≫ complementMap g ξ' f)) :
    ∃ σ' : etaleFundamentalGroup Ω' η',
      (etaleFundamentalGroup.map Ω' (complementMap g ξ' f) η' σ')⁻¹ * σ ∈
        tameKernel ((ξ' ≫ g).fromSpecStrictLocalization ≫ p) (complementOpens (ξ' ≫ g) f)
          (η' ≫ complementMap g ξ' f) := by
  have hξ' := mem_iUnion_zeroLocus_pullbackFunctions g ξ' f hξ
  let t := tameCharacter (ξ' ≫ g) (η' ≫ complementMap g ξ' f) hf hξ σ
  let t' (i' : {i | ξ'.imagePoint ∈ X'.zeroLocus {pullbackFunctions g f i}}) :
      PrimeToResidueTateModule ξ'.strictLocalization :=
    ⟨fun n' ↦ restrictRootsOfUnity (tameComparisonHom g ξ').hom n'.1
      ((t ((indexMap g ξ' f).symm i')).1 ⟨n'.1, (isUnit_natCast_tameComparisonHom_iff g ξ' n'.1).mp n'.2⟩),
      fun n m h ↦ by
        have h₁ := (t ((indexMap g ξ' f).symm i')).2
          ⟨n.1, (isUnit_natCast_tameComparisonHom_iff g ξ' n.1).mp n.2⟩
          ⟨m.1, (isUnit_natCast_tameComparisonHom_iff g ξ' m.1).mp m.2⟩ h
        exact (map_pow (Units.map (tameComparisonHom g ξ').hom.toMonoidHom) _ _).symm.trans
          (congrArg (Units.map (tameComparisonHom g ξ').hom.toMonoidHom) h₁)⟩
  obtain ⟨σ', hσ'⟩ := surjective_tameCharacter ξ' η' hf' hξ' t'
  refine ⟨σ', ?_⟩
  rw [← ker_tameCharacter (ξ' ≫ g) _ hf hξ, MonoidHom.mem_ker, map_mul, map_inv, inv_mul_eq_one]
  refine funext fun i ↦ PrimeToResidueTateModule.ext' fun n' ↦ ?_
  have hn' := (isUnit_natCast_tameComparisonHom_iff g ξ' n'.1).mpr n'.2
  refine (bijective_restrictRootsOfUnity_tameComparisonHom g ξ' η' n'.2).1 (Subtype.ext (Units.ext ?_))
  refine (tameCharacter_map g ξ' η' hf hf' hξ σ' i n'.2 hn').trans ?_
  rw [hσ']
  rfl

end Character

end SGA.SGA1.ExposeXIII
