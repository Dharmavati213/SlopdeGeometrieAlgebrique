/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeXIII.CurveFundamentalGroup
import SGA.SGA1.ExposeXIII.TameBaseChange
import SGA.SGA1.ExposeXIII.TameKummerTower

/-!
# SGA 1, Exposé XIII, 5.6: the tame fundamental group of `Ū`

Let `D = Σ div fᵢ` have strictly normal crossings relative to `S`, let `x̄` be a geometric point of `X` over
a point `x` of `Supp D`, `A = 𝒪^{sh}_{X,x̄}` and `Ū ⊆ Spec A` the complement of `D`. XIII 5.6 says that
the tame fundamental group of `Ū` is `∏ ℤ_ℓ(1)^{I(x)}`, over the primes `ℓ` different from the
characteristic of `κ(x)`.

* `tameCharacter`: for `σ ∈ π₁(Ū)`, the roots of unity `σ(f_i^{1/n}) / f_i^{1/n}`, for `i ∈ I(x)` and `n`
  invertible in `A`. The value is in `∏_{i ∈ I(x)} lim μ_n(A)`.
* `ker_tameCharacter`, `surjective_tameCharacter`: its kernel is the kernel of `π₁(Ū) → π₁^tame(Ū)`, and it
  is surjective.
* `tameFundamentalGroupEquiv`: the isomorphism of topological groups `π₁^tame(Ū) ≅ ∏_{i ∈ I(x)} lim μ_n(A)`.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry IsLocalRing TopologicalSpace PreGaloisCategory

namespace SGA.SGA1.ExposeXIII

open SGA.SGA1.ExposeV SGA.SGA1.ExposeIX

variable {X S : Scheme.{u}} {Ω : Type u} [Field Ω] [IsSepClosed Ω] (ξ : Spec (.of Ω) ⟶ X)
  {ι : Type} [Finite ι] {f : ι → Γ(X, ⊤)} {Ω' : Type u} [Field Ω'] [IsSepClosed Ω']
  (η : Spec (.of Ω') ⟶ (complementOpens ξ f : Scheme.{u}))

section Level

/-! ### The action of `π₁(Ū)` on the fibre of one Kummer covering -/

variable {n m : {i | ξ.imagePoint ∈ X.zeroLocus {f i}} → ℕ}
  (hn : ∀ i, IsUnit (n i : ξ.strictLocalization)) (hm : ∀ i, IsUnit (m i : ξ.strictLocalization))

/-- The point of a Kummer covering of a point of its fibre. -/
noncomputable abbrev kummerFiberPoint (x : (FEt.fiber Ω' η).obj (kummerFEt ξ f n hn)) :
    Spec (.of Ω') ⟶ kummerOpen ξ n :=
  FEt.fiberPoint Ω' x

omit [IsSepClosed Ω'] in
lemma kummerFiberPoint_comp (x : (FEt.fiber Ω' η).obj (kummerFEt ξ f n hn)) :
    kummerFiberPoint ξ η hn x ≫ kummerRestrict ξ n = η :=
  FEt.fiberPoint_comp Ω' x

omit [IsSepClosed Ω'] in
lemma kummerFiberPoint_map
    (φ : relativeAbhyankarRing ξ f _ n →ₐ[ξ.strictLocalization] relativeAbhyankarRing ξ f _ m)
    (x : (FEt.fiber Ω' η).obj (kummerFEt ξ f m hm)) :
    kummerFiberPoint ξ η hn ((FEt.fiber Ω' η).map (kummerFEtHom ξ hn hm φ) x) =
      kummerFiberPoint ξ η hm x ≫ kummerOpenHom ξ φ :=
  FEt.fiberPoint_map Ω' (kummerFEtHom ξ hn hm φ) x

omit [IsSepClosed Ω'] in
/-- Two points of the fibre of a Kummer covering differ by an automorphism `Tᵢ ↦ ζᵢ Tᵢ`. -/
lemma exists_map_kummerScale_eq (x y : (FEt.fiber Ω' η).obj (kummerFEt ξ f n hn)) :
    ∃ ζ : ∀ i, rootsOfUnity (n i) ξ.strictLocalization,
      (FEt.fiber Ω' η).map (kummerFEtHom ξ hn hn (kummerScale ξ ζ)) x = y := by
  obtain ⟨ζ, hζ, -⟩ := exists_kummerCoord_eq ξ hn (kummerFiberPoint_comp ξ η hn x)
    (kummerFiberPoint_comp ξ η hn y)
  exact ⟨ζ, FEt.fiber_ext_point Ω' ((kummerFiberPoint_map ξ η hn hn _ x).trans hζ.symm)⟩

omit [IsSepClosed Ω'] in
/-- The coordinates of the image of a point of the fibre by `Tᵢ ↦ ζᵢ Tᵢ`. -/
lemma kummerCoord_map_kummerScale (ζ : ∀ i, rootsOfUnity (n i) ξ.strictLocalization)
    (x : (FEt.fiber Ω' η).obj (kummerFEt ξ f n hn)) (i : {i | ξ.imagePoint ∈ X.zeroLocus {f i}}) :
    kummerCoord ξ (kummerFiberPoint ξ η hn
        ((FEt.fiber Ω' η).map (kummerFEtHom ξ hn hn (kummerScale ξ ζ)) x)) i =
      complementPointHom ξ η ((ζ i : ξ.strictLocalizationˣ) : ξ.strictLocalization) *
        kummerCoord ξ (kummerFiberPoint ξ η hn x) i := by
  rw [kummerFiberPoint_map, kummerCoord_comp_kummerScale, kummerFiberPoint_comp]

omit [IsSepClosed Ω'] in
lemma kummerCoord_fiber_ne_zero (x : (FEt.fiber Ω' η).obj (kummerFEt ξ f n hn))
    (i : {i | ξ.imagePoint ∈ X.zeroLocus {f i}}) : kummerCoord ξ (kummerFiberPoint ξ η hn x) i ≠ 0 :=
  kummerCoord_ne_zero ξ (fun i ↦ IsStrictlyHenselian.natCast_ne_zero (hn i)) _ i

omit [IsSepClosed Ω'] in
lemma kummerFiber_ext {x y : (FEt.fiber Ω' η).obj (kummerFEt ξ f n hn)}
    (h : ∀ i, kummerCoord ξ (kummerFiberPoint ξ η hn x) i =
      kummerCoord ξ (kummerFiberPoint ξ η hn y) i) : x = y :=
  FEt.fiber_ext_point Ω' (kummerOpen_hom_ext ξ
    ((kummerFiberPoint_comp ξ η hn x).trans (kummerFiberPoint_comp ξ η hn y).symm) h)

omit [IsSepClosed Ω'] in
/-- `σ ∈ π₁(Ū)` multiplies the coordinates of all points of the fibre of a Kummer covering by the same
roots of unity. -/
theorem exists_forall_kummerCoord_smul (hne : Nonempty ((FEt.fiber Ω' η).obj (kummerFEt ξ f n hn)))
    (σ : etaleFundamentalGroup Ω' η) :
    ∃ ζ : ∀ i, rootsOfUnity (n i) ξ.strictLocalization,
      ∀ (x : (FEt.fiber Ω' η).obj (kummerFEt ξ f n hn)) (i : {i | ξ.imagePoint ∈ X.zeroLocus {f i}}),
        kummerCoord ξ (kummerFiberPoint ξ η hn (σ • x)) i =
          complementPointHom ξ η ((ζ i : ξ.strictLocalizationˣ) : ξ.strictLocalization) *
            kummerCoord ξ (kummerFiberPoint ξ η hn x) i := by
  obtain ⟨x₀⟩ := hne
  obtain ⟨ζ, hζ⟩ := exists_map_kummerScale_eq ξ η hn x₀ (σ • x₀)
  refine ⟨ζ, fun x i ↦ ?_⟩
  obtain ⟨ζ', rfl⟩ := exists_map_kummerScale_eq ξ η hn x₀ x
  rw [mulAction_naturality, kummerCoord_map_kummerScale, ← hζ, kummerCoord_map_kummerScale,
    kummerCoord_map_kummerScale, mul_left_comm]

end Level

section Character

variable {p : X ⟶ S} (hf : IsStrictNormalCrossings p f) (hξ : ξ.imagePoint ∈ ⋃ i, X.zeroLocus {f i})

include hf hξ in
/-- `Ū` is connected. -/
lemma connectedSpace_complementOpens : ConnectedSpace (complementOpens ξ f : Scheme.{u}) := by
  let n : {i | ξ.imagePoint ∈ X.zeroLocus {f i}} → ℕ := fun _ ↦ 1
  have h₁ : ConnectedSpace (kummerOpen ξ n) :=
    connectedSpace_kummer_complement ξ _ hf hξ (fun _ ↦ one_pos) fun _ ↦ by simp [n]
  have h₂ : Surjective (kummerMap ξ n) := surjective_specMap_kummerAlgebra fun _ ↦ one_pos
  have h₃ : Surjective (kummerRestrict ξ n) := MorphismProperty.of_isPullback
    (isPullback_morphismRestrict (kummerMap ξ n) (complementOpens ξ f)).flip h₂
  exact (kummerRestrict ξ n).surjective.connectedSpace (kummerRestrict ξ n).continuous

omit [IsSepClosed Ω] in
/-- The complement of `Ū` is the inverse image of the support of the divisor. -/
lemma coe_complementOpens_compl : ((complementOpens ξ f : Set (Spec ξ.strictLocalization)))ᶜ =
    ξ.fromSpecStrictLocalization ⁻¹' ⋃ i, X.zeroLocus {f i} := by
  ext z
  rw [Set.mem_compl_iff, Set.mem_preimage, Set.mem_iUnion, not_iff_comm, not_exists]
  change _ ↔ ξ.fromSpecStrictLocalization z ∈ (⨅ i, X.basicOpen (f i) : X.Opens)
  rw [← SetLike.mem_coe, Opens.coe_iInf, Set.mem_iInter]
  refine forall_congr' fun i ↦ ?_
  simp

section Connected

variable [ConnectedSpace (complementOpens ξ f : Scheme.{u})]

include hf hξ

lemma nonempty_fiber_kummerFEt {n : {i | ξ.imagePoint ∈ X.zeroLocus {f i}} → ℕ}
    (hn : ∀ i, IsUnit (n i : ξ.strictLocalization)) :
    Nonempty ((FEt.fiber Ω' η).obj (kummerFEt ξ f n hn)) := by
  have := isConnected_kummerFEt ξ hn hf hξ
  exact nonempty_fiber_of_isConnected (FEt.fiber Ω' η) _

omit [ConnectedSpace (complementOpens ξ f : Scheme.{u})] in
/-- The Kummer coverings of `Ū` are tamely ramified (XIII 5.4). -/
theorem isTamelyRamifiedCovering_kummerFEt {n : {i | ξ.imagePoint ∈ X.zeroLocus {f i}} → ℕ}
    (hn : ∀ i, IsUnit (n i : ξ.strictLocalization)) :
    haveI : Etale (kummerFEt ξ f n hn).hom := (kummerFEt ξ f n hn).prop.2
    IsTamelyRamifiedCovering (ξ.fromSpecStrictLocalization ≫ p)
      (ξ.fromSpecStrictLocalization ⁻¹' ⋃ i, X.zeroLocus {f i}) (complementOpens ξ f)
      (Scheme.Etale.mk (kummerFEt ξ f n hn).hom) := by
  refine (isTamelyRamifiedCovering_iff_exists_kummer ξ hf hξ (kummerFEt ξ f n hn)).mpr
    ⟨n, fun i ↦ Nat.pos_of_ne_zero (IsStrictlyHenselian.natCast_ne_zero (hn i)), hn, fun v ↦ ?_⟩
  let P : Scheme.{u} := pullback (kummerRestrict ξ n) (kummerRestrict ξ n)
  obtain ⟨K, _, y, hy⟩ : ∃ (K : Type u) (_ : Field K) (y : Spec (.of K) ⟶ P), y (closedPoint K) = v :=
    ⟨_, _, geometricPointAt _ _, imagePoint_geometricPointAt _⟩
  obtain ⟨ζ, hζ, -⟩ := exists_kummerCoord_eq ξ hn (b := y ≫ pullback.snd _ _)
    (b' := y ≫ pullback.fst _ _) rfl (by
      rw [Category.assoc, Category.assoc, pullback.condition])
  let t : kummerOpen ξ n ⟶ P := pullback.lift (kummerOpenHom ξ (kummerScale ξ ζ)) (𝟙 _) (by simp)
  have ht : (y ≫ pullback.snd _ _) ≫ t = y := by
    refine pullback.hom_ext ?_ ?_
    · rw [Category.assoc, pullback.lift_fst]
      exact hζ.symm
    · rw [Category.assoc, pullback.lift_snd, Category.comp_id]
  refine ⟨t, pullback.lift_snd _ _ _, (y ≫ pullback.snd _ _) (closedPoint _), ?_⟩
  exact ((Scheme.Hom.comp_apply _ t _).symm.trans congr($ht (closedPoint K))).trans hy

/-- The roots of unity by which `σ ∈ π₁(Ū)` multiplies the coordinates of the points of a fibre. -/
noncomputable def kummerCharacter {n : {i | ξ.imagePoint ∈ X.zeroLocus {f i}} → ℕ}
    (hn : ∀ i, IsUnit (n i : ξ.strictLocalization)) (σ : etaleFundamentalGroup Ω' η) :
    ∀ i, rootsOfUnity (n i) ξ.strictLocalization :=
  (exists_forall_kummerCoord_smul ξ η hn (nonempty_fiber_kummerFEt ξ η hf hξ hn) σ).choose

lemma kummerCoord_smul {n : {i | ξ.imagePoint ∈ X.zeroLocus {f i}} → ℕ}
    (hn : ∀ i, IsUnit (n i : ξ.strictLocalization)) (σ : etaleFundamentalGroup Ω' η)
    (x : (FEt.fiber Ω' η).obj (kummerFEt ξ f n hn)) (i : {i | ξ.imagePoint ∈ X.zeroLocus {f i}}) :
    kummerCoord ξ (kummerFiberPoint ξ η hn (σ • x)) i =
      complementPointHom ξ η
        ((kummerCharacter ξ η hf hξ hn σ i : ξ.strictLocalizationˣ) : ξ.strictLocalization) *
        kummerCoord ξ (kummerFiberPoint ξ η hn x) i :=
  (exists_forall_kummerCoord_smul ξ η hn (nonempty_fiber_kummerFEt ξ η hf hξ hn) σ).choose_spec x i

/-- The roots of unity can be read on one point of the fibre. -/
lemma kummerCharacter_eq_of_kummerCoord {n : {i | ξ.imagePoint ∈ X.zeroLocus {f i}} → ℕ}
    (hn : ∀ i, IsUnit (n i : ξ.strictLocalization)) (σ : etaleFundamentalGroup Ω' η)
    (x : (FEt.fiber Ω' η).obj (kummerFEt ξ f n hn)) (i : {i | ξ.imagePoint ∈ X.zeroLocus {f i}})
    (ζ : rootsOfUnity (n i) ξ.strictLocalization)
    (h : kummerCoord ξ (kummerFiberPoint ξ η hn (σ • x)) i =
      complementPointHom ξ η ((ζ : ξ.strictLocalizationˣ) : ξ.strictLocalization) *
        kummerCoord ξ (kummerFiberPoint ξ η hn x) i) :
    kummerCharacter ξ η hf hξ hn σ i = ζ :=
  IsStrictlyHenselian.rootsOfUnity_eq_of_mul_eq (hn i) (complementPointHom ξ η)
    (kummerCoord_fiber_ne_zero ξ η hn x i) ((kummerCoord_smul ξ η hf hξ hn σ x i).symm.trans h)

lemma kummerCharacter_eq_of_smul_eq {n : {i | ξ.imagePoint ∈ X.zeroLocus {f i}} → ℕ}
    (hn : ∀ i, IsUnit (n i : ξ.strictLocalization)) (σ : etaleFundamentalGroup Ω' η)
    (x : (FEt.fiber Ω' η).obj (kummerFEt ξ f n hn))
    (ζ : ∀ i, rootsOfUnity (n i) ξ.strictLocalization)
    (h : σ • x = (FEt.fiber Ω' η).map (kummerFEtHom ξ hn hn (kummerScale ξ ζ)) x) :
    kummerCharacter ξ η hf hξ hn σ = ζ :=
  funext fun i ↦ kummerCharacter_eq_of_kummerCoord ξ η hf hξ hn σ x i (ζ i)
    (by rw [h, kummerCoord_map_kummerScale])

lemma smul_eq_map_kummerCharacter {n : {i | ξ.imagePoint ∈ X.zeroLocus {f i}} → ℕ}
    (hn : ∀ i, IsUnit (n i : ξ.strictLocalization)) (σ : etaleFundamentalGroup Ω' η)
    (x : (FEt.fiber Ω' η).obj (kummerFEt ξ f n hn)) :
    σ • x = (FEt.fiber Ω' η).map (kummerFEtHom ξ hn hn
      (kummerScale ξ (kummerCharacter ξ η hf hξ hn σ))) x :=
  kummerFiber_ext ξ η hn fun i ↦ by
    rw [kummerCoord_smul ξ η hf hξ, kummerCoord_map_kummerScale]

/-- The constant family `n`. -/
noncomputable def tameCharacterAux (σ : etaleFundamentalGroup Ω' η)
    (i : {i | ξ.imagePoint ∈ X.zeroLocus {f i}}) (n : {n : ℕ // IsUnit (n : ξ.strictLocalization)}) :
    rootsOfUnity n.1 ξ.strictLocalization :=
  kummerCharacter ξ η hf hξ (n := fun _ ↦ n.1) (fun _ ↦ n.2) σ i

/-- The tame character of `π₁(Ū)`: `σ` is sent to the roots of unity `σ(f_i^{1/n}) / f_i^{1/n}`, `i ∈ I(x)`,
`n` invertible in `𝒪^{sh}_{X,x̄}`. -/
noncomputable def tameCharacter : etaleFundamentalGroup Ω' η →*
    ({i | ξ.imagePoint ∈ X.zeroLocus {f i}} → PrimeToResidueTateModule ξ.strictLocalization) where
  toFun σ i := ⟨fun n ↦ tameCharacterAux ξ η hf hξ σ i n, fun n m h ↦ by
    let n' : {i | ξ.imagePoint ∈ X.zeroLocus {f i}} → ℕ := fun _ ↦ n.1
    let m' : {i | ξ.imagePoint ∈ X.zeroLocus {f i}} → ℕ := fun _ ↦ m.1
    obtain ⟨x⟩ := nonempty_fiber_kummerFEt ξ η hf hξ (n := m') (fun _ ↦ m.2)
    let y := (FEt.fiber Ω' η).map (kummerFEtHom ξ (n := n') (m := m') (fun _ ↦ n.2) (fun _ ↦ m.2)
      (kummerPow ξ fun _ ↦ h)) x
    let ζ := kummerCharacter ξ η hf hξ (n := m') (fun _ ↦ m.2) σ i
    have hζ : ((ζ : ξ.strictLocalizationˣ) ^ (m.1 / n.1)) ^ n.1 = 1 := by
      rw [← pow_mul, Nat.div_mul_cancel h]
      exact (mem_rootsOfUnity _ _).mp ζ.2
    have h₁ := kummerCharacter_eq_of_kummerCoord ξ η hf hξ (n := n') (fun _ ↦ n.2) σ y i
      ⟨(ζ : ξ.strictLocalizationˣ) ^ (m.1 / n.1), (mem_rootsOfUnity _ _).mpr hζ⟩ (by
        have h₂ : σ • y = (FEt.fiber Ω' η).map (kummerFEtHom ξ (n := n') (m := m') (fun _ ↦ n.2)
          (fun _ ↦ m.2) (kummerPow ξ fun _ ↦ h)) (σ • x) := mulAction_naturality _ _ _ _
        rw [h₂, kummerFiberPoint_map, kummerFiberPoint_map, kummerCoord_comp_kummerPow,
          kummerCoord_comp_kummerPow, kummerCoord_smul ξ η hf hξ, mul_pow, ← map_pow,
          Units.val_pow_eq_pow_val])
    exact congrArg Subtype.val h₁.symm⟩
  map_one' := by
    refine funext fun i ↦ PrimeToResidueTateModule.ext' fun n ↦ ?_
    obtain ⟨x⟩ := nonempty_fiber_kummerFEt ξ η hf hξ
      (n := fun _ : {i | ξ.imagePoint ∈ X.zeroLocus {f i}} ↦ n.1) (fun _ ↦ n.2)
    exact kummerCharacter_eq_of_kummerCoord ξ η hf hξ (fun _ ↦ n.2) 1 x i 1 (by
      rw [one_smul]
      simp)
  map_mul' σ τ := by
    refine funext fun i ↦ PrimeToResidueTateModule.ext' fun n ↦ ?_
    obtain ⟨x⟩ := nonempty_fiber_kummerFEt ξ η hf hξ
      (n := fun _ : {i | ξ.imagePoint ∈ X.zeroLocus {f i}} ↦ n.1) (fun _ ↦ n.2)
    exact kummerCharacter_eq_of_kummerCoord ξ η hf hξ (fun _ ↦ n.2) (σ * τ) x i
      (tameCharacterAux ξ η hf hξ σ i n * tameCharacterAux ξ η hf hξ τ i n) (by
        rw [mul_smul, kummerCoord_smul ξ η hf hξ, kummerCoord_smul ξ η hf hξ, Subgroup.coe_mul,
          Units.val_mul, map_mul, mul_assoc]
        rfl)

/-- The tame character is continuous. -/
lemma continuous_tameCharacter : Continuous (tameCharacter ξ η hf hξ) := by
  refine continuous_pi fun i ↦ PrimeToResidueTateModule.continuous_iff.mpr fun n ↦ ?_
  obtain ⟨x⟩ := nonempty_fiber_kummerFEt ξ η hf hξ
    (n := fun _ : {i | ξ.imagePoint ∈ X.zeroLocus {f i}} ↦ n.1) (fun _ ↦ n.2)
  refine (IsLocallyConstant.iff_exists_open _).mpr fun σ ↦ ?_
  refine ⟨{τ | τ • x = σ • x}, ?_, rfl, fun τ hτ ↦ ?_⟩
  · exact (isOpen_discrete {σ • x}).preimage (continuous_id.smul continuous_const)
  · exact kummerCharacter_eq_of_kummerCoord ξ η hf hξ (fun _ ↦ n.2) τ x i _ (by
      rw [show τ • x = σ • x from hτ]
      exact kummerCoord_smul ξ η hf hξ (fun _ ↦ n.2) σ x i)

/-- The tame character is surjective, as the Kummer coverings are connected. -/
theorem surjective_tameCharacter : Function.Surjective (tameCharacter ξ η hf hξ) := by
  intro t
  let N := {n : ℕ // IsUnit (n : ξ.strictLocalization)}
  let ζ (n : N) : ∀ _ : {i | ξ.imagePoint ∈ X.zeroLocus {f i}}, rootsOfUnity n.1 ξ.strictLocalization :=
    fun i ↦ (t i).1 n
  let x (n : N) : (FEt.fiber Ω' η).obj (kummerFEt ξ f (fun _ ↦ n.1) fun _ ↦ n.2) :=
    (nonempty_fiber_kummerFEt ξ η hf hξ (n := fun _ ↦ n.1) fun _ ↦ n.2).some
  let y (n : N) := (FEt.fiber Ω' η).map
    (kummerFEtHom ξ (n := fun _ ↦ n.1) (fun _ ↦ n.2) (fun _ ↦ n.2) (kummerScale ξ (ζ n))) (x n)
  let C (n : N) : Set (etaleFundamentalGroup Ω' η) := {σ | σ • x n = y n}
  have hC (n : N) (σ) : σ ∈ C n ↔ ∀ i, (tameCharacter ξ η hf hξ σ i).1 n = (t i).1 n := by
    constructor
    · intro h i
      exact congrFun (kummerCharacter_eq_of_smul_eq ξ η hf hξ (fun _ ↦ n.2) σ (x n) (ζ n) h) i
    · intro h
      have h₁ : kummerCharacter ξ η hf hξ (n := fun _ ↦ n.1) (fun _ ↦ n.2) σ = ζ n := funext h
      change σ • x n = y n
      rw [smul_eq_map_kummerCharacter ξ η hf hξ, h₁]
  have hclosed (n : N) : IsClosed (C n) :=
    (isClosed_discrete {y n}).preimage (continuous_id.smul continuous_const)
  have hne (n : N) : (C n).Nonempty := by
    have := isConnected_kummerFEt ξ (n := fun _ : {i | ξ.imagePoint ∈ X.zeroLocus {f i}} ↦ n.1)
      (fun _ ↦ n.2) hf hξ
    exact MulAction.exists_smul_eq (etaleFundamentalGroup Ω' η) (x n) (y n)
  have hdir : Directed (· ⊇ ·) C := by
    intro n m
    refine ⟨⟨n.1 * m.1, by rw [Nat.cast_mul]; exact n.2.mul m.2⟩, fun σ hσ ↦ ?_, fun σ hσ ↦ ?_⟩
    all_goals
      rw [hC] at hσ ⊢
      intro i
    · rw [← Subtype.val_inj, ← (tameCharacter ξ η hf hξ σ i).2 n ⟨n.1 * m.1, _⟩ (dvd_mul_right _ _),
        ← (t i).2 n ⟨n.1 * m.1, _⟩ (dvd_mul_right _ _), hσ]
    · rw [← Subtype.val_inj, ← (tameCharacter ξ η hf hξ σ i).2 m ⟨n.1 * m.1, _⟩ (dvd_mul_left _ _),
        ← (t i).2 m ⟨n.1 * m.1, _⟩ (dvd_mul_left _ _), hσ]
  have hN : Nonempty N := ⟨⟨1, by simp⟩⟩
  obtain ⟨σ, hσ⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed C hdir hne
    (fun n ↦ (hclosed n).isCompact) hclosed
  rw [Set.mem_iInter] at hσ
  exact ⟨σ, funext fun i ↦ PrimeToResidueTateModule.ext' fun n ↦ (hC n σ).1 (hσ n) i⟩

/-- The kernel of the tame character is the kernel of `π₁(Ū) → π₁^tame(Ū)`: an étale covering of `Ū` is
tamely ramified if and only if it becomes trivial over some Kummer covering. -/
theorem ker_tameCharacter : (tameCharacter ξ η hf hξ).ker =
    tameKernel (ξ.fromSpecStrictLocalization ≫ p) (complementOpens ξ f) η := by
  ext σ
  simp only [MonoidHom.mem_ker, tameKernel, Subgroup.mem_iInf, MulAction.mem_stabilizer_iff]
  constructor
  · intro hσ E hE s
    rw [coe_complementOpens_compl ξ] at hE
    obtain ⟨n, hn0, hn, hsec⟩ := (isTamelyRamifiedCovering_iff_exists_kummer ξ hf hξ E).mp hE
    let _ : Fintype {i | ξ.imagePoint ∈ X.zeroLocus {f i}} := Fintype.ofFinite _
    have hN : IsUnit ((∏ i, n i : ℕ) : ξ.strictLocalization) := by
      rw [Nat.cast_prod]
      exact IsUnit.prod_univ_iff.mpr hn
    let N : {n : ℕ // IsUnit (n : ξ.strictLocalization)} := ⟨∏ i, n i, hN⟩
    let n' : {i | ξ.imagePoint ∈ X.zeroLocus {f i}} → ℕ := fun _ ↦ N.1
    obtain ⟨e, he⟩ := exists_kummerOpen_hom ξ (f := f) (n := n) (m := n') fun i ↦
      Finset.dvd_prod_of_mem n (Finset.mem_univ i)
    have hsec' : HasSections (pullback.snd E.hom (kummerRestrict ξ n')) :=
      hsec.pullback_snd_of_comp e he
    obtain ⟨x⟩ := nonempty_fiber_kummerFEt ξ η hf hξ (n := n') (fun _ ↦ hN)
    have hx : σ • x = x := by
      refine kummerFiber_ext ξ η (fun _ ↦ hN) fun i ↦ ?_
      have h₁ : kummerCharacter ξ η hf hξ (n := n') (fun _ ↦ hN) σ i = 1 :=
        congr(($hσ i).1 N)
      rw [kummerCoord_smul ξ η hf hξ, h₁]
      simp
    -- the section of `E` over the Kummer covering through `(s, x)`
    let w : Spec (.of Ω') ⟶ pullback E.hom (kummerRestrict ξ n') :=
      pullback.lift (FEt.fiberPoint Ω' s) (kummerFiberPoint ξ η (fun _ ↦ hN) x)
        ((FEt.fiberPoint_comp Ω' s).trans (kummerFiberPoint_comp ξ η (fun _ ↦ hN) x).symm)
    obtain ⟨t, ht, z, hz⟩ := hsec' (w (closedPoint Ω'))
    have hEet : Etale E.hom := E.prop.2
    have hw : kummerFiberPoint ξ η (fun _ ↦ hN) x ≫ t = w := by
      refine comp_section_eq (pullback.snd E.hom (kummerRestrict ξ n')) ht (pullback.lift_snd _ _ _) ?_
      rintro _ ⟨a, rfl⟩
      exact ⟨z, hz.trans (congrArg w (Subsingleton.elim (α := PrimeSpectrum Ω') _ _))⟩
    have hτ₀ : (t ≫ pullback.fst E.hom (kummerRestrict ξ n')) ≫ E.hom = kummerRestrict ξ n' := by
      rw [Category.assoc, pullback.condition, reassoc_of% ht]
    let τ : kummerFEt ξ f n' (fun _ ↦ hN) ⟶ E :=
      MorphismProperty.Over.homMk (t ≫ pullback.fst E.hom (kummerRestrict ξ n')) hτ₀
    have hτ : (FEt.fiber Ω' η).map τ x = s := by
      refine FEt.fiber_ext_point Ω' ((FEt.fiberPoint_map Ω' τ x).trans ?_)
      change kummerFiberPoint ξ η (fun _ ↦ hN) x ≫ t ≫ pullback.fst _ _ = _
      rw [reassoc_of% hw]
      exact pullback.lift_fst _ _ _
    rw [← hτ, mulAction_naturality, hx]
  · intro hσ
    refine funext fun i ↦ PrimeToResidueTateModule.ext' fun n ↦ ?_
    obtain ⟨x⟩ := nonempty_fiber_kummerFEt ξ η hf hξ
      (n := fun _ : {i | ξ.imagePoint ∈ X.zeroLocus {f i}} ↦ n.1) (fun _ ↦ n.2)
    refine kummerCharacter_eq_of_kummerCoord ξ η hf hξ (fun _ ↦ n.2) σ x i 1 ?_
    rw [hσ _ (by
      rw [coe_complementOpens_compl ξ]
      exact isTamelyRamifiedCovering_kummerFEt ξ hf hξ fun _ ↦ n.2) x]
    simp

/-- The kernel of `π₁(Ū) → π₁^tame(Ū)` is a normal subgroup. -/
lemma normal_tameKernel :
    (tameKernel (ξ.fromSpecStrictLocalization ≫ p) (complementOpens ξ f) η).Normal := by
  rw [← ker_tameCharacter ξ η hf hξ]
  infer_instance

/-- XIII 5.6: the tame fundamental group of `Ū`. With `A = 𝒪^{sh}_{X,x̄}`, the quotient `π₁^tame(Ū)` of
`π₁(Ū)` is isomorphic, as a topological group, to the product over `i ∈ I(x)` of the groups `lim μ_n(A)`,
over the `n` invertible in `A`, i.e. prime to the characteristic of `κ(x)`. The isomorphism is canonical:
it sends `σ` to the roots of unity by which `σ` multiplies the `n`-th roots of the `fᵢ`
(`tameFundamentalGroupEquiv_mk`, `kummerCoord_smul`).

SGA writes the group as `∏_{ℓ ≠ p} ℤ_ℓ[1]^{I(x)}`. Here `∏_{ℓ ≠ p} ℤ_ℓ[1]` is the limit `lim μ_n(A)`. The
point `x` is assumed to lie on `Supp D`; otherwise `Ū = X̄` and both groups are trivial. The base `S` is
arbitrary. -/
noncomputable def tameFundamentalGroupEquiv :
    haveI := normal_tameKernel ξ η hf hξ
    (etaleFundamentalGroup Ω' η ⧸ tameKernel (ξ.fromSpecStrictLocalization ≫ p) (complementOpens ξ f) η) ≃ₜ*
      ({i | ξ.imagePoint ∈ X.zeroLocus {f i}} → PrimeToResidueTateModule ξ.strictLocalization) :=
  haveI := normal_tameKernel ξ η hf hξ
  let e : (etaleFundamentalGroup Ω' η ⧸
      tameKernel (ξ.fromSpecStrictLocalization ≫ p) (complementOpens ξ f) η) ≃*
      ({i | ξ.imagePoint ∈ X.zeroLocus {f i}} → PrimeToResidueTateModule ξ.strictLocalization) :=
    (QuotientGroup.quotientMulEquivOfEq (ker_tameCharacter ξ η hf hξ).symm).trans
      (QuotientGroup.quotientKerEquivOfSurjective _ (surjective_tameCharacter ξ η hf hξ))
  have he : Continuous e :=
    continuous_coinduced_dom.mpr (continuous_tameCharacter ξ η hf hξ)
  { e with
    continuous_toFun := he
    continuous_invFun := (Continuous.homeoOfEquivCompactToT2 (f := e.toEquiv) he).continuous_symm }

lemma tameFundamentalGroupEquiv_mk (σ : etaleFundamentalGroup Ω' η) :
    tameFundamentalGroupEquiv ξ η hf hξ (QuotientGroup.mk σ) = tameCharacter ξ η hf hξ σ :=
  rfl

end Connected

end Character

end SGA.SGA1.ExposeXIII
