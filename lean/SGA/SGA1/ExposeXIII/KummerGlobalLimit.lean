/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeXIII.KummerUniversalCovering
import SGA.SGA1.ExposeXIII.TameKummerSections
import SGA.SGA1.ExposeXIII.TameKummerStratum

/-!
# SGA 1, Exposé XIII, 5.6.1: one limit of Kummer coverings for a whole stratum

Let `D = Σ div fᵢ` be a divisor of `X` with strictly normal crossings relative to `S`, `U` its complement, and `I` a set of indices. Let
`X_I` be the set of points where the `fᵢ` that vanish are exactly those with `i ∈ I`. Let `K` be a field of characteristic `p`.

* `globalKummerTower f I K`: the coverings `U[Tᵢ]/(Tᵢⁿ - fᵢ)`, `i ∈ I`, for the integers `n` prime to `p`.
* `exists_isLimit_kummerTower_of_global`: at a geometric point of `X_I` of characteristic `p`, the inverse image on `Ū` of the limit `Ũ_I` of
  these coverings is the limit `Ũ` of 5.6.
* `connectedSpace_globalKummerLimit`, `hasSections_globalKummerLimit`: 5.6.1. This inverse image is connected, and every tame covering of `Ū`
  splits over it.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry Opposite IsLocalRing TopologicalSpace TensorProduct

-- See the comment in `SGA.Foundations.Etale.Functoriality`.
set_option backward.isDefEq.respectTransparency false

namespace SGA.SGA1.ExposeXIII

open SGA.SGA1.ExposeV

section Algebra

variable {B : Type u} [CommRing B] {J : Type} (b : J → B)

/-- The map of Kummer algebras `Tᵢ ↦ Tᵢ ^ (n / m)`, for `m ∣ n`. -/
noncomputable def kummerAlgebraPow {n m : ℕ} (h : m ∣ n) : KummerAlgebra (fun _ : J ↦ m) b →ₐ[B] KummerAlgebra (fun _ : J ↦ n) b :=
  KummerAlgebra.lift (fun i ↦ KummerAlgebra.T _ _ i ^ (n / m)) fun i ↦ by rw [← pow_mul, Nat.div_mul_cancel h, KummerAlgebra.T_pow]

lemma kummerAlgebraPow_T {n m : ℕ} (h : m ∣ n) (i : J) : kummerAlgebraPow b h (KummerAlgebra.T _ _ i) = KummerAlgebra.T _ _ i ^ (n / m) :=
  KummerAlgebra.lift_T _ _ _ _ _

lemma kummerAlgebraPow_self {n : ℕ} (hn : 0 < n) : kummerAlgebraPow b (dvd_refl n) = AlgHom.id _ _ :=
  KummerAlgebra.algHom_ext fun i ↦ by
    rw [kummerAlgebraPow_T, Nat.div_self hn, pow_one]
    rfl

lemma kummerAlgebraPow_comp {n m l : ℕ} (hm : 0 < m) (h : m ∣ n) (h' : l ∣ m) :
    (kummerAlgebraPow b h).comp (kummerAlgebraPow b h') = kummerAlgebraPow b (h'.trans h) := KummerAlgebra.algHom_ext fun i ↦ by
  have h₁ : n / m * (m / l) = n / l := by
    obtain ⟨k, rfl⟩ := h
    obtain ⟨j, rfl⟩ := h'
    have hl : 0 < l := Nat.pos_of_mul_pos_right hm
    rw [Nat.mul_div_cancel_left _ hm, Nat.mul_div_cancel_left _ hl, mul_assoc, Nat.mul_div_cancel_left _ hl, mul_comm]
  rw [AlgHom.comp_apply, kummerAlgebraPow_T, map_pow, kummerAlgebraPow_T, kummerAlgebraPow_T, ← pow_mul, h₁]

/-- A ring homomorphism `B → A` induces a homomorphism of Kummer algebras. -/
lemma exists_kummerAlgebraMap {A : Type u} [CommRing A] (ψ : B →+* A) (m : J → ℕ) :
    ∃ φ : KummerAlgebra m b →+* KummerAlgebra m fun i ↦ ψ (b i), (∀ x : B, φ (algebraMap B _ x) = algebraMap A _ (ψ x)) ∧
      ∀ i, φ (KummerAlgebra.T _ _ i) = KummerAlgebra.T _ _ i := by
  let _ : Algebra B (KummerAlgebra m fun i ↦ ψ (b i)) := ((algebraMap A (KummerAlgebra m fun i ↦ ψ (b i))).comp ψ).toAlgebra
  have hT (i : J) : (KummerAlgebra.T m (fun i ↦ ψ (b i)) i) ^ m i = algebraMap B (KummerAlgebra m fun i ↦ ψ (b i)) (b i) := KummerAlgebra.T_pow _ _ i
  let φ := KummerAlgebra.lift (f := b) (n := m) _ hT
  exact ⟨φ.toRingHom, fun x ↦ φ.commutes x, fun i ↦ KummerAlgebra.lift_T _ _ _ _ i⟩

end Algebra

section Tower

variable {X : Scheme.{u}} {ι : Type} (f : ι → Γ(X, ⊤)) (I : Set ι)

/-- The map `X[Tᵢ]/(Tᵢⁿ - fᵢ) ⟶ X[Tᵢ]/(Tᵢᵐ - fᵢ)`, `Tᵢ ↦ Tᵢ ^ (n / m)`, for `m ∣ n`. -/
noncomputable def globalKummerPow {n m : ℕ} (h : m ∣ n) : globalKummer f I (fun _ ↦ n) ⟶ globalKummer f I (fun _ ↦ m) :=
  pullback.lift (pullback.fst _ _) (pullback.snd _ _ ≫ Spec.map (CommRingCat.ofHom (kummerAlgebraPow (fun i : I ↦ f i) h).toRingHom)) (by
    have h₁ : Spec.map (CommRingCat.ofHom (kummerAlgebraPow (fun i : I ↦ f i) h).toRingHom) ≫
        Spec.map (CommRingCat.ofHom (algebraMap Γ(X, ⊤) (KummerAlgebra (fun _ ↦ m) fun i : I ↦ f i))) =
          Spec.map (CommRingCat.ofHom (algebraMap Γ(X, ⊤) (KummerAlgebra (fun _ ↦ n) fun i : I ↦ f i))) := by
      rw [← Spec.map_comp]
      refine congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext fun x ↦ ?_))
      exact (kummerAlgebraPow (fun i : I ↦ f i) h).commutes x
    rw [Category.assoc, h₁]
    exact pullback.condition)

lemma globalKummerPow_fst {n m : ℕ} (h : m ∣ n) : globalKummerPow f I h ≫ globalKummerMap f I (fun _ ↦ m) = globalKummerMap f I fun _ ↦ n :=
  pullback.lift_fst _ _ _

lemma globalKummerPow_snd {n m : ℕ} (h : m ∣ n) : globalKummerPow f I h ≫ pullback.snd X.toSpecΓ
      (Spec.map (CommRingCat.ofHom (algebraMap Γ(X, ⊤) (KummerAlgebra (fun _ ↦ m) fun i : I ↦ f i)))) =
    pullback.snd _ _ ≫ Spec.map (CommRingCat.ofHom (kummerAlgebraPow (fun i : I ↦ f i) h).toRingHom) := pullback.lift_snd _ _ _

lemma globalKummerPow_self {n : ℕ} (hn : 0 < n) : globalKummerPow f I (dvd_refl n) = 𝟙 _ := by
  apply pullback.hom_ext
  · rw [globalKummerPow_fst, Category.id_comp]
  · rw [globalKummerPow_snd, kummerAlgebraPow_self _ hn, Category.id_comp]
    exact (congrArg (_ ≫ ·) (Spec.map_id _)).trans (Category.comp_id _)

lemma globalKummerPow_comp {n m l : ℕ} (hm : 0 < m) (h : m ∣ n) (h' : l ∣ m) :
    globalKummerPow f I h ≫ globalKummerPow f I h' = globalKummerPow f I (h'.trans h) := by
  apply pullback.hom_ext
  · rw [Category.assoc, globalKummerPow_fst, globalKummerPow_fst, globalKummerPow_fst]
  · rw [Category.assoc, globalKummerPow_snd, ← Category.assoc, globalKummerPow_snd, globalKummerPow_snd, ← kummerAlgebraPow_comp _ hm h h', Category.assoc,
      ← Spec.map_comp]
    rfl

/-- The part `U[Tᵢ]/(Tᵢⁿ - fᵢ)` over the complement `U` of the divisor. -/
noncomputable abbrev globalKummerOpen (n : ℕ) : Scheme.{u} := pullback (globalKummerMap f I fun _ ↦ n) (⨅ i, X.basicOpen (f i) : X.Opens).ι

/-- The map from `U[Tᵢ]/(Tᵢⁿ - fᵢ)` to `U`. -/
noncomputable abbrev globalKummerOpenMap (n : ℕ) : globalKummerOpen f I n ⟶ (⨅ i, X.basicOpen (f i) : X.Opens) := pullback.snd _ _

/-- The maps `U[Tᵢ]/(Tᵢⁿ - fᵢ) ⟶ U[Tᵢ]/(Tᵢᵐ - fᵢ)`, for `m ∣ n`. -/
noncomputable def globalKummerOpenPow {n m : ℕ} (h : m ∣ n) : globalKummerOpen f I n ⟶ globalKummerOpen f I m :=
  pullback.lift (pullback.fst _ _ ≫ globalKummerPow f I h) (pullback.snd _ _) (by
    rw [Category.assoc, globalKummerPow_fst]
    exact pullback.condition)

lemma globalKummerOpenPow_fst {n m : ℕ} (h : m ∣ n) :
    globalKummerOpenPow f I h ≫ pullback.fst (globalKummerMap f I fun _ ↦ m) (⨅ i, X.basicOpen (f i) : X.Opens).ι = pullback.fst _ _ ≫ globalKummerPow f I h :=
  pullback.lift_fst _ _ _

lemma globalKummerOpenPow_snd {n m : ℕ} (h : m ∣ n) : globalKummerOpenPow f I h ≫ globalKummerOpenMap f I m = globalKummerOpenMap f I n :=
  pullback.lift_snd _ _ _

variable (K : Type u) [Field K]

/-- XIII 5.6.1: the coverings `U[Tᵢ]/(Tᵢⁿ - fᵢ)` of `U`, `i ∈ I`, for the integers `n` invertible in the field `K`, as a diagram of schemes. If `K` has characteristic `p`, these are
the integers prime to `p`. (SGA takes families `nᵢ`. The families with equal `nᵢ` are cofinal, so the limit is the same.) -/
noncomputable def globalKummerTower : KummerTowerIndex K ⥤ Scheme.{u} where
  obj a := globalKummerOpen f I a.num
  map {_ _} g := globalKummerOpenPow f I (leOfHom g)
  map_id a := by
    have hpos : 0 < a.num := Nat.pos_of_ne_zero fun h₀ ↦ a.isUnit_num.ne_zero (by rw [h₀, Nat.cast_zero])
    apply pullback.hom_ext
    · rw [globalKummerOpenPow_fst, Category.id_comp, globalKummerPow_self f I hpos, Category.comp_id]
    · rw [globalKummerOpenPow_snd, Category.id_comp]
  map_comp {a b c} g h := by
    have hpos : 0 < b.num := Nat.pos_of_ne_zero fun h₀ ↦ b.isUnit_num.ne_zero (by rw [h₀, Nat.cast_zero])
    apply pullback.hom_ext
    · rw [globalKummerOpenPow_fst, Category.assoc, globalKummerOpenPow_fst, ← Category.assoc, globalKummerOpenPow_fst, Category.assoc,
        globalKummerPow_comp f I hpos]
    · rw [globalKummerOpenPow_snd, Category.assoc, globalKummerOpenPow_snd, globalKummerOpenPow_snd]

/-- The maps from the coverings to `U`. -/
noncomputable def globalKummerTowerHom :
    globalKummerTower f I K ⟶ (Functor.const _).obj ((⨅ i, X.basicOpen (f i) : X.Opens) : Scheme.{u}) where
  app a := globalKummerOpenMap f I a.num
  naturality _ _ _ := (globalKummerOpenPow_snd f I _).trans (Category.comp_id _).symm

end Tower

section Comparison

variable {X : Scheme.{u}} {ι : Type} (f : ι → Γ(X, ⊤)) {Ω : Type u} [Field Ω] (ξ : Spec (.of Ω) ⟶ X)

/-- The map from `Ū` to `U`. -/
noncomputable abbrev complementToGlobal : (complementOpens ξ f : Scheme.{u}) ⟶ (⨅ i, X.basicOpen (f i) : X.Opens) :=
  ξ.fromSpecStrictLocalization ∣_ ⨅ i, X.basicOpen (f i)

/-- The maps from the local Kummer coverings to the global ones. The squares are cartesian, and the maps are compatible with the changes of exponent. -/
theorem exists_kummerOpen_to_global : ∃ l : ∀ n : ℕ, kummerOpen ξ (f := f) (fun _ ↦ n) ⟶ globalKummerOpen f {i | ξ.imagePoint ∈ X.zeroLocus {f i}} n,
    (∀ n, IsPullback (l n) (kummerRestrict ξ fun _ ↦ n) (globalKummerOpenMap f _ n) (complementToGlobal f ξ)) ∧
      ∀ {n m : ℕ} (h : m ∣ n), kummerOpenHom ξ (kummerPowHom ξ f h) ≫ l m = l n ≫ globalKummerOpenPow f _ h := by
  let I : Set ι := {i | ξ.imagePoint ∈ X.zeroLocus {f i}}
  let ψ : Γ(X, ⊤) ⟶ ξ.strictLocalization := ξ.fromSpecStrictLocalization.appTop ≫ (Scheme.ΓSpecIso ξ.strictLocalization).hom
  have hψ : Spec.map ψ = ξ.fromSpecStrictLocalization ≫ X.toSpecΓ := by
    rw [Spec.map_comp, SpecMap_ΓSpecIso_hom, Scheme.toSpecΓ_naturality]
  choose φ hφB hφT using fun n : ℕ ↦ exists_kummerAlgebraMap (fun i : I ↦ f i) ψ.hom (fun _ ↦ n)
  let R (n : ℕ) := KummerAlgebra (fun _ ↦ n) fun i : I ↦ toStrictLocalizationTop ξ (f i)
  let φ' (n : ℕ) : KummerAlgebra (fun _ ↦ n) (fun i : I ↦ f i) →+* R n := φ n
  have hsq (n : ℕ) : IsPullback (Spec.map (CommRingCat.ofHom (φ' n))) (Spec.map (CommRingCat.ofHom (algebraMap ξ.strictLocalization (R n))))
      (Spec.map (CommRingCat.ofHom (algebraMap Γ(X, ⊤) (KummerAlgebra (fun _ ↦ n) fun i : I ↦ f i)))) (Spec.map ψ) :=
    isPullback_SpecMap_of_isPushout _ _ _ _ (isPushout_kummerAlgebra ψ (Equiv.refl I) n (fun i ↦ rfl) (φ' n) (hφB n) (hφT n))
  -- the maps over `X`
  have hw (n : ℕ) : (Spec.map (CommRingCat.ofHom (algebraMap ξ.strictLocalization (R n))) ≫ ξ.fromSpecStrictLocalization) ≫ X.toSpecΓ =
      Spec.map (CommRingCat.ofHom (φ' n)) ≫ Spec.map (CommRingCat.ofHom (algebraMap Γ(X, ⊤) (KummerAlgebra (fun _ ↦ n) fun i : I ↦ f i))) := by
    rw [Category.assoc, ← hψ]
    exact (hsq n).w.symm
  let l₀ (n : ℕ) : Spec (.of (R n)) ⟶ globalKummer f I (fun _ ↦ n) := pullback.lift _ _ (hw n)
  have hl₁ (n : ℕ) : l₀ n ≫ globalKummerMap f I (fun _ ↦ n) =
      Spec.map (CommRingCat.ofHom (algebraMap ξ.strictLocalization (R n))) ≫ ξ.fromSpecStrictLocalization := pullback.lift_fst _ _ _
  have hl₂ (n : ℕ) : l₀ n ≫ pullback.snd X.toSpecΓ (Spec.map (CommRingCat.ofHom (algebraMap Γ(X, ⊤) (KummerAlgebra (fun _ ↦ n) fun i : I ↦ f i)))) =
      Spec.map (CommRingCat.ofHom (φ' n)) := pullback.lift_snd _ _ _
  have hl (n : ℕ) : IsPullback (l₀ n) (Spec.map (CommRingCat.ofHom (algebraMap ξ.strictLocalization (R n)))) (globalKummerMap f I fun _ ↦ n)
      ξ.fromSpecStrictLocalization := by
    refine IsPullback.of_right (h₁₂ := pullback.snd X.toSpecΓ _) (h₂₂ := X.toSpecΓ)
      (v₁₃ := Spec.map (CommRingCat.ofHom (algebraMap Γ(X, ⊤) (KummerAlgebra (fun _ ↦ n) fun i : I ↦ f i)))) ?_ (hl₁ n) (IsPullback.of_hasPullback _ _).flip
    rw [hl₂, ← hψ]
    exact hsq n
  have hl₃ {n m : ℕ} (h : m ∣ n) : Spec.map (CommRingCat.ofHom (kummerPowHom ξ f h).toRingHom) ≫ l₀ m = l₀ n ≫ globalKummerPow f I h := by
    apply pullback.hom_ext
    · rw [Category.assoc, Category.assoc, globalKummerPow_fst, hl₁, hl₁, ← Category.assoc, ← Spec.map_comp]
      refine congrArg (· ≫ ξ.fromSpecStrictLocalization) (congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext fun x ↦ ?_)))
      exact (kummerPowHom ξ f h).commutes x
    · rw [Category.assoc, Category.assoc, globalKummerPow_snd, hl₂, ← Category.assoc, hl₂, ← Spec.map_comp, ← Spec.map_comp]
      refine congrArg Spec.map (CommRingCat.hom_ext (kummerAlgebra_ringHom_ext (fun x ↦ ?_) fun i ↦ ?_))
      · change kummerPowHom ξ f h (φ' m (algebraMap _ _ x)) = φ' n (kummerAlgebraPow _ h (algebraMap _ _ x))
        refine (congrArg _ (hφB m x)).trans (((kummerPowHom ξ f h).commutes _).trans ?_)
        exact ((congrArg (φ' n) ((kummerAlgebraPow (fun i : I ↦ f i) h).commutes x)).trans (hφB n x)).symm
      · change kummerPowHom ξ f h (φ' m (KummerAlgebra.T _ _ i)) = φ' n (kummerAlgebraPow _ h (KummerAlgebra.T _ _ i))
        refine (congrArg _ (hφT m i)).trans ((kummerPowHom_T ξ f h i).trans ?_)
        rw [kummerAlgebraPow_T, map_pow]
        exact congrArg (· ^ (n / m)) (hφT n i).symm
  -- the maps over `U`
  have hw' (n : ℕ) : ((kummerMap ξ (f := f) (fun _ ↦ n) ⁻¹ᵁ complementOpens ξ f).ι ≫ l₀ n) ≫ globalKummerMap f I (fun _ ↦ n) =
      (kummerRestrict ξ (f := f) (fun _ ↦ n) ≫ complementToGlobal f ξ) ≫ (⨅ i, X.basicOpen (f i) : X.Opens).ι := by
    rw [Category.assoc, Category.assoc, hl₁, morphismRestrict_ι, ← Category.assoc, ← Category.assoc, morphismRestrict_ι]
  let l (n : ℕ) : kummerOpen ξ (f := f) (fun _ ↦ n) ⟶ globalKummerOpen f I n := pullback.lift _ _ (hw' n)
  have hl₄ (n : ℕ) : l n ≫ pullback.fst (globalKummerMap f I fun _ ↦ n) (⨅ i, X.basicOpen (f i) : X.Opens).ι =
      (kummerMap ξ (f := f) (fun _ ↦ n) ⁻¹ᵁ complementOpens ξ f).ι ≫ l₀ n := pullback.lift_fst _ _ _
  have hl₅ (n : ℕ) : l n ≫ globalKummerOpenMap f I n = kummerRestrict ξ (f := f) (fun _ ↦ n) ≫ complementToGlobal f ξ := pullback.lift_snd _ _ _
  have hl₆ (n : ℕ) : IsPullback (l n) (kummerRestrict ξ fun _ ↦ n) (globalKummerOpenMap f I n) (complementToGlobal f ξ) := by
    refine IsPullback.of_right (h₁₂ := pullback.fst (globalKummerMap f I fun _ ↦ n) (⨅ i, X.basicOpen (f i) : X.Opens).ι)
      (h₂₂ := (⨅ i, X.basicOpen (f i) : X.Opens).ι) (v₁₃ := globalKummerMap f I fun _ ↦ n) ?_ (hl₅ n) (IsPullback.of_hasPullback _ _)
    rw [hl₄, morphismRestrict_ι]
    exact (isPullback_morphismRestrict (kummerMap ξ fun _ ↦ n) (complementOpens ξ f)).flip.paste_horiz (hl n)
  have hl₇ {n m : ℕ} (h : m ∣ n) : kummerOpenHom ξ (kummerPowHom ξ f h) ≫ l m = l n ≫ globalKummerOpenPow f I h := by
    apply pullback.hom_ext
    · rw [Category.assoc, hl₄, ← Category.assoc, kummerOpenHom_ι, Category.assoc, hl₃, Category.assoc, globalKummerOpenPow_fst, reassoc_of% hl₄]
    · rw [Category.assoc, hl₅, Category.assoc, globalKummerOpenPow_snd, hl₅, ← Category.assoc, kummerOpenHom_kummerRestrict]
  exact ⟨l, hl₆, hl₇⟩

end Comparison

section Limit

variable {X : Scheme.{u}} {ι : Type} [Finite ι] {f : ι → Γ(X, ⊤)} {Ω : Type u} [Field Ω] [IsSepClosed Ω] (ξ : Spec (.of Ω) ⟶ X)
  {K : Type u} [Field K] (hK : ringChar K = ringChar Ω)

omit [IsSepClosed Ω] in
include hK in
/-- An integer is invertible in a field of the same characteristic as the point if and only if it is invertible in the strict localization. -/
lemma isUnit_natCast_field_iff (n : ℕ) : IsUnit (n : K) ↔ IsUnit (n : ξ.strictLocalization) := by
  rw [isUnit_natCast_strictLocalization_iff, ← hK, isUnit_iff_ne_zero, ne_eq, ringChar.spec]

variable {I : Set ι} (hI : {i | ξ.imagePoint ∈ X.zeroLocus {f i}} = I) {c : Cone (globalKummerTower f I K)} (hc : IsLimit c)
  {q : c.pt ⟶ (⨅ i, X.basicOpen (f i) : X.Opens)} (hq : ∀ a, c.π.app a ≫ (globalKummerTowerHom f I K).app a = q)

omit [Finite ι] in
include hK hI hc hq in
/-- **XIII 5.6.1**: let `ξ` be a geometric point of the stratum `X_I`, and `K` a field of the same characteristic. The inverse image on `Ū` of the limit `Ũ_I` of the coverings
`U[Tᵢ]/(Tᵢⁿ - fᵢ)`, `i ∈ I`, `n` prime to this characteristic, is the limit `Ũ` of 5.6. -/
theorem exists_isLimit_kummerTower_of_global : ∃ (c' : Cone (kummerTower ξ f)) (_ : IsLimit c') (e : c'.pt ≅ pullback q (complementToGlobal f ξ)),
    ∀ a, c'.π.app a ≫ (kummerTowerHom ξ f).app a = e.hom ≫ pullback.snd q (complementToGlobal f ξ) := by
  subst hI
  let I : Set ι := {i | ξ.imagePoint ∈ X.zeroLocus {f i}}
  obtain ⟨l, hl, hlpow⟩ := exists_kummerOpen_to_global f ξ
  let t (a : KummerTowerIndex ξ.strictLocalization) : KummerTowerIndex K := .of a.num ((isUnit_natCast_field_iff ξ hK _).2 a.isUnit_num)
  let t' (a : KummerTowerIndex K) : KummerTowerIndex ξ.strictLocalization := .of a.num ((isUnit_natCast_field_iff ξ hK _).1 a.isUnit_num)
  let P := pullback q (complementToGlobal f ξ)
  -- the cone
  have hw (a : KummerTowerIndex ξ.strictLocalization) : (pullback.fst q (complementToGlobal f ξ) ≫ c.π.app (t a)) ≫ globalKummerOpenMap f I a.num =
      pullback.snd q (complementToGlobal f ξ) ≫ complementToGlobal f ξ := by
    rw [Category.assoc]
    exact (congrArg (_ ≫ ·) (hq (t a))).trans pullback.condition
  let π (a : KummerTowerIndex ξ.strictLocalization) : P ⟶ kummerOpen ξ (f := f) (fun _ ↦ a.num) := (hl a.num).lift _ _ (hw a)
  have hπ₁ (a) : π a ≫ l a.num = pullback.fst q (complementToGlobal f ξ) ≫ c.π.app (t a) := (hl a.num).lift_fst _ _ _
  have hπ₂ (a) : π a ≫ kummerRestrict ξ (f := f) (fun _ ↦ a.num) = pullback.snd q (complementToGlobal f ξ) := (hl a.num).lift_snd _ _ _
  let c' : Cone (kummerTower ξ f) :=
    { pt := P
      π :=
        { app := π
          naturality := fun a b g ↦ by
            refine (Category.id_comp _).trans ((hl b.num).hom_ext ?_ ?_)
            · refine (hπ₁ b).trans ?_
              have h₁ : c.π.app (t b) = c.π.app (t a) ≫ globalKummerOpenPow f I (leOfHom g) := (c.w (homOfLE (leOfHom g) : t a ⟶ t b)).symm
              change _ = (π a ≫ kummerOpenHom ξ (kummerPowHom ξ f (leOfHom g))) ≫ l b.num
              rw [h₁, Category.assoc, hlpow, ← Category.assoc, ← Category.assoc, hπ₁]
            · refine (hπ₂ b).trans ?_
              change _ = (π a ≫ kummerOpenHom ξ (kummerPowHom ξ f (leOfHom g))) ≫ kummerRestrict ξ (f := f) (fun _ ↦ b.num)
              rw [Category.assoc, kummerOpenHom_kummerRestrict, hπ₂] } }
  refine ⟨c', ?_, Iso.refl _, fun a ↦ (hπ₂ a).trans (Category.id_comp _).symm⟩
  -- the maps from another cone
  let a₀ : KummerTowerIndex ξ.strictLocalization := Classical.arbitrary _
  have hbase (s : Cone (kummerTower ξ f)) (a b : KummerTowerIndex ξ.strictLocalization) :
      s.π.app a ≫ (kummerTowerHom ξ f).app a = s.π.app b ≫ (kummerTowerHom ξ f).app b := by
    obtain ⟨d, hda, hdb⟩ := exists_le_le a b
    have h₁ (a' : KummerTowerIndex ξ.strictLocalization) (h : d ≤ a') : s.π.app d ≫ (kummerTowerHom ξ f).app d = s.π.app a' ≫ (kummerTowerHom ξ f).app a' := by
      rw [← s.w (homOfLE h), Category.assoc, (kummerTowerHom ξ f).naturality (homOfLE h)]
      exact congrArg (_ ≫ ·) (Category.comp_id _).symm
    rw [← h₁ a hda, ← h₁ b hdb]
  let u (s : Cone (kummerTower ξ f)) : s.pt ⟶ c.pt := hc.lift
    { pt := s.pt
      π :=
        { app := fun a ↦ s.π.app (t' a) ≫ l a.num
          naturality := fun a b g ↦ by
            refine (Category.id_comp _).trans ?_
            have h₁ : s.π.app (t' b) = s.π.app (t' a) ≫ kummerOpenHom ξ (kummerPowHom ξ f (leOfHom g)) := (s.w (homOfLE (leOfHom g) : t' a ⟶ t' b)).symm
            change s.π.app (t' b) ≫ l b.num = (s.π.app (t' a) ≫ l a.num) ≫ globalKummerOpenPow f I (leOfHom g)
            rw [h₁, Category.assoc, Category.assoc, ← hlpow] } }
  have hu' (s : Cone (kummerTower ξ f)) (a : KummerTowerIndex K) : u s ≫ c.π.app a = s.π.app (t' a) ≫ l a.num := hc.fac _ a
  have hu (s : Cone (kummerTower ξ f)) (a : KummerTowerIndex ξ.strictLocalization) : u s ≫ c.π.app (t a) = s.π.app a ≫ l a.num := hu' s (t a)
  have hw₂ (s : Cone (kummerTower ξ f)) : u s ≫ q = (s.π.app a₀ ≫ (kummerTowerHom ξ f).app a₀) ≫ complementToGlobal f ξ := by
    rw [← hq (t a₀), ← Category.assoc, hu, Category.assoc, Category.assoc]
    exact congrArg (s.π.app a₀ ≫ ·) (hl a₀.num).w
  refine ⟨fun s ↦ pullback.lift (u s) (s.π.app a₀ ≫ (kummerTowerHom ξ f).app a₀) (hw₂ s), fun s a ↦ ?_, fun s r hr ↦ ?_⟩
  · refine (hl a.num).hom_ext ?_ ?_
    · change (pullback.lift _ _ _ ≫ π a) ≫ l a.num = _
      rw [Category.assoc, hπ₁, pullback.lift_fst_assoc]
      exact hu s a
    · change (pullback.lift _ _ _ ≫ π a) ≫ kummerRestrict ξ (f := f) (fun _ ↦ a.num) = _
      rw [Category.assoc, hπ₂, pullback.lift_snd]
      exact hbase s a₀ a
  · apply pullback.hom_ext
    · rw [pullback.lift_fst]
      refine hc.hom_ext fun a ↦ ?_
      have h₁ := hr (t' a)
      refine Eq.trans ?_ (hu' s a).symm
      rw [← h₁]
      change _ = (r ≫ π (t' a)) ≫ l a.num
      rw [Category.assoc, Category.assoc]
      exact congrArg (r ≫ ·) (hπ₁ (t' a)).symm
    · rw [pullback.lift_snd, ← hr a₀]
      change _ = (r ≫ π a₀) ≫ kummerRestrict ξ (f := f) (fun _ ↦ a₀.num)
      rw [Category.assoc, hπ₂]

variable {S : Scheme.{u}} {p : X ⟶ S} (hf : IsStrictNormalCrossings p f) (hne : I.Nonempty)

include hK hI hc hq hf hne in
/-- **XIII 5.6.1**: the inverse image on `Ū` of the limit `Ũ_I` is connected. -/
theorem connectedSpace_globalKummerLimit : ConnectedSpace ↥(pullback q (complementToGlobal f ξ)) := by
  obtain ⟨c', hc', e, -⟩ := exists_isLimit_kummerTower_of_global ξ hK hI hc hq
  obtain ⟨i, hi⟩ := hne
  have hξ : ξ.imagePoint ∈ ⋃ i, X.zeroLocus {f i} := Set.mem_iUnion.2 ⟨i, by rwa [← hI] at hi⟩
  have h₁ := connectedSpace_kummerLimit ξ hf hξ hc'
  exact (Scheme.homeoOfIso e).surjective.connectedSpace (Scheme.homeoOfIso e).continuous

include hK hI hc hq hf hne in
/-- **XIII 5.6.1**: every tame covering of `Ū` has sections over the inverse image on `Ū` of the limit `Ũ_I`. As this inverse image is connected, and as it is a limit of tame coverings,
it is the tame universal covering of `Ū`. The limit does not depend on the point `ξ`, but only on the set `I` and on the characteristic of the point, as in SGA. -/
theorem hasSections_globalKummerLimit (V₁ : FEt (complementOpens ξ f : Scheme.{u}))
    (hV : haveI : Etale V₁.hom := V₁.prop.2
      IsTamelyRamifiedCovering (ξ.fromSpecStrictLocalization ≫ p) (ξ.fromSpecStrictLocalization ⁻¹' ⋃ i, X.zeroLocus {f i}) (complementOpens ξ f)
        (Scheme.Etale.mk V₁.hom)) : HasSections (pullback.snd V₁.hom (pullback.snd q (complementToGlobal f ξ))) := by
  obtain ⟨c', hc', e, he⟩ := exists_isLimit_kummerTower_of_global ξ hK hI hc hq
  obtain ⟨i, hi⟩ := hne
  have hξ : ξ.imagePoint ∈ ⋃ i, X.zeroLocus {f i} := Set.mem_iUnion.2 ⟨i, by rwa [← hI] at hi⟩
  exact hasSections_pullback_of_comp V₁.hom e.inv (by rw [e.inv_hom_id_assoc]) (hasSections_kummerLimit ξ hf hξ he V₁ hV)

end Limit

end SGA.SGA1.ExposeXIII
