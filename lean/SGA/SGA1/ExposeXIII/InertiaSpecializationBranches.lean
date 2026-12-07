/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeXIII.TameComparison
import SGA.SGA1.ExposeXIII.TameCoveringsBaseChange

/-!
# SGA 1, Exposé XIII, 2.11, corrected: the same branches pass through both points

Let `e : X' ⟶ X` be a morphism, for instance the inclusion of a geometric fibre. Let `x'` be a geometric point of `X'`, whose image in `X` is a generization of the point of a
geometric point `a` of `X`. So there is a map `Spec 𝒪^{sh}_{X',x'} ⟶ Spec 𝒪^{sh}_{X,a}`. Let `Ū'` and `Ū` be the parts of these schemes outside a divisor with strictly normal
crossings.

* `exists_map_mem_tameKernel_of_connected_kummer`: let `q : T ⟶ Ū` be a morphism from a connected scheme, such that the Kummer coverings of `Ū` stay connected over `T`. Then
  `π₁(T) → π₁^tame(Ū)` is surjective.
* `exists_map_mem_tameKernel_of_same_branches`: if the same branches of the divisor pass through both points, then `π₁(Ū') → π₁^tame(Ū)` is surjective.

This is the last step of SGA's proof of 2.11 ("it suffices to prove that `π'` is surjective"). SGA does not ask that the same branches pass through both points. Without this, the
statement is false (see `SGA.SGA1.ExposeXIII.InertiaSpecializationLe`).
-/

universe u

open CategoryTheory Limits AlgebraicGeometry IsLocalRing TopologicalSpace PreGaloisCategory
open scoped TensorProduct

namespace SGA.SGA1.ExposeXIII

open SGA.SGA1.ExposeV SGA.SGA1.ExposeIX

section Connected

variable {X S : Scheme.{u}} {Ω : Type u} [Field Ω] [IsSepClosed Ω] (ξ : Spec (.of Ω) ⟶ X) {ι : Type} [Finite ι] {f : ι → Γ(X, ⊤)} {p : X ⟶ S}
  (hf : IsStrictNormalCrossings p f) (hξ : ξ.imagePoint ∈ ⋃ i, X.zeroLocus {f i}) {T : Scheme.{u}} [ConnectedSpace T]
  [ConnectedSpace (complementOpens ξ f : Scheme.{u})] (q : T ⟶ (complementOpens ξ f : Scheme.{u})) {Ω' : Type u} [Field Ω'] [IsSepClosed Ω']
  (η' : Spec (.of Ω') ⟶ T)

include hf hξ

/-- Let `q : T ⟶ Ū` be a morphism from a connected scheme, such that the Kummer coverings of `Ū` stay connected over `T`. Then `π₁(T) → π₁^tame(Ū)` is surjective. -/
theorem exists_map_mem_tameKernel_of_connected_kummer
    (hT : ∀ n : ℕ, IsUnit (n : ξ.strictLocalization) → ConnectedSpace ↥(pullback (kummerRestrict ξ (f := f) (fun _ ↦ n)) q : Scheme.{u}))
    (σ : etaleFundamentalGroup Ω' (η' ≫ q)) : ∃ τ : etaleFundamentalGroup Ω' η',
      (etaleFundamentalGroup.map Ω' q η' τ)⁻¹ * σ ∈ tameKernel (ξ.fromSpecStrictLocalization ≫ p) (complementOpens ξ f) (η' ≫ q) := by
  let N := {n : ℕ // IsUnit (n : ξ.strictLocalization)}
  let χ := tameCharacter ξ (η' ≫ q) hf hξ
  let φ := etaleFundamentalGroup.map Ω' q η'
  let x (n : N) : (FEt.fiber Ω' (η' ≫ q)).obj (kummerFEt ξ f (fun _ ↦ n.1) fun _ ↦ n.2) :=
    (nonempty_fiber_kummerFEt ξ (η' ≫ q) hf hξ (n := fun _ ↦ n.1) fun _ ↦ n.2).some
  let C (n : N) : Set (etaleFundamentalGroup Ω' η') := {τ | φ τ • x n = σ • x n}
  -- the elements of `C n` have the same character as `σ`
  have hC (n : N) (τ) : τ ∈ C n ↔ ∀ i, (χ (φ τ) i).1 n = (χ σ i).1 n := by
    constructor
    · intro h i
      refine kummerCharacter_eq_of_kummerCoord ξ (η' ≫ q) hf hξ (n := fun _ ↦ n.1) (fun _ ↦ n.2) (φ τ) (x n) i ((χ σ i).1 n) ?_
      have h' : φ τ • x n = σ • x n := h
      rw [h']
      exact kummerCoord_smul ξ (η' ≫ q) hf hξ (fun _ ↦ n.2) σ (x n) i
    · intro h
      have h₁ : kummerCharacter ξ (η' ≫ q) hf hξ (n := fun _ ↦ n.1) (fun _ ↦ n.2) (φ τ) =
          kummerCharacter ξ (η' ≫ q) hf hξ (n := fun _ ↦ n.1) (fun _ ↦ n.2) σ := funext h
      change φ τ • x n = σ • x n
      rw [smul_eq_map_kummerCharacter ξ (η' ≫ q) hf hξ, smul_eq_map_kummerCharacter ξ (η' ≫ q) hf hξ (fun _ ↦ n.2) σ, h₁]
  have hclosed (n : N) : IsClosed (C n) :=
    (isClosed_discrete {σ • x n}).preimage ((etaleFundamentalGroup.continuous_map Ω' q η').smul continuous_const)
  have hne (n : N) : (C n).Nonempty := by
    let E := kummerFEt ξ f (fun _ ↦ n.1) fun _ ↦ n.2
    have hc : ConnectedSpace ((FEt.pullback q).obj E).left := hT n.1 n.2
    have hcon : IsConnected ((FEt.pullback q).obj E) := (FEt.isConnected_iff_connectedSpace _).2 hc
    let e := FEt.pullbackFiberIso _ q η'
    have hinv (y : (FEt.fiber Ω' (η' ≫ q)).obj E) : e.hom.app E (e.inv.app E y) = y := by simp
    let y₁ : (FEt.fiber Ω' η').obj ((FEt.pullback q).obj E) := e.inv.app E (x n)
    let y₂ : (FEt.fiber Ω' η').obj ((FEt.pullback q).obj E) := e.inv.app E (σ • x n)
    obtain ⟨τ, hτ⟩ := MulAction.exists_smul_eq (etaleFundamentalGroup Ω' η') y₁ y₂
    refine ⟨τ, ?_⟩
    have h₁ := autMap_smul_iso e τ y₁
    have h₂ : e.hom.app E y₁ = x n := hinv _
    have h₃ : e.hom.app E (τ • y₁) = σ • x n := by
      rw [hτ]
      exact hinv _
    rw [h₂] at h₁
    exact h₁.trans h₃
  have hdir : Directed (· ⊇ ·) C := by
    intro n m
    refine ⟨⟨n.1 * m.1, by rw [Nat.cast_mul]; exact n.2.mul m.2⟩, fun τ hτ ↦ ?_, fun τ hτ ↦ ?_⟩
    all_goals
      rw [hC] at hτ ⊢
      intro i
    · rw [← Subtype.val_inj, ← (χ (φ τ) i).2 n ⟨n.1 * m.1, _⟩ (dvd_mul_right _ _), ← (χ σ i).2 n ⟨n.1 * m.1, _⟩ (dvd_mul_right _ _), hτ]
    · rw [← Subtype.val_inj, ← (χ (φ τ) i).2 m ⟨n.1 * m.1, _⟩ (dvd_mul_left _ _), ← (χ σ i).2 m ⟨n.1 * m.1, _⟩ (dvd_mul_left _ _), hτ]
  have hN : Nonempty N := ⟨⟨1, by simp⟩⟩
  obtain ⟨τ, hτ⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed C hdir hne (fun n ↦ (hclosed n).isCompact) hclosed
  rw [Set.mem_iInter] at hτ
  refine ⟨τ, ?_⟩
  rw [← ker_tameCharacter ξ (η' ≫ q) hf hξ, MonoidHom.mem_ker, map_mul, map_inv, inv_mul_eq_one]
  exact funext fun i ↦ PrimeToResidueTateModule.ext' fun n ↦ (hC n τ).1 (hτ n) i

end Connected

section Kummer

/-- The base change of a Kummer algebra is a Kummer algebra, as a cartesian square of schemes. The indices may be renamed. -/
theorem exists_isPullback_kummer {A C : CommRingCat.{u}} (φ : A ⟶ C) {I I' : Type} (e : I' ≃ I) (n : ℕ) (a : I → A) (c : I' → C) (hc : ∀ i, φ.hom (a (e i)) = c i) :
    ∃ k : Spec (.of (KummerAlgebra (fun _ : I' ↦ n) c)) ⟶ Spec (.of (KummerAlgebra (fun _ : I ↦ n) a)),
      IsPullback k (Spec.map (CommRingCat.ofHom (algebraMap C (KummerAlgebra (fun _ : I' ↦ n) c))))
        (Spec.map (CommRingCat.ofHom (algebraMap A (KummerAlgebra (fun _ : I ↦ n) a)))) (Spec.map φ) := by
  let _ : Algebra A C := φ.hom.toAlgebra
  obtain rfl : c = (fun i ↦ algebraMap A C (a i)) ∘ e := funext fun i ↦ (hc i).symm
  let E : C ⊗[A] KummerAlgebra (fun _ : I ↦ n) a ≃ₐ[C] KummerAlgebra (fun _ : I' ↦ n) ((fun i ↦ algebraMap A C (a i)) ∘ e) :=
    (KummerAlgebra.baseChangeEquiv (fun _ : I ↦ n) a C).trans (KummerAlgebra.reindexEquiv e (fun _ : I ↦ n) fun i ↦ algebraMap A C (a i))
  let ψ : CommRingCat.of (C ⊗[A] KummerAlgebra (fun _ : I ↦ n) a) ≅ .of (KummerAlgebra (fun _ : I' ↦ n) ((fun i ↦ algebraMap A C (a i)) ∘ e)) :=
    E.toRingEquiv.toCommRingCatIso
  have h₁ := isPullback_SpecMap_of_isPushout _ _ _ _ (CommRingCat.isPushout_tensorProduct A C (KummerAlgebra (fun _ : I ↦ n) a))
  have h₂ : CommRingCat.ofHom (algebraMap C (C ⊗[A] KummerAlgebra (fun _ : I ↦ n) a)) ≫ ψ.hom = CommRingCat.ofHom (algebraMap C _) :=
    CommRingCat.hom_ext (RingHom.ext fun z ↦ E.commutes z)
  refine ⟨Spec.map ψ.hom ≫ Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeRight (R := A) (A := C) (B := KummerAlgebra (fun _ : I ↦ n) a)).toRingHom), ?_⟩
  let ψS : Spec (.of (C ⊗[A] KummerAlgebra (fun _ : I ↦ n) a)) ≅ Spec (.of (KummerAlgebra (fun _ : I' ↦ n) ((fun i ↦ algebraMap A C (a i)) ∘ e))) :=
    { hom := Spec.map ψ.inv
      inv := Spec.map ψ.hom
      hom_inv_id := by rw [← Spec.map_comp, Iso.hom_inv_id, Spec.map_id]
      inv_hom_id := by rw [← Spec.map_comp, Iso.inv_hom_id, Spec.map_id] }
  refine IsPullback.of_iso h₁.flip ψS (Iso.refl _) (Iso.refl _) (Iso.refl _) ?_ ?_ ?_ ?_
  · rw [Iso.refl_hom, Category.comp_id]
    exact (Iso.hom_inv_id_assoc ψS _).symm
  · rw [Iso.refl_hom, Category.comp_id, ← h₂, Spec.map_comp]
    exact (Iso.hom_inv_id_assoc ψS _).symm
  · rw [Iso.refl_hom, Iso.refl_hom, Category.comp_id, Category.id_comp]
  · rw [Iso.refl_hom, Iso.refl_hom, Category.comp_id, Category.id_comp]
    rfl

end Kummer

section Main

variable {X X' S S' : Scheme.{u}} (e : X' ⟶ X) {Ω₁ Ω₂ : Type u} [Field Ω₁] [IsSepClosed Ω₁] [Field Ω₂] [IsSepClosed Ω₂] (x' : Spec (.of Ω₁) ⟶ X')
  (a : Spec (.of Ω₂) ⟶ X) (h : Spec x'.strictLocalization ⟶ Spec a.strictLocalization) (hh : h ≫ a.fromSpecStrictLocalization = x'.fromSpecStrictLocalization ≫ e)
  {ι : Type} [Finite ι] (f : ι → Γ(X, ⊤))

omit [IsSepClosed Ω₁] [IsSepClosed Ω₂] [Finite ι] in
include hh in
/-- A map of strict localizations over `e` sends the functions of `X` to their inverse images. -/
lemma map_toStrictLocalizationTop (φ : a.strictLocalization ⟶ x'.strictLocalization) (hφ : Spec.map φ = h) (s : Γ(X, ⊤)) :
    φ (toStrictLocalizationTop a s) = toStrictLocalizationTop x' (e.appTop s) := by
  have h₁ : a.fromSpecStrictLocalization.appTop ≫ (Scheme.ΓSpecIso _).hom ≫ φ =
      e.appTop ≫ x'.fromSpecStrictLocalization.appTop ≫ (Scheme.ΓSpecIso _).hom := by
    have h₂ := congrArg Scheme.Hom.appTop hh
    rw [Scheme.Hom.comp_appTop, Scheme.Hom.comp_appTop, ← hφ] at h₂
    rw [← Category.assoc e.appTop, ← h₂, Category.assoc, Scheme.ΓSpecIso_naturality]
  exact congr($h₁ s)

omit [IsSepClosed Ω₁] [IsSepClosed Ω₂] in
include hh in
lemma mem_complementOpens_iff_of_hom (z : Spec x'.strictLocalization) : h z ∈ complementOpens a f ↔ z ∈ complementOpens x' (pullbackFunctions e f) := by
  change (h ≫ a.fromSpecStrictLocalization) z ∈ (⨅ i, X.basicOpen (f i) : X.Opens) ↔
    x'.fromSpecStrictLocalization z ∈ (⨅ i, X'.basicOpen (pullbackFunctions e f i) : X'.Opens)
  rw [hh, ← SetLike.mem_coe, ← SetLike.mem_coe, Opens.coe_iInf, Opens.coe_iInf, Set.mem_iInter, Set.mem_iInter]
  refine forall_congr' fun i ↦ ?_
  rw [pullbackFunctions, ← Scheme.preimage_basicOpen_top]
  rfl

/-- The map between the complements of the divisors in the strict localizations. -/
noncomputable def complementMapOfHom : (complementOpens x' (pullbackFunctions e f) : Scheme.{u}) ⟶ (complementOpens a f : Scheme.{u}) :=
  IsOpenImmersion.lift (complementOpens a f).ι ((complementOpens x' (pullbackFunctions e f)).ι ≫ h) (by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨z, rfl⟩
    exact (mem_complementOpens_iff_of_hom e x' a h hh f _).mpr z.2)

omit [IsSepClosed Ω₁] [IsSepClosed Ω₂] in
lemma complementMapOfHom_ι : complementMapOfHom e x' a h hh f ≫ (complementOpens a f).ι = (complementOpens x' (pullbackFunctions e f)).ι ≫ h :=
  IsOpenImmersion.lift_fac _ _ _

variable {p : X ⟶ S} {p' : X' ⟶ S'} (hf : IsStrictNormalCrossings p f) (hf' : IsStrictNormalCrossings p' (pullbackFunctions e f))
  (ha : a.imagePoint ∈ ⋃ i, X.zeroLocus {f i}) (hI : ∀ i, x'.imagePoint ∈ X'.zeroLocus {pullbackFunctions e f i} ↔ a.imagePoint ∈ X.zeroLocus {f i})

omit [IsSepClosed Ω₂] in
include hf' ha hI in
/-- If the same branches pass through both points, the Kummer coverings of `Ū` stay connected over `Ū'`. -/
theorem connectedSpace_pullback_kummerRestrict (n : ℕ) (hn : IsUnit (n : a.strictLocalization)) :
    ConnectedSpace ↥(pullback (kummerRestrict a (f := f) (fun _ ↦ n)) (complementMapOfHom e x' a h hh f) : Scheme.{u}) := by
  obtain ⟨φ, hφ⟩ := Spec.map_surjective h
  let idx : {i | x'.imagePoint ∈ X'.zeroLocus {pullbackFunctions e f i}} ≃ {i | a.imagePoint ∈ X.zeroLocus {f i}} :=
    { toFun := fun i ↦ ⟨i.1, (hI i.1).1 i.2⟩
      invFun := fun i ↦ ⟨i.1, (hI i.1).2 i.2⟩ }
  obtain ⟨k, hk⟩ := exists_isPullback_kummer φ idx n (fun i ↦ toStrictLocalizationTop a (f i)) (fun i ↦ toStrictLocalizationTop x' (pullbackFunctions e f i))
    (fun i ↦ map_toStrictLocalizationTop e x' a h hh φ hφ (f i))
  rw [hφ] at hk
  let T := complementOpens x' (pullbackFunctions e f)
  let q := complementMapOfHom e x' a h hh f
  have hq : q ≫ (complementOpens a f).ι = T.ι ≫ h := complementMapOfHom_ι e x' a h hh f
  -- the Kummer covering of `Ū'` is the inverse image of the one of `Ū`
  have h₁ : IsPullback (kummerMap a (f := f) (fun _ ↦ n) ⁻¹ᵁ complementOpens a f).ι (kummerRestrict a (f := f) fun _ ↦ n) (kummerMap a (f := f) fun _ ↦ n)
      (complementOpens a f).ι := (isPullback_morphismRestrict _ _).flip
  have h₂ : IsPullback (kummerMap x' (f := pullbackFunctions e f) (fun _ ↦ n) ⁻¹ᵁ T).ι (kummerRestrict x' (f := pullbackFunctions e f) fun _ ↦ n)
      (kummerMap x' (f := pullbackFunctions e f) fun _ ↦ n) T.ι := (isPullback_morphismRestrict _ _).flip
  have h₃ := h₂.paste_horiz hk
  rw [← hq] at h₃
  let κ : kummerOpen x' (f := pullbackFunctions e f) (fun _ ↦ n) ⟶ kummerOpen a (f := f) fun _ ↦ n :=
    h₁.lift ((kummerMap x' (f := pullbackFunctions e f) (fun _ ↦ n) ⁻¹ᵁ T).ι ≫ k) (kummerRestrict x' (f := pullbackFunctions e f) (fun _ ↦ n) ≫ q)
      (h₃.w.trans (Category.assoc _ _ _).symm)
  have hκ₁ : κ ≫ (kummerMap a (f := f) (fun _ ↦ n) ⁻¹ᵁ complementOpens a f).ι = _ := h₁.lift_fst _ _ _
  have hκ₂ : κ ≫ kummerRestrict a (f := f) (fun _ ↦ n) = kummerRestrict x' (f := pullbackFunctions e f) (fun _ ↦ n) ≫ q := h₁.lift_snd _ _ _
  have h₄ : IsPullback κ (kummerRestrict x' (f := pullbackFunctions e f) fun _ ↦ n) (kummerRestrict a (f := f) fun _ ↦ n) q := by
    refine IsPullback.of_right (h₁₂ := (kummerMap a (f := f) (fun _ ↦ n) ⁻¹ᵁ complementOpens a f).ι) (h₂₂ := (complementOpens a f).ι)
      (v₁₃ := kummerMap a (f := f) fun _ ↦ n) ?_ hκ₂ h₁
    rw [hκ₁]
    exact h₃
  -- it is connected
  have hn' : IsUnit (n : x'.strictLocalization) := by
    have h₅ := hn.map φ.hom
    rwa [map_natCast] at h₅
  have hx' : x'.imagePoint ∈ ⋃ i, X'.zeroLocus {pullbackFunctions e f i} := by
    obtain ⟨i, hi⟩ := Set.mem_iUnion.1 ha
    exact Set.mem_iUnion.2 ⟨i, (hI i).2 hi⟩
  have hc : ConnectedSpace ↥(kummerOpen x' (f := pullbackFunctions e f) fun _ ↦ n) :=
    connectedSpace_kummer_complement x' hf' hx' (n := fun _ ↦ n) (fun _ ↦ Nat.pos_of_ne_zero (IsStrictlyHenselian.natCast_ne_zero hn')) fun _ ↦ hn'
  exact h₄.isoPullback.hom.homeomorph.connectedSpace_iff.1 hc

include hf hf' ha hI in
/-- **XIII 2.11, corrected, the main step**: let `e : X' ⟶ X` be a morphism, `x'` a geometric point of `X'` and `a` a geometric point of `X`, with a map `h` between the strict
localizations over `e` (so the image of `x'` is a generization of the point of `a`). Let `Ū'` and `Ū` be the parts of the strict localizations outside a divisor with strictly
normal crossings, given by functions `fᵢ`. If `x'` and `a` lie on the same branches, then `π₁(Ū') → π₁^tame(Ū)` is surjective.

SGA does not ask that the branches are the same. In SGA, `X'` is a geometric fibre; here it is any scheme on which the inverse images of the `fᵢ` define a divisor with strictly
normal crossings. -/
theorem exists_map_mem_tameKernel_of_same_branches [ConnectedSpace (complementOpens x' (pullbackFunctions e f) : Scheme.{u})]
    [ConnectedSpace (complementOpens a f : Scheme.{u})] {Ω' : Type u} [Field Ω'] [IsSepClosed Ω']
    (η' : Spec (.of Ω') ⟶ (complementOpens x' (pullbackFunctions e f) : Scheme.{u}))
    (σ : etaleFundamentalGroup Ω' (η' ≫ complementMapOfHom e x' a h hh f)) : ∃ τ : etaleFundamentalGroup Ω' η',
      (etaleFundamentalGroup.map Ω' (complementMapOfHom e x' a h hh f) η' τ)⁻¹ * σ ∈
        tameKernel (a.fromSpecStrictLocalization ≫ p) (complementOpens a f) (η' ≫ complementMapOfHom e x' a h hh f) :=
  exists_map_mem_tameKernel_of_connected_kummer a hf ha (complementMapOfHom e x' a h hh f) η'
    (connectedSpace_pullback_kummerRestrict e x' a h hh f hf' ha hI) σ

end Main

end SGA.SGA1.ExposeXIII
