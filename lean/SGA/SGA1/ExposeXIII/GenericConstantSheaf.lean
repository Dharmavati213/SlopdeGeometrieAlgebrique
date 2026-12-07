/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.CommAlg.IntegralAwaySubalgebra
import SGA.SGA1.ExposeXIII.GenericCompactification
import SGA.SGA1.ExposeXIII.GenericZeroAcyclicity

/-!
# SGA 1, Exposé XIII, 3.1 1): the compactified case

Let `S` be the spectrum of a noetherian domain, `Y` of finite type over `S`, and `f : X ⟶ Y` a morphism.

* `IsGenericallyConstLEZero`: there is a nonempty open subset `W` of `S` such that, over every scheme over `W`, all finite constant sheaves are cohomologically proper for
  `f` in dimension `≤ 0`.
* `isGenericallyConstLEZero_of_compactification`: this is true if `X` is a closed subscheme of an open subscheme `U` of a scheme `Z` proper over `Y`, such that `U` is
  given locally in `Z` by one function.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry IsLocalRing Opposite

-- See the comment in `SGA.Foundations.Etale.Functoriality`.
set_option backward.isDefEq.respectTransparency false

namespace SGA.SGA1.ExposeXIII

/-- There is a nonempty open subset `W` of `S` such that, over every scheme over `W`, all finite constant sheaves are cohomologically proper for `f`, relative to the base,
in dimension `≤ 0`. -/
def IsGenericallyConstLEZero {S X Y : Scheme.{u}} (s : Y ⟶ S) (f : X ⟶ Y) : Prop :=
  ∃ W : S.Opens, (W : Set S).Nonempty ∧ ∀ ⦃S' Y' X' : Scheme.{u}⦄ (t : S' ⟶ S) (s' : Y' ⟶ S') (g : Y' ⟶ Y) (h : X' ⟶ X) (f' : X' ⟶ Y'), Set.range t ⊆ (W : Set S) →
    IsPullback g s' s t → IsPullback h f' f g → ∀ (E : Type u) [Finite E], ConstLEZero s' f' E

section General

variable {S X Y : Scheme.{u}} {s : Y ⟶ S} {f : X ⟶ Y} {E : Type u}

/-- If the open and closed subsets extend along every change of base of `f`, the finite constant sheaves are cohomologically proper. -/
theorem constLEZero_of_extendsClopens [Finite E] (H : ∀ ⦃S' Y' X' : Scheme.{u}⦄ (t : S' ⟶ S) (s' : Y' ⟶ S') (g : Y' ⟶ Y) (h : X' ⟶ X) (f' : X' ⟶ Y'),
    IsPullback g s' s t → IsPullback h f' f g → ExtendsClopens f') : ConstLEZero s f E := by
  have H₀ : ExtendsClopens f := H (𝟙 S) s (𝟙 Y) (𝟙 X) f IsPullback.of_id_fst IsPullback.of_id_fst
  have κ := (nonempty_constantValue_constantSheaf E X).some
  intro S' Y' X' t s' g h f' hY hX
  exact (isIso_etaleBaseChangeMap_iff hX.w κ).1 (H₀.isIso_etaleBaseChangeMap hX.w κ (H t s' g h f' hY hX))

/-- Descent along a surjective closed immersion. -/
theorem ConstLEZero.of_closedImmersion {T : Scheme.{u}} (q : T ⟶ X) [IsClosedImmersion q] [Surjective q] (H : ConstLEZero s (q ≫ f) E) : ConstLEZero s f E := by
  refine ConstLEZero.of_cover q (isUniversalQuotient_of_isIntegralHom q) H ?_
  have h₁ : IsIso (pullback.fst q q) := inferInstance
  refine ConstLENegOne.of_cover (inv (pullback.fst q q)) ?_
  rw [IsIso.inv_hom_id_assoc]
  exact H.leNegOne

end General

section Compactification

variable {A : Type u} [CommRing A] [IsDomain A] [IsNoetherianRing A] {X Y Z : Scheme.{u}} (qY : Y ⟶ Spec (.of A)) [LocallyOfFiniteType qY] [QuasiCompact qY]
  (π : Z ⟶ Y) [IsProper π] {U : Z.Opens} (x : X ⟶ U) [IsClosedImmersion x]

/-- **The case of XIII 3.1 1) where `X` has a good compactification**: let `A` be a noetherian domain, `Y` of finite type over `A`, `Z` proper over `Y`, `U` an open
subscheme of `Z`, and `X` a closed subscheme of `U`. Suppose that `Z` is covered by finitely many affine open subsets, in which `U` is the set where a function is
invertible. Then, over a nonempty open subset of `Spec A`, all finite constant sheaves on `X` are cohomologically proper for `X ⟶ Y` in dimension `≤ 0`. -/
theorem isGenericallyConstLEZero_of_compactification {κ : Type} [Finite κ] (V : κ → Z.Opens) (hV : ∀ i, IsAffineOpen (V i)) (hVc : ∀ z : Z, ∃ i, z ∈ V i)
    (h : ∀ i, Γ(Z, V i)) (hh : ∀ i, Z.basicOpen (h i) = V i ⊓ U) : IsGenericallyConstLEZero qY ((x ≫ U.ι) ≫ π) := by
  let F := FractionRing A
  let K := AlgebraicClosure F
  have hAK : Function.Injective (algebraMap A K) := by
    rw [IsScalarTower.algebraMap_eq A F K]
    exact (algebraMap F K).injective.comp (IsFractionRing.injective A F)
  have halg' : Algebra.IsAlgebraic A K := (IsFractionRing.comap_isAlgebraic_iff (A := A) (K := F) (C := K)).2 inferInstance
  have halg : ∀ z : K, ∃ q : Polynomial A, q.map (algebraMap A K) ≠ 0 ∧ Polynomial.aeval z q = 0 := by
    intro z
    obtain ⟨q, hq, hz⟩ := halg'.isAlgebraic z
    exact ⟨q, (Polynomial.map_ne_zero_iff hAK).2 hq, hz⟩
  let qZ : Z ⟶ Spec (.of A) := π ≫ qY
  let x₁ : X ⟶ Z := x ≫ U.ι
  obtain ⟨B, B', hle, hB', b, hb, N, n, p, hnp, hfin, hiso, hsurj, hclo, hext⟩ := exists_compactification K qZ x V hV hVc h hh
  let α : Spec (.of B) ⟶ Spec (.of A) := Spec.map (CommRingCat.ofHom (algebraMap A B))
  let β : Spec (.of B') ⟶ Spec (.of B) := Spec.map (CommRingCat.ofHom (Subalgebra.inclusion hle).toRingHom)
  -- an integral extension of an open part of `Spec A`
  obtain ⟨a, D', ha, hD, -, φ, hφ, hφi⟩ := Subalgebra.exists_isIntegral_away halg B' hB'
  let S₁ : Scheme.{u} := Spec (.of D')
  let U₀ : Scheme.{u} := Spec (.of (Localization.Away a))
  let h₁ : S₁ ⟶ U₀ := Spec.map (CommRingCat.ofHom φ)
  let i₀ : U₀ ⟶ Spec (.of A) := Spec.map (CommRingCat.ofHom (algebraMap A (Localization.Away a)))
  have hi₀ : IsOpenImmersion i₀ := AlgebraicGeometry.IsOpenImmersion.of_isLocalization a
  have hhi : IsIntegralHom h₁ := IsIntegralHom.SpecMap_iff.2 hφi
  have hS₁ : IrreducibleSpace S₁ := by
    have hdom : IsDomain (CommRingCat.of D') := inferInstanceAs (IsDomain D')
    infer_instance
  have hφinj : Function.Injective φ := by
    rw [injective_iff_map_eq_zero]
    intro z hz
    obtain ⟨⟨c, t⟩, hct⟩ := IsLocalization.surj (Submonoid.powers a) z
    have h₂ : algebraMap A D' c = 0 := by rw [← hφ, RingHom.comp_apply, ← hct, map_mul, hz, zero_mul]
    have h₃ : algebraMap A K c = 0 := congrArg D'.val h₂
    have h₄ : c = 0 := hAK (h₃.trans (map_zero _).symm)
    rw [h₄, map_zero] at hct
    exact ((IsLocalization.map_units (Localization.Away a) t).mul_left_eq_zero).1 hct
  have hhs : Surjective h₁ := by
    refine ⟨fun P ↦ ?_⟩
    let _ : Algebra (Localization.Away a) D' := φ.toAlgebra
    have hint : Algebra.IsIntegral (Localization.Away a) D' := ⟨hφi⟩
    obtain ⟨Q, -, hQ, hQP⟩ := Ideal.exists_ideal_over_prime_of_isIntegral (R := Localization.Away a) (S := D') (P := P.asIdeal) (I := ⊥) (by
      intro z hz
      have hz0 : φ z = 0 := hz
      rw [hφinj (hz0.trans (map_zero φ).symm)]
      exact zero_mem _)
    exact ⟨⟨Q, hQ⟩, PrimeSpectrum.ext hQP⟩
  let s₁ : S₁ ⟶ Spec (.of B') := Spec.map (CommRingCat.ofHom (Subalgebra.inclusion hD).toRingHom)
  have hs₁ : s₁ ≫ β ≫ α = h₁ ≫ i₀ := by
    refine Eq.trans ?_ (Spec.map_comp _ _)
    refine (congrArg (s₁ ≫ ·) (Spec.map_comp _ _).symm).trans ((Spec.map_comp _ _).symm.trans ?_)
    exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext fun c ↦ congr($hφ c).symm))
  -- the open subset of the base
  let V₁ : S₁.Opens := s₁ ⁻¹ᵁ (PrimeSpectrum.basicOpen b)
  have hV₁ : (V₁ : Set S₁).Nonempty := by
    refine ⟨(⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum D'), fun hb' ↦ hb ?_⟩
    have h₂ : Subalgebra.inclusion hD b = 0 := hb'
    exact Subalgebra.inclusion_injective hD (h₂.trans (map_zero _).symm)
  obtain ⟨W₀, hW₀, hW₀V⟩ := exists_opens_preimage_le h₁ V₁ hV₁
  refine ⟨i₀ ''ᵁ W₀, ?_, fun S' Y' X' t s' g hX' f' ht hY hX E _ ↦ ?_⟩
  · obtain ⟨w, hw⟩ := hW₀
    exact ⟨i₀ w, ⟨w, hw, rfl⟩⟩
  let t₀ : S' ⟶ U₀ := IsOpenImmersion.lift i₀ t (ht.trans (by rintro _ ⟨w, -, rfl⟩; exact ⟨w, rfl⟩))
  have ht₀ : t₀ ≫ i₀ = t := IsOpenImmersion.lift_fac _ _ _
  have ht₀W (y : S') : t₀ y ∈ W₀ := by
    obtain ⟨w, hw, hwy⟩ := ht ⟨y, rfl⟩
    have h₂ : i₀ (t₀ y) = i₀ w := by
      rw [← Scheme.Hom.comp_apply, ht₀]
      exact hwy.symm
    rw [i₀.isOpenEmbedding.injective h₂]
    exact hw
  let S₂ := pullback t₀ h₁
  let σ : S₂ ⟶ S' := pullback.fst t₀ h₁
  let t₁ : S₂ ⟶ S₁ := pullback.snd t₀ h₁
  have hσ₁ : IsIntegralHom σ := inferInstance
  have hσ₂ : Surjective σ := inferInstance
  let tB : S₂ ⟶ Spec (.of B') := t₁ ≫ s₁
  have htB : Set.range tB ⊆ (PrimeSpectrum.basicOpen b : Set (PrimeSpectrum B')) := by
    rintro _ ⟨y, rfl⟩
    have h₂ : t₁ y ∈ h₁ ⁻¹ᵁ W₀ := by
      change h₁ (t₁ y) ∈ W₀
      rw [← Scheme.Hom.comp_apply, ← pullback.condition, Scheme.Hom.comp_apply]
      exact ht₀W _
    have h₃ : s₁ (t₁ y) ∈ PrimeSpectrum.basicOpen b := hW₀V h₂
    rw [Scheme.Hom.comp_apply]
    exact h₃
  have hσt : σ ≫ t = (tB ≫ β) ≫ α := by
    calc σ ≫ t = σ ≫ t₀ ≫ i₀ := by rw [ht₀]
      _ = t₁ ≫ h₁ ≫ i₀ := (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ i₀) pullback.condition).trans (Category.assoc _ _ _))
      _ = t₁ ≫ s₁ ≫ β ≫ α := by rw [hs₁]
      _ = (tB ≫ β) ≫ α := by simp only [tB, Category.assoc]
  refine ConstLEZero.of_integral_base (σ := σ) (IsPullback.of_hasPullback s' σ) (IsPullback.of_hasPullback f' (pullback.fst s' σ)) ?_
  let Y₁ := pullback s' σ
  let eY : Y₁ ⟶ Y' := pullback.fst s' σ
  let sY : Y₁ ⟶ S₂ := pullback.snd s' σ
  let X₁ := pullback f' eY
  let f₁ : X₁ ⟶ Y₁ := pullback.snd f' eY
  have hY₁ : IsPullback (eY ≫ g) sY qY ((tB ≫ β) ≫ α) := by
    rw [← hσt]
    exact (IsPullback.of_hasPullback s' σ).paste_horiz hY
  let eX : X₁ ⟶ X := pullback.fst f' eY ≫ hX'
  have hX₁ : IsPullback eX f₁ (x₁ ≫ π) (eY ≫ g) := (IsPullback.of_hasPullback f' eY).paste_horiz hX
  -- the compactification over `S₂`
  let τ : S₂ ⟶ Spec (.of B) := tB ≫ β
  let N₁ := pullback p τ
  let n₁ : N₁ ⟶ N := pullback.fst p τ
  let pN : N₁ ⟶ S₂ := pullback.snd p τ
  have hN₁ : IsPullback n₁ pN p τ := IsPullback.of_hasPullback p τ
  let YB := pullback qY α
  have hYB : IsPullback (pullback.fst qY α) (pullback.snd qY α) qY α := IsPullback.of_hasPullback qY α
  let gB : N ⟶ YB := pullback.lift (n ≫ π) p (by rw [Category.assoc]; exact hnp)
  have hgB : IsProper gB := by
    let lam : N ⟶ pullback qZ α := pullback.lift n p hnp
    have hlam : IsFinite lam := hfin
    let πB : pullback qZ α ⟶ YB := pullback.map qZ α qY α π (𝟙 _) (𝟙 _) (by simp [qZ]) (by simp)
    have hπB : IsPullback (pullback.fst qZ α) πB π (pullback.fst qY α) := by
      refine IsPullback.of_bot (v₂₁ := pullback.snd qY α) (v₂₂ := qY) (h₃₁ := α) ?_ (by simp [πB]) hYB
      have h₂ : πB ≫ pullback.snd qY α = pullback.snd qZ α := by simp [πB]
      rw [h₂]
      exact IsPullback.of_hasPullback qZ α
    have hπBp : IsProper πB := MorphismProperty.of_isPullback hπB inferInstance
    have h₂ : gB = lam ≫ πB := by
      refine pullback.hom_ext ?_ ?_ <;> simp [gB, lam, πB]
    rw [h₂]
    infer_instance
  let yB : Y₁ ⟶ YB := pullback.lift (eY ≫ g) (sY ≫ τ) (hY₁.w.trans (Category.assoc _ _ _).symm)
  have hyB : IsPullback yB sY (pullback.snd qY α) τ := by
    refine IsPullback.of_right (h₁₂ := pullback.fst qY α) (h₂₂ := α) (v₁₃ := qY) ?_ (pullback.lift_snd _ _ _) hYB
    rw [pullback.lift_fst]
    exact hY₁
  let gY : N₁ ⟶ Y₁ := hY₁.lift (n₁ ≫ n ≫ π) pN (by
    rw [Category.assoc, Category.assoc]
    have h₂ : n ≫ π ≫ qY = p ≫ α := hnp
    rw [h₂, reassoc_of% hN₁.w])
  have hgY₁ : gY ≫ eY ≫ g = n₁ ≫ n ≫ π := hY₁.lift_fst _ _ _
  have hgY₂ : gY ≫ sY = pN := hY₁.lift_snd _ _ _
  have hgY : IsPullback n₁ gY gB yB := by
    refine IsPullback.of_bot (v₂₁ := sY) (v₂₂ := pullback.snd qY α) (h₃₁ := τ) ?_ ?_ hyB
    · rw [hgY₂, pullback.lift_snd]
      exact hN₁
    · refine pullback.hom_ext ?_ ?_
      · rw [Category.assoc, Category.assoc, pullback.lift_fst, pullback.lift_fst, hgY₁]
      · rw [Category.assoc, Category.assoc, pullback.lift_snd, pullback.lift_snd, reassoc_of% hgY₂, hN₁.w]
  have hgYp : IsProper gY := MorphismProperty.of_isPullback hgY hgB
  -- the inverse image of `U`
  let nZ : N₁ ⟶ Z := n₁ ≫ n
  let j' : pullback nZ x₁ ⟶ N₁ := pullback.fst nZ x₁
  have hj'i : IsIso (pullback.map nZ (x ≫ U.ι) nZ U.ι (𝟙 N₁) x (𝟙 Z) (by simp) (by simp)) := by
    let m := pullback.map n (x ≫ U.ι) n U.ι (𝟙 N) x (𝟙 Z) (by simp) (by simp)
    have hm : IsIso m := hiso
    have hm₂ : m ≫ pullback.snd n U.ι = pullback.snd n (x ≫ U.ι) ≫ x := pullback.lift_snd _ _ _
    let w : pullback nZ U.ι ⟶ pullback n U.ι := pullback.map (n₁ ≫ n) U.ι n U.ι n₁ (𝟙 _) (𝟙 Z) (by simp) (by simp)
    have hw : w ≫ pullback.snd n U.ι = pullback.snd nZ U.ι := (pullback.lift_snd _ _ _).trans (Category.comp_id _)
    have hinv : inv m ≫ pullback.snd n (x ≫ U.ι) ≫ x = pullback.snd n U.ι := by rw [IsIso.inv_comp_eq, hm₂]
    refine isIso_pullback_map_of_factor x nZ (w ≫ inv m ≫ pullback.snd n (x ≫ U.ι)) ?_
    simp only [Category.assoc]
    rw [hinv, hw]
  have hj'e : j' = pullback.map nZ (x ≫ U.ι) nZ U.ι (𝟙 N₁) x (𝟙 Z) (by simp) (by simp) ≫ pullback.fst nZ U.ι :=
    ((pullback.lift_fst _ _ _).trans (Category.comp_id _)).symm
  have hj'o : IsOpenImmersion j' := by
    rw [hj'e]
    infer_instance
  have hj'r : Set.range j' = n₁ ⁻¹' (n ⁻¹' U) := by
    have h₂ : Set.range (pullback.fst nZ U.ι) = nZ ⁻¹' (U : Set Z) := by rw [Scheme.Pullback.range_fst, Scheme.Opens.range_ι]
    have h₃ : Set.range j' = Set.range (pullback.fst nZ U.ι) := by
      rw [hj'e]
      ext z
      constructor
      · rintro ⟨w, rfl⟩
        exact ⟨_, (Scheme.Hom.comp_apply _ _ _).symm⟩
      · rintro ⟨w, rfl⟩
        obtain ⟨v, rfl⟩ := (inferInstance : Surjective (pullback.map nZ (x ≫ U.ι) nZ U.ι (𝟙 N₁) x (𝟙 Z) (by simp) (by simp))).surj w
        exact ⟨v, Scheme.Hom.comp_apply _ _ _⟩
    rw [h₃, h₂]
    ext z
    change nZ z ∈ U ↔ n (n₁ z) ∈ U
    rw [← Scheme.Hom.comp_apply]
  -- the constant sheaves on it
  have hj' : ConstLEZero (gY ≫ sY) j' E := by
    rw [hgY₂]
    refine constLEZero_of_extendsClopens fun S₃ N₃ T₃ t₃ s₃ g₃ k₃ j₃ hN₃ hT₃ ↦ ?_
    have hj₃ : IsOpenImmersion j₃ := MorphismProperty.of_isPullback hT₃ hj'o
    have h₂ : IsPullback (g₃ ≫ n₁) s₃ p ((t₃ ≫ tB) ≫ β) := by
      rw [Category.assoc]
      exact hN₃.paste_horiz hN₁
    refine hext (t₃ ≫ tB) s₃ (g₃ ≫ n₁) h₂ (fun y hy ↦ htB ?_) j₃ ?_
    · obtain ⟨z, rfl⟩ := hy
      exact ⟨t₃ z, (Scheme.Hom.comp_apply _ _ _).symm⟩
    · ext y
      constructor
      · rintro ⟨z, rfl⟩
        have h₃ : j' (k₃ z) ∈ n₁ ⁻¹' (n ⁻¹' (U : Set Z)) := by
          rw [← hj'r]
          exact ⟨_, rfl⟩
        have h₄ : (g₃ ≫ n₁) (j₃ z) = n₁ (j' (k₃ z)) := by
          rw [Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply j₃ g₃, ← hT₃.w, Scheme.Hom.comp_apply]
        change (g₃ ≫ n₁) (j₃ z) ∈ n ⁻¹' (U : Set Z)
        rw [h₄]
        exact h₃
      · intro hy
        have h₃ : g₃ y ∈ Set.range j' := by
          rw [hj'r]
          change n₁ (g₃ y) ∈ n ⁻¹' (U : Set Z)
          rw [← Scheme.Hom.comp_apply]
          exact hy
        obtain ⟨z, hz⟩ := h₃
        obtain ⟨w, -, hw⟩ := exists_point_of_isPullback hT₃ z y hz
        exact ⟨w, hw⟩
  have hjY : ConstLEZero sY (j' ≫ gY) E := hj'.comp_isProper
  -- the map to `X`
  let TB := pullback n x₁
  let XB := pullback (x₁ ≫ qZ) α
  let vB : TB ⟶ XB := pullback.lift (pullback.snd n x₁) (pullback.fst n x₁ ≫ p) (by rw [← pullback.condition_assoc, Category.assoc, hnp])
  have hvB₁ : Surjective vB := hsurj
  have hvB₂ : IsClosedImmersion vB := hclo
  have hvB : vB ≫ pullback.snd (x₁ ≫ qZ) α = pullback.fst n x₁ ≫ p := pullback.lift_snd _ _ _
  have hXS : IsPullback eX (f₁ ≫ sY) (x₁ ≫ qZ) (τ ≫ α) := by
    have h₂ := hX₁.paste_vert hY₁
    rwa [Category.assoc] at h₂
  let xB : X₁ ⟶ XB := pullback.lift eX (f₁ ≫ sY ≫ τ) (by
    refine hXS.w.trans ?_
    simp only [Category.assoc])
  have hxB : IsPullback xB (f₁ ≫ sY) (pullback.snd (x₁ ≫ qZ) α) τ := by
    refine IsPullback.of_right (h₁₂ := pullback.fst (x₁ ≫ qZ) α) (h₂₂ := α) (v₁₃ := x₁ ≫ qZ) ?_ ?_ (IsPullback.of_hasPullback _ _)
    · rw [pullback.lift_fst]
      exact hXS
    · rw [pullback.lift_snd, Category.assoc]
  let v₁ : pullback nZ x₁ ⟶ X₁ := hX₁.lift (pullback.snd nZ x₁) (j' ≫ gY) (by
    have h₂ : (j' ≫ gY) ≫ eY ≫ g = j' ≫ nZ ≫ π := by
      refine (Category.assoc _ _ _).trans ((congrArg (j' ≫ ·) hgY₁).trans ?_)
      simp only [nZ, Category.assoc]
    rw [h₂]
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ π) pullback.condition.symm).trans (Category.assoc _ _ _)))
  have hv₁ : v₁ ≫ eX = pullback.snd nZ x₁ := hX₁.lift_fst _ _ _
  have hv₂ : v₁ ≫ f₁ = j' ≫ gY := hX₁.lift_snd _ _ _
  have hT := isPullback_map_fst hN₁ n x₁
  have hv : IsPullback (pullback.map (n₁ ≫ n) x₁ n x₁ n₁ (𝟙 X) (𝟙 Z) (by simp) (by simp)) v₁ vB xB := by
    refine IsPullback.of_bot (v₂₁ := f₁ ≫ sY) (v₂₂ := pullback.snd (x₁ ≫ qZ) α) (h₃₁ := τ) ?_ ?_ hxB
    · rw [reassoc_of% hv₂, hgY₂, hvB]
      exact hT
    · refine pullback.hom_ext ?_ ?_
      · have h₂ : vB ≫ pullback.fst (x₁ ≫ qZ) α = pullback.snd n x₁ := pullback.lift_fst _ _ _
        have h₃ : xB ≫ pullback.fst (x₁ ≫ qZ) α = eX := pullback.lift_fst _ _ _
        refine (Category.assoc _ _ _).trans ((congrArg _ h₂).trans (((pullback.lift_snd _ _ _).trans (Category.comp_id _)).trans ?_))
        exact ((Category.assoc _ _ _).trans ((congrArg (v₁ ≫ ·) h₃).trans hv₁)).symm
      · have h₃ : xB ≫ pullback.snd (x₁ ≫ qZ) α = f₁ ≫ sY ≫ τ := pullback.lift_snd _ _ _
        refine (Category.assoc _ _ _).trans ((congrArg _ hvB).trans (hT.w.trans ?_))
        refine Eq.trans ?_ ((Category.assoc _ _ _).trans (congrArg (v₁ ≫ ·) h₃)).symm
        rw [reassoc_of% hv₂, reassoc_of% hgY₂]
        exact Category.assoc _ _ _
  have hv₁s : Surjective v₁ := MorphismProperty.of_isPullback hv hvB₁
  have hv₁c : IsClosedImmersion v₁ := MorphismProperty.of_isPullback hv hvB₂
  refine ConstLEZero.of_closedImmersion v₁ ?_
  rw [hv₂]
  exact hjY

end Compactification

end SGA.SGA1.ExposeXIII
