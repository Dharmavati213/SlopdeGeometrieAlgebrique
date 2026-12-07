/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeVIII.DescentDatumOfAction

/-!
# SGA 1, Exposé VIII.7.10: the descent datum of an involution, over an open subset of the covering

Let `g : S' ⟶ S` be a principal covering of affine schemes, with group `G`. Let `γ` be an element of `G` with `γ² = 1`, and
let `R` be an open subset of `S'` such that `R` and its image by `γ` cover `S'`. Let `G` act on a scheme `Y` over `S'`.

The action is a descent datum on `Y`. Restrict it to `R`. If the restricted descent datum is effective, then each point `y` of `Y`
over `R` has this property: an affine open subset of `Y` contains `y` and its image by `γ`
(`exists_isAffineOpen_of_isEffective_pullbackBase`).
-/

universe u

open CategoryTheory Limits AlgebraicGeometry

namespace SGA.SGA1.ExposeVIII

open ExposeV (sumCopies sumCopiesToBase IsRightAction)

variable {S S' : Scheme.{u}} {g : S' ⟶ S}

/-- Two points of `X' ×_{S'} S₁` are equivalent for the pulled back descent datum, if their images in `X'` are equivalent. -/
lemma DescentDatum.exists_hom_pullbackBase (D : DescentDatum g) {S₁ : Scheme.{u}} (π : S₁ ⟶ S') {Z : Scheme.{u}}
    (u v : Z ⟶ pullback D.a π) (r : Z ⟶ D.X'') (hu : r ≫ D.q₁ = u ≫ pullback.fst D.a π)
    (hv : r ≫ D.q₂ = v ≫ pullback.fst D.a π) :
    ∃ r' : Z ⟶ (D.pullbackBase π).X'', r' ≫ (D.pullbackBase π).q₁ = u ∧ r' ≫ (D.pullbackBase π).q₂ = v := by
  have h₁ : (r ≫ D.b) ≫ pullback.fst g g = (u ≫ pullback.snd D.a π) ≫ π := by
    rw [Category.assoc, ← D.isPullback₁.w, ← Category.assoc, hu, Category.assoc, Category.assoc, pullback.condition]
  have h₂ : (r ≫ D.b) ≫ pullback.snd g g = (v ≫ pullback.snd D.a π) ≫ π := by
    rw [Category.assoc, ← D.isPullback₂.w, ← Category.assoc, hv, Category.assoc, Category.assoc, pullback.condition]
  have e : ((r ≫ D.b) ≫ pullback.fst g g) ≫ g = ((r ≫ D.b) ≫ pullback.snd g g) ≫ g := by
    rw [Category.assoc (r ≫ D.b), pullback.condition, Category.assoc (r ≫ D.b)]
  have e' : (u ≫ pullback.snd D.a π) ≫ π ≫ g = (v ≫ pullback.snd D.a π) ≫ π ≫ g := by
    rw [← Category.assoc, ← h₁, e, h₂, Category.assoc]
  obtain ⟨σ, hσ₁, hσ₂⟩ : ∃ σ : Z ⟶ pullback (π ≫ g) (π ≫ g), σ ≫ pullback.fst _ _ = u ≫ pullback.snd D.a π ∧
      σ ≫ pullback.snd _ _ = v ≫ pullback.snd D.a π :=
    ⟨pullback.lift _ _ e', pullback.lift_fst _ _ _, pullback.lift_snd _ _ _⟩
  have hσ : r ≫ D.b = σ ≫ pullbackBaseπ'' π := by
    apply pullback.hom_ext
    · rw [h₁, Category.assoc σ, pullbackBaseπ''_fst, ← Category.assoc σ, hσ₁]
    · rw [h₂, Category.assoc σ, pullbackBaseπ''_snd, ← Category.assoc σ, hσ₂]
  obtain ⟨r', hr₁, hr₂⟩ : ∃ r' : Z ⟶ pullback D.b (pullbackBaseπ'' π), r' ≫ pullback.fst _ _ = r ∧ r' ≫ pullback.snd _ _ = σ :=
    ⟨pullback.lift r σ hσ, pullback.lift_fst _ _ _, pullback.lift_snd _ _ _⟩
  refine ⟨r', ?_, ?_⟩
  · change r' ≫ D.pullbackBaseQ₁ π = u
    apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst, ← Category.assoc, hr₁, hu]
    · rw [Category.assoc, pullback.lift_snd, ← Category.assoc, hr₂, hσ₁]
  · change r' ≫ D.pullbackBaseQ₂ π = v
    apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst, ← Category.assoc, hr₁, hv]
    · rw [Category.assoc, pullback.lift_snd, ← Category.assoc, hr₂, hσ₂]

variable {Y : Scheme.{u}} {G : Type u} [Group G] {T : G → (S' ⟶ S')}
  (hTg : ∀ γ, T γ ≫ g = g) {a : Y ⟶ S'} {t : G → (Y ⟶ Y)} (ha : ∀ γ, t γ ≫ a = a ≫ T γ)

/-- VIII.7.10: let `R` be an open subset of `S'` such that `R` and its image by the involution `γ` cover `S'`. Suppose that the
descent datum of the action, restricted to `R`, is effective. Then for each point `y` over `R` there is an affine open subset of
`Y` that contains `y` and its image by `γ`. -/
theorem exists_isAffineOpen_of_isEffective_pullbackBase [IsAffine S] [IsAffine S'] [IsIso (actionGraph hTg)]
    (hT : IsRightAction T) (ht : IsRightAction t) {γ : G} (hγ : γ * γ = 1) (R : S'.Opens) (hR : ∀ x, x ∈ R ∨ T γ x ∈ R)
    (heff : ((DescentDatum.ofAction hTg ha hT ht).pullbackBase R.ι).IsEffective) (y : Y) (hy : a y ∈ R) :
    ∃ U : Y.Opens, IsAffineOpen U ∧ y ∈ U ∧ t γ y ∈ U := by
  let D := DescentDatum.ofAction hTg ha hT ht
  obtain ⟨X, f, h, hX, hq⟩ := heff
  let i : pullback a R.ι ⟶ Y := pullback.fst a R.ι
  let a' : pullback a R.ι ⟶ R.toScheme := pullback.snd a R.ι
  have hia : i ≫ a = a' ≫ R.ι := pullback.condition
  have hX : IsPullback h a' f (R.ι ≫ g) := hX
  have hrange (z : Y) (hz : a z ∈ R) : ∃ w, i w = z := by
    obtain ⟨w, hw, -⟩ := Scheme.exists_preimage_of_isPullback (IsPullback.of_hasPullback a R.ι) z ⟨a z, hz⟩ rfl
    exact ⟨w, hw⟩
  have hmem (w : ↥(pullback a R.ι)) : a (i w) ∈ R := by
    have e : a (i w) = R.ι (a' w) := congr($hia w)
    rw [e]
    exact (a' w).2
  have hi : Function.Injective i := i.isOpenEmbedding.injective
  obtain ⟨y', hy'⟩ := hrange y hy
  obtain ⟨N, hN, hyN⟩ : ∃ N : X.Opens, IsAffineOpen N ∧ h y' ∈ N := by
    obtain ⟨_, ⟨N, hN, rfl⟩, hyN, -⟩ :=
      X.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ (h y')) isOpen_univ
    exact ⟨N, hN, hyN⟩
  let h' : pullback a R.ι ⟶ X := h
  let A : (pullback a R.ι).Opens := h' ⁻¹ᵁ N
  -- the inverse image of `N` is affine over `R`
  have hAaff : IsAffineHom (A.ι ≫ a') := by
    have : IsAffine N.toScheme := hN
    have h₁ : IsAffineHom (N.ι ≫ f) := isAffineHom_of_isAffine _
    have h₂ : IsPullback (h' ∣_ N) (A.ι ≫ a') (N.ι ≫ f) (R.ι ≫ g) :=
      (isPullback_morphismRestrict h' N).paste_vert hX
    exact MorphismProperty.of_isPullback h₂ h₁
  -- two conjugate points over `R` lie in it together
  have hconj (w w' : ↥(pullback a R.ι)) (e : t γ (i w) = i w') : h w = h w' := by
    let K := Spec ((pullback a R.ι).residueField w)
    let m : K ⟶ pullback a R.ι := (pullback a R.ι).fromSpecResidueField w
    let o : K := IsLocalRing.closedPoint _
    have hmo : m o = w := Scheme.fromSpecResidueField_apply _ _
    have hsub : Set.range (m ≫ i ≫ t γ) ⊆ Set.range i := by
      rintro _ ⟨p, rfl⟩
      have hp : m p = w := Scheme.fromSpecResidueField_apply _ _
      refine ⟨w', ?_⟩
      change i w' = t γ (i (m p))
      rw [hp, e]
    let n : K ⟶ pullback a R.ι := IsOpenImmersion.lift i (m ≫ i ≫ t γ) hsub
    have hn : n ≫ i = m ≫ i ≫ t γ := IsOpenImmersion.lift_fac _ _ _
    have h₀ : Sigma.ι (fun _ : G ↦ Y) γ ≫ sumCopiesToBase Y G = 𝟙 Y := Sigma.ι_desc _ _
    obtain ⟨r', hr₁, hr₂⟩ := D.exists_hom_pullbackBase R.ι m n ((m ≫ i) ≫ Sigma.ι (fun _ : G ↦ Y) γ)
      (by
        change ((m ≫ i) ≫ Sigma.ι (fun _ : G ↦ Y) γ) ≫ sumCopiesToBase Y G = m ≫ i
        rw [Category.assoc, h₀, Category.comp_id])
      (by
        change ((m ≫ i) ≫ Sigma.ι (fun _ : G ↦ Y) γ) ≫ actionMap t = n ≫ i
        rw [Category.assoc, ι_actionMap, hn, Category.assoc])
    have hmn : m ≫ h' = n ≫ h' := by
      have e₁ : m ≫ h' = r' ≫ (D.pullbackBase R.ι).q₁ ≫ h := by
        rw [← Category.assoc, hr₁]
        rfl
      have e₂ : n ≫ h' = r' ≫ (D.pullbackBase R.ι).q₂ ≫ h := by
        rw [← Category.assoc, hr₂]
        rfl
      rw [e₁, e₂]
      exact congrArg (r' ≫ ·) hq
    have hno : n o = w' := hi (by
      have e₁ : i (n o) = t γ (i (m o)) := congr($hn o)
      rw [e₁, hmo, e])
    have e₂ : h (m o) = h (n o) := congr($hmn o)
    rwa [hmo, hno] at e₂
  let U₁ : Y.Opens := i ''ᵁ A
  let U : Y.Opens := U₁ ⊔ t γ ⁻¹ᵁ U₁
  have htt : t γ ≫ t γ = 𝟙 Y := by rw [← ht.map_mul, hγ, ht.map_one]
  have htt' (z : Y) : t γ (t γ z) = z := congr($htt z)
  have hTT : T γ ≫ T γ = 𝟙 S' := by rw [← hT.map_mul, hγ, hT.map_one]
  have hTT' (z : S') : T γ (T γ z) = z := congr($hTT z)
  have hat (z : Y) : a (t γ z) = T γ (a z) := congr($(ha γ) z)
  -- over `R`, the open subset `U` is `U₁`
  have hUU₁ (z : Y) (hz : z ∈ U) (hzR : a z ∈ R) : z ∈ U₁ := by
    rcases hz with hz | hz
    · exact hz
    · obtain ⟨w', hw'A, hw'⟩ : ∃ w', w' ∈ A ∧ i w' = t γ z := hz
      obtain ⟨w, hw⟩ := hrange z hzR
      refine ⟨w, ?_, hw⟩
      have e := hconj w w' (by rw [hw, hw'])
      change h w ∈ N
      rw [e]
      exact hw'A
  have hUt (z : Y) : t γ z ∈ U ↔ z ∈ U := by
    constructor
    · rintro (hz | hz)
      · exact Or.inr hz
      · refine Or.inl ?_
        have hz' : t γ (t γ z) ∈ U₁ := hz
        rwa [htt'] at hz'
    · rintro (hz | hz)
      · refine Or.inr ?_
        change t γ (t γ z) ∈ U₁
        rwa [htt']
      · exact Or.inl hz
  -- the part of `U` over an affine open subset of `R` is affine
  have hpart (M : S'.Opens) (hM : IsAffineOpen M) (hMR : M ≤ R) : IsAffineOpen (U ⊓ a ⁻¹ᵁ M) := by
    have hM' : IsAffineOpen (R.ι ⁻¹ᵁ M) := by
      refine (R.ι.isAffineOpen_iff_of_isOpenImmersion).1 ?_
      rw [Scheme.Hom.image_preimage_eq_opensRange_inf, Scheme.Opens.opensRange_ι, inf_eq_right.2 hMR]
      exact hM
    have h₁ : IsAffineOpen (i ''ᵁ (A.ι ''ᵁ ((A.ι ≫ a') ⁻¹ᵁ (R.ι ⁻¹ᵁ M)))) :=
      ((hM'.preimage (A.ι ≫ a')).image_of_isOpenImmersion A.ι).image_of_isOpenImmersion i
    have h₂ : i ''ᵁ (A.ι ''ᵁ ((A.ι ≫ a') ⁻¹ᵁ (R.ι ⁻¹ᵁ M))) = U ⊓ a ⁻¹ᵁ M := by
      ext z
      constructor
      · rintro ⟨w, ⟨v, hv, rfl⟩, rfl⟩
        refine ⟨Or.inl ⟨A.ι v, v.2, rfl⟩, ?_⟩
        have e : a (i (A.ι v)) = R.ι (a' (A.ι v)) := congr($hia (A.ι v))
        change a (i (A.ι v)) ∈ M
        rw [e]
        exact hv
      · rintro ⟨hz, hzM⟩
        obtain ⟨w, hwA, rfl⟩ := hUU₁ z hz (hMR hzM)
        refine ⟨w, ⟨⟨w, hwA⟩, ?_, rfl⟩, rfl⟩
        have e : a (i w) = R.ι (a' w) := congr($hia w)
        change R.ι (a' w) ∈ M
        rw [← e]
        exact hzM
    rwa [h₂] at h₁
  have hUaff : IsAffineHom (U.ι ≫ a) := by
    have key (M : S'.Opens) (hM : IsAffineOpen (U ⊓ a ⁻¹ᵁ M)) : IsAffineOpen ((U.ι ≫ a) ⁻¹ᵁ M) := by
      refine (U.ι.isAffineOpen_iff_of_isOpenImmersion).1 ?_
      rw [Scheme.Hom.comp_preimage, Scheme.Hom.image_preimage_eq_opensRange_inf, Scheme.Opens.opensRange_ι]
      exact hM
    have hiso : IsIso (t γ) := ⟨t γ, htt, htt⟩
    have hTiso : IsIso (T γ) := ⟨T γ, hTT, hTT⟩
    refine isAffineHom_of_forall_exists_isAffineOpen _ fun x ↦ ?_
    rcases hR x with hx | hx
    · obtain ⟨_, ⟨M, hM, rfl⟩, hxM, hMR⟩ := S'.isBasis_affineOpens.exists_subset_of_mem_open hx R.2
      exact ⟨M, hxM, hM, key M (hpart M hM hMR)⟩
    · obtain ⟨_, ⟨M, hM, rfl⟩, hxM, hMR⟩ := S'.isBasis_affineOpens.exists_subset_of_mem_open hx R.2
      refine ⟨T γ ⁻¹ᵁ M, hxM, hM.preimage_of_isIso (T γ), key _ ?_⟩
      have h₁ : IsAffineOpen (t γ ⁻¹ᵁ (U ⊓ a ⁻¹ᵁ M)) := (hpart M hM hMR).preimage_of_isIso (t γ)
      have h₂ : t γ ⁻¹ᵁ (U ⊓ a ⁻¹ᵁ M) = U ⊓ a ⁻¹ᵁ (T γ ⁻¹ᵁ M) := by
        ext z
        refine and_congr (hUt z) ?_
        change a (t γ z) ∈ M ↔ T γ (a z) ∈ M
        rw [hat]
      rwa [h₂] at h₁
  have hyU : y ∈ U := Or.inl ⟨y', hyN, hy'⟩
  exact ⟨U, isAffine_of_isAffineHom (U.ι ≫ a), hyU, (hUt y).2 hyU⟩

end SGA.SGA1.ExposeVIII
