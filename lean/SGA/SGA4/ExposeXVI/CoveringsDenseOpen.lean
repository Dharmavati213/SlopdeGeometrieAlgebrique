/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeIX.EtaleMorphismDescent
import SGA.SGA1.ExposeXIII.TameHomSheaf
import SGA.SGA4.ExposeXII.TorsorsAlongMorphism
import SGA.SGA4.ExposeXVI.FibrewiseDenseClopen

/-!
# SGA 4 XVI 3.2.1 and 3.2.2: étale coverings of `X` and of `U`

Let `f : X → Y` be a morphism. Suppose that for every étale covering `Z` of `Y`, each open and closed subset of `Z ×_Y X` comes from exactly one open and closed subset of `Z`
(`ClopensBijective f`). Then maps between étale coverings of `Y` are the same as maps between their inverse images on `X` (`full_fEtPullback_of_clopensBijective`,
`faithful_fEtPullback_of_clopensBijective`). This is the part of 3.2.2 which SGA uses.

Let `X → S` be smooth, and `U ⊂ X` a quasi-compact open part which is dense in all fibres. Then the inclusion `U → X` has this property. So an étale covering of `X` is
determined by its restriction to `U` (3.2.1), and `H¹(X, G) → H¹(U, G)` is injective for a finite group `G`.
-/

universe u

open CategoryTheory Limits Opposite AlgebraicGeometry
open AlgebraicGeometry.Scheme (etaleRestrictTorsor)

-- See the comment in `SGA.Foundations.Etale.Functoriality`.
set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace SGA.SGA4.ExposeXVI

open SGA.SGA1 SGA.SGA1.ExposeV

section Criterion

variable {X Y : Scheme.{u}}

/-- The condition (ii) of XVI.3.2.2, in the form "bijective": for every étale covering `Z` of `Y`, each open and closed subset of `Z ×_Y X` is the inverse image of exactly one open
and closed subset of `Z`. -/
def ClopensBijective (f : X ⟶ Y) : Prop :=
  ∀ ⦃Z : Scheme.{u}⦄ (z : Z ⟶ Y), IsFinite z → Etale z → ∀ E : Set ↥(pullback z f), IsClopen E → ∃! D : Set Z, IsClopen D ∧ pullback.fst z f ⁻¹' D = E

variable {f : X ⟶ Y}

/-- An open and closed subset of a covering `Z` whose inverse image on `X` is everything is equal to `Z`. -/
lemma ClopensBijective.eq_univ (hf : ClopensBijective f) {Z : Scheme.{u}} (z : Z ⟶ Y) [IsFinite z] [Etale z] {D : Set Z} (hD : IsClopen D)
    (h : ∀ x, pullback.fst z f x ∈ D) : D = Set.univ :=
  (hf z inferInstance inferInstance Set.univ isClopen_univ).unique ⟨hD, Set.eq_univ_of_forall h⟩ ⟨isClopen_univ, rfl⟩

/-- The condition is stable under a change of base by an étale covering. -/
lemma ClopensBijective.of_isPullback (hf : ClopensBijective f) {X' Y' : Scheme.{u}} {g' : X' ⟶ X} {f' : X' ⟶ Y'} {g : Y' ⟶ Y} [IsFinite g] [Etale g]
    (h : IsPullback g' f' f g) : ClopensBijective f' := by
  intro Z z _ _ E hE
  have hsq : IsPullback (pullback.fst z f') (pullback.snd z f' ≫ g') (z ≫ g) f := (IsPullback.of_hasPullback z f').flip.paste_horiz h |>.flip
  let i : pullback z f' ≅ pullback (z ≫ g) f := hsq.isoPullback
  have hi : i.hom ≫ pullback.fst (z ≫ g) f = pullback.fst z f' := hsq.isoPullback_hom_fst
  have hi' : i.inv ≫ pullback.fst z f' = pullback.fst (z ≫ g) f := hsq.isoPullback_inv_fst
  obtain ⟨D, ⟨hD, hDE⟩, huniq⟩ := hf (z ≫ g) inferInstance inferInstance (i.inv ⁻¹' E) (hE.preimage i.inv.continuous)
  have key (x : ↥(pullback z f')) : i.inv (i.hom x) = x := by rw [← Scheme.Hom.comp_apply, Iso.hom_inv_id]; rfl
  refine ⟨D, ⟨hD, Set.ext fun x ↦ ?_⟩, fun D' hD' ↦ huniq D' ⟨hD'.1, Set.ext fun x ↦ ?_⟩⟩
  · have h₁ : i.hom x ∈ pullback.fst (z ≫ g) f ⁻¹' D ↔ i.hom x ∈ i.inv ⁻¹' E := by rw [hDE]
    rw [Set.mem_preimage, Set.mem_preimage, key, ← Scheme.Hom.comp_apply, hi] at h₁
    exact h₁
  · rw [Set.mem_preimage, Set.mem_preimage, ← hD'.2, Set.mem_preimage, ← Scheme.Hom.comp_apply, hi']

/-- Let `z : Z ⟶ Y` and `z' : Z' ⟶ Y` be étale coverings. Two maps `Z ⟶ Z'` over `Y` are equal if they are equal on `Z ×_Y X`. -/
theorem ClopensBijective.hom_ext (hf : ClopensBijective f) {Z Z' : Scheme.{u}} {z : Z ⟶ Y} {z' : Z' ⟶ Y} [IsFinite z] [Etale z] [IsFinite z'] [Etale z'] {a b : Z ⟶ Z'}
    (ha : a ≫ z' = z) (hb : b ≫ z' = z) (h : pullback.fst z f ≫ a = pullback.fst z f ≫ b) : a = b := by
  have hab : a ≫ z' = b ≫ z' := ha.trans hb.symm
  refine ExposeIX.eq_of_range_lift_subset z' hab ?_
  let e := pullback.lift a b hab
  have hD : IsClopen (e ⁻¹' Set.range (pullback.diagonal z')) :=
    IsClopen.preimage ⟨(pullback.diagonal z').isClosedEmbedding.isClosed_range, (pullback.diagonal z').isOpenEmbedding.isOpen_range⟩ e.continuous
  have huniv := hf.eq_univ z hD fun x ↦ by
    have h₁ : pullback.fst z f ≫ e = (pullback.fst z f ≫ a) ≫ pullback.diagonal z' := by
      apply pullback.hom_ext <;> simp [e, h]
    refine ⟨(pullback.fst z f ≫ a) x, ?_⟩
    rw [← Scheme.Hom.comp_apply, ← h₁, Scheme.Hom.comp_apply]
  rintro _ ⟨x, rfl⟩
  exact huniv.ge (Set.mem_univ x)

/-- Let `u : Z ⟶ Z'` be a map between étale coverings of `Y`. If it is an isomorphism over `X`, it is an isomorphism. -/
theorem ClopensBijective.isIso_of_isIso (hf : ClopensBijective f) {Z Z' : Scheme.{u}} {z : Z ⟶ Y} {z' : Z' ⟶ Y} [IsFinite z] [Etale z] [IsFinite z'] [Etale z'] (a : Z ⟶ Z')
    (ha : a ≫ z' = z) {ZX : Scheme.{u}} {p : ZX ⟶ Z} {aX : ZX ⟶ pullback z' f} (hsq : IsPullback p aX a (pullback.fst z' f)) (hiso : IsIso aX) : IsIso a := by
  have hae : Etale a := by
    have h₁ : Etale (a ≫ z') := by rw [ha]; infer_instance
    exact Etale.of_comp a z'
  have haf : IsFinite a := by
    have h₁ : IsFinite (a ≫ z') := by rw [ha]; infer_instance
    exact IsFinite.of_comp a z'
  -- the map `a` is injective on points with values in a scheme
  let w : pullback a a ⟶ Y := pullback.fst a a ≫ z
  have hw₁ : IsFinite w := inferInstance
  have hw₂ : Etale w := inferInstance
  have h₁ : pullback.fst a a = pullback.snd a a := by
    have e₁ : pullback.snd a a ≫ z = w := by
      change _ = pullback.fst a a ≫ z
      rw [← ha, pullback.condition_assoc]
    refine hf.hom_ext (z := w) (z' := z) rfl e₁ ?_
    let t : pullback w f ⟶ pullback z' f := pullback.lift (pullback.fst w f ≫ pullback.fst a a ≫ a) (pullback.snd w f) (by
      rw [Category.assoc, Category.assoc, ha, ← pullback.condition])
    have ht : t ≫ pullback.fst z' f = pullback.fst w f ≫ pullback.fst a a ≫ a := pullback.lift_fst _ _ _
    let q₁ : pullback w f ⟶ ZX := hsq.lift (pullback.fst w f ≫ pullback.fst a a) t (by rw [ht, Category.assoc])
    let q₂ : pullback w f ⟶ ZX := hsq.lift (pullback.fst w f ≫ pullback.snd a a) t (by rw [ht, Category.assoc, pullback.condition])
    have e₂ : q₁ ≫ aX = q₂ ≫ aX := by rw [hsq.lift_snd, hsq.lift_snd]
    have e₃ : q₁ = q₂ := (cancel_mono aX).1 e₂
    have e₄ : q₁ ≫ p = pullback.fst w f ≫ pullback.fst a a := hsq.lift_fst _ _ _
    have e₅ : q₂ ≫ p = pullback.fst w f ≫ pullback.snd a a := hsq.lift_fst _ _ _
    rw [← e₄, e₃, e₅]
  have hmono : Mono a := by
    refine ⟨fun {T} s t hst ↦ ?_⟩
    have e₁ : pullback.lift (f := a) (g := a) s t hst ≫ pullback.fst a a = s := pullback.lift_fst _ _ _
    have e₂ : pullback.lift (f := a) (g := a) s t hst ≫ pullback.snd a a = t := pullback.lift_snd _ _ _
    exact e₁.symm.trans ((congrArg (_ ≫ ·) h₁).trans e₂)
  have hinj : UniversallyInjective a := inferInstance
  have hsurj : Surjective a := by
    have h₂ : Set.range a = Set.univ := by
      refine hf.eq_univ z' ⟨a.isClosedMap.isClosed_range, a.isOpenMap.isOpen_range⟩ fun x ↦ ?_
      obtain ⟨y, rfl⟩ := aX.surjective x
      exact ⟨p y, by rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, hsq.w]⟩
    exact ⟨Set.range_eq_univ.1 h₂⟩
  exact ExposeIX.isIso_of_etale_of_universallyInjective_of_surjective a

/-- A section over `X` of an étale covering of `Y` comes from a section over `Y`. -/
theorem ClopensBijective.exists_section (hf : ClopensBijective f) {Z : Scheme.{u}} (z : Z ⟶ Y) [IsFinite z] [Etale z] (φ : X ⟶ Z) (hφ : φ ≫ z = f) :
    ∃ σ : Y ⟶ Z, σ ≫ z = 𝟙 Y ∧ f ≫ σ = φ := by
  -- the graph of `φ` comes from an open and closed part of `Z`
  let m : pullback z f ⟶ pullback z z := pullback.lift (pullback.fst z f) (pullback.snd z f ≫ φ) (by rw [pullback.condition, Category.assoc, hφ])
  have hL : IsClopen (m ⁻¹' Set.range (pullback.diagonal z)) :=
    IsClopen.preimage ⟨(pullback.diagonal z).isClosedEmbedding.isClosed_range, (pullback.diagonal z).isOpenEmbedding.isOpen_range⟩ m.continuous
  obtain ⟨D, ⟨hD, hDL⟩, -⟩ := hf z inferInstance inferInstance _ hL
  let W : Z.Opens := ⟨D, hD.isOpen⟩
  have hWc : IsClosedImmersion W.ι := by
    refine IsClosedImmersion.of_isPreimmersion W.ι ?_
    rw [Scheme.Opens.range_ι]
    exact hD.isClosed
  let a : (W : Scheme.{u}) ⟶ Y := W.ι ≫ z
  -- the inverse image on `X` of this part is `X`
  let s : X ⟶ pullback z f := pullback.lift φ (𝟙 X) (by rw [hφ, Category.id_comp])
  have hs₁ : s ≫ pullback.fst z f = φ := pullback.lift_fst _ _ _
  have hs₂ : s ≫ pullback.snd z f = 𝟙 X := pullback.lift_snd _ _ _
  have hsm : s ≫ m = φ ≫ pullback.diagonal z := by
    apply pullback.hom_ext
    · simp [m, hs₁]
    · simp [m, reassoc_of% hs₂]
  have hrange : Set.range φ ⊆ Set.range W.ι := by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨x, rfl⟩
    have h₁ : s x ∈ pullback.fst z f ⁻¹' D := by
      rw [hDL]
      exact ⟨φ x, by rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, hsm]⟩
    rwa [Set.mem_preimage, ← Scheme.Hom.comp_apply, hs₁] at h₁
  let φ' : X ⟶ W := IsOpenImmersion.lift W.ι φ hrange
  have hφ' : φ' ≫ W.ι = φ := IsOpenImmersion.lift_fac W.ι φ hrange
  have key : pullback.fst a f = pullback.snd a f ≫ φ' := by
    rw [← cancel_mono W.ι]
    let t : pullback a f ⟶ pullback z f := pullback.lift (pullback.fst a f ≫ W.ι) (pullback.snd a f) (by rw [Category.assoc]; exact pullback.condition)
    have ht₁ : t ≫ pullback.fst z f = pullback.fst a f ≫ W.ι := pullback.lift_fst _ _ _
    have ht₂ : t ≫ pullback.snd z f = pullback.snd a f := pullback.lift_snd _ _ _
    have hm : pullback.lift (f := z) (g := z) (pullback.fst a f ≫ W.ι) (pullback.snd a f ≫ φ) (by
        rw [Category.assoc, Category.assoc, hφ]; exact pullback.condition) = t ≫ m := by
      apply pullback.hom_ext
      · simp [m, ht₁]
      · simp [m, reassoc_of% ht₂]
    have h₁ := ExposeIX.eq_of_range_lift_subset z (u := pullback.fst a f ≫ W.ι) (v := pullback.snd a f ≫ φ) (by
      rw [Category.assoc, Category.assoc, hφ]; exact pullback.condition) (by
        rintro _ ⟨x, rfl⟩
        rw [hm, Scheme.Hom.comp_apply]
        have h₂ : t x ∈ pullback.fst z f ⁻¹' D := by
          rw [Set.mem_preimage, ← Scheme.Hom.comp_apply, ht₁, Scheme.Hom.comp_apply]
          exact (pullback.fst a f x).2
        rw [hDL] at h₂
        exact h₂)
    rw [h₁, Category.assoc, hφ']
  have hiso : IsIso (pullback.snd a f) := by
    refine ⟨pullback.lift φ' (𝟙 X) (by rw [reassoc_of% hφ', hφ, Category.id_comp]), ?_, pullback.lift_snd _ _ _⟩
    apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst, ← key, Category.id_comp]
    · rw [Category.assoc, pullback.lift_snd, Category.comp_id, Category.id_comp]
  have hY : IsIso a := by
    let e : pullback (𝟙 Y) f ⟶ X := pullback.snd (𝟙 Y) f
    refine hf.isIso_of_isIso (z := a) (z' := 𝟙 Y) a (Category.comp_id a) (p := pullback.fst a f) (aX := pullback.snd a f ≫ inv e) ?_ inferInstance
    refine IsPullback.of_iso (IsPullback.of_hasPullback a f) (Iso.refl _) (Iso.refl _) (asIso e).symm (Iso.refl _) (by simp) (by simp) (by simp) ?_
    have h₁ : e ≫ f = pullback.fst (𝟙 Y) f := by rw [← pullback.condition, Category.comp_id]
    simp [IsIso.eq_inv_comp, h₁]
  refine ⟨inv a ≫ W.ι, by rw [Category.assoc]; exact IsIso.inv_hom_id a, ?_⟩
  have h₁ : f = φ' ≫ a := by rw [reassoc_of% hφ', hφ]
  rw [h₁, Category.assoc, IsIso.hom_inv_id_assoc, hφ']

/-- **XVI.3.2.2, (ii) ⟹ (i)**, the form "fully faithful": maps between étale coverings of `Y` are the same as maps between their inverse images on `X`. Here is the uniqueness. -/
theorem faithful_fEtPullback_of_clopensBijective (hf : ClopensBijective f) : (FEt.pullback f).Faithful where
  map_injective {A B} a b hab := by
    have hA₁ : IsFinite A.hom := A.prop.1
    have hA₂ : Etale A.hom := A.prop.2
    have hB₁ : IsFinite B.hom := B.prop.1
    have hB₂ : Etale B.hom := B.prop.2
    refine MorphismProperty.Over.Hom.ext (hf.hom_ext (MorphismProperty.Over.w a) (MorphismProperty.Over.w b) ?_)
    have h (c : A ⟶ B) : ((FEt.pullback f).map c).left ≫ pullback.fst B.hom f = pullback.fst A.hom f ≫ c.left := pullback.lift_fst _ _ _
    rw [← h, ← h, hab]

/-- **XVI.3.2.2, (ii) ⟹ (i)**, the form "fully faithful". Here is the existence. -/
theorem full_fEtPullback_of_clopensBijective (hf : ClopensBijective f) : (FEt.pullback f).Full where
  map_surjective {A B} g := by
    have hA₁ : IsFinite A.hom := A.prop.1
    have hA₂ : Etale A.hom := A.prop.2
    have hB₁ : IsFinite B.hom := B.prop.1
    have hB₂ : Etale B.hom := B.prop.2
    let AX : Scheme.{u} := pullback A.hom f
    let gl : AX ⟶ pullback B.hom f := g.left
    have hgl : gl ≫ pullback.snd B.hom f = pullback.snd A.hom f := MorphismProperty.Over.w g
    have hfA : ClopensBijective (pullback.fst A.hom f) := hf.of_isPullback (IsPullback.of_hasPullback A.hom f).flip
    let φ : AX ⟶ pullback B.hom A.hom := pullback.lift (gl ≫ pullback.fst B.hom f) (pullback.fst A.hom f) (by
      rw [Category.assoc, pullback.condition, reassoc_of% hgl, pullback.condition])
    obtain ⟨σ, hσ₁, hσ₂⟩ := hfA.exists_section (pullback.snd B.hom A.hom) φ (pullback.lift_snd _ _ _)
    let a : A.left ⟶ B.left := σ ≫ pullback.fst B.hom A.hom
    have ha : a ≫ B.hom = A.hom := by
      rw [Category.assoc, pullback.condition, reassoc_of% hσ₁]
    have hfa : pullback.fst A.hom f ≫ a = gl ≫ pullback.fst B.hom f := by
      rw [← Category.assoc, hσ₂]
      exact pullback.lift_fst _ _ _
    refine ⟨MorphismProperty.Over.homMk a ha, MorphismProperty.Over.Hom.ext ?_⟩
    refine pullback.hom_ext ?_ ?_
    · have h₁ : ((FEt.pullback f).map (MorphismProperty.Over.homMk a ha : A ⟶ B)).left ≫ pullback.fst B.hom f = pullback.fst A.hom f ≫ a := pullback.lift_fst _ _ _
      exact h₁.trans hfa
    · have h₁ : ((FEt.pullback f).map (MorphismProperty.Over.homMk a ha : A ⟶ B)).left ≫ pullback.snd B.hom f = pullback.snd A.hom f := pullback.lift_snd _ _ _
      exact h₁.trans hgl.symm

end Criterion

section DenseOpen

variable {X S U : Scheme.{u}} (p : X ⟶ S) [Smooth p] (j : U ⟶ X) [IsOpenImmersion j] [QuasiCompact j]

omit [Smooth p] [IsOpenImmersion j] [QuasiCompact j] in
/-- If `U` is dense in the fibres of `X`, then `U ×_X Z` is dense in the fibres of `Z`, for `Z` étale over `X`. -/
theorem dense_fibres_of_etale (hU : ∀ s : S, Dense (p.fiberι s ⁻¹' Set.range j)) {Z : Scheme.{u}} (z : Z ⟶ X) [Etale z] (s : S) :
    Dense ((z ≫ p).fiberι s ⁻¹' Set.range (pullback.fst z j)) := by
  -- the fibre of `Z` is étale over the fibre of `X`
  let q : (z ≫ p).fiber s ⟶ p.fiber s := pullback.map _ _ _ _ z (𝟙 _) (𝟙 _) (by simp) (by simp)
  have hq : q ≫ p.fiberι s = (z ≫ p).fiberι s ≫ z := pullback.lift_fst _ _ _
  have hsq : IsPullback ((z ≫ p).fiberι s) q z (p.fiberι s) := by
    refine IsPullback.flip (IsPullback.of_right ?_ hq (IsPullback.of_hasPullback p (S.fromSpecResidueField s)).flip)
    have h₁ : q ≫ pullback.snd p (S.fromSpecResidueField s) = pullback.snd (z ≫ p) (S.fromSpecResidueField s) := (pullback.lift_snd _ _ _).trans (Category.comp_id _)
    rw [h₁]
    exact (IsPullback.of_hasPullback (z ≫ p) (S.fromSpecResidueField s)).flip
  have hqe : Etale q := MorphismProperty.of_isPullback hsq inferInstance
  have h₂ := (hU s).preimage q.isOpenMap
  refine h₂.mono fun x hx ↦ ?_
  have h₃ : z ((z ≫ p).fiberι s x) ∈ Set.range j := by
    rw [← Scheme.Hom.comp_apply, ← hq, Scheme.Hom.comp_apply]
    exact hx
  have h₄ : Set.range (pullback.fst z j) = z ⁻¹' Set.range j := Scheme.Pullback.range_fst z j
  rw [Set.mem_preimage, h₄]
  exact h₃

include p in
/-- A quasi-compact open part which is dense in all fibres of a smooth scheme satisfies the condition (ii) of XVI.3.2.2, also for étale schemes over `X` which are not finite. -/
theorem existsUnique_isClopen_preimage_of_etale (hU : ∀ s : S, Dense (p.fiberι s ⁻¹' Set.range j)) {Z : Scheme.{u}} (z : Z ⟶ X) [Etale z] (E : Set ↥(pullback z j))
    (hE : IsClopen E) : ∃! D : Set Z, IsClopen D ∧ pullback.fst z j ⁻¹' D = E :=
  existsUnique_isClopen_preimage (z ≫ p) (pullback.fst z j) (dense_fibres_of_etale p j hU z) hE

include p in
/-- A quasi-compact open part which is dense in all fibres of a smooth scheme satisfies the condition (ii) of XVI.3.2.2. -/
theorem clopensBijective_of_dense_fibres (hU : ∀ s : S, Dense (p.fiberι s ⁻¹' Set.range j)) : ClopensBijective j :=
  fun _ z _ _ E hE ↦ existsUnique_isClopen_preimage_of_etale p j hU z E hE

include p in
/-- **XVI.3.2.1**: let `X ⟶ S` be smooth, and `j : U ⟶ X` a quasi-compact open immersion such that the fibre `U_s` is dense in `X_s` for every `s`. The functor `X' ↦ X'|U` from the
étale coverings of `X` to those of `U` is fully faithful. (SGA does not suppose that `j` is quasi-compact.) -/
theorem full_faithful_fEtPullback_of_dense_fibres (hU : ∀ s : S, Dense (p.fiberι s ⁻¹' Set.range j)) : (FEt.pullback j).Full ∧ (FEt.pullback j).Faithful :=
  have h := clopensBijective_of_dense_fibres p j hU
  ⟨full_fEtPullback_of_clopensBijective h, faithful_fEtPullback_of_clopensBijective h⟩

include p in
/-- **XVI.3.2.1**, the second sentence: in the same situation, let `G` be a sheaf of groups on `X` which is locally constant with finite values (for example the constant sheaf of a
finite group). Two torsors on `X` under `G` whose restrictions to `U` are isomorphic are isomorphic: `H¹(X, G) ⟶ H¹(U, G)` is injective. -/
theorem nonempty_iso_of_etaleRestrictTorsor_iso (hU : ∀ s : S, Dense (p.fiberι s ⁻¹' Set.range j)) {G : X.Etaleᵒᵖ ⥤ GrpCat.{u}}
    (hG : Presieve.IsSheaf X.smallEtaleTopology (G ⋙ forget GrpCat)) (hfin : Scheme.IsLocallyConstantFiniteSheaf (ExposeXIII.groupSheaf hG))
    (P Q : Torsor X.smallEtaleTopology G) (φ : etaleRestrictTorsor j P ≅ etaleRestrictTorsor j Q) : Nonempty (P ≅ Q) := by
  have hf := clopensBijective_of_dense_fibres p j hU
  have hQ : Scheme.IsLocallyConstantFiniteSheaf Q.toSheaf := Scheme.isLocallyConstantFiniteSheaf_torsor hG hfin Q
  obtain ⟨E, hE, ⟨i⟩⟩ := ExposeXIII.exists_etaleYoneda_iso (ExposeXIII.isLocallyConstantFiniteSheaf_homSheaf P Q hQ)
  have hE' : Etale E.hom := E.prop
  -- the isomorphism is a section over `U`
  let σ : (Torsor.homSheaf P Q).obj.obj (op (Scheme.Etale.mk j)) := (Torsor.homSheafEquiv P Q _).symm (Scheme.overHomOfRestrict j φ.hom)
  let s : (show X.Etale from Scheme.Etale.mk j) ⟶ E := i.inv.hom.app (op (Scheme.Etale.mk j)) σ
  obtain ⟨τ, hτ, -⟩ := hf.exists_section E.hom s.left (MorphismProperty.Over.w s)
  let t : Scheme.Etale.top X ⟶ E := MorphismProperty.Over.homMk τ hτ
  let ψ := Torsor.homSheafEquiv P Q _ (i.hom.hom.app (op (Scheme.Etale.top X)) t)
  exact ⟨asIso (ExposeXII.homOfOverTop ψ)⟩

end DenseOpen

end SGA.SGA4.ExposeXVI
