/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.Limits.FiniteEtale
import SGA.SGA1.ExposeV.QuotientDescent

/-!
# A double covering glued from two trivial ones

Let `S` be a scheme covered by two open sets `V`, `W`, and let `V ⊓ W` be the disjoint union of two
open sets `N true`, `N false`. Glue two copies of `V` with two copies of `W`: the sheets are kept
over `N false` and exchanged over `N true`. The result is a finite étale morphism `p : P ⟶ S`
(`exists_twistedDoubleCover`). It is used for the counterexample to IX.6.1.
-/

universe u

open CategoryTheory Limits TopologicalSpace AlgebraicGeometry

namespace SGA.SGA1.ExposeIX

namespace TwistedDoubleCover

/-- Two copies of a scheme, mapped to it, form a finite étale covering. -/
lemma isFinite_and_etale_sigmaDesc_bool (T : Scheme.{u}) :
    IsFinite (Sigma.desc fun _ : ULift.{u} Bool ↦ 𝟙 T) ∧
      Etale (Sigma.desc fun _ : ULift.{u} Bool ↦ 𝟙 T) := by
  have : IsZariskiLocalAtSource @Etale :=
    HasRingHomProperty.instIsZariskiLocalAtSource (Q := RingHom.Etale)
  exact ⟨ExposeV.isFinite_sigmaDesc _ fun _ ↦ inferInstance,
    IsZariskiLocalAtSource.sigmaDesc (P := @Etale) fun _ ↦ inferInstance⟩

-- Needed to find the instance (from `HasAffineProperty`).
set_option backward.isDefEq.respectTransparency false in
lemma isZariskiLocalAtTarget_isFinite :
    IsZariskiLocalAtTarget (@IsFinite : MorphismProperty Scheme.{u}) := inferInstance

section Glue

variable {T M : Scheme.{u}} (j : M ⟶ T) (N : Bool → M.Opens)

/-- The four pieces of two copies of `M`, each cut into `N true` and `N false`. -/
noncomputable abbrev pieces (a : ULift.{u} (Bool × Bool)) : Scheme.{u} := (N a.down.1 : Scheme.{u})

/-- The four pieces mapped to two copies of `T`: the piece `N w` of the copy `i` goes to the copy
`σ w i`. -/
noncomputable def twistMap (σ : Bool → Bool → Bool) :
    ∐ pieces N ⟶ ∐ fun _ : ULift.{u} Bool ↦ T :=
  Sigma.desc fun a ↦ (N a.down.1).ι ≫ j ≫
    Sigma.ι (fun _ : ULift.{u} Bool ↦ T) ⟨σ a.down.1 a.down.2⟩

/-- The four pieces mapped to `M`. -/
noncomputable def twistBase : ∐ pieces N ⟶ M :=
  Sigma.desc fun a ↦ (N a.down.1).ι

lemma twistMap_comp (σ : Bool → Bool → Bool) :
    twistMap j N σ ≫ Sigma.desc (fun _ ↦ 𝟙 T) = twistBase N ≫ j := by
  refine Sigma.hom_ext _ _ fun a ↦ ?_
  simp [twistMap, twistBase]

lemma twistMap_apply (σ : Bool → Bool → Bool) (a : ULift.{u} (Bool × Bool)) (x : pieces N a) :
    twistMap j N σ (Sigma.ι (pieces N) a x) =
      Sigma.ι (fun _ : ULift.{u} Bool ↦ T) ⟨σ a.down.1 a.down.2⟩ (j ((N a.down.1).ι x)) := by
  rw [← Scheme.Hom.comp_apply, twistMap, Sigma.ι_desc]
  rfl

lemma exists_sigmaι_eq {I : Type u} (f : I → Scheme.{u}) (z : (∐ f : Scheme.{u})) :
    ∃ (i : I) (t : f i), Sigma.ι f i t = z := by
  obtain ⟨⟨i, t⟩, rfl⟩ := (sigmaMk f).surjective z
  exact ⟨i, t, (sigmaMk_mk _ _ _).symm⟩

lemma sigmaDesc_id_apply (i : ULift.{u} Bool) (t : T) :
    (Sigma.desc fun _ : ULift.{u} Bool ↦ 𝟙 T) (Sigma.ι (fun _ : ULift.{u} Bool ↦ T) i t) = t := by
  rw [← Scheme.Hom.comp_apply, Sigma.ι_desc]
  rfl

variable [IsOpenImmersion j] (hN : Disjoint (N true) (N false)) (hN' : N true ⊔ N false = ⊤)
  (σ : Bool → Bool → Bool) (hσ : ∀ w, Function.Bijective (σ w))

include hN hσ in
lemma isOpenImmersion_twistMap : IsOpenImmersion (twistMap j N σ) := by
  refine isOpenImmersion_sigmaDesc _ _ fun a b hab ↦ ?_
  rw [Function.onFun, Set.disjoint_left]
  rintro _ ⟨x, rfl⟩ ⟨y, hy⟩
  simp only [Scheme.Hom.comp_apply, sigmaι_eq_iff] at hy
  obtain ⟨⟨w, i⟩⟩ := a
  obtain ⟨⟨w', i'⟩⟩ := b
  rw [Sigma.mk.injEq] at hy
  obtain ⟨h₁, h₂⟩ := hy
  have h₂' : (N w').ι y = (N w).ι x := j.isOpenEmbedding.injective (eq_of_heq h₂)
  have hw : w' = w := by
    by_contra hne
    have hx : (N w).ι x ∈ N w := x.2
    have hx' : (N w).ι x ∈ N w' := h₂' ▸ y.2
    have hd : Disjoint (N w) (N w') := by
      cases w <;> cases w' <;> first | exact absurd rfl hne | exact hN | exact hN.symm
    exact (hd.le_bot ⟨hx, hx'⟩ : _ ∈ (⊥ : M.Opens))
  subst hw
  have hi : i' = i := (hσ w').1 (by simpa using h₁)
  subst hi
  exact hab rfl

include hN hN' hσ in
lemma isPullback_twistMap :
    IsPullback (twistMap j N σ) (twistBase N) (Sigma.desc fun _ ↦ 𝟙 T) j := by
  have := isOpenImmersion_twistMap j N hN σ hσ
  refine (IsOpenImmersion.isPullback (twistBase N) (twistMap j N σ) j (Sigma.desc fun _ ↦ 𝟙 T)
    (twistMap_comp j N σ) ?_).flip
  ext z
  obtain ⟨i, t, rfl⟩ := exists_sigmaι_eq _ z
  change (Sigma.desc fun _ : ULift.{u} Bool ↦ 𝟙 T) _ ∈ Set.range j ↔ _ ∈ Set.range (twistMap j N σ)
  rw [sigmaDesc_id_apply]
  constructor
  · rintro ⟨m, rfl⟩
    obtain ⟨w, hw⟩ : ∃ w, m ∈ N w := by
      have : m ∈ N true ⊔ N false := hN' ▸ trivial
      rcases this with h | h
      exacts [⟨_, h⟩, ⟨_, h⟩]
    obtain ⟨i', hi'⟩ := (hσ w).2 i.down
    refine ⟨Sigma.ι (pieces N) ⟨(w, i')⟩ (⟨m, hw⟩ : N w), ?_⟩
    obtain ⟨i⟩ := i
    obtain rfl : σ w i' = i := hi'
    exact twistMap_apply j N σ ⟨(w, i')⟩ (⟨m, hw⟩ : N w)
  · rintro ⟨y, hy⟩
    obtain ⟨a, y, rfl⟩ := exists_sigmaι_eq _ y
    rw [twistMap_apply, sigmaι_eq_iff, Sigma.mk.injEq] at hy
    exact ⟨_, eq_of_heq hy.2⟩

end Glue

end TwistedDoubleCover

open TwistedDoubleCover

/-- Let `V`, `W` be two open sets that cover `S`, and let `V ⊓ W` be the disjoint union of two open
sets `N₁`, `N₀`. There is a finite étale morphism `p : P ⟶ S` whose restriction to `V` is the
disjoint union of two pieces `A`, `A'`, whose restriction to `W` is the disjoint union of two
pieces `B`, `B'`, such that over `N₀` the pieces `A` and `B` agree, and over `N₁` the pieces `A` and
`B'` agree. -/
theorem exists_twistedDoubleCover {S : Scheme.{u}} (V W N₁ N₀ : S.Opens) (hVW : V ⊔ W = ⊤)
    (hN : Disjoint N₁ N₀) (hN' : N₁ ⊔ N₀ = V ⊓ W) :
    ∃ (P : Scheme.{u}) (p : P ⟶ S) (A A' B B' : P.Opens), IsFinite p ∧ Etale p ∧ Surjective p ∧
      A ⊔ A' = p ⁻¹ᵁ V ∧ Disjoint A A' ∧ B ⊔ B' = p ⁻¹ᵁ W ∧ Disjoint B B' ∧
      (∀ z : P, p z ∈ N₀ → (z ∈ A ↔ z ∈ B)) ∧ ∀ z : P, p z ∈ N₁ → (z ∈ A ↔ z ∈ B') := by
  let M : S.Opens := V ⊓ W
  let N : Bool → (M : Scheme.{u}).Opens := fun w ↦ M.ι ⁻¹ᵁ (cond w N₁ N₀)
  have h₁ : Disjoint (N true) (N false) := by
    rw [disjoint_iff] at hN ⊢
    change M.ι ⁻¹ᵁ N₁ ⊓ M.ι ⁻¹ᵁ N₀ = ⊥
    rw [← Scheme.Hom.preimage_inf, hN]
    rfl
  have h₂ : N true ⊔ N false = ⊤ := by
    change M.ι ⁻¹ᵁ N₁ ⊔ M.ι ⁻¹ᵁ N₀ = ⊤
    rw [← Scheme.Hom.preimage_sup, hN']
    exact M.ι_preimage_self
  let σ₀ : Bool → Bool → Bool := fun _ i ↦ i
  let σ₁ : Bool → Bool → Bool := fun w i ↦ xor w i
  have hσ₀ : ∀ w, Function.Bijective (σ₀ w) := fun w ↦ Function.bijective_id
  have hσ₁ : ∀ w, Function.Bijective (σ₁ w) := by decide
  obtain ⟨P, p, jV, jW, hj, hV, hW⟩ := Scheme.exists_isPullback_of_sup_eq_top V W
    (Sigma.desc fun _ : ULift.{u} Bool ↦ 𝟙 (V : Scheme.{u}))
    (Sigma.desc fun _ : ULift.{u} Bool ↦ 𝟙 (W : Scheme.{u})) (twistBase N)
    (twistMap (S.homOfLE inf_le_left) N σ₀) (twistMap (S.homOfLE inf_le_right) N σ₁)
    (isPullback_twistMap _ N h₁ h₂ σ₀ hσ₀) (isPullback_twistMap _ N h₁ h₂ σ₁ hσ₁)
  have hjV : IsOpenImmersion jV := MorphismProperty.of_isPullback hV.flip inferInstance
  have hjW : IsOpenImmersion jW := MorphismProperty.of_isPullback hW.flip inferInstance
  have hrV : jV.opensRange = p ⁻¹ᵁ V := by
    have h := IsOpenImmersion.image_preimage_eq_preimage_image_of_isPullback hV.flip ⊤
    simpa using h
  have hrW : jW.opensRange = p ⁻¹ᵁ W := by
    have h := IsOpenImmersion.image_preimage_eq_preimage_image_of_isPullback hW.flip ⊤
    simpa using h
  let sh (T : Scheme.{u}) (i : Bool) : (∐ fun _ : ULift.{u} Bool ↦ T : Scheme.{u}).Opens :=
    (Sigma.ι (fun _ : ULift.{u} Bool ↦ T) ⟨i⟩).opensRange
  have hsup (T : Scheme.{u}) : sh T true ⊔ sh T false = ⊤ := by
    refine top_le_iff.mp fun z _ ↦ ?_
    obtain ⟨⟨i⟩, t, rfl⟩ := exists_sigmaι_eq _ z
    cases i
    exacts [Or.inr ⟨t, rfl⟩, Or.inl ⟨t, rfl⟩]
  have hdisj (T : Scheme.{u}) : Disjoint (sh T true) (sh T false) :=
    disjoint_opensRange_sigmaι _ _ _ (by simp)
  have hdj {T : Scheme.{u}} (j : (∐ fun _ : ULift.{u} Bool ↦ T) ⟶ P) [IsOpenImmersion j] :
      Disjoint (j ''ᵁ sh T true) (j ''ᵁ sh T false) := by
    refine disjoint_iff_inf_le.mpr ?_
    rintro _ ⟨⟨a, ha, rfl⟩, ⟨b, hb, hab⟩⟩
    obtain rfl := j.isOpenEmbedding.injective hab
    exact ((hdisj T).le_bot ⟨ha, hb⟩ : b ∈ (⊥ : (∐ fun _ : ULift.{u} Bool ↦ T : Scheme.{u}).Opens))
  have hsu {T : Scheme.{u}} (j : (∐ fun _ : ULift.{u} Bool ↦ T) ⟶ P) [IsOpenImmersion j] :
      j ''ᵁ sh T true ⊔ j ''ᵁ sh T false = j.opensRange := by
    rw [← Scheme.Hom.image_top_eq_opensRange, ← hsup T]
    exact TopologicalSpace.Opens.ext (Set.image_union _ _ _).symm
  have hmem {T : Scheme.{u}} (j : (∐ fun _ : ULift.{u} Bool ↦ T) ⟶ P) [IsOpenImmersion j]
      (i i' : Bool) (t : T) :
      j (Sigma.ι (fun _ : ULift.{u} Bool ↦ T) ⟨i'⟩ t) ∈ j ''ᵁ sh T i ↔ i' = i := by
    constructor
    · rintro ⟨_, ⟨t', rfl⟩, h⟩
      have h' := j.isOpenEmbedding.injective h
      rw [sigmaι_eq_iff, Sigma.mk.injEq] at h'
      simpa using h'.1.symm
    · rintro rfl
      exact ⟨_, ⟨t, rfl⟩, rfl⟩
  -- the points over `N w` come from the pieces
  have hpt (z : P) (w : Bool) (hz : p z ∈ cond w N₁ N₀) : ∃ (i : Bool),
      (z ∈ jV ''ᵁ sh V true ↔ i = true) ∧ (z ∈ jW ''ᵁ sh W true ↔ xor w i = true) ∧
      (z ∈ jW ''ᵁ sh W false ↔ xor w i = false) := by
    have hzV : z ∈ jV.opensRange := by
      rw [hrV]
      have : p z ∈ V ⊓ W := by
        rw [← hN']
        cases w
        exacts [Or.inr hz, Or.inl hz]
      exact this.1
    obtain ⟨a, rfl⟩ := hzV
    obtain ⟨⟨i⟩, v, rfl⟩ := exists_sigmaι_eq _ a
    have hv : p (jV (Sigma.ι (fun _ : ULift.{u} Bool ↦ (V : Scheme.{u})) ⟨i⟩ v)) = V.ι v := by
      rw [← Scheme.Hom.comp_apply, hV.w, Scheme.Hom.comp_apply, sigmaDesc_id_apply]
    rw [hv] at hz
    have hvW : V.ι v ∈ W := by
      have : V.ι v ∈ V ⊓ W := by
        rw [← hN']
        cases w
        exacts [Or.inr hz, Or.inl hz]
      exact this.2
    let m : (M : Scheme.{u}) := ⟨V.ι v, v.2, hvW⟩
    have hm : m ∈ N w := hz
    let x : pieces N ⟨(w, i)⟩ := (⟨m, hm⟩ : N w)
    have e₁ : jV (Sigma.ι (fun _ : ULift.{u} Bool ↦ (V : Scheme.{u})) ⟨i⟩ v) =
        jV (twistMap (S.homOfLE inf_le_left) N σ₀ (Sigma.ι (pieces N) ⟨(w, i)⟩ x)) := by
      rw [twistMap_apply]
      have hx : S.homOfLE inf_le_left ((N w).ι x) = v := by
        apply V.ι.isOpenEmbedding.injective
        rw [← Scheme.Hom.comp_apply, Scheme.homOfLE_ι]
        rfl
      exact congrArg (fun v ↦ jV (Sigma.ι (fun _ : ULift.{u} Bool ↦ (V : Scheme.{u})) ⟨i⟩ v)) hx.symm
    have e₂ : jV (Sigma.ι (fun _ : ULift.{u} Bool ↦ (V : Scheme.{u})) ⟨i⟩ v) =
        jW (Sigma.ι (fun _ : ULift.{u} Bool ↦ (W : Scheme.{u})) ⟨xor w i⟩
          (S.homOfLE inf_le_right (((N w).ι) x))) := by
      rw [e₁, ← Scheme.Hom.comp_apply, hj, Scheme.Hom.comp_apply, twistMap_apply]
    refine ⟨i, hmem jV true i v, ?_, ?_⟩
    · rw [e₂]
      exact hmem jW true _ _
    · rw [e₂]
      exact hmem jW false _ _
  have hfin : IsFinite p ∧ Etale p := by
    have hcov : iSup (fun b : Bool ↦ cond b V W) = ⊤ := by rw [iSup_bool_eq]; exact hVW
    have key (Q : MorphismProperty Scheme.{u}) [IsZariskiLocalAtTarget Q]
        (hQ : ∀ T : Scheme.{u}, Q (Sigma.desc fun _ : ULift.{u} Bool ↦ 𝟙 T)) : Q p := by
      refine (IsZariskiLocalAtTarget.iff_of_iSup_eq_top (P := Q) _ hcov).mpr fun b ↦ ?_
      have hb {U : S.Opens} {j : (∐ fun _ : ULift.{u} Bool ↦ (U : Scheme.{u})) ⟶ P}
          (h : IsPullback j (Sigma.desc fun _ ↦ 𝟙 _) p U.ι) : Q (p ∣_ U) := by
        refine (Q.arrow_mk_iso_iff (Arrow.isoMk (h.flip.isoIsPullback _ _
          (isPullback_morphismRestrict p U)) (Iso.refl _) ?_)).mp (hQ U)
        exact (IsPullback.isoIsPullback_hom_fst _ _ h.flip
          (isPullback_morphismRestrict p U)).trans (Category.comp_id _).symm
      cases b
      exacts [hb hW, hb hV]
    have : IsZariskiLocalAtTarget @Etale :=
      HasRingHomProperty.instIsZariskiLocalAtTarget (P := @Etale) (Q := RingHom.Etale)
    have := isZariskiLocalAtTarget_isFinite.{u}
    exact ⟨key @IsFinite fun T ↦ (isFinite_and_etale_sigmaDesc_bool T).1,
      key @Etale fun T ↦ (isFinite_and_etale_sigmaDesc_bool T).2⟩
  refine ⟨P, p, jV ''ᵁ sh V true, jV ''ᵁ sh V false, jW ''ᵁ sh W true, jW ''ᵁ sh W false,
    hfin.1, hfin.2, ⟨fun s ↦ ?_⟩, ?_, hdj jV, ?_, hdj jW, fun z hz ↦ ?_, fun z hz ↦ ?_⟩
  · have : s ∈ V ⊔ W := hVW ▸ trivial
    rcases this with h | h
    · let v : (V : Scheme.{u}) := ⟨s, h⟩
      refine ⟨jV (Sigma.ι (fun _ : ULift.{u} Bool ↦ (V : Scheme.{u})) ⟨true⟩ v), ?_⟩
      rw [← Scheme.Hom.comp_apply, hV.w, Scheme.Hom.comp_apply, sigmaDesc_id_apply]
      rfl
    · let v : (W : Scheme.{u}) := ⟨s, h⟩
      refine ⟨jW (Sigma.ι (fun _ : ULift.{u} Bool ↦ (W : Scheme.{u})) ⟨true⟩ v), ?_⟩
      rw [← Scheme.Hom.comp_apply, hW.w, Scheme.Hom.comp_apply, sigmaDesc_id_apply]
      rfl
  · rw [hsu, hrV]
  · rw [hsu, hrW]
  · obtain ⟨i, h₁, h₂, -⟩ := hpt z false hz
    rw [h₁, h₂]
    simp
  · obtain ⟨i, h₁, -, h₃⟩ := hpt z true hz
    rw [h₁, h₃]
    simp

end SGA.SGA1.ExposeIX
