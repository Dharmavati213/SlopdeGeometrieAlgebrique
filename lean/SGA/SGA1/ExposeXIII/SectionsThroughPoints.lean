/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeIX.EtaleMorphismDescent

/-!
# Coverings with a section through every point, and their descent

Tools for XIII 5.5 over a base which is not normal. A separated étale `V ⟶ U` has *sections
through every point* (`HasSections`) if each point of `V` is in the image of a section. If `U` is
connected and `V ⟶ U` is finite étale, this means that the covering is trivial.

* `HasSections.of_isPullback`: stability under base change.
* `hasSections_of_universallySubmersive_desc`: descent. Let `W j ⟶ U` be a family which is jointly
  universally submersive, such that the fibre products `W i ×_U W j` are connected and all the `W j`
  have a point over a common point of `U`. If `V` has sections through every point over each `W j`,
  it has sections through every point.

This is the gluing step of the proof of XIII 5.5 for a base with several branches.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry TopologicalSpace

namespace SGA.SGA1.ExposeXIII

open SGA.SGA1.ExposeIX

variable {U V : Scheme.{u}}

/-- Every point of `V` lies on a section of `π : V ⟶ U`. -/
def HasSections (π : V ⟶ U) : Prop :=
  ∀ v : V, ∃ s : U ⟶ V, s ≫ π = 𝟙 U ∧ v ∈ Set.range s

lemma HasSections.of_isPullback {U' V' : Scheme.{u}} {a : V' ⟶ V} {π' : V' ⟶ U'} {π : V ⟶ U}
    {b : U' ⟶ U} (sq : IsPullback a π' π b) (h : HasSections π) : HasSections π' := by
  intro v'
  obtain ⟨s, hs, w, hw⟩ := h (a v')
  let s' : U' ⟶ V' := sq.lift (b ≫ s) (𝟙 U') (by rw [Category.assoc, hs]; simp)
  have hs'a : s' ≫ a = b ≫ s := sq.lift_fst _ _ _
  have hs'π : s' ≫ π' = 𝟙 U' := sq.lift_snd _ _ _
  have hsq : IsPullback s' b a s := by
    refine IsPullback.of_right (h₁₂ := π') (h₂₂ := π) (v₁₃ := b) ?_ hs'a sq.flip
    rw [hs'π, hs]
    exact IsPullback.of_horiz_isIso ⟨by simp⟩
  obtain ⟨z, hz, -⟩ := Scheme.exists_preimage_of_isPullback hsq v' w hw.symm
  exact ⟨s', hs'π, z, hz⟩

lemma HasSections.of_iso {V' : Scheme.{u}} {π : V ⟶ U} {π' : V' ⟶ U} (e : V' ≅ V)
    (he : e.hom ≫ π = π') (h : HasSections π) : HasSections π' := by
  refine h.of_isPullback (a := e.hom) (b := 𝟙 U) (IsPullback.of_horiz_isIso ⟨?_⟩)
  rw [he, Category.comp_id]

/-- Sections through every point of the base change along `c` give them for the base change along
any `c'` which factors through `c`. -/
lemma HasSections.pullback_snd_of_comp {W W' : Scheme.{u}} {π : V ⟶ U} {c : W ⟶ U}
    (h : HasSections (pullback.snd π c)) (e : W' ⟶ W) {c' : W' ⟶ U} (hc' : e ≫ c = c') :
    HasSections (pullback.snd π c') := by
  subst hc'
  let m : pullback π (e ≫ c) ⟶ pullback π c :=
    pullback.lift (pullback.fst _ _) (pullback.snd _ _ ≫ e) (by
      rw [pullback.condition, Category.assoc])
  have hm : m ≫ pullback.fst π c = pullback.fst _ _ := pullback.lift_fst _ _ _
  refine h.of_isPullback (a := m) (b := e) (IsPullback.of_right (h₁₂ := pullback.fst π c)
    (h₂₂ := c) (v₁₃ := π) ?_ (pullback.lift_snd _ _ _) (IsPullback.of_hasPullback π c))
  rw [hm]
  exact IsPullback.of_hasPullback π (e ≫ c)

/-- Transitivity of base change for "sections through every point". -/
lemma hasSections_pullback_snd_iff {W W' : Scheme.{u}} (π : V ⟶ U) (c : W ⟶ U) (d : W' ⟶ W) :
    HasSections (pullback.snd (pullback.snd π c) d) ↔ HasSections (pullback.snd π (d ≫ c)) := by
  let e := pullbackLeftPullbackSndIso π c d
  have he : e.hom ≫ pullback.snd π (d ≫ c) = pullback.snd (pullback.snd π c) d :=
    pullbackLeftPullbackSndIso_hom_snd π c d
  exact ⟨fun h ↦ h.of_iso e.symm (by rw [Iso.symm_hom, ← he, Iso.inv_hom_id_assoc]),
    fun h ↦ h.of_iso e he⟩

section Descent

variable {J : Type u} {W : J → Scheme.{u}} (c : ∀ j, W j ⟶ U) (π : V ⟶ U)

/-- A partial section over `W j` given by the base change through a given point. -/
lemma exists_lift_of_hasSections {j : J} (h : HasSections (pullback.snd π (c j)))
    (z : ↥(pullback π (c j))) : ∃ (σ : W j ⟶ V) (hσ : σ ≫ π = c j),
      z ∈ Set.range (pullback.lift σ (𝟙 _) (by rw [hσ, Category.id_comp]) : W j ⟶ _) := by
  obtain ⟨s, hs, hz⟩ := h z
  refine ⟨s ≫ pullback.fst _ _, ?_, ?_⟩
  · rw [Category.assoc, pullback.condition, reassoc_of% hs]
  · have e : pullback.lift (s ≫ pullback.fst π (c j)) (𝟙 _) (by
        rw [Category.assoc, pullback.condition, reassoc_of% hs, Category.id_comp]) = s := by
      apply pullback.hom_ext
      · exact pullback.lift_fst _ _ _
      · exact (pullback.lift_snd _ _ _).trans hs.symm
    rwa [e]

variable {c π}

/-- Two partial sections of a separated étale morphism over `W i` and `W j` agree on the connected
`W i ×_U W j` if they agree at one point. -/
lemma fst_comp_eq_snd_comp [Etale π] [IsSeparated π] {i j : J}
    [PreconnectedSpace ↥(pullback (c i) (c j))] {σᵢ : W i ⟶ V} {σⱼ : W j ⟶ V} (hσᵢ : σᵢ ≫ π = c i)
    (hσⱼ : σⱼ ≫ π = c j) (w : ↥(pullback (c i) (c j)))
    (hw : (pullback.lift (pullback.fst (c i) (c j) ≫ σᵢ) (pullback.snd (c i) (c j)) (by
        rw [Category.assoc, hσᵢ, pullback.condition]) : _ ⟶ pullback π (c j)) w ∈
      Set.range (pullback.lift σⱼ (𝟙 _) (by rw [hσⱼ, Category.id_comp]) : W j ⟶ _)) :
    pullback.fst (c i) (c j) ≫ σᵢ = pullback.snd (c i) (c j) ≫ σⱼ := by
  set g : pullback (c i) (c j) ⟶ pullback π (c j) :=
    pullback.lift (pullback.fst (c i) (c j) ≫ σᵢ) (pullback.snd (c i) (c j)) (by
      rw [Category.assoc, hσᵢ, pullback.condition])
  set s : W j ⟶ pullback π (c j) := pullback.lift σⱼ (𝟙 _) (by rw [hσⱼ, Category.id_comp])
  have hs : s ≫ pullback.snd π (c j) = 𝟙 _ := pullback.lift_snd _ _ _
  have := isOpenImmersion_of_section _ hs
  have hcl : IsClopen (g ⁻¹' Set.range s) :=
    (isClopen_range_of_section _ hs).preimage g.continuous
  have huniv : g ⁻¹' Set.range s = Set.univ := hcl.eq_univ ⟨w, hw⟩
  have hsub : Set.range g ⊆ Set.range s := by
    rintro _ ⟨x, rfl⟩
    have : x ∈ g ⁻¹' Set.range s := by rw [huniv]; trivial
    exact this
  have hfac : IsOpenImmersion.lift s g hsub ≫ s = g := IsOpenImmersion.lift_fac _ _ _
  have hlift : IsOpenImmersion.lift s g hsub = pullback.snd (c i) (c j) := by
    have := congr($hfac ≫ pullback.snd π (c j))
    rw [Category.assoc, hs, Category.comp_id, pullback.lift_snd] at this
    exact this
  have := congr($hfac ≫ pullback.fst π (c j))
  rw [hlift, Category.assoc, pullback.lift_fst, pullback.lift_fst] at this
  exact this.symm

variable (c π)

/-- Descent of "sections through every point" along a family `W j ⟶ U` which is jointly
universally submersive, whose fibre products `W i ×_U W j` are connected and which has a common
point. -/
theorem hasSections_of_universallySubmersive_desc [Etale π] [IsSeparated π]
    [UniversallySubmersive (Sigma.desc c)]
    (hconn : ∀ i j, PreconnectedSpace ↥(pullback (c i) (c j))) (u₀ : U)
    (hu₀ : ∀ j, u₀ ∈ Set.range (c j)) (h : ∀ j, HasSections (pullback.snd π (c j))) :
    HasSections π := by
  intro v
  -- a point `w₀` of some `W j₀` over `π v`, and a partial section through `(v, w₀)`
  obtain ⟨j₀, w₀, hw₀⟩ : ∃ (j₀ : J) (w₀ : W j₀), c j₀ w₀ = π v := by
    obtain ⟨x, hx⟩ := (Sigma.desc c).surjective (π v)
    obtain ⟨j₀, w₀, rfl⟩ : ∃ j w, Sigma.ι W j w = x := (sigmaOpenCover W).exists_eq x
    exact ⟨j₀, w₀, by rw [← hx, ← Scheme.Hom.comp_apply, Sigma.ι_desc]⟩
  obtain ⟨z₀, hz₀, hz₀'⟩ := Scheme.Pullback.exists_preimage_pullback v w₀ hw₀.symm
  obtain ⟨σ₀, hσ₀, hσ₀'⟩ := exists_lift_of_hasSections c π (h j₀) z₀
  -- the partial sections `σ j` which agree with `σ₀`
  choose a ha using hu₀
  have hP (j : J) := Scheme.Pullback.exists_preimage_pullback (a j₀) (a j)
    ((ha j₀).trans (ha j).symm)
  choose w hw₁ hw₂ using hP
  have hσ (j : J) := exists_lift_of_hasSections c π (h j)
    ((pullback.lift (pullback.fst (c j₀) (c j) ≫ σ₀) (pullback.snd (c j₀) (c j)) (by
      rw [Category.assoc, hσ₀, pullback.condition]) : _ ⟶ pullback π (c j)) (w j))
  choose σ hσ hσw using hσ
  have h₀ (j : J) : pullback.fst (c j₀) (c j) ≫ σ₀ = pullback.snd (c j₀) (c j) ≫ σ j :=
    fst_comp_eq_snd_comp hσ₀ (hσ j) (w j) (hσw j)
  have hag (i j : J) : pullback.fst (c i) (c j) ≫ σ i = pullback.snd (c i) (c j) ≫ σ j := by
    obtain ⟨x, hx₁, hx₂⟩ := Scheme.Pullback.exists_preimage_pullback (a i) (a j)
      ((ha i).trans (ha j).symm)
    obtain ⟨t, ht₁, ht₂⟩ := Scheme.Pullback.exists_preimage_pullback
      (f := pullback.snd (c j₀) (c i)) (g := pullback.fst (c i) (c j)) (w i) x
      ((hw₂ i).trans hx₁.symm)
    let r₁ := pullback.fst (pullback.snd (c j₀) (c i)) (pullback.fst (c i) (c j))
    let r₂ := pullback.snd (pullback.snd (c j₀) (c i)) (pullback.fst (c i) (c j))
    have hr : r₁ ≫ pullback.snd (c j₀) (c i) = r₂ ≫ pullback.fst (c i) (c j) :=
      pullback.condition
    let r₃ : pullback (pullback.snd (c j₀) (c i)) (pullback.fst (c i) (c j)) ⟶
        pullback (c j₀) (c j) :=
      pullback.lift (r₁ ≫ pullback.fst _ _) (r₂ ≫ pullback.snd _ _) (by
        rw [Category.assoc, Category.assoc, pullback.condition, reassoc_of% hr,
          pullback.condition])
    have e₁ : r₂ ≫ pullback.fst (c i) (c j) ≫ σ i = r₁ ≫ pullback.fst _ _ ≫ σ₀ := by
      rw [← reassoc_of% hr, ← h₀ i]
    have e₂ : r₂ ≫ pullback.snd (c i) (c j) ≫ σ j = r₁ ≫ pullback.fst _ _ ≫ σ₀ := by
      have e₃ : r₃ ≫ pullback.snd (c j₀) (c j) = r₂ ≫ pullback.snd _ _ := pullback.lift_snd _ _ _
      have e₄ : r₃ ≫ pullback.fst (c j₀) (c j) = r₁ ≫ pullback.fst _ _ := pullback.lift_fst _ _ _
      rw [← reassoc_of% e₃, ← h₀ j, reassoc_of% e₄]
    refine fst_comp_eq_snd_comp (hσ i) (hσ j) (r₂ t) ⟨(r₂ ≫ pullback.snd (c i) (c j)) t, ?_⟩
    rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply]
    refine congrArg (fun f : _ ⟶ pullback π (c j) ↦ f t) ?_
    apply pullback.hom_ext
    · rw [Category.assoc, Category.assoc, Category.assoc, pullback.lift_fst, pullback.lift_fst, e₁,
        e₂]
    · rw [Category.assoc, Category.assoc, Category.assoc, pullback.lift_snd, pullback.lift_snd,
        Category.comp_id]
  -- gluing
  let H := Sigma.desc c
  let φ : ∐ W ⟶ V := Sigma.desc σ
  have hφ : φ ≫ π = H := by
    apply Sigma.hom_ext
    intro j
    simp [φ, H, hσ]
  have hker : pullback.fst H H ≫ φ = pullback.snd H H ≫ φ := by
    refine Scheme.Cover.hom_ext ((sigmaOpenCover W).pullback₁ (pullback.fst H H)) _ _
      fun (i : J) ↦ ?_
    let q₁ : pullback (pullback.fst H H) (Sigma.ι W i) ⟶ pullback H H := pullback.fst _ _
    change q₁ ≫ _ = q₁ ≫ _
    refine Scheme.Cover.hom_ext ((sigmaOpenCover W).pullback₁ (q₁ ≫ pullback.snd H H)) _ _
      fun (j : J) ↦ ?_
    let q₂ : pullback (q₁ ≫ pullback.snd H H) (Sigma.ι W j) ⟶ _ := pullback.fst _ _
    change q₂ ≫ q₁ ≫ _ = q₂ ≫ q₁ ≫ _
    let α : pullback (q₁ ≫ pullback.snd H H) (Sigma.ι W j) ⟶ W i :=
      q₂ ≫ pullback.snd (pullback.fst H H) (Sigma.ι W i)
    let β : pullback (q₁ ≫ pullback.snd H H) (Sigma.ι W j) ⟶ W j := pullback.snd _ _
    have hα : q₂ ≫ q₁ ≫ pullback.fst H H = α ≫ Sigma.ι W i := by
      rw [Category.assoc]
      exact congrArg (q₂ ≫ ·) (pullback.condition (f := pullback.fst H H) (g := Sigma.ι W i))
    have hβ : q₂ ≫ q₁ ≫ pullback.snd H H = β ≫ Sigma.ι W j :=
      pullback.condition (f := q₁ ≫ pullback.snd H H) (g := Sigma.ι W j)
    have hαβ : α ≫ c i = β ≫ c j := by
      have h₁ : Sigma.ι W i ≫ H = c i := Sigma.ι_desc _ _
      have h₂ : Sigma.ι W j ≫ H = c j := Sigma.ι_desc _ _
      rw [← h₁, ← h₂, ← reassoc_of% hα, ← reassoc_of% hβ, pullback.condition]
    have hφι (k : J) : Sigma.ι W k ≫ φ = σ k := Sigma.ι_desc _ _
    have key := congr(pullback.lift α β hαβ ≫ $(hag i j))
    rw [pullback.lift_fst_assoc, pullback.lift_snd_assoc] at key
    rw [reassoc_of% hα, reassoc_of% hβ, hφι, hφι, key]
  obtain ⟨s, ⟨hs, hs'⟩, -⟩ := existsUnique_section_of_universallySubmersive H π φ hφ hker
  refine ⟨s, hs, ?_⟩
  -- `s` passes through `v`
  have hsj (j : J) : c j ≫ s = σ j := by
    have := congr(Sigma.ι W j ≫ $hs')
    rw [Sigma.ι_desc, ← Category.assoc, Sigma.ι_desc] at this
    exact this
  obtain ⟨x₀, hx₀⟩ := hσ₀'
  -- `σ₀ = σ j₀`
  have h₁ : σ₀ = σ j₀ := by
    have := congr(pullback.diagonal (c j₀) ≫ $(h₀ j₀))
    simpa using this
  refine ⟨c j₀ x₀, ?_⟩
  rw [← Scheme.Hom.comp_apply, hsj, ← h₁, ← hz₀, ← hx₀, ← Scheme.Hom.comp_apply,
    pullback.lift_fst]

end Descent

/-- A finite family of universally closed morphisms which is jointly surjective is jointly
universally submersive. -/
theorem universallySubmersive_desc {J : Type u} [Finite J] {W : J → Scheme.{u}}
    (c : ∀ j, W j ⟶ U) [∀ j, UniversallyClosed (c j)]
    (hc : ∀ x : U, ∃ j, x ∈ Set.range (c j)) : UniversallySubmersive (Sigma.desc c) := by
  have : Surjective (Sigma.desc c) := ⟨fun x ↦ by
    obtain ⟨j, w, rfl⟩ := hc x
    exact ⟨Sigma.ι W j w, by rw [← Scheme.Hom.comp_apply, Sigma.ι_desc]⟩⟩
  have : UniversallyClosed (Sigma.desc c) := by
    refine ⟨fun X' Y' i₁ i₂ f' sq' Z hZ ↦ ?_⟩
    have sq : IsPullback i₁ f' (Sigma.desc c) i₂ := sq'.flip
    have hj (j : J) : IsClosed ((pullback.snd (c j) i₂) ''
        (sq.lift (pullback.fst (c j) i₂ ≫ Sigma.ι W j) (pullback.snd (c j) i₂) (by
          rw [Category.assoc, Sigma.ι_desc, pullback.condition]) ⁻¹' Z)) :=
      (pullback.snd (c j) i₂).isClosedMap _ (hZ.preimage (Scheme.Hom.continuous _))
    convert isClosed_iUnion_of_finite hj using 1
    ext y
    simp only [Set.mem_image, Set.mem_iUnion, Set.mem_preimage]
    constructor
    · rintro ⟨x, hx, rfl⟩
      obtain ⟨j, w, hw⟩ : ∃ j w, Sigma.ι W j w = i₁ x := (sigmaOpenCover W).exists_eq (i₁ x)
      have hsq : IsPullback (sq.lift (pullback.fst (c j) i₂ ≫ Sigma.ι W j)
          (pullback.snd (c j) i₂) (by rw [Category.assoc, Sigma.ι_desc, pullback.condition]))
          (pullback.fst (c j) i₂) i₁ (Sigma.ι W j) := by
        refine IsPullback.of_right (h₁₂ := f') (h₂₂ := Sigma.desc c) (v₁₃ := i₂) ?_
          (sq.lift_fst _ _ _) sq.flip
        rw [sq.lift_snd, Sigma.ι_desc]
        exact (IsPullback.of_hasPullback (c j) i₂).flip
      obtain ⟨z, hz, -⟩ := Scheme.exists_preimage_of_isPullback hsq x w hw.symm
      refine ⟨j, z, by rw [hz]; exact hx, ?_⟩
      rw [← hz, ← Scheme.Hom.comp_apply, sq.lift_snd]
    · rintro ⟨j, z, hz, rfl⟩
      refine ⟨_, hz, ?_⟩
      rw [← Scheme.Hom.comp_apply, sq.lift_snd]
  infer_instance

end SGA.SGA1.ExposeXIII
