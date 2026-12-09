/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA3.ExposeVIII.EssentiallyFreeExamples
import Mathlib.AlgebraicGeometry.PullbackCarrier
import StacksFrontier.RingTheory.Flat.ProjectiveOfIntegralFibresProd

/-!
# SGA 3, Exposé VIII, 6.2 c): the converse, for "projective"

* `IsEssentiallyProjective.of_isPullback_of_flat`: **6.2 c)**, converse: if `S' ⟶ S` is faithfully
  flat and quasi-compact and the base change of `f : Z ⟶ S` to `S'` is essentially projective, so
  is `f`. Over an affine open `V` of `S`, the preimage of `V` in `S'` is quasi-compact, so finitely
  many charts `Spec Aᵢ` of the base change cover it; `Spec (∏ Aᵢ) ⟶ V` is a chart for `f`.
* `isCoveredByProjective_sigma`: covering by projective charts passes to a finite disjoint union
  `Spec (∏ Aᵢ) = ∐ Spec Aᵢ` (`projective_pi_factor`: `Aᵢ` is projective over `∏ Aⱼ`).

The direct half is `IsEssentiallyProjective.of_isPullback` (`EssentiallyFreeExamples`). SGA states
6.2 for "free"; the converse for "free" is not done (the ranks over the factors may differ).
-/

set_option backward.isDefEq.respectTransparency.types false

universe u

open CategoryTheory Limits AlgebraicGeometry

namespace SGA.SGA3.ExposeVIII

/-- A factor `A i` of a product of rings is a projective module over the product (a direct summand
of it). -/
lemma projective_pi_factor {ι : Type u} (A : ι → Type u) [∀ i, CommRing (A i)] [DecidableEq ι]
    (i : ι) : letI := (Pi.evalRingHom A i).toAlgebra; Module.Projective (∀ j, A j) (A i) := by
  let _ := (Pi.evalRingHom A i).toAlgebra
  let incl : A i →ₗ[∀ j, A j] (∀ j, A j) :=
    { toFun := Pi.single i
      map_add' := Pi.single_add i
      map_smul' := fun r a ↦ by
        change Pi.single i (r i * a) = r * Pi.single i a
        ext j
        by_cases h : j = i
        · subst h; simp
        · simp [Pi.single_eq_of_ne h] }
  let ev : (∀ j, A j) →ₗ[∀ j, A j] A i :=
    { toFun := fun x ↦ x i
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  exact Module.Projective.of_split incl ev (LinearMap.ext fun a ↦ Pi.single_eq_same i a)

/-- Covering by projective charts passes to a finite disjoint union of affine bases. -/
lemma isCoveredByProjective_sigma {ι : Type u} [Finite ι] (R : ι → CommRingCat.{u})
    {X S : Scheme.{u}}
    (f : X ⟶ S) (q : ∀ i, Spec (R i) ⟶ S) (h : ∀ i, IsCoveredByProjective (pullback.snd f (q i))) :
    IsCoveredByProjective (pullback.snd f (inv (sigmaSpec R) ≫ Sigma.desc q)) := by
  classical
  let P := inv (sigmaSpec R) ≫ Sigma.desc q
  intro z
  let y := pullback.snd f P z
  obtain ⟨⟨i, yi⟩, hyi⟩ := (sigmaMk (fun i ↦ Spec (R i))).surjective ((inv (sigmaSpec R)) y)
  rw [sigmaMk_mk] at hyi
  let ji := Spec.map (CommRingCat.ofHom (Pi.evalRingHom (fun i ↦ (R i : Type u)) i))
  have hdef : Sigma.ι (fun i ↦ Spec (R i)) i ≫ sigmaSpec R = ji := ι_sigmaSpec R i
  have hji : ji yi = y := by
    rw [← hdef, Scheme.Hom.comp_apply, hyi, ← Scheme.Hom.comp_apply, IsIso.inv_hom_id]
    rfl
  have hq : ji ≫ P = q i := by
    rw [← hdef]
    change (Sigma.ι (fun i ↦ Spec (R i)) i ≫ sigmaSpec R) ≫ inv (sigmaSpec R) ≫ Sigma.desc q = q i
    rw [Category.assoc, IsIso.hom_inv_id_assoc, Sigma.ι_desc]
  let t := IsPullback.of_hasPullback f P
  have hw : pullback.fst f (q i) ≫ f = (pullback.snd f (q i) ≫ ji) ≫ P := by
    rw [Category.assoc, hq, pullback.condition]
  let m := t.lift (pullback.fst f (q i)) (pullback.snd f (q i) ≫ ji) hw
  have hsq : IsPullback m (pullback.snd f (q i)) (pullback.snd f P) ji := by
    refine IsPullback.of_right ?_ (t.lift_snd _ _ _) t
    rw [t.lift_fst, hq]
    exact IsPullback.of_hasPullback f (q i)
  have hm : IsOpenImmersion m := MorphismProperty.of_isPullback (P := @IsOpenImmersion) hsq.flip
    inferInstance
  obtain ⟨w, hwz⟩ : z ∈ Set.range m := by
    have h1 : z ∈ Set.range (pullback.fst (pullback.snd f P) ji) := by
      rw [Scheme.Pullback.range_fst]
      exact ⟨yi, hji⟩
    obtain ⟨u, hu⟩ := h1
    refine ⟨hsq.isoPullback.inv u, ?_⟩
    rw [← Scheme.Hom.comp_apply, IsPullback.isoPullback_inv_fst]
    exact hu
  obtain ⟨B, φi, v, hv, ⟨b, hb⟩, hc, hproj⟩ := h i w
  refine ⟨B, CommRingCat.ofHom (Pi.evalRingHom (fun i ↦ (R i : Type u)) i) ≫ φi, v ≫ m,
    inferInstance, ⟨b, by rw [Scheme.Hom.comp_apply, hb, hwz]⟩, ?_, ?_⟩
  · rw [Category.assoc, hsq.w, ← Category.assoc, hc, Spec.map_comp]
  · let _ := (Pi.evalRingHom (fun i ↦ (R i : Type u)) i).toAlgebra
    let _ := φi.hom.toAlgebra
    let _ := (CommRingCat.ofHom (Pi.evalRingHom (fun i ↦ (R i : Type u)) i) ≫ φi).hom.toAlgebra
    have : IsScalarTower (∀ i, R i) (R i) B := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
    have := projective_pi_factor (fun i ↦ (R i : Type u)) i
    have : Module.Projective (R i) B := hproj
    exact Module.Projective.trans (∀ i, R i) (R i) B


/-- Covering by projective charts is invariant under isomorphism over `Spec A`. -/
lemma isCoveredByProjective_of_iso {A : CommRingCat.{u}} {P₁ P₂ : Scheme.{u}} {F₁ : P₁ ⟶ Spec A}
    {F₂ : P₂ ⟶ Spec A} (e : P₁ ≅ P₂) (he : e.hom ≫ F₂ = F₁) (h : IsCoveredByProjective F₁) :
    IsCoveredByProjective F₂ := by
  intro z
  obtain ⟨B, φ, v, hv, ⟨b, hb⟩, hc, hproj⟩ := h (e.inv z)
  refine ⟨B, φ, v ≫ e.hom, inferInstance, ⟨b, ?_⟩, ?_, hproj⟩
  · rw [Scheme.Hom.comp_apply, hb, ← Scheme.Hom.comp_apply, Iso.inv_hom_id]
    rfl
  · rw [Category.assoc, he, hc]

/-- **VIII.6.2 c)**, the converse, for "projective": let `g : S' ⟶ S` be faithfully flat and
quasi-compact. If the base change `f' : Z' ⟶ S'` of `f : Z ⟶ S` is essentially projective, so is
`f`. -/
theorem IsEssentiallyProjective.of_isPullback_of_flat {S Z Z' S' : Scheme.{u}} {f : Z ⟶ S}
    {f' : Z' ⟶ S'} {g' : Z' ⟶ Z} {g : S' ⟶ S} (h : IsPullback g' f' f g) [Flat g] [Surjective g]
    [QuasiCompact g] (hf' : IsEssentiallyProjective f') : IsEssentiallyProjective f := by
  intro s
  obtain ⟨_, ⟨V, hV, rfl⟩, hsV, -⟩ :=
    S.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ s) isOpen_univ
  let W : S'.Opens := g ⁻¹ᵁ V
  -- `f'` over `W`
  let fW := pullback.snd f' W.ι
  have hfW : IsEssentiallyProjective fW := hf'.of_isPullback (IsPullback.of_hasPullback f' W.ι)
  choose U hwU hU A p hpf hps hpc using hfW
  -- finitely many charts cover `W`
  have hWc : IsCompact (W : Set S') :=
    QuasiCompact.isCompact_preimage (f := g) _ V.isOpen hV.isCompact
  have : CompactSpace (W : Scheme.{u}) := isCompact_iff_compactSpace.mp hWc
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover
    (fun w : (W : Scheme.{u}) ↦ ((U w : (W : Scheme.{u}).Opens) : Set (W : Scheme.{u})))
    (fun w ↦ (U w).isOpen) (fun w _ ↦ Set.mem_iUnion.mpr ⟨w, hwU w⟩)
  let R : t → CommRingCat.{u} := fun i ↦ A i.1
  let gW : (W : Scheme.{u}) ⟶ V := g.resLE V W le_rfl
  let q : ∀ i : t, Spec (R i) ⟶ V := fun i ↦ p i.1 ≫ (U i.1).ι ≫ gW
  have hzt : IsZariskiLocalAtTarget @Flat :=
    HasRingHomProperty.instIsZariskiLocalAtTarget @Flat (Q := RingHom.Flat)
  have hzs : IsZariskiLocalAtSource @Flat :=
    HasRingHomProperty.instIsZariskiLocalAtSource (P := @Flat) (Q := RingHom.Flat)
  have hgW : Flat gW := IsZariskiLocalAtSource.resLE (P := @Flat) le_rfl ‹Flat g›
  have hqf (i : t) : Flat (q i) := by
    have := hpf i.1
    exact MorphismProperty.comp_mem @Flat _ _ ‹_›
      (MorphismProperty.comp_mem @Flat _ _ inferInstance hgW)
  refine ⟨V, hsV, hV, .of (∀ i, R i), inv (sigmaSpec R) ≫ Sigma.desc q, ?_, ?_, ?_⟩
  · have : Flat (Sigma.desc q) := IsZariskiLocalAtSource.sigmaDesc (P := @Flat) hqf
    exact MorphismProperty.comp_mem @Flat _ _ inferInstance this
  · have hqV (i : t) : q i ≫ (Scheme.Opens.ι V) = ((p i.1 ≫ (U i.1).ι) ≫ W.ι) ≫ g := by
      simp only [q, gW, Category.assoc, Scheme.Hom.resLE_comp_ι]
    refine ⟨fun v ↦ ?_⟩
    obtain ⟨s', hs'⟩ := g.surjective v.1
    have hs'W : s' ∈ W := by
      change g s' ∈ (V : Set S)
      rw [hs']
      exact v.2
    let w : (W : Scheme.{u}) := ⟨s', hs'W⟩
    obtain ⟨i, hi, hwi⟩ := Set.mem_iUnion₂.mp (ht (Set.mem_univ w))
    obtain ⟨u, hu⟩ : w ∈ Set.range (U i).ι := by
      rw [Scheme.Opens.range_ι]
      exact hwi
    have := hps i
    obtain ⟨a, ha⟩ := (p i).surjective u
    refine ⟨sigmaSpec R (Sigma.ι (fun j ↦ Spec (R j)) ⟨i, hi⟩ a),
      (Scheme.Opens.ι V).isOpenEmbedding.injective ?_⟩
    rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply]
    have e : Sigma.ι (fun j ↦ Spec (R j)) ⟨i, hi⟩ ≫ sigmaSpec R ≫ (inv (sigmaSpec R) ≫
        Sigma.desc q) ≫ Scheme.Opens.ι V = q ⟨i, hi⟩ ≫ Scheme.Opens.ι V := by
      simp
    rw [e, hqV]
    simp only [Scheme.Hom.comp_apply]
    rw [ha, hu]
    exact hs'.trans rfl
  · have e : (inv (sigmaSpec R) ≫ Sigma.desc q) ≫ (Scheme.Opens.ι V) =
        inv (sigmaSpec R) ≫ Sigma.desc (fun i ↦ q i ≫ (Scheme.Opens.ι V)) := by
      rw [Category.assoc]
      congr 1
      ext j
      simp
    have key : ∀ a b : Spec (.of (∀ i, R i)) ⟶ S, a = b →
        IsCoveredByProjective (pullback.snd f b) → IsCoveredByProjective (pullback.snd f a) := by
      rintro a b rfl hb
      exact hb
    refine key _ _ e ?_
    refine isCoveredByProjective_sigma R f _ fun i ↦ ?_
    have big := ((IsPullback.of_hasPullback fW (p i.1 ≫ (U i.1).ι)).paste_horiz
      (IsPullback.of_hasPullback f' W.ι)).paste_horiz h
    have hqV : q i ≫ (Scheme.Opens.ι V) = ((p i.1 ≫ (U i.1).ι) ≫ W.ι) ≫ g := by
      simp only [q, gW, Category.assoc, Scheme.Hom.resLE_comp_ι]
    rw [← hqV] at big
    exact isCoveredByProjective_of_iso big.isoPullback big.isoPullback_hom_snd (hpc i.1)

end SGA.SGA3.ExposeVIII
