/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.Etale.ConstantGroup
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.ConstantSheafPushforwardNormal

/-!
# Skyscraper sheaves of groups at geometric points

Let `x i : Spec Ω i ⟶ X` be a family of points with values in separably closed fields, and `C` a group. The sheaf
`W ↦ {maps from the set of liftings to W of the points x i, to C}` is the product of the direct images of the constant
sheaves with value `C` at these points.

* `skyscraperGroup`: this sheaf of groups; `isSheaf_skyscraperGroup`.
* `skyscraperConstantGroup`: it is constant if every nonempty étale `W` has a lifting, and is covered by étale schemes
  with one lifting only.
* `nonempty_constantGroup_skyscraperGroup_sigma`: this is the case for the disjoint union of a family of normal integral
  schemes with separably closed function fields, and their generic points.

## References

* [Stacks Project, Tag 09Z5](https://stacks.math.columbia.edu/tag/09Z5)
-/

universe u

open CategoryTheory Limits Opposite

-- See the comment in `SGA.Foundations.Etale.Functoriality`.
set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace AlgebraicGeometry.Scheme

section Sections

/-- A section of an étale scheme over a separably closed field is determined by its image. -/
lemma eq_of_etale_of_default_eq {Ω : Type u} [Field Ω] {V : Scheme.{u}} (f : V ⟶ Spec (.of Ω)) [Etale f]
    {l l' : Spec (.of Ω) ⟶ V} (hl : l ≫ f = 𝟙 _) (hl' : l' ≫ f = 𝟙 _) (h : l default = l' default) : l = l' := by
  have : Etale (l ≫ f) := by rw [hl]; infer_instance
  have : Etale l := Etale.of_comp l f
  have : Mono l := by
    have : Mono (l ≫ f) := by rw [hl]; infer_instance
    exact mono_of_mono l f
  have : IsOpenImmersion l := IsOpenImmersion.of_flat_of_mono l
  have hr : Set.range l'.base ⊆ Set.range l.base := by
    rintro _ ⟨y, rfl⟩
    rw [Subsingleton.elim y default]
    exact ⟨default, h⟩
  have h₁ := IsOpenImmersion.lift_fac l l' hr
  have h₂ : IsOpenImmersion.lift l l' hr = 𝟙 _ := by
    have h₃ := congrArg (· ≫ f) h₁
    rw [Category.assoc, hl, Category.comp_id, hl'] at h₃
    exact h₃
  rw [h₂, Category.id_comp] at h₁
  exact h₁

end Sections

section Skyscraper

variable {X : Scheme.{u}} {ι : Type u} {Ω : ι → Type u} [∀ i, Field (Ω i)] (x : ∀ i, Spec (.of (Ω i)) ⟶ X)

/-- The liftings to `W` of the points `x i`. -/
def PointLift (W : X.Etale) : Type u := Σ i, {q : Spec (.of (Ω i)) ⟶ W.left // q ≫ W.hom = x i}

variable {x}

/-- The image of a lifting. -/
def PointLift.map {W V : X.Etale} (a : V ⟶ W) (q : PointLift x V) : PointLift x W :=
  ⟨q.1, q.2.1 ≫ a.left, by
    rw [Category.assoc]
    exact (congrArg (q.2.1 ≫ ·) (MorphismProperty.Over.w a)).trans q.2.2⟩

lemma PointLift.map_id {W : X.Etale} (q : PointLift x W) : q.map (𝟙 W) = q :=
  Sigma.ext rfl (heq_of_eq (Subtype.ext (Category.comp_id _)))

lemma PointLift.map_map {W V U : X.Etale} (a : V ⟶ W) (b : U ⟶ V) (q : PointLift x U) :
    (q.map b).map a = q.map (b ≫ a) :=
  Sigma.ext rfl (heq_of_eq (Subtype.ext (Category.assoc _ _ _)))

lemma PointLift.exists_map_eq [∀ i, IsSepClosed (Ω i)] {W V : X.Etale} (a : V ⟶ W) (q : PointLift x W) (v : V.left)
    (hv : a.left v = q.2.1 default) : ∃ q' : PointLift x V, q'.map a = q ∧ q'.2.1 default = v := by
  have hVe : Etale V.hom := V.prop
  have hWe : Etale W.hom := W.prop
  have : Etale (a.left ≫ W.hom) := by
    have h := MorphismProperty.Over.w a
    have e : a.left ≫ W.hom = V.hom := h
    rw [e]; exact V.prop
  have : Etale a.left := Etale.of_comp a.left W.hom
  obtain ⟨l, hl, hlv⟩ := exists_fac_of_etale_of_isSepClosed a.left q.2.1 v hv
  refine ⟨⟨q.1, l, ?_⟩, Sigma.ext rfl (heq_of_eq (Subtype.ext hl)), hlv⟩
  have h : a.left ≫ W.hom = V.hom := MorphismProperty.Over.w a
  rw [← h, reassoc_of% hl]
  exact q.2.2

variable (x) (C : Type u) [Group C]

/-- The maps from the liftings of the points `x i` to `C`. -/
def skyscraperGroup : X.Etaleᵒᵖ ⥤ GrpCat.{u} where
  obj W := GrpCat.of (PointLift x W.unop → C)
  map a := GrpCat.ofHom (X := PointLift x _ → C) (Y := PointLift x _ → C)
    { toFun g := fun q ↦ g (q.map a.unop)
      map_one' := rfl
      map_mul' _ _ := rfl }
  map_id W := by
    ext (g : PointLift x W.unop → C) (q : PointLift x W.unop)
    exact congrArg g q.map_id
  map_comp a b := by
    ext (g : PointLift x _ → C) (q : PointLift x _)
    exact congrArg g (PointLift.map_map a.unop b.unop q).symm

variable {C} in
lemma skyscraperGroup_map_apply {W V : X.Etale} (a : V ⟶ W) (g : PointLift x W → C) (q : PointLift x V) :
    (show PointLift x V → C from (skyscraperGroup x C).map a.op g) q = g (q.map a) :=
  rfl

theorem isSheaf_skyscraperGroup [∀ i, IsSepClosed (Ω i)] :
    Presieve.IsSheaf X.smallEtaleTopology (skyscraperGroup x C ⋙ CategoryTheory.forget GrpCat) := by
  intro U R hR a ha
  have key (q : PointLift x U) : ∃ (V : X.Etale) (f : V ⟶ U) (_ : R f) (q' : PointLift x V), q'.map f = q := by
    obtain ⟨V, f, v, hf, hv⟩ := (mem_smallEtaleTopology_iff _ _).1 hR (q.2.1 default)
    obtain ⟨q', hq', -⟩ := PointLift.exists_map_eq f q v hv
    exact ⟨V, f, hf, q', hq'⟩
  choose V f hf q' hq' using key
  have hind {W₁ W₂ : X.Etale} (f₁ : W₁ ⟶ U) (f₂ : W₂ ⟶ U) (h₁ : R f₁) (h₂ : R f₂) (q₁ : PointLift x W₁)
      (q₂ : PointLift x W₂) (h : q₁.map f₁ = q₂.map f₂) :
      (show PointLift x W₁ → C from a f₁ h₁) q₁ = (show PointLift x W₂ → C from a f₂ h₂) q₂ := by
    obtain ⟨i, q₁, hq₁⟩ := q₁
    obtain ⟨j, q₂, hq₂⟩ := q₂
    obtain rfl : i = j := congrArg Sigma.fst h
    have h' : q₁ ≫ f₁.left = q₂ ≫ f₂.left := congrArg Subtype.val (eq_of_heq (Sigma.mk.inj h).2)
    have hW₂ : Etale W₂.hom := W₂.prop
    have hw₁ : f₁.left ≫ U.hom = W₁.hom := MorphismProperty.Over.w f₁
    have hw₂ : f₂.left ≫ U.hom = W₂.hom := MorphismProperty.Over.w f₂
    have hf₂ : Etale f₂.left := by
      have : Etale (f₂.left ≫ U.hom) := by rw [hw₂]; infer_instance
      have hUe : Etale U.hom := U.prop
      exact Etale.of_comp f₂.left U.hom
    have hW₁ : Etale W₁.hom := W₁.prop
    let Z : X.Etale := Etale.mk (pullback.fst f₁.left f₂.left ≫ W₁.hom)
    let p₁ : Z ⟶ W₁ := MorphismProperty.Over.homMk (pullback.fst f₁.left f₂.left) rfl
    let p₂ : Z ⟶ W₂ := MorphismProperty.Over.homMk (pullback.snd f₁.left f₂.left) (by
      change pullback.snd f₁.left f₂.left ≫ W₂.hom = pullback.fst f₁.left f₂.left ≫ W₁.hom
      rw [← hw₁, ← hw₂, pullback.condition_assoc])
    have hp : p₁ ≫ f₁ = p₂ ≫ f₂ := MorphismProperty.Over.Hom.ext pullback.condition
    have hc := ha p₁ p₂ h₁ h₂ hp
    let z : PointLift x Z := ⟨i, pullback.lift q₁ q₂ h', by
      change pullback.lift q₁ q₂ h' ≫ pullback.fst f₁.left f₂.left ≫ W₁.hom = x i
      rw [pullback.lift_fst_assoc, hq₁]⟩
    have hz₁ : z.map p₁ = ⟨i, q₁, hq₁⟩ := Sigma.ext rfl (heq_of_eq (Subtype.ext (pullback.lift_fst _ _ _)))
    have hz₂ : z.map p₂ = ⟨i, q₂, hq₂⟩ := Sigma.ext rfl (heq_of_eq (Subtype.ext (pullback.lift_snd _ _ _)))
    have hcz := congrFun (show (fun q : PointLift x Z ↦ (show PointLift x W₁ → C from a f₁ h₁) (q.map p₁)) =
      fun q : PointLift x Z ↦ (show PointLift x W₂ → C from a f₂ h₂) (q.map p₂) from hc) z
    rw [hz₁, hz₂] at hcz
    exact hcz
  refine ⟨fun q ↦ (show PointLift x (V q) → C from a (f q) (hf q)) (q' q), fun W g hg ↦ ?_, fun t ht ↦ ?_⟩
  · exact funext fun q ↦ hind (f (q.map g)) g (hf _) hg (q' _) q (hq' _)
  · refine funext fun q ↦ ?_
    have h := congrFun (show (fun q : PointLift x (V q) ↦ (show PointLift x U → C from t) (q.map (f _))) =
      (show PointLift x (V q) → C from a (f q) (hf q)) from ht (f q) (hf q)) (q' q)
    rw [hq'] at h
    exact h

variable {x} in
/-- The skyscraper sheaf is constant if every nonempty étale scheme has a lifting, and is covered by étale schemes with
at most one lifting. -/
def skyscraperConstantGroup (h₁ : ∀ (W : X.Etale) (_ : W.left), Nonempty (PointLift x W))
    (h₂ : ∀ (W : X.Etale) (w : W.left), ∃ (V : X.Etale) (a : V ⟶ W),
      w ∈ Set.range a.left ∧ Subsingleton (PointLift x V)) : ConstantGroup (skyscraperGroup x C) C where
  γ W :=
    { toFun c := fun _ ↦ c
      map_one' := rfl
      map_mul' _ _ := rfl }
  map_γ a c := rfl
  exists_local W g w := by
    obtain ⟨V, a, ⟨v, hv⟩, hV⟩ := h₂ W w
    obtain ⟨q⟩ := h₁ V v
    refine ⟨V, a, (show PointLift x W → C from g) (q.map a), ⟨v, hv⟩, funext fun q' ↦ ?_⟩
    rw [Subsingleton.elim q' q]
    rfl
  eq_one W w c h := by
    obtain ⟨q⟩ := h₁ W w
    exact congrFun (show (fun _ : PointLift x W ↦ c) = fun _ ↦ 1 from h) q

end Skyscraper

section Generic

/-- The fibres of an étale morphism have no specializations. -/
lemma eq_of_specializes_of_etale {V W : Scheme.{u}} (f : V ⟶ W) [Etale f] {a b : V} (h : a ⤳ b) (hf : f a = f b) :
    a = b := by
  have : LocallyQuasiFinite f := (locallyQuasiFinite_of_etale f).2
  have hd := f.isDiscrete_preimage_singleton (f b)
  have hdt : DiscreteTopology ↥(f ⁻¹' {f b}) := hd.to_subtype
  have ht1 : T1Space ↥(f ⁻¹' {f b}) := by
    exact @DiscreteTopology.toT2Space _ _ hdt |>.t1Space
  let a' : ↥(f ⁻¹' {f b}) := ⟨a, hf⟩
  let b' : ↥(f ⁻¹' {f b}) := ⟨b, rfl⟩
  have h' : a' ⤳ b' := Topology.IsInducing.subtypeVal.specializes_iff.1 h
  exact congrArg Subtype.val h'.eq

variable {ι : Type u} (Z : ι → Scheme.{u}) [∀ i, IsIntegral (Z i)]

/-- The generic point of `Z i`, as a point of the disjoint union. -/
def sigmaGenericPoint (i : ι) : Spec (.of (Z i).functionField) ⟶ ∐ Z :=
  (Z i).fromSpecStalk (genericPoint (Z i)) ≫ Sigma.ι Z i

lemma sigmaGenericPoint_default (i : ι) :
    sigmaGenericPoint Z i default = Sigma.ι Z i (genericPoint (Z i)) := by
  refine (Scheme.Hom.comp_apply _ _ _).trans (congrArg _ ?_)
  refine (congrArg _ (Subsingleton.elim _ _)).trans ((Z i).fromSpecStalk_closedPoint (x := genericPoint (Z i)))

variable [∀ i, IsNormal (Z i)] [∀ i, IsSepClosed (Z i).functionField]

/-- The skyscraper sheaf at the generic points of normal integral schemes with separably closed function fields is
constant. -/
theorem nonempty_constantGroup_skyscraperGroup_sigma (C : Type u) [Group C] :
    Nonempty (ConstantGroup (skyscraperGroup (sigmaGenericPoint Z) C) C) := by
  refine ⟨skyscraperConstantGroup C (fun W w ↦ ?_) fun W w ↦ ?_⟩
  · obtain ⟨i, z, hz⟩ := exists_sigmaι_eq (W := Z) (W.hom w)
    have hWe : Etale W.hom := W.prop
    obtain ⟨y, -, -⟩ := Pullback.exists_preimage_pullback (f := W.hom) (g := Sigma.ι Z i) w z hz.symm
    have : Nonempty ↥(pullback W.hom (Sigma.ι Z i)) := ⟨y⟩
    have huo : UniversallyOpen (pullback.snd W.hom (Sigma.ι Z i)) :=
      MorphismProperty.pullback_snd (P := @UniversallyOpen) _ _ inferInstance
    obtain ⟨p, hp⟩ := genericPoint_mem_range_of_universallyOpen (pullback.snd W.hom (Sigma.ι Z i))
    have h₁ : W.hom (pullback.fst W.hom (Sigma.ι Z i) p) = sigmaGenericPoint Z i default := by
      rw [sigmaGenericPoint_default, ← hp, ← Scheme.Hom.comp_apply, pullback.condition]
      rfl
    obtain ⟨l, hl, -⟩ := exists_fac_of_etale_of_isSepClosed W.hom (sigmaGenericPoint Z i) _ h₁
    exact ⟨⟨i, l, hl⟩⟩
  · obtain ⟨i, z, hz⟩ := exists_sigmaι_eq (W := Z) (W.hom w)
    have hWe : Etale W.hom := W.prop
    obtain ⟨y, hy, -⟩ := Pullback.exists_preimage_pullback (f := W.hom) (g := Sigma.ι Z i) w z hz.symm
    have het : Etale (pullback.snd W.hom (Sigma.ι Z i)) := MorphismProperty.pullback_snd (P := @Etale) _ _ hWe
    obtain ⟨N, k, hk, hN, n, hn⟩ :=
      Stacks.EtaleCohomology.exists_isIntegral_open_of_etale (pullback.snd W.hom (Sigma.ι Z i)) y
    let V : (∐ Z : Scheme.{u}).Etale := Etale.mk (k ≫ pullback.fst W.hom (Sigma.ι Z i) ≫ W.hom)
    let g : N ⟶ Z i := k ≫ pullback.snd W.hom (Sigma.ι Z i)
    have hg : V.hom = g ≫ Sigma.ι Z i := by
      change k ≫ pullback.fst W.hom (Sigma.ι Z i) ≫ W.hom = _
      rw [Category.assoc, pullback.condition]
    refine ⟨V, MorphismProperty.Over.homMk (k ≫ pullback.fst W.hom (Sigma.ι Z i)) (Category.assoc _ _ _),
      ⟨n, (Scheme.Hom.comp_apply _ _ _).trans ((congrArg _ hn).trans hy)⟩, ⟨fun q q' ↦ ?_⟩⟩
    have hsub := Stacks.EtaleCohomology.subsingleton_pullback_genericPointInclusion g
    let j : Spec (.of (Z i).functionField) ⟶ Z i := (Z i).fromSpecStalk (genericPoint (Z i))
    -- the liftings are those of the generic point of `Z i`
    have key (q : PointLift (sigmaGenericPoint Z) V) :
        ∃ (l : Spec (.of (Z i).functionField) ⟶ N) (hl : l ≫ g = j),
          q = ⟨i, l, by rw [hg, reassoc_of% hl]; rfl⟩ := by
      obtain ⟨i', l, hl⟩ := q
      have h₀ : Sigma.ι Z i (g (l default)) = Sigma.ι Z i' (genericPoint (Z i')) := by
        rw [← sigmaGenericPoint_default, ← hl, hg]
        rfl
      obtain rfl : i' = i := by
        by_contra hne
        have hd := disjoint_opensRange_sigmaι Z i i' (Ne.symm hne)
        rw [← TopologicalSpace.Opens.coe_disjoint] at hd
        exact Set.disjoint_left.1 hd ⟨g (l default), rfl⟩ ⟨_, h₀.symm⟩
      refine ⟨l, ?_, rfl⟩
      rw [← cancel_mono (Sigma.ι Z i'), Category.assoc, ← hg]
      exact hl
    obtain ⟨l, hl, rfl⟩ := key q
    obtain ⟨l', hl', rfl⟩ := key q'
    have h₁ : pullback.lift l (𝟙 _) (hl.trans (Category.id_comp j).symm) =
        pullback.lift l' (𝟙 _) (hl'.trans (Category.id_comp j).symm) :=
      eq_of_etale_of_default_eq (pullback.snd g j) (pullback.lift_snd _ _ _) (pullback.lift_snd _ _ _)
        (hsub.elim _ _)
    have h₂ := congrArg (· ≫ pullback.fst g j) h₁
    simp only [pullback.lift_fst] at h₂
    subst h₂
    rfl

end Generic

end AlgebraicGeometry.Scheme
