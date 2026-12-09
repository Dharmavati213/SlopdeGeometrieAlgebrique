/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import Mathlib.AlgebraicGeometry.Morphisms.Separated
import SGA.Foundations.GroupScheme.GroupFunctor
import SGA.SGA3.ExposeVIII.EssentiallyFree

/-!
# SGA 3, Exposé VIII, 6.2–6.5: consequences of VIII.6.4

* `isCoveredByFree_of_field`, `isEssentiallyProjective_of_field`: VIII.6.2 b). The first one says
  that a scheme over a field is covered by affine open subsets with free rings.
* `IsEssentiallyProjective.of_isPullback`: the direct half of VIII.6.2 c), for "projective".
* `exists_closed_transporter`, `exists_closed_equalizer`, `exists_closed_kernel`,
  `exists_closed_invariants`: VIII.6.5 a)–d). For 6.5 e) see
  `SGA.SGA3.ExposeVIII.ClosedSubgroups`.

6.3 is `isEssentiallyFree_diagonalizableGroup` (`QuasiFree`) and, for groups of multiplicative type,
`IsMultiplicativeType.isEssentiallyFree` (`ExposeIX/RigiditySeparated`).
-/

set_option backward.isDefEq.respectTransparency.types false

universe u

open CategoryTheory Limits Opposite AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
open MonObj
open scoped TensorProduct

namespace SGA.SGA3.ExposeVIII

section Field

/-- VIII.6.2 b): every scheme over a field is covered by affine open subsets with free rings. -/
lemma isCoveredByFree_of_field {k : Type u} [Field k] {Z : Scheme.{u}} (f : Z ⟶ Spec (.of k)) :
    IsCoveredByFree f := by
  intro z
  obtain ⟨R, v, hv, y, hy⟩ := Z.exists_Spec_apply_eq z
  refine ⟨R, Spec.preimage (v ≫ f), v, hv, ⟨y, hy⟩, (Spec.map_preimage _).symm, ?_⟩
  let : Algebra k R := (show k →+* R from (Spec.preimage (v ≫ f)).hom).toAlgebra
  exact Module.Free.of_divisionRing k R

end Field

section BaseChange

/-- If `B` is projective over `A`, it is projective for the module structure defined by the ring
homomorphism `A → B`. -/
lemma projective_of_ringHom_eq {A B : Type*} [CommRing A] [CommRing B] [i : Algebra A B]
    [Module.Projective A B] (φ : A →+* B) (h : φ = algebraMap A B) :
    letI := φ.toAlgebra; Module.Projective A B := by
  have e : φ.toAlgebra = i := by
    rw [h]
    exact toAlgebra_algebraMap
  rw [e]
  infer_instance

/-- The condition "covered by affine open subsets with projective rings" is stable under base
change. -/
lemma isCoveredByProjective_of_isPullback {A A' : CommRingCat.{u}} (φ : A ⟶ A') {Z Z' : Scheme.{u}}
    {f : Z ⟶ Spec A} {f' : Z' ⟶ Spec A'} {g' : Z' ⟶ Z} (h : IsPullback g' f' f (Spec.map φ))
    (hf : IsCoveredByProjective f) : IsCoveredByProjective f' := by
  intro z
  obtain ⟨B, ψ, v, hv, ⟨b, hb⟩, hvf, hproj⟩ := hf (g' z)
  let : Algebra A B := ψ.hom.toAlgebra
  let : Algebra A A' := φ.hom.toAlgebra
  have : Module.Projective A B := hproj
  let e := pullbackSpecIso A A' B
  have hw : (pullback.snd (Spec.map φ) (Spec.map ψ) ≫ v) ≫ f =
      pullback.fst (Spec.map φ) (Spec.map ψ) ≫ Spec.map φ := by
    rw [Category.assoc, hvf, pullback.condition]
  let p : pullback (Spec.map φ) (Spec.map ψ) ⟶ Z' := h.lift _ _ hw
  have hp₁ : p ≫ g' = pullback.snd _ _ ≫ v := h.lift_fst _ _ _
  have hp₂ : p ≫ f' = pullback.fst _ _ := h.lift_snd _ _ _
  have hpb : IsPullback p (pullback.snd (Spec.map φ) (Spec.map ψ)) g' v := by
    refine IsPullback.of_right ?_ hp₁ h.flip
    rw [hp₂, hvf]
    exact IsPullback.of_hasPullback (Spec.map φ) (Spec.map ψ)
  have hopen : IsOpenImmersion p :=
    MorphismProperty.of_isPullback (P := @IsOpenImmersion) hpb.flip hv
  obtain ⟨y, hy, -⟩ := AlgebraicGeometry.Scheme.exists_preimage_of_isPullback hpb z b hb.symm
  let l : A' ⟶ .of (A' ⊗[A] B) :=
    CommRingCat.ofHom (Algebra.TensorProduct.includeLeft : A' →ₐ[A] A' ⊗[A] B).toRingHom
  refine ⟨.of (A' ⊗[A] B), l, e.inv ≫ p, inferInstance, ⟨e.hom y, ?_⟩, ?_, ?_⟩
  · rw [← hy, ← Scheme.Hom.comp_apply, e.hom_inv_id_assoc]
  · rw [Category.assoc, hp₂]
    exact pullbackSpecIso_inv_fst A A' B
  · exact projective_of_ringHom_eq (A := A') (B := A' ⊗[A] B) l.hom rfl

variable {S : Scheme.{u}}

/-- VIII.6.2 c), direct half, for "projective": essentially projective morphisms are stable under
base change. -/
lemma IsEssentiallyProjective.of_isPullback {Z Z' S' : Scheme.{u}} {f : Z ⟶ S} {f' : Z' ⟶ S'}
    {g' : Z' ⟶ Z} {g : S' ⟶ S} (h : IsPullback g' f' f g) (hf : IsEssentiallyProjective f) :
    IsEssentiallyProjective f' := by
  intro s'
  obtain ⟨V, hs, hV, A, p, h₁, h₂, h₃⟩ := hf (g s')
  obtain ⟨V', hV', hs', hle⟩ : ∃ V' : S'.Opens, IsAffineOpen V' ∧ s' ∈ V' ∧ V' ≤ g ⁻¹ᵁ V := by
    obtain ⟨_, ⟨V', hV', rfl⟩, hs', hle⟩ :=
      S'.isBasis_affineOpens.exists_subset_of_mem_open (show s' ∈ g ⁻¹ᵁ V from hs) (g ⁻¹ᵁ V).isOpen
    exact ⟨V', hV', hs', hle⟩
  have hV'a : IsAffine (V' : Scheme.{u}) := hV'
  have hVa : IsAffine (V : Scheme.{u}) := hV
  let gV : (V' : Scheme.{u}) ⟶ V := g.resLE V V' hle
  have hgV : gV ≫ V.ι = V'.ι ≫ g := Scheme.Hom.resLE_comp_ι g hle
  -- the affine scheme `V' ×_V Spec A`
  let W := pullback gV p
  let A' : CommRingCat.{u} := Γ(W, ⊤)
  obtain ⟨q, hq⟩ : ∃ q : Spec A' ⟶ (V' : Scheme.{u}), q = W.isoSpec.inv ≫ pullback.fst gV p :=
    ⟨_, rfl⟩
  let φ : A ⟶ A' := Spec.preimage (W.isoSpec.inv ≫ pullback.snd gV p)
  have hφ : Spec.map φ = W.isoSpec.inv ≫ pullback.snd gV p := Spec.map_preimage _
  refine ⟨V', hs', hV', A', q, ?_, ?_, ?_⟩
  · rw [hq]
    infer_instance
  · rw [hq]
    infer_instance
  · have hw : q ≫ V'.ι ≫ g = Spec.map φ ≫ p ≫ V.ι := by
      rw [hφ, hq, Category.assoc, Category.assoc, ← hgV, pullback.condition_assoc]
    have big : IsPullback (pullback.fst f' (q ≫ V'.ι) ≫ g') (pullback.snd f' (q ≫ V'.ι)) f
        (Spec.map φ ≫ p ≫ V.ι) := by
      have := (IsPullback.of_hasPullback f' (q ≫ V'.ι)).paste_horiz h
      rwa [Category.assoc, hw] at this
    let t := IsPullback.of_hasPullback f (p ≫ V.ι)
    have hw' : (pullback.fst f' (q ≫ V'.ι) ≫ g') ≫ f =
        (pullback.snd f' (q ≫ V'.ι) ≫ Spec.map φ) ≫ p ≫ V.ι := by
      rw [big.w, Category.assoc]
    refine isCoveredByProjective_of_isPullback φ (f := pullback.snd f (p ≫ V.ι))
      (g' := t.lift _ _ hw') (IsPullback.of_right ?_ (t.lift_snd _ _ _) t) h₃
    rw [t.lift_fst]
    exact big

/-- A morphism to an affine scheme which is covered by affine open subsets with projective rings is
essentially projective. -/
lemma isEssentiallyProjective_of_isCoveredByProjective {A : CommRingCat.{u}} {Z : Scheme.{u}}
    {f : Z ⟶ Spec A} (hf : IsCoveredByProjective f) : IsEssentiallyProjective f := by
  intro s
  let e : Spec A ≅ ((⊤ : (Spec A).Opens) : Scheme.{u}) := (Scheme.topIso (Spec A)).symm
  refine ⟨⊤, trivial, isAffineOpen_top _, A, e.hom, inferInstance, inferInstance, ?_⟩
  have he : e.hom ≫ (⊤ : (Spec A).Opens).ι = 𝟙 _ := (Scheme.topIso (Spec A)).inv_hom_id
  have key (g : Spec A ⟶ Spec A) (hg : g = Spec.map (𝟙 A)) :
      IsCoveredByProjective (pullback.snd f g) :=
    isCoveredByProjective_of_isPullback (𝟙 A) (f := f) (g' := pullback.fst f g)
      (hg ▸ IsPullback.of_hasPullback f g) hf
  exact key _ (he.trans (Spec.map_id A).symm)

/-- VIII.6.2 b), for "projective": every scheme over a field is essentially projective. -/
lemma isEssentiallyProjective_of_field {k : Type u} [Field k] {Z : Scheme.{u}}
    (f : Z ⟶ Spec (.of k)) : IsEssentiallyProjective f :=
  isEssentiallyProjective_of_isCoveredByProjective
    (isCoveredByFree_of_field f).isCoveredByProjective

end BaseChange

section Transporter

variable {S : Scheme.{u}} {X Y Z Z' : Over S}

/-- The square of the projections `W × Y ⟶ X × Y` and `W ⟶ X` is cartesian. -/
lemma isPullback_whiskerRight {W : Over S} (x : W ⟶ X) :
    IsPullback (x ▷ Y) (fst W Y) (fst X Y) x := by
  refine IsPullback.of_isLimit' ⟨whiskerRight_fst _ _⟩ (PullbackCone.IsLimit.mk _
    (fun s ↦ lift s.snd (s.fst ≫ snd X Y)) (fun s ↦ ?_) (fun s ↦ lift_fst _ _)
    (fun s m h₁ h₂ ↦ ?_))
  · refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · rw [Category.assoc, whiskerRight_fst, lift_fst_assoc, s.condition]
    · rw [Category.assoc, whiskerRight_snd, lift_snd]
  · refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · rw [h₂, lift_fst]
    · rw [lift_snd, ← h₁, Category.assoc, whiskerRight_snd]

/-- VIII.6.5 a): let `r : X × Y ⟶ Z` be a morphism, `Z'` a closed subscheme of `Z`, and suppose that
`Y` is essentially projective over `S` (SGA: essentially free). The points `x` of `X` with
`r(x, y) ∈ Z'` for all `y` are the points of a closed subscheme of `X`. -/
theorem exists_closed_transporter (hY : IsEssentiallyProjective Y.hom) (r : X ⊗ Y ⟶ Z) (j : Z' ⟶ Z)
    [IsClosedImmersion j.left] :
    ∃ (X' : Over S) (t : X' ⟶ X), IsClosedImmersion t.left ∧ ∀ ⦃W : Over S⦄ (x : W ⟶ X),
      (∃ l : W ⊗ Y ⟶ Z', l ≫ j = x ▷ Y ≫ r) ↔ ∃ x' : W ⟶ X', x' ≫ t = x := by
  let f : (X ⊗ Y).left ⟶ X.left := (fst X Y).left
  have hf : IsEssentiallyProjective f :=
    hY.of_isPullback (IsPullback.of_hasPullback X.hom Y.hom).flip
  let i : pullback j.left r.left ⟶ (X ⊗ Y).left := pullback.snd _ _
  obtain ⟨T, t, ht, H⟩ := exists_closed_factors_iff i hf
  refine ⟨Over.mk (t ≫ X.hom), Over.homMk t, ht, fun W x ↦ ?_⟩
  have hpb : IsPullback (x ▷ Y).left (fst W Y).left f x.left :=
    (isPullback_whiskerRight (Y := Y) x).map (Over.forget S)
  have h1 : (∃ l : W ⊗ Y ⟶ Z', l ≫ j = x ▷ Y ≫ r) ↔
      ∃ l : pullback f x.left ⟶ pullback j.left r.left, l ≫ i = pullback.fst f x.left := by
    let e := hpb.isoPullback
    have he : e.hom ≫ pullback.fst f x.left = (x ▷ Y).left := hpb.isoPullback_hom_fst
    constructor
    · rintro ⟨l, hl⟩
      refine ⟨pullback.lift (e.inv ≫ l.left) (pullback.fst _ _) ?_, pullback.lift_snd _ _ _⟩
      have := congrArg CommaMorphism.left hl
      change l.left ≫ j.left = (x ▷ Y).left ≫ r.left at this
      rw [Category.assoc, this, ← he, Category.assoc, e.inv_hom_id_assoc]
    · rintro ⟨l, hl⟩
      have hw : (e.hom ≫ l ≫ pullback.fst _ _) ≫ j.left = (x ▷ Y).left ≫ r.left := by
        rw [Category.assoc, Category.assoc, pullback.condition, reassoc_of% hl, reassoc_of% he]
      have hw' : (e.hom ≫ l ≫ pullback.fst _ _) ≫ Z'.hom = (W ⊗ Y).hom := by
        rw [← Over.w j, ← Category.assoc, hw, Category.assoc, Over.w r, Over.w (x ▷ Y)]
      exact ⟨Over.homMk _ hw', Over.OverMorphism.ext hw⟩
  rw [h1, H]
  constructor
  · rintro ⟨l, hl⟩
    refine ⟨Over.homMk l ?_, Over.OverMorphism.ext hl⟩
    change l ≫ t ≫ X.hom = W.hom
    rw [reassoc_of% hl, Over.w]
  · rintro ⟨l, hl⟩
    exact ⟨l.left, congrArg CommaMorphism.left hl⟩

/-- The diagonal of a separated scheme over `S` is a closed immersion. -/
lemma isClosedImmersion_lift_id [IsSeparated Z.hom] :
    IsClosedImmersion (lift (𝟙 Z) (𝟙 Z)).left := by
  have h : (lift (𝟙 Z) (𝟙 Z)).left = pullback.diagonal Z.hom := rfl
  rw [h]
  infer_instance

/-- VIII.6.5 b): let `r₁, r₂ : X × Y ⟶ Z` be two morphisms, with `Y` essentially projective over `S`
(SGA: essentially free) and `Z` separated over `S`. The points `x` of `X` with `r₁(x, y) = r₂(x, y)`
for all `y` are the points of a closed subscheme of `X`. -/
theorem exists_closed_equalizer (hY : IsEssentiallyProjective Y.hom) [IsSeparated Z.hom]
    (r₁ r₂ : X ⊗ Y ⟶ Z) :
    ∃ (X' : Over S) (t : X' ⟶ X), IsClosedImmersion t.left ∧ ∀ ⦃W : Over S⦄ (x : W ⟶ X),
      x ▷ Y ≫ r₁ = x ▷ Y ≫ r₂ ↔ ∃ x' : W ⟶ X', x' ≫ t = x := by
  have := isClosedImmersion_lift_id (Z := Z)
  obtain ⟨X', t, ht, H⟩ := exists_closed_transporter hY (lift r₁ r₂) (lift (𝟙 Z) (𝟙 Z))
  refine ⟨X', t, ht, fun W x ↦ (Iff.trans ?_ (H x))⟩
  constructor
  · intro h
    refine ⟨x ▷ Y ≫ r₁, ?_⟩
    rw [comp_lift, comp_lift, Category.comp_id, h]
  · rintro ⟨l, hl⟩
    rw [comp_lift, comp_lift, Category.comp_id] at hl
    have h1 := congrArg (· ≫ fst Z Z) hl
    have h2 := congrArg (· ≫ snd Z Z) hl
    simp only [lift_fst, lift_snd] at h1 h2
    rw [← h1, ← h2]

/-- VIII.6.5 c): let `r : X × Y ⟶ Y` be a morphism, with `Y` essentially projective over `S` (SGA:
essentially free) and separated over `S`. The points `x` of `X` with `r(x, y) = y` for all `y` are
the points of a closed subscheme of `X`. -/
theorem exists_closed_kernel (hY : IsEssentiallyProjective Y.hom) [IsSeparated Y.hom]
    (r : X ⊗ Y ⟶ Y) :
    ∃ (X' : Over S) (t : X' ⟶ X), IsClosedImmersion t.left ∧ ∀ ⦃W : Over S⦄ (x : W ⟶ X),
      x ▷ Y ≫ r = snd W Y ↔ ∃ x' : W ⟶ X', x' ≫ t = x := by
  obtain ⟨X', t, ht, H⟩ := exists_closed_equalizer hY r (snd X Y)
  refine ⟨X', t, ht, fun W x ↦ ?_⟩
  rw [← H, whiskerRight_snd]

/-- VIII.6.5 d): let `r : X × Y ⟶ Y` be a morphism, with `X` essentially projective over `S` (SGA:
essentially free) and `Y` separated over `S`. The points `y` of `Y` with `r(x, y) = y` for all `x`
are the points of a closed subscheme of `Y`. -/
theorem exists_closed_invariants (hX : IsEssentiallyProjective X.hom) [IsSeparated Y.hom]
    (r : X ⊗ Y ⟶ Y) :
    ∃ (Y' : Over S) (t : Y' ⟶ Y), IsClosedImmersion t.left ∧ ∀ ⦃W : Over S⦄ (y : W ⟶ Y),
      X ◁ y ≫ r = snd X W ≫ y ↔ ∃ y' : W ⟶ Y', y' ≫ t = y := by
  obtain ⟨Y', t, ht, H⟩ := exists_closed_equalizer (X := Y) hX (lift (snd Y X) (fst Y X) ≫ r)
    (fst Y X)
  refine ⟨Y', t, ht, fun W y ↦ ?_⟩
  rw [← H]
  have e₁ : y ▷ X ≫ lift (snd Y X) (fst Y X) ≫ r =
      lift (snd W X) (fst W X) ≫ X ◁ y ≫ r := by
    rw [← Category.assoc, ← Category.assoc, comp_lift, lift_whiskerLeft, whiskerRight_snd,
      whiskerRight_fst]
  have e₂ : y ▷ X ≫ fst Y X = lift (snd W X) (fst W X) ≫ snd X W ≫ y := by
    rw [whiskerRight_fst, lift_snd_assoc]
  rw [e₁, e₂]
  have hiso : lift (snd X W) (fst X W) ≫ lift (snd W X) (fst W X) = 𝟙 _ := by
    rw [comp_lift, lift_fst, lift_snd, lift_fst_snd]
  refine ⟨fun h ↦ by rw [h], fun h ↦ ?_⟩
  have := congrArg (lift (snd X W) (fst X W) ≫ ·) h
  simpa only [reassoc_of% hiso] using this

end Transporter

end SGA.SGA3.ExposeVIII
