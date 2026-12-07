/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeXIII.ExtendsClopens

/-!
# The base change map of a constant sheaf, in terms of locally constant functions

Take a square `X' ⟶ X`, `Y' ⟶ Y` with sides `f : X ⟶ Y` and `f' : X' ⟶ Y'`. The sections of a constant sheaf are the locally constant functions. So its base change map is
an isomorphism if and only if:

* `FunctionsComeFromBase`: each locally constant function on `X' ×_{Y'} V'` comes, locally on `V'`, from a locally constant function on some `X ×_Y V`;
* `FunctionsAgree`: if two locally constant functions on `X ×_Y V` agree after the change of base, they agree near the points of `V` in question.

* `isIso_etaleBaseChangeMap_iff`: this equivalence.
* `FunctionsComeFromBase.of_cover`, `FunctionsAgree.of_cover`: these two conditions can be checked on a covering of `X`, by open subschemes or by a finite morphism. This is
  the descent in the proof of XIII 3.1 (steps 1) 1 and 1) 2), and XIII 1.13 1) for constant sheaves.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry Opposite
open AlgebraicGeometry.Scheme (ConstantValue etalePullback etalePushforward etaleUnitApp etaleBaseChangeMap isInverseImageMap_unit IsInverseImageMap)

-- See the comment in `SGA.Foundations.Etale.Functoriality`.
set_option backward.isDefEq.respectTransparency false

namespace SGA.SGA1.ExposeXIII

variable {X Y X' Y' : Scheme.{u}} {f : X ⟶ Y} {g : Y' ⟶ Y} {h : X' ⟶ X} {f' : X' ⟶ Y'}

/-- The map `X' ×_{Y'} V' ⟶ X ×_Y V` over a map `c : V' ⟶ V`. -/
noncomputable abbrev squareMap (w : h ≫ f = f' ≫ g) {V V' : Scheme.{u}} {v : V ⟶ Y} {v' : V' ⟶ Y'} (c : V' ⟶ V) (hc : v' ≫ g = c ≫ v) :
    pullback v' f' ⟶ pullback v f :=
  pullback.map v' f' v f c h g hc w.symm

/-- Each locally constant function on `X' ×_{Y'} V'` comes, locally on `V'`, from a locally constant function on some `X ×_Y V`. -/
def FunctionsComeFromBase (w : h ≫ f = f' ≫ g) (E : Type u) : Prop :=
  ∀ (V' : Y'.Etale) (F : ↥(pullback V'.hom f') → E), IsLocallyConstant F → ∀ v' : V'.left,
    ∃ (V₁ : Y'.Etale) (a : V₁ ⟶ V') (V : Y.Etale) (c : V₁.left ⟶ V.left) (hc : V₁.hom ≫ g = c ≫ V.hom) (G : ↥(pullback V.hom f) → E),
      v' ∈ Set.range a.left ∧ IsLocallyConstant G ∧ ∀ x, F (((Scheme.Etale.pullback f').map a).left x) = G (squareMap w c hc x)

/-- If two locally constant functions on `X ×_Y V` agree after the change of base to some `V'`, they agree near the points of `V` which are the image of a point of `V'`. -/
def FunctionsAgree (w : h ≫ f = f' ≫ g) (E : Type u) : Prop :=
  ∀ (V : Y.Etale) (G G' : ↥(pullback V.hom f) → E), IsLocallyConstant G → IsLocallyConstant G' → ∀ (V' : Y'.Etale) (c : V'.left ⟶ V.left) (hc : V'.hom ≫ g = c ≫ V.hom),
    (∀ x, G (squareMap w c hc x) = G' (squareMap w c hc x)) → ∀ v' : V'.left, ∃ (V₁ : Y.Etale) (a : V₁ ⟶ V), c v' ∈ Set.range a.left ∧
      ∀ x, G (((Scheme.Etale.pullback f).map a).left x) = G' (((Scheme.Etale.pullback f).map a).left x)

section Comparison

variable (w : h ≫ f = f' ≫ g) {A : Sheaf X.smallEtaleTopology (Type u)} {E : Type u} (κ : ConstantValue A E)

/-- The values of the section over `X' ×_{Y'} V'` defined by a section over `X ×_Y V`. -/
lemma val_map_baseChangeSection_eq {V : Y.Etale} (x : A.obj.obj (op ((Scheme.Etale.pullback f).obj V))) {V' : Y'.Etale} (k : V' ⟶ (Scheme.Etale.pullback g).obj V)
    (c : V'.left ⟶ V.left) (hc : V'.hom ≫ g = c ≫ V.hom) (hk : k.left ≫ pullback.fst V.hom g = c) (u : ((Scheme.Etale.pullback f').obj V').left) :
    (constantValuePullback κ h).val (((etalePullback h).obj A).obj.map ((Scheme.Etale.pullback f').map k).op (baseChangeSection w V x)) u =
      κ.val x (squareMap w c hc u) := by
  refine ((constantValuePullback κ h).val_map ((Scheme.Etale.pullback f').map k) (baseChangeSection w V x) u).trans ?_
  refine ((constantValuePullback κ h).val_map ((Scheme.Etale.baseChangeComparison w).app V) (etaleUnitApp h A ((Scheme.Etale.pullback f).obj V) x) _).trans ?_
  refine (val_etaleUnitApp κ h ((Scheme.Etale.pullback f).obj V) x _).trans (congrArg (κ.val x) ?_)
  let m : ((Scheme.Etale.pullback f').obj V').left ⟶ ((Scheme.Etale.pullback f).obj V).left :=
    ((Scheme.Etale.pullback f').map k).left ≫ Scheme.Etale.baseChangeComparisonHom w V.hom ≫ pullback.fst ((Scheme.Etale.pullback f).obj V).hom h
  have hm : m = squareMap w c hc := by
    refine pullback.hom_ext ?_ ?_
    · refine Eq.trans ?_ (pullback.lift_fst _ _ _).symm
      change (((Scheme.Etale.pullback f').map k).left ≫ Scheme.Etale.baseChangeComparisonHom w V.hom ≫ pullback.fst ((Scheme.Etale.pullback f).obj V).hom h) ≫
        pullback.fst V.hom f = _
      rw [Category.assoc, Category.assoc, Scheme.Etale.baseChangeComparisonHom_fst_fst' w V, ← Category.assoc, Scheme.Etale.pullback_map_left_fst,
        Category.assoc, hk]
    · refine Eq.trans ?_ (pullback.lift_snd _ _ _).symm
      change (((Scheme.Etale.pullback f').map k).left ≫ Scheme.Etale.baseChangeComparisonHom w V.hom ≫ pullback.fst ((Scheme.Etale.pullback f).obj V).hom h) ≫
        pullback.snd V.hom f = _
      rw [Category.assoc, Category.assoc, Scheme.Etale.baseChangeComparisonHom_fst_snd' w V, ← Category.assoc, Scheme.Etale.pullback_map_left_snd]
  have e₁ : squareMap w c hc u = m u := by
    rw [hm]
    rfl
  rw [e₁]
  exact ((Scheme.Hom.comp_apply _ _ u).trans (Scheme.Hom.comp_apply _ _ _)).symm

/-- The map to the étale scheme `Y' ×_Y V` defined by a map to `V`. -/
lemma exists_toPullback {V : Y.Etale} {V' : Y'.Etale} (c : V'.left ⟶ V.left) (hc : V'.hom ≫ g = c ≫ V.hom) :
    ∃ k : V' ⟶ (Scheme.Etale.pullback g).obj V, k.left ≫ pullback.fst V.hom g = c :=
  ⟨Scheme.Etale.toPullback c hc.symm, Scheme.Etale.toPullback_left_fst c hc.symm⟩

include κ in
/-- The base change map of a constant sheaf is an isomorphism if and only if the locally constant functions come from the base. -/
theorem isIso_etaleBaseChangeMap_iff : IsIso ((etaleBaseChangeMap w).app A) ↔ FunctionsComeFromBase w E ∧ FunctionsAgree w E := by
  let κ' := constantValuePullback κ h
  constructor
  · intro H
    have Hi := (isInverseImageMap_unit h A).pushforward w
    constructor
    · intro V' F hF v'
      obtain ⟨x', hx'⟩ := κ'.exists_val_eq (W := (Scheme.Etale.pullback f').obj V') F hF
      obtain ⟨V₁, a, V, k, x, hv', hx⟩ := Hi.exists_local V' x' v'
      let c : V₁.left ⟶ V.left := k.left ≫ pullback.fst V.hom g
      have hks : k.left ≫ pullback.snd V.hom g = V₁.hom := MorphismProperty.Over.w k
      have hc : V₁.hom ≫ g = c ≫ V.hom := by rw [← hks, Category.assoc, Category.assoc, pullback.condition]
      let x₁ : A.obj.obj (op ((Scheme.Etale.pullback f).obj V)) := x
      refine ⟨V₁, a, V, c, hc, κ.val x₁, hv', κ.isLocallyConstant_val x₁, fun u ↦ ?_⟩
      rw [← hx']
      refine (κ'.val_map ((Scheme.Etale.pullback f').map a) x' u).symm.trans ?_
      refine Eq.trans ?_ (val_map_baseChangeSection_eq w κ x₁ k c hc rfl u)
      exact congrArg (fun r ↦ κ'.val (W := (Scheme.Etale.pullback f').obj V₁) r u) hx
    · intro V G G' hG hG' V' c hc hGG v'
      obtain ⟨x, hx⟩ := κ.exists_val_eq (W := (Scheme.Etale.pullback f).obj V) G hG
      obtain ⟨y, hy⟩ := κ.exists_val_eq (W := (Scheme.Etale.pullback f).obj V) G' hG'
      obtain ⟨k, hk⟩ := exists_toPullback (g := g) c hc
      have h₁ : ((etalePullback h).obj A).obj.map ((Scheme.Etale.pullback f').map k).op (baseChangeSection w V x) =
          ((etalePullback h).obj A).obj.map ((Scheme.Etale.pullback f').map k).op (baseChangeSection w V y) := by
        refine κ'.ext fun u ↦ ?_
        rw [val_map_baseChangeSection_eq w κ x k c hc hk, val_map_baseChangeSection_eq w κ y k c hc hk, hx, hy]
        exact hGG u
      obtain ⟨V₁, a, v₁, hv₁, h₂⟩ := Hi.eq_local V x y V' k h₁ v'
      refine ⟨V₁, a, ⟨v₁, hv₁.trans ?_⟩, fun u ↦ ?_⟩
      · rw [← hk]
        exact (Scheme.Hom.comp_apply _ _ _).symm
      · have h₃ : A.obj.map ((Scheme.Etale.pullback f).map a).op x = A.obj.map ((Scheme.Etale.pullback f).map a).op y := h₂
        rw [← hx, ← hy, ← κ.val_map, ← κ.val_map, h₃]
  · rintro ⟨H₁, H₂⟩
    refine IsInverseImageMap.isIso_baseChangeMap w A ⟨IsInverseImageMap.baseChange_naturality w A, fun V' x' v' ↦ ?_, fun V x y V' k hxy v' ↦ ?_⟩
    · let x₁ : ((etalePullback h).obj A).obj.obj (op ((Scheme.Etale.pullback f').obj V')) := x'
      obtain ⟨V₁, a, V, c, hc, G, hv', hG, hFG⟩ := H₁ V' (κ'.val x₁) (κ'.isLocallyConstant_val x₁) v'
      obtain ⟨x, hx⟩ := κ.exists_val_eq (W := (Scheme.Etale.pullback f).obj V) G hG
      obtain ⟨k, hk⟩ := exists_toPullback (g := g) c hc
      refine ⟨V₁, a, V, k, x, hv', ?_⟩
      have h₁ : ((etalePullback h).obj A).obj.map ((Scheme.Etale.pullback f').map a).op x₁ =
          ((etalePullback h).obj A).obj.map ((Scheme.Etale.pullback f').map k).op (baseChangeSection w V x) := by
        refine κ'.ext fun u ↦ ?_
        rw [val_map_baseChangeSection_eq w κ x k c hc hk, hx, κ'.val_map]
        exact hFG u
      exact h₁
    · let x₁ : A.obj.obj (op ((Scheme.Etale.pullback f).obj V)) := x
      let y₁ : A.obj.obj (op ((Scheme.Etale.pullback f).obj V)) := y
      let c : V'.left ⟶ V.left := k.left ≫ pullback.fst V.hom g
      have hks : k.left ≫ pullback.snd V.hom g = V'.hom := MorphismProperty.Over.w k
      have hc : V'.hom ≫ g = c ≫ V.hom := by rw [← hks, Category.assoc, Category.assoc, pullback.condition]
      have h₀ : ((etalePullback h).obj A).obj.map ((Scheme.Etale.pullback f').map k).op (baseChangeSection w V x₁) =
          ((etalePullback h).obj A).obj.map ((Scheme.Etale.pullback f').map k).op (baseChangeSection w V y₁) := hxy
      obtain ⟨V₁, a, ⟨v₁, hv₁⟩, h₁⟩ := H₂ V (κ.val x₁) (κ.val y₁) (κ.isLocallyConstant_val x₁) (κ.isLocallyConstant_val y₁) V' c hc (fun u ↦ by
        rw [← val_map_baseChangeSection_eq w κ x₁ k c hc rfl, ← val_map_baseChangeSection_eq w κ y₁ k c hc rfl, h₀]) v'
      refine ⟨V₁, a, v₁, hv₁.trans (Scheme.Hom.comp_apply _ _ _), ?_⟩
      have h₂ : A.obj.map ((Scheme.Etale.pullback f).map a).op x₁ = A.obj.map ((Scheme.Etale.pullback f).map a).op y₁ := by
        refine κ.ext fun u ↦ ?_
        rw [κ.val_map, κ.val_map]
        exact h₁ u
      exact h₂

end Comparison

section Cover

/-- Points of a fibre product. -/
lemma exists_point_of_isPullback {P A B C : Scheme.{u}} {a : P ⟶ A} {b : P ⟶ B} {c : A ⟶ C} {d : B ⟶ C} (H : IsPullback a b c d) (x : A) (y : B) (hxy : c x = d y) :
    ∃ z : P, a z = x ∧ b z = y := by
  obtain ⟨z, hz₁, hz₂⟩ := Scheme.Pullback.exists_preimage_pullback x y hxy
  refine ⟨H.isoPullback.inv z, ?_, ?_⟩
  · rw [← Scheme.Hom.comp_apply, H.isoPullback_inv_fst, hz₁]
  · rw [← Scheme.Hom.comp_apply, H.isoPullback_inv_snd, hz₂]

/-- A morphism such that every change of base of it is a quotient map of the underlying spaces: a set is open if its inverse image is open. -/
def IsUniversalQuotient {X₁ X : Scheme.{u}} (p : X₁ ⟶ X) : Prop :=
  ∀ ⦃T T₁ : Scheme.{u}⦄ (t : T ⟶ X) (t₁ : T₁ ⟶ X₁) (r : T₁ ⟶ T), IsPullback t₁ r p t → ∀ Z : Set T, IsOpen (r ⁻¹' Z) → IsOpen Z

lemma isUniversalQuotient_of_isIntegralHom {X₁ X : Scheme.{u}} (p : X₁ ⟶ X) [IsIntegralHom p] [Surjective p] : IsUniversalQuotient p := by
  intro T T₁ t t₁ r H Z hZ
  have h₁ : IsIntegralHom r := MorphismProperty.of_isPullback H inferInstance
  have h₂ : Surjective r := MorphismProperty.of_isPullback H inferInstance
  have h₃ : IsClosed (r '' (r ⁻¹' Z)ᶜ) := r.isClosedMap _ hZ.isClosed_compl
  rw [← Set.preimage_compl, Set.image_preimage_eq _ h₂.surj] at h₃
  exact isClosed_compl_iff.1 h₃

lemma isUniversalQuotient_of_etale {X₁ X : Scheme.{u}} (p : X₁ ⟶ X) [Etale p] [Surjective p] : IsUniversalQuotient p := by
  intro T T₁ t t₁ r H Z hZ
  have h₁ : Etale r := MorphismProperty.of_isPullback H inferInstance
  have h₂ : Surjective r := MorphismProperty.of_isPullback H inferInstance
  have h₃ : IsOpen (r '' (r ⁻¹' Z)) := r.isOpenMap _ hZ
  rwa [Set.image_preimage_eq _ h₂.surj] at h₃

variable {X₁ X₁' : Scheme.{u}} {p : X₁ ⟶ X} {p' : X₁' ⟶ X'} {h₁ : X₁' ⟶ X₁}

/-- The map from the fibre product with `X₁` to the one with `X`. -/
noncomputable abbrev coverMap (p : X₁ ⟶ X) (f : X ⟶ Y) {V : Scheme.{u}} (v : V ⟶ Y) : pullback v (p ≫ f) ⟶ pullback v f :=
  pullback.map v (p ≫ f) v f (𝟙 V) p (𝟙 Y) (by simp) (by simp)

lemma isPullback_coverMap (p : X₁ ⟶ X) (f : X ⟶ Y) {V : Scheme.{u}} (v : V ⟶ Y) :
    IsPullback (pullback.snd v (p ≫ f)) (coverMap p f v) p (pullback.snd v f) := by
  refine IsPullback.of_bot (v₂₁ := pullback.fst v f) (v₂₂ := f) (h₃₁ := v) ?_ (by simp [coverMap]) (IsPullback.of_hasPullback v f).flip
  have h₁ : coverMap p f v ≫ pullback.fst v f = pullback.fst v (p ≫ f) := by simp [coverMap]
  rw [h₁]
  exact (IsPullback.of_hasPullback v (p ≫ f)).flip

lemma exists_coverMap_eq [Surjective p] {V : Scheme.{u}} (v : V ⟶ Y) (x : ↥(pullback v f)) : ∃ y, coverMap p f v y = x := by
  obtain ⟨x₁, hx₁⟩ := (inferInstance : Surjective p).surj (pullback.snd v f x)
  obtain ⟨z, -, hz⟩ := exists_point_of_isPullback (isPullback_coverMap p f v) x₁ x hx₁
  exact ⟨z, hz⟩

/-- The two projections of the fibre product of `X₁` with itself over `X`, after a change of base. -/
lemma isPullback_coverMap_coverMap (p : X₁ ⟶ X) (f : X ⟶ Y) {V : Scheme.{u}} (v : V ⟶ Y) :
    IsPullback (pullback.map v (pullback.fst p p ≫ p ≫ f) v (p ≫ f) (𝟙 V) (pullback.snd p p) (𝟙 Y) (by simp) (by simp [pullback.condition_assoc]))
      (coverMap (pullback.fst p p) (p ≫ f) v) (coverMap p f v) (coverMap p f v) := by
  refine IsPullback.of_right (h₁₂ := pullback.snd v (p ≫ f)) (v₁₃ := p) (h₂₂ := pullback.snd v f) ?_ ?_ (isPullback_coverMap p f v)
  · have h₁ := (isPullback_coverMap (pullback.fst p p) (p ≫ f) v).paste_horiz (IsPullback.of_hasPullback p p).flip
    have e₁ : pullback.map v (pullback.fst p p ≫ p ≫ f) v (p ≫ f) (𝟙 V) (pullback.snd p p) (𝟙 Y) (by simp) (by simp [pullback.condition_assoc]) ≫
        pullback.snd v (p ≫ f) = pullback.snd v (pullback.fst p p ≫ p ≫ f) ≫ pullback.snd p p := by simp
    have e₂ : coverMap p f v ≫ pullback.snd v f = pullback.snd v (p ≫ f) ≫ p := by simp [coverMap]
    rw [e₁, e₂]
    exact h₁
  · refine pullback.hom_ext (by simp [coverMap]) ?_
    simp [coverMap, pullback.condition]

variable (w : h ≫ f = f' ≫ g) (hp : h₁ ≫ p = p' ≫ h)

include hp in
omit w in
lemma squareMap_coverMap (w : h ≫ f = f' ≫ g) (w₁ : h₁ ≫ p ≫ f = (p' ≫ f') ≫ g) {V V' : Scheme.{u}} {v : V ⟶ Y} {v' : V' ⟶ Y'} (c : V' ⟶ V)
    (hc : v' ≫ g = c ≫ v) (x : ↥(pullback v' (p' ≫ f'))) :
    coverMap p f v (squareMap w₁ c hc x) = squareMap w c hc (coverMap p' f' v' x) := by
  have h : squareMap w₁ c hc ≫ coverMap p f v = coverMap p' f' v' ≫ squareMap w c hc := by
    refine pullback.hom_ext (by simp [coverMap, squareMap]) ?_
    simp [coverMap, squareMap, hp]
  rw [← Scheme.Hom.comp_apply, h, Scheme.Hom.comp_apply]

lemma pullback_map_coverMap {V V₁ : Y.Etale} (a : V₁ ⟶ V) (y : ((Scheme.Etale.pullback (p ≫ f)).obj V₁).left) :
    coverMap p f V.hom (((Scheme.Etale.pullback (p ≫ f)).map a).left y) = ((Scheme.Etale.pullback f).map a).left (coverMap p f V₁.hom y) := by
  have h : ((Scheme.Etale.pullback (p ≫ f)).map a).left ≫ coverMap p f V.hom = coverMap p f V₁.hom ≫ ((Scheme.Etale.pullback f).map a).left := by
    refine pullback.hom_ext ?_ ?_
    · have e₁ := Scheme.Etale.pullback_map_left_fst (p ≫ f) a
      have e₂ := Scheme.Etale.pullback_map_left_fst f a
      rw [Category.assoc, Category.assoc, e₂]
      simp only [coverMap, pullback.map, pullback.lift_fst, pullback.lift_fst_assoc, Category.comp_id]
      exact e₁
    · have e₁ := Scheme.Etale.pullback_map_left_snd (p ≫ f) a
      have e₂ := Scheme.Etale.pullback_map_left_snd f a
      rw [Category.assoc, Category.assoc, e₂]
      simp only [coverMap, pullback.map, pullback.lift_snd]
      rw [← Category.assoc, e₁]
  exact (Scheme.Hom.comp_apply _ _ _).symm.trans ((congr($h y)).trans (Scheme.Hom.comp_apply _ _ _))

include hp in
/-- The second condition can be checked on a surjective covering of `X`. -/
theorem FunctionsAgree.of_cover [Surjective p] {E : Type u} (w₁ : h₁ ≫ p ≫ f = (p' ≫ f') ≫ g) (H : FunctionsAgree w₁ E) : FunctionsAgree w E := by
  intro V G G' hG hG' V' c hc hGG v'
  obtain ⟨V₁, a, hv', h₂⟩ := H V (G ∘ coverMap p f V.hom) (G' ∘ coverMap p f V.hom) (hG.comp_continuous (coverMap p f V.hom).continuous)
    (hG'.comp_continuous (coverMap p f V.hom).continuous) V' c hc (fun x ↦ by
      change G (coverMap p f V.hom (squareMap w₁ c hc x)) = G' (coverMap p f V.hom (squareMap w₁ c hc x))
      rw [squareMap_coverMap hp w w₁]
      exact hGG _) v'
  refine ⟨V₁, a, hv', fun x ↦ ?_⟩
  obtain ⟨y, rfl⟩ := exists_coverMap_eq (p := p) V₁.hom x
  rw [← pullback_map_coverMap]
  exact h₂ y

/-- The second projection of the fibre product of `X₁` with itself over `X`, after a change of base. -/
noncomputable abbrev coverMap₂ (p : X₁ ⟶ X) (f : X ⟶ Y) {V : Scheme.{u}} (v : V ⟶ Y) : pullback v (pullback.fst p p ≫ p ≫ f) ⟶ pullback v (p ≫ f) :=
  pullback.map v (pullback.fst p p ≫ p ≫ f) v (p ≫ f) (𝟙 V) (pullback.snd p p) (𝟙 Y) (by simp) (by simp [pullback.condition_assoc])

lemma coverMap_coverMap₂ (p : X₁ ⟶ X) (f : X ⟶ Y) {V : Scheme.{u}} (v : V ⟶ Y) (x : ↥(pullback v (pullback.fst p p ≫ p ≫ f))) :
    coverMap p f v (coverMap₂ p f v x) = coverMap p f v (coverMap (pullback.fst p p) (p ≫ f) v x) := by
  have e := congr($((isPullback_coverMap_coverMap p f v).w) x)
  simp only [Scheme.Hom.comp_apply] at e
  exact e

lemma pullback_map_coverMap₂ {V V₁ : Y.Etale} (a : V₁ ⟶ V) (z : ((Scheme.Etale.pullback (pullback.fst p p ≫ p ≫ f)).obj V₁).left) :
    coverMap₂ p f V.hom (((Scheme.Etale.pullback (pullback.fst p p ≫ p ≫ f)).map a).left z) =
      ((Scheme.Etale.pullback (p ≫ f)).map a).left (coverMap₂ p f V₁.hom z) := by
  have h : ((Scheme.Etale.pullback (pullback.fst p p ≫ p ≫ f)).map a).left ≫ coverMap₂ p f V.hom =
      coverMap₂ p f V₁.hom ≫ ((Scheme.Etale.pullback (p ≫ f)).map a).left := by
    refine pullback.hom_ext ?_ ?_
    · have e₁ := Scheme.Etale.pullback_map_left_fst (pullback.fst p p ≫ p ≫ f) a
      have e₂ := Scheme.Etale.pullback_map_left_fst (p ≫ f) a
      rw [Category.assoc, Category.assoc, e₂]
      simp only [coverMap₂, pullback.map, pullback.lift_fst, pullback.lift_fst_assoc, Category.comp_id]
      exact e₁
    · have e₁ := Scheme.Etale.pullback_map_left_snd (pullback.fst p p ≫ p ≫ f) a
      have e₂ := Scheme.Etale.pullback_map_left_snd (p ≫ f) a
      rw [Category.assoc, Category.assoc, e₂]
      simp only [coverMap₂, pullback.map, pullback.lift_snd]
      exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ pullback.snd p p) e₁)
  exact (Scheme.Hom.comp_apply _ _ _).symm.trans ((congr($h z)).trans (Scheme.Hom.comp_apply _ _ _))

include hp in
omit w in
lemma squareMap_coverMap₂(w₁ : h₁ ≫ p ≫ f = (p' ≫ f') ≫ g)
    (w₂ : pullback.map p' p' p p h₁ h₁ h hp.symm hp.symm ≫ pullback.fst p p ≫ p ≫ f = (pullback.fst p' p' ≫ p' ≫ f') ≫ g) {V V' : Scheme.{u}} {v : V ⟶ Y}
    {v' : V' ⟶ Y'} (c : V' ⟶ V) (hc : v' ≫ g = c ≫ v) (x : ↥(pullback v' (pullback.fst p' p' ≫ p' ≫ f'))) :
    coverMap₂ p f v (squareMap w₂ c hc x) = squareMap w₁ c hc (coverMap₂ p' f' v' x) := by
  have h : squareMap w₂ c hc ≫ coverMap₂ p f v = coverMap₂ p' f' v' ≫ squareMap w₁ c hc := by
    refine pullback.hom_ext (by simp [coverMap₂, squareMap]) ?_
    simp [coverMap₂, squareMap]
  rw [← Scheme.Hom.comp_apply, h, Scheme.Hom.comp_apply]

omit hp w in
/-- An étale scheme over `V'` which maps to a given étale neighbourhood of the image of a point. -/
lemma exists_etale_refinement {V V₂ : Y.Etale} (b : V₂ ⟶ V) {V' : Y'.Etale} (c : V'.left ⟶ V.left) (hc : V'.hom ≫ g = c ≫ V.hom) (v' : V'.left)
    (hv : c v' ∈ Set.range b.left) :
    ∃ (V₁ : Y'.Etale) (a : V₁ ⟶ V') (d : V₁.left ⟶ V₂.left), V₁.hom ≫ g = d ≫ V₂.hom ∧ v' ∈ Set.range a.left ∧ d ≫ b.left = a.left ≫ c := by
  obtain ⟨v₂, hv₂⟩ := hv
  have hV' : Etale V'.hom := V'.prop
  have hb : Etale b.left := by
    have h₁ : Etale V.hom := V.prop
    have h₂ : Etale V₂.hom := V₂.prop
    have h₃ : Etale (b.left ≫ V.hom) := by rw [MorphismProperty.Over.w b]; exact h₂
    exact Etale.of_comp b.left V.hom
  obtain ⟨z, hz, -⟩ := Scheme.Pullback.exists_preimage_pullback (f := c) (g := b.left) v' v₂ hv₂.symm
  refine ⟨Scheme.Etale.mk (pullback.fst c b.left ≫ V'.hom), MorphismProperty.Over.homMk (pullback.fst c b.left) rfl, pullback.snd c b.left, ?_, ⟨z, hz⟩,
    pullback.condition.symm⟩
  change (pullback.fst c b.left ≫ V'.hom) ≫ g = pullback.snd c b.left ≫ V₂.hom
  rw [Category.assoc, hc, ← MorphismProperty.Over.w b, pullback.condition_assoc]

include hp in
/-- The first condition can be checked on a covering of `X` which is a quotient map, if the second one holds on the fibre product of the covering with itself. -/
theorem FunctionsComeFromBase.of_cover [Surjective p] [Surjective p'] (hq : IsUniversalQuotient p) {E : Type u} (w₁ : h₁ ≫ p ≫ f = (p' ≫ f') ≫ g)
    (w₂ : pullback.map p' p' p p h₁ h₁ h hp.symm hp.symm ≫ pullback.fst p p ≫ p ≫ f = (pullback.fst p' p' ≫ p' ≫ f') ≫ g)
    (H₁ : FunctionsComeFromBase w₁ E) (H₂ : FunctionsAgree w₂ E) : FunctionsComeFromBase w E := by
  intro V' F hF v'
  -- a function on `X₁`
  obtain ⟨V₁, a, V, c, hc, G, ⟨v₁, rfl⟩, hG, hFG⟩ := H₁ V' (F ∘ coverMap p' f' V'.hom) (hF.comp_continuous (coverMap p' f' V'.hom).continuous) v'
  have hFG' (y) : F (((Scheme.Etale.pullback f').map a).left (coverMap p' f' V₁.hom y)) = G (squareMap w₁ c hc y) := by
    rw [← pullback_map_coverMap]
    exact hFG y
  -- its two inverse images agree
  obtain ⟨V₂, b, hv₂, hG₂⟩ := H₂ V (G ∘ coverMap (pullback.fst p p) (p ≫ f) V.hom) (G ∘ coverMap₂ p f V.hom)
    (hG.comp_continuous (coverMap (pullback.fst p p) (p ≫ f) V.hom).continuous) (hG.comp_continuous (coverMap₂ p f V.hom).continuous) V₁ c hc (fun x ↦ by
      change G (coverMap (pullback.fst p p) (p ≫ f) V.hom (squareMap w₂ c hc x)) = G (coverMap₂ p f V.hom (squareMap w₂ c hc x))
      have e₁ : coverMap (pullback.fst p p) (p ≫ f) V.hom (squareMap w₂ c hc x) =
          squareMap w₁ c hc (coverMap (pullback.fst p' p') (p' ≫ f') V₁.hom x) :=
        squareMap_coverMap (by rw [pullback.lift_fst]) w₁ w₂ c hc x
      rw [e₁, squareMap_coverMap₂ hp w₁ w₂, ← hFG', ← hFG']
      exact congrArg (fun r ↦ F (((Scheme.Etale.pullback f').map a).left r)) (coverMap_coverMap₂ p' f' V₁.hom x).symm) v₁
  -- so it comes from a function on `X`
  let G₂ : ↥(pullback V₂.hom (p ≫ f)) → E := G ∘ ((Scheme.Etale.pullback (p ≫ f)).map b).left
  have hG₂c : IsLocallyConstant G₂ := hG.comp_continuous ((Scheme.Etale.pullback (p ≫ f)).map b).left.continuous
  have hdesc (y y' : ↥(pullback V₂.hom (p ≫ f))) (hyy : coverMap p f V₂.hom y = coverMap p f V₂.hom y') : G₂ y = G₂ y' := by
    obtain ⟨z, rfl, rfl⟩ := exists_point_of_isPullback (isPullback_coverMap_coverMap p f V₂.hom) y y' hyy
    have h₂ := hG₂ z
    have e₁ : coverMap (pullback.fst p p) (p ≫ f) V.hom (((Scheme.Etale.pullback (pullback.fst p p ≫ p ≫ f)).map b).left z) =
        ((Scheme.Etale.pullback (p ≫ f)).map b).left (coverMap (pullback.fst p p) (p ≫ f) V₂.hom z) := pullback_map_coverMap b z
    have e₂ : coverMap₂ p f V.hom (((Scheme.Etale.pullback (pullback.fst p p ≫ p ≫ f)).map b).left z) =
        ((Scheme.Etale.pullback (p ≫ f)).map b).left (coverMap₂ p f V₂.hom z) := pullback_map_coverMap₂ b z
    have h₄ : G (coverMap (pullback.fst p p) (p ≫ f) V.hom (((Scheme.Etale.pullback (pullback.fst p p ≫ p ≫ f)).map b).left z)) =
        G (coverMap₂ p f V.hom (((Scheme.Etale.pullback (pullback.fst p p ≫ p ≫ f)).map b).left z)) := h₂
    rw [e₁, e₂] at h₄
    exact h₄.symm
  choose σ hσ using exists_coverMap_eq (f := f) (p := p) V₂.hom
  let Φ : ↥(pullback V₂.hom f) → E := fun x ↦ G₂ (σ x)
  have hΦ (y) : Φ (coverMap p f V₂.hom y) = G₂ y := hdesc _ _ (hσ _)
  have hΦc : IsLocallyConstant Φ := by
    intro s
    refine hq (pullback.snd V₂.hom f) (pullback.snd V₂.hom (p ≫ f)) (coverMap p f V₂.hom) (isPullback_coverMap p f V₂.hom) _ ?_
    have e₁ : coverMap p f V₂.hom ⁻¹' (Φ ⁻¹' s) = G₂ ⁻¹' s := by
      ext y
      change Φ (coverMap p f V₂.hom y) ∈ s ↔ G₂ y ∈ s
      rw [hΦ]
    rw [e₁]
    exact hG₂c s
  -- over a smaller neighbourhood
  obtain ⟨V₃, a₃, d, hd, ⟨v₃, hv₃⟩, hdb⟩ := exists_etale_refinement b c hc v₁ hv₂
  refine ⟨V₃, a₃ ≫ a, V₂, d, hd, Φ, ⟨v₃, (Scheme.Hom.comp_apply _ _ _).trans (congrArg _ hv₃)⟩, hΦc, fun x ↦ ?_⟩
  obtain ⟨y, rfl⟩ := exists_coverMap_eq (p := p') V₃.hom x
  have k₀ : Φ (squareMap w d hd (coverMap p' f' V₃.hom y)) = G₂ (squareMap w₁ d hd y) :=
    (congrArg Φ (squareMap_coverMap hp w w₁ d hd y).symm).trans (hΦ _)
  have e₁ : ((Scheme.Etale.pullback f').map (a₃ ≫ a)).left (coverMap p' f' V₃.hom y) =
      ((Scheme.Etale.pullback f').map a).left (coverMap p' f' V₁.hom (((Scheme.Etale.pullback (p' ≫ f')).map a₃).left y)) := by
    refine Eq.trans ?_ (congrArg ((Scheme.Etale.pullback f').map a).left (pullback_map_coverMap a₃ y).symm)
    have k := (Scheme.Etale.pullback f').map_comp a₃ a
    exact (congrArg (fun r : (Scheme.Etale.pullback f').obj V₃ ⟶ (Scheme.Etale.pullback f').obj V' ↦ r.left (coverMap p' f' V₃.hom y)) k).trans
      (Scheme.Hom.comp_apply _ _ _)
  refine ((congrArg F e₁).trans (hFG' _)).trans (Eq.trans ?_ k₀.symm)
  change G _ = G (((Scheme.Etale.pullback (p ≫ f)).map b).left (squareMap w₁ d hd y))
  refine congrArg G ?_
  have e₂ : ((Scheme.Etale.pullback (p' ≫ f')).map a₃).left ≫ squareMap w₁ c hc = squareMap w₁ d hd ≫ ((Scheme.Etale.pullback (p ≫ f)).map b).left := by
    refine pullback.hom_ext ?_ ?_
    · have k₁ := Scheme.Etale.pullback_map_left_fst (p' ≫ f') a₃
      have k₂ := Scheme.Etale.pullback_map_left_fst (p ≫ f) b
      rw [Category.assoc, Category.assoc, k₂]
      simp only [squareMap, pullback.map, pullback.lift_fst, pullback.lift_fst_assoc, Category.assoc, hdb]
      rw [← Category.assoc, k₁, Category.assoc]
    · have k₁ := Scheme.Etale.pullback_map_left_snd (p' ≫ f') a₃
      have k₂ := Scheme.Etale.pullback_map_left_snd (p ≫ f) b
      rw [Category.assoc, Category.assoc, k₂]
      simp only [squareMap, pullback.map, pullback.lift_snd]
      rw [← Category.assoc, k₁]
  exact (Scheme.Hom.comp_apply _ _ _).symm.trans ((congr($e₂ y)).trans (Scheme.Hom.comp_apply _ _ _))

end Cover

end SGA.SGA1.ExposeXIII
