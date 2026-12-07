/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeXIII.TameDirectImageConstructible
import SGA.SGA1.ExposeXIII.TameBaseChangeFromBase
import SGA.SGA1.ExposeXIII.TameTorsorsNbhdFromBase

/-!
# SGA 1, Exposé XIII, 2.4 2), for sheaves of sets, case a)

Let `Y` be the support of a divisor of `X` with normal crossings relative to `S`, `U = X - Y`, `i : U ⟶ X`, and `F` a sheaf of sets on `U` which is, locally for
the étale topology on `X` and on `S`, the inverse image of a sheaf `G` on `S`.

* `nonempty_pushforward_iso_of_fromBase`: on a chart, `i_* i^* p^* G ≅ p^* G`.
* `isEtaleLocallyConstructible_pushforward_fromBase`: XIII 2.4 2), case a), if the sheaves `G` are constructible.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry Opposite TopologicalSpace
open AlgebraicGeometry.Scheme (etalePullback etalePushforward RestrictsBijectively IsConstructibleSheaf)

-- See the comment in `SGA.Foundations.Etale.Functoriality`.
set_option backward.isDefEq.respectTransparency false

namespace SGA.SGA1.ExposeXIII

section Unit

variable {X U : Scheme.{u}} (j : U ⟶ X) [QuasiCompact j]

/-- If the sections of `H` over `Spec 𝒪^{sh}` and over `U ×_X Spec 𝒪^{sh}` agree at each geometric point, then `j_* j^* H ≅ H`. -/
theorem nonempty_pushforward_etalePullback_iso (H : Sheaf X.smallEtaleTopology (Type u))
    (hH : ∀ (Ω : Type u) [Field Ω] [IsAlgClosed Ω] (y : Spec (.of Ω) ⟶ X), RestrictsBijectively (pullback.fst y.fromSpecStrictLocalization j)
      ((etalePullback y.fromSpecStrictLocalization).obj H)) :
    Nonempty ((etalePushforward j).obj ((etalePullback j).obj H) ≅ H) := by
  have w : j ≫ 𝟙 X = j ≫ 𝟙 X := rfl
  have hiso : IsIso ((Scheme.etaleBaseChangeMap w).app H) := by
    have hcons := Scheme.isConservative_pointSmallEtale (fun y : X ↦ X.fromSpecAlgClosure y) (by
      refine Set.eq_univ_of_forall fun y ↦ Set.mem_iUnion.2 ⟨y, _, X.fromSpecAlgClosure_apply y⟩)
    rw [hcons.jointlyReflectIsomorphisms_type.isIso_iff]
    rintro ⟨Ψ, hΨ⟩
    obtain ⟨y, rfl⟩ := (ObjectProperty.ofObj_iff _ _).1 hΨ
    rw [isIso_iff_bijective]
    let y₁ := X.fromSpecAlgClosure y
    refine Scheme.bijective_sheafFiber_etaleBaseChangeMap_of_bijective w H y₁ ((𝟙 X : X ⟶ X).bijective_pushforwardStalkToStrictLocalization _ H).2 ?_
    rw [Scheme.bijective_etaleSquareRestrict_iff]
    let M := (y₁ ≫ 𝟙 X).fromSpecStrictLocalization
    let b : pullback M (𝟙 X) ⟶ Spec (y₁ ≫ 𝟙 X).strictLocalization := pullback.fst M (𝟙 X)
    let a' : pullback y₁.fromSpecStrictLocalization j ⟶ Spec y₁.strictLocalization := pullback.fst y₁.fromSpecStrictLocalization j
    let q := Scheme.strictLocalizationPullbackMap w y₁
    have hq : q ≫ b = a' ≫ (𝟙 X : X ⟶ X).strictLocalizationMap y₁ := Scheme.strictLocalizationPullbackMap_fst w y₁
    have hM : (𝟙 X : X ⟶ X).strictLocalizationMap y₁ ≫ M = y₁.fromSpecStrictLocalization :=
      (Scheme.Hom.strictLocalizationMap_fromSpecStrictLocalization y₁ (𝟙 X)).trans (Category.comp_id _)
    have h₁ : RestrictsBijectively a' ((etalePullback ((𝟙 X : X ⟶ X).strictLocalizationMap y₁)).obj ((etalePullback M).obj H)) := by
      rw [RestrictsBijectively.comp_sheaf_iff, hM]
      exact hH _ y₁
    have h₂ : RestrictsBijectively (q ≫ b) ((etalePullback M).obj H) :=
      ((Scheme.restrictsBijectively_strictLocalizationMap (𝟙 X) y₁ H).comp_iff_left.2 h₁).of_eq hq.symm
    have h₃ := (RestrictsBijectively.of_isIso b _).comp_iff_left.1 h₂
    rw [RestrictsBijectively.comp_sheaf_iff] at h₃
    have hb : b ≫ M = pullback.snd M (𝟙 X) := pullback.condition.trans (Category.comp_id _)
    rw [hb] at h₃
    exact h₃
  obtain ⟨i₁⟩ := nonempty_etalePullback_pushforward_iso (𝟙 X) H
  exact ⟨(asIso ((Scheme.etaleBaseChangeMap w).app H)).symm ≪≫ i₁⟩

end Unit

section Main

variable {X S : Scheme.{u}} {p : X ⟶ S}

/-- On a chart, `i_* i^* p^* G ≅ p^* G`. -/
theorem nonempty_pushforward_iso_of_fromBase {ι : Type} [Finite ι] {f : ι → Γ(X, ⊤)} (hf : IsStrictNormalCrossings p f) {U : Scheme.{u}} (j : U ⟶ X)
    [IsOpenImmersion j] (hj : Set.range j = (⨅ i, X.basicOpen (f i) : X.Opens)) (G : Sheaf S.smallEtaleTopology (Type u)) :
    Nonempty ((etalePushforward j).obj ((etalePullback j).obj ((etalePullback p).obj G)) ≅ (etalePullback p).obj G) := by
  have hqc : QuasiCompact j := by
    have := quasiCompact_ι_iInf_basicOpen f
    have hc := IsOpenImmersion.isoOfRangeEq_hom_fac j (⨅ i, X.basicOpen (f i) : X.Opens).ι (by rw [hj, Scheme.Opens.range_ι])
    rw [← hc]
    infer_instance
  exact nonempty_pushforward_etalePullback_iso j _ fun Ω _ _ y ↦ restrictsBijectively_fst_of_opensRange_eq y hf j hj G

variable (p) in
/-- Condition a) of XIII 2.4 for a sheaf of sets `F` on `U`, with constructible sheaves on the base: locally for the étale topology on `X` and on `S`, `F` is the
inverse image of a constructible sheaf of sets on `S`. -/
def IsLocallyInverseImageOfConstructible (U : X.Opens) (F : Sheaf (U : Scheme.{u}).smallEtaleTopology (Type u)) : Prop :=
  ∃ (S₁ : Scheme.{u}) (t : S₁ ⟶ S) (_ : Etale t) (_ : Surjective t) (X₂ : Scheme.{u}) (q : X₂ ⟶ pullback p t) (_ : Etale q) (_ : Surjective q)
    (G : Sheaf S₁.smallEtaleTopology (Type u)) (_ : IsConstructibleSheaf G),
    Nonempty ((etalePullback (pullback.fst U.ι (q ≫ pullback.fst p t))).obj F ≅
      (etalePullback (pullback.snd U.ι (q ≫ pullback.fst p t) ≫ q ≫ pullback.snd p t)).obj G)

/-- **XIII 2.4 2), for sheaves of sets, case a)**: let `Y` be the support of a divisor of `X` with normal crossings relative to `S`, `U = X - Y`, and `F` a sheaf
of sets on `U` which is, locally for the étale topology on `X` and on `S`, the inverse image of a constructible sheaf on `S`. Then `i_* F` is constructible. `S` is
any scheme. (Two differences from SGA. SGA asks that `F` is constructible and takes any sheaves on `S`; here the sheaves on `S` are constructible, so `F` is too.
Constructible means here: constructible locally for the étale topology of `X`, for a finite partition into constructible parts.) -/
theorem isEtaleLocallyConstructible_pushforward_fromBase {Y : Set X} {U : X.Opens} (hU : (U : Set X) = Yᶜ) (hY : IsNormalCrossingsSupport p Y)
    {F : Sheaf (U : Scheme.{u}).smallEtaleTopology (Type u)} (hF : IsLocallyInverseImageOfConstructible p U F) :
    IsEtaleLocallyConstructible ((etalePushforward U.ι).obj F) := fun x ↦ by
  obtain ⟨W₀, e₀, he₀, -, ι, hι, f, ⟨w₀, hw₀⟩, hf, hYe⟩ := hY.exists_affine_chart x
  obtain ⟨S₁, t, ht, hts, X₂, q, hq, hqs, G, hG, ⟨φ⟩⟩ := hF
  let r : X₂ ⟶ X := q ≫ pullback.fst p t
  have hr : Etale r := inferInstance
  have hrs : Surjective r := inferInstance
  obtain ⟨x₂, hx₂⟩ := hrs.surj x
  obtain ⟨w₁, hw₁, -⟩ := Scheme.Pullback.exists_preimage_pullback (f := e₀) (g := r) w₀ x₂ (hw₀.trans hx₂.symm)
  let W := pullback e₀ r
  let a : W ⟶ W₀ := pullback.fst e₀ r
  let b : W ⟶ X₂ := pullback.snd e₀ r
  let e : W ⟶ X := a ≫ e₀
  have hab : e = b ≫ r := pullback.condition
  let p₁ : W ⟶ S₁ := b ≫ q ≫ pullback.snd p t
  have hp₁ : p₁ ≫ t = e ≫ p := by
    rw [hab]
    simp only [p₁, r, Category.assoc, pullback.condition]
  have hf₁ : IsStrictNormalCrossings p₁ (pullbackFunctions a f) := by
    refine IsStrictNormalCrossings.of_comp_etale t ?_
    rw [hp₁]
    have h₁ := hf.comp_etale a
    rwa [← Category.assoc] at h₁
  have hYW : e ⁻¹' Y = ⋃ j, W.zeroLocus {pullbackFunctions a f j} := by
    ext z
    change (a ≫ e₀) z ∈ Y ↔ _
    rw [Scheme.Hom.comp_apply, Set.mem_iUnion]
    have h₁ : e₀ (a z) ∈ Y ↔ a z ∈ ⋃ j, W₀.zeroLocus {f j} := by
      rw [← hYe]
      rfl
    rw [h₁, Set.mem_iUnion]
    exact exists_congr fun j ↦ (mem_zeroLocus_appTop_iff (f j) z).symm
  let i : pullback e U.ι ⟶ W := pullback.fst e U.ι
  let h : pullback e U.ι ⟶ U := pullback.snd e U.ι
  have hi := range_pullback_fst_of_chart hU e hYW
  -- the sheaf on the chart
  let m : pullback e U.ι ⟶ pullback U.ι r := pullback.lift h (i ≫ b) (by rw [Category.assoc, ← hab]; exact pullback.condition.symm)
  have hm₁ : m ≫ pullback.fst U.ι r = h := pullback.lift_fst _ _ _
  have hm₂ : m ≫ pullback.snd U.ι r ≫ q ≫ pullback.snd p t = i ≫ p₁ := by
    rw [pullback.lift_snd_assoc, Category.assoc]
  have hiso₁ : Nonempty ((etalePullback h).obj F ≅ (etalePullback i).obj ((etalePullback p₁).obj G)) := by
    have k₁ := (Scheme.etalePullbackComp m (pullback.fst U.ι r)).app F
    have k₂ := (Scheme.etalePullbackComp m (pullback.snd U.ι r ≫ q ≫ pullback.snd p t)).app G
    have k₃ := (Scheme.etalePullbackComp i p₁).app G
    rw [hm₁] at k₁
    rw [hm₂] at k₂
    exact ⟨k₁.symm ≪≫ (etalePullback m).mapIso φ ≪≫ k₂ ≪≫ k₃.symm⟩
  obtain ⟨ψ⟩ := hiso₁
  obtain ⟨θ⟩ := nonempty_pushforward_iso_of_fromBase hf₁ i hi G
  have hsq : IsPullback h i U.ι e := (IsPullback.of_hasPullback e U.ι).flip
  have he : Etale e := inferInstance
  have hiso := Scheme.isIso_etaleBaseChangeMap_of_etale e hsq F
  refine ⟨W, e, he, ⟨w₁, ?_⟩, (isConstructibleSheaf_etalePullback p₁ hG).of_iso
    (θ.symm ≪≫ (etalePushforward i).mapIso ψ.symm ≪≫ (asIso ((Scheme.etaleBaseChangeMap hsq.w).app F)).symm)⟩
  rw [Scheme.Hom.comp_apply]
  exact (congrArg _ hw₁).trans hw₀

end Main

end SGA.SGA1.ExposeXIII
