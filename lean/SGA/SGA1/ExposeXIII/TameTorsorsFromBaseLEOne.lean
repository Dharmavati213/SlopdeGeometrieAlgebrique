/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeXIII.TameHomSheafFromBase

/-!
# SGA 1, Exposé XIII, 2.4 1), case a), in dimension `≤ 1`

Let `Y` be the support of a divisor of `X` with normal crossings relative to `S`, `U = X - Y`, and `F` a sheaf of groups on `U` which is, locally
for the étale topology on `X` and on `S`, the inverse image of a constructible sheaf of groups on `S`. Suppose that `F` is prime to the residue
characteristics of `S` (XIII 2.3 b)).

* `isTameNear_group_fromBase`: `F` is tame near each point. (So every torsor under `F` is tame, by 2.3 b).)
* `isCohomologicallyProperLEOneGroup_fromBase`: `(F, i)` is cohomologically proper relative to `S` in dimension `≤ 1`.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry Opposite TopologicalSpace IsLocalRing
open AlgebraicGeometry.Scheme (SectionMap etalePullback etalePullbackTorsor etaleRestrictTorsor IsConstructibleSheaf
  IsLocallyConstantFiniteSheaf)

-- See the comment in `SGA.Foundations.Etale.Functoriality`.
set_option backward.isDefEq.respectTransparency false

namespace SGA.SGA1.ExposeXIII

open SGA.SGA1.ExposeV

section Generic

variable {X S : Scheme.{u}} {p : X ⟶ S} {Y : Set X} {U : X.Opens} {F : (U : Scheme.{u}).Etaleᵒᵖ ⥤ GrpCat.{u}}
  (hF : Presieve.IsSheaf (U : Scheme.{u}).smallEtaleTopology (F ⋙ forget GrpCat))

/-- The inverse image of a constructible sheaf on a field over an algebraically closed field over `S` is locally constant with finite values. -/
lemma isLocallyConstantFiniteSheaf_of_factor {T Z : Scheme.{u}} {A : Sheaf T.smallEtaleTopology (Type u)} (hA : IsConstructibleSheaf A)
    {Ω : Type u} [Field Ω] [IsAlgClosed Ω] (c : Z ⟶ Spec (.of Ω)) (s : Spec (.of Ω) ⟶ T) :
    IsLocallyConstantFiniteSheaf ((etalePullback (c ≫ s)).obj A) :=
  ((isLocallyConstantFiniteSheaf_etalePullback_of_isConstructibleSheaf hA Ω s).etalePullback c).of_iso
    ((Scheme.etalePullbackComp c s).app A)

include hF in
/-- Let `F` be, locally, the inverse image of a constructible sheaf of groups on `S`. At a point of `U` with values in a field `K` over an
algebraically closed field over `S`, the sheaf `F` is locally constant with finite values. -/
theorem isLocallyConstantFiniteSheaf_point_fromBase (hloc : IsLocallyInverseImageOfConstructibleGroup p U F) {K Ω : Type u} [Field K]
    [Field Ω] [IsAlgClosed Ω] (κ : Spec (.of K) ⟶ U) (c₀ : Spec (.of K) ⟶ Spec (.of Ω)) (s : Spec (.of Ω) ⟶ S)
    (h : κ ≫ U.ι ≫ p = c₀ ≫ s) : IsLocallyConstantFiniteSheaf ((etalePullback κ).obj (groupSheaf hF)) := by
  obtain ⟨S₁, t, _, _, X₂, q, _, _, G, hG, hGc, Φ, HΦ, -⟩ := hloc
  intro z
  let r : X₂ ⟶ X := q ≫ pullback.fst p t
  have hr : Etale r := inferInstance
  have hrs : Surjective r := inferInstance
  let V := pullback (κ ≫ U.ι) r
  let v : V ⟶ Spec (.of K) := pullback.fst (κ ≫ U.ι) r
  let v₂ : V ⟶ X₂ := pullback.snd (κ ≫ U.ι) r
  have hv : (v ≫ κ) ≫ U.ι = v₂ ≫ r := (Category.assoc _ _ _).trans pullback.condition
  obtain ⟨x₂, hx₂⟩ := hrs.surj ((κ ≫ U.ι) z)
  obtain ⟨w, hw, -⟩ := Scheme.Pullback.exists_preimage_pullback (f := κ ≫ U.ι) (g := r) z x₂ hx₂.symm
  -- near the point `w`, the map from `V` to `S₁` factors through a point with values in `Ω`
  let γ : V ⟶ S₁ := v₂ ≫ q ≫ pullback.snd p t
  have hγ : γ ≫ t = (v ≫ c₀) ≫ s := by
    have h₁ : r ≫ p = (q ≫ pullback.snd p t) ≫ t := by
      simp only [r, Category.assoc, pullback.condition]
    have h₂ : (v ≫ κ) ≫ U.ι ≫ p = v₂ ≫ r ≫ p := by rw [← Category.assoc (v ≫ κ), hv, Category.assoc]
    rw [Category.assoc v c₀ s, ← h, ← Category.assoc v κ, h₂, h₁]
    simp only [γ, Category.assoc]
  let E := pullback t s
  let l : V ⟶ E := pullback.lift γ (v ≫ c₀) hγ
  obtain ⟨s₀, hs₀, hs₀w⟩ := Scheme.exists_fac_of_etale_of_isSepClosed (pullback.snd t s) (𝟙 (Spec (.of Ω))) (l w)
    (Subsingleton.elim (α := ↥(Spec (.of Ω))) _ _)
  have hs₀e : Etale s₀ := by
    have h₁ : Etale (s₀ ≫ pullback.snd t s) := by rw [hs₀]; infer_instance
    exact Etale.of_comp s₀ (pullback.snd t s)
  let V₁ := pullback l s₀
  let v₁ : V₁ ⟶ V := pullback.fst l s₀
  obtain ⟨w₁, hw₁, -⟩ := Scheme.Pullback.exists_preimage_pullback (f := l) (g := s₀) w (closedPoint Ω)
    (hs₀w.symm.trans (congrArg s₀ (Subsingleton.elim (α := ↥(Spec (.of Ω))) _ _)))
  have hfac : v₁ ≫ γ = pullback.snd l s₀ ≫ s₀ ≫ pullback.fst t s := by
    have h₁ : l ≫ pullback.fst t s = γ := pullback.lift_fst _ _ _
    rw [← h₁, ← Category.assoc, pullback.condition, Category.assoc]
  -- the sheaf on `V₁`
  let m : V ⟶ pullback U.ι r := pullback.lift (v ≫ κ) v₂ hv
  have hm₁ : m ≫ pullback.fst U.ι r = v ≫ κ := pullback.lift_fst _ _ _
  have hm₂ : m ≫ pullback.snd U.ι r = v₂ := pullback.lift_snd _ _ _
  have hF₁ := isSheaf_restrictGroup hF (pullback.fst U.ι r)
  obtain ⟨i₁⟩ := nonempty_groupSheaf_iso hG hF₁ HΦ
  let A := groupSheaf hF
  have e₁ : (v₁ ≫ m) ≫ pullback.fst U.ι r = (v₁ ≫ v) ≫ κ := by rw [Category.assoc, hm₁, Category.assoc]
  have e₂ : (v₁ ≫ m) ≫ pullback.snd U.ι r ≫ q ≫ pullback.snd p t = pullback.snd l s₀ ≫ s₀ ≫ pullback.fst t s := by
    rw [← hfac, Category.assoc, reassoc_of% hm₂]
  let i₂ : (etalePullback (pullback.snd l s₀ ≫ s₀ ≫ pullback.fst t s)).obj (groupSheaf hG) ≅
      (etalePullback (v₁ ≫ v)).obj ((etalePullback κ).obj A) :=
    eqToIso (by rw [← e₂]) ≪≫ ((Scheme.etalePullbackComp (v₁ ≫ m) (pullback.snd U.ι r ≫ q ≫ pullback.snd p t)).app (groupSheaf hG)).symm ≪≫
      (etalePullback (v₁ ≫ m)).mapIso (i₁ ≪≫ ((Scheme.etalePullbackIsoRestrict (pullback.fst U.ι r)).app A).symm) ≪≫
        etalePullbackSquareIso e₁ A
  obtain ⟨W, e, he, w₂, hw₂, C, hC, ⟨i₃⟩⟩ :=
    (isLocallyConstantFiniteSheaf_of_factor hGc (pullback.snd l s₀) (s₀ ≫ pullback.fst t s)).of_iso i₂ w₁
  refine ⟨W, e ≫ v₁ ≫ v, inferInstance, w₂, Subsingleton.elim (α := ↥(Spec (.of K))) _ _, C, hC, ⟨?_⟩⟩
  exact ((Scheme.etalePullbackComp e (v₁ ≫ v)).app ((etalePullback κ).obj A)).symm ≪≫ i₃

/-- XIII 2.3 b): for a sheaf of groups which comes locally from a constructible group on `S`, the condition on the ranks stays true on a scheme
weakly étale over a change of base of `X`. -/
theorem IsPrimeToResidueChars.of_weaklyEtale_fromBase (hY : IsNormalCrossingsSupport p Y)
    (hloc : IsLocallyInverseImageOfConstructibleGroup p U F)
    (hprime : IsPrimeToResidueChars p Y U (groupSheaf hF)) {S' X₁ X₂ : Scheme.{u}} {g : X₁ ⟶ X} {p₁ : X₁ ⟶ S'} {t : S' ⟶ S}
    (hsq : IsPullback g p₁ p t) (e : X₂ ⟶ X₁) [WeaklyEtale e] {p₂ : X₂ ⟶ S'} (hp₂ : e ≫ p₁ = p₂) {Y₂ : Set X₂}
    (hY₂ : Y₂ = (e ≫ g) ⁻¹' Y) {U₂ : X₂.Opens} (c : (U₂ : Scheme.{u}) ⟶ U) (hc : c ≫ U.ι = U₂.ι ≫ e ≫ g) :
    IsPrimeToResidueChars p₂ Y₂ U₂ ((etalePullback c).obj (groupSheaf hF)) := by
  subst hp₂
  have w : (e ≫ g) ≫ p = (e ≫ p₁) ≫ t := by rw [Category.assoc, hsq.w, Category.assoc]
  intro Ω _ _ s y' hy' K' _ _ _ κ' hκ' L' _ _ _ ⟨i'⟩
  have := flat_changeOfBaseFibreMap hsq e w s
  let m := changeOfBaseFibreMap (p' := e ≫ p₁) (e ≫ g) t w s
  have hm : m ≫ pullback.fst p (s ≫ t) = pullback.fst (e ≫ p₁) s ≫ e ≫ g := pullback.lift_fst _ _ _
  have hmax := isMaximalPointOf_preimage_of_flat m hm hY₂ hy'
  have hdom := (normalCrossingsLocalRingStatement p Y hY Ω (s ≫ t) (m y') hmax.1 hmax.2).choose
  obtain ⟨κ, a, hκ, ha⟩ := exists_generic_comp m hm c hc (FractionRing ((pullback p (s ≫ t)).presheaf.stalk (m y'))) K' κ' hκ'
  have hlc := isLocallyConstantFiniteSheaf_point_fromBase hF hloc κ (Spec.map (CommRingCat.ofHom (algebraMap
    ((pullback p (s ≫ t)).presheaf.stalk (m y')) _)) ≫ (pullback p (s ≫ t)).fromSpecStalk (m y') ≫ pullback.snd p (s ≫ t)) (s ≫ t) (by
      rw [reassoc_of% hκ, pullback.condition]
      simp only [Category.assoc])
  obtain ⟨L, _, _, _, hL, hLL'⟩ := exists_etaleSpec_finrank_eq a hlc (etalePullbackSquareIso ha.symm (groupSheaf hF)) L' i'
  rw [← hLL']
  exact hprime Ω (s ≫ t) (m y') hmax _ κ hκ L hL

end Generic

section Near

variable {X S : Scheme.{u}} {p : X ⟶ S} {S₁ : Scheme.{u}} {t : S₁ ⟶ S} [Etale t] {q : X ⟶ S₁} (hq : q ≫ t = p) {Ω : Type u} [Field Ω]
  [IsAlgClosed Ω] (ξ : Spec (.of Ω) ⟶ X) {ι : Type} [Finite ι] {f : ι → Γ(X, ⊤)} (hf : IsStrictNormalCrossings p f) {U : Scheme.{u}}
  {i : U ⟶ X} [IsOpenImmersion i] (hi : Set.range i = (⨅ j, X.basicOpen (f j) : X.Opens))
  {G : S₁.Etaleᵒᵖ ⥤ GrpCat.{u}} (hG : Presieve.IsSheaf S₁.smallEtaleTopology (G ⋙ forget GrpCat)) (hGc : IsConstructibleSheaf (groupSheaf hG))
  {F : U.Etaleᵒᵖ ⥤ GrpCat.{u}} (hF : Presieve.IsSheaf U.smallEtaleTopology (F ⋙ forget GrpCat))
  {Φ : SectionMap (i ≫ q) (G ⋙ forget GrpCat) (F ⋙ forget GrpCat)} (HΦ : Φ.IsInverseImage) (hΦ : Φ.IsGroupMap)

include hq hf hG hGc HΦ hΦ in
/-- A sheaf of groups which comes from a constructible group on a scheme étale over `S` is tame near each point. -/
theorem isTameNear_group_fromBase : IsTameNear ξ p hi (groupSheaf hF) := by
  by_cases hξ : ξ.imagePoint ∈ ⋃ j, X.zeroLocus {f j}
  swap
  · -- off the divisor there is nothing to prove
    intro Ω' _ _ s y hy
    exfalso
    have h₁ := hy.1
    let z := pullback.fst (ξ.fromSpecStrictLocalization ≫ p) s y
    have h₂ : ξ.fromSpecStrictLocalization z ∈ ⋃ j, X.zeroLocus {f j} := h₁
    have hU : ξ.imagePoint ∈ (⨅ j, X.basicOpen (f j) : X.Opens) := by
      rw [← SetLike.mem_coe, Opens.coe_iInf, Set.mem_iInter]
      intro j
      have hj : ξ.imagePoint ∉ X.zeroLocus {f j} := fun h ↦ hξ (Set.mem_iUnion.2 ⟨j, h⟩)
      rw [Scheme.zeroLocus_singleton] at hj
      exact not_not.1 hj
    have h₃ := fromSpecStrictLocalization_mem_opens ξ hU z
    rw [← SetLike.mem_coe, Opens.coe_iInf, Set.mem_iInter] at h₃
    obtain ⟨j, hj⟩ := Set.mem_iUnion.1 h₂
    rw [Scheme.zeroLocus_singleton] at hj
    exact hj (h₃ j)
  let c := complementToOpen ξ hi
  have hF₁ := Scheme.isSheaf_etalePullbackGroup c hF
  have h1 (j : {j | ξ.imagePoint ∈ X.zeroLocus {f j}}) : IsUnit ((1 : ℕ) : ξ.strictLocalization) := by
    rw [Nat.cast_one]
    exact isUnit_one
  let N := kummerEtale ξ f (fun _ ↦ 1) h1
  let R : Torsor (complementOpens ξ f : Scheme.{u}).smallEtaleTopology (Scheme.etalePullbackGroup c hF) := Torsor.trivial _ _ hF₁
  have hcq : c ≫ i ≫ q = (complementOpens ξ f).ι ≫ ξ.fromSpecStrictLocalization ≫ q := complementToOpen_comp_comp hi ξ q
  have key : IsTamelyRamifiedSheaf (ξ.fromSpecStrictLocalization ≫ p) (ξ.fromSpecStrictLocalization ⁻¹' ⋃ j, X.zeroLocus {f j})
      (complementOpens ξ f) R.toSheaf := by
    refine isTamelyRamifiedSheaf_of_nonempty (fun Ω' _ _ s y hy ↦ exists_isDiscreteValuationRing_strictLocalization ξ hf Ω' s y hy)
      (q := c ≫ i ≫ q) (fun K _ κ Ω' _ _ s c₀ h ↦ ?_) hG
      (fun Ω' _ _ s' ↦ isLocallyConstantFiniteSheaf_etalePullback_of_isConstructibleSheaf hGc Ω' s') hF₁
      (HΦ.comp (SectionMap.isInverseImage_unitGroup (m := c) hF) _ rfl) (hΦ.comp (SectionMap.isGroupMap_unitGroup (m := c) hF) _ rfl)
      (N := N) (surjective_kummerRestrict ξ fun _ ↦ Nat.one_pos) (isTamelyRamifiedSheaf_kummerEtale ξ hf hξ _)
      (show R.obj.obj (op N) from (1 : (Scheme.etalePullbackGroup c hF).obj (op N)))
    obtain ⟨s', hs'⟩ := exists_factor_point_of_weaklyEtale t (κ ≫ c ≫ i ≫ q) c₀ s (by
      rw [← h, hcq]
      simp only [Category.assoc, hq])
    exact ⟨c₀, s', hs'⟩
  exact key

end Near

section Main

variable {X S : Scheme.{u}} {p : X ⟶ S} {Y : Set X} {U : X.Opens} (hU : (U : Set X) = Yᶜ) (hY : IsNormalCrossingsSupport p Y)
  {F : (U : Scheme.{u}).Etaleᵒᵖ ⥤ GrpCat.{u}} (hF : Presieve.IsSheaf (U : Scheme.{u}).smallEtaleTopology (F ⋙ forget GrpCat))
  (hloc : IsLocallyInverseImageOfConstructibleGroup p U F) (hprime : IsPrimeToResidueChars p Y U (groupSheaf hF))

include hU hY hloc hprime in
/-- XIII 2.4 1), case a), for a group prime to the residue characteristics: the sheaves `Hom(P, Q)` are cohomologically proper in dimension
`≤ 0`. -/
theorem isCohomologicallyProperLEZero_homSheaf_fromBase_of_isPrimeToResidueChars {X₁ U₁ : Scheme.{u}} (e : X₁ ⟶ X) [Etale e]
    (e' : U₁ ⟶ U) [Etale e'] (f₁ : U₁ ⟶ X₁) (hsq : IsPullback e' f₁ U.ι e)
    (P Q : Torsor U₁.smallEtaleTopology (restrictGroup F e')) :
    IsCohomologicallyProperLEZero (e ≫ p) f₁ (Torsor.homSheaf P Q) := by
  have hf₁ : IsOpenImmersion f₁ := MorphismProperty.of_isPullback hsq inferInstance
  have hG₁ := isSheaf_restrictGroup hF e'
  refine isCohomologicallyProperLEZero_homSheaf_of_isTameNear hF hU hY hloc e e' f₁ hsq P Q fun R _ W a _ S₁ t _ q hqt ι _ f hf hYW hi G hG
    hGc Φ HΦ hΦ Ω _ _ ξ ↦ ?_
  let u := pullback.fst f₁ a
  have hF₂ := Scheme.isSheaf_etalePullbackGroup u hG₁
  have ht : IsTameNear ξ (a ≫ e ≫ p) hi (groupSheaf hF₂) := isTameNear_group_fromBase hqt ξ hf hi hG hGc hF₂ HΦ hΦ
  let c := complementToOpen ξ hi ≫ u ≫ e'
  have hc : c ≫ U.ι = (complementOpens ξ f).ι ≫ (ξ.fromSpecStrictLocalization ≫ a ≫ e) ≫ 𝟙 X := by
    have h₁ := complementToOpen_comp ξ hi
    have h₂ : u ≫ f₁ = pullback.snd f₁ a ≫ a := pullback.condition
    calc c ≫ U.ι = complementToOpen ξ hi ≫ u ≫ e' ≫ U.ι := by simp only [c, Category.assoc]
      _ = complementToOpen ξ hi ≫ (u ≫ f₁) ≫ e := by simp only [Category.assoc, hsq.w]
      _ = (complementToOpen ξ hi ≫ pullback.snd f₁ a) ≫ a ≫ e := by simp only [h₂, Category.assoc]
      _ = _ := by rw [h₁]; simp only [Category.assoc, Category.comp_id]
  have hid : IsPullback (𝟙 X) p p (𝟙 S) := IsPullback.of_horiz_isIso ⟨by simp⟩
  have hp := IsPrimeToResidueChars.of_weaklyEtale_fromBase hF hY hloc hprime hid (ξ.fromSpecStrictLocalization ≫ a ≫ e)
    (p₂ := ξ.fromSpecStrictLocalization ≫ a ≫ e ≫ p) (by simp only [Category.assoc])
    (Y₂ := ξ.fromSpecStrictLocalization ⁻¹' ⋃ j, W.zeroLocus {f j}) (by
      rw [← hYW, Category.comp_id]
      rfl) (U₂ := complementOpens ξ f) c hc
  let i₃ : (etalePullback c).obj (groupSheaf hF) ≅ (etalePullback (complementToOpen ξ hi)).obj (groupSheaf hF₂) :=
    ((Scheme.etalePullbackComp (complementToOpen ξ hi) (u ≫ e')).app _).symm ≪≫
      (etalePullback (complementToOpen ξ hi)).mapIso (((Scheme.etalePullbackComp u e').app _).symm ≪≫
        (etalePullback u).mapIso ((Scheme.etalePullbackIsoRestrict e').app (groupSheaf hF)))
  have key : IsTameNear ξ (a ≫ e ≫ p) hi (etalePullbackTorsor u hG₁ R).toSheaf :=
    isTameNear_torsor ξ hf hi hF₂ ht (hp.of_iso i₃) (etalePullbackTorsor u hG₁ R)
  exact IsTameNear.of_comp_etale hf hi hqt key

include hU hY hloc hprime in
/-- XIII 2.4 1), case a), surjectivity of `a₁`, for a group prime to the residue characteristics. -/
theorem isSurjectiveBaseChangeR1_fromBase : IsSurjectiveBaseChangeR1 p U.ι hF := by
  intro S' X' U' t p' g h i' hX hU' X₁ U₁ e₁ _ e'₁ _ f₁ hsq P' y'
  have hi' : IsOpenImmersion i' := MorphismProperty.of_isPullback hU' inferInstance
  have hf₁ : IsOpenImmersion f₁ := MorphismProperty.of_isPullback hsq inferInstance
  have hrange (z : X₁) : z ∈ Set.range f₁ ↔ g (e₁ z) ∈ U := by
    constructor
    · rintro ⟨y, rfl⟩
      have h₁ : g (e₁ (f₁ y)) = U.ι (h (e'₁ y)) := by
        have h₂ : e₁ (f₁ y) = i' (e'₁ y) := by rw [← Scheme.Hom.comp_apply, ← hsq.w, Scheme.Hom.comp_apply]
        rw [h₂, ← Scheme.Hom.comp_apply, ← hU'.w, Scheme.Hom.comp_apply]
      rw [h₁]
      exact (h (e'₁ y)).2
    · intro hz
      obtain ⟨y, -, hy⟩ := Scheme.exists_preimage_of_isPullback hU' ⟨g (e₁ z), hz⟩ (e₁ z) rfl
      obtain ⟨y₁, -, hy₁⟩ := Scheme.exists_preimage_of_isPullback hsq y z hy
      exact ⟨y₁, hy₁⟩
  by_cases hy : g (e₁ y') ∈ Y
  swap
  · -- off the divisor
    have hyU : g (e₁ y') ∈ U := by
      rw [← SetLike.mem_coe, hU]
      exact hy
    obtain ⟨z, hz⟩ := (hrange y').mpr hyU
    obtain ⟨V, c, v, ⟨σ⟩, hv⟩ := (Scheme.mem_smallEtaleTopology_iff _ _).1 (P'.nonemptySieve_mem (Scheme.Etale.top U₁)) z
    let Vs : Scheme.{u} := V.left
    let vh : Vs ⟶ U₁ := V.hom
    have hV : Etale vh := V.prop
    have hVe : Scheme.Etale.mk vh ≅ V := MorphismProperty.Over.isoMk (Iso.refl _) (by simp [vh])
    have hVz : vh v = z := by
      have h₁ : c.left = vh := (Category.comp_id _).symm.trans (MorphismProperty.Over.w c)
      exact congr($h₁.symm v).trans hv
    have hb : (vh ≫ e'₁ ≫ h) ≫ U.ι = (vh ≫ f₁) ≫ e₁ ≫ g := by
      simp only [Category.assoc, hU'.w, reassoc_of% hsq.w]
    have hk₁ : IsPullback (𝟙 (U : Scheme.{u})) (𝟙 _) U.ι U.ι := IsKernelPair.id_of_mono U.ι
    have hk₂ : IsPullback vh (𝟙 Vs) f₁ (vh ≫ f₁) := by
      have h₁ : IsPullback vh (𝟙 Vs) (𝟙 U₁) vh := IsPullback.of_vert_isIso ⟨by simp⟩
      have h₂ := h₁.paste_horiz (IsKernelPair.id_of_mono f₁)
      have h₃ : vh ≫ 𝟙 U₁ = vh := Category.comp_id vh
      rwa [h₃] at h₂
    refine ⟨U, U, U.ι, inferInstance, 𝟙 _, inferInstance, 𝟙 _, hk₁, Torsor.trivial _ _ (isSheaf_restrictGroup hF (𝟙 _)), Vs, Vs,
      vh ≫ f₁, inferInstance, vh ≫ e'₁ ≫ h, hb, vh, hV, 𝟙 _, hk₂, vh ≫ e'₁ ≫ h,
      (Category.comp_id _).trans (Category.id_comp _).symm, Category.comp_id _, ⟨v, ?_⟩,
      ⟨torsorInverseImageMapTrivial hF _ (P'.obj.map hVe.hom.op σ)⟩⟩
    exact (Scheme.Hom.comp_apply vh f₁ v).trans ((congrArg f₁ hVz).trans hz)
  · -- near the divisor: a chart
    obtain ⟨W, S₁, eW, heW, t₁, ht₁, q, w₀, ι, _, f, G, hG, Φ₀, hw₀, hqt, hf, hYW, hGc, HΦ₀, hΦ₀⟩ :=
      exists_chart_fromBase hY hloc (g (e₁ y'))
    let W₁ := pullback eW (e₁ ≫ g)
    let gW : W₁ ⟶ W := pullback.fst eW (e₁ ≫ g)
    let aW : W₁ ⟶ X₁ := pullback.snd eW (e₁ ≫ g)
    have hgW : gW ≫ eW = aW ≫ e₁ ≫ g := pullback.condition
    obtain ⟨w₁, -, hw₁⟩ := Scheme.Pullback.exists_preimage_pullback (f := eW) (g := e₁ ≫ g) w₀ y'
      (hw₀.trans (Scheme.Hom.comp_apply _ _ _).symm)
    -- the divisor on `W₁`
    have hf' : IsStrictNormalCrossings (aW ≫ e₁ ≫ p') (pullbackFunctions gW f) := by
      let W₂ := pullback eW g
      let n : W₁ ⟶ W₂ := pullback.lift gW (aW ≫ e₁) (by rw [hgW, Category.assoc])
      have hn₁ : n ≫ pullback.fst eW g = gW := pullback.lift_fst _ _ _
      have hn₂ : n ≫ pullback.snd eW g = aW ≫ e₁ := pullback.lift_snd _ _ _
      have hn : IsPullback n aW (pullback.snd eW g) e₁ := by
        refine IsPullback.of_right (h₁₂ := pullback.fst eW g) (h₂₂ := g) (v₁₃ := eW) ?_ hn₂ (IsPullback.of_hasPullback eW g).flip.flip
        rw [hn₁]
        exact IsPullback.of_hasPullback eW (e₁ ≫ g)
      have hnet : Etale n := MorphismProperty.of_isPullback hn.flip inferInstance
      have hsq₂ : IsPullback (pullback.fst eW g) (pullback.snd eW g ≫ p') (eW ≫ p) t :=
        (IsPullback.of_hasPullback eW g).paste_vert hX
      have h₁ := (hf.of_isPullback hsq₂).comp_etale n
      rw [reassoc_of% hn₂] at h₁
      have h₂ : (fun j ↦ n.appTop ((pullback.fst eW g).appTop (f j))) = pullbackFunctions gW f := by
        funext j
        change (((pullback.fst eW g).appTop ≫ n.appTop) (f j)) = gW.appTop (f j)
        rw [← Scheme.Hom.comp_appTop, hn₁]
      rwa [h₂] at h₁
    have hYW₁ : (gW ≫ eW) ⁻¹' Y = ⋃ j, W₁.zeroLocus {pullbackFunctions gW f j} := by
      ext z
      have h₁ : z ∈ (gW ≫ eW) ⁻¹' Y ↔ gW z ∈ eW ⁻¹' Y := by
        rw [Set.mem_preimage, Scheme.Hom.comp_apply]
        rfl
      rw [h₁, hYW, Set.mem_iUnion, Set.mem_iUnion]
      exact exists_congr fun j ↦ (mem_zeroLocus_appTop_iff (f j) z).symm
    -- the point
    let ξ' := geometricPointAt W₁ w₁
    have hξ' : ξ'.imagePoint = w₁ := imagePoint_geometricPointAt w₁
    have hξ : (ξ' ≫ gW).imagePoint ∈ ⋃ j, W.zeroLocus {f j} := by
      rw [← hYW, Scheme.Hom.imagePoint_comp, hξ']
      have h₁ : eW (gW w₁) = g (e₁ y') := by
        rw [← Scheme.Hom.comp_apply, hgW, Scheme.Hom.comp_apply, hw₁, Scheme.Hom.comp_apply]
      change eW (gW w₁) ∈ Y
      rw [h₁]
      exact hy
    -- the open subsets
    let u := pullback.fst U.ι eW
    let i := pullback.snd U.ι eW
    let u' := pullback.fst f₁ aW
    let i'W := pullback.snd f₁ aW
    have hi : Set.range i = (⨅ j, W.basicOpen (f j) : W.Opens) := range_eq_iInf_basicOpen hU eW hYW i fun z ↦ by
      rw [Scheme.Pullback.range_snd, Scheme.Opens.range_ι]
      rfl
    have hi'W : Set.range i'W = (⨅ j, W₁.basicOpen (pullbackFunctions gW f j) : W₁.Opens) :=
      range_eq_iInf_basicOpen hU (gW ≫ eW) hYW₁ i'W fun z ↦ by
        rw [Scheme.Pullback.range_snd, Set.mem_preimage, hrange, hgW, Scheme.Hom.comp_apply, Scheme.Hom.comp_apply]
    let hW : pullback f₁ aW ⟶ pullback U.ι eW := pullback.lift (u' ≫ e'₁ ≫ h) (i'W ≫ gW) (by
      have h₁ : u' ≫ f₁ = i'W ≫ aW := pullback.condition
      simp only [Category.assoc, hU'.w, hgW, reassoc_of% hsq.w, reassoc_of% h₁])
    have hWu : hW ≫ u = u' ≫ e'₁ ≫ h := pullback.lift_fst _ _ _
    have hWi : hW ≫ i = i'W ≫ gW := pullback.lift_snd _ _ _
    have hui : u ≫ U.ι = i ≫ eW := pullback.condition
    have hu'i : u' ≫ f₁ = i'W ≫ aW := pullback.condition
    -- the groups
    have hF₁ := isSheaf_restrictGroup hF u
    have hF' := isSheaf_restrictGroup (isSheaf_restrictGroup (Scheme.isSheaf_etalePullbackGroup h hF) e'₁) u'
    let Φ := (unitGroupOn hF h e'₁).restrict u u' hW hWu
    have H : Φ.IsInverseImage := (isInverseImage_unitGroupOn hF e'₁).restrict u u' hW hWu
    have hΦ : SectionMap.IsGroupMap (G := restrictGroup F u)
        (G' := restrictGroup (restrictGroup (Scheme.etalePullbackGroup h hF) e'₁) u') Φ :=
      (isGroupMap_unitGroupOn hF e'₁).restrict u u' hW hWu
    -- the schemes over `S₁`
    let S₁' := pullback t₁ t
    let t₁' : S₁' ⟶ S' := pullback.snd t₁ t
    let p'₁ : W₁ ⟶ S₁' := pullback.lift (gW ≫ q) (aW ≫ e₁ ≫ p') (by
      simp only [Category.assoc, hqt, reassoc_of% hgW, hX.w])
    have hp'₁ : p'₁ ≫ t₁' = aW ≫ e₁ ≫ p' := pullback.lift_snd _ _ _
    have wS : gW ≫ q = p'₁ ≫ pullback.fst t₁ t := (pullback.lift_fst _ _ _).symm
    have hf₁ : IsStrictNormalCrossings q f := IsStrictNormalCrossings.of_comp_etale t₁ (by rwa [hqt])
    have hf'₁ : IsStrictNormalCrossings p'₁ (pullbackFunctions gW f) := IsStrictNormalCrossings.of_comp_etale t₁' (by rwa [hp'₁])
    -- the torsor is tame near the point, so it comes from `U`
    have hGc' := isConstructibleSheaf_etalePullback ((ξ' ≫ gW) ≫ q).fromSpecStrictLocalization hGc
    have hcomp : hW ≫ i ≫ q = i'W ≫ gW ≫ q := by rw [reassoc_of% hWi]
    let Φ' := SectionMap.unitGroup (pullback.fst t₁ t) hG
    have hG' := Scheme.isSheaf_etalePullbackGroup (pullback.fst t₁ t) hG
    have hGc₁ : IsConstructibleSheaf (groupSheaf hG') := isConstructibleSheaf_etalePullback (pullback.fst t₁ t) hGc
    have wS' : (i'W ≫ p'₁) ≫ pullback.fst t₁ t = hW ≫ i ≫ q := by rw [hcomp, wS, Category.assoc]
    obtain ⟨Φ'', HΦ'', hΦ'', -⟩ := exists_sectionMap_comp_eq hG hG' hF' (SectionMap.isInverseImage_unitGroup (m := pullback.fst t₁ t) hG)
      (SectionMap.isGroupMap_unitGroup (m := pullback.fst t₁ t) hG) (hW ≫ i ≫ q) wS' (HΦ₀.comp H _ rfl) (hΦ₀.comp hΦ _ rfl)
    have ht' : IsTameNear ξ' (aW ≫ e₁ ≫ p') hi'W (groupSheaf hF') := isTameNear_group_fromBase hp'₁ ξ' hf' hi'W hG' hGc₁ hF' HΦ'' hΦ''
    -- the condition on the ranks
    let c := complementToOpen ξ' hi'W ≫ u' ≫ e'₁ ≫ h
    have hc : c ≫ U.ι = (complementOpens ξ' (pullbackFunctions gW f)).ι ≫ (ξ'.fromSpecStrictLocalization ≫ aW ≫ e₁) ≫ g := by
      have h₁ := complementToOpen_comp ξ' hi'W
      calc c ≫ U.ι = complementToOpen ξ' hi'W ≫ u' ≫ e'₁ ≫ h ≫ U.ι := by simp only [c, Category.assoc]
        _ = complementToOpen ξ' hi'W ≫ (u' ≫ f₁) ≫ e₁ ≫ g := by simp only [Category.assoc, hU'.w, reassoc_of% hsq.w]
        _ = (complementToOpen ξ' hi'W ≫ i'W) ≫ aW ≫ e₁ ≫ g := by simp only [hu'i, Category.assoc]
        _ = _ := by rw [h₁]; simp only [Category.assoc]
    have hp' := IsPrimeToResidueChars.of_weaklyEtale_fromBase hF hY hloc hprime hX (ξ'.fromSpecStrictLocalization ≫ aW ≫ e₁)
      (p₂ := ξ'.fromSpecStrictLocalization ≫ aW ≫ e₁ ≫ p') (by simp only [Category.assoc])
      (Y₂ := ξ'.fromSpecStrictLocalization ⁻¹' ⋃ j, W₁.zeroLocus {pullbackFunctions gW f j}) (by
        rw [← hYW₁, hgW]
        rfl) (U₂ := complementOpens ξ' (pullbackFunctions gW f)) c hc
    obtain ⟨i₂⟩ := nonempty_groupSheaf_iso hF₁ hF' H
    let i₁ : (etalePullback u).obj (groupSheaf hF) ≅ groupSheaf hF₁ := (Scheme.etalePullbackIsoRestrict u).app (groupSheaf hF)
    let i₃ : (etalePullback c).obj (groupSheaf hF) ≅ (etalePullback (complementToOpen ξ' hi'W)).obj (groupSheaf hF') :=
      ((Scheme.etalePullbackComp (complementToOpen ξ' hi'W) (u' ≫ e'₁ ≫ h)).app _).symm ≪≫
        (etalePullback (complementToOpen ξ' hi'W)).mapIso (((eqToIso (by rw [hWu]) : (etalePullback (u' ≫ e'₁ ≫ h)).obj (groupSheaf hF) ≅
          (etalePullback (hW ≫ u)).obj (groupSheaf hF))) ≪≫ ((Scheme.etalePullbackComp hW u).app _).symm ≪≫
            (etalePullback hW).mapIso i₁ ≪≫ i₂)
    have hPt₀ : IsTameNear ξ' (aW ≫ e₁ ≫ p') hi'W (etaleRestrictTorsor u' P').toSheaf :=
      isTameNear_torsor ξ' hf' hi'W hF' ht' (hp'.of_iso i₃) _
    have hPt : IsTameNear ξ' p'₁ hi'W (etaleRestrictTorsor u' P').toSheaf := hPt₀.of_comp_etale hf' hi'W hp'₁
    obtain ⟨k, P, l, b, m, hm, Θ, hb, hmb, hbp, hΘ, hPtame⟩ := exists_torsor_near_fromBase wS ξ' hf₁ hf'₁ hξ hi hi'W hWi hG hF₁ hF' HΦ₀ hΦ₀
      H hΦ hGc' (etaleRestrictTorsor u' P') hPt
    have hke : Etale k.nbhd.hom := k.nbhd.prop
    have hle : Etale l.nbhd.hom := l.nbhd.prop
    have hw : m ≫ nbhdSnd i k ≫ u = (nbhdSnd i'W l ≫ u') ≫ e'₁ ≫ h := by
      rw [reassoc_of% hm, hWu, Category.assoc]
    have hsq₁ : IsPullback (nbhdSnd i k ≫ u) (nbhdFst i k) U.ι (k.nbhd.hom ≫ eW) :=
      (IsPullback.of_hasPullback k.nbhd.hom i).flip.paste_horiz (IsPullback.of_hasPullback U.ι eW)
    have hsq₂ : IsPullback (nbhdSnd i'W l ≫ u') (nbhdFst i'W l) f₁ (l.nbhd.hom ≫ aW) :=
      (IsPullback.of_hasPullback l.nbhd.hom i'W).flip.paste_horiz (IsPullback.of_hasPullback f₁ aW)
    refine ⟨k.nbhd.left, _, k.nbhd.hom ≫ eW, inferInstance, nbhdSnd i k ≫ u, inferInstance, nbhdFst i k, hsq₁,
      P.ofGroupHom (restrictGroupComp F u (nbhdSnd i k)).hom, l.nbhd.left, _, l.nbhd.hom ≫ aW, inferInstance, b, ?_,
      nbhdSnd i'W l ≫ u', inferInstance, nbhdFst i'W l, hsq₂, m, hmb, hw, ?_,
      nonempty_torsorInverseImageMap_of_two_steps hF hWu hm hw Θ hΘ⟩
    · rw [reassoc_of% hb, hgW, Category.assoc]
    · obtain ⟨z, hz⟩ := imagePoint_mem_range_nbhd ξ' l
      exact ⟨z, (Scheme.Hom.comp_apply l.nbhd.hom aW z).trans ((congrArg aW (hz.trans hξ')).trans hw₁)⟩


include hU hY hloc hprime in
/-- **XIII 2.4 1), last assertion, case a)**: let `Y` be the support of a divisor of `X` with normal crossings relative to `S`, `U = X - Y`, and
`F` a sheaf of groups on `U` which is, locally for the étale topology on `X` and on `S`, the inverse image of a constructible sheaf of groups on
`S`. If `F` is prime to the residue characteristics of `S` (XIII 2.3 b)), then `(F, i)` is cohomologically proper relative to `S` in dimension
`≤ 1`, for `i : U ⟶ X` the inclusion. `S` is arbitrary. As in the rest of §1, dimension `≤ 1` is the form (ii) of XIII 1.3.1. -/
theorem isCohomologicallyProperLEOneGroup_fromBase : IsCohomologicallyProperLEOneGroup p U.ι hF :=
  isCohomologicallyProperLEOneGroup_iff_homSheaf.mpr
    ⟨fun _ _ e _ e' _ f₁ hsq P Q ↦
      isCohomologicallyProperLEZero_homSheaf_fromBase_of_isPrimeToResidueChars hU hY hF hloc hprime e e' f₁ hsq P Q,
      isSurjectiveBaseChangeR1_fromBase hU hY hF hloc hprime⟩

end Main

end SGA.SGA1.ExposeXIII
