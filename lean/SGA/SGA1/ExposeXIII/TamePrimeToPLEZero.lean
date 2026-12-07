/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeXIII.TameBaseChange
import SGA.SGA1.ExposeXIII.TameNear

/-!
# SGA 1, Exposé XIII, 2.4 1): sheaves of groups in dimension `≤ 0`

Let `Y` be the support of a divisor of `X` with normal crossings relative to `S`, `U = X - Y`, and `F` a sheaf of groups on `U`, locally
constant with finite values, tamely ramified, and prime to the residue characteristics (XIII 2.3 b)).

* `IsTamelyRamifiedSheaf.of_weaklyEtale`, `IsNormalCrossingsSupport.comp_etale`: these conditions pass to schemes étale over `X`.
* `isCohomologicallyProperLEZero_homSheaf_of_isPrimeToResidueChars`: for torsors `P`, `Q` under `F`, defined over a scheme étale over
  `X`, the sheaf of sets `Hom(P, Q)` is cohomologically proper in dimension `≤ 0`.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry Opposite TopologicalSpace
open AlgebraicGeometry.Scheme (etalePullback etalePushforward etalePullbackTorsor etaleYoneda)

-- See the comment in `SGA.Foundations.Etale.Functoriality`.
set_option backward.isDefEq.respectTransparency false

namespace SGA.SGA1.ExposeXIII

open SGA.SGA1.ExposeV

section Etale

variable {X S : Scheme.{u}} {p : X ⟶ S} {Y : Set X} {U : X.Opens}

/-- The support of a divisor with normal crossings stays one on a scheme étale over `X`. -/
theorem IsNormalCrossingsSupport.comp_etale (hY : IsNormalCrossingsSupport p Y) {X₁ : Scheme.{u}} (e : X₁ ⟶ X) [Etale e] :
    IsNormalCrossingsSupport (e ≫ p) (e ⁻¹' Y) := by
  obtain ⟨α, W, w, hw, hcov, hloc⟩ := hY
  refine ⟨α, fun a ↦ pullback (w a) e, fun a ↦ pullback.snd (w a) e, fun a ↦ ?_, ?_, fun a ↦ ?_⟩
  · have := hw a
    infer_instance
  · refine Set.eq_univ_of_forall fun x ↦ ?_
    obtain ⟨a, z, hz⟩ := Set.mem_iUnion.1 (hcov ▸ Set.mem_univ (e x) :)
    obtain ⟨y, -, hy⟩ := Scheme.Pullback.exists_preimage_pullback (f := w a) (g := e) z x hz
    exact Set.mem_iUnion.2 ⟨a, y, hy⟩
  · obtain ⟨ι, _, f, hf, hYa⟩ := hloc a
    refine ⟨ι, ‹_›, fun i ↦ (pullback.fst (w a) e).appTop (f i), ?_, ?_⟩
    · have h₁ := hf.comp_etale (pullback.fst (w a) e)
      rwa [← Category.assoc, pullback.condition, Category.assoc] at h₁
    · ext z
      have hz : e (pullback.snd (w a) e z) = w a (pullback.fst (w a) e z) := by
        rw [← Scheme.Hom.comp_apply, ← pullback.condition, Scheme.Hom.comp_apply]
      have hY' : z ∈ (pullback.snd (w a) e) ⁻¹' (e ⁻¹' Y) ↔ pullback.fst (w a) e z ∈ (w a) ⁻¹' Y := by
        change e (pullback.snd (w a) e z) ∈ Y ↔ w a (pullback.fst (w a) e z) ∈ Y
        rw [hz]
      rw [hY', hYa, Set.mem_iUnion, Set.mem_iUnion]
      exact exists_congr fun i ↦ (mem_zeroLocus_appTop_iff (f i) z).symm

/-- A tame sheaf stays tame on a scheme weakly étale over `X`. -/
theorem IsTamelyRamifiedSheaf.of_weaklyEtale (hY : IsNormalCrossingsSupport p Y)
    {F : Sheaf (U : Scheme.{u}).smallEtaleTopology (Type u)} (hF : IsLocallyConstantConstructible F)
    (hFt : IsTamelyRamifiedSheaf p Y U F) {X₁ : Scheme.{u}} (e : X₁ ⟶ X) [WeaklyEtale e] {U₁ : X₁.Opens}
    (c : (U₁ : Scheme.{u}) ⟶ U) (hc : c ≫ U.ι = U₁.ι ≫ e) :
    IsTamelyRamifiedSheaf (e ≫ p) (e ⁻¹' Y) U₁ ((etalePullback c).obj F) := by
  obtain ⟨V, ⟨eV⟩⟩ := exists_fEt_iso_of_isLocallyConstantFiniteSheaf hF
  let V' := (Scheme.Etale.pullback c).obj (fEtToEtale V)
  let eV' : (etaleYoneda _).obj V' ≅ (etalePullback c).obj F :=
    (Scheme.etalePullbackYonedaIso c (fEtToEtale V)).symm ≪≫ (etalePullback c).mapIso eV
  intro Ω _ _ s
  exact (IsTamelyRamifiedSheafAt.of_weaklyEtale p e rfl c hc (fEtToEtale V) V' (IsPullback.of_hasPullback V.hom c)
    (fun y hy ↦ normalCrossingsLocalRingStatement p Y hY Ω s y hy.1 hy.2) ((hFt Ω s).of_iso eV.symm)).of_iso eV'

/-- The condition of XIII 2.3 b) on the ranks stays true on a scheme weakly étale over a change of base of `X`. -/
theorem IsPrimeToResidueChars.of_weaklyEtale (hY : IsNormalCrossingsSupport p Y)
    {F : Sheaf (U : Scheme.{u}).smallEtaleTopology (Type u)} (hF : IsLocallyConstantConstructible F)
    (hprime : IsPrimeToResidueChars p Y U F) {S' X₁ X₂ : Scheme.{u}} {g : X₁ ⟶ X} {p₁ : X₁ ⟶ S'} {t : S' ⟶ S}
    (hsq : IsPullback g p₁ p t) (e : X₂ ⟶ X₁) [WeaklyEtale e] {p₂ : X₂ ⟶ S'} (hp₂ : e ≫ p₁ = p₂) {Y₂ : Set X₂}
    (hY₂ : Y₂ = (e ≫ g) ⁻¹' Y) {U₂ : X₂.Opens} (c : (U₂ : Scheme.{u}) ⟶ U) (hc : c ≫ U.ι = U₂.ι ≫ e ≫ g) :
    IsPrimeToResidueChars p₂ Y₂ U₂ ((etalePullback c).obj F) := by
  subst hp₂
  have w : (e ≫ g) ≫ p = (e ≫ p₁) ≫ t := by rw [Category.assoc, hsq.w, Category.assoc]
  exact IsPrimeToResidueChars.of_flat
    (fun Ω _ _ s y hy ↦ (normalCrossingsLocalRingStatement p Y hY Ω s y hy.1 hy.2).choose) hF hprime w
    (fun Ω _ _ s ↦ flat_changeOfBaseFibreMap hsq e w s) hY₂ c hc

end Etale

section Iso

/-- The direct image along an isomorphism is the inverse image along the inverse. -/
noncomputable def pushforwardIsoPullbackInv {T T' : Scheme.{u}} (j : T' ≅ T) (A : Sheaf T'.smallEtaleTopology (Type u)) :
    (etalePullback j.inv).obj A ≅ (etalePushforward j.hom).obj A :=
  (Scheme.etalePullbackIsoRestrict j.inv).app A ≪≫ ObjectProperty.isoMk _ (NatIso.ofComponents (fun W ↦ A.obj.mapIso
    (show (Scheme.Etale.pullback j.hom).obj W.unop ≅ (Scheme.Etale.map j.inv).obj W.unop from
      MorphismProperty.Over.isoMk
        { hom := pullback.fst W.unop.hom j.hom
          inv := pullback.lift (𝟙 _) (W.unop.hom ≫ j.inv) (by rw [Category.id_comp, Category.assoc, Iso.inv_hom_id]; exact
            (Category.comp_id _).symm)
          hom_inv_id := by
            refine pullback.hom_ext ?_ ?_
            · rw [Category.assoc, pullback.lift_fst, Category.comp_id, Category.id_comp]
            · rw [Category.assoc, pullback.lift_snd, pullback.condition_assoc, Iso.hom_inv_id, Category.comp_id, Category.id_comp]
          inv_hom_id := pullback.lift_fst _ _ _ }
        (by
          change pullback.fst W.unop.hom j.hom ≫ W.unop.hom ≫ j.inv = pullback.snd W.unop.hom j.hom
          rw [pullback.condition_assoc, Iso.hom_inv_id, Category.comp_id])).op) fun {V W} f ↦ by
    change A.obj.map _ ≫ A.obj.map _ = A.obj.map _ ≫ A.obj.map _
    rw [← A.obj.map_comp, ← A.obj.map_comp]
    refine congrArg A.obj.map (Quiver.Hom.unop_inj (MorphismProperty.Over.Hom.ext ?_))
    exact (Scheme.Etale.pullback_map_left_fst j.hom f.unop).symm)

/-- A property of sheaves which holds for an open immersion `V.ι` holds for a map which is `V.ι` up to an isomorphism. -/
lemma IsCohomologicallyProperLEZero.of_iso_comp {S X Z Z' : Scheme.{u}} {s : X ⟶ S} (j : Z' ≅ Z) (i : Z ⟶ X) {i' : Z' ⟶ X}
    (hj : j.hom ≫ i = i') {A : Sheaf Z'.smallEtaleTopology (Type u)}
    (h : IsCohomologicallyProperLEZero s i ((etalePullback j.inv).obj A)) : IsCohomologicallyProperLEZero s i' A := by
  subst hj
  exact isCohomologicallyProperLEZero_pushforward_iff_of_isIntegralHom.mp (h.of_iso (pushforwardIsoPullbackInv j A))

end Iso

section Group

variable {X S : Scheme.{u}} {p : X ⟶ S} {Y : Set X} {U : X.Opens} (hU : (U : Set X) = Yᶜ) (hY : IsNormalCrossingsSupport p Y)
  {F : (U : Scheme.{u}).Etaleᵒᵖ ⥤ GrpCat.{u}} (hF : Presieve.IsSheaf (U : Scheme.{u}).smallEtaleTopology (F ⋙ forget GrpCat))
  (hfin : IsLocallyConstantConstructible (groupSheaf hF)) (htame : IsTamelyRamifiedSheaf p Y U (groupSheaf hF))
  (hprime : IsPrimeToResidueChars p Y U (groupSheaf hF))

include hU hY hfin htame hprime in
/-- XIII 2.4 1), dimension `≤ 0`: if `F` is locally constant with finite values, tamely ramified and prime to the residue
characteristics, the sheaves `Hom(P, Q)`, for torsors `P`, `Q` under `F` over a scheme étale over `X`, are cohomologically proper in
dimension `≤ 0`. -/
theorem isCohomologicallyProperLEZero_homSheaf_of_isPrimeToResidueChars {X₁ U₁ : Scheme.{u}} (e : X₁ ⟶ X) [Etale e]
    (e' : U₁ ⟶ U) [Etale e'] (f₁ : U₁ ⟶ X₁) (hsq : IsPullback e' f₁ U.ι e)
    (P Q : Torsor U₁.smallEtaleTopology (restrictGroup F e')) :
    IsCohomologicallyProperLEZero (e ≫ p) f₁ (Torsor.homSheaf P Q) := by
  have hf₁ : IsOpenImmersion f₁ := MorphismProperty.of_isPullback hsq inferInstance
  let V₁ : X₁.Opens := e ⁻¹ᵁ U
  have hr : Set.range f₁ = Set.range V₁.ι := by
    rw [Scheme.Opens.range_ι]
    ext z
    constructor
    · rintro ⟨y, rfl⟩
      have h₁ : e (f₁ y) = U.ι (e' y) := by rw [← Scheme.Hom.comp_apply, ← hsq.w, Scheme.Hom.comp_apply]
      change e (f₁ y) ∈ U
      rw [h₁]
      exact (e' y).2
    · intro hz
      obtain ⟨y, -, hy⟩ := Scheme.exists_preimage_of_isPullback hsq ⟨e z, hz⟩ z rfl
      exact ⟨y, hy⟩
  let j : U₁ ≅ (V₁ : Scheme.{u}) := IsOpenImmersion.isoOfRangeEq f₁ V₁.ι hr
  have hj : j.hom ≫ V₁.ι = f₁ := IsOpenImmersion.isoOfRangeEq_hom_fac _ _ _
  have hj' : j.inv ≫ f₁ = V₁.ι := by rw [← hj, Iso.inv_hom_id_assoc]
  let c : (V₁ : Scheme.{u}) ⟶ U := j.inv ≫ e'
  have hc : c ≫ U.ι = V₁.ι ≫ e := by rw [Category.assoc, hsq.w, reassoc_of% hj']
  have hY₁ := hY.comp_etale e
  have hV₁ : (V₁ : Set X₁) = (e ⁻¹' Y)ᶜ := by
    ext z
    change e z ∈ (U : Set X) ↔ _
    rw [hU]
    rfl
  -- the group on `V₁`
  have hF₁ := isSheaf_restrictGroup hF e'
  let i : (etalePullback c).obj (groupSheaf hF) ≅ (etalePullback j.inv).obj (groupSheaf hF₁) :=
    ((Scheme.etalePullbackComp j.inv e').app _).symm ≪≫ (etalePullback j.inv).mapIso
      ((Scheme.etalePullbackIsoRestrict e').app (groupSheaf hF))
  have hfin₁ : IsLocallyConstantConstructible (groupSheaf hF₁) :=
    (Scheme.IsLocallyConstantFiniteSheaf.etalePullback hfin e').of_iso ((Scheme.etalePullbackIsoRestrict e').app (groupSheaf hF))
  have ht₁ : IsTamelyRamifiedSheaf (e ≫ p) (e ⁻¹' Y) V₁ ((etalePullback j.inv).obj (groupSheaf hF₁)) :=
    (htame.of_weaklyEtale hY hfin e c hc).of_iso i
  have hid : IsPullback (𝟙 X) p p (𝟙 S) := IsPullback.of_horiz_isIso ⟨by simp⟩
  have hp₁ : IsPrimeToResidueChars (e ≫ p) (e ⁻¹' Y) V₁ ((etalePullback j.inv).obj (groupSheaf hF₁)) :=
    (hprime.of_weaklyEtale hY hfin hid e rfl (by rw [Category.comp_id]) c (by rw [Category.comp_id, hc])).of_iso i
  have hdvr (Ω : Type u) [Field Ω] [IsAlgClosed Ω] (s : Spec (.of Ω) ⟶ S) (y : ↥(pullback (e ≫ p) s))
      (hy : IsMaximalPointOf ((pullback.fst (e ≫ p) s) ⁻¹' (e ⁻¹' Y)) y) :=
    normalCrossingsLocalRingStatement (e ≫ p) (e ⁻¹' Y) hY₁ Ω s y hy.1 hy.2
  have hT (R : Torsor U₁.smallEtaleTopology (restrictGroup F e')) :
      IsTamelyRamifiedSheaf (e ≫ p) (e ⁻¹' Y) V₁ ((etalePullback j.inv).obj R.toSheaf) :=
    isTamelyRamifiedSheaf_of_torsor (Scheme.isSheaf_etalePullbackGroup j.inv hF₁) hdvr ht₁ hp₁ (etalePullbackTorsor j.inv hF₁ R)
  have hH := isTamelyRamifiedSheaf_etalePullback_homSheaf hdvr j.inv hF₁ hfin₁ (hT P) (hT Q)
  have hHfin : IsLocallyConstantConstructible ((etalePullback j.inv).obj (Torsor.homSheaf P Q)) :=
    (isLocallyConstantFiniteSheaf_homSheaf P Q (Scheme.isLocallyConstantFiniteSheaf_torsor hF₁ hfin₁ Q)).etalePullback j.inv
  exact IsCohomologicallyProperLEZero.of_iso_comp j V₁.ι hj
    (isCohomologicallyProperLEZero_of_isTamelyRamifiedSheaf hV₁ hY₁ _ hHfin hH)

end Group

end SGA.SGA1.ExposeXIII
