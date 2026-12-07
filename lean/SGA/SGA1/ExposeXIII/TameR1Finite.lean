/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeXIII.FiniteTameTorsors
import SGA.SGA1.ExposeXIII.LocallyConstantPrimeToChar
import SGA.SGA1.ExposeXIII.NormalCrossingsHomotopySequence
import SGA.SGA1.ExposeXIII.ProperSmoothHomotopySequence
import SGA.SGA1.ExposeXIII.TameCoveringsLift
import StacksFrontier.AlgebraicGeometry.Descent.SmoothDescent

/-!
# SGA 1, Exposé XIII, 2.9 and the last sentence of 4.4

Let `f : X ⟶ S` be proper and smooth, and `U` the complement of a divisor with normal crossings relative to `S`.

* `isLocallyConstantFiniteSheaf_directImageR1_of_isLGroup`: 2.9. Let `F` be a tame locally constant sheaf of finite groups on `U`, whose orders are invertible on `S`. Then
  `R¹f_* F` is locally constant with finite values, if `S` is locally noetherian.
* `normalCrossingsShortExactSequence`: the last sentence of 4.4. If `U ⟶ S` has a section, and the geometric fibres of `f` are connected, then the sequence
  `1 → π₁^L(U_s) → π'₁(U) → π₁(S) → 1` is exact, where `L` is the set of the primes which are invertible on `S`.
* `smooth_of_isNormalCrossingsSupport`: a scheme is smooth over `S` if the complement of a divisor with normal crossings is smooth.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry Opposite
open AlgebraicGeometry.Scheme (SectionMap ConstantGroup locConstGroup locConstConstantGroup isSheaf_locConstGroup etalePullback IsLocallyConstantFiniteSheaf)

-- See the comment in `SGA.Foundations.Etale.Functoriality`.
set_option backward.isDefEq.respectTransparency false

namespace SGA.SGA1.ExposeXIII

section Smooth

/-- A scheme is smooth over `S` if it is so after étale maps which cover it. -/
lemma smooth_of_etale_cover {Z S : Scheme.{u}} (p : Z ⟶ S) (h : ∀ z : Z, ∃ (V : Scheme.{u}) (e : V ⟶ Z) (_ : Etale e), z ∈ Set.range e ∧ Smooth (e ≫ p)) :
    Smooth p := by
  choose V e he hz hs using h
  let g : ∐ V ⟶ Z := Sigma.desc e
  have hg (z : Z) : Sigma.ι V z ≫ g = e z := Sigma.ι_desc _ _
  have hge : Etale g := (IsZariskiLocalAtSource.iff_of_openCover (P := @Etale) (sigmaOpenCover V)).2 fun z ↦ by
    change Etale (Sigma.ι V z ≫ g)
    rw [hg]
    exact he z
  have hgs : Smooth (g ≫ p) := (IsZariskiLocalAtSource.iff_of_openCover (P := @Smooth) (sigmaOpenCover V)).2 fun z ↦ by
    change Smooth (Sigma.ι V z ≫ g ≫ p)
    rw [reassoc_of% hg]
    exact hs z
  have hgsurj : Surjective g := ⟨fun z ↦ by
    obtain ⟨v, hv⟩ := hz z
    refine ⟨Sigma.ι V z v, ?_⟩
    rw [← Scheme.Hom.comp_apply, hg]
    exact hv⟩
  exact Stacks.Smooth.smooth_of_comp_surjective_smooth g p

/-- If the complement of a divisor with normal crossings is smooth over `S`, then the scheme is smooth over `S`. -/
theorem smooth_of_isNormalCrossingsSupport {Z S : Scheme.{u}} {p : Z ⟶ S} {X : Z.Opens} (hY : IsNormalCrossingsSupport p (X : Set Z)ᶜ) (hX : Smooth (X.ι ≫ p)) :
    Smooth p := by
  refine smooth_of_etale_cover p fun z ↦ ?_
  by_cases hz : z ∈ X
  · exact ⟨X, X.ι, inferInstance, ⟨⟨z, hz⟩, rfl⟩, hX⟩
  · obtain ⟨α, W, e, he, hcov, hloc⟩ := hY
    obtain ⟨a, w, hw⟩ := Set.mem_iUnion.1 (hcov ▸ Set.mem_univ z : z ∈ ⋃ a, Set.range (e a))
    obtain ⟨ι, _, g, hg, hYa⟩ := hloc a
    have hwY : w ∈ (e a) ⁻¹' (X : Set Z)ᶜ := by
      change e a w ∉ X
      rwa [hw]
    rw [hYa] at hwY
    obtain ⟨n, -, ⟨V, hwV, hV⟩, -⟩ := hg w hwY
    have hea : Etale (e a) := he a
    have hVs : Smooth ((V.ι ≫ e a) ≫ p) := by
      rw [Category.assoc]
      exact SmoothOfRelativeDimension.smooth n _
    exact ⟨V, V.ι ≫ e a, inferInstance, ⟨⟨w, hwV⟩, (Scheme.Hom.comp_apply _ _ _).trans hw⟩, hVs⟩

end Smooth

section Fibre

variable {X S : Scheme.{u}} (f : X ⟶ S) [IsProper f] [Smooth f] {U : X.Opens} (hY : IsNormalCrossingsSupport f (U : Set X)ᶜ)
  {F : (U : Scheme.{u}).Etaleᵒᵖ ⥤ GrpCat.{u}} (hF : Presieve.IsSheaf (U : Scheme.{u}).smallEtaleTopology (F ⋙ forget GrpCat))
  (hFl : IsLocallyConstantConstructible (groupSheaf hF)) (hFt : IsTamelyRamifiedSheaf f (U : Set X)ᶜ U (groupSheaf hF))
  (hprime : IsPrimeToResidueChars f (U : Set X)ᶜ U (groupSheaf hF))
  (hc : ∀ x : (U : Scheme.{u}), ∃ (V : Scheme.{u}) (e : V ⟶ (U : Scheme.{u})) (_ : Etale e) (C : Type u) (_ : Group C), x ∈ Set.range e ∧ Finite C ∧
    Nonempty (ConstantGroup (restrictGroup F e) C))

include hY hFl hFt hprime hc in
/-- **XIII 2.9**, the fibres: the fibre of `R¹f_* F` at a geometric point with values in an algebraically closed field is finite. -/
theorem finite_fibre_directImageR1_of_isNormalCrossingsSupport (hcp : IsCohomologicallyProperLEZeroGroup (𝟙 S) (U.ι ≫ f) F hF)
    {Ω : Type u} [Field Ω] [IsAlgClosed Ω] (ξ : Spec (.of Ω) ⟶ S) :
    Finite (((etalePullback ξ).obj (directImageR1 (U.ι ≫ f) hF)).obj.obj (op (Scheme.Etale.top (Spec (.of Ω))))) := by
  -- the fibre
  let q : pullback f ξ ⟶ X := pullback.fst f ξ
  let f' : pullback f ξ ⟶ Spec (.of Ω) := pullback.snd f ξ
  have hsq : IsPullback q f' f ξ := .of_hasPullback f ξ
  let U' := q ⁻¹ᵁ U
  let c : (U' : Scheme.{u}) ⟶ (U : Scheme.{u}) := q ∣_ U
  have hcs : IsPullback c (U'.ι ≫ f') (U.ι ≫ f) ξ := (isPullback_morphismRestrict q U).paste_vert hsq
  have hcι : c ≫ U.ι = U'.ι ≫ q := morphismRestrict_ι q U
  have hY' : IsNormalCrossingsSupport f' (U' : Set ↥(pullback f ξ))ᶜ := hY.of_isPullback hsq
  -- the group
  let F' := Scheme.etalePullbackGroup c hF
  have hF' := Scheme.isSheaf_etalePullbackGroup c hF
  have hdvr := fun (Ω : Type u) [Field Ω] [IsAlgClosed Ω] (s : Spec (.of Ω) ⟶ S) (y : ↥(pullback f s))
    (hy : IsMaximalPointOf ((pullback.fst f s) ⁻¹' (U : Set X)ᶜ) y) ↦ normalCrossingsLocalRingStatement f (U : Set X)ᶜ hY Ω s y hy.1 hy.2
  have hdvr' := fun (Ω₁ : Type u) [Field Ω₁] [IsAlgClosed Ω₁] (s : Spec (.of Ω₁) ⟶ Spec (.of Ω)) (y : ↥(pullback f' s))
    (hy : IsMaximalPointOf ((pullback.fst f' s) ⁻¹' (U' : Set ↥(pullback f ξ))ᶜ) y) ↦
      normalCrossingsLocalRingStatement f' (U' : Set ↥(pullback f ξ))ᶜ hY' Ω₁ s y hy.1 hy.2
  have hflat (q₁ : pullback f ξ ⟶ X) (f₁ : pullback f ξ ⟶ Spec (.of Ω)) (hq₁ : 𝟙 _ ≫ q = q₁) (hf₁ : 𝟙 _ ≫ f' = f₁) (w : q₁ ≫ f = f₁ ≫ ξ) (Ω₁ : Type u) [Field Ω₁]
      [IsAlgClosed Ω₁] (s : Spec (.of Ω₁) ⟶ Spec (.of Ω)) : Flat (changeOfBaseFibreMap (p' := f₁) q₁ ξ w s) := by
    subst hq₁ hf₁
    exact flat_changeOfBaseFibreMap hsq (𝟙 _) w s
  have hFl' : IsLocallyConstantConstructible (groupSheaf hF') := IsLocallyConstantFiniteSheaf.etalePullback hFl c
  have hFt' : IsTamelyRamifiedSheaf f' (U' : Set ↥(pullback f ξ))ᶜ U' (groupSheaf hF') :=
    IsTamelyRamifiedSheaf.of_flat hdvr hdvr' hFt hsq.w (hflat q f' (Category.id_comp q) (Category.id_comp f') hsq.w) rfl c hcι
  have hprime' : IsPrimeToResidueChars f' (U' : Set ↥(pullback f ξ))ᶜ U' (groupSheaf hF') :=
    IsPrimeToResidueChars.of_flat (fun Ω₁ _ _ s y hy ↦ (hdvr Ω₁ s y hy).choose) hFl hprime hsq.w (hflat q f' (Category.id_comp q) (Category.id_comp f') hsq.w) rfl c hcι
  have hc' (x : (U' : Scheme.{u})) : ∃ (V : Scheme.{u}) (e : V ⟶ (U' : Scheme.{u})) (_ : Etale e) (C : Type u) (_ : Group C), x ∈ Set.range e ∧ Finite C ∧
      Nonempty (ConstantGroup (restrictGroup F' e) C) := by
    obtain ⟨V, e, _, C, _, ⟨v, hv⟩, hC, ⟨γ⟩⟩ := hc (c x)
    obtain ⟨z, hz, -⟩ := Scheme.Pullback.exists_preimage_pullback (f := c) (g := e) x v hv.symm
    refine ⟨pullback c e, pullback.fst c e, inferInstance, C, inferInstance, ⟨z, hz⟩, hC, ?_⟩
    exact nonempty_constantGroup_of_sectionMap (G := restrictGroup F e) (G' := restrictGroup F' (pullback.fst c e))
      ((SectionMap.isInverseImage_unitGroup hF).restrict e (pullback.fst c e) (pullback.snd c e) pullback.condition.symm)
      ((SectionMap.isGroupMap_unitGroup hF).restrict e (pullback.fst c e) (pullback.snd c e) pullback.condition.symm) γ
  exact finite_fibre_directImageR1 hF (isDirectImageR1_directImageR1 (U.ι ≫ f) hF) hcs hF' (SectionMap.isInverseImage_unitGroup hF)
    (SectionMap.isGroupMap_unitGroup hF) hcp (finite_H1_of_isNormalCrossingsSupport f' hY' hF' hFl' hFt' hprime' hc')

end Fibre

section Main

variable {X S : Scheme.{u}} (f : X ⟶ S) [IsProper f] [Smooth f] {U : X.Opens} [QuasiCompact U.ι] (hY : IsNormalCrossingsSupport f (U : Set X)ᶜ)
  {F : (U : Scheme.{u}).Etaleᵒᵖ ⥤ GrpCat.{u}} (hF : Presieve.IsSheaf (U : Scheme.{u}).smallEtaleTopology (F ⋙ forget GrpCat))
  (hfin : IsLocallyConstantConstructible (groupSheaf hF)) (hL : IsLocallyConstantLGroup (primesInvertibleOn S) F)
  (htame : IsTamelyRamifiedSheaf f (U : Set X)ᶜ U (groupSheaf hF))

include hY hfin hL htame in
/-- **XIII 2.9**: let `f : X ⟶ S` be proper and smooth, `U` the complement of a divisor with normal crossings relative to `S`, and `F` a locally constant sheaf of finite
groups on `U` whose orders are invertible on `S`, tame relative to `S`. Then `R¹f_* F` is locally constant with finite values, and `(F, f)` is cohomologically proper in
dimension `≤ 1`. (Here `S` is locally noetherian. In SGA, it is not, and `f` is of finite presentation.) -/
theorem isLocallyConstantFiniteSheaf_directImageR1_of_isLGroup [IsLocallyNoetherian S] :
    IsLocallyConstantFiniteSheaf (directImageR1 (U.ι ≫ f) hF) ∧ IsCohomologicallyProperLEOneGroup (𝟙 S) (U.ι ≫ f) hF := by
  have hprime : IsPrimeToResidueChars f (U : Set X)ᶜ U (groupSheaf hF) := isPrimeToResidueChars_of_isLocallyConstantLGroup hF hL
  have hcp := isCohomologicallyProperLEOneGroup_restrict_of_isProper (Y := (U : Set X)ᶜ) f (compl_compl _).symm hY hF hfin htame hprime
  refine ⟨isLocallyConstantFiniteSheaf_directImageR1_of_isTamelyRamifiedSheaf f hY hF hfin hL.isLocallyConstantIndLGroup htame hprime fun Ω _ _ ξ ↦ ?_, hcp⟩
  refine finite_fibre_directImageR1_of_isNormalCrossingsSupport f hY hF hfin htame hprime (fun x ↦ ?_) hcp.1 ξ
  obtain ⟨V, e, he, C, hCg, hx, hC, hγ⟩ := hL x
  exact ⟨V, e, he, C, hCg, hx, hC.1, hγ⟩

end Main

section Sequence

/-- **XIII 4.4, the last sentence**, over a locally noetherian base: let `p : Z ⟶ S` be proper, flat, with separable connected geometric fibres, `S` connected and locally
noetherian, and `X` the complement of a divisor of `Z` with normal crossings relative to `S`. Suppose that `X` is smooth over `S` and has a section. Let `L` be the set of the
primes which are invertible on `S`. Then the sequence `1 → π₁^L(X_s, a) → π'₁(X, a) → π₁(S, a) → 1` is exact. (SGA has no noetherian hypothesis, and asks that `Z` is of
finite presentation.) -/
theorem normalCrossingsShortExactSequence : NormalCrossingsShortExactSequenceStatement.{u} := by
  intro Z S p _ _ _ _ _ _ X hY hXs g hg Ω₀ _ _ s Ω _ _ a
  have hp : Smooth p := smooth_of_isNormalCrossingsSupport hY hXs
  let Y : Set Z := (X : Set Z)ᶜ
  have hX : (X : Set Z) = Yᶜ := (compl_compl _).symm
  have hZn : IsLocallyNoetherian Z := LocallyOfFiniteType.isLocallyNoetherian p
  have hqX : QuasiCompact X.ι := inferInstance
  have hconn : GeometricallyConnected (X.ι ≫ p) := geometricallyConnected_of_isNormalCrossingsSupport hY hX
  have hL (C : Type u) [Group C] (hC : IsLGroup (primesInvertibleOn S) C) := isCohomologicallyProperLEOneGroup_locConstGroup (p := p) hY hX C hC
  have hcs : ConnectedSpace ↥(pullback (X.ι ≫ p) s) :=
    GeometricallyConnected.geometrically_connectedSpace (f := X.ι ≫ p) s _ _ (IsPullback.of_hasPullback _ _)
  refine isProLShortExact_of_section_of_isLocallyNoetherian (isZeroAcyclic_of_isNormalCrossingsSupport hY hX) (isLocallyOneAspherical_of_smooth_base (X.ι ≫ p)) hg
    (fun C _ hC ↦ hL C hC) (fun C _ hC Ω' _ _ ξ ↦ ?_) s a
  have hCf : Finite C := hC.1
  refine finite_fibre_directImageR1_of_isNormalCrossingsSupport p hY (isSheaf_locConstGroup (X : Scheme.{u}) C) (isLocallyConstantConstructible_locConstGroup C _)
    (isTamelyRamifiedSheaf_locConstGroup hY C) (isPrimeToResidueChars_locConstGroup C hC) (fun x ↦ ?_) (hL C hC).1 ξ
  exact ⟨X, 𝟙 _, inferInstance, C, inferInstance, ⟨x, rfl⟩, hCf, ⟨constantGroupRestrict (locConstConstantGroup (X : Scheme.{u}) C) (𝟙 _)⟩⟩

end Sequence

end SGA.SGA1.ExposeXIII
