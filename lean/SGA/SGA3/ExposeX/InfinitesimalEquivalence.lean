/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeIX.FiniteEtaleLimit
import SGA.SGA1.ExposeIX.TopologicalInvariance
import SGA.SGA1.ExposeV.SumOfCopies
import SGA.SGA3.ExposeX.DisjointUnion
import SGA.SGA3.ExposeX.LiftGroups

/-!
# SGA 3, Exposé X, 2.1 and 2.2

Let `j : S₀ ⟶ S` be a universal homeomorphism along which étale schemes lift (`LiftsEtale`), for example a surjective closed
immersion (2.0).

* 2.1, second assertion: `isEquivalence_quasiIsotrivialBaseChange`: `H ↦ H_{S₀}` is an equivalence between the categories of
  quasi-isotrivial groups of multiplicative type over `S` and over `S₀`.
* 2.2: a group of multiplicative type `H` is quasi-isotrivial (isotrivial, locally isotrivial) iff `H_{S₀}` is. The other two cases of
  2.2 are in `SGA.SGA3.ExposeX.HomDescent`.
-/

universe u

open CategoryTheory Limits Opposite AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
open MonObj SGA.SGA3.ExposeVIII SGA.SGA3.ExposeIX GroupScheme SGA.SGA1.ExposeIX

namespace SGA.SGA3.ExposeX

variable {S S₀ : Scheme.{u}}

section Lifts

/-- Étale schemes over `S₀` are base changes of étale schemes over `S`. -/
def LiftsEtale (j : S₀ ⟶ S) : Prop :=
  ∀ ⦃X₀ : Scheme.{u}⦄ (f₀ : X₀ ⟶ S₀) [Etale f₀], ∃ (X : Scheme.{u}) (f : X ⟶ S) (g : X₀ ⟶ X), Etale f ∧ IsPullback g f₀ f j

set_option backward.isDefEq.respectTransparency false in
/-- Étale schemes lift if base change is essentially surjective on étale schemes. -/
lemma liftsEtale_of_essSurj (j : S₀ ⟶ S) [(MorphismProperty.Over.pullback @Etale ⊤ j).EssSurj] : LiftsEtale j := by
  intro X₀ f₀ _
  obtain ⟨Z, ⟨φ⟩⟩ := Functor.EssSurj.mem_essImage (MorphismProperty.Over.pullback @Etale ⊤ j) (MorphismProperty.Over.mk ⊤ f₀ ‹_›)
  have : Etale Z.hom := Z.prop
  have hφ' : φ.hom.left ≫ f₀ = pullback.snd Z.hom j := MorphismProperty.Over.w φ.hom
  let φ' : pullback Z.hom j ≅ X₀ := (MorphismProperty.Over.forget _ _ _ ⋙ Over.forget S₀).mapIso φ
  have sq : IsPullback (φ.inv.left ≫ pullback.fst Z.hom j) f₀ Z.hom j := by
    refine (IsPullback.of_hasPullback Z.hom j).of_iso φ' (Iso.refl _) (Iso.refl _) (Iso.refl _) ?_ ?_ (by simp) (by simp)
    · simp only [Iso.refl_hom, Category.comp_id]
      rw [← Category.assoc]
      change _ = (φ.hom ≫ φ.inv).left ≫ _
      rw [φ.hom_inv_id]
      rfl
    · simp only [Iso.refl_hom, Category.comp_id]
      exact hφ'.symm
  exact ⟨Z.left, Z.hom, _, ‹_›, sq⟩

/-- X.2.0: étale schemes lift along surjective closed immersions. -/
theorem liftsEtale_of_isClosedImmersion (j : S₀ ⟶ S) [IsClosedImmersion j] [Surjective j] : LiftsEtale j :=
  have := essSurj_pullback_etale_of_isClosedImmersion j
  liftsEtale_of_essSurj j

end Lifts

section QuasiIsotrivial

variable {j : S₀ ⟶ S} (hj : IsUniversalHomeomorph j) {H : Grp (Over S)}

/-- In a cartesian square the base change of a universal homeomorphism is a universal homeomorphism. -/
lemma IsUniversalHomeomorph.of_isPullback (hj : IsUniversalHomeomorph j) {X₀ X : Scheme.{u}} {f : X ⟶ S} {f₀ : X₀ ⟶ S₀} {g : X₀ ⟶ X}
    (h : IsPullback g f₀ f j) : IsUniversalHomeomorph g := fun T t ↦ by
  have h1 := hj.pullback_fst f t
  let e := h.isoPullback
  have h2 : g = e.hom ≫ pullback.fst f j := h.isoPullback_hom_fst.symm
  have h3 : IsPullback (pullback.fst t g) (pullback.snd t g ≫ e.hom) t (pullback.fst f j) :=
    IsPullback.of_iso (IsPullback.of_hasPullback t g) (Iso.refl _) (Iso.refl _) e (Iso.refl _) (by simp) (by simp) (by simp)
      (by rw [Iso.refl_hom, Category.comp_id, h2])
  have h4 : pullback.fst t g = h3.isoPullback.hom ≫ pullback.fst t (pullback.fst f j) := h3.isoPullback_hom_fst.symm
  rw [h4]
  exact h1.comp h3.isoPullback.hom.homeomorph.isHomeomorph

lemma IsQuasiIsotrivial.of_iso {G : Grp (Over S)} (h : IsQuasiIsotrivial G) (e : H ≅ G) : IsQuasiIsotrivial H := by
  obtain ⟨S', f, h1, h2, h3⟩ := h
  refine ⟨S', f, h1, h2, fun x ↦ ?_⟩
  obtain ⟨U, hx, hU⟩ := h3 x
  exact ⟨U, hx, hU.of_iso ((GroupScheme.baseChange U.ι).mapIso ((GroupScheme.baseChange f).mapIso e))⟩

include hj in
/-- X.2.2, quasi-isotrivial groups: a group of multiplicative type is quasi-isotrivial if it is so over `S₀`. -/
theorem isQuasiIsotrivial_of_universalHomeomorph (hl : LiftsEtale j) (hH : IsMultiplicativeType H)
    (h : IsQuasiIsotrivial ((GroupScheme.baseChange j).obj H)) : IsQuasiIsotrivial H := by
  obtain ⟨S₀', f₀, _, _, hG⟩ := h
  obtain ⟨S', f, g, hf, sq⟩ := hl f₀
  have hg := hj.of_isPullback sq
  have hs : Surjective f := ⟨fun s ↦ by
    obtain ⟨s₀, rfl⟩ := hj.isHomeomorph.surjective s
    obtain ⟨x, rfl⟩ := f₀.surjective s₀
    exact ⟨g x, by rw [← Scheme.Hom.comp_apply, sq.w, Scheme.Hom.comp_apply]⟩⟩
  refine ⟨S', f, hf, hs, isLocallyDiagonalizable_of_baseChange hg (hH.baseChange f) fun x ↦ ?_⟩
  obtain ⟨U, hx, hU⟩ := hG x
  have h1 : IsDiagonalizable ((GroupScheme.baseChange ((U.ι ≫ f₀) ≫ j)).obj H) := (hU.of_comp' rfl).of_comp' rfl
  have h2 : (U.ι ≫ g) ≫ f = (U.ι ≫ f₀) ≫ j := by rw [Category.assoc, Category.assoc, sq.w]
  exact ⟨U, hx, (h1.baseChange_of_eq h2).baseChange_of_eq rfl⟩

include hj in
/-- X.2.2, isotrivial groups: a group of multiplicative type is isotrivial if it is so over `S₀`. -/
theorem isIsotrivial_of_universalHomeomorph (hl : LiftsFiniteEtale j) (hH : IsMultiplicativeType H)
    (h : IsIsotrivial ((GroupScheme.baseChange j).obj H)) : IsIsotrivial H := by
  obtain ⟨S₀', f₀, hf₀, hf₀', _, hG⟩ := h
  obtain ⟨S', f, g, hf, hf', sq⟩ := hl f₀ hf₀' hf₀
  have hg := hj.of_isPullback sq
  have hs : Surjective f := ⟨fun s ↦ by
    obtain ⟨s₀, rfl⟩ := hj.isHomeomorph.surjective s
    obtain ⟨x, rfl⟩ := f₀.surjective s₀
    exact ⟨g x, by rw [← Scheme.Hom.comp_apply, sq.w, Scheme.Hom.comp_apply]⟩⟩
  refine ⟨S', f, hf', hf, hs, isDiagonalizable_of_baseChange hg (hH.baseChange f) ?_⟩
  exact (hG.of_comp' rfl).baseChange_of_eq sq.w

include hj in
/-- X.2.2, locally isotrivial groups: a group of multiplicative type is locally isotrivial if it is so over `S₀`. -/
theorem isLocallyIsotrivial_of_universalHomeomorph (hl : ∀ U : S.Opens, LiftsFiniteEtale (pullback.fst U.ι j))
    (hH : IsMultiplicativeType H) (h : IsLocallyIsotrivial ((GroupScheme.baseChange j).obj H)) : IsLocallyIsotrivial H := fun s ↦ by
  obtain ⟨s₀, rfl⟩ := hj.isHomeomorph.surjective s
  obtain ⟨U₀, hs₀, hU₀⟩ := h s₀
  let U : S.Opens := ⟨j '' U₀, hj.isHomeomorph.isOpenMap _ U₀.isOpen⟩
  refine ⟨U, ⟨s₀, hs₀, rfl⟩, isIsotrivial_of_universalHomeomorph (hj.pullback_fst U.ι) (hl U) (hH.baseChange U.ι) ?_⟩
  have hr : Set.range (pullback.snd U.ι j) ⊆ Set.range U₀.ι := by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨x, rfl⟩
    obtain ⟨y, hy, hxy⟩ := (pullback.fst U.ι j x).2
    have e : j (pullback.snd U.ι j x) = j y := by
      rw [hxy, ← Scheme.Hom.comp_apply, ← pullback.condition]
      rfl
    rw [hj.isHomeomorph.injective e]
    exact hy
  obtain ⟨S', f, h1, h2, h3, h4⟩ := hU₀.baseChange (IsOpenImmersion.lift U₀.ι (pullback.snd U.ι j) hr)
  refine ⟨S', f, h1, h2, h3, ?_⟩
  have e1 : (((f ≫ IsOpenImmersion.lift U₀.ι (pullback.snd U.ι j) hr) ≫ U₀.ι) ≫ j) = (f ≫ pullback.fst U.ι j) ≫ U.ι := by
    rw [Category.assoc, Category.assoc, Category.assoc, IsOpenImmersion.lift_fac_assoc, pullback.condition]
  exact ((((h4.of_comp' rfl).of_comp' rfl).of_comp' e1).baseChange_of_eq rfl).baseChange_of_eq rfl

end QuasiIsotrivial

section Lifting

/-- Two group schemes which become isomorphic along an isomorphism of the base are isomorphic. -/
lemma nonempty_iso_of_isIso {T : Scheme.{u}} (θ : T ⟶ S) [IsIso θ] {B C : Grp (Over S)}
    (e : (GroupScheme.baseChange θ).obj B ≅ (GroupScheme.baseChange θ).obj C) : Nonempty (B ≅ C) := by
  have key (K : Grp (Over S)) : Nonempty ((GroupScheme.baseChange (inv θ)).obj ((GroupScheme.baseChange θ).obj K) ≅ K) := by
    have h1 := (GroupScheme.baseChangeComp θ (inv θ) K).symm
    rw [IsIso.inv_hom_id] at h1
    exact ⟨h1 ≪≫ GroupScheme.baseChangeId K⟩
  obtain ⟨eB⟩ := key B
  obtain ⟨eC⟩ := key C
  exact ⟨eB.symm ≪≫ (GroupScheme.baseChange (inv θ)).mapIso e ≪≫ eC⟩

/-- X.2.1, second assertion: a quasi-isotrivial group of multiplicative type over `S₀` comes from a quasi-isotrivial group over `S`. -/
theorem exists_isQuasiIsotrivial_lift {j : S₀ ⟶ S} (hj : IsUniversalHomeomorph j) (hl : LiftsEtale j) {H₀ : Grp (Over S₀)}
    (h : IsQuasiIsotrivial H₀) : ∃ H : Grp (Over S), IsQuasiIsotrivial H ∧ Nonempty ((GroupScheme.baseChange j).obj H ≅ H₀) := by
  obtain ⟨S₀', f₀, _, _, hG⟩ := h
  choose V hxV M hM hsplit using hG
  choose X f g hf sq using fun x ↦ hl ((V x).ι ≫ f₀)
  let P : Over S := Over.mk (Sigma.desc f)
  have hPe : Etale P.hom := IsZariskiLocalAtSource.sigmaDesc (P := @Etale) hf
  have hPs : Surjective P.hom := ⟨fun s ↦ by
    obtain ⟨s₀, rfl⟩ := hj.isHomeomorph.surjective s
    obtain ⟨x, rfl⟩ := f₀.surjective s₀
    refine ⟨Sigma.ι X x (g x ⟨x, hxV x⟩), ?_⟩
    rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply]
    change (g x ≫ Sigma.ι X x ≫ Sigma.desc f) _ = _
    rw [Sigma.ι_desc, (sq x).w]
    rfl⟩
  have hloc : HasLocalSections P := hasLocalSections_of_flat
  -- the group over `P`
  obtain ⟨A, hAD⟩ := exists_grp_sigma X fun x ↦ Grp.mk (diagonalizableGroup (X x) (M x))
  have hAs (x : S₀') : IsSplitBy ((GroupScheme.baseChange (Sigma.ι X x)).obj A) (M x) := hAD x
  have hA : IsMultiplicativeType A := isMultiplicativeType_of_fpqc_local fun y ↦ by
    obtain ⟨x, z, rfl⟩ : ∃ (x : S₀') (z : X x), Sigma.ι X x z = y := (sigmaOpenCover X).exists_eq y
    refine ⟨(Sigma.ι X x).opensRange, X x, (Sigma.ι X x).isoOpensRange.hom, ⟨z, rfl⟩, inferInstance, inferInstance,
      inferInstance, ?_⟩
    rw [Scheme.Hom.isoOpensRange_hom_ι]
    exact isMultiplicativeType_of_isDiagonalizable (hAs x).isDiagonalizable
  -- `P ×_S S₀` is the disjoint union of the `V x`
  let φ (x : S₀') : (V x : Scheme.{u}) ⟶ pullback (Sigma.desc f) j :=
    pullback.lift (g x ≫ Sigma.ι X x) ((V x).ι ≫ f₀) (by rw [Category.assoc, Sigma.ι_desc, (sq x).w])
  have hφ₁ (x : S₀') : φ x ≫ pullback.fst (Sigma.desc f) j = g x ≫ Sigma.ι X x := pullback.lift_fst _ _ _
  have hφ₂ (x : S₀') : φ x ≫ pullback.snd (Sigma.desc f) j = (V x).ι ≫ f₀ := pullback.lift_snd _ _ _
  have hφ (x : S₀') : IsPullback (φ x) (g x) (pullback.fst (Sigma.desc f) j) (Sigma.ι X x) := by
    refine IsPullback.of_right (h₁₂ := pullback.snd (Sigma.desc f) j) (h₂₂ := Sigma.desc f) (v₁₃ := j) ?_ (hφ₁ x)
      (IsPullback.of_hasPullback (Sigma.desc f) j).flip
    rw [hφ₂, Sigma.ι_desc]
    exact (sq x).flip
  have hφo (x : S₀') : IsOpenImmersion (φ x) := MorphismProperty.of_isPullback (P := @IsOpenImmersion) (hφ x).flip inferInstance
  have hθ : IsIso (Sigma.desc φ) := by
    refine SGA.SGA1.ExposeV.isIso_sigmaDesc_of_disjoint φ (fun z ↦ ?_) fun x x' v v' hvv' ↦ ?_
    · obtain ⟨x, y, hy⟩ : ∃ (x : S₀') (y : X x), Sigma.ι X x y = pullback.fst (Sigma.desc f) j z :=
        (sigmaOpenCover X).exists_eq _
      obtain ⟨w, hw, -⟩ := Scheme.Pullback.exists_preimage_pullback (f := pullback.fst (Sigma.desc f) j) (g := Sigma.ι X x) z y hy.symm
      refine ⟨x, (hφ x).isoPullback.inv w, ?_⟩
      rw [← hw, ← Scheme.Hom.comp_apply, (hφ x).isoPullback_inv_fst]
    · have h1 := congrArg (pullback.fst (Sigma.desc f) j) hvv'
      rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, hφ₁, hφ₁, Scheme.Hom.comp_apply, Scheme.Hom.comp_apply,
        sigmaι_eq_iff] at h1
      exact (Sigma.mk.inj_iff.1 h1).1
  -- the isomorphism over `P ×_S S₀`
  obtain ⟨e₀⟩ : Nonempty ((GroupScheme.baseChange (fst P (Over.mk j)).left).obj A ≅
      (GroupScheme.baseChange (S := (Over.mk j).left) (snd P (Over.mk j)).left).obj H₀) := by
    have hsp (x : S₀') : Nonempty ((GroupScheme.baseChange (Sigma.ι (fun x ↦ (V x : Scheme.{u})) x)).obj
        ((GroupScheme.baseChange (Sigma.desc φ)).obj ((GroupScheme.baseChange (pullback.fst (Sigma.desc f) j)).obj A)) ≅
        (GroupScheme.baseChange (Sigma.ι (fun x ↦ (V x : Scheme.{u})) x)).obj
          ((GroupScheme.baseChange (Sigma.desc φ)).obj ((GroupScheme.baseChange (pullback.snd (Sigma.desc f) j)).obj H₀))) := by
      have h1 : IsSplitBy ((GroupScheme.baseChange (Sigma.ι (fun x ↦ (V x : Scheme.{u})) x)).obj
        ((GroupScheme.baseChange (Sigma.desc φ)).obj ((GroupScheme.baseChange (pullback.fst (Sigma.desc f) j)).obj A))) (M x) := by
        have e1 : (Sigma.ι (fun x ↦ (V x : Scheme.{u})) x ≫ Sigma.desc φ) ≫ pullback.fst (Sigma.desc f) j = g x ≫ Sigma.ι X x := by
          rw [Sigma.ι_desc, hφ₁]
        exact (((hAs x).of_comp (g x) rfl).baseChange_of_eq e1).baseChange_of_eq rfl
      have h2 : IsSplitBy ((GroupScheme.baseChange (Sigma.ι (fun x ↦ (V x : Scheme.{u})) x)).obj
        ((GroupScheme.baseChange (Sigma.desc φ)).obj ((GroupScheme.baseChange (pullback.snd (Sigma.desc f) j)).obj H₀))) (M x) := by
        have e1 : (Sigma.ι (fun x ↦ (V x : Scheme.{u})) x ≫ Sigma.desc φ) ≫ pullback.snd (Sigma.desc f) j = (V x).ι ≫ f₀ := by
          rw [Sigma.ι_desc, hφ₂]
        have h3 : IsSplitBy ((GroupScheme.baseChange (V x).ι).obj ((GroupScheme.baseChange f₀).obj H₀)) (M x) := hsplit x
        exact ((h3.of_comp' rfl).baseChange_of_eq e1).baseChange_of_eq rfl
      obtain ⟨E1⟩ := h1
      obtain ⟨E2⟩ := h2
      exact ⟨E1 ≪≫ E2.symm⟩
    obtain ⟨v, -⟩ := exists_iso_sigma (fun x ↦ (V x : Scheme.{u})) fun x ↦ (hsp x).some
    exact nonempty_iso_of_isIso (Sigma.desc φ) v
  obtain ⟨H, hH, -, ⟨e⟩⟩ := exists_lift_of_covering e₀ hj hA hloc
  refine ⟨H, isQuasiIsotrivial_of_universalHomeomorph hj hl hH (IsQuasiIsotrivial.of_iso ?_ e), ⟨e⟩⟩
  exact ⟨S₀', f₀, inferInstance, inferInstance, fun x ↦ ⟨V x, hxV x, M x, hM x, hsplit x⟩⟩

variable (S) in
/-- The quasi-isotrivial groups of multiplicative type over `S`. -/
abbrev quasiIsotrivialGroups : ObjectProperty (Grp (Over S)) := fun H ↦ IsQuasiIsotrivial H

/-- The functor `H ↦ H_{S₀}` on quasi-isotrivial groups. -/
noncomputable def quasiIsotrivialBaseChange (j : S₀ ⟶ S) :
    (quasiIsotrivialGroups S).FullSubcategory ⥤ (quasiIsotrivialGroups S₀).FullSubcategory :=
  (quasiIsotrivialGroups S₀).lift ((quasiIsotrivialGroups S).ι ⋙ GroupScheme.baseChange j) fun H ↦ H.property.baseChange j

/-- X.2.1, second assertion: the functor `H ↦ H_{S₀}` is an equivalence from the category of quasi-isotrivial groups of multiplicative
type over `S` to the analogous category over `S₀`. Here `j : S₀ ⟶ S` is a universal homeomorphism along which étale schemes lift. SGA:
a closed immersion with the same underlying set, see `isEquivalence_quasiIsotrivialBaseChange_of_isClosedImmersion`. -/
theorem isEquivalence_quasiIsotrivialBaseChange {j : S₀ ⟶ S} (hj : IsUniversalHomeomorph j) (hl : LiftsEtale j) :
    (quasiIsotrivialBaseChange j).IsEquivalence where
  faithful := ⟨fun {H G} u v h ↦ (quasiIsotrivialGroups S).hom_ext
    ((bijective_baseChange_map hj H.property.isMultiplicativeType G.property.isMultiplicativeType).1
      (congrArg (fun w : (quasiIsotrivialBaseChange j).obj H ⟶ (quasiIsotrivialBaseChange j).obj G ↦ w.hom) h))⟩
  full := ⟨fun {H G} w ↦ by
    obtain ⟨u, hu⟩ := (bijective_baseChange_map hj H.property.isMultiplicativeType G.property.isMultiplicativeType).2 w.hom
    exact ⟨(quasiIsotrivialGroups S).homMk u, (quasiIsotrivialGroups S₀).hom_ext hu⟩⟩
  essSurj := ⟨fun H₀ ↦ by
    obtain ⟨H, hH, ⟨e⟩⟩ := exists_isQuasiIsotrivial_lift hj hl H₀.property
    exact ⟨⟨H, hH⟩, ⟨(quasiIsotrivialGroups S₀).isoMk e⟩⟩⟩

/-- X.2.1, second assertion, as in SGA: `S₀` is a closed subscheme with the same underlying set. -/
theorem isEquivalence_quasiIsotrivialBaseChange_of_isClosedImmersion (j : S₀ ⟶ S) [IsClosedImmersion j] [Surjective j] :
    (quasiIsotrivialBaseChange j).IsEquivalence :=
  isEquivalence_quasiIsotrivialBaseChange (isUniversalHomeomorph_of_isClosedImmersion j) (liftsEtale_of_isClosedImmersion j)

end Lifting

end SGA.SGA3.ExposeX
