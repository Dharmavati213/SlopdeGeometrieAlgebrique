/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.Etale.LocalAcyclicityWeaklyEtale
import SGA.SGA1.ExposeXIII.AsphericityProperDescent
import SGA.SGA1.ExposeXIII.LocalAcyclicityIntegral
import SGA.SGA1.ExposeXIII.LocalAsphericitySmooth
import SGA.SGA1.ExposeXIII.SectionsConnectedCover
import SGA.SGA1.ExposeXIII.SpecializationTorsorsGeneric
import SGA.SGA1.ExposeXIII.TorsorModelInverseImage

/-!
# SGA 1, Exposé XIII, 3.3: local `1`-asphericity descends along proper surjective morphisms

Let `f : X ⟶ S` be a morphism and `p : Y ⟶ X` a proper surjective morphism of finite presentation.

* `isLocallyOneAspherical_of_isProper_of_surjective`: if `Y ⟶ S` is locally `1`-aspherical for a set `L` of primes, and if `X`, `Y ×_X Y` and
  `Y ×_X Y ×_X Y` are locally `0`-acyclic over `S`, then `f` is locally `1`-aspherical for `L`.

This is the last part of the proof of XIII 3.3. SGA writes it with stacks; here a covering of a Milnor fibre of `f` is extended to the strict
localization of `X`, where it is trivial.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry Opposite IsLocalRing PreGaloisCategory
open scoped TensorProduct
open AlgebraicGeometry.Scheme (SectionMap ConstantGroup etalePullback etaleYoneda RestrictsBijectively locConstGroup locConstConstantGroup
  isSheaf_locConstGroup etalePullbackYonedaIso etaleSectionsRestrict etaleAdjunction)

-- See the comment in `SGA.Foundations.Etale.Functoriality`.
set_option backward.isDefEq.respectTransparency false

namespace SGA.SGA1.ExposeXIII

open SGA.SGA1.ExposeV (FEt finiteEtaleHom)

section Sections

/-- If the sections over `P` and `P'` of the sheaf represented by `V` agree, every lift `P' ⟶ V` of `q : P' ⟶ P` comes from exactly one section. -/
theorem existsUnique_section_of_restrictsBijectively {P P' : Scheme.{u}} (q : P' ⟶ P) (V : P.Etale)
    (h : RestrictsBijectively q ((etaleYoneda P).obj V)) (s' : P' ⟶ V.left) (hs' : s' ≫ V.hom = q) :
    ∃! s : P ⟶ V.left, s ≫ V.hom = 𝟙 P ∧ q ≫ s = s' := by
  let ι := etalePullbackYonedaIso q V
  let T := Scheme.Etale.top P
  let T' := Scheme.Etale.top P'
  let i := Scheme.Etale.pullbackTopIso q
  have key (x : T ⟶ V) : ι.hom.hom.app (op T') (etaleSectionsRestrict q ((etaleYoneda P).obj V) x) =
      i.inv ≫ (Scheme.Etale.pullback q).map x := by
    rw [Scheme.etaleSectionsRestrict_eq]
    have h₁ := NatTrans.naturality_apply ι.hom.hom i.inv.op
      (((etaleAdjunction q).unit.app ((etaleYoneda P).obj V)).hom.app (op T) x)
    refine h₁.trans ?_
    rw [Scheme.etalePullbackYonedaIso_hom_unit]
    rfl
  have hfst (y : T' ⟶ (Scheme.Etale.pullback q).obj V) : y.left ≫ pullback.snd V.hom q = 𝟙 P' :=
    Over.w ((MorphismProperty.Over.forget _ _ _).map y)
  have hi : i.inv.left ≫ pullback.fst (𝟙 P) q = q := by
    have h₁ : i.inv.left ≫ pullback.snd (𝟙 P) q = 𝟙 P' :=
      Over.w ((MorphismProperty.Over.forget _ _ _).map i.inv)
    have h₂ : pullback.fst (𝟙 P) q = pullback.snd (𝟙 P) q ≫ q := by
      rw [← pullback.condition, Category.comp_id]
    rw [h₂, ← Category.assoc, h₁]
    exact Category.id_comp q
  have hx (x : T ⟶ V) : (i.inv ≫ (Scheme.Etale.pullback q).map x).left ≫ pullback.fst V.hom q = q ≫ x.left := by
    have h₁ : ((Scheme.Etale.pullback q).map x).left ≫ pullback.fst V.hom q = pullback.fst (𝟙 P) q ≫ x.left := pullback.lift_fst _ _ _
    change (i.inv.left ≫ ((Scheme.Etale.pullback q).map x).left) ≫ pullback.fst V.hom q = _
    rw [Category.assoc, h₁, ← Category.assoc, hi]
  have hxw (x : T ⟶ V) : x.left ≫ V.hom = 𝟙 P := Over.w ((MorphismProperty.Over.forget _ _ _).map x)
  have hbij : Function.Bijective fun x : T ⟶ V ↦ i.inv ≫ (Scheme.Etale.pullback q).map x := by
    have h₁ : (ι.hom.hom.app (op T')) ∘ etaleSectionsRestrict q ((etaleYoneda P).obj V) =
        fun x : T ⟶ V ↦ i.inv ≫ (Scheme.Etale.pullback q).map x := funext key
    rw [← h₁]
    exact (RestrictsBijectively.bijective_hom_app ι (op T')).comp h
  let y : T' ⟶ (Scheme.Etale.pullback q).obj V := MorphismProperty.Over.homMk (pullback.lift s' (𝟙 P') (hs'.trans (Category.id_comp q).symm))
    (pullback.lift_snd _ _ _)
  have hy : y.left ≫ pullback.fst V.hom q = s' := pullback.lift_fst _ _ _
  have hiff (x : T ⟶ V) : i.inv ≫ (Scheme.Etale.pullback q).map x = y ↔ q ≫ x.left = s' := by
    constructor
    · intro h₁
      rw [← hx x, h₁, hy]
    · intro h₁
      refine MorphismProperty.Over.Hom.ext (pullback.hom_ext ?_ ?_)
      · exact (hx x).trans (h₁.trans hy.symm)
      · exact (hfst _).trans (hfst y).symm
  obtain ⟨x, hx₀⟩ := hbij.2 y
  refine ⟨x.left, ⟨hxw x, (hiff x).1 hx₀⟩, fun s ⟨hs₁, hs₂⟩ ↦ ?_⟩
  let x' : T ⟶ V := MorphismProperty.Over.homMk s hs₁
  have h₁ : x' = x := hbij.1 (((hiff x').2 hs₂).trans hx₀.symm)
  exact congrArg (fun z : T ⟶ V ↦ z.left) h₁

variable {S : Scheme.{u}} [AlgebraicGeometry.IsIntegral S] [IsNormal S] [IsSepClosed S.functionField] [IsAffine S] {X : Scheme.{u}} {f : X ⟶ S}
  {Xη : Scheme.{u}} {j : Xη ⟶ X} {fη : Xη ⟶ Spec S.functionField}

/-- Let `f : X ⟶ S` be locally `0`-acyclic, and `S` affine and normal with separably closed function field. The sections of étale coverings over the
generic fibre extend uniquely to `X`. -/
theorem extendsCoveringSections_generic (hf : f.IsLocallyZeroAcyclic) (hj : IsPullback j fη f (S.fromSpecStalk (genericPoint S))) :
    ExtendsCoveringSections j := by
  intro E e _ _ s' hs'
  have haff : IsAffineHom j := isAffineHom_generic hj
  let V : X.Etale := Scheme.Etale.mk e
  have hV : IsFinite V.hom := ‹IsFinite e›
  exact existsUnique_section_of_restrictsBijectively j V
    (restrictsBijectively_generic hf hj (Scheme.isLocallyConstantFiniteSheaf_etaleYoneda V).isLocallyConstantSheaf) s' hs'

end Sections

section Aspherical

variable {L : Set ℕ}

/-- A connected scheme is `1`-aspherical for `L` if its Galois coverings whose group is an `L`-group have sections. -/
theorem isOneAspherical_of_forall_section {V : Scheme.{u}} [hconn : ConnectedSpace V]
    (h : ∀ (Q : FEt V) [IsGalois Q], IsLGroup L (Aut Q) → ∃ s : V ⟶ Q.left, s ≫ Q.hom = 𝟙 V) : IsOneAspherical L V := by
  refine ⟨hconn, fun Ω _ _ a ↦ ?_⟩
  have key : ∀ x : FundamentalGroup a, x ∈ proLKernel L (FundamentalGroup a) := by
    intro x
    rw [mem_proLKernel]
    intro N hN hNo hNL
    obtain ⟨Q, hQ, hQL, hstab⟩ := exists_isGalois_stabilizer_eq a N hN hNo hNL
    obtain ⟨s, hs⟩ := h Q hQL
    let T₀ : FEt V := MorphismProperty.Over.mk ⊤ (𝟙 V) (finiteEtaleHom.id_mem _)
    let τ : T₀ ⟶ Q := MorphismProperty.Over.homMk s hs
    obtain ⟨t₀, ht₀⟩ := exists_fiberPoint_eq (E := T₀) a (Category.comp_id a)
    let Φ := ExposeV.FEt.fiber Ω a
    have h₁ : x • t₀ = t₀ := by
      refine ExposeV.FEt.fiber_ext_point Ω ?_
      have h₂ (z : Φ.obj T₀) : ExposeV.FEt.fiberPoint Ω z = a := (Category.comp_id _).symm.trans (ExposeV.FEt.fiberPoint_comp Ω z)
      rw [h₂, h₂]
    have h₃ : x • Φ.map τ t₀ = Φ.map τ t₀ := (mulAction_naturality Φ x τ t₀).trans (congrArg (Φ.map τ) h₁)
    have h₄ : x ∈ MulAction.stabilizer (FundamentalGroup a) (Φ.map τ t₀) := h₃
    rwa [hstab] at h₄
  refine ⟨fun x y ↦ ?_⟩
  induction x using QuotientGroup.induction_on with | H x =>
  induction y using QuotientGroup.induction_on with | H y =>
  exact ((QuotientGroup.eq_one_iff x).2 (key x)).trans ((QuotientGroup.eq_one_iff y).2 (key y)).symm

/-- The constant sheaf with value an `L`-group is a locally constant sheaf of `L`-groups. -/
lemma isLocallyConstantLGroup_locConstGroup (X : Scheme.{u}) {C : Type u} [Group C] (hC : IsLGroup L C) :
    IsLocallyConstantLGroup L (locConstGroup X C) :=
  fun x ↦ ⟨X, 𝟙 X, inferInstance, C, inferInstance, ⟨x, rfl⟩, hC, ⟨constantGroupRestrict (locConstConstantGroup X C) (𝟙 X)⟩⟩

end Aspherical

section Pullbacks

variable {C : Type*} [Category* C] [HasPullbacks C] {X Y Z R RZ YZ : C} {p : Y ⟶ X} {ζ : Z ⟶ X} {r : R ⟶ X} {a : YZ ⟶ Y} {pZ : YZ ⟶ Z}
  {b : RZ ⟶ R} {rZ : RZ ⟶ Z}

/-- The base change of a fibre product is the fibre product of the base changes. -/
lemma isPullback_fst_comp (ha : IsPullback a pZ p ζ) (hb : IsPullback b rZ r ζ) :
    ∃ c : pullback rZ pZ ⟶ pullback r p, IsPullback c (pullback.fst rZ pZ ≫ rZ) (pullback.fst r p ≫ r) ζ := by
  have h₁ : IsPullback (pullback.snd rZ pZ ≫ a) (pullback.fst rZ pZ) p (b ≫ r) := by
    rw [hb.w]
    exact (IsPullback.of_hasPullback rZ pZ).flip.paste_horiz ha
  have h₂ : IsPullback (pullback.snd r p) (pullback.fst r p) p r := (IsPullback.of_hasPullback r p).flip
  let c : pullback rZ pZ ⟶ pullback r p := pullback.lift (pullback.fst rZ pZ ≫ b) (pullback.snd rZ pZ ≫ a) (by
    rw [Category.assoc, ← h₁.w])
  have hc₁ : c ≫ pullback.snd r p = pullback.snd rZ pZ ≫ a := pullback.lift_snd _ _ _
  have hc₂ : c ≫ pullback.fst r p = pullback.fst rZ pZ ≫ b := pullback.lift_fst _ _ _
  have h₃ : IsPullback c (pullback.fst rZ pZ) (pullback.fst r p) b := by
    refine IsPullback.of_right (h₁₂ := pullback.snd r p) (h₂₂ := r) (v₁₃ := p) ?_ hc₂ h₂
    rw [hc₁]
    exact h₁
  exact ⟨c, h₃.paste_vert hb⟩

end Pullbacks

section Generic

variable {S : Scheme.{u}} [AlgebraicGeometry.IsIntegral S] [IsNormal S] [IsSepClosed S.functionField] [IsAffine S] {Z V Y : Scheme.{u}} {z : Z ⟶ S}
  {j : V ⟶ Z} {v : V ⟶ Spec S.functionField} (hj : IsPullback j v z (S.fromSpecStalk (genericPoint S))) (p : Y ⟶ Z) [IsProper p] [Surjective p]
  [LocallyOfFinitePresentation p] {L : Set ℕ}

include hj in
lemma extendsCoveringSections_fst {R : Scheme.{u}} (ρ : R ⟶ Z) (hρ : (ρ ≫ z).IsLocallyZeroAcyclic) :
    ExtendsCoveringSections (pullback.fst ρ j) :=
  extendsCoveringSections_generic hρ ((IsPullback.of_hasPullback ρ j).paste_vert hj)

include hj in
/-- Let `Z` be a scheme over a normal affine scheme `S` with separably closed function field. Suppose that the étale coverings of `Z` have sections. Let
`p : Y ⟶ Z` be proper and surjective, such that `Y` is locally `1`-aspherical over `S`, and `Y ×_Z Y`, `Y ×_Z Y ×_Z Y` are locally `0`-acyclic. Then the
generic fibre of `Z` is `1`-aspherical, if it is connected. -/
theorem isOneAspherical_generic_of_isProper [ConnectedSpace V] (h₁ : IsLocallyOneAspherical L (p ≫ z))
    (h₂ : (pullback.fst p p ≫ p ≫ z).IsLocallyZeroAcyclic)
    (h₃ : (pullback.fst (pullback.fst p p ≫ p) p ≫ (pullback.fst p p ≫ p) ≫ z).IsLocallyZeroAcyclic)
    (hsec : ∀ (X : Scheme.{u}) (b : X ⟶ Z) [IsFinite b] [Etale b] [Surjective b], ∃ σ : Z ⟶ X, σ ≫ b = 𝟙 Z) : IsOneAspherical L V := by
  refine isOneAspherical_of_forall_section fun Q _ hQ ↦ ?_
  have hfin : Finite (Aut Q) := hQ.1
  -- the torsor on the generic fibre of `Y`
  let C := Aut Q
  let YV := pullback p j
  let jY : YV ⟶ Y := pullback.fst p j
  let pV : YV ⟶ V := pullback.snd p j
  have hjY : IsPullback jY (pV ≫ v) (p ≫ z) (S.fromSpecStalk (genericPoint S)) := (IsPullback.of_hasPullback p j).paste_vert hj
  have hQe : Etale Q.hom := Q.prop.2
  have hQf : IsFinite Q.hom := Q.prop.1
  have hQf' : IsFinite (fEtObj Q).hom := Q.prop.1
  let MQ : TorsorModel (galoisTorsor Q) := torsorModelOfAction (isTorsorAction_aut Q)
  obtain ⟨PV, ΘV, hΘV⟩ := SectionMap.exists_torsor (isSheaf_locConstGroup V C) (isSheaf_locConstGroup YV C) (isInverseImage_lcMap C pV)
    (isGroupMap_lcMap C pV) (galoisTorsor Q)
  obtain ⟨MV⟩ := nonempty_torsorModel PV
  obtain ⟨d₁, hd₁⟩ := exists_isPullback_of_isEquivariant MQ MV hΘV
  -- it extends to `Y`
  obtain ⟨P, Θ, hΘ⟩ := exists_torsor_generic h₁ hjY (isSheaf_locConstGroup Y C) (isLocallyConstantLGroup_locConstGroup Y hQ)
    (isSheaf_locConstGroup YV C) (isInverseImage_lcMap C jY) (isGroupMap_lcMap C jY) PV
  obtain ⟨M⟩ := nonempty_torsorModel P
  obtain ⟨d₂, hd₂⟩ := exists_isPullback_of_isEquivariant M MV hΘ
  -- the covering of `Y`
  let q : M.E.left ⟶ Y := M.E.hom
  have hqe : Etale q := M.E.prop
  have hqf : IsFinite q := M.finite
  have hqs : Surjective q := M.isTorsorAction.surjective
  let e : Q.left ⟶ V := Q.hom
  have hd₁' : IsPullback d₁ MV.E.hom e pV := hd₁
  have hd₂' : IsPullback d₂ MV.E.hom q jY := hd₂
  have hYV : IsPullback jY pV p j := IsPullback.of_hasPullback p j
  have e₁ : IsPullback d₁ (MV.E.hom ≫ jY) (e ≫ j) p := hd₁'.paste_vert hYV.flip
  let θ : pullback (e ≫ j) p ≅ MV.E.left := (IsPullback.of_hasPullback (e ≫ j) p).isoIsPullback _ _ e₁
  have hθ₁ : θ.hom ≫ d₁ = pullback.fst (e ≫ j) p := IsPullback.isoIsPullback_hom_fst _ _ _ _
  have hθ₂ : θ.hom ≫ MV.E.hom ≫ jY = pullback.snd (e ≫ j) p := IsPullback.isoIsPullback_hom_snd _ _ _ _
  let w : pullback (e ≫ j) p ⟶ M.E.left := θ.hom ≫ d₂
  have hw₁ : w ≫ q = pullback.snd (e ≫ j) p := by rw [Category.assoc, hd₂'.w, hθ₂]
  have hw₂ : IsPullback w (pullback.fst (e ≫ j) p ≫ e) (q ≫ p) j := by
    have e₂ : IsPullback d₂ (MV.E.hom ≫ pV) (q ≫ p) j := hd₂'.paste_vert hYV
    refine IsPullback.of_iso e₂ θ.symm (Iso.refl _) (Iso.refl _) (Iso.refl _) ?_ ?_ ?_ ?_
    · simp [w]
    · have h₄ : MV.E.hom ≫ pV = d₁ ≫ e := hd₁'.w.symm
      simp only [Iso.refl_hom, Category.comp_id, Iso.symm_hom]
      rw [h₄, ← hθ₁, Category.assoc, Iso.inv_hom_id_assoc]
    · simp
    · simp
  -- the sections of étale coverings extend
  have hR₂ : ((pullback.snd (q ≫ p) p ≫ p) ≫ z).IsLocallyZeroAcyclic := by
    let ε : pullback (q ≫ p) p ⟶ pullback p p := pullback.map (q ≫ p) p p p q (𝟙 _) (𝟙 _) (by simp) (by simp)
    have hε : Etale ε := by
      have h₄ : IsPullback ε (pullback.fst (q ≫ p) p) (pullback.fst p p) q := by
        refine IsPullback.of_right (h₁₂ := pullback.snd p p) (h₂₂ := p) (v₁₃ := p) ?_ (pullback.lift_fst _ _ _)
          (IsPullback.of_hasPullback p p).flip
        have h₅ : ε ≫ pullback.snd p p = pullback.snd (q ≫ p) p := (pullback.lift_snd _ _ _).trans (Category.comp_id _)
        rw [h₅]
        exact (IsPullback.of_hasPullback (q ≫ p) p).flip
      exact MorphismProperty.of_isPullback h₄.flip hqe
    have h₄ : ε ≫ pullback.snd p p = pullback.snd (q ≫ p) p := (pullback.lift_snd _ _ _).trans (Category.comp_id _)
    have h₅ : (pullback.snd (q ≫ p) p ≫ p) ≫ z = ε ≫ pullback.fst p p ≫ p ≫ z := by
      rw [← h₄, Category.assoc, Category.assoc, ← pullback.condition_assoc]
    rw [h₅]
    exact h₂.comp_etale ε
  have hR₃ : ((pullback.snd (pullback.snd (q ≫ p) p ≫ p) p ≫ p) ≫ z).IsLocallyZeroAcyclic := by
    let ε : pullback (q ≫ p) p ⟶ pullback p p := pullback.map (q ≫ p) p p p q (𝟙 _) (𝟙 _) (by simp) (by simp)
    have hεs : ε ≫ pullback.snd p p = pullback.snd (q ≫ p) p := (pullback.lift_snd _ _ _).trans (Category.comp_id _)
    have hε : Etale ε := by
      have h₄ : IsPullback ε (pullback.fst (q ≫ p) p) (pullback.fst p p) q := by
        refine IsPullback.of_right (h₁₂ := pullback.snd p p) (h₂₂ := p) (v₁₃ := p) ?_ (pullback.lift_fst _ _ _)
          (IsPullback.of_hasPullback p p).flip
        rw [hεs]
        exact (IsPullback.of_hasPullback (q ≫ p) p).flip
      exact MorphismProperty.of_isPullback h₄.flip hqe
    have hεw : pullback.snd (q ≫ p) p ≫ p = ε ≫ pullback.fst p p ≫ p := by rw [← hεs, Category.assoc, pullback.condition]
    let ε' : pullback (pullback.snd (q ≫ p) p ≫ p) p ⟶ pullback (pullback.fst p p ≫ p) p :=
      pullback.map _ _ _ _ ε (𝟙 _) (𝟙 _) (by rw [Category.comp_id, hεw]) (by simp)
    have hε's : ε' ≫ pullback.snd (pullback.fst p p ≫ p) p = pullback.snd (pullback.snd (q ≫ p) p ≫ p) p :=
      (pullback.lift_snd _ _ _).trans (Category.comp_id _)
    have hε' : Etale ε' := by
      have h₄ : IsPullback ε' (pullback.fst (pullback.snd (q ≫ p) p ≫ p) p) (pullback.fst (pullback.fst p p ≫ p) p) ε := by
        refine IsPullback.of_right (h₁₂ := pullback.snd (pullback.fst p p ≫ p) p) (h₂₂ := pullback.fst p p ≫ p) (v₁₃ := p) ?_
          (pullback.lift_fst _ _ _) (IsPullback.of_hasPullback (pullback.fst p p ≫ p) p).flip
        rw [hε's, ← hεw]
        exact (IsPullback.of_hasPullback (pullback.snd (q ≫ p) p ≫ p) p).flip
      exact MorphismProperty.of_isPullback h₄.flip hε
    have h₅ : (pullback.snd (pullback.snd (q ≫ p) p ≫ p) p ≫ p) ≫ z =
        ε' ≫ pullback.fst (pullback.fst p p ≫ p) p ≫ (pullback.fst p p ≫ p) ≫ z := by
      rw [← hε's, Category.assoc, Category.assoc, ← pullback.condition_assoc]
    rw [h₅]
    exact h₃.comp_etale ε'
  have hQz : ((q ≫ p) ≫ z).IsLocallyZeroAcyclic := by
    rw [Category.assoc]
    exact h₁.isLocallyZeroAcyclic.comp_etale q
  exact exists_section_of_isPullback hw₁ hw₂ hqs (extendsCoveringSections_fst hj _ hQz) (extendsCoveringSections_fst hj _ hR₂)
    (extendsCoveringSections_fst hj _ hR₃) hsec

end Generic

end SGA.SGA1.ExposeXIII
