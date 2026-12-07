/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeXI.FiniteEtaleGroups
import SGA.SGA1.ExposeXI.GroupSchemeSequence

/-!
# SGA 1, Exposé XI.5 `(*)`: the bijection is functorial, and comes from an equivalence

Let `S` be a connected scheme with a geometric point `s̄`. Let `G` be a finite étale group scheme over `S`.

* `existsUnique_isModHom_of_smul`: let `P` and `Q` be principal bundles under `G`. A morphism of étale coverings
  which is compatible with the actions of `G(s̄)` on the fibres comes from exactly one equivariant morphism
  `P ⟶ Q`. Together with `twistedOfTorsorObj_isTorsorObj_twisted` this says: principal bundles under `G` are the
  same as principal homogeneous `G(s̄)`-sets with a compatible action of `π₁(S, s̄)`.
* `h1EquivContH1_map`: the bijection `H¹(S, G) ≅ H¹(π₁(S, s̄), G(s̄))` is functorial in `G`.
-/

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj PreGaloisCategory
  AlgebraicGeometry Opposite

namespace SGA.SGA1.ExposeXI

section GroupTheory

/-- XI.5 `(*)`: the map of continuous cohomology sets given by an equivariant homomorphism of discrete
groups. -/
def ContH1.map {C : Type*} [Category* C] {F : C ⥤ FintypeCat.{u}} {G H : Type u} [Group G] [Group H]
    [MulDistribMulAction (Aut F) G] [MulDistribMulAction (Aut F) H] [TopologicalSpace G]
    [DiscreteTopology G] [TopologicalSpace H] (f : G →*[Aut F] H) (c : ContH1 F G) : ContH1 F H :=
  ⟨H1.map f c.1, by
    obtain ⟨φ, hφ, hc⟩ := c.2
    exact ⟨φ.map f, (continuous_of_discreteTopology (f := f)).comp hφ, by rw [← hc, H1.map_mk]⟩⟩

/-- An equivariant map of principal homogeneous sets, over a homomorphism `f : G → H`, sends the class
of the first to the class of the second. -/
theorem IsPrincipalHomogeneous.map_classOf_of_equivariant {Γ G H P Q : Type*} [Group Γ] [Group G]
    [Group H] [MulDistribMulAction Γ G] [MulDistribMulAction Γ H] [MulAction Γ P]
    [MulAction Gᵐᵒᵖ P] [MulAction Γ Q] [MulAction Hᵐᵒᵖ Q] (hP : IsPrincipalHomogeneous Γ G P)
    (hQ : IsPrincipalHomogeneous Γ H Q) (f : G →*[Γ] H) (u : P → Q)
    (hu : ∀ (σ : Γ) (p : P), u (σ • p) = σ • u p)
    (hu' : ∀ (g : G) (p : P), u (MulOpposite.op g • p) = MulOpposite.op (f g) • u p) :
    H1.map f hP.classOf = hQ.classOf := by
  let a := hP.nonempty.some
  rw [hP.classOf_eq a, hQ.classOf_eq (u a), H1.map_mk]
  congr 1
  refine Z1.ext (funext fun σ ↦ ?_)
  rw [Z1.map_apply]
  refine (hQ.diff_eq ?_).symm
  rw [← hu', hP.op_cocycleAt_smul, hu]

end GroupTheory

variable {S : Scheme.{u}} {Ω : Type u} [Field Ω] {s : Spec (.of Ω) ⟶ S}

section Points

variable {G H : Over S} [GrpObj G] [GrpObj H] [IsFiniteEtale G] [IsFiniteEtale H]

variable (s) in
/-- XI.5: a homomorphism of finite étale group schemes gives a homomorphism `G(s̄) → H(s̄)`, compatible with the
actions of `π₁(S, s̄)`. -/
noncomputable def ptsMonoidHom (φ : G ⟶ H) [IsMonHom φ] :
    Pts s G →*[Aut (ExposeV.FEt.fiber Ω s)] Pts s H :=
  { IsMonHom.monoidHom φ (Over.mk s) with
    map_smul' := fun σ g ↦ (smul_comp σ g φ).symm }

lemma ptsMonoidHom_apply (φ : G ⟶ H) [IsMonHom φ] (g : Pts s G) : ptsMonoidHom s φ g = g ≫ φ :=
  rfl

end Points

section Equivalence

variable [IsSepClosed Ω] [ConnectedSpace S] (G : Over S) [GrpObj G] [hG : IsFiniteEtale G]

/-- XI.5: let `P` and `Q` be principal bundles under `G`. A morphism of étale coverings which is compatible with
the actions of `G(s̄)` on the fibres at `s̄` comes from exactly one equivariant morphism `P ⟶ Q`. -/
theorem existsUnique_isModHom_of_smul {P Q : Over S} [ModObj G P] [ModObj G Q]
    (hP : IsTorsorObj (fpqc S) G P) (hQ : IsTorsorObj (fpqc S) G Q)
    (φ : (twistedOfTorsorObj (s := s) G hP).X ⟶ (twistedOfTorsorObj (s := s) G hQ).X)
    (hφ : ∀ (g : Pts s G) (x : (ExposeV.FEt.fiber Ω s).obj (twistedOfTorsorObj (s := s) G hP).X),
      (ExposeV.FEt.fiber Ω s).map φ ((twistedOfTorsorObj G hP).smul g x) =
        (twistedOfTorsorObj G hQ).smul g ((ExposeV.FEt.fiber Ω s).map φ x)) :
    ∃! f : P ⟶ Q, IsModHom G f ∧ homFEt (hX := finiteEtaleHom_of_isTorsorObj G hP)
      (hY := finiteEtaleHom_of_isTorsorObj G hQ) f = φ := by
  have hP' := finiteEtaleHom_of_isTorsorObj G hP
  have hQ' := finiteEtaleHom_of_isTorsorObj G hQ
  have : IsFiniteEtale P := ⟨hP'⟩
  have : IsFiniteEtale Q := ⟨hQ'⟩
  let e : P ⟶ Q := (MorphismProperty.Over.forget _ ⊤ S).map φ
  have hφe : φ = homFEt (hX := hP') (hY := hQ') e := by ext; rfl
  -- `e` commutes with the action on points.
  have key (g : Pts s G) (p : Pts s P) : (g • p) ≫ e = g • (p ≫ e) := by
    obtain ⟨x, rfl⟩ := (ptsEquiv P hP').surjective p
    have h₁ : (twistedOfTorsorObj (s := s) G hP).smul g⁻¹ x =
        (ptsEquiv P hP').symm (g⁻¹⁻¹ • ptsEquiv P hP' x) := rfl
    have h₂ := hφ g⁻¹ x
    rw [h₁, hφe] at h₂
    have h₃ : (g⁻¹⁻¹ • ptsEquiv P hP' x) ≫ e = g⁻¹⁻¹ • (ptsEquiv P hP' x ≫ e) := by
      have l := ptsEquiv_map hP' hQ' e ((ptsEquiv P hP').symm (g⁻¹⁻¹ • ptsEquiv P hP' x))
      rw [Equiv.apply_symm_apply] at l
      have r : ptsEquiv Q hQ' ((twistedOfTorsorObj (s := s) G hQ).smul g⁻¹
          ((ExposeV.FEt.fiber Ω s).map (homFEt e) x)) =
            g⁻¹⁻¹ • (ptsEquiv P hP' x ≫ e) := by
        change ptsEquiv Q hQ' ((ptsEquiv Q hQ').symm (g⁻¹⁻¹ • ptsEquiv Q hQ'
          ((ExposeV.FEt.fiber Ω s).map (homFEt e) x))) = _
        rw [Equiv.apply_symm_apply]
        exact congrArg _ (ptsEquiv_map hP' hQ' e x)
      exact l.symm.trans ((congrArg (ptsEquiv Q hQ') h₂).trans r)
    simpa using h₃
  refine ⟨e, ⟨⟨?_⟩, hφe.symm⟩, fun f hf ↦ ?_⟩
  · have : IsFiniteEtale (MonoidalLeftActionStruct.actionObj G P) :=
      (inferInstance : IsFiniteEtale (G ⊗ P))
    change (γ[G, P] : G ⊗ P ⟶ P) ≫ e = (G ◁ e) ≫ γ[G, Q]
    refine hom_ext_of_pts (s := s) fun w ↦ ?_
    have hw : w = lift (w ≫ fst G P) (w ≫ snd G P) :=
      CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp)
    rw [hw, ← Category.assoc, ← Category.assoc, lift_whiskerLeft]
    exact key _ _
  · have := hf.2.trans hφe
    exact Over.OverMorphism.ext (congrArg (fun k ↦ k.left) this)

end Equivalence

section Functoriality

attribute [local instance] instTopologicalSpacePts instDiscreteTopologyPts

variable [IsSepClosed Ω] [ConnectedSpace S] {G H : Over S} [GrpObj G] [GrpObj H]
  [IsFiniteEtale G] [IsFiniteEtale H] [IsAffineHom G.hom] [IsAffineHom H.hom]

omit [IsSepClosed Ω] [ConnectedSpace S] in
/-- A bundle `Q` under `H` whose class is the image of the class of a bundle `P` under `G` has an equivariant
morphism `P ⟶ Q`. -/
theorem exists_equivariant_of_class_eq {G H P Q : Over S} [GrpObj G] [GrpObj H] (φ : G ⟶ H)
    [IsMonHom φ] [ModObj G P] [ModObj H Q] (hP : IsTorsorObj (fpqc S) G P)
    (hQ : IsTorsorObj (fpqc S) H Q)
    (h : CategoryTheory.H1.map (yonedaGrpObjMap φ) (isSheaf_yonedaGrpObj H) hP.class = hQ.class) :
    ∃ f : P ⟶ Q, ∀ (T : Over S) (g : T ⟶ G) (p : T ⟶ P), (g • p) ≫ f = (g ≫ φ) • (p ≫ f) := by
  obtain ⟨ψ⟩ := (CategoryTheory.H1.map_class_eq_class_iff _ _ hP.torsor hQ.torsor).1 h
  let f : P ⟶ Q := Yoneda.fullyFaithful.preimage ψ.hom
  have hf : yoneda.map f = ψ.hom := Yoneda.fullyFaithful.map_preimage _
  refine ⟨f, fun T g p ↦ ?_⟩
  have key := ψ.map_smul (op T) g p
  rw [← hf] at key
  exact key

omit [IsFiniteEtale H] [IsAffineHom H.hom] in
/-- The class in `H¹(π₁, G(s̄))` of a principal bundle. -/
theorem h1EquivContH1_class {P : Over S} [ModObj G P] (hP : IsTorsorObj (fpqc S) G P) :
    (h1EquivContH1 (s := s) G hP.class).1 = (twistedOfTorsorObj (s := s) G hP).classOf := by
  change (twistedPrincipalH1Equiv (h1ToTwisted (s := s) G hP.class)).1 = _
  rw [h1ToTwisted_class]
  rfl

/-- XI.5 `(*)`: the bijection `H¹(S, G) ≅ H¹(π₁(S, s̄), G(s̄))` is functorial in `G`. -/
theorem h1EquivContH1_map (φ : G ⟶ H) [IsMonHom φ]
    (c : CategoryTheory.H1 (fpqc S) (yonedaGrpObj G)) :
    h1EquivContH1 (s := s) H
        (CategoryTheory.H1.map (yonedaGrpObjMap φ) (isSheaf_yonedaGrpObj H) c) =
      ContH1.map (ptsMonoidHom s φ) (h1EquivContH1 (s := s) G c) := by
  obtain ⟨P, _, hP, -, rfl⟩ := exists_isPrincipalBundle_of_mem_H1 c
  obtain ⟨Q, _, hQ, -, hc⟩ := hP.exists_associated φ
  obtain ⟨f, hf⟩ := exists_equivariant_of_class_eq φ hP.isTorsorObj hQ.isTorsorObj hc.symm
  have hP' := finiteEtaleHom_of_isTorsorObj G hP.isTorsorObj
  have hQ' := finiteEtaleHom_of_isTorsorObj H hQ.isTorsorObj
  have : IsFiniteEtale P := ⟨hP'⟩
  have : IsFiniteEtale Q := ⟨hQ'⟩
  rw [← hc]
  refine Subtype.ext ((h1EquivContH1_class (s := s) hQ.isTorsorObj).trans ?_)
  refine Eq.trans ?_ (congrArg (H1.map (ptsMonoidHom s φ))
    (h1EquivContH1_class (s := s) hP.isTorsorObj)).symm
  let _ := fiberRightAction (s := s) G P
  let _ := fiberRightAction (s := s) H Q
  symm
  refine IsPrincipalHomogeneous.map_classOf_of_equivariant
    (isPrincipalHomogeneous_fiber G P hP.isTorsorObj.isIso_leftSMul
      (nonempty_of_isTorsorObj G hP.isTorsorObj))
    (isPrincipalHomogeneous_fiber H Q hQ.isTorsorObj.isIso_leftSMul
      (nonempty_of_isTorsorObj H hQ.isTorsorObj)) (ptsMonoidHom s φ)
    ((ExposeV.FEt.fiber Ω s).map (homFEt (hX := hP') (hY := hQ') f))
    (fun σ x ↦ (mulAction_naturality (ExposeV.FEt.fiber Ω s) σ _ x).symm) fun g x ↦ ?_
  apply (ptsEquiv Q hQ').injective
  rw [ptsEquiv_fiberRightAction, ptsEquiv_map hP' hQ' f, ptsEquiv_map hP' hQ' f,
    ptsEquiv_fiberRightAction, hf, ← map_inv, ptsMonoidHom_apply]

end Functoriality

end SGA.SGA1.ExposeXI
