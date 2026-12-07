/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeXIII.ConstantGroupTorsor
import SGA.SGA1.ExposeXIII.GaloisQuotientTorsor
import SGA.SGA1.ExposeXIII.LocalAcyclicity
import SGA.SGA1.ExposeXIII.SpecializationGeneric
import SGA.SGA1.ExposeXIII.TameTorsorsNbhdFromBase

/-!
# SGA 1, Exposé XIII, 1.14: torsors on the generic fibre

Let `S` be affine, normal and integral with separably closed function field, `f : X ⟶ S` locally `1`-aspherical for a set `L` of primes, and `F` a
locally constant sheaf of `L`-groups on `X`.

* `IsLocallyConstantLGroup`: a locally constant sheaf of finite `L`-groups.
* `nonempty_section_of_isOneAspherical`: a torsor under a constant `L`-group on a `1`-aspherical scheme is trivial.
* `exists_torsor_generic`: every torsor under `F` on the generic fibre comes from a torsor on `X`.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry Opposite IsLocalRing PreGaloisCategory
open AlgebraicGeometry.Scheme (SectionMap ConstantGroup etalePullback etalePullbackTorsor etaleYoneda RestrictsBijectively)
open AlgebraicGeometry.Scheme.ConstantGroup (IsTorsorAction)

-- See the comment in `SGA.Foundations.Etale.Functoriality`.
set_option backward.isDefEq.respectTransparency false

namespace SGA.SGA1.ExposeXIII

section Def

variable {X : Scheme.{u}} (L : Set ℕ) (F : X.Etaleᵒᵖ ⥤ GrpCat.{u})

/-- A locally constant sheaf of finite `L`-groups. -/
def IsLocallyConstantLGroup : Prop :=
  ∀ x : X, ∃ (V : Scheme.{u}) (e : V ⟶ X) (_ : Etale e) (C : Type u) (_ : Group C), x ∈ Set.range e ∧ IsLGroup L C ∧
    Nonempty (ConstantGroup (restrictGroup F e) C)

variable {L F}

/-- The inverse image of a constant group, for a map of sections. -/
lemma nonempty_constantGroup_of_sectionMap {T T' : Scheme.{u}} {m : T' ⟶ T} {G : T.Etaleᵒᵖ ⥤ GrpCat.{u}} {G' : T'.Etaleᵒᵖ ⥤ GrpCat.{u}}
    {Φ : SectionMap m (G ⋙ forget GrpCat) (G' ⋙ forget GrpCat)} (H : Φ.IsInverseImage) (h : Φ.IsGroupMap) {C : Type u} [Group C]
    (γ : ConstantGroup G C) : Nonempty (ConstantGroup G' C) :=
  ⟨γ.inverseImage (H.isInverseImageMap_hom h)⟩

/-- A locally constant sheaf of finite groups is a locally constant sheaf of sets with finite values. -/
theorem IsLocallyConstantLGroup.isLocallyConstantFiniteSheaf (hL : IsLocallyConstantLGroup L F)
    (hF : Presieve.IsSheaf X.smallEtaleTopology (F ⋙ forget GrpCat)) : Scheme.IsLocallyConstantFiniteSheaf (groupSheaf hF) := by
  intro x
  obtain ⟨V, e, he, C, _, ⟨v, hv⟩, hC, ⟨γ⟩⟩ := hL x
  have := hC.1
  have h₁ := γ.isLocallyConstantFiniteSheaf (isSheaf_restrictGroup hF e)
  obtain ⟨W, w, hw, z, hz, E, hE, ⟨i⟩⟩ := (h₁.of_iso ((Scheme.etalePullbackIsoRestrict e).app (groupSheaf hF)).symm) v
  refine ⟨W, w ≫ e, inferInstance, z, ?_, E, hE, ⟨((Scheme.etalePullbackComp w e).app (groupSheaf hF)).symm ≪≫ i⟩⟩
  rw [Scheme.Hom.comp_apply, hz, hv]

/-- The inverse image of a locally constant sheaf of `L`-groups. -/
theorem IsLocallyConstantLGroup.inverseImage (hL : IsLocallyConstantLGroup L F) {X' : Scheme.{u}} {m : X' ⟶ X}
    {F' : X'.Etaleᵒᵖ ⥤ GrpCat.{u}} {Φ : SectionMap m (F ⋙ forget GrpCat) (F' ⋙ forget GrpCat)} (H : Φ.IsInverseImage) (h : Φ.IsGroupMap) :
    IsLocallyConstantLGroup L F' := by
  intro x'
  obtain ⟨V, e, he, C, _, ⟨v, hv⟩, hC, ⟨γ⟩⟩ := hL (m x')
  obtain ⟨z, -, hz⟩ := Scheme.Pullback.exists_preimage_pullback (f := e) (g := m) v x' hv
  have h₁ := H.restrict e (pullback.snd e m) (pullback.fst e m) pullback.condition
  have h₂ : SectionMap.IsGroupMap (G := restrictGroup F e) (G' := restrictGroup F' (pullback.snd e m)) _ :=
    h.restrict e (pullback.snd e m) (pullback.fst e m) pullback.condition
  exact ⟨_, pullback.snd e m, inferInstance, C, inferInstance, ⟨z, hz⟩, hC,
    nonempty_constantGroup_of_sectionMap (G := restrictGroup F e) (G' := restrictGroup F' (pullback.snd e m)) h₁ h₂ γ⟩

end Def

section Constant

variable {Z : Scheme.{u}} {C : Type u} [Group C] {E : Z.Etale} {ρ : C → (E ⟶ E)} (hρ : IsTorsorAction E ρ)

include hρ in
/-- The group acts transitively on the geometric points of a torsor. -/
lemma exists_comp_eq_of_isTorsorAction {Ω : Type u} [Field Ω] [IsSepClosed Ω] (e e' : Spec (.of Ω) ⟶ E.left) (h : e ≫ E.hom = e' ≫ E.hom) :
    ∃ c : C, e ≫ (ρ c).left = e' := by
  have hE : Etale E.hom := E.prop
  let U := Scheme.Etale.fibreProd E E
  let l : Spec (.of Ω) ⟶ U.left := pullback.lift e e' h
  have hl₁ : l ≫ (Scheme.Etale.fibreFst E E).left = e := pullback.lift_fst _ _ _
  have hl₂ : l ≫ (Scheme.Etale.fibreSnd E E).left = e' := pullback.lift_snd _ _ _
  obtain ⟨V, a, c, ⟨v, hv⟩, hc⟩ := hρ.exists_local (Scheme.Etale.fibreFst E E) (Scheme.Etale.fibreSnd E E) (l (closedPoint Ω))
  have hV : Etale V.hom := V.prop
  have hU : Etale U.hom := U.prop
  have ha : Etale a.left := by
    have h₁ : Etale (a.left ≫ U.hom) := by rw [MorphismProperty.Over.w a]; exact hV
    exact Etale.of_comp a.left U.hom
  obtain ⟨t, ht, -⟩ := Scheme.exists_fac_of_etale_of_isSepClosed a.left l v (hv.trans (congrArg l (Subsingleton.elim _ _)))
  refine ⟨c, ?_⟩
  have h₁ : a.left ≫ (Scheme.Etale.fibreSnd E E).left = a.left ≫ (Scheme.Etale.fibreFst E E).left ≫ (ρ c).left :=
    congrArg (fun r : V ⟶ E ↦ r.left) hc
  rw [← hl₁, ← hl₂, ← ht, Category.assoc, Category.assoc, Category.assoc]
  exact congrArg (t ≫ ·) h₁.symm

include hρ in
/-- The group acts freely on the geometric points of a torsor. -/
lemma eq_one_of_comp_eq {Ω : Type u} [Field Ω] (e : Spec (.of Ω) ⟶ E.left) (c : C) (h : e ≫ (ρ c).left = e) : c = 1 := by
  obtain ⟨V, a, ⟨v, -⟩, ha⟩ := exists_comp_eq_of_agree (ρ c) (𝟙 E) e (h.trans (Category.comp_id e).symm) (closedPoint Ω)
  exact hρ.eq_one v a c (ha.trans (Category.comp_id a))

/-- A torsor under a constant `L`-group on a scheme which is `1`-aspherical for `L` is trivial: case of a finite étale scheme with an action. -/
theorem nonempty_section_of_isTorsorAction {L : Set ℕ} (hC : IsLGroup L C) [IsFinite E.hom] (hρ : IsTorsorAction E ρ)
    (hZ : IsOneAspherical L Z) : Nonempty (Scheme.Etale.top Z ⟶ E) := by
  have hconn : ConnectedSpace Z := hZ.1
  have hE : Etale E.hom := E.prop
  have hCf : Finite C := hC.1
  obtain ⟨z₀⟩ : Nonempty Z := inferInstance
  let Ω := AlgebraicClosure (Z.residueField z₀)
  let x : Spec (.of Ω) ⟶ Z := ExposeV.geometricPointAt Z z₀
  let E₀ : FEt Z := MorphismProperty.Over.mk ⊤ E.hom ⟨‹_›, hE⟩
  let r (c : C) : E₀ ⟶ E₀ := MorphismProperty.Over.homMk (ρ c).left (MorphismProperty.Over.w (ρ c)) trivial
  let Φ := ExposeV.FEt.fiber Ω x
  -- a point of the fibre
  have hs : Surjective E.hom := hρ.surjective
  obtain ⟨e₁, he₁⟩ := hs.surj z₀
  obtain ⟨t, ht, -⟩ := Scheme.exists_fac_of_etale_of_isSepClosed E.hom x e₁ (he₁.trans
    ((Scheme.Hom.comp_apply _ _ _).trans (Scheme.fromSpecResidueField_apply z₀ _)).symm)
  obtain ⟨e, he⟩ := exists_fiberPoint_eq (E := E₀) t ht
  have hpt (c : C) (y : Φ.obj E₀) : ExposeV.FEt.fiberPoint Ω (Φ.map (r c) y) = ExposeV.FEt.fiberPoint Ω y ≫ (ρ c).left :=
    ExposeV.FEt.fiberPoint_map Ω (r c) y
  have hmul (c d : C) (y : Φ.obj E₀) : Φ.map (r (c * d)) y = Φ.map (r c) (Φ.map (r d) y) := by
    apply ExposeV.FEt.fiber_ext_point Ω
    rw [hpt, hpt, hpt, Category.assoc]
    have h₁ : (ρ (c * d)).left = (ρ d).left ≫ (ρ c).left := congrArg (fun a : E ⟶ E ↦ a.left) (hρ.mul c d)
    rw [h₁]
  have hex (y : Φ.obj E₀) : ∃ c : C, Φ.map (r c) e = y := by
    obtain ⟨c, hc⟩ := exists_comp_eq_of_isTorsorAction hρ (ExposeV.FEt.fiberPoint Ω e) (ExposeV.FEt.fiberPoint Ω y)
      ((ExposeV.FEt.fiberPoint_comp Ω e).trans (ExposeV.FEt.fiberPoint_comp Ω y).symm)
    exact ⟨c, ExposeV.FEt.fiber_ext_point Ω ((hpt c e).trans hc)⟩
  have hinj (c d : C) (h : Φ.map (r c) e = Φ.map (r d) e) : c = d := by
    have h₁ : Φ.map (r (d⁻¹ * c)) e = e := by
      rw [hmul, h, ← hmul, inv_mul_cancel]
      apply ExposeV.FEt.fiber_ext_point Ω
      rw [hpt]
      have h₂ : (ρ 1).left = 𝟙 _ := congrArg (fun a : E ⟶ E ↦ a.left) hρ.one
      rw [h₂]
      exact Category.comp_id _
    have h₂ := eq_one_of_comp_eq hρ (ExposeV.FEt.fiberPoint Ω e) (d⁻¹ * c) (by rw [← hpt, h₁])
    exact (inv_mul_eq_one.1 h₂).symm
  -- the homomorphism to the group
  choose φ hφ using fun σ : FundamentalGroup x ↦ hex (σ • e)
  let ψ : FundamentalGroup x →* Cᵐᵒᵖ := MonoidHom.mk' (fun σ ↦ MulOpposite.op (φ σ)) fun σ τ ↦ by
    change MulOpposite.op (φ (σ * τ)) = MulOpposite.op (φ τ * φ σ)
    congr 1
    apply hinj
    rw [hφ, mul_smul, ← hφ τ, mulAction_naturality, ← hφ σ, hmul]
  let _ : TopologicalSpace Cᵐᵒᵖ := ⊥
  have hdisc : DiscreteTopology Cᵐᵒᵖ := ⟨rfl⟩
  have hker : ψ.ker = MulAction.stabilizer (FundamentalGroup x) e := by
    ext σ
    rw [MonoidHom.mem_ker, MulAction.mem_stabilizer_iff]
    constructor
    · intro h
      have h₁ : φ σ = 1 := MulOpposite.op_injective h
      rw [← hφ σ, h₁]
      apply ExposeV.FEt.fiber_ext_point Ω
      rw [hpt]
      have h₂ : (ρ 1).left = 𝟙 _ := congrArg (fun a : E ⟶ E ↦ a.left) hρ.one
      rw [h₂]
      exact Category.comp_id _
    · intro h
      have h₁ : φ σ = 1 := hinj _ _ (by
        rw [hφ, h]
        apply ExposeV.FEt.fiber_ext_point Ω
        rw [hpt]
        have h₂ : (ρ 1).left = 𝟙 _ := congrArg (fun a : E ⟶ E ↦ a.left) hρ.one
        rw [h₂]
        exact (Category.comp_id _).symm)
      exact congrArg MulOpposite.op h₁
  have hcont : Continuous ψ := by
    refine continuous_of_continuousAt_one ψ ?_
    rw [ContinuousAt, map_one, nhds_discrete Cᵐᵒᵖ, Filter.tendsto_pure]
    have ho : IsOpen (ψ.ker : Set (FundamentalGroup x)) := by
      rw [hker]
      exact stabilizer_isOpen _ e
    exact Filter.mem_of_superset (ho.mem_nhds (one_mem ψ.ker)) fun σ hσ ↦ hσ
  have hCop : IsLGroup L Cᵐᵒᵖ := hC.of_injective (MulEquiv.inv' C).symm.toMonoidHom (MulEquiv.inv' C).symm.injective
  have hle := proLKernel_le_ker hCop ψ hcont
  have htriv := hZ.2 Ω x
  have hfix (σ : FundamentalGroup x) : σ • e = e := by
    have h₁ : σ ∈ proLKernel L (FundamentalGroup x) :=
      (QuotientGroup.eq_one_iff σ).1 (Subsingleton.elim (α := ProLQuotient L (FundamentalGroup x)) _ _)
    have h₂ := hle h₁
    rw [hker] at h₂
    exact h₂
  obtain ⟨τ, -⟩ := exists_section_of_fixed Φ e hfix
  let T₀ : FEt Z := MorphismProperty.Over.mk ⊤ (𝟙 Z) (ExposeV.finiteEtaleHom.id_mem _)
  let τ₀ : T₀ ⟶ E₀ := terminal.from T₀ ≫ τ
  exact ⟨MorphismProperty.Over.homMk τ₀.left (MorphismProperty.Over.w τ₀)⟩

/-- A torsor under a constant `L`-group on a scheme which is `1`-aspherical for `L` is trivial. -/
theorem nonempty_section_of_isOneAspherical {L : Set ℕ} {G : Z.Etaleᵒᵖ ⥤ GrpCat.{u}} (hG : Presieve.IsSheaf Z.smallEtaleTopology (G ⋙ forget GrpCat))
    (γ : ConstantGroup G C) (hC : IsLGroup L C) (hZ : IsOneAspherical L Z) (P : Torsor Z.smallEtaleTopology G) :
    Nonempty (P.obj.obj (op (Scheme.Etale.top Z))) := by
  have := hC.1
  obtain ⟨E, _, ρ, hρ, ε, -, -⟩ := exists_isTorsorAction γ hG P
  obtain ⟨s⟩ := nonempty_section_of_isTorsorAction hC hρ hZ
  exact ⟨ε _ s⟩

end Constant

section Generic

variable {S : Scheme.{u}} [AlgebraicGeometry.IsIntegral S] [IsNormal S] [IsSepClosed S.functionField] {X : Scheme.{u}} {f : X ⟶ S} {L : Set ℕ}
  (hf : IsLocallyOneAspherical L f) {Xη : Scheme.{u}} {j : Xη ⟶ X} {fη : Xη ⟶ Spec S.functionField}
  (hj : IsPullback j fη f (S.fromSpecStalk (genericPoint S)))

omit [AlgebraicGeometry.IsIntegral S] [IsNormal S] [IsSepClosed S.functionField] in
/-- A geometric point which is a monomorphism is algebraic. -/
lemma isAlgebraicPoint_of_mono {T : Scheme.{u}} {K : Type u} [Field K] (t : Spec (.of K) ⟶ T) [Mono t] : t.IsAlgebraicPoint := by
  let _ : Algebra (T.residueField t.imagePoint) K := t.residueFieldEmbedding.hom.toAlgebra
  have h : IsPurelyInseparable (T.residueField t.imagePoint) K := by
    rw [isPurelyInseparable_iff_subsingleton_emb, subsingleton_iff]
    intro σ₁ σ₂
    have key (σ : Field.Emb (T.residueField t.imagePoint) K) : Spec.map (CommRingCat.ofHom σ.toRingHom) ≫ t =
        Spec.map (CommRingCat.ofHom (algebraMap (T.residueField t.imagePoint) (AlgebraicClosure K))) ≫
          T.fromSpecResidueField t.imagePoint := by
      have h₁ : t.residueFieldEmbedding ≫ CommRingCat.ofHom σ.toRingHom =
          CommRingCat.ofHom (algebraMap (T.residueField t.imagePoint) (AlgebraicClosure K)) :=
        CommRingCat.hom_ext (RingHom.ext fun c ↦ σ.commutes c)
      rw [← h₁, Spec.map_comp, Category.assoc, t.fromSpecResidueField_eq]
    have h₂ := (cancel_mono t).1 ((key σ₁).trans (key σ₂).symm)
    have h₃ := Spec.map_injective h₂
    exact AlgHom.ext fun c ↦ congr(($h₃).hom c)
  exact fun c ↦ (IsPurelyInseparable.isIntegral (F := T.residueField t.imagePoint) (E := K)).isIntegral c

include hf hj in
/-- The fibre over the generic point of `S` of the strict localization of `X` at a geometric point is `1`-aspherical. -/
lemma isOneAspherical_generic_strictLocalization {Ω : Type u} [Field Ω] [IsSepClosed Ω] (y : Spec (.of Ω) ⟶ X) :
    IsOneAspherical L (pullback y.fromSpecStrictLocalization j) := by
  obtain ⟨t, ht⟩ := exists_generic_lift (y ≫ f)
  have hm := mono_fromSpecStrictLocalization (y ≫ f)
  have hgm : Mono (t ≫ (y ≫ f).fromSpecStrictLocalization) := by
    rw [ht]
    infer_instance
  have htm : Mono t := mono_of_mono t (y ≫ f).fromSpecStrictLocalization
  have halg : t.IsAlgebraicPoint := isAlgebraicPoint_of_mono t
  have h₁ : IsOneAspherical L (pullback (f.strictLocalizationMap y) t) := hf Ω y _ t halg
  have h₂ : IsPullback t (𝟙 _) (y ≫ f).fromSpecStrictLocalization (S.fromSpecStalk (genericPoint S)) := by
    have e₁ : IsPullback t (𝟙 _) (𝟙 _) t := IsPullback.of_vert_isIso ⟨by simp⟩
    have e₂ := e₁.paste_horiz (IsKernelPair.id_of_mono (y ≫ f).fromSpecStrictLocalization)
    rwa [Category.comp_id, ht] at e₂
  have h₃ := (IsPullback.of_hasPullback (f.strictLocalizationMap y) t).paste_vert h₂
  rw [Scheme.Hom.strictLocalizationMap_fromSpecStrictLocalization] at h₃
  have h₄ := (IsPullback.of_hasPullback y.fromSpecStrictLocalization j).paste_vert hj
  exact ObjectProperty.prop_of_iso (IsOneAspherical L) (h₃.isoIsPullback _ _ h₄) h₁

variable {F : X.Etaleᵒᵖ ⥤ GrpCat.{u}} (hF : Presieve.IsSheaf X.smallEtaleTopology (F ⋙ forget GrpCat)) (hL : IsLocallyConstantLGroup L F)
  {Fη : Xη.Etaleᵒᵖ ⥤ GrpCat.{u}} (hFη : Presieve.IsSheaf Xη.smallEtaleTopology (Fη ⋙ forget GrpCat))
  {Φ : SectionMap j (F ⋙ forget GrpCat) (Fη ⋙ forget GrpCat)} (HΦ : Φ.IsInverseImage) (hΦ : Φ.IsGroupMap)

omit [IsNormal S] [IsSepClosed S.functionField] in
include hj in
lemma isAffineHom_generic [IsAffine S] : IsAffineHom j := by
  have h₁ : IsAffineHom (S.fromSpecStalk (genericPoint S)) := inferInstance
  exact MorphismProperty.of_isPullback hj.flip h₁

variable [IsAffine S]

include hf hj hF hL hFη HΦ in
/-- The group on `X` and the one on the generic fibre have the same sections. -/
lemma bijective_family_generic (V : X.Etale) : Function.Bijective (Φ.family V) := by
  have hV : Etale V.hom := V.prop
  have hV' : Etale ((Scheme.Etale.pullback j).obj V).hom := ((Scheme.Etale.pullback j).obj V).prop
  refine (SectionMap.bijective_app_iff (A := groupSheaf hF) (A' := groupSheaf hFη) HΦ (W := V) (V := (Scheme.Etale.pullback j).obj V)
    (pullback.fst V.hom j) pullback.condition).2 ?_
  have hj' : IsPullback (pullback.fst V.hom j) (pullback.snd V.hom j ≫ fη) (V.hom ≫ f) (S.fromSpecStalk (genericPoint S)) :=
    (IsPullback.of_hasPullback V.hom j).paste_vert hj
  have haff := isAffineHom_generic hj'
  exact restrictsBijectively_generic (hf.isLocallyZeroAcyclic.comp_etale V.hom) hj'
    ((hL.isLocallyConstantFiniteSheaf hF).etalePullback V.hom).isLocallyConstantSheaf

include hf hj hL hFη HΦ hΦ in
/-- A torsor on the generic fibre has a section near each point of `X`. -/
lemma exists_section_nbhd_generic (Pη : Torsor Xη.smallEtaleTopology Fη) (x : X) :
    ∃ (W : X.Etale) (w : W.left), W.hom w = x ∧ Nonempty (Pη.obj.obj (op ((Scheme.Etale.pullback j).obj W))) := by
  have haff := isAffineHom_generic hj
  let y : Spec (.of (AlgebraicClosure (X.residueField x))) ⟶ X := ExposeV.geometricPointAt X x
  have hyx (z) : y z = x := (Scheme.Hom.comp_apply _ _ _).trans (Scheme.fromSpecResidueField_apply x _)
  let Z := pullback y.fromSpecStrictLocalization j
  let κ : Z ⟶ Xη := pullback.snd y.fromSpecStrictLocalization j
  have hZ : IsOneAspherical L Z := isOneAspherical_generic_strictLocalization hf hj y
  -- the group is constant on `Z`
  obtain ⟨V, e, _, C, _, ⟨v, hv⟩, hC, ⟨γ⟩⟩ := hL x
  obtain ⟨l, hl, -⟩ := Scheme.exists_fac_of_etale_of_isSepClosed e y v (hv.trans (hyx _).symm)
  obtain ⟨g, hg, -⟩ := Scheme.exists_lift_of_isStrictlyHenselian y.strictLocalizationToField y.fromSpecStrictLocalization e l
    (hl.trans y.toSpecStrictLocalization_fromSpecStrictLocalization.symm)
  have hZe : (pullback.fst y.fromSpecStrictLocalization j ≫ g) ≫ e = κ ≫ j := by rw [Category.assoc, hg, pullback.condition]
  have hFZ := Scheme.isSheaf_etalePullbackGroup κ hFη
  have H₁ := (HΦ.comp (SectionMap.isInverseImage_unitGroup (m := κ) hFη) (κ ≫ j) rfl).restrictSource e _ hZe
  have h₁ : SectionMap.IsGroupMap (G := restrictGroup F e) _ :=
    (hΦ.comp (SectionMap.isGroupMap_unitGroup (m := κ) hFη) (κ ≫ j) rfl).restrictSource e _ hZe
  obtain ⟨γZ⟩ := nonempty_constantGroup_of_sectionMap (G := restrictGroup F e) H₁ h₁ γ
  obtain ⟨σ⟩ := nonempty_section_of_isOneAspherical hFZ γZ hC hZ (etalePullbackTorsor κ hFη Pη)
  -- the section comes from a neighbourhood
  have hκ : κ = pullback.snd y.fromSpecStrictLocalization j ≫ 𝟙 Xη := (Category.comp_id _).symm
  let i : (etalePullback κ).obj Pη.toSheaf ≅ (etalePullback (pullback.snd y.fromSpecStrictLocalization j ≫ 𝟙 Xη)).obj Pη.toSheaf :=
    eqToIso (by rw [← hκ])
  obtain ⟨k, ⟨s⟩⟩ := nonempty_section_nbhd y j (𝟙 Xη) (A := Pη.toSheaf) (i.hom.hom.app _ σ)
  let r : (Scheme.Etale.pullback j).obj k.nbhd ⟶ Scheme.Etale.mk (nbhdSnd j k ≫ 𝟙 Xη) :=
    MorphismProperty.Over.homMk (𝟙 _) ((Category.id_comp _).trans (Category.comp_id _))
  obtain ⟨w, hw⟩ := imagePoint_mem_range_nbhd y k
  exact ⟨k.nbhd, w, hw.trans ((y.apply_eq_imagePoint (closedPoint _)).symm.trans (hyx _)), ⟨Pη.obj.map r.op s⟩⟩

include hf hj hF hL hFη HΦ hΦ in
/-- Let `S` be affine, normal and integral with separably closed function field, `f : X ⟶ S` locally `1`-aspherical for `L`, and `F` a locally
constant sheaf of `L`-groups on `X`. Every torsor under `F` on the generic fibre comes from a torsor on `X`. -/
theorem exists_torsor_generic (Pη : Torsor Xη.smallEtaleTopology Fη) :
    ∃ (P : Torsor X.smallEtaleTopology F) (Θ : SectionMap j P.obj Pη.obj), Φ.IsEquivariant Θ := by
  have hb := bijective_family_generic hf hj hF hL hFη HΦ
  -- the group is the direct image
  let ι : F ≅ (Scheme.Etale.pullback j).op ⋙ Fη := NatIso.ofComponents (fun W ↦
      (MulEquiv.ofBijective (hΦ.hom W.unop) (hb W.unop)).toGrpIso) fun {W W'} a ↦ by
    ext g
    exact (Φ.family_naturality a.unop g).symm
  -- the torsor has sections locally on `X`
  have hP : Pη.IsLocallyTrivialAlong X.smallEtaleTopology (Scheme.Etale.pullback j) := fun T ↦
    (Scheme.mem_smallEtaleTopology_iff _ _).2 fun t ↦ by
      obtain ⟨W, w, hw, ⟨s⟩⟩ := exists_section_nbhd_generic hf hj hL hFη HΦ hΦ Pη (T.hom t)
      obtain ⟨z, hz₁, -⟩ := Scheme.Pullback.exists_preimage_pullback (f := T.hom) (g := W.hom) t w hw.symm
      exact ⟨Scheme.Etale.fibreProd T W, Scheme.Etale.fibreFst T W, z,
        ⟨Pη.obj.map ((Scheme.Etale.pullback j).map (Scheme.Etale.fibreSnd T W)).op s⟩, hz₁⟩
  let P := Pη.pushforward (Scheme.Etale.pullback j) ι hP
  let Θ : SectionMap j P.obj Pη.obj := SectionMap.ofFamily (A := P.obj) (A' := Pη.obj) (fun W x ↦ x) fun W W' a x ↦ rfl
  refine ⟨P, Θ, fun W V k hk g x ↦ ?_⟩
  refine (Pη.map_smul' (Scheme.Etale.toPullback k hk).op (hΦ.hom W g) _).trans ?_
  exact congrArg (· • Θ.app k hk x) (Φ.map_family (Scheme.Etale.toPullback k hk) k hk (Scheme.Etale.toPullback_left_fst k hk) g)

end Generic

end SGA.SGA1.ExposeXIII
