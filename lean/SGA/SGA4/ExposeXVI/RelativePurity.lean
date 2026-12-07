/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.Etale.FormallySmoothNoetherian
import SGA.Foundations.Etale.PurityRegularMorphism
import SGA.SGA1.ExposeI.FiberStalk
import SGA.SGA1.ExposeXIII.CoveringExtensionPurity
import SGA.SGA1.ExposeXIII.GaloisQuotientComparison
import SGA.SGA4.ExposeXVI.CoveringsDenseOpen
import SGA.SGA4.ExposeXVI.RelativePuritySections
import StacksFrontier.RingTheory.Henselian.PermanenceOfProperties.NormalityAndDimension

/-!
# SGA 4 XVI 3.3: relative purity

Let `f : X → S` be smooth, and `U ⊂ X` an open part, such that `X_s - U_s` has codimension at least two in `X_s` for every `s ∈ S`. Then the étale coverings of `X` are the same as
the étale coverings of `U`.

* `isEquivalence_fEtPullback_of_codim_two`: this is proved if `S` is noetherian, `X` is connected and quasi-compact over `S`, and there is a finite surjective morphism `T → S` where
  `T` is noetherian and normal. Such a `T` exists if `S` is excellent, for example if `S` is of finite type over a field or over `ℤ`.

The proof. Over `T` the local rings of `X_T` outside `U_T` are pure, so the coverings of `U_T` extend to `X_T`. Hence a covering of `U` becomes trivial on the part over `U` of every
strict localization of `X` (`hasSections_of_finite_cover`). So a Galois covering of `U` extends to `X`, and every covering is a quotient of a Galois covering.

SGA uses the local theorem XV 3.3 and induction on the dimension of `S`, for an excellent `S`, and then passes to every `S` by a limit.
-/

universe u

open CategoryTheory Limits Opposite AlgebraicGeometry IsLocalRing TensorProduct PreGaloisCategory

-- See the comment in `SGA.Foundations.Etale.Functoriality`.
set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace SGA.SGA4.ExposeXVI

open SGA.SGA1 SGA.SGA1.ExposeV
open SGA.SGA1.ExposeXIII hiding FEt

section Codimension

variable {X S U : Scheme.{u}}

/-- The codimension condition of XVI.3.3: for every `s ∈ S`, the closed part `X_s - U_s` of the fibre `X_s` has codimension at least two. It says that the local rings of `X_s` at the
points of `X_s - U_s` have dimension at least two. -/
def FibreCodimAtLeastTwo (f : X ⟶ S) (j : U ⟶ X) : Prop :=
  ∀ (s : S) (y : f.fiber s), f.fiberι s y ∉ Set.range j → 2 ≤ ringKrullDim ((f.fiber s).presheaf.stalk y)

variable {f : X ⟶ S} {j : U ⟶ X}

/-- The codimension condition is stable under a change of base. -/
theorem FibreCodimAtLeastTwo.of_isPullback (h : FibreCodimAtLeastTwo f j) {XT T UT : Scheme.{u}} {g : XT ⟶ X} {fT : XT ⟶ T} {n : T ⟶ S} (hsq : IsPullback g fT f n) {jT : UT ⟶ XT}
    (hj : g ⁻¹' Set.range j ⊆ Set.range jT) : FibreCodimAtLeastTwo fT jT := by
  intro t y hy
  let φ : fT.fiber t ⟶ f.fiber (n t) := pullback.map _ _ _ _ g (Spec.map (n.residueFieldMap t)) n hsq.w.symm (by simp)
  have hφ : IsPullback φ (fT.fiberToSpecResidueField t) (f.fiberToSpecResidueField (n t)) (Spec.map (n.residueFieldMap t)) :=
    isPullback_fiberToSpecResidueField_of_isPullback hsq t
  have hφι : φ ≫ f.fiberι (n t) = fT.fiberι t ≫ g := pullback.lift_fst _ _ _
  have hfl : Flat (Spec.map (n.residueFieldMap t)) := by
    rw [Flat.SpecMap_iff]
    let : Algebra (S.residueField (n t)) (T.residueField t) := (n.residueFieldMap t).hom.toAlgebra
    exact (inferInstance : Module.Flat (S.residueField (n t)) (T.residueField t))
  have hflφ : Flat φ := MorphismProperty.of_isPullback hφ.flip hfl
  have hy' : f.fiberι (n t) (φ y) ∉ Set.range j := by
    intro hc
    rw [← Scheme.Hom.comp_apply, hφι, Scheme.Hom.comp_apply] at hc
    exact hy (hj hc)
  refine (h (n t) (φ y) hy').trans ?_
  let : Algebra ((f.fiber (n t)).presheaf.stalk (φ y)) ((fT.fiber t).presheaf.stalk y) := (φ.stalkMap y).hom.toAlgebra
  have h₁ : Module.Flat ((f.fiber (n t)).presheaf.stalk (φ y)) ((fT.fiber t).presheaf.stalk y) := Flat.stalkMap φ y
  have h₂ : IsLocalHom (algebraMap ((f.fiber (n t)).presheaf.stalk (φ y)) ((fT.fiber t).presheaf.stalk y)) := inferInstanceAs (IsLocalHom (φ.stalkMap y).hom)
  have h₃ : Module.FaithfullyFlat ((f.fiber (n t)).presheaf.stalk (φ y)) ((fT.fiber t).presheaf.stalk y) := Module.FaithfullyFlat.of_flat_of_isLocalHom
  exact ringKrullDim_le_of_faithfullyFlat _ _

/-- The codimension condition for a smooth morphism: the open part is dense in the fibres, since the local rings at the generic points of the fibres are fields. -/
theorem FibreCodimAtLeastTwo.dense [Smooth f] (h : FibreCodimAtLeastTwo f j) (s : S) : Dense (f.fiberι s ⁻¹' Set.range j) := by
  have hs : Smooth (f.fiberToSpecResidueField s) := MorphismProperty.of_isPullback (IsPullback.of_hasPullback f (S.fromSpecResidueField s)) ‹Smooth f›
  have hred : ∀ z : f.fiber s, _root_.IsReduced ((f.fiber s).presheaf.stalk z) := fun z ↦ by
    have h₁ : IsRegularLocalRing ((f.fiber s).presheaf.stalk z) := ExposeII.isRegularLocalRing_stalk_of_smooth_field (S.residueField s) (f.fiberToSpecResidueField s) z
    have h₂ : IsDomain ((f.fiber s).presheaf.stalk z) := IsRegularLocalRing.isDomain _
    infer_instance
  have hr : AlgebraicGeometry.IsReduced (f.fiber s) := isReduced_of_isReduced_stalk _
  intro x
  let Z : Set (f.fiber s) := irreducibleComponent x
  obtain ⟨z, hz⟩ := QuasiSober.sober (isIrreducible_irreducibleComponent (x := x)) isClosed_irreducibleComponent
  have hzx : z ⤳ x := by
    rw [specializes_iff_mem_closure, hz.def]
    exact mem_irreducibleComponent
  have hfield : IsField ((f.fiber s).presheaf.stalk z) := by
    refine isField_stalk_of_closure_mem_irreducibleComponents _ z ?_
    rw [hz.def]
    exact irreducibleComponent_mem_irreducibleComponents x
  have hzU : z ∈ f.fiberι s ⁻¹' Set.range j := by
    by_contra hc
    have h₁ := h s z hc
    rw [ringKrullDim_eq_zero_of_isField hfield] at h₁
    exact absurd h₁ (by norm_num)
  exact hzx.mem_closed isClosed_closure (subset_closure hzU)

/-- XVI.3.3 for a normal base (SGA 2 XIV 1.20): let `f : X ⟶ S` be smooth, with `X` noetherian, `S` locally noetherian, and the local rings of `S` normal. Let `j : U ⟶ X` be an open
immersion which satisfies the codimension condition. Then the étale coverings of `U` extend to `X`. -/
theorem essSurj_fEtPullback_of_normal [Smooth f] [IsNoetherian X] [IsLocallyNoetherian S]
    (hS : ∀ s : S, IsDomain (S.presheaf.stalk s) ∧ IsIntegrallyClosed (S.presheaf.stalk s)) [IsOpenImmersion j] (h : FibreCodimAtLeastTwo f j) :
    (FEt.pullback j).EssSurj := by
  refine essSurj_finiteEtaleBaseChange_of_hasPurity j fun x hx ↦ ?_
  obtain ⟨s, y, rfl⟩ : ∃ (s : S) (y : f.fiber s), f.fiberι s y = x := by
    have h₁ : x ∈ Set.range (f.fiberι (f x)) := by
      rw [f.range_fiberι]
      rfl
    exact ⟨f x, h₁⟩
  let A := S.presheaf.stalk (f (f.fiberι s y))
  let B := X.presheaf.stalk (f.fiberι s y)
  let : Algebra A B := (f.stalkMap (f.fiberι s y)).hom.toAlgebra
  have hloc : IsLocalHom (algebraMap A B) := inferInstanceAs (IsLocalHom (f.stalkMap (f.fiberι s y)).hom)
  have hfs : Algebra.FormallySmooth A B := by
    have h₁ : f.fiberι s y ∈ f.smoothLocus := by
      rw [f.smoothLocus_eq_top]
      trivial
    exact Scheme.Hom.mem_smoothLocus.1 h₁
  obtain ⟨_, _⟩ := hS (f (f.fiberι s y))
  obtain ⟨hflat, hreg⟩ := Algebra.FormallySmooth.flat_and_isGeometricallyRegular (A := A) (B := B)
  have hdim : 2 ≤ ringKrullDim (ResidueField A ⊗[A] B) := by
    have h₁ : ringKrullDim (_root_.ClosedFibre A B) = ringKrullDim ((f.fiber s).presheaf.stalk y) := ringKrullDim_eq_of_ringEquiv (ExposeI.stalkFiberEquiv f s y)
    rw [← ringKrullDim_eq_of_ringEquiv (ClosedFibre.ringEquivTensorProduct A B), h₁]
    exact h s y fun hc ↦ hx hc
  exact hasPurity_of_flat_of_isGeometricallyRegular_of_isIntegrallyClosed (A := A) (B := B) (fun _ ↦ hdim) (one_le_two.trans hdim)

end Codimension

section Extension

variable {X S U : Scheme.{u}} {f : X ⟶ S} [Smooth f] {j : U ⟶ X} [IsOpenImmersion j] [QuasiCompact j]

variable (f) in
/-- In the situation of XVI.3.2, locally constant functions with finitely many values extend uniquely from the part over `U` to an étale scheme over `X`. -/
theorem bijective_constantRestrict_of_dense_fibres (hU : ∀ s : S, Dense (f.fiberι s ⁻¹' Set.range j)) (C : Type u) [Finite C] (W : X.Etale) :
    Function.Bijective (constantRestrict j C W) := by
  classical
  have hW : Etale W.hom := W.prop
  have key := existsUnique_isClopen_preimage_of_etale f j hU W.hom
  have hcl (d : LocallyConstant W.left C) (c : C) : IsClopen (d ⁻¹' {c}) := d.isLocallyConstant.isClopen_fiber c
  refine ⟨fun d d' hdd ↦ LocallyConstant.ext fun w ↦ ?_, fun d ↦ ?_⟩
  · let E := pullback.fst W.hom j ⁻¹' (d ⁻¹' {d w})
    have hE : IsClopen E := (hcl d (d w)).preimage (pullback.fst W.hom j).continuous
    have h₁ : pullback.fst W.hom j ⁻¹' (d' ⁻¹' {d w}) = E := by
      ext z
      have h₂ : d (pullback.fst W.hom j z) = d' (pullback.fst W.hom j z) := LocallyConstant.congr_fun hdd z
      change d' (pullback.fst W.hom j z) = d w ↔ d (pullback.fst W.hom j z) = d w
      rw [h₂]
    have h₃ := (key E hE).unique ⟨hcl d (d w), rfl⟩ ⟨hcl d' (d w), h₁⟩
    have h₄ : w ∈ d' ⁻¹' {d w} := h₃ ▸ (rfl : d w = d w)
    exact h₄.symm
  · let E (c : C) : Set ↥(pullback W.hom j) := d ⁻¹' {c}
    have hE (c : C) : IsClopen (E c) := d.isLocallyConstant.isClopen_fiber c
    choose D hD huniq using fun c ↦ key (E c) (hE c)
    -- the sets `D c` form a partition of `W`
    have hdisj (c c' : C) (w : W.left) (hw : w ∈ D c) (hw' : w ∈ D c') : c = c' := by
      by_contra hne
      have h₁ : pullback.fst W.hom j ⁻¹' (D c ∩ D c') = ∅ := by
        rw [Set.preimage_inter, (hD c).2, (hD c').2]
        refine Set.eq_empty_of_forall_notMem fun z hz ↦ hne ?_
        exact (show d z = c from hz.1).symm.trans hz.2
      have h₂ := (key ∅ isClopen_empty).unique ⟨(hD c).1.inter (hD c').1, h₁⟩ ⟨isClopen_empty, rfl⟩
      exact (h₂ ▸ (⟨hw, hw'⟩ : w ∈ D c ∩ D c') : w ∈ (∅ : Set W.left))
    have hcov (w : W.left) : ∃ c, w ∈ D c := by
      have h₁ : pullback.fst W.hom j ⁻¹' (⋃ c, D c) = Set.univ := by
        refine Set.eq_univ_of_forall fun z ↦ ?_
        rw [Set.preimage_iUnion]
        refine Set.mem_iUnion.2 ⟨d z, ?_⟩
        rw [(hD (d z)).2]
        rfl
      have h₂ := (key Set.univ isClopen_univ).unique ⟨isClopen_iUnion_of_finite fun c ↦ (hD c).1, h₁⟩ ⟨isClopen_univ, rfl⟩
      exact Set.mem_iUnion.1 (h₂ ▸ Set.mem_univ w : w ∈ ⋃ c, D c)
    choose g hg using hcov
    have hgf (c : C) : g ⁻¹' {c} = D c := by
      ext w
      exact ⟨fun h ↦ (show g w = c from h) ▸ hg w, fun h ↦ hdisj _ _ w (hg w) h⟩
    let g' : LocallyConstant W.left C := ⟨g, (IsLocallyConstant.iff_isOpen_fiber).2 fun c ↦ hgf c ▸ (hD c).1.isOpen⟩
    refine ⟨g', LocallyConstant.ext fun z ↦ ?_⟩
    have h₁ : z ∈ pullback.fst W.hom j ⁻¹' D (d z) := by
      rw [(hD (d z)).2]
      rfl
    exact hdisj _ _ _ (hg (pullback.fst W.hom j z)) h₁

/-- A non-empty étale scheme over `X` meets the open part `U`. -/
lemma nonempty_pullback_of_dense_fibres (hU : ∀ s : S, Dense (f.fiberι s ⁻¹' Set.range j)) (W : X.Etale) (w : W.left) : Nonempty ((Scheme.Etale.pullback j).obj W).left := by
  have hW : Etale W.hom := W.prop
  by_contra hne
  rw [not_nonempty_iff] at hne
  have h₁ := (existsUnique_isClopen_preimage_of_etale f j hU W.hom ∅ isClopen_empty).unique (y₁ := Set.univ) ⟨isClopen_univ, by
    refine Set.eq_empty_of_forall_notMem fun z ↦ ?_
    exact (hne.false z).elim⟩ ⟨isClopen_empty, rfl⟩
  exact (h₁ ▸ Set.mem_univ w : w ∈ (∅ : Set W.left))

include f in
/-- The open part `U` is connected, if `X` is connected. -/
lemma connectedSpace_of_dense_fibres [ConnectedSpace X] (hU : ∀ s : S, Dense (f.fiberι s ⁻¹' Set.range j)) : ConnectedSpace U := by
  have hd := denseRange_of_dense_fibres f j hU
  obtain ⟨x⟩ : Nonempty X := inferInstance
  have hne : Nonempty U := by
    have h₁ : (Set.range j).Nonempty := Dense.nonempty hd
    obtain ⟨_, y, -⟩ := h₁
    exact ⟨y⟩
  have hpre : PreconnectedSpace U := by
    rw [preconnectedSpace_iff_clopen]
    intro E hE
    obtain ⟨D, ⟨hD, hDE⟩, -⟩ := existsUnique_isClopen_preimage f j hU hE
    rcases isClopen_iff.1 hD with h | h
    · exact Or.inl (by rw [← hDE, h, Set.preimage_empty])
    · exact Or.inr (by rw [← hDE, h, Set.preimage_univ])
  exact { toPreconnectedSpace := hpre, toNonempty := hne }

/-- A Galois covering of `U` extends to `X`, if it becomes trivial on the part over `U` of every strict localization of `X`. -/
theorem exists_fEt_of_hasSections [ConnectedSpace U] (hU : ∀ s : S, Dense (f.fiberι s ⁻¹' Set.range j)) (Q : FEt U) [IsGalois Q]
    (h : ∀ (Ω : Type u) [Field Ω] [IsSepClosed Ω] (ξ : Spec (.of Ω) ⟶ X), HasSections (pullback.snd Q.hom (pullback.snd ξ.fromSpecStrictLocalization j))) :
    ∃ E : FEt X, Nonempty ((FEt.pullback j).obj E ≅ Q) := by
  have hfin : Finite (Aut Q) := inferInstance
  refine exists_fEt_of_forall_section Q (bijective_constantRestrict_of_dense_fibres f hU (Aut Q)) fun x ↦ ?_
  obtain ⟨W, w, hw, hs⟩ := exists_etale_section_of_hasSections (j := j) Q (fun W w ↦ nonempty_pullback_of_dense_fibres hU W w) (X.fromSpecAlgClosure x) (h _ _)
  exact ⟨W, w, hw.trans (imagePoint_fromSpecAlgClosure_eq x), hs⟩

omit [IsOpenImmersion j] [QuasiCompact j] in
/-- If all Galois coverings of `U` extend to `X`, then all coverings do. -/
theorem essSurj_fEtPullback_of_isGalois [ConnectedSpace X] [ConnectedSpace U] (hfull : (FEt.pullback j).Full)
    (h : ∀ (Q : FEt U) [IsGalois Q], ∃ E : FEt X, Nonempty ((FEt.pullback j).obj E ≅ Q)) : (FEt.pullback j).EssSurj := by
  obtain ⟨x⟩ : Nonempty U := inferInstance
  let Ω := AlgebraicClosure (U.residueField x)
  let a : Spec (.of Ω) ⟶ U := geometricPointAt U x
  let F' := FEt.fiber Ω a
  let F := FEt.fiber Ω (a ≫ j)
  let e : FEt.pullback j ⋙ F' ≅ F := FEt.pullbackFiberIso Ω j a
  have hsurj : Function.Surjective (autMap (FEt.pullback j) e) := ExposeX.surjective_map_of_full j Ω a
  refine ⟨fun E ↦ ?_⟩
  obtain ⟨E₀, hE₀, -⟩ := exists_obj_iso_of_quotient e (N := (⊥ : Subgroup (Aut F))) (by
      rw [Subgroup.coe_bot]
      exact isClosed_singleton)
    (fun σ ↦ by
      obtain ⟨σ', rfl⟩ := hsurj σ
      exact ⟨σ', by rw [inv_mul_cancel]; exact one_mem _⟩) E fun σ hσ y ↦ by
    -- the group acts trivially on the fibres of the coverings which extend
    rw [Subgroup.mem_bot] at hσ
    obtain ⟨Q, q, b, hQ, rfl⟩ := exists_hom_from_galois_of_fiber F' E y
    obtain ⟨Q₀, ⟨i⟩⟩ := h Q
    have h₁ (b₀ : F'.obj ((FEt.pullback j).obj Q₀)) : σ • b₀ = b₀ := by
      have h₂ := autMap_smul_iso e σ b₀
      rw [hσ, one_smul] at h₂
      have h₃ : Function.Injective (e.hom.app Q₀) := (ConcreteCategory.bijective_of_isIso (e.hom.app Q₀)).1
      exact (h₃ h₂).symm
    obtain ⟨b₀, rfl⟩ : ∃ b₀, F'.map i.hom b₀ = b := (ConcreteCategory.bijective_of_isIso (F'.map i.hom)).2 b
    rw [mulAction_naturality F' σ q, mulAction_naturality F' σ i.hom, h₁]
  exact ⟨E₀, hE₀⟩

end Extension

section Main

variable {X S U : Scheme.{u}} (f : X ⟶ S) [Smooth f] [QuasiCompact f] (j : U ⟶ X) [IsOpenImmersion j]

/-- **XVI.3.3** (relative purity): let `f : X ⟶ S` be smooth, and `j : U ⟶ X` an open immersion, such that `X_s - U_s` has codimension at least two in `X_s` for every `s ∈ S`. Then the
functor `X' ↦ X'|U` from the étale coverings of `X` to those of `U` is an equivalence of categories.

Differences from SGA: `S` is noetherian, and there is a finite surjective morphism `n : T ⟶ S` where `T` is locally noetherian and its local rings are normal domains (it exists if `S`
is excellent; if `S` is normal, take `T = S`); `X` is connected, and quasi-compact over `S`. SGA has any `S` and `X`. -/
theorem isEquivalence_fEtPullback_of_codim_two [IsNoetherian S] [ConnectedSpace X] {T : Scheme.{u}} (n : T ⟶ S) [IsFinite n] [Surjective n]
    (hT : ∀ t : T, IsDomain (T.presheaf.stalk t) ∧ IsIntegrallyClosed (T.presheaf.stalk t)) (h : FibreCodimAtLeastTwo f j) : (FEt.pullback j).IsEquivalence := by
  have hXl : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  have hXc : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace f
  have hjq : QuasiCompact j := inferInstance
  have hTl : IsLocallyNoetherian T := LocallyOfFiniteType.isLocallyNoetherian n
  have hTc : CompactSpace T := QuasiCompact.compactSpace_of_compactSpace n
  let fT : pullback f n ⟶ T := pullback.snd f n
  have hXTl : IsLocallyNoetherian (pullback f n) := LocallyOfFiniteType.isLocallyNoetherian fT
  have hXTc : CompactSpace ↥(pullback f n) := QuasiCompact.compactSpace_of_compactSpace fT
  have hXT : IsNoetherian (pullback f n) := {}
  have hU := fun s ↦ h.dense s
  have hUc : ConnectedSpace U := connectedSpace_of_dense_fibres hU
  obtain ⟨hfull, hfaith⟩ := full_faithful_fEtPullback_of_dense_fibres f j hU
  let jT : pullback j (pullback.fst f n) ⟶ pullback f n := pullback.snd j (pullback.fst f n)
  have hcod : FibreCodimAtLeastTwo fT jT := h.of_isPullback (IsPullback.of_hasPullback f n) (Scheme.Pullback.range_snd j (pullback.fst f n)).ge
  have hess : (FEt.pullback jT).EssSurj := essSurj_fEtPullback_of_normal hT hcod
  have hE : (FEt.pullback j).EssSurj := essSurj_fEtPullback_of_isGalois hfull fun Q _ ↦ by
    refine exists_fEt_of_hasSections hU Q fun Ω _ _ ξ ↦ ?_
    let QT := (FEt.pullback (pullback.fst j (pullback.fst f n))).obj Q
    exact hasSections_of_finite_cover f j hU Q n ((FEt.pullback jT).objPreimage QT) ((FEt.pullback jT).objObjPreimageIso QT) ξ
  exact { }

/-- **XVI.3.3** for a base `S` which is noetherian and whose local rings are normal domains. -/
theorem isEquivalence_fEtPullback_of_codim_two_of_normal [IsNoetherian S] [ConnectedSpace X]
    (hS : ∀ s : S, IsDomain (S.presheaf.stalk s) ∧ IsIntegrallyClosed (S.presheaf.stalk s)) (h : FibreCodimAtLeastTwo f j) : (FEt.pullback j).IsEquivalence :=
  isEquivalence_fEtPullback_of_codim_two f j (𝟙 S) hS h

end Main

end SGA.SGA4.ExposeXVI
