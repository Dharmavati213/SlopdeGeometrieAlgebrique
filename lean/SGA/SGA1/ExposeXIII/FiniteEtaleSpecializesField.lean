/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeV.MultiGalois
import SGA.SGA1.ExposeXIII.FiniteEtaleSpecializesProper
import StacksFrontier.AlgebraicGeometry.Limits.RelativeApproximation.Basic

/-!
# SGA 1, Exposé XIII, 3.2 2) in characteristic `0`: étale coverings over strictly henselian rings

Let `X` be a quasi-compact and quasi-separated scheme over a field `k` of characteristic `0`. Over a strictly henselian `k`-algebra `A`, the étale coverings of `X ⊗ A` and those of its
closed fibre are the same (`FiniteEtaleSpecializes`).

* `isEquivalence_pullback_of_disjoint`: a finite union of disjoint open parts.
* `finiteEtaleSpecializes_of_finiteType`: `k` algebraically closed, `X` of finite type.
* `finiteEtaleSpecializes_of_isAlgClosed`: `k` algebraically closed, any `X`. (`X` is a limit of schemes of finite type.)
* `finiteEtaleSpecializes_of_field`: any field `k` of characteristic `0`.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry Opposite IsLocalRing

-- See the comment in `SGA.Foundations.Etale.Functoriality`.
set_option backward.isDefEq.respectTransparency false

namespace SGA.SGA1.ExposeXIII

open SGA.SGA1.ExposeV (FEt)

section Disjoint

/-- If `P` is a finite union of disjoint open parts, and over each part `Q ⟶ P` gives an equivalence of the categories of étale coverings, then `Q ⟶ P` gives an equivalence. -/
theorem isEquivalence_pullback_of_disjoint {P Q : Scheme.{u}} (c : Q ⟶ P) {ι : Type u} [Finite ι] {U : ι → P.Opens} (hU : iSup U = ⊤)
    (hd : Pairwise (Function.onFun Disjoint U)) (h : ∀ i, (ExposeV.FEt.pullback (c ∣_ U i)).IsEquivalence) : (ExposeV.FEt.pullback c).IsEquivalence := by
  let V (i : ι) : Q.Opens := c ⁻¹ᵁ U i
  have hV : iSup V = ⊤ := by
    have h₁ : c ⁻¹ᵁ iSup U = iSup V := Scheme.Hom.preimage_iSup c U
    rw [← h₁, hU]
    rfl
  have hdV : Pairwise (Function.onFun Disjoint V) := fun i j hij ↦ by
    have h₁ := hd hij
    rw [Function.onFun, disjoint_iff] at h₁ ⊢
    have h₂ : V i ⊓ V j = c ⁻¹ᵁ (U i ⊓ U j) := rfl
    rw [h₂, h₁]
    rfl
  have hRU : (ExposeV.FEt.restrictFamily U).IsEquivalence := (ExposeV.FEt.equivPiOfDisjoint hU hd).isEquivalence_functor
  have hRV : (ExposeV.FEt.restrictFamily V).IsEquivalence := (ExposeV.FEt.equivPiOfDisjoint hV hdV).isEquivalence_functor
  let G : (∀ i, FEt (U i : Scheme.{u})) ⥤ ∀ i, FEt (V i : Scheme.{u}) := Functor.pi fun i ↦ ExposeV.FEt.pullback (c ∣_ U i)
  have hG : G.IsEquivalence := by
    have hf : G.Faithful := ⟨fun {X Y f g} hfg ↦ funext fun i ↦ (ExposeV.FEt.pullback (c ∣_ U i)).map_injective (congrFun hfg i)⟩
    have hfu : G.Full := ⟨fun {X Y} f ↦ ⟨fun i ↦ (ExposeV.FEt.pullback (c ∣_ U i)).preimage (f i), funext fun i ↦
      (ExposeV.FEt.pullback (c ∣_ U i)).map_preimage (f i)⟩⟩
    have he : G.EssSurj := ⟨fun Z ↦ ⟨fun i ↦ (ExposeV.FEt.pullback (c ∣_ U i)).objPreimage (Z i),
      ⟨Pi.isoMk fun i ↦ (ExposeV.FEt.pullback (c ∣_ U i)).objObjPreimageIso (Z i)⟩⟩⟩
    exact { }
  -- the square commutes
  let e (i : ι) : ExposeV.FEt.pullback c ⋙ ExposeV.FEt.pullback (V i).ι ≅ ExposeV.FEt.pullback (U i).ι ⋙ ExposeV.FEt.pullback (c ∣_ U i) :=
    (MorphismProperty.Over.pullbackComp (V i).ι c).symm ≪≫ MorphismProperty.Over.pullbackCongr (morphismRestrict_ι c (U i)).symm ≪≫
      MorphismProperty.Over.pullbackComp (c ∣_ U i) (U i).ι
  let E : ExposeV.FEt.pullback c ⋙ ExposeV.FEt.restrictFamily V ≅ ExposeV.FEt.restrictFamily U ⋙ G := NatIso.pi' fun i ↦ e i
  have h₁ : (ExposeV.FEt.pullback c ⋙ ExposeV.FEt.restrictFamily V).IsEquivalence := Functor.isEquivalence_of_iso E.symm
  exact Functor.isEquivalence_of_comp_right (ExposeV.FEt.pullback c) (ExposeV.FEt.restrictFamily V)

end Disjoint

section AlgClosed

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {X : Scheme.{u}} (sX : X ⟶ Spec (.of k)) [QuasiCompact sX] [QuasiSeparated sX]

/-- The étale coverings of `X ⊗ A`, for `X` of finite type over an algebraically closed field of characteristic `0` and a strictly henselian `A`. -/
theorem finiteEtaleSpecializes_of_finiteType [LocallyOfFiniteType sX] : FiniteEtaleSpecializes sX := by
  intro A _ _ _ K _ _ r p hp P Q a b hP c d hQ
  have hXc : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace sX
  have hXl : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian sX
  have hXn : IsNoetherian X := { toIsLocallyNoetherian := hXl, toCompactSpace := hXc }
  have hfin : Finite (_root_.ConnectedComponents X) := ExposeV.finite_connectedComponents_of_noetherianSpace X
  let C := ExposeV.connectedComponentOpens X
  let U (i : _root_.ConnectedComponents X) : P.Opens := a ⁻¹ᵁ C i
  have hU : iSup U = ⊤ := by
    have h₁ : a ⁻¹ᵁ iSup C = iSup U := Scheme.Hom.preimage_iSup a C
    rw [← h₁, ExposeV.iSup_connectedComponentOpens]
    rfl
  have hd : Pairwise (Function.onFun Disjoint U) := fun i j hij ↦ by
    have h₁ := ExposeV.pairwise_disjoint_connectedComponentOpens X hij
    rw [Function.onFun, disjoint_iff] at h₁ ⊢
    have h₂ : U i ⊓ U j = a ⁻¹ᵁ (C i ⊓ C j) := rfl
    rw [h₂]
    change a ⁻¹ᵁ (ExposeV.connectedComponentOpens X i ⊓ ExposeV.connectedComponentOpens X j) = ⊥
    rw [h₁]
    rfl
  refine isEquivalence_pullback_of_disjoint c hU hd fun i ↦ ?_
  have hCc : QuasiCompact ((C i).ι ≫ sX) := inferInstance
  have hCs : QuasiSeparated ((C i).ι ≫ sX) := inferInstance
  have hP' : IsPullback (a ∣_ C i) ((U i).ι ≫ b) ((C i).ι ≫ sX) r := (isPullback_morphismRestrict a (C i)).paste_vert hP
  have hQ' : IsPullback (c ∣_ U i) ((c ⁻¹ᵁ U i).ι ≫ d) ((U i).ι ≫ b) p := (isPullback_morphismRestrict c (U i)).paste_vert hQ
  exact finiteEtaleSpecializes_of_charZero ((C i).ι ≫ sX) r p hp _ _ hP' _ _ hQ'

/-- The étale coverings of `X ⊗ A`, for a quasi-compact and quasi-separated scheme `X` over an algebraically closed field of characteristic `0` and a strictly henselian `A`. -/
theorem finiteEtaleSpecializes_of_isAlgClosed : FiniteEtaleSpecializes sX := by
  intro A _ _ _ K _ _ r p hp P Q a b hP c d hQ
  have hXc : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace sX
  have hXs : QuasiSeparatedSpace X := quasiSeparatedSpace_of_quasiSeparated sX
  obtain ⟨I, _, _, _, D, t, π, hlim, hπ, hfp, hqc, haff⟩ := exists_isLimit_finitePresentation sX
  let κ : Cone D := Cone.mk X π
  let tt (i) : D.obj i ⟶ Spec (.of k) := t.app i
  have hstr {i j : Iᵒᵖ} (φ : i ⟶ j) : D.map φ ≫ tt j = tt i := (t.naturality φ).trans (Category.comp_id _)
  have hκ (i) : κ.π.app i ≫ tt i = sX := congrArg (fun m ↦ m.app i) hπ
  have haff' : ∀ {i j : Iᵒᵖ} (φ : i ⟶ j), IsAffineHom (D.map φ) := fun φ ↦ haff φ
  -- over `A`
  let D₁ := overBaseChangeDiagram D r tt hstr
  let c₁ : Cone D₁ := overBaseChangeCone κ r tt hstr sX hκ
  have hc₁ : IsLimit c₁ := isLimitOverBaseChangeCone κ hlim r tt hstr sX hκ
  let t₁ (i) : D₁.obj i ⟶ Spec (.of A) := pullback.fst r (tt i)
  have hstr₁ {i j : Iᵒᵖ} (φ : i ⟶ j) : D₁.map φ ≫ t₁ j = t₁ i := overBaseChangeDiagram_map_fst D r tt hstr φ
  have hκ₁ (i) : c₁.π.app i ≫ t₁ i = pullback.fst r sX := overBaseChangeCone_π_app_fst κ r tt hstr sX hκ i
  -- over `K`
  let D₂ := overBaseChangeDiagram D₁ p t₁ hstr₁
  let c₂ : Cone D₂ := overBaseChangeCone c₁ p t₁ hstr₁ (pullback.fst r sX) hκ₁
  have hc₂ : IsLimit c₂ := isLimitOverBaseChangeCone c₁ hc₁ p t₁ hstr₁ (pullback.fst r sX) hκ₁
  have haff₁ : ∀ {i j : Iᵒᵖ} (φ : i ⟶ j), IsAffineHom (D₁.map φ) := fun φ ↦ overBaseChangeDiagram_isAffineHom r tt hstr φ
  have haff₂ : ∀ {i j : Iᵒᵖ} (φ : i ⟶ j), IsAffineHom (D₂.map φ) := fun φ ↦ overBaseChangeDiagram_isAffineHom p t₁ hstr₁ φ
  have hq (i) : QuasiCompact (tt i) := (hfp i).2.1
  have hs (i) : QuasiSeparated (tt i) := (hfp i).2.2
  have hl (i) : LocallyOfFiniteType (tt i) := by
    have := (hfp i).1
    infer_instance
  have hcomp₁ (i) : CompactSpace (D₁.obj i) := QuasiCompact.compactSpace_of_compactSpace (t₁ i)
  have hqs₁ (i) : QuasiSeparatedSpace (D₁.obj i) := quasiSeparatedSpace_of_quasiSeparated (t₁ i)
  have hcomp₂ (i) : CompactSpace (D₂.obj i) := QuasiCompact.compactSpace_of_compactSpace (pullback.snd p (t₁ i))
  have hqs₂ (i) : QuasiSeparatedSpace (D₂.obj i) := quasiSeparatedSpace_of_quasiSeparated (pullback.snd p (t₁ i))
  -- at each stage the coverings are the same
  have hstage (i) : (finiteEtaleBaseChange ((overBaseChangeDiagramSnd D₁ p t₁ hstr₁).app i)).IsEquivalence :=
    finiteEtaleSpecializes_of_finiteType (tt i) r p hp (pullback.snd r (tt i)) (t₁ i) (IsPullback.of_hasPullback r (tt i)).flip _ _
      (IsPullback.of_hasPullback p (t₁ i)).flip
  have h₁ : (finiteEtaleBaseChange (pullback.snd p (pullback.fst r sX))).IsEquivalence := by
    have hff := nonempty_fullyFaithful_finiteEtaleBaseChange_of_isLimit hc₁ hc₂ (overBaseChangeDiagramSnd D₁ p t₁ hstr₁) (pullback.snd p (pullback.fst r sX))
      (fun i ↦ overBaseChangeCone_π_app_snd c₁ p t₁ hstr₁ (pullback.fst r sX) hκ₁ i)
      (fun i ↦ have := hstage i; ⟨Functor.FullyFaithful.ofFullyFaithful _⟩)
    have hes := essSurj_finiteEtaleBaseChange_of_isLimit (c₁ := c₁) hc₂ (overBaseChangeDiagramSnd D₁ p t₁ hstr₁) (pullback.snd p (pullback.fst r sX))
      (fun i ↦ overBaseChangeCone_π_app_snd c₁ p t₁ hstr₁ (pullback.fst r sX) hκ₁ i)
      (fun i ↦ have := hstage i; inferInstance)
    have := hff.some.full
    have := hff.some.faithful
    exact { }
  -- the two fibre products
  let m : P ⟶ pullback r sX := pullback.lift b a hP.w.symm
  have hm₁ : m ≫ pullback.fst r sX = b := pullback.lift_fst _ _ _
  have hm₂ : m ≫ pullback.snd r sX = a := pullback.lift_snd _ _ _
  have hmi : IsIso m := by
    have h₂ : m = (hP.flip.isoIsPullback _ _ (IsPullback.of_hasPullback r sX)).hom := by
      refine pullback.hom_ext ?_ ?_
      · rw [hm₁, IsPullback.isoIsPullback_hom_fst]
      · rw [hm₂, IsPullback.isoIsPullback_hom_snd]
    rw [h₂]
    infer_instance
  let n : Q ⟶ pullback p (pullback.fst r sX) := pullback.lift d (c ≫ m) (by rw [Category.assoc, hm₁, hQ.w])
  have hn₁ : n ≫ pullback.fst p _ = d := pullback.lift_fst _ _ _
  have hn₂ : n ≫ pullback.snd p _ = c ≫ m := pullback.lift_snd _ _ _
  have hQ' : IsPullback d (c ≫ m) p (pullback.fst r sX) := by
    have h₃ : IsPullback (c ≫ m) d (pullback.fst r sX) p := by
      refine IsPullback.of_iso hQ (Iso.refl _) (asIso m) (Iso.refl _) (Iso.refl _) ?_ ?_ ?_ ?_ <;> simp [hm₁]
    exact h₃.flip
  have hni : IsIso n := by
    have h₂ : n = (hQ'.isoIsPullback _ _ (IsPullback.of_hasPullback p (pullback.fst r sX))).hom := by
      refine pullback.hom_ext ?_ ?_
      · rw [hn₁, IsPullback.isoIsPullback_hom_fst]
      · rw [hn₂, IsPullback.isoIsPullback_hom_snd]
    rw [h₂]
    infer_instance
  have h₂ : (ExposeV.FEt.pullback (c ≫ m)).IsEquivalence := by
    rw [← hn₂]
    have : (ExposeV.FEt.pullback (pullback.snd p (pullback.fst r sX))).IsEquivalence := h₁
    have : (ExposeV.FEt.pullback n).IsEquivalence := (ExposeV.FEt.pullbackEquivalence (asIso n)).isEquivalence_inverse
    exact ExposeV.FEt.isEquivalence_pullback_comp _ _
  have h₃ : (ExposeV.FEt.pullback m).IsEquivalence := (ExposeV.FEt.pullbackEquivalence (asIso m)).isEquivalence_inverse
  exact ExposeV.FEt.isEquivalence_pullback_of_comp c m

end AlgClosed

section Field

/-- The property for `f` follows from the property for `f ≫ j`, if `j` is a monomorphism. -/
lemma finiteEtaleSpecializes_of_comp_mono {X Y Z : Scheme.{u}} {f : X ⟶ Y} {j : Y ⟶ Z} [Mono j] (h : FiniteEtaleSpecializes (f ≫ j)) : FiniteEtaleSpecializes f := by
  intro A _ _ _ K _ _ r p hp P Q a b hP c d hQ
  have h₁ : IsPullback r (𝟙 (Spec (.of A))) j (r ≫ j) := ⟨⟨(Category.id_comp _).symm⟩, ⟨PullbackCone.IsLimit.mk _ (fun s ↦ s.snd)
    (fun s ↦ by rw [← cancel_mono j, Category.assoc, s.condition]) (fun s ↦ Category.comp_id _) fun s m _ hm ↦ by rwa [Category.comp_id] at hm⟩⟩
  have h₂ : IsPullback a b (f ≫ j) (r ≫ j) := by
    have h₃ := hP.paste_vert h₁
    rwa [Category.comp_id] at h₃
  exact h (r ≫ j) p hp a b h₂ c d hQ

variable {k : Type u} [Field k] [CharZero k] {X : Scheme.{u}} (sX : X ⟶ Spec (.of k)) [QuasiCompact sX] [QuasiSeparated sX]

/-- **The étale coverings of `X ⊗ A`**, for a quasi-compact and quasi-separated scheme `X` over a field `k` of characteristic `0` and a strictly henselian `k`-algebra `A`: they are the
same as the étale coverings of the geometric closed fibre. (An algebraic closure of `k` maps to `A`.) -/
theorem finiteEtaleSpecializes_of_field : FiniteEtaleSpecializes sX := by
  intro A _ hA hAs K _ _ r p hp P Q a b hP c d hQ
  obtain ⟨α, rfl⟩ := Spec.map_surjective p
  have hαl : IsLocalHom α.hom := by
    have h₁ : PrimeSpectrum.comap α.hom (closedPoint K) = closedPoint A := hp
    exact (IsLocalRing.isLocalHom_iff_comap_closedPoint α.hom).2 h₁
  let ξ : Spec (.of K) ⟶ Spec (.of k) := Spec.map α ≫ r
  let R := ξ.strictLocalization
  have hAh : HenselianLocalRing (CommRingCat.of A) := hA
  obtain ⟨ψ, ⟨hψ, -⟩, -⟩ := ξ.existsUnique_lift_strictLocalization α r rfl (ξ.strictLocalizationToField_mem_range_of_isSepClosed α r rfl)
  -- the strict localization is an algebraically closed field
  let k' := ResidueField R
  have hbij : Function.Bijective (residue R) := ξ.bijective_residue_strictLocalization (Scheme.isField_stalk_spec k ξ.imagePoint)
  let ρ : R ⟶ .of k' := CommRingCat.ofHom (residue R)
  have hρ : IsIso ρ := (RingEquiv.ofBijective _ hbij).toCommRingCatIso.isIso_hom
  have hk' : IsSepClosed k' := inferInstance
  let θ : Spec (.of k') ⟶ Spec (.of k) := Spec.map ρ ≫ ξ.fromSpecStrictLocalization
  obtain ⟨τ, hτ⟩ := Spec.map_surjective θ
  have hc : CharZero k' := charZero_of_injective_ringHom τ.hom.injective
  have hk'a : IsAlgClosed k' := IsSepClosed.isAlgClosed_of_perfectField k'
  let r' : Spec (.of A) ⟶ Spec (.of k') := ψ ≫ inv (Spec.map ρ)
  have hr' : r' ≫ θ = r := by
    rw [Category.assoc, IsIso.inv_hom_id_assoc]
    exact hψ
  -- the base change to this field
  let a' : P ⟶ pullback sX θ := pullback.lift a (b ≫ r') (by rw [Category.assoc, hr', hP.w])
  have ha₁ : a' ≫ pullback.fst sX θ = a := pullback.lift_fst _ _ _
  have ha₂ : a' ≫ pullback.snd sX θ = b ≫ r' := pullback.lift_snd _ _ _
  have hP' : IsPullback a' b (pullback.snd sX θ) r' := by
    refine IsPullback.of_right (h₁₂ := pullback.fst sX θ) (h₂₂ := θ) (v₁₃ := sX) ?_ ha₂ (IsPullback.of_hasPullback sX θ)
    rw [ha₁, hr']
    exact hP
  exact finiteEtaleSpecializes_of_isAlgClosed (pullback.snd sX θ) r' (Spec.map α) hp a' b hP' c d hQ

end Field

end SGA.SGA1.ExposeXIII
