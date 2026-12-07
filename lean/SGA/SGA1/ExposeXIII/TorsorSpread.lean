/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.Etale.InverseImageRestrict
import SGA.Foundations.Etale.TorsorReduction
import SGA.Foundations.Etale.WeaklyEtaleBaseChange
import SGA.Foundations.Limits.EtaleNoetherianModel
import SGA.Foundations.Limits.EtaleSectionsGluing
import SGA.Foundations.Limits.PropertiesLimitSurjective
import SGA.SGA1.ExposeXIII.LocallyConstantGroupProper
import SGA.SGA1.ExposeXIII.CohomologicalPropernessQuotient

/-!
# Torsors on a limit of schemes

Let `K` be the limit of schemes `E_k`, all étale over `X`, and `F` a sheaf of groups on `X`.

* `exists_iso_of_isLimit`: two torsors on `X` whose inverse images on `K` are isomorphic are isomorphic on some `E_k`.
* `exists_torsor_of_isLimit`: every torsor on `K` under the inverse image of `F` is the inverse image of a torsor on some `E_k`.

Take for `E_k` the schemes `X ×_Y V`, with `V` an étale neighbourhood of a geometric point of `Y`. Then the two theorems together
say that the stalk of `R¹f_* F` is `H¹(X ×_Y Spec 𝒪^{sh}, F)` (`exists_torsor_of_strictLocalization`,
`exists_iso_of_strictLocalization`; SGA 1 XIII 2.1.2.1, SGA 4 VIII 5.2). SGA states this for the part `R¹_tame` of `R¹`.

The proof uses no cocycles. Let `P'` be the torsor, with a section over an étale covering `V' ⟶ K`. The covering comes from an
étale covering `v : V ⟶ E_k`. Then `F ⊂ v_* v^* F`, and `P'` embeds in the trivial torsor under `v'_* v'^* F'`. So `P'` is given by
a section of the sheaf of sets `(v_* v^* F)/F` on `K`, and such a section comes from some `E_l`.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry Opposite
open AlgebraicGeometry.Scheme (etalePullback etalePushforward etaleBaseChangeMap etaleUnitApp IsInverseImageMap
  isInverseImageMap_unit map_map_eq_of_comp_eq)

-- See the comment in `SGA.Foundations.Etale.Functoriality`.
set_option backward.isDefEq.respectTransparency false

namespace SGA.SGA1.ExposeXIII

section Embedding

variable {X K : Scheme.{u}} {q : K ⟶ X} {F : X.Etaleᵒᵖ ⥤ GrpCat.{u}}
  (hF : Presieve.IsSheaf X.smallEtaleTopology (F ⋙ forget GrpCat)) {F' : K.Etaleᵒᵖ ⥤ GrpCat.{u}}
  (hF' : Presieve.IsSheaf K.smallEtaleTopology (F' ⋙ forget GrpCat))
  {β : ∀ W : X.Etale, F.obj (op W) →* F'.obj (op ((Scheme.Etale.pullback q).obj W))}
  (HF : IsInverseImageMap q (F ⋙ forget GrpCat) (F' ⋙ forget GrpCat) fun W g ↦ β W g)
  (V : X.Etale)

instance etale_hom_of_etale (V : X.Etale) : Etale V.hom := V.prop

variable (q) in
/-- `W ×_X V' ⟶ W ×_X V`, as a map to the inverse image of `W ×_X V`. -/
noncomputable def coverProj (W : X.Etale) :
    (Scheme.Etale.map ((Scheme.Etale.pullback q).obj V).hom).obj
        ((Scheme.Etale.pullback ((Scheme.Etale.pullback q).obj V).hom).obj ((Scheme.Etale.pullback q).obj W)) ⟶
      (Scheme.Etale.pullback q).obj ((Scheme.Etale.map V.hom).obj ((Scheme.Etale.pullback V.hom).obj W)) :=
  (Scheme.Etale.map ((Scheme.Etale.pullback q).obj V).hom).map
      ((Scheme.Etale.baseChangeComparison
        (show pullback.fst V.hom q ≫ V.hom = pullback.snd V.hom q ≫ q from pullback.condition)).app W) ≫
    Scheme.Etale.squareProj (show pullback.fst V.hom q ≫ V.hom = pullback.snd V.hom q ≫ q from pullback.condition)
      ((Scheme.Etale.pullback V.hom).obj W)

/-- The map `(v_* v^* F)(W) → (v'_* v'^* F')(W ×_X K)`. -/
noncomputable def coverGroupMap (W : X.Etale) :
    (pushforwardGroup V.hom (restrictGroup F V.hom)).obj (op W) →*
      (pushforwardGroup ((Scheme.Etale.pullback q).obj V).hom
        (restrictGroup F' ((Scheme.Etale.pullback q).obj V).hom)).obj (op ((Scheme.Etale.pullback q).obj W)) :=
  (F'.map (coverProj q V W).op).hom.comp (β _)

include hF hF' HF in
/-- `v'_* v'^* F'` is the inverse image of `v_* v^* F`. -/
lemma isInverseImageMap_coverGroupMap [WeaklyEtale q] [QuasiCompact V.hom] [QuasiSeparated V.hom] :
    IsInverseImageMap q (pushforwardGroup V.hom (restrictGroup F V.hom) ⋙ forget GrpCat)
      (pushforwardGroup ((Scheme.Etale.pullback q).obj V).hom
        (restrictGroup F' ((Scheme.Etale.pullback q).obj V).hom) ⋙ forget GrpCat)
      (fun W g ↦ coverGroupMap (β := β) V W g) := by
  let v' := ((Scheme.Etale.pullback q).obj V).hom
  have w : pullback.fst V.hom q ≫ V.hom = v' ≫ q := pullback.condition
  have hsq : IsPullback (pullback.fst V.hom q) v' V.hom q := IsPullback.of_hasPullback V.hom q
  have := Scheme.isIso_etaleBaseChangeMap_of_weaklyEtale hsq
    (PresheafOfGroups.toSheaf (restrictGroup F V.hom) (isSheaf_restrictGroup hF V.hom))
  have H := IsInverseImageMap.pushforward (A := PresheafOfGroups.toSheaf (restrictGroup F V.hom) (isSheaf_restrictGroup hF V.hom))
    (A' := PresheafOfGroups.toSheaf (restrictGroup F' v') (isSheaf_restrictGroup hF' v'))
    (IsInverseImageMap.restrictSquare w HF) hsq.w
  refine Eq.mp ?_ H
  congr 1
  funext W g
  exact (Functor.map_comp_apply F' (Scheme.Etale.squareProj w _).op
    ((Scheme.Etale.map v').map ((Scheme.Etale.baseChangeComparison w).app W)).op (β _ g)).symm

include HF in
/-- The maps `F ⟶ v_* v^* F` and `F' ⟶ v'_* v'^* F'` are compatible. -/
lemma toPushforwardRestrict_coverGroupMap (W : X.Etale) (x : F.obj (op W)) :
    (toPushforwardRestrict (F := F') ((Scheme.Etale.pullback q).obj V).hom).app _ (β W x) =
      coverGroupMap (β := β) V W ((toPushforwardRestrict (F := F) V.hom).app (op W) x) := by
  let v' := ((Scheme.Etale.pullback q).obj V).hom
  let c : (Scheme.Etale.map V.hom).obj ((Scheme.Etale.pullback V.hom).obj W) ⟶ W :=
    (Scheme.Etale.mapPullbackAdj V.hom).counit.app W
  let c' := (Scheme.Etale.mapPullbackAdj v').counit.app ((Scheme.Etale.pullback q).obj W)
  have h₁ : β _ (F.map c.op x) = F'.map ((Scheme.Etale.pullback q).map c).op (β W x) := (HF.naturality c x).symm
  change F'.map c'.op (β W x) = F'.map (coverProj q V W).op (β _ (F.map c.op x))
  refine Eq.trans ?_ ((Functor.map_comp_apply F' ((Scheme.Etale.pullback q).map c).op (coverProj q V W).op (β W x)).trans
    (congrArg (F'.map (coverProj q V W).op) h₁.symm))
  refine congrArg (fun r : _ ⟶ (Scheme.Etale.pullback q).obj W ↦ F'.map r.op (β W x)) ?_
  refine MorphismProperty.Over.Hom.ext (pullback.hom_ext ?_ ?_)
  · have h₂ : ((Scheme.Etale.pullback q).map c).left ≫ pullback.fst W.hom q =
        pullback.fst ((Scheme.Etale.map V.hom).obj ((Scheme.Etale.pullback V.hom).obj W)).hom q ≫ c.left :=
      Scheme.Etale.pullback_map_left_fst q _
    have h₃ : c.left = pullback.fst W.hom V.hom := Scheme.Etale.mapPullbackAdj_counit_app_left _ _
    have h₄ : c'.left = pullback.fst (pullback.snd W.hom q) v' := Scheme.Etale.mapPullbackAdj_counit_app_left _ _
    have h₅ : (coverProj q V W).left ≫
        pullback.fst ((Scheme.Etale.map V.hom).obj ((Scheme.Etale.pullback V.hom).obj W)).hom q =
        Scheme.Etale.baseChangeComparisonHom (show pullback.fst V.hom q ≫ V.hom = v' ≫ q from pullback.condition) W.hom ≫
          pullback.fst ((Scheme.Etale.pullback V.hom).obj W).hom (pullback.fst V.hom q) :=
      (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (Scheme.Etale.squareProj_left_fst _ _))
    have h₆ := Scheme.Etale.baseChangeComparisonHom_fst_fst'
      (show pullback.fst V.hom q ≫ V.hom = v' ≫ q from pullback.condition) W
    refine Eq.trans ?_ (Category.assoc _ _ _).symm
    change c'.left ≫ pullback.fst W.hom q = (coverProj q V W).left ≫ ((Scheme.Etale.pullback q).map c).left ≫
      pullback.fst W.hom q
    rw [h₂, reassoc_of% h₅, h₃, h₄]
    exact h₆.symm
  · exact (MorphismProperty.Over.w c').trans (MorphismProperty.Over.w (coverProj q V W ≫ (Scheme.Etale.pullback q).map c)).symm

variable {V} {P' : Torsor K.smallEtaleTopology F'} (p' : P'.obj.obj (op ((Scheme.Etale.pullback q).obj V)))

/-- A torsor `P'` with a section over `V'` embeds in the trivial torsor under `v'_* v'^* F'`. -/
noncomputable def coverEmbedding : Torsor.HomOver (toPushforwardRestrict (F := F') ((Scheme.Etale.pullback q).obj V).hom) P'
    (Torsor.trivial K.smallEtaleTopology _ (isSheaf_pushforwardGroup (isSheaf_restrictGroup hF' _)
      ((Scheme.Etale.pullback q).obj V).hom)) where
  hom :=
    { app U := ↾fun p ↦ P'.diff
        (P'.obj.map (show (Scheme.Etale.map _).obj ((Scheme.Etale.pullback ((Scheme.Etale.pullback q).obj V).hom).obj U.unop) ⟶
          (Scheme.Etale.pullback q).obj V from MorphismProperty.Over.homMk
            ((Scheme.Etale.pullback ((Scheme.Etale.pullback q).obj V).hom).obj U.unop).hom rfl).op p')
        (P'.obj.map ((Scheme.Etale.mapPullbackAdj ((Scheme.Etale.pullback q).obj V).hom).counit.app U.unop).op p)
      naturality U U' a := ConcreteCategory.hom_ext _ _ fun p ↦ by
        let v' := ((Scheme.Etale.pullback q).obj V).hom
        let b := (Scheme.Etale.map v').map ((Scheme.Etale.pullback v').map a.unop)
        refine Eq.trans ?_ (P'.map_diff b.op _ _).symm
        refine congrArg₂ P'.diff ?_ ?_
        · refine Eq.trans ?_ (Functor.map_comp_apply P'.obj _ _ _)
          refine congrArg (fun r : _ ⟶ (Scheme.Etale.pullback q).obj V ↦ P'.obj.map r.op p') ?_
          exact MorphismProperty.Over.Hom.ext (MorphismProperty.Over.w ((Scheme.Etale.pullback v').map a.unop)).symm
        · refine (Functor.map_comp_apply P'.obj _ _ _).symm.trans (Eq.trans ?_ (Functor.map_comp_apply P'.obj _ _ _))
          exact congrArg (fun r : _ ⟶ U.unop ↦ P'.obj.map r.op p)
            ((Scheme.Etale.mapPullbackAdj v').counit.naturality a.unop).symm }
  map_smul U g p := by
    refine (congrArg (P'.diff _) (P'.map_smul' _ g p)).trans ?_
    exact P'.diff_smul_right _ _ _

include HF hF hF' p' in
/-- Let `P'` be a torsor on `K` with a section over the inverse image of an étale covering `V` of `X`. There are a sheaf of sets
`A` on `X` and a section of its inverse image on `K`, such that `P'` comes from a torsor where this section comes from a section
of `A`. -/
theorem exists_quotientSection [WeaklyEtale q] [QuasiCompact V.hom] [QuasiSeparated V.hom] [Surjective V.hom] :
    ∃ (A : Sheaf X.smallEtaleTopology (Type u)) (x' : ∀ U, ((etalePullback q).obj A).obj.obj U),
      (∀ ⦃U U' : K.Etaleᵒᵖ⦄ (f : U ⟶ U'), ((etalePullback q).obj A).obj.map f (x' U) = x' U') ∧
      ∀ (E : X.Etale) (x : A.obj.obj (op E)) (N : K.Etale) (k : N ⟶ (Scheme.Etale.pullback q).obj E),
        x' (op N) = ((etalePullback q).obj A).obj.map k.op (etaleUnitApp q A E x) →
        ∃ (P : Torsor E.left.smallEtaleTopology (restrictGroup F E.hom))
          (θ : ∀ W : E.left.Etale, P.obj.obj (op W) →
            P'.obj.obj (op ((Scheme.Etale.map N.hom).obj ((Scheme.Etale.pullback (leftProj k)).obj W)))),
          (∀ ⦃W W' : E.left.Etale⦄ (ψ : W' ⟶ W) (p : P.obj.obj (op W)),
            P'.obj.map ((Scheme.Etale.map N.hom).map ((Scheme.Etale.pullback (leftProj k)).map ψ)).op (θ W p) =
              θ W' (P.obj.map ψ.op p)) ∧
          ∀ (W : E.left.Etale) (g : F.obj (op ((Scheme.Etale.map E.hom).obj W))) (p : P.obj.obj (op W)),
            θ W ((show (restrictGroup F E.hom).obj (op W) from g) • p) =
              F'.map (leftProjProj k W).op (β _ g) • θ W p := by
  let v' := ((Scheme.Etale.pullback q).obj V).hom
  have hv' : Surjective v' := MorphismProperty.of_isPullback (P := @Surjective) (IsPullback.of_hasPullback V.hom q) inferInstance
  let G := pushforwardGroup V.hom (restrictGroup F V.hom)
  let G' := pushforwardGroup v' (restrictGroup F' v')
  have hG : Presieve.IsSheaf X.smallEtaleTopology (G ⋙ forget GrpCat) :=
    isSheaf_pushforwardGroup (isSheaf_restrictGroup hF V.hom) V.hom
  have hG' : Presieve.IsSheaf K.smallEtaleTopology (G' ⋙ forget GrpCat) :=
    isSheaf_pushforwardGroup (isSheaf_restrictGroup hF' v') v'
  let φ : F ⟶ G := toPushforwardRestrict (F := F) V.hom
  let φ' : F' ⟶ G' := toPushforwardRestrict (F := F') v'
  have hφ := injective_toPushforwardRestrict (F := F) hF V.hom
  have hφ' := injective_toPushforwardRestrict (F := F') hF' v'
  let Q := Torsor.trivial X.smallEtaleTopology G hG
  let Q' := Torsor.trivial K.smallEtaleTopology G' hG'
  have HG : IsInverseImageMap q Q.toSheaf.obj Q'.toSheaf.obj (fun W g ↦ coverGroupMap (β := β) V W g) :=
    isInverseImageMap_coverGroupMap hF hF' HF V
  obtain ⟨A, π, hA⟩ := Q.exists_isQuotient (φ := φ) hφ hF
  let πs : Q.toSheaf ⟶ A := ObjectProperty.homMk (P := Presheaf.IsSheaf _) π
  have hA' : Torsor.IsQuotient φ' Q' ((etalePullback q).obj A) (HG.lift πs).hom :=
    Torsor.IsQuotient.inverseImage (α := fun W ↦ coverGroupMap (β := β) V W) HF hφ' hF'
      (toPushforwardRestrict_coverGroupMap HF V) HG (fun W g x ↦ map_mul (coverGroupMap (β := β) V W) g x) hA
  let ι' : Torsor.HomOver φ' P' Q' := coverEmbedding hF' p'
  obtain ⟨x', hx', hP⟩ := hA'.exists_section ι'
  refine ⟨A, x', hx', fun E x N k hx ↦ ?_⟩
  have hA₁ := hA.restrict E.left.smallEtaleTopology (Scheme.Etale.map E.hom)
  let P := hA₁.fiberTorsor (fun U ↦ hφ _) (sectionOver A E x) (map_sectionOver A E x)
  let U₀ (W : E.left.Etale) : K.Etale := (Scheme.Etale.map N.hom).obj ((Scheme.Etale.pullback (leftProj k)).obj W)
  let τ (W : E.left.Etale) (γ : G.obj (op ((Scheme.Etale.map E.hom).obj W))) : G'.obj (op (U₀ W)) :=
    G'.map (leftProjProj k W).op (coverGroupMap (β := β) V _ γ)
  have hτ (W : E.left.Etale) (γ : P.obj.obj (op W)) : (HG.lift πs).hom.app (op (U₀ W)) (τ W γ.1) = x' (op (U₀ W)) := by
    have e₁ : (HG.lift πs).hom.app (op (U₀ W)) (τ W γ.1) =
        ((etalePullback q).obj A).obj.map (leftProjProj k W).op (etaleUnitApp q A _ (π.app _ γ.1)) :=
      (NatTrans.naturality_apply (HG.lift πs).hom (leftProjProj k W).op (coverGroupMap (β := β) V _ γ.1)).trans
        (congrArg _ (HG.lift_app πs _ γ.1))
    let r : (Scheme.Etale.map E.hom).obj W ⟶ E := MorphismProperty.Over.homMk W.hom rfl
    let l : U₀ W ⟶ N := MorphismProperty.Over.homMk ((Scheme.Etale.pullback (leftProj k)).obj W).hom rfl
    have e₂ : leftProjProj k W ≫ (Scheme.Etale.pullback q).map r = l ≫ k := by
      have h₁ : ((Scheme.Etale.pullback q).map r).left ≫ pullback.fst E.hom q =
          pullback.fst ((Scheme.Etale.map E.hom).obj W).hom q ≫ W.hom := pullback.lift_fst _ _ _
      have h₂ : ((Scheme.Etale.pullback q).map r).left ≫ pullback.snd E.hom q =
          pullback.snd ((Scheme.Etale.map E.hom).obj W).hom q := pullback.lift_snd _ _ _
      have h₃ : k.left ≫ pullback.snd E.hom q = N.hom := MorphismProperty.Over.w k
      refine MorphismProperty.Over.Hom.ext (pullback.hom_ext ?_ ?_)
      · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) h₁).trans ?_)
        refine ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ W.hom) (leftProjProj_left_fst k W))).trans ?_
        exact (pullback.condition (f := W.hom) (g := leftProj k)).trans (Category.assoc _ _ _).symm
      · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) h₂).trans ?_)
        refine (leftProjProj_left_snd k W).trans ?_
        exact ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) h₃)).symm
    have e₃ : π.app (op ((Scheme.Etale.map E.hom).obj W)) γ.1 = A.obj.map r.op x := γ.2
    refine e₁.trans ((congrArg (fun z ↦ ((etalePullback q).obj A).obj.map (leftProjProj k W).op (etaleUnitApp q A _ z))
      e₃).trans ?_)
    rw [← hx' l.op, hx, ← Functor.map_comp_apply, ← op_comp, ← e₂, op_comp, Functor.map_comp_apply]
    exact congrArg _ ((isInverseImageMap_unit q A).naturality r x).symm
  have hp (W : E.left.Etale) (γ : P.obj.obj (op W)) : ∃! p : P'.obj.obj (op (U₀ W)), ι'.hom.app _ p = τ W γ.1 :=
    hA'.exists_of_app_eq hφ' ι' hx' hP (τ W γ.1) (hτ W γ)
  choose p hp hpu using hp
  refine ⟨P, p, fun W W' ψ γ ↦ hpu W' _ _ ?_, fun W g γ ↦ (hpu W _ _ ?_).symm⟩
  · refine (NatTrans.naturality_apply ι'.hom ((Scheme.Etale.map N.hom).map ((Scheme.Etale.pullback (leftProj k)).map ψ)).op
      (p W γ)).trans ?_
    refine (congrArg (Q'.obj.map _) (hp W γ)).trans ?_
    change G'.map _ (G'.map (leftProjProj k W).op (coverGroupMap (β := β) V _ γ.1)) = τ W' (G.map _ γ.1)
    refine (map_map_eq_of_comp_eq (A := G' ⋙ forget GrpCat) (leftProjProj_naturality k ψ) _).trans ?_
    exact congrArg (G'.map (leftProjProj k W').op) (HG.naturality ((Scheme.Etale.map E.hom).map ψ) γ.1)
  · refine (ι'.map_smul (op (U₀ W)) _ _).trans ?_
    refine (congrArg _ (hp W γ)).trans ?_
    have h₁ : φ'.app (op (U₀ W)) (F'.map (leftProjProj k W).op (β _ g)) =
        G'.map (leftProjProj k W).op (coverGroupMap (β := β) V _ (φ.app _ g)) := by
      rw [NatTrans.naturality_apply]
      exact congrArg _ (toPushforwardRestrict_coverGroupMap HF V _ g)
    rw [h₁]
    change G'.map (leftProjProj k W).op (coverGroupMap (β := β) V _ (φ.app _ g)) * G'.map (leftProjProj k W).op
      (coverGroupMap (β := β) V _ γ.1) = G'.map (leftProjProj k W).op (coverGroupMap (β := β) V _
        (φ.app _ g * (show G.obj (op ((Scheme.Etale.map E.hom).obj W)) from γ.1)))
    rw [map_mul, map_mul]

end Embedding

section Limit

variable {I : Type u} [Category.{u} I] [IsCofiltered I] {E : I ⥤ Scheme.{u}} [∀ {i j} (f : i ⟶ j), IsAffineHom (E.map f)]
  [∀ i, CompactSpace (E.obj i)] [∀ i, QuasiSeparatedSpace (E.obj i)] {c : Cone E} (hc : IsLimit c)
  {X : Scheme.{u}} (t : E ⟶ (Functor.const I).obj X) [∀ k, Etale (t.app k)] {p : c.pt ⟶ X} (hp : ∀ k, c.π.app k ≫ t.app k = p)

include hc hp in
/-- Sections of the inverse image on a limit of a sheaf of sets come from some `E_l`. -/
lemma exists_section_of_isLimit (A : Sheaf X.smallEtaleTopology (Type u))
    (x' : ((etalePullback p).obj A).obj.obj (op (Scheme.Etale.top c.pt))) :
    ∃ (l : I) (x : A.obj.obj (op (Scheme.Etale.mk (t.app l))))
      (κ : Scheme.Etale.top c.pt ⟶ (Scheme.Etale.pullback p).obj (Scheme.Etale.mk (t.app l))),
      x' = ((etalePullback p).obj A).obj.map κ.op (etaleUnitApp p A _ x) ∧ leftProj κ = c.π.app l := by
  obtain ⟨l, x, hx⟩ := Scheme.exists_toLimitSections_eq (t := t) (p := p) A hp hc x'
  exact ⟨l, x, Scheme.LimitSections.limitSection t hp l, hx.symm, pullback.lift_fst _ _ _⟩

variable {F : X.Etaleᵒᵖ ⥤ GrpCat.{u}} (hF : Presieve.IsSheaf X.smallEtaleTopology (F ⋙ forget GrpCat))
  {F' : c.pt.Etaleᵒᵖ ⥤ GrpCat.{u}} (hF' : Presieve.IsSheaf c.pt.smallEtaleTopology (F' ⋙ forget GrpCat))
  {α : ∀ W : X.Etale, F.obj (op W) →* F'.obj (op ((Scheme.Etale.pullback p).obj W))}
  (Hα : IsInverseImageMap p (F ⋙ forget GrpCat) (F' ⋙ forget GrpCat) fun W g ↦ α W g)
  (P' : Torsor c.pt.smallEtaleTopology F')

/-- The data that make `P'` on the limit the inverse image of a torsor `P` on a scheme `E` étale over `X`. -/
structure TorsorLimitMap {T K X : Scheme.{u}} {p : K ⟶ X} {F : X.Etaleᵒᵖ ⥤ GrpCat.{u}} {F' : K.Etaleᵒᵖ ⥤ GrpCat.{u}}
    (α : ∀ W : X.Etale, F.obj (op W) →* F'.obj (op ((Scheme.Etale.pullback p).obj W))) (m : K ⟶ T) (e : T ⟶ X) [Etale e]
    (he : m ≫ e = p) (P : Torsor T.smallEtaleTopology (restrictGroup F e)) (P' : Torsor K.smallEtaleTopology F') where
  /-- The maps on sections. -/
  app (W : T.Etale) : P.obj.obj (op W) → P'.obj.obj (op ((Scheme.Etale.pullback m).obj W))
  naturality ⦃W W' : T.Etale⦄ (ψ : W' ⟶ W) (x : P.obj.obj (op W)) :
    P'.obj.map ((Scheme.Etale.pullback m).map ψ).op (app W x) = app W' (P.obj.map ψ.op x)
  map_smul (W : T.Etale) (g : F.obj (op ((Scheme.Etale.map e).obj W))) (x : P.obj.obj (op W)) :
    app W ((show (restrictGroup F e).obj (op W) from g) • x) =
      F'.map (Scheme.Etale.sourceProj he W).op (α _ g) • app W x

include hc hp hF hF' Hα in
/-- The case where the torsor has a section over the inverse image of an étale covering of `X`. -/
lemma exists_torsorLimitMap_of_section [WeaklyEtale p] {V : X.Etale} [QuasiCompact V.hom] [QuasiSeparated V.hom]
    [Surjective V.hom] (p' : P'.obj.obj (op ((Scheme.Etale.pullback p).obj V))) :
    ∃ (l : I) (P : Torsor (E.obj l).smallEtaleTopology (restrictGroup F (t.app l))),
      Nonempty (TorsorLimitMap α (c.π.app l) (t.app l) (hp l) P P') := by
  obtain ⟨A, x', hx', hA⟩ := exists_quotientSection hF hF' Hα p'
  obtain ⟨l, x, κ, hx, hκ⟩ := exists_section_of_isLimit hc t hp A (x' (op (Scheme.Etale.top c.pt)))
  obtain ⟨P, θ, hθ, hθs⟩ := hA _ x _ κ hx
  have hl (W : (Scheme.Etale.mk (t.app l)).left.Etale) :
      pullback.fst W.hom (c.π.app l) ≫ W.hom = pullback.snd W.hom (c.π.app l) ≫ leftProj κ := by
    rw [hκ]
    exact pullback.condition
  let j (W : (E.obj l).Etale) : (Scheme.Etale.pullback (c.π.app l)).obj W ⟶
      (Scheme.Etale.map (Scheme.Etale.top c.pt).hom).obj ((Scheme.Etale.pullback (leftProj κ)).obj W) :=
    MorphismProperty.Over.homMk (pullback.lift (pullback.fst W.hom (c.π.app l)) (pullback.snd W.hom (c.π.app l)) (hl W)) (by
      refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ 𝟙 c.pt) (pullback.lift_snd _ _ _)).trans ?_)
      exact Category.comp_id _)
  have hj₁ (W : (E.obj l).Etale) : (j W).left ≫ pullback.fst W.hom (leftProj κ) = pullback.fst W.hom (c.π.app l) :=
    pullback.lift_fst _ _ _
  have hj₂ (W : (E.obj l).Etale) : (j W).left ≫ pullback.snd W.hom (leftProj κ) = pullback.snd W.hom (c.π.app l) :=
    pullback.lift_snd _ _ _
  refine ⟨l, P, ⟨⟨fun W x ↦ P'.obj.map (j W).op (θ W x), fun W W' ψ x ↦ ?_, fun W g x ↦ ?_⟩⟩⟩
  · rw [← hθ ψ x]
    refine map_map_eq_of_comp_eq (A := P'.obj) (MorphismProperty.Over.Hom.ext (pullback.hom_ext ?_ ?_)) _
    · have h₁ : ((Scheme.Etale.pullback (c.π.app l)).map ψ).left ≫ pullback.fst W.hom (c.π.app l) =
          pullback.fst W'.hom (c.π.app l) ≫ ψ.left := pullback.lift_fst _ _ _
      have h₂ : ((Scheme.Etale.pullback (leftProj κ)).map ψ).left ≫ pullback.fst W.hom (leftProj κ) =
          pullback.fst W'.hom (leftProj κ) ≫ ψ.left := pullback.lift_fst _ _ _
      change (((Scheme.Etale.pullback (c.π.app l)).map ψ).left ≫ (j W).left) ≫ pullback.fst W.hom (leftProj κ) =
        ((j W').left ≫ ((Scheme.Etale.pullback (leftProj κ)).map ψ).left) ≫ pullback.fst W.hom (leftProj κ)
      rw [Category.assoc, Category.assoc, hj₁, h₁, h₂, reassoc_of% (hj₁ W')]
    · have h₁ : ((Scheme.Etale.pullback (c.π.app l)).map ψ).left ≫ pullback.snd W.hom (c.π.app l) =
          pullback.snd W'.hom (c.π.app l) := pullback.lift_snd _ _ _
      have h₂ : ((Scheme.Etale.pullback (leftProj κ)).map ψ).left ≫ pullback.snd W.hom (leftProj κ) =
          pullback.snd W'.hom (leftProj κ) := pullback.lift_snd _ _ _
      change (((Scheme.Etale.pullback (c.π.app l)).map ψ).left ≫ (j W).left) ≫ pullback.snd W.hom (leftProj κ) =
        ((j W').left ≫ ((Scheme.Etale.pullback (leftProj κ)).map ψ).left) ≫ pullback.snd W.hom (leftProj κ)
      rw [Category.assoc, Category.assoc, hj₂, h₁, h₂, hj₂]
  · refine (congrArg (P'.obj.map (j W).op) (hθs W g x)).trans ((P'.map_smul' (j W).op _ _).trans ?_)
    refine congrArg (· • P'.obj.map (j W).op (θ W x)) ?_
    refine (Functor.map_comp_apply F' (leftProjProj κ W).op (j W).op (α _ g)).symm.trans ?_
    refine congrArg (fun r : _ ⟶ (Scheme.Etale.pullback p).obj ((Scheme.Etale.map (t.app l)).obj W) ↦ F'.map r.op (α _ g)) ?_
    refine MorphismProperty.Over.Hom.ext (pullback.hom_ext ?_ ?_)
    · refine (Category.assoc _ _ _).trans ((congrArg ((j W).left ≫ ·) (leftProjProj_left_fst κ W)).trans ?_)
      exact (hj₁ W).trans (Scheme.Etale.sourceProj_left_fst (hp l) W).symm
    · exact (MorphismProperty.Over.w (j W ≫ leftProjProj κ W)).trans
        (MorphismProperty.Over.w (Scheme.Etale.sourceProj (hp l) W)).symm

/-- The maps of `E` over `E_k`. -/
noncomputable def overTransition (E : I ⥤ Scheme.{u}) (k : I) : Over.forget k ⋙ E ⟶ (Functor.const _).obj (E.obj k) where
  app l := E.map l.hom
  naturality l l' a := by
    simp only [Functor.comp_obj, Over.forget_obj, Functor.comp_map, Over.forget_map, Functor.const_obj_obj,
      Functor.const_obj_map, Category.comp_id]
    rw [← E.map_comp, Over.w a]

omit [IsCofiltered I] [∀ {i j} (f : i ⟶ j), IsAffineHom (E.map f)] [∀ i, CompactSpace (E.obj i)]
  [∀ i, QuasiSeparatedSpace (E.obj i)] in
include t in
/-- The transition maps are étale. -/
lemma etale_overTransition (k : I) (l : Over k) : Etale ((overTransition E k).app l) := by
  have h₁ : E.map l.hom ≫ t.app k = t.app l.left := (t.naturality l.hom).trans (Category.comp_id _)
  have h₂ : Etale (E.map l.hom ≫ t.app k) := by rw [h₁]; infer_instance
  exact Etale.of_comp (E.map l.hom) (t.app k)

/-- A composite of étale maps, in the data of an inverse image of a torsor. -/
noncomputable def TorsorLimitMap.ofRestrict {T X₁ K : Scheme.{u}} {p : K ⟶ X} {F' : K.Etaleᵒᵖ ⥤ GrpCat.{u}}
    {α : ∀ W : X.Etale, F.obj (op W) →* F'.obj (op ((Scheme.Etale.pullback p).obj W))}
    (hα : ∀ ⦃W W' : X.Etale⦄ (φ : W' ⟶ W) (g : F.obj (op W)),
      F'.map ((Scheme.Etale.pullback p).map φ).op (α W g) = α W' (F.map φ.op g)) {P' : Torsor K.smallEtaleTopology F'}
    {m : K ⟶ T} {e : T ⟶ X₁} [Etale e] {q : K ⟶ X₁} {e₁ : X₁ ⟶ X} [Etale e₁] (he : m ≫ e = q) (hq : q ≫ e₁ = p)
    (hm : m ≫ e ≫ e₁ = p) {P : Torsor T.smallEtaleTopology (restrictGroup (restrictGroup F e₁) e)}
    (Θ : TorsorLimitMap (fun W ↦ (F'.map (Scheme.Etale.sourceProj hq W).op).hom.comp (α _)) m e he P P') :
    TorsorLimitMap α m (e ≫ e₁) hm (P.ofGroupHom (restrictGroupComp F e₁ e).hom) P' where
  app W x := Θ.app W x
  naturality W W' ψ x := Θ.naturality ψ x
  map_smul W g x := by
    let i : (Scheme.Etale.map e₁).obj ((Scheme.Etale.map e).obj W) ⟶ (Scheme.Etale.map (e ≫ e₁)).obj W :=
      MorphismProperty.Over.homMk (𝟙 W.left) (by
        refine (Category.id_comp _).trans ?_
        exact (Category.assoc _ _ _).symm)
    refine (Θ.map_smul W (F.map i.op g) x).trans (congrArg (· • Θ.app W x) ?_)
    let s₁ := Scheme.Etale.sourceProj he W
    let s₂ := Scheme.Etale.sourceProj hq ((Scheme.Etale.map e).obj W)
    change F'.map s₁.op (F'.map s₂.op (α _ (F.map i.op g))) = _
    have h₁ : F'.map s₁.op (F'.map s₂.op (F'.map ((Scheme.Etale.pullback p).map i).op (α _ g))) =
        F'.map (s₁ ≫ s₂ ≫ (Scheme.Etale.pullback p).map i).op (α _ g) :=
      grp_map_map₃ F' s₁ s₂ ((Scheme.Etale.pullback p).map i) (α _ g)
    refine (congrArg (fun z ↦ F'.map s₁.op (F'.map s₂.op z)) (hα i g).symm).trans (h₁.trans ?_)
    refine congrArg (fun r : _ ⟶ (Scheme.Etale.pullback p).obj ((Scheme.Etale.map (e ≫ e₁)).obj W) ↦ F'.map r.op (α _ g)) ?_
    refine MorphismProperty.Over.Hom.ext (pullback.hom_ext ?_ ?_)
    · have h₂ : ((Scheme.Etale.pullback p).map i).left ≫ pullback.fst (W.hom ≫ e ≫ e₁) p =
          pullback.fst ((W.hom ≫ e) ≫ e₁) p := (Scheme.Etale.pullback_map_left_fst p _).trans (Category.comp_id _)
      have h₃ : s₂.left ≫ pullback.fst ((W.hom ≫ e) ≫ e₁) p = pullback.fst (W.hom ≫ e) q :=
        Scheme.Etale.sourceProj_left_fst hq ((Scheme.Etale.map e).obj W)
      have h₄ : s₁.left ≫ pullback.fst (W.hom ≫ e) q = pullback.fst W.hom m := Scheme.Etale.sourceProj_left_fst he W
      refine Eq.trans ?_ (Scheme.Etale.sourceProj_left_fst hm W).symm
      change (s₁.left ≫ s₂.left ≫ ((Scheme.Etale.pullback p).map i).left) ≫ pullback.fst (W.hom ≫ e ≫ e₁) p = _
      rw [Category.assoc, Category.assoc, h₂, h₃, h₄]
    · exact (MorphismProperty.Over.w (s₁ ≫ s₂ ≫ (Scheme.Etale.pullback p).map i)).trans
        (MorphismProperty.Over.w (Scheme.Etale.sourceProj hm W)).symm

include hc hp hF hF' Hα in
/-- A torsor on a limit of schemes `E_k`, all étale over `X`, under the inverse image of a sheaf of groups on `X`, is the inverse
image of a torsor on some `E_k`. -/
theorem exists_torsor_of_isLimit [∀ k, WeaklyEtale (c.π.app k)] :
    ∃ (l : I) (P : Torsor (E.obj l).smallEtaleTopology (restrictGroup F (t.app l))),
      Nonempty (TorsorLimitMap α (c.π.app l) (t.app l) (hp l) P P') := by
  have hK : CompactSpace c.pt := Scheme.compactSpace_of_isLimit E c hc
  have hKs : QuasiSeparatedSpace c.pt := by
    obtain ⟨i⟩ := IsCofiltered.nonempty (C := I)
    have := isAffineHom_π_app E c hc i
    exact quasiSeparatedSpace_of_quasiSeparated (c.π.app i)
  -- a section over an étale covering, which comes from some `E_k`
  obtain ⟨V', hV'a, hV's, ⟨p'⟩⟩ := Scheme.exists_affine_section P'
  let v' : V'.left ⟶ c.pt := V'.hom
  have hV'e : Etale v' := V'.prop
  have hV's' : Surjective v' := hV's
  obtain ⟨j, M, hM⟩ := Scheme.exists_etale_limitModel hc v'
  obtain ⟨k, g, hs⟩ := Scheme.limitDescends_surjective E c hc M.hom M.proj v' M.isPullback hV's'
  let v : (M.lower g).obj ⟶ E.obj k := (M.lower g).hom
  have hv : Etale v := inferInstanceAs (Etale (pullback.snd M.hom (E.map g)))
  have hvs : Surjective v := hs
  let V : (E.obj k).Etale := Scheme.Etale.mk v
  have hVc : QuasiCompact V.hom := inferInstanceAs (QuasiCompact (M.lower g).hom)
  have hVq : QuasiSeparated V.hom := inferInstanceAs (QuasiSeparated (M.lower g).hom)
  have hVs : Surjective V.hom := hvs
  let q := c.π.app k
  have hV' : IsPullback (M.lower g).proj v' v q := (M.lower g).isPullback
  let ε : (Scheme.Etale.pullback q).obj V ⟶ V' := MorphismProperty.Over.homMk hV'.isoPullback.inv
    hV'.isoPullback_inv_snd
  -- the case of `E_k`
  have HF₁ : IsInverseImageMap q (restrictGroup F (t.app k) ⋙ forget GrpCat) (F' ⋙ forget GrpCat)
      fun W g ↦ ((F'.map (Scheme.Etale.sourceProj (hp k) W).op).hom.comp (α _)) g :=
    IsInverseImageMap.restrictSource (hp k) Hα
  have hc' : IsLimit (c.whisker (Over.forget k)) := (Functor.Initial.isLimitWhiskerEquiv (Over.forget k) c).symm hc
  have haff {l l' : Over k} (a : l ⟶ l') : IsAffineHom ((Over.forget k ⋙ E).map a) :=
    inferInstanceAs (IsAffineHom (E.map a.left))
  have hcomp (l : Over k) : CompactSpace ((Over.forget k ⋙ E).obj l) := inferInstanceAs (CompactSpace (E.obj l.left))
  have hqs (l : Over k) : QuasiSeparatedSpace ((Over.forget k ⋙ E).obj l) :=
    inferInstanceAs (QuasiSeparatedSpace (E.obj l.left))
  have het := etale_overTransition t k
  obtain ⟨l, P, ⟨Θ⟩⟩ := exists_torsorLimitMap_of_section (c := c.whisker (Over.forget k)) hc' (overTransition E k) (p := q)
    (fun l ↦ c.w l.hom) (isSheaf_restrictGroup hF (t.app k)) hF' HF₁ P' (P'.obj.map ε.op p')
  have hl : c.π.app l.left ≫ E.map l.hom ≫ t.app k = p := by rw [← Category.assoc, c.w l.hom, hp k]
  have hle : Etale (E.map l.hom) := het l
  have key : ∀ (e : E.obj l.left ⟶ X) (_ : Etale e) (he : c.π.app l.left ≫ e = p) (_ : e = t.app l.left)
      (P : Torsor (E.obj l.left).smallEtaleTopology (restrictGroup F e)), Nonempty (TorsorLimitMap α (c.π.app l.left) e he P P') →
      ∃ (l : I) (P : Torsor (E.obj l).smallEtaleTopology (restrictGroup F (t.app l))),
        Nonempty (TorsorLimitMap α (c.π.app l) (t.app l) (hp l) P P') := by
    rintro e _ he rfl P hP
    exact ⟨_, P, hP⟩
  exact key (E.map l.hom ≫ t.app k) inferInstance hl ((t.naturality l.hom).trans (Category.comp_id _)) _
    ⟨TorsorLimitMap.ofRestrict (fun W W' φ g ↦ Hα.naturality φ g) (c.w l.hom) (hp k) hl Θ⟩

include hc hp hF in
/-- Two torsors on `X` whose inverse images on a limit of the `E_l` are isomorphic are isomorphic on some `E_l`. -/
theorem exists_iso_of_isLimit (R₁ R₂ : Torsor X.smallEtaleTopology F)
    (i : Scheme.etalePullbackTorsor p hF R₁ ≅ Scheme.etalePullbackTorsor p hF R₂) :
    ∃ l : I, Nonempty (Scheme.etaleRestrictTorsor (t.app l) R₁ ≅ Scheme.etaleRestrictTorsor (t.app l) R₂) := by
  obtain ⟨σ⟩ := Torsor.exists_section_map_homSheaf R₁ R₂ (etalePullback p) hF
    (Torsor.overIso i (Scheme.Etale.top c.pt)).hom
  obtain ⟨l, s, -⟩ := Scheme.exists_toLimitSections_eq (t := t) (p := p) (Torsor.homSheaf R₁ R₂) hp hc σ
  exact ⟨l, ⟨asIso (Scheme.restrictHomOfOver (t.app l) (Torsor.homSheafEquiv R₁ R₂ _ s))⟩⟩

end Limit

section StrictLocalization

variable {X Y : Scheme.{u}} (f : X ⟶ Y) [QuasiCompact f] [QuasiSeparated f] {Ω : Type u} [Field Ω] [IsSepClosed Ω]
  (y : Spec (.of Ω) ⟶ Y)

omit [QuasiCompact f] [QuasiSeparated f] in
/-- The map from `X ×_Y Spec 𝒪^{sh}` to `X ×_Y V` is weakly étale, for an étale neighbourhood `V`. -/
lemma weaklyEtale_affineEtaleNbhdPullbackCone (k : y.AffineEtaleNbhd) :
    WeaklyEtale ((y.affineEtaleNbhdPullbackCone f).π.app k) := by
  have hV : Etale k.nbhd.hom := k.nbhd.prop
  have h₁ : WeaklyEtale (y.etaleNbhdHom k.nbhd k.point ≫ k.nbhd.hom) := by
    rw [Scheme.Hom.etaleNbhdHom_comp_hom]
    infer_instance
  have h₂ : WeaklyEtale (y.etaleNbhdHom k.nbhd k.point) := WeaklyEtale.of_comp _ k.nbhd.hom
  exact MorphismProperty.of_isPullback (P := @WeaklyEtale) (y.isPullback_affineEtaleNbhdPullbackCone f k).flip h₂

/-- **The stalk of `R¹f_* F`, existence of torsors** (XIII 2.1.2.1; SGA 4 VIII 5.2): let `f : X ⟶ Y` be quasi-compact and
quasi-separated, `F` a sheaf of groups on `X` and `F'` its inverse image on `X ×_Y Spec 𝒪^{sh}`. Every torsor under `F'` is the
inverse image of a torsor under `F` on `X ×_Y V`, for an étale neighbourhood `V` of the point. -/
theorem exists_torsor_of_strictLocalization {F : X.Etaleᵒᵖ ⥤ GrpCat.{u}}
    (hF : Presieve.IsSheaf X.smallEtaleTopology (F ⋙ forget GrpCat))
    {F' : (pullback y.fromSpecStrictLocalization f).Etaleᵒᵖ ⥤ GrpCat.{u}}
    (hF' : Presieve.IsSheaf (pullback y.fromSpecStrictLocalization f).smallEtaleTopology (F' ⋙ forget GrpCat))
    {α : ∀ W : X.Etale, F.obj (op W) →*
      F'.obj (op ((Scheme.Etale.pullback (pullback.snd y.fromSpecStrictLocalization f)).obj W))}
    (Hα : IsInverseImageMap (pullback.snd y.fromSpecStrictLocalization f) (F ⋙ forget GrpCat) (F' ⋙ forget GrpCat)
      fun W g ↦ α W g) (P' : Torsor (pullback y.fromSpecStrictLocalization f).smallEtaleTopology F') :
    ∃ (k : y.AffineEtaleNbhd) (P : Torsor (pullback k.nbhd.hom f).smallEtaleTopology
        (restrictGroup F ((Scheme.Hom.affineEtaleNbhdPullbackDiagramSnd f y).app k))),
      Nonempty (TorsorLimitMap α ((y.affineEtaleNbhdPullbackCone f).π.app k)
        ((Scheme.Hom.affineEtaleNbhdPullbackDiagramSnd f y).app k)
        (Scheme.Hom.affineEtaleNbhdPullbackCone_π_app_snd f y k) P P') := by
  have := weaklyEtale_affineEtaleNbhdPullbackCone f y
  exact exists_torsor_of_isLimit (y.isLimitAffineEtaleNbhdPullbackCone f) (Scheme.Hom.affineEtaleNbhdPullbackDiagramSnd f y)
    (Scheme.Hom.affineEtaleNbhdPullbackCone_π_app_snd f y) hF hF' Hα P'

/-- **The stalk of `R¹f_* F`, uniqueness** (XIII 2.1.2.1; SGA 4 VIII 5.2): let `f : X ⟶ Y` be quasi-compact and quasi-separated.
Two torsors on `X` whose inverse images on `X ×_Y Spec 𝒪^{sh}` are isomorphic are isomorphic on `X ×_Y V`, for an étale
neighbourhood `V` of the point. -/
theorem exists_iso_of_strictLocalization {F : X.Etaleᵒᵖ ⥤ GrpCat.{u}}
    (hF : Presieve.IsSheaf X.smallEtaleTopology (F ⋙ forget GrpCat)) (R₁ R₂ : Torsor X.smallEtaleTopology F)
    (i : Scheme.etalePullbackTorsor (pullback.snd y.fromSpecStrictLocalization f) hF R₁ ≅
      Scheme.etalePullbackTorsor (pullback.snd y.fromSpecStrictLocalization f) hF R₂) :
    ∃ k : y.AffineEtaleNbhd,
      Nonempty (Scheme.etaleRestrictTorsor ((Scheme.Hom.affineEtaleNbhdPullbackDiagramSnd f y).app k) R₁ ≅
        Scheme.etaleRestrictTorsor ((Scheme.Hom.affineEtaleNbhdPullbackDiagramSnd f y).app k) R₂) :=
  exists_iso_of_isLimit (y.isLimitAffineEtaleNbhdPullbackCone f) (Scheme.Hom.affineEtaleNbhdPullbackDiagramSnd f y)
    (Scheme.Hom.affineEtaleNbhdPullbackCone_π_app_snd f y) hF R₁ R₂ i

end StrictLocalization

end SGA.SGA1.ExposeXIII
