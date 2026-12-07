/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.Etale.InverseImageLift
import SGA.Foundations.Etale.TorsorReduction
import SGA.SGA1.ExposeXIII.CohomologicalPropernessLEOneIntegral
import SGA.SGA1.ExposeXIII.CohomologicalPropernessLEOneQuotient

/-!
# SGA 1, Exposé XIII, §1: surjectivity of `a₁` by approximation of the group

Let `f : X ⟶ Y` be quasi-compact and quasi-separated and `F` a sheaf of groups on `X`.

* `isSurjectiveBaseChangeR1_of_forall_exists`: `a₁` is surjective for `F` if, locally on `Y`, every section `s` of `F` over an
  affine étale scheme, with a relation `a^* s * b^* s = c^* s`, comes together with the relation from a section of a sheaf of
  groups `E ⟶ F` for which `a₁` is surjective.

This replaces the passage to the limit of SGA: a torsor over a quasi-compact scheme depends only on one such section.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry Opposite
open AlgebraicGeometry.Scheme (etalePullback etalePushforward etaleBaseChangeMap etaleUnitApp IsInverseImageMap
  isInverseImageMap_unit map_map_eq_of_comp_eq)
open AlgebraicGeometry.Scheme.IsInverseImageMap (restrictProj restrictProj_left_fst restrictProj_left_snd)

-- See the comment in `SGA.Foundations.Etale.Functoriality`.
set_option backward.isDefEq.respectTransparency false

namespace SGA.SGA1.ExposeXIII

section Construction

variable {X X' : Scheme.{u}} {h : X' ⟶ X} {F : X.Etaleᵒᵖ ⥤ GrpCat.{u}}
  (hF : Presieve.IsSheaf X.smallEtaleTopology (F ⋙ forget GrpCat))
  {T T₁ T' : Scheme.{u}} {e : T ⟶ X} [Etale e] {e₁ : T₁ ⟶ X'} [Etale e₁] {a : T' ⟶ T₁} [Etale a]
  {m : T' ⟶ T} {w : m ≫ e = a ≫ e₁ ≫ h} {E : T.Etale} {N : T'.Etale}
  (k : N ⟶ (Scheme.Etale.pullback m).obj E)
  {G : T.Etaleᵒᵖ ⥤ GrpCat.{u}} {G' : T'.Etaleᵒᵖ ⥤ GrpCat.{u}}
  {β : ∀ W : T.Etale, G.obj (op W) →* G'.obj (op ((Scheme.Etale.pullback m).obj W))}
  {φ : G ⟶ restrictGroup F e}
  {φ' : G' ⟶ (Scheme.Etale.map a).op ⋙ restrictGroup (Scheme.etalePullbackGroup h hF) e₁}
  (hφ : ∀ (W : T.Etale) (g : G.obj (op W)), φ'.app _ (β W g) = inverseImageGroupMap hF w W (φ.app (op W) g))
  {P' : Torsor T₁.smallEtaleTopology (restrictGroup (Scheme.etalePullbackGroup h hF) e₁)}
  {P₀ : Torsor E.left.smallEtaleTopology ((Scheme.Etale.map E.hom).op ⋙ G)}
  {P₀' : Torsor T'.smallEtaleTopology G'} (ι : Torsor.HomOver φ' P₀' (Scheme.etaleRestrictTorsor a P'))
  (θ : ∀ W : E.left.Etale, P₀.obj.obj (op W) →
    P₀'.obj.obj (op ((Scheme.Etale.map N.hom).obj ((Scheme.Etale.pullback (leftProj k)).obj W))))
  (hθ : ∀ ⦃W W' : E.left.Etale⦄ (ψ : W' ⟶ W) (x : P₀.obj.obj (op W)),
    P₀'.obj.map ((Scheme.Etale.map N.hom).map ((Scheme.Etale.pullback (leftProj k)).map ψ)).op (θ W x) =
      θ W' (P₀.obj.map ψ.op x))
  (hθs : ∀ (W : E.left.Etale) (g : G.obj (op ((Scheme.Etale.map E.hom).obj W))) (x : P₀.obj.obj (op W)),
    θ W ((show ((Scheme.Etale.map E.hom).op ⋙ G).obj (op W) from g) • x) =
      G'.map (leftProjProj k W).op (β _ g) • θ W x)

include hφ ι hθ hθs in
/-- Let `G ⟶ F|T` be a map of sheaves of groups and `G'` the inverse image of `G` on `T'`. If `P'|T'` comes from a `G'`-torsor,
which over `N` is the inverse image of a `G`-torsor on `E`, then `P'` is over `N` the inverse image of a torsor on `E`. -/
theorem exists_torsorInverseImageMap_of_homOver :
    ∃ P : Torsor E.left.smallEtaleTopology (restrictGroup F (E.hom ≫ e)),
      Nonempty (TorsorInverseImageMap hF (leftProj_comp_comp (w := w) k) P P') := by
  let φE : (Scheme.Etale.map E.hom).op ⋙ G ⟶ (Scheme.Etale.map E.hom).op ⋙ restrictGroup F e :=
    Functor.whiskerLeft (Scheme.Etale.map E.hom).op φ
  have hFE : Presieve.IsSheaf E.left.smallEtaleTopology
      (((Scheme.Etale.map E.hom).op ⋙ restrictGroup F e) ⋙ forget GrpCat) :=
    isSheaf_restrictGroup (isSheaf_restrictGroup hF e) E.hom
  let P₁ := P₀.changeGroup φE hFE
  let ι₁ : Torsor.HomOver φE P₀ P₁ := P₀.toChangeGroup φE hFE
  let P : Torsor E.left.smallEtaleTopology (restrictGroup F (E.hom ≫ e)) :=
    P₁.ofGroupHom (restrictGroupComp F e E.hom).hom
  -- the sheaf `W ↦ P'(W ×_E N)`
  let U (W : E.left.Etale) : T₁.Etale :=
    (Scheme.Etale.map (N.hom ≫ a)).obj ((Scheme.Etale.pullback (leftProj k)).obj W)
  let A : E.left.Etaleᵒᵖ ⥤ Type u := (Scheme.Etale.pullback (leftProj k)).op ⋙ (Scheme.Etale.map (N.hom ≫ a)).op ⋙ P'.obj
  have hA : Presieve.IsSheaf E.left.smallEtaleTopology A :=
    (Scheme.Etale.pullback (leftProj k)).op_comp_isSheaf_of_isSheaf_type _
      (Scheme.etaleRestrictTorsor (show N.left ⟶ T₁ from N.hom ≫ a) P').isSheaf
  let w' : leftProj k ≫ E.hom ≫ e = (N.hom ≫ a) ≫ e₁ ≫ h := leftProj_comp_comp (w := w) k
  let act (W : E.left.Etale) (g : (restrictGroup F (E.hom ≫ e)).obj (op W)) (x : A.obj (op W)) : A.obj (op W) :=
    (inverseImageGroupMap hF w' W g • (show P'.obj.obj (op (U W)) from x) : P'.obj.obj (op (U W)))
  -- the map on the sections of `P₀`
  let κ (W : E.left.Etale) := mapMapHom a ((Scheme.Etale.pullback (leftProj k)).obj W)
  let τ : P₀.obj ⟶ A :=
    { app W := ↾fun x ↦ P'.obj.map (κ W.unop).op (ι.hom.app _ (θ W.unop x))
      naturality W W' ψ := ConcreteCategory.hom_ext _ _ fun x ↦ by
        let ψ' := (Scheme.Etale.pullback (leftProj k)).map ψ.unop
        have h₁ : ι.hom.app _ (θ W'.unop (P₀.obj.map ψ x)) =
            (Scheme.etaleRestrictTorsor a P').obj.map ((Scheme.Etale.map N.hom).map ψ').op
              (ι.hom.app _ (θ W.unop x)) := by
          rw [← NatTrans.naturality_apply ι.hom]
          exact congrArg _ (hθ ψ.unop x).symm
        refine (congrArg (P'.obj.map (κ W'.unop).op) h₁).trans ?_
        exact (map_map_eq_of_comp_eq (A := P'.obj) (mapMapHom_naturality a ψ') (ι.hom.app _ (θ W.unop x))).symm }
  have hcomp (W : E.left.Etale) (g : (restrictGroup F (E.hom ≫ e)).obj (op W)) (x y : P₀.obj.obj (op W))
      (hxy : ι₁.hom.app (op W) y = g • (show P.obj.obj (op W) from ι₁.hom.app (op W) x)) :
      τ.app (op W) y = act W g (τ.app (op W) x) := by
    -- the group element is the image of an element of `G`
    let c := P₀.diff x y
    have hc : c • x = y := P₀.diff_smul x y
    have h₁ : (restrictGroupComp F e E.hom).hom.app (op W) g = φ.app _ c := by
      have h₂ : ((restrictGroupComp F e E.hom).hom.app (op W) g) • ι₁.hom.app (op W) x =
          φE.app (op W) c • ι₁.hom.app (op W) x := by
        rw [← ι₁.map_smul, hc]
        exact hxy.symm
      exact P₁.smul_left_injective _ h₂
    change P'.obj.map (κ W).op (ι.hom.app _ (θ W y)) =
      inverseImageGroupMap hF w' W g • P'.obj.map (κ W).op (ι.hom.app _ (θ W x))
    let V : T₁.Etale := (Scheme.Etale.map a).obj
      ((Scheme.Etale.map N.hom).obj ((Scheme.Etale.pullback (leftProj k)).obj W))
    let γ : (restrictGroup (Scheme.etalePullbackGroup h hF) e₁).obj (op V) :=
      (restrictGroup (Scheme.etalePullbackGroup h hF) e₁).map ((Scheme.Etale.map a).map (leftProjProj k W)).op
        (inverseImageGroupMap hF w _ ((restrictGroupComp F e E.hom).hom.app (op W) g))
    have h₃ : ι.hom.app _ (θ W y) = (γ • (show P'.obj.obj (op V) from ι.hom.app _ (θ W x)) : P'.obj.obj (op V)) := by
      rw [← hc, hθs W c x]
      refine (ι.map_smul _ _ _).trans ?_
      refine congrArg (fun r : (restrictGroup (Scheme.etalePullbackGroup h hF) e₁).obj (op V) ↦
        r • (show P'.obj.obj (op V) from ι.hom.app _ (θ W x))) ?_
      exact (NatTrans.naturality_apply φ' (leftProjProj k W).op (β _ c)).trans
        (congrArg _ ((hφ _ c).trans (congrArg (inverseImageGroupMap hF w _) h₁.symm)))
    refine (congrArg (P'.obj.map (κ W).op) h₃).trans ?_
    refine (P'.map_smul' (κ W).op _ _).trans ?_
    refine congrArg (· • P'.obj.map (κ W).op (ι.hom.app _ (θ W x))) ?_
    exact inverseImageGroupMap_leftProj hF k W g
  obtain ⟨Θ, -, hΘ⟩ := Torsor.exists_equivariant_extension P hA act (fun W g g' x ↦ by
      refine (congrArg (· • (show P'.obj.obj (op (U W)) from x)) (map_mul (inverseImageGroupMap hF w' W) g g')).trans ?_
      exact SemigroupAction.mul_smul _ _ _) (fun {W W'} ψ g x ↦ by
      refine (P'.map_smul' _ _ _).trans ?_
      exact congrArg (· • P'.obj.map _ (show P'.obj.obj (op (U W)) from x)) (map_inverseImageGroupMap hF w' ψ g))
    ι₁.hom τ (fun W ↦ P₀.locallyNonempty W)
    hcomp
  exact ⟨P, ⟨{ app := fun W x ↦ Θ.app (op W) x
               naturality := fun {W W'} ψ x ↦ (NatTrans.naturality_apply Θ ψ.op x).symm
               map_smul := fun W g x ↦ hΘ W g x }⟩⟩

end Construction

section Comparison

variable {T X' T₁ : Scheme.{u}} {h : X' ⟶ T} {G : T.Etaleᵒᵖ ⥤ GrpCat.{u}}
  (hG : Presieve.IsSheaf T.smallEtaleTopology (G ⋙ forget GrpCat)) {q : T₁ ⟶ X'} [Etale q] {E : T.Etale} {N : T₁.Etale}
  (k : N ⟶ (Scheme.Etale.pullback (q ≫ h)).obj E) (w : leftProj k ≫ E.hom = N.hom ≫ q ≫ h)

/-- Two descriptions of the map `G(W) → (h^* G)(W ×_E N)`. -/
lemma map_restrictUnitGroupMap_leftProj (W : E.left.Etale) (g : G.obj (op ((Scheme.Etale.map E.hom).obj W))) :
    (restrictGroup (Scheme.etalePullbackGroup h hG) q).map (leftProjProj k W).op (restrictUnitGroupMap hG q _ g) =
      inverseImageGroupMap hG w W g := by
  let F' := Scheme.etalePullbackGroup h hG
  let η := Scheme.etaleUnitGroup h hG
  change F'.map ((Scheme.Etale.map q).map (leftProjProj k W)).op (F'.map (restrictProj h q _).op (η.app _ g)) =
    F'.map (inverseImageProj w W).op (η.app _ g)
  rw [← Functor.map_comp_apply, ← op_comp]
  refine congrArg (fun r : _ ⟶ (Scheme.Etale.pullback h).obj ((Scheme.Etale.map E.hom).obj W) ↦
    F'.map r.op (η.app _ g)) (MorphismProperty.Over.Hom.ext (pullback.hom_ext ?_ ?_))
  · have h₁ : (inverseImageProj w W).left ≫ pullback.fst ((Scheme.Etale.map E.hom).obj W).hom h =
        pullback.fst W.hom (leftProj k) := pullback.lift_fst _ _ _
    refine Eq.trans ?_ h₁.symm
    refine (Category.assoc _ _ _).trans ((congrArg ((leftProjProj k W).left ≫ ·) (restrictProj_left_fst h q _)).trans ?_)
    exact leftProjProj_left_fst k W
  · have h₁ : (inverseImageProj w W).left ≫ pullback.snd ((Scheme.Etale.map E.hom).obj W).hom h =
        pullback.snd W.hom (leftProj k) ≫ N.hom ≫ q := pullback.lift_snd _ _ _
    refine Eq.trans ?_ h₁.symm
    refine (Category.assoc _ _ _).trans ((congrArg ((leftProjProj k W).left ≫ ·) (restrictProj_left_snd h q _)).trans ?_)
    refine (Category.assoc _ _ _).symm.trans ?_
    refine (congrArg (· ≫ q) (leftProjProj_left_snd k W)).trans ?_
    exact Category.assoc _ _ _

end Comparison

variable {S X Y : Scheme.{u}} {s : Y ⟶ S} {f : X ⟶ Y} [QuasiCompact f] [QuasiSeparated f] {F : X.Etaleᵒᵖ ⥤ GrpCat.{u}}
  {hF : Presieve.IsSheaf X.smallEtaleTopology (F ⋙ forget GrpCat)}

/-- Surjectivity of `a₁` by approximation of the group. Suppose that for every affine open subscheme `V` of `Y`, every section
of `F` over an affine étale scheme `U` over `X_V`, with a relation `a^* s * b^* s = c^* s` over an affine étale scheme `N`,
comes together with the relation from a section of a sheaf of groups `E` on `X_V` with a map to `F`, such that `a₁` is
surjective for `E`. Then `a₁` is surjective for `F`. -/
theorem isSurjectiveBaseChangeR1_of_forall_exists
    (H : ∀ ⦃V XV : Scheme.{u}⦄ (j : V ⟶ Y) [IsOpenImmersion j] [IsAffine V] (j' : XV ⟶ X) [IsOpenImmersion j'] (fV : XV ⟶ V),
      IsPullback j' fV f j → ∀ (U N : XV.Etale), IsAffine U.left → IsAffine N.left → ∀ (a b c : N ⟶ U)
        (σ : (restrictGroup F j').obj (op U)),
        (restrictGroup F j').map a.op σ * (restrictGroup F j').map b.op σ = (restrictGroup F j').map c.op σ →
        ∃ (E : XV.Etaleᵒᵖ ⥤ GrpCat.{u}) (hE : Presieve.IsSheaf XV.smallEtaleTopology (E ⋙ forget GrpCat))
          (φ : E ⟶ restrictGroup F j') (t : E.obj (op U)), φ.app (op U) t = σ ∧
            E.map a.op t * E.map b.op t = E.map c.op t ∧ IsSurjectiveBaseChangeR1 (j ≫ s) fV hE) :
    IsSurjectiveBaseChangeR1 s f hF := by
  intro S' Y' X' t s' g h f' hY hX Y'₁ X'₁ e₁ _ e'₁ _ f'₁ hsq P' y'
  -- an affine open subset of `Y` and an affine open neighbourhood of `y'` over it
  obtain ⟨V, hV, hyV, -⟩ := exists_isAffineOpen_mem_and_subset (x := (e₁ ≫ g) y') (U := ⊤) trivial
  obtain ⟨W, hW, hyW, hWV⟩ := exists_isAffineOpen_mem_and_subset (x := y') (U := (e₁ ≫ g) ⁻¹ᵁ V) hyV
  have hVa : IsAffine (V : Scheme.{u}) := hV
  have hWa : IsAffine (W : Scheme.{u}) := hW
  let j : (V : Scheme.{u}) ⟶ Y := V.ι
  let a₀ : (W : Scheme.{u}) ⟶ Y'₁ := W.ι
  have hr : Set.range (a₀ ≫ e₁ ≫ g) ⊆ Set.range j := by
    rintro _ ⟨x, rfl⟩
    refine ⟨⟨(e₁ ≫ g) x.1, hWV x.2⟩, rfl⟩
  let b₀ : (W : Scheme.{u}) ⟶ V := IsOpenImmersion.lift j (a₀ ≫ e₁ ≫ g) hr
  have hb₀ : b₀ ≫ j = a₀ ≫ e₁ ≫ g := IsOpenImmersion.lift_fac _ _ _
  -- the base changes
  let XV := pullback f j
  let j' : XV ⟶ X := pullback.fst f j
  let fV : XV ⟶ V := pullback.snd f j
  have hXV : IsPullback j' fV f j := IsPullback.of_hasPullback f j
  let YV' := pullback j g
  let gV : YV' ⟶ V := pullback.fst j g
  let jY : YV' ⟶ Y' := pullback.snd j g
  have hYV : IsPullback gV jY j g := IsPullback.of_hasPullback j g
  have hYV' : IsPullback gV (jY ≫ s') (j ≫ s) t := hYV.paste_vert hY
  let XV' := pullback fV gV
  let hV' : XV' ⟶ XV := pullback.fst fV gV
  let fV' : XV' ⟶ YV' := pullback.snd fV gV
  have hXV' : IsPullback hV' fV' fV gV := IsPullback.of_hasPullback fV gV
  let X₂ := pullback f'₁ a₀
  let a' : X₂ ⟶ X'₁ := pullback.fst f'₁ a₀
  let f₂ : X₂ ⟶ W := pullback.snd f'₁ a₀
  have hX₂ : IsPullback a' f₂ f'₁ a₀ := IsPullback.of_hasPullback f'₁ a₀
  let κ : (W : Scheme.{u}) ⟶ YV' := pullback.lift b₀ (a₀ ≫ e₁) (by rw [hb₀, Category.assoc])
  have hκ₁ : κ ≫ gV = b₀ := pullback.lift_fst _ _ _
  have hκ₂ : κ ≫ jY = a₀ ≫ e₁ := pullback.lift_snd _ _ _
  have hκe : Etale κ := by
    have : Etale (κ ≫ jY) := by rw [hκ₂]; infer_instance
    exact Etale.of_comp κ jY
  let m₀ : X₂ ⟶ XV := pullback.lift (a' ≫ e'₁ ≫ h) (f₂ ≫ b₀) (by
    rw [Category.assoc, Category.assoc, Category.assoc, hb₀, hX.w, reassoc_of% hsq.w, reassoc_of% hX₂.w])
  have hm₁ : m₀ ≫ j' = a' ≫ e'₁ ≫ h := pullback.lift_fst _ _ _
  have hm₂ : m₀ ≫ fV = f₂ ≫ b₀ := pullback.lift_snd _ _ _
  let l : X₂ ⟶ XV' := pullback.lift m₀ (f₂ ≫ κ) (by rw [Category.assoc, hκ₁, hm₂])
  have hl₁ : l ≫ hV' = m₀ := pullback.lift_fst _ _ _
  have hl₂ : l ≫ fV' = f₂ ≫ κ := pullback.lift_snd _ _ _
  have hm : IsPullback m₀ f₂ fV b₀ := by
    refine IsPullback.of_right (h₁₂ := j') (h₂₂ := j) (v₁₃ := f) ?_ hm₂ hXV
    rw [hm₁, hb₀]
    exact hX₂.paste_horiz (hsq.paste_horiz hX)
  have hl : IsPullback l f₂ fV' κ := by
    refine IsPullback.of_right (h₁₂ := hV') (h₂₂ := gV) (v₁₃ := fV) ?_ hl₂ hXV'
    rw [hl₁, hκ₁]
    exact hm
  have hle : Etale l := MorphismProperty.of_isPullback hl.flip hκe
  have hfV : QuasiCompact fV := MorphismProperty.of_isPullback hXV inferInstance
  have hfV' : QuasiSeparated fV := MorphismProperty.of_isPullback hXV inferInstance
  have hf₂ : QuasiCompact f₂ := MorphismProperty.of_isPullback hm hfV
  have hf₂' : QuasiSeparated f₂ := MorphismProperty.of_isPullback hm hfV'
  have hX₂c : CompactSpace X₂ := QuasiCompact.compactSpace_of_compactSpace f₂
  have hX₂s : QuasiSeparatedSpace X₂ := quasiSeparatedSpace_of_quasiSeparated f₂
  have hwm : (l ≫ hV') ≫ j' = a' ≫ e'₁ ≫ h := by rw [hl₁, hm₁]
  -- the torsor comes from one section and one relation
  let F₂ := (Scheme.Etale.map a').op ⋙ restrictGroup (Scheme.etalePullbackGroup h hF) e'₁
  have hF₂ : Presieve.IsSheaf X₂.smallEtaleTopology (F₂ ⋙ forget GrpCat) :=
    isSheaf_restrictGroup (isSheaf_restrictGroup (Scheme.isSheaf_etalePullbackGroup h hF) e'₁) a'
  obtain ⟨U, N, hU, hN, a, b, c, σ, hσ, hred⟩ := Scheme.exists_reduction (m := l ≫ hV') (F := restrictGroup F j')
    (F' := F₂) (α := fun Z ↦ inverseImageGroupMap hF hwm Z) (isSheaf_restrictGroup hF j') hF₂
    (isInverseImageMap_inverseImageGroupMap hF hwm) (Scheme.etaleRestrictTorsor a' P')
  obtain ⟨E, hE, φ, t₀, ht₀, ht₀r, HE⟩ := H j j' fV hXV U N hU hN a b c σ hσ
  let E' := restrictGroup (Scheme.etalePullbackGroup hV' hE) l
  have hE' : Presieve.IsSheaf X₂.smallEtaleTopology (E' ⋙ forget GrpCat) :=
    isSheaf_restrictGroup (Scheme.isSheaf_etalePullbackGroup hV' hE) l
  have HE' := isInverseImageMap_restrictUnitGroupMap (h := hV') hE l
  obtain ⟨φ', hφ'⟩ := IsInverseImageMap.exists_groupHom hE hE' hF₂ HE'
    (fun Z ↦ (inverseImageGroupMap hF hwm Z).comp (φ.app (op Z)).hom) fun Z Z' r x ↦ by
      refine (map_inverseImageGroupMap hF hwm r (φ.app (op Z) x)).trans ?_
      exact congrArg _ (NatTrans.naturality_apply φ r.op x).symm
  obtain ⟨P₀', ⟨ι⟩⟩ := hred E φ t₀ ht₀ ht₀r E' hE' (fun Z ↦ restrictUnitGroupMap hE l Z)
    (fun Z Z' r x ↦ HE'.naturality r x) φ' hφ'
  -- which comes from a torsor on an étale scheme over `V`
  obtain ⟨Y₁, X₁, e, _, e', _, f₁, hsq₁, P₀, Y₂, X₃, a₂, _, b₂, hb₂, a₃, _, f₃, hsq₃, b₃, hb₃, w₃, ⟨y₂, hy₂⟩, ⟨Θ⟩⟩ :=
    HE t (jY ≫ s') gV hV' fV' hYV' hXV' κ l f₂ hl P₀' ⟨y', hyW⟩
  let E₀ : XV.Etale := Scheme.Etale.mk e'
  let N₀ : X₂.Etale := Scheme.Etale.mk a₃
  obtain ⟨k, rfl⟩ : ∃ k : N₀ ⟶ (Scheme.Etale.pullback (l ≫ hV')).obj E₀, leftProj k = b₃ :=
    ⟨MorphismProperty.Over.homMk (pullback.lift b₃ a₃ w₃) (pullback.lift_snd _ _ _), pullback.lift_fst _ _ _⟩
  obtain ⟨P, hP⟩ := exists_torsorInverseImageMap_of_homOver hF (w := hwm) k hφ' ι Θ.app
    (fun Z Z' ψ x ↦ Θ.naturality ψ x) fun Z γ x ↦ by
      refine (Θ.map_smul Z γ x).trans ?_
      exact congrArg (· • Θ.app Z x) (map_restrictUnitGroupMap_leftProj hE k w₃ Z γ).symm
  refine ⟨Y₁, X₁, e ≫ j, inferInstance, e' ≫ j', inferInstance, f₁, hsq₁.paste_horiz hXV, P, Y₂, X₃, a₂ ≫ a₀,
    inferInstance, b₂, ?_, a₃ ≫ a', inferInstance, f₃, hsq₃.paste_horiz hX₂, leftProj k, hb₃,
    leftProj_comp_comp (w := hwm) k, ⟨y₂, ?_⟩, hP⟩
  · rw [reassoc_of% hb₂, reassoc_of% hκ₁, hb₀, Category.assoc]
  · rw [Scheme.Hom.comp_apply, hy₂]
    rfl

end SGA.SGA1.ExposeXIII
