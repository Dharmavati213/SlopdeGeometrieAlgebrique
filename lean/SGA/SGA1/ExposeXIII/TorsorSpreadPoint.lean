/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeXIII.TorsorSpreadMap

/-!
# Torsors near a point, and change of base

Take a commutative square

```
U' --h--> U
|i'       |i
X' --g--> X
```

with `i`, `i'` quasi-compact and quasi-separated, and a geometric point `ξ'` of `X'`. Let `K` be `U ×_X Spec 𝒪^{sh}` at `g(ξ')`, up to
an isomorphism, and `K'` the same for `U'`. Let `F` be a sheaf of groups on `U`. Suppose that a torsor `P'` on `U'` under the inverse
image of `F` becomes, on `K'`, the inverse image of a torsor on `K`. Then, near `ξ'`, the torsor `P'` is the inverse image of a
torsor on `U ×_X V`, with `V` an étale neighbourhood of `g(ξ')` (`exists_torsor_sectionMap_of_strictLocalization`).

The maps of sections needed on `K` and `K'` exist: `exists_sectionMap_comp_eq`.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry Opposite
open AlgebraicGeometry.Scheme (SectionMap etalePullbackTorsor etaleRestrictTorsor)

-- See the comment in `SGA.Foundations.Etale.Functoriality`.
set_option backward.isDefEq.respectTransparency false

namespace SGA.SGA1.ExposeXIII

section Comparison

variable {T T' T'' : Scheme.{u}} {m : T' ⟶ T} {m' : T'' ⟶ T'} {G : T.Etaleᵒᵖ ⥤ GrpCat.{u}} {G' : T'.Etaleᵒᵖ ⥤ GrpCat.{u}}
  {G'' : T''.Etaleᵒᵖ ⥤ GrpCat.{u}} {Φ : SectionMap m (G ⋙ forget GrpCat) (G' ⋙ forget GrpCat)}

/-- Let `T'' ⟶ T' ⟶ T`. If `G'` on `T'` and `G''` on `T''` are inverse images of `G`, then `G''` is an inverse image of `G'`, in a
compatible way. -/
theorem exists_sectionMap_comp_eq (hG : Presieve.IsSheaf T.smallEtaleTopology (G ⋙ forget GrpCat))
    (hG' : Presieve.IsSheaf T'.smallEtaleTopology (G' ⋙ forget GrpCat))
    (hG'' : Presieve.IsSheaf T''.smallEtaleTopology (G'' ⋙ forget GrpCat)) (H : Φ.IsInverseImage) (hΦ : Φ.IsGroupMap)
    (t : T'' ⟶ T) (ht : m' ≫ m = t) {Ψ : SectionMap t (G ⋙ forget GrpCat) (G'' ⋙ forget GrpCat)} (HΨ : Ψ.IsInverseImage)
    (hΨ : Ψ.IsGroupMap) :
    ∃ Φ' : SectionMap m' (G' ⋙ forget GrpCat) (G'' ⋙ forget GrpCat), Φ'.IsInverseImage ∧ Φ'.IsGroupMap ∧
      ∀ ⦃W : T.Etale⦄ ⦃N : T''.Etale⦄ (j : N.left ⟶ W.left) (hj : j ≫ W.hom = N.hom ≫ t) (g : G.obj (op W)),
        (Φ.comp Φ' t ht).app j hj g = Ψ.app j hj g := by
  let υ := SectionMap.unitGroup m' hG'
  have Hυ := SectionMap.isInverseImage_unitGroup (m := m') hG'
  have hυ := SectionMap.isGroupMap_unitGroup (m := m') hG'
  obtain ⟨ι, hι, hι'⟩ := SectionMap.exists_groupIso hG (Scheme.isSheaf_etalePullbackGroup m' hG') hG'' (H.comp Hυ t ht)
    (hΦ.comp hυ t ht) HΨ hΨ
  have hb (U : T''.Etaleᵒᵖ) : Function.Bijective (ι.app U) := ConcreteCategory.bijective_of_isIso (ι.app U)
  let Φ' : SectionMap m' (G' ⋙ forget GrpCat) (G'' ⋙ forget GrpCat) :=
    υ.postcomp (A₁ := G'' ⋙ forget GrpCat) (Functor.whiskerRight ι (forget GrpCat))
  have hΦ' {W : T'.Etale} {V : T''.Etale} (k : V.left ⟶ W.left) (hk : k ≫ W.hom = V.hom ≫ m') (g : G'.obj (op W)) :
      Φ'.gapp k hk g = ι.app _ (υ.gapp k hk g) := rfl
  refine ⟨Φ', ⟨fun V x' v ↦ ?_, fun W x y V k hk h v ↦ ?_⟩, fun W V k hk g g' ↦ ?_, fun W N j hj g ↦ hι' W N j hj g⟩
  · obtain ⟨y', hy'⟩ := (hb (op V)).2 x'
    obtain ⟨V', a, W, k, hk, x, hv, hx⟩ := Hυ.exists_local V y' v
    refine ⟨V', a, W, k, hk, x, hv, ?_⟩
    have h₁ : G''.map a.op x' = ι.app _ ((Scheme.etalePullbackGroup m' hG').map a.op y') := by
      rw [← hy', NatTrans.naturality_apply]
    exact h₁.trans (congrArg (ι.app (op V')) hx)
  · exact Hυ.eq_local W x y V k hk ((hb (op V)).1 h) v
  · rw [hΦ', hΦ', hΦ', hυ, map_mul]

end Comparison

section Point

variable {X X' U U' : Scheme.{u}} {i : U ⟶ X} {i' : U' ⟶ X'} {g : X' ⟶ X} {h : U' ⟶ U} (w : h ≫ i = i' ≫ g)
  [QuasiCompact i] [QuasiSeparated i] [QuasiCompact i'] [QuasiSeparated i'] {Ω : Type u} [Field Ω] [IsSepClosed Ω]
  (ξ' : Spec (.of Ω) ⟶ X')

/-- The projection `U ×_X V ⟶ V`, for an étale neighbourhood `V` of a geometric point. -/
noncomputable abbrev nbhdFst (i : U ⟶ X) {ξ : Spec (.of Ω) ⟶ X} (k : ξ.AffineEtaleNbhd) :
    (ξ.affineEtaleNbhdPullbackDiagram i).obj k ⟶ k.nbhd.left :=
  pullback.fst k.nbhd.hom i

/-- The projection `U ×_X V ⟶ U`, for an étale neighbourhood `V` of a geometric point. -/
noncomputable abbrev nbhdSnd (i : U ⟶ X) {ξ : Spec (.of Ω) ⟶ X} (k : ξ.AffineEtaleNbhd) :
    (ξ.affineEtaleNbhdPullbackDiagram i).obj k ⟶ U :=
  (Scheme.Hom.affineEtaleNbhdPullbackDiagramSnd i ξ).app k

omit [QuasiCompact i] [QuasiSeparated i] [QuasiCompact i'] [QuasiSeparated i'] in
/-- Étale neighbourhoods of `g(ξ')` are refined by étale neighbourhoods of `ξ'`. -/
lemma exists_nbhd_hom (k : (ξ' ≫ g).AffineEtaleNbhd) :
    ∃ (l : ξ'.AffineEtaleNbhd) (b : l.nbhd.left ⟶ k.nbhd.left) (m : (ξ'.affineEtaleNbhdPullbackDiagram i').obj l ⟶
        ((ξ' ≫ g).affineEtaleNbhdPullbackDiagram i).obj k), b ≫ k.nbhd.hom = l.nbhd.hom ≫ g ∧ m ≫ nbhdFst i k = nbhdFst i' l ≫ b ∧
      m ≫ nbhdSnd i k = nbhdSnd i' l ≫ h ∧ l.point.left ≫ b = k.point.left ∧
      Scheme.strictLocalizationPullbackMap w ξ' ≫ ((ξ' ≫ g).affineEtaleNbhdPullbackCone i).π.app k =
        (ξ'.affineEtaleNbhdPullbackCone i').π.app l ≫ m := by
  let V₀ : X'.Etale := (Scheme.Etale.pullback g).obj k.nbhd
  let v₀ := (Scheme.pointSmallEtaleFiberHom g ξ').app k.nbhd k.point
  obtain ⟨l, ⟨φ⟩⟩ := ξ'.exists_affineEtaleNbhdFunctor_hom ⟨V₀, v₀⟩
  have hφ : φ.1.left ≫ pullback.snd k.nbhd.hom g = l.nbhd.hom := MorphismProperty.Over.w φ.1
  let b : l.nbhd.left ⟶ k.nbhd.left := φ.1.left ≫ pullback.fst k.nbhd.hom g
  have hb : b ≫ k.nbhd.hom = l.nbhd.hom ≫ g := by
    rw [Category.assoc, pullback.condition, reassoc_of% hφ]
  let m : pullback l.nbhd.hom i' ⟶ pullback k.nbhd.hom i := pullback.lift (pullback.fst _ _ ≫ b) (pullback.snd _ _ ≫ h) (by
    rw [Category.assoc, hb, pullback.condition_assoc, Category.assoc, w])
  have hm₁ : m ≫ pullback.fst _ _ = pullback.fst _ _ ≫ b := pullback.lift_fst _ _ _
  have hm₂ : m ≫ pullback.snd _ _ = pullback.snd _ _ ≫ h := pullback.lift_snd _ _ _
  have hbp : l.point.left ≫ b = k.point.left := by
    have h₁ : l.point.left ≫ φ.1.left = v₀.left := congrArg CommaMorphism.left φ.2
    have h₂ : v₀.left ≫ pullback.fst k.nbhd.hom g = k.point.left := by simp [v₀, Scheme.pointSmallEtaleFiberHom]
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ pullback.fst k.nbhd.hom g) h₁).trans h₂)
  refine ⟨l, b, m, hb, hm₁, hm₂, hbp, ?_⟩
  have e₁ : ((ξ' ≫ g).affineEtaleNbhdPullbackCone i).π.app k ≫ pullback.fst k.nbhd.hom i =
      pullback.fst (ξ' ≫ g).fromSpecStrictLocalization i ≫ (ξ' ≫ g).etaleNbhdHom k.nbhd k.point := by
    simp [pullback.map]
  have e₂ : (ξ'.affineEtaleNbhdPullbackCone i').π.app l ≫ pullback.fst l.nbhd.hom i' =
      pullback.fst ξ'.fromSpecStrictLocalization i' ≫ ξ'.etaleNbhdHom l.nbhd l.point := by
    simp [pullback.map]
  have e₃ : ((ξ' ≫ g).affineEtaleNbhdPullbackCone i).π.app k ≫ pullback.snd k.nbhd.hom i =
      pullback.snd (ξ' ≫ g).fromSpecStrictLocalization i := by
    simp [pullback.map]
  have e₄ : (ξ'.affineEtaleNbhdPullbackCone i').π.app l ≫ pullback.snd l.nbhd.hom i' =
      pullback.snd ξ'.fromSpecStrictLocalization i' := by
    simp [pullback.map]
  have e₅ : ξ'.etaleNbhdHom l.nbhd l.point ≫ b = g.strictLocalizationMap ξ' ≫ (ξ' ≫ g).etaleNbhdHom k.nbhd k.point := by
    have h₁ : ξ'.etaleNbhdHom l.nbhd l.point ≫ φ.1.left = ξ'.etaleNbhdHom V₀ v₀ :=
      (ξ'.etaleNbhdHom_naturality φ.1 l.point).trans (congrArg (ξ'.etaleNbhdHom V₀) φ.2)
    rw [← Scheme.Hom.etaleNbhdHom_pullback_fst, ← Category.assoc]
    exact congrArg (· ≫ pullback.fst k.nbhd.hom g) h₁
  refine pullback.hom_ext ?_ ?_
  · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) e₁).trans ?_)
    refine Eq.trans ?_ ((Category.assoc _ _ _).trans (congrArg ((ξ'.affineEtaleNbhdPullbackCone i').π.app l ≫ ·) hm₁)).symm
    rw [Scheme.strictLocalizationPullbackMap_fst_assoc, ← e₅, reassoc_of% e₂]
  · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) e₃).trans ?_)
    refine Eq.trans ?_ ((Category.assoc _ _ _).trans (congrArg ((ξ'.affineEtaleNbhdPullbackCone i').π.app l ≫ ·) hm₂)).symm
    rw [Scheme.strictLocalizationPullbackMap_snd, reassoc_of% e₄]

variable {F : U.Etaleᵒᵖ ⥤ GrpCat.{u}} (hF : Presieve.IsSheaf U.smallEtaleTopology (F ⋙ forget GrpCat))
  {F' : U'.Etaleᵒᵖ ⥤ GrpCat.{u}} (hF' : Presieve.IsSheaf U'.smallEtaleTopology (F' ⋙ forget GrpCat))
  {Φ : SectionMap h (F ⋙ forget GrpCat) (F' ⋙ forget GrpCat)} (H : Φ.IsInverseImage) (hΦ : Φ.IsGroupMap)
  {K K' : Scheme.{u}} (κ : K ⟶ pullback (ξ' ≫ g).fromSpecStrictLocalization i) [IsIso κ]
  (κ' : K' ⟶ pullback ξ'.fromSpecStrictLocalization i') [IsIso κ'] {r : K' ⟶ K}
  (hr : r ≫ κ = κ' ≫ Scheme.strictLocalizationPullbackMap w ξ')
  {q : K ⟶ U} (hq : κ ≫ pullback.snd _ _ = q) {q' : K' ⟶ U'} (hq' : κ' ≫ pullback.snd _ _ = q') (hrq : r ≫ q = q' ≫ h)
  {A : K.Etaleᵒᵖ ⥤ GrpCat.{u}} (hA : Presieve.IsSheaf K.smallEtaleTopology (A ⋙ forget GrpCat))
  {A' : K'.Etaleᵒᵖ ⥤ GrpCat.{u}} (hA' : Presieve.IsSheaf K'.smallEtaleTopology (A' ⋙ forget GrpCat))
  {Φq : SectionMap q (F ⋙ forget GrpCat) (A ⋙ forget GrpCat)} (Hq : Φq.IsInverseImage) (hΦq : Φq.IsGroupMap)
  {Φr : SectionMap r (A ⋙ forget GrpCat) (A' ⋙ forget GrpCat)} (hΦr : Φr.IsGroupMap)
  {Φq' : SectionMap q' (F' ⋙ forget GrpCat) (A' ⋙ forget GrpCat)} (Hq' : Φq'.IsInverseImage) (hΦq' : Φq'.IsGroupMap)
  (hcomp : ∀ ⦃W : U.Etale⦄ ⦃N : K'.Etale⦄ (j : N.left ⟶ W.left) (hj : j ≫ W.hom = N.hom ≫ q' ≫ h) (x : F.obj (op W)),
    (Φ.comp Φq' (q' ≫ h) rfl).app j hj x = (Φq.comp Φr (q' ≫ h) hrq).app j hj x)

/-- The map `K ⟶ U ×_X V`, for an étale neighbourhood `V`. -/
noncomputable abbrev nbhdProj {ξ : Spec (.of Ω) ⟶ X} {K : Scheme.{u}} (κ : K ⟶ pullback ξ.fromSpecStrictLocalization i)
    (k : ξ.AffineEtaleNbhd) : K ⟶ (ξ.affineEtaleNbhdPullbackDiagram i).obj k :=
  κ ≫ (ξ.affineEtaleNbhdPullbackCone i).π.app k

omit [QuasiCompact i] [QuasiSeparated i] [IsSepClosed Ω] in
lemma nbhdProj_nbhdSnd [IsSepClosed Ω] {ξ : Spec (.of Ω) ⟶ X} {K : Scheme.{u}} (κ : K ⟶ pullback ξ.fromSpecStrictLocalization i)
    {q : K ⟶ U} (hq : κ ≫ pullback.snd _ _ = q) (k : ξ.AffineEtaleNbhd) : nbhdProj κ k ≫ nbhdSnd i k = q := by
  rw [Category.assoc, Scheme.Hom.affineEtaleNbhdPullbackCone_π_app_snd, hq]

include hF hF' H hΦ w hr hq hq' hrq hA hA' Hq hΦq hΦr Hq' hΦq' hcomp in
/-- Let `P'` be a torsor on `U'` under the inverse image of `F`, which becomes on `K'` the inverse image of a torsor `Q` on `K`. There
are an étale neighbourhood `V` of `g(ξ')`, a torsor `P` on `U ×_X V` under `F`, an étale neighbourhood `V'` of `ξ'` and a map
`V' ⟶ V` over `X' ⟶ X`, such that `P'` and the inverse image of `P` agree on `U' ×_{X'} V'`. -/
theorem exists_torsor_sectionMap_of_strictLocalization (P' : Torsor U'.smallEtaleTopology F')
    {Q : Torsor K.smallEtaleTopology A} {Q' : Torsor K'.smallEtaleTopology A'} {Θ' : SectionMap q' P'.obj Q'.obj}
    (hΘ' : Φq'.IsEquivariant Θ') {Ψ : SectionMap r Q.obj Q'.obj} (hΨ : Φr.IsEquivariant Ψ) :
    ∃ (k : (ξ' ≫ g).AffineEtaleNbhd)
      (P : Torsor (((ξ' ≫ g).affineEtaleNbhdPullbackDiagram i).obj k).smallEtaleTopology (restrictGroup F (nbhdSnd i k)))
      (l : ξ'.AffineEtaleNbhd) (b : l.nbhd.left ⟶ k.nbhd.left)
      (m : (ξ'.affineEtaleNbhdPullbackDiagram i').obj l ⟶ ((ξ' ≫ g).affineEtaleNbhdPullbackDiagram i).obj k)
      (hm : m ≫ nbhdSnd i k = nbhdSnd i' l ≫ h)
      (Θ : SectionMap m P.obj (etaleRestrictTorsor (nbhdSnd i' l) P').obj) (ΘP : SectionMap (nbhdProj κ k) P.obj Q.obj),
      b ≫ k.nbhd.hom = l.nbhd.hom ≫ g ∧ m ≫ nbhdFst i k = nbhdFst i' l ≫ b ∧ l.point.left ≫ b = k.point.left ∧
      SectionMap.IsEquivariant (G := restrictGroup F (nbhdSnd i k)) (G' := restrictGroup F' (nbhdSnd i' l))
        (Φ.restrict (nbhdSnd i k) (nbhdSnd i' l) m hm) (P := P) (P' := etaleRestrictTorsor (nbhdSnd i' l) P') Θ ∧
      SectionMap.IsEquivariant (G := restrictGroup F (nbhdSnd i k))
        (Φq.restrictSource (nbhdSnd i k) (nbhdProj κ k) (nbhdProj_nbhdSnd κ hq k)) (P := P) (P' := Q) ΘP := by
  let c := ((ξ' ≫ g).affineEtaleNbhdPullbackCone i).extend κ
  let c' := (ξ'.affineEtaleNbhdPullbackCone i').extend κ'
  have hc : IsLimit c := IsLimit.extendIso (s := (ξ' ≫ g).affineEtaleNbhdPullbackCone i) κ ((ξ' ≫ g).isLimitAffineEtaleNbhdPullbackCone i)
  have hc' : IsLimit c' := IsLimit.extendIso (s := ξ'.affineEtaleNbhdPullbackCone i') κ' (ξ'.isLimitAffineEtaleNbhdPullbackCone i')
  have hwe (k : (ξ' ≫ g).AffineEtaleNbhd) : WeaklyEtale (c.π.app k) := by
    have h₁ := weaklyEtale_affineEtaleNbhdPullbackCone i (ξ' ≫ g) k
    have h₂ : WeaklyEtale κ := inferInstance
    exact MorphismProperty.comp_mem @WeaklyEtale κ _ h₂ h₁
  let C (k : (ξ' ≫ g).AffineEtaleNbhd) (l : ξ'.AffineEtaleNbhd) (m : (ξ'.affineEtaleNbhdPullbackDiagram i').obj l ⟶
      ((ξ' ≫ g).affineEtaleNbhdPullbackDiagram i).obj k) : Prop :=
    ∃ b : l.nbhd.left ⟶ k.nbhd.left, b ≫ k.nbhd.hom = l.nbhd.hom ≫ g ∧ m ≫ nbhdFst i k = nbhdFst i' l ≫ b ∧
      l.point.left ≫ b = k.point.left
  have hcof (k : (ξ' ≫ g).AffineEtaleNbhd) : ∃ (l : ξ'.AffineEtaleNbhd) (m : (ξ'.affineEtaleNbhdPullbackDiagram i').obj l ⟶
      ((ξ' ≫ g).affineEtaleNbhdPullbackDiagram i).obj k), m ≫ nbhdSnd i k = nbhdSnd i' l ≫ h ∧
        r ≫ c.π.app k = c'.π.app l ≫ m ∧ C k l m := by
    obtain ⟨l, b, m, hb, hm₁, hm₂, hbp, hm₃⟩ := exists_nbhd_hom w ξ' k
    refine ⟨l, m, hm₂, ?_, b, hb, hm₁, hbp⟩
    change r ≫ κ ≫ _ = (κ' ≫ _) ≫ m
    rw [reassoc_of% hr, hm₃, Category.assoc]
  have hC ⦃k : (ξ' ≫ g).AffineEtaleNbhd⦄ ⦃l l' : ξ'.AffineEtaleNbhd⦄ (f : l' ⟶ l) (m) (hm : C k l m) :
      C k l' ((ξ'.affineEtaleNbhdPullbackDiagram i').map f ≫ m) := by
    obtain ⟨b, hb, hm, hbp⟩ := hm
    have h₁ : (ξ'.affineEtaleNbhdDiagram.map f) ≫ l.nbhd.hom = l'.nbhd.hom :=
      Over.w ((Scheme.Etale.forget X').map (ξ'.affineEtaleNbhdFunctor.map f).1)
    have h₂ : (ξ'.affineEtaleNbhdPullbackDiagram i').map f ≫ nbhdFst i' l = nbhdFst i' l' ≫ ξ'.affineEtaleNbhdDiagram.map f :=
      (ξ'.affineEtaleNbhdPullbackDiagramFst i').naturality f
    have h₃ : l'.point.left ≫ ξ'.affineEtaleNbhdDiagram.map f = l.point.left :=
      congrArg CommaMorphism.left (ξ'.affineEtaleNbhdFunctor.map f).2
    refine ⟨ξ'.affineEtaleNbhdDiagram.map f ≫ b, ?_, ?_, ?_⟩
    · exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hb).trans ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ g) h₁)))
    · rw [Category.assoc, hm, reassoc_of% h₂]
    · exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ b) h₃).trans hbp)
  obtain ⟨k, P, l, m, hm, Θ, ΘP, hΘ, -, ⟨b, hb, hmb, hbp⟩, hΘP⟩ := exists_torsor_sectionMap_of_isLimit hF hF' H hΦ hc
    (Scheme.Hom.affineEtaleNbhdPullbackDiagramSnd i (ξ' ≫ g)) (q := q) (fun k ↦ nbhdProj_nbhdSnd κ hq k) hc'
    (Scheme.Hom.affineEtaleNbhdPullbackDiagramSnd i' ξ') (q' := q') (fun l ↦ nbhdProj_nbhdSnd κ' hq' l) hrq C hcof hC hA hA' Hq hΦq
    hΦr Hq' hΦq' hcomp P' hΘ' hΨ
  exact ⟨k, P, l, b, m, hm, Θ, ΘP, hb, hmb, hbp, hΘ, hΘP⟩

end Point

section Unique

/-- Two torsors on `U` that are isomorphic on `K` are isomorphic on `U ×_X V`, for an étale neighbourhood `V` of the point. -/
theorem exists_iso_of_strictLocalization_iso {X U : Scheme.{u}} {i : U ⟶ X} [QuasiCompact i] [QuasiSeparated i] {Ω : Type u}
    [Field Ω] [IsSepClosed Ω] {ξ : Spec (.of Ω) ⟶ X} {F : U.Etaleᵒᵖ ⥤ GrpCat.{u}}
    (hF : Presieve.IsSheaf U.smallEtaleTopology (F ⋙ forget GrpCat)) {K : Scheme.{u}} (κ : K ⟶ pullback ξ.fromSpecStrictLocalization i) [IsIso κ]
    {q : K ⟶ U} (hq : κ ≫ pullback.snd _ _ = q) (R₁ R₂ : Torsor U.smallEtaleTopology F)
    (φ : etalePullbackTorsor q hF R₁ ≅ etalePullbackTorsor q hF R₂) :
    ∃ k : ξ.AffineEtaleNbhd, Nonempty (etaleRestrictTorsor (nbhdSnd i k) R₁ ≅ etaleRestrictTorsor (nbhdSnd i k) R₂) :=
  exists_iso_of_isLimit (IsLimit.extendIso (s := ξ.affineEtaleNbhdPullbackCone i) κ (ξ.isLimitAffineEtaleNbhdPullbackCone i))
    (Scheme.Hom.affineEtaleNbhdPullbackDiagramSnd i ξ) (p := q) (fun k ↦ nbhdProj_nbhdSnd κ hq k) hF R₁ R₂ φ

end Unique


end SGA.SGA1.ExposeXIII
