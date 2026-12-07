/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.Etale.InverseImagePair

/-!
# Inverse images in terms of sections: restriction to étale schemes

* `IsInverseImageMap.restrictSquare`: if `A'` on `X'` is the inverse image of `A` on `X`, and `T` is étale over `X`, `T'` étale
  over `X'`, with a map `T' ⟶ T`, then `A'|T'` is the inverse image of `A|T`.
* `IsInverseImageMap.restrictSource`: the same for `X' ⟶ T ⟶ X`.
* `IsInverseImageMap.exists_torsorIso`: two inverse images of the same torsor are isomorphic.
-/

universe u

open CategoryTheory Limits Opposite

-- See the comment in `SGA.Foundations.Etale.Functoriality`.
set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace AlgebraicGeometry.Scheme

section Restrict

variable {X X' T T' : Scheme.{u}} {h : X' ⟶ X} {e : T ⟶ X} [Etale e] {e' : T' ⟶ X'} [Etale e'] {m : T' ⟶ T}
  (w : m ≫ e = e' ≫ h)

/-- The projection `W ×_T T' ⟶ W ×_X X'`. -/
def Etale.squareProj (W : T.Etale) :
    (Etale.map e').obj ((Etale.pullback m).obj W) ⟶ (Etale.pullback h).obj ((Etale.map e).obj W) :=
  MorphismProperty.Over.homMk
    (pullback.lift (pullback.fst W.hom m) (pullback.snd W.hom m ≫ e') (by
      change pullback.fst W.hom m ≫ W.hom ≫ e = _
      rw [pullback.condition_assoc, w, Category.assoc]))
    (pullback.lift_snd _ _ _)

lemma Etale.squareProj_left_fst (W : T.Etale) :
    (Etale.squareProj w W).left ≫ pullback.fst (W.hom ≫ e) h = pullback.fst W.hom m :=
  pullback.lift_fst _ _ _

lemma Etale.squareProj_left_snd (W : T.Etale) :
    (Etale.squareProj w W).left ≫ pullback.snd (W.hom ≫ e) h = pullback.snd W.hom m ≫ e' :=
  pullback.lift_snd _ _ _

lemma Etale.squareProj_naturality {W W' : T.Etale} (φ : W' ⟶ W) :
    (Etale.map e').map ((Etale.pullback m).map φ) ≫ Etale.squareProj w W =
      Etale.squareProj w W' ≫ (Etale.pullback h).map ((Etale.map e).map φ) := by
  have h₁ : ((Etale.pullback m).map φ).left ≫ pullback.fst W.hom m =
      pullback.fst W'.hom m ≫ φ.left := pullback.lift_fst _ _ _
  have h₂ : ((Etale.pullback m).map φ).left ≫ pullback.snd W.hom m = pullback.snd W'.hom m :=
    pullback.lift_snd _ _ _
  have h₅ : ((Etale.pullback h).map ((Etale.map e).map φ)).left ≫
      pullback.fst (W.hom ≫ e) h = pullback.fst (W'.hom ≫ e) h ≫ φ.left := pullback.lift_fst _ _ _
  have h₆ : ((Etale.pullback h).map ((Etale.map e).map φ)).left ≫
      pullback.snd (W.hom ≫ e) h = pullback.snd (W'.hom ≫ e) h := pullback.lift_snd _ _ _
  refine MorphismProperty.Over.Hom.ext (pullback.hom_ext (f := W.hom ≫ e) (g := h) ?_ ?_)
  · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (Etale.squareProj_left_fst w W)).trans (h₁.trans ?_))
    exact ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) h₅).trans
      ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ φ.left) (Etale.squareProj_left_fst w W'))))).symm
  · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (Etale.squareProj_left_snd w W)).trans ?_)
    refine ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ e') h₂)).trans ?_
    exact ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) h₆).trans (Etale.squareProj_left_snd w W'))).symm

variable {A : X.Etaleᵒᵖ ⥤ Type u} {A' : X'.Etaleᵒᵖ ⥤ Type u}
  {α : ∀ W : X.Etale, A.obj (op W) → A'.obj (op ((Etale.pullback h).obj W))}

/-- If `A'` is the inverse image of `A`, then `A'|T'` is the inverse image of `A|T`, for `T` étale over `X` and `T'` étale over
`X'`. -/
theorem IsInverseImageMap.restrictSquare (H : IsInverseImageMap h A A' α) :
    IsInverseImageMap m ((Etale.map e).op ⋙ A) ((Etale.map e').op ⋙ A')
      (fun W x ↦ A'.map (Etale.squareProj w W).op (α ((Etale.map e).obj W) x)) where
  naturality W W' φ x := by
    refine (map_map_eq_of_comp_eq (A := A') (Etale.squareProj_naturality w φ) _).trans ?_
    exact congrArg _ (H.naturality ((Etale.map e).map φ) x)
  exists_local W' x' t := by
    obtain ⟨V, c, U, k, x, ⟨v, hv⟩, hx⟩ := H.exists_local ((Etale.map e').obj W') x' t
    have hW' : Etale W'.hom := W'.prop
    have hcw : c.left ≫ W'.hom ≫ e' = V.hom := MorphismProperty.Over.w c
    let V' : T'.Etale := Etale.mk (c.left ≫ W'.hom)
    have hkw : k.left ≫ pullback.snd U.hom h = V.hom := MorphismProperty.Over.w k
    let k₀ : V.left ⟶ pullback U.hom e := pullback.lift (k.left ≫ pullback.fst U.hom h)
      ((c.left ≫ W'.hom) ≫ m) (by
        rw [Category.assoc, pullback.condition, reassoc_of% hkw, Category.assoc, Category.assoc, w, ← hcw]
        simp only [Category.assoc])
    let k' : V' ⟶ (Etale.pullback m).obj ((Etale.pullback e).obj U) :=
      MorphismProperty.Over.homMk (pullback.lift k₀ (c.left ≫ W'.hom) (pullback.lift_snd _ _ _))
        (pullback.lift_snd _ _ _)
    let ε : (Etale.map e).obj ((Etale.pullback e).obj U) ⟶ U :=
      MorphismProperty.Over.homMk (pullback.fst U.hom e) pullback.condition
    let b : V' ⟶ W' := MorphismProperty.Over.homMk c.left rfl
    let j : (Etale.map e').obj V' ⟶ V :=
      MorphismProperty.Over.homMk (𝟙 V.left) (by
        refine (Category.id_comp _).trans (hcw.symm.trans ?_)
        exact (Category.assoc _ _ _).symm)
    refine ⟨V', b, _, k', A.map ε.op x, ⟨v, hv⟩, ?_⟩
    change A'.map ((Etale.map e').map b).op x' =
      A'.map ((Etale.map e').map k').op (A'.map (Etale.squareProj w _).op (α _ (A.map ε.op x)))
    have hb : (Etale.map e').map b = j ≫ c := MorphismProperty.Over.Hom.ext (Category.id_comp _).symm
    have hk : (Etale.map e').map k' ≫ Etale.squareProj w _ ≫ (Etale.pullback h).map ε = j ≫ k := by
      refine MorphismProperty.Over.Hom.ext (pullback.hom_ext ?_ ?_)
      · change (k'.left ≫ (Etale.squareProj w _).left ≫ ((Etale.pullback h).map ε).left) ≫
          pullback.fst U.hom h = (𝟙 _ ≫ k.left) ≫ pullback.fst U.hom h
        rw [Category.id_comp, Category.assoc, Category.assoc, Etale.pullback_map_left_fst]
        refine (congrArg (k'.left ≫ ·) (pullback.lift_fst_assoc _ _ _ _)).trans ?_
        refine (pullback.lift_fst_assoc _ _ _ _).trans ?_
        exact pullback.lift_fst _ _ _
      · change (k'.left ≫ (Etale.squareProj w _).left ≫ ((Etale.pullback h).map ε).left) ≫
          pullback.snd U.hom h = (𝟙 _ ≫ k.left) ≫ pullback.snd U.hom h
        rw [Category.id_comp, Category.assoc, Category.assoc, Etale.pullback_map_left_snd, hkw]
        refine (congrArg (k'.left ≫ ·) (pullback.lift_snd _ _ _)).trans ?_
        refine (pullback.lift_snd_assoc _ _ _ _).trans ?_
        rw [← hcw]
        simp only [Category.assoc]
    rw [← H.naturality, hb, op_comp, Functor.map_comp_apply, hx, ← Functor.map_comp_apply, ← Functor.map_comp_apply,
      ← Functor.map_comp_apply, ← op_comp, ← op_comp, ← op_comp, Category.assoc, hk]
  eq_local W x y W' k hk t := by
    have hk' : A'.map ((Etale.map e').map k ≫ Etale.squareProj w W).op (α ((Etale.map e).obj W) x) =
        A'.map ((Etale.map e').map k ≫ Etale.squareProj w W).op (α ((Etale.map e).obj W) y) := by
      rw [op_comp, Functor.map_comp_apply, Functor.map_comp_apply]
      exact hk
    obtain ⟨V, b, v, hv, hb⟩ := H.eq_local _ x y _ _ hk' t
    have hWe : Etale W.hom := W.prop
    let V' : T.Etale := Etale.mk (b.left ≫ W.hom)
    let b' : V' ⟶ W := MorphismProperty.Over.homMk b.left rfl
    let j : (Etale.map e).obj V' ⟶ V := MorphismProperty.Over.homMk (𝟙 V.left) (by
      refine (Category.id_comp _).trans ((MorphismProperty.Over.w b).symm.trans ?_)
      exact (Category.assoc _ _ _).symm)
    have hj : (Etale.map e).map b' = j ≫ b := MorphismProperty.Over.Hom.ext (Category.id_comp _).symm
    refine ⟨V', b', v, hv.trans ?_, ?_⟩
    · change pullback.fst (W.hom ≫ e) h ((k.left ≫ (Etale.squareProj w W).left) t) = _
      have h₁ : (k.left ≫ (Etale.squareProj w W).left) ≫ pullback.fst (W.hom ≫ e) h =
          k.left ≫ pullback.fst W.hom m :=
        (Category.assoc _ _ _).trans (congrArg (k.left ≫ ·) (pullback.lift_fst _ _ _))
      exact (Scheme.Hom.comp_apply _ _ _).symm.trans ((congr($h₁ t)).trans (Scheme.Hom.comp_apply _ _ _))
    · change A.map ((Etale.map e).map b').op x = A.map ((Etale.map e).map b').op y
      rw [hj, op_comp, Functor.map_comp_apply, Functor.map_comp_apply, hb]

/-- A sheaf isomorphic to the inverse image is an inverse image. -/
theorem IsInverseImageMap.of_natIso {A'' : X'.Etaleᵒᵖ ⥤ Type u} (H : IsInverseImageMap h A A' α) (i : A' ≅ A'') :
    IsInverseImageMap h A A'' (fun W x ↦ i.hom.app _ (α W x)) where
  naturality W W' φ x := by rw [← NatTrans.naturality_apply, H.naturality]
  exists_local W' x' t := by
    obtain ⟨V, a, W, k, x, ht, hx⟩ := H.exists_local W' (i.inv.app _ x') t
    refine ⟨V, a, W, k, x, ht, ?_⟩
    rw [← NatTrans.naturality_apply i.hom, ← hx, NatTrans.naturality_apply i.hom]
    have h₁ : i.hom.app (op W') (i.inv.app (op W') x') = x' :=
      ConcreteCategory.congr_hom (NatTrans.congr_app i.inv_hom_id (op W')) x'
    exact congrArg _ h₁.symm
  eq_local W x y W' k hk t := by
    refine H.eq_local W x y W' k ?_ t
    rw [← NatTrans.naturality_apply, ← NatTrans.naturality_apply] at hk
    have hb : Function.Bijective (i.hom.app (op W')) := (isIso_iff_bijective _).1 inferInstance
    exact hb.1 hk

variable {m' : X' ⟶ T} (w' : m' ≫ e = h)

/-- The projection `W ×_T X' ⟶ W ×_X X'`. -/
def Etale.sourceProj (W : T.Etale) : (Etale.pullback m').obj W ⟶ (Etale.pullback h).obj ((Etale.map e).obj W) :=
  MorphismProperty.Over.homMk
    (pullback.lift (pullback.fst W.hom m') (pullback.snd W.hom m') (by
      change pullback.fst W.hom m' ≫ W.hom ≫ e = _
      rw [pullback.condition_assoc, w']))
    (pullback.lift_snd _ _ _)

lemma Etale.sourceProj_left_fst (W : T.Etale) :
    (Etale.sourceProj w' W).left ≫ pullback.fst (W.hom ≫ e) h = pullback.fst W.hom m' :=
  pullback.lift_fst _ _ _

/-- If `A'` on `X'` is the inverse image of `A` on `X`, it is also the inverse image of `A|T`, for `T` étale over `X` and
`X' ⟶ T ⟶ X`. -/
theorem IsInverseImageMap.restrictSource (H : IsInverseImageMap h A A' α) :
    IsInverseImageMap m' ((Etale.map e).op ⋙ A) A'
      (fun W x ↦ A'.map (Etale.sourceProj w' W).op (α ((Etale.map e).obj W) x)) := by
  have w₁ : m' ≫ e = 𝟙 X' ≫ h := by rw [w', Category.id_comp]
  let j (U : X'.Etale) : U ⟶ (Etale.map (𝟙 X')).obj U := MorphismProperty.Over.homMk (𝟙 U.left)
    ((Category.id_comp _).trans (Category.comp_id _))
  let j' (U : X'.Etale) : (Etale.map (𝟙 X')).obj U ⟶ U := MorphismProperty.Over.homMk (𝟙 U.left)
    ((Category.id_comp _).trans (Category.comp_id _).symm)
  have hj (U : X'.Etale) : j U ≫ j' U = 𝟙 U := MorphismProperty.Over.Hom.ext (Category.id_comp _)
  have hj' (U : X'.Etale) : j' U ≫ j U = 𝟙 _ := MorphismProperty.Over.Hom.ext (Category.id_comp _)
  let i : (Etale.map (𝟙 X')).op ⋙ A' ≅ A' := NatIso.ofComponents
    (fun U ↦ ⟨A'.map (j U.unop).op, A'.map (j' U.unop).op, by rw [← A'.map_comp, ← op_comp, hj', op_id]; exact A'.map_id _, by
      rw [← A'.map_comp, ← op_comp, hj, op_id]; exact A'.map_id _⟩) fun {U V} f ↦ by
    change A'.map _ ≫ A'.map _ = A'.map _ ≫ A'.map _
    rw [← A'.map_comp, ← A'.map_comp]
    refine congrArg A'.map (Quiver.Hom.unop_inj (MorphismProperty.Over.Hom.ext ?_))
    exact (Category.id_comp _).trans (Category.comp_id _).symm
  have H₁ := (IsInverseImageMap.restrictSquare (e' := 𝟙 X') w₁ H).of_natIso i
  refine Eq.mp ?_ H₁
  congr 1
  funext W x
  change A'.map (j _).op (A'.map (Etale.squareProj w₁ W).op (α _ x)) = _
  refine (Functor.map_comp_apply A' _ _ _).symm.trans ?_
  refine congrArg (fun r : _ ⟶ (Etale.pullback h).obj ((Etale.map e).obj W) ↦ A'.map r.op (α _ x)) ?_
  refine MorphismProperty.Over.Hom.ext (pullback.hom_ext ?_ ?_)
  · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (Etale.squareProj_left_fst w₁ W)).trans ?_)
    exact (Category.id_comp _).trans (Etale.sourceProj_left_fst w' W).symm
  · exact (MorphismProperty.Over.w (j ((Etale.pullback m').obj W) ≫ Etale.squareProj w₁ W)).trans
      (MorphismProperty.Over.w (Etale.sourceProj w' W)).symm

end Restrict

section Unique

variable {T T' : Scheme.{u}} {m : T' ⟶ T} {G : T.Etaleᵒᵖ ⥤ GrpCat.{u}} {G' : T'.Etaleᵒᵖ ⥤ GrpCat.{u}}
  {α : ∀ W : T.Etale, G.obj (op W) →* G'.obj (op ((Etale.pullback m).obj W))}
  (H : IsInverseImageMap m (G ⋙ CategoryTheory.forget GrpCat) (G' ⋙ CategoryTheory.forget GrpCat) fun W g ↦ α W g)
  {P : Torsor T.smallEtaleTopology G} {P₁ P₂ : Torsor T'.smallEtaleTopology G'}
  {θ₁ : ∀ W : T.Etale, P.obj.obj (op W) → P₁.obj.obj (op ((Etale.pullback m).obj W))}
  {θ₂ : ∀ W : T.Etale, P.obj.obj (op W) → P₂.obj.obj (op ((Etale.pullback m).obj W))}

include H in
/-- Two inverse images of the same torsor are isomorphic. -/
theorem IsInverseImageMap.exists_torsorIso
    (hnat₁ : ∀ ⦃W W' : T.Etale⦄ (φ : W' ⟶ W) (x : P.obj.obj (op W)),
      P₁.obj.map ((Etale.pullback m).map φ).op (θ₁ W x) = θ₁ W' (P.obj.map φ.op x))
    (hsmul₁ : ∀ (W : T.Etale) (g : G.obj (op W)) (x : P.obj.obj (op W)), θ₁ W (g • x) = α W g • θ₁ W x)
    (hnat₂ : ∀ ⦃W W' : T.Etale⦄ (φ : W' ⟶ W) (x : P.obj.obj (op W)),
      P₂.obj.map ((Etale.pullback m).map φ).op (θ₂ W x) = θ₂ W' (P.obj.map φ.op x))
    (hsmul₂ : ∀ (W : T.Etale) (g : G.obj (op W)) (x : P.obj.obj (op W)), θ₂ W (g • x) = α W g • θ₂ W x) :
    Nonempty (P₁ ≅ P₂) := by
  have H₁ : IsInverseImageMap m P.toSheaf.obj P₁.toSheaf.obj θ₁ := H.torsor (P := P) (P' := P₁) hnat₁ hsmul₁
  have H₂ : IsInverseImageMap m P.toSheaf.obj P₂.toSheaf.obj θ₂ := H.torsor (P := P) (P' := P₂) hnat₂ hsmul₂
  let ψ : P₁.toSheaf ⟶ P₂.toSheaf := inv H₁.toHom ≫ H₂.toHom
  have hψ (W : T.Etale) (x : P.obj.obj (op W)) : ψ.hom.app _ (θ₁ W x) = θ₂ W x := by
    have h₁ := Sheaf.hom_app_congr _ (IsIso.hom_inv_id_assoc H₁.toHom H₂.toHom)
      (op ((Etale.pullback m).obj W)) (etaleUnitApp m _ W x)
    have h₂ : H₁.toHom.hom.app _ (etaleUnitApp m _ W x) = θ₁ W x := H₁.toHom_unit W x
    have h₃ : H₂.toHom.hom.app _ (etaleUnitApp m _ W x) = θ₂ W x := H₂.toHom_unit W x
    exact (congrArg (ψ.hom.app _) h₂.symm).trans (h₁.trans h₃)
  have hk {V : T'.Etale} {W : T.Etale} (k : V ⟶ (Etale.pullback m).obj W) (x : P.obj.obj (op W)) :
      (show P₂.obj.obj (op V) from ψ.hom.app (op V) (P₁.obj.map k.op (θ₁ W x))) = P₂.obj.map k.op (θ₂ W x) :=
    (NatTrans.naturality_apply ψ.hom k.op (θ₁ W x)).trans (congrArg _ (hψ W x))
  have hmul (U : T'.Etaleᵒᵖ) (g : G'.obj U) (x : P₁.obj.obj U) :
      (show P₂.obj.obj U from ψ.hom.app U (show P₁.obj.obj U from g • x)) =
        g • (show P₂.obj.obj U from ψ.hom.app U x) := by
    let R : Sieve U.unop := Presheaf.equalizerSieve (F := P₂.obj) (X := U)
      (show P₂.obj.obj U from ψ.hom.app U (show P₁.obj.obj U from g • x)) (g • (show P₂.obj.obj U from ψ.hom.app U x))
    have hR : R ∈ T'.smallEtaleTopology U.unop := (mem_smallEtaleTopology_iff _ _).2 fun u ↦ by
      obtain ⟨V, a, W, k, (g₁ : G.obj (op W)), (x₁ : P.obj.obj (op W)), ⟨v, hv⟩, hg, hx⟩ :=
        H.exists_common H₁ (show _ from g) (show P₁.toSheaf.obj.obj (op U.unop) from x) u
      have hg' : G'.map a.op g = G'.map k.op (α W g₁) := hg
      have hx' : P₁.obj.map a.op x = P₁.obj.map k.op (θ₁ W x₁) := hx
      refine ⟨V, a, v, ?_, hv⟩
      change P₂.obj.map a.op (show P₂.obj.obj U from ψ.hom.app U (show P₁.obj.obj U from g • x)) =
        P₂.obj.map a.op (g • (show P₂.obj.obj U from ψ.hom.app U x))
      have e₁ (z : P₁.obj.obj U) (z₁ : P.obj.obj (op W)) (hz : P₁.obj.map a.op z = P₁.obj.map k.op (θ₁ W z₁)) :
          P₂.obj.map a.op (show P₂.obj.obj U from ψ.hom.app U z) = P₂.obj.map k.op (θ₂ W z₁) := by
        refine (NatTrans.naturality_apply ψ.hom a.op z).symm.trans ?_
        exact (congrArg (ψ.hom.app (op V)) hz).trans (hk k z₁)
      rw [e₁ (g • x) (g₁ • x₁) (by rw [Torsor.map_smul', hg', hx', ← Torsor.map_smul', ← hsmul₁]),
        Torsor.map_smul', e₁ x x₁ hx', hg', ← Torsor.map_smul', ← hsmul₂]
    exact (P₂.isSheaf R hR).isSeparatedFor.ext fun V f hf ↦ hf
  let ψ' : P₁ ⟶ P₂ := { hom := ψ.hom, map_smul := hmul }
  exact ⟨asIso ψ'⟩

end Unique

end AlgebraicGeometry.Scheme
