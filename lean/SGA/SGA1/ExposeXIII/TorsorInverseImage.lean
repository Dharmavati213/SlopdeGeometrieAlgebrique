/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.Etale.InverseImageTorsor
import SGA.SGA1.ExposeXIII.CohomologicalPropernessLEOne

/-!
# SGA 1, Exposé XIII, §1: inverse images of groups and torsors, on sections

Notation of `SGA.SGA1.ExposeXIII.CohomologicalPropernessLEOne`: `h : X' ⟶ X`, a sheaf of groups `F` on `X`, `e : T ⟶ X`
étale, `T' ⟶ T₁ ⟶ X'` étale and `m : T' ⟶ T` over `h`.

* `isInverseImageMap_inverseImageGroupMap`: the maps `F(W) → (h^* F)(W ×_T T')` make the restriction of `h^* F` to `T'`
  the inverse image of the restriction of `F` to `T`.
* `TorsorInverseImageMap.isInverseImageMap`: the same for torsors.
* `etalePullbackGroupHom`: the map `h^* F ⟶ h^* G` defined by a map `F ⟶ G` of sheaves of groups.
* `exists_section_of_isIso_baseChangeMap`: for a sheaf of sets `A` whose base change map is an isomorphism, the
  sections of `f'_* h^* A` come locally from sections of `f_* A`.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry Opposite
open AlgebraicGeometry.Scheme (etalePullback etalePushforward etaleBaseChangeMap etaleUnitApp IsInverseImageMap
  isInverseImageMap_unit map_map_eq_of_comp_eq)

-- See the comment in `SGA.Foundations.Etale.Functoriality`.
set_option backward.isDefEq.respectTransparency false

namespace SGA.SGA1.ExposeXIII

section Group

variable {X X' : Scheme.{u}} {h : X' ⟶ X} {G : X.Etaleᵒᵖ ⥤ GrpCat.{u}}
  (hG : Presieve.IsSheaf X.smallEtaleTopology (G ⋙ forget GrpCat))
  {T T₁ T' : Scheme.{u}} {e : T ⟶ X} [Etale e] {e₁ : T₁ ⟶ X'} [Etale e₁] {a : T' ⟶ T₁} [Etale a]
  {m : T' ⟶ T} (w : m ≫ e = a ≫ e₁ ≫ h)

/-- The maps `F(W) → (h^* F)(W ×_T T')` make `h^* F` on `T'` the inverse image of `F` on `T`. -/
theorem isInverseImageMap_inverseImageGroupMap :
    IsInverseImageMap m (restrictGroup G e ⋙ forget GrpCat)
      (((Scheme.Etale.map a).op ⋙ restrictGroup (Scheme.etalePullbackGroup h hG) e₁) ⋙ forget GrpCat)
      (fun W g ↦ inverseImageGroupMap hG w W g) where
  naturality W W' φ x := map_inverseImageGroupMap hG w φ x
  exists_local W' x' t := by
    have Hu := isInverseImageMap_unit h (PresheafOfGroups.toSheaf G hG)
    obtain ⟨V, c, U, k, x, ⟨v, hv⟩, hx⟩ :=
      Hu.exists_local ((Scheme.Etale.map e₁).obj ((Scheme.Etale.map a).obj W')) x' t
    have hW' : Etale W'.hom := W'.prop
    have hcw : c.left ≫ W'.hom ≫ a ≫ e₁ = V.hom := by
      have := MorphismProperty.Over.w c
      rw [← this]
      exact congrArg (c.left ≫ ·) (Category.assoc W'.hom a e₁).symm
    let V' : T'.Etale := Scheme.Etale.mk (c.left ≫ W'.hom)
    have hkw : k.left ≫ pullback.snd U.hom h = V.hom := MorphismProperty.Over.w k
    let k₀ : V.left ⟶ pullback U.hom e := pullback.lift (k.left ≫ pullback.fst U.hom h)
      ((c.left ≫ W'.hom) ≫ m) (by
        rw [Category.assoc, pullback.condition, reassoc_of% hkw, Category.assoc, Category.assoc, w, ← hcw]
        simp only [Category.assoc])
    let k' : V' ⟶ (Scheme.Etale.pullback m).obj ((Scheme.Etale.pullback e).obj U) :=
      MorphismProperty.Over.homMk (pullback.lift k₀ (c.left ≫ W'.hom) (pullback.lift_snd _ _ _))
        (pullback.lift_snd _ _ _)
    let ε : (Scheme.Etale.map e).obj ((Scheme.Etale.pullback e).obj U) ⟶ U :=
      MorphismProperty.Over.homMk (pullback.fst U.hom e) pullback.condition
    let b : V' ⟶ W' := MorphismProperty.Over.homMk c.left rfl
    let j : (Scheme.Etale.map e₁).obj ((Scheme.Etale.map a).obj V') ⟶ V :=
      MorphismProperty.Over.homMk (𝟙 V.left) (by
        refine (Category.id_comp _).trans (hcw.symm.trans ?_)
        change _ = ((c.left ≫ W'.hom) ≫ a) ≫ e₁
        simp only [Category.assoc])
    let F' := Scheme.etalePullbackGroup h hG
    refine ⟨V', b, _, k', G.map ε.op x, ⟨v, hv⟩, ?_⟩
    change F'.map ((Scheme.Etale.map e₁).map ((Scheme.Etale.map a).map b)).op x' =
      F'.map ((Scheme.Etale.map e₁).map ((Scheme.Etale.map a).map k')).op
        (F'.map (inverseImageProj w _).op (etaleUnitApp h (PresheafOfGroups.toSheaf G hG) _ (G.map ε.op x)))
    have e₂ : etaleUnitApp h (PresheafOfGroups.toSheaf G hG) _ (G.map ε.op x) =
        F'.map ((Scheme.Etale.pullback h).map ε).op (etaleUnitApp h (PresheafOfGroups.toSheaf G hG) U x) :=
      (Hu.naturality ε x).symm
    have hb : (Scheme.Etale.map e₁).map ((Scheme.Etale.map a).map b) = j ≫ c :=
      MorphismProperty.Over.Hom.ext (Category.id_comp _).symm
    have hk : (Scheme.Etale.map e₁).map ((Scheme.Etale.map a).map k') ≫ inverseImageProj w _ ≫
        (Scheme.Etale.pullback h).map ε = j ≫ k := by
      refine MorphismProperty.Over.Hom.ext (pullback.hom_ext ?_ ?_)
      · change (k'.left ≫ (inverseImageProj w _).left ≫ ((Scheme.Etale.pullback h).map ε).left) ≫
          pullback.fst U.hom h = (𝟙 _ ≫ k.left) ≫ pullback.fst U.hom h
        rw [Category.id_comp, Category.assoc, Category.assoc, Scheme.Etale.pullback_map_left_fst]
        refine (congrArg (k'.left ≫ ·) (pullback.lift_fst_assoc _ _ _ _)).trans ?_
        refine (pullback.lift_fst_assoc _ _ _ _).trans ?_
        exact pullback.lift_fst _ _ _
      · change (k'.left ≫ (inverseImageProj w _).left ≫ ((Scheme.Etale.pullback h).map ε).left) ≫
          pullback.snd U.hom h = (𝟙 _ ≫ k.left) ≫ pullback.snd U.hom h
        rw [Category.id_comp, Category.assoc, Category.assoc, Scheme.Etale.pullback_map_left_snd, hkw]
        refine (congrArg (k'.left ≫ ·) (pullback.lift_snd _ _ _)).trans ?_
        refine (pullback.lift_snd_assoc _ _ _ _).trans ?_
        rw [← hcw]
        simp only [Category.assoc]
    have hx' : F'.map c.op x' = F'.map k.op (etaleUnitApp h (PresheafOfGroups.toSheaf G hG) U x) := hx
    rw [e₂, hb, op_comp, Functor.map_comp_apply, hx', ← Functor.map_comp_apply, ← Functor.map_comp_apply,
      ← Functor.map_comp_apply, ← op_comp, ← op_comp, ← op_comp, Category.assoc, hk]
  eq_local W x y W' k hk t := by
    have Hu := isInverseImageMap_unit h (PresheafOfGroups.toSheaf G hG)
    let F' := Scheme.etalePullbackGroup h hG
    have hk' : F'.map ((Scheme.Etale.map e₁).map ((Scheme.Etale.map a).map k) ≫ inverseImageProj w W).op
          (etaleUnitApp h (PresheafOfGroups.toSheaf G hG) ((Scheme.Etale.map e).obj W) x) =
        F'.map ((Scheme.Etale.map e₁).map ((Scheme.Etale.map a).map k) ≫ inverseImageProj w W).op
          (etaleUnitApp h (PresheafOfGroups.toSheaf G hG) ((Scheme.Etale.map e).obj W) y) := by
      rw [op_comp, Functor.map_comp_apply, Functor.map_comp_apply]
      exact hk
    obtain ⟨V, b, v, hv, hb⟩ := Hu.eq_local _ x y _ _ hk' t
    have hWe : Etale W.hom := W.prop
    let V' : T.Etale := Scheme.Etale.mk (b.left ≫ W.hom)
    let b' : V' ⟶ W := MorphismProperty.Over.homMk b.left rfl
    let j : (Scheme.Etale.map e).obj V' ⟶ V := MorphismProperty.Over.homMk (𝟙 V.left) (by
      refine (Category.id_comp _).trans ((MorphismProperty.Over.w b).symm.trans ?_)
      exact (Category.assoc _ _ _).symm)
    have hj : (Scheme.Etale.map e).map b' = j ≫ b := MorphismProperty.Over.Hom.ext (Category.id_comp _).symm
    refine ⟨V', b', v, hv.trans ?_, ?_⟩
    · change pullback.fst (W.hom ≫ e) h ((k.left ≫ (inverseImageProj w W).left) t) = _
      have h₁ : (k.left ≫ (inverseImageProj w W).left) ≫ pullback.fst (W.hom ≫ e) h =
          k.left ≫ pullback.fst W.hom m :=
        (Category.assoc _ _ _).trans (congrArg (k.left ≫ ·) (pullback.lift_fst _ _ _))
      exact (Scheme.Hom.comp_apply _ _ _).symm.trans ((congr($h₁ t)).trans (Scheme.Hom.comp_apply _ _ _))
    · change G.map ((Scheme.Etale.map e).map b').op x = G.map ((Scheme.Etale.map e).map b').op y
      have hb' : G.map b.op x = G.map b.op y := hb
      rw [hj, op_comp, Functor.map_comp_apply, Functor.map_comp_apply, hb']

variable {hG w}

/-- The maps `P(W) → P'(W ×_T T')` make `P'` the inverse image of `P`. -/
theorem TorsorInverseImageMap.isInverseImageMap {P : Torsor T.smallEtaleTopology (restrictGroup G e)}
    {P' : Torsor T₁.smallEtaleTopology (restrictGroup (Scheme.etalePullbackGroup h hG) e₁)}
    (Θ : TorsorInverseImageMap hG w P P') :
    IsInverseImageMap m P.toSheaf.obj (Scheme.etaleRestrictTorsor a P').toSheaf.obj Θ.app :=
  (isInverseImageMap_inverseImageGroupMap hG w).torsor (P := P) (P' := Scheme.etaleRestrictTorsor a P')
    (α := fun W ↦ inverseImageGroupMap hG w W) (fun _ _ φ x ↦ Θ.naturality φ x) (fun W g x ↦ Θ.map_smul W g x)

end Group

section GroupHom

variable {X X' : Scheme.{u}} (h : X' ⟶ X) {F G : X.Etaleᵒᵖ ⥤ GrpCat.{u}}
  (hF : Presieve.IsSheaf X.smallEtaleTopology (F ⋙ forget GrpCat))
  (hG : Presieve.IsSheaf X.smallEtaleTopology (G ⋙ forget GrpCat)) (φ : F ⟶ G)

/-- The map of sheaves of sets `h^* F ⟶ h^* G` defined by a map of sheaves of groups. -/
noncomputable def etalePullbackGroupSheafHom :
    (etalePullback h).obj (PresheafOfGroups.toSheaf F hF) ⟶
      (etalePullback h).obj (PresheafOfGroups.toSheaf G hG) :=
  (etalePullback h).map (ObjectProperty.homMk (P := Presheaf.IsSheaf _) (Functor.whiskerRight φ (forget GrpCat)))

lemma etalePullbackGroupSheafHom_unit (W : X.Etale) (x : F.obj (op W)) :
    (etalePullbackGroupSheafHom h hF hG φ).hom.app _ (etaleUnitApp h (PresheafOfGroups.toSheaf F hF) W x) =
      etaleUnitApp h (PresheafOfGroups.toSheaf G hG) W (φ.app (op W) x) :=
  (Sheaf.hom_app_congr _ ((Scheme.etaleAdjunction h).unit.naturality
    (ObjectProperty.homMk (P := Presheaf.IsSheaf _) (Functor.whiskerRight φ (forget GrpCat)) :
      PresheafOfGroups.toSheaf F hF ⟶ PresheafOfGroups.toSheaf G hG)) (op W) x).symm

/-- The map `h^* F ⟶ h^* G` defined by a map `φ : F ⟶ G` of sheaves of groups. -/
noncomputable def etalePullbackGroupHom :
    Scheme.etalePullbackGroup h hF ⟶ Scheme.etalePullbackGroup h hG where
  app U := GrpCat.ofHom (X := (Scheme.etalePullbackGroup h hF).obj U)
    (Y := (Scheme.etalePullbackGroup h hG).obj U) <| MonoidHom.mk'
    (fun x ↦ (etalePullbackGroupSheafHom h hF hG φ).hom.app U x) fun x y ↦ by
      let ψ := etalePullbackGroupSheafHom h hF hG φ
      let F' := Scheme.etalePullbackGroup h hF
      let G' := Scheme.etalePullbackGroup h hG
      have Hu := isInverseImageMap_unit h (PresheafOfGroups.toSheaf F hF)
      let R : Sieve U.unop :=
        { arrows V f := G'.map f.op (show G'.obj U from ψ.hom.app U (show F'.obj U from x * y)) =
            G'.map f.op ((show G'.obj U from ψ.hom.app U x) * (show G'.obj U from ψ.hom.app U y))
          downward_closed := by
            intro V V' f hf g
            rw [op_comp, Functor.map_comp_apply, Functor.map_comp_apply, hf] }
      have hR : R ∈ X'.smallEtaleTopology U.unop := (Scheme.mem_smallEtaleTopology_iff _ _).2 fun u ↦ by
        obtain ⟨V, a, W, k, x₁, y₁, ⟨v, hv⟩, hx, hy⟩ := Hu.exists_common Hu x y u
        refine ⟨V, a, v, ?_, hv⟩
        have hx' : F'.map a.op x = F'.map k.op ((Scheme.etaleUnitGroup h hF).app (op W) x₁) := hx
        have hy' : F'.map a.op y = F'.map k.op ((Scheme.etaleUnitGroup h hF).app (op W) y₁) := hy
        have e₁ (z : F'.obj U) (z₁ : F.obj (op W))
            (hz : F'.map a.op z = F'.map k.op ((Scheme.etaleUnitGroup h hF).app (op W) z₁)) :
            G'.map a.op (show G'.obj U from ψ.hom.app U z) =
              G'.map k.op ((Scheme.etaleUnitGroup h hG).app (op W) (φ.app (op W) z₁)) := by
          refine (NatTrans.naturality_apply ψ.hom a.op z).symm.trans ?_
          refine (congrArg (ψ.hom.app (op V)) hz).trans ?_
          refine (NatTrans.naturality_apply ψ.hom k.op _).trans ?_
          exact congrArg (((etalePullback h).obj (PresheafOfGroups.toSheaf G hG)).obj.map k.op)
            (etalePullbackGroupSheafHom_unit h hF hG φ W z₁)
        change G'.map a.op (show G'.obj U from ψ.hom.app U (show F'.obj U from x * y)) = _
        have e₂ := e₁ (x * y) ((show F.obj (op W) from x₁) * (show F.obj (op W) from y₁)) (by
          rw [map_mul, map_mul, map_mul, hx', hy'])
        rw [e₂, map_mul, map_mul, map_mul, map_mul, e₁ x x₁ hx', e₁ y y₁ hy']
      exact (Scheme.isSheaf_etalePullbackGroup h hG R hR).isSeparatedFor.ext fun V f hf ↦ hf
  naturality U V f := by
    ext x
    exact NatTrans.naturality_apply (etalePullbackGroupSheafHom h hF hG φ).hom f x

lemma etalePullbackGroupHom_unit (W : X.Etale) (x : F.obj (op W)) :
    (etalePullbackGroupHom h hF hG φ).app _ ((Scheme.etaleUnitGroup h hF).app (op W) x) =
      (Scheme.etaleUnitGroup h hG).app (op W) (φ.app (op W) x) :=
  etalePullbackGroupSheafHom_unit h hF hG φ W x

variable {φ}

/-- The inverse image of an injective map of sheaves of groups is injective. -/
lemma injective_etalePullbackGroupHom (hφ : ∀ U, Function.Injective (φ.app U)) (U : X'.Etaleᵒᵖ) :
    Function.Injective ((etalePullbackGroupHom h hF hG φ).app U) := by
  intro x y hxy
  let ψ := etalePullbackGroupSheafHom h hF hG φ
  have Hu := isInverseImageMap_unit h (PresheafOfGroups.toSheaf F hF)
  have Hv := isInverseImageMap_unit h (PresheafOfGroups.toSheaf G hG)
  let A := (etalePullback h).obj (PresheafOfGroups.toSheaf F hF)
  let B := (etalePullback h).obj (PresheafOfGroups.toSheaf G hG)
  have hR : Presheaf.equalizerSieve (F := A.obj) (X := U) x y ∈ X'.smallEtaleTopology U.unop :=
    (Scheme.mem_smallEtaleTopology_iff _ _).2 fun u ↦ by
      obtain ⟨V, a, W, k, x₁, y₁, ⟨v, rfl⟩, hx, hy⟩ := Hu.exists_common Hu x y u
      have e₁ (z : A.obj.obj U) (z₁ : F.obj (op W))
          (hz : A.obj.map a.op z = A.obj.map k.op (etaleUnitApp h (PresheafOfGroups.toSheaf F hF) W z₁)) :
          B.obj.map a.op (ψ.hom.app U z) =
            B.obj.map k.op (etaleUnitApp h (PresheafOfGroups.toSheaf G hG) W (φ.app (op W) z₁)) := by
        refine (NatTrans.naturality_apply ψ.hom a.op z).symm.trans ?_
        refine (congrArg (ψ.hom.app (op V)) hz).trans ?_
        refine (NatTrans.naturality_apply ψ.hom k.op _).trans ?_
        exact congrArg (B.obj.map k.op) (etalePullbackGroupSheafHom_unit h hF hG φ W z₁)
      have h₁ : B.obj.map k.op (etaleUnitApp h (PresheafOfGroups.toSheaf G hG) W (φ.app (op W) x₁)) =
          B.obj.map k.op (etaleUnitApp h (PresheafOfGroups.toSheaf G hG) W (φ.app (op W) y₁)) := by
        rw [← e₁ x x₁ hx, ← e₁ y y₁ hy]
        exact congrArg _ hxy
      obtain ⟨V', b, V₁, a₁, l, ⟨v', rfl⟩, hl, h₂⟩ := Hv.exists_map_eq k h₁ v
      have h₃ : F.map a₁.op x₁ = F.map a₁.op y₁ := by
        apply hφ
        rw [NatTrans.naturality_apply, NatTrans.naturality_apply]
        exact h₂
      refine ⟨V', b ≫ a, v', ?_, Scheme.Hom.comp_apply b.left a.left v'⟩
      have e₂ (z : A.obj.obj U) (z₁ : F.obj (op W))
          (hz : A.obj.map a.op z = A.obj.map k.op (etaleUnitApp h (PresheafOfGroups.toSheaf F hF) W z₁)) :
          A.obj.map (b ≫ a).op z =
            A.obj.map l.op (etaleUnitApp h (PresheafOfGroups.toSheaf F hF) V₁ (F.map a₁.op z₁)) := by
        rw [op_comp, Functor.map_comp_apply, hz, ← map_map_eq_of_comp_eq hl]
        exact congrArg (A.obj.map l.op) (Hu.naturality a₁ z₁)
      change A.obj.map (b ≫ a).op x = A.obj.map (b ≫ a).op y
      rw [e₂ x x₁ hx, e₂ y y₁ hy, h₃]
  exact (((isSheaf_iff_isSheaf_of_type _ _).1 A.property) _ hR).isSeparatedFor.ext fun V f hf ↦ hf

end GroupHom

section BaseChange

variable {X Y X' Y' : Scheme.{u}} {f : X ⟶ Y} {g : Y' ⟶ Y} {h : X' ⟶ X} {f' : X' ⟶ Y'}

/-- If the base change map `g^* f_* A ⟶ f'_* h^* A` is an isomorphism, every section of `h^* A` over `X' ×_{Y'} V'` comes,
near each point of `V'`, from a section of `A` over some `X ×_Y V`. -/
theorem exists_section_of_isIso_baseChangeMap (w : h ≫ f = f' ≫ g) (A : Sheaf X.smallEtaleTopology (Type u))
    [IsIso ((etaleBaseChangeMap w).app A)] (V' : Y'.Etale)
    (x' : ((etalePullback h).obj A).obj.obj (op ((Scheme.Etale.pullback f').obj V'))) (y : V'.left) :
    ∃ (N : Y'.Etale) (c : N ⟶ V') (V : Y.Etale) (l : N ⟶ (Scheme.Etale.pullback g).obj V)
      (x : A.obj.obj (op ((Scheme.Etale.pullback f).obj V))), y ∈ Set.range c.left ∧
      ((etalePullback h).obj A).obj.map ((Scheme.Etale.pullback f').map c).op x' =
        ((etalePullback h).obj A).obj.map
          ((Scheme.Etale.pullback f').map l ≫ (Scheme.Etale.baseChangeComparison w).app V).op
          (etaleUnitApp h A _ x) := by
  let β := (etaleBaseChangeMap w).app A
  have hβ : Function.Bijective (β.hom.app (op V')) := Torsor.bijective_hom_app_of_isIso β (op V')
  obtain ⟨z, hz⟩ := hβ.2 x'
  obtain ⟨N, c, V, l, x, hy, hx⟩ :=
    (isInverseImageMap_unit g ((etalePushforward f).obj A)).exists_local V' z y
  refine ⟨N, c, V, l, x, hy, ?_⟩
  have h₁ : ((etalePullback h).obj A).obj.map ((Scheme.Etale.pullback f').map c).op x' =
      β.hom.app (op N) (((etalePullback g).obj ((etalePushforward f).obj A)).obj.map c.op z) := by
    rw [← hz]
    exact (NatTrans.naturality_apply β.hom c.op z).symm
  rw [h₁, hx, op_comp, Functor.map_comp_apply]
  refine (NatTrans.naturality_apply β.hom l.op _).trans ?_
  exact congrArg (((etalePullback h).obj A).obj.map ((Scheme.Etale.pullback f').map l).op)
    (Scheme.etaleBaseChangeMap_app_unit w A V x)

end BaseChange

end SGA.SGA1.ExposeXIII
