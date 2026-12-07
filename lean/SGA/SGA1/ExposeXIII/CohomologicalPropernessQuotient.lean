/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.Etale.InverseImagePair
import SGA.SGA1.ExposeXIII.CohomologicalPropernessLEZeroQuotient

/-!
# SGA 1, Exposé XIII, 1.13 3): quotients by a subgroup

Let `F ⟶ G` be an injective map of sheaves of groups on `X`, and `Q` a torsor under `G`.

* `isCohomologicallyProperLEZero_of_isQuotient`: if `F` is cohomologically proper in dimension `≤ 1` and `G` in dimension `≤ 0`,
  then the sheaf of sets `Q/F` is cohomologically proper in dimension `≤ 0`.

The proof is that of SGA. Two sections of `Q/F` define two torsors `P`, `P'` under `F`. The sheaf that says where the sections
agree is the equalizer of two maps `Hom(P, P') ⇉ Hom(Q, Q)`, so it is cohomologically proper in dimension `≤ 0`. A section of the
inverse image of `Q/F` is a torsor `P'` under `F'` with a map `P' ⟶ Q'`. By hypothesis `P'` comes locally from a torsor `P` under
`F`. The map is then a section of the inverse image of `Hom(P ∧ G, Q)`, and it comes locally from a section of `Hom(P ∧ G, Q)`.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry Opposite
open AlgebraicGeometry.Scheme (etalePullback etalePushforward etaleBaseChangeMap etaleUnitApp IsInverseImageMap
  isInverseImageMap_unit map_map_eq_of_comp_eq)

-- See the comment in `SGA.Foundations.Etale.Functoriality`.
set_option backward.isDefEq.respectTransparency false

namespace SGA.SGA1.ExposeXIII

section InverseImage

variable {X X' : Scheme.{u}} {h : X' ⟶ X} {T T₁ T' : Scheme.{u}} {e : T ⟶ X} [Etale e] {e₁ : T₁ ⟶ X'} [Etale e₁] {a : T' ⟶ T₁}
  [Etale a] {m : T' ⟶ T} (w : m ≫ e = a ≫ e₁ ≫ h)

/-- The restriction to an étale scheme, as a sheaf. -/
noncomputable abbrev restrictSheaf (e : T ⟶ X) [Etale e] (A : Sheaf X.smallEtaleTopology (Type u)) :
    Sheaf T.smallEtaleTopology (Type u) :=
  ((Scheme.Etale.map e).sheafPushforwardContinuous (Type u) T.smallEtaleTopology X.smallEtaleTopology).obj A

/-- The maps `A(W) → (h^* A)(W ×_T T')` make `h^* A` on `T'` the inverse image of `A` on `T`, where `T` is étale over `X` and `T'`
is étale over `X'`. -/
theorem isInverseImageMap_inverseImageProj (A : Sheaf X.smallEtaleTopology (Type u)) :
    IsInverseImageMap m (restrictSheaf e A).obj (restrictSheaf a (restrictSheaf e₁ ((etalePullback h).obj A))).obj
      (fun W x ↦ ((etalePullback h).obj A).obj.map (inverseImageProj w W).op
        (etaleUnitApp h A ((Scheme.Etale.map e).obj W) x)) where
  naturality W W' φ x := by
    refine (map_map_eq_of_comp_eq (A := ((etalePullback h).obj A).obj) (inverseImageProj_naturality w φ) _).trans ?_
    exact congrArg _ ((isInverseImageMap_unit h A).naturality ((Scheme.Etale.map e).map φ) x)
  exists_local W' x' t := by
    have Hu := isInverseImageMap_unit h A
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
    let A' := (etalePullback h).obj A
    refine ⟨V', b, _, k', A.obj.map ε.op x, ⟨v, hv⟩, ?_⟩
    change A'.obj.map ((Scheme.Etale.map e₁).map ((Scheme.Etale.map a).map b)).op x' =
      A'.obj.map ((Scheme.Etale.map e₁).map ((Scheme.Etale.map a).map k')).op
        (A'.obj.map (inverseImageProj w _).op (etaleUnitApp h A _ (A.obj.map ε.op x)))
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
    rw [← Hu.naturality, hb, op_comp, Functor.map_comp_apply, hx, ← Functor.map_comp_apply, ← Functor.map_comp_apply,
      ← Functor.map_comp_apply, ← op_comp, ← op_comp, ← op_comp, Category.assoc, hk]
  eq_local W x y W' k hk t := by
    have Hu := isInverseImageMap_unit h A
    let A' := (etalePullback h).obj A
    have hk' : A'.obj.map ((Scheme.Etale.map e₁).map ((Scheme.Etale.map a).map k) ≫ inverseImageProj w W).op
          (etaleUnitApp h A ((Scheme.Etale.map e).obj W) x) =
        A'.obj.map ((Scheme.Etale.map e₁).map ((Scheme.Etale.map a).map k) ≫ inverseImageProj w W).op
          (etaleUnitApp h A ((Scheme.Etale.map e).obj W) y) := by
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
    · change A.obj.map ((Scheme.Etale.map e).map b').op x = A.obj.map ((Scheme.Etale.map e).map b').op y
      rw [hj, op_comp, Functor.map_comp_apply, Functor.map_comp_apply, hb]

/-- The section of the restriction to `E` of a sheaf `A` given by a section of `A` over `E`. -/
noncomputable def sectionOver {T : Scheme.{u}} (A : Sheaf T.smallEtaleTopology (Type u)) (E : T.Etale) (x : A.obj.obj (op E))
    (U : E.left.Etaleᵒᵖ) : (restrictSheaf E.hom A).obj.obj U :=
  A.obj.map (show (Scheme.Etale.map E.hom).obj U.unop ⟶ E from MorphismProperty.Over.homMk U.unop.hom rfl).op x

lemma map_sectionOver {T : Scheme.{u}} (A : Sheaf T.smallEtaleTopology (Type u)) (E : T.Etale) (x : A.obj.obj (op E))
    ⦃U V : E.left.Etaleᵒᵖ⦄ (f : U ⟶ V) :
    (restrictSheaf E.hom A).obj.map f (sectionOver A E x U) = sectionOver A E x V := by
  refine (Functor.map_comp_apply A.obj _ _ _).symm.trans ?_
  refine congrArg (fun r : _ ⟶ E ↦ A.obj.map r.op x) (MorphismProperty.Over.Hom.ext ?_)
  exact MorphismProperty.Over.w f.unop

end InverseImage

section Agreement

variable {S X Y : Scheme.{u}} {s : Y ⟶ S} {f : X ⟶ Y} {F G : X.Etaleᵒᵖ ⥤ GrpCat.{u}}
  {hF : Presieve.IsSheaf X.smallEtaleTopology (F ⋙ forget GrpCat)}
  {hG : Presieve.IsSheaf X.smallEtaleTopology (G ⋙ forget GrpCat)} {φ : F ⟶ G}

/-- The sheaf that says where two sections of `Q/F` agree is cohomologically proper in dimension `≤ 0`. -/
lemma isCohomologicallyProperLEZero_agreementSheaf (hφ : ∀ U, Function.Injective (φ.app U))
    (HF : IsCohomologicallyProperLEZeroGroup s f F hF) (HG : IsCohomologicallyProperLEZeroGroup s f G hG)
    {Y₁ X₁ : Scheme.{u}} (e : Y₁ ⟶ Y) [Etale e] (e' : X₁ ⟶ X) [Etale e'] (f₁ : X₁ ⟶ Y₁) (hsq : IsPullback e' f₁ f e)
    {Q : Torsor X₁.smallEtaleTopology (restrictGroup G e')} {A : Sheaf X₁.smallEtaleTopology (Type u)} {π : Q.obj ⟶ A.obj}
    (hA : Torsor.IsQuotient (F := restrictGroup F e') (Functor.whiskerLeft (Scheme.Etale.map e').op φ) Q A π)
    (x y : ∀ U, A.obj.obj U) (hx : ∀ ⦃U V : X₁.Etaleᵒᵖ⦄ (f : U ⟶ V), A.obj.map f (x U) = x V)
    (hy : ∀ ⦃U V : X₁.Etaleᵒᵖ⦄ (f : U ⟶ V), A.obj.map f (y U) = y V) :
    IsCohomologicallyProperLEZero (e ≫ s) f₁ (agreementSheaf x y hx hy) := by
  obtain ⟨i, a, b, w, ⟨hl⟩⟩ := Torsor.exists_isLimit_fork_agreementSheaf (F := restrictGroup F e')
    (φ := Functor.whiskerLeft (Scheme.Etale.map e').op φ) (fun U ↦ hφ _) hA x y hx hy
  exact IsCohomologicallyProperLEZero.of_fork i a b w hl
    ((isCohomologicallyProperLEZeroGroup_iff_homSheaf hF).1 HF e e' f₁ hsq _ _)
    ((isCohomologicallyProperLEZeroGroup_iff_homSheaf hG).1 HG e e' f₁ hsq Q Q).leNegOne

/-- Sections of `Q/F` with the same inverse image agree locally on `Y`. -/
lemma exists_map_eq_of_isQuotient (hφ : ∀ U, Function.Injective (φ.app U))
    (HF : IsCohomologicallyProperLEZeroGroup s f F hF) (HG : IsCohomologicallyProperLEZeroGroup s f G hG)
    {Q : Torsor X.smallEtaleTopology G} {A : Sheaf X.smallEtaleTopology (Type u)} {π : Q.obj ⟶ A.obj}
    (hA : Torsor.IsQuotient φ Q A π) {S' Y' X' : Scheme.{u}} {t : S' ⟶ S} {s' : Y' ⟶ S'} {g : Y' ⟶ Y} {h : X' ⟶ X}
    {f' : X' ⟶ Y'} (hY : IsPullback g s' s t) (hX : IsPullback h f' f g) (V : Y.Etale)
    (x y : A.obj.obj (op ((Scheme.Etale.pullback f).obj V))) (N : Y'.Etale) (k : N ⟶ (Scheme.Etale.pullback g).obj V)
    (hk : ((etalePullback h).obj A).obj.map
        ((Scheme.Etale.pullback f').map k ≫ (Scheme.Etale.baseChangeComparison hX.w).app V).op (etaleUnitApp h A _ x) =
      ((etalePullback h).obj A).obj.map
        ((Scheme.Etale.pullback f').map k ≫ (Scheme.Etale.baseChangeComparison hX.w).app V).op (etaleUnitApp h A _ y))
    (n : N.left) : ∃ (V' : Y.Etale) (a : V' ⟶ V) (v : V'.left), a.left v = pullback.fst V.hom g (k.left n) ∧
      A.obj.map ((Scheme.Etale.pullback f).map a).op x = A.obj.map ((Scheme.Etale.pullback f).map a).op y := by
  have hVe : Etale V.hom := V.prop
  have hNe : Etale N.hom := N.prop
  let E := (Scheme.Etale.pullback f).obj V
  have hEe : Etale E.hom := E.prop
  let f₂ : E.left ⟶ V.left := pullback.fst V.hom f
  have hsq : IsPullback E.hom f₂ f V.hom := (IsPullback.of_hasPullback V.hom f).flip
  let E'' := (Scheme.Etale.pullback f').obj N
  let f₂'' : E''.left ⟶ N.left := pullback.fst N.hom f'
  have hsq'' : IsPullback E''.hom f₂'' f' N.hom := (IsPullback.of_hasPullback N.hom f').flip
  let kk : E'' ⟶ (Scheme.Etale.pullback h).obj E :=
    (Scheme.Etale.pullback f').map k ≫ (Scheme.Etale.baseChangeComparison hX.w).app V
  -- the square
  have hkk : leftProj kk ≫ f₂ = f₂'' ≫ leftProj k := by
    have h₁ : ((Scheme.Etale.pullback f').map k).left ≫ pullback.fst ((Scheme.Etale.pullback g).obj V).hom f' =
        pullback.fst N.hom f' ≫ k.left := pullback.lift_fst _ _ _
    have h₂ := Scheme.Etale.baseChangeComparisonHom_fst_fst' hX.w V
    change ((((Scheme.Etale.pullback f').map k).left ≫ Scheme.Etale.baseChangeComparisonHom hX.w V.hom) ≫
      pullback.fst E.hom h) ≫ pullback.fst V.hom f = _
    rw [Category.assoc, Category.assoc, h₂, reassoc_of% h₁]
  have hsq₂ : IsPullback (leftProj kk) f₂'' f₂ (leftProj k) := by
    refine IsPullback.of_right (h₁₂ := E.hom) (h₂₂ := V.hom) (v₁₃ := f) ?_ hkk hsq
    rw [leftProj_comp, leftProj_comp]
    exact hsq''.paste_horiz hX
  -- the sheaf `D` where `x = y`
  have hA₂ := hA.restrict E.left.smallEtaleTopology (Scheme.Etale.map E.hom)
  let D := agreementSheaf (sectionOver A E x) (sectionOver A E y) (map_sectionOver A E x) (map_sectionOver A E y)
  have HD : IsCohomologicallyProperLEZero (V.hom ≫ s) f₂ D :=
    isCohomologicallyProperLEZero_agreementSheaf hφ HF HG V.hom E.hom f₂ hsq hA₂ _ _ _ _
  have hσ : leftProj k ≫ V.hom ≫ s = (N.hom ≫ s') ≫ t := by
    rw [← Category.assoc, leftProj_comp, Category.assoc, hY.w, Category.assoc]
  have het := etale_pullback_lift hY (leftProj_comp k) hσ
  have hiso : IsIso ((etaleBaseChangeMap hsq₂.w).app D) := HD.isIso_of_etale hσ hsq₂
  -- its inverse image has a section
  have hne : Nonempty (((etalePullback (leftProj kk)).obj D).obj.obj
      (op ((Scheme.Etale.pullback f₂'').obj (Scheme.Etale.top N.left)))) := by
    refine Scheme.exists_nonempty_etalePullback _ D (fun U ↦ inferInstance) _ fun v ↦ ?_
    obtain ⟨V₁, a₁, v₁, hv₁, h₁⟩ := (isInverseImageMap_unit h A).eq_local E x y E'' kk hk
      (((Scheme.Etale.pullback f₂'').obj (Scheme.Etale.top N.left)).hom v)
    have hV₁ : Etale V₁.hom := V₁.prop
    have ha₁ : Etale a₁.left := by
      have : Etale (a₁.left ≫ E.hom) := by rw [MorphismProperty.Over.w a₁]; infer_instance
      exact Etale.of_comp a₁.left E.hom
    refine ⟨Scheme.Etale.mk a₁.left, v₁, ?_, (nonempty_agreementSheaf_iff _ _ _ _ _).2 ?_⟩
    · exact hv₁.trans (Scheme.Hom.comp_apply _ _ _).symm
    · let j : (Scheme.Etale.map E.hom).obj (Scheme.Etale.mk a₁.left) ⟶ V₁ := MorphismProperty.Over.homMk (𝟙 _)
        ((Category.id_comp _).trans (MorphismProperty.Over.w a₁).symm)
      have hj : (show (Scheme.Etale.map E.hom).obj (Scheme.Etale.mk a₁.left) ⟶ E from
          MorphismProperty.Over.homMk a₁.left rfl) = j ≫ a₁ := MorphismProperty.Over.Hom.ext (Category.id_comp _).symm
      have h₂ (z : A.obj.obj (op E)) : sectionOver A E z (op (Scheme.Etale.mk a₁.left)) = A.obj.map j.op (A.obj.map a₁.op z) := by
        refine Eq.trans ?_ (Functor.map_comp_apply A.obj a₁.op j.op z)
        exact congrArg (fun r : _ ⟶ E ↦ A.obj.map r.op z) hj
      rw [h₂, h₂, h₁]
  -- hence `D` has a section locally on `V`
  obtain ⟨N₃, c, V₃, l, d, ⟨n₃, hn₃⟩, -⟩ :=
    exists_section_of_isIso_baseChangeMap hsq₂.w D (Scheme.Etale.top N.left) hne.some n
  have hV₃ : Etale V₃.hom := V₃.prop
  let V' : Y.Etale := (Scheme.Etale.map V.hom).obj V₃
  let a : V' ⟶ V := MorphismProperty.Over.homMk V₃.hom rfl
  refine ⟨V', a, pullback.fst V₃.hom (leftProj k) (l.left n₃), ?_, ?_⟩
  · have hl : l.left ≫ pullback.snd V₃.hom (leftProj k) = N₃.hom := MorphismProperty.Over.w l
    have hc : c.left = N₃.hom := (Category.comp_id _).symm.trans (MorphismProperty.Over.w c)
    have h₁ : (l.left ≫ pullback.fst V₃.hom (leftProj k)) ≫ V₃.hom = N₃.hom ≫ k.left ≫ pullback.fst V.hom g := by
      rw [Category.assoc, pullback.condition, reassoc_of% hl]
    have h₂ : N₃.hom n₃ = n := (congr($hc.symm n₃)).trans hn₃
    have h₃ := congr($h₁ n₃)
    rw [Scheme.Hom.comp_apply, Scheme.Hom.comp_apply, Scheme.Hom.comp_apply, Scheme.Hom.comp_apply, h₂] at h₃
    exact h₃
  · have hd : sectionOver A E x _ = sectionOver A E y _ := (nonempty_agreementSheaf_iff _ _ _ _ _).1 ⟨d⟩
    let j := (Scheme.etalePullbackMapIso hsq V₃).inv
    have hj : j ≫ (show (Scheme.Etale.map E.hom).obj ((Scheme.Etale.pullback f₂).obj V₃) ⟶ E from
        MorphismProperty.Over.homMk ((Scheme.Etale.pullback f₂).obj V₃).hom rfl) = (Scheme.Etale.pullback f).map a := by
      rw [Iso.inv_comp_eq]
      refine MorphismProperty.Over.Hom.ext (pullback.hom_ext ?_ ?_)
      · have h₁ : ((Scheme.Etale.pullback f).map a).left ≫ pullback.fst V.hom f = pullback.fst (V₃.hom ≫ V.hom) f ≫ V₃.hom :=
          Scheme.Etale.pullback_map_left_fst f _
        have h₂ := Scheme.etalePullbackMapIso_hom_left_fst hsq V₃
        change pullback.snd V₃.hom f₂ ≫ f₂ = ((Scheme.etalePullbackMapIso hsq V₃).hom.left ≫ _) ≫ _
        rw [Category.assoc, h₁, reassoc_of% h₂, pullback.condition]
      · have h₁ : ((Scheme.Etale.pullback f).map a).left ≫ pullback.snd V.hom f = pullback.snd (V₃.hom ≫ V.hom) f :=
          Scheme.Etale.pullback_map_left_snd f _
        have h₂ := Scheme.etalePullbackMapIso_hom_left_snd hsq V₃
        change pullback.snd V₃.hom f₂ ≫ E.hom = ((Scheme.etalePullbackMapIso hsq V₃).hom.left ≫ _) ≫ _
        rw [Category.assoc, h₁, h₂]
    have h₂ (z : A.obj.obj (op E)) : A.obj.map ((Scheme.Etale.pullback f).map a).op z =
        A.obj.map j.op (sectionOver A E z (op ((Scheme.Etale.pullback f₂).obj V₃))) := by
      refine Eq.trans ?_ (Functor.map_comp_apply A.obj _ j.op z)
      exact (congrArg (fun r : _ ⟶ E ↦ A.obj.map r.op z) hj).symm
    rw [h₂, h₂, hd]

end Agreement

section Surjective

variable {S X Y : Scheme.{u}} {s : Y ⟶ S} {f : X ⟶ Y} {F G : X.Etaleᵒᵖ ⥤ GrpCat.{u}}
  {hF : Presieve.IsSheaf X.smallEtaleTopology (F ⋙ forget GrpCat)}
  {hG : Presieve.IsSheaf X.smallEtaleTopology (G ⋙ forget GrpCat)} {φ : F ⟶ G}

/-- The map `Hom(P ∧ G, Q) ⟶ Q/F` that sends a map to the image of `P`. -/
lemma exists_desc_pairToHom {C : Type*} [Category* C] {J : GrothendieckTopology C} {F G : Cᵒᵖ ⥤ GrpCat.{u}} {φ : F ⟶ G}
    {P : Torsor J F} {R Q : Torsor J G} (ι : Torsor.HomOver φ P R) {A : Sheaf J (Type u)} {π : Q.obj ⟶ A.obj}
    (hA : Torsor.IsQuotient φ Q A π) [∀ T : C, Small.{u} (R.over T ⟶ Q.over T)] :
    ∃ δ : Torsor.homSheaf R Q ⟶ A, ∀ (W : C) (p : P.obj.obj (op W)) (q : Q.obj.obj (op W)),
      δ.hom.app (op W) ((Torsor.pairToHom ι (Q' := Q)).app (op W) ((p, q) : P.obj.obj (op W) × Q.obj.obj (op W))) =
        π.app (op W) q := by
  let τ : pairPresheaf P.obj Q.obj ⟶ A.obj :=
    { app := fun U ↦ ↾fun x : P.obj.obj U × Q.obj.obj U ↦ π.app U x.2
      naturality := fun U V f ↦ ConcreteCategory.hom_ext _ _ fun (x : P.obj.obj U × Q.obj.obj U) ↦
        NatTrans.naturality_apply π f x.2 }
  obtain ⟨δ, hδ⟩ := exists_desc_of_locally_surjective ((isSheaf_iff_isSheaf_of_type _ _).1 A.property)
    (Torsor.pairToHom ι (Q' := Q)) (Torsor.pairToHom_locally_surjective ι) τ fun U e e' h ↦ by
      have h₁ := (Torsor.pairToHom_eq_iff ι e.1 e'.1 e.2 e'.2).1 h
      change π.app _ e.2 = π.app _ e'.2
      exact (hA.app_eq_iff _ _).2 ⟨_, h₁.symm⟩
  exact ⟨ObjectProperty.homMk (P := Presheaf.IsSheaf _) δ, fun W p q ↦ hδ W ((p, q) : P.obj.obj (op W) × Q.obj.obj (op W))⟩

variable {X' : Scheme.{u}} {h : X' ⟶ X} {Q : Torsor X.smallEtaleTopology G} {A : Sheaf X.smallEtaleTopology (Type u)}
  {π : Q.toSheaf ⟶ A}

variable (h) in
/-- The inverse image of `Q ⟶ Q/F`. -/
noncomputable abbrev pullbackQuotientMap (π : Q.toSheaf ⟶ A) :
    (Scheme.etalePullbackTorsor h hG Q).toSheaf ⟶ (etalePullback h).obj A :=
  (isInverseImageMap_unit h Q.toSheaf).lift π

/-- The inverse image of `Q/F` is the quotient of the inverse images. -/
lemma isQuotient_etalePullback (hφ : ∀ U, Function.Injective (φ.app U)) (hA : Torsor.IsQuotient φ Q A π.hom) :
    Torsor.IsQuotient (etalePullbackGroupHom h hF hG φ) (Scheme.etalePullbackTorsor h hG Q) ((etalePullback h).obj A)
      (pullbackQuotientMap (hG := hG) h π).hom := by
  refine Torsor.IsQuotient.inverseImage (α := fun W ↦ ((Scheme.etaleUnitGroup h hG).app (op W)).hom)
    (β := fun W ↦ ((Scheme.etaleUnitGroup h hF).app (op W)).hom)
    (isInverseImageMap_unit h (PresheafOfGroups.toSheaf F hF)) (fun U ↦ ?_) (Scheme.isSheaf_etalePullbackGroup h hF)
    (fun W x ↦ ?_) (isInverseImageMap_unit h Q.toSheaf) (fun W g x ↦ ?_) hA
  · exact injective_etalePullbackGroupHom h hF hG hφ U
  · exact etalePullbackGroupHom_unit h hF hG φ W x
  · exact Scheme.etaleUnitApp_smul h hG Q W g x

variable {T T₁ T' : Scheme.{u}} {e : T ⟶ X} [Etale e] {e₁ : T₁ ⟶ X'} [Etale e₁] {a : T' ⟶ T₁} [Etale a] {m : T' ⟶ T}
  (w : m ≫ e = a ≫ e₁ ≫ h)

/-- Let `P''` be a torsor under the inverse image of `F`, with an equivariant map to the inverse image of `Q`, which sends `P''` to
a section `x''` of the inverse image of `Q/F`. If `P''` comes from `P` on `T`, then `x''` comes on `T'` from a section of the
inverse image of `Hom(P ∧ G, Q)`. -/
lemma exists_section_homSheaf (hA : Torsor.IsQuotient φ Q A π.hom)
    {P : Torsor T.smallEtaleTopology (restrictGroup F e)}
    {P'' : Torsor T₁.smallEtaleTopology (restrictGroup (Scheme.etalePullbackGroup h hF) e₁)}
    (Θ : TorsorInverseImageMap hF w P P'')
    (ι'' : Torsor.HomOver (restrictPullbackGroupHom hF hG φ e₁) P''
      (Scheme.etaleRestrictTorsor e₁ (Scheme.etalePullbackTorsor h hG Q)))
    {x'' : ∀ U, (restrictSheaf e₁ ((etalePullback h).obj A)).obj.obj U}
    (hx'' : ∀ ⦃U V : T₁.Etaleᵒᵖ⦄ (f : U ⟶ V), (restrictSheaf e₁ ((etalePullback h).obj A)).obj.map f (x'' U) = x'' V)
    (hP : ∀ (U : T₁.Etaleᵒᵖ) (p : P''.obj.obj U),
      (pullbackQuotientMap (hG := hG) h π).hom.app _ (ι''.hom.app U p) = x'' U) :
    ∃ (R : Torsor T.smallEtaleTopology (restrictGroup G e))
      (δ : Torsor.homSheaf R (Scheme.etaleRestrictTorsor e Q) ⟶ restrictSheaf e A)
      (z : ∀ U, ((etalePullback m).obj (Torsor.homSheaf R (Scheme.etaleRestrictTorsor e Q))).obj.obj U),
      (∀ ⦃U V : T'.Etaleᵒᵖ⦄ (f : U ⟶ V), ((etalePullback m).obj _).obj.map f (z U) = z V) ∧
      ∀ U, ((etalePullback m).map δ ≫ (isInverseImageMap_inverseImageProj w A).toHom).hom.app U (z U) =
        x'' (op ((Scheme.Etale.map a).obj U.unop)) := by
  let φ₁ : restrictGroup F e ⟶ restrictGroup G e := Functor.whiskerLeft (Scheme.Etale.map e).op φ
  have hG₁ := isSheaf_restrictGroup hG e
  have hA₁ := hA.restrict T.smallEtaleTopology (Scheme.Etale.map e)
  let R := P.changeGroup φ₁ hG₁
  let ι : Torsor.HomOver φ₁ P R := P.toChangeGroup φ₁ hG₁
  obtain ⟨δ, hδ⟩ := exists_desc_pairToHom ι (Q := Scheme.etaleRestrictTorsor e Q) hA₁
  have HQ := isInverseImageMap_inverseImageProj w Q.toSheaf
  obtain ⟨z, hz, hzx⟩ := IsInverseImageMap.exists_graphSection_map_eq (φ := φ₁)
    (φ' := Functor.whiskerLeft (Scheme.Etale.map a).op (restrictPullbackGroupHom hF hG φ e₁))
    (P := P) (P' := Scheme.etaleRestrictTorsor a P'') (Q := Scheme.etaleRestrictTorsor e Q)
    (Q' := Scheme.etaleRestrictTorsor a (Scheme.etaleRestrictTorsor e₁ (Scheme.etalePullbackTorsor h hG Q)))
    (β := fun W ↦ inverseImageGroupMap hF w W) (α := fun W ↦ inverseImageGroupMap hG w W)
    (isInverseImageMap_inverseImageGroupMap hF w) (fun W x ↦ etalePullbackGroupHom_inverseImageGroupMap hF hG w W x)
    Θ.isInverseImageMap HQ (fun W g x ↦ Θ.map_smul W g x) (fun W g x ↦ by
      refine (congrArg (((etalePullback h).obj Q.toSheaf).obj.map (inverseImageProj w W).op)
        (Scheme.etaleUnitApp_smul h hG Q ((Scheme.Etale.map e).obj W) g x)).trans ?_
      exact (Scheme.etalePullbackTorsor h hG Q).map_smul' (inverseImageProj w W).op _ _)
    (E := Torsor.homSheaf R (Scheme.etaleRestrictTorsor e Q)) (Torsor.pairToHom ι) (fun W g p q ↦ by
      have h₁ := (Torsor.pairToHom_eq_iff ι p (g • p) q (φ₁.app _ g • q)).2 (by
        rw [(P.diff_eq_iff).2 rfl])
      exact h₁.symm)
    (restrictHomOver hF ι'' a) (isInverseImageMap_inverseImageProj w A) δ
    (π := Functor.whiskerLeft (Scheme.Etale.map e).op π.hom)
    (π' := Functor.whiskerLeft (Scheme.Etale.map a).op
      (Functor.whiskerLeft (Scheme.Etale.map e₁).op (pullbackQuotientMap (hG := hG) h π).hom)) hδ (fun W q ↦ by
      refine (NatTrans.naturality_apply (pullbackQuotientMap (hG := hG) h π).hom (inverseImageProj w W).op _).trans ?_
      exact congrArg _ ((isInverseImageMap_unit h Q.toSheaf).lift_app π ((Scheme.Etale.map e).obj W) q))
    (x' := fun U ↦ x'' (op ((Scheme.Etale.map a).obj U.unop))) (fun U V r ↦ hx'' ((Scheme.Etale.map a).op.map r))
    (fun U p ↦ hP _ p)
  exact ⟨R, δ, z, hz, hzx⟩

end Surjective

section Main

variable {S X Y : Scheme.{u}} {s : Y ⟶ S} {f : X ⟶ Y} {F G : X.Etaleᵒᵖ ⥤ GrpCat.{u}}
  {hF : Presieve.IsSheaf X.smallEtaleTopology (F ⋙ forget GrpCat)}
  {hG : Presieve.IsSheaf X.smallEtaleTopology (G ⋙ forget GrpCat)} {φ : F ⟶ G}

/-- Every section of the inverse image of `Q/F` comes locally from a section of `Q/F`. -/
lemma exists_section_of_isQuotient (hφ : ∀ U, Function.Injective (φ.app U)) (HF : IsSurjectiveBaseChangeR1 s f hF)
    (HG : IsCohomologicallyProperLEZeroGroup s f G hG) {Q : Torsor X.smallEtaleTopology G}
    {A : Sheaf X.smallEtaleTopology (Type u)} {π : Q.toSheaf ⟶ A} (hA : Torsor.IsQuotient φ Q A π.hom)
    {S' Y' X' : Scheme.{u}} {t : S' ⟶ S} {s' : Y' ⟶ S'} {g : Y' ⟶ Y} {h : X' ⟶ X} {f' : X' ⟶ Y'}
    (hY : IsPullback g s' s t) (hX : IsPullback h f' f g) (N : Y'.Etale)
    (x : ((etalePullback h).obj A).obj.obj (op ((Scheme.Etale.pullback f').obj N))) (n : N.left) :
    ∃ (V : Y'.Etale) (a : V ⟶ N) (W : Y.Etale) (k : V ⟶ (Scheme.Etale.pullback g).obj W)
      (y : A.obj.obj (op ((Scheme.Etale.pullback f).obj W))), n ∈ Set.range a.left ∧
      ((etalePullback h).obj A).obj.map ((Scheme.Etale.pullback f').map a).op x =
        ((etalePullback h).obj A).obj.map
          ((Scheme.Etale.pullback f').map k ≫ (Scheme.Etale.baseChangeComparison hX.w).app W).op (etaleUnitApp h A _ y) := by
  have hNe : Etale N.hom := N.prop
  let A' := (etalePullback h).obj A
  let E'' := (Scheme.Etale.pullback f').obj N
  let e'₁ : E''.left ⟶ X' := E''.hom
  have hEe : Etale e'₁ := E''.prop
  let f'₁ : E''.left ⟶ N.left := pullback.fst N.hom f'
  have hsq : IsPullback e'₁ f'₁ f' N.hom := (IsPullback.of_hasPullback N.hom f').flip
  -- the torsor defined by the section
  have hA' := (isQuotient_etalePullback (h := h) (hF := hF) (hG := hG) hφ hA).restrict E''.left.smallEtaleTopology
    (Scheme.Etale.map e'₁)
  have hx' := map_sectionOver A' E'' x
  let P'' : Torsor E''.left.smallEtaleTopology (restrictGroup (Scheme.etalePullbackGroup h hF) e'₁) :=
    hA'.fiberTorsor (fun U ↦ injective_etalePullbackGroupHom h hF hG hφ _) (sectionOver A' E'' x) hx'
  let ι'' : Torsor.HomOver (restrictPullbackGroupHom hF hG φ e'₁) P''
      (Scheme.etaleRestrictTorsor e'₁ (Scheme.etalePullbackTorsor h hG Q)) :=
    hA'.fiberTorsorHomOver (fun U ↦ injective_etalePullbackGroupHom h hF hG hφ _) (sectionOver A' E'' x) hx'
  -- it comes locally from a torsor
  obtain ⟨Y₁, X₁, e, _, e', _, f₁, hsq₁, P, Y'₂, X'₂, a, _, b, hb, a', _, f'₂, hsq₂, b', hb', w, ⟨y₂, hy₂⟩, ⟨Θ⟩⟩ :=
    HF t s' g h f' hY hX N.hom e'₁ f'₁ hsq P'' n
  obtain ⟨R, δ, z, hz, hzx⟩ := exists_section_homSheaf w hA Θ ι'' hx' (fun U p ↦ p.2)
  -- the section of the inverse image of `Hom(R, Q)` comes locally from a section of `Hom(R, Q)`
  let E₀ := Torsor.homSheaf R (Scheme.etaleRestrictTorsor e' Q)
  have HE : IsCohomologicallyProperLEZero (e ≫ s) f₁ E₀ :=
    (isCohomologicallyProperLEZeroGroup_iff_homSheaf hG).1 HG e e' f₁ hsq₁ _ _
  have hσ : b ≫ e ≫ s = ((a ≫ N.hom) ≫ s') ≫ t := by rw [reassoc_of% hb, hY.w, Category.assoc, Category.assoc]
  have hb₁ : b ≫ e = (a ≫ N.hom) ≫ g := by rw [hb, Category.assoc]
  have het := etale_pullback_lift hY hb₁ hσ
  have hsq₃ : IsPullback b' f'₂ f₁ b := by
    refine IsPullback.of_right (h₁₂ := e') (h₂₂ := e) (v₁₃ := f) ?_ hb' hsq₁
    rw [w, hb]
    exact hsq₂.paste_horiz (hsq.paste_horiz hX)
  have hiso : IsIso ((etaleBaseChangeMap hb').app E₀) := HE.isIso_of_etale hσ hsq₃
  obtain ⟨N₃, c, V₃, l, ε, ⟨n₃, hn₃⟩, hε⟩ := exists_section_of_isIso_baseChangeMap hb' E₀ (Scheme.Etale.top Y'₂)
    (z (op ((Scheme.Etale.pullback f'₂).obj (Scheme.Etale.top Y'₂)))) y₂
  rw [hz] at hε
  -- the section of `Q/F`
  have hN₃ : Etale N₃.hom := N₃.prop
  have hV₃ : Etale V₃.hom := V₃.prop
  let M := (Scheme.Etale.pullback f'₂).obj N₃
  let kM : M ⟶ (Scheme.Etale.pullback b').obj ((Scheme.Etale.pullback f₁).obj V₃) :=
    (Scheme.Etale.pullback f'₂).map l ≫ (Scheme.Etale.baseChangeComparison hb').app V₃
  let y₀ : A.obj.obj (op ((Scheme.Etale.map e').obj ((Scheme.Etale.pullback f₁).obj V₃))) := δ.hom.app _ ε
  have hM : sectionOver A' E'' x (op ((Scheme.Etale.map a').obj M)) =
      A'.obj.map ((Scheme.Etale.map e'₁).map ((Scheme.Etale.map a').map kM)).op
        (A'.obj.map (inverseImageProj w _).op (etaleUnitApp h A _ y₀)) := by
    let HA := isInverseImageMap_inverseImageProj w A
    let ψ := (etalePullback b').map δ ≫ HA.toHom
    refine (hzx (op M)).symm.trans ?_
    refine (congrArg (ψ.hom.app (op M)) hε).trans ?_
    refine (NatTrans.naturality_apply ψ.hom kM.op _).trans ?_
    refine congrArg ((restrictSheaf a' (restrictSheaf e'₁ A')).obj.map kM.op) ?_
    have h₁ : ((etalePullback b').map δ).hom.app _ (etaleUnitApp b' E₀ _ ε) =
        etaleUnitApp b' (restrictSheaf e' A) _ (δ.hom.app _ ε) :=
      (Sheaf.hom_app_congr _ ((Scheme.etaleAdjunction b').unit.naturality δ) _ ε).symm
    exact (congrArg (HA.toHom.hom.app _) h₁).trans (HA.toHom_unit _ _)
  -- the result
  let V : Y'.Etale := (Scheme.Etale.map N.hom).obj ((Scheme.Etale.map a).obj N₃)
  let aV : V ⟶ N := MorphismProperty.Over.homMk (N₃.hom ≫ a) rfl
  let W : Y.Etale := (Scheme.Etale.map e).obj V₃
  have hl : l.left ≫ pullback.snd V₃.hom b = N₃.hom := MorphismProperty.Over.w l
  have hVhom : V.hom = (N₃.hom ≫ a) ≫ N.hom := rfl
  let k : V ⟶ (Scheme.Etale.pullback g).obj W := MorphismProperty.Over.homMk
    (pullback.lift (l.left ≫ pullback.fst V₃.hom b) V.hom (by
      change (l.left ≫ pullback.fst V₃.hom b) ≫ V₃.hom ≫ e = ((N₃.hom ≫ a) ≫ N.hom) ≫ g
      rw [Category.assoc, pullback.condition_assoc, reassoc_of% hl, hb]
      simp only [Category.assoc])) (pullback.lift_snd _ _ _)
  let jW := (Scheme.etalePullbackMapIso hsq₁ V₃).inv
  refine ⟨V, aV, W, k, A.obj.map jW.op y₀, ⟨n₃, ?_⟩, ?_⟩
  · have hc : c.left = N₃.hom := (Category.comp_id _).symm.trans (MorphismProperty.Over.w c)
    have h₁ : N₃.hom n₃ = y₂ := (congr($hc.symm n₃)).trans hn₃
    refine (Scheme.Hom.comp_apply N₃.hom a n₃).trans ?_
    rw [h₁]
    exact hy₂
  -- the étale scheme over `X'`
  let i₁ := (Scheme.etalePullbackMapIso hsq ((Scheme.Etale.map a).obj N₃)).inv
  let i₂ := (Scheme.Etale.map e'₁).map (Scheme.etalePullbackMapIso hsq₂ N₃).inv
  have hi₁ : i₁.left ≫ pullback.fst (N₃.hom ≫ a) f'₁ = pullback.fst V.hom f' := by
    have := Scheme.etalePullbackMapIso_hom_left_fst hsq ((Scheme.Etale.map a).obj N₃)
    have h₁ : i₁.left ≫ (Scheme.etalePullbackMapIso hsq ((Scheme.Etale.map a).obj N₃)).hom.left = 𝟙 _ :=
      congrArg (fun r ↦ r.left) (Scheme.etalePullbackMapIso hsq ((Scheme.Etale.map a).obj N₃)).inv_hom_id
    refine (congrArg (i₁.left ≫ ·) this).symm.trans ?_
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h₁).trans (Category.id_comp _))
  have hi₂ : i₂.left ≫ pullback.fst N₃.hom f'₂ = pullback.fst (N₃.hom ≫ a) f'₁ := by
    have := Scheme.etalePullbackMapIso_hom_left_fst hsq₂ N₃
    have h₁ : i₂.left ≫ (Scheme.etalePullbackMapIso hsq₂ N₃).hom.left = 𝟙 _ :=
      congrArg (fun r ↦ r.left) (Scheme.etalePullbackMapIso hsq₂ N₃).inv_hom_id
    refine (congrArg (i₂.left ≫ ·) this).symm.trans ?_
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h₁).trans (Category.id_comp _))
  let rM : (Scheme.Etale.map e'₁).obj ((Scheme.Etale.map a').obj M) ⟶ E'' :=
    MorphismProperty.Over.homMk ((Scheme.Etale.map a').obj M).hom rfl
  have hw₁ : i₁.left ≫ pullback.snd (N₃.hom ≫ a) f'₁ ≫ e'₁ = pullback.snd V.hom f' := MorphismProperty.Over.w i₁
  have hw₂ : i₂.left ≫ (pullback.snd N₃.hom f'₂ ≫ a') ≫ e'₁ = pullback.snd (N₃.hom ≫ a) f'₁ ≫ e'₁ :=
    MorphismProperty.Over.w i₂
  have hi : (i₁ ≫ i₂) ≫ rM = (Scheme.Etale.pullback f').map aV := by
    refine MorphismProperty.Over.Hom.ext (pullback.hom_ext ?_ ?_)
    · have h₁ : ((Scheme.Etale.pullback f').map aV).left ≫ pullback.fst N.hom f' = pullback.fst V.hom f' ≫ N₃.hom ≫ a :=
        Scheme.Etale.pullback_map_left_fst f' _
      have h₂ : (pullback.snd N₃.hom f'₂ ≫ a') ≫ f'₁ = pullback.fst N₃.hom f'₂ ≫ N₃.hom ≫ a := by
        rw [Category.assoc, hsq₂.w, pullback.condition_assoc]
      refine Eq.trans ?_ h₁.symm
      change ((i₁.left ≫ i₂.left) ≫ pullback.snd N₃.hom f'₂ ≫ a') ≫ f'₁ = _
      rw [Category.assoc, Category.assoc, h₂, reassoc_of% hi₂, reassoc_of% hi₁]
    · have h₁ : ((Scheme.Etale.pullback f').map aV).left ≫ pullback.snd N.hom f' = pullback.snd V.hom f' :=
        Scheme.Etale.pullback_map_left_snd f' _
      refine Eq.trans ?_ h₁.symm
      change ((i₁.left ≫ i₂.left) ≫ pullback.snd N₃.hom f'₂ ≫ a') ≫ e'₁ = _
      rw [Category.assoc, Category.assoc, hw₂, hw₁]
  have hL : A'.obj.map ((Scheme.Etale.pullback f').map aV).op x =
      A'.obj.map (i₁ ≫ i₂).op (sectionOver A' E'' x (op ((Scheme.Etale.map a').obj M))) := by
    refine Eq.trans ?_ (Functor.map_comp_apply A'.obj rM.op (i₁ ≫ i₂).op x)
    exact (congrArg (fun r : _ ⟶ E'' ↦ A'.obj.map r.op x) hi).symm
  refine hL.trans ?_
  rw [hM, ← (isInverseImageMap_unit h A).naturality jW y₀, ← Functor.map_comp_apply, ← Functor.map_comp_apply,
    ← op_comp, ← op_comp]
  refine Eq.trans ?_ (Functor.map_comp_apply A'.obj ((Scheme.Etale.pullback h).map jW).op
    ((Scheme.Etale.pullback f').map k ≫ (Scheme.Etale.baseChangeComparison hX.w).app W).op _)
  refine congrArg (fun r : _ ⟶ (Scheme.Etale.pullback h).obj
    ((Scheme.Etale.map e').obj ((Scheme.Etale.pullback f₁).obj V₃)) ↦ A'.obj.map r.op (etaleUnitApp h A _ y₀)) ?_
  -- two maps to `X' ×_X (X₁ ×_{Y₁} V₃)`
  let pr : pullback ((pullback.snd V₃.hom f₁) ≫ e') h ⟶ pullback V₃.hom f₁ := pullback.fst _ _
  have hkM₁ : kM.left ≫ pullback.fst (pullback.snd V₃.hom f₁) b' ≫ pullback.fst V₃.hom f₁ =
      pullback.fst N₃.hom f'₂ ≫ l.left ≫ pullback.fst V₃.hom b := by
    have h₁ : ((Scheme.Etale.pullback f'₂).map l).left ≫ pullback.fst ((Scheme.Etale.pullback b).obj V₃).hom f'₂ =
        pullback.fst N₃.hom f'₂ ≫ l.left := pullback.lift_fst _ _ _
    have h₂ := Scheme.Etale.baseChangeComparisonHom_fst_fst' hb' V₃
    change (((Scheme.Etale.pullback f'₂).map l).left ≫ Scheme.Etale.baseChangeComparisonHom hb' V₃.hom) ≫ _ = _
    rw [Category.assoc, reassoc_of% h₁.symm]
    exact congrArg (_ ≫ ·) h₂
  have hkM₂ : kM.left ≫ pullback.snd (pullback.snd V₃.hom f₁) b' = pullback.snd N₃.hom f'₂ := MorphismProperty.Over.w kM
  have hpr₁ : (inverseImageProj w ((Scheme.Etale.pullback f₁).obj V₃)).left ≫ pr = pullback.fst (pullback.snd V₃.hom f₁) b' :=
    pullback.lift_fst _ _ _
  have hleft : ((i₁ ≫ i₂) ≫ (Scheme.Etale.map e'₁).map ((Scheme.Etale.map a').map kM) ≫ inverseImageProj w _).left ≫ pr ≫
      pullback.fst V₃.hom f₁ = pullback.fst V.hom f' ≫ l.left ≫ pullback.fst V₃.hom b := by
    change ((i₁.left ≫ i₂.left) ≫ kM.left ≫ (inverseImageProj w _).left) ≫ pr ≫ _ = _
    rw [Category.assoc, Category.assoc, Category.assoc, reassoc_of% hpr₁, hkM₁, reassoc_of% hi₂, reassoc_of% hi₁]
  have hjW : jW.left ≫ pullback.fst V₃.hom f₁ = pullback.fst (V₃.hom ≫ e) f := by
    have := Scheme.etalePullbackMapIso_hom_left_fst hsq₁ V₃
    have h₁ : jW.left ≫ (Scheme.etalePullbackMapIso hsq₁ V₃).hom.left = 𝟙 _ :=
      congrArg (fun r ↦ r.left) (Scheme.etalePullbackMapIso hsq₁ V₃).inv_hom_id
    refine (congrArg (jW.left ≫ ·) this).symm.trans ?_
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h₁).trans (Category.id_comp _))
  have hright : (((Scheme.Etale.pullback f').map k ≫ (Scheme.Etale.baseChangeComparison hX.w).app W) ≫
      (Scheme.Etale.pullback h).map jW).left ≫ pr ≫ pullback.fst V₃.hom f₁ =
        pullback.fst V.hom f' ≫ l.left ≫ pullback.fst V₃.hom b := by
    have h₁ : ((Scheme.Etale.pullback h).map jW).left ≫ pr = pullback.fst ((Scheme.Etale.pullback f).obj W).hom h ≫ jW.left :=
      Scheme.Etale.pullback_map_left_fst h _
    have h₂ := Scheme.Etale.baseChangeComparisonHom_fst_fst' hX.w W
    have h₃ : ((Scheme.Etale.pullback f').map k).left ≫ pullback.fst ((Scheme.Etale.pullback g).obj W).hom f' =
        pullback.fst V.hom f' ≫ k.left := Scheme.Etale.pullback_map_left_fst f' _
    have h₄ : k.left ≫ pullback.fst W.hom g = l.left ≫ pullback.fst V₃.hom b := pullback.lift_fst _ _ _
    change ((((Scheme.Etale.pullback f').map k).left ≫ Scheme.Etale.baseChangeComparisonHom hX.w W.hom) ≫
      ((Scheme.Etale.pullback h).map jW).left) ≫ pr ≫ _ = _
    rw [Category.assoc, Category.assoc, reassoc_of% h₁, hjW]
    refine (congrArg (((Scheme.Etale.pullback f').map k).left ≫ ·) h₂).trans ?_
    rw [reassoc_of% h₃, h₄]
  -- they agree after the map to `V₃` and after the map to `X'`
  refine MorphismProperty.Over.Hom.ext (pullback.hom_ext ?_ ?_)
  · have hcond : ∀ r : (Scheme.Etale.pullback f').obj V ⟶ (Scheme.Etale.pullback h).obj
        ((Scheme.Etale.map e').obj ((Scheme.Etale.pullback f₁).obj V₃)),
        (r.left ≫ pr) ≫ pullback.snd V₃.hom f₁ ≫ e' = pullback.snd V.hom f' ≫ h := fun r ↦ by
      have h₁ : r.left ≫ pullback.snd (pullback.snd V₃.hom f₁ ≫ e') h = pullback.snd V.hom f' := MorphismProperty.Over.w r
      rw [Category.assoc, pullback.condition, reassoc_of% h₁]
    have hcond' : ∀ r : (Scheme.Etale.pullback f').obj V ⟶ (Scheme.Etale.pullback h).obj
        ((Scheme.Etale.map e').obj ((Scheme.Etale.pullback f₁).obj V₃)),
        (r.left ≫ pr) ≫ pullback.snd V₃.hom f₁ ≫ f₁ = ((r.left ≫ pr) ≫ pullback.fst V₃.hom f₁) ≫ V₃.hom := fun r ↦ by
      rw [Category.assoc (r.left ≫ pr), pullback.condition]
    refine pullback.hom_ext ?_ (hsq₁.hom_ext ?_ ?_)
    · exact (Category.assoc _ _ _).trans (hleft.trans (hright.symm.trans (Category.assoc _ _ _).symm))
    · exact (Category.assoc _ _ _).trans ((hcond _).trans ((hcond _).symm.trans (Category.assoc _ _ _).symm))
    · refine (Category.assoc _ _ _).trans ((hcond' _).trans (Eq.trans ?_ ((hcond' _).symm.trans (Category.assoc _ _ _).symm)))
      rw [Category.assoc _ pr, Category.assoc _ pr]
      exact congrArg (· ≫ V₃.hom) (hleft.trans hright.symm)
  · have hw' : ∀ r : (Scheme.Etale.pullback f').obj V ⟶ (Scheme.Etale.pullback h).obj
        ((Scheme.Etale.map e').obj ((Scheme.Etale.pullback f₁).obj V₃)),
        r.left ≫ pullback.snd (pullback.snd V₃.hom f₁ ≫ e') h = pullback.snd V.hom f' := fun r ↦ MorphismProperty.Over.w r
    exact (hw' _).trans (hw' _).symm

/-- XIII 1.13 3): let `φ : F ⟶ G` be an injective map of sheaves of groups. If `F` is cohomologically proper in dimension `≤ 1` and
`G` in dimension `≤ 0`, then for every torsor `Q` under `G` the sheaf of sets `A = Q/F` is cohomologically proper in dimension
`≤ 0`. -/
theorem isCohomologicallyProperLEZero_of_isQuotient (hφ : ∀ U, Function.Injective (φ.app U))
    (HF : IsCohomologicallyProperLEOneGroup s f hF) (HG : IsCohomologicallyProperLEZeroGroup s f G hG)
    {Q : Torsor X.smallEtaleTopology G} {A : Sheaf X.smallEtaleTopology (Type u)} {π : Q.obj ⟶ A.obj}
    (hA : Torsor.IsQuotient φ Q A π) : IsCohomologicallyProperLEZero s f A := by
  intro S' Y' X' t s' g h f' hY hX
  let πs : Q.toSheaf ⟶ A := ObjectProperty.homMk (P := Presheaf.IsSheaf _) π
  refine IsInverseImageMap.isIso_baseChangeMap hX.w A
    ⟨IsInverseImageMap.baseChange_naturality hX.w A, fun N x n ↦ ?_, fun V x y N k hk n ↦ ?_⟩
  · obtain ⟨V, a, W, k, y, hn, hx⟩ := exists_section_of_isQuotient (π := πs) hφ HF.2 HG hA hY hX N x n
    refine ⟨V, a, W, k, y, hn, hx.trans ?_⟩
    rw [op_comp, Functor.map_comp_apply]
    rfl
  · refine exists_map_eq_of_isQuotient hφ HF.1 HG hA hY hX V x y N k ?_ n
    rw [op_comp, Functor.map_comp_apply, Functor.map_comp_apply]
    exact hk

end Main

end SGA.SGA1.ExposeXIII
