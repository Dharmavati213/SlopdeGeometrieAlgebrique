/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeXIII.CohomologicalPropernessRestrict
import SGA.SGA1.ExposeXIII.ProperCompositionAffine

/-!
# SGA 1, Exposé XIII, 1.8 in dimension `≤ 1`

Let `f : X ⟶ Y` be quasi-compact and quasi-separated, `g : Y ⟶ Z` proper, and `F` an ind-finite sheaf of groups on `X`.

* `isSurjectiveBaseChangeR1_comp_of_isProper`: if `F` is cohomologically proper for `f` in dimension `≤ 1`, then `a₁` is surjective for `f ≫ g`.
* `IsCohomologicallyProperLEOneGroup.comp_of_isProper`: XIII 1.8 in dimension `≤ 1`, for sheaves of groups.

The direct image of the stack of torsors under `F` is a stack on `Y` which need not be a stack of torsors. SGA uses XIII 1.4 for this stack. Here the stack is
replaced by the sheaf of sets `f_*(G/F)` with the action of the sheaf of groups `f_* G`, for a larger group `G`: see `ProperCompositionAffine`.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry Opposite
open AlgebraicGeometry.Scheme (SectionMap IsIndFiniteGroup etaleRestrictTorsor)

-- See the comment in `SGA.Foundations.Etale.Functoriality`.
set_option backward.isDefEq.respectTransparency false

namespace SGA.SGA1.ExposeXIII

section Transport

variable {X X' : Scheme.{u}} {h : X' ⟶ X} {F : X.Etaleᵒᵖ ⥤ GrpCat.{u}} (hF : Presieve.IsSheaf X.smallEtaleTopology (F ⋙ forget GrpCat))

/-- The restriction of a group in two steps or in one step. -/
noncomputable def restrictGroupTwice (F : X.Etaleᵒᵖ ⥤ GrpCat.{u}) {X₁ X₂ : Scheme.{u}} {e : X₁ ⟶ X} [Etale e] {ρ : X₂ ⟶ X₁} [Etale ρ] {e₃ : X₂ ⟶ X} [Etale e₃]
    (hρ : ρ ≫ e = e₃) : restrictGroup F e₃ ≅ (Scheme.Etale.map ρ).op ⋙ restrictGroup F e :=
  NatIso.ofComponents (fun W ↦ F.mapIso
    (show (Scheme.Etale.map e).obj ((Scheme.Etale.map ρ).obj W.unop) ≅ (Scheme.Etale.map e₃).obj W.unop from
      MorphismProperty.Over.isoMk (Iso.refl _) (by
        refine (Category.id_comp _).trans ?_
        change W.unop.hom ≫ e₃ = (W.unop.hom ≫ ρ) ≫ e
        rw [Category.assoc, hρ])).op) fun {U V} φ ↦ by
    change F.map _ ≫ F.map _ = F.map _ ≫ F.map _
    rw [← F.map_comp, ← F.map_comp]
    refine congrArg F.map (Quiver.Hom.unop_inj (MorphismProperty.Over.Hom.ext ?_))
    exact (Category.id_comp _).trans (Category.comp_id _).symm

variable {T T₁ T' : Scheme.{u}} {e : T ⟶ X} [Etale e] {e₁ : T₁ ⟶ X'} [Etale e₁] {a : T' ⟶ T₁} [Etale a] {m : T' ⟶ T} {w : m ≫ e = a ≫ e₁ ≫ h}
  {P : Torsor T.smallEtaleTopology (restrictGroup F e)} {P' : Torsor T₁.smallEtaleTopology (restrictGroup (Scheme.etalePullbackGroup h hF) e₁)}
  {T₂ T₂' : Scheme.{u}} {ρ : T₂ ⟶ T} [Etale ρ] {ρ' : T₂' ⟶ T'} [Etale ρ'] {e₂ : T₂ ⟶ X} [Etale e₂] {a₂ : T₂' ⟶ T₁} [Etale a₂] (hρ : ρ ≫ e = e₂)
  (hρ' : ρ' ≫ a = a₂) {m₂ : T₂' ⟶ T₂} (hm : m₂ ≫ ρ = ρ' ≫ m) (hw₂ : m₂ ≫ e₂ = a₂ ≫ e₁ ≫ h)

include hρ' hm in
/-- The restriction to étale schemes of the data of an inverse image of a torsor. -/
theorem exists_isEquivariant_restrict (Θ : TorsorInverseImageMap hF w P P') :
    ∃ Θ₂ : SectionMap m₂ ((etaleRestrictTorsor ρ P).ofGroupHom (restrictGroupTwice F hρ).hom).obj (etaleRestrictTorsor a₂ P').obj,
      SectionMap.IsEquivariant (G := restrictGroup F e₂) (G' := (Scheme.Etale.map a₂).op ⋙ restrictGroup (Scheme.etalePullbackGroup h hF) e₁)
        ((unitGroupOn hF h e₁).restrict e₂ a₂ m₂ hw₂) (P := (etaleRestrictTorsor ρ P).ofGroupHom (restrictGroupTwice F hρ).hom)
        (P' := etaleRestrictTorsor a₂ P') Θ₂ := by
  subst hρ hρ'
  let F' := restrictGroup (Scheme.etalePullbackGroup h hF) e₁
  let Θ₀ : SectionMap m₂ ((Scheme.Etale.map ρ).op ⋙ P.obj) ((Scheme.Etale.map ρ').op ⋙ (Scheme.Etale.map a).op ⋙ P'.obj) :=
    Θ.sectionMap.restrict ρ ρ' m₂ hm
  refine ⟨SectionMap.postcomp Θ₀ (Scheme.restrictTwice a ρ' (ρ' ≫ a) rfl P'.obj), fun W M j hj g x ↦ ?_⟩
  have hj' : j ≫ ((Scheme.Etale.map ρ).obj W).hom = ((Scheme.Etale.map ρ').obj M).hom ≫ m := by
    change j ≫ W.hom ≫ ρ = (M.hom ≫ ρ') ≫ m
    rw [reassoc_of% hj, hm, Category.assoc]
  let g₂ : (restrictGroup F e).obj (op ((Scheme.Etale.map ρ).obj W)) := (restrictGroupTwice F (e := e) (ρ := ρ) rfl).hom.app (op W) g
  let t := Scheme.Etale.mapCompHom a ρ' (ρ' ≫ a) rfl M
  have hΘ₁ := TorsorInverseImageMap.isEquivariant_sectionMap hF w Θ
  have e₃ := hΘ₁ (W := (Scheme.Etale.map ρ).obj W) (V := (Scheme.Etale.map ρ').obj M) j hj' g₂ x
  refine (congrArg (P'.obj.map t.op) e₃).trans ((P'.map_smul' t.op _ _).trans ?_)
  refine congrArg (· • _) ?_
  -- the group
  let Φ := unitGroupOn hF h e₁
  have hk : j ≫ ((Scheme.Etale.map e).obj ((Scheme.Etale.map ρ).obj W)).hom = ((Scheme.Etale.map a).obj ((Scheme.Etale.map ρ').obj M)).hom ≫ e₁ ≫ h := by
    have h₁ : (j ≫ W.hom ≫ ρ) ≫ e = ((M.hom ≫ ρ') ≫ m) ≫ e := congrArg (· ≫ e) hj'
    change j ≫ (W.hom ≫ ρ) ≫ e = ((M.hom ≫ ρ') ≫ a) ≫ e₁ ≫ h
    simp only [Category.assoc] at h₁ ⊢
    rw [h₁, w]
  have hk₂ : j ≫ ((Scheme.Etale.map (ρ ≫ e)).obj W).hom = ((Scheme.Etale.map (ρ' ≫ a)).obj M).hom ≫ e₁ ≫ h := by
    refine Eq.trans ?_ (hk.trans ?_)
    · change j ≫ W.hom ≫ ρ ≫ e = j ≫ (W.hom ≫ ρ) ≫ e
      rw [Category.assoc]
    · change ((M.hom ≫ ρ') ≫ a) ≫ e₁ ≫ h = (M.hom ≫ ρ' ≫ a) ≫ e₁ ≫ h
      rw [Category.assoc, Category.assoc, Category.assoc, Category.assoc]
  have e₄ : F'.map t.op (Φ.app (W := (Scheme.Etale.map e).obj ((Scheme.Etale.map ρ).obj W)) (V := (Scheme.Etale.map a).obj ((Scheme.Etale.map ρ').obj M)) j hk g₂) =
      Φ.app (W := (Scheme.Etale.map (ρ ≫ e)).obj W) (V := (Scheme.Etale.map (ρ' ≫ a)).obj M) j hk₂ g := by
    have hk₃ : (𝟙 _ ≫ j) ≫ ((Scheme.Etale.map e).obj ((Scheme.Etale.map ρ).obj W)).hom = ((Scheme.Etale.map (ρ' ≫ a)).obj M).hom ≫ e₁ ≫ h := by
      rw [Category.id_comp, ← hk₂]
      change j ≫ (W.hom ≫ ρ) ≫ e = j ≫ W.hom ≫ ρ ≫ e
      rw [Category.assoc]
    refine (Φ.map_app (W := (Scheme.Etale.map e).obj ((Scheme.Etale.map ρ).obj W)) (V := (Scheme.Etale.map a).obj ((Scheme.Etale.map ρ').obj M))
      (V' := (Scheme.Etale.map (ρ' ≫ a)).obj M) j hk t (𝟙 _ ≫ j) hk₃ rfl g₂).trans ?_
    exact Φ.app_map (W := (Scheme.Etale.map (ρ ≫ e)).obj W) (W' := (Scheme.Etale.map e).obj ((Scheme.Etale.map ρ).obj W))
      (V := (Scheme.Etale.map (ρ' ≫ a)).obj M) (𝟙 _ ≫ j) hk₃ _ j hk₂ ((Category.comp_id _).trans (Category.id_comp _)) g
  exact e₄

end Transport

section Square

variable {X Y X' Y' : Scheme.{u}} {f : X ⟶ Y} {f' : X' ⟶ Y'} {m : X' ⟶ X} {k : Y' ⟶ Y}

/-- The square of the inverse images of étale schemes is cartesian. -/
lemma isPullback_directImageMap (hX : IsPullback m f' f k) {N : Y'.Etale} {V : Y.Etale} (n : N.left ⟶ V.left) (hn : n ≫ V.hom = N.hom ≫ k) :
    IsPullback (SectionMap.directImageMap hX.w n hn) (pullback.fst N.hom f') (pullback.fst V.hom f) n := by
  refine IsPullback.of_right (h₁₂ := pullback.snd V.hom f) (h₂₂ := V.hom) (v₁₃ := f) ?_ (SectionMap.directImageMap_fst hX.w n hn)
    (IsPullback.of_hasPullback V.hom f).flip
  have h₁ : SectionMap.directImageMap hX.w n hn ≫ pullback.snd V.hom f = pullback.snd N.hom f' ≫ m := SectionMap.directImageMap_hom hX.w n hn
  rw [h₁, hn]
  exact (IsPullback.of_hasPullback N.hom f').flip.paste_horiz hX

end Square

section Main

variable {S X Y Z : Scheme.{u}} (s : Z ⟶ S) (f : X ⟶ Y) (g : Y ⟶ Z) [IsProper g] [QuasiCompact f] [QuasiSeparated f]
  {F : X.Etaleᵒᵖ ⥤ GrpCat.{u}} {hF : Presieve.IsSheaf X.smallEtaleTopology (F ⋙ forget GrpCat)} (hfin : IsIndFiniteGroup F)

include hfin

variable {s f g} in
/-- XIII 1.8 in dimension `≤ 1`, the surjectivity of `a₁`, if `Z` is affine. -/
theorem isSurjectiveBaseChangeR1_comp_of_isProper_of_isAffine [IsAffine Z] (H : IsCohomologicallyProperLEOneGroup (g ≫ s) f hF) :
    IsSurjectiveBaseChangeR1 s (f ≫ g) hF := by
  intro S' Z₀ X₀ t s' c₀ h q₀ hZ₀ hX₀ Z' X' e₁ _ e₁' _ q hsq P' z'
  -- the base changes of `Y`
  let Y₀ := pullback g c₀
  let k₀ : Y₀ ⟶ Y := pullback.fst g c₀
  let g₀ : Y₀ ⟶ Z₀ := pullback.snd g c₀
  have hY₀Z : IsPullback k₀ g₀ g c₀ := .of_hasPullback g c₀
  have hY₀ : IsPullback k₀ (g₀ ≫ s') (g ≫ s) t := hY₀Z.paste_vert hZ₀
  let f₀ : X₀ ⟶ Y₀ := hY₀Z.lift (h ≫ f) q₀ (by rw [Category.assoc]; exact hX₀.w)
  have hf₀₁ : f₀ ≫ k₀ = h ≫ f := hY₀Z.lift_fst _ _ _
  have hf₀₂ : f₀ ≫ g₀ = q₀ := hY₀Z.lift_snd _ _ _
  have hX₀Y : IsPullback h f₀ f k₀ := IsPullback.of_bot (by rw [hf₀₂]; exact hX₀) hf₀₁.symm hY₀Z
  let c : Z' ⟶ Z := e₁ ≫ c₀
  let Y' := pullback g c
  let k : Y' ⟶ Y := pullback.fst g c
  let g' : Y' ⟶ Z' := pullback.snd g c
  have hY : IsPullback k g' g c := .of_hasPullback g c
  let y₀ : Y' ⟶ Y₀ := hY₀Z.lift k (g' ≫ e₁) (by rw [Category.assoc]; exact hY.w)
  have hy₀₁ : y₀ ≫ k₀ = k := hY₀Z.lift_fst _ _ _
  have hy₀₂ : y₀ ≫ g₀ = g' ≫ e₁ := hY₀Z.lift_snd _ _ _
  have hYY₀ : IsPullback y₀ g' g₀ e₁ := IsPullback.of_right (by rw [hy₀₁]; exact hY) hy₀₂ hY₀Z
  have hy₀e : Etale y₀ := MorphismProperty.of_isPullback hYY₀.flip inferInstance
  have hqw : (e₁' ≫ h ≫ f) ≫ g = q ≫ c := by
    have h₁ : h ≫ f ≫ g = q₀ ≫ c₀ := hX₀.w
    rw [Category.assoc, Category.assoc, h₁, reassoc_of% hsq.w]
  let f' : X' ⟶ Y' := hY.lift (e₁' ≫ h ≫ f) q hqw
  have hf'₁ : f' ≫ k = e₁' ≫ h ≫ f := hY.lift_fst _ _ _
  have hf'₂ : f' ≫ g' = q := hY.lift_snd _ _ _
  have hXX₀ : IsPullback e₁' f' f₀ y₀ := by
    refine IsPullback.of_bot (h₃₁ := e₁) (v₂₁ := g') (v₂₂ := g₀) ?_ ?_ hYY₀
    · rw [hf'₂, hf₀₂]
      exact hsq
    · apply hY₀Z.hom_ext
      · rw [Category.assoc, hf₀₁, Category.assoc, hy₀₁, hf'₁]
      · rw [Category.assoc, hf₀₂, Category.assoc, hy₀₂, reassoc_of% hf'₂, hsq.w]
  let m : X' ⟶ X := e₁' ≫ h
  have hX : IsPullback m f' f k := by
    have h₁ := hXX₀.paste_horiz hX₀Y
    rwa [hy₀₁] at h₁
  let F' := restrictGroup (Scheme.etalePullbackGroup h hF) e₁'
  let Φ : SectionMap m (F ⋙ forget GrpCat) (F' ⋙ forget GrpCat) := unitGroupOn hF h e₁'
  -- the base change maps of the sheaves of maps of torsors
  have hH := (isCohomologicallyProperLEZeroGroup_iff_homSheaf hF).1 H.1
  have H₀ {N : Y'.Etale} {V : Y.Etale} (n : N.left ⟶ V.left) (hn : n ≫ V.hom = N.hom ≫ k)
      (P Q : Torsor ((Scheme.Etale.pullback f).obj V).left.smallEtaleTopology (restrictGroup F ((Scheme.Etale.pullback f).obj V).hom)) :
      IsIso ((Scheme.etaleBaseChangeMap (SectionMap.directImageMap_fst hX.w n hn)).app (Torsor.homSheaf P Q)) := by
    let vh : V.left ⟶ Y := V.hom
    let nh : N.left ⟶ Y' := N.hom
    have hVe : Etale vh := V.prop
    have hNe : Etale nh := N.prop
    have hHV := hH vh ((Scheme.Etale.pullback f).obj V).hom (pullback.fst vh f) (isPullback_pullback_obj V) P Q
    have hb : n ≫ vh = (nh ≫ y₀) ≫ k₀ := by
      rw [Category.assoc, hy₀₁]
      exact hn
    have hσ : n ≫ vh ≫ g ≫ s = ((nh ≫ y₀) ≫ g₀ ≫ s') ≫ t := by
      have h₁ : k₀ ≫ g ≫ s = (g₀ ≫ s') ≫ t := hY₀.w
      rw [reassoc_of% hb, h₁]
      simp only [Category.assoc]
    have := etale_pullback_lift hY₀ hb hσ
    exact hHV.isIso_of_etale hσ (isPullback_directImageMap hX n hn)
  -- near each point of `Y'`, the torsor comes from `X`
  have H₁ (y : Y') : ∃ (N : Y'.Etale) (z : N.left) (V : Y.Etale) (n : N.left ⟶ V.left) (hn : n ≫ V.hom = N.hom ≫ k)
      (R : Torsor ((Scheme.Etale.pullback f).obj V).left.smallEtaleTopology (restrictGroup F ((Scheme.Etale.pullback f).obj V).hom)),
        N.hom z = y ∧ IsAffine V.left ∧ HasInverseTorsor hX.w Φ P' n hn R := by
    obtain ⟨Y₁, X₁, e, _, e', _, φ₁, hsq₁, P, Y₂, X₂, a, _, b, hb, a', _, f₂, hsq₂, b', hb', w', ⟨y₂, hy₂⟩, ⟨Θ⟩⟩ :=
      H.2 t (g₀ ≫ s') k₀ h f₀ hY₀ hX₀Y y₀ e₁' f' hXX₀ P' y
    obtain ⟨O, hO, hyO, -⟩ := exists_isAffineOpen_mem_and_subset (x := b y₂) (U := ⊤) trivial
    let O' := b ⁻¹ᵁ O
    let V : Y.Etale := Scheme.Etale.mk (O.ι ≫ e)
    let N : Y'.Etale := Scheme.Etale.mk (O'.ι ≫ a)
    let n : N.left ⟶ V.left := b ∣_ O
    have hnO : (b ∣_ O) ≫ O.ι = O'.ι ≫ b := morphismRestrict_ι b O
    have hn : n ≫ V.hom = N.hom ≫ k := by
      change (b ∣_ O) ≫ O.ι ≫ e = (O'.ι ≫ a) ≫ k
      rw [reassoc_of% hnO, hb, hy₀₁, Category.assoc]
    let E := (Scheme.Etale.pullback f).obj V
    let E' := (Scheme.Etale.pullback f').obj N
    have hE : Etale E.hom := E.prop
    have hE' : Etale E'.hom := E'.prop
    let pE : E.left ⟶ (O : Scheme.{u}) := pullback.fst (O.ι ≫ e) f
    let pE' : E'.left ⟶ (O' : Scheme.{u}) := pullback.fst (O'.ι ≫ a) f'
    have hpE : E.hom ≫ f = pE ≫ O.ι ≫ e := (pullback.condition (f := O.ι ≫ e) (g := f)).symm
    have hpE' : E'.hom ≫ f' = pE' ≫ O'.ι ≫ a := (pullback.condition (f := O'.ι ≫ a) (g := f')).symm
    let ρ : E.left ⟶ X₁ := hsq₁.lift E.hom (pE ≫ O.ι) (by rw [Category.assoc]; exact hpE)
    have hρ : ρ ≫ e' = E.hom := hsq₁.lift_fst _ _ _
    have hρ₂ : ρ ≫ φ₁ = pE ≫ O.ι := hsq₁.lift_snd _ _ _
    let ρ' : E'.left ⟶ X₂ := hsq₂.lift E'.hom (pE' ≫ O'.ι) (by rw [Category.assoc]; exact hpE')
    have hρ' : ρ' ≫ a' = E'.hom := hsq₂.lift_fst _ _ _
    have hρ'₂ : ρ' ≫ f₂ = pE' ≫ O'.ι := hsq₂.lift_snd _ _ _
    have hρe : Etale ρ := by
      have : Etale (ρ ≫ e') := by rw [hρ]; exact hE
      exact Etale.of_comp ρ e'
    have hρ'e : Etale ρ' := by
      have : Etale (ρ' ≫ a') := by rw [hρ']; exact hE'
      exact Etale.of_comp ρ' a'
    let m₂ : E'.left ⟶ E.left := SectionMap.directImageMap hX.w n hn
    have hm₂ : m₂ ≫ E.hom = E'.hom ≫ m := SectionMap.directImageMap_hom hX.w n hn
    have hm₂' : m₂ ≫ pE = pE' ≫ n := SectionMap.directImageMap_fst hX.w n hn
    have hm : m₂ ≫ ρ = ρ' ≫ b' := by
      apply hsq₁.hom_ext
      · rw [Category.assoc, hρ, hm₂, Category.assoc, w', reassoc_of% hρ']
      · rw [Category.assoc, hρ₂, reassoc_of% hm₂', Category.assoc, hb', reassoc_of% hρ'₂]
        exact congrArg (pE' ≫ ·) hnO
    obtain ⟨Θ₂, hΘ₂⟩ := exists_isEquivariant_restrict hF (e₂ := E.hom) (a₂ := E'.hom) hρ hρ' hm hm₂ Θ
    refine ⟨N, ⟨y₂, hyO⟩, V, n, hn, _, ?_, hO, Θ₂, hΘ₂⟩
    exact (Scheme.Hom.comp_apply O'.ι a _).trans hy₂
  obtain ⟨Z₃, z₃, Z₁, l, hl, R, hz₃, Θ, hΘ⟩ := exists_hasInverseTorsor_of_isProper (f := f) (g := g) hY hX.w hF hfin (F' := F') (Φ := Φ)
    (isInverseImage_unitGroupOn hF e₁') (isGroupMap_unitGroupOn hF e₁') P' H₀ H₁ z'
  -- the result
  have hZ₁ : Etale Z₁.hom := Z₁.prop
  have hZ₃ : Etale Z₃.hom := Z₃.prop
  have h₁ : IsPullback ((Scheme.Etale.pullback f).obj ((Scheme.Etale.pullback g).obj Z₁)).hom
      (pullback.fst (pullback.snd Z₁.hom g) f ≫ pullback.fst Z₁.hom g) (f ≫ g) Z₁.hom :=
    (IsPullback.of_hasPullback (pullback.snd Z₁.hom g) f).flip.paste_vert (IsPullback.of_hasPullback Z₁.hom g).flip
  have h₂ : IsPullback ((Scheme.Etale.pullback f').obj ((Scheme.Etale.pullback g').obj Z₃)).hom
      (pullback.fst (pullback.snd Z₃.hom g') f' ≫ pullback.fst Z₃.hom g') q Z₃.hom := by
    have h₃ := (IsPullback.of_hasPullback (pullback.snd Z₃.hom g') f').flip.paste_vert (IsPullback.of_hasPullback Z₃.hom g').flip
    rwa [hf'₂] at h₃
  let n : ((Scheme.Etale.pullback g').obj Z₃).left ⟶ ((Scheme.Etale.pullback g).obj Z₁).left := SectionMap.directImageMap hY.w l hl
  have hn : n ≫ ((Scheme.Etale.pullback g).obj Z₁).hom = ((Scheme.Etale.pullback g').obj Z₃).hom ≫ k := SectionMap.directImageMap_hom hY.w l hl
  have hn₁ : n ≫ pullback.fst Z₁.hom g = pullback.fst Z₃.hom g' ≫ l := SectionMap.directImageMap_fst hY.w l hl
  let b' := SectionMap.directImageMap (W := (Scheme.Etale.pullback g).obj Z₁) (V := (Scheme.Etale.pullback g').obj Z₃) hX.w n hn
  have hb'₁ : b' ≫ pullback.fst (pullback.snd Z₁.hom g) f = pullback.fst (pullback.snd Z₃.hom g') f' ≫ n := SectionMap.directImageMap_fst hX.w n hn
  have hb'₂ : b' ≫ ((Scheme.Etale.pullback f).obj ((Scheme.Etale.pullback g).obj Z₁)).hom =
      ((Scheme.Etale.pullback f').obj ((Scheme.Etale.pullback g').obj Z₃)).hom ≫ m := SectionMap.directImageMap_hom hX.w n hn
  refine ⟨Z₁.left, ((Scheme.Etale.pullback f).obj ((Scheme.Etale.pullback g).obj Z₁)).left, Z₁.hom, hZ₁,
    ((Scheme.Etale.pullback f).obj ((Scheme.Etale.pullback g).obj Z₁)).hom, inferInstance, _, h₁, R, Z₃.left,
    ((Scheme.Etale.pullback f').obj ((Scheme.Etale.pullback g').obj Z₃)).left, Z₃.hom, hZ₃, l, hl,
    ((Scheme.Etale.pullback f').obj ((Scheme.Etale.pullback g').obj Z₃)).hom, inferInstance, _, h₂, b', ?_, hb'₂, ⟨z₃, hz₃⟩,
    ⟨torsorInverseImageMapOfSectionMap hF hb'₂ Θ hΘ⟩⟩
  rw [reassoc_of% hb'₁, hn₁, Category.assoc]

/-- **XIII 1.8 in dimension `≤ 1`**, the surjectivity of `a₁`, over any base `Z`. -/
theorem isSurjectiveBaseChangeR1_comp_of_isProper (H : IsCohomologicallyProperLEOneGroup (g ≫ s) f hF) : IsSurjectiveBaseChangeR1 s (f ≫ g) hF := by
  refine isSurjectiveBaseChangeR1_of_forall_exists fun V XV j _ _ j' _ fV hsq U N hU hN a b c σ hσ ↦ ?_
  refine ⟨restrictGroup F j', isSheaf_restrictGroup hF j', 𝟙 _, σ, rfl, hσ, ?_⟩
  -- the part of `Y` over `V`
  let YV := pullback g j
  let jY : YV ⟶ Y := pullback.fst g j
  let gV : YV ⟶ V := pullback.snd g j
  have hYV : IsPullback jY gV g j := .of_hasPullback g j
  let f₁ : XV ⟶ YV := hYV.lift (j' ≫ f) fV (by rw [Category.assoc]; exact hsq.w)
  have hf₁ : f₁ ≫ jY = j' ≫ f := hYV.lift_fst _ _ _
  have hf₁' : f₁ ≫ gV = fV := hYV.lift_snd _ _ _
  have hXV : IsPullback j' f₁ f jY := IsPullback.of_bot (by rw [hf₁']; exact hsq) hf₁.symm hYV
  have : QuasiCompact f₁ := MorphismProperty.of_isPullback hXV inferInstance
  have : QuasiSeparated f₁ := MorphismProperty.of_isPullback hXV inferInstance
  have h₁ : IsCohomologicallyProperLEOneGroup (gV ≫ j ≫ s) f₁ (isSheaf_restrictGroup hF j') := by
    have h₂ := H.restrict hXV
    have h₃ : jY ≫ g ≫ s = gV ≫ j ≫ s := by rw [reassoc_of% hYV.w]
    rwa [h₃] at h₂
  have h₂ := isSurjectiveBaseChangeR1_comp_of_isProper_of_isAffine (s := j ≫ s) (f := f₁) (g := gV) (hfin.restrict j') h₁
  rwa [hf₁'] at h₂

/-- **XIII 1.8 in dimension `≤ 1`** for sheaves of groups: let `f : X ⟶ Y` be quasi-compact and quasi-separated, `g : Y ⟶ Z` proper, and `F` an ind-finite sheaf
of groups on `X`. If `F` is cohomologically proper for `f` relative to `S` in dimension `≤ 1`, then it is so for `f ≫ g`. (In SGA, `F` can be an ind-finite stack.
Ind-finite means here that finitely many sections generate locally a finite group.) -/
theorem IsCohomologicallyProperLEOneGroup.comp_of_isProper (H : IsCohomologicallyProperLEOneGroup (g ≫ s) f hF) :
    IsCohomologicallyProperLEOneGroup s (f ≫ g) hF :=
  ⟨H.1.comp_isProper, isSurjectiveBaseChangeR1_comp_of_isProper s f g hfin H⟩

end Main

end SGA.SGA1.ExposeXIII
