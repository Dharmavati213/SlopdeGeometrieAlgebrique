/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeXIII.BigStackCoproduct
import SGA.SGA1.ExposeXIII.BigStackFramingCharts

/-!
# SGA 1, Exposé XIII, 1.4: one class of objects, over an affine base

Let `f : X ⟶ Y` be proper, with `Y` affine, and `x` an object of an ind-finite stack over an étale covering of `X`. Suppose that any two inverse images of `x` are
locally isomorphic. Let `t` be an object over a base change of `f`, which is locally isomorphic to `x`. Then `t` comes locally, on the base, from an object over the
inverse image of an étale `Y`-scheme: `exists_hom_of_isLocallyIso`.

The proof: take a surjective map `Λ ⟶ X` such that étale coverings of `Λ` split, and the inverse image `l` of `x` on `Λ`. The differences between the local isomorphisms
from `t` to `x` are a cocycle in the direct image of the automorphism group of `l`. This group is ind-finite, so XIII 1.4 for sheaves of groups makes the cocycle trivial
on a base change of an étale `Y`-scheme, where the torsors under this group are trivial.
-/

universe w u

open CategoryTheory Limits AlgebraicGeometry Opposite
open AlgebraicGeometry.Scheme (SectionMap IsPointwiseSepClosed etalePullbackGroup IsIndFiniteGroup)

-- See the comment in `SGA.Foundations.Etale.Functoriality`.
set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace SGA.SGA1.ExposeXIII.BigStack

variable {X Y : Scheme.{u}} {𝓕 : Type w} [Category.{u} 𝓕] {p : 𝓕 ⥤ Over X} (hp : p.IsFiberedInGroupoids)

/-- An étale arrow to `t`, as a restriction of `t`. -/
lemma exists_res_hom {t t' : 𝓕} (ρ : t' ⟶ t) (hρ : Etale (p.map ρ).left) (q : (p.obj t').left) :
    ∃ (V : (p.obj t).left.Etale) (v : V.left) (κ : res hp t V ⟶ t'), V.hom v = (p.map ρ).left q ∧ κ ≫ ρ = resHom hp t V := by
  let V : (p.obj t).left.Etale := Scheme.Etale.mk (p.map ρ).left
  let c : p.obj (res hp t V) ⟶ p.obj t' := Over.homMk (resLeft hp t V) (by
    rw [← resLeft_hom]
    exact congrArg (resLeft hp t V ≫ ·) (Over.w (p.map ρ)).symm)
  obtain ⟨κ, ⟨-, hκ⟩, -⟩ := hp.unique_lift ρ (resHom hp t V) c (Over.OverMorphism.ext (map_resHom_left hp t V).symm)
  exact ⟨V, q, κ, rfl, hκ⟩

/-- An ind-finite stack has ind-finite automorphism groups. -/
theorem IsIndFiniteStack.isIndFiniteGroup (h : IsIndFiniteStack hp) {x : 𝓕} (hx : Etale (p.obj x).hom) : IsIndFiniteGroup (autGroup hp x) := by
  intro U s hs y
  have hU : Etale (p.obj (res hp x U)).hom := by
    rw [← Over.w (p.map (resHom hp x U))]
    infer_instance
  obtain ⟨M, b, m, hm, hfin⟩ := exists_res_of_etaleLocally hp (h (res hp x U) hU s hs) (fun t t' ρ κ hfin ↦ by
    have h₁ : VertEnd.pull (hp := hp) (κ ≫ ρ) '' s = VertEnd.pull κ '' (VertEnd.pull ρ '' s) := by
      rw [Set.image_image]
      exact Set.image_congr fun α _ ↦ (VertEnd.pull_pull ρ κ α).symm
    rw [h₁, ← MonoidHom.map_closure]
    have : Finite (Subgroup.closure (VertEnd.pull (hp := hp) ρ '' s)) := hfin
    exact Finite.of_surjective _ ((VertEnd.pull (hp := hp) κ).subgroupMap_surjective _)) y
  exact ⟨M, b, ⟨m, hm⟩, hfin⟩

section Cover

/-- A quasi-compact scheme with an étale covering has an affine étale covering that refines it. -/
lemma exists_affine_refinement [CompactSpace X] {W : Scheme.{u}} (w : W ⟶ X) [Etale w] [Surjective w] :
    ∃ (W' : Scheme.{u}) (_ : IsAffine W') (j : W' ⟶ W), Etale j ∧ Surjective (j ≫ w) := by
  choose q hq using w.surjective
  choose O hO hqO _ using fun x : X ↦ exists_isAffineOpen_mem_and_subset (x := q x) (U := ⊤) trivial
  have hopen (x : X) : IsOpen (w '' (O x : Set W)) := w.isOpenMap _ (O x).isOpen
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover (fun x : X ↦ w '' (O x : Set W)) hopen fun x _ ↦ Set.mem_iUnion.2 ⟨x, q x, hqO x, hq x⟩
  let g (i : s) : Scheme.{u} := O i.1
  have hg (i : s) : IsAffine (g i) := hO i.1
  let j : ∐ g ⟶ W := Sigma.desc fun i ↦ (O i.1).ι
  have hj (i : s) : Sigma.ι g i ≫ j = (O i.1).ι := Sigma.ι_desc _ _
  refine ⟨∐ g, inferInstance, j, ?_, ⟨fun x ↦ ?_⟩⟩
  · refine (IsZariskiLocalAtSource.iff_of_openCover (P := @Etale) (sigmaOpenCover g)).2 fun i ↦ ?_
    change Etale (Sigma.ι g i ≫ j)
    rw [hj]
    infer_instance
  · obtain ⟨x₀, hx₀, w₀, hw₀, rfl⟩ : ∃ x₀ ∈ s, ∃ w₀ ∈ (O x₀ : Set W), w w₀ = x := by
      obtain ⟨x₀, hx₀⟩ := Set.mem_iUnion.1 (hs (Set.mem_univ x))
      obtain ⟨hx₁, w₀, hw₀, e⟩ := Set.mem_iUnion.1 hx₀
      exact ⟨x₀, hx₁, w₀, hw₀, e⟩
    refine ⟨Sigma.ι g ⟨x₀, hx₀⟩ ⟨w₀, hw₀⟩, ?_⟩
    rw [← Scheme.Hom.comp_apply, reassoc_of% hj]
    rfl

end Cover

section Framing

variable (H : IsEtaleStack p) {x : EtObj p} (hx : IsLocallyIso x) {l : 𝓕} (a : l ⟶ x.obj)

include H hx a in
/-- An object which is locally isomorphic to the inverse image of `l` has a framing, if étale coverings split. -/
theorem nonempty_framing [IsAffine (p.obj (framingObj hp l x.U)).left] (hM : IsPointwiseSepClosed Γ((p.obj (framingObj hp l x.U)).left, ⊤)) :
    Nonempty (Framing hp l x) := by
  let m := framingObj hp l x.U
  let b : p.obj m ⟶ p.obj x.obj := Over.homMk (framingProj hp l x.U) (framingProj_hom hp l x.U)
  let P := homSheaf hp b H.toIsEtalePrestack
  obtain ⟨σ⟩ := hM.nonempty_top P fun q ↦ by
    obtain ⟨t', ρ, hρ, ⟨q', hq'⟩, φ, hφ⟩ := hx.etaleLocally_exists_hom hp (resHom hp l (framingBase l x.U) ≫ a) b q
    obtain ⟨V, v, κ, hv, hκ⟩ := exists_res_hom hp ρ hρ q'
    refine ⟨V, v, hv.trans hq', ⟨⟨κ ≫ φ, ?_⟩⟩⟩
    rw [p.map_comp, hφ, ← Category.assoc, ← p.map_comp, hκ]
  let σ' : res hp m (Scheme.Etale.top (p.obj m).left) ⟶ x.obj := Subtype.val σ
  have hσ : p.map σ' = p.map (resHom hp m (Scheme.Etale.top (p.obj m).left)) ≫ b := Subtype.prop σ
  have hk : 𝟙 (p.obj m).left ≫ (Scheme.Etale.top (p.obj m).left).hom = (p.map (𝟙 m)).left := by
    rw [p.map_id]
    exact Category.comp_id _
  let ι := toRes hp (𝟙 m) (U := Scheme.Etale.top (p.obj m).left) (𝟙 _) hk
  have hι : ι ≫ resHom hp m (Scheme.Etale.top (p.obj m).left) = 𝟙 m := toRes_hom hp _ _ hk
  refine ⟨⟨ι ≫ σ', ?_⟩⟩
  rw [p.map_comp, hσ, ← Category.assoc, ← p.map_comp, hι, p.map_id, Category.id_comp]
  rfl

end Framing

section Main

variable [IsAffine Y] {f : X ⟶ Y} [IsProper f] (H : IsEtaleStack p) (Hf : IsFaithfulUnder (𝟙 X) p) (Hg : IsFullUnder (𝟙 X) p) (hfin : IsIndFiniteStack hp)

include hp H Hf Hg hfin

/-- **XIII 1.4**, dimension `≤ 1`, for one class of objects over an affine base: see the module docstring. -/
theorem exists_hom_of_isLocallyIso {x : EtObj p} (hxs : Surjective (p.obj x.obj).hom) (hx : IsLocallyIso x) (t : Pushforward f p)
    (ht : EtaleLocally p t.obj fun t' _ ↦ Nonempty (t' ⟶ x.obj)) (y' : t.base.left) :
    ∃ (D : Pushforward f p) (δ : D ⟶ t) (A : Pushforward f p), Etale (Pushforward.baseHom δ).left ∧ y' ∈ Set.range (Pushforward.baseHom δ).left ∧
      Etale A.base.hom ∧ Nonempty (D ⟶ A) := by
  have hXc : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace f
  have hXs : QuasiSeparatedSpace X := quasiSeparatedSpace_of_quasiSeparated f
  have haff {W : Scheme.{u}} [IsAffine W] (w : W ⟶ X) : IsAffineHom w := by
    have : IsAffineHom (w ≫ f) := inferInstance
    exact IsAffineHom.of_comp w f
  -- an affine étale covering, and its inverse image of `x`
  obtain ⟨W, hW, j, hj, hjs⟩ := exists_affine_refinement (p.obj x.obj).hom
  let TW : Over X := Over.mk (j ≫ (p.obj x.obj).hom)
  have hTW : Etale TW.hom := by
    change Etale (j ≫ (p.obj x.obj).hom)
    infer_instance
  obtain ⟨x', e', c, hc⟩ := Decoration.exists_etObj_lift hp hTW x (Over.homMk j rfl : TW ⟶ p.obj x.obj)
  have he' := isIso_left e'
  have hx' : IsLocallyIso x' := hx.of_hom hp c
  have hTWa : IsAffine TW.left := hW
  have hxa : IsAffine (p.obj x'.obj).left := IsAffine.of_isIso e'.hom.left
  have hxs' : Surjective (p.obj x'.obj).hom := by
    have h₁ : (p.obj x'.obj).hom = e'.hom.left ≫ TW.hom := (Over.w e'.hom).symm
    rw [h₁]
    exact MorphismProperty.comp_mem _ _ _ inferInstance hjs
  -- the scheme `Λ` and the object `l`
  obtain ⟨Λ, hΛa, u, hu, hΛ⟩ := Scheme.exists_surjective_isPointwiseSepClosed (p.obj x'.obj).left
  let TΛ : Over X := Over.mk (u ≫ (p.obj x'.obj).hom)
  obtain ⟨l, el, a, -⟩ := exists_lift hp (Over.homMk u rfl : TΛ ⟶ p.obj x'.obj)
  have hel := isIso_left el
  have hTΛa : IsAffine TΛ.left := hΛa
  have hla : IsAffine (p.obj l).left := IsAffine.of_isIso el.hom.left
  have hls : Surjective (p.obj l).hom := by
    have h₁ : (p.obj l).hom = el.hom.left ≫ TΛ.hom := (Over.w el.hom).symm
    rw [h₁]
    have h₂ : Surjective TΛ.hom := MorphismProperty.comp_mem (W := @Surjective) u (p.obj x'.obj).hom hu hxs'
    exact MorphismProperty.comp_mem _ _ _ inferInstance h₂
  have hlΛ (M : (p.obj l).left.Etale) (hM : IsAffine M.left) : IsPointwiseSepClosed Γ(M.left, ⊤) := by
    have hMe : Etale M.hom := M.prop
    exact hΛ (Scheme.Etale.mk (M.hom ≫ el.hom.left)) hM
  have hlq : QuasiCompact (p.obj l).hom := by
    have := haff (p.obj l).hom
    infer_instance
  -- a framing
  have hma : IsAffine (p.obj (framingObj hp l x'.U)).left := by
    have h₁ : IsAffine ((Scheme.Etale.pullback (𝟙 X)).obj x'.U).left := by
      let w : (p.obj x'.obj).left ⟶ X := (p.obj x'.obj).hom
      have h₂ : IsIso (pullback.fst w (𝟙 X)) := inferInstance
      exact IsAffine.of_isIso (pullback.fst w (𝟙 X))
    let v : ((Scheme.Etale.pullback (𝟙 X)).obj x'.U).left ⟶ X := ((Scheme.Etale.pullback (𝟙 X)).obj x'.U).hom
    have h₄ : IsAffineHom v := haff v
    have h₅ : IsAffineHom (pullback.snd v (p.obj l).hom) := MorphismProperty.pullback_snd _ _ h₄
    have h₆ : IsAffine (framingBase (p := p) l x'.U).left := isAffine_of_isAffineHom (pullback.snd v (p.obj l).hom)
    exact IsAffine.of_isIso (resLeft hp l (framingBase l x'.U))
  have hmΛ : IsPointwiseSepClosed Γ((p.obj (framingObj hp l x'.U)).left, ⊤) :=
    hlΛ (Scheme.Etale.mk (p.map (resHom hp l (framingBase l x'.U))).left) hma
  obtain ⟨σ₀⟩ := nonempty_framing hp H hx' a hmΛ
  -- the local maps from `t` to `x'`
  have ht' : EtaleLocally p t.obj fun t' _ ↦ Nonempty (t' ⟶ x'.obj) := by
    refine ht.trans ?_
    rintro s ρ - ⟨φ⟩
    intro y
    obtain ⟨w, hw⟩ := (p.obj x'.obj).hom.surjective ((p.obj s).hom y)
    let S : Over X := Over.mk (pullback.fst (p.obj s).hom (p.obj x'.obj).hom ≫ (p.obj s).hom)
    let b₁ : S ⟶ p.obj s := Over.homMk (pullback.fst (p.obj s).hom (p.obj x'.obj).hom) rfl
    let b₂ : S ⟶ p.obj x'.obj := Over.homMk (pullback.snd (p.obj s).hom (p.obj x'.obj).hom) pullback.condition.symm
    obtain ⟨s', i, ρ', hρ'⟩ := exists_lift hp b₁
    have hi := isIso_left i
    obtain ⟨y₁, hy₁, -⟩ := Scheme.Pullback.exists_preimage_pullback (f := (p.obj s).hom) (g := (p.obj x'.obj).hom) y w hw.symm
    obtain ⟨s'', ρ'', hρ'', ⟨y₂, hy₂⟩, φ', hφ'⟩ := hx.etaleLocally_exists_hom hp (ρ' ≫ φ) (i.hom ≫ b₂ ≫ p.map c) (i.inv.left y₁)
    obtain ⟨φ'', -, -⟩ := hp.unique_lift c φ' (p.map ρ'' ≫ i.hom ≫ b₂) (by rw [hφ']; simp only [Category.assoc])
    have hb₁ : Etale b₁.left := inferInstanceAs (Etale (pullback.fst (p.obj s).hom (p.obj x'.obj).hom))
    have hρe : (p.map ρ').left = i.hom.left ≫ b₁.left := by rw [hρ', Over.comp_left]
    refine ⟨s'', ρ'' ≫ ρ', ?_, ⟨y₂, ?_⟩, ⟨φ''⟩⟩
    · rw [p.map_comp, Over.comp_left, hρe]
      infer_instance
    · rw [p.map_comp, Over.comp_left, hρe, Scheme.Hom.comp_apply, Scheme.Hom.comp_apply, hy₂]
      exact (congrArg b₁.left (left_hom_inv_apply i y₁)).trans hy₁
  have hloc (y : (p.obj t.obj).left) : ∃ (V : (p.obj t.obj).left.Etale) (v : V.left), V.hom v = y ∧ Nonempty (res hp t.obj V ⟶ x'.obj) := by
    obtain ⟨t', ρ, hρ, ⟨q, hq⟩, ⟨φ⟩⟩ := ht' y
    obtain ⟨V, v, κ, hv, -⟩ := exists_res_hom hp ρ hρ q
    exact ⟨V, v, hv.trans hq, ⟨κ ≫ φ⟩⟩
  choose N n hn φ using hloc
  -- the cocycle
  have hP := H.toIsEtalePrestack
  have hA := isSheaf_autGroup hp hP l
  have hB : Presieve.IsSheaf X.smallEtaleTopology (framingGroup hp l ⋙ forget GrpCat) := isSheaf_pushforwardGroup (isSheaf_pushforwardGroup hA (p.obj l).hom) (𝟙 X)
  have hAfin : IsIndFiniteGroup (autGroup hp l) := isIndFiniteGroup_autGroup hp Hf Hg a x'.etale (hfin.isIndFiniteGroup hp x'.etale)
  have hBfin : IsIndFiniteGroup (framingGroup hp l) := (hAfin.pushforward hA (p.obj l).hom).pushforward (isSheaf_pushforwardGroup hA (p.obj l).hom) (𝟙 X)
  let h := (p.obj t.obj).hom
  let B' := restrictGroup (etalePullbackGroup h hB) (𝟙 (p.obj t.obj).left)
  have hB' : Presieve.IsSheaf (p.obj t.obj).left.smallEtaleTopology (B' ⋙ forget GrpCat) :=
    isSheaf_restrictGroup (Scheme.isSheaf_etalePullbackGroup h hB) (𝟙 _)
  let Ψ : SectionMap h (framingGroup hp l ⋙ forget GrpCat) (B' ⋙ forget GrpCat) := (SectionMap.unitGroup h hB).restrictTarget (𝟙 _) h (Category.id_comp h)
  have HΨ : Ψ.IsInverseImage := (SectionMap.isInverseImage_unitGroup hB).restrictTarget (𝟙 _) h (Category.id_comp h)
  have hΨ : SectionMap.IsGroupMap (G := framingGroup hp l) (G' := B') Ψ := (SectionMap.isGroupMap_unitGroup hB).restrictTarget (𝟙 _) h (Category.id_comp h)
  let φ' (y : (p.obj t.obj).left) : res hp t.obj (N y) ⟶ x'.obj := (φ y).some
  obtain ⟨γ, hγ⟩ := exists_framingCocycle σ₀ Ψ Hf Hg hB' hΨ N φ'
  have hcov (y : (p.obj t.obj).left) : ∃ (i : (p.obj t.obj).left) (q : (N i).left), (N i).hom q = y := ⟨y, n y, hn y⟩
  have hN : (p.obj t.obj).left.smallEtaleTopology.CoversTop N := by
    refine (GrothendieckTopology.coversTop_iff_of_isTerminal _ _ (Scheme.Etale.isTerminalTop _) _).2 ((Scheme.mem_smallEtaleTopology_iff _ _).2 fun y ↦ ?_)
    have h₁ : ((Scheme.Etale.isTerminalTop (p.obj t.obj).left).from (N y)).left = (N y).hom :=
      (Category.comp_id _).symm.trans (MorphismProperty.Over.w ((Scheme.Etale.isTerminalTop (p.obj t.obj).left).from (N y)))
    exact ⟨N y, (Scheme.Etale.isTerminalTop (p.obj t.obj).left).from (N y), n y, ⟨y, ⟨𝟙 _⟩⟩, (congr($h₁ (n y))).trans (hn y)⟩
  -- XIII 1.4 for the group
  obtain ⟨Z₂, z₂, hz₂, ⟨s⟩⟩ := exists_section_of_torsor_pushforwardGroup (f := 𝟙 X) (u := (p.obj l).hom) t.isPullback hlΛ hA hB hBfin (γ.torsor hB' hN) y'
  obtain ⟨C⟩ := exists_framedCharts σ₀ hB' Hg HΨ hΨ N φ' hN hcov γ hγ s
  obtain ⟨Z₃, z₃, A, hz₃, hAe, ⟨β⟩⟩ := exists_hom_of_framedCharts t H Hf Hg Z₂ C z₂
  have hZ₂ : Etale Z₂.hom := Z₂.prop
  have hZ₃ : Etale Z₃.hom := Z₃.prop
  refine ⟨(t.restrict hp Z₂).restrict hp Z₃, (t.restrict hp Z₂).restrictHom hp Z₃ ≫ t.restrictHom hp Z₂, A, ?_, ⟨z₃, ?_⟩, hAe, ⟨β⟩⟩
  · change Etale (Z₃.hom ≫ Z₂.hom)
    infer_instance
  · change (Z₃.hom ≫ Z₂.hom) z₃ = y'
    rw [Scheme.Hom.comp_apply, hz₃]
    exact hz₂

end Main

end SGA.SGA1.ExposeXIII.BigStack
