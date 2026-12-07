/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.Etale.IndFiniteGroupInverseImage
import SGA.SGA1.ExposeXIII.GodementGroup
import SGA.SGA1.ExposeXIII.IndFiniteGroupProper
import SGA.SGA1.ExposeXIII.TorsorChartTrivialization

/-!
# SGA 1, Exposé XIII, 1.8 in dimension `≤ 1`: the case of an affine base

Let `f : X ⟶ Y` be quasi-compact and quasi-separated, `g : Y ⟶ Z` proper, and `F` an ind-finite sheaf of groups on `X`.

* `nonempty_of_torsor_pushforwardGroup_pushforwardGroup`, `exists_section_of_torsor_pushforwardGroup`: torsors under `f_* u_* H`, where étale coverings split over
  the source of `u`.
* `exists_hasInverseTorsor_of_isProper`: a torsor on `X' = X ×_Z Z'` which comes from `X` near each point of `Y' = Y ×_Z Z'` comes from `X` near each point of `Z'`.

The proof: `F` is a subgroup of `G = u_* u^* F`, where `u : Λ ⟶ X` is a product of geometric points. The torsors under `F` are described by the sheaf of sets
`f_*(G/F)` on `Y` with the action of the sheaf of groups `f_* G`. This group is ind-finite, and its torsors are trivial. So one uses XIII 1.4 for the sheaf of
groups `f_* G` and for the sheaf of sets `f_*(G/F)`.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry Opposite
open AlgebraicGeometry.Scheme (SectionMap section_eq_of_local IsPointwiseSepClosed etalePullbackGroup IsIndFiniteGroup)

-- See the comment in `SGA.Foundations.Etale.Functoriality`.
set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace SGA.SGA1.ExposeXIII

section Affine

variable {X Y Λ : Scheme.{u}} {f : X ⟶ Y} {u : Λ ⟶ X}

/-- The part of `Λ` over a scheme étale over `Y`, as a fibre product over `Y`. -/
lemma isAffine_pullback_pullback_of_isAffine (V : Y.Etale) [IsAffine (pullback V.hom (u ≫ f))] :
    IsAffine ((Scheme.Etale.pullback u).obj ((Scheme.Etale.pullback f).obj V)).left :=
  IsAffine.of_isIso (pullbackLeftPullbackSndIso V.hom f u).hom

end Affine

section Torsors

variable {X Y Λ Y₁ : Scheme.{u}} {f : X ⟶ Y} {u : Λ ⟶ X} {e : Y₁ ⟶ Y} [Etale e]
  {H : Λ.Etaleᵒᵖ ⥤ GrpCat.{u}} (hH : Presieve.IsSheaf Λ.smallEtaleTopology (H ⋙ forget GrpCat))

include hH in
/-- A torsor under `f_* u_* H` has a global section, if every étale covering of the part of `Λ` over its base splits. -/
theorem nonempty_of_torsor_pushforwardGroup_pushforwardGroup [IsAffine ((Scheme.Etale.pullback u).obj ((Scheme.Etale.pullback f).obj (Scheme.Etale.mk e))).left]
    (hM : IsPointwiseSepClosed Γ(((Scheme.Etale.pullback u).obj ((Scheme.Etale.pullback f).obj (Scheme.Etale.mk e))).left, ⊤))
    (T : Torsor Y₁.smallEtaleTopology (restrictGroup (pushforwardGroup f (pushforwardGroup u H)) e)) :
    Nonempty (T.obj.obj (op (Scheme.Etale.top Y₁))) := by
  let E := (Scheme.Etale.pullback f).obj (Scheme.Etale.mk e)
  let E₀ : Scheme.{u} := pullback e f
  let eE : E₀ ⟶ X := pullback.snd e f
  have hE : Etale eE := E.prop
  let q : E₀ ⟶ Y₁ := pullback.fst e f
  have hsq : IsPullback eE q f e := (IsPullback.of_hasPullback e f).flip
  obtain ⟨U, hU, hT⟩ := Scheme.exists_etale_trivialization T
  obtain ⟨R, hR, ⟨i⟩⟩ := Torsor.exists_pushforward_iso (Scheme.Etale.pullback q) (Scheme.pushforwardRestrictIso hsq (pushforwardGroup u H))
    (isSheaf_restrictGroup (isSheaf_pushforwardGroup hH u) eE) T hU (fun y ↦ (hT y).some) (Scheme.coversTop_etalePullback hU q)
  let M₀ : Scheme.{u} := pullback eE u
  let eM : M₀ ⟶ Λ := pullback.snd eE u
  have hE₁ : Etale eM := ((Scheme.Etale.pullback u).obj E).prop
  have : IsAffine M₀ := ‹IsAffine ((Scheme.Etale.pullback u).obj ((Scheme.Etale.pullback f).obj (Scheme.Etale.mk e))).left›
  have hM₀ : IsPointwiseSepClosed Γ(M₀, ⊤) := hM
  obtain ⟨r⟩ := nonempty_of_torsor_pushforwardGroup (v := u) (eM := eM) (q := pullback.fst eE u) (IsPullback.of_hasPullback eE u).flip hM₀ hH R
  exact ⟨i.hom.hom.app (op (Scheme.Etale.top Y₁))
    (show (R.pushforward _ _ hR).obj.obj (op (Scheme.Etale.top Y₁)) from
      R.obj.map ((Scheme.Etale.isTerminalTop E₀).from ((Scheme.Etale.pullback q).obj (Scheme.Etale.top Y₁))).op r)⟩

end Torsors

section Proper

variable {X Y Z Y' Z' Λ : Scheme.{u}} {f : X ⟶ Y} {g : Y ⟶ Z} {c : Z' ⟶ Z} {k : Y' ⟶ Y} {g' : Y' ⟶ Z'} (hY : IsPullback k g' g c) {u : Λ ⟶ X} [IsAffine Z]
  [IsAffine Λ] [IsProper g]

omit [IsProper g] in
/-- The part of `Λ` over the inverse image of an affine scheme étale over `Z` is affine. -/
lemma isAffine_pullback_of_isPullback {W O : Scheme.{u}} {eW : W ⟶ Y} {q : W ⟶ O} {eO : O ⟶ Z} [IsAffine O] (hsq : IsPullback eW q g eO) :
    IsAffine (pullback eW (u ≫ f)) := by
  have h₁ := (IsPullback.of_hasPullback eW (u ≫ f)).paste_horiz hsq.flip
  exact IsAffine.of_isIso h₁.isoPullback.hom

include hY in
/-- Let `g` be proper. A torsor under the inverse image of `f_* u_* H` has a section near each point of the base, if `f_* u_* H` is ind-finite and étale coverings
of affine schemes étale over `Λ` split. -/
theorem exists_section_of_torsor_pushforwardGroup (hΛ : ∀ M : Λ.Etale, IsAffine M.left → IsPointwiseSepClosed Γ(M.left, ⊤))
    {H : Λ.Etaleᵒᵖ ⥤ GrpCat.{u}} (hH : Presieve.IsSheaf Λ.smallEtaleTopology (H ⋙ forget GrpCat))
    (hB : Presieve.IsSheaf Y.smallEtaleTopology (pushforwardGroup f (pushforwardGroup u H) ⋙ forget GrpCat))
    (hfin : IsIndFiniteGroup (pushforwardGroup f (pushforwardGroup u H)))
    (T' : Torsor Y'.smallEtaleTopology (restrictGroup (etalePullbackGroup k hB) (𝟙 Y'))) (z' : Z') :
    ∃ (Z₃ : Z'.Etale) (z₃ : Z₃.left), Z₃.hom z₃ = z' ∧ Nonempty (T'.obj.obj (op ((Scheme.Etale.pullback g').obj Z₃))) := by
  obtain ⟨Z₁, Y₁, e, _, e', _, f₁, hsq₁, T, Z₂, Y₂, a, _, b, hb, a', _, f₂, hsq₂, b', hb', w, ⟨z₂, hz₂⟩, ⟨Θ⟩⟩ :=
    isSurjectiveBaseChangeR1_of_isProper (𝟙 Z) g hB hfin c (𝟙 Z') c k g' (IsPullback.of_vert_isIso ⟨by simp⟩) hY (𝟙 Z') (𝟙 Y') g'
      (IsPullback.of_horiz_isIso ⟨by simp⟩) T' z'
  -- an affine open part of the base
  obtain ⟨O, hO, hzO, -⟩ := exists_isAffineOpen_mem_and_subset (x := b z₂) (U := ⊤) trivial
  have hOa : IsAffine (O : Scheme.{u}) := hO
  let W := pullback O.ι f₁
  let eW : W ⟶ Y₁ := pullback.snd O.ι f₁
  have heW : Etale eW := inferInstance
  have hW : IsPullback (eW ≫ e') (pullback.fst O.ι f₁) g (O.ι ≫ e) := (IsPullback.of_hasPullback O.ι f₁).flip.paste_horiz hsq₁
  let TW : Torsor W.smallEtaleTopology (restrictGroup (pushforwardGroup f (pushforwardGroup u H)) (eW ≫ e')) :=
    (Scheme.etaleRestrictTorsor eW T).ofGroupHom (restrictGroupComp (pushforwardGroup f (pushforwardGroup u H)) e' eW).hom
  have hA₁ : IsAffine (pullback (Scheme.Etale.mk (eW ≫ e')).hom (u ≫ f)) := isAffine_pullback_of_isPullback (f := f) (u := u) hW
  have hA₂ := isAffine_pullback_pullback_of_isAffine (f := f) (u := u) (Scheme.Etale.mk (eW ≫ e'))
  obtain ⟨t⟩ := nonempty_of_torsor_pushforwardGroup_pushforwardGroup (f := f) (u := u) (e := eW ≫ e') hH (hΛ _ hA₂) TW
  let W₀ : Y₁.Etale := (Scheme.Etale.map eW).obj (Scheme.Etale.top W)
  let t' := Θ.app W₀ t
  -- the part of the base
  let O' := b ⁻¹ᵁ O
  let Z₃ : Z'.Etale := Scheme.Etale.mk (O'.ι ≫ a)
  let b₃ : (O' : Scheme.{u}) ⟶ (O : Scheme.{u}) := b ∣_ O
  have hb₃ : b₃ ≫ O.ι = O'.ι ≫ b := morphismRestrict_ι b O
  let N := pullback (O'.ι ≫ a) g'
  let y₂ : N ⟶ Y₂ := hsq₂.lift (pullback.snd _ _) (pullback.fst _ _ ≫ O'.ι) (by rw [Category.assoc]; exact pullback.condition.symm)
  have hy₂ : y₂ ≫ a' = pullback.snd _ _ := hsq₂.lift_fst _ _ _
  have hy₂' : y₂ ≫ f₂ = pullback.fst _ _ ≫ O'.ι := hsq₂.lift_snd _ _ _
  let w₁ : N ⟶ W := pullback.lift (pullback.fst _ _ ≫ b₃) (y₂ ≫ b') (by
    rw [Category.assoc, Category.assoc, hb₃, hb', reassoc_of% hy₂'])
  have hw₁ : w₁ ≫ eW = y₂ ≫ b' := pullback.lift_snd _ _ _
  let γ : (Scheme.Etale.pullback g').obj Z₃ ⟶ (Scheme.Etale.map a').obj ((Scheme.Etale.pullback b').obj W₀) :=
    MorphismProperty.Over.homMk (pullback.lift w₁ y₂ (by
      change w₁ ≫ 𝟙 W ≫ eW = y₂ ≫ b'
      rw [Category.id_comp, hw₁])) (by
      change pullback.lift w₁ y₂ _ ≫ pullback.snd _ _ ≫ a' = pullback.snd _ _
      rw [pullback.lift_snd_assoc, hy₂])
  refine ⟨Z₃, ⟨z₂, hzO⟩, ?_, ⟨T'.obj.map γ.op t'⟩⟩
  exact (Scheme.Hom.comp_apply O'.ι a _).trans hz₂

end Proper

section Main

variable {X Y Z X' Y' Z' : Scheme.{u}} {f : X ⟶ Y} {g : Y ⟶ Z} {c : Z' ⟶ Z} {k : Y' ⟶ Y} {g' : Y' ⟶ Z'} (hY : IsPullback k g' g c)
  {m : X' ⟶ X} {f' : X' ⟶ Y'} (w : m ≫ f = f' ≫ k) [IsAffine Z] [IsProper g] [QuasiCompact f] [QuasiSeparated f]
  {F : X.Etaleᵒᵖ ⥤ GrpCat.{u}} (hF : Presieve.IsSheaf X.smallEtaleTopology (F ⋙ forget GrpCat)) (hfin : IsIndFiniteGroup F)
  {F' : X'.Etaleᵒᵖ ⥤ GrpCat.{u}} {Φ : SectionMap m (F ⋙ forget GrpCat) (F' ⋙ forget GrpCat)} (HΦ : Φ.IsInverseImage) (hΦ : Φ.IsGroupMap)
  (P' : Torsor X'.smallEtaleTopology F')

/-- The torsor `R`, over the inverse image of `V`, has the inverse image `P'` over the inverse image of `N`. -/
def HasInverseTorsor (Φ : SectionMap m (F ⋙ forget GrpCat) (F' ⋙ forget GrpCat)) (P' : Torsor X'.smallEtaleTopology F') {N : Y'.Etale} {V : Y.Etale}
    (n : N.left ⟶ V.left) (hn : n ≫ V.hom = N.hom ≫ k)
    (R : Torsor ((Scheme.Etale.pullback f).obj V).left.smallEtaleTopology (restrictGroup F ((Scheme.Etale.pullback f).obj V).hom)) : Prop :=
  ∃ Θ : SectionMap (SectionMap.directImageMap w n hn) R.obj (Scheme.etaleRestrictTorsor ((Scheme.Etale.pullback f').obj N).hom P').obj,
    SectionMap.IsEquivariant (G := restrictGroup F ((Scheme.Etale.pullback f).obj V).hom) (G' := restrictGroup F' ((Scheme.Etale.pullback f').obj N).hom)
      (P := R) (P' := Scheme.etaleRestrictTorsor ((Scheme.Etale.pullback f').obj N).hom P')
      (Φ.restrict ((Scheme.Etale.pullback f).obj V).hom ((Scheme.Etale.pullback f').obj N).hom (SectionMap.directImageMap w n hn)
        (SectionMap.directImageMap_hom w n hn)) Θ

include hY hF hfin HΦ hΦ in
/-- **XIII 1.8 in dimension `≤ 1`, over an affine base.** Let `g : Y ⟶ Z` be proper, `F` an ind-finite sheaf of groups on `X`, and `P'` a torsor on `X'` under the
inverse image `F'` of `F`. Suppose that, near each point of `Y'`, the torsor `P'` comes from `X`, and that the base change maps of the sheaves of maps of torsors
are isomorphisms. Then, near each point of `Z'`, the torsor `P'` comes from a torsor over the inverse image of some `Z₁` étale over `Z`. -/
theorem exists_hasInverseTorsor_of_isProper
    (H₀ : ∀ {N : Y'.Etale} {V : Y.Etale} (n : N.left ⟶ V.left) (hn : n ≫ V.hom = N.hom ≫ k)
      (P Q : Torsor ((Scheme.Etale.pullback f).obj V).left.smallEtaleTopology (restrictGroup F ((Scheme.Etale.pullback f).obj V).hom)),
        IsIso ((Scheme.etaleBaseChangeMap (SectionMap.directImageMap_fst w n hn)).app (Torsor.homSheaf P Q)))
    (H₁ : ∀ y : Y', ∃ (N : Y'.Etale) (z : N.left) (V : Y.Etale) (n : N.left ⟶ V.left) (hn : n ≫ V.hom = N.hom ≫ k)
      (R : Torsor ((Scheme.Etale.pullback f).obj V).left.smallEtaleTopology (restrictGroup F ((Scheme.Etale.pullback f).obj V).hom)),
        N.hom z = y ∧ IsAffine V.left ∧ HasInverseTorsor w Φ P' n hn R) (z' : Z') :
    ∃ (Z₃ : Z'.Etale) (z₃ : Z₃.left) (Z₁ : Z.Etale) (l : Z₃.left ⟶ Z₁.left) (hl : l ≫ Z₁.hom = Z₃.hom ≫ c)
      (R : Torsor ((Scheme.Etale.pullback f).obj ((Scheme.Etale.pullback g).obj Z₁)).left.smallEtaleTopology
        (restrictGroup F ((Scheme.Etale.pullback f).obj ((Scheme.Etale.pullback g).obj Z₁)).hom)),
      Z₃.hom z₃ = z' ∧ HasInverseTorsor w Φ P' (N := (Scheme.Etale.pullback g').obj Z₃) (V := (Scheme.Etale.pullback g).obj Z₁)
        (SectionMap.directImageMap hY.w l hl) (SectionMap.directImageMap_hom hY.w l hl) R := by
  have hYc : CompactSpace Y := QuasiCompact.compactSpace_of_compactSpace g
  have hXc : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace f
  have hYs : QuasiSeparatedSpace Y := quasiSeparatedSpace_of_quasiSeparated g
  have hXs : QuasiSeparatedSpace X := quasiSeparatedSpace_of_quasiSeparated f
  -- the product of geometric points
  obtain ⟨Λ, hΛa, u, hu, hΛ⟩ := Scheme.exists_surjective_isPointwiseSepClosed X
  have hΛY : IsAffineHom (u ≫ f) := by
    have : IsAffineHom ((u ≫ f) ≫ g) := inferInstance
    exact IsAffineHom.of_comp (u ≫ f) g
  have huq : QuasiCompact u := inferInstance
  let F₁ := etalePullbackGroup u hF
  have hF₁ := Scheme.isSheaf_etalePullbackGroup u hF
  let G := godementGroup u hF
  have hG := isSheaf_godementGroup u hF
  let φ : F ⟶ G := toGodementGroup u hF
  have hφ := injective_toGodementGroup u hF
  obtain ⟨A, π, hA⟩ := (Torsor.trivial X.smallEtaleTopology G hG).exists_isQuotient (φ := φ) hφ hF
  -- the charts
  have hchart (y : Y') : ∃ (N : Y'.Etale) (z : N.left) (V : Y.Etale) (n : N.left ⟶ V.left) (hn : n ≫ V.hom = N.hom ≫ k)
      (e : A.obj.obj (op ((Scheme.Etale.pullback f).obj V))), N.hom z = y ∧ Nonempty (TorsorChart w φ π Φ P' n hn e) := by
    obtain ⟨N, z, V, n, hn, R, hz, hV, Θ, hΘ⟩ := H₁ y
    have hVa : IsAffine (pullback V.hom (u ≫ f)) := by
      let vh : V.left ⟶ Y := V.hom
      have hV' : IsAffine V.left := hV
      have h₁ : IsAffineHom (pullback.fst vh (u ≫ f)) :=
        MorphismProperty.of_isPullback (P := @IsAffineHom) (IsPullback.of_hasPullback vh (u ≫ f)).flip hΛY
      exact isAffine_of_isAffineHom (pullback.fst vh (u ≫ f))
    have hMa := isAffine_pullback_pullback_of_isAffine (f := f) (u := u) V
    obtain ⟨ι⟩ := exists_homOver_godementGroup (u := u) (hF := hF) (E := (Scheme.Etale.pullback f).obj V) R (hΛ _ hMa)
    obtain ⟨e, θ⟩ := exists_torsorChart_of_homOver hA hφ R Θ hΘ ι
    exact ⟨N, z, V, n, hn, e, hz, θ⟩
  choose N z V n hn e hz hθ using hchart
  let θ (y : Y') : TorsorChart w φ π Φ P' (n y) (hn y) (e y) := (hθ y).some
  have HB {N : Y'.Etale} {V : Y.Etale} (n : N.left ⟶ V.left) (hn : n ≫ V.hom = N.hom ≫ k) (e₁ e₂ : A.obj.obj (op ((Scheme.Etale.pullback f).obj V))) :
      IsIso ((Scheme.etaleBaseChangeMap (SectionMap.directImageMap_fst w n hn)).app (Torsor.homSheaf (chartTorsor hA hφ e₁) (chartTorsor hA hφ e₂))) :=
    H₀ n hn _ _
  -- the sheaf of groups on `Y`
  let B := pushforwardGroup f G
  have hB : Presieve.IsSheaf Y.smallEtaleTopology (B ⋙ forget GrpCat) := isSheaf_pushforwardGroup hG f
  have hF₁fin : IsIndFiniteGroup F₁ := hfin.inverseImage (SectionMap.isInverseImage_unitGroup hF) (SectionMap.isGroupMap_unitGroup hF)
  have hGfin : IsIndFiniteGroup G := hF₁fin.pushforward hF₁ u
  have hBfin : IsIndFiniteGroup B := hGfin.pushforward hG f
  let B' := restrictGroup (etalePullbackGroup k hB) (𝟙 Y')
  have hB' : Presieve.IsSheaf Y'.smallEtaleTopology (B' ⋙ forget GrpCat) := isSheaf_restrictGroup (Scheme.isSheaf_etalePullbackGroup k hB) (𝟙 Y')
  let Ψ : SectionMap k (B ⋙ forget GrpCat) (B' ⋙ forget GrpCat) := (SectionMap.unitGroup k hB).restrictTarget (𝟙 Y') k (Category.id_comp k)
  have HΨ : Ψ.IsInverseImage := (SectionMap.isInverseImage_unitGroup hB).restrictTarget (𝟙 Y') k (Category.id_comp k)
  have hΨ : SectionMap.IsGroupMap (G := B) (G' := B') Ψ := (SectionMap.isGroupMap_unitGroup hB).restrictTarget (𝟙 Y') k (Category.id_comp k)
  obtain ⟨γ, hγ⟩ := exists_oneCocycle (θ := θ) hA hφ HΦ hΦ HB hB' hΨ
  have hcov (y : Y') : ∃ (i : Y') (t : (N i).left), (N i).hom t = y := ⟨y, z y, hz y⟩
  have hN : Y'.smallEtaleTopology.CoversTop N := by
    refine (GrothendieckTopology.coversTop_iff_of_isTerminal _ _ (Scheme.Etale.isTerminalTop Y') _).2 ((Scheme.mem_smallEtaleTopology_iff _ _).2 fun y ↦ ?_)
    have h₁ : ((Scheme.Etale.isTerminalTop Y').from (N y)).left = (N y).hom :=
      (Category.comp_id _).symm.trans (MorphismProperty.Over.w ((Scheme.Etale.isTerminalTop Y').from (N y)))
    exact ⟨N y, (Scheme.Etale.isTerminalTop Y').from (N y), z y, ⟨y, ⟨𝟙 _⟩⟩, (congr($h₁ (z y))).trans (hz y)⟩
  obtain ⟨Z₂, z₂, hz₂, ⟨t⟩⟩ := exists_section_of_torsor_pushforwardGroup hY hΛ hF₁ hB hBfin (γ.torsor hB' hN) z'
  obtain ⟨ch⟩ := exists_compatibleCharts θ hA hφ HΦ hΦ HB hB' HΨ hΨ hN hcov γ hγ t
  -- the sheaf of sets on `Y`
  let Es : Sheaf Y.smallEtaleTopology (Type u) := (Scheme.etalePushforward f).obj A
  let Ψs : SectionMap k Es.obj ((Scheme.etalePullback k).obj Es).obj := SectionMap.unitSheaf k Es
  have HΨs : Ψs.IsInverseImage := SectionMap.isInverseImage_unitSheaf k Es
  obtain ⟨ε₀, hε₀⟩ := exists_section_of_isCompatibleFamily (Ψ := Ψs) hA ch.compatible ch.covers
  have hiso : IsIso ((Scheme.etaleBaseChangeMap hY.w).app Es) :=
    isCohomologicallyProperLEZero_of_isProper' g Es (𝟙 Z) c (𝟙 Z') c k g' (IsPullback.of_vert_isIso ⟨by simp⟩) hY
  obtain ⟨Z₃, b, Z₁, l, hl, ε, ⟨z₃, hz₃⟩, hε⟩ := (HΨs.pushSquare hY.w).exists_local Z₂ ε₀ z₂
  obtain ⟨θs⟩ := exists_torsorChart_of_isCompatibleFamily (Ψ := Ψs) hA ch.compatible ch.covers HΨs hε₀ (b := (Scheme.Etale.pullback g').map b) (ε := ε)
    (hns := SectionMap.directImageMap_hom hY.w l hl) hε
  refine ⟨Z₃, z₃, Z₁, l, hl, chartTorsor hA hφ ε, ?_, θs.sectionMap hA hφ, θs.isEquivariant_sectionMap hA hφ⟩
  have hb : b.left ≫ Z₂.hom = Z₃.hom := MorphismProperty.Over.w b
  refine (congr($hb.symm z₃)).trans ((Scheme.Hom.comp_apply _ _ _).trans ?_)
  rw [hz₃]
  exact hz₂

end Main

end SGA.SGA1.ExposeXIII
