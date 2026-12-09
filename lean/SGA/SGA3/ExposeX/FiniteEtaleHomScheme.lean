/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA3.ExposeXI.FiniteHomScheme
import SGA.SGA3.ExposeVIII.LocallyDiagonalizableHom
import SGA.SGA3.ExposeX.QuasiIsotrivial
import SGA.SGA1.ExposeVIII.MorphismDescent
import StacksFrontier.AlgebraicGeometry.GroupScheme.Examples.ConstantFiniteLocallyFree
import StacksFrontier.AlgebraicGeometry.Morphisms.FiniteLocallyFreeProper
import Mathlib.AlgebraicGeometry.Morphisms.LocalFlatDescent


/-!
# SGA 3, Exposé X, 4.2: homomorphisms of finite groups of multiplicative type

* `exists_finiteEtale_homScheme`: 4.2. Let `G` and `H` be finite groups of multiplicative type over
  any scheme `S`. The functor `Hom(G, H)` is represented by a scheme finite and étale over `S`.

SGA descends along a faithfully flat quasi-compact covering that splits `G` and `H`. Here the scheme
is XI 3.12 b) (`ExposeXI.exists_finiteHomScheme`, affine over `S`), and finiteness and étaleness are
checked on étale neighbourhoods that split both groups, where the scheme is the constant scheme
`Hom(M, N)` of VIII 1.5.

* `of_forall_exists_etale`: a property of morphisms local on the target which descends along
  faithfully flat quasi-compact morphisms (as finite, étale) may be checked on étale
  neighbourhoods of the points of the base.
* `isPullback_of_represents`: if `Y` represents `Hom(H, G)` over `S` and `Y'` represents
  `Hom(H_{S'}, G_{S'})` over `S'`, then `Y' = Y ×_S S'`.
* `isFinite_constantGroupScheme`, `exists_homScheme_of_split'`: the constant scheme `Hom(M, N)`
  representing `Hom(D(N), D(M))` (VIII 1.5), finite if `M` and `N` are.
-/

set_option backward.isDefEq.respectTransparency.types false

universe u

open CategoryTheory Limits Opposite AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
open MonObj SGA.SGA3.ExposeVIII SGA.SGA3.ExposeIX SGA.SGA3.ExposeXI GroupScheme

namespace SGA.SGA3.ExposeX

/-- A property of morphisms which is local on the target and descends along faithfully flat
quasi-compact morphisms may be checked on étale neighbourhoods of the points of the base. -/
theorem of_forall_exists_etale (P : MorphismProperty Scheme.{u}) [IsZariskiLocalAtTarget P]
    [P.DescendsAlong (@Surjective ⊓ @Flat ⊓ @QuasiCompact)] {Y S : Scheme.{u}} (p : Y ⟶ S)
    (h : ∀ s : S, ∃ (V W : Scheme.{u}) (f : V ⟶ S) (a : W ⟶ Y) (q : W ⟶ V), Etale f ∧
      s ∈ Set.range f ∧ IsPullback a q p f ∧ P q) : P p := by
  refine IsZariskiLocalAtTarget.of_forall_exists_morphismRestrict fun s ↦ ?_
  obtain ⟨V, W, f, a, q, hf, hs, hpb, hP⟩ := h s
  let U : S.Opens := ⟨Set.range f, f.isOpenMap.isOpen_range⟩
  have hU : Set.range f ⊆ Set.range U.ι := by rw [Scheme.Opens.range_ι]; rfl
  let f' : V ⟶ U := IsOpenImmersion.lift U.ι f hU
  have hf' : f' ≫ U.ι = f := IsOpenImmersion.lift_fac _ _ _
  have hR := (isPullback_morphismRestrict p U).flip
  let k : W ⟶ (p ⁻¹ᵁ U).toScheme := hR.lift a (q ≫ f') (by rw [Category.assoc, hf']; exact hpb.w)
  have big : IsPullback (k ≫ (p ⁻¹ᵁ U).ι) q p (f' ≫ U.ι) := by
    rw [hR.lift_fst, hf']
    exact hpb
  have sq : IsPullback k q (p ∣_ U) f' := IsPullback.of_right big (hR.lift_snd _ _ _) hR
  have he : Etale f' := by
    rw [← hf'] at hf
    exact Etale.of_comp f' U.ι
  have hsurj : Surjective f' := ⟨fun u ↦ by
    obtain ⟨v, hv⟩ := u.2
    refine ⟨v, Subtype.ext ?_⟩
    change (f' ≫ U.ι) v = u.1
    rw [hf', hv]⟩
  refine ⟨U, hs, ?_⟩
  exact MorphismProperty.of_isPullback_of_descendsAlong (P := P)
    (Q := @Surjective ⊓ @Flat ⊓ @LocallyOfFinitePresentation) sq.flip ⟨⟨hsurj, inferInstance⟩,
      inferInstance⟩ hP

variable {S S' : Scheme.{u}} {H G : Grp (Over S)}

/-- If `Y` represents `Hom(H, G)` over `S` and `Y'` represents `Hom(H_{S'}, G_{S'})` over `S'`,
then `Y'` is the base change `Y ×_S S'`. -/
theorem isPullback_of_represents (f : S' ⟶ S) {Y : Over S} (y : HomSections H G Y)
    (hy : ∀ (T : Over S) (φ : HomSections H G T), ∃! g : T ⟶ Y, y.res g = φ) {Y' : Over S'}
    (y' : HomSections ((GroupScheme.baseChange f).obj H) ((GroupScheme.baseChange f).obj G) Y')
    (hy' : ∀ (T : Over S')
      (φ : HomSections ((GroupScheme.baseChange f).obj H) ((GroupScheme.baseChange f).obj G) T),
      ∃! g : T ⟶ Y', y'.res g = φ) :
    ∃ a : Y'.left ⟶ Y.left, IsPullback a Y'.hom Y.hom f := by
  obtain ⟨a, ha, -⟩ := hy _ (pullSections f y')
  let P' : Over S' := Over.mk (pullback.snd Y.hom f)
  let d : (Over.map f).obj P' ⟶ Y := Over.homMk (pullback.fst Y.hom f) pullback.condition
  obtain ⟨b, hb, -⟩ := hy' P' (pushSections f d y)
  have hba : (Over.map f).map b ≫ a = d := by
    refine (hy _ (y.res d)).unique ?_ rfl
    rw [res_comp, ha, res_pullSections, hb, pullSections_pushSections]
  let c : Y' ⟶ P' := Over.homMk (pullback.lift a.left Y'.hom (Over.w a)) (pullback.lift_snd _ _ _)
  have hcd : (Over.map f).map c ≫ d = a := Over.OverMorphism.ext (pullback.lift_fst _ _ _)
  have hcb : c ≫ b = 𝟙 Y' := by
    refine (hy' Y' y').unique ?_ (res_id _)
    apply pullSections_injective f
    rw [← res_pullSections, ← ha, ← res_comp, Functor.map_comp, Category.assoc, hba, hcd]
  have hbc : b ≫ c = 𝟙 P' := by
    refine Over.OverMorphism.ext (pullback.hom_ext ?_ ?_)
    · have h := congrArg CommaMorphism.left hba
      simp only [Over.comp_left, Over.map_map_left] at h
      simp only [Over.comp_left, Over.id_left, Category.assoc, c, Over.homMk_left,
        pullback.lift_fst, Category.id_comp]
      exact h
    · simp only [Over.comp_left, Over.id_left, Category.assoc, c, Over.homMk_left,
        pullback.lift_snd, Category.id_comp]
      exact Over.w b
  let e : Y'.left ≅ pullback Y.hom f :=
    ⟨c.left, b.left, congrArg CommaMorphism.left hcb, congrArg CommaMorphism.left hbc⟩
  exact ⟨a.left, IsPullback.of_iso_pullback ⟨Over.w a⟩ e (pullback.lift_fst _ _ _)
    (pullback.lift_snd _ _ _)⟩

/-- The constant group scheme of a finite group is finite. -/
lemma isFinite_constantGroupScheme (Γ : Type u) [Group Γ] [Finite Γ] (U : Scheme.{u}) :
    IsFinite (constantGroupScheme Γ U).X.hom := by
  have h₁ : IsFinite (terminal.from (constantSchemeOverIntegers.{u} Γ)) :=
    (Stacks.Morphisms.isFiniteLocallyFree_iff_isFinite_flat_locallyOfFinitePresentation _).mp
      (isFiniteLocallyFree_terminal_from_constantSchemeOverIntegers.{u} Γ) |>.1
  exact inferInstanceAs (IsFinite (pullback.snd (terminal.from (constantSchemeOverIntegers.{u} Γ))
    (terminal.from U)))

/-- VIII 1.5 for diagonalizable groups, with the representing scheme: `Hom(D(N), D(M))` is
represented by the constant scheme `Hom(M, N)`. -/
lemma exists_homScheme_of_split' {U : Scheme.{u}} {G H : Grp (Over U)} {M N : Type u} [CommGroup M]
    [CommGroup N] [Group.FG M] (hG : IsSplitBy G N) (hH : IsSplitBy H M) :
    ∃ (y : HomSections G H (constantGroupScheme (M →* N) U).X),
      ∀ (T : Over U) (φ : HomSections G H T), ∃! f : T ⟶ (constantGroupScheme (M →* N) U).X,
        y.res f = φ := by
  obtain ⟨eG⟩ := hG
  obtain ⟨eH⟩ := hH
  let a : characterFunctor U N ≅ yonedaGrpObj G.X :=
    yonedaGrpObjDiagonalizableGroupIso.symm ≪≫ yonedaGrp.mapIso eG.symm
  let b : characterFunctor U M ≅ yonedaGrpObj H.X :=
    yonedaGrpObjDiagonalizableGroupIso.symm ≪≫ yonedaGrp.mapIso eH.symm
  let Y := (constantGroupScheme (M →* N) U).X
  let r := representableByHomCharacterFunctor U M N
  let c (T : Over U) : (T ⟶ Y) ≃ HomSections G H T :=
    r.homEquiv.trans (groupHomSectionsCongr a b (op T))
  refine ⟨c Y (𝟙 Y), fun T φ ↦ ?_⟩
  have key (f : T ⟶ Y) : (c Y (𝟙 Y)).res f = c T f := by
    have h := r.homEquiv_comp f (𝟙 Y)
    rw [Category.comp_id] at h
    change _ = groupHomSectionsCongr a b (op T) (r.homEquiv f)
    rw [h]
    rfl
  exact ⟨(c T).symm φ, (key _).trans ((c T).apply_symm_apply φ), fun f hf ↦
    (c T).injective ((key f).symm.trans (hf.trans ((c T).apply_symm_apply φ).symm))⟩

/-- Near every point of `S`, two groups of multiplicative type and of finite type are split by
the same étale neighbourhood, the first by `N`, the second by `M`. -/
lemma exists_etale_isSplitBy_isSplitBy (hG : IsMultiplicativeType G) (hH : IsMultiplicativeType H)
    [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType H.X.hom] (s : S) :
    ∃ (V : Scheme.{u}) (f : V ⟶ S) (N M : Type u) (_ : CommGroup N) (_ : CommGroup M), Etale f ∧
      s ∈ Set.range f ∧ IsSplitBy ((GroupScheme.baseChange f).obj G) N ∧
        IsSplitBy ((GroupScheme.baseChange f).obj H) M := by
  obtain ⟨V₁, f₁, v₁, hf₁, hv₁, N, _, hN⟩ := exists_etale_isDiagonalizable hG s
  obtain ⟨V₂, f₂, v₂, hf₂, hv₂, M, _, hM⟩ := exists_etale_isDiagonalizable hH s
  obtain ⟨z, hz, -⟩ := Scheme.Pullback.exists_preimage_pullback (f := f₁) (g := f₂) v₁ v₂
    (hv₁.trans hv₂.symm)
  refine ⟨pullback f₁ f₂, pullback.fst f₁ f₂ ≫ f₁, N, M, inferInstance, inferInstance,
    inferInstance, ⟨z, by rw [Scheme.Hom.comp_apply, hz, hv₁]⟩, IsSplitBy.of_comp hN _ rfl,
    IsSplitBy.of_comp hM (pullback.snd f₁ f₂) pullback.condition.symm⟩

/-- **X 4.2**: let `G` and `H` be finite groups of multiplicative type over `S`. The functor
`Hom(G, H)` is represented by a scheme finite and étale over `S`. -/
theorem exists_finiteEtale_homScheme (hG : IsMultiplicativeType G) (hH : IsMultiplicativeType H)
    [IsFinite G.X.hom] [IsFinite H.X.hom] :
    ∃ (Y : Over S) (y : HomSections G H Y), IsFinite Y.hom ∧ Etale Y.hom ∧
      ∀ (T : Over S) (φ : HomSections G H T), ∃! f : T ⟶ Y, y.res f = φ := by
  obtain ⟨Y, y, -, hy⟩ := ExposeXI.exists_finiteHomScheme (H := G) (G := H) hG
  have key (s : S) : ∃ (V W : Scheme.{u}) (f : V ⟶ S) (a : W ⟶ Y.left) (q : W ⟶ V), Etale f ∧
      s ∈ Set.range f ∧ IsPullback a q Y.hom f ∧ IsFinite q ∧ Etale q := by
    obtain ⟨V, f, N, M, _, _, hf, hs, hN, hM⟩ := exists_etale_isSplitBy_isSplitBy hG hH s
    have : Nonempty V := ⟨hs.choose⟩
    have hH' : IsFinite ((GroupScheme.baseChange f).obj H).X.hom :=
      inferInstanceAs (IsFinite (pullback.snd H.X.hom f))
    have hG' : IsFinite ((GroupScheme.baseChange f).obj G).X.hom :=
      inferInstanceAs (IsFinite (pullback.snd G.X.hom f))
    have : Finite M := (isFinite_diagonalizableGroup_iff V M).mp (hM.of_hom (P := @IsFinite)
      inferInstance)
    have : Finite N := (isFinite_diagonalizableGroup_iff V N).mp (hN.of_hom (P := @IsFinite)
      inferInstance)
    have : Finite (M →* N) := DFunLike.finite _
    obtain ⟨y', hy'⟩ := exists_homScheme_of_split' hN hM
    obtain ⟨a, ha⟩ := isPullback_of_represents f y hy y' hy'
    exact ⟨V, _, f, a, _, hf, hs, ha, isFinite_constantGroupScheme _ V,
      etale_constantGroupScheme _ V⟩
  have : IsZariskiLocalAtTarget @Etale.{u} :=
    HasRingHomProperty.instIsZariskiLocalAtTarget (P := @Etale.{u}) (Q := RingHom.Etale)
  refine ⟨Y, y, ?_, ?_, hy⟩
  · refine of_forall_exists_etale @IsFinite Y.hom fun s ↦ ?_
    obtain ⟨V, W, f, a, q, h1, h2, h3, h4, -⟩ := key s
    exact ⟨V, W, f, a, q, h1, h2, h3, h4⟩
  · refine of_forall_exists_etale @Etale Y.hom fun s ↦ ?_
    obtain ⟨V, W, f, a, q, h1, h2, h3, -, h5⟩ := key s
    exact ⟨V, W, f, a, q, h1, h2, h3, h5⟩

end SGA.SGA3.ExposeX
