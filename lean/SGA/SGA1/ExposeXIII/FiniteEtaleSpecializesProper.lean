/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeXIII.ConstantGroupProper
import SGA.SGA1.ExposeXIII.HomotopySequenceGeneral
import SGA.SGA1.ExposeXIII.HomotopySequenceNoetherian
import SGA.SGA1.ExposeXIII.KunnethCharZero
import SGA.SGA1.ExposeXIII.LocalAcyclicityFieldStalks
import SGA.SGA1.ExposeXIII.SectionsConnectedCover

/-!
# SGA 1, Exposé XIII, 3.2 2) in characteristic `0`, for constant groups

A morphism `f : X ⟶ Y` has the property `FiniteEtaleSpecializes` if, over every strictly henselian local ring, `X` has the same étale coverings as its
geometric closed fibre.

* `isCohomologicallyProperLEZero_of_finiteEtaleSpecializes`: then every locally constant sheaf with finite values is cohomologically proper in dimension `≤ 0`.
* `isCohomologicallyProperLEOneGroup_of_finiteEtaleSpecializes`: then every constant sheaf of finite groups is cohomologically proper in dimension `≤ 1`.
* `finiteEtaleSpecializes_of_charZero`: a connected, quasi-compact and quasi-separated scheme over an algebraically closed field of characteristic `0` has
  this property.
* `isCohomologicallyProperLEOneGroup_of_charZero`: the result, XIII 3.2 2) for constant groups.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry Opposite
open AlgebraicGeometry.Scheme (locConstGroup isSheaf_locConstGroup locConstConstantGroup etalePullback etaleYoneda IsLocallyConstantFiniteSheaf
  RestrictsBijectively etaleBaseChangeMap)

-- See the comment in `SGA.Foundations.Etale.Functoriality`.
set_option backward.isDefEq.respectTransparency false

namespace SGA.SGA1.ExposeXIII

open SGA.SGA1.ExposeV (FEt finiteEtaleHom)

section Sections

/-- If `P` and `P'` have the same étale coverings, they have the same sections of étale coverings. -/
theorem restrictsBijectively_of_isEquivalence {P P' : Scheme.{u}} (q : P' ⟶ P) [(ExposeV.FEt.pullback q).IsEquivalence] (V : FEt P) :
    RestrictsBijectively q ((etaleYoneda P).obj (fEtObj V)) := by
  let H := ExposeV.FEt.pullback q
  let T : FEt P := MorphismProperty.Over.mk ⊤ (𝟙 P) (finiteEtaleHom.id_mem _)
  have hi : IsIso (pullback.snd (𝟙 P) q) := inferInstance
  have hfst : pullback.fst (𝟙 P) q = pullback.snd (𝟙 P) q ≫ q := by
    rw [← pullback.condition, Category.comp_id]
  -- sections over `P'` are maps of coverings
  refine restrictsBijectively_etaleYoneda q (fEtObj V) fun s' hs' ↦ ?_
  let y₀ : pullback (𝟙 P) q ⟶ pullback V.hom q := pullback.lift (pullback.snd (𝟙 P) q ≫ s') (pullback.snd (𝟙 P) q)
    ((Category.assoc _ _ _).trans (congrArg (pullback.snd (𝟙 P) q ≫ ·) hs'))
  let y : H.obj T ⟶ H.obj V := MorphismProperty.Over.homMk y₀ (pullback.lift_snd _ _ _)
  have hmap (x : T ⟶ V) : (H.map x).left ≫ pullback.fst V.hom q = pullback.fst (𝟙 P) q ≫ x.left := pullback.lift_fst _ _ _
  have hxw (x : T ⟶ V) : x.left ≫ V.hom = 𝟙 P := MorphismProperty.Over.w x
  have key (x : T ⟶ V) : H.map x = y ↔ q ≫ x.left = s' := by
    constructor
    · intro h
      have h₁ : pullback.fst (𝟙 P) q ≫ x.left = pullback.snd (𝟙 P) q ≫ s' := by
        rw [← hmap x, h]
        exact pullback.lift_fst _ _ _
      rw [hfst, Category.assoc] at h₁
      exact (cancel_epi (pullback.snd (𝟙 P) q)).1 h₁
    · intro h
      refine MorphismProperty.Over.Hom.ext (pullback.hom_ext ?_ ?_)
      · refine (hmap x).trans (Eq.trans ?_ (pullback.lift_fst _ _ _).symm)
        rw [hfst, Category.assoc, h]
      · exact (MorphismProperty.Over.w (H.map x)).trans (MorphismProperty.Over.w y).symm
  obtain ⟨x, hx⟩ := H.map_surjective y
  refine ⟨x.left, ⟨hxw x, (key x).1 hx⟩, fun s ⟨hs, hqs⟩ ↦ ?_⟩
  let x' : T ⟶ V := MorphismProperty.Over.homMk s hs
  have h₁ : H.map x' = H.map x := ((key x').2 hqs).trans hx.symm
  exact congrArg (fun z : T ⟶ V ↦ z.left) (H.map_injective h₁)

end Sections

section Proper

variable {S X Y : Scheme.{u}} (s : Y ⟶ S) {f : X ⟶ Y} [QuasiCompact f] [QuasiSeparated f] (hf : FiniteEtaleSpecializes f)

include hf

/-- If `X` has the same étale coverings as its geometric fibres over strictly henselian local rings, then every locally constant sheaf with finite values is
cohomologically proper in dimension `≤ 0`. -/
theorem isCohomologicallyProperLEZero_of_finiteEtaleSpecializes {F : Sheaf X.smallEtaleTopology (Type u)} (hF : IsLocallyConstantFiniteSheaf F) :
    IsCohomologicallyProperLEZero s f F := by
  intro S' Y' X' t s' g h f' _ hX
  refine Scheme.isIso_etaleBaseChangeMap_of_forall_bijective_of_quasiSeparated F hX fun Ω _ _ y ↦ ?_
  rw [Scheme.bijective_etaleSquareRestrict_iff]
  have : (ExposeV.FEt.pullback (Scheme.strictLocalizationPullbackMap hX.w y)).IsEquivalence := hf.isEquivalence_strictLocalization hX y
  obtain ⟨V, ⟨e⟩⟩ := exists_fEt_iso_of_isLocallyConstantFiniteSheaf (hF.etalePullback (pullback.snd (y ≫ g).fromSpecStrictLocalization f))
  exact (restrictsBijectively_of_isEquivalence _ V).of_iso e

/-- If `X` has the same étale coverings as its geometric fibres over strictly henselian local rings, then every constant sheaf of finite groups is
cohomologically proper in dimension `≤ 1`. -/
theorem isCohomologicallyProperLEOneGroup_of_finiteEtaleSpecializes (C : Type u) [Group C] [Finite C] :
    IsCohomologicallyProperLEOneGroup s f (isSheaf_locConstGroup X C) := by
  refine isCohomologicallyProperLEOneGroup_iff_homSheaf.mpr ⟨fun Y₁ X₁ e _ e' _ f₁ hsq P Q ↦ ?_,
    isSurjectiveBaseChangeR1_of_constantGroup _ hf (locConstConstantGroup X C)⟩
  have hF := isSheaf_locConstGroup X C
  have hlc : IsLocallyConstantFiniteSheaf (groupSheaf hF) := (locConstConstantGroup X C).isLocallyConstantFiniteSheaf hF
  have hF₁ := isSheaf_restrictGroup hF e'
  have hlc₁ : IsLocallyConstantFiniteSheaf (groupSheaf hF₁) :=
    (hlc.etalePullback e').of_iso ((Scheme.etalePullbackIsoRestrict e').app (groupSheaf hF))
  have : QuasiCompact f₁ := MorphismProperty.of_isPullback hsq inferInstance
  have : QuasiSeparated f₁ := MorphismProperty.of_isPullback hsq inferInstance
  exact isCohomologicallyProperLEZero_of_finiteEtaleSpecializes _ (hf.of_isPullback hsq)
    (isLocallyConstantFiniteSheaf_homSheaf P Q (Scheme.isLocallyConstantFiniteSheaf_torsor hF₁ hlc₁ Q))

end Proper

section CharZero

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {X : Scheme.{u}} (sX : X ⟶ Spec (.of k)) [QuasiCompact sX] [QuasiSeparated sX] [ConnectedSpace X]

/-- The étale coverings of `X` and of `X ⊗ A` are the same, if `A` is a strictly henselian local `k`-algebra. -/
theorem isEquivalence_pullback_of_henselianLocalRing (A : Type u) [CommRing A] [Algebra k A] [HenselianLocalRing A] [IsSepClosed (IsLocalRing.ResidueField A)] :
    (ExposeV.FEt.pullback (pullback.fst sX (Spec.map (CommRingCat.ofHom (algebraMap k A))))).IsEquivalence := by
  let ρ := Spec.map (CommRingCat.ofHom (algebraMap k A))
  let π := pullback.fst sX ρ
  have : ConnectedSpace (Spec (.of A)) := inferInstanceAs (ConnectedSpace (PrimeSpectrum A))
  have : ConnectedSpace ↥(pullback sX ρ) := connectedSpace_pullback_of_isAlgClosed_of_connectedSpace sX ρ
  obtain ⟨z⟩ : Nonempty ↥(pullback sX ρ) := inferInstance
  let Ω := AlgebraicClosure ((pullback sX ρ).residueField z)
  let x : Spec (.of Ω) ⟶ pullback sX ρ := ExposeX.geometricPoint _ z
  let F' := ExposeV.FEt.fiber Ω x
  have : PreGaloisCategory.FiberFunctor (ExposeV.FEt.pullback π ⋙ F') :=
    ExposeV.fiberFunctor_of_iso (ExposeV.FEt.pullbackFiberIso Ω π x).symm
  have := ExposeV.galoisCategory_of_fiberFunctor F'
  have := ExposeV.galoisCategory_of_fiberFunctor (ExposeV.FEt.pullback π ⋙ F')
  rw [← ExposeIX.bijective_autMap_iff (ExposeV.FEt.pullback π) F']
  have hb := bijective_map_prod_spec sX A Ω x
  have h₁ (y : Spec (.of Ω) ⟶ Spec (.of A)) (σ : FundamentalGroup y) : σ = 1 :=
    ExposeV.aut_eq_one_of_forall_iso_sigma_terminal _ (ExposeX.FEt.exists_iso_sigma_terminal_of_henselianLocalRing A) σ
  have h₂ : Function.Bijective (FundamentalGroup.map π x) := by
    refine ⟨fun σ τ h ↦ hb.1 (Prod.ext h ((h₁ _ _).trans (h₁ _ _).symm)), fun τ ↦ ?_⟩
    obtain ⟨σ, hσ⟩ := hb.2 (τ, 1)
    exact ⟨σ, congrArg Prod.fst hσ⟩
  have h₃ : Function.Bijective (ExposeV.etaleFundamentalGroup.map Ω π x) := h₂
  rwa [ExposeV.etaleFundamentalGroup.map, ExposeIX.autMap_eq_conjAut_comp, MonoidHom.coe_comp, MulEquiv.coe_toMonoidHom,
    Function.Bijective.of_comp_iff' (MulEquiv.bijective _)] at h₃

/-- A connected, quasi-compact and quasi-separated scheme over an algebraically closed field of characteristic `0` has the same étale coverings as its
geometric fibres over strictly henselian local rings. -/
theorem finiteEtaleSpecializes_of_charZero : FiniteEtaleSpecializes sX := by
  intro A _ _ _ K _ _ r p _ P Q a b hP c d hQ
  obtain ⟨φ, rfl⟩ := Spec.map_surjective r
  obtain ⟨ψ, rfl⟩ := Spec.map_surjective p
  let _ : Algebra k A := φ.hom.toAlgebra
  let _ : Algebra k K := (φ ≫ ψ).hom.toAlgebra
  have h₁ : (ExposeV.FEt.pullback (pullback.fst sX (Spec.map φ))).IsEquivalence := isEquivalence_pullback_of_henselianLocalRing sX A
  have h₂ : (ExposeV.FEt.pullback (pullback.fst sX (Spec.map (φ ≫ ψ)))).IsEquivalence := invarianceCharZeroStatement k sX K
  have e₁ : hP.isoPullback.hom ≫ pullback.fst sX (Spec.map φ) = a := hP.isoPullback_hom_fst
  have hQ' : IsPullback (c ≫ a) d sX (Spec.map (φ ≫ ψ)) := by
    rw [Spec.map_comp]
    exact hQ.paste_horiz hP
  have e₂ : hQ'.isoPullback.hom ≫ pullback.fst sX (Spec.map (φ ≫ ψ)) = c ≫ a := hQ'.isoPullback_hom_fst
  have h₃ : (ExposeV.FEt.pullback a).IsEquivalence := by
    rw [← e₁]
    exact ExposeV.FEt.isEquivalence_pullback_comp _ _
  have h₄ : (ExposeV.FEt.pullback (c ≫ a)).IsEquivalence := by
    rw [← e₂]
    exact ExposeV.FEt.isEquivalence_pullback_comp _ _
  exact ExposeV.FEt.isEquivalence_pullback_of_comp c a

/-- **XIII 3.2 2)** in characteristic `0`, for constant groups: let `X` be a connected, quasi-compact and quasi-separated scheme over an algebraically closed field
of characteristic `0`. Then every constant sheaf of finite groups on `X` is cohomologically proper in dimension `≤ 1`. (In SGA the field is any field of
characteristic `p`, `X` is any quasi-compact and quasi-separated scheme, the sheaf is any sheaf of ind-`p'`-groups, and the schemes of finite type over the field can
be strongly desingularized. Resolution of singularities is not used here.) -/
theorem isCohomologicallyProperLEOneGroup_of_charZero (C : Type u) [Group C] [Finite C] :
    IsCohomologicallyProperLEOneGroup (𝟙 (Spec (.of k))) sX (isSheaf_locConstGroup X C) :=
  isCohomologicallyProperLEOneGroup_of_finiteEtaleSpecializes _ (finiteEtaleSpecializes_of_charZero sX) C

end CharZero

end SGA.SGA1.ExposeXIII
