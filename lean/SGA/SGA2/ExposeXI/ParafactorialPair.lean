/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA2.ExposeXI.ParafactorialDepth
import SGA.SGA2.ExposeXI.FormalPicardComparison
import SGA.SGA2.ExposeX.PurePairLocal
import StacksFrontier.AlgebraicGeometry.ModuleLimits.InvertibleUnconditional
import StacksFrontier.AlgebraicGeometry.LocalCohomology.PushforwardCoherence.RestrictPushforward
import StacksFrontier.AlgebraicGeometry.InvertibleLocal.Basic

/-!
# SGA 2, Exposé XI, 3.3: extending invertible modules across parafactorial points

Let `X` be locally noetherian, `O ⊆ X` open and `L` an invertible module on `O`. If the local ring
of `X` at every point off `O` has depth `≥ 2` and a punctured spectrum with trivial Picard group
(i.e. is parafactorial, XI.3.5), then the direct image of `L` on `X` is invertible
(`isInvertibleModule_pushforward_ι`). Proof: let `M` be the direct image and `T` the open set of
points near which `M` is trivial. If `T ≠ X`, some `z ∉ T` has all its proper generizations in `T`;
`M` is trivial on the punctured spectrum of `𝒪_{X,z}`, hence on `T ∩ N` for a neighbourhood `N` of
`z` (limit argument, [Stacks, Tag 01ZR]: `exists_restrict_iso_unit_near`), and then on `N`, as
`𝒪_N → (T ∩ N ⟶ N)_* 𝒪` is an isomorphism (depth `≥ 2`). So `z ∈ T`, a contradiction.

* `isParafactorialPair_of_forall_isParafactorial`: XI.3.3, "⇐".
-/

universe u

open CategoryTheory Limits AlgebraicGeometry IsLocalRing Opposite TopologicalSpace

namespace SGA.SGA2.ExposeXI

open Stacks.AlgebraicGeometry.ModuleLimits (exists_iso_pullback_of_isLimit)

/-! ### A point without proper generizations in a closed set -/

/-- A nonempty closed subset `C` of a sober space has a point with no proper generization in `C`:
the generic point of an irreducible component. -/
theorem exists_mem_forall_specializes_eq {α : Type*} [TopologicalSpace α] [QuasiSober α]
    [T0Space α] {C : Set α} (hC : IsClosed C) (hne : C.Nonempty) :
    ∃ z ∈ C, ∀ y ∈ C, y ⤳ z → y = z := by
  obtain ⟨x, hx⟩ := hne
  let K : Set C := irreducibleComponent ⟨x, hx⟩
  have hKirr : IsIrreducible (Subtype.val '' K) :=
    isIrreducible_irreducibleComponent.image _ continuous_subtype_val.continuousOn
  have hKcl : IsClosed (Subtype.val '' K) :=
    hC.isClosedEmbedding_subtypeVal.isClosedMap _ isClosed_irreducibleComponent
  obtain ⟨z, hz⟩ := QuasiSober.sober hKirr hKcl
  have hzK : z ∈ Subtype.val '' K := hz.mem
  obtain ⟨⟨z', hz'C⟩, hz'K, rfl⟩ := hzK
  refine ⟨z', hz'C, fun y hy hyz ↦ ?_⟩
  have hsub : K ⊆ closure {(⟨y, hy⟩ : C)} := fun c hc ↦ by
    rw [← specializes_iff_mem_closure]
    refine (Topology.IsInducing.subtypeVal.specializes_iff).1 (hyz.trans ?_)
    rw [specializes_iff_mem_closure, hz.def]
    exact ⟨c, hc, rfl⟩
  have heq : closure {(⟨y, hy⟩ : C)} = K :=
    eq_irreducibleComponent isIrreducible_singleton.closure.isPreirreducible hsub
  have hyK : (⟨y, hy⟩ : C) ∈ K := heq ▸ subset_closure rfl
  have hzy : z' ⤳ y := by
    rw [specializes_iff_mem_closure, hz.def]
    exact ⟨_, hyK, rfl⟩
  exact (hyz.antisymm hzy).eq

/-! ### Spreading out a trivialization -/

section Spread

variable {X : Scheme.{u}}

/-- An open of an affine open of a locally noetherian scheme is quasi-compact. -/
private lemma compactSpace_opens_of_isAffineOpen [IsLocallyNoetherian X] (W : X.Opens)
    (hW : IsAffineOpen W) (V : W.toScheme.Opens) : CompactSpace V.toScheme := by
  have : IsAffine W.toScheme := hW
  exact QuasiCompact.compactSpace_of_compactSpace V.ι

/-- Let `L` be an invertible module on an open `T` of a locally noetherian scheme `X` and `z ∉ T` a
point all of whose proper generizations lie in `T` (so that the inverse image of `T` in
`Spec 𝒪_{X,z}` is the punctured spectrum `P`). If `Pic(P) = 0`, then `L` is trivial on `T ∩ N` for
some open neighbourhood `N` of `z`. -/
theorem exists_restrict_iso_unit_near [IsLocallyNoetherian X] {T : X.Opens} {z : X}
    (hP : X.fromSpecStalk z ⁻¹ᵁ T = Stacks.puncturedSpectrum (X.presheaf.stalk z))
    (hpic : Subsingleton (Stacks.puncturedSpectrum (X.presheaf.stalk z)).toScheme.picardGroup)
    (L : T.toScheme.Modules) [Stacks.Ample.IsInvertibleModule T L] :
    ∃ N : X.Opens, z ∈ N ∧
      Nonempty (L.restrict (T.ι ⁻¹ᵁ N).ι ≅ (T.ι ⁻¹ᵁ N).toScheme.unitModule) := by
  let D := affineOpenNhdsDiagram X z
  let c := specStalkCone X z
  have hc : IsLimit c := isLimitSpecStalkCone X z
  let N₀ : AffineOpenNhds X z := Classical.arbitrary _
  let V₀ : (D.obj N₀).Opens := Scheme.Opens.ι (X := X) N₀.obj.1 ⁻¹ᵁ T
  let P := c.π.app N₀ ⁻¹ᵁ V₀
  have hPT : P = X.fromSpecStalk z ⁻¹ᵁ T := specStalkCone_π_preimage X z N₀ T
  have hPpic : Subsingleton P.toScheme.picardGroup :=
    subsingleton_picardGroup_of_eq (hPT.trans hP).symm hpic
  -- the diagram of the `W ∩ T`, `W ⊆ N₀` an affine open neighbourhood of `z`
  let D₂ := opensDiagram D N₀ V₀
  let c₂ := opensCone D c N₀ V₀
  have hc₂ : IsLimit c₂ := isLimitOpensCone D c hc N₀ V₀
  have : ∀ {k k' : Over N₀} (u : k ⟶ k'), IsAffineHom (D₂.map u) := fun u ↦
    inferInstanceAs (IsAffineHom ((opensDiagram D N₀ V₀).map u))
  have : ∀ k : Over N₀, CompactSpace (D₂.obj k) := fun k ↦
    compactSpace_opens_of_isAffineOpen k.left.obj.1 k.left.property (D.map k.hom ⁻¹ᵁ V₀)
  have hln : ∀ k : Over N₀, IsLocallyNoetherian (D.obj k.left) := fun k ↦
    inferInstanceAs (IsLocallyNoetherian (Scheme.Opens.toScheme (X := X) k.left.obj.1))
  have : ∀ k : Over N₀, QuasiSeparatedSpace (D₂.obj k) := fun k ↦ by
    have := hln k
    exact inferInstanceAs (QuasiSeparatedSpace (D.map k.hom ⁻¹ᵁ V₀).toScheme)
  let ι₂ := opensDiagramι D N₀ V₀
  have hD : ∀ {k k' : AffineOpenNhds X z} (f : k ⟶ k'),
      D.map f ≫ Scheme.Opens.ι (X := X) k'.obj.1 = Scheme.Opens.ι (X := X) k.obj.1 := by
    intro k k' f
    rw [affineOpenNhdsDiagram_map]
    exact Scheme.homOfLE_ι _ _
  let ρ : ∀ k : Over N₀, D₂.obj k ⟶ T.toScheme := fun k ↦
    (Scheme.Opens.ι (X := X) k.left.obj.1).resLE T (D.map k.hom ⁻¹ᵁ V₀)
      ((Scheme.Hom.comp_preimage (D.map k.hom) _ T).symm.trans
        (congrArg (fun f ↦ f ⁻¹ᵁ T) (hD k.hom))).le
  have hρ : ∀ k, ρ k ≫ T.ι = ι₂.app k ≫ Scheme.Opens.ι (X := X) k.left.obj.1 := fun k ↦
    Scheme.Hom.resLE_comp_ι _ _
  have hm : ∀ {k k' : Over N₀} (v : k ⟶ k'), D₂.map v ≫ ρ k' = ρ k := fun {k k'} v ↦ by
    apply (cancel_mono T.ι).1
    exact ((Category.assoc _ _ _).trans ((congrArg (D₂.map v ≫ ·) (hρ k')).trans
      (Category.assoc _ _ _).symm)).trans
      (((congrArg (· ≫ _) (ι₂.naturality v)).trans (Category.assoc _ _ _)).trans
        ((congrArg (ι₂.app k ≫ ·) (hD v.left)).trans (hρ k).symm))
  -- `L` is trivial on the punctured spectrum, hence on some `W ∩ T`
  let k₀ : Over N₀ := Over.mk (𝟙 N₀)
  let A : (D₂.obj k₀).Modules := (Scheme.Modules.pullback (ρ k₀)).obj L
  have hA : Stacks.Ample.IsInvertibleModule (D₂.obj k₀) A := isInvertibleModule_pullback _ _
  let π₀ : c₂.pt ⟶ D₂.obj k₀ := c₂.π.app k₀
  have hAP : Stacks.Ample.IsInvertibleModule c₂.pt ((Scheme.Modules.pullback π₀).obj A) :=
    isInvertibleModule_pullback _ _
  have hPpic' : Subsingleton c₂.pt.picardGroup := hPpic
  obtain ⟨t⟩ := nonempty_iso_unitModule_of_subsingleton ((Scheme.Modules.pullback π₀).obj A)
  have hfp : ∀ (B : (D₂.obj k₀).Modules) (_ : Stacks.Ample.IsInvertibleModule (D₂.obj k₀) B),
      B.IsFinitePresentation := fun B hB ↦
    Stacks.SheafOfModules.isFinitePresentation_of_isInvertible_ringedSpace _ B
      ((Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ B).2 hB)
  obtain ⟨k, v, ⟨a⟩⟩ := exists_iso_pullback_of_isLimit D₂ c₂ hc₂ k₀ A (D₂.obj k₀).unitModule
    (hfp _ hA) (hfp _ (Stacks.Ample.isInvertibleModule_unit (D₂.obj k₀)))
    ⟨t ≪≫ (Scheme.Modules.pullbackUnitIso π₀).symm⟩
  let N : X.Opens := k.left.obj.1
  refine ⟨N, k.left.obj.2, ?_⟩
  -- `T ∩ N ⟶ T` factors through the stage `k`
  let j : D₂.obj k ⟶ X := ι₂.app k ≫ N.ι
  have hrange : Set.range ((T.ι ⁻¹ᵁ N).ι ≫ T.ι) ⊆ Set.range j := by
    rintro _ ⟨y, rfl⟩
    have hy : T.ι y.1 ∈ N := y.2
    have hyT : T.ι y.1 ∈ T := y.1.2
    have hy' : (⟨T.ι y.1, hy⟩ : N.toScheme) ∈ D.map k.hom ⁻¹ᵁ V₀ := by
      change (D.map k.hom ≫ Scheme.Opens.ι (X := X) N₀.obj.1) ⟨T.ι y.1, hy⟩ ∈ T
      rw [hD]
      exact hyT
    exact ⟨⟨⟨T.ι y.1, hy⟩, hy'⟩, rfl⟩
  let V₁ : N.toScheme.Opens := D.map k.hom ⁻¹ᵁ V₀
  have hopen : IsOpenImmersion j := inferInstanceAs (IsOpenImmersion (V₁.ι ≫ N.ι))
  let w : (T.ι ⁻¹ᵁ N).toScheme ⟶ D₂.obj k :=
    IsOpenImmersion.lift j ((T.ι ⁻¹ᵁ N).ι ≫ T.ι) hrange
  have hwj : w ≫ j = (T.ι ⁻¹ᵁ N).ι ≫ T.ι := IsOpenImmersion.lift_fac _ _ _
  have hw : w ≫ ρ k = (T.ι ⁻¹ᵁ N).ι := by
    rw [← cancel_mono T.ι, Category.assoc, hρ]
    exact hwj
  have hfac : (w ≫ D₂.map v) ≫ ρ k₀ = (T.ι ⁻¹ᵁ N).ι := by
    rw [Category.assoc, hm, hw]
  exact ⟨(Scheme.Modules.restrictFunctorIsoPullback (T.ι ⁻¹ᵁ N).ι).app L ≪≫
    (Scheme.Modules.pullbackCongr hfac.symm).app L ≪≫
    ((Scheme.Modules.pullbackComp (w ≫ D₂.map v) (ρ k₀)).symm.app L) ≪≫
    ((Scheme.Modules.pullbackComp w (D₂.map v)).symm.app A) ≪≫
    (Scheme.Modules.pullback w).mapIso (a ≪≫ Scheme.Modules.pullbackUnitIso (D₂.map v)) ≪≫
    Scheme.Modules.pullbackUnitIso w⟩

end Spread

/-! ### The extension theorem -/

section Extension

variable {X : Scheme.{u}}

private lemma bijective_presheaf_map_congr' {V W V' W' : X.Opens} (i : W ⟶ V) (i' : W' ⟶ V')
    (hV : V = V') (hW : W = W') (hb : Function.Bijective (X.presheaf.map i.op)) :
    Function.Bijective (X.presheaf.map i'.op) := by
  subst hV hW
  rwa [Subsingleton.elim i' i]

/-- If `Γ(S, 𝒪_X) → Γ(S ∩ T, 𝒪_X)` is bijective for every open `S`, then `𝒪_N → j_* 𝒪_{T ∩ N}` is an
isomorphism, `j : T ∩ N ⟶ N`, for every open `N`. -/
theorem isIso_c_morphismRestrict {T : X.Opens}
    (hT : ∀ S : X.Opens, Function.Bijective (X.presheaf.map (homOfLE (inf_le_left : S ⊓ T ≤ S)).op))
    (N : X.Opens) : IsIso (T.ι ∣_ N).c := by
  have happ : ∀ S : N.toScheme.Opens, IsIso ((T.ι ∣_ N).app S) := by
    intro S
    rw [morphismRestrict_app]
    have h1 : IsIso (T.ι.app (N.ι ''ᵁ S)) := by
      rw [Scheme.Opens.ι_app]
      refine (ConcreteCategory.isIso_iff_bijective _).2 ?_
      refine bijective_presheaf_map_congr' _ _ rfl ?_ (hT (N.ι ''ᵁ S))
      rw [Scheme.Hom.image_preimage_eq_opensRange_inf, Scheme.Opens.opensRange_ι, inf_comm]
    exact IsIso.comp_isIso' h1 (Functor.map_isIso _ _)
  have : ∀ S : N.toScheme.Opensᵒᵖ, IsIso ((T.ι ∣_ N).c.app S) := fun S ↦ happ S.unop
  exact NatIso.isIso_of_isIso_app _

/-- If `𝒪_Y → b_* 𝒪_X` is an isomorphism, `b_* 𝒪_X ≅ 𝒪_Y` as modules. -/
theorem nonempty_pushforward_unitModule_iso {A B : Scheme.{u}} (b : A ⟶ B) [IsIso b.c] :
    Nonempty ((Scheme.Modules.pushforward b).obj A.unitModule ≅ B.unitModule) := by
  have : Stacks.Ample.IsInvertibleModule B B.unitModule := Stacks.Ample.isInvertibleModule_unit B
  have h : IsIso ((Scheme.Modules.pullbackPushforwardAdjunction b).unit.app B.unitModule) :=
    Scheme.Modules.isIso_unit_app_of_isIso_c b B.unitModule
  exact ⟨((Scheme.Modules.pushforward b).mapIso (Scheme.Modules.pullbackUnitIso b)).symm ≪≫
    (asIso ((Scheme.Modules.pullbackPushforwardAdjunction b).unit.app B.unitModule)).symm⟩

/-- A direct image `M = O.ι_* L` is the direct image of its restriction to any open `T ⊇ O`. -/
theorem isIso_restrictAdjunction_unit_pushforward {O T : X.Opens} (hOT : O ≤ T)
    (L : O.toScheme.Modules) :
    IsIso ((Scheme.Modules.restrictAdjunction T.ι).unit.app
      ((Scheme.Modules.pushforward O.ι).obj L)) := by
  let M := (Scheme.Modules.pushforward O.ι).obj L
  have h : ∀ S : (Opens X)ᵒᵖ, IsIso (((Scheme.Modules.toPresheaf X).map
      ((Scheme.Modules.restrictAdjunction T.ι).unit.app M)).app S) := by
    intro S
    rw [Scheme.Modules.toPresheaf_map, Scheme.Modules.mapPresheaf_app,
      Scheme.Modules.restrictAdjunction_unit_app_app]
    have key : ∀ (S S' : X.Opens) (i : S' ⟶ S), O ⊓ S ≤ S' → IsIso (M.presheaf.map i.op) := by
      intro S S' i hle
      have he : O.ι ⁻¹ᵁ S' = O.ι ⁻¹ᵁ S :=
        le_antisymm (fun y hy ↦ leOfHom i hy) fun y hy ↦ hle ⟨y.2, hy⟩
      have : IsIso ((Opens.map O.ι.base).map i) := by
        have e : (Opens.map O.ι.base).map i = eqToHom he := Subsingleton.elim _ _
        rw [e]
        infer_instance
      exact inferInstanceAs (IsIso (L.presheaf.map ((Opens.map O.ι.base).map i).op))
    refine key _ _ _ ?_
    rw [Scheme.Hom.image_preimage_eq_opensRange_inf, Scheme.Opens.opensRange_ι]
    exact inf_le_inf_right _ hOT
  have : IsIso ((Scheme.Modules.toPresheaf X).map
      ((Scheme.Modules.restrictAdjunction T.ι).unit.app M)) := NatIso.isIso_of_isIso_app _
  exact isIso_of_reflects_iso _ (Scheme.Modules.toPresheaf X)

/-- If `M = O.ι_* L` is trivial on `T ∩ N`, `T ⊇ O` open with `𝒪_X ≅ (T ⟶ X)_* 𝒪_T`, it is trivial
on `N`. -/
theorem nonempty_restrict_iso_unit {O T : X.Opens} (hOT : O ≤ T)
    (hT : ∀ S : X.Opens, Function.Bijective (X.presheaf.map (homOfLE (inf_le_left : S ⊓ T ≤ S)).op))
    (L : O.toScheme.Modules) (N : X.Opens)
    (e : (((Scheme.Modules.pushforward O.ι).obj L).restrict T.ι).restrict (T.ι ⁻¹ᵁ N).ι ≅
      (T.ι ⁻¹ᵁ N).toScheme.unitModule) :
    Nonempty (((Scheme.Modules.pushforward O.ι).obj L).restrict N.ι ≅ N.toScheme.unitModule) := by
  let M := (Scheme.Modules.pushforward O.ι).obj L
  have hM := isIso_restrictAdjunction_unit_pushforward hOT L
  have hc := isIso_c_morphismRestrict hT N
  obtain ⟨u⟩ := nonempty_pushforward_unitModule_iso (T.ι ∣_ N)
  exact ⟨(Scheme.Modules.restrictFunctor N.ι).mapIso
      (asIso ((Scheme.Modules.restrictAdjunction T.ι).unit.app M)) ≪≫
    ((Stacks.LocalCohomology.schemePushforwardRestrictIso T.ι N).app (M.restrict T.ι)).symm ≪≫
    (Scheme.Modules.pushforward (T.ι ∣_ N)).mapIso e ≪≫ u⟩

/-- A module which is invertible near every point is invertible. -/
theorem isInvertibleModule_of_forall_exists (M : X.Modules)
    (h : ∀ x : X, ∃ N : X.Opens, x ∈ N ∧ Stacks.Ample.IsInvertibleModule N (M.restrict N.ι)) :
    Stacks.Ample.IsInvertibleModule X M := by
  choose N hN hinv using h
  refine (Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ M).1 ?_
  refine (Stacks.Modules.isInvertible_iff_forall_isInvertible_restrict M N
    (IsOpenCover.mk (eq_top_iff.mpr fun x _ ↦ Opens.mem_iSup.mpr ⟨x, hN x⟩))).2 fun x ↦ ?_
  exact (Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ _).2 (hinv x)

/-- If the restriction of `M` to `N` is invertible, so is its restriction to `T ∩ N`. -/
theorem isInvertibleModule_restrict_restrict (M : X.Modules) (T N : X.Opens)
    (hN : Stacks.Ample.IsInvertibleModule N (M.restrict N.ι)) :
    Stacks.Ample.IsInvertibleModule (T.ι ⁻¹ᵁ N).toScheme
      ((M.restrict T.ι).restrict (T.ι ⁻¹ᵁ N).ι) := by
  have h1 : Stacks.Ample.IsInvertibleModule (T.ι ⁻¹ᵁ N).toScheme
      ((Scheme.Modules.pullback (T.ι ∣_ N)).obj (M.restrict N.ι)) := isInvertibleModule_pullback _ _
  have hfac : (T.ι ∣_ N) ≫ N.ι = (T.ι ⁻¹ᵁ N).ι ≫ T.ι := morphismRestrict_ι T.ι N
  exact @isInvertibleModule_of_iso _ _ _ ((Scheme.Modules.pullback (T.ι ∣_ N)).mapIso
      ((Scheme.Modules.restrictFunctorIsoPullback N.ι).app M) ≪≫
    (Scheme.Modules.pullbackComp (T.ι ∣_ N) N.ι).app M ≪≫
    (Scheme.Modules.pullbackCongr hfac).app M ≪≫
    (Scheme.Modules.pullbackComp (T.ι ⁻¹ᵁ N).ι T.ι).symm.app M ≪≫
    (Scheme.Modules.pullback (T.ι ⁻¹ᵁ N).ι).mapIso
      ((Scheme.Modules.restrictFunctorIsoPullback T.ι).symm.app M) ≪≫
    ((Scheme.Modules.restrictFunctorIsoPullback (T.ι ⁻¹ᵁ N).ι).symm.app (M.restrict T.ι))) h1

/-- **Extension of invertible modules across parafactorial points**: let `X` be locally noetherian
and `O` an open such that at every `x ∉ O` the local ring `𝒪_{X,x}` has depth `≥ 2` and a punctured
spectrum with trivial Picard group. Then the direct image on `X` of an invertible module on `O` is
invertible. -/
theorem isInvertibleModule_pushforward_ι [IsLocallyNoetherian X] (O : X.Opens)
    (hdepth : ∀ x : X, x ∉ O →
      2 ≤ Module.depth (X.presheaf.stalk x) (maximalIdeal (X.presheaf.stalk x))
        (X.presheaf.stalk x))
    (hpic : ∀ x : X, x ∉ O →
      Subsingleton (Stacks.puncturedSpectrum (X.presheaf.stalk x)).toScheme.picardGroup)
    (L : O.toScheme.Modules) [hL : Stacks.Ample.IsInvertibleModule O L] :
    Stacks.Ample.IsInvertibleModule X ((Scheme.Modules.pushforward O.ι).obj L) := by
  let M := (Scheme.Modules.pushforward O.ι).obj L
  -- the open set of points near which `M` is invertible
  let T : X.Opens := ⟨{x | ∃ N : X.Opens, x ∈ N ∧
    Stacks.Ample.IsInvertibleModule N (M.restrict N.ι)}, by
      rw [isOpen_iff_forall_mem_open]
      rintro x ⟨N, hx, hN⟩
      exact ⟨N, fun y hy ↦ ⟨N, hy, hN⟩, N.2, hx⟩⟩
  have hMO : M.restrict O.ι ≅ L :=
    (asIso (Scheme.Modules.restrictAdjunction O.ι).counit).app L
  have hOT : O ≤ T := fun x hx ↦ ⟨O, hx, isInvertibleModule_of_iso hMO.symm⟩
  suffices hT : T = ⊤ from
    isInvertibleModule_of_forall_exists M fun x ↦ (hT ▸ Opens.mem_top x : x ∈ T)
  have hMT : Stacks.Ample.IsInvertibleModule T (M.restrict T.ι) := by
    refine isInvertibleModule_of_forall_exists _ fun y ↦ ?_
    obtain ⟨N, hy, hN⟩ := y.2
    exact ⟨T.ι ⁻¹ᵁ N, hy, isInvertibleModule_restrict_restrict M T N hN⟩
  have hTb := SGA.SGA2.ExposeX.bijective_of_two_le_depth_stalk T fun x hx ↦
    hdepth x fun hxO ↦ hx (hOT hxO)
  by_contra hne
  obtain ⟨z, hzT, hz⟩ := exists_mem_forall_specializes_eq (C := (T : Set X)ᶜ) T.2.isClosed_compl (by
    rw [Set.nonempty_compl]
    exact fun h ↦ hne (SetLike.coe_injective h))
  have hP := SGA.SGA2.ExposeX.fromSpecStalk_preimage_eq_puncturedSpectrum (O := T) hzT
    fun y hy hyz ↦ hz y hy hyz
  obtain ⟨N, hzN, ⟨e⟩⟩ := exists_restrict_iso_unit_near hP (hpic z fun h ↦ hzT (hOT h))
    (M.restrict T.ι)
  obtain ⟨u⟩ := nonempty_restrict_iso_unit hOT hTb L N e
  have hunit : Stacks.Ample.IsInvertibleModule N N.toScheme.unitModule :=
    Stacks.Ample.isInvertibleModule_unit N.toScheme
  exact hzT ⟨N, hzN, isInvertibleModule_of_iso u.symm⟩

/-- The direct image on `X` of a module on an open `O` restricts to it. -/
noncomputable def pullbackPushforwardιIso (O : X.Opens) (L : O.toScheme.Modules) :
    (Scheme.Modules.pullback O.ι).obj ((Scheme.Modules.pushforward O.ι).obj L) ≅ L :=
  (Scheme.Modules.restrictFunctorIsoPullback O.ι).symm.app _ ≪≫
    (asIso (Scheme.Modules.restrictAdjunction O.ι).counit).app L

end Extension

/-! ### XI.3.3 -/

section Pair

/-- Parafactoriality of a noetherian local ring is invariant under isomorphisms. -/
theorem IsParafactorial.of_ringEquiv {A B : Type u} [CommRing A] [IsLocalRing A]
    [IsNoetherianRing A] [CommRing B] [IsLocalRing B] [IsNoetherianRing B] (e : A ≃+* B)
    (h : IsParafactorial A) : IsParafactorial B := by
  obtain ⟨hd, hp⟩ := (isParafactorial_iff A).1 h
  refine (isParafactorial_iff B).2 ⟨Module.depth_self_eq_of_ringEquiv e ▸ hd, ?_⟩
  let f : CommRingCat.of A ⟶ CommRingCat.of B := e.toCommRingCatIso.hom
  have hpre : Spec.map f ⁻¹ᵁ Stacks.puncturedSpectrum A = Stacks.puncturedSpectrum B :=
    Stacks.PuncturedSpectrumPicard.preimage_puncturedOpen_specMap f
  refine subsingleton_picardGroup_of_eq hpre ?_
  exact Stacks.PuncturedSpectrumPicard.subsingleton_picard_of_schemeIso
    (asIso (Spec.map f ∣_ Stacks.puncturedSpectrum A)) hp

/-- **SGA 2 XI.3.3, "⇐"**: let `X` be locally noetherian and `Z ⊆ X` closed. If `𝒪_{X,z}` is
parafactorial for every `z ∈ Z`, the pair `(X, Z)` is parafactorial. As stated in SGA. -/
theorem isParafactorialPair_of_forall_isParafactorial {X : Scheme.{u}} [IsLocallyNoetherian X]
    (Z : Closeds X) (h : ∀ z ∈ Z, IsParafactorial (X.presheaf.stalk z)) :
    IsParafactorialPair X Z := by
  have hd : ∀ x : X, x ∉ Z.compl →
      2 ≤ Module.depth (X.presheaf.stalk x) (maximalIdeal (X.presheaf.stalk x))
        (X.presheaf.stalk x) := fun x hx ↦ (h x (not_not.mp hx)).two_le_depth
  have hb := SGA.SGA2.ExposeX.bijective_of_two_le_depth_stalk Z.compl hd
  intro V
  refine ⟨fun L M _ _ ↦ bijective_pullback_map_of_forall_isIso
    (fun S ↦ (ConcreteCategory.isIso_iff_bijective _).2 (hb S)) V L M, fun N _ ↦ ?_⟩
  -- extend `N` from the open `O = V ∖ Z` of `V`
  let O : V.toScheme.Opens := V.ι ⁻¹ᵁ Z.compl
  have hpara : ∀ v : V.toScheme, v ∉ O → IsParafactorial (V.toScheme.presheaf.stalk v) :=
    fun v hv ↦ (h (V.ι v) (not_not.mp hv)).of_ringEquiv
      (V.stalkIso v).symm.commRingCatIsoToRingEquiv
  have hrange : Set.range (X.homOfLE (inf_le_left : V ⊓ Z.compl ≤ V)) = Set.range O.ι := by
    ext y
    constructor
    · rintro ⟨w, rfl⟩
      exact ⟨⟨X.homOfLE (inf_le_left : V ⊓ Z.compl ≤ V) w, by
        change V.ι (X.homOfLE (inf_le_left : V ⊓ Z.compl ≤ V) w) ∈ Z.compl
        rw [← Scheme.Hom.comp_apply, Scheme.homOfLE_ι]
        exact w.2.2⟩, rfl⟩
    · rintro ⟨w, rfl⟩
      refine ⟨⟨V.ι w.1, w.1.2, w.2⟩, ?_⟩
      apply V.ι.isOpenEmbedding.injective
      change (X.homOfLE (inf_le_left : V ⊓ Z.compl ≤ V) ≫ V.ι) _ = _
      rw [Scheme.homOfLE_ι]
      rfl
  let e := IsOpenImmersion.isoOfRangeEq (X.homOfLE (inf_le_left : V ⊓ Z.compl ≤ V)) O.ι hrange
  have he : e.hom ≫ O.ι = X.homOfLE (inf_le_left : V ⊓ Z.compl ≤ V) :=
    IsOpenImmersion.isoOfRangeEq_hom_fac _ _ _
  let L : O.toScheme.Modules := (Scheme.Modules.pullback e.inv).obj N
  refine ⟨(Scheme.Modules.pushforward O.ι).obj L, isInvertibleModule_pushforward_ι O
    (fun v hv ↦ (hpara v hv).two_le_depth) (fun v hv ↦ (hpara v hv).subsingleton_picardGroup) L,
    ⟨(Scheme.Modules.pullbackCongr he.symm).app _ ≪≫
      (Scheme.Modules.pullbackComp e.hom O.ι).symm.app _ ≪≫
      (Scheme.Modules.pullback e.hom).mapIso (pullbackPushforwardιIso O L) ≪≫
      (Scheme.Modules.pullbackComp e.hom e.inv).app N ≪≫
      (Scheme.Modules.pullbackCongr e.hom_inv_id).app N ≪≫
      (Scheme.Modules.pullbackId _).app N⟩⟩

end Pair

end SGA.SGA2.ExposeXI
