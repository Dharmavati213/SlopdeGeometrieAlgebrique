/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA2.ExposeXI.ParafactorialDepth
import SGA.SGA2.ExposeXI.FormalPicard
import StacksFrontier.AlgebraicGeometry.Cohomology.Coherent.CohenMacaulayRegular

/-!
# SGA 2, X.3.5 with condition (i) on locally free modules

`hartogsStatement` is X.3.5 as SGA states it: for a locally noetherian scheme `X` and an open `U`,
restriction of locally free coherent modules from `V` to `V ∩ U` is fully faithful for every open
`V`, if and only if `𝒪_X ≅ i_* 𝒪_U`, if and only if `depth 𝒪_{X,z} ≥ 2` for every `z ∉ U`.

(iii) ⇒ (i): a locally free module `G` has depth `≥ 2` at these points, so `G ≅ j_* j^* G`
([Stacks, Tag 0E9I]) and `Hom(F, G) = Hom(F, j_* j^* G) = Hom(j^* F, j^* G)`.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry IsLocalRing Opposite TopologicalSpace

namespace SGA.SGA2.ExposeX

/-- Two isomorphic functors are bijective on the same sets of morphisms. -/
theorem bijective_map_of_natIso {C D : Type*} [Category C] [Category D] {F G : C ⥤ D} (α : F ≅ G)
    {X Y : C} (h : Function.Bijective (fun φ : X ⟶ Y ↦ F.map φ)) :
    Function.Bijective (fun φ : X ⟶ Y ↦ G.map φ) := by
  have he : (fun φ : X ⟶ Y ↦ G.map φ) =
      (Iso.homCongr (α.app X) (α.app Y)) ∘ fun φ : X ⟶ Y ↦ F.map φ := by
    funext φ
    simp [Iso.homCongr]
  rw [he]
  exact (Equiv.bijective _).comp h

/-- If `G → b_* b^* G` is an isomorphism then `Hom(F, G) → Hom(b^* F, b^* G)` is bijective for
every `F`. -/
theorem bijective_pullback_map_of_isIso_unit {X Y : Scheme.{u}} (b : X ⟶ Y) (F G : Y.Modules)
    [IsIso ((Scheme.Modules.pullbackPushforwardAdjunction b).unit.app G)] :
    Function.Bijective (fun φ : F ⟶ G ↦ (Scheme.Modules.pullback b).map φ) := by
  let adj := Scheme.Modules.pullbackPushforwardAdjunction b
  have h : (adj.homEquiv F _) ∘ (fun φ : F ⟶ G ↦ (Scheme.Modules.pullback b).map φ) =
      fun φ ↦ φ ≫ adj.unit.app G := by
    funext φ
    simp only [Function.comp_apply, Adjunction.homEquiv_unit]
    exact (adj.unit.naturality φ).symm
  refine ((adj.homEquiv F _).bijective.of_comp_iff' _).1 ?_
  rw [h]
  exact ⟨fun φ ψ h ↦ (cancel_mono _).1 h, fun ψ ↦ ⟨ψ ≫ inv (adj.unit.app G), by simp [adj]⟩⟩

/-- A finite locally free module has at least the depth of the local ring at every point. -/
theorem depth_stalk_le_of_isFiniteLocallyFree {X : Scheme.{u}} [IsLocallyNoetherian X]
    (E : X.Modules) (hE : AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFree.{u, u, u} E)
    (x : X) :
    Module.depth (X.presheaf.stalk x) (maximalIdeal (X.presheaf.stalk x)) (X.presheaf.stalk x) ≤
      Module.depth (X.presheaf.stalk x) (maximalIdeal (X.presheaf.stalk x))
        (E.presheaf.stalk x) := by
  have hff := Stacks.StalkFreeBridge.freeAndFinite_stalk_of_isFiniteLocallyFree E x
  have : Module.Free (X.presheaf.stalk x) (E.presheaf.stalk x) := hff.1
  have : Module.Finite (X.presheaf.stalk x) (E.presheaf.stalk x) := hff.2
  exact depth_le_depth_of_free _ _

/-- X.3.5, (iii) ⇒ (i), on the whole scheme: if `depth 𝒪_{X,x} ≥ 2` for every `x ∉ U`, then
`Hom(F, G) → Hom(F|_U, G|_U)` is bijective for every module `F` and every finite locally free
`G`. -/
theorem bijective_pullback_map_of_two_le_depth {X : Scheme.{u}} [IsLocallyNoetherian X]
    (U : X.Opens)
    (h : ∀ x : X, x ∉ U → 2 ≤ Module.depth (X.presheaf.stalk x) (maximalIdeal (X.presheaf.stalk x))
      (X.presheaf.stalk x)) (F G : X.Modules)
    (hG : AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFree.{u, u, u} G) :
    Function.Bijective (fun φ : F ⟶ G ↦ (Scheme.Modules.pullback U.ι).map φ) := by
  have hcoh : SheafOfModules.IsCoherent G :=
    Stacks.AlgebraicGeometry.CoherenceCriteria.isCoherent_of_isFiniteLocallyFree _ G
  have hu : IsIso ((Scheme.Modules.pullbackPushforwardAdjunction U.ι).unit.app G) :=
    isIso_unit_restrict_pushforward_of_depth_ge_two X G U fun x hx ↦
      (h x hx).trans (depth_stalk_le_of_isFiniteLocallyFree G hG x)
  exact bijective_pullback_map_of_isIso_unit U.ι F G

/-- X.3.5, (iii) ⇒ (i): if `depth 𝒪_{X,x} ≥ 2` for every `x ∉ U`, restriction from `V` to `V ∩ U`
is bijective on the morphisms from any module to a finite locally free one, for every open `V`. -/
theorem bijective_pullback_homOfLE_map_of_two_le_depth {X : Scheme.{u}} [IsLocallyNoetherian X]
    (U : X.Opens)
    (h : ∀ x : X, x ∉ U → 2 ≤ Module.depth (X.presheaf.stalk x) (maximalIdeal (X.presheaf.stalk x))
      (X.presheaf.stalk x)) (V : X.Opens) (F G : V.toScheme.Modules)
    (hG : AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFree.{u, u, u} G) :
    Function.Bijective (fun φ : F ⟶ G ↦
      (Scheme.Modules.pullback (X.homOfLE (inf_le_left : V ⊓ U ≤ V))).map φ) := by
  let W : V.toScheme.Opens := V.ι ⁻¹ᵁ U
  let b := X.homOfLE (inf_le_left : V ⊓ U ≤ V)
  have hrange : b.opensRange = W := by
    rw [Scheme.opensRange_homOfLE]
    ext x
    exact ⟨fun hx ↦ hx.2, fun hx ↦ ⟨x.2, hx⟩⟩
  -- `b` is the open immersion of `W` into `V`, up to an isomorphism
  let e : (V ⊓ U).toScheme ≅ W.toScheme := IsOpenImmersion.isoOfRangeEq b W.ι (by
    rw [Scheme.Opens.range_ι, ← hrange]
    rfl)
  have he : b = e.hom ≫ W.ι := (IsOpenImmersion.isoOfRangeEq_hom_fac b W.ι _).symm
  have hdepth : ∀ x : V.toScheme, x ∉ W → 2 ≤ Module.depth (V.toScheme.presheaf.stalk x)
      (maximalIdeal (V.toScheme.presheaf.stalk x)) (V.toScheme.presheaf.stalk x) := by
    intro x hx
    have he := Module.depth_self_eq_of_ringEquiv
      (asIso (V.ι.stalkMap x)).commRingCatIsoToRingEquiv
    exact (h (V.ι x) hx).trans he.le
  have h1 := bijective_pullback_map_of_two_le_depth W hdepth F G hG
  have h2 : Function.Bijective (fun φ : (Scheme.Modules.pullback W.ι).obj F ⟶
      (Scheme.Modules.pullback W.ι).obj G ↦ (Scheme.Modules.pullback e.hom).map φ) :=
    have : IsIso ((Scheme.Modules.pullbackPushforwardAdjunction e.hom).unit.app
      ((Scheme.Modules.pullback W.ι).obj G)) := inferInstance
    bijective_pullback_map_of_isIso_unit e.hom _ _
  refine bijective_map_of_natIso (Scheme.Modules.pullbackComp e.hom W.ι ≪≫
    Scheme.Modules.pullbackCongr he.symm) ?_
  exact h2.comp h1

/-- **SGA 2 X.3.5**: for a locally noetherian scheme `X` and an open `U`, the following are
equivalent: (i) for every open `V`, restriction from the locally free coherent `𝒪_V`-modules to the
locally free coherent `𝒪_{V ∩ U}`-modules is fully faithful; (ii) `𝒪_X → i_* 𝒪_U` is an isomorphism;
(iii) `depth 𝒪_{X,z} ≥ 2` for every `z ∉ U`. As stated in SGA. -/
theorem hartogsStatement : HartogsStatement.{u} := by
  intro X _ U
  tfae_have 1 → 2 := fun h V ↦
    SGA.SGA2.ExposeXI.bijective_presheaf_map_of_bijective_pullback_map U V
      (have : Stacks.Ample.IsInvertibleModule V.toScheme V.toScheme.unitModule :=
        Stacks.Ample.isInvertibleModule_unit V.toScheme
      h V _ _ (SGA.SGA2.ExposeXI.isFiniteLocallyFree_of_isInvertibleModule _)
        (SGA.SGA2.ExposeXI.isFiniteLocallyFree_of_isInvertibleModule _))
  tfae_have 2 ↔ 3 := forall_bijective_iff_forall_two_le_depth U
  tfae_have 3 → 1 := fun h V F G _ hG ↦ bijective_pullback_homOfLE_map_of_two_le_depth U h V F G hG
  tfae_finish

end SGA.SGA2.ExposeX
