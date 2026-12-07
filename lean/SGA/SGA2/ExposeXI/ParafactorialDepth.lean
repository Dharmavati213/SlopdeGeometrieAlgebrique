/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA2.ExposeXI.Parafactorial
import SGA.SGA2.ExposeX.PureDescent
import SGA.SGA2.ExposeX.PuncturedSpectrumDepth

/-!
# SGA 2, Exposé XI, 3.4, 3.5 and 3.7 in full

`SGA.SGA2.ExposeXI.Parafactorial` proves XI.3.4 (ii) ⇒ (i), XI.3.5 except "parafactorial ⇒
depth `≥ 2`", and XI.3.7 with depth `≥ 2` assumed. The missing point is XI.3.4 (i) ⇒ (ii): full
faithfulness of `𝐏(V) → 𝐏(V ∩ U)` on the pair `(𝒪_V, 𝒪_V)` says that `Γ(V, 𝒪) → Γ(V ∩ U, 𝒪)` is
bijective (`bijective_appTop_of_bijective_pullback_map`); the equivalence of XI.3.4 (ii) and (iii)
is X.3.5 (ii) ⇔ (iii) (`SGA.SGA2.ExposeX.forall_bijective_iff_forall_two_le_depth`).

* `invertibleHartogsStatement`: XI.3.4;
* `IsParafactorialPair.two_le_depth_stalk`, `IsParafactorial.two_le_depth`: a pair `(X, Z)` (a
  local ring) which is parafactorial has depth `≥ 2` at the points of `Z`;
* `parafactorialLocalStatement`, `isParafactorial_iff`: XI.3.5;
* `isParafactorial_of_adicCompletion`: XI.3.7, with no depth hypothesis.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry IsLocalRing Opposite TopologicalSpace

namespace SGA.SGA2.ExposeXI

/-- If `Hom(𝒪_Y, 𝒪_Y) → Hom(b^* 𝒪_Y, b^* 𝒪_Y)` is bijective, so is `Γ(Y, 𝒪_Y) → Γ(X, 𝒪_X)`: a
homomorphism `𝒪_Y → N` is a section of `N` over `Y`, and `Hom(b^* 𝒪_Y, b^* 𝒪_Y)` is
`Hom(𝒪_Y, b_* 𝒪_X) = Γ(X, 𝒪_X)`. -/
theorem bijective_appTop_of_bijective_pullback_map {X Y : Scheme.{u}} (b : X ⟶ Y)
    (h : Function.Bijective
      (fun φ : Y.unitModule ⟶ Y.unitModule ↦ (Scheme.Modules.pullback b).map φ)) :
    Function.Bijective b.appTop := by
  open Stacks.AlgebraicGeometry.AffineBaseChange in
  let adj := Scheme.Modules.pullbackPushforwardAdjunction b
  let e : (Scheme.Modules.pullback b).obj Y.unitModule ≅ X.unitModule := pullbackUnitIso b
  let w : Y.unitModule ⟶ (Scheme.Modules.pushforward b).obj X.unitModule := structureUnitHom b
  have hw : adj.unit.app Y.unitModule ≫ (Scheme.Modules.pushforward b).map e.hom = w :=
    unit_comp_map_pullbackUnitIso b
  -- `φ ↦ φ ≫ w` is bijective on `Hom(𝒪_Y, 𝒪_Y)`
  have h1 : Function.Bijective (fun φ : Y.unitModule ⟶ Y.unitModule ↦ φ ≫ w) := by
    have h2 : (fun φ : Y.unitModule ⟶ Y.unitModule ↦ φ ≫ w) =
        (adj.homEquiv _ _) ∘ (fun ψ : (Scheme.Modules.pullback b).obj Y.unitModule ⟶
          (Scheme.Modules.pullback b).obj Y.unitModule ↦ ψ ≫ e.hom) ∘
          fun φ : Y.unitModule ⟶ Y.unitModule ↦ (Scheme.Modules.pullback b).map φ := by
      funext φ
      simp only [Function.comp_apply, Adjunction.homEquiv_unit, Functor.map_comp, ← hw]
      rw [← Category.assoc, ← Category.assoc]
      exact congrArg (· ≫ (Scheme.Modules.pushforward b).map e.hom) (adj.unit.naturality φ)
    rw [h2]
    refine (adj.homEquiv _ _).bijective.comp (Function.Bijective.comp ?_ h)
    exact ⟨fun ψ ψ' hψ ↦ (cancel_mono e.hom).1 hψ, fun ψ ↦ ⟨ψ ≫ e.inv, by simp⟩⟩
  have h3 : ∀ N : Y.Modules, Function.Bijective
      (fun φ : Y.unitModule ⟶ N ↦ (Scheme.Modules.Hom.app φ ⊤ (1 : Γ(Y, ⊤)) : Γ(N, ⊤))) :=
    fun N ↦ (Stacks.Algebraization.unitHomEquivTop N).bijective
  have h4 : (fun s : Γ(Y, ⊤) ↦ b.appTop s) ∘ (fun φ : Y.unitModule ⟶ Y.unitModule ↦
      (Scheme.Modules.Hom.app φ ⊤ (1 : Γ(Y, ⊤)) : Γ(Y, ⊤))) =
      (fun φ : Y.unitModule ⟶ (Scheme.Modules.pushforward b).obj X.unitModule ↦
        (Scheme.Modules.Hom.app φ ⊤ (1 : Γ(Y, ⊤)) : Γ(X, ⊤))) ∘
        fun φ : Y.unitModule ⟶ Y.unitModule ↦ φ ≫ w := rfl
  have h5 := (h3 _).comp h1
  exact (Function.Bijective.of_comp_iff _ (h3 Y.unitModule)).1 (h4 ▸ h5)

section Hartogs

variable {X : Scheme.{u}}

private lemma bijective_presheaf_map_congr {V W V' W' : X.Opens} (i : W ⟶ V) (i' : W' ⟶ V')
    (hV : V = V') (hW : W = W') (hb : Function.Bijective (X.presheaf.map i.op)) :
    Function.Bijective (X.presheaf.map i'.op) := by
  subst hV hW
  rwa [Subsingleton.elim i' i]

/-- XI.3.4, (i) ⇒ (ii), on one open `V`: if `Hom(𝒪_V, 𝒪_V) → Hom(𝒪_{V ∩ U}, 𝒪_{V ∩ U})` is
bijective, so is `Γ(V, 𝒪_X) → Γ(V ∩ U, 𝒪_X)`. -/
theorem bijective_presheaf_map_of_bijective_pullback_map (U V : X.Opens)
    (h : Function.Bijective (fun φ : V.toScheme.unitModule ⟶ V.toScheme.unitModule ↦
      (Scheme.Modules.pullback (X.homOfLE (inf_le_left : V ⊓ U ≤ V))).map φ)) :
    Function.Bijective (X.presheaf.map (homOfLE (inf_le_left : V ⊓ U ≤ V)).op) := by
  have hb := bijective_appTop_of_bijective_pullback_map _ h
  rw [Scheme.homOfLE_appTop] at hb
  exact bijective_presheaf_map_congr _ _ V.ι_image_top (V ⊓ U).ι_image_top hb

/-- **SGA 2 XI.3.4**: for a locally noetherian scheme `X` and an open `U` with complement `Z`, the
following are equivalent: (i) for every open `V`, the restriction functor `𝐏(V) → 𝐏(V ∩ U)` is
fully faithful; (ii) `𝒪_X → i_* 𝒪_U` is an isomorphism; (iii) `depth 𝒪_{X,z} ≥ 2` for every
`z ∈ Z`. As stated in SGA ("fully faithful" is bijectivity on morphisms between invertible
modules). -/
theorem invertibleHartogsStatement : InvertibleHartogsStatement.{u} := by
  intro X _ U
  have hiff : (∀ S : X.Opens, IsIso (X.presheaf.map (homOfLE (inf_le_left : S ⊓ U ≤ S)).op)) ↔
      ∀ S : X.Opens,
        Function.Bijective (X.presheaf.map (homOfLE (inf_le_left : S ⊓ U ≤ S)).op) :=
    forall_congr' fun S ↦ ConcreteCategory.isIso_iff_bijective _
  tfae_have 1 → 2 := fun h ↦ hiff.2 fun V ↦
    bijective_presheaf_map_of_bijective_pullback_map U V
      (h V _ _ (Stacks.Ample.isInvertibleModule_unit V) (Stacks.Ample.isInvertibleModule_unit V))
  tfae_have 2 → 1 := fun h V L M _ _ ↦ bijective_pullback_map_of_forall_isIso h V L M
  tfae_have 2 ↔ 3 := hiff.trans (SGA.SGA2.ExposeX.forall_bijective_iff_forall_two_le_depth U)
  tfae_finish

/-- If the pair `(X, Z)` is parafactorial, `Γ(V, 𝒪_X) → Γ(V ∖ Z, 𝒪_X)` is bijective for every
open `V`. -/
theorem IsParafactorialPair.bijective_presheaf_map {Z : Closeds X}
    (h : IsParafactorialPair X Z) (V : X.Opens) :
    Function.Bijective (X.presheaf.map (homOfLE (inf_le_left : V ⊓ Z.compl ≤ V)).op) :=
  have : Stacks.Ample.IsInvertibleModule V V.toScheme.unitModule :=
    Stacks.Ample.isInvertibleModule_unit V.toScheme
  bijective_presheaf_map_of_bijective_pullback_map Z.compl V ((h V).1 _ _)

/-- SGA 2 XI.3.4, remark: if the pair `(X, Z)` is parafactorial (`X` locally noetherian),
`depth 𝒪_{X,z} ≥ 2` for every `z ∈ Z`. -/
theorem IsParafactorialPair.two_le_depth_stalk [IsLocallyNoetherian X] {Z : Closeds X}
    (h : IsParafactorialPair X Z) {z : X} (hz : z ∈ Z) :
    2 ≤ Module.depth (X.presheaf.stalk z) (maximalIdeal (X.presheaf.stalk z))
      (X.presheaf.stalk z) :=
  SGA.SGA2.ExposeX.two_le_depth_stalk_of_bijective Z.compl h.bijective_presheaf_map z
    fun hz' ↦ hz' hz

end Hartogs

/-! ### XI.3.5 and XI.3.7 -/

section Local

/-- XI.3.5, "⇒" for the depth: a parafactorial noetherian local ring has depth `≥ 2`. -/
theorem IsParafactorial.two_le_depth {A : Type u} [CommRing A] [IsLocalRing A]
    [IsNoetherianRing A] (h : IsParafactorial A) :
    2 ≤ Module.depth A (maximalIdeal A) A := by
  have hd := IsParafactorialPair.two_le_depth_stalk h (z := closedPoint A) rfl
  have : IsLocalRing ((Spec (CommRingCat.of A)).presheaf.stalk (closedPoint A)) :=
    (Spec (CommRingCat.of A)).isLocalRing _
  have e : (Spec (CommRingCat.of A)).presheaf.stalk (closedPoint A) ≃+* A :=
    (stalkClosedPointIso (CommRingCat.of A)).commRingCatIsoToRingEquiv
  have he := Module.depth_self_eq_of_ringEquiv e
  exact he ▸ hd

/-- **SGA 2 XI.3.5**: a noetherian local ring `A` is parafactorial if and only if `depth A ≥ 2` and
`Pic(U) = 0`, `U` the punctured spectrum of `A`. As stated in SGA. -/
theorem parafactorialLocalStatement : ParafactorialLocalStatement.{u} :=
  parafactorialLocalStatement_of_depth fun _ _ _ _ h ↦ h.two_le_depth

/-- XI.3.5, in the form of an equivalence for a given ring. -/
theorem isParafactorial_iff (A : Type u) [CommRing A] [IsLocalRing A] [IsNoetherianRing A] :
    IsParafactorial A ↔ 2 ≤ Module.depth A (maximalIdeal A) A ∧
      Subsingleton (Stacks.puncturedSpectrum A).toScheme.picardGroup :=
  parafactorialLocalStatement A

/-- **SGA 2 XI.3.7**: let `A` be a noetherian local ring; if its completion `Â` is parafactorial,
so is `A`. As stated in SGA (`depth A = depth Â`, [Stacks, Tag 07NW], and `Pic(U) → Pic(Û)` is
injective, [Stacks, Tag 0F2G]). -/
theorem isParafactorial_of_adicCompletion (A : Type u) [CommRing A] [IsLocalRing A]
    [IsNoetherianRing A] (h : IsParafactorial (AdicCompletion (maximalIdeal A) A)) :
    IsParafactorial A :=
  isParafactorial_of_isParafactorial_adicCompletion A
    (depth_adicCompletion_maximalIdeal (A := A) ▸ h.two_le_depth) h

end Local

end SGA.SGA2.ExposeXI
