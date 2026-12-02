/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import StacksFrontier.AlgebraicGeometry.MoreMorphisms.FlatThickeningAutomorphisms
import StacksFrontier.AlgebraicGeometry.MoreMorphisms.FlatDeformation.Deformation
import StacksFrontier.AlgebraicGeometry.MoreMorphisms.MapDerivationActionGlobalBaseNaturality

/-!
# The band of smooth lifts (III.6.1 with `𝒢 = ℋom(Ω, f^*𝒞)`, and the remark after it)

SGA 1 III.6.1: the automorphisms of `Xₙ₊₁` over `Sₙ₊₁` inducing the identity on `Xₙ` form the
commutative group `𝒢 = 𝔤_{X₀/S₀} ⊗ gr^{n+1}`. SGA then remarks that, `𝒢` being commutative, if
`X'ₙ₊₁` is another solution isomorphic to `Xₙ₊₁` (over an open), the isomorphism
`Aut(Xₙ₊₁) ≅ Aut(X'ₙ₊₁)` deduced by transport of structure from an isomorphism
`Xₙ₊₁ ≅ X'ₙ₊₁` does not depend on that isomorphism: it is the identity of `𝒢` when both
automorphism groups are identified with `𝒢`. This is what makes the cocycle of III.6.3 a cocycle
with values in a single sheaf.

`AutomorphismsThickening.lean` identifies the automorphism group with
`Hom(Ω_{Xₙ/Sₙ}, 𝒞_{Xₙ/Xₙ₊₁})`, a group which depends on the lift `Xₙ₊₁`. Here, for a flat lift
(Stacks, `Stacks.Thickenings.FlatDeformation`), we compose with the canonical isomorphism
`f^*𝒞_{Sₙ/Sₙ₊₁} ≅ 𝒞_{Xₙ/Xₙ₊₁}` (Stacks, Tag 0473, `FlatDeformation.conormalIso`), and obtain a
group `Hom(Ω_{Xₙ/Sₙ}, f^*𝒞_{Sₙ/Sₙ₊₁})` which depends only on `Xₙ → Sₙ ⊂ Sₙ₊₁`:

* `liftAut`: the automorphism of a flat lift attached to `α : Ω_{X/S} ⟶ f^*𝒞_{S/S'}`;
  `liftAut_add`, `liftAut_zero`: it is a homomorphism of groups;
* `liftAutEquiv`: III.6.1 on global sections, with SGA's group written `ℋom(Ω, f^*𝒞)`;
* `liftAut_comp`: the remark after III.6.1: for every morphism `ψ` of flat lifts (an
  `S'`-morphism inducing the identity on `X`), `liftAut α ≫ ψ = ψ ≫ liftAut α`. The automorphism
  attached to `α` does not see the lift;
* `existsUnique_liftAut_comp`: III.6.2 on global sections, with SGA's group: the morphisms of
  lifts `X'₁ ⟶ X'₂` are the `liftAut α ≫ e` for a given isomorphism `e`.

These are the band axioms that the Čech computation of III.6.3 (`CechObstruction.lean`) uses,
except the compatibility of `liftAut` with restriction to open subschemes (SGA's III.6.1 is a
statement about sheaves), which is not formalized: it needs the identification of
`Ω_{V/S}` and of `(f|_V)^*𝒞_{S/S'}` with the restrictions of `Ω_{X/S}` and `f^*𝒞_{S/S'}` to an
open `V`, and the naturality of Stacks' `conormalSection` and `conormalIso` under restriction.

The key input is that a morphism of lifts is compatible with the identifications of the ideals
with `f^*𝒞_{S/S'}` (Stacks' `FlatDeformation.kernel_comm_of_canonical`): both are determined on
the sections `f'^♯ j` for `j` in the ideal of `S` in `S'`.
-/

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TopologicalSpace
open Stacks.Thickenings Stacks.Thickenings.FlatDeformation

namespace SGA.SGA1.ExposeIII

variable {X S S' : Scheme.{u}} {t : S ⟶ S'} [IsClosedImmersion t] (hst : t.ker ^ 2 = ⊥)
  {f : X ⟶ S}

lemma isClosedImmersion_flatDeformation_i (D : FlatDeformation t f) : IsClosedImmersion D.i :=
  MorphismProperty.of_isPullback D.isPullback.flip inferInstance

/-- III.6.1: the automorphism of a flat lift `X'` of `X` attached to
`α : Ω_{X/S} ⟶ f^*𝒞_{S/S'}` (an element of SGA's `𝒢 = 𝔤_{X/S} ⊗ 𝒞_{S/S'}` on `X`): its comorphism
is `g ↦ g + α(d ḡ)`, `f^*𝒞_{S/S'}` being identified with the ideal of `X` in `X'`. -/
noncomputable def liftAut (D : FlatDeformation t f)
    (α : Scheme.Hom.relativeDifferentials f ⟶ pullbackConormalModule f t) : D.X' ⟶ D.X' :=
  haveI := isClosedImmersion_flatDeformation_i D
  autOfHom (D.ker_sq hst) D.isPullback.w (α ≫ D.conormalIso.hom)

variable (D : FlatDeformation t f)

lemma comm_liftAut (α : Scheme.Hom.relativeDifferentials f ⟶ pullbackConormalModule f t) :
    D.i ≫ liftAut hst D α = D.i :=
  haveI := isClosedImmersion_flatDeformation_i D
  comm_autOfHom _ _ _

lemma liftAut_comp_f' (α : Scheme.Hom.relativeDifferentials f ⟶ pullbackConormalModule f t) :
    liftAut hst D α ≫ D.f' = D.f' :=
  haveI := isClosedImmersion_flatDeformation_i D
  comp_autOfHom _ _ _

lemma liftAut_zero : liftAut hst D 0 = 𝟙 D.X' := by
  have := isClosedImmersion_flatDeformation_i D
  rw [liftAut, zero_comp]
  exact autOfHom_zero _ _

lemma liftAut_add (α β : Scheme.Hom.relativeDifferentials f ⟶ pullbackConormalModule f t) :
    liftAut hst D (α + β) = liftAut hst D α ≫ liftAut hst D β := by
  have := isClosedImmersion_flatDeformation_i D
  rw [liftAut, liftAut, liftAut, Preadditive.add_comp]
  exact (autOfHom_add _ _ _ _).symm

lemma isIso_liftAut (α : Scheme.Hom.relativeDifferentials f ⟶ pullbackConormalModule f t) :
    IsIso (liftAut hst D α) :=
  ⟨⟨liftAut hst D (-α), by rw [← liftAut_add, add_neg_cancel, liftAut_zero],
    by rw [← liftAut_add, neg_add_cancel, liftAut_zero]⟩⟩

/-- III.6.1, on global sections, with SGA's group: the automorphisms of a flat lift `X'` of `X`
over `S'` inducing the identity on `X` are in bijection with `Hom(Ω_{X/S}, f^*𝒞_{S/S'})`, by
`α ↦ liftAut α`, a homomorphism of groups (`liftAut_add`).

Differences from SGA: SGA's statement is an isomorphism of sheaves on `X₀` with
`𝒢 = 𝔤_{X₀/S₀} ⊗ gr^{n+1}`; this is its value on global sections (it applies to every open
subscheme), with `𝒢` written `ℋom(Ω_{X/S}, f^*𝒞_{S/S'})`; the lift need only be flat. -/
noncomputable def liftAutEquiv :
    (Scheme.Hom.relativeDifferentials f ⟶ pullbackConormalModule f t) ≃
      {φ : D.X' ≅ D.X' // D.i ≫ φ.hom = D.i ∧ φ.hom ≫ D.f' = D.f'} :=
  haveI := isClosedImmersion_flatDeformation_i D
  ((Iso.refl _).homCongr D.conormalIso).trans
    (derivationAutEquiv (D.ker_sq hst) hst D.isPullback)

lemma liftAutEquiv_apply (α : Scheme.Hom.relativeDifferentials f ⟶ pullbackConormalModule f t) :
    (liftAutEquiv hst D α).1.hom = liftAut hst D α := by
  have := isClosedImmersion_flatDeformation_i D
  change autOfHom _ _ (𝟙 _ ≫ α ≫ D.conormalIso.hom) = _
  rw [Category.id_comp]
  rfl

section Conjugation

variable (D₁ D₂ : FlatDeformation t f) {ψ : D₁.X' ⟶ D₂.X'} (hψ : D₁.i ≫ ψ = D₂.i)
  (hψf : ψ ≫ D₂.f' = D₁.f')

lemma Modules.app_map {Z : Scheme.{u}} {M N : Z.Modules} (φ : M ⟶ N) {U V : Z.Opens}
    (h : V ≤ U) (x : Γ(M, U)) :
    (Scheme.Modules.Hom.app φ V).hom (M.presheaf.map (homOfLE h).op x) =
      N.presheaf.map (homOfLE h).op ((Scheme.Modules.Hom.app φ U).hom x) :=
  congr($((Scheme.Modules.Hom.mapPresheaf φ).naturality (homOfLE h).op) x)

include hψ hψf in
/-- A morphism of flat lifts is compatible with the identifications of the ideals of `X` with
`f^*𝒞_{S/S'}`, read on the transported structure sheaves (Stacks'
`FlatDeformation.kernel_comm_of_canonical`). -/
lemma transportedMap_kernelIncl (U : X.Opens) (m : Γ(pullbackConormalModule f t, U)) :
    haveI := D₁.isIso_base hst
    haveI := D₂.isIso_base hst
    haveI := isClosedImmersion_flatDeformation_i D₁
    haveI := isClosedImmersion_flatDeformation_i D₂
    (transportedMap D₂.i D₁.i hψ).hom.app (op U) ((kernelIncl hst D₂).val.app (op U) m) =
      (kernelIncl hst D₁).val.app (op U) m := by
  have := D₁.isIso_base hst
  have := D₂.isIso_base hst
  have := isClosedImmersion_flatDeformation_i D₁
  have := isClosedImmersion_flatDeformation_i D₂
  refine kernel_comm_of_canonical hst (reduction D₂) (reduction D₁) (kernelIncl hst D₂)
    (kernelIncl hst D₁) (fun U ↦ kernelIncl_injective hst D₁ U.unop)
    (fun U a ha ↦ exists_kernelIncl_eq hst D₁ U.unop a ha)
    (fun U m ↦ reduction_kernelIncl hst D₂ U.unop m) (transportedMap D₂.i D₁.i hψ)
    (transportedMap_comp_reduction D₂.i D₁.i hψ) (fun W j hj ↦ ?_) (op U) m
  rw [kernelIncl_canonicalSection, kernelIncl_canonicalSection]
  exact transportedMap_transportedBase D₂.i D₁.i hψ D₂.isPullback.w D₁.isPullback.w hψf W j

include hψ hψf in
/-- The canonical isomorphisms `f^*𝒞_{S/S'} ≅ 𝒞_{X/X'ᵢ}` of two flat lifts are carried into each
other by a morphism `ψ` of lifts, on the sections of the structure sheaves: in Stacks' language,
`κ₂⁻¹ ≫ κ₁` is the map of conormal sheaves lying over `ψ`. -/
lemma isConormalMapOver_conormalIso :
    haveI := isClosedImmersion_flatDeformation_i D₁
    haveI := isClosedImmersion_flatDeformation_i D₂
    IsConormalMapOver (D₂.ker_sq hst) (D₁.ker_sq hst) hψ
      (D₂.conormalIso.inv ≫ D₁.conormalIso.hom) := by
  have := D₁.isIso_base hst
  have := D₂.isIso_base hst
  have := isClosedImmersion_flatDeformation_i D₁
  have := isClosedImmersion_flatDeformation_i D₂
  intro V s
  obtain ⟨U, rfl⟩ : ∃ U, V = toAmbient D₂.i U := ⟨D₂.i ⁻¹ᵁ V, (toAmbient_preimage _ V).symm⟩
  set M := pullbackConormalModule f t
  have e₂ := preimage_toAmbient D₂.i U
  have e₁ := preimage_toAmbient D₁.i U
  have eψ := preimage_toAmbient_map D₂.i D₁.i hψ U
  -- the section `m` of `f^*𝒞` over `U` corresponding to `s`
  let m : Γ(M, U) := M.presheaf.map (eqToHom e₂.symm).op
    ((Scheme.Modules.Hom.app D₂.conormalIso.inv (D₂.i ⁻¹ᵁ toAmbient D₂.i U)).hom s)
  have hk : ∀ (W : X.Opens) (x : Γ(conormalModules D₂.i, W)),
      (Scheme.Modules.Hom.app D₂.conormalIso.hom W).hom
        ((Scheme.Modules.Hom.app D₂.conormalIso.inv W).hom x) = x := fun W x ↦
    congr($(congrArg (fun φ ↦ Scheme.Modules.Hom.app φ W) D₂.conormalIso.inv_hom_id) x)
  have hle : D₁.i ⁻¹ᵁ toAmbient D₁.i U ≤ D₂.i ⁻¹ᵁ toAmbient D₂.i U := by rw [e₁, e₂]
  have hm₂ : kernelSection D₂.i (D₂.ker_sq hst) D₂.conormalIso U m =
      conormalSection (D₂.ker_sq hst) (toAmbient D₂.i U) s := by
    simp only [kernelSection, m]
    rw [modules_map_map M _ _ (𝟙 _), CategoryTheory.Functor.map_id]
    exact congrArg _ (hk _ s)
  have key := transportedMap_kernelIncl hst D₁ D₂ hψ hψf U m
  rw [kernelIncl_app, kernelIncl_app] at key
  have key' : D₁.X'.presheaf.map (eqToHom eψ.symm).op
      ((ψ.app (toAmbient D₂.i U)).hom (conormalSection (D₂.ker_sq hst) (toAmbient D₂.i U) s)) =
      kernelSection D₁.i (D₁.ker_sq hst) D₁.conormalIso U m := by
    rw [← hm₂]
    exact key
  have hV : toAmbient D₁.i U ≤ ψ ⁻¹ᵁ toAmbient D₂.i U := eψ.ge
  refine scheme_map_eqToHom_injective eψ.symm ?_
  rw [key', Subsingleton.elim (eqToHom eψ.symm) (homOfLE hV), conormalSection_map]
  simp only [kernelSection, m]
  congr 1
  rw [modules_map_map M _ _ (homOfLE hle).op, Modules.app_map,
    modules_map_map _ _ _ (homOfLE hle).op]
  rfl

omit [IsClosedImmersion t] in
lemma comparison_pullbackD_eq (D₁ D₂ : FlatDeformation t f) (A U : X.Opens)
    (h : U ≤ (𝟙 X) ⁻¹ᵁ A) (y : Γ(X, A)) :
    (Scheme.Modules.Hom.app (pullbackCotangentComparison D₁.i t f D₁.f' D₁.isPullback.w) U).hom
        (Stacks.Smooth.pullbackD (D₁.i ≫ D₁.f') (𝟙 X) A h y) =
      (Scheme.Modules.Hom.app (pullbackCotangentComparison D₂.i t f D₂.f' D₂.isPullback.w) U).hom
        (Stacks.Smooth.pullbackD (D₂.i ≫ D₂.f') (𝟙 X) A h y) :=
  (pullbackCotangentComparison_pullbackD D₁.i t f D₁.f' D₁.isPullback.w A U h y).trans
    (pullbackCotangentComparison_pullbackD D₂.i t f D₂.f' D₂.isPullback.w A U h y).symm

include hψ hψf in
/-- The remark after III.6.1: a morphism `ψ` of flat lifts of `X` (an `S'`-morphism inducing the
identity on `X`) intertwines the automorphisms attached to the same
`α : Ω_{X/S} ⟶ f^*𝒞_{S/S'}`. Equivalently, the isomorphism `Aut(X'₁) ≅ Aut(X'₂)` obtained by
transport of structure along `ψ` (when `ψ` is an isomorphism) does not depend on `ψ`: it is the
identity of `𝒢` once both groups are identified with `𝒢` by `liftAutEquiv`.

Differences from SGA: global sections (applies to every open subscheme); the lifts need only be
flat and `ψ` need not be invertible. -/
theorem liftAut_comp (α : Scheme.Hom.relativeDifferentials f ⟶ pullbackConormalModule f t) :
    liftAut hst D₁ α ≫ ψ = ψ ≫ liftAut hst D₂ α := by
  have := isClosedImmersion_flatDeformation_i D₁
  have := isClosedImmersion_flatDeformation_i D₂
  have hc := isConormalMapOver_conormalIso hst D₁ D₂ hψ hψf
  have hθ : DerivationSectionsCorrespond (D₂.ker_sq hst) (D₁.ker_sq hst) hψ hψ
      (pullbackCotangentComparison D₂.i t f D₂.f' D₂.isPullback.w ≫ α ≫ D₂.conormalIso.hom)
      (pullbackCotangentComparison D₁.i t f D₁.f' D₁.isPullback.w ≫ α ≫ D₁.conormalIso.hom) := by
    refine correspond_of_isConormalMapOver (D₂.ker_sq hst) (D₁.ker_sq hst) hψ hψ hc
      fun A U h y ↦ ?_
    rw [Scheme.Modules.Hom.comp_app, Scheme.Modules.Hom.comp_app, Scheme.Modules.Hom.comp_app,
      Scheme.Modules.Hom.comp_app, Scheme.Modules.Hom.comp_app]
    simp only [AddCommGrpCat.hom_comp, AddMonoidHom.comp_apply]
    rw [comparison_pullbackD_eq D₂ D₁ A U h y]
    congr 1
    exact congr($(congrArg (fun φ ↦ Scheme.Modules.Hom.app φ U) D₂.conormalIso.hom_inv_id) _)
  exact derivationActionGlobal_comp_of_correspond (D₂.ker_sq hst) (D₁.ker_sq hst) hψ hψ hθ
    comm_id_thickening comm_id_thickening (by rw [Category.id_comp, Category.comp_id])

/-- III.6.2 with SGA's group: let `e : X'₁ ≅ X'₂` be an isomorphism of flat lifts of `X` (over
`S'`, inducing the identity on `X`). Every morphism of lifts `b : X'₁ ⟶ X'₂` is
`liftAut α ≫ e` for a unique `α : Ω_{X/S} ⟶ f^*𝒞_{S/S'}`; by `liftAut_comp` it is also
`e ≫ liftAut α`. So the isomorphisms of lifts form a principal homogeneous set under
`Hom(Ω_{X/S}, f^*𝒞_{S/S'})`, and every morphism of lifts is an isomorphism.

Differences from SGA: SGA states that the sheaf of isomorphisms is a principal homogeneous sheaf
under `𝒢`; this is the statement on global sections (it applies to every open subscheme), given
one isomorphism; the lifts need only be flat. -/
theorem existsUnique_liftAut_comp (e : D₁.X' ≅ D₂.X') (he : D₁.i ≫ e.hom = D₂.i)
    (hef : e.hom ≫ D₂.f' = D₁.f') (b : D₁.X' ⟶ D₂.X') (hb : D₁.i ≫ b = D₂.i)
    (hbf : b ≫ D₂.f' = D₁.f') :
    ∃! α : Scheme.Hom.relativeDifferentials f ⟶ pullbackConormalModule f t,
      liftAut hst D₁ α ≫ e.hom = b := by
  have := isClosedImmersion_flatDeformation_i D₁
  have hi : D₁.i ≫ b ≫ e.inv = D₁.i := by
    rw [← Category.assoc, hb, ← he, Category.assoc, e.hom_inv_id, Category.comp_id]
  have hf : (b ≫ e.inv) ≫ D₁.f' = D₁.f' := by
    rw [Category.assoc, (Iso.inv_comp_eq e).mpr hef.symm, hbf]
  have := isIso_of_comm_of_isPullback (D₁.ker_sq hst) hst D₁.isPullback (b ≫ e.inv) hf hi
  set φ : {φ : D₁.X' ≅ D₁.X' // D₁.i ≫ φ.hom = D₁.i ∧ φ.hom ≫ D₁.f' = D₁.f'} :=
    ⟨asIso (b ≫ e.inv), hi, hf⟩
  refine ⟨(liftAutEquiv hst D₁).symm φ, ?_, fun α hα ↦ ?_⟩
  · change liftAut hst D₁ _ ≫ e.hom = b
    rw [← liftAutEquiv_apply, Equiv.apply_symm_apply]
    simp [φ]
  · refine (liftAutEquiv hst D₁).injective (Subtype.ext (Iso.ext ?_))
    rw [liftAutEquiv_apply, Equiv.apply_symm_apply]
    simp only [φ, asIso_hom]
    rw [← hα, Category.assoc, e.hom_inv_id, Category.comp_id]

end Conjugation

end SGA.SGA1.ExposeIII
