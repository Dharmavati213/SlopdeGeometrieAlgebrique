/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.Analytic.FiberPushout

/-!
# Fibre pushout squares along open immersions

Let
```
U' --ι'--> Y
|c         |F
v          v
U  --ι-->  X
```
be a commutative square of locally ringed spaces with `ι`, `ι'` open immersions and
`F⁻¹(ι(U)) ⊆ ι'(U')` (e.g. the charts `Spec(Γ(X, V))^an → X^an`, `Spec(Γ(X', f⁻¹V))^an → X'^an` of a
morphism `f : X' → X`). If the fibre square of `c` at `z ∈ U` is a pushout
(`LocallyRingedSpace.IsFiberPushout c β aU aU' z`: `𝒪_{U,z} ⊗_R S ≅ ∏_{c(w) = z} 𝒪_{U',w}`),
then so is the fibre square of `F` at `ι(z)`, for any maps `R → 𝒪_{X,ι z}` and
`S → ∏_{F(y) = ι z} 𝒪_{Y,y}` that agree with `aU`, `aU'` through the stalk isomorphisms of `ι`,
`ι'` (`LocallyRingedSpace.isPushout_fiberStalkMap_of_isOpenImmersion`). The fibre `F⁻¹(ι z)` is
the image under `ι'` of `c⁻¹(z)` (`LocallyRingedSpace.fiberOpenImmersionEquiv`).
-/

universe u

noncomputable section

open CategoryTheory Opposite TopologicalSpace

namespace AlgebraicGeometry.LocallyRingedSpace

variable {U U' X Y : LocallyRingedSpace.{u}} {ι : U ⟶ X} {ι' : U' ⟶ Y} {c : U' ⟶ U}
  {F : Y ⟶ X}

lemma base_mem_fiber_of_comp_eq (hw : ι' ≫ F = c ≫ ι) {z : U} (w : c.base ⁻¹' {z}) :
    F.base (ι'.base w.1) = ι.base z := by
  have h := congrArg (fun k : U' ⟶ X ↦ k.base w.1) hw
  change F.base (ι'.base w.1) = ι.base (c.base w.1) at h
  rw [h, Set.mem_singleton_iff.mp w.2]

variable [IsOpenImmersion ι] [IsOpenImmersion ι']

/-- The fibre `F⁻¹(ι z)` is the image of the fibre `c⁻¹(z)` under `ι'`, when
`F⁻¹(ι(U)) ⊆ ι'(U')`. -/
def fiberOpenImmersionEquiv (hw : ι' ≫ F = c ≫ ι)
    (hpre : ∀ y, F.base y ∈ Set.range ι.base → y ∈ Set.range ι'.base) (z : U) :
    c.base ⁻¹' {z} ≃ F.base ⁻¹' {ι.base z} :=
  Equiv.ofBijective (fun w ↦ ⟨ι'.base w.1, base_mem_fiber_of_comp_eq hw w⟩) <| by
    have hι : Function.Injective ι.base := (inferInstance : IsOpenImmersion ι).base_open.injective
    have hι' : Function.Injective ι'.base :=
      (inferInstance : IsOpenImmersion ι').base_open.injective
    refine ⟨fun w w' h ↦ Subtype.ext (hι' (congrArg Subtype.val h)), fun y ↦ ?_⟩
    obtain ⟨w, hw'⟩ := hpre y.1 ⟨z, (Set.mem_singleton_iff.mp y.2).symm⟩
    refine ⟨⟨w, ?_⟩, Subtype.ext hw'⟩
    apply hι
    have h := congrArg (fun k : U' ⟶ X ↦ k.base w) hw
    change F.base (ι'.base w) = ι.base (c.base w) at h
    rw [← h, hw']
    exact y.2

@[simp]
lemma fiberOpenImmersionEquiv_apply (hw : ι' ≫ F = c ≫ ι)
    (hpre : ∀ y, F.base y ∈ Set.range ι.base → y ∈ Set.range ι'.base) (z : U)
    (w : c.base ⁻¹' {z}) :
    (fiberOpenImmersionEquiv hw hpre z w).1 = ι'.base w.1 :=
  rfl

/-- The products of the stalks over the fibres `F⁻¹(ι z)` and `c⁻¹(z)` are identified by the stalk
isomorphisms of `ι'`. -/
def fiberStalkRingEquiv (hw : ι' ≫ F = c ≫ ι)
    (hpre : ∀ y, F.base y ∈ Set.range ι.base → y ∈ Set.range ι'.base) (z : U) :
    (∀ y : F.base ⁻¹' {ι.base z}, Y.presheaf.stalk y.1) ≃+*
      ∀ w : c.base ⁻¹' {z}, U'.presheaf.stalk w.1 :=
  (RingEquiv.piCongrLeft (fun y : F.base ⁻¹' {ι.base z} ↦ Y.presheaf.stalk y.1)
    (fiberOpenImmersionEquiv hw hpre z)).symm.trans
    (RingEquiv.piCongrRight fun w : c.base ⁻¹' {z} ↦
      (asIso (ι'.stalkMap w.1)).commRingCatIsoToRingEquiv)

lemma fiberStalkRingEquiv_apply (hw : ι' ≫ F = c ≫ ι)
    (hpre : ∀ y, F.base y ∈ Set.range ι.base → y ∈ Set.range ι'.base) (z : U)
    (m : ∀ y : F.base ⁻¹' {ι.base z}, Y.presheaf.stalk y.1) (w : c.base ⁻¹' {z}) :
    fiberStalkRingEquiv hw hpre z m w =
      ι'.stalkMap w.1 (m ⟨ι'.base w.1, base_mem_fiber_of_comp_eq hw w⟩) :=
  rfl

/-- The stalk maps of `F` over `ι z` and of `c` over `z` correspond under the stalk isomorphisms
of `ι` and `ι'`. -/
lemma fiberStalkRingEquiv_fiberStalkMap (hw : ι' ≫ F = c ≫ ι)
    (hpre : ∀ y, F.base y ∈ Set.range ι.base → y ∈ Set.range ι'.base) (z : U)
    (t : X.presheaf.stalk (ι.base z)) :
    fiberStalkRingEquiv hw hpre z (fiberStalkMap F (ι.base z) t) =
      fiberStalkMap c z (ι.stalkMap z t) := by
  obtain ⟨W, hzW, s, rfl⟩ := X.presheaf.exists_germ_eq t
  funext w
  rw [fiberStalkRingEquiv_apply, fiberStalkMap_germ, stalkMap_germ_apply, stalkMap_germ_apply]
  have key : ∀ (k₁ k₂ : U' ⟶ X) (_ : k₁ = k₂) (h₁ : k₁.base w.1 ∈ W) (h₂ : k₂.base w.1 ∈ W),
      U'.presheaf.germ ((Opens.map k₁.base).obj W) w.1 h₁ (k₁.c.app (op W) s) =
        U'.presheaf.germ ((Opens.map k₂.base).obj W) w.1 h₂ (k₂.c.app (op W) s) := by
    rintro k _ rfl _ _
    rfl
  exact (key (ι' ≫ F) (c ≫ ι) hw _ _).trans
    (fiberStalkMap_germ c ((Opens.map ι.base).obj W) hzW (ι.c.app (op W) s) w).symm

/-- **Fibre pushout squares along open immersions.** For a commutative square
`ι' ≫ F = c ≫ ι` with `ι`, `ι'` open immersions and `F⁻¹(ι(U)) ⊆ ι'(U')`, if the fibre square of
`c` at `z` is a pushout (`IsFiberPushout c β aU aU' z`), then so is the square
`R → S → ∏_{F(y) = ι z} 𝒪_{Y,y}`, `R → 𝒪_{X,ι z} → ∏_{F(y) = ι z} 𝒪_{Y,y}` for any `gX`, `gY`
that agree with `aU`, `aU'` through the stalk maps of `ι`, `ι'`. -/
theorem isPushout_fiberStalkMap_of_isOpenImmersion (hw : ι' ≫ F = c ≫ ι)
    (hpre : ∀ y, F.base y ∈ Set.range ι.base → y ∈ Set.range ι'.base) {z : U}
    {R S : CommRingCat.{u}} {β : R ⟶ S} {aU : R ⟶ U.presheaf.obj (op ⊤)}
    {aU' : S ⟶ U'.presheaf.obj (op ⊤)} (h : IsFiberPushout c β aU aU' z)
    (gX : R ⟶ X.presheaf.stalk (ι.base z))
    (gY : S ⟶ CommRingCat.of (∀ y : F.base ⁻¹' {ι.base z}, Y.presheaf.stalk y.1))
    (hX : ∀ r, ι.stalkMap z (gX r) = U.presheaf.germ ⊤ z trivial (aU r))
    (hY : ∀ (w : U') (hw : F.base (ι'.base w) = ι.base z) (s : S),
      ι'.stalkMap w (gY s ⟨ι'.base w, hw⟩) = U'.presheaf.germ ⊤ w trivial (aU' s)) :
    IsPushout β gX gY (fiberStalkMap F (ι.base z)) := by
  let Φ := fiberStalkRingEquiv hw hpre z
  let e₃ : U.presheaf.stalk z ≅ X.presheaf.stalk (ι.base z) := (asIso (ι.stalkMap z)).symm
  refine h.isPushout.of_iso (Iso.refl _) (Iso.refl _) e₃ Φ.symm.toCommRingCatIso
    (by simp) ?_ ?_ ?_
  · rw [Iso.refl_hom, Category.id_comp, ← cancel_mono (ι.stalkMap z)]
    ext r
    change (ι.stalkMap z) (inv (ι.stalkMap z) (U.presheaf.germ ⊤ z trivial (aU r))) =
      ι.stalkMap z (gX r)
    rw [hX, ← CommRingCat.comp_apply, IsIso.inv_hom_id, CommRingCat.id_apply]
  · rw [Iso.refl_hom, Category.id_comp]
    refine CommRingCat.hom_ext (RingHom.ext fun s ↦ ?_)
    change Φ.symm (fiberGerms c z aU' s) = gY s
    rw [RingEquiv.symm_apply_eq]
    funext w
    exact (hY w.1 (base_mem_fiber_of_comp_eq hw w) s).symm
  · refine CommRingCat.hom_ext (RingHom.ext fun t ↦ ?_)
    change Φ.symm (fiberStalkMap c z t) = fiberStalkMap F (ι.base z) (inv (ι.stalkMap z) t)
    have hinv : ι.stalkMap z (inv (ι.stalkMap z) t) = t := by
      rw [← CommRingCat.comp_apply, IsIso.inv_hom_id, CommRingCat.id_apply]
    rw [RingEquiv.symm_apply_eq, fiberStalkRingEquiv_fiberStalkMap, hinv]

/-- The fibre of `F` over `ι z` is finite when the fibre of `c` over `z` is. -/
lemma finite_fiber_of_isOpenImmersion (hw : ι' ≫ F = c ≫ ι)
    (hpre : ∀ y, F.base y ∈ Set.range ι.base → y ∈ Set.range ι'.base) {z : U}
    (h : (c.base ⁻¹' {z}).Finite) : (F.base ⁻¹' {ι.base z}).Finite := by
  have : Finite (c.base ⁻¹' {z}) := h.to_subtype
  have : Finite (F.base ⁻¹' {ι.base z}) := Finite.of_equiv _ (fiberOpenImmersionEquiv hw hpre z)
  exact Set.toFinite _

end AlgebraicGeometry.LocallyRingedSpace
