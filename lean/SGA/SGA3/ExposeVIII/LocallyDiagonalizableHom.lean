/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA3.ExposeXI.FiniteHomScheme
import StacksFrontier.AlgebraicGeometry.GroupScheme.Examples.Constant

/-!
# SGA 3, Exposé VIII, 1.5 b): homomorphisms of locally diagonalizable groups

Let `G` and `H` be locally diagonalizable groups over `S`, with `H` of finite type. The functor of
homomorphisms `Hom(G, H)` is representable by an étale scheme over `S`
(`exists_homScheme_of_isLocallyDiagonalizable`).

Locally on `S` the groups are `D(N)` and `D(M)`, and the functor is represented by the constant scheme with
value `Hom(M, N)` (1.5 a)). These schemes are glued with the theorem of `ExposeXI/FiniteHomScheme`.
-/

universe u

open CategoryTheory Limits Opposite AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
open SGA.SGA3.ExposeIX SGA.SGA3.ExposeX

namespace SGA.SGA3.ExposeVIII

section Functor

variable {C : Type*} [Category C] {F F' K K' : Cᵒᵖ ⥤ GrpCat.{u}}

/-- Isomorphic group functors have the same homomorphisms. -/
def groupHomSectionsCongr (a : F ≅ F') (b : K ≅ K') (S : Cᵒᵖ) :
    GroupHomSections F K S ≃ GroupHomSections F' K' S where
  toFun φ := ⟨fun T f ↦ ((b.hom.app T).hom.comp (φ.1 T f)).comp (a.inv.app T).hom, fun T T' f h x ↦ by
    have h₁ : (a.inv.app T').hom ((F'.map h).hom x) = (F.map h).hom ((a.inv.app T).hom x) :=
      congr(($(a.inv.naturality h)).hom x)
    have h₂ : ∀ y, (K'.map h).hom ((b.hom.app T).hom y) = (b.hom.app T').hom ((K.map h).hom y) :=
      fun y ↦ congr(($(b.hom.naturality h)).hom y).symm
    change (K'.map h).hom ((b.hom.app T).hom (φ.1 T f ((a.inv.app T).hom x))) =
      (b.hom.app T').hom (φ.1 T' (f ≫ h) ((a.inv.app T').hom ((F'.map h).hom x)))
    rw [h₁, h₂, φ.2 f h]⟩
  invFun φ := ⟨fun T f ↦ ((b.inv.app T).hom.comp (φ.1 T f)).comp (a.hom.app T).hom, fun T T' f h x ↦ by
    have h₁ : (a.hom.app T').hom ((F.map h).hom x) = (F'.map h).hom ((a.hom.app T).hom x) :=
      congr(($(a.hom.naturality h)).hom x)
    have h₂ : ∀ y, (K.map h).hom ((b.inv.app T).hom y) = (b.inv.app T').hom ((K'.map h).hom y) :=
      fun y ↦ congr(($(b.inv.naturality h)).hom y).symm
    change (K.map h).hom ((b.inv.app T).hom (φ.1 T f ((a.hom.app T).hom x))) =
      (b.inv.app T').hom (φ.1 T' (f ≫ h) ((a.hom.app T').hom ((F.map h).hom x)))
    rw [h₁, h₂, φ.2 f h]⟩
  left_inv φ := GroupHomSections.ext fun T f x ↦ by
    have h₁ : (a.inv.app T).hom ((a.hom.app T).hom x) = x := congr(($(a.hom_inv_id_app T)).hom x)
    have h₂ : ∀ y, (b.inv.app T).hom ((b.hom.app T).hom y) = y :=
      fun y ↦ congr(($(b.hom_inv_id_app T)).hom y)
    change (b.inv.app T).hom ((b.hom.app T).hom (φ.1 T f ((a.inv.app T).hom ((a.hom.app T).hom x)))) = _
    rw [h₁, h₂]
  right_inv φ := GroupHomSections.ext fun T f x ↦ by
    have h₁ : (a.hom.app T).hom ((a.inv.app T).hom x) = x := congr(($(a.inv_hom_id_app T)).hom x)
    have h₂ : ∀ y, (b.hom.app T).hom ((b.inv.app T).hom y) = y :=
      fun y ↦ congr(($(b.inv_hom_id_app T)).hom y)
    change (b.hom.app T).hom ((b.inv.app T).hom (φ.1 T f ((a.hom.app T).hom ((a.inv.app T).hom x)))) = _
    rw [h₁, h₂]

end Functor

variable {S : Scheme.{u}}

/-- The constant group scheme is étale over the base. -/
lemma etale_constantGroupScheme (Γ : Type u) [Group Γ] (U : Scheme.{u}) :
    Etale (constantGroupScheme Γ U).X.hom := by
  have h : Etale (terminal.from (constantSchemeOverIntegers.{u} Γ)) := by
    have : terminal.from (constantSchemeOverIntegers.{u} Γ) =
        Sigma.desc fun _ : Γ ↦ 𝟙 (⊤_ Scheme.{u}) := terminalIsTerminal.hom_ext _ _
    rw [this]
    exact IsZariskiLocalAtSource.sigmaDesc fun _ ↦ inferInstance
  exact inferInstanceAs (Etale (pullback.snd (terminal.from (constantSchemeOverIntegers.{u} Γ))
    (terminal.from U)))

/-- VIII.1.5 b) for diagonalizable groups: the functor of homomorphisms is represented by a constant scheme. -/
lemma exists_homScheme_of_split {U : Scheme.{u}} {G H : Grp (Over U)} {M N : Type u} [CommGroup M]
    [CommGroup N] [Group.FG M] (hG : IsSplitBy G N) (hH : IsSplitBy H M) :
    ∃ (Y : Over U) (y : HomSections G H Y), Etale Y.hom ∧
      ∀ (T : Over U) (φ : HomSections G H T), ∃! f : T ⟶ Y, y.res f = φ := by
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
  refine ⟨Y, c Y (𝟙 Y), etale_constantGroupScheme _ U, fun T φ ↦ ?_⟩
  have key (f : T ⟶ Y) : (c Y (𝟙 Y)).res f = c T f := by
    have h := r.homEquiv_comp f (𝟙 Y)
    rw [Category.comp_id] at h
    change _ = groupHomSectionsCongr a b (op T) (r.homEquiv f)
    rw [h]
    rfl
  exact ⟨(c T).symm φ, (key _).trans ((c T).apply_symm_apply φ), fun f hf ↦
    (c T).injective ((key f).symm.trans (hf.trans ((c T).apply_symm_apply φ).symm))⟩

/-- VIII.1.5 b): let `G` and `H` be locally diagonalizable groups over `S`, with `H` locally of finite type
(then `H` is of finite type over every quasi-compact open set). The functor `Hom(G, H)` of homomorphisms is
representable by a scheme, which is étale over `S`. -/
theorem exists_homScheme_of_isLocallyDiagonalizable {G H : Grp (Over S)} (hG : IsLocallyDiagonalizable G)
    (hH : IsLocallyDiagonalizable H) [LocallyOfFiniteType H.X.hom] :
    ∃ (Z : Over S) (z : HomSections G H Z), Etale Z.hom ∧
      ∀ (T : Over S) (φ : HomSections G H T), ∃! f : T ⟶ Z, z.res f = φ := by
  have : IsZariskiLocalAtTarget @Etale.{u} :=
    HasRingHomProperty.instIsZariskiLocalAtTarget (P := @Etale.{u}) (Q := RingHom.Etale)
  refine ExposeXI.exists_homScheme_of_local @Etale fun s ↦ ?_
  obtain ⟨U₁, hs₁, N, _, hN⟩ := hG s
  obtain ⟨U₂, hs₂, M, _, hM⟩ := hH s
  let U : S.Opens := U₁ ⊓ U₂
  have hs : s ∈ U := ⟨hs₁, hs₂⟩
  have hN' : IsSplitBy ((GroupScheme.baseChange U.ι).obj G) N :=
    IsSplitBy.of_comp hN (S.homOfLE (inf_le_left : U ≤ U₁)) (Scheme.homOfLE_ι _ _)
  have hM' : IsSplitBy ((GroupScheme.baseChange U.ι).obj H) M :=
    IsSplitBy.of_comp hM (S.homOfLE (inf_le_right : U ≤ U₂)) (Scheme.homOfLE_ι _ _)
  have : Nonempty U := ⟨⟨s, hs⟩⟩
  have hfg : Group.FG M := by
    rw [← locallyOfFiniteType_diagonalizableGroup_iff (S := U) (M := M)]
    obtain ⟨e⟩ := hM'
    have h₁ : LocallyOfFiniteType ((GroupScheme.baseChange U.ι).obj H).X.hom :=
      inferInstanceAs (LocallyOfFiniteType (pullback.snd H.X.hom U.ι))
    have h₂ : e.inv.hom.hom.left ≫ ((GroupScheme.baseChange U.ι).obj H).X.hom =
        (diagonalizableGroup (U : Scheme.{u}) M).hom := Over.w e.inv.hom.hom
    have h₃ : IsIso e.inv.hom.hom.left :=
      inferInstanceAs (IsIso (((Grp.forget _) ⋙ Over.forget _).map e.inv))
    rw [← h₂]
    infer_instance
  obtain ⟨Y, y, hY, hy⟩ := exists_homScheme_of_split hN' hM'
  exact ⟨U, U.ι, Y, y, inferInstance, ⟨⟨s, hs⟩, rfl⟩, hY, hy⟩

end SGA.SGA3.ExposeVIII
