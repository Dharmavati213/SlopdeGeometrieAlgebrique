/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.Cohomology.DerivedBaseChange
import StacksFrontier.Algebra.Homology.RightDerivedDelta

/-!
# The map from the cohomology of `G P` to `Rᵖ G (Z)`, for a resolution `P` of `Z`

Let `G : A ⥤ B` be an additive functor and `P` a resolution of `Z` (not necessarily by injective objects). For every
`f : Z ⟶ Y` there is a map `Hᵖ(G P) ⟶ Rᵖ G (Y)` (`ExactResolution.toRightDerived`). It is natural in `P` and `Y`.
It commutes with the connecting maps of a short exact sequence of resolutions (`ExactResolution.toRightDerived_delta`).
-/

noncomputable section

namespace CategoryTheory

open Limits Category

variable {A : Type*} [Category* A] [Abelian A] {B : Type*} [Category* B] [Abelian B]

/-- An injective resolution, as a resolution. -/
abbrev InjectiveResolution.toExactResolution {Y : A} (J : InjectiveResolution Y) : ExactResolution Y where
  cocomplex := J.cocomplex
  ι := J.aug
  mono := inferInstance
  w := J.aug_d
  exact₀ := J.exact₀
  exact_succ := J.exact_succ

namespace ExactResolution

variable {Z Y W : A} (P : ExactResolution Z) (G : A ⥤ B) [G.Additive] [HasInjectiveResolutions A]

/-- The map `Hᵖ(G P) ⟶ Rᵖ G (Y)` given by `f : Z ⟶ Y` and by an extension of `f` to a map from `P` to an injective
resolution `J` of `Y`. -/
def toRightDerivedOf (J : InjectiveResolution Y) (φ : P.cocomplex ⟶ J.cocomplex) (p : ℕ) :
    ((G.mapHomologicalComplex (.up ℕ)).obj P.cocomplex).homology p ⟶ (G.rightDerived p).obj Y :=
  HomologicalComplex.homologyMap ((G.mapHomologicalComplex _).map φ) p ≫ (J.isoRightDerivedObj' G p).inv

/-- The map `Hᵖ(G P) ⟶ Rᵖ G (Y)` given by `f : Z ⟶ Y`. -/
def toRightDerived (f : Z ⟶ Y) (p : ℕ) :
    ((G.mapHomologicalComplex (.up ℕ)).obj P.cocomplex).homology p ⟶ (G.rightDerived p).obj Y :=
  P.toRightDerivedOf G (injectiveResolution Y) (P.desc _ f) p

variable {P G}

/-- If two maps agree on `Z`, they give the same map on cohomology. -/
lemma toRightDerivedOf_congr (J : InjectiveResolution Y) {φ ψ : P.cocomplex ⟶ J.cocomplex}
    (h : P.ι ≫ φ.f 0 = P.ι ≫ ψ.f 0) (p : ℕ) :
    P.toRightDerivedOf G J φ p = P.toRightDerivedOf G J ψ p := by
  rw [toRightDerivedOf, toRightDerivedOf,
    (G.mapHomotopy (P.descHomotopy J φ ψ h)).homologyMap_eq p]

lemma toRightDerivedOf_map (J : InjectiveResolution Y) (K : InjectiveResolution W) (f : Y ⟶ W)
    (φ : P.cocomplex ⟶ J.cocomplex) (τ : J.cocomplex ⟶ K.cocomplex) (hτ : J.aug ≫ τ.f 0 = f ≫ K.aug) (p : ℕ) :
    P.toRightDerivedOf G J φ p ≫ (G.rightDerived p).map f = P.toRightDerivedOf G K (φ ≫ τ) p := by
  have h : (J.isoRightDerivedObj' G p).inv ≫ (G.rightDerived p).map f =
      HomologicalComplex.homologyMap ((G.mapHomologicalComplex _).map τ) p ≫ (K.isoRightDerivedObj' G p).inv :=
    InjectiveResolution.isoRightDerivedObj_inv_naturality f J K τ hτ G p
  rw [toRightDerivedOf, toRightDerivedOf, assoc, h, Functor.map_comp, HomologicalComplex.homologyMap_comp, assoc]

/-- The map does not depend on the injective resolution. -/
lemma toRightDerived_eq (f : Z ⟶ Y) (J : InjectiveResolution Y) (φ : P.cocomplex ⟶ J.cocomplex)
    (h : P.ι ≫ φ.f 0 = f ≫ J.aug) (p : ℕ) : P.toRightDerived G f p = P.toRightDerivedOf G J φ p := by
  let J₀ := injectiveResolution Y
  let τ : J₀.cocomplex ⟶ J.cocomplex := J₀.toExactResolution.desc J (𝟙 Y)
  have hτ : J₀.aug ≫ τ.f 0 = 𝟙 Y ≫ J.aug := J₀.toExactResolution.ι_desc J (𝟙 Y)
  have h₁ := toRightDerivedOf_map (G := G) J₀ J (𝟙 Y) (P.desc J₀ f) τ hτ p
  rw [Functor.map_id, comp_id] at h₁
  refine h₁.trans (toRightDerivedOf_congr J ?_ p)
  rw [HomologicalComplex.comp_f, ← assoc, P.ι_desc, assoc, hτ, id_comp, h]

lemma toRightDerived_map (f : Z ⟶ Y) (g : Y ⟶ W) (p : ℕ) :
    P.toRightDerived G f p ≫ (G.rightDerived p).map g = P.toRightDerived G (f ≫ g) p := by
  let J := injectiveResolution Y
  let K := injectiveResolution W
  let τ : J.cocomplex ⟶ K.cocomplex := J.toExactResolution.desc K g
  have hτ : J.aug ≫ τ.f 0 = g ≫ K.aug := J.toExactResolution.ι_desc K g
  refine (toRightDerivedOf_map J K g (P.desc J f) τ hτ p).trans (toRightDerived_eq (f ≫ g) K _ ?_ p).symm
  rw [HomologicalComplex.comp_f, ← assoc, P.ι_desc, assoc, hτ, assoc]

/-- Naturality of the map in the resolution. -/
lemma homologyMap_toRightDerived {Z' : A} {P' : ExactResolution Z'} (u : Z ⟶ Z')
    (ψ : P.cocomplex ⟶ P'.cocomplex) (hψ : P.ι ≫ ψ.f 0 = u ≫ P'.ι) (f : Z' ⟶ Y) (p : ℕ) :
    HomologicalComplex.homologyMap ((G.mapHomologicalComplex _).map ψ) p ≫ P'.toRightDerived G f p =
      P.toRightDerived G (u ≫ f) p := by
  let J := injectiveResolution Y
  have h : P.ι ≫ (ψ ≫ P'.desc J f).f 0 = (u ≫ f) ≫ J.aug := by
    rw [HomologicalComplex.comp_f, reassoc_of% hψ, P'.ι_desc, assoc]
  rw [toRightDerived_eq (u ≫ f) J _ h, toRightDerived, toRightDerivedOf, toRightDerivedOf, ← assoc,
    ← HomologicalComplex.homologyMap_comp, ← Functor.map_comp]

/-- For an injective resolution, the map is the usual isomorphism. -/
lemma toRightDerived_toExactResolution (J : InjectiveResolution Y) (p : ℕ) :
    J.toExactResolution.toRightDerived G (𝟙 Y) p = (J.isoRightDerivedObj' G p).inv := by
  rw [toRightDerived_eq (P := J.toExactResolution) (𝟙 Y) J (𝟙 J.cocomplex)
    ((comp_id _).trans (id_comp _).symm)]
  have e : (G.mapHomologicalComplex (.up ℕ)).map (𝟙 J.cocomplex) = 𝟙 _ := Functor.map_id _ _
  refine (congrArg (fun t ↦ HomologicalComplex.homologyMap t p ≫ (J.isoRightDerivedObj' G p).inv) e).trans ?_
  exact (congrArg (· ≫ (J.isoRightDerivedObj' G p).inv) (HomologicalComplex.homologyMap_id _ _)).trans
    (id_comp _)

end ExactResolution

section Delta

open Stacks.Cohomology.RightDerivedDelta

variable {S : ShortComplex A} (P₁ : ExactResolution S.X₁) (P₂ : ExactResolution S.X₂)
  (P₃ : ExactResolution S.X₃) (f : P₁.cocomplex ⟶ P₂.cocomplex) (g : P₂.cocomplex ⟶ P₃.cocomplex)
  (w : f ≫ g = 0) (hP : (ShortComplex.mk f g w).ShortExact) (hf : P₁.ι ≫ f.f 0 = S.f ≫ P₂.ι)
  (hg : P₂.ι ≫ g.f 0 = S.g ≫ P₃.ι)

include hP hf hg in
/-- A short exact sequence of resolutions maps to a short exact sequence of injective resolutions. -/
lemma ExactResolution.exists_map_horseshoe [Epi S.g] (H : Horseshoe S) :
    ∃ (τ₁ : P₁.cocomplex ⟶ H.J₁.cocomplex) (τ₂ : P₂.cocomplex ⟶ H.J₂.cocomplex)
      (τ₃ : P₃.cocomplex ⟶ H.J₃.cocomplex), f ≫ τ₂ = τ₁ ≫ H.f ∧ g ≫ τ₃ = τ₂ ≫ H.g ∧
        P₁.ι ≫ τ₁.f 0 = 𝟙 _ ≫ H.J₁.aug ∧ P₃.ι ≫ τ₃.f 0 = 𝟙 _ ≫ H.J₃.aug := by
  let τ₁ := P₁.desc H.J₁ (𝟙 _)
  let τ := P₂.desc H.J₂ (𝟙 _)
  have hH₁ : H.J₁.aug ≫ H.f.f 0 = S.f ≫ H.J₂.aug := H.comm₁
  have hH₂ : H.J₂.aug ≫ H.g.f 0 = S.g ≫ H.J₃.aug := H.comm₂
  have e : P₁.ι ≫ (f ≫ τ).f 0 = P₁.ι ≫ (τ₁ ≫ H.f).f 0 := by
    rw [HomologicalComplex.comp_f, HomologicalComplex.comp_f, reassoc_of% hf, P₂.ι_desc,
      ← assoc P₁.ι, P₁.ι_desc, id_comp, id_comp, hH₁]
  let h : Homotopy (f ≫ τ) (τ₁ ≫ H.f) := P₁.descHomotopy H.J₂ _ _ e
  have hmono (i : ℕ) : Mono (f.f i) :=
    ((HomologicalComplex.shortExact_iff_degreewise_shortExact _).mp hP i).mono_f
  let k : ∀ i j, P₂.cocomplex.X i ⟶ H.J₂.cocomplex.X j :=
    fun i j ↦ Injective.factorThru (h.hom i j) (f.f i)
  have hk : f ≫ Homotopy.nullHomotopicMap k = Homotopy.nullHomotopicMap h.hom := by
    rw [Homotopy.comp_nullHomotopicMap]
    congr 1
    funext i j
    exact Injective.comp_factorThru _ _
  let τ₂ := τ - Homotopy.nullHomotopicMap k
  have h₁ : f ≫ τ₂ = τ₁ ≫ H.f := by
    rw [Preadditive.comp_sub, hk]
    ext i
    have := h.comm i
    rw [HomologicalComplex.sub_f_apply, this]
    exact add_sub_cancel_left _ _
  have hι : P₂.ι ≫ τ₂.f 0 = H.J₂.aug := by
    have h₀ : P₂.ι ≫ (Homotopy.nullHomotopicMap k).f 0 = 0 := by
      change P₂.ι ≫ (dNext 0 k + prevD 0 k) = 0
      have hp : prevD 0 k = 0 := by
        rw [prevD_eq_toPrev_dTo, HomologicalComplex.dTo_eq_zero _ (by simp), comp_zero]
      rw [hp, add_zero, dNext_eq k (show (ComplexShape.up ℕ).Rel 0 1 from rfl), ← assoc, P₂.w, zero_comp]
    rw [HomologicalComplex.sub_f_apply, Preadditive.comp_sub, h₀, sub_zero, P₂.ι_desc, id_comp]
  have hepi : Epi g := hP.epi_g
  have hd : f ≫ τ₂ ≫ H.g = 0 := by rw [reassoc_of% h₁, H.w, comp_zero]
  let τ₃ : P₃.cocomplex ⟶ H.J₃.cocomplex := hP.exact.desc (τ₂ ≫ H.g) hd
  have h₃ : g ≫ τ₃ = τ₂ ≫ H.g := hP.exact.g_desc (τ₂ ≫ H.g) hd
  refine ⟨τ₁, τ₂, τ₃, h₁, h₃, P₁.ι_desc _ _, ?_⟩
  rw [← cancel_epi S.g, ← assoc, ← hg, assoc, ← HomologicalComplex.comp_f, h₃, HomologicalComplex.comp_f,
    ← assoc, hι, hH₂, id_comp]

variable [HasInjectiveResolutions A] (G : A ⥤ B) [G.Additive]

include hP hf hg in
/-- The maps `Hᵖ(G P) ⟶ Rᵖ G (Z)` commute with the connecting maps of a short exact sequence of resolutions. -/
theorem ExactResolution.toRightDerived_delta [Epi S.g] (H : Horseshoe S)
    (hG : (ShortComplex.mk ((G.mapHomologicalComplex (.up ℕ)).map f) ((G.mapHomologicalComplex (.up ℕ)).map g)
      (by rw [← Functor.map_comp, w, Functor.map_zero])).ShortExact) (n : ℕ) :
    P₃.toRightDerived G (𝟙 _) n ≫ H.delta G n =
      hG.δ n (n + 1) (ComplexShape.up_rel_succ n) ≫ P₁.toRightDerived G (𝟙 _) (n + 1) := by
  obtain ⟨τ₁, τ₂, τ₃, h₁, h₃, hι₁, hι₃⟩ := exists_map_horseshoe P₁ P₂ P₃ f g w hP hf hg H
  rw [toRightDerived_eq _ H.J₃ τ₃ hι₃, toRightDerived_eq _ H.J₁ τ₁ hι₁, toRightDerivedOf, toRightDerivedOf,
    Horseshoe.delta, assoc, Iso.inv_hom_id_assoc, ← assoc, ← assoc]
  congr 1
  exact (HomologicalComplex.HomologySequence.δ_naturality
    { τ₁ := (G.mapHomologicalComplex (.up ℕ)).map τ₁
      τ₂ := (G.mapHomologicalComplex (.up ℕ)).map τ₂
      τ₃ := (G.mapHomologicalComplex (.up ℕ)).map τ₃
      comm₁₂ := by
        change _ ≫ (G.mapHomologicalComplex _).map H.f = (G.mapHomologicalComplex _).map f ≫ _
        rw [← Functor.map_comp, ← Functor.map_comp, h₁]
      comm₂₃ := by
        change _ ≫ (G.mapHomologicalComplex _).map H.g = (G.mapHomologicalComplex _).map g ≫ _
        rw [← Functor.map_comp, ← Functor.map_comp, h₃] }
    hG (H.shortExact_mapSequence G) n (n + 1) (ComplexShape.up_rel_succ n)).symm

end Delta

end CategoryTheory
