/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import StacksFrontier.AlgebraicGeometry.Limits.IntegralAffineLimit09YZ
import SGA.Foundations.Limits.EtaleNoetherianModel
import SGA.Foundations.Limits.FibreProductLimit
import SGA.Foundations.Limits.PropertiesLimitSeparated
import SGA.SGA1.ExposeIX.HenselianFiniteDescent

/-!
# SGA 1, Exposé IX, 4.7, the footnote: descent along integral morphisms

IX.4.7 says that a finite surjective morphism of finite presentation is an effective descent morphism for
étale separated schemes of finite type. The footnote says that it is enough that the morphism is
integral (and surjective). This is `isEffectiveDescentMorphism_of_isIntegralHom`.

As SGA suggests, the proof is a limit argument. If `S` is affine, then `S'` is the limit of schemes `E i`
which are finite and of finite presentation over `S` (Stacks 09YZ). The étale scheme `X'` comes
from an étale scheme over some `E i` (EGA IV 8.8.2, 17.7.8), and so do the action and its identities
(`DescentDatum.exists_datum_of_isLimit`). Then we use IX.4.7 for `E i ⟶ S`.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry Opposite
open AlgebraicGeometry.Scheme (fibreProductDiagram fibreProductFst fibreProductSnd fibreProductLift
  fibreProductπ fibreProductDiagram_hom_ext)

namespace SGA.SGA1.ExposeIX

section Limit

variable {J : Type u} [Category.{u} J] [IsCofiltered J] {F G : J ⥤ Scheme.{u}}
  [∀ {i j} (f : i ⟶ j), IsAffineHom (F.map f)] [∀ {i j} (f : i ⟶ j), IsAffineHom (G.map f)]
  [∀ i, CompactSpace (F.obj i)] [∀ i, CompactSpace (G.obj i)]
  [∀ i, QuasiSeparatedSpace (F.obj i)] [∀ i, QuasiSeparatedSpace (G.obj i)]
  {S X E : Scheme.{u}} [IsAffine S] {ak : ∀ k, F.obj k ⟶ G.obj k} {s : ∀ k, G.obj k ⟶ S}
  {e : ∀ k, F.obj k ⟶ X} {γ : ∀ k, G.obj k ⟶ E} {aE : X ⟶ E} [LocallyOfFinitePresentation aE]
  {cF : Cone F} {cG : Cone G} {a : cF.pt ⟶ cG.pt} {g : cG.pt ⟶ S}

include γ aE e in
set_option backward.isDefEq.respectTransparency false in
/-- IX.4.7, footnote, the limit argument: let `G` be a cofiltered diagram of quasi-compact and quasi-separated
schemes over the affine scheme `S`, with affine transition maps, and let `F k ⟶ G k` be the base change of
a morphism of finite presentation `X ⟶ E`. A descent datum on the limit of `F`, relative to the limit of
`G`, comes from a descent datum on `F l` relative to `G l ⟶ S`, for some `l`. -/
theorem DescentDatum.exists_datum_of_isLimit (hcF : IsLimit cF) (hcG : IsLimit cG)
    (hak : ∀ {k l : J} (m : k ⟶ l), F.map m ≫ ak l = ak k ≫ G.map m)
    (hs : ∀ {k l : J} (m : k ⟶ l), G.map m ≫ s l = s k)
    (he : ∀ {k l : J} (m : k ⟶ l), F.map m ≫ e l = e k)
    (hγ : ∀ {k l : J} (m : k ⟶ l), G.map m ≫ γ l = γ k)
    (hsq : ∀ k, IsPullback (e k) (ak k) aE (γ k))
    (hca : ∀ k, cF.π.app k ≫ ak k = a ≫ cG.π.app k) (hcg : ∀ k, cG.π.app k ≫ s k = g)
    (D : DescentDatum g a) :
    ∃ (l : J) (Dl : DescentDatum (s l) (ak l)),
      D.act ≫ cF.π.app l = pullback.lift (pullback.fst (a ≫ g) g ≫ cF.π.app l)
        (pullback.snd (a ≫ g) g ≫ cG.π.app l) (by
          simp only [Category.assoc, hcg, reassoc_of% hca, pullback.condition]) ≫ Dl.act := by
  have : Nonempty J := IsCofiltered.nonempty
  -- the diagrams `P k = F k ×_S G k` and `Q k = P k ×_S G k`
  have hsF {k l : J} (m : k ⟶ l) : F.map m ≫ ak l ≫ s l = ak k ≫ s k := by
    rw [← Category.assoc, hak, Category.assoc, hs]
  let P := fibreProductDiagram (f := fun k ↦ ak k ≫ s k) (g := s) hsF hs
  let p₁ := fibreProductFst (f := fun k ↦ ak k ≫ s k) (g := s) hsF hs
  let p₂ := fibreProductSnd (f := fun k ↦ ak k ≫ s k) (g := s) hsF hs
  have hp₁ {k l : J} (m : k ⟶ l) : P.map m ≫ p₁ l = p₁ k ≫ F.map m :=
    Scheme.fibreProductDiagram_map_fst _ _ _
  have hp₂ {k l : J} (m : k ⟶ l) : P.map m ≫ p₂ l = p₂ k ≫ G.map m :=
    Scheme.fibreProductDiagram_map_snd _ _ _
  have hp (k : J) : p₁ k ≫ ak k ≫ s k = p₂ k ≫ s k := Scheme.fibreProduct_condition _ _ k
  have hsP {k l : J} (m : k ⟶ l) : P.map m ≫ p₂ l ≫ s l = p₂ k ≫ s k := by
    rw [← Category.assoc, hp₂, Category.assoc, hs]
  let Q := fibreProductDiagram (F := P) (f := fun k ↦ p₂ k ≫ s k) (g := s) hsP hs
  let q₁ := fibreProductFst (F := P) (f := fun k ↦ p₂ k ≫ s k) (g := s) hsP hs
  let q₂ := fibreProductSnd (F := P) (f := fun k ↦ p₂ k ≫ s k) (g := s) hsP hs
  have hq₁ {k l : J} (m : k ⟶ l) : Q.map m ≫ q₁ l = q₁ k ≫ P.map m :=
    Scheme.fibreProductDiagram_map_fst _ _ _
  have hq₂ {k l : J} (m : k ⟶ l) : Q.map m ≫ q₂ l = q₂ k ≫ G.map m :=
    Scheme.fibreProductDiagram_map_snd _ _ _
  have hq (k : J) : q₁ k ≫ p₂ k ≫ s k = q₂ k ≫ s k := Scheme.fibreProduct_condition _ _ k
  -- their cones
  have hcF' (k : J) : cF.π.app k ≫ ak k ≫ s k = a ≫ g := by
    rw [← Category.assoc, hca, Category.assoc, hcg]
  let cP := Scheme.fibreProductCone hsF hs cF cG hcF' hcg
  have hcP : IsLimit cP := Scheme.isLimitFibreProductCone hsF hs hcF' hcg hcF hcG
  have hcP₁ (k : J) : cP.π.app k ≫ p₁ k = pullback.fst (a ≫ g) g ≫ cF.π.app k :=
    Scheme.fibreProductπ_fst _ _ _ _ _ _ _
  have hcP₂ (k : J) : cP.π.app k ≫ p₂ k = pullback.snd (a ≫ g) g ≫ cG.π.app k :=
    Scheme.fibreProductπ_snd _ _ _ _ _ _ _
  have hcPs (k : J) : cP.π.app k ≫ p₂ k ≫ s k = pullback.snd (a ≫ g) g ≫ g := by
    rw [← Category.assoc, hcP₂, Category.assoc, hcg]
  let cQ := Scheme.fibreProductCone hsP hs cP cG hcPs hcg
  have hcQ : IsLimit cQ := Scheme.isLimitFibreProductCone hsP hs hcPs hcg hcP hcG
  have hcQ₁ (k : J) : cQ.π.app k ≫ q₁ k =
      pullback.fst (pullback.snd (a ≫ g) g ≫ g) g ≫ cP.π.app k :=
    Scheme.fibreProductπ_fst _ _ _ _ _ _ _
  have hcQ₂ (k : J) : cQ.π.app k ≫ q₂ k =
      pullback.snd (pullback.snd (a ≫ g) g ≫ g) g ≫ cG.π.app k :=
    Scheme.fibreProductπ_snd _ _ _ _ _ _ _
  -- finiteness conditions
  have haP : ∀ {i j : J} (f : i ⟶ j), IsAffineHom (P.map f) :=
    fun f ↦ Scheme.isAffineHom_fibreProductDiagram_map _ _ f
  have hkP : ∀ i, CompactSpace (P.obj i) := Scheme.compactSpace_fibreProductDiagram_obj _ _
  have hsepP : ∀ i, QuasiSeparatedSpace (P.obj i) :=
    Scheme.quasiSeparatedSpace_fibreProductDiagram_obj _ _
  have haQ : ∀ {i j : J} (f : i ⟶ j), IsAffineHom (Q.map f) :=
    fun f ↦ Scheme.isAffineHom_fibreProductDiagram_map _ _ f
  have hkQ : ∀ i, CompactSpace (Q.obj i) := Scheme.compactSpace_fibreProductDiagram_obj _ _
  -- the morphisms from the limits to `X` and `E`
  let j₀ : J := Classical.arbitrary J
  let e' : cF.pt ⟶ X := cF.π.app j₀ ≫ e j₀
  let γ' : cG.pt ⟶ E := cG.π.app j₀ ≫ γ j₀
  have he' (k : J) : cF.π.app k ≫ e k = e' := by
    let m := IsCofiltered.min k j₀
    rw [← cF.w (IsCofiltered.minToLeft k j₀), Category.assoc, he, ← he (IsCofiltered.minToRight k j₀),
      ← Category.assoc, cF.w]
  have hγ' (k : J) : cG.π.app k ≫ γ k = γ' := by
    rw [← cG.w (IsCofiltered.minToLeft k j₀), Category.assoc, hγ, ← hγ (IsCofiltered.minToRight k j₀),
      ← Category.assoc, cG.w]
  have hea : e' ≫ aE = a ≫ γ' := by
    rw [Category.assoc, (hsq j₀).w, ← Category.assoc, hca, Category.assoc]
  -- the action descends to some `k`
  let tP : P ⟶ (Functor.const J).obj E :=
    { app := fun k ↦ p₂ k ≫ γ k
      naturality := fun k l m ↦ by
        refine Eq.trans ?_ (Category.comp_id _).symm
        rw [← Category.assoc, hp₂, Category.assoc, hγ] }
  obtain ⟨k, b, hbc, hb⟩ := Scheme.exists_π_app_comp_eq_of_locallyOfFinitePresentation P tP aE cP hcP
    (D.act ≫ e') (by
      ext k
      change cP.π.app k ≫ p₂ k ≫ γ k = (D.act ≫ e') ≫ aE
      rw [Category.assoc, hea, reassoc_of% D.act_comp, ← Category.assoc, hcP₂, Category.assoc, hγ'])
  replace hb : b ≫ aE = p₂ k ≫ γ k := hb
  -- the action at each level `l` over `k`
  have hA {l : J} (m : l ⟶ k) : (P.map m ≫ b) ≫ aE = p₂ l ≫ γ l := by
    rw [Category.assoc, hb, ← Category.assoc, hp₂, Category.assoc, hγ]
  let A {l : J} (m : l ⟶ k) : P.obj l ⟶ F.obj l := (hsq l).lift (P.map m ≫ b) (p₂ l) (hA m)
  have hA₁ {l : J} (m : l ⟶ k) : A m ≫ e l = P.map m ≫ b := (hsq l).lift_fst _ _ _
  have hA₂ {l : J} (m : l ⟶ k) : A m ≫ ak l = p₂ l := (hsq l).lift_snd _ _ _
  have hAnat {l l' : J} (m : l ⟶ k) (m' : l' ⟶ l) :
      P.map m' ≫ A m = A (m' ≫ m) ≫ F.map m' := by
    refine (hsq l).hom_ext ?_ ?_
    · rw [Category.assoc, hA₁, Category.assoc, he, hA₁, P.map_comp, Category.assoc]
    · rw [Category.assoc, hA₂, Category.assoc, hak, reassoc_of% (hA₂ (m' ≫ m)), hp₂]
  have hcPA {l : J} (m : l ⟶ k) : cP.π.app l ≫ A m = D.act ≫ cF.π.app l := by
    refine (hsq l).hom_ext ?_ ?_
    · rw [Category.assoc, hA₁, ← Category.assoc, cP.w, hbc, Category.assoc, he']
    · rw [Category.assoc, hA₂, hcP₂, Category.assoc, hca, reassoc_of% D.act_comp]
  -- the diagonal `x ↦ (x, a(x))`
  let δ (l : J) : F.obj l ⟶ P.obj l := fibreProductLift _ _ (𝟙 _) (ak l) (Category.id_comp _)
  have hδ₁ (l : J) : δ l ≫ p₁ l = 𝟙 _ := Scheme.fibreProductLift_fst _ _ _ _ _
  have hδ₂ (l : J) : δ l ≫ p₂ l = ak l := Scheme.fibreProductLift_snd _ _ _ _ _
  have hδnat {l l' : J} (m : l' ⟶ l) : F.map m ≫ δ l = δ l' ≫ P.map m := by
    refine fibreProductDiagram_hom_ext ?_ ?_
    · change (F.map m ≫ δ l) ≫ p₁ l = (δ l' ≫ P.map m) ≫ p₁ l
      rw [Category.assoc, hδ₁, Category.assoc, hp₁, reassoc_of% (hδ₁ l'), Category.comp_id]
    · change (F.map m ≫ δ l) ≫ p₂ l = (δ l' ≫ P.map m) ≫ p₂ l
      rw [Category.assoc, hδ₂, Category.assoc, hp₂, reassoc_of% (hδ₂ l'), hak]
  have hcδ (l : J) : cF.π.app l ≫ δ l = pullback.lift (𝟙 _) a (by simp) ≫ cP.π.app l := by
    refine fibreProductDiagram_hom_ext ?_ ?_
    · change (cF.π.app l ≫ δ l) ≫ p₁ l = (_ ≫ cP.π.app l) ≫ p₁ l
      rw [Category.assoc, hδ₁, Category.assoc, hcP₁, pullback.lift_fst_assoc _ _ _]
      exact (Category.comp_id _).trans (Category.id_comp _).symm
    · change (cF.π.app l ≫ δ l) ≫ p₂ l = (_ ≫ cP.π.app l) ≫ p₂ l
      rw [Category.assoc, hδ₂, Category.assoc, hcP₂, pullback.lift_snd_assoc _ _ _, hca]
  -- the two morphisms `(x, s₁, s₂) ↦ (x s₁, s₂)` and `(x, s₁, s₂) ↦ (x, s₂)`
  let u₁ {l : J} (m : l ⟶ k) : Q.obj l ⟶ P.obj l := fibreProductLift _ _ (q₁ l ≫ A m) (q₂ l) (by
    rw [Category.assoc, reassoc_of% (hA₂ m), hq])
  have hu₁₁ {l : J} (m : l ⟶ k) : u₁ m ≫ p₁ l = q₁ l ≫ A m :=
    Scheme.fibreProductLift_fst _ _ _ _ _
  have hu₁₂ {l : J} (m : l ⟶ k) : u₁ m ≫ p₂ l = q₂ l := Scheme.fibreProductLift_snd _ _ _ _ _
  let u₂ (l : J) : Q.obj l ⟶ P.obj l := fibreProductLift _ _ (q₁ l ≫ p₁ l) (q₂ l) (by
    rw [Category.assoc, hp, hq])
  have hu₂₁ (l : J) : u₂ l ≫ p₁ l = q₁ l ≫ p₁ l := Scheme.fibreProductLift_fst _ _ _ _ _
  have hu₂₂ (l : J) : u₂ l ≫ p₂ l = q₂ l := Scheme.fibreProductLift_snd _ _ _ _ _
  have hu₁nat {l l' : J} (m : l ⟶ k) (m' : l' ⟶ l) :
      Q.map m' ≫ u₁ m = u₁ (m' ≫ m) ≫ P.map m' := by
    refine fibreProductDiagram_hom_ext ?_ ?_
    · change (Q.map m' ≫ u₁ m) ≫ p₁ l = (u₁ (m' ≫ m) ≫ P.map m') ≫ p₁ l
      rw [Category.assoc, hu₁₁, reassoc_of% (hq₁ m'), hAnat, Category.assoc, hp₁,
        reassoc_of% (hu₁₁ (m' ≫ m))]
    · change (Q.map m' ≫ u₁ m) ≫ p₂ l = (u₁ (m' ≫ m) ≫ P.map m') ≫ p₂ l
      rw [Category.assoc, hu₁₂, hq₂, Category.assoc, hp₂, reassoc_of% (hu₁₂ (m' ≫ m))]
  have hu₂nat {l l' : J} (m' : l' ⟶ l) : Q.map m' ≫ u₂ l = u₂ l' ≫ P.map m' := by
    refine fibreProductDiagram_hom_ext ?_ ?_
    · change (Q.map m' ≫ u₂ l) ≫ p₁ l = (u₂ l' ≫ P.map m') ≫ p₁ l
      rw [Category.assoc, hu₂₁, reassoc_of% (hq₁ m'), hp₁, Category.assoc, hp₁,
        reassoc_of% (hu₂₁ l')]
    · change (Q.map m' ≫ u₂ l) ≫ p₂ l = (u₂ l' ≫ P.map m') ≫ p₂ l
      rw [Category.assoc, hu₂₂, hq₂, Category.assoc, hp₂, reassoc_of% (hu₂₂ l')]
  have hcu₁ : cQ.π.app k ≫ u₁ (𝟙 k) = pullback.lift (f := a ≫ g) (g := g)
        (pullback.fst (pullback.snd (a ≫ g) g ≫ g) g ≫ D.act)
        (pullback.snd (pullback.snd (a ≫ g) g ≫ g) g)
        (by rw [Category.assoc, reassoc_of% D.act_comp, pullback.condition]) ≫ cP.π.app k := by
    refine fibreProductDiagram_hom_ext ?_ ?_
    · change (cQ.π.app k ≫ u₁ (𝟙 k)) ≫ p₁ k = (_ ≫ cP.π.app k) ≫ p₁ k
      rw [Category.assoc, hu₁₁, Category.assoc, hcP₁, pullback.lift_fst_assoc _ _ _,
        ← Category.assoc, hcQ₁, Category.assoc, hcPA, Category.assoc]
    · change (cQ.π.app k ≫ u₁ (𝟙 k)) ≫ p₂ k = (_ ≫ cP.π.app k) ≫ p₂ k
      rw [Category.assoc, hu₁₂, Category.assoc, hcP₂, pullback.lift_snd_assoc _ _ _, hcQ₂]
  have hcu₂ : cQ.π.app k ≫ u₂ k = pullback.lift (f := a ≫ g) (g := g)
        (pullback.fst (pullback.snd (a ≫ g) g ≫ g) g ≫ pullback.fst (a ≫ g) g)
        (pullback.snd (pullback.snd (a ≫ g) g ≫ g) g)
        (by simp only [Category.assoc, pullback.condition]) ≫ cP.π.app k := by
    refine fibreProductDiagram_hom_ext ?_ ?_
    · change (cQ.π.app k ≫ u₂ k) ≫ p₁ k = (_ ≫ cP.π.app k) ≫ p₁ k
      rw [Category.assoc, hu₂₁, Category.assoc, hcP₁, pullback.lift_fst_assoc _ _ _,
        ← Category.assoc, hcQ₁, Category.assoc, hcP₁, Category.assoc]
    · change (cQ.π.app k ≫ u₂ k) ≫ p₂ k = (_ ≫ cP.π.app k) ≫ p₂ k
      rw [Category.assoc, hu₂₂, Category.assoc, hcP₂, pullback.lift_snd_assoc _ _ _, hcQ₂]
  -- the identities hold at some level
  let tF : F ⟶ (Functor.const J).obj E :=
    { app := fun k ↦ ak k ≫ γ k
      naturality := fun k l m ↦ by
        refine Eq.trans ?_ (Category.comp_id _).symm
        rw [← Category.assoc, hak, Category.assoc, hγ] }
  obtain ⟨l₂, g₂, h₂⟩ := Scheme.exists_hom_comp_eq_comp_of_locallyOfFiniteType F tF aE cF hcF
    (i := k) (δ k ≫ b) (e k) (by
      change ak k ≫ γ k = _
      rw [Category.assoc, hb, reassoc_of% (hδ₂ k)]) (hsq k).w.symm (by
      rw [← Category.assoc, hcδ, Category.assoc, hbc, ← Category.assoc, he']
      rw [show pullback.lift (𝟙 _) a (by simp) ≫ D.act = 𝟙 cF.pt from D.unit]
      exact Category.id_comp _)
  let tQ : Q ⟶ (Functor.const J).obj E :=
    { app := fun k ↦ q₂ k ≫ γ k
      naturality := fun k l m ↦ by
        refine Eq.trans ?_ (Category.comp_id _).symm
        rw [← Category.assoc, hq₂, Category.assoc, hγ] }
  obtain ⟨l₃, g₃, h₃⟩ := Scheme.exists_hom_comp_eq_comp_of_locallyOfFiniteType Q tQ aE cQ hcQ
    (i := k) (u₁ (𝟙 k) ≫ b) (u₂ k ≫ b) (by
      change q₂ k ≫ γ k = _
      rw [Category.assoc, hb, reassoc_of% (hu₁₂ (𝟙 k))]) (by
      change q₂ k ≫ γ k = _
      rw [Category.assoc, hb, reassoc_of% (hu₂₂ k)]) (by
      refine ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ b) hcu₁).trans
        (Category.assoc _ _ _))).trans (Eq.trans ?_ ((Category.assoc _ _ _).symm.trans
          ((congrArg (· ≫ b) hcu₂).trans (Category.assoc _ _ _))).symm)
      rw [hbc]
      exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ e') D.assoc).trans
        (Category.assoc _ _ _)))
  obtain ⟨l, i₂, i₃, hi⟩ := IsCofiltered.cospan g₂ g₃
  let m : l ⟶ k := i₂ ≫ g₂
  have H₂ : F.map m ≫ δ k ≫ b = e l := by
    rw [F.map_comp, Category.assoc, h₂, ← Category.assoc, ← F.map_comp, he]
  have H₃ : Q.map m ≫ u₁ (𝟙 k) ≫ b = Q.map m ≫ u₂ k ≫ b := by
    rw [show m = i₃ ≫ g₃ from hi, Q.map_comp, Category.assoc, h₃, Category.assoc]
  have hu₁id {l : J} (m : l ⟶ k) : u₁ m ≫ P.map m = Q.map m ≫ u₁ (𝟙 k) := by
    have := hu₁nat (𝟙 k) m
    rw [Category.comp_id] at this
    exact this.symm
  let Dl : DescentDatum (s l) (ak l) :=
    { act := A m
      act_comp := hA₂ m
      unit := by
        change δ l ≫ A m = 𝟙 _
        refine (hsq l).hom_ext ?_ ?_
        · rw [Category.assoc, hA₁, ← Category.assoc, ← hδnat, Category.assoc, H₂, Category.id_comp]
        · rw [Category.assoc, hA₂, hδ₂, Category.id_comp]
      assoc := by
        change u₁ m ≫ A m = u₂ l ≫ A m
        refine (hsq l).hom_ext ?_ ?_
        · rw [Category.assoc, hA₁, ← Category.assoc, hu₁id, Category.assoc, H₃, Category.assoc, hA₁,
            ← Category.assoc, hu₂nat, Category.assoc]
        · rw [Category.assoc, hA₂, hu₁₂, Category.assoc, hA₂, hu₂₂] }
  exact ⟨l, Dl, (hcPA m).symm⟩

end Limit

section Integral

set_option backward.isDefEq.respectTransparency false in
/-- IX.4.7, footnote, over an affine base: let `E` be a cofiltered diagram of quasi-compact and
quasi-separated schemes over the affine scheme `S`, with affine transition maps. If every `E i ⟶ S` is an
effective descent morphism for étale separated schemes of finite type, then each descent datum on
such a scheme over the limit of `E` is effective. -/
theorem DescentDatum.isEffective_of_isLimit_of_const {I : Type u} [Category.{u} I] [IsCofiltered I]
    {E : I ⥤ Scheme.{u}} [∀ {i j} (f : i ⟶ j), IsAffineHom (E.map f)] [∀ i, CompactSpace (E.obj i)]
    [∀ i, QuasiSeparatedSpace (E.obj i)] {c : Cone E} {S : Scheme.{u}} [IsAffine S] (hc : IsLimit c)
    {s : ∀ i, E.obj i ⟶ S} (hs : ∀ {i j : I} (k : i ⟶ j), E.map k ≫ s j = s i) {g : c.pt ⟶ S}
    (hg : ∀ i, c.π.app i ≫ s i = g)
    (heff : ∀ i, IsEffectiveDescentMorphism (s i) etaleSeparatedFiniteType)
    {X' : Scheme.{u}} {a : X' ⟶ c.pt} (D : DescentDatum g a) (ha : etaleSeparatedFiniteType a) :
    D.IsEffective @Etale := by
  have : Etale a := ha.1.1
  have : IsSeparated a := ha.1.2
  have : QuasiCompact a := ha.2
  -- a model of `X'`
  obtain ⟨j, Xj, aj, e, hX, haj⟩ : ∃ (j : I) (Xj : Scheme.{u}) (aj : Xj ⟶ E.obj j) (e : X' ⟶ Xj),
      IsPullback e a aj (c.π.app j) ∧ etaleSeparatedFiniteType aj := by
    obtain ⟨j, Xj, qj, e, _, _, _, h⟩ :=
      Scheme.exists_isPullback_of_isLimit_of_locallyOfFinitePresentation hc a
    obtain ⟨k, m, hk⟩ := Scheme.limitDescends_etale E c hc qj e a h ‹_›
    let l : Over j := Over.mk m
    have h' := Scheme.isPullback_baseChangeCone h l
    have : QuasiCompact (pullback.snd qj (E.map m)) := inferInstance
    have : QuasiSeparated (pullback.snd qj (E.map m)) := inferInstance
    obtain ⟨k', m', hk'⟩ := Scheme.limitDescends_isSeparated E c hc (pullback.snd qj (E.map m)) _ a h' ‹_›
    have h'' := Scheme.isPullback_baseChangeCone h' (Over.mk m')
    exact ⟨k', _, pullback.snd (pullback.snd qj (E.map m)) (E.map m'), _, h'',
      ⟨⟨inferInstance, hk'⟩, inferInstance⟩⟩
  have : Etale aj := haj.1.1
  have : IsSeparated aj := haj.1.2
  have : QuasiCompact aj := haj.2
  let F := Scheme.baseChangeDiagramOver E aj
  let cF : Cone F := Scheme.baseChangeConeOver hX
  have hcF : IsLimit cF := Scheme.isLimitBaseChangeConeOver hc hX
  let G : Over j ⥤ Scheme.{u} := Over.forget j ⋙ E
  let cG : Cone G := c.whisker (Over.forget j)
  have hcG : IsLimit cG := (Functor.Initial.isLimitWhiskerEquiv (Over.forget j) c).symm hc
  have : ∀ {i j} (f : i ⟶ j), IsAffineHom (F.map f) := fun f ↦ inferInstance
  have : ∀ {i j} (f : i ⟶ j), IsAffineHom (G.map f) := fun f ↦ inferInstanceAs (IsAffineHom (E.map _))
  have : ∀ k, CompactSpace (F.obj k) := Scheme.compactSpace_baseChangeDiagram aj
  have : ∀ k, QuasiSeparatedSpace (F.obj k) := Scheme.quasiSeparatedSpace_baseChangeDiagram aj
  have : ∀ k, CompactSpace (G.obj k) := fun k ↦ inferInstanceAs (CompactSpace (E.obj k.left))
  have : ∀ k, QuasiSeparatedSpace (G.obj k) :=
    fun k ↦ inferInstanceAs (QuasiSeparatedSpace (E.obj k.left))
  let ak (k : Over j) : F.obj k ⟶ G.obj k := pullback.snd aj (E.map k.hom)
  have hca (k : Over j) : cF.π.app k ≫ ak k = a ≫ cG.π.app k := pullback.lift_snd _ _ _
  obtain ⟨l, Dl, hDl⟩ := DescentDatum.exists_datum_of_isLimit (F := F) (G := G) (cF := cF) (cG := cG)
    (ak := ak) (s := fun k ↦ s k.left) (e := fun k ↦ pullback.fst aj (E.map k.hom))
    (γ := fun k ↦ E.map k.hom) (aE := aj) hcF hcG (fun m ↦ pullback.lift_snd _ _ _)
    (fun m ↦ hs m.left) (fun m ↦ (pullback.lift_fst _ _ _).trans (Category.comp_id _))
    (fun m ↦ by rw [show G.map m = E.map m.left from rfl, ← E.map_comp, Over.w m])
    (fun k ↦ IsPullback.of_hasPullback _ _) hca (fun k ↦ hg k.left) D
  obtain ⟨Y, b, v, hb, hv, hact⟩ := (heff l.left).2 (ak l) Dl
    (MorphismProperty.pullback_snd (P := etaleSeparatedFiniteType) _ _ haj)
  have hsq : IsPullback (cF.π.app l) a (ak l) (c.π.app l.left) := Scheme.isPullback_baseChangeCone hX l
  refine ⟨Y, b, cF.π.app l ≫ v, hb.1.1, ?_, ?_⟩
  · have := hsq.paste_horiz hv
    rwa [hg] at this
  · rw [← Category.assoc, hDl, Category.assoc, hact, pullback.lift_fst_assoc _ _ _, Category.assoc]

variable {S' S X' : Scheme.{u}} {g : S' ⟶ S} {a : X' ⟶ S'} [IsIntegralHom g] [Surjective g]

set_option backward.isDefEq.respectTransparency false in
/-- IX.4.7, footnote: let `g : S' ⟶ S` be integral and surjective. Every descent datum relative to `g` on an
étale, separated `S'`-scheme of finite type is effective. -/
theorem DescentDatum.isEffective_of_isIntegralHom (D : DescentDatum g a)
    (ha : etaleSeparatedFiniteType a) : D.IsEffective etaleSeparatedFiniteType := by
  refine D.isEffective_etaleSeparatedFiniteType_of_etale ha ?_
  rw [D.isEffective_iff_forall_baseChange (fun U : S.affineOpens ↦ U.1)
    (iSup_affineOpens_eq_top S)]
  intro U
  have : IsAffine U.1.toScheme := U.2
  let g' := pullback.snd g U.1.ι
  have : IsIntegralHom g' := MorphismProperty.pullback_snd _ _ ‹_›
  have : Surjective g' := MorphismProperty.pullback_snd _ _ ‹_›
  obtain ⟨L⟩ := nonempty_integralLimitPresentation_of_isAffine g'
  let _ := L.indexPreorder
  have := L.indexNonempty
  have := L.indexDirected
  let s (i : L.indexTypeᵒᵖ) : L.diagram.obj i ⟶ U.1.toScheme := L.structureMap.app i
  have hs (i : L.indexTypeᵒᵖ) : IsFinite (s i) := L.stageFinite i
  have hs' (i : L.indexTypeᵒᵖ) : LocallyOfFinitePresentation (s i) := (L.stageFinitePresentation i).1
  have hs'' (i : L.indexTypeᵒᵖ) : Surjective (s i) := by
    have : Surjective (L.limitCone.app i ≫ s i) := by
      rw [show L.limitCone.app i ≫ s i = g' from (L.compatible i).symm]
      exact ‹Surjective g'›
    exact .of_comp (L.limitCone.app i) _
  have haff (i : L.indexTypeᵒᵖ) : IsAffine (L.diagram.obj i) := isAffine_of_isAffineHom (s i)
  exact DescentDatum.isEffective_of_isLimit_of_const (E := L.diagram) (c := Cone.mk _ L.limitCone)
    L.isLimit (s := s) (fun k ↦ (L.structureMap.naturality k).trans
      (Category.comp_id _)) (g := g') (fun i ↦ (L.compatible i).symm)
    (fun i ↦ isEffectiveDescentMorphism_of_isFinite_of_locallyOfFinitePresentation (s i))
    (D.baseChange U.1.ι) (MorphismProperty.pullback_snd (P := etaleSeparatedFiniteType) _ _ ha)

variable (g) in
/-- IX.4.7, footnote: an integral surjective morphism is an effective descent morphism for étale
separated schemes of finite type. -/
theorem isEffectiveDescentMorphism_of_isIntegralHom :
    IsEffectiveDescentMorphism g etaleSeparatedFiniteType :=
  ⟨isDescentMorphism_of_le_etale etaleSeparatedFiniteType_le_etale, fun _ _ D ha ↦
    D.isEffective_of_isIntegralHom ha⟩

end Integral

end SGA.SGA1.ExposeIX
