/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeIX.PinchingAbstract
import SGA.SGA1.ExposeIX.PinchingData

/-!
# SGA 1, IX.5.4: the fibre functors and paths, for schemes

`abstractPinchingOfPoints` makes the data of `AbstractPinching` for the étale coverings of `S'`,
`S''`, `S'''`. The fibre functors are arbitrary functors with an identification with geometric
points, and the canonical isomorphisms between them are characterized by what they do on geometric
points (`IsBaseChangeIso`). So the kernel never has to unfold a fibre functor.
-/

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry PreGaloisCategory

namespace SGA.SGA1.ExposeIX

open ExposeV (FEt etaleFundamentalGroup finiteEtaleHom)

section BaseChange

variable {T T' W : Scheme.{u}}

/-- Let `F'` and `F` be fibre functors at geometric points `t` and `f ∘ t`, described by geometric
points (`e'`, `e`). An isomorphism `β : F' ∘ f^• ≅ F` is the canonical one if it composes geometric
points with the projection `f^• X ⟶ X`. -/
def IsBaseChangeIso (f : T ⟶ T') {t : W ⟶ T} {s : W ⟶ T'} {F' : FEt T ⥤ FintypeCat.{u}}
    {F : FEt T' ⥤ FintypeCat.{u}} (e' : F' ⋙ FintypeCat.incl ≅ ExposeV.geometricPoints t)
    (e : F ⋙ FintypeCat.incl ≅ ExposeV.geometricPoints s)
    (β : ExposeV.FEt.pullback f ⋙ F' ≅ F) : Prop :=
  ∀ (X : FEt T') (x : F'.obj ((ExposeV.FEt.pullback f).obj X)),
    ExposeV.pointOfIso e (β.hom.app X x) = ExposeV.pointOfIso e' x ≫ ExposeV.FEt.proj f X

/-- The canonical isomorphisms `F' ∘ f^• ≅ F` are compatible with those between iterated inverse
images. -/
lemma IsBaseChangeIso.comp_fetPullbackCompCongr {A B B' : Scheme.{u}} {f : B ⟶ T'} {q : A ⟶ B}
    {f' : B' ⟶ T'} {q' : A ⟶ B'} (h : q ≫ f = q' ≫ f') {t : W ⟶ A} {v : W ⟶ B} {v' : W ⟶ B'}
    {x : W ⟶ T'} {Ft : FEt A ⥤ FintypeCat.{u}} {Fv : FEt B ⥤ FintypeCat.{u}}
    {Fv' : FEt B' ⥤ FintypeCat.{u}} {Fx : FEt T' ⥤ FintypeCat.{u}}
    {et : Ft ⋙ FintypeCat.incl ≅ ExposeV.geometricPoints t}
    {ev : Fv ⋙ FintypeCat.incl ≅ ExposeV.geometricPoints v}
    {ev' : Fv' ⋙ FintypeCat.incl ≅ ExposeV.geometricPoints v'}
    {ex : Fx ⋙ FintypeCat.incl ≅ ExposeV.geometricPoints x}
    {βf : ExposeV.FEt.pullback f ⋙ Fv ≅ Fx} (hf : IsBaseChangeIso f ev ex βf)
    {βq : ExposeV.FEt.pullback q ⋙ Ft ≅ Fv} (hq : IsBaseChangeIso q et ev βq)
    {βf' : ExposeV.FEt.pullback f' ⋙ Fv' ≅ Fx} (hf' : IsBaseChangeIso f' ev' ex βf')
    {βq' : ExposeV.FEt.pullback q' ⋙ Ft ≅ Fv'} (hq' : IsBaseChangeIso q' et ev' βq')
    (Y : FEt T') (z : Ft.obj ((ExposeV.FEt.pullback q).obj ((ExposeV.FEt.pullback f).obj Y))) :
    βf'.hom.app Y (βq'.hom.app _ (Ft.map ((fetPullbackCompCongr f q f' q' h).hom.app Y) z)) =
      βf.hom.app Y (βq.hom.app _ z) := by
  apply ExposeV.pointOfIso_injective ex
  rw [hf', hq', hf, hq, ExposeV.pointOfIso_map]
  exact assoc_eq_of_eq _ _ _ _ _ _ (fetPullbackCompCongr_hom_app_left_fetProj _ _ _ _ _ Y)

/-- The canonical descent datum on `g^• X`, on geometric points: it relates geometric points of
`g^• X` with the same image in `X`. -/
lemma IsBaseChangeIso.map_fetCanonicalDatum {S S' : Scheme.{u}} {g : S' ⟶ S}
    {v : W ⟶ pullback g g} {x y : W ⟶ S'} {Fv : FEt (pullback g g) ⥤ FintypeCat.{u}}
    {Fx Fy : FEt S' ⥤ FintypeCat.{u}}
    {ev : Fv ⋙ FintypeCat.incl ≅ ExposeV.geometricPoints v}
    {ex : Fx ⋙ FintypeCat.incl ≅ ExposeV.geometricPoints x}
    {ey : Fy ⋙ FintypeCat.incl ≅ ExposeV.geometricPoints y}
    {β₁ : ExposeV.FEt.pullback (pullback.fst g g) ⋙ Fv ≅ Fx}
    (h₁ : IsBaseChangeIso (pullback.fst g g) ev ex β₁)
    {β₂ : ExposeV.FEt.pullback (pullback.snd g g) ⋙ Fv ≅ Fy}
    (h₂ : IsBaseChangeIso (pullback.snd g g) ev ey β₂) (X : FEt S)
    (z : Fv.obj ((ExposeV.FEt.pullback (pullback.fst g g)).obj ((ExposeV.FEt.pullback g).obj X)))
    (y' : Fy.obj ((ExposeV.FEt.pullback g).obj X))
    (hy : ExposeV.pointOfIso ex (β₁.hom.app _ z) ≫ ExposeV.FEt.proj g X =
      ExposeV.pointOfIso ey y' ≫ ExposeV.FEt.proj g X) :
    β₂.hom.app _ (Fv.map ((fetCanonicalDatum g).hom.app X) z) = y' := by
  apply ExposeV.pointOfIso_injective ey
  refine pullback.hom_ext (Eq.trans ?_ hy)
    ((ExposeV.pointOfIso_comp ey _).trans (ExposeV.pointOfIso_comp ey _).symm)
  rw [h₁]
  refine (congrArg (· ≫ ExposeV.FEt.proj g X) ((h₂ ((ExposeV.FEt.pullback g).obj X)
    (Fv.map ((fetCanonicalDatum g).hom.app X) z)).trans (congrArg (· ≫ ExposeV.FEt.proj
      (pullback.snd g g) ((ExposeV.FEt.pullback g).obj X)) (ExposeV.pointOfIso_map ev _ _)))).trans
        ?_
  exact assoc_eq_of_eq _ _ _ _ _ _ (fetPullbackCompCongr_hom_app_left_fetProj _ _ _ _ _ X)

end BaseChange

section Retract

variable {Z T W : Scheme.{u}}

/-- For a section `δ` of `p`, the canonical morphism `δ^• p^• Y ⟶ Y` (an isomorphism). -/
noncomputable def retractHom (δ : T ⟶ Z) (p : Z ⟶ T) (h : δ ≫ p = 𝟙 T) (Y : FEt T) :
    (ExposeV.FEt.pullback δ).obj ((ExposeV.FEt.pullback p).obj Y) ⟶ Y :=
  MorphismProperty.Over.homMk (pullback.fst (pullback.snd Y.hom p) δ ≫ pullback.fst Y.hom p) (by
    refine (pullback_fst_fst_comp δ p Y.hom).trans ?_
    rw [h]
    exact Category.comp_id _)

lemma IsBaseChangeIso.retract {δ : T ⟶ Z} {p : Z ⟶ T} (h : δ ≫ p = 𝟙 T) {t : W ⟶ T} {v : W ⟶ Z}
    {Ft : FEt T ⥤ FintypeCat.{u}} {Fv : FEt Z ⥤ FintypeCat.{u}}
    {et : Ft ⋙ FintypeCat.incl ≅ ExposeV.geometricPoints t}
    {ev : Fv ⋙ FintypeCat.incl ≅ ExposeV.geometricPoints v}
    {βp : ExposeV.FEt.pullback p ⋙ Fv ≅ Ft} (hp : IsBaseChangeIso p ev et βp)
    {βδ : ExposeV.FEt.pullback δ ⋙ Ft ≅ Fv} (hδ : IsBaseChangeIso δ et ev βδ) (Y : FEt T)
    (z : Ft.obj ((ExposeV.FEt.pullback δ).obj ((ExposeV.FEt.pullback p).obj Y))) :
    βp.hom.app Y (βδ.hom.app _ z) = Ft.map (retractHom δ p h Y) z := by
  apply ExposeV.pointOfIso_injective et
  rw [hp, hδ, ExposeV.pointOfIso_map]
  exact Category.assoc _ _ _

end Retract

section Aux

variable {S S' : Scheme.{u}} {g : S' ⟶ S}

open PinchingData in
/-- IX.5.4: the fibre functors and paths for the étale coverings of `S'`, `S''`, `S'''`. -/
noncomputable def abstractPinchingOfPoints {Ω : Type u} [Field Ω] {a : Spec (.of Ω) ⟶ S'}
    {T : Type u} {K : T → Type u} [∀ s, Field (K s)] {p : ∀ s, Spec (.of (K s)) ⟶ S}
    {pair : ∀ s (_ _ : {x : Spec (.of (K s)) ⟶ S' // x ≫ g = p s}),
      Spec (.of (K s)) ⟶ pullback g g}
    {triple : ∀ s (_ _ _ : {x : Spec (.of (K s)) ⟶ S' // x ≫ g = p s}),
      Spec (.of (K s)) ⟶ pullback (pullback.snd g g) (pullback.fst g g)}
    {F : FEt S' ⥤ FintypeCat.{u}} {e : F ⋙ FintypeCat.incl ≅ ExposeV.geometricPoints a}
    {Fx : ∀ s (_ : {x : Spec (.of (K s)) ⟶ S' // x ≫ g = p s}), FEt S' ⥤ FintypeCat.{u}}
    {ex : ∀ s x, Fx s x ⋙ FintypeCat.incl ≅ ExposeV.geometricPoints x.1}
    (γ : ∀ s x, Fx s x ≅ F)
    {G₀ : FEt (pullback g g) ⥤ FintypeCat.{u}}
    {e₀ : G₀ ⋙ FintypeCat.incl ≅ ExposeV.geometricPoints (a ≫ pullback.diagonal g)}
    {G : ∀ s (_ _ : {x : Spec (.of (K s)) ⟶ S' // x ≫ g = p s}),
      FEt (pullback g g) ⥤ FintypeCat.{u}}
    {eG : ∀ s x y, G s x y ⋙ FintypeCat.incl ≅ ExposeV.geometricPoints (pair s x y)}
    {H₀ : FEt (pullback (pullback.snd g g) (pullback.fst g g)) ⥤ FintypeCat.{u}}
    {f₀ : H₀ ⋙ FintypeCat.incl ≅ ExposeV.geometricPoints (a ≫ smallDiagonal g)}
    {H : ∀ s (_ _ _ : {x : Spec (.of (K s)) ⟶ S' // x ≫ g = p s}),
      FEt (pullback (pullback.snd g g) (pullback.fst g g)) ⥤ FintypeCat.{u}}
    {eH : ∀ s x y z, H s x y z ⋙ FintypeCat.incl ≅ ExposeV.geometricPoints (triple s x y z)}
    (b₁ : ExposeV.FEt.pullback (pullback.fst g g) ⋙ G₀ ≅ F) (hb₁ : IsBaseChangeIso _ e₀ e b₁)
    (b₂ : ExposeV.FEt.pullback (pullback.snd g g) ⋙ G₀ ≅ F) (hb₂ : IsBaseChangeIso _ e₀ e b₂)
    (β₁ : ∀ s x y, ExposeV.FEt.pullback (pullback.fst g g) ⋙ G s x y ≅ Fx s x)
    (hβ₁ : ∀ s x y, IsBaseChangeIso _ (eG s x y) (ex s x) (β₁ s x y))
    (β₂ : ∀ s x y, ExposeV.FEt.pullback (pullback.snd g g) ⋙ G s x y ≅ Fx s y)
    (hβ₂ : ∀ s x y, IsBaseChangeIso _ (eG s x y) (ex s y) (β₂ s x y))
    (δ : ExposeV.FEt.pullback (pullback.diagonal g) ⋙ F ≅ G₀) (hδ : IsBaseChangeIso _ e e₀ δ)
    (δx : ∀ s x, ExposeV.FEt.pullback (pullback.diagonal g) ⋙ Fx s x ≅ G s x x)
    (hδx : ∀ s x, IsBaseChangeIso _ (ex s x) (eG s x x) (δx s x))
    (c₂₁ : ExposeV.FEt.pullback (tripleProj₂₁ g) ⋙ H₀ ≅ G₀) (hc₂₁ : IsBaseChangeIso _ f₀ e₀ c₂₁)
    (c₃₂ : ExposeV.FEt.pullback (tripleProj₃₂ g) ⋙ H₀ ≅ G₀) (hc₃₂ : IsBaseChangeIso _ f₀ e₀ c₃₂)
    (c₃₁ : ExposeV.FEt.pullback (tripleProj₃₁ g) ⋙ H₀ ≅ G₀) (hc₃₁ : IsBaseChangeIso _ f₀ e₀ c₃₁)
    (κ₂₁ : ∀ s x y z, ExposeV.FEt.pullback (tripleProj₂₁ g) ⋙ H s x y z ≅ G s x y)
    (hκ₂₁ : ∀ s x y z, IsBaseChangeIso _ (eH s x y z) (eG s x y) (κ₂₁ s x y z))
    (κ₃₂ : ∀ s x y z, ExposeV.FEt.pullback (tripleProj₃₂ g) ⋙ H s x y z ≅ G s y z)
    (hκ₃₂ : ∀ s x y z, IsBaseChangeIso _ (eH s x y z) (eG s y z) (κ₃₂ s x y z))
    (κ₃₁ : ∀ s x y z, ExposeV.FEt.pullback (tripleProj₃₁ g) ⋙ H s x y z ≅ G s x z)
    (hκ₃₁ : ∀ s x y z, IsBaseChangeIso _ (eH s x y z) (eG s x z) (κ₃₁ s x y z)) :
    AbstractPinching (fetDescentDiagram g) F
      (fun s ↦ {x : Spec (.of (K s)) ⟶ S' // x ≫ g = p s}) where
  Fx := Fx
  γ := γ
  G₀ := G₀
  G := G
  b₁ := b₁
  b₂ := b₂
  β₁ := β₁
  β₂ := β₂
  i s x := (δx s x).symm ≪≫ Functor.isoWhiskerLeft _ (γ s x) ≪≫ δ
  b₁_i s x Y z := hom_app_symm_trans_apply _ _ _ _ _ _
    (retractHom _ _ (pullback.diagonal_fst g) Y)
    ((hβ₁ s x x).retract (pullback.diagonal_fst g) (hδx s x) Y)
    (hb₁.retract (pullback.diagonal_fst g) hδ Y) z
  b₂_i s x Y z := hom_app_symm_trans_apply _ _ _ _ _ _
    (retractHom _ _ (pullback.diagonal_snd g) Y)
    ((hβ₂ s x x).retract (pullback.diagonal_snd g) (hδx s x) Y)
    (hb₂.retract (pullback.diagonal_snd g) hδ Y) z
  H₀ := H₀
  H := H
  c₂₁ := c₂₁
  c₃₂ := c₃₂
  c₃₁ := c₃₁
  κ₂₁ := κ₂₁
  κ₃₂ := κ₃₂
  κ₃₁ := κ₃₁
  c₁ Y w := hb₁.comp_fetPullbackCompCongr _ hc₂₁ hb₁ hc₃₁ Y w
  c₂ Y w := hb₂.comp_fetPullbackCompCongr _ hc₂₁ hb₁ hc₃₂ Y w
  c₃ Y w := hb₂.comp_fetPullbackCompCongr _ hc₃₁ hb₂ hc₃₂ Y w
  κ₁ s x y z Y w := (hβ₁ s x y).comp_fetPullbackCompCongr _ (hκ₂₁ s x y z) (hβ₁ s x z)
    (hκ₃₁ s x y z) Y w
  κ₂ s x y z Y w := (hβ₂ s x y).comp_fetPullbackCompCongr _ (hκ₂₁ s x y z) (hβ₁ s y z)
    (hκ₃₂ s x y z) Y w
  κ₃ s x y z Y w := (hβ₂ s x z).comp_fetPullbackCompCongr _ (hκ₃₁ s x y z) (hβ₂ s y z)
    (hκ₃₂ s x y z) Y w

end Aux

end SGA.SGA1.ExposeIX
