/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeIII.LiftBand
import StacksFrontier.AlgebraicGeometry.MoreMorphisms.MapDifferenceDiagonalSheaf
import StacksFrontier.AlgebraicGeometry.Conormal.AffineSections
import StacksFrontier.AlgebraicGeometry.Morphisms.Differentials.OpenImmersion
import StacksFrontier.AlgebraicGeometry.Morphisms.Differentials.DifferentialMap
import StacksFrontier.AlgebraicGeometry.MoreMorphisms.FirstOrderThickeningConormalSelfMap

/-!
# The band of flat lifts is compatible with restriction (III.6.1 as a sheaf statement)

SGA 1 III.6.1 identifies the automorphisms of `Xₙ₊₁` over `Sₙ₊₁` inducing the identity on `Xₙ`
with the sections of a sheaf `𝒢` on `X₀`: it is a statement about every open subscheme at once,
and the Čech computation of III.6.3 uses that these identifications commute with restriction.
`LiftBand.lean` attaches to `α : Ω_{X/S} ⟶ f^*𝒞_{S/S'}` the automorphism `liftAut α` of a flat
lift `X'` of `X` (Stacks, Tag 0D14). This file proves that `liftAut` is natural along open
immersions of the base:

* `pullHom j α`: the pullback of `α` along an open immersion `j : Z ⟶ X`, a map
  `Ω_{Z/S} ⟶ (j ≫ f)^*𝒞_{S/S'}` (Stacks' `relativeDifferentialsMap` is an isomorphism for open
  immersions, and `j^*f^* ≅ (j ≫ f)^*`);
* `conormalIso_hom_eq`: the canonical identifications `f^*𝒞_{S/S'} ≅ 𝒞_{X/X'}` (Stacks,
  `FlatDeformation.conormalIso`) of two flat lifts are compatible with a morphism of lifts lying
  over an open immersion of the bases; this is checked on the canonical sections, which
  determine maps out of `f^*𝒞_{S/S'}` (Stacks' `conormalModule_hom_ext`);
* `app_conormalSection`: the inclusions of the conormal sheaves into the structure sheaves are
  compatible with such a morphism;
* `liftAut_comp_of_isOpenImmersion`: for flat lifts `X'₁` of `Z` and `X'₂` of `X`, an open
  immersion `j : Z ⟶ X` and a morphism `w : X'₁ ⟶ X'₂` over `S'` extending `j`,
  `liftAut (pullHom j α) ≫ w = w ≫ liftAut α`;
* `deformationRestrict` and `liftAut_deformationRestrict`: the restriction of a flat lift
  to an open subscheme of the base, and the compatibility of `liftAut` with it;
* `pullHom_comp`, `pullHom_id`: `pullHom` is functorial along composites of open immersions
  (the coherence of the pullback-composition isomorphisms of `f^*𝒞_{S/S'}` is checked on
  canonical sections).

`pullHom_comp`, `pullHom_id` and `pullHom_add` are what make
`V ↦ Hom(Ω_{V/S}, (V.ι ≫ f)^*𝒞_{S/S'})` (with restriction `pullHom`) a presheaf of groups on `X`
acting on local lifts compatibly with restriction, the band of the Čech computation of III.6.3
(`CechObstruction.lean`). The presheaf, the `CechBand` instance and the gluing are in
`LiftCechBand.lean` and `LiftCechGluing.lean`; the identification of the presheaf with the sections
of the quasi-coherent sheaf `ℋom(Ω_{X/S}, f^*𝒞_{S/S'})`, needed for Leray's theorem, is
`LiftBandSheafHomStatement` (`SmoothLiftExistence.lean`).
-/

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TopologicalSpace
open Stacks.Thickenings Stacks.Thickenings.FlatDeformation RingedSpaceModuleAdjunction

namespace SGA.SGA1.ExposeIII

variable {X Z S S' : Scheme.{u}} {t : S ⟶ S'} [IsClosedImmersion t] (hst : t.ker ^ 2 = ⊥)
  {f₁ : Z ⟶ S} {f₂ : X ⟶ S}

/-- The pullback `j^*f^*𝒞_{S/S'} ≅ (j ≫ f)^*𝒞_{S/S'}`. -/
noncomputable def pullbackConormalCompIso (j : Z ⟶ X) (hj : j ≫ f₂ = f₁) :
    (Scheme.Modules.pullback j).obj (pullbackConormalModule f₂ t) ≅ pullbackConormalModule f₁ t :=
  (RingedSpaceModuleAdjunction.modulePullbackComp j.toLRSHom.toShHom
    f₂.toLRSHom.toShHom).symm.app (Stacks.Conormal.conormalSheaf t) ≪≫ eqToIso (by rw [← hj]; rfl)

/-- The pullback of `α : Ω_{X/S} ⟶ f^*𝒞_{S/S'}` along an open immersion `j : Z ⟶ X`, read as
a map `Ω_{Z/S} ⟶ (j ≫ f)^*𝒞_{S/S'}` (`j^*Ω_{X/S} ≅ Ω_{Z/S}` since `j` is an open immersion). -/
noncomputable def pullHom (j : Z ⟶ X) [IsOpenImmersion j] (hj : j ≫ f₂ = f₁)
    (α : Scheme.Hom.relativeDifferentials f₂ ⟶ pullbackConormalModule f₂ t) :
    Scheme.Hom.relativeDifferentials f₁ ⟶ pullbackConormalModule f₁ t :=
  inv (Scheme.Hom.relativeDifferentialsMap j f₂ f₁ (𝟙 S) (by rw [hj, Category.comp_id])) ≫
    (Scheme.Modules.pullback j).map α ≫ (pullbackConormalCompIso j hj).hom

lemma liftAut_base (D : FlatDeformation t f₂)
    (α : Scheme.Hom.relativeDifferentials f₂ ⟶ pullbackConormalModule f₂ t) :
    (liftAut hst D α).base = (𝟙 D.X' : D.X' ⟶ D.X').base := rfl

/-- The comorphism of `liftAut α` over an open `U`: `s ↦ s + α(d s̄)`, `f^*𝒞_{S/S'}` being
identified with the ideal of `X` in `X'`. -/
lemma liftAut_app (D : FlatDeformation t f₂)
    (α : Scheme.Hom.relativeDifferentials f₂ ⟶ pullbackConormalModule f₂ t) (U : D.X'.Opens)
    (s : Γ(D.X', U)) :
    ((liftAut hst D α).app U).hom s = s + conormalSection (D.ker_sq hst) U
      ((Scheme.Modules.Hom.app (α ≫ D.conormalIso.hom) (D.i ⁻¹ᵁ U)).hom
        ((Scheme.Hom.relativeDifferentials f₂).val.map
          (homOfLE (D.i.preimage_mono (le_refl U))).op
            ((Scheme.Hom.universalRelativeDerivation f₂).d ((D.i.app U).hom s)))) := by
  have := isClosedImmersion_flatDeformation_i D
  have h := autOfHom_appLE (D.ker_sq hst) D.isPullback.w (α ≫ D.conormalIso.hom) U U le_rfl s
  rw [presheaf_map_le_self] at h
  refine Eq.trans ?_ h
  exact (presheaf_map_le_self _ _ _).symm

section Adjunction

variable (j : Z ⟶ X) {M M' : X.Modules} {N N' : Z.Modules}

lemma homEquiv_comp_app (φ : (Scheme.Modules.pullback j).obj M ⟶ N) (ψ : N ⟶ N') (A : X.Opens)
    (m : Γ(M, A)) :
    (Scheme.Modules.Hom.app ψ (j ⁻¹ᵁ A)).hom
        ((Scheme.Modules.Hom.app ((Scheme.Modules.pullbackPushforwardAdjunction j).homEquiv _ _ φ)
          A).hom m) =
      (Scheme.Modules.Hom.app ((Scheme.Modules.pullbackPushforwardAdjunction j).homEquiv _ _
        (φ ≫ ψ)) A).hom m := by
  rw [Adjunction.homEquiv_naturality_right]
  rfl

lemma homEquiv_map_comp_app (φ : M ⟶ M') (χ : (Scheme.Modules.pullback j).obj M' ⟶ N)
    (A : X.Opens) (m : Γ(M, A)) :
    (Scheme.Modules.Hom.app ((Scheme.Modules.pullbackPushforwardAdjunction j).homEquiv _ _
        ((Scheme.Modules.pullback j).map φ ≫ χ)) A).hom m =
      (Scheme.Modules.Hom.app ((Scheme.Modules.pullbackPushforwardAdjunction j).homEquiv _ _ χ)
        A).hom ((Scheme.Modules.Hom.app φ A).hom m) := by
  rw [Adjunction.homEquiv_naturality_left]
  rfl

end Adjunction

section PullHom

variable (j : Z ⟶ X) [IsOpenImmersion j] (hj : j ≫ f₂ = f₁)

lemma relativeDifferentialsMap_comp_pullHom'
    (α : Scheme.Hom.relativeDifferentials f₂ ⟶ pullbackConormalModule f₂ t) :
    Scheme.Hom.relativeDifferentialsMap j f₂ f₁ (𝟙 S) (by rw [hj, Category.comp_id]) ≫
      pullHom j hj α = (Scheme.Modules.pullback j).map α ≫ (pullbackConormalCompIso j hj).hom := by
  rw [pullHom, IsIso.hom_inv_id_assoc]

/-- `pullHom α` on universal differentials: `d(j^♯ x) ↦ j^*(α(d x))`. -/
lemma pullHom_app_d (α : Scheme.Hom.relativeDifferentials f₂ ⟶ pullbackConormalModule f₂ t)
    (A : X.Opens) (x : Γ(X, A)) :
    (Scheme.Modules.Hom.app (pullHom j hj α) (j ⁻¹ᵁ A)).hom
        ((Scheme.Hom.universalRelativeDerivation f₁).d ((j.app A).hom x)) =
      (Scheme.Modules.Hom.app ((Scheme.Modules.pullbackPushforwardAdjunction j).homEquiv _ _
        (pullbackConormalCompIso (t := t) j hj).hom) A).hom
        ((Scheme.Modules.Hom.app α A).hom ((Scheme.Hom.universalRelativeDerivation f₂).d x)) := by
  have hcomm : j ≫ f₂ = f₁ ≫ 𝟙 S := by rw [hj, Category.comp_id]
  rw [← Scheme.Hom.relativeDifferentialsMap_app_d (𝟙 S) hcomm A x]
  refine (homEquiv_comp_app j _ _ A _).trans ?_
  rw [relativeDifferentialsMap_comp_pullHom' j hj α]
  exact homEquiv_map_comp_app j _ _ A _

include hj in
omit [IsClosedImmersion t] in
/-- Maps out of `Ω_{Z/S}` are determined by their values on the differentials of the sections
`j^♯ x` coming from `X`. -/
lemma relativeDifferentials_hom_ext {N : Z.Modules}
    {u v : Scheme.Hom.relativeDifferentials f₁ ⟶ N}
    (h : ∀ (A : X.Opens) (x : Γ(X, A)),
      (Scheme.Modules.Hom.app u (j ⁻¹ᵁ A)).hom
          ((Scheme.Hom.universalRelativeDerivation f₁).d ((j.app A).hom x)) =
        (Scheme.Modules.Hom.app v (j ⁻¹ᵁ A)).hom
          ((Scheme.Hom.universalRelativeDerivation f₁).d ((j.app A).hom x))) :
    u = v := by
  have hcomm : j ≫ f₂ = f₁ ≫ 𝟙 S := by rw [hj, Category.comp_id]
  rw [← cancel_epi (Scheme.Hom.relativeDifferentialsMap j f₂ f₁ (𝟙 S) hcomm)]
  refine ((Scheme.Modules.pullbackPushforwardAdjunction j).homEquiv _ _).injective ?_
  refine hom_ext_universalRelativeDerivation f₂ fun A x ↦ ?_
  refine (homEquiv_comp_app j _ _ A _).symm.trans (Eq.trans ?_ (homEquiv_comp_app j _ _ A _))
  have hd := Scheme.Hom.relativeDifferentialsMap_app_d (𝟙 S) hcomm A x
  exact (congrArg (Scheme.Modules.Hom.app u (j ⁻¹ᵁ A)).hom hd).trans
    ((h A x).trans (congrArg (Scheme.Modules.Hom.app v (j ⁻¹ᵁ A)).hom hd).symm)

end PullHom

section Coherence

omit [IsClosedImmersion t] in
lemma pushforward_comp_map_app {W : Scheme.{u}} {M : X.Modules} {N : Z.Modules} {N' : W.Modules}
    (k : W ⟶ Z) (j : Z ⟶ X) (φ : M ⟶ (Scheme.Modules.pushforward j).obj N)
    (ψ : N ⟶ (Scheme.Modules.pushforward k).obj N') (U : X.Opens) (m : Γ(M, U)) :
    (Scheme.Modules.Hom.app (φ ≫ (Scheme.Modules.pushforward j).map ψ) U).hom m =
      (Scheme.Modules.Hom.app ψ (j ⁻¹ᵁ U)).hom ((Scheme.Modules.Hom.app φ U).hom m) :=
  rfl

/-- The pullback-composition isomorphism `j^*f^*𝒞 ≅ (j ≫ f)^*𝒞`, transposed along `j^* ⊣ j_*`,
sends the canonical sections of `f^*𝒞` to those of `(j ≫ f)^*𝒞`. -/
lemma homEquiv_pullbackConormalCompIso_canonicalSection (j : Z ⟶ X) (W : S'.Opens)
    (r : Γ(S', W)) (hr : (t.app W).hom r = 0) :
    (Scheme.Modules.Hom.app ((Scheme.Modules.pullbackPushforwardAdjunction j).homEquiv _ _
        (pullbackConormalCompIso (t := t) (f₂ := f₂) j rfl).hom)
        ((Opens.map (f₂.base ≫ t.base)).obj W)).hom (canonicalSection W r hr) =
      canonicalSection (f := j ≫ f₂) W r hr := by
  have hA := congr(((($(unit_modulePullbackComp j.toLRSHom.toShHom f₂.toLRSHom.toShHom
    (Stacks.Conormal.conormalSheaf t))).val.app (op (t ⁻¹ᵁ W))).hom
      (Stacks.Conormal.conormalClass t W (le_refl _) r hr)))
  simp only [SheafOfModules.comp_val, PresheafOfModules.comp_app, ModuleCat.hom_comp] at hA
  have hA' : (Scheme.Modules.Hom.app (pullbackConormalCompIso (t := t) (f₂ := f₂) j rfl).inv
      ((Opens.map ((j ≫ f₂).base ≫ t.base)).obj W)).hom (canonicalSection W r hr) =
      (((modulePullbackPushforwardAdjunction j.toLRSHom.toShHom).unit.app
        (pullbackConormalModule f₂ t)).val.app
          (op ((Opens.map (f₂.base ≫ t.base)).obj W))).hom (canonicalSection (f := f₂) W r hr) := by
    refine Eq.trans ?_ hA.symm
    change (((modulePullbackComp j.toLRSHom.toShHom f₂.toLRSHom.toShHom).hom.app
      (Stacks.Conormal.conormalSheaf t)).val.app _).hom _ = _
    rfl
  have hinv : ∀ x, (Scheme.Modules.Hom.app (pullbackConormalCompIso (t := t) (f₂ := f₂) j rfl).hom
      ((Opens.map ((j ≫ f₂).base ≫ t.base)).obj W)).hom
        ((Scheme.Modules.Hom.app (pullbackConormalCompIso (t := t) (f₂ := f₂) j rfl).inv
          ((Opens.map ((j ≫ f₂).base ≫ t.base)).obj W)).hom x) = x := fun x ↦
    congr($(congrArg (fun φ ↦ Scheme.Modules.Hom.app φ
      ((Opens.map ((j ≫ f₂).base ≫ t.base)).obj W)) (pullbackConormalCompIso j rfl).inv_hom_id) x)
  refine Eq.trans ?_ (hinv _)
  rw [hA']
  rfl

lemma homEquiv_pullbackConormalCompIso_canonicalSection' (j : Z ⟶ X) (hj : j ≫ f₂ = f₁)
    (W : S'.Opens) (r : Γ(S', W)) (hr : (t.app W).hom r = 0)
    (h : j ⁻¹ᵁ (Opens.map (f₂.base ≫ t.base)).obj W = (Opens.map (f₁.base ≫ t.base)).obj W) :
    (Scheme.Modules.Hom.app ((Scheme.Modules.pullbackPushforwardAdjunction j).homEquiv _ _
        (pullbackConormalCompIso (t := t) j hj).hom)
        ((Opens.map (f₂.base ≫ t.base)).obj W)).hom (canonicalSection W r hr) =
      (pullbackConormalModule f₁ t).presheaf.map (eqToHom h).op
        (canonicalSection (f := f₁) W r hr) := by
  subst hj
  exact (homEquiv_pullbackConormalCompIso_canonicalSection j W r hr).trans
    (modules_map_self _ _ _).symm

set_option maxHeartbeats 1000000 in
-- the two sides of the canonical-section check live over opens and modules that agree only up to
-- unfolding `(k ≫ j) ≫ f = k ≫ j ≫ f` and preimages along composites; the default budget is
-- not enough for these definitional checks
include hst in
/-- The transposed pullback-composition isomorphisms of `f^*𝒞` compose (checked on canonical
sections, which determine maps out of `f^*𝒞`). -/
lemma homEquiv_pullbackConormalCompIso_comp {W : Scheme.{u}} (k : W ⟶ Z) (j : Z ⟶ X)
    (A : X.Opens) (m : Γ(pullbackConormalModule f₂ t, A)) :
    (Scheme.Modules.Hom.app ((Scheme.Modules.pullbackPushforwardAdjunction k).homEquiv _ _
        (pullbackConormalCompIso (t := t) (f₂ := j ≫ f₂) k rfl).hom) (j ⁻¹ᵁ A)).hom
      ((Scheme.Modules.Hom.app ((Scheme.Modules.pullbackPushforwardAdjunction j).homEquiv _ _
        (pullbackConormalCompIso (t := t) (f₂ := f₂) j rfl).hom) A).hom m) =
    (Scheme.Modules.Hom.app ((Scheme.Modules.pullbackPushforwardAdjunction (k ≫ j)).homEquiv _ _
        (pullbackConormalCompIso (t := t) (f₂ := f₂) (k ≫ j) (Category.assoc _ _ _)).hom) A).hom
          m := by
  have key : (Scheme.Modules.pullbackPushforwardAdjunction j).homEquiv _ _
        (pullbackConormalCompIso (t := t) (f₂ := f₂) j rfl).hom ≫
      (Scheme.Modules.pushforward j).map ((Scheme.Modules.pullbackPushforwardAdjunction k).homEquiv
        _ _ (pullbackConormalCompIso (t := t) (f₂ := j ≫ f₂) k rfl).hom) =
      (Scheme.Modules.pullbackPushforwardAdjunction (k ≫ j)).homEquiv _ _
        (pullbackConormalCompIso (t := t) (f₂ := f₂) (k ≫ j) (Category.assoc _ _ _)).hom := by
    refine conormalModule_hom_ext hst _ _ fun W r hr ↦ ?_
    rw [pushforward_comp_map_app]
    refine Eq.trans (congrArg (Scheme.Modules.Hom.app ((Scheme.Modules.pullbackPushforwardAdjunction
      k).homEquiv _ _ (pullbackConormalCompIso (t := t) (f₂ := j ≫ f₂) k rfl).hom)
        (j ⁻¹ᵁ ((Opens.map (f₂.base ≫ t.base)).obj W))).hom
      (homEquiv_pullbackConormalCompIso_canonicalSection j W r hr)) ?_
    exact (homEquiv_pullbackConormalCompIso_canonicalSection (f₂ := j ≫ f₂) k W r hr).trans
      ((homEquiv_pullbackConormalCompIso_canonicalSection' (k ≫ j) (Category.assoc _ _ _) W r hr
        rfl).trans (modules_map_self _ _ _)).symm
  exact congr((Scheme.Modules.Hom.app $key A).hom m)

include hst in
/-- `pullHom` is functorial: pulling back along `j` and then along `k` is pulling back along
`k ≫ j`. -/
lemma pullHom_comp {W : Scheme.{u}} {f₀ : W ⟶ S} (k : W ⟶ Z) [IsOpenImmersion k] (j : Z ⟶ X)
    [IsOpenImmersion j] (hj : j ≫ f₂ = f₁) (hk : k ≫ f₁ = f₀) (hkj : (k ≫ j) ≫ f₂ = f₀)
    (α : Scheme.Hom.relativeDifferentials f₂ ⟶ pullbackConormalModule f₂ t) :
    pullHom k hk (pullHom j hj α) = pullHom (k ≫ j) hkj α := by
  subst hj hk
  refine relativeDifferentials_hom_ext (k ≫ j) hkj fun A x ↦ ?_
  refine (pullHom_app_d k rfl (pullHom j rfl α) (j ⁻¹ᵁ A) ((j.app A).hom x)).trans ?_
  refine (congrArg _ (pullHom_app_d j rfl α A x)).trans ?_
  refine (homEquiv_pullbackConormalCompIso_comp hst k j A _).trans ?_
  exact (pullHom_app_d (k ≫ j) hkj α A x).symm

set_option maxHeartbeats 1000000 in
-- as for `homEquiv_pullbackConormalCompIso_comp`: definitional checks along `𝟙 ≫ f = f`
include hst in
/-- `pullHom` along the identity is the identity. -/
lemma pullHom_id (α : Scheme.Hom.relativeDifferentials f₂ ⟶ pullbackConormalModule f₂ t) :
    pullHom (𝟙 X) (Category.id_comp f₂) α = α := by
  have key : (Scheme.Modules.pullbackPushforwardAdjunction (𝟙 X)).homEquiv _ _
      (pullbackConormalCompIso (t := t) (f₂ := f₂) (𝟙 X) rfl).hom = 𝟙 _ :=
    conormalModule_hom_ext hst _ _ fun W r hr ↦
      homEquiv_pullbackConormalCompIso_canonicalSection (𝟙 X) W r hr
  refine relativeDifferentials_hom_ext (𝟙 X) (Category.id_comp f₂) fun A x ↦ ?_
  refine (pullHom_app_d (𝟙 X) _ α A x).trans ?_
  exact congr((Scheme.Modules.Hom.app $key A).hom _)

include hst in
lemma pullHom_eq_self (j : X ⟶ X) [IsOpenImmersion j] (hj' : j = 𝟙 X) (hj : j ≫ f₂ = f₂)
    (α : Scheme.Hom.relativeDifferentials f₂ ⟶ pullbackConormalModule f₂ t) :
    pullHom j hj α = α := by
  subst hj'
  exact pullHom_id hst α

lemma pullHom_add (j : Z ⟶ X) [IsOpenImmersion j] (hj : j ≫ f₂ = f₁)
    (α β : Scheme.Hom.relativeDifferentials f₂ ⟶ pullbackConormalModule f₂ t) :
    pullHom j hj (α + β) = pullHom j hj α + pullHom j hj β := by
  rw [pullHom, pullHom, pullHom, Functor.map_add, Preadditive.add_comp, Preadditive.comp_add]

lemma pullHom_congr {j j' : Z ⟶ X} [IsOpenImmersion j] [IsOpenImmersion j'] (h : j = j')
    (hj : j ≫ f₂ = f₁) (hj' : j' ≫ f₂ = f₁)
    (α : Scheme.Hom.relativeDifferentials f₂ ⟶ pullbackConormalModule f₂ t) :
    pullHom j hj α = pullHom j' hj' α := by
  subst h
  rfl

end Coherence


section Naturality

variable (D₁ : FlatDeformation t f₁) (D₂ : FlatDeformation t f₂) (j : Z ⟶ X) [IsOpenImmersion j]
  (hj : j ≫ f₂ = f₁) (w : D₁.X' ⟶ D₂.X') (hw : D₁.i ≫ w = j ≫ D₂.i)
  (hwf : w ≫ D₂.f' = D₁.f')

include hst hwf in
omit [IsOpenImmersion j] in
/-- The canonical isomorphisms `f^*𝒞_{S/S'} ≅ 𝒞_{X/X'}` of flat lifts are natural along a
morphism `w` of lifts lying over a morphism `j` of the bases: `κ₁` is the pullback of `κ₂`
followed by the map of conormal sheaves of the square `D₁.i ≫ w = j ≫ D₂.i`. Both sides agree on
the canonical sections (the conormal classes of `f'^♯ r`, `r` a section of the ideal of `S` in
`S'`), which determine maps out of `f^*𝒞_{S/S'}`. -/
lemma conormalIso_hom_eq :
    D₁.conormalIso.hom = (pullbackConormalCompIso j hj).inv ≫
      (Scheme.Modules.pullback j).map D₂.conormalIso.hom ≫
        Stacks.Immersion.immersionConormalSheafMap D₁.i D₂.i j w
          (Stacks.Immersion.toShHom_square hw) := by
  subst hj
  refine conormalModule_hom_ext hst _ _ fun W r hr ↦ ?_
  rw [conormalIso_canonicalSection]
  -- the pullback-composition isomorphism on canonical sections
  have hA := congr(((($(unit_modulePullbackComp j.toLRSHom.toShHom f₂.toLRSHom.toShHom
    (Stacks.Conormal.conormalSheaf t))).val.app (op (t ⁻¹ᵁ W))).hom
      (Stacks.Conormal.conormalClass t W (le_refl _) r hr)))
  simp only [SheafOfModules.comp_val, PresheafOfModules.comp_app, ModuleCat.hom_comp] at hA
  -- naturality of the unit of `j^* ⊣ j_*`
  have hB := congr((($(((modulePullbackPushforwardAdjunction j.toLRSHom.toShHom).unit.naturality
    D₂.conormalIso.hom)).val.app (op ((Opens.map (f₂.base ≫ t.base)).obj W))).hom
      (canonicalSection (f := f₂) W r hr)))
  simp only [SheafOfModules.comp_val, PresheafOfModules.comp_app, ModuleCat.hom_comp] at hB
  have hA' : (Scheme.Modules.Hom.app (pullbackConormalCompIso (t := t) j rfl).inv
      ((Opens.map ((j ≫ f₂).base ≫ t.base)).obj W)).hom (canonicalSection W r hr) =
      (((modulePullbackPushforwardAdjunction j.toLRSHom.toShHom).unit.app
        (pullbackConormalModule f₂ t)).val.app
          (op ((Opens.map (f₂.base ≫ t.base)).obj W))).hom (canonicalSection (f := f₂) W r hr) := by
    refine Eq.trans ?_ hA.symm
    change (((modulePullbackComp j.toLRSHom.toShHom f₂.toLRSHom.toShHom).hom.app
      (Stacks.Conormal.conormalSheaf t)).val.app _).hom _ = _
    rfl
  have hB' : (Scheme.Modules.Hom.app ((Scheme.Modules.pullback j).map D₂.conormalIso.hom)
      ((Opens.map ((j ≫ f₂).base ≫ t.base)).obj W)).hom
        ((((modulePullbackPushforwardAdjunction j.toLRSHom.toShHom).unit.app
        (pullbackConormalModule f₂ t)).val.app
          (op ((Opens.map (f₂.base ≫ t.base)).obj W))).hom (canonicalSection (f := f₂) W r hr)) =
      (((modulePullbackPushforwardAdjunction j.toLRSHom.toShHom).unit.app
        (conormalModules D₂.i)).val.app
          (op ((Opens.map (f₂.base ≫ t.base)).obj W))).hom
        ((D₂.conormalIso.hom.app ((Opens.map (f₂.base ≫ t.base)).obj W)).hom
          (canonicalSection (f := f₂) W r hr)) :=
    hB.symm
  have e : D₁.i ≫ w ≫ D₂.f' = j ≫ f₂ ≫ t := by
    rw [← Category.assoc, hw, Category.assoc, D₂.isPullback.w]
  have hC := Stacks.Conormal.conormalClass_immersionConormalSheafMap_app D₁.i D₂.i j w hw
    (D₂.f' ⁻¹ᵁ W) ((Opens.map (f₂.base ≫ t.base)).obj W)
    (by rw [← Scheme.Hom.comp_preimage, D₂.isPullback.w]; rfl)
    (le_of_eq (by
      rw [show D₁.i ⁻¹ᵁ (w ⁻¹ᵁ (D₂.f' ⁻¹ᵁ W)) = (D₁.i ≫ w ≫ D₂.f') ⁻¹ᵁ W from rfl, e]; rfl))
    ((D₂.f'.app W).hom r) (Stacks.Conormal.app_app_eq_zero_of_square D₂.isPullback.w W r hr)
  rw [Adjunction.homEquiv_unit] at hC
  refine Eq.trans ?_ ((congrArg (Scheme.Modules.Hom.app (Stacks.Immersion.immersionConormalSheafMap
    D₁.i D₂.i j w (Stacks.Immersion.toShHom_square hw))
      ((Opens.map ((j ≫ f₂).base ≫ t.base)).obj W)).hom
    ((congrArg (Scheme.Modules.Hom.app ((Scheme.Modules.pullback j).map D₂.conormalIso.hom)
      ((Opens.map ((j ≫ f₂).base ≫ t.base)).obj W)).hom hA').trans (hB'.trans
    (congrArg _ (conormalIso_canonicalSection D₂ W r hr))))).trans hC).symm
  have hU : D₁.f' ⁻¹ᵁ W = w ⁻¹ᵁ (D₂.f' ⁻¹ᵁ W) := by rw [← hwf]; rfl
  refine Stacks.Conormal.conormalClass_congr_open D₁.i _ _ hU _ _ _ _ _ _ ?_
  have h1 := congr(($(Scheme.Hom.congr_app hwf.symm W)).hom r)
  refine (congrArg _ h1).trans ?_
  exact (scheme_map_map _ _ (𝟙 _) _).trans (scheme_map_self _ _)

include hw in
omit [IsOpenImmersion j] [IsClosedImmersion t] in
lemma preimage_w_eq (B : D₂.X'.Opens) : D₁.i ⁻¹ᵁ (w ⁻¹ᵁ B) = j ⁻¹ᵁ (D₂.i ⁻¹ᵁ B) := by
  rw [show D₁.i ⁻¹ᵁ (w ⁻¹ᵁ B) = (D₁.i ≫ w) ⁻¹ᵁ B from rfl, hw]; rfl

include hst in
omit [IsOpenImmersion j] in
/-- The inclusions of the conormal sheaves into the structure sheaves are compatible with the
map of conormal sheaves of the square `D₁.i ≫ w = j ≫ D₂.i`. -/
lemma app_conormalSection (B : D₂.X'.Opens) (z : Γ(conormalModules D₂.i, D₂.i ⁻¹ᵁ B)) :
    (w.app B).hom (conormalSection (D₂.ker_sq hst) B z) =
      conormalSection (D₁.ker_sq hst) (w ⁻¹ᵁ B)
        ((Stacks.Conormal.conormalSheaf D₁.i).val.map (homOfLE (preimage_w_eq D₁ D₂ j w hw B).le).op
          ((((modulePullbackPushforwardAdjunction j.toLRSHom.toShHom).homEquiv _ _
            (Stacks.Immersion.immersionConormalSheafMap D₁.i D₂.i j w
              (Stacks.Immersion.toShHom_square hw))).val.app (op (D₂.i ⁻¹ᵁ B))).hom z)) := by
  have := isClosedImmersion_flatDeformation_i D₁
  have := isClosedImmersion_flatDeformation_i D₂
  obtain ⟨r, hr, rfl⟩ := exists_conormalClass_eq D₂.i (D₂.ker_sq hst) B z
  have hC := Stacks.Conormal.conormalClass_immersionConormalSheafMap_app D₁.i D₂.i j w hw
    B (D₂.i ⁻¹ᵁ B) le_rfl ((preimage_w_eq D₁ D₂ j w hw B).ge) r hr
  rw [conormalSection_conormalClass]
  have hC' := congrArg (fun x ↦ conormalSection (D₁.ker_sq hst) (w ⁻¹ᵁ B)
    ((Stacks.Conormal.conormalSheaf D₁.i).val.map
      (homOfLE (preimage_w_eq D₁ D₂ j w hw B).le).op x)) hC
  refine Eq.trans ?_ hC'.symm
  have hr' := Stacks.Conormal.app_app_eq_zero_of_square hw B r hr
  convert (conormalSection_conormalClass (D₁.ker_sq hst) (w ⁻¹ᵁ B) ((w.app B).hom r) hr').symm
    using 2
  exact congrArg (conormalSection _ _)
    (Stacks.Conormal.conormalClass_restrict_target D₁.i (w ⁻¹ᵁ B) _ le_rfl _ _ _)

include hst hwf in
lemma relativeDifferentialsMap_comp_pullHom
    (α : Scheme.Hom.relativeDifferentials f₂ ⟶ pullbackConormalModule f₂ t) :
    Scheme.Hom.relativeDifferentialsMap j f₂ f₁ (𝟙 S) (by rw [hj, Category.comp_id]) ≫
      pullHom j hj α ≫ D₁.conormalIso.hom =
      (Scheme.Modules.pullback j).map (α ≫ D₂.conormalIso.hom) ≫
        Stacks.Immersion.immersionConormalSheafMap D₁.i D₂.i j w
          (Stacks.Immersion.toShHom_square hw) := by
  rw [conormalIso_hom_eq hst D₁ D₂ j hj w hw hwf, pullHom, Functor.map_comp]
  simp only [Category.assoc, Iso.hom_inv_id_assoc, IsIso.hom_inv_id_assoc]
  exact (Category.assoc _ _ _).symm

include hst hwf in
/-- `pullHom α` on universal differentials, with `f₁^*𝒞` identified with `𝒞_{Z/X'₁}`. -/
lemma pullHom_d (α : Scheme.Hom.relativeDifferentials f₂ ⟶ pullbackConormalModule f₂ t)
    (A : X.Opens) (x : Γ(X, A)) :
    (Scheme.Modules.Hom.app (pullHom j hj α ≫ D₁.conormalIso.hom) (j ⁻¹ᵁ A)).hom
        ((Scheme.Hom.universalRelativeDerivation f₁).d ((j.app A).hom x)) =
      (Scheme.Modules.Hom.app ((Scheme.Modules.pullbackPushforwardAdjunction j).homEquiv _ _
        (Stacks.Immersion.immersionConormalSheafMap D₁.i D₂.i j w
          (Stacks.Immersion.toShHom_square hw))) A).hom
        ((Scheme.Modules.Hom.app (α ≫ D₂.conormalIso.hom) A).hom
          ((Scheme.Hom.universalRelativeDerivation f₂).d x)) := by
  have hcomm : j ≫ f₂ = f₁ ≫ 𝟙 S := by rw [hj, Category.comp_id]
  rw [← Scheme.Hom.relativeDifferentialsMap_app_d (𝟙 S) hcomm A x]
  refine (homEquiv_comp_app j _ _ A _).trans ?_
  rw [relativeDifferentialsMap_comp_pullHom hst D₁ D₂ j hj w hw hwf α]
  exact homEquiv_map_comp_app j _ _ A _

include hst hw hwf in
/-- III.6.1, naturality of the identification with restriction (the part of SGA's statement that
it is an isomorphism of sheaves): let `X'₁`, `X'₂` be flat lifts of `Z`, `X` across the first
order thickening `S ⊆ S'`, `j : Z ⟶ X` an open immersion over `S` and `w : X'₁ ⟶ X'₂` a morphism
over `S'` with `D₁.i ≫ w = j ≫ D₂.i` (e.g. the inclusion of the open subscheme of `X'₂` over
`Z`). Then the automorphism of `X'₂` attached to `α : Ω_{X/S} ⟶ f^*𝒞_{S/S'}` restricts, along
`w`, to the automorphism of `X'₁` attached to the pullback `pullHom j α` of `α`. -/
theorem liftAut_comp_of_isOpenImmersion
    (α : Scheme.Hom.relativeDifferentials f₂ ⟶ pullbackConormalModule f₂ t) :
    liftAut hst D₁ (pullHom j hj α) ≫ w = w ≫ liftAut hst D₂ α := by
  refine Scheme.Hom.ext rfl fun U ↦ CommRingCat.hom_ext (RingHom.ext fun s ↦ ?_)
  refine (CommRingCat.comp_apply _ _ s).trans ((scheme_map_self _ _).trans ?_)
  have eL : ((liftAut hst D₁ (pullHom j hj α) ≫ w).app U).hom s =
      ((liftAut hst D₁ (pullHom j hj α)).app (w ⁻¹ᵁ U)).hom ((w.app U).hom s) := rfl
  have eR : ((w ≫ liftAut hst D₂ α).app U).hom s =
      (w.app U).hom ((liftAut hst D₂ α).app U |>.hom s) := rfl
  refine eL.trans (Eq.trans ?_ eR.symm)
  rw [liftAut_app, liftAut_app, map_add, app_conormalSection hst D₁ D₂ j w hw]
  congr 2
  have e1 := (preimage_w_eq D₁ D₂ j w hw U).le
  have h1 : (D₁.i.app (w ⁻¹ᵁ U)).hom ((w.app U).hom s) =
      (Z.presheaf.map (homOfLE e1).op).hom ((j.app (D₂.i ⁻¹ᵁ U)).hom ((D₂.i.app U).hom s)) := by
    refine congr(($(Scheme.Hom.congr_app hw U)).hom s).trans ?_
    exact congrArg (fun g ↦ (Z.presheaf.map g).hom _) (Subsingleton.elim _ _)
  rw [h1]
  erw [PresheafOfModules.Derivation.d_map]
  erw [modules_map_map _ _ _ (homOfLE e1).op, Modules.app_map, modules_map_self]
  rw [pullHom_d hst D₁ D₂ j hj w hw hwf α]
  generalize (Scheme.Modules.Hom.app (α ≫ D₂.conormalIso.hom) (D₂.i ⁻¹ᵁ U)).hom
    ((Scheme.Hom.universalRelativeDerivation f₂).d ((D₂.i.app U).hom s)) = y
  generalize Stacks.Immersion.immersionConormalSheafMap D₁.i D₂.i j w _ = χ
  rfl

end Naturality

section Restrict

variable (D : FlatDeformation t f₂) (j : Z ⟶ X) [IsOpenImmersion j]

/-- The open subscheme of a flat lift `X'` of `X` lying over the open subscheme `j(Z)` of `X`
(`X ⟶ X'` is a homeomorphism). -/
noncomputable def deformationOpen : D.X'.Opens :=
  haveI := D.isIso_base hst
  toAmbient D.i j.opensRange

lemma preimage_deformationOpen : D.i ⁻¹ᵁ deformationOpen hst D j = j.opensRange := by
  have := D.isIso_base hst
  exact preimage_toAmbient D.i j.opensRange

/-- The open immersion `j : Z ⟶ X` identifies `Z` with the part of `X` over
`deformationOpen hst D j`. -/
noncomputable def deformationRestrictIso : Z ≅ (D.i ⁻¹ᵁ deformationOpen hst D j).toScheme :=
  IsOpenImmersion.isoOfRangeEq j (D.i ⁻¹ᵁ deformationOpen hst D j).ι (by
    rw [Scheme.Opens.range_ι, preimage_deformationOpen]
    rfl)

@[reassoc]
lemma deformationRestrictIso_hom_ι :
    (deformationRestrictIso hst D j).hom ≫ (D.i ⁻¹ᵁ deformationOpen hst D j).ι = j :=
  IsOpenImmersion.isoOfRangeEq_hom_fac _ _ _

/-- The restriction of a flat lift `X'` of `X` to an open subscheme `j : Z ⟶ X` of the base: the
open subscheme of `X'` over `j(Z)`, a flat lift of `Z` (for any `g` with `j ≫ f = g`). -/
noncomputable def deformationRestrict (g : Z ⟶ S) (hg : j ≫ f₂ = g) : FlatDeformation t g where
  X' := (deformationOpen hst D j).toScheme
  f' := (deformationOpen hst D j).ι ≫ D.f'
  i := (deformationRestrictIso hst D j).hom ≫ D.i ∣_ deformationOpen hst D j
  isPullback := by
    refine ((isPullback_morphismRestrict D.i (deformationOpen hst D j)).paste_vert
      D.isPullback).of_iso (deformationRestrictIso hst D j).symm (Iso.refl _) (Iso.refl _)
      (Iso.refl _) (by simp) ?_ (by simp) (by simp)
    rw [Iso.symm_hom, Iso.eq_inv_comp, Iso.refl_hom, Category.comp_id,
      deformationRestrictIso_hom_ι_assoc, hg]

@[reassoc]
lemma deformationRestrict_i_ι (g : Z ⟶ S) (hg : j ≫ f₂ = g) :
    (deformationRestrict hst D j g hg).i ≫ (deformationOpen hst D j).ι = j ≫ D.i := by
  change ((deformationRestrictIso hst D j).hom ≫ D.i ∣_ deformationOpen hst D j) ≫ _ = _
  rw [Category.assoc, morphismRestrict_ι, deformationRestrictIso_hom_ι_assoc]

end Restrict

/-- III.6.1, compatibility with restriction to an open subscheme: the automorphism `liftAut α`
of a flat lift `X'` of `X` restricts, on the open subscheme of `X'` over an open subscheme
`j : Z ⟶ X`, to the automorphism of the restricted lift attached to the pullback of `α`. -/
theorem liftAut_deformationRestrict (D : FlatDeformation t f₂) (j : Z ⟶ X) [IsOpenImmersion j]
    (g : Z ⟶ S) (hg : j ≫ f₂ = g)
    (α : Scheme.Hom.relativeDifferentials f₂ ⟶ pullbackConormalModule f₂ t) :
    liftAut hst (deformationRestrict hst D j g hg) (pullHom j hg α) ≫ (deformationOpen hst D j).ι =
      (deformationOpen hst D j).ι ≫ liftAut hst D α :=
  liftAut_comp_of_isOpenImmersion hst _ D j hg _ (deformationRestrict_i_ι hst D j g hg) rfl α

end SGA.SGA1.ExposeIII
