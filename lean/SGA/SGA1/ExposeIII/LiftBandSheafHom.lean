/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeIII.SmoothLiftExistence
import StacksFrontier.AlgebraicGeometry.MoreMorphisms.InfinitesimalDeformationConormalTrack
import StacksFrontier.AlgebraicGeometry.Coherent.HomColimitSheafHom

/-!
# The band of smooth lifts is the sheaf `ℋom(Ω_{X/S}, f^*𝒞_{S/S'})` (III.6.1, III.6.7)

SGA 1 III.6.1 identifies the automorphisms of a lift with the sections of the sheaf
`𝒢 = ℋom(Ω_{X₀/S₀}, f^*𝒞)` (SGA writes `𝔤_{X₀/S₀} ⊗ gr^{n+1}`). `LiftCechBand.lean` defines the
band as the presheaf `liftBandPresheaf`: `V ↦ Hom(Ω_{V/S}, (V.ι ≫ f)^*𝒞)` with restriction
`pullHom`, the form in which it acts on local lifts. This file identifies it with the presheaf of
sections of Stacks' internal hom `sheafHomModules Ω_{X/S} f^*𝒞` (`liftBandModule`):

* `liftBandSectionsEquiv f V`: `Γ(ℋom(Ω, f^*𝒞), V) ≃ Hom(Ω_{V/S}, (V.ι ≫ f)^*𝒞)`, from Stacks'
  `sectionsSheafHomModulesEquiv` and `overHomEquivRestrictHom` (sections of the internal hom are
  maps of the restrictions to `V`) and the isomorphisms `Ω_{X/S}|_V ≅ Ω_{V/S}`
  (`restrictDifferentialsIso`) and `(f^*𝒞)|_V ≅ (V.ι ≫ f)^*𝒞` (`restrictConormalIso`);
* `liftBandSectionsEquiv_map`: it is natural in `V`; this is checked on the differentials
  `d(W.ι^♯ x)`, which determine maps out of `Ω_{W/S}`, using a formula on sections for
  `restrictFunctorIsoPullback` (`restrictFunctorIsoPullback_hom_comp_app`) and the coherence
  `homEquiv_pullbackConormalCompIso_comp` of `LiftBandRestrict.lean`;
* `liftBandSheafHomIso`, `liftBandSheafHomStatement`: the isomorphism of presheaves of groups,
  i.e. `LiftBandSheafHomStatement`;
* `exists_smooth_lift_of_subsingleton_H_liftBandModule`: III.6.7 (existence), with the hypothesis
  `H²(X, ℋom(Ω_{X/S₀}, f^*𝒞)) = 0`, no longer conditional.
-/

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TopologicalSpace
open Stacks.Thickenings Stacks.Thickenings.FlatDeformation
open Stacks.AlgebraicGeometry.InternalHomModules (sheafHomModules sectionsSheafHomModulesEquiv)

namespace SGA.SGA1.ExposeIII

section Restrict

variable {Y Z : Scheme.{u}} (j : Y ⟶ Z) [IsOpenImmersion j]

/-- Transposing along `j^* ⊣ j_*` a map out of `j^*M` written through `M|_Y ≅ j^*M` is
transposing along `(·)|_Y ⊣ j_*`. -/
lemma homEquiv_restrictFunctorIsoPullback_inv_comp {M : Z.Modules} {N : Y.Modules}
    (g : M.restrict j ⟶ N) :
    (Scheme.Modules.pullbackPushforwardAdjunction j).homEquiv _ _
      ((Scheme.Modules.restrictFunctorIsoPullback j).inv.app M ≫ g) =
      (Scheme.Modules.restrictAdjunction j).homEquiv _ _ g := by
  rw [Adjunction.homEquiv_unit, Adjunction.homEquiv_unit,
    ← Adjunction.unit_leftAdjointUniq_hom_app (Scheme.Modules.restrictAdjunction j)
      (Scheme.Modules.pullbackPushforwardAdjunction j), Category.assoc, ← Functor.map_comp]
  congr 2
  change (Scheme.Modules.restrictFunctorIsoPullback j).hom.app M ≫ _ = _
  rw [← Category.assoc, Iso.hom_inv_id_app, Category.id_comp]

lemma homEquiv_restrictFunctorIsoPullback_inv_comp_app {M : Z.Modules} {N : Y.Modules}
    (g : M.restrict j ⟶ N) (A : Z.Opens) (m : Γ(M, A)) :
    (Scheme.Modules.Hom.app ((Scheme.Modules.pullbackPushforwardAdjunction j).homEquiv _ _
      ((Scheme.Modules.restrictFunctorIsoPullback j).inv.app M ≫ g)) A).hom m =
      (Scheme.Modules.Hom.app g (j ⁻¹ᵁ A)).hom
        (M.presheaf.map (homOfLE (j.image_preimage_le A)).op m) := by
  rw [homEquiv_restrictFunctorIsoPullback_inv_comp, Adjunction.homEquiv_unit]
  rfl

/-- `M|_Y ≅ j^*M` on sections: a section `c` of `M` over `j(A)`, followed by a map
`g : j^*M ⟶ N`, is the restriction to `A` of the transpose of `g` evaluated at `c`. -/
lemma restrictFunctorIsoPullback_hom_comp_app {M : Z.Modules} {N : Y.Modules}
    (g : (Scheme.Modules.pullback j).obj M ⟶ N) (A : Y.Opens) (c : Γ(M.restrict j, A)) :
    (Scheme.Modules.Hom.app ((Scheme.Modules.restrictFunctorIsoPullback j).hom.app M ≫ g) A).hom
        c =
      N.presheaf.map (homOfLE (j.preimage_image_eq A).ge).op
        ((Scheme.Modules.Hom.app ((Scheme.Modules.pullbackPushforwardAdjunction j).homEquiv _ _ g)
          (j ''ᵁ A)).hom c) := by
  set B := j ''ᵁ A
  have h1 := homEquiv_restrictFunctorIsoPullback_inv_comp_app j
    ((Scheme.Modules.restrictFunctorIsoPullback j).hom.app M ≫ g) B c
  rw [Iso.inv_hom_id_app_assoc] at h1
  have h3 : (M.restrict j).presheaf.map (homOfLE (j.preimage_image_eq A).ge).op
      (M.presheaf.map (homOfLE (j.image_preimage_le B)).op c) = c := by
    change M.presheaf.map _ (M.presheaf.map _ c) = c
    exact (modules_map_map _ _ _ (𝟙 _) _).trans (modules_map_self _ _ _)
  have h4 := Modules.app_map ((Scheme.Modules.restrictFunctorIsoPullback j).hom.app M ≫ g)
    (j.preimage_image_eq A).ge
    (show Γ(M.restrict j, j ⁻¹ᵁ B) from M.presheaf.map (homOfLE (j.image_preimage_le B)).op c)
  refine (congrArg (Scheme.Modules.Hom.app
    ((Scheme.Modules.restrictFunctorIsoPullback j).hom.app M ≫ g) A).hom h3.symm).trans
      (h4.trans ?_)
  exact congrArg _ h1.symm

end Restrict

section Sections

lemma Modules.comp_app_apply {Z : Scheme.{u}} {M N K : Z.Modules} (φ : M ⟶ N) (ψ : N ⟶ K)
    (U : Z.Opens) (x : Γ(M, U)) :
    (Scheme.Modules.Hom.app (φ ≫ ψ) U).hom x =
      (Scheme.Modules.Hom.app ψ U).hom ((Scheme.Modules.Hom.app φ U).hom x) :=
  rfl

lemma Modules.app_map' {Z : Scheme.{u}} {M N : Z.Modules} (φ : M ⟶ N) {U V : Z.Opens}
    (g : op U ⟶ op V) (x : Γ(M, U)) :
    (Scheme.Modules.Hom.app φ V).hom (M.presheaf.map g x) =
      N.presheaf.map g ((Scheme.Modules.Hom.app φ U).hom x) :=
  congr($((Scheme.Modules.Hom.mapPresheaf φ).naturality g) x)

lemma modules_map_map_eq_map_map_map {Z : Scheme.{u}} (N : Z.Modules)
    {U₀ U₁ U₂ U₃ U₄ : Z.Opensᵒᵖ} (a : U₀ ⟶ U₁) (b : U₁ ⟶ U₄) (c : U₀ ⟶ U₂) (d : U₂ ⟶ U₃)
    (e : U₃ ⟶ U₄) (z : N.presheaf.obj U₀) :
    N.presheaf.map b (N.presheaf.map a z) =
      N.presheaf.map e (N.presheaf.map d (N.presheaf.map c z)) := by
  rw [modules_map_map N a b (a ≫ b), modules_map_map N c d (c ≫ d),
    modules_map_map N (c ≫ d) e (a ≫ b)]

/-- Stacks' `overHomEquivRestrictHom` does nothing on sections. -/
lemma overHomEquivRestrictHom_app {Z : Scheme.{u}} (M N : Z.Modules) (U : Z.Opens)
    (θ : M.over U ⟶ N.over U) (W : U.toScheme.Opens) (x : Γ(M, U.ι ''ᵁ W)) :
    (Scheme.Modules.Hom.app (Stacks.Modules.overHomEquivRestrictHom M N U θ) W).hom x =
      (θ.val.app (op (Over.mk (homOfLE (U.ι_image_le W))))).hom x :=
  Stacks.Modules.overHomEquivRestrictHom_val_app M N U θ W x

/-- Restriction in the internal hom `ℋom(M, N)` does nothing on sections. -/
lemma sheafHomModules_map_app {X : Scheme.{u}} {M N : X.Modules} {V W : X.Opens} (h : W ≤ V)
    (θ : Γ(sheafHomModules M N, V)) {B : X.Opens} (hB : B ≤ W) (y : Γ(M, B)) :
    ((sectionsSheafHomModulesEquiv M N W ((sheafHomModules M N).presheaf.map (homOfLE h).op
      θ)).val.app (op (Over.mk (homOfLE hB)))).hom y =
      ((sectionsSheafHomModulesEquiv M N V θ).val.app
        (op (Over.mk (homOfLE (hB.trans h))))).hom y :=
  rfl

lemma overHom_app_map {X : Scheme.{u}} {M N : X.Modules} {V : X.Opens} (θ : M.over V ⟶ N.over V)
    {B B' : X.Opens} (hB : B ≤ V) (h' : B' ≤ B) (y : Γ(M, B)) :
    (θ.val.app (op (Over.mk (homOfLE (h'.trans hB))))).hom (M.presheaf.map (homOfLE h').op y) =
      N.presheaf.map (homOfLE h').op ((θ.val.app (op (Over.mk (homOfLE hB)))).hom y) :=
  PresheafOfModules.naturality_apply θ.val
    (Over.homMk (homOfLE h') : Over.mk (homOfLE (h'.trans hB)) ⟶ Over.mk (homOfLE hB)).op y

end Sections

variable {X S S' : Scheme.{u}} {t : S ⟶ S'} [IsClosedImmersion t]

section Differentials

variable {Y Z : Scheme.{u}} {f₁ : Z ⟶ S} {f₂ : X ⟶ S}

omit [IsClosedImmersion t] in
/-- The value of a map `u` out of `Ω_{Z/S}` on `d(j^♯ x)`, given `Ω_{X/S}|_Z ⟶ Ω_{Z/S} ⟶ N`. -/
lemma app_d_of_relativeDifferentialsMap_comp (j : Z ⟶ X) [IsOpenImmersion j] (hj : j ≫ f₂ = f₁)
    {N : Z.Modules} (u : Scheme.Hom.relativeDifferentials f₁ ⟶ N)
    (φ : (Scheme.Modules.pullback j).obj (Scheme.Hom.relativeDifferentials f₂) ⟶ N)
    (h : Scheme.Hom.relativeDifferentialsMap j f₂ f₁ (𝟙 S) (by rw [hj, Category.comp_id]) ≫ u = φ)
    (A : X.Opens) (x : Γ(X, A)) :
    (Scheme.Modules.Hom.app u (j ⁻¹ᵁ A)).hom
        ((Scheme.Hom.universalRelativeDerivation f₁).d ((j.app A).hom x)) =
      (Scheme.Modules.Hom.app ((Scheme.Modules.pullbackPushforwardAdjunction j).homEquiv _ _ φ)
        A).hom ((Scheme.Hom.universalRelativeDerivation f₂).d x) := by
  have hcomm : j ≫ f₂ = f₁ ≫ 𝟙 S := by rw [hj, Category.comp_id]
  rw [← Scheme.Hom.relativeDifferentialsMap_app_d (𝟙 S) hcomm A x]
  refine (homEquiv_comp_app j _ _ A _).trans ?_
  rw [h]

omit [IsClosedImmersion t] in
lemma app_d_comp_congr {N : Z.Modules} (u : Scheme.Hom.relativeDifferentials f₁ ⟶ N)
    {j : Z ⟶ X} {k : Z ⟶ Y} {i : Y ⟶ X} (h : j = k ≫ i) (A : X.Opens) (x : Γ(X, A)) :
    (Scheme.Modules.Hom.app u (j ⁻¹ᵁ A)).hom
        ((Scheme.Hom.universalRelativeDerivation f₁).d ((j.app A).hom x)) =
      N.presheaf.map (eqToHom (by rw [h]; rfl)).op ((Scheme.Modules.Hom.app u (k ⁻¹ᵁ i ⁻¹ᵁ A)).hom
        ((Scheme.Hom.universalRelativeDerivation f₁).d
          ((k.app (i ⁻¹ᵁ A)).hom ((i.app A).hom x)))) := by
  subst h
  exact (modules_map_self _ _ _).symm

end Differentials

variable (f : X ⟶ S)

/-- `Ω_{X/S}|_V ≅ Ω_{V/S}` for an open `V` of `X` (Stacks' `relativeDifferentialsMap` is an
isomorphism for open immersions). -/
noncomputable def restrictDifferentialsIso (V : X.Opens) :
    (Scheme.Hom.relativeDifferentials f).restrict V.ι ≅
      Scheme.Hom.relativeDifferentials (V.ι ≫ f) :=
  (Scheme.Modules.restrictFunctorIsoPullback V.ι).app _ ≪≫
    asIso (Scheme.Hom.relativeDifferentialsMap V.ι f (V.ι ≫ f) (𝟙 S) (Category.comp_id _).symm)

/-- `(f^*𝒞_{S/S'})|_V ≅ (V.ι ≫ f)^*𝒞_{S/S'}` for an open `V` of `X`. -/
noncomputable def restrictConormalIso (V : X.Opens) :
    (pullbackConormalModule f t).restrict V.ι ≅ pullbackConormalModule (V.ι ≫ f) t :=
  (Scheme.Modules.restrictFunctorIsoPullback V.ι).app _ ≪≫ pullbackConormalCompIso V.ι rfl

/-- The sections of `ℋom(Ω_{X/S}, f^*𝒞_{S/S'})` over `V` are the maps
`Ω_{V/S} ⟶ (V.ι ≫ f)^*𝒞_{S/S'}`, the band group of `LiftCechBand.lean` over `V`. -/
noncomputable def liftBandSectionsEquiv (V : X.Opens) :
    Γ(liftBandModule f t, V) ≃ (Scheme.Hom.relativeDifferentials (V.ι ≫ f) ⟶
      pullbackConormalModule (V.ι ≫ f) t) :=
  (sectionsSheafHomModulesEquiv _ _ V).trans ((Stacks.Modules.overHomEquivRestrictHom _ _ V).trans
    (Iso.homCongr (restrictDifferentialsIso f V) (restrictConormalIso f V)))

lemma liftBandSectionsEquiv_add (V : X.Opens) (a b : Γ(liftBandModule f t, V)) :
    liftBandSectionsEquiv f V (a + b) =
      liftBandSectionsEquiv f V a + liftBandSectionsEquiv f V b := by
  have : Stacks.Modules.overHomEquivRestrictHom _ _ V (sectionsSheafHomModulesEquiv _ _ V (a + b)) =
      Stacks.Modules.overHomEquivRestrictHom _ _ V (sectionsSheafHomModulesEquiv _ _ V a) +
        Stacks.Modules.overHomEquivRestrictHom _ _ V (sectionsSheafHomModulesEquiv _ _ V b) :=
    rfl
  simp only [liftBandSectionsEquiv, Equiv.trans_apply, this, Iso.homCongr_apply,
    Preadditive.add_comp, Preadditive.comp_add]

lemma relativeDifferentialsMap_comp_liftBandSectionsEquiv (V : X.Opens)
    (θ : Γ(liftBandModule f t, V)) :
    Scheme.Hom.relativeDifferentialsMap V.ι f (V.ι ≫ f) (𝟙 S) (by rw [Category.comp_id]) ≫
      liftBandSectionsEquiv f V θ =
      (Scheme.Modules.restrictFunctorIsoPullback V.ι).inv.app _ ≫
        Stacks.Modules.overHomEquivRestrictHom _ _ V (sectionsSheafHomModulesEquiv _ _ V θ) ≫
          (Scheme.Modules.restrictFunctorIsoPullback V.ι).hom.app _ ≫
            (pullbackConormalCompIso (t := t) V.ι rfl).hom := by
  simp only [liftBandSectionsEquiv, Equiv.trans_apply, Iso.homCongr_apply,
    restrictDifferentialsIso, restrictConormalIso, Iso.trans_inv, Iso.trans_hom, asIso_inv,
    Iso.app_inv, Iso.app_hom, Category.assoc, IsIso.hom_inv_id_assoc]

/-- The map `Ω_{V/S} ⟶ (V.ι ≫ f)^*𝒞` attached to a section `θ` of `ℋom(Ω, f^*𝒞)` over `V`, on
`d(V.ι^♯ x)`: the value of `θ` on `dx` (restricted to `V ∩ A`), pulled back to `V`. -/
lemma liftBandSectionsEquiv_app_d (V : X.Opens) (θ : Γ(liftBandModule f t, V)) (A : X.Opens)
    (x : Γ(X, A)) :
    (Scheme.Modules.Hom.app (liftBandSectionsEquiv f V θ) (V.ι ⁻¹ᵁ A)).hom
        ((Scheme.Hom.universalRelativeDerivation (V.ι ≫ f)).d ((V.ι.app A).hom x)) =
      (pullbackConormalModule (V.ι ≫ f) t).presheaf.map
        (homOfLE (V.ι.preimage_image_eq (V.ι ⁻¹ᵁ A)).ge).op
        ((Scheme.Modules.Hom.app ((Scheme.Modules.pullbackPushforwardAdjunction V.ι).homEquiv _ _
          (pullbackConormalCompIso (t := t) V.ι rfl).hom) (V.ι ''ᵁ (V.ι ⁻¹ᵁ A))).hom
          (((sectionsSheafHomModulesEquiv _ _ V θ).val.app
            (op (Over.mk (homOfLE (V.ι_image_le (V.ι ⁻¹ᵁ A)))))).hom
            ((Scheme.Hom.relativeDifferentials f).presheaf.map
              (homOfLE (V.ι.image_preimage_le A)).op
              ((Scheme.Hom.universalRelativeDerivation f).d x)))) := by
  rw [app_d_of_relativeDifferentialsMap_comp V.ι rfl _ _
    (relativeDifferentialsMap_comp_liftBandSectionsEquiv f V θ) A x]
  refine (homEquiv_restrictFunctorIsoPullback_inv_comp_app V.ι
    (Stacks.Modules.overHomEquivRestrictHom _ _ V (sectionsSheafHomModulesEquiv _ _ V θ) ≫
      (Scheme.Modules.restrictFunctorIsoPullback V.ι).hom.app _ ≫
        (pullbackConormalCompIso (t := t) V.ι rfl).hom) A _).trans ?_
  refine (Modules.comp_app_apply _ _ _ _).trans ?_
  refine (restrictFunctorIsoPullback_hom_comp_app V.ι
    (pullbackConormalCompIso (t := t) V.ι rfl).hom (V.ι ⁻¹ᵁ A) _).trans ?_
  exact congrArg _ (congrArg _ (overHomEquivRestrictHom_app _ _ V _ _ _))

section Naturality

variable (hst : t.ker ^ 2 = ⊥)

include hst in
lemma homEquiv_pullbackConormalCompIso_comp_of_eq {Y Z : Scheme.{u}} (k : Z ⟶ Y) (i : Y ⟶ X)
    (j : Z ⟶ X) (hkij : k ≫ i = j) {fY : Y ⟶ S} {fZ : Z ⟶ S} (hi : i ≫ f = fY)
    (hk : k ≫ fY = fZ) (hj : j ≫ f = fZ) (B : X.Opens) (c : Γ(pullbackConormalModule f t, B)) :
    (Scheme.Modules.Hom.app ((Scheme.Modules.pullbackPushforwardAdjunction k).homEquiv _ _
        (pullbackConormalCompIso (t := t) k hk).hom) (i ⁻¹ᵁ B)).hom
      ((Scheme.Modules.Hom.app ((Scheme.Modules.pullbackPushforwardAdjunction i).homEquiv _ _
        (pullbackConormalCompIso (t := t) i hi).hom) B).hom c) =
    (pullbackConormalModule fZ t).presheaf.map (eqToHom (by rw [← hkij]; rfl)).op
      ((Scheme.Modules.Hom.app ((Scheme.Modules.pullbackPushforwardAdjunction j).homEquiv _ _
        (pullbackConormalCompIso (t := t) j hj).hom) B).hom c) := by
  subst hk hi hkij
  exact (homEquiv_pullbackConormalCompIso_comp hst k i B c).trans
    (modules_map_self (pullbackConormalModule (k ≫ i ≫ f) t) _ _).symm

omit [IsClosedImmersion t] in
lemma restrict_compat_of_comp {V W : X.Opens} (k : W.toScheme ⟶ V.toScheme) {M : X.Modules}
    {N : W.toScheme.Modules} {P : V.toScheme.Modules}
    (gW : M ⟶ (Scheme.Modules.pushforward W.ι).obj N)
    (gV : M ⟶ (Scheme.Modules.pushforward V.ι).obj P)
    (gk : P ⟶ (Scheme.Modules.pushforward k).obj N)
    {B B' : X.Opens} (hB : B' ≤ B) {U : W.toScheme.Opens} {U' : V.toScheme.Opens}
    (e₁ : op (W.ι ⁻¹ᵁ B') ⟶ op U) (e₂ : op (V.ι ⁻¹ᵁ B) ⟶ op U') (e₃ : op (k ⁻¹ᵁ U') ⟶ op U)
    (e₀ : op (W.ι ⁻¹ᵁ B) ⟶ op (k ⁻¹ᵁ V.ι ⁻¹ᵁ B))
    (H : ∀ c, (Scheme.Modules.Hom.app gk (V.ι ⁻¹ᵁ B)).hom ((Scheme.Modules.Hom.app gV B).hom c) =
      N.presheaf.map e₀ ((Scheme.Modules.Hom.app gW B).hom c)) (c : Γ(M, B)) :
    N.presheaf.map e₁ ((Scheme.Modules.Hom.app gW B').hom (M.presheaf.map (homOfLE hB).op c)) =
      N.presheaf.map e₃ ((Scheme.Modules.Hom.app gk U').hom
        (P.presheaf.map e₂ ((Scheme.Modules.Hom.app gV B).hom c))) := by
  have h1 : (Scheme.Modules.Hom.app gW B').hom (M.presheaf.map (homOfLE hB).op c) =
      N.presheaf.map (homOfLE (W.ι.preimage_mono hB)).op ((Scheme.Modules.Hom.app gW B).hom c) :=
    Modules.app_map gW hB c
  have h2 : (Scheme.Modules.Hom.app gk U').hom
      (P.presheaf.map e₂ ((Scheme.Modules.Hom.app gV B).hom c)) =
      N.presheaf.map (homOfLE (k.preimage_mono (leOfHom e₂.unop))).op
        (N.presheaf.map e₀ ((Scheme.Modules.Hom.app gW B).hom c)) :=
    (Modules.app_map' gk e₂ _).trans (congrArg _ (H c))
  rw [h1, h2]
  exact modules_map_map_eq_map_map_map N _ _ _ _ _ _

include hst in
/-- The identifications `(f^*𝒞)|_V ≅ (V.ι ≫ f)^*𝒞` are compatible with restriction along
`W ≤ V`, on sections. -/
lemma homEquiv_pullbackConormalCompIso_restrict {V W : X.Opens} (h : W ≤ V) {B B' : X.Opens}
    (hB : B' ≤ B) {U : W.toScheme.Opens} {U' : V.toScheme.Opens} (e₁ : op (W.ι ⁻¹ᵁ B') ⟶ op U)
    (e₂ : op (V.ι ⁻¹ᵁ B) ⟶ op U') (e₃ : op (X.homOfLE h ⁻¹ᵁ U') ⟶ op U)
    (c : Γ(pullbackConormalModule f t, B)) :
    (pullbackConormalModule (W.ι ≫ f) t).presheaf.map e₁
      ((Scheme.Modules.Hom.app ((Scheme.Modules.pullbackPushforwardAdjunction W.ι).homEquiv _ _
        (pullbackConormalCompIso (t := t) (f₂ := f) W.ι rfl).hom) B').hom
        ((pullbackConormalModule f t).presheaf.map (homOfLE hB).op c)) =
    (pullbackConormalModule (W.ι ≫ f) t).presheaf.map e₃
      ((Scheme.Modules.Hom.app ((Scheme.Modules.pullbackPushforwardAdjunction
        (X.homOfLE h)).homEquiv _ _
          (pullbackConormalCompIso (t := t) (X.homOfLE h) (X.homOfLE_ι_assoc h f)).hom) U').hom
        ((pullbackConormalModule (V.ι ≫ f) t).presheaf.map e₂
          ((Scheme.Modules.Hom.app ((Scheme.Modules.pullbackPushforwardAdjunction V.ι).homEquiv _ _
            (pullbackConormalCompIso (t := t) (f₂ := f) V.ι rfl).hom) B).hom c))) :=
  restrict_compat_of_comp _ _ _ _ hB e₁ e₂ e₃ _
    (homEquiv_pullbackConormalCompIso_comp_of_eq f hst (X.homOfLE h) V.ι W.ι (X.homOfLE_ι h) rfl
      (X.homOfLE_ι_assoc h f) rfl B) c

include hst in
/-- `liftBandSectionsEquiv` is natural: restricting a section of `ℋom(Ω_{X/S}, f^*𝒞)` from `V`
to `W` is pulling back the corresponding map `Ω_{V/S} ⟶ (V.ι ≫ f)^*𝒞` along `W ⟶ V`. -/
theorem liftBandSectionsEquiv_map {V W : X.Opens} (h : W ≤ V) (θ : Γ(liftBandModule f t, V)) :
    liftBandSectionsEquiv f W ((liftBandModule f t).presheaf.map (homOfLE h).op θ) =
      pullHom (X.homOfLE h) (X.homOfLE_ι_assoc h f) (liftBandSectionsEquiv f V θ) := by
  refine relativeDifferentials_hom_ext W.ι rfl fun A x ↦ ?_
  have hBW : W.ι ''ᵁ W.ι ⁻¹ᵁ A ≤ V.ι ''ᵁ V.ι ⁻¹ᵁ A := by
    rw [Scheme.Hom.image_preimage_eq_opensRange_inf, Scheme.Hom.image_preimage_eq_opensRange_inf,
      Scheme.Opens.opensRange_ι, Scheme.Opens.opensRange_ι]
    exact inf_le_inf_right A h
  have hBV : V.ι ''ᵁ V.ι ⁻¹ᵁ A ≤ A := V.ι.image_preimage_le A
  refine (liftBandSectionsEquiv_app_d f W _ A x).trans ?_
  rw [app_d_comp_congr _ (X.homOfLE_ι h).symm A x, pullHom_app_d,
    liftBandSectionsEquiv_app_d f V θ A x, sheafHomModules_map_app h θ _ _,
    ← modules_map_map (Scheme.Hom.relativeDifferentials f) (homOfLE hBV).op (homOfLE hBW).op _
      ((Scheme.Hom.universalRelativeDerivation f).d x),
    overHom_app_map _ (V.ι_image_le (V.ι ⁻¹ᵁ A)) hBW]
  exact homEquiv_pullbackConormalCompIso_restrict f hst h hBW _ _ _ _

/-- III.6.1 as an isomorphism of sheaves: the presheaf of sections of
`𝒢 = ℋom(Ω_{X/S}, f^*𝒞_{S/S'})` is isomorphic to the band `liftBandPresheaf`
(`V ↦ Hom(Ω_{V/S}, (V.ι ≫ f)^*𝒞)`, restriction `pullHom`) by which `𝒢` acts on local lifts. -/
noncomputable def liftBandSheafHomIso :
    (liftBandModule f t).presheaf ≅ liftBandPresheaf hst f :=
  NatIso.ofComponents (fun V ↦ (AddEquiv.mk' (liftBandSectionsEquiv f V.unop)
    (liftBandSectionsEquiv_add f V.unop)).toAddCommGrpIso) fun {V W} i ↦ by
    obtain ⟨V⟩ := V
    obtain ⟨W⟩ := W
    have h : W ≤ V := leOfHom i.unop
    rw [Subsingleton.elim i (homOfLE h).op]
    refine AddCommGrpCat.ext fun θ ↦ ?_
    refine (liftBandSectionsEquiv_map f hst h θ).trans ?_
    exact (liftBandPresheaf_map_apply hst f h _).symm

end Naturality

/-- `LiftBandSheafHomStatement` holds: the band `liftBandPresheaf` is the presheaf of sections
of `ℋom(Ω_{X/S}, f^*𝒞_{S/S'})`. -/
theorem liftBandSheafHomStatement : LiftBandSheafHomStatement.{u} :=
  fun hst f ↦ ⟨(liftBandSheafHomIso f hst).symm⟩

variable {f}

/-- III.6.7 (existence): let `S₀ ⊆ S'` be a first order thickening (`𝒞` the ideal of `S₀`, of
square zero) with `S'` locally noetherian, and `X` a quasi-compact smooth `S₀`-scheme with
affine diagonal (e.g. separated). If `H²(X, 𝒢) = 0` for `𝒢 = ℋom(Ω_{X/S₀}, f^*𝒞)`, then `X`
lifts to a smooth `S'`-scheme: there is a smooth `Y ⟶ S'` with a cartesian square `X ⟶ Y`,
`X ⟶ S₀`, `Y ⟶ S'`, `S₀ ⟶ S'`.

Differences from SGA: SGA writes `𝒢 = 𝔤_{X₀/S₀} ⊗ gr^{n+1}` (for `S'` the `(n+1)`-st
infinitesimal neighbourhood in an adic system; here any first order thickening) and assumes `X`
separated; `X` is assumed quasi-compact, as needed for Leray's theorem on a finite affine cover,
and `S'` locally noetherian. -/
theorem exists_smooth_lift_of_subsingleton_H_liftBandModule (hst : t.ker ^ 2 = ⊥)
    [IsLocallyNoetherian S'] [Smooth f] [CompactSpace X]
    [IsAffineHom (pullback.diagonal (terminal.from X))]
    (hF : Subsingleton ((liftBandModule f t).H 2)) :
    ∃ (Y : Scheme.{u}) (g : Y ⟶ S') (_ : Smooth g) (k : X ⟶ Y), IsPullback k f g t :=
  exists_smooth_lift_of_liftBandSheafHomStatement hst liftBandSheafHomStatement hF

end SGA.SGA1.ExposeIII
