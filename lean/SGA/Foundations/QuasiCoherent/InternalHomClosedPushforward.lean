/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.PullbackInternalHom
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.SheafHomFilteredColimit
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.SheafHomPrecomposition
import StacksFrontier.AlgebraicGeometry.Thickenings.FirstOrderConormalInclusion
import StacksFrontier.AlgebraicGeometry.ClosedPushforward.Basic

/-!
# Internal homs into a direct image, and the conormal sheaf of a thickening

Three facts about sheaves of modules on schemes, used to compute the groups `𝒢` of SGA 1 III.5
(the internal homs `ℋom(g^*Ω, 𝒞)` into a conormal sheaf):

* `AlgebraicGeometry.SheafHom.objIsoOfIso`: internal homs of isomorphic pairs of modules are
  isomorphic. Internal homs are the characterised objects `SheafHom` of the Stacks Project in Lean
  (Tag 01CO), so this is precomposition and postcomposition (`SheafHom.precomp`,
  `SheafHom.postcomp`).
* `AlgebraicGeometry.SheafHom.objIsoPushforward`: for a morphism of schemes `f : X ⟶ Y`,
  `ℋom_{𝒪_Y}(M, f_* N) ≅ f_* ℋom_{𝒪_X}(f^* M, N)` (the internal form of the adjunction
  `f^* ⊣ f_*`; Stacks `pushforwardInternalHomPullbackIso`, SGA 4 IV 13.4).
* `AlgebraicGeometry.Scheme.Hom.conormalSheafIsoPushforward`: for a first-order thickening
  `u : Z ⟶ Z'` (a closed immersion with ideal `ℐ`, `ℐ² = 0`) and a closed immersion
  `ι : W ⟶ Z`, an isomorphism `ℐ ≅ (ι ≫ u)_* N` gives `𝒞_{Z/Z'} ≅ ι_* N` (Stacks, Tag 01R3 and
  the full faithfulness of `u_*`, Tag 08KS).

`AlgebraicGeometry.Scheme.Modules.modulePullbackIso` identifies the pullback of modules of the
Stacks Project in Lean with Mathlib's.
-/

universe u

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open RingedSpaceModuleAdjunction

namespace AlgebraicGeometry

namespace SheafHom

variable {X : TopCat.{u}} {Rc : TopCat.Sheaf CommRingCat.{u} X}

/-- Internal homs out of isomorphic modules are isomorphic: precomposition with the
isomorphism. -/
noncomputable def objIsoOfIsoLeft {F F' G : _root_.SheafOfModules.{u} (structureSheaf Rc)}
    (e : F ≅ F') (H : _root_.SheafHom Rc F G) (H' : _root_.SheafHom Rc F' G) :
    H.obj ≅ H'.obj where
  hom := _root_.SheafHom.precomp e.inv H H'
  inv := _root_.SheafHom.precomp e.hom H' H
  hom_inv_id := by
    rw [← _root_.SheafHom.precomp_comp, e.hom_inv_id, _root_.SheafHom.precomp_id]
  inv_hom_id := by
    rw [← _root_.SheafHom.precomp_comp, e.inv_hom_id, _root_.SheafHom.precomp_id]

/-- Internal homs into isomorphic modules are isomorphic: postcomposition with the
isomorphism. -/
noncomputable def objIsoOfIsoRight {F G G' : _root_.SheafOfModules.{u} (structureSheaf Rc)}
    (e : G ≅ G') (H : _root_.SheafHom Rc F G) (H' : _root_.SheafHom Rc F G') :
    H.obj ≅ H'.obj where
  hom := _root_.SheafHom.postcomp e.hom H H'
  inv := _root_.SheafHom.postcomp e.inv H' H
  hom_inv_id := by
    rw [← _root_.SheafHom.postcomp_comp, e.hom_inv_id, _root_.SheafHom.postcomp_id]
  inv_hom_id := by
    rw [← _root_.SheafHom.postcomp_comp, e.inv_hom_id, _root_.SheafHom.postcomp_id]

/-- Internal homs of isomorphic pairs of modules are isomorphic. -/
noncomputable def objIsoOfIso {F F' G G' : _root_.SheafOfModules.{u} (structureSheaf Rc)}
    (e : F ≅ F') (e' : G ≅ G') (H : _root_.SheafHom Rc F G) (H' : _root_.SheafHom Rc F' G') :
    H.obj ≅ H'.obj :=
  objIsoOfIsoLeft e H (Stacks.SheafOfModules.canonicalSheafHom F' G) ≪≫
    objIsoOfIsoRight e' _ H'

/-- The internal hom out of a fixed module is additive in the target (it adds on sections). -/
lemma additive_ihomFunctor (F : _root_.SheafOfModules.{u} (structureSheaf Rc)) :
    (Stacks.SheafOfModules.ihomFunctor Rc F).Additive where
  map_add := by intros; ext U x; rfl

attribute [local instance] HasFiniteBiproducts.of_hasFiniteProducts in
/-- Internal homs into a finite biproduct: `ℋom(F, G^d) ≅ ℋom(F, G)^d`. -/
noncomputable def objIsoBiproduct {F G : _root_.SheafOfModules.{u} (structureSheaf Rc)} {d : ℕ}
    (H : _root_.SheafHom Rc F (⨁ fun _ : Fin d ↦ G)) (H' : _root_.SheafHom Rc F G) :
    H.obj ≅ ⨁ fun _ : Fin d ↦ H'.obj :=
  haveI := additive_ihomFunctor F
  _root_.SheafHom.objIso H (Stacks.SheafOfModules.canonicalSheafHom F _) ≪≫
    (Stacks.SheafOfModules.ihomFunctor Rc F).mapBiproduct _ ≪≫
    biproduct.mapIso fun _ ↦ _root_.SheafHom.objIso (Stacks.SheafOfModules.canonicalSheafHom F G) H'

end SheafHom

/-- The pullback of modules along a morphism of schemes of the Stacks Project in Lean
(`RingedSpaceModuleAdjunction.modulePullback`, the left adjoint of the pushforward of the
underlying ringed spaces) is Mathlib's `Scheme.Modules.pullback`: both are left adjoint to the
same functor. -/
noncomputable def Scheme.Modules.modulePullbackIso {X Y : Scheme.{u}} (f : X ⟶ Y) :
    modulePullback f.toLRSHom.toShHom ≅ Scheme.Modules.pullback f :=
  Adjunction.leftAdjointUniq (modulePullbackPushforwardAdjunction f.toLRSHom.toShHom)
    (Scheme.Modules.pullbackPushforwardAdjunction f)

namespace SheafHom

/-- **The internal form of the adjunction `f^* ⊣ f_*`**: for a morphism of schemes `f : X ⟶ Y`,
an `𝒪_Y`-module `M` and an `𝒪_X`-module `N`, `ℋom_{𝒪_Y}(M, f_* N) ≅ f_* ℋom_{𝒪_X}(f^* M, N)`.
The internal homs are any `SheafHom` packages for the two pairs. -/
noncomputable def objIsoPushforward {X Y : Scheme.{u}} (f : X ⟶ Y) (M : Y.Modules)
    (N : X.Modules) (H : _root_.SheafHom Y.sheaf M ((Scheme.Modules.pushforward f).obj N))
    (H' : _root_.SheafHom X.sheaf ((Scheme.Modules.pullback f).obj M) N) :
    H.obj ≅ (Scheme.Modules.pushforward f).obj H'.obj :=
  _root_.SheafHom.objIso H (Stacks.SheafOfModules.canonicalSheafHom M _) ≪≫
    (Stacks.PullbackSheafTensor.pushforwardInternalHomPullbackIso f.toLRSHom.toShHom M).app
      N ≪≫
    (Scheme.Modules.pushforward f).mapIso
      (objIsoOfIsoLeft ((Scheme.Modules.modulePullbackIso f).app M)
        (Stacks.SheafOfModules.canonicalSheafHom _ N) H')

end SheafHom

/-- **The conormal sheaf of a first-order thickening, from its ideal sheaf.** Let `u : Z ⟶ Z'` be
a closed immersion whose ideal sheaf `ℐ` has square zero, `ι : W ⟶ Z` a morphism and `N` an
`𝒪_W`-module. An isomorphism of `𝒪_{Z'}`-modules `ℐ ≅ (ι ≫ u)_* N` gives an isomorphism of
`𝒪_Z`-modules `𝒞_{Z/Z'} ≅ ι_* N`: the conormal sheaf pushes forward to `ℐ/ℐ² = ℐ`
(Stacks, Tag 01R3; `Stacks.Thickenings.isIso_canonicalConormalQuotientMap`), and `u_*` is fully
faithful (Stacks, Tag 08KS). -/
noncomputable def Scheme.Hom.conormalSheafIsoPushforward {W Z Z' : Scheme.{u}} (u : Z ⟶ Z')
    [IsClosedImmersion u] (hsq : u.ker ^ 2 = ⊥) (ι : W ⟶ Z) (N : W.Modules)
    (e : Stacks.ClosedImmersion.idealSheaf u.toLRSHom.toShHom ≅
      (Scheme.Modules.pushforward (ι ≫ u)).obj N) :
    Stacks.Conormal.conormalSheaf u ≅ (Scheme.Modules.pushforward ι).obj N :=
  haveI := Stacks.Thickenings.isIso_canonicalConormalQuotientMap u hsq
  (Stacks.ClosedImmersion.fullyFaithfulPushforward u).preimageIso
    ((asIso (Stacks.Immersion.canonicalConormalQuotientMap u)).symm ≪≫ e ≪≫
      ((Scheme.Modules.pushforwardComp ι u).app N).symm)

end AlgebraicGeometry
