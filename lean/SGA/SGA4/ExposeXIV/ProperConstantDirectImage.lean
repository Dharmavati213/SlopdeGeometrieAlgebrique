/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeXIII.ConstructibleSubsheaf
import StacksFrontier.AlgebraicGeometry.Limits.EventuallyProperOverLimit
import StacksFrontier.AlgebraicGeometry.Limits.NoetherianApproximation.Absolute

/-!
# SGA 4 XIV 1.1: the direct image of a finite constant sheaf over a quasi-compact quasi-separated base

Let `f : X ⟶ S` be proper and of finite presentation, with `S` quasi-compact and quasi-separated, and let `E` be a finite set.
Then the direct image `f_* E` of the constant sheaf `E` is constructible (`isConstructibleSheaf_pushforward_constantSheaf`).
There is no noetherian hypothesis. This is the first step of XIV 1.1 for sheaves of sets over such a base.

How it works.

1. Write `S` as a limit of noetherian schemes `S_i` with affine transition maps (Stacks 01ZA).
2. `f` is the base change of a proper morphism `f_i : X_i ⟶ S_i` of finite presentation (Stacks 01ZM and 081F).
3. On the noetherian scheme `S_i`, the sheaf `f_{i*} E` is constructible (`isConstructibleSheaf_pushforward_of_isProper`,
   SGA 1 XIII). So is its inverse image on `S`.
4. By proper base change in degree 0 (XII 5.1 (i)), this inverse image is `f_* E`.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry
open AlgebraicGeometry.Scheme (etalePullback etalePushforward etaleBaseChangeMap etalePullbackConstantSheafIso
  IsConstructibleSheaf isLocallyConstantFiniteSheaf_constantSheaf)

-- See the comment in `SGA.Foundations.Etale.Functoriality`.
set_option backward.isDefEq.respectTransparency false

namespace SGA.SGA4.ExposeXIV

/-- If `f : X ⟶ S` is isomorphic, over `S`, to the base change of `Z ⟶ T` along `p : S ⟶ T`, then the square made of
`f`, `Z ⟶ T` and `p` is cartesian. -/
theorem isPullback_of_iso_overPullback {S T X : Scheme.{u}} (p : S ⟶ T) (f : X ⟶ S) (Z : Over T)
    (e : Over.mk f ≅ (Over.pullback p).obj Z) :
    IsPullback (e.hom.left ≫ pullback.fst Z.hom p) f Z.hom p := by
  have hw : e.hom.left ≫ pullback.snd Z.hom p = f := Over.w e.hom
  refine IsPullback.of_iso_pullback ⟨?_⟩ ((Over.forget S).mapIso e) rfl hw
  rw [Category.assoc, pullback.condition, ← Category.assoc, hw]

/-- XIV.1.1, sheaves of sets, for a finite constant sheaf: let `f : X ⟶ S` be proper and of finite presentation, with `S`
quasi-compact and quasi-separated, and let `E` be a finite set. Then the direct image `f_* E` of the constant sheaf is
constructible.

This is a step of SGA's proof, over a quasi-compact and quasi-separated base. (SGA's base is any scheme; SGA's notion of
constructible asks for the condition on each affine open set.) -/
theorem isConstructibleSheaf_pushforward_constantSheaf {X S : Scheme.{u}} [CompactSpace S] [QuasiSeparatedSpace S]
    (f : X ⟶ S) [IsProper f] (hf : FinitePresentation f) (E : Type u) [Finite E] :
    IsConstructibleSheaf ((etalePushforward f).obj ((constantSheaf X.smallEtaleTopology (Type u)).obj E)) := by
  obtain ⟨I, _, _, _, D, c, haff, -, -, hN, hc, hq, ⟨hlim⟩, hpt⟩ := exists_isLimit_finiteType_isNoetherian S
  subst hpt
  have : ∀ {i j : Iᵒᵖ} (v : i ⟶ j), IsAffineHom (D.map v) := haff
  have : ∀ i, CompactSpace (D.obj i) := hc
  have : ∀ i, QuasiSeparatedSpace (D.obj i) := hq
  have : IsProper (Over.mk f).hom := ‹IsProper f›
  obtain ⟨j, Z, -, hZ, ⟨e⟩⟩ :=
    exists_isProper_finitePresentation_overPullbackObj_of_isLimit D c hlim (Over.mk f) hf
  have : IsNoetherian (D.obj j) := hN j
  have : IsProper Z.hom := hZ
  have hsq := isPullback_of_iso_overPullback (c.π.app j) f Z e
  -- `f_{j*} E` is constructible on the noetherian stage, and so is its inverse image on `S`
  have hB := (SGA.SGA1.ExposeXIII.isConstructibleSheaf_pushforward_of_isProper Z.hom
    (isLocallyConstantFiniteSheaf_constantSheaf Z.left E)).etalePullback (c.π.app j)
  -- proper base change in degree 0
  have : IsIso ((etaleBaseChangeMap hsq.w).app ((constantSheaf Z.left.smallEtaleTopology (Type u)).obj E)) :=
    Scheme.isIso_etaleBaseChangeMap_of_isProper hsq _
  exact hB.of_iso (asIso ((etaleBaseChangeMap hsq.w).app _) ≪≫
    (etalePushforward f).mapIso ((etalePullbackConstantSheafIso _).app E))

end SGA.SGA4.ExposeXIV
