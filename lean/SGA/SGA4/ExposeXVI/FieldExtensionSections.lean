/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeXIII.ProperBaseChangeField
import SGA.SGA4.ExposeXII.TorsorsAlongMorphism

/-!
# SGA 4, Exposé XVI, 1.6 for sheaves of sets and of groups

Let `k ⊂ K` be separably closed fields and `X` any scheme over `k`.

* `restrictsBijectively_of_isSepClosed`: a sheaf of sets on `X` has the same sections on `X` and on `X_K` (degree 0 of 1.6).
* `injective_H1_of_isSepClosed`: for a sheaf of groups `G`, the map `H¹(X, G) → H¹(X_K, G_K)` is injective. SGA says that it is
  bijective, if `G` is ind-finite of order prime to `char k`; we do not prove the surjectivity.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry
open AlgebraicGeometry.Scheme (RestrictsBijectively)

namespace SGA.SGA4.ExposeXVI

variable {k K : Type u} [Field k] [Field K] [Algebra k K] [IsSepClosed k] {X X' : Scheme.{u}} {f : X ⟶ Spec (.of k)} {h : X' ⟶ X}
  {f' : X' ⟶ Spec (.of K)} (hsq : IsPullback h f' f (Spec.map (CommRingCat.ofHom (algebraMap k K))))

include hsq

/-- The case where `K` is algebraically closed. -/
lemma restrictsBijectively_of_isAlgClosed [IsAlgClosed K] (F : Sheaf X.smallEtaleTopology (Type u)) :
    RestrictsBijectively h F := by
  have h₁ := SGA.SGA1.ExposeXIII.geometricallyConnected_specMap_of_isSepClosed k K
  have h₂ : GeometricallyConnected h := MorphismProperty.of_isPullback hsq.flip h₁
  have h₃ : Flat (Spec.map (CommRingCat.ofHom (algebraMap k K))) := inferInstance
  have h₄ : Flat h := MorphismProperty.of_isPullback hsq.flip h₃
  have h₅ : QuasiCompact h := MorphismProperty.of_isPullback hsq.flip inferInstance
  exact RestrictsBijectively.of_geometricallyConnected h F

/-- XVI.1.6, sheaves of sets, `q = 0`: let `k ⊂ K` be separably closed fields and `X` a scheme over `k`. A sheaf of sets on `X` has the
same sections on `X` and on `X_K`. -/
theorem restrictsBijectively_of_isSepClosed [IsSepClosed K] (F : Sheaf X.smallEtaleTopology (Type u)) :
    RestrictsBijectively h F := by
  let Ω := AlgebraicClosure K
  let : Algebra k Ω := inferInstance
  have : IsScalarTower k K Ω := inferInstance
  let g := Spec.map (CommRingCat.ofHom (algebraMap K Ω))
  let c := pullback.fst f' g
  have hc : IsPullback c (pullback.snd f' g) f' g := IsPullback.of_hasPullback _ _
  have e : g ≫ Spec.map (CommRingCat.ofHom (algebraMap k K)) = Spec.map (CommRingCat.ofHom (algebraMap k Ω)) := by
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, ← IsScalarTower.algebraMap_eq]
  have hcomp : IsPullback (c ≫ h) (pullback.snd f' g) f (Spec.map (CommRingCat.ofHom (algebraMap k Ω))) :=
    e ▸ hc.paste_horiz hsq
  exact (RestrictsBijectively.comp_iff_right (restrictsBijectively_of_isAlgClosed hc _)).1
    (restrictsBijectively_of_isAlgClosed hcomp F)

/-- XVI.1.6, sheaves of groups, half of `q = 1`: let `k ⊂ K` be separably closed fields and `X` a scheme over `k`. For every sheaf of
groups `G` on `X`, the map `H¹(X, G) → H¹(X_K, G_K)` is injective. -/
theorem injective_H1_of_isSepClosed [IsSepClosed K] {G : X.Etaleᵒᵖ ⥤ GrpCat.{u}}
    (hG : Presieve.IsSheaf X.smallEtaleTopology (G ⋙ CategoryTheory.forget GrpCat)) :
    Function.Injective (Scheme.H1.etalePullback h hG) :=
  ExposeXII.injective_H1_etalePullback h hG (restrictsBijectively_of_isSepClosed hsq)

end SGA.SGA4.ExposeXVI
