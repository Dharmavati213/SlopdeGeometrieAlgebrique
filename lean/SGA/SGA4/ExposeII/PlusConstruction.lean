/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import Mathlib.CategoryTheory.Sites.LeftExact

/-!
# SGA 4, Exposé II, 3.2: the functor `L`

SGA's functor `L` on presheaves of sets is mathlib's `GrothendieckTopology.plusFunctor`, and
`ℓ(F) : F → LF` is `GrothendieckTopology.toPlus`. The site is small up to size, as in mathlib.

* 3.2 (1): `L` commutes with finite limits (`plusFunctor_preservesFiniteLimits`).
* 3.2 (2): `LF` is separated (`plus_isSeparated`).
* 3.2 (3): `F` is separated if and only if `ℓ(F)` is injective (`isSeparated_iff_mono_toPlus`), and
  then `LF` is a sheaf (`plus_isSheaf_of_isSeparated`).
* 3.2 (4): `F` is a sheaf if and only if `ℓ(F)` is an isomorphism (`isSheaf_iff_isIso_toPlus`).
-/

universe v u

open CategoryTheory Limits Opposite

namespace SGA.SGA4.ExposeII

variable {C : Type u} [Category.{v} C] (J : GrothendieckTopology C)

/-- II.3.2 (1): the functor `L` commutes with finite limits. -/
theorem plusFunctor_preservesFiniteLimits :
    PreservesFiniteLimits (J.plusFunctor (Type (max v u))) :=
  inferInstance

variable (F : Cᵒᵖ ⥤ Type (max v u))

/-- II.3.2 (2): the presheaf `LF` is separated. -/
theorem plus_isSeparated : Presieve.IsSeparated J (J.plusObj F) := by
  intro X S hS x a b ha hb
  refine GrothendieckTopology.Plus.sep F (⟨S, hS⟩ : J.Cover X) a b fun I => ?_
  exact (ha _ I.hf).trans (hb _ I.hf).symm

/-- II.3.2 (3), second part: if `F` is separated, then `LF` is a sheaf. -/
theorem plus_isSheaf_of_isSeparated (hF : Presieve.IsSeparated J F) :
    Presheaf.IsSheaf J (J.plusObj F) := by
  refine GrothendieckTopology.Plus.isSheaf_of_sep F fun X S a b h => ?_
  exact (hF S.1 S.2).ext fun Y f hf => h ⟨Y, f, hf⟩

/-- II.3.2 (3), first part: `F` is separated if and only if `F → LF` is a monomorphism. -/
theorem isSeparated_iff_mono_toPlus : Presieve.IsSeparated J F ↔ Mono (J.toPlus F) := by
  constructor
  · intro hF
    have hinj : ∀ X, Function.Injective ((J.toPlus F).app X) := fun X =>
      GrothendieckTopology.Plus.inj_of_sep F (fun X S a b h =>
        (hF S.1 S.2).ext fun Y f hf => h ⟨Y, f, hf⟩) X.unop
    have : ∀ X, Mono ((J.toPlus F).app X) := fun X => (mono_iff_injective _).2 (hinj X)
    exact NatTrans.mono_of_mono_app _
  · intro h X S hS x a b ha hb
    have hinj : Function.Injective ((J.toPlus F).app (op X)) :=
      (mono_iff_injective _).1 inferInstance
    refine hinj (GrothendieckTopology.Plus.sep F (⟨S, hS⟩ : J.Cover X) _ _ fun I => ?_)
    have h1 : F.map I.f.op a = F.map I.f.op b := (ha _ I.hf).trans (hb _ I.hf).symm
    have hn : ∀ c : F.obj (op X), (J.plusObj F).map I.f.op ((J.toPlus F).app (op X) c) =
        (J.toPlus F).app (op I.Y) (F.map I.f.op c) := fun c =>
      (NatTrans.naturality_apply (J.toPlus F) I.f.op c).symm
    rw [hn, hn, h1]

/-- II.3.2 (4): `F` is a sheaf if and only if `F → LF` is an isomorphism. -/
theorem isSheaf_iff_isIso_toPlus : Presheaf.IsSheaf J F ↔ IsIso (J.toPlus F) := by
  constructor
  · intro hF
    exact J.isIso_toPlus_of_isSheaf F hF
  · intro h
    have hsep : Presieve.IsSeparated J F := (isSeparated_iff_mono_toPlus J F).2 inferInstance
    exact (Presheaf.isSheaf_of_iso_iff (asIso (J.toPlus F))).2
      (plus_isSheaf_of_isSeparated J F hsep)

end SGA.SGA4.ExposeII
