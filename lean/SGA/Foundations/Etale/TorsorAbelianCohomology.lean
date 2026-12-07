/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.Etale.TorsorProduct
import StacksFrontier.CategoryTheory.Sites.Cohomology.Torsors.PicardGroupOfARingedSiteGeneral.H1UnitsPicardGroup

/-!
# Torsors under an abelian sheaf and its first cohomology group

Let `H` be an abelian sheaf on a site, and `H.toGrpPresheaf` the same sheaf, with its groups
written multiplicatively. The set `H1 J H.toGrpPresheaf` of isomorphism classes of torsors of this
repository is in bijection with `H¹(H) = Ext¹(ℤ, H)` (`Sheaf.h1EquivH`). The trivial torsor goes to `0`
(`Sheaf.h1EquivH_trivialClass`) and the contracted product of torsors goes to the sum
(`Sheaf.h1EquivH_mul`).

The bijection itself is `Stacks.Cohomology.Torsors.torsorIsoClassesEquivH1` of the Stacks library;
here we only compare the two definitions of a torsor.

## References

* [Stacks Project, Tag 03AJ](https://stacks.math.columbia.edu/tag/03AJ)
-/

universe w t v u

open CategoryTheory Opposite Stacks.Cohomology.Torsors

namespace CategoryTheory

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}

namespace Sheaf

/-- An abelian sheaf, as a presheaf of groups written multiplicatively. -/
abbrev toGrpPresheaf (H : Sheaf J AddCommGrpCat.{t}) : Cᵒᵖ ⥤ GrpCat.{t} :=
  H.obj ⋙ AddCommGrpCat.toCommGrp.{t} ⋙ forget₂ CommGrpCat.{t} GrpCat.{t}

variable (H : Sheaf J AddCommGrpCat.{t})

lemma isCommutative_toGrpPresheaf : PresheafOfGroups.IsCommutative H.toGrpPresheaf :=
  fun U a b ↦ mul_comm (show Multiplicative (H.obj.obj U) from a) b

lemma isSheaf_toGrpPresheaf :
    Presieve.IsSheaf J (H.toGrpPresheaf ⋙ CategoryTheory.forget GrpCat) :=
  (isSheaf_iff_isSheaf_of_type _ _).1 (abelianSheafAsGroupSheaf H).isSheaf

end Sheaf

namespace Torsor

variable {H : Sheaf J AddCommGrpCat.{t}}

/-- A torsor under an abelian sheaf, as a torsor in the sense of the Stacks library. -/
noncomputable def toAbelianTorsor (P : Torsor J H.toGrpPresheaf) : AbelianTorsor H :=
  ⟨{ presheaf := P.obj
     isSheaf := (isSheaf_iff_isSheaf_of_type _ _).2 P.isSheaf
     act := P.smul
     one_act := P.one_smul
     mul_act := P.mul_smul
     naturality := P.map_smul
     simplyTransitive U _ := P.existsUnique_smul U }, P.locallyNonempty⟩

/-- A torsor in the sense of the Stacks library, as a torsor under an abelian sheaf. -/
noncomputable def ofAbelianTorsor (F : AbelianTorsor H) : Torsor J H.toGrpPresheaf where
  obj := F.1.presheaf
  isSheaf := (isSheaf_iff_isSheaf_of_type _ _).1 F.1.isSheaf
  smul := F.1.act
  one_smul := F.1.one_act
  mul_smul := F.1.mul_act
  map_smul := F.1.naturality
  existsUnique_smul U x := F.1.simplyTransitive U ⟨x⟩ x
  locallyNonempty := F.2

lemma isIsomorphic_toAbelianTorsor {P Q : Torsor J H.toGrpPresheaf} (e : P ≅ Q) :
    P.toAbelianTorsor.IsIsomorphic Q.toAbelianTorsor :=
  ⟨{ hom := e.hom.hom, map_act := e.hom.map_smul },
    ⟨e.inv.hom, congrArg Torsor.Hom.hom e.hom_inv_id, congrArg Torsor.Hom.hom e.inv_hom_id⟩⟩

lemma nonempty_iso_ofAbelianTorsor {F F' : AbelianTorsor H} (h : F.IsIsomorphic F') :
    Nonempty (ofAbelianTorsor F ≅ ofAbelianTorsor F') := by
  obtain ⟨e, -⟩ := h
  let φ : ofAbelianTorsor F ⟶ ofAbelianTorsor F' := { hom := e.hom, map_smul := e.map_act }
  exact ⟨asIso φ⟩

end Torsor

namespace Sheaf

variable (H : Sheaf J AddCommGrpCat.{t})

/-- The two notions of isomorphism classes of torsors under an abelian sheaf agree. -/
noncomputable def h1EquivTorsorIsoClasses : H1 J H.toGrpPresheaf ≃ torsorIsoClasses H where
  toFun := _root_.Quotient.map Torsor.toAbelianTorsor
    fun _ _ ⟨e⟩ ↦ Torsor.isIsomorphic_toAbelianTorsor e
  invFun := _root_.Quotient.map Torsor.ofAbelianTorsor
    fun _ _ h ↦ Torsor.nonempty_iso_ofAbelianTorsor h
  left_inv c := by
    obtain ⟨P, rfl⟩ := H1.mk_surjective c
    rfl
  right_inv c := by
    obtain ⟨F, rfl⟩ := _root_.Quotient.exists_rep c
    rfl

variable [HasSheafify J AddCommGrpCat.{t}] [HasExt.{w} (Sheaf J AddCommGrpCat.{t})]

/-- The isomorphism classes of torsors under an abelian sheaf `H` are the elements of `H¹(H)`
(Stacks, Tag 03AJ). -/
noncomputable def h1EquivH : H1 J H.toGrpPresheaf ≃ Sheaf.H.{w} H 1 :=
  H.h1EquivTorsorIsoClasses.trans (torsorIsoClassesEquivH1 H)

/-- The trivial torsor has class `0`. -/
lemma h1EquivH_trivialClass :
    H.h1EquivH (H1.trivialClass J _ H.isSheaf_toGrpPresheaf) = 0 :=
  torsorIsoClassesEquivH1_trivial H

/-- The class of the contracted product of two torsors is the sum of their classes. -/
lemma h1EquivH_mul (c c' : H1 J H.toGrpPresheaf) :
    H.h1EquivH (H1.mul H.isCommutative_toGrpPresheaf H.isSheaf_toGrpPresheaf c c') =
      H.h1EquivH c + H.h1EquivH c' := by
  obtain ⟨P, rfl⟩ := H1.mk_surjective c
  obtain ⟨Q, rfl⟩ := H1.mk_surjective c'
  let R := Torsor.mul H.isCommutative_toGrpPresheaf H.isSheaf_toGrpPresheaf P Q
  let m := Torsor.toChangeGroup (PresheafOfGroups.mulHom H.isCommutative_toGrpPresheaf)
    H.isSheaf_toGrpPresheaf (P.prod Q)
  refine (Generators.torsorClass_add_of_equivariant' H P.toAbelianTorsor Q.toAbelianTorsor
    R.toAbelianTorsor { app := m.hom.app, naturality := m.hom.naturality } ?_).symm
  intro U a b s t
  exact m.map_smul U (show H.toGrpPresheaf.obj U × H.toGrpPresheaf.obj U from (a, b)) (s, t)

end Sheaf

end CategoryTheory
