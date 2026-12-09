/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA4.ExposeIII.PresheafLocalization
import SGA.Foundations.Topology.EtaleSpace
import Mathlib.CategoryTheory.Sites.DenseSubsite.SheafEquiv


/-!
# SGA 4, Exposé IV, 5.7: the slice of `Top(X)` by a sheaf is the topos of its étalé space

Let `X` be a topological space and `F` a sheaf of sets on `X`, with étalé space `X'`
(mathlib's `TopCat.Presheaf.EtaleSpace`). IV.5.7: `Top(X)/F` is equivalent to `Top(X')`
(`overEquivSheafEtale`).

The proof: by III.5.4 (`ExposeIII.localizedEquivalence`), `Top(X)/F` is the topos of the site
`C/F` of the sections of `F` over the open subsets of `X`. The functor `toEtale : C/F ⥤ Ouv(X')`
sends a section `s` over `U` to its set of germs, an open subset of `X'`; these form a basis of
`X'` (`isTopologicalBasis_basicSet`). For a sheaf `F` it is fully faithful (`full_toEtale`: an
inclusion of sets of germs is a restriction of sections), its images cover (`IsCoverDense`), and a
sieve of `C/F` covers iff its image covers (`functorPushforward_mem_iff`, since a set of germs of
`s` is homeomorphic to the open set where `s` is defined). So `C/F` is a dense subsite of `Ouv(X')`,
and the comparison lemma (mathlib's `Functor.IsDenseSubsite.sheafEquiv`) gives
`Sh(C/F) ≃ Top(X')` (`sheafSectionsEquiv`).

Not done: that the localization morphism `Top(X)/F → Top(X)` is `Top(p)` for `p : X' → X`.
-/

universe u

open CategoryTheory Limits TopologicalSpace Opposite

namespace SGA.SGA4.ExposeIV.EtaleSlice

variable {X : TopCat.{u}} (F : X.Presheaf (Type u))

/-- The étalé space of `F`, as a topological space. -/
abbrev etale : TopCat.{u} := TopCat.of F.EtaleSpace

/-- The open set of germs of a section. -/
def basicOpen (U : Opens X) (s : F.obj (op U)) : Opens (etale F) :=
  ⟨TopCat.Presheaf.EtaleSpace.basicSet F U s,
    TopCat.Presheaf.EtaleSpace.isOpen_basicSet F U s⟩

lemma basicOpen_mono {U V : Opens X} (f : V ⟶ U) (s : F.obj (op U)) :
    basicOpen F V (F.map f.op s) ≤ basicOpen F U s := by
  rintro g ⟨hV, hg⟩
  refine ⟨f.le hV, ?_⟩
  rw [hg, TopCat.Presheaf.germ_res_apply]

/-- The functor from the sections of `F` (the site `C/F` of III.5) to the open sets of the étalé
space. -/
noncomputable def toEtale : CostructuredArrow (yoneda (C := Opens X)) F ⥤ Opens (etale F) where
  obj Z := basicOpen F Z.left (yonedaEquiv Z.hom)
  map {Z Z'} φ := homOfLE (by
    have h : yonedaEquiv Z.hom = F.map φ.left.op (yonedaEquiv Z'.hom) := by
      rw [yonedaEquiv_naturality, CostructuredArrow.w φ]
    rw [h]
    exact basicOpen_mono F φ.left _)

lemma toEtale_obj (Z : CostructuredArrow (yoneda (C := Opens X)) F) :
    (toEtale F).obj Z = basicOpen F Z.left (yonedaEquiv Z.hom) := rfl

lemma mem_basicOpen_germ {U : Opens X} (s : F.obj (op U)) {x : X} (hx : x ∈ U) :
    (⟨x, F.germ U x hx s⟩ : F.EtaleSpace) ∈ basicOpen F U s := ⟨hx, rfl⟩

instance : (toEtale F).Faithful where
  map_injective {_ _} _ _ _ := CostructuredArrow.hom_ext _ _ (Subsingleton.elim _ _)

variable {F} in
/-- For a sheaf, an inclusion of sets of germs comes from a restriction of sections. -/
lemma exists_hom_of_le (hF : F.IsSheaf) {Z Z' : CostructuredArrow (yoneda (C := Opens X)) F}
    (h : (toEtale F).obj Z ≤ (toEtale F).obj Z') : Nonempty (Z ⟶ Z') := by
  set U := Z.left
  set U' := Z'.left
  set s := yonedaEquiv Z.hom
  set s' := yonedaEquiv Z'.hom
  have hle : U ≤ U' := fun x hx ↦ (h (mem_basicOpen_germ F s hx)).1
  have hs : F.map (homOfLE hle).op s' = s := by
    refine TopCat.Presheaf.section_ext (F := (⟨F, hF⟩ : TopCat.Sheaf (Type u) X)) U _ _
      fun x hx ↦ ?_
    change F.germ U x hx (F.map (homOfLE hle).op s') = F.germ U x hx s
    rw [TopCat.Presheaf.germ_res_apply]
    exact ((h (mem_basicOpen_germ F s hx)).2).symm
  refine ⟨CostructuredArrow.homMk (homOfLE hle) ?_⟩
  apply yonedaEquiv.injective
  rw [← yonedaEquiv_naturality]
  exact hs

variable {F} in
lemma full_toEtale (hF : F.IsSheaf) : (toEtale F).Full where
  map_surjective {_ _} g := ⟨(exists_hom_of_le hF g.le).some, Subsingleton.elim _ _⟩

/-- The object of `C/F` given by a section. -/
noncomputable abbrev ofSection {U : Opens X} (s : F.obj (op U)) :
    CostructuredArrow (yoneda (C := Opens X)) F :=
  CostructuredArrow.mk (yonedaEquiv.symm s)

lemma toEtale_ofSection {U : Opens X} (s : F.obj (op U)) :
    (toEtale F).obj (ofSection F s) = basicOpen F U s := by
  rw [toEtale_obj]
  simp

instance : (toEtale F).IsCoverDense (Opens.grothendieckTopology (etale F)) where
  is_cover W := by
    intro g hg
    obtain ⟨_, ⟨⟨U, s⟩, rfl⟩, hgB, hBW⟩ :=
      (TopCat.Presheaf.EtaleSpace.isTopologicalBasis_basicSet F).exists_subset_of_mem_open hg
        W.isOpen
    refine ⟨basicOpen F U s, homOfLE hBW, ⟨⟨ofSection F s, eqToHom (toEtale_ofSection F s).symm,
      homOfLE (by rw [toEtale_ofSection]; exact hBW), rfl⟩⟩, hgB⟩

/-- A sieve of `C/F` covers for the topology of III.5.2 iff its image covers in the étalé space. -/
lemma functorPushforward_mem_iff (Z : CostructuredArrow (yoneda (C := Opens X)) F)
    (S : Sieve Z) :
    S.functorPushforward (toEtale F) ∈ Opens.grothendieckTopology (etale F) ((toEtale F).obj Z) ↔
      S ∈ ExposeIII.localizedTopology (Opens.grothendieckTopology X) F Z := by
  rw [ExposeIII.mem_localized_iff]
  constructor
  · intro h x hx
    obtain ⟨W, _, ⟨Y, g, k, hgS, rfl⟩, hxW⟩ :=
      h ⟨x, F.germ _ x hx (yonedaEquiv Z.hom)⟩ (mem_basicOpen_germ F _ hx)
    exact ⟨Y.left, g.left, ⟨Y, g, 𝟙 _, hgS, by simp⟩, (k.le hxW).1⟩
  · intro h p hp
    obtain ⟨hx, hgerm⟩ := hp
    obtain ⟨V, _, ⟨Y, g, k, hgS, rfl⟩, hxV⟩ := h p.base hx
    refine ⟨(toEtale F).obj Y, (toEtale F).map g, ⟨Y, g, 𝟙 _, hgS, by simp⟩, k.le hxV, ?_⟩
    have e : yonedaEquiv Y.hom = F.map g.left.op (yonedaEquiv Z.hom) := by
      rw [yonedaEquiv_naturality, CostructuredArrow.w g]
    change p.germ = F.germ Y.left p.base _ (yonedaEquiv Y.hom)
    rw [e, TopCat.Presheaf.germ_res_apply, hgerm]

variable {F} in
lemma isDenseSubsite_toEtale (hF : F.IsSheaf) :
    (toEtale F).IsDenseSubsite (ExposeIII.localizedTopology (Opens.grothendieckTopology X) F)
      (Opens.grothendieckTopology (etale F)) :=
  have := full_toEtale hF
  { functorPushforward_mem_iff := fun {Z S} ↦ functorPushforward_mem_iff F Z S }

variable {F} in
/-- The sheaves on the site `C/F` of the sections of a sheaf `F` (III.5) are the sheaves on its
étalé space. -/
noncomputable def sheafSectionsEquiv (hF : F.IsSheaf) :
    Sheaf (ExposeIII.localizedTopology (Opens.grothendieckTopology X) F) (Type u) ≌
      Sheaf (Opens.grothendieckTopology (etale F)) (Type u) :=
  have := isDenseSubsite_toEtale hF
  Functor.IsDenseSubsite.sheafEquiv (G := toEtale F)
    (ExposeIII.localizedTopology (Opens.grothendieckTopology X) F)
    (K := Opens.grothendieckTopology (etale F)) (Type u)

/-- **IV.5.7**: for a sheaf `F` on a space `X` with étalé space `X'`, the topos `Top(X)/F` is
equivalent to `Top(X')`. -/
noncomputable def overEquivSheafEtale (F : Sheaf (Opens.grothendieckTopology X) (Type u)) :
    Over F ≌ Sheaf (Opens.grothendieckTopology (etale F.obj)) (Type u) :=
  (Over.mapIso (sheafificationIso F)).trans
    ((ExposeIII.localizedEquivalence (Opens.grothendieckTopology X) F.obj).symm.trans
      (sheafSectionsEquiv F.property))

end SGA.SGA4.ExposeIV.EtaleSlice
