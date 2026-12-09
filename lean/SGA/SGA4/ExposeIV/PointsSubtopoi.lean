/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import Mathlib.CategoryTheory.Sites.Point.Conservative
import Mathlib.CategoryTheory.Sites.Point.Presheaf
import Mathlib.Topology.Sheaves.Points
import Mathlib.CategoryTheory.Comma.Basic
import Mathlib.CategoryTheory.Subterminal
import SGA.SGA4.ExposeIV.Topoi
import SGA.Foundations.Topos.Subtopos
import StacksFrontier.CategoryTheory.Sites.Point.Topos
import StacksFrontier.CategoryTheory.Sites.Point.ConservativeFamily
import StacksFrontier.CategoryTheory.Sites.Subtopos.Subtopoi
import StacksFrontier.CategoryTheory.Sites.Subtopos.ClosedImmersion

/-!
# SGA 4 IV §§6–9: points, opens, subtopoi, gluing

* IV 6.1, 6.8: a point of `Sh(C)` is a morphism of topoi `Set → Sh(C)` (Stacks' `PointOfTopos`);
  points of the site (mathlib's `GrothendieckTopology.Point`, SGA's fibre functors IV 6.3)
  define points of the topos, and every point of the topos comes from one (Stacks 00YA).
* IV 6.4.1, 6.5 a): conservative families of points, the covering criterion.
* IV 7.1: the points `p_x` of `Top(X)`, a conservative family; morphisms `p_x → p_y` are
  specializations (IV 7.1.8). IV 7.3: the points of a presheaf topos defined by objects.
* IV 8.3: the opens of a topos are the subobjects of the final object.
* IV 9.1.1, 9.2.1, 9.3.4, 9.4.1: embeddings, subtopoi, the open subtopos `E/U` (Stacks 08LW),
  the closed complement (08LY) and closed immersions (08M1).
* IV 9.1.2 c): a finer topology defines a subtopos (`isSubtopos_of_le`); the converse and the
  gluing theorem IV 9.5.4 are recorded as statements (`SubtoposTopologyStatement`,
  `GluingStatement`).

Choice among the duplicate notions of the libraries: points of topoi are Stacks' `PointOfTopos`
(not `ToposPoint`), points of sites are mathlib's `GrothendieckTopology.Point`.

The lattice of subtopoi (IV 9.1.3–9.1.5) is in `SubtopoiLattice`, closed subtopoi (IV 9.3.3,
9.4.1–9.4.6) in `ClosedSubtopoi`, gluing (IV 9.5) in `Gluing`, `GluingSheaf`, points of glued and
open subtopoi in part in `OpenSubtoposPoints`. Missing: IV 6.8.7 (the equivalence of the
*categories* of points and of fibre functors), IV 7.1.6–7.1.7 (points of `Top(X)` are the points
of the soberification of `X`), IV 7.2 and 7.4 (points of `B_G`, topoi without points); what else
is open is in `notes/topics/sga4-open-items.md`.
-/

universe w v u

open CategoryTheory Limits Opposite

namespace SGA.SGA4.ExposeIV

section Points

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}

/-- IV.6.3, 6.8 (Stacks 00YA (1)): a point of the site `(C, J)` (a fibre functor
`C → Set`, flat and continuous) defines a point of the topos `Sh(C)`, whose inverse image is the
stalk functor and whose direct image is the skyscraper sheaf functor. -/
theorem point_pointOfTopos [LocallySmall.{w} C] (Φ : GrothendieckTopology.Point.{w} J) :
    Φ.pointOfTopos.inverseImage = Φ.sheafFiber (A := Type w) ∧
      Φ.pointOfTopos.pushforward = Φ.skyscraperSheafFunctor (A := Type w) :=
  ⟨rfl, rfl⟩

/-- IV.6.8 (Stacks 00YA (2)): every point `p` of the topos `Sh(C)` comes from a point of the site:
its fibre functor is `X ↦ p^*(a(h_X))`. -/
theorem pointOfTopos_exists_sitePoint (p : PointOfTopos.{max u v, v, u} J) :
    ∃ Φ : GrothendieckTopology.Point.{max u v} J,
      Φ.fiber = Sheaf.sheafifiedYoneda J ⋙ p.inverseImage :=
  PointOfTopos.exists_sitePoint_fiber_eq p

/-- IV.6.5 a): a family of points of a site is conservative as soon as a sieve which is
"surjective at every point of the family" is a covering sieve. -/
theorem isConservativeFamilyOfPoints_of_covering [LocallySmall.{w} C] [HasSheafify J (Type w)]
    {P : ObjectProperty (GrothendieckTopology.Point.{w} J)}
    (hP : ∀ ⦃X : C⦄ (S : Sieve X), (∀ (Φ : P.FullSubcategory) (x : Φ.obj.fiber.obj X),
      ∃ (Y : C) (g : Y ⟶ X) (_ : S g) (y : Φ.obj.fiber.obj Y), Φ.obj.fiber.map g y = x) →
        S ∈ J X) :
    P.IsConservativeFamilyOfPoints :=
  ObjectProperty.IsConservativeFamilyOfPoints.mk' hP

/-- IV.6.4.1 / 6.5 (Stacks 00YK): a site has enough points if and only if it has a small
conservative family of points. -/
theorem hasEnoughPoints_iff (J : GrothendieckTopology C) :
    GrothendieckTopology.HasEnoughPoints.{w} J ↔
      ∃ S : GrothendieckTopology.Point.{w} J → Prop, Small.{w} (Subtype S) ∧
        GrothendieckTopology.IsConservativeFamily
          (Subtype.val : Subtype S → GrothendieckTopology.Point.{w} J) :=
  GrothendieckTopology.hasEnoughPoints_iff_exists_small_conservativeFamily J

/-- IV.7.1, 7.1.5: the points `p_x`, `x ∈ X`, of the topos `Top(X)` of a topological space form a
conservative family. -/
theorem opens_isConservativeFamilyOfPoints (X : Type u) [TopologicalSpace X] :
    (Opens.pointsGrothendieckTopology X).IsConservativeFamilyOfPoints :=
  Opens.isConservativeFamilyOfPoints_pointsGrothendieckTopology X

/-- IV.7.1.8: morphisms of points `p_x → p_y` of `Top(X)` are the specializations `x ⤳ y`. -/
theorem nonempty_opens_pointHomEquiv {X : Type u} [TopologicalSpace X] (x y : X) :
    Nonempty ((Opens.pointGrothendieckTopology x ⟶ Opens.pointGrothendieckTopology y) ≃ (x ⤳ y)) :=
  ⟨Opens.pointGrothendieckTopologyHomEquiv⟩

end Points

section Opens

/-- IV.8.3: an open of a topos `E` is a subobject of its final object; the opens of `E` are the
category `Subterminals E` (a preorder). For `E = Top(X)` they correspond to the opens of `X`.
Here: in `Sh(C)` an object `U` is an open if and only if `U → *` is a monomorphism. -/
theorem isSubterminal_iff_mono_terminal_from {C : Type w} [SmallCategory C]
    {J : GrothendieckTopology C} (U : Sheaf J (Type w)) :
    IsSubterminal U ↔ Mono (terminal.from U) :=
  ⟨fun h ↦ h.mono_terminal_from, fun _ ↦ isSubterminal_of_mono_terminal_from⟩

end Opens

section Subtopoi

variable {C : Type w} [SmallCategory C] {J : GrothendieckTopology C}

/-- IV.9.1.1: a morphism of topoi is an embedding (its direct image is fully faithful) if and
only if the counit `f^* f_* → id` is an isomorphism (Stacks 08LU). -/
theorem isEmbedding_iff_isIso_counit {E : Type u} [Category.{v} E] {F : Type u}
    [Category.{v} F] (f : MorphismOfTopoi E F) :
    f.IsEmbedding ↔ ∀ G : E, IsIso (f.adj.counit.app G) :=
  MorphismOfTopoi.isEmbedding_iff_isIso_counit_app f

/-- IV.9.1.2 c) (statement only): the subtopoi of `Sh(C, J)` are exactly the full subcategories
`Sh(C, J')` for the topologies `J'` finer than `J`. Formalized: "⇐" (`isSubtopos_of_le`), the
injectivity of `J' ↦ Sh(C, J')` (II 4.4.4) and the closed subtopoi
(`isSubtopos_closedComplement`); "⇒" is not. -/
def SubtoposTopologyStatement : Prop :=
  ∀ (C : Type w) [SmallCategory C] (J : GrothendieckTopology C)
    (P : ObjectProperty (Sheaf J (Type w))),
    IsSubtopos J P ↔ ∃ J' : GrothendieckTopology C, J ≤ J' ∧
      ∀ F : Sheaf J (Type w), P F ↔ Presheaf.IsSheaf J' F.obj

/-- IV.9.1.2 c), "⇐": for a topology `J'` finer than `J`, the `J'`-sheaves form a subtopos of
`Sh(C, J)`, through the embedding with direct image the inclusion and inverse image
`J'`-sheafification. -/
theorem isSubtopos_of_le {J' : GrothendieckTopology C} (h : J ≤ J') :
    IsSubtopos J (fun F : Sheaf J (Type w) ↦ Presheaf.IsSheaf J' F.obj) :=
  GrothendieckTopology.isSubtopos_isSheaf_of_le h

/-- IV.9.2.1, IV.5.2 (Stacks 04GZ, 08LW): for an object `U` of `Sh(C)`, the localization
morphism `j_U : Sh(C)/U → Sh(C)` (with `j_U^* = - × U`) is an embedding, i.e. `E/U` is a subtopos
of `E`, if and only if `U` is an open (a subobject of the final object). -/
theorem exists_localization_isEmbedding_iff (U : Sheaf J (Type w)) :
    ∃ (p : Over U ⥤ Sheaf J (Type w)) (adj : toOver U ⊣ p),
      ((MorphismOfTopoi.overLocalization U adj).IsEmbedding ↔ IsSubterminal U) := by
  obtain ⟨f, -, ⟨e⟩⟩ := exists_localization_morphismOfTopoi U
  let adj : toOver U ⊣ f.pushforward := f.adj.ofNatIsoLeft e
  exact ⟨_, adj,
    Sites.Subtopos.MorphismOfTopoi.isEmbedding_overLocalization_iff_isSubterminal U adj⟩

/-- IV.9.3.4–9.3.5 (Stacks 08LY): for an object `U` of `Sh(C)`, the full subcategory of sheaves
`G` with `U × G → U` an isomorphism (the closed complement of the open `U`) is a subtopos. -/
theorem isSubtopos_closedComplement (U : Sheaf J (Type w)) :
    IsSubtopos J (closedComplement U) :=
  CategoryTheory.Sites.Subtopos.isSubtopos_closedComplement U

/-- IV.9.4.1 a), partial (Stacks 08M1): the direct image `i_*` of a closed immersion of topoi is
fully faithful, commutes with pushouts and coequalizers, and preserves epimorphisms. The
commutation with filtered colimits and IV 9.4.1 b) are not formalized. -/
theorem isClosedImmersion_pushforward {D : Type w} [SmallCategory D] {K : GrothendieckTopology D}
    {i : MorphismOfTopoi (Sheaf K (Type w)) (Sheaf J (Type w))} (hi : i.IsClosedImmersion) :
    i.pushforward.Full ∧ i.pushforward.Faithful ∧
      PreservesColimitsOfShape WalkingSpan i.pushforward ∧
      PreservesColimitsOfShape WalkingParallelPair i.pushforward ∧
      i.pushforward.PreservesEpimorphisms :=
  ⟨hi.1.full, hi.1.faithful, hi.preservesColimitsOfShape_walkingSpan,
    hi.preservesColimitsOfShape_walkingParallelPair, hi.preservesEpimorphisms⟩

/-- The gluing functor of IV 9.5.3: for morphisms of topoi `j : U → E` and `i : Z → E`, it sends
`F` to the triple `(i^*F, j^*F, i^*(F → j_* j^* F))`, an object of the comma category
`(Z ↓ i^* j_*)`. -/
@[simps]
def gluingFunctor {E : Type u} [Category.{v} E] {U : Type u} [Category.{v} U] {Z : Type u}
    [Category.{v} Z] (j : MorphismOfTopoi U E) (i : MorphismOfTopoi Z E) :
    E ⥤ Comma (𝟭 Z) (j.pushforward ⋙ i.inverseImage) where
  obj F := ⟨i.inverseImage.obj F, j.inverseImage.obj F, i.inverseImage.map (j.adj.unit.app F)⟩
  map {F G} f := ⟨i.inverseImage.map f, j.inverseImage.map f, by
    dsimp
    rw [← i.inverseImage.map_comp, ← i.inverseImage.map_comp]
    exact congrArg i.inverseImage.map (j.adj.unit.naturality f)⟩

/-- IV.9.5.4 (gluing theorem, statement only): let `U` be an open of `E = Sh(C)`, `j : E/U → E`
the open embedding (with `j_! ⊣ j^*`, `j_! = Over.forget U`) and `i : E_Z → E` an embedding onto
the closed complement of `U`. Then the gluing functor `F ↦ (i^*F, j^*F, i^*F → i^*j_*j^*F)` is an
equivalence of `E` with the comma category `(E_Z ↓ i^* j_*)`. Not formalized. -/
def GluingStatement : Prop :=
  ∀ (C : Type w) [SmallCategory C] (J : GrothendieckTopology C) (U : Sheaf J (Type w)),
    Mono (terminal.from U) →
    ∀ (j : MorphismOfTopoi (Over U) (Sheaf J (Type w))), Nonempty (Over.forget U ⊣ j.inverseImage) →
    ∀ (D : Type w) [SmallCategory D] (K : GrothendieckTopology D)
      (i : MorphismOfTopoi (Sheaf K (Type w)) (Sheaf J (Type w))),
      i.IsEmbedding → i.pushforward.essImage = closedComplement U →
      (gluingFunctor j i).IsEquivalence

end Subtopoi

end SGA.SGA4.ExposeIV
