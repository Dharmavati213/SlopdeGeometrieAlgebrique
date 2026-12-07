/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.Etale.ConstructibleLimits

/-!
# SGA 4 IX 2.7.4: constructible sheaves on a limit of schemes

SGA 4 IX 2.7.4: let `X = lim X_i` be a filtered limit of quasi-compact quasi-separated schemes with
affine transition morphisms. The category of constructible sheaves on `X` is the colimit of the
categories of constructible sheaves on the `X_i`. For sheaves of modules over a noetherian ring
`Λ : Type (u + 1)`, this is stated here as the three properties which say that the functor from the
colimit category is an equivalence:

* essentially surjective: `exists_iso_inverseImage_of_isLimit`;
* faithful: `exists_inverseImage_map_eq_of_isLimit`;
* full: `exists_inverseImage_map_of_isLimit`.

Differences with SGA: the index category is a directed preorder (SGA: a filtered category); the ring
is commutative and noetherian; sheaves of sets and of ind-`p`-groups are not covered (Stacks has
the version for sets on the bounded site only).
-/

universe u

open CategoryTheory Limits Opposite AlgebraicGeometry Stacks.EtaleCohomology

namespace SGA.SGA4.ExposeIX

variable (Λ : Type (u + 1)) [CommRing Λ] [IsNoetherianRing Λ] {I : Type u} [Preorder I]
  [Nonempty I] [IsDirected I (· ≤ ·)] (D : Iᵒᵖ ⥤ Scheme.{u}) (c : Cone D) (hc : IsLimit c)
  (haff : ∀ {p q : Iᵒᵖ} (e : p ⟶ q), IsAffineHom (D.map e)) [∀ i, CompactSpace (D.obj i)]
  [∀ i, QuasiSeparatedSpace (D.obj i)]

include hc haff

/-- IX.2.7.4, essential surjectivity (Stacks 09YU (3)): for `X = lim X_i` as above, every
constructible sheaf of `Λ`-modules on `X_ét` is isomorphic to the inverse image of a constructible
sheaf of `Λ`-modules on some `X_i`. Directed index set and sheaves of modules only. -/
theorem exists_iso_inverseImage_of_isLimit (F : EtaleModules.{u, u + 1} Λ c.pt)
    (hF : IsConstructibleEtaleModule Λ F) :
    ∃ (i : I) (G : EtaleModules.{u, u + 1} Λ (D.obj (op i))), IsConstructibleEtaleModule Λ G ∧
      Nonempty ((etaleModuleInverseImage.{u, u + 1} Λ (c.π.app (op i))).obj G ≅ F) :=
  Scheme.exists_iso_inverseImage_of_isLimit Λ D c hc haff F hF

/-- IX.2.7.4, faithfulness (Stacks 09YU (3)): for `X = lim X_i` as above, two morphisms between
constructible sheaves of `Λ`-modules on some `X_i` which become equal on `X` become equal on some
`X_j`, `j ≥ i`. Directed index set and sheaves of modules only. -/
theorem exists_inverseImage_map_eq_of_isLimit {i : I}
    {F G : EtaleModules.{u, u + 1} Λ (D.obj (op i))} (hF : IsConstructibleEtaleModule Λ F)
    (hG : IsConstructibleEtaleModule Λ G) (a b : F ⟶ G)
    (h : (etaleModuleInverseImage.{u, u + 1} Λ (c.π.app (op i))).map a =
      (etaleModuleInverseImage.{u, u + 1} Λ (c.π.app (op i))).map b) :
    ∃ (j : I) (hij : i ≤ j),
      (etaleModuleInverseImage.{u, u + 1} Λ (D.map (homOfLE hij).op)).map a =
        (etaleModuleInverseImage.{u, u + 1} Λ (D.map (homOfLE hij).op)).map b :=
  Scheme.exists_inverseImage_map_eq_of_isLimit Λ D c hc haff hF hG a b h

/-- IX.2.7.4, fullness (Stacks 09YU (3)): for `X = lim X_i` as above, every morphism on `X` between
the inverse images of two constructible sheaves of `Λ`-modules on some `X_i` is the inverse image of
a morphism on some `X_j`, `j ≥ i`. The inverse image to `X` directly and the one through `X_j` are
identified by the composition isomorphism `etaleModuleInverseImageCompIso'`. Directed index set and
sheaves of modules only. -/
theorem exists_inverseImage_map_of_isLimit {i : I}
    {F G : EtaleModules.{u, u + 1} Λ (D.obj (op i))} (hF : IsConstructibleEtaleModule Λ F)
    (hG : IsConstructibleEtaleModule Λ G)
    (a : (etaleModuleInverseImage.{u, u + 1} Λ (c.π.app (op i))).obj F ⟶
      (etaleModuleInverseImage.{u, u + 1} Λ (c.π.app (op i))).obj G) :
    ∃ (j : I) (hij : i ≤ j)
      (b : (etaleModuleInverseImage.{u, u + 1} Λ (D.map (homOfLE hij).op)).obj F ⟶
        (etaleModuleInverseImage.{u, u + 1} Λ (D.map (homOfLE hij).op)).obj G),
      (etaleModuleInverseImageCompIso'.{u, u + 1} Λ (c.π.app (op j)) (D.map (homOfLE hij).op)
            (c.π.app (op i)) (c.w (homOfLE hij).op).symm).hom.app F ≫
          (etaleModuleInverseImage.{u, u + 1} Λ (c.π.app (op j))).map b ≫
          (etaleModuleInverseImageCompIso'.{u, u + 1} Λ (c.π.app (op j)) (D.map (homOfLE hij).op)
            (c.π.app (op i)) (c.w (homOfLE hij).op).symm).inv.app G = a :=
  Scheme.exists_inverseImage_map_of_isLimit Λ D c hc haff hF hG a

end SGA.SGA4.ExposeIX
