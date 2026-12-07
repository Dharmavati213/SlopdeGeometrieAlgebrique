/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA4.ExposeXV.AffineSpace

/-!
# SGA 4, Exposé XVIII, 1.5.7: torsors on an affine space

Let `X` be an affine space over `S`, and `G` a sheaf of groups on `S` whose orders are invertible on
`S`. Every torsor under `G` on `X` comes from exactly one torsor on `S` (up to isomorphism), and `G`
has the same sections on `S` and on `X` (`bijective_torsors_affineSpace`).
-/

universe u

open CategoryTheory Limits Opposite AlgebraicGeometry
open AlgebraicGeometry.Scheme (RestrictsBijectively)
open SGA.SGA1
open SGA.SGA1.ExposeXIII hiding FundamentalGroup
open SGA.SGA4.ExposeXVI SGA.SGA4.ExposeXV

namespace SGA.SGA4.ExposeXVIII

/-- XVIII.1.5.7: let `p : X → S` be an affine space over `S`, and `G` a sheaf of ind-`L`-groups on
`S`, where `L` is the set of the primes that are invertible on `S`. Then `G` has the same sections on
`S` and on `X`, and the classes of torsors under `G` on `S` and on `X` are the same. SGA has an
abelian torsion sheaf `G`, and says that `p^*` is an equivalence of categories of torsors. For
abelian `G` the automorphisms of a torsor are the sections of `G`, so the two bijections here are
this equivalence, seen on automorphisms and on classes. (Torsors for the étale topology.) -/
theorem bijective_torsors_affineSpace (n : Type u) [Finite n] (S : Scheme.{u})
    (G : S.Etaleᵒᵖ ⥤ GrpCat.{u})
    (hG : Presieve.IsSheaf S.smallEtaleTopology (G ⋙ forget GrpCat))
    (hL : IsIndLGroupSheaf (primesInvertibleOn S) G) :
    RestrictsBijectively (𝔸(n; S) ↘ S) (groupSheaf hG) ∧
      Function.Bijective (Scheme.H1.etalePullback (𝔸(n; S) ↘ S) hG) :=
  isOneAsphericalMorphism_affineSpace n S (𝟙 S) (𝟙 _) (𝔸(n; S) ↘ S)
    (IsPullback.of_horiz_isIso ⟨by rw [Category.id_comp, Category.comp_id]⟩) G hG hL

end SGA.SGA4.ExposeXVIII
