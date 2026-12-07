/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeXIII.DirectImageR1BaseChange
import SGA.SGA1.ExposeXIII.DirectImageR1Sheaf
import SGA.SGA4.ExposeXII.HenselianBase

/-!
# SGA 4, Exposé XII, 5.1 (ii): proper base change for the sheaf `R¹f_* F`

Let `f : X → S` be proper, and let `F` be a sheaf of ind-finite groups on `X`. For every change of base `g : S' → S`, the base change
map `g^*(R¹f_* F) → R¹f'_* F'` is an isomorphism of sheaves (`exists_isInverseImage_baseChangeR1_of_isProper`). Here `F'` is the inverse image
of `F` on `X' = X ×_S S'`.

The base change map is described as a map of sections along `g`: it sends the class of a torsor to the class of its inverse image.
-/

universe u

open CategoryTheory Limits Opposite AlgebraicGeometry
open AlgebraicGeometry.Scheme (SectionMap IsIndFiniteGroup)
open SGA.SGA1.ExposeXIII

-- See the comment in `SGA.Foundations.Etale.Functoriality`.
set_option backward.isDefEq.respectTransparency false

namespace SGA.SGA4.ExposeXII

variable {X S X' S' : Scheme.{u}} {f : X ⟶ S} {f' : X' ⟶ S'} {h : X' ⟶ X} {g : S' ⟶ S} (hX : IsPullback h f' f g) {F : X.Etaleᵒᵖ ⥤ GrpCat.{u}}
  (hF : Presieve.IsSheaf X.smallEtaleTopology (F ⋙ CategoryTheory.forget GrpCat))

/-- XII.5.1 (ii), for the sheaf `R¹f_* F`: let `f` be proper and `F` a sheaf of ind-finite groups. There is exactly one map of sections `Ψ` from
`R¹f_* F` to `R¹f'_* F'`, along `g`, that sends the class of each torsor to the class of its inverse image, and it makes `R¹f'_* F'` the inverse image
of `R¹f_* F`. In other words, the base change map `g^*(R¹f_* F) → R¹f'_* F'` is an isomorphism. -/
theorem exists_isInverseImage_baseChangeR1_of_isProper [IsProper f] (hfin : IsIndFiniteGroup F) :
    ∃ Ψ : SectionMap g (directImageR1 f hF).obj (directImageR1 f' (Scheme.isSheaf_etalePullbackGroup h hF)).obj,
      (∀ ⦃U : S.Etale⦄ ⦃V : S'.Etale⦄ (k : V.left ⟶ U.left) (hk : k ≫ U.hom = V.hom ≫ g) (P : R1Torsor f F U)
        (P' : R1Torsor f' (Scheme.etalePullbackGroup h hF) V), IsR1Inverse hX.w k hk (r1Unit hF h) P P' →
          Ψ.app k hk (directImageR1Class f hF U P) = directImageR1Class f' (Scheme.isSheaf_etalePullbackGroup h hF) V P') ∧
      Ψ.IsInverseImage := by
  have hA := isDirectImageR1_directImageR1 f hF
  have hA' := isDirectImageR1_directImageR1 f' (Scheme.isSheaf_etalePullbackGroup h hF)
  obtain ⟨Ψ, hΨ, -⟩ := IsDirectImageR1.existsUnique_baseChange hX.w hF (Scheme.isSheaf_etalePullbackGroup h hF)
    (SectionMap.isInverseImage_unitGroup (m := h) hF) (SectionMap.isGroupMap_unitGroup (m := h) hF) hA hA'
  exact ⟨Ψ, hΨ, IsDirectImageR1.isInverseImage_baseChange hX hF hΨ hA hA' (bijective_baseChange_of_isProper f hF hfin)⟩

end SGA.SGA4.ExposeXII
