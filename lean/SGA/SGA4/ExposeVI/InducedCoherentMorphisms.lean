/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA4.ExposeIV.InducedMorphisms
import SGA.SGA4.ExposeVI.CoherentMorphisms

/-!
# SGA 4, Exposé VI, 3.4, 3.5 and 3.8: coherent morphisms between induced topoi

The file `CoherentMorphisms` has these results for inverse image functors. Here they are stated for the
morphisms of topoi themselves: `E/X → E/Y` (`overMorphism`, IV.5.5.2) and `f_v : E'/Y' → E/Y`
(`inducedMorphismOfHom`, IV.5.10).
-/

universe w u u'

open CategoryTheory Limits

namespace SGA.SGA4.ExposeVI.Topos

open ExposeIV

variable {E : Type u} [Category.{w} E] [IsTopos E] {E' : Type u'} [Category.{w} E'] [IsTopos E']

/-- VI.3.4, quasi-compact case: the morphism of topoi `E/X → E/Y` is quasi-compact if and only if the
arrow `f : X → Y` is. (`E` is any topos.) -/
theorem isQuasiCompactMorphism_overMorphism_iff {X Y : E} (f : X ⟶ Y) :
    IsQuasiCompactMorphism (overMorphism f) ↔ quasiCompactArrow E f :=
  keepsQuasiCompact_overPullback_iff f

/-- VI.3.4, quasi-separated case: in a locally coherent topos `E`, the morphism of topoi `E/X → E/Y` is
quasi-separated if and only if the arrow `f : X → Y` is. -/
theorem IsLocallyAlgebraic.isQuasiSeparatedMorphism_overMorphism_iff (hE : IsLocallyAlgebraic E)
    {X Y : E} (f : X ⟶ Y) :
    IsQuasiSeparatedMorphism (overMorphism f) ↔ quasiSeparatedArrow E f :=
  hE.keepsQuasiSeparated_overPullback_iff f

/-- VI.3.4, coherent case: in a locally coherent topos `E`, the morphism of topoi `E/X → E/Y` is
coherent if and only if the arrow `f : X → Y` is. -/
theorem IsLocallyAlgebraic.isCoherentMorphism_overMorphism_iff (hE : IsLocallyAlgebraic E)
    {X Y : E} (f : X ⟶ Y) : IsCoherentMorphism (overMorphism f) ↔ coherentArrow E f :=
  hE.keepsCoherent_overPullback_iff f

/-- VI.3.8: the morphism `E/X → E/Y` is locally coherent, for every arrow `f : X → Y`. -/
theorem isLocallyCoherentMorphism_overMorphism {X Y : E} (f : X ⟶ Y) :
    IsLocallyCoherentMorphism (overMorphism f) :=
  keepsQuasiCompactArrows_overPullback f

/-- VI.3.5, for a morphism of topoi `f : E' → E`, where `E'` is locally coherent. `P` is a generating
class of coherent algebraic objects of `E`. The conditions are equivalent: (i) `f^*` keeps quasi-compact
arrows; (i bis) `f^*(u)` is quasi-compact for the arrows `u` of `P`; (ii) `f_v` is coherent for every
`v : Y' → f^*Y`, with `Y'` coherent, and `Y` coherent and algebraic; (ii bis) the same for arrows `v i`
whose sources cover the final object of `E'`. -/
theorem isLocallyCoherentMorphism_tfae (f : MorphismOfTopoi E' E) {P : ObjectProperty E}
    (hP : P.IsSeparating) (hP' : ∀ X, P X → IsCoherent X ∧ IsAlgebraicObject X)
    (hE' : IsLocallyAlgebraic E') :
    List.TFAE [IsLocallyCoherentMorphism f,
      ∀ ⦃X Y : E⦄ (u : X ⟶ Y), P X → P Y → quasiCompactArrow E' (f.inverseImage.map u),
      ∀ ⦃Y : E⦄ ⦃Y' : E'⦄ (v : Y' ⟶ f.inverseImage.obj Y), IsCoherent Y' →
        IsCoherent Y ∧ IsAlgebraicObject Y → IsCoherentMorphism (inducedMorphismOfHom f v),
      ∃ (ι : Type w) (Y' : ι → E') (Y : ι → E) (v : ∀ i, Y' i ⟶ f.inverseImage.obj (Y i)),
        (∀ i, IsCoherent (Y' i) ∧ IsAlgebraicObject (Y' i)) ∧
        (∀ i, IsCoherent (Y i) ∧ IsAlgebraicObject (Y i)) ∧
        (EpimorphicFamily fun i => terminal.from (Y' i)) ∧
        ∀ i, IsCoherentMorphism (inducedMorphismOfHom f (v i))] :=
  keepsQuasiCompactArrows_tfae (isInverseImage_of_morphism f) hP hP' hE'

end SGA.SGA4.ExposeVI.Topos
