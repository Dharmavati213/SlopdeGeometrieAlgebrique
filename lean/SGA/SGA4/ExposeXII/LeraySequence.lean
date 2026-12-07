/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA4.ExposeXII.TorsorsAlongMorphism

/-!
# SGA 4, Exposé XII, 3.2: the first terms of the Leray sequence for sheaves of groups

Let `f : X ⟶ Y` be a morphism of schemes and `F` a sheaf of groups on `X`. SGA says that the sequence

`0 → H¹(Y, f_* F) → H¹(X, F) → H⁰(Y, R¹f_* F)`

is exact. In terms of torsors this means two things.

* `exists_pushforward_iso`: every torsor under `f_* F` is the direct image of an `F`-torsor `R` on `X` that is locally trivial on `Y`.
* `nonempty_pushforward_iso_iff`: two such torsors `R`, `R'` are isomorphic iff their direct images are.

An `F`-torsor is locally trivial on `Y` iff its class in `H⁰(Y, R¹f_* F)` is trivial. We use local triviality in the statements,
and not the sheaf `R¹f_* F`. SGA also has `Z' → Z` and passes to sheaves on `Z`; apply this to `Y' = Y ×_Z Z'`.
-/

universe u

open CategoryTheory Limits Opposite AlgebraicGeometry
open SGA.SGA1.ExposeXIII (pushforwardGroup)

-- See the comment in `SGA.Foundations.Etale.Functoriality`.
set_option backward.isDefEq.respectTransparency false

namespace SGA.SGA4.ExposeXII

variable {X Y : Scheme.{u}} (f : X ⟶ Y) {F : X.Etaleᵒᵖ ⥤ GrpCat.{u}}

/-- XII.3.2, the image of `H¹(Y, f_* F)`: every torsor under `f_* F` is the direct image of an `F`-torsor that is locally trivial on
`Y`. -/
theorem exists_pushforward_iso (hF : Presieve.IsSheaf X.smallEtaleTopology (F ⋙ CategoryTheory.forget GrpCat))
    (Q : Torsor Y.smallEtaleTopology (pushforwardGroup f F)) :
    ∃ (R : Torsor X.smallEtaleTopology F) (hR : R.IsLocallyTrivialAlong Y.smallEtaleTopology (Scheme.Etale.pullback f)),
      Nonempty (R.pushforward (Scheme.Etale.pullback f) (Iso.refl _) hR ≅ Q) := by
  obtain ⟨U, hU, hQ⟩ := Scheme.exists_etale_trivialization Q
  exact Torsor.exists_pushforward_iso (Scheme.Etale.pullback f) (Iso.refl _) hF Q hU (fun y ↦ (hQ y).some)
    (Scheme.coversTop_etalePullback hU f)

variable {R R' : Torsor X.smallEtaleTopology F} (hR : R.IsLocallyTrivialAlong Y.smallEtaleTopology (Scheme.Etale.pullback f))
  (hR' : R'.IsLocallyTrivialAlong Y.smallEtaleTopology (Scheme.Etale.pullback f))

/-- XII.3.2, injectivity of `H¹(Y, f_* F) → H¹(X, F)`: two `F`-torsors that are locally trivial on `Y` are isomorphic iff their
direct images are. -/
theorem nonempty_pushforward_iso_iff :
    Nonempty (R.pushforward (Scheme.Etale.pullback f) (Iso.refl (pushforwardGroup f F)) hR ≅
      R'.pushforward (Scheme.Etale.pullback f) (Iso.refl _) hR') ↔ Nonempty (R ≅ R') := by
  constructor
  · rintro ⟨e⟩
    -- the isomorphism is a section of `f_* Hom(R, R')`
    let σ := Torsor.homShrink _ _ (Scheme.Etale.top Y) (Torsor.overIso e (Scheme.Etale.top Y)).hom
    obtain ⟨τ, -⟩ := (Torsor.bijective_homPushforwardHom_app (Scheme.Etale.pullback f) (Iso.refl (pushforwardGroup f F)) R R'
      hR hR' (Scheme.Etale.top Y)).2 σ
    let τ' := (Torsor.homSheaf R R').obj.map (Scheme.Etale.pullbackTopIso f).inv.op τ
    exact ⟨asIso (homOfOverTop (Torsor.homSheafEquiv R R' (Scheme.Etale.top X) τ'))⟩
  · rintro ⟨e⟩
    exact ⟨asIso
      { hom := Functor.whiskerLeft (Scheme.Etale.pullback f).op e.hom.hom
        map_smul := fun U g x ↦ e.hom.map_smul _ g x }⟩

end SGA.SGA4.ExposeXII
