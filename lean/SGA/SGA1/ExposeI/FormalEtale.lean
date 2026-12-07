/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.Formal.FormalColimit
import SGA.Foundations.Formal.TowerLimit
import SGA.SGA1.ExposeI.EtaleSiteInvariance

/-!
# SGA 1, the remark after I.8.4: étale formal schemes that are not coverings

I.8.4 says: for a formal scheme `𝔛 = lim→ Xₙ`, the étale coverings of `𝔛` and of `X₀`
correspond. The remark after it says that one need not restrict to coverings. Here an étale
formal scheme over `𝔛` is, as in SGA's discussion after I.8.4, a compatible system of étale
`Xₙ`-schemes `Yₙ` with `Yₙ₊₁ ×_{Xₙ₊₁} Xₙ ≅ Yₙ` (`FormalEtale`).

* `FormalEtale.isEquivalence_toZero`: restriction to `X₀` is an equivalence from étale formal
  schemes over `𝔛` to étale `X₀`-schemes. The proof is formal: each base change functor in the
  tower is an equivalence by I.8.3 (`etaleBaseChange_isEquivalence`).

`𝔛` is given by any sequence of surjective closed immersions `X₀ ⟶ X₁ ⟶ ⋯`; SGA takes the
`Xₙ = (|𝔛|, 𝒪_𝔛 / 𝒥ⁿ⁺¹)` of a locally noetherian formal scheme with an ideal of definition `𝒥`.
-/

universe u

open CategoryTheory AlgebraicGeometry

namespace SGA.SGA1.ExposeI

variable (F : ℕ ⥤ Scheme.{u})

/-- The tower `⋯ ⥤ Et(X₂) ⥤ Et(X₁) ⥤ Et(X₀)` of base change functors of a sequence of
schemes. -/
noncomputable abbrev etaleTower (n : ℕ) : (F.obj (n + 1)).Etale ⥤ (F.obj n).Etale :=
  etaleBaseChange (F.map (homOfLE n.le_succ))

/-- Étale formal schemes over `lim→ Xₙ`: compatible systems of étale `Xₙ`-schemes `Yₙ` with
`Yₙ₊₁ ×_{Xₙ₊₁} Xₙ ≅ Yₙ`. -/
abbrev FormalEtale : Type _ :=
  TowerLimit (C := fun n ↦ (F.obj n).Etale) (etaleTower F)

/-- Restriction of an étale formal scheme over `lim→ Xₙ` to `X₀`. -/
noncomputable abbrev FormalEtale.toZero : FormalEtale F ⥤ (F.obj 0).Etale :=
  TowerLimit.π (C := fun n ↦ (F.obj n).Etale) (etaleTower F) 0

/-- I.8.4, the remark after it: let `X₀ ⟶ X₁ ⟶ ⋯` be surjective closed immersions, with formal
scheme `𝔛 = lim→ Xₙ`. Then `Y ↦ Y ×_𝔛 X₀` is an equivalence from the étale formal schemes over
`𝔛` (not only the coverings) to the étale `X₀`-schemes. -/
theorem FormalEtale.isEquivalence_toZero [Scheme.IsThickeningSequence F] :
    (FormalEtale.toZero F).IsEquivalence := by
  have (n : ℕ) : (etaleTower F n).IsEquivalence := by
    have := Scheme.IsThickeningSequence.isClosedImmersion (F := F) n
    have := Scheme.IsThickeningSequence.surjective (F := F) n
    exact etaleBaseChange_isEquivalence _
  infer_instance

end SGA.SGA1.ExposeI
