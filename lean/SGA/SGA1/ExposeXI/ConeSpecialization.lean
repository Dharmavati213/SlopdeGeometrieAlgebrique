/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeXI.ConeNormal
import SGA.SGA1.ExposeXI.ProjectiveSpaceSimplyConnected

/-!
# X.2.5: the specialization homomorphism need not be surjective if `f` is not flat

X.2.4 says that the specialization homomorphism from the fundamental group of one geometric fibre to that of
another is surjective, for a proper separable (so flat) morphism. X.2.5 says that this is false without flatness,
even for a proper birational morphism between normal schemes whose fibres are separable.

The example is the blow-up of the vertex of an affine cone (XI.3): the geometric fibres outside the vertex are
points, so their fundamental groups are trivial, but the fibre over the vertex is `V`
(`isSimplyConnected_fibre_and_not_isSimplyConnected_vertexFibre`). If `V` is not simply connected, no homomorphism
from the first group to the second is surjective.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry

namespace SGA.SGA1.ExposeXI.Cone

variable {k S : Type u} [Field k] [CommRing S] [Algebra k S] (𝒜 : ℕ → Submodule k S)
  [GradedAlgebra 𝒜] {ι : Type u} {x : ι → S} (hx : ∀ i, x i ∈ 𝒜 1)
  (hgen : Algebra.adjoin k (Set.range x) = ⊤)

/-- X.2.5, the example where `f` is not flat: let `f : X ⟶ Spec S` be the blow-up of the vertex of the affine cone of
`V = Proj S`, with `V` not simply connected. The geometric fibres of `f` outside the vertex are simply connected;
the fibre over the vertex is not.

This is one of the examples announced in X.2.5. For the others see `ZariskiExample` (flat `f`) and
`ConeDegeneration` (separable `f`, with a cone instead of elliptic curves). That `f` is proper with `𝒪 = f_* 𝒪_X` is in
`coneBlowup_counterexample`. -/
theorem isSimplyConnected_fibre_and_not_isSimplyConnected_vertexFibre [Nontrivial S]
    (hV : ¬ IsSimplyConnected (AlgebraicGeometry.Proj 𝒜)) :
    (∀ (K : Type u) [Field K] [IsAlgClosed K] (t : Spec (.of K) ⟶ Spec (.of S)),
        Set.range t ⊆ vertexCompl x → IsSimplyConnected (pullback (coneBlowupToSpec x) t)) ∧
      ¬ IsSimplyConnected (pullback (coneBlowupToSpec x) (affineVertex 𝒜 hx hgen)) := by
  refine ⟨fun K _ _ t ht ↦ ?_, fun h ↦ hV ?_⟩
  · have := isIso_snd_geometricFibre x K t ht
    exact ProjectiveSpace.isSimplyConnected_of_iso (asIso (pullback.snd (coneBlowupToSpec x) t)).symm
      (isSimplyConnected_spec_of_isSepClosed K)
  · exact ProjectiveSpace.isSimplyConnected_of_iso (isPullback_coneZero 𝒜 hx hgen).isoPullback.symm h

end SGA.SGA1.ExposeXI.Cone
