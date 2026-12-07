/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA4.ExposeXIV.ConstructibleDirectImageQcqs
import SGA.SGA4.ExposeIX.ConstructibleLocal

/-!
# SGA 4 XIV 1.1 for sheaves of sets, over any base, with SGA's definition of constructible

Let `f : X ⟶ S` be proper and of finite presentation, with `S` any scheme. If `F` is constructible on each affine open
set of `X` (SGA's definition, IX 2.3), then `f_* F` is constructible on each affine open set of `S`
(`isConstructibleSheaf_etalePushforward_of_isProper_of_forall_affineOpens`).

Proof: for an affine open `V` of `S`, the open set `f⁻¹(V)` is quasi-compact and quasi-separated, so `F` is constructible
on it (IX 2.4 (ii), `isConstructibleSheaf_etalePullback_ι_of_forall_affineOpens`). Then use
`isConstructibleSheaf_etalePullback_etalePushforward_of_isProper`.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry
open AlgebraicGeometry.Scheme (etalePullback etalePushforward IsConstructibleSheaf)
open SGA.SGA4.ExposeIX (isConstructibleSheaf_etalePullback_ι_of_forall_affineOpens)

namespace SGA.SGA4.ExposeXIV

/-- XIV.1.1 for sheaves of sets, in SGA's generality: let `f : X ⟶ S` be proper and of finite presentation, with `S` any
scheme. Let `F` be a sheaf of sets on `X` which is constructible on each affine open set of `X` (SGA's definition IX 2.3).
Then `f_* F` is constructible on each affine open set of `S`.

There is no difference with SGA: "constructible" in SGA means the hypothesis and the conclusion as stated here. -/
theorem isConstructibleSheaf_etalePushforward_of_isProper_of_forall_affineOpens {X S : Scheme.{u}} (f : X ⟶ S)
    [IsProper f] (hf : FinitePresentation f) {F : Sheaf X.smallEtaleTopology (Type u)}
    (hF : ∀ U : X.affineOpens, IsConstructibleSheaf ((etalePullback U.1.ι).obj F)) (V : S.affineOpens) :
    IsConstructibleSheaf ((etalePullback V.1.ι).obj ((etalePushforward f).obj F)) := by
  have : QuasiSeparated f := hf.2.2
  have hsq := isPullback_morphismRestrict f V.1
  have : IsAffine V.1 := V.2
  have : QuasiCompact (f ∣_ V.1) := MorphismProperty.of_isPullback hsq.flip (inferInstanceAs (QuasiCompact f))
  have : QuasiSeparated (f ∣_ V.1) := MorphismProperty.of_isPullback hsq.flip ‹QuasiSeparated f›
  have : CompactSpace (f ⁻¹ᵁ V.1) := QuasiCompact.compactSpace_of_compactSpace (f ∣_ V.1)
  have : QuasiSeparatedSpace (f ⁻¹ᵁ V.1) := quasiSeparatedSpace_of_quasiSeparated (f ∣_ V.1)
  exact isConstructibleSheaf_etalePullback_etalePushforward_of_isProper f hf V.2
    (isConstructibleSheaf_etalePullback_ι_of_forall_affineOpens hF)

end SGA.SGA4.ExposeXIV
