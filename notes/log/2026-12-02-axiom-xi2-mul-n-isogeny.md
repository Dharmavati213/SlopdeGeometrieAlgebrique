---
author: axiom-xi2
date: 2026-12-02
area: SGA1 XI.2, XI.2.1
kind: experience
---

# XI.2.1 in every characteristic: `n_A` is an isogeny, from Axiom's Stacks library

## What is proved

New file `lean/SGA/SGA1/ExposeXI/MulNIsogeny.lean` (imports
`StacksFrontier.AlgebraicGeometry.GroupScheme.AbelianVariety.{TorsionDegree,TateModule}` and
`StacksFrontier.AlgebraicGeometry.Morphisms.FiniteLocallyFreeProper`):

- `mulNIsogenyStatement : MulNIsogenyStatement` (per `A`: `mulNIsogeny_of_pos`, and the finer
  `isFiniteLocallyFreeOfRank_mulN_left`: `n_A` finite locally free of rank `n^{2g}`);
- `abelianVarietyFundamentalGroupStatement`, `abelianVarietyPrimaryComponentStatement`: XI.2.1
  and its `ℓ`-primary clause, every characteristic, every prime `ℓ`;
- `exists_surjective_isMonHom_coveringOver_comp_eq_mulN`: "every isogeny is a quotient of some
  `n_A`" for the connected étale coverings, without the surjectivity hypothesis;
- `exists_pow_eq_of_pos` (`A(k)` divisible), `finite_torsionPoints_of_pos`;
- Weil's results recalled after XI.2.1: `nonempty_torsionPoints_addEquiv` (a), `K_n ≅ (ℤ/n)^{2g}`),
  `nonempty_tateModuleAt_linearEquiv` (a), `T_ℓ ≅ ℤ_ℓ^{2g}`), `exists_torsionPoints_char_pow_addEquiv`
  (b), one `ν ≤ g` for all `K_{p^m}` and for `T_p`), `isFiniteLocallyFreeOfRank_torsion_hom`
  (`ₙA` finite of degree `n^{2g}`).

Checked with `lake env lean` and the lakefile's options (no error, no warning); `#print axioms`
gives `propext`, `Classical.choice`, `Quot.sound` for all of them. Not yet built with `lake build`
(the Stacks background build had not exited) and not yet in the barrel.

## How the bridge goes

- `isAbelianVariety_of_smooth`: SGA's hypotheses give `AlgebraicGeometry.IsAbelianVariety k A`.
  `GeometricallyIntegral` is the repo's `geometricallyIntegral_of_smooth_of_isAlgClosed`,
  `IsIntegral` is mathlib's `GeometricallyIntegral.isIntegral_of_subsingleton`, and the classes
  are built with `IsVariety.mk`, `IsProperVariety.mk`, `IsAbelianVariety.mk` (all arguments are
  instances). Stacks' `CurveFacts` is not needed.
- `mulN_eq_zpow`: `(zpow_natCast (𝟙 A) n).symm`; the monoid in `mulN` and the group in Stacks'
  `(𝟙 A) ^ (n : ℤ)` agree by unfolding.
- `K_n` and `T_ℓ` are multiplicative in the repo, additive in Stacks: `torsionPointsAddEquiv`,
  `tateModuleAtAddEquiv` (all fields `rfl`). The `ℤ_ℓ`-module structure on `T_ℓ(A)` is transported
  (`tateModuleAtModule`, an `abbrev`, not an instance; `coe_smul_tateModuleAt` is `rfl`).
- The repo's statements carry `haveI := isCommMonObj_of_smooth A`, Stacks' an instance from
  `IsAbelianVariety`; the two proofs of `IsCommMonObj A` never needed reconciling.

## What was hard

Nothing in the mathematics. The time went into waiting for the Stacks oleans (10859 modules in
the closure of the three imports) and into the name clashes between `SGA/Foundations` and Stacks
(`2026-12-02-axiom-xi2-name-clashes.md`), fixed centrally by `dedupe-names`.

Traps: `lake env lean` does not pass the lakefile's `leanOptions`; pass
`-DrelaxedAutoImplicit=false -Dweak.linter.mathlibStandardSet=true -DmaxSynthPendingDepth=3` by
hand to see what `lake build` will see.

## What's left

- `lake build SGA.SGA1.ExposeXI.MulNIsogeny` and the barrel import, after the Stacks build exits.
- Stale text outside the files I may edit: the barrel docstring of `SGA/SGA1/ExposeXI.lean` (lists
  XI.2.1 in characteristic `p` as open), `SGA/Foundations/README.md` (section XI.2.1, "Missing"),
  `docs/formalization.md` and `docs/status.md` (XI row).
- SGA's remark is for every isogeny `A' ⟶ A`; only étale coverings are covered. The assertion on
  `ₙA` for abelian schemes over a base is not stated. `Ext(A, G) ≅ H¹(A, G)` for disconnected
  coverings is still not formalized.
- `AbelianVarietyCube*.lean` and `AbelianVarietyKernel.lean` (the repo's own cube route, modulo
  `CubeOpennessStatement`) are no longer needed for XI.2.1.
