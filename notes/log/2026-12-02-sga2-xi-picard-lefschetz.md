---
author: sga2-xi
date: 2026-12-02
area: SGA2 XI
kind: experience
---

# SGA 2 XI on SGA 1's infrastructure: parafactoriality, XI.3.13–3.17 from Stacks

New directory `lean/SGA/SGA2/ExposeXI/` (namespace `SGA.SGA2.ExposeXI`, SGA 1 conventions, no
import of SGA 2 I–VII; imports `SGA.SGA2.ExposeX.LefschetzCondition` for `Lef`/`Leff`). Four files,
`lake build` clean, 60 declarations, standard axioms only. Not in a barrel yet.

- `Parafactorial.lean`: `IsParafactorialPair` (XI.3.1: restriction `𝐏(V) → 𝐏(V ∩ U)` fully faithful
  + essentially surjective, along `Scheme.Modules.pullback` of `X.homOfLE`), `IsParafactorial`
  (XI.3.2). XI.3.4 (ii)⇒(i) in general (`bijective_pullback_map_of_forall_isIso`, from Stacks'
  `isIso_unit_app_of_isIso_c`, 0C5L); XI.3.5 "⇐" and the Pic half of "⇒"; XI.3.7 from 0F2G (depth ≥ 2
  assumed). XI.3.3, 3.4, 3.5, 3.6 as `…Statement`s.
- `LocalLefschetz.lean`: XI.3.16 from 0FIX (no completeness, no regular-quotient, no a)), XI.3.17 from
  0FIX + 0F2F/0F2D (depth ≥ 4 gives the local-cohomology hypotheses), both "parafactorial" corollaries.
  **XI.3.17 e) needs `y ∉ Y`**: the French (arXiv:math/0511279 p. 107) also prints `y ∈ Y`; the proof
  uses XI.3.12 3) at points of `X − U`, and 0F2F at the maximal ideals of `A_t`. Proved that those
  are the closed points of `X` off `Y` (`eq_maximalIdeal_of_lt_of_forall_lt`, Krull PIT + prime
  avoidance), so e) is stated in SGA's corrected form. Recorded in the translation README.
- `Factorial.lean`: XI.3.8 (integral X; 0BE9 + codim-2 restriction of Cl), XI.3.11 (031S), XI.3.13 (i)
  (0AG0, 0F2H) and (ii) (0F2I, Stacks' CI notion), XI.3.10 (i)⇒(ii). XI.3.14 (Samuel) proved from
  `FactorialCriterionStatement` (XI.3.10) + "localization of a CI is a CI" by SGA's induction.
- `FormalPicard.lean`: `IsInvertibleAdic` (invertible 𝒪_X̂-modules as coherent adic systems with
  invertible terms), `H^i(Y, P_n)` via Stacks' `idealAddSheafOnSub`; XI.2.1 first assertion
  (`𝐏(U) → 𝐏(X̂)` fully faithful, `Pic(U) → Pic(X̂)` injective) from sga2-x's `Lef`; XI.1.1, XI.2.1
  (Leff), XI.2.2, XI.3.12, XI.3.18 as statements; XI.3.18 ⇐ XI.3.12 + XI.3.13 proved.

## What was hard / traps

- Three spellings of invertibility (`Stacks.Ample.IsInvertibleModule`, `Stacks.SheafOfModules.
  IsInvertible … ringCatSheaf.2`, `… ringCatIsSheaf`) and two of `Pic` (`X.picardGroup`,
  `Stacks.Picard.ofScheme`, defeq). Convert with `isInvertible_iff_algebraicGeometry`; instance search
  does not see through `Closeds.compl` vs `Stacks.puncturedSpectrum` (defeq), so state helper `have`s
  in the exact spelling of the goal.
- Opens equal but not syntactically (`⊤ ⊓ U` vs `U`): prove the claim for a variable `W` with `W = U`
  and `subst` (`subsingleton_picardGroup_of_eq`, `isIso_presheaf_map_congr`).
- `open Foo in` must come before the docstring, not between docstring and `theorem`.

## What's left

- XI.3.5 "parafactorial ⇒ depth ≥ 2" (needs `Γ(U, 𝒪_U) = A ⇒ depth ≥ 2`, SGA 2 III.3.4, not in the Stacks
  vocabulary); with it XI.3.5 and XI.3.7 become unconditional (depth of Â = depth of A is Stacks 0337).
- XI.3.10 "⇐" (hence Samuel unconditionally, modulo Avramov for Stacks' CI notion): Serre's criterion
  lemmas are private in Stacks; route via 0BE9 on `Spec A` and the punctured spectrum is ≈400 lines.
- Global part (XI.1.1, 2.1 Leff, 2.2, 3.12): no `Pic(X̂)` theory anywhere; 0C6R exists only in the
  `Stacks.Thickenings.picardRestriction` spelling, unidentified with `schemePullbackClass`.
