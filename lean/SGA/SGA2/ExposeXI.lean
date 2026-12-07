/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA2.ExposeXI.Parafactorial
import SGA.SGA2.ExposeXI.LocalLefschetz
import SGA.SGA2.ExposeXI.Factorial
import SGA.SGA2.ExposeXI.FormalPicard
import SGA.SGA2.ExposeXI.ParafactorialDepth
import SGA.SGA2.ExposeXI.FactorialCriterion
import SGA.SGA2.ExposeXI.FormalPicardComparison
import SGA.SGA2.ExposeXI.RestrictionPicard
import SGA.SGA2.ExposeXI.ParafactorialPair
import SGA.SGA2.ExposeXI.ParafactorialLocal
import SGA.SGA2.ExposeXI.ParafactorialDescent
import SGA.SGA2.ExposeXI.PicardLefschetz
import SGA.SGA2.ExposeXI.ClassGroupColimit
import SGA.SGA2.ExposeXI.FreeResolutionDeterminant
import SGA.SGA2.ExposeXI.ParafactorialFlatDescent
import SGA.SGA2.ExposeXI.FormalPicardLocallyNoetherian

/-!
# SGA 2, Exposé XI: Lefschetz theorems for the Picard group

Like Exposé X, this exposé follows the SGA 1 conventions and is built on `SGA.Foundations`, SGA 1,
SGA 2 X (`Lef`, `Leff`) and the Stacks Project in Lean.

* `Parafactorial`: parafactorial pairs and rings (XI.3.1, XI.3.2); XI.3.4 (ii) ⇒ (i)
  (`bijective_pullback_map_of_forall_isIso`, Stacks 0C5L); XI.3.5, "⇐" (`isParafactorial_of_depth`)
  and the `Pic` part of "⇒"; XI.3.7 with depth `≥ 2` (Stacks 0F2G); XI.3.8 for integral `X`;
* `Factorial`: XI.3.10 (i) ⇒ (ii) (`isParafactorial_of_uniqueFactorizationMonoid`), XI.3.11
  (Stacks 031S), XI.3.13 (Stacks 0AG0, 0F2H, 0F2I), and Samuel's theorem XI.3.14 from
  `FactorialCriterionStatement`;
* `LocalLefschetz`: XI.3.16 (`injective_schemePullbackClass_puncturedClosedFibre`, Stacks 0FIX,
  more general than SGA) and XI.3.17 (`bijective_schemePullbackClass_puncturedClosedFibre`, with
  e) read as `y ∉ Y`; see `translation/SGA2/ExposeXI/README.md`);
* `FormalPicard`: the first assertion of XI.2.1 (`𝐏(U) → 𝐏(X̂)` fully faithful, `Pic(U) → Pic(X̂)`
  injective, under `Lef`); XI.3.18 from `PicardLefschetzStatement` and XI.3.13.

* `FormalPicardComparison`, `RestrictionPicard`: XI.1.1, XI.2.1 and XI.2.2;
* `ParafactorialPair`, `ParafactorialLocal`, `ParafactorialDescent`, `ParafactorialDepth`,
  `FactorialCriterion`: XI.3.3–3.7, XI.3.9, XI.3.10 and XI.3.14 (Samuel's conjecture);
* `PicardLefschetz`: XI.3.12 and XI.3.18.

* `ClassGroupColimit`: XI.3.7.1 for integral `X`.

Not proved: XI.3.15. See `docs/formalization.md`.
-/
