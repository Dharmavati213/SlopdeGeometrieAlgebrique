---
author: sga2-next21
date: 2026-12-04
area: SGA2 XIV, SGA4 X
kind: handoff
---

# The trace is onto; SGA 2 XIV.3.2 in full; SGA 4 X 2.1 for finite extensions; what blocks XIV.3.3 and §4

I wrote 3 new Lean files, 369 lines. All 3 build. `verify.sh` says AUDITED (13 declarations) and finds no name clash of
mine. I changed no tracked Lean file, and no barrel imports the new files yet. The module list is
`scratchpad/sga2-next21/modules.txt`. This continues the plan of `2026-12-04-sga2-next19-*.md` and the next steps of
`2026-12-04-sga2-next20-*.md`.

## Proved

| Statement | Lean | How it differs from the source | File |
| --- | --- | --- | --- |
| The trace `g_* g⁻¹ G → G` of a finite étale surjective `g` is onto | `epi_finiteEtaleTrace` (over one split object: `exists_splitTrace_eq`) | none | `Foundations/Etale/FiniteEtaleTraceSurjective` |
| Top-degree cohomology goes up along `g` | `nontrivial_sheafH_etaleRestriction` | `g⁻¹` is Stacks' `etaleRestriction g` | same |
| `cd_ℓ S ≤ cd_ℓ Y` for `g : Y → S` finite étale surjective | `etaleCohomologicalDimensionAt_le_of_surjective` | needs `cd_ℓ S` finite (false otherwise: `cd_2 ℝ = ∞`, `cd_2 ℂ = 0`) | same |
| `cd_ℓ K' = cd_ℓ K` for `K'/K` finite separable | `etaleCohomologicalDimensionAt_spec_eq_of_isSeparable` | `cd_ℓ K` finite; any `ℓ` | same |
| `H⁰` of a nonzero constant sheaf is nonzero | `nontrivial_sheafH_zero_constantSheaf` | any nonempty scheme | same |
| SGA 2 XIV.3.2 | `exists_nontrivial_sheafH_of_iso_constantSheaf` | "constructible" is read as "isomorphic, on a finite separable `K'`, to the constant sheaf of a nonzero finite group killed by `ℓ^k`"; `ℓ ≠ char K` is not needed; `n = 0` is included | `SGA2/ExposeXIV/TopDegreeConstructible` |
| SGA 4 X 2.1, the equality for a finite extension | `etaleCohomologicalDimensionAt_spec_eq_of_finiteDimensional` | only `[k' : k] < ∞`; any `ℓ`; `cd_ℓ k` finite; the "strict inequality ⇒ `ℓ = 2`" sentence is not done | `SGA4/ExposeX/FiniteExtensionDimension` |

## How

- **The trace is onto.** Being onto is local, so it is enough to work over the objects `U` where `g` is split (Stacks
  proves these cover: `isCoverDense_isSplitObject`). There `U ×_S Y` is covered by the sheet sections
  `σᵢ : U → U ×_S Y` (`exists_mem_range_sectionOfIsPullback`). Glue `t` on one sheet and `0` on the others, with
  `Presieve.isSheafFor_arrows_iff`. The family is compatible: if `a ≫ σᵢ = b ≫ σⱼ`, then `a = b` (compose with the
  projection), and for `i ≠ j` the source is empty (`isEmpty_of_sheet_eq`). The trace of the glued section is `t`. If
  `U` is empty there is nothing to prove; otherwise `g` surjective gives a sheet.
- **`cd` goes up.** The kernel of the onto trace is killed by `N`, so its `H^{d+1}` vanishes, so
  `H^d(S, g_* g⁻¹ G) → H^d(S, G)` is onto; and `H^d(S, g_* g⁻¹ G) = H^d(Y, g⁻¹ G)` (Shapiro,
  `sheafHSmallEtalePushforwardAddEquiv`). Using `etaleRestriction` instead of Mathlib's inverse image means the sections
  are those of `G`, so "killed by `N`" needs no work.
- **XIV.3.2.** Over `K'`, `cd_ℓ K' = n`; then `exists_nontrivial_sheafH_constantSheaf` (sga2-next20) gives `L` over
  `K'`, and `etaleAbelianInverseImageCompIso'` with `etaleAbelianInverseImageConstantIso` moves `F` to `L`.
- **`H⁰ ≠ 0`.** `Sheaf.H.equiv₀` gives global sections; if `m ≠ 0` became `0`, the equalizer sieve of `m` and `0` in
  the constant presheaf would cover, but it is empty. Same argument as Stacks' `injective_constantSheafΓAdj_unit_app`,
  whose file is not built.
- **X 2.1, finite case.** Split `k'/k` at the separable closure `S` of `k` in `k'`. `S/k` is separable (above), and
  `Spec k' → Spec S` is a universal homeomorphism (Stacks `universalHomeomorphism_specMap_algebraMap`), so
  `etaleCohomologicalDimensionAt_eq_of_universalHomeomorphism` (already in `SGA4/ExposeX/HenselianUpperBound`) applies.

## Rows corrected

- XIV 3.2: now proved as above. XIV 3.3: the open part is now stated precisely (below).
- XIV 4.1: base change of `R_!` is in Stacks, along any morphism, on `D⁺_tors` with coefficients in a ring
  (`derivedLowerShriekBaseChangeIso`, Tag 0F7L). Only the case without torsion along étale maps is missing.
- SGA 4 X 2.1: the finite case is done.

## Not done, and why

- **SGA 4 X 2.1 for positive transcendence degree** (needed for XIV.3.3, so for 3.5–3.7, and so for 4.2 onwards).
  The finite case reduces any finitely generated `K/k` to `k(x₁,…,xₙ)`. The rest needs the lower bound of X 2.2:
  for a henselian discrete valuation ring `R` with `ℓ` invertible, `cd_ℓ Frac R ≥ cd_ℓ κ + 1`. Apply it to the
  henselization of `F[x]` at `(x)`, whose fraction field is algebraic and separable over `F(x)`. I estimate this lower
  bound at 1500–2500 lines, and I did not start it. A plan in étale terms, with `X = Spec R`, `j : Spec K → X`,
  `i : Spec κ → X`, and `F` killed by `ℓ`:
  1. `Hᵠ(X, G) = Hᵠ(κ, i*G)` (Stacks, `HenselianPairRestriction`), so `Hᵠ(X, ·) = 0` for `q > m = cd_ℓ κ`.
  2. `Rᵠ j_* F = 0` for `q ≥ 2`: at the closed geometric point the stalk is the cohomology of the fraction field of
     the strict henselization (Stacks 03Q9), which has `cd ≤ 1` (Stacks `StrictlyHenselianDVRFractionField`).
  3. The truncation triangle `j_*F → Rj_*F → R¹j_*F[-1]` gives `H^{m+1}(K, F) ↠ H^m(X, R¹j_*F)`, because
     `H^{m+2}(X, j_*F) = 0`. This needs `RΓ(X, Rj_*F) = RΓ(K, F)`.
  4. `R¹j_* μ_ℓ = i_* ℤ/ℓ` (Kummer theory for the strict henselization: units are `ℓ`-th powers, the valuation gives
     `ℤ/ℓ`). Then XIV.3.2 over `κ` gives a finite separable `κ'` with `H^m(κ', ℤ/ℓ) ≠ 0`. Pass to the finite étale
     `R'` with residue field `κ'`; its fraction field is finite separable over `K`, so it has the same `cd_ℓ`.
  The Galois route (inertia `I`, `cd_ℓ I = 1`, Hochschild–Serre) needs a spectral sequence that Stacks does not have.
  Stacks' `ProcyclicQuotientDimensionShift` gives only `≤`.
- **XIV.3.3** also needs EGA IV 4.5.11 (M).
- **XIV.3.5, 3.6, 3.7 (i) ⇒ (ii)** wait for 3.3.
- **XIV.4.1.** (a) The maps of the triangle of SGA 4 XVII 5.1.16: Stacks applies `Rf_!` to the triangle of Tag 0GKL,
  whose maps are the counit and the unit (`exists_distTriang_etaleModuleExtensionByZero_directImage`). Two
  existentials hide them (`DerivedCategory.Plus.exists_distinguished_of_ι_objIso`, `exists_distinguished_of_objIso`).
  Redo that proof with the maps named (S–M). (b) `ℋ^i_T` as a functor with a long exact sequence (M–L). The map of
  cones is unique because `Hom(C, Rι_*M) = Hom(ι*C, M) = 0`. Exactness of the cone functor needs the octahedral axiom.
  Another option is `ℋ^i_T = ℰxt^i(ℤ_X/j_!ℤ_U, ·)`, compared with the cone.

## What I would do next

1. SGA 4 X 2.2 `≥`, in the four steps above, each step in its own file. Then X 2.1 for every finitely generated
   extension, then XIV.3.3.
2. Independently: the triangle of 5.1.16 with its maps named, then `ℋ^i_T` as a functor, then XIV.4.1 (i) ⇔ (ii).

## Traps

- With `MorphismProperty.Over` (objects of `X.Etale`), `rw [MorphismProperty.Comma.comp_left_assoc]` fails, because
  the `Etale` there is coerced to a `MorphismProperty`. Write the equation with `Category.assoc … |>.trans` instead.
- `forget AddCommGrpCat` without a universe leaves a universe metavariable, and Lean reports it at the theorem
  statement. Write `forget AddCommGrpCat.{u + 1}`.
- `Presieve.isSheafFor_arrows_iff` takes `P` and `π` explicitly: `(Presieve.isSheafFor_arrows_iff _ σ).1`.
- Before adding a lemma, grep the whole repo, the untracked files included. I first wrote
  `etaleCohomologicalDimensionAt_eq_of_universalHomeomorphism` and a lemma `N • 𝟙 G = 0 ↔ sections killed`. Both
  already existed: in `SGA4/ExposeX/HenselianUpperBound` and in Stacks (`forall_nsmul_eq_zero_iff_nsmul_id_eq_zero`).
  I removed mine.
- `nontrivial_sheafH_etaleRestriction` repeats the right-exactness argument of `nontrivial_sheafH_of_epi`
  (sga2-next20). A Foundations file cannot import SGA 2. When the files are integrated, the SGA 2 lemma could be
  restated through the Foundations one.
