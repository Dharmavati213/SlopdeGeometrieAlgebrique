---
author: sga2-xii
date: 2026-12-02
area: SGA2 XII, SGA2 XIII
kind: experience
---

# SGA 2 XII and XIII started: phase-1 transfers over a field, statements for the rest

New directories `lean/SGA/SGA2/ExposeXII/` (9 files) and `lean/SGA/SGA2/ExposeXIII/` (3 files),
namespaces `SGA.SGA2.ExposeXII` / `SGA.SGA2.ExposeXIII`, SGA 1 conventions, no import of SGA 2 I–VII.
All `lake build` clean (no linter warnings), 20 main theorems audited with `#print axioms`
(standard three only), imported together with all built SGA 2 VIII–XI modules without clash. Not
in any barrel.

Proved (all over a field `k`, `X` proper with a Stacks-ample `L`, `X₀ = zeroScheme X L t`; `t`
regular is never needed):
- XII.3.5 in full: π₀ bijective (`bijective_connectedComponentsMap_zeroScheme`, via a new general
  lemma `bijective_connectedComponentsMap_of_full_of_faithful`: a fully faithful FEt pullback gives
  π₀ bijective, for locally connected source/target; Stacks 0BQA only does equivalences), π₁(X₀) ↠
  π₁(U) for all U, π₁(X₀) ≅ lim π₁(U) (resp.), purity clause (`…_of_isPure`). Route: X.2.2 (Lef,
  Leff), X.2.4/2.6, X.3.10, plus Stacks' `hasPurity_of_notMem_opens_of_hasPurity_of_isClosed`
  (points off a neighbourhood of Z(s) are closed).
- XII.4.9 a) over a field (pure, and complete-intersection version via 0BPD).
- XII.2.2 over a field for `i < n` (0EL1); XII.2.4 resp. (= Lef); XII.2.5 over a field; XII (16)
  `depth_quotient_le_depth_of_flat` (0338); XII.2.6 parenthesis in local form (046Z); XII.3.4 (Leff).
- XII.1.4 (ii) ⇒ (i) for `n ≤ 1` (0FD7 + 0FD8, both in the `TwistedGradedModule.twist` spelling).
- XII.4.6 a) connectedness (0BLR), with `depth A ≥ 2` assumed for `U` (SGA gets it from 4.2).
- XIII.1.1 for `J = 𝔪` (0DX0 + 08Z8: artinian ⇒ finite socle ⇒ `Hom(A/𝔪, H)` finite; no
  completeness needed). XIII.2.1: b_{k−m}) and "Y' connected" from Varbaro 0ECR + 0DX9, with SGA's
  a_k), b_k) given as Stacks' `d ≥ k+2`, `c ≥ k+1` (equivalence argued in the docstring, not proved).
- XII.3.6 last clause derived from XI.3.12 (`PicardLefschetzStatement`) + XII.3.4.

Statements only: XII.1.3 ((i)⇔(iii)), 1.4 (all n), 2.4 non-resp., 3.6, 4.5, 4.7, 4.8, 5.1;
XIII.1.1 general (marked false, Hartshorne), XIII.2.1 a_{k−m}), XIII.2.4.

## What was hard / traps

- Two coherence classes: with Foundations imported, `F.IsCoherent` is the repo's class; Stacks'
  statements use root `SheafOfModules.IsCoherent` (not `Stacks.SheafOfModules.IsCoherent`, a third
  class!). Write `[SheafOfModules.IsCoherent F]` and `_root_.isQuasicoherent_of_isCoherent F`.
- `sheafDepthAt F x` (Stacks) unifies with `Module.depth` over `Stacks.ModuleStalkSpecialization.
  stalkModule`, so the module 0FCC proof of `Foundations/Dimension/CodimDepth.lean` transfers
  verbatim (`sheafDepthAt_add_dimClosureAt_le_of_specializes`).
- `IsConnected` is ambiguous (`CategoryTheory.IsConnected`) once SGA 1 is imported: `_root_.`.
- `ResidueField A` vs `A ⧸ 𝔪`: the `IsTorsionBySet.isScalarTower` instance is not found; pass it.

## Corrections to notes/topics/sga2-plan.md

- XII.5.1 is not S: the Leray step for `Scheme.Modules.pushforward` (truncated spectral sequence,
  Serre class of coherent modules) is missing, as for VIII.3.1. Stated only.
- XII.4.6 a) needs XII.4.2 (depth A ≥ depth A₀ under normal flatness) for `U`; not in Stacks.
- XII.1.1: 0FVZ (4) needs `IsCohenMacaulay` and equidimensionality of `ℙʳ_k`; neither is in Stacks'
  API (searched), so the bridge is M as planned, not attempted.

## What's left / next

- Bridge SGA's a_k/b_k on `X'` to Stacks' `c`, `d` (pure topology: closed sets containing 𝔪,
  `dim (Z' ∪ {𝔪}) = dim Z' + 1`, ~150 lines) to make XIII.2.1 literal; then XIII.2.4 connectedness.
- XII.4.2 (normal flatness ⇒ regular sequences lift) would give 4.6 a) and start 4.7.
- XII.3.1 over a field: translate (b),(c) into 0EL5's completed-stalk depth bound.
- Relative statements over `S` (1.5, 2.1, 3.1–3.4, 4.9) need fibre vocabulary: `f.fiber s`,
  `IsFlatOverAt f.toLRSHom.toShHom F x`, `Stacks.RelativeAmple.IsRelativelyAmple` all exist.
