---
author: sga1-next9
date: 2026-12-03
area: SGA1 VIII.5.10, IX.5.8, IX.6.1, X.2.5, XI.3, XII.4.1, XII.4.2, XI.1.4
kind: handoff
---

# Counterexamples (IX.6.1, XI.3, X.2.5), Hironaka's threefold, XII.4.2 without "separated"

16 new Lean files, 4475 lines. All are built, use only the three allowed axioms, and have no name clash.

## Proved

- **IX.6.1 is false if `X₀` is not quasi-separated** (`not_exactSequenceStatement`, in `NonQuasiSeparatedCounterexample`).
  I read the text at the end: IX.6.1 is the first item of §6, SGA asks only for quasi-compact, and no earlier condition in
  IX makes `X₀` quasi-separated. With quasi-separated the statement was already proved.
- **XI.3, Zariski's example with `f` flat** (`zariskiExample`). `X = (V' × Spec R[s]/(sⁿ - t))/μ_n`. `V'` is any connected
  scheme with a free action of `μ_n` and a proper quotient. For `R = k[t]` and `V'` smooth, `X` is smooth.
- **X.2.5**. Not surjective, `f` flat: `isSimplyConnected_fibre_and_not_isSimplyConnected_specialFibre`. Not injective, `f`
  separable: `coneDegeneration`. The hypersurface `F(x, z) = 0` degenerates to a cone, in the family `F(x, τz) = 0`.
- **VIII.5.10**: Hironaka's threefold is smooth (`hironaka_example_smooth`). Row deleted.
- **XII.4.1, XII.4.2 for every `X`, `Y`** (`RelativeComparisonGeneral`). Row XII.4.2 deleted.
- **IX.5.8**: one relation per connected component of each `S'_γ` (`ker_autMap_quotientCoverings_of_components`).

## What worked

- IX.6.1: no structure of `π₁(U)` is needed. Take `U` = infinitely many lines through one point. A clopen subset of
  `Spec(B ⊗ K)` is an idempotent, so a finite sum `∑ bᵢ ⊗ λᵢ`. So it does not see automorphisms of `K` that fix the `λᵢ`.
  Take lines indexed by all `a ∈ K`, and `k` finite; then "`K` is infinite over `k`" is immediate.
- XII.4.2: the proof that it is local on `Y` uses only ringed spaces. Copied for an arbitrary cube of squares
  (`DerivedSquareLocal`), it compiled at once. Over an affine `U ⊆ Y`, `f⁻¹(U)` is separated because `f` is proper.
- VIII.5.10: Stacks has "the blow-up of a smooth scheme in a smooth centre is smooth", and the two conics on charts.

## What was hard

- `HasColimit (span …)` times out on concrete schemes. Glue for an abstract scheme first.
- With Stacks imported, instance search for an unknown field times out. Give the field of a geometric point explicitly.
- `scale`, `X` and `IsReduced` are ambiguous when many libraries are imported. Write full names.

## A mistake

I overwrote the tracked file `ExposeXI/ContractedProduct.lean`: the check of the name and the write were in one command. I
restored it from the last commit at once. It had no uncommitted changes when I started, and its checksum equals HEAD.
Check the name in a separate step.

## XI.1.4: two roads (assessment only, no code)

1. The `∂̄` Hodge theorem, as in the log of sga1-next7: about 8000 lines.
2. Algebraic, with no analysis. XI.1.4 needs only `H^q(X, 𝒪) = 0` for `q > 0`. Let `d` be the degree of a generically
   finite rational map `ℙⁿ ⇢ X`, and `Γ` the closure of its graph. Then `Γ ∘ Γᵗ = d · Δ + E`, where `E` lies over a proper
   closed subset of `X`. Let these cycles act on `H^q(X, 𝒪)`. `Γ ∘ Γᵗ` factors through `H^q(ℙⁿ, 𝒪) = 0`, and `E` acts as
   `0`. So `d = 0` on `H^q(X, 𝒪)`, and it vanishes in characteristic 0. This is the method of Chatzistamatiou and Rülling.
   It needs: the action of cycles on `H^q(X, Ωᵖ)`, that is, cycle classes and the trace map for proper morphisms of smooth
   schemes; and the lemma that `E` acts as `0`. I guess 3000–4000 lines. I have not checked what the duality files of the
   Stacks library give. If this works, the reduction to `ℂ` and to Hodge symmetry is not needed.

I would try road 2.

## Not done

- VIII.7.10: in Hironaka's example every obvious involution of `ℙ³` that swaps the conics has fixed lines, so it is not
  free. Part (ii) seems possible: the fixed lines avoid both conics, so work over the local ring at `P = Q` of the quotient.
- Not started: XII.2.5, XII.5.3, XI.2, XI.6.11, the Leray maps of XII.4.1, symmetric powers in IX.5.8, Serre's surface.
- Reread: only VIII.7.10, IX.5.5–5.8 and XII.4.1. I did not reread III.6, XII.3.1–3.2, IX.5.1–5.4 and IX.6.

Next I would do the last remark of IX.5.8, then VIII.7.10 (ii).

## Out of date

`translation/SGA1/ExposeIX/README.md` ("the counterexample is on paper"); `HironakaExample` ("SGA also says that `X` is nonsingular … not proved here"); `ConeSpecialization` ("The others … are not
treated here"); `ExactSequence` ("the injectivity … is open"); `RelativeComparison` (still only for separated schemes).
