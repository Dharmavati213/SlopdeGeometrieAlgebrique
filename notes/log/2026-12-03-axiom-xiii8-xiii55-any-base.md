---
author: axiom-xiii8
date: 2026-12-03
area: SGA1 XIII §5, Foundations/CommAlg, Foundations/Etale, Foundations/Limits
kind: handoff
---

# XIII.5.5 (existence) without normality or noetherian hypotheses

17 new files, about 3300 lines. No existing file was edited and no barrel imports them yet. I found no
false statement in 5.5.

## Proved

1. **5.5 (existence) over every `S` whose maximal points have characteristic 0**:
   `relativeAbhyankarOver_of_charZero_maximalPoints : RelativeAbhyankarOver S`
   (`RelativeAbhyankarGenericCharZero`). `S` may be non-normal, non-noetherian, with infinitely many
   branches, and its other points may have characteristic `p`. Example: `S` flat over `ℤ`. Tameness is
   then automatic.
2. **5.5 (existence) over every `S`, reduced to one tameness statement**:
   `relativeAbhyankar_of_modelsEventuallyTame` (`RelativeAbhyankarAnyBase`). The missing input
   (`ModelsEventuallyTame`) is automatic when the branch has characteristic 0.
3. **5.5 over every `S`, reduced to the branches `O/𝔭` of `O = 𝒪^{sh}_{S,s̄}`**, one at a time:
   `relativeAbhyankar_of_forall_minimalPrimes` (`RelativeAbhyankarGluing`).

## How it works

- "Trivial covering" is written `HasSections`: a section through every point. This is stable under base
  change, and it glues (`SectionsThroughPoints`, `SectionsClosedCover`). `SectionsGalois` shows that it
  means "sum of copies of the base".
- Infinitely many branches: if `V₁` is trivial over `O/𝔭`, it is trivial over `O/I` for a finitely
  generated `I ⊆ 𝔭`. The sets `V(I)` are open in the constructible topology, which is compact. So
  finitely many of them cover `Spec O`, and the glueing is finite. No normalization of `S` is needed.
- One branch: `V₁` has a *model* over a finite type `ℤ`-algebra `R₀` (`exists_hasModel_fg`): an étale
  `R₀[tᵢ, u_k]`-algebra with `tᵢ ↦ fᵢ`, and a covering of `D(∏ tᵢ)`. Choose `R` normal, of finite type
  over `ℤ`, between `R₀` and a field `K` over `O/𝔭`. Apply the noetherian normal case over `R`. Then come
  back through the finite local `O`-algebra `C = O[R] ⊆ K` (`exists_hasSections_of_model`). Only finite
  extensions of `O` occur, so strict henselianity is easy.
- New general tools: `IsLocalRing.tensorProduct_of_finite` (a tensor product with a finite local algebra
  is local), `exists_subalgebra_isIntegrallyClosed` (normal finite type subrings of a field),
  `Algebra.exists_etale_mvPolynomial_of_formallyEtale_atPrime` and `exists_etale_coordinates` (étale
  charts with `tᵢ ↦ fᵢ`, any base), `Algebra.FGSubalgebra.isLimitPolynomialSpecCone`.

## Not done

1. **5.5 when a maximal point of `S` has characteristic `p > 0`.** What is missing is
   `ModelsEventuallyTame` from the hypothesis of 5.5. About 800 lines. Plan, with one fixed model
   `(R₀, B₀, V₀)` and `K` an algebraic closure of `Frac O/𝔭`:
   - keep the coordinates `h_k ∈ A` in `HasModel`, and record that `Spec A ⟶ Spec O[t,u]` is weakly étale;
   - `T = A ⊗_O K` is weakly étale over `K[t,u]`. Its local ring `D` at a minimal prime over `aⱼ` is a
     discrete valuation ring with uniformizer `aⱼ` (a local domain, weakly étale over `K[t,u]_(tⱼ)`);
   - `D` is the local ring of `Spec A ×_S Spec K` at that point: the diagonal of `Spec O ⟶ S` is flat
     and an immersion. So the hypothesis of 5.5 says that `V₁` is tame over `D`;
   - `IsTameAlgebra.of_baseChange` brings this down to the local ring `D_K` of `B₀ ⊗_{R₀} K`;
   - `D_K` is the union of the `D_R`, `R ⊆ K` normal of finite type. Tameness over `D_K` gives tameness
     over `D_R` for large `R`: extend to a finite étale algebra over `D_K[T]/(Tᴺ - tⱼ)`
     (`exists_etale_of_forall_isTamelyRamifiedOver`), which exists already over `D_R[T]/(Tᴺ - tⱼ)`.
   Warning: tameness does *not* descend along an arbitrary extension of discrete valuation rings with
   ramification index 1. Example: `L/K` with inseparable residue extension, and `K → L` itself. So the
   limit argument cannot be skipped.
2. 2.3 a) and 2.4 1) b): not started. Both use 5.5 over the same `S`.
3. 5.6 and the rest of 5.7: not started.
4. 1.4 in dimension ≤ 1 for groups and `LocalAsphericitySmoothStatement`. Feasibility, no Lean written:
   - 1.4 in dimension ≤ 1 for groups needs proper base change for torsors (`R¹f_*` non-abelian). The
     repo has it for finite constant groups through `π₁`. The step for constructible `F` needs an
     embedding of `F` in a product of `n_*C`, `n` finite, and the exact sequence of pointed sets. I
     estimate 1200 lines. The embedding (SGA 4 IX 2.14) is in SGA 4 files, which SGA 1 may not import.
   - non-abelian XV 2.1 for an ind-`L` group reduces by dévissage to relative dimension 1, where one
     needs that a torsor of order prime to `p` on the Milnor fibre of a smooth curve is trivial. This is
     5.5 plus purity over a strictly local base, so item 1 comes first. I estimate 1500 lines after it.

## Lean lessons

- State lemmas for abstract rings `O → A` and apply them with `@` to strict localizations. Direct
  proofs about `ξ.strictLocalization` time out in `isDefEq`. The `Algebra` instance on them must be
  passed by hand.
- To move a hypothesis along an equation between maps into `Spec O`, use a `key` lemma over a variable
  `q` with `subst`, not `rw`.
- When the build slot is busy: link the built oleans of `SGA` into a scratch folder, without your own
  modules, put it first in `LEAN_PATH`, and compile your modules there with `lean -o` in the light slot.
- `IsPullback` for `morphismRestrict`: `paste_horiz`/`paste_vert` work without `flip`.
