---
author: axiom-xiii20
date: 2026-12-03
area: SGA1 XIII §§1, 4
kind: handoff
---

# XIII 4.3 and 4.5; 4.1 and 4.3 over a locally noetherian base

9 new files, 2181 lines. No existing Lean file was edited. No barrel imports the new files yet.

## Proved

1. **4.3** (`isProLShortExact_of_section`, in `HomotopySequenceShortExact`): the sequence `1 → π₁^L(X_s) → π'₁(X) → π₁(S) → 1` is exact.
   The steps:
   - `RigidTorsorAutomorphism`: an automorphism of a torsor multiplies the trivialization along the section by an element of the group.
   - `RigidTorsorNear`: the relation "two rigid torsors agree near a point".
   - `RigidTorsorFinite` (`exists_representatives`): near each point of `S`, finitely many rigid torsors give all the others, each one once.
   - `RigidTorsorCovering` (`exists_covering`): an étale covering `S₁` of `S`, and one torsor on `X ×_S S₁` which gives all the rigid torsors.
   - `RigidTorsorFibre`: each torsor on `X_s` comes from a torsor on `X ×_S S₁`.
2. **4.5** (`HomotopySequenceSemidirect`): `π'₁(X)` is a semidirect product. One factor is `π₁^L(X_s)`. The other is the image of `π₁(S)` by the section.
3. **A sheaf with finite fibres and bijective specialization maps is locally constant**, over a locally noetherian scheme
   (`isLocallyConstantFiniteSheaf_of_finite_fibres`, in `SpecializationFiniteStalks`). "Constructible" is not assumed.
4. **4.1 and 4.3 over a locally noetherian base, for a morphism with a section** (`HomotopySequenceNoetherian`). These are the forms used in 4.7.
   - 4.1 needs no constructible direct image: `f_* E` is contained in `o^* E` (`finite_fibres_pushforward_of_section`).
   - 4.3 only needs: the fibres of `R¹f_* C` are finite.

## Differences from SGA

- 4.3: as for 4.2. `X_s` is connected. "Constructible" is asked locally for the étale topology, which is weaker than in SGA. "`1`-constructible" for the
  stack of torsors is stated as: `R¹f_* C` is constructible, and so is the direct image of the automorphisms of each torsor.
- 4.5: the base point lies on the section, as in SGA. Only the semidirect product is proved; 4.5.1–4.5.3 are not.
- Point 4 above: SGA 4.7 asks that `S` is arcwise connected. Connected and locally noetherian is stronger.

## A false statement: 4.5.1

SGA says: the classes of torsors `P` under `G_X`, with an isomorphism `g^*P ≅ G`, correspond to the maps `π₁^L(X/S, g) → G` modulo inner automorphisms.
No condition set earlier in 4.3 or 4.5 removes the problem.

- **Counterexample for pairs `(P, isomorphism)`.** `S = Spec ℂ`, `X` = the projective line without 3 points, `L` = all primes, `G = S₃`.
  `π₁(X)` is the profinite free group on 2 generators. There are 36 classes of pairs, one for each map `π₁(X) → S₃`.
  Modulo inner automorphisms there are only 11 maps.
- **Correct forms.** (i) For pairs: all maps compatible with `π₁(S)`, with no quotient. (ii) For torsors such that `g^*P` is trivial, with no chosen
  isomorphism: the maps modulo the inner automorphisms given by the elements of `G(S)`.
- In (ii), one cannot use all the inner automorphisms of the abstract group `𝐆`: if `π₁(S)` acts on `𝐆` through the conjugation by an element `h`, then
  `G(S)` is the centralizer of `h`. Two maps to it can be conjugate in `𝐆` and not in `G(S)` (for example `𝐆 = S₄`, `h = (12)(34)`, and the maps from
  `ℤ/2` to `(12)(34)` and to `(13)(24)`).

I checked this on paper, not in Lean. 4.5.2 is about the associated sheaf, where this difference disappears.

## Not started

2.4 2), 2.11, 2.10, 2.12, 1.8 in dimension `≤ 1`, 1.10–1.12, 4.4, 4.6, 4.7.4, 4.8.

## What I would do next

- **2.4 2) for sheaves of sets** (400 lines). Let `T` be the stratum where exactly the `f_i`, `i ∈ I`, vanish. The specialization maps of `(i_*F)|T` are
  bijective: the Kummer covering of the strict localization stays connected at each point of `T`. The proof of `existsUnique_section_at_point` is nearly
  this one. Over a locally noetherian base, point 3 above then shows that `(i_*F)|T` is locally constant.
- **2.4 2) for `R¹_tame`** (600 lines). The same, on the parts of `T` where each prime that divides the order of `F` is either zero or invertible.
  Torsors: `exists_torsor_of_section` works for a specialization as for a change of base.
- **4.4, second part**: it needs SGA 4 XV 2.1 for non-commutative groups (`LocalAsphericitySmoothStatement`), which is open.

## Lean lessons

- `IsRestriction` (with the group `restrictGroup (locConstGroup X C) e`) and maps of rigid torsors (with the group `locConstGroup`) agree by definition, but
  the kernel times out on `⟨φ.Θ, fun … ↦ φ.smul …⟩`. Rewrite with `r1SectionMap_gapp` first.
- Do not work with `A'` defined by `let` on a sigma type: use `obtain ⟨A', hA'⟩ : ∃ A', ∀ s j, A' ⟨s, j⟩ = A s j`.
- A check that ends with no output may be a timeout. Print the exit code, or build.
