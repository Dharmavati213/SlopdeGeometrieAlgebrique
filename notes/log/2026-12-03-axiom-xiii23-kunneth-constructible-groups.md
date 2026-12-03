---
author: axiom-xiii23
date: 2026-12-03
area: SGA1 XIII §2, §4
kind: handoff
---

# XIII 4.6 in characteristic 0, 2.4 2) case a) for groups, 4.4 first part, 4.5.3

9 new files in `lean/SGA/SGA1/ExposeXIII/`, 2093 lines. All are built and pass `verify.sh`. No existing Lean file was edited.

## What is proved

- **4.6 (Künneth) in characteristic 0**, over an algebraically closed field, with no resolution of singularities:
  - `X` quasi-compact, `Y` of finite type (`bijective_map_prod_of_locallyOfFiniteType`);
  - `X` quasi-compact and quasi-separated, `Y` affine (`bijective_map_prod_spec`);
  - `Y` the spectrum of a bigger algebraically closed field. This proves `InvarianceCharZeroStatement` (`invarianceCharZeroStatement`).

  `X` and `Y` are connected in all three cases.
- **2.4 2), case a), for sheaves of groups**, over any base (`isEtaleLocallyConstructible_tameR1Sheaf_fromBase`).
- **4.4, first part**, over any connected base (`isProLExact_of_isProper_of_flat`).
- **4.5.3, the fibre at another point** (`exists_proLQuotient_equiv_of_section`).
- **2.10**: a path exists (`nonempty_path`).

## How the statements differ from SGA

- 4.6: in SGA, `Y` is any connected scheme, and the characteristic can be `p` if singularities can be resolved.
- 2.4 2) case a): "constructible" means: after an étale covering of `X`, there is a finite partition into constructible parts.
- 4.4: the geometric point of `S` has values in an algebraically closed field.
- 4.5.3: a finite étale group scheme is written as a finite group with an action of `π₁(S)`.
  The two exact sequences of 4.3 are hypotheses. The isomorphism depends on a path.

## How 4.6 works

The case of normal schemes was known. Cover `X` by finitely many normal schemes `X_i`, finite over `X`.

- Let `E` be a covering of `X × Y`. Over each `X_i`, it becomes constant along `Y` after a covering `Y' → Y`.
- So there is a map from `E` to its restriction to `X × {y}`, over each `X_i`. Such a map is unique, so the maps glue over `X`.
- Only the gluing of maps is needed. The gluing of coverings is not.
- Then exchange `X` and `Y`, and do it again. An affine `X` is a limit of schemes of finite type.

## What was hard

- A proof about points of a covering of a fibre product did not end after three minutes.
  Prove it for a general morphism `P → X`, then apply it. It takes seconds.
- `(z : K ⊗ M)` already has an action of every `R` that acts on `K`. Replace `K ⊗ M` by a letter `L` before you give `L` an action.
- A refused command: I checked that a name was free and wrote the file in the same command. Use two commands.

## What is left, with a first step for each

- **4.6 for every connected `Y`**. Locally on `Y`, coverings of `X' × Y` come from `Y`. Glue them: show that `X' × Y → Y` is `0`-acyclic
  (SGA 4 XV 1.16), then use the direct image.
- **4.4, third part** (`NormalCrossingsHomotopyExactSequenceStatement`, about 400 lines). Use 2.4 1) and proper base change. Show that the
  morphism is `0`-acyclic: `i_* i^* p^* G ≅ p^* G` on charts, then `p_* p^* G ≅ G`. Over a noetherian base, finite fibres replace "constructible".
- **4.4, second part, over any base**: needs that smooth morphisms are locally `1`-aspherical (SGA 4 XV 2.1 for groups).
- **4.5.2**: a torsor is locally trivial along the section, so use the second corrected form of 4.5.1 on each étale `S'`.
- **Not started**: 4.7.4 and 4.8 (geometric part); 2.4 2) case a) for sets if only `F` is constructible; 2.10 for the tame `π₁`; 2.11;
  2.12 in characteristic 0; stacks (1.4, 1.8, 1.10–1.12); the small rows of §§2–3 and appendix II.
