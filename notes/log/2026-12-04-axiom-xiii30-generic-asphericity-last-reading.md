---
author: axiom-xiii30
date: 2026-12-04
area: SGA1 XIII §§2, 3, 4, 5
kind: handoff
---

# XIII 3.3 and 3.4 a), 3.5 for proper morphisms, and a last reading of Exposé XIII

16 new files, 2940 lines: three in `lean/SGA/Foundations/`, the others in `lean/SGA/SGA1/ExposeXIII/`. All are built and pass `verify.sh`. No existing Lean file was edited.

## What is proved

| Item | Result | Main theorem | File |
| --- | --- | --- | --- |
| 3.3 | generic local `1`-asphericity | `genericLocalAsphericityStatement` | `GenericLocalAsphericityStatement` |
| 3.3, first part | generic local `0`-acyclicity, no resolution needed | `exists_isUniversallyLocallyZeroAcyclic` | `GenericZeroAcyclicity` |
| 3.3, curves | no hypothesis on resolution | `exists_isUniversallyLocallyOneAspherical_of_dim_le_one` | `GenericSpecializationProper` |
| 3.4 a) | schemes of finite type over a field | `isUniversallyLocallyOneAspherical_of_field` | `GenericLocalAsphericityStatement` |
| 3.5, proper `f` | the specialization maps of `π₁^L` are bijective | `exists_hasBijectiveSpecialization_of_isProper` | `GenericSpecializationProper` |
| 4.5 | the complement of a divisor | `isSemidirectBySection_of_isNormalCrossingsSupport` | `NormalCrossingsSemidirect` |
| 2.11, corrected, main step | `π₁(Ū') → π₁^tame(Ū)` is surjective, if the branches are the same | `exists_map_mem_tameKernel_of_same_branches` | `InertiaSpecializationBranches` |
| 5.7, in part | `ḡ` and its Kummer coverings are `0`-acyclic | `isZeroAcyclic_complement`, `isZeroAcyclic_kummerToBase` | `KummerZeroAcyclic` |

Useful for others:

- Local asphericity descends along a proper surjective morphism (`isLocallyOneAspherical_of_isProper_of_surjective`).
- It may be tested after an integral surjective change of base, and on the reduction (`AsphericityBaseDescent`).
- A proper, surjective and smooth cover over a limit comes from a finite stage (`Scheme.exists_proper_smooth_model`).
- A map from a connected scheme over which the Kummer coverings stay connected is surjective on tame `π₁` (`exists_map_mem_tameKernel_of_connected_kummer`).

## How the statements differ from SGA

- **3.3, 3.4 a)**: resolution is asked for integral schemes only. This is weaker than SGA's hypothesis, so the theorems are slightly stronger.
- **3.5**: `f` is proper. Plain desingularization is enough. The geometric fibres are connected and not empty, as in the definition 2.10 of the specialization map.
- **4.5**: `S` is locally noetherian.
- **2.11**: the divisor is given by functions, and the same branches pass through both points. The result is about the punctured strict localizations, not yet about inertia groups.

## How 3.3 works

SGA uses the descent of stacks (1.11 2)). It is not needed: coverings are enough.

1. Let `Y ⟶ X` be proper and surjective, with `Y` smooth over `S`. Take a covering of a Milnor fibre of `X`, with group an `L`-group. Pull it back to `Y`. There it extends, because `Y` is
   locally `1`-aspherical.
2. The gluing data extend too, because `Y ×_X Y` and `Y ×_X Y ×_X Y` are locally `0`-acyclic. So the extended covering comes from the strict localization of `X` (IX 4.12), where it is trivial.
3. Generic local `0`-acyclicity comes from three facts of the Stacks library: 0550 (after a finite change of the base, the reduction is flat with geometrically reduced generic fibre), 0578
   (geometrically reduced is an open condition), and 0EYS (such morphisms are `0`-acyclic).
4. The resolution exists over an algebraic closure `K`. It is defined over a finitely generated `A`-subalgebra of `K`, which is integral over `A[1/a]`. No noetherian reduction is needed.

## Last reading of Exposé XIII

Two helpers read the text against the Lean statements (not the proofs). What is not in this list is proved as SGA states it. I checked the points marked (✓) myself.

Not proved in SGA's generality:

- **0**: the extension of a stack from the étale site; a gerbe with a section; maximal subgerbes; constructible stacks.
- **1.1, 1.12, stacks**: only stacks in groupoids with an extension. **1.2, 1.3.1**: the link between sheaves and stacks is missing. **1.3.1 (ii bis)**: not in dimension ≤ 1.
- **1.5**: a) and c), the examples; b); c) in dimension ≤ 1. **1.6**: stacks in dimension ≤ 0. **1.8**: stacks in dimension ≤ 1 relative to `S`, and in dimension ≤ -1.
- **1.11**: 1) as a diagram of stacks; 2). **1.15**. **1.17**: "locally noetherian" instead of "locally of finite presentation".
- **2.0.3**, last claim. **2.1.2, 2.1.2.1**: any `g`. **2.1.3**: the Galois category. **2.1.4**: `P ∧ Q`; "if a tame torsor exists, `F` is tame"; the change of groups. **2.1.6**. **2.2**. **2.3 c)**: regular `X`.
- **2.5**: false as printed, see below. **2.6**: stacks. **2.7 1)**: `R¹_tame` as an isomorphism; stacks. **2.7 2)**. **2.8**: `R¹_tame`; sets without "noetherian". **2.9**: without "noetherian".
- **2.10**: `π₁^L`, starting from `S`; tame, without "smooth". **2.11**: in terms of inertia groups. **2.12**: other universes. **2.13**: Raynaud, Harbater, the size of `π₁` of affine schemes.
- **3.1**, **3.1.1–3.1.3**, **3.2 2)**: in characteristic 0 only constant groups, `X` connected, `k` algebraically closed. **3.4 b)**. **3.5**: `f` not proper.
- **4.3.1**: for a section of `R¹f_* C`. **4.4**: without "noetherian"; separably closed points. **4.5**: `π₁^L(X/S, g)` as a projective system; **4.5.2** for twisted groups.
- **4.6**: characteristic `p`, not proper. **4.7**: arcwise connected `S`; **4.7.1** for profinite groups; **4.7.4** without "flat". **4.8**: "topologically of finite presentation". Remark b).
- **5.1**: tame, in mixed characteristic. **5.2**: uniqueness. **5.3**: the group. **5.4**: any base. **5.5**: the last sentence. **5.6, 5.7**: the limit `Ũ`. **6.1–6.3**.

Mistakes in the text:

- **2.5 (✓)**: "`k^*i_*Φ → i'_*Φ'` is fully faithful" is false. Take characteristic `p`, `S = 𝔸¹` with coordinate `t`, `X = 𝔸²`, `D = {x = 0}`, `Φ` the torsors under `ℤ/p`, and `S' = {t = 0}`.
  The torsor `y^p − y = t/x` is wild along `D`, so it is not trivial near the origin. Over `S'` it is trivial. The proof says that objects of `Φ` come from `Ψ`; only their gerbes do.
  The conditions of 2.1 and 2.2 do not exclude this. Use `i_*^tame Φ`. Not in Lean.
- **2.2**: the subgerbe `H` exists only locally on `X` (take `X = S ⊔ S`). **1.15**: the proof uses 1.14 for the sheaf `SΦ`, which needs one more hypothesis.
- **6.1.1 (✓)**: `T` must map onto the image of `S(f_*Φ)`, not onto `f_*(SΦ)`. **6.1.2 (✓)**: "sheaves of groups" must be "sheaves of sets", and the proof works on an open part of the closure of `s`.
- **5.5 (✓)**: `Y = X − Supp D` must be `Y = Supp D`. **5.1 (✓)**: `nᵢ ≥ 0` must be `nᵢ > 0`.
- **2.8, 2.9 (✓)**: `f_*F`, `R¹f_*F` must be `g_*F`, `R¹g_*F`, because `F` lives on `U`.
- **3.1**, step 3) 2: "by 3.1" must be "by step 3) 1".

## What is left, with a first step for each

- **2.11 in terms of inertia groups** (150): combine `exists_isInertiaSubgroupAt_map_le` and `exists_map_mem_tameKernel_of_same_branches`. Compare `pullback U.ι a.fromSpecStrictLocalization` with
  `complementOpens a f`, and show that a tame covering of `U` is tame on `Ū`. Apply it twice, for the two geometric fibres.
- **3.4 b)** (500): show that strict localizations commute with limits. The limit of the strict localizations is local, strictly henselian and weakly étale over `X`, so it is the strict localization
  (`bijective_algebraMap_of_weaklyEtale_of_isLocalHom`).
- **3.1 1)** (2000): compactify and normalize over an algebraic closure. Spread out "geometrically normal" with the criterion `End(J) = A` (`J` radical, containing the singular locus). Then the
  constant sheaf extends, by the argument of `restrictsBijectively_generic`. The base change goes down along finite étale and radicial extensions, not along all finite ones.
- **3.5 for `f` not proper** (1200): the same descent as in 3.3, with strong resolutions of `Y`, `Y ×_X Y` and `Y ×_X Y ×_X Y`.
- **2.8 for `R¹_tame`** (300): finiteness of `H¹(X, G)` for a constructible `G` on a proper `X`: embed `G` in a product of finite direct images of constant groups.
- **Not started**: 3.2 2) in characteristic 0 beyond constant groups, a stack has an extension, 1.8 relative to `S`, 1.11 2), 4.4 and 2.9 without "noetherian", 4.7.4 without "flat", 4.6 in characteristic `p`,
  appendix II, 2.12 in other universes, 4.5.2 for twisted groups.

## Lean lessons

- `𝟙 X` does not accept the dot notation for `Scheme.Hom`: write `Scheme.Hom.IsLocallyIntegral (𝟙 _)`.
- Prove statements about `AlgebraicClosure k` for an abstract field `K` first. Otherwise Lean unfolds the closure and times out.
- For a long conclusion that times out, define it as a `Prop` with a name (`IsSemidirectBySection`).
- To build a map in a descent argument, use a relation between points (`Corresponds`) instead of dependent lifts.
- A conclusion "over a nonempty open subset" moves well along `exists_opens_preimage_le`.
