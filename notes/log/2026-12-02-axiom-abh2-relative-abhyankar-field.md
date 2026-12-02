---
author: axiom-abh2
date: 2026-12-02
area: SGA1 XIII §5, §2; Foundations
kind: experience
---

# XIII.5.5 over an algebraically closed field (takes over axiom-abh)

Proved `RelativeAbhyankarOver S` (XIII.5.5, existence part, for a fixed base) for every `S`
isomorphic to `Spec k`, `k` algebraically closed: `relativeAbhyankarOver_of_isAlgClosed`
(`lean/SGA/SGA1/ExposeXIII/RelativeAbhyankarField.lean`). `relativeAbhyankarStatement_iff`
says `RelativeAbhyankarStatement ↔ ∀ S, RelativeAbhyankarOver S` (by `Iff.rfl`-style unfolding),
so the special case is the real statement with `S` fixed. Axioms: propext, choice, Quot.sound.

Files (none in a barrel yet):
- `ExposeXIII/RelativeAbhyankarLocal.lean` (axiom-abh's, unchanged; compiles): 5.2 for regular
  `A` of equal characteristic in FEt form, and 5.5 at a geometric point with ring-level tameness.
- `ExposeXIII/RelativeAbhyankarTame.lean`: sheaf-level tameness (2.1.1, `IsTamelyRamifiedSheafAt`
  at `s̄ = Spec k ≅ S`) ⇒ ring-level tameness along the `(fᵢ)` (2.3 c), `IsTamelyRamifiedAlong`):
  `isTamelyRamifiedAlong_of_isTamelyRamifiedSheafAt`. Ring part: `IsTameAlgebra` over a DVR ⇒
  tame primes of the normalization (pi decomposition), descent from `A_p` to `A`
  (`IsLocalization.integralClosure`). Scheme part: the fibre `Spec A ×_S Spec k ≅ Spec A`, its
  stalk at `(f_j)` is `A_(f_j)` (`Spec.stalkIso`), `κ : Spec Frac A ⟶ U₁` by
  `IsOpenImmersion.lift`, `Spec L ≅ Spec K ×_{U₁} V₁ ≅ Spec (K ⊗_A Γ(V₁))` (Yoneda +
  `pullbackIsPullbackOfCompMono` + `isPullback_specMap_tensorProduct_of_iso`).
- `ExposeXIII/RelativeAbhyankarField.lean`: strictly normal crossings over a field ⇒ `𝒪_{X,x}`
  regular, germs of `fᵢ` (`i ∈ I(x)`) part of a r.s.p. (converse of Stacks 00NR,
  `IsPartOfRegularSystemOfParameters.of_isRegularLocalRing_quotient`, plus II.5.3/II.1.5 on both
  `X` and `V(f_I)`); transfer to `𝒪^{sh}` (`IsPartOfRegularSystemOfParameters.map_of_flat`);
  assembly.
- `Foundations/SubschemeStalk.lean`: `𝒪_{V(J),z} = 𝒪_{X,z}/J` for global `J`
  (`Scheme.IdealSheafData.ker_stalkMap_subschemeι_ofIdealTop`), from Stacks'
  `IdealSheafData.stalk_ker_of_isClosedImmersion` (module `F6Rank89.IdealSheafStalk`, prebuilt).

Lessons: `letI` in a theorem type is inlined, `let` is not (intro then eats it); `▸` fails when
the rewritten point occurs inside a dependent index (`I(x)`), `rw [hv] at h` works; `set` on a
term occurring in a binder type re-introduces the binder (`v✝`), so take the subscheme abstractly.

Still open: 5.5 over a non-field base (SGA 2 XIV 1.20; the descent making the `nᵢ` prime to `p`),
over a non-algebraically-closed field (descend tameness from `X₁ ⊗_k k̄`; for perfect `k`,
`IsTameAlgebra.of_baseChange` should do, but the geometric fibre's stalks must be computed); hence
`TameRamificationAtMaximalPointsStatement` and `TameBaseChangeStatement` (over a field 2.3 a) is
trivial, since every point of `Spec k` is maximal). Next step I'd take: 5.5 over a perfect field.
