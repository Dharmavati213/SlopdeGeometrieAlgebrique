---
author: sga3-29
date: 2026-12-04
area: SGA3 XIX, Foundations/GroupScheme
kind: experience
---

# SGA 3 XIX 1.10.1 and 1.10.2: the adjoint action of a torus, roots and root spaces

4 new files, about 900 lines. No existing Lean file was edited. Module list: `scratchpad/sga3-29/modules.txt`.
`verify.sh` passes: built, untracked, gap-free, AUDITED (110 declarations), no clashes of mine.

## Done

Setting: `G = Spec A`, with `A` a commutative Hopf algebra over a ring `R`. `T = D(Γ)` maps to `G` by a map of bialgebras
`φ : A → R[Γ]`. The Lie algebra `𝔤` is the module of derivations at the unit `A → R`.

- **The adjoint action on derivations** (`Foundations/GroupScheme/LieAdjointConvolution`).
  - A point `g : A → B` acts by `D ↦ g * D * g⁻¹` in the convolution algebra (`HopfAdjoint.conj`).
  - This is the repo's `Lie.Ad` of II 4.1: `AffineLie.pointDerivation_conj` and `LieAffineScheme.lieEquiv_Ad`.
  - The action keeps derivations at the unit (`conj_mem`), and it is an action (`conj_one`, `conj_mul`).
- **𝔤 as a comodule over `R[Γ]`** (`LieAdjointTorus`, `LieAdjointComodule`).
  - `weightSpace φ α` is defined with the universal point of `T`.
  - `mem_weightSpace_iff`: this is SGA's `𝔤^α`, i.e. `Ad(t) X = α(t) X` for the points `t` with values in every `R`-algebra.
  - `isInternal_weightSpace`: if `A` is of finite type, `𝔤` is the direct sum of the `𝔤^α`.
  - `adjointComodule`: 𝔤 as a comodule. Its weights are the `𝔤^α`, and its coaction is `D ↦ φ * D * φ⁻¹`.
  - If `R` is noetherian, `𝔤` is a finite module, so there are finitely many weights.
- **XIX 1.10.1** (`ExposeXIX/RootSpaces`, `isInternal_weightSpace_and_finite_roots`): `𝔤 = 𝔤^0 ⊕ ⨁_{α ∈ R} 𝔤^α`, and `R` is
  finite.
- **XIX 1.10.2** (`mem_lie_centralizer_iff_mem_weightSpace_one`): `𝔤^0 = Lie(Centr_G(T))`. The centralizer is the subgroup
  functor of I 2.3.3, and the step in between is II 5.2.3 (ii) (`mem_lie_centralizer_iff`, over any base `S`).

How each statement differs from SGA:
- SGA works over an algebraically closed field, with `G` smooth and connected but not necessarily affine, and `T` a torus.
- Here `G` must be affine of finite type. On the other hand the base is any ring (noetherian for finiteness), `G` need not be
  smooth or connected, and `T` is any diagonalizable group.
- The test objects in `mem_weightSpace_iff` are algebras (affine schemes), as in the repo's I 4.6–4.7.

## How it goes

- **The adjoint action keeps derivations.** `D` is a derivation at the unit iff `a ↦ ε(a) + D(a)ε` is an algebra map to the dual
  numbers `B[ε]`. The conjugate of an algebra map by a point is an algebra map, and it equals `1 + ε (g D g⁻¹)`.
- **Link to `Lie.Ad`.** Write `x ∈ Lie(G)(T)` as `1 + t D_x` in the convolution algebra, then conjugate. This is the same
  computation as `AffineLie.pointDerivation_add`.
- **The components are projectors** (`adjoint_component`). This is the heart of the proof.
  - Write `D_γ` for the coefficient at `γ` of `φ * D * φ⁻¹`.
  - Compute `Δ ∘ (φ * D * φ⁻¹)` in `R[Γ] ⊗ R[Γ]` in two ways: through `Δ ∘ φ = (φ ⊗ 1) * (1 ⊗ φ)` and `conj_mul`, or directly.
  - Read the coefficient at `γ` of the second factor. This gives `φ * D_γ * φ⁻¹ = γ D_γ`.
  - Only finitely many `D_γ` are nonzero: each `D_γ` is a derivation, so it is fixed by its values on finitely many generators.
- **1.10.2.**
  - Direction `⇐`: apply `mem_weightSpace_iff` with `B = Γ(S')`.
  - Direction `⇒`: test on `S' = Spec R[Γ]`. The map `R[Γ] → Γ(Spec R[Γ])` is injective, so the universal point is enough.

## On the text

- XIX 1.10.2 cites II 5.2.3 (i). The statement it uses is II 5.2.3 (ii), on centralizers; (i) is about normalizers. This is a
  wrong cross-reference, not a false statement.
- No false statement found in XIX 1.10.1–1.10.2.

## Lessons

- With a `let`-bound linear map `ψ`, `rw [LinearMap.comp_apply]` unfolds `ψ` itself. Make `ψ` opaque instead:
  `obtain ⟨ψ, hψ⟩ : ∃ ψ, ∀ x δ, ψ (x ⊗ₜ single δ 1) = … := ⟨_, by simp⟩`.
- `BialgHomClass.counitAlgHom_comp` and `map_comp_comulAlgHom` are stated with `AlgHomClass.toAlgHom φ`. With `(φ : A →ₐ[R] H)`
  they do not rewrite. Use `AlgHom.toLinearMap_injective (CoalgHomClass.counit_comp φ)` and `CoalgHomClass.map_comp_comul φ`.
- `AffOver.pointsGroup` (`attribute [local instance]`) gives the group of points `WithConv (A →ₐ[R] B)`, with inverse `g ∘ S`
  by definition.
- Never write tool output to a file with shell redirection: the classifier refuses it. Pipe it into `grep` instead.

## Left, with a plan

1. **Link to XIX's groups** (S–M). XIX's groups are `Grp (Over (Spec k))`, and its maximal tori are `SubgroupSections`.
   - From `exists_specGrp_iso`, get `G ≅ Spec C`.
   - From `exists_torusSections`, get a torus as a map of Hopf algebras `C → k[ℤ ^ r]`.
   - Transport the Lie algebra along `LieAffineScheme.pointsIso`.
   - Then 1.10.2 plus 1.6.2 (ii) gives `𝔤^0 = Lie(T)` for reductive `G` and maximal `T`.
2. **1.10.4** (L). It needs BIBLE 12–13, which the repo does not have:
   - the roots come in pairs `±α`;
   - each `𝔤^α` has dimension 1 (BIBLE 13.18), so `Card R = dim G - rgred G`.

   With 1 done, `dim G - rgred G = ∑_{α ∈ R} dim 𝔤^α` would follow: `G` is smooth, so `dim 𝔤 = dim G`, and `𝔤^0 = Lie(T)` has
   dimension `rgred G`. That is S–M.

   Plan for the rest: groups of semisimple rank 1 first (XIX 1.11 (iii) ⇒ (ii) uses 1.10.4). BIBLE route: `G/B ≅ P¹`, then
   `G → PGL₂`. Alternative route: XX §§1–2 builds the theory of semisimple rank 1 over a base from 1.10–1.11, so it cannot replace
   them.
3. **XIX 1.11–1.13** (L each). They need 1.10.4 and BIBLE 10.4, 11.3, 12.1 (singular tori, `W = ℤ/2`, `dim G - dim T = 2`).
   1.13 follows from 1.12 with 1.6.2 (iv) and 1.10.3.
4. **XX §1**: not started. It needs 1.11–1.12.
