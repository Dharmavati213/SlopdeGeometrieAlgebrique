# SGA 1 Lean conventions

These rules apply to everything under `lean/SGA/SGA1/`. They deliberately
differ from the SGA 2 files: SGA 1 should read like mathlib.

## Layout

- One directory per exposé, `SGA/SGA1/Expose<Roman>/`, plus a barrel
  `SGA/SGA1/Expose<Roman>.lean` that imports every file of the exposé.
- Files are named by topic (`Smooth.lean`, `GaloisCategory.lean`), not by
  section number. The module docstring says which numbers of SGA 1 it covers.
- Namespace `SGA.SGA1.Expose<Roman>`.

## Statements

- Every declaration that corresponds to a numbered item of SGA 1 starts its
  docstring with the number: `/-- II.3.1: ... -/`. Parts are written
  `II.3.1 (ii)`; a direction is written `II.3.1, (i) ⇒ (ii)`.
- Names follow mathlib naming (`smooth_iff_flat_and_smooth_fibres`), never
  the SGA number and never words like *actual*, *genuine*, *original*.
- A statement must be the one in SGA 1, or say in its docstring exactly how
  it differs: extra hypotheses (noetherian, affine, separated, …), a special
  case, or one direction only. Do not give an SGA number to something weaker
  without saying so.
- Prefer mathlib's notions (`Smooth`, `Etale`, `Flat`, `Module.FaithfullyFlat`,
  `PreGaloisCategory`, `Functor.IsFibered`, …) over new definitions. Add a
  definition only when mathlib has none, and then prove it agrees with the
  expected notion when that is feasible.
- Do not restate mathlib theorems as new theorems with only a new name. If
  mathlib already proves an item, record it with a short `alias` or a
  one-line theorem whose docstring gives the SGA number. That is a legitimate
  entry and is how existing coverage is made visible.

## Proofs

- No `sorry`, `admit`, `axiom`, `native_decide`, or `implemented_by`.
  `lake env lean CheckSGA1Axioms.lean` from `lean/` must pass.
- When a result is out of reach (for example it needs the Grothendieck
  existence theorem, GAGA or étale cohomology that mathlib lacks), its precise
  statement may be recorded as a `Prop`-valued definition:

  ```lean
  /-- X.3.1 (statement only): ... -/
  def HomotopyExactSequenceStatement : Prop := ∀ ..., ...
  ```

  The name ends in `Statement`. It must be the faithful statement, not a
  vacuous one. Prove special cases or the formal part of the argument
  when possible, and use the statement as a hypothesis in theorems that
  deduce the consequences SGA draws from it.
- Keep proofs readable: short `have`s, no giant `simp only` dumps kept only
  because they happened to work, `set_option maxHeartbeats` only with a
  comment saying why.

## Missing prerequisites

If a numbered item needs something mathlib does not have, build that
prerequisite instead of stopping at a `Statement`:

- A small prerequisite used by one exposé goes in that exposé's directory,
  in its own file.
- A general theory used by several exposés (quasi-affine and quasi-projective
  morphisms, relative ampleness, formal schemes, torsors and non-abelian H¹,
  étale fundamental group of a scheme, …) goes in `lean/SGA/Foundations/`,
  barrel `SGA.Foundations`. These files are written as if for mathlib: mathlib
  namespaces (`AlgebraicGeometry`, `CategoryTheory`, …), mathlib naming, no SGA
  numbers in names, and a docstring citing the standard reference (EGA,
  Stacks Project tag).

A `Statement` is acceptable only while its prerequisite is being built;
once the prerequisite exists, prove it.

## Documentation

- Module docstrings are short: what SGA says, what is formalized, what is
  missing. Put coverage tables in `docs/formalization.md`, not in Lean files.

## SGA 2 VIII–XIV and SGA 4

The rules above (statements, names, `Statement` props, proofs, missing
prerequisites, documentation) apply unchanged to SGA 2 Exposés VIII–XIV and to
SGA 4. Only the layout and the étale vocabulary are specific.

### Layout

- SGA 2: `SGA/SGA2/Expose<Roman>/`, namespace `SGA.SGA2.Expose<Roman>`, barrel
  `SGA/SGA2/Expose<Roman>.lean`, audited by `CheckSGA2Axioms.lean`.
- SGA 4: `SGA/SGA4/Expose<Roman>/` (Vbis is `ExposeVbis`), namespace
  `SGA.SGA4.Expose<Roman>`, barrel `SGA/SGA4/Expose<Roman>.lean`, audited by
  `CheckSGA4Axioms.lean`. Docstrings use SGA 4 numbers: `/-- VIII.5.6: … -/`.
- SGA 4 files may import the Stacks Project library (`StacksFrontier.*`) and,
  in as few files as possible, Weil. Foundations used by several exposés (or by
  SGA 1/2 as well) go in `SGA/Foundations/`, not in an SGA 4 directory.

- SGA 2 Exposés XIII and XIV may import SGA 4 files. SGA 1, SGA 3, SGA 4 and
  `Foundations` must not import SGA 2 VIII–XIV, so there is no cycle.

### Étale cohomology (SGA 4 V–XIX, SGA 2 XIV)

- **Site.** mathlib's small étale site `X.Etale` with `X.smallEtaleTopology`.
  Stacks' bounded site `SmallEtale.topology B X hX` (constructible sheaves,
  ℓ-adic sheaves, Weil) is reached only through the dictionaries in
  `SGA/Foundations/Etale/` (`BoundedSite.lean`), never as the site of an SGA
  statement (a big étale site `B` may appear as a parameter when a Stacks
  construction such as a strict henselization or a Galois module needs one;
  `BigEtaleSite.containing X` provides one).
- **Abelian coefficients.** `Sheaf X.smallEtaleTopology AddCommGrpCat.{u + 1}`
  for `X : Scheme.{u}`; `AddCommGrpCat.{max (u + 1) v}` only where Stacks states
  it. SGA's 𝒰-small abelian sheaves are the sheaves with values in
  `AddCommGrpCat.{u}`, up to the universe lift `Scheme.etaleSheafAbULift`, which
  preserves cohomology (Stacks' `AlgebraicGeometry.smallEtaleSheafHUliftAddEquiv`)
  and higher direct images (`Scheme.etaleHigherDirectImageULiftIso`), see
  `SGA/Foundations/Etale/CoefficientUniverse.lean`. So statements at
  `AddCommGrpCat.{u + 1}` are faithful; the docstring need not repeat this. Do
  not build a parallel `AddCommGrpCat.{u}` theory.
- **Vocabulary** (`SGA/Foundations/Etale/AbelianSheaves.lean`, which has a
  table SGA ↔ Lean): cohomology is `Sheaf.H.{u + 1} F q`; direct and inverse
  image are `Scheme.etalePushforwardAb f` / `Scheme.etalePullbackAb f` (Stacks'
  `etaleAbelianDirectImage` / `etaleAbelianInverseImage` at `AddCommGrpCat.{u + 1}`);
  `R^q f_*` is `Scheme.etaleHigherDirectImage f q`; stalks are
  `Scheme.etaleStalkAb ξ` for `ξ : GeometricPoint X` (Stacks' geometric points
  have algebraically closed residue fields, like the repository's); derived
  functors on `D(X_ét)` are Stacks' `etaleAbelianDerivedDirectImage` etc., with
  `HasDerivedCategory.standard` as a *local* instance; Λ-coefficients are
  `Stacks.EtaleCohomology.EtaleModules Λ X`. Torsion is
  `Stacks.Torsion.torsionSheafProperty`.
- **Universe pins.** Many Stacks declarations are indexed by
  `AddCommGrpCat.{max (u + 1) v}`; pin them (`….{u, 0}`) and write
  `Sheaf.H.{u + 1}`, `Sheaf.functorH.{u + 1, u + 1}`: instance search fails with
  "stuck at solving universe constraint `u + 1 =?= max (u + 1) ?v`" otherwise.
  `AbelianSheaves.lean` registers high-priority `IsGrothendieckAbelian`/`HasExt`
  instances for the two universes; import it first.
- **Sheaves of sets, torsors, non-abelian H¹** stay in the repo's `Type u`
  setting (`SGA/Foundations/Etale/*`), compared with Stacks' `Type (u + 1)`
  through `Scheme.etaleSheafULift` and
  `Scheme.isIso_etaleBaseChangeMap_app_iff_ulift`.
- **Weil** results are stated for `Scheme.{0}`; say so in the docstring rather
  than generalising.
- A Stacks theorem that proves an SGA 4 item is recorded as a one-line theorem
  or `alias` whose docstring gives the SGA number, the Stacks tag and the fit
  (exact, more general, special case). Write Stacks names in full
  (`Stacks.EtaleCohomology.…`); inside `namespace AlgebraicGeometry` an
  unqualified name may resolve to a different Stacks declaration.

### Topos theory (SGA 4 I–VI)

- **Universes.** SGA's universe `𝒰` is a Lean universe level `w`: `𝒰`-sets are
  terms of `Type w`, a `𝒰`-category has `[Category.{w} C]`, `Ĉ` is
  `Cᵒᵖ ⥤ Type w`, and `𝒰 ⊂ 𝒱` is composition with `uliftFunctor`.
- **Topoi.** A topos is `CategoryTheory.IsGrothendieckTopos.{w} E` (equivalent
  to `Sheaf J (Type w)` on a small site, `SGA/Foundations/Topos/Basic.lean`).
  Until Giraud's theorem is proved, "let `E` be a topos" is stated as "let
  `(C, J)` be a small site, `E = Sheaf J (Type w)`".
- **Morphisms.** Morphisms of topoi are Stacks' `MorphismOfTopoi E F`, with
  the category structure of `SGA/Foundations/Topos/MorphismOfTopoi.lean`
  (arrows are transformations of direct images, as in SGA 4 IV 3.2). Morphisms
  of sites are Stacks' `Functor.IsMorphismOfSites` (small sites); its root
  `IsMorphismOfSites` appears only where a Stacks theorem uses it (IV 4.9.4).
- **Points.** Points of a topos are Stacks' `PointOfTopos` (not `ToposPoint`);
  points of a site (fibre functors) are mathlib's `GrothendieckTopology.Point`.
- **Ringed topoi** are Stacks' `AlgebraicGeometry.RingedTopos` and
  `AlgebraicGeometry.RingedToposHom` (commutative rings only).
- **Notation.** SGA's `u_s` (restriction along a continuous `u`) and `u^s` (its
  left adjoint) are mathlib's `Functor.sheafPushforwardContinuous` and
  `Functor.sheafPullback`; Stacks' docstrings swap the letters.
- **Instance search.** With Stacks imported, instance search for
  `HasColimitsOfSize (Sheaf J (Type w))` can time out; name the instance
  (`Sheaf.instHasColimitsOfSize`) and give `HasSheafify J (Type w)` as
  `inferInstanceAs (HasSheafify J (Type (max w w)))`.

## SGA 3

The rules on statements, names, `Statement` props, proofs, missing
prerequisites and documentation apply unchanged. The plan, with the reasons for
the choices below, is `notes/topics/sga3-plan.md` (§1.4).

### Layout

- `SGA/SGA3/Expose<N>/`, namespace `SGA.SGA3.Expose<N>`, barrel
  `SGA/SGA3/Expose<N>.lean`, audited by `CheckSGA3Axioms.lean`. The exposés
  with letters are `ExposeVIA`, `ExposeVIB`, `ExposeVIIA`, `ExposeVIIB`.
  Docstrings use SGA 3 numbers with the exposé: `/-- VI_A 2.6.5: … -/`,
  `/-- IV 4.3.9: … -/`.
- The shared group-scheme layer is `SGA/Foundations/GroupScheme/` (mathlib
  namespaces). SGA 3 files may import Stacks (`StacksFrontier.*`), never its
  `Quot/` or `KeelMori` modules, and never Weil. Foundations may not import
  SGA 1, so bridges to SGA 1 objects (`ExposeVIII.DescentDatum`,
  `ExposeV.IsQuotient`) live in the SGA 3 exposé that uses them.

### Group schemes and group functors

- **Group schemes** are mathlib group objects in `Over S`: write
  `(G : Over S) [GrpObj G]` in statements, bundled `Grp (Over S)` for categories
  and subgroups; commutative is `[IsCommMonObj G]`, homomorphisms are
  `IsMonHom`, base change is Stacks' `GroupScheme.baseChange f =
  (Over.pullback f).mapGrp`. Stacks also writes `GrpObj (Over.mk f)` and
  `GrpObj (X.asOver S)`; these are the same objects, and
  `Foundations/GroupScheme/Basic.lean` converts. Do not build on Stacks'
  `GroupSchemeOverPoints`.
- **Group functors** (SGA's Ĉ-groups) are `Cᵒᵖ ⥤ GrpCat.{w}`, with
  `C = Over S` for group functors over `S`; the functor of points of a group
  scheme is mathlib's `yonedaGrpObj G` (`yonedaGrp` is fully faithful with
  representable image). Subgroup, kernel, centralizer, normalizer, invariant and
  Hom functors are defined objectwise
  (`Foundations/GroupScheme/GroupFunctor.lean`, `GroupFunctorAction.lean`), not
  through an internal Hom.
- **Diagonalizable groups** `D_S(M)` are defined once, in
  `Foundations/GroupScheme/Diagonalizable.lean`, with their points
  `Hom(M, Γ(T, 𝒪_T)ˣ)`.
- **Sheaves and quotients.** fppf and fpqc sheaves are mathlib's
  `Scheme.fppfTopology.over S` / `fpqcTopology.over S` at `Type u`, as in SGA 1
  XI; nothing is sheafified. A quotient of a pair `d₀, d₁ : R ⇉ X` is a
  morphism `q : X ⟶ Q` with `IsFppfCoequalizer d₀ d₁ q`
  (`Foundations/GroupScheme/Quotient.lean`): `q` is an fppf covering and
  `R ≅ X ×_Q X`. For an action of `H` on `X`, write `IsFppfQuotient H q`.
  Existence theorems (V 4.1, VI_A 3.2) are stated as existence of such a `q`.
  Stacks' bounded fppf site and its algebraic-space quotients enter only through
  scheme-level fields of Stacks' results (`FiniteFlatQuotient`).
- **Groupoids** are Stacks' `Stacks.Groupoids.GroupoidScheme S`. `X₀` is `objects`, `X₁` is
  `arrows`, `d₀` is `target`, `d₁` is `source`. For a bare equivalence pair use
  `SGA.SGA3.ExposeV.exists_quotient_of_pair`.
