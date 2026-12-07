/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeX.Purity
import SGA.SGA1.ExposeX.RestrictionFullyFaithful
import StacksFrontier.AlgebraicGeometry.FundamentalGroup.PurityBranchLocus.ExtendFiniteEtale
import StacksFrontier.AlgebraicGeometry.FundamentalGroup.PurityBranchLocus.RegularPurity
import StacksFrontier.AlgebraicGeometry.FundamentalGroup.PurityLocalCase.CompleteIntersectionPurity
import StacksFrontier.AlgebraicGeometry.FundamentalGroup.PurityLocalCase.EssSurjFlatDescent
import StacksFrontier.AlgebraicGeometry.FundamentalGroup.PurityLocalCase.HypersurfacePurity
import StacksFrontier.AlgebraicGeometry.FundamentalGroup.PuncturedSpectrumSectionsDepthTwo
import StacksFrontier.AlgebraicGeometry.FundamentalGroup.RestrictionToClosedSubscheme
import SGA.Foundations.Cohomology.GeometricConnectedness
import SGA.SGA2.ExposeX.LefschetzCondition

/-!
# SGA 2, Exposé X, §3: pure pairs and pure local rings

SGA 2 X.3.1 calls a pair `(X, Z)`, `Z` closed in `X` with complement `U`, *pure* if for every open
`V` of `X` the restriction `Et(V) → Et(V ∩ U)` of étale coverings is an equivalence, and X.3.2
calls a noetherian local ring `A` pure if `(Spec A, {𝔪})` is. The purity theorem X.3.4 says that
regular local rings of dimension `≥ 2` (Zariski–Nagata) and complete intersections of dimension
`≥ 3` are pure.

The Stacks Project in Lean has the effectivity half only: `AlgebraicGeometry.HasPurity A` says
that `FÉt(Spec A) → FÉt(U)` is essentially surjective, `U` the punctured spectrum. When
`depth A ≥ 2` the restriction is fully faithful (`fullyFaithful_pullback_puncturedSpectrum`, a
form of Hartogs: `Γ(U, 𝒪) = A`), so the two notions agree (`isPure_iff_hasPurity`).

## Main results

* `IsPurePair`, `IsPure`: X.3.1, X.3.2; `isPure_iff`: `A` is pure iff restriction to the
  punctured spectrum is an equivalence.
* `isPure_iff_hasPurity`: for `depth A ≥ 2`, `IsPure A ↔ HasPurity A`.
* `isPure_of_isRegularLocalRing`: X.3.4 (i), from SGA 1 X.3.3.
* `isPure_of_isCompleteIntersectionRing`: X.3.4 (ii), from [Stacks, Tag 0BPD], for Stacks' notion
  of complete intersection and with `depth A ≥ 2` assumed.
* `essSurj_pullback_of_forall_isPure`: the effectivity half of X.3.3, "⇐" ([Stacks, Tag 0EY7]);
  `PurePairStatement` is X.3.3 itself; "⇒" is `isPure_stalk_of_isPurePair` and, for noetherian
  `X`, the equivalence is `isPurePair_iff_forall_isPure` (`SGA.SGA2.ExposeX.PurePairLocal`).
* `isPure_of_isPure_adicCompletion`: X.3.8.
* `essSurj_pullback_of_flat_of_surjective`: X.3.6, effectivity half, for `V = X`;
  `PureDescentStatement` is X.3.6 itself, proved as `pureDescentStatement` in
  `SGA.SGA2.ExposeX.PureDescent`.
* `connectedSpace_iff_of_bijective_appTop`, `surjective_map_of_isIso_appTop`: X.3.7 (the
  statement on `π₁` for `X` affine; the general case is `surjective_map_of_bijective` in
  `SGA.SGA2.ExposeX.PureDescent`).
* `HartogsStatement` (X.3.5), `PurityHypersurfaceStatement` (X.3.9): statements, with the special
  cases the Stacks Project proves (`isPure_of_isPure_quotient`, `isPure_quotient_of_isPure`).
  X.3.9 is proved as `purityHypersurfaceStatement` (`SGA.SGA2.ExposeX.PurityHypersurface`), X.3.5
  (ii) ⇔ (iii) as `forall_bijective_iff_forall_two_le_depth` (`SGA.SGA2.ExposeX.PureDescent`).
-/

universe u

open CategoryTheory Limits AlgebraicGeometry IsLocalRing

namespace SGA.SGA2.ExposeX

open SGA.SGA1.ExposeV

/-! ### Definitions -/

/-- SGA 2 X.3.1: a pair `(X, Z)`, `Z` a closed subset of `X` with complement `U`, is *pure* if for
every open `V` of `X` the inverse image functor `V' ↦ V' ×_V (V ∩ U)` from the étale coverings of
`V` to those of `V ∩ U` is an equivalence. -/
def IsPurePair (X : Scheme.{u}) (Z : TopologicalSpace.Closeds X) : Prop :=
  ∀ V : X.Opens, (FEt.pullback (X.homOfLE (inf_le_left : V ⊓ Z.compl ≤ V))).IsEquivalence

/-- The closed point of `Spec A`, as a closed subset. -/
def closedPointCloseds (A : Type u) [CommRing A] [IsLocalRing A] :
    TopologicalSpace.Closeds (Spec (.of A)) :=
  ⟨{closedPoint A}, isClosed_singleton_closedPoint A⟩

/-- SGA 2 X.3.2: a local ring `A` is *pure* if the pair `(Spec A, {𝔪})` is pure (SGA asks `A`
noetherian, which the definition does not need). -/
def IsPure (A : Type u) [CommRing A] [IsLocalRing A] : Prop :=
  IsPurePair (Spec (.of A)) (closedPointCloseds A)

section Opens

variable {X : Scheme.{u}}

/-- `X.homOfLE` between two equal opens is an isomorphism. -/
private lemma isIso_homOfLE {U V : X.Opens} (h : U ≤ V) (h' : V ≤ U) : IsIso (X.homOfLE h) :=
  ⟨⟨X.homOfLE h', by simp [Scheme.homOfLE_homOfLE], by simp [Scheme.homOfLE_homOfLE]⟩⟩

private lemma isEquivalence_pullback_homOfLE {U V : X.Opens} (h : U ≤ V) (h' : V ≤ U) :
    (FEt.pullback (X.homOfLE h)).IsEquivalence :=
  have := isIso_homOfLE h h'
  inferInstance

/-- Base change along `⊤ ⊓ U ⟶ ⊤` is, up to isomorphisms, base change along `U ⟶ X`. -/
private lemma isEquivalence_pullback_homOfLE_top_iff (U : X.Opens) :
    (FEt.pullback (X.homOfLE (inf_le_left : ⊤ ⊓ U ≤ ⊤))).IsEquivalence ↔
      (FEt.pullback U.ι).IsEquivalence := by
  have : IsIso (⊤ : X.Opens).ι := inferInstanceAs (IsIso X.topIso.hom)
  have := isEquivalence_pullback_homOfLE (X := X) (le_of_eq (top_inf_eq U).symm)
    (le_of_eq (top_inf_eq U))
  have := isEquivalence_pullback_homOfLE (X := X) (le_of_eq (top_inf_eq U))
    (le_of_eq (top_inf_eq U).symm)
  have hc : X.homOfLE (le_of_eq (top_inf_eq U).symm) ≫ (X.homOfLE inf_le_left ≫ (⊤ : X.Opens).ι) =
      U.ι := by
    rw [Scheme.homOfLE_ι, Scheme.homOfLE_ι]
  constructor
  · intro h
    have := FEt.isEquivalence_pullback_comp (X.homOfLE (inf_le_left : ⊤ ⊓ U ≤ ⊤))
      (⊤ : X.Opens).ι
    have := FEt.isEquivalence_pullback_comp (X.homOfLE (le_of_eq (top_inf_eq U).symm))
      (X.homOfLE inf_le_left ≫ (⊤ : X.Opens).ι)
    rw [hc] at this
    exact this
  · intro h
    have h1 : (FEt.pullback
        (X.homOfLE (inf_le_left : ⊤ ⊓ U ≤ ⊤) ≫ (⊤ : X.Opens).ι)).IsEquivalence := by
      rw [Scheme.homOfLE_ι, ← Scheme.homOfLE_ι X (le_of_eq (top_inf_eq U))]
      exact FEt.isEquivalence_pullback_comp _ _
    exact FEt.isEquivalence_pullback_of_comp _ (⊤ : X.Opens).ι

end Opens

variable (A : Type u) [CommRing A] [IsLocalRing A]

lemma closedPointCloseds_compl : (closedPointCloseds A).compl = Stacks.puncturedSpectrum A :=
  rfl

/-- A local ring `A` is pure (X.3.2) if and only if the inverse image functor from the étale
coverings of `Spec A` to those of the punctured spectrum is an equivalence: the only open of
`Spec A` containing the closed point is `Spec A`. -/
theorem isPure_iff :
    IsPure A ↔ (FEt.pullback (Stacks.puncturedSpectrum A).ι).IsEquivalence := by
  rw [← isEquivalence_pullback_homOfLE_top_iff]
  refine ⟨fun h ↦ h ⊤, fun h V ↦ ?_⟩
  by_cases hV : closedPoint A ∈ V
  · obtain rfl : V = ⊤ := (closedPoint_mem_iff V).1 hV
    exact h
  · have hle : V ≤ V ⊓ (closedPointCloseds A).compl := fun x hx ↦
      ⟨hx, fun hx' ↦ hV (by rw [Set.mem_singleton_iff.mp hx'] at hx; exact hx)⟩
    exact isEquivalence_pullback_homOfLE _ hle

/-! ### Full faithfulness from depth (Hartogs) -/

section FullyFaithful

/-- If `j : U ⟶ X` induces an isomorphism on global sections, composition with `j` is a bijection
from the morphisms `X ⟶ Z` onto the morphisms `U ⟶ Z`, for `Z` affine. -/
private lemma bijective_comp_of_isIso_appTop {U X Z : Scheme.{u}} (j : U ⟶ X) [IsIso j.appTop]
    [IsAffine Z] : Function.Bijective (fun s : X ⟶ Z ↦ j ≫ s) := by
  refine ⟨fun s s' hs ↦ ext_of_isAffine ?_, fun t ↦ ?_⟩
  · have hs' := congrArg Scheme.Hom.appTop hs
    simp only [Scheme.Hom.comp_appTop] at hs'
    exact (cancel_mono j.appTop).1 hs'
  · let φ : Γ(Z, ⊤) ⟶ Γ(X, ⊤) := t.appTop ≫ inv j.appTop
    let s : X ⟶ Z := (ΓSpec.adjunction.homEquiv X (.op Γ(Z, ⊤)) φ.op) ≫ Z.isoSpec.inv
    have hs : s.appTop = φ := by
      have h0 : Z.isoSpec.hom.appTop = (Scheme.ΓSpecIso Γ(Z, ⊤)).hom := Scheme.toSpecΓ_appTop Z
      have h1 : Z.isoSpec.inv.appTop ≫ (Scheme.ΓSpecIso Γ(Z, ⊤)).hom = 𝟙 _ := by
        rw [← h0, ← Scheme.Hom.comp_appTop, Iso.hom_inv_id]
        simp
      simp only [s, Scheme.Hom.comp_appTop, ΓSpec_adjunction_homEquiv_eq, ← Category.assoc, h1,
        Category.id_comp]
    refine ⟨s, ext_of_isAffine ?_⟩
    simp only [Scheme.Hom.comp_appTop, hs, φ, Category.assoc, IsIso.inv_hom_id,
      Category.comp_id]

/-- Restriction of étale coverings along `j : U ⟶ X`, `X` affine, is fully faithful when `j`
induces an isomorphism on global sections (the sections of an étale covering `W` of `X` over `X`
and over `U` are then the same, `W` being affine). -/
theorem fullyFaithful_pullback_of_isIso_appTop {U X : Scheme.{u}} (j : U ⟶ X) [IsAffine X]
    [IsIso j.appTop] : Nonempty (FEt.pullback j).FullyFaithful := by
  refine Stacks.FundamentalGroup.fullyFaithful_finiteEtaleBaseChange_of_bijective_restrictSection
    j fun W ↦ ?_
  have : IsFinite W.hom := W.prop.1
  have : IsAffine ((Functor.fromPUnit X).obj W.right) := ‹IsAffine X›
  have : IsAffine W.left := isAffine_of_isAffineHom W.hom
  have hb := bijective_comp_of_isIso_appTop (Z := W.left) j
  have hX := bijective_comp_of_isIso_appTop (Z := X) j
  refine ⟨fun s s' h ↦ Subtype.ext (hb.1 (congrArg Subtype.val h)), fun t ↦ ?_⟩
  obtain ⟨s, hs⟩ := hb.2 t.1
  have hs' : j ≫ s = t.1 := hs
  refine ⟨⟨s, hX.1 ?_⟩, Subtype.ext hs⟩
  change j ≫ s ≫ W.hom = j ≫ 𝟙 X
  rw [← Category.assoc, hs', t.2, Category.comp_id]

variable [IsNoetherianRing A]

/-- For a noetherian local ring `A` of depth `≥ 2`, restriction of étale coverings from `Spec A`
to the punctured spectrum is fully faithful (`Γ(U, 𝒪_U) = A`, SGA 2 III.3.4). -/
theorem fullyFaithful_pullback_puncturedSpectrum
    (hdepth : 2 ≤ Module.depth A (maximalIdeal A) A) :
    Nonempty (FEt.pullback (Stacks.puncturedSpectrum A).ι).FullyFaithful := by
  have hb := Stacks.LocalCohomology.bijective_appTop_of_punctured_of_depth_ge_two A
    (Stacks.puncturedSpectrum A).ι (by rw [Scheme.Opens.range_ι]; rfl) hdepth
  have : IsIso ((Scheme.ΓSpecIso (.of A)).inv ≫ (Stacks.puncturedSpectrum A).ι.appTop) :=
    (ConcreteCategory.isIso_iff_bijective _).2 hb
  have : IsIso (Stacks.puncturedSpectrum A).ι.appTop := IsIso.of_isIso_comp_left
    (Scheme.ΓSpecIso (.of A)).inv _
  exact fullyFaithful_pullback_of_isIso_appTop _

/-- For a noetherian local ring of depth `≥ 2`, being pure (X.3.2) is the effectivity condition
`AlgebraicGeometry.HasPurity` of the Stacks Project. -/
theorem isPure_iff_hasPurity (hdepth : 2 ≤ Module.depth A (maximalIdeal A) A) :
    IsPure A ↔ HasPurity A := by
  rw [isPure_iff]
  refine ⟨fun h ↦ inferInstanceAs (FEt.pullback _).EssSurj, fun h ↦ ?_⟩
  obtain ⟨F⟩ := fullyFaithful_pullback_puncturedSpectrum A hdepth
  have := F.full
  have := F.faithful
  have : (FEt.pullback (Stacks.puncturedSpectrum A).ι).EssSurj := h
  exact { }

/-- A pure local ring has the effectivity property `AlgebraicGeometry.HasPurity`. -/
theorem IsPure.hasPurity {A : Type u} [CommRing A] [IsLocalRing A] (h : IsPure A) :
    HasPurity A :=
  have := (isPure_iff A).1 h
  inferInstanceAs (FEt.pullback _).EssSurj

end FullyFaithful

/-! ### X.3.3: purity is local -/

/-- SGA 2 X.3.3 (SGA leaves it to the reader): for a locally noetherian scheme `X` and a closed
subset `Z`, the pair `(X, Z)` is pure if and only if the local ring `𝒪_{X,z}` is pure for every
`z ∈ Z`. "⇒" is proved as `isPure_stalk_of_isPurePair`, and both directions for noetherian `X` as
`isPurePair_iff_forall_isPure` (`SGA.SGA2.ExposeX.PurePairLocal`); "⇐" for `X` locally noetherian
but not noetherian is not formalized. -/
def PurePairStatement : Prop :=
  ∀ (X : Scheme.{u}) [IsLocallyNoetherian X] (Z : TopologicalSpace.Closeds X),
    IsPurePair X Z ↔ ∀ z ∈ Z, IsPure (X.presheaf.stalk z)

/-- X.3.3, "⇐", effectivity half ([Stacks, Tag 0EY7]): if `X` is noetherian, `U ⊆ X` open and
`𝒪_{X,x}` is pure at every `x ∉ U`, every étale covering of `U` extends to `X`. (The pair
version, with full faithfulness from `depth ≥ 2` on `X ∖ U`, is `isPurePair_of_forall_isPure` in
`SGA.SGA2.ExposeX.PureDescent`.) -/
theorem essSurj_pullback_of_forall_isPure {X : Scheme.{u}} [IsNoetherian X] (U : X.Opens)
    (h : ∀ x : X, x ∉ U → IsPure (X.presheaf.stalk x)) : (FEt.pullback U.ι).EssSurj :=
  essSurj_finiteEtaleBaseChange_of_hasPurity U.ι fun x hx ↦
    (h x (by simpa using hx)).hasPurity

/-! ### X.3.4: the purity theorem -/

/-- X.3.4 (i), purity theorem of Zariski–Nagata: a regular local ring of dimension `≥ 2` is pure
(SGA 1 X.3.3 for the punctured spectrum). -/
theorem isPure_of_isRegularLocalRing (A : Type u) [CommRing A] [IsRegularLocalRing A]
    (hdim : 2 ≤ ringKrullDim A) : IsPure A :=
  (isPure_iff A).2 (SGA.SGA1.ExposeX.isEquivalence_pullback_puncturedSpectrum (.of A) hdim)

/-- X.3.4 (ii): a noetherian local ring of dimension `≥ 3` which is a complete intersection is
pure ([Stacks, Tag 0BPD] for the effectivity, `fullyFaithful_pullback_puncturedSpectrum` for full
faithfulness).

Compared with SGA: "complete intersection" is the Stacks Project's notion
(`LocalCompleteIntersection.IsCompleteIntersectionRing`, Tag 09Q3: the completion is a regular
local ring modulo a regular sequence), which SGA's absolute complete intersections
`A ≅ B/(t₁, …, t_k)` satisfy (not formalized here); and `depth A ≥ 2` is assumed, which holds
because complete intersections are Cohen–Macaulay (not formalized here). -/
theorem isPure_of_isCompleteIntersectionRing [IsNoetherianRing A]
    (hA : LocalCompleteIntersection.IsCompleteIntersectionRing A) (hdim : 3 ≤ ringKrullDim A)
    (hdepth : 2 ≤ Module.depth A (maximalIdeal A) A) : IsPure A :=
  (isPure_iff_hasPurity A hdepth).2 (hasPurity_of_isCompleteIntersectionRing A hA hdim)

/-! ### X.3.5–X.3.8 -/

/-- SGA 2 X.3.5 (statement only): for a locally noetherian scheme `X`, an open `U` and
`Z = X ∖ U`, the following are equivalent:
(i) for every open `V`, restriction from the locally free coherent `𝒪_V`-modules to the locally
free coherent `𝒪_{V ∩ U}`-modules is fully faithful;
(ii) `𝒪_X → i_* 𝒪_U` is an isomorphism, i.e. `Γ(V, 𝒪_X) → Γ(V ∩ U, 𝒪_X)` is bijective for every
open `V`;
(iii) `depth 𝒪_{X,z} ≥ 2` for every `z ∈ Z`.
(ii) ⇔ (iii) is SGA 2 III.3.5, proved in the repository for SGA 2's own depth
(`SGA.SGA2.ExposeIII.structureStalkDepth_two_le_iff_restriction_bijective`) and, for Stacks'
depth, as `forall_bijective_iff_forall_two_le_depth` (`SGA.SGA2.ExposeX.PureDescent`). -/
def HartogsStatement : Prop :=
  ∀ (X : Scheme.{u}) [IsLocallyNoetherian X] (U : X.Opens), List.TFAE
    [∀ (V : X.Opens) (F G : V.toScheme.Modules),
        AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFree.{u, u, u} F →
        AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFree.{u, u, u} G →
        Function.Bijective (fun φ : F ⟶ G ↦
          (Scheme.Modules.pullback (X.homOfLE (inf_le_left : V ⊓ U ≤ V))).map φ),
      ∀ V : X.Opens, Function.Bijective
        (X.presheaf.map (homOfLE (inf_le_left : V ⊓ U ≤ V)).op),
      ∀ x : X, x ∉ U →
        2 ≤ Module.depth (X.presheaf.stalk x) (maximalIdeal (X.presheaf.stalk x))
          (X.presheaf.stalk x)]

/-- SGA 2 X.3.6 (proved as `pureDescentStatement` in `SGA.SGA2.ExposeX.PureDescent`), descent
of purity: let `X` be locally noetherian, `U` open with
complement `Z` such that `𝒪_X → i_* 𝒪_U` is an isomorphism, and `f : X₁ ⟶ X` faithfully flat and
quasi-compact. If `(X₁, f⁻¹(Z))` is pure, so is `(X, Z)`. -/
def PureDescentStatement : Prop :=
  ∀ ⦃X X₁ : Scheme.{u}⦄ [IsLocallyNoetherian X] [IsLocallyNoetherian X₁] (f : X₁ ⟶ X) [Flat f]
    [Surjective f] [QuasiCompact f] (Z : TopologicalSpace.Closeds X),
    (∀ V : X.Opens, Function.Bijective
      (X.presheaf.map (homOfLE (inf_le_left : V ⊓ Z.compl ≤ V)).op)) →
    IsPurePair X₁ ⟨f.base ⁻¹' Z, Z.isClosed.preimage f.base.hom.continuous⟩ → IsPurePair X Z

/-- X.3.6, effectivity half, for `V = X` (the flat descent step of the Stacks Project in Lean,
`Stacks.FundamentalGroup.essSurj_finiteEtaleBaseChange_of_flat_of_surjective`): with
`depth 𝒪_{X,x} ≥ 2` off `U` (condition (iii) of X.3.5 in place of SGA's (ii)) and
`f : X₁ ⟶ X` flat, surjective and quasi-compact, if every étale covering of `f⁻¹(U)` extends to
`X₁`, every étale covering of `U` extends to `X`. -/
theorem essSurj_pullback_of_flat_of_surjective {X X₁ : Scheme.{u}} [IsLocallyNoetherian X]
    [IsLocallyNoetherian X₁] (f : X₁ ⟶ X) [Flat f] [Surjective f] [QuasiCompact f]
    (U : X.Opens) (hdepth : ∀ x : X, x ∉ U →
      2 ≤ Module.depth (X.presheaf.stalk x) (maximalIdeal (X.presheaf.stalk x))
        (X.presheaf.stalk x))
    (h : (FEt.pullback (f ⁻¹ᵁ U).ι).EssSurj) : (FEt.pullback U.ι).EssSurj :=
  Stacks.FundamentalGroup.essSurj_finiteEtaleBaseChange_of_flat_of_surjective U.ι f
    (f ⁻¹ᵁ U).ι (f ∣_ U) (isPullback_morphismRestrict f U).flip
    (fun x hx ↦ hdepth x (by simpa using hx)) h

/-- X.3.7, connectedness: if `𝒪_X → i_* 𝒪_U` is an isomorphism on global sections, `X` is connected
if and only if `U` is (both are connected exactly when their common ring of global functions has
no non-trivial idempotents). -/
theorem connectedSpace_iff_of_bijective_appTop {X : Scheme.{u}} (U : X.Opens)
    (h : Function.Bijective (X.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op)) :
    ConnectedSpace X ↔ ConnectedSpace U := by
  let e : Γ(X, ⊤) ≃+* Γ(X, U) := RingEquiv.ofBijective _ h
  let e' : Γ(X, ⊤) ≃+* Γ(U.toScheme, ⊤) := e.trans U.topIso.commRingCatIsoToRingEquiv.symm
  have hne : Nonempty X ↔ Nonempty U := by
    refine ⟨fun hX ↦ ?_, fun ⟨x⟩ ↦ ⟨x.1⟩⟩
    by_contra hU
    rw [not_nonempty_iff] at hU
    have : Subsingleton Γ(U.toScheme, ⊤) := inferInstance
    have h01 : (0 : Γ(X, ⊤)) = 1 := e'.injective (Subsingleton.elim _ _)
    obtain ⟨x⟩ := hX
    have := congrArg (X.presheaf.germ ⊤ x trivial) h01
    simp at this
  constructor
  · intro hX
    have := (hne.1 hX.toNonempty)
    exact CohomologyAux.connectedSpace_of_trivialIdempotents U
      ((CohomologyAux.trivialIdempotents_of_connectedSpace X).of_ringEquiv e')
  · intro hU
    have := (hne.2 hU.toNonempty)
    exact CohomologyAux.connectedSpace_of_trivialIdempotents X
      ((CohomologyAux.trivialIdempotents_of_connectedSpace U).of_ringEquiv e'.symm)

/-- X.3.7, for `X` affine: if `𝒪_X → i_* 𝒪_U` is an isomorphism on global sections, `X` is
connected if and only if `U` is, and then `π₁(U, u) → π₁(X, u)` is surjective for every geometric
point `u` of `U`.

Compared with SGA: SGA's hypothesis is on every open of `X`; for `X` affine only global sections
are used. -/
theorem surjective_map_of_isIso_appTop {X : Scheme.{u}} [IsAffine X] (U : X.Opens)
    [IsIso U.ι.appTop] [ConnectedSpace U] (Ω : Type u) [Field Ω] [IsSepClosed Ω]
    (y : Spec (.of Ω) ⟶ U) :
    ConnectedSpace X ∧ Function.Surjective (etaleFundamentalGroup.map Ω U.ι y) := by
  obtain ⟨F⟩ := fullyFaithful_pullback_of_isIso_appTop U.ι
  have := F.full
  have hX : ConnectedSpace X := connectedSpace_of_full_pullback U.ι
  exact ⟨hX, SGA.SGA1.ExposeX.surjective_map_of_full _ Ω y⟩

/-- X.3.8: let `A` be a noetherian local ring of depth `≥ 2`. If the completion `Â` is pure, so is
`A` (effectivity descends along `A → Â`, [Stacks, Tag 0BLL]; full faithfulness from depth). -/
theorem isPure_of_isPure_adicCompletion [IsNoetherianRing A]
    (hdepth : 2 ≤ Module.depth A (maximalIdeal A) A)
    (h : IsPure (AdicCompletion (maximalIdeal A) A)) : IsPure A :=
  (isPure_iff_hasPurity A hdepth).2 (hasPurity_of_hasPurity_adicCompletion A h.hasPurity)

/-! ### X.3.9: the key lemma -/

/-- SGA 2 X.3.9 (proved as `purityHypersurfaceStatement` in
`SGA.SGA2.ExposeX.PurityHypersurface`). Let `A` be a noetherian local ring, quotient of a regular
local ring, and `t ∈ 𝔪` an `A`-regular element such that `A` is `t`-adically complete; set
`B = A/tA`.
(i) If `depth A_𝔭 ≥ 2` for every prime `𝔭` with `dim A/𝔭 = 1`, then `B` pure implies `A` pure.
(ii) If moreover `A_𝔭` is pure when `t ∉ 𝔭` and `depth A_𝔭 ≥ 3` when `t ∈ 𝔭` (for `dim A/𝔭 = 1`),
then `A` pure implies `B` pure.
The pair `(A, t)` is a `LocalLefschetzSituation` ([Stacks, Tag 0BLF]), `B` its `quotientRing`. -/
def PurityHypersurfaceStatement : Prop :=
  ∀ S : LocalLefschetzSituation.{u},
    (∃ (R : Type u) (_ : CommRing R) (_ : IsRegularLocalRing R) (f : R →+* S.A),
      Function.Surjective f) →
    IsSMulRegular S.A S.f → IsAdicComplete S.principalIdeal S.A →
    (∀ 𝔭 : Ideal S.A, ∀ _ : 𝔭.IsPrime, ringKrullDim (S.A ⧸ 𝔭) = 1 →
      2 ≤ Module.depth (Localization.AtPrime 𝔭) (maximalIdeal (Localization.AtPrime 𝔭))
        (Localization.AtPrime 𝔭)) →
    (IsPure S.quotientRing → IsPure S.A) ∧
      ((∀ 𝔭 : Ideal S.A, ∀ _ : 𝔭.IsPrime, ringKrullDim (S.A ⧸ 𝔭) = 1 →
          (S.f ∉ 𝔭 → IsPure (Localization.AtPrime 𝔭)) ∧
          (S.f ∈ 𝔭 → 3 ≤ Module.depth (Localization.AtPrime 𝔭)
            (maximalIdeal (Localization.AtPrime 𝔭)) (Localization.AtPrime 𝔭))) →
        IsPure S.A → IsPure S.quotientRing)

/-- X.3.9 (i), under a different depth hypothesis
(`LocalLefschetzSituation.hasPurity_of_hasPurity_quotientRing`, from [Stacks, Tag 0BLM]): if `A` is
noetherian local, `t ∈ 𝔪`, `A` is `t`-adically complete and `depth A ≥ 3`, then `A/tA` pure
implies `A` pure.

Compared with SGA: SGA asks `t` regular, `A` a quotient of a regular local ring and
`depth A_𝔭 ≥ 2` at the primes with `dim A/𝔭 = 1`; here `depth A ≥ 3` is asked instead. -/
theorem isPure_of_isPure_quotient (S : LocalLefschetzSituation.{u})
    (hcomplete : IsAdicComplete S.principalIdeal S.A)
    (hdepth : 3 ≤ Module.depth S.A (maximalIdeal S.A) S.A) (h : IsPure S.quotientRing) :
    IsPure S.A :=
  (isPure_iff_hasPurity S.A (le_trans (by norm_num) hdepth)).2
    (LocalLefschetzSituation.hasPurity_of_hasPurity_quotientRing S hcomplete hdepth h.hasPurity)

/-- X.3.9 (ii), effectivity half ([Stacks, Tag 0BPC]): if `A` is noetherian local, `t ∈ 𝔪` a
non-zero-divisor, `A` `t`-adically complete, `H¹_𝔪(A/tA)` and `H²_𝔪(A/tA)` finite, `A_𝔭` pure at
the maximal ideals of `A_t` (the primes with `dim A/𝔭 = 1`, `t ∉ 𝔭`), and `A` pure, then every
étale covering of the punctured spectrum of `A/tA` extends (`HasPurity (A/tA)`).

Compared with SGA: SGA's `depth A_𝔭 ≥ 3` at the primes `𝔭 ∋ t` with `dim A/𝔭 = 1` gives the
finiteness of `H^{1,2}_𝔪(A/tA)` by VIII.2.3 (not formalized here); full faithfulness for `A/tA`
needs `depth A/tA ≥ 2` (then `isPure_iff_hasPurity` applies). -/
theorem hasPurity_quotient_of_isPure (S : LocalLefschetzSituation.{u})
    (hcomplete : IsAdicComplete S.principalIdeal S.A) (hnzd : S.f ∈ nonZeroDivisors S.A)
    (hH1 : Module.Finite S.A (Stacks.LocalCohomology.localCohomologyModule S.A
      (maximalIdeal S.A) (maximalIdeal S.A).fg_of_isNoetherianRing
      (ModuleCat.of S.A S.quotientRing) 1))
    (hH2 : Module.Finite S.A (Stacks.LocalCohomology.localCohomologyModule S.A
      (maximalIdeal S.A) (maximalIdeal S.A).fg_of_isNoetherianRing
      (ModuleCat.of S.A S.quotientRing) 2))
    (haway : ∀ (𝔭 : Ideal (Localization.Away S.f)) [𝔭.IsMaximal],
      IsPure (Localization.AtPrime 𝔭))
    (h : IsPure S.A) : HasPurity S.quotientRing :=
  LocalLefschetzSituation.hasPurity_quotientRing_of_isAdicComplete S hcomplete hnzd hH1 hH2
    (fun 𝔭 _ ↦ (haway 𝔭).hasPurity) h.hasPurity

end SGA.SGA2.ExposeX
