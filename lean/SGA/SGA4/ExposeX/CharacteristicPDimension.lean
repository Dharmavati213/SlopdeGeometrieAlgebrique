/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA4.ExposeIX.TopDegreeReduction
import SGA.SGA4.ExposeX.CodimensionBound
import SGA.SGA4.ExposeX.StrictLocalizationOfClosure
import SGA.SGA4.ExposeX.CharacteristicPFields
import SGA.SGA4.ExposeX.TorsionSheavesDefinition
import SGA.SGA4.ExposeXVIII.EtaleLowerShriek
import StacksFrontier.AlgebraicGeometry.Morphisms.Normalization.TotalFractionRing
import StacksFrontier.AlgebraicGeometry.Properties.Dimension
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.CohomologicalDimension.Gabber.PuncturedStalkBaseChange
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.CohomologicalDimension.TorsionVanishingBoundTransport
import StacksFrontier.AlgebraicGeometry.FiniteFactorization.Basic
import StacksFrontier.AlgebraicGeometry.Descent.EtaleLocal.Fiber
import StacksFrontier.AlgebraicGeometry.Divisors.ClosedSubschemeDimensionDrop
import StacksFrontier.Topology.Dimension.NowhereDense
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.TorsionSheavesCurves.LocallyConstantAssembly
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.ClosedPointDirectSumCohomology
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.CompactSupportSmoothModel
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.SelfMapCohomologyExt
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.ConstantSheafForgetAbelian
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.ExtensionByZero.ModuleOpenClosedTriangle
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.ExtensionByZero.ModuleRestrictionInverseImage
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.ArtinSchreierSequence.ConstantCoefficientVanishingUnconditional
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.ArtinSchreierSequence.TopDegreeVanishingUnconditional
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.CompactlySupportedCohomologyZeroComparison
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.CohomologicalDimension.SeparatedFiniteType

/-!
# SGA 4, Exposé X, 5.1 and 5.2: the `p`-cohomological dimension in characteristic `p`

Let `X` be a scheme of characteristic `p` (that is, `p = 0` on `X`).

* X.5.1, with `dim X` for SGA's `cdqc X`: `cd_p X ≤ dim X + 1` for `X` noetherian of finite dimension
  (`etaleCohomologicalDimensionAt_le_add_one`).
* X.5.2, first part, as in SGA: `cd_p X ≤ dim X + 1` for `X` of finite type over a field (`etaleCohomologicalDimensionAt_le_add_one_of_field`).
* X.5.2, second part: `cd_p X ≤ dim X` for `X` separated and of finite type over an algebraically closed field
  (`etaleCohomologicalDimensionAt_le_of_isAlgClosed`). SGA: separably closed; "separated" is SGA's footnote.

## How the proof goes

It is not SGA's proof. SGA uses IX.5.5 and the Artin–Schreier sequence `0 → j_!(ℤ/p) → J → J → 0` for an ideal sheaf `J`. That
sequence is not in the libraries; Stacks has the Artin–Schreier sequence only for `𝒪_X` (0A3K, 0A3N).

1. A rough bound: `cd_p X ≤ 2 dim X + 1`, from X.4.2 (`etaleCohomologicalDimensionAt_le_two_mul_add_one`).
2. Go down one degree at a time. In the top degree `N`, IX.5.5 holds for `H^N` (`ExposeIX.TopDegreeReduction`): it is enough to show
   `H^N(X, u_!(ℤ/p)) = 0` for `u : U → X` étale, `U` affine.
3. By Zariski's main theorem, `u_! = g_* j_!` with `g : Y → X` finite and `j : U → Y` open with dense image
   (`subsingleton_sheafH_shriekZMod_of_finite`). So `H^N(X, u_!(ℤ/p)) = H^N(Y, j_!(ℤ/p))`.
4. The sequence `0 → j_!(ℤ/p) → ℤ/p → i_*(ℤ/p) → 0` on `Y`, with `i : Z → Y` the complement. Stacks 0A3K (or 0A3N) bounds the
   cohomology of `ℤ/p` on `Y` and on `Z`, and `dim Z < dim Y` because `U` is dense.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry Stacks.EtaleCohomology SGA.SGA4.ExposeIX

namespace SGA.SGA4.ExposeX

attribute [local instance] ExposeIX.additive_etaleModuleUnderlyingAbelian

variable (p : ℕ) [Fact p.Prime]

/-- The constant sheaf of `ℤ`-modules `ℤ/p`, seen as an abelian sheaf, is the constant sheaf `ℤ/p`. -/
noncomputable def underlyingConstantZModIso (Y : Scheme.{u}) :
    (etaleModuleUnderlyingAbelian Y ℤ).obj (constantZModModule p Y) ≅ Stacks.ArtinSchreier.etaleConstantZMod Y p :=
  (Stacks.ModuleCatLift.constantSheafForget₂Iso.{u + 1} ℤ Y.smallEtaleTopology).app (ModuleCat.of ℤ (ULift.{u + 1} (ZMod p)))

/-- The abelian sheaf under a direct image is the direct image of the abelian sheaf under it. -/
noncomputable def underlyingDirectImageIso {Y X : Scheme.{u}} (g : Y ⟶ X) (M : EtaleModules.{u, 0} ℤ Y) :
    (etaleModuleUnderlyingAbelian X ℤ).obj ((etaleModuleDirectImage.{u, 0} ℤ g).obj M) ≅
      (smallEtalePushforwardAb g).obj ((etaleModuleUnderlyingAbelian Y ℤ).obj M) :=
  Iso.refl _

/-- A small lemma on dimensions: `a + 1 ≤ d` gives `a ≤ d - 1`. -/
theorem le_natCast_sub_one_of_add_one_le {a : WithBot ℕ∞} {d : ℕ} (h : a + 1 ≤ d) : a ≤ ((d - 1 : ℕ) : WithBot ℕ∞) := by
  induction a using WithBot.recBotCoe with
  | bot => exact bot_le
  | coe e =>
    have h₁ : ((e + 1 : ℕ∞) : WithBot ℕ∞) ≤ ((d : ℕ∞) : WithBot ℕ∞) := by simpa using h
    have h₂ : e + 1 ≤ (d : ℕ∞) := WithBot.coe_le_coe.mp h₁
    induction e using ENat.recTopCoe with
    | top => simp at h₂
    | coe m =>
      have h₃ : m + 1 ≤ d := by exact_mod_cast h₂
      show ((m : ℕ∞) : WithBot ℕ∞) ≤ (((d - 1 : ℕ) : ℕ∞) : WithBot ℕ∞)
      exact WithBot.coe_le_coe.mpr (by exact_mod_cast (by omega : m ≤ d - 1))

/-- A scheme finite over a noetherian scheme is noetherian. -/
theorem isNoetherian_of_isFinite {Y X : Scheme.{u}} (g : Y ⟶ X) [IsFinite g] [IsNoetherian X] : IsNoetherian Y := by
  have : LocallyOfFiniteType g := ((IsFinite.iff_isIntegralHom_and_locallyOfFiniteType g).mp ‹_›).2
  have : IsLocallyNoetherian X := IsNoetherian.toIsLocallyNoetherian
  have : IsLocallyNoetherian Y := LocallyOfFiniteType.isLocallyNoetherian g
  have : CompactSpace Y := QuasiCompact.compactSpace_of_compactSpace g
  exact {}

omit [Fact p.Prime] in
/-- `p = 0` on `Y` if `p = 0` on `X` and `Y` maps to `X`. -/
theorem natCast_eq_zero_of_hom {Y X : Scheme.{u}} (g : Y ⟶ X) (hp : (p : Γ(X, ⊤)) = 0) : (p : Γ(Y, ⊤)) = 0 := by
  rw [← map_natCast g.appTop.hom, hp, map_zero]

omit [Fact p.Prime] in
/-- A scheme of finite type over a field `k` of characteristic `p` is noetherian, and `p = 0` on it. -/
theorem isNoetherian_and_natCast_eq_zero (k : Type u) [Field k] [CharP k p] {X : Scheme.{u}} (f : X ⟶ Spec (.of k))
    [LocallyOfFiniteType f] [CompactSpace X] : IsNoetherian X ∧ (p : Γ(X, ⊤)) = 0 := by
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  refine ⟨{}, ?_⟩
  rw [← map_natCast ((Scheme.ΓSpecIso (.of k)).inv ≫ f.appTop).hom p, CharP.cast_eq_zero, map_zero]

/-- The complement of the image of an open immersion `j`, with its reduced structure. -/
noncomputable abbrev openComplement {Y U : Scheme.{u}} (j : U ⟶ Y) [IsOpenImmersion j] : Scheme.{u} :=
  (Scheme.IdealSheafData.vanishingIdeal (openImmersionReducedComplementCloseds j)).subscheme

/-- Let `j : U → Y` be an open immersion, and `Z` its complement. If `H^N(Y, ℤ/p) = 0` and `H^{N-1}(Z, ℤ/p) = 0`, then
`H^N(Y, j_!(ℤ/p)) = 0`. Proof: the exact sequence `0 → j_!(ℤ/p) → ℤ/p → i_*(ℤ/p) → 0`, where `i : Z → Y` (Stacks 095L). -/
theorem subsingleton_sheafH_extensionByZero_of_complement {Y U : Scheme.{u}} (j : U ⟶ Y) [IsOpenImmersion j] {N : ℕ}
    (hN : 1 ≤ N) (hY : Subsingleton (Sheaf.H.{u + 1} (Stacks.ArtinSchreier.etaleConstantZMod Y p) N))
    (hZ : Subsingleton (Sheaf.H.{u + 1} (Stacks.ArtinSchreier.etaleConstantZMod (openComplement j) p) (N - 1))) :
    Subsingleton (Sheaf.H.{u + 1} ((etaleModuleUnderlyingAbelian Y ℤ).obj
      ((etaleModuleExtensionByZero.{u, 0} ℤ j).obj (constantZModModule p U))) N) := by
  let E := etaleModuleUnderlyingAbelian Y ℤ
  let i := openImmersionReducedComplementι j
  have hij : Set.range j.base = (Set.range i.base)ᶜ := by
    rw [range_openImmersionReducedComplementι, compl_compl]
  let L := constantZModModule p Y
  obtain ⟨h0, hS⟩ := shortExact_etaleModuleExtensionByZero_directImage ℤ i j hij L
  have hT := hS.map_of_exact E
  have h₂ : Subsingleton (Sheaf.H.{u + 1} (E.obj L) N) := subsingleton_sheafH_of_iso (underlyingConstantZModIso p Y) N hY
  have h₃ : Subsingleton (Sheaf.H.{u + 1} (E.obj ((etaleModuleDirectImage.{u, 0} ℤ i).obj
      ((etaleModuleInverseImage.{u, 0} ℤ i).obj L))) (N - 1)) := by
    let EZ := etaleModuleUnderlyingAbelian (openComplement j) ℤ
    have hZ0 : Subsingleton (Sheaf.H.{u + 1} (EZ.obj ((etaleModuleInverseImage.{u, 0} ℤ i).obj L)) (N - 1)) :=
      subsingleton_sheafH_of_iso
        (EZ.mapIso ((etaleModuleInverseImageConstantIso ℤ i).app _) ≪≫ underlyingConstantZModIso p (openComplement j)) (N - 1) hZ
    exact @Equiv.subsingleton _ _
      (sheafHSmallEtalePushforwardAddEquiv i (EZ.obj ((etaleModuleInverseImage.{u, 0} ℤ i).obj L)) (N - 1)).symm.toEquiv hZ0
  have h₁ := Stacks.ArtinSchreier.subsingleton_sheafH_X₁_of_shortExact hT (N - 1) N (by omega) h₃ h₂
  let eU : constantZModModule p U ≅ (etaleModuleRestriction.{u, 0} ℤ j).obj L :=
    ((etaleModuleInverseImageConstantIso ℤ j).app _).symm ≪≫ (etaleModuleInverseImageRestrictionIso ℤ j).app L
  exact subsingleton_sheafH_of_iso (E.mapIso ((etaleModuleExtensionByZero.{u, 0} ℤ j).mapIso eU)) N h₁

/-- If `j : U → Y` is an open immersion with dense image and `Y` is a noetherian space, then the complement `Z` has smaller dimension:
`dim Z + 1 ≤ dim Y`, because `Z` has empty interior. -/
theorem topologicalKrullDim_openComplement_add_one_le {Y U : Scheme.{u}} [TopologicalSpace.NoetherianSpace Y] (j : U ⟶ Y)
    [IsOpenImmersion j]
    (hj : DenseRange j.base) : topologicalKrullDim (openComplement j) + 1 ≤ topologicalKrullDim Y := by
  rw [Stacks.Divisors.topologicalKrullDim_eq_range_of_isClosedImmersion (openImmersionReducedComplementι j)]
  have hcl : IsClosed (Set.range (openImmersionReducedComplementι j).base) := by
    rw [range_openImmersionReducedComplementι]
    exact j.isOpenEmbedding.isOpen_range.isClosed_compl
  refine IsNowhereDense.topologicalKrullDim_add_one_le ?_ hcl
  rw [IsNowhereDense, hcl.closure_eq, range_openImmersionReducedComplementι, interior_compl, hj.closure_range,
    Set.compl_univ]

/-- On the empty scheme, `H^q(ℤ/p) = 0`. -/
theorem subsingleton_sheafH_constantZMod_of_isEmpty (Z : Scheme.{u}) [IsEmpty Z] (q : ℕ) :
    Subsingleton (Sheaf.H.{u + 1} (Stacks.ArtinSchreier.etaleConstantZMod Z p) q) :=
  subsingleton_sheafH_of_iso (underlyingConstantZModIso p Z).symm q
    (Sheaf.subsingleton_H_of_isZero ((etaleModuleUnderlyingAbelian Z ℤ).map_isZero (isZero_etaleModules_of_isEmpty ℤ Z _)) _)

/-- The key computation of X.5.1. Let `Y` be noetherian with `p = 0` on `Y` and `dim Y ≤ d`, and let `j : U → Y` be an open immersion
with dense image. Then `H^N(Y, j_!(ℤ/p)) = 0` for `N ≥ d + 2`. Proof: Stacks 0A3K on `Y` and on the complement `Z`, which has
`dim Z < dim Y`. -/
theorem subsingleton_sheafH_extensionByZero_of_denseRange {Y U : Scheme.{u}} [IsNoetherian Y] (hp : (p : Γ(Y, ⊤)) = 0)
    (j : U ⟶ Y) [IsOpenImmersion j] (hj : DenseRange j.base) {d : ℕ} (hd : topologicalKrullDim Y ≤ d) {N : ℕ} (hN : d + 2 ≤ N) :
    Subsingleton (Sheaf.H.{u + 1} ((etaleModuleUnderlyingAbelian Y ℤ).obj
      ((etaleModuleExtensionByZero.{u, 0} ℤ j).obj (constantZModModule p U))) N) := by
  have : IsLocallyNoetherian Y := IsNoetherian.toIsLocallyNoetherian
  have : QuasiSeparatedSpace Y := IsLocallyNoetherian.quasiSeparatedSpace
  have hZ := topologicalKrullDim_openComplement_add_one_le j hj
  have : IsNoetherian (openComplement j) := isNoetherian_of_isFinite (openImmersionReducedComplementι j)
  have : IsLocallyNoetherian (openComplement j) := IsNoetherian.toIsLocallyNoetherian
  have : QuasiSeparatedSpace (openComplement j) := IsLocallyNoetherian.quasiSeparatedSpace
  refine subsingleton_sheafH_extensionByZero_of_complement p j (by omega)
    (Stacks.ArtinSchreier.subsingleton_etaleH_constantZMod_of_topologicalKrullDim_le_unconditional p Y hp d hd N hN) ?_
  rcases Nat.eq_zero_or_pos d with rfl | hdpos
  · have : IsEmpty (openComplement j) := isEmpty_of_topologicalKrullDim_add_one_le_zero (by simpa using hZ.trans hd)
    exact subsingleton_sheafH_constantZMod_of_isEmpty p _ _
  · exact Stacks.ArtinSchreier.subsingleton_etaleH_constantZMod_of_topologicalKrullDim_le_unconditional p _
      (natCast_eq_zero_of_hom p (openImmersionReducedComplementι j) hp) (d - 1)
      (le_natCast_sub_one_of_add_one_le (hZ.trans hd)) (N - 1) (by omega)

/-- The key computation of X.5.2, second part. Let `Y` be separated and of finite type over an algebraically closed field `k` of
characteristic `p`, with `dim Y ≤ d`, and let `j : U → Y` be an open immersion with dense image. Then `H^N(Y, j_!(ℤ/p)) = 0` for
`N ≥ d + 1`. Proof: Stacks 0A3N on `Y` and on the complement `Z`, which has `dim Z < dim Y`. -/
theorem subsingleton_sheafH_extensionByZero_of_isAlgClosed (k : Type u) [Field k] [IsAlgClosed k] [CharP k p]
    {Y U : Scheme.{u}} (f : Y ⟶ Spec (.of k)) [LocallyOfFiniteType f] [IsSeparated f] [CompactSpace Y]
    (j : U ⟶ Y) [IsOpenImmersion j] (hj : DenseRange j.base) {d : ℕ} (hd : topologicalKrullDim Y ≤ d) {N : ℕ}
    (hN : d + 1 ≤ N) :
    Subsingleton (Sheaf.H.{u + 1} ((etaleModuleUnderlyingAbelian Y ℤ).obj
      ((etaleModuleExtensionByZero.{u, 0} ℤ j).obj (constantZModModule p U))) N) := by
  obtain ⟨hY, -⟩ := isNoetherian_and_natCast_eq_zero p k f
  have hp0 : 0 < p := (Fact.out : p.Prime).pos
  have hZ := topologicalKrullDim_openComplement_add_one_le j hj
  have : IsNoetherian (openComplement j) := isNoetherian_of_isFinite (openImmersionReducedComplementι j)
  refine subsingleton_sheafH_extensionByZero_of_complement p j (by omega)
    (Stacks.ArtinSchreier.subsingleton_etaleH_constantZMod_of_isAlgClosed_unconditional hp0 k f d hd N hN) ?_
  rcases Nat.eq_zero_or_pos d with rfl | hdpos
  · have : IsEmpty (openComplement j) := isEmpty_of_topologicalKrullDim_add_one_le_zero (by simpa using hZ.trans hd)
    exact subsingleton_sheafH_constantZMod_of_isEmpty p _ _
  · have hi : LocallyOfFiniteType (openImmersionReducedComplementι j) :=
      ((IsFinite.iff_isIntegralHom_and_locallyOfFiniteType _).mp inferInstance).2
    have : LocallyOfFiniteType (openImmersionReducedComplementι j ≫ f) :=
      MorphismProperty.comp_mem @LocallyOfFiniteType _ _ hi ‹_›
    exact Stacks.ArtinSchreier.subsingleton_etaleH_constantZMod_of_isAlgClosed_unconditional hp0 k
      (openImmersionReducedComplementι j ≫ f) (d - 1) (le_natCast_sub_one_of_add_one_le (hZ.trans hd)) (N - 1) (by omega)

omit [Fact p.Prime] in
/-- The test sheaves of IX.5.5 through Zariski's main theorem. Let `X` be quasi-compact and quasi-separated, and `N` a degree. Suppose
that `H^N(Y, j_!(ℤ/p)) = 0` whenever `g : Y → X` is finite and `j : V → Y` is an open immersion with dense image. Then
`H^N(X, u_!(ℤ/p)) = 0` for every étale `u : U → X` with `U` affine. Proof: by Zariski's main theorem (Stacks 05K0) `u` is an open
immersion into a scheme `T` finite over `X`; replace `T` by the closure `Y` of `U`. Then `u_! = g_* j_!` with `g : Y → X` finite
(`extensionByZeroDirectImageIso`), and `H^N(X, g_* G) = H^N(Y, G)`. -/
theorem subsingleton_sheafH_shriekZMod_of_finite {X : Scheme.{u}} [CompactSpace X] [QuasiSeparatedSpace X] {N : ℕ}
    (hY : ∀ (Y V : Scheme.{u}) (g : Y ⟶ X) [IsFinite g] (j : V ⟶ Y) [IsOpenImmersion j], DenseRange j.base →
      Subsingleton (Sheaf.H.{u + 1} ((etaleModuleUnderlyingAbelian Y ℤ).obj
        ((etaleModuleExtensionByZero.{u, 0} ℤ j).obj (constantZModModule p V))) N))
    (U : X.Etale) (hU : IsAffine U.left) :
    Subsingleton (Sheaf.H.{u + 1} ((etaleModuleUnderlyingAbelian X ℤ).obj (shriekZMod p U)) N) := by
  let V : Scheme.{u} := U.left
  let w : V ⟶ X := U.hom
  have : IsAffine V := hU
  have : Etale w := U.prop
  have : V.IsSeparated := inferInstance
  have : IsSeparated w := by
    apply +allowSynthFailures @IsSeparated.of_comp (g := terminal.from X)
  have : QuasiCompact w := quasiCompact_of_compactSpace w
  obtain ⟨T, j, π, hj, hjqc, hπ, hfac⟩ := Stacks.FiniteFactorization.exists_isOpenImmersion_isFinite_factorization w
  let g := j.imageι ≫ π
  have hfac' : j.toImage ≫ g = w := by
    rw [← Category.assoc, Scheme.Hom.toImage_imageι, ← hfac]
  have : IsFinite g := inferInstance
  let jf : CompactificationOf (Over.mk w) :=
    ⟨StructuredArrow.mk (Y := Over.mk g) (Over.homMk j.toImage hfac'),
      ⟨inferInstanceAs (IsOpenImmersion j.toImage), inferInstanceAs (IsProper g)⟩⟩
  have : IsFinite jf.toBase := inferInstanceAs (IsFinite g)
  let c := constantZModModule p V
  let e : (etaleModuleExtensionByZero.{u, 0} ℤ w).obj c ≅
      (etaleModuleDirectImage.{u, 0} ℤ g).obj ((etaleModuleExtensionByZero.{u, 0} ℤ j.toImage).obj c) :=
    ((ExposeXVIII.extensionByZeroDirectImageIso w jf ℤ).app c).symm
  -- the proof of mathlib's instance `IsDominant f.toImage`, given here because instance search times out
  have hdense : DenseRange j.toImage.base := by
    rw [denseRange_iff_closure_range, j.imageι.isEmbedding.closure_eq_preimage_closure_image,
      ← Set.univ_subset_iff, ← Set.image_subset_iff, Set.image_univ,
      Scheme.IdealSheafData.range_subschemeι, Scheme.Hom.support_ker, ← Set.range_comp,
      ← TopCat.coe_comp, ← Scheme.Hom.comp_base, j.toImage_imageι]
  have h₂ := @Equiv.subsingleton _ _ (sheafHSmallEtalePushforwardAddEquiv g ((etaleModuleUnderlyingAbelian j.image ℤ).obj
    ((etaleModuleExtensionByZero.{u, 0} ℤ j.toImage).obj c)) N).symm.toEquiv (hY j.image V g j.toImage hdense)
  exact subsingleton_sheafH_of_iso ((etaleModuleUnderlyingAbelian X ℤ).mapIso e ≪≫ underlyingDirectImageIso g _) N h₂

/-- The test sheaves of IX.5.5 in X.5.1. Let `X` be noetherian with `p = 0` on `X` and `dim X ≤ d`, and let `u : U → X` be étale with `U`
affine. Then `H^N(X, u_!(ℤ/p)) = 0` for `N ≥ d + 2`. Proof: `subsingleton_sheafH_shriekZMod_of_finite` and
`subsingleton_sheafH_extensionByZero_of_denseRange`. -/
theorem subsingleton_sheafH_shriekZMod {X : Scheme.{u}} [IsNoetherian X] (hp : (p : Γ(X, ⊤)) = 0) {d : ℕ}
    (hd : topologicalKrullDim X ≤ d) {N : ℕ} (hN : d + 2 ≤ N) (U : X.Etale) (hU : IsAffine U.left) :
    Subsingleton (Sheaf.H.{u + 1} ((etaleModuleUnderlyingAbelian X ℤ).obj (shriekZMod p U)) N) := by
  have : IsLocallyNoetherian X := IsNoetherian.toIsLocallyNoetherian
  have : QuasiSeparatedSpace X := IsLocallyNoetherian.quasiSeparatedSpace
  refine subsingleton_sheafH_shriekZMod_of_finite p (fun Y V g _ j _ hj => ?_) U hU
  have : IsNoetherian Y := isNoetherian_of_isFinite g
  exact subsingleton_sheafH_extensionByZero_of_denseRange p (natCast_eq_zero_of_hom p g hp) j hj
    ((AlgebraicGeometry.topologicalKrullDim_le_of_isIntegralHom g).trans hd) hN

/-- The test sheaves of IX.5.5 in X.5.2, second part: like `subsingleton_sheafH_shriekZMod`, for `X` separated and of finite type over
an algebraically closed field `k` of characteristic `p`, and `N ≥ d + 1`. -/
theorem subsingleton_sheafH_shriekZMod_of_isAlgClosed (k : Type u) [Field k] [IsAlgClosed k] [CharP k p] {X : Scheme.{u}}
    (f : X ⟶ Spec (.of k)) [LocallyOfFiniteType f] [IsSeparated f] [CompactSpace X] {d : ℕ} (hd : topologicalKrullDim X ≤ d)
    {N : ℕ} (hN : d + 1 ≤ N) (U : X.Etale) (hU : IsAffine U.left) :
    Subsingleton (Sheaf.H.{u + 1} ((etaleModuleUnderlyingAbelian X ℤ).obj (shriekZMod p U)) N) := by
  obtain ⟨hX, -⟩ := isNoetherian_and_natCast_eq_zero p k f
  have : IsLocallyNoetherian X := IsNoetherian.toIsLocallyNoetherian
  have : QuasiSeparatedSpace X := IsLocallyNoetherian.quasiSeparatedSpace
  refine subsingleton_sheafH_shriekZMod_of_finite p (fun Y V g _ j _ hj => ?_) U hU
  have : IsNoetherian Y := isNoetherian_of_isFinite g
  have : LocallyOfFiniteType g := ((IsFinite.iff_isIntegralHom_and_locallyOfFiniteType g).mp ‹_›).2
  exact subsingleton_sheafH_extensionByZero_of_isAlgClosed p k (g ≫ f) j hj
    ((AlgebraicGeometry.topologicalKrullDim_le_of_isIntegralHom g).trans hd) hN

/-! ### A first, rough bound -/

/-- The total ring of fractions `K` of a reduced noetherian ring `A` in which `p = 0` has `cd_p (Spec K) ≤ 1`: `K` is a finite product of
fields of characteristic `p` (Stacks 035P). -/
theorem etaleCohomologicalDimensionAt_spec_fractionRing_le_one (A : Type u) [CommRing A] [IsReduced A] [IsNoetherianRing A]
    (hpA : (p : A) = 0) : Scheme.etaleCohomologicalDimensionAt p (Spec (.of (FractionRing A))) ≤ 1 := by
  have hfin : (minimalPrimes A).Finite := minimalPrimes.finite_of_isNoetherianRing A
  let : (q : minimalPrimes A) → Algebra A (FractionRing (A ⧸ (q : Ideal A))) := fun q =>
    ((algebraMap (A ⧸ (q : Ideal A)) (FractionRing (A ⧸ (q : Ideal A)))).comp (Ideal.Quotient.mk (q : Ideal A))).toAlgebra
  obtain ⟨e⟩ := minimalPrimes.totalFractionRing_algEquiv_pi_fractionRing_quotient hfin
  have : Finite (minimalPrimes A) := hfin
  have hfield : ∀ q : minimalPrimes A,
      Scheme.etaleCohomologicalDimensionAt p (Spec (.of (FractionRing (A ⧸ (q : Ideal A))))) ≤ 1 := by
    intro q
    have : (q : Ideal A).IsPrime := q.property.1.1
    have hq : ((p : ℕ) : FractionRing (A ⧸ (q : Ideal A))) = 0 := by
      rw [← map_natCast (algebraMap A (FractionRing (A ⧸ (q : Ideal A)))), hpA, map_zero]
    have : CharP (FractionRing (A ⧸ (q : Ideal A))) p := (CharP.charP_iff_prime_eq_zero (Fact.out : p.Prime)).2 hq
    exact etaleCohomologicalDimensionAt_le_one_of_charP _ Fact.out
  refine (Scheme.etaleCohomologicalDimensionAt_le_iff 1).2 fun k => ?_
  have hpi := Scheme.isTorsionVanishingBound_spec_pi (fun q : minimalPrimes A => FractionRing (A ⧸ (q : Ideal A)))
    (fun q => (Scheme.etaleCohomologicalDimensionAt_le_iff 1).1 (hfield q) k)
  exact hpi.of_iso (Scheme.Spec.mapIso e.toRingEquiv.toCommRingCatIso.op).symm

/-- A rough bound, used to start a descending induction: let `X` be noetherian of dimension at most `d`, with `p = 0` on `X`. Then
`cd_p X ≤ 2d + 1`. This is X.4.2 with `cd_p k(y) ≤ 1` (X.2.1) and `cd_p K ≤ 1` for the rings of fractions `K` of X.4.1. -/
theorem etaleCohomologicalDimensionAt_le_two_mul_add_one {X : Scheme.{u}} [IsNoetherian X] (hp : (p : Γ(X, ⊤)) = 0) {d : ℕ}
    (hd : topologicalKrullDim X ≤ d) : Scheme.etaleCohomologicalDimensionAt p X ≤ (2 * d + 1 : ℕ) := by
  have : IsLocallyNoetherian X := IsNoetherian.toIsLocallyNoetherian
  let B := BigEtaleSite.containing X
  have hX : B.Contains X := BigEtaleSite.contains_containing X
  have hc : ∀ y : X, Order.coheight y ≤ d := fun y => by
    have h := (ringKrullDim_stalk_eq_coheight y).symm.trans_le
      ((topologicalKrullDim_eq_iSup_krullDimOfRing_stalk X ▸ le_iSup_of_le y le_rfl : ringKrullDim (X.presheaf.stalk y) ≤
        topologicalKrullDim X).trans hd)
    exact_mod_cast h
  have hk : ∀ y : X, Scheme.etaleCohomologicalDimensionAt p (Spec (X.residueField y)) ≤ 1 := fun y => by
    have hq : ((p : ℕ) : X.residueField y) = 0 := by
      rw [← map_natCast (X.residue y).hom, ← map_natCast (X.presheaf.germ ⊤ y trivial).hom, hp, map_zero, map_zero]
    have : CharP (X.residueField y) p := (CharP.charP_iff_prime_eq_zero (Fact.out : p.Prime)).2 hq
    exact etaleCohomologicalDimensionAt_le_one_of_charP (X.residueField y) Fact.out
  refine ExposeIX.etaleCohomologicalDimensionAt_le_of_killed fun K hK q hq => ?_
  have hK' := (Scheme.forall_nsmul_eq_zero_iff_nsmul_id_eq_zero K).2 hK
  have hKt : ExposeIX.IsTorsionFor {p} K := fun U x =>
    ⟨⊤, X.smallEtaleTopology.top_mem U, fun V f _ => ⟨p ^ 1, isNumberFor_pow Fact.out 1, by rw [pow_one]; exact hK' V _⟩⟩
  refine subsingleton_sheafH_of_codimension B hX (n := 2 * d + 1) (fun y => ?_) (fun x s hs hne => ?_) K hKt 0
    (fun _ _ => by simp) q (by omega)
  · calc Scheme.etaleCohomologicalDimensionAt p (Spec (X.residueField y)) + 2 * Order.coheight y ≤ 1 + 2 * (d : ℕ∞) :=
          add_le_add (hk y) (mul_le_mul_right (hc y) 2)
      _ = ((2 * d + 1 : ℕ) : ℕ∞) := by push_cast; ring
  · rw [etaleCohomologicalDimensionAt_strictHenselizationBaseChange B hX hs]
    have : IsNoetherianRing (X.presheaf.stalk (underlyingPoint s)) := inferInstance
    have : IsNoetherianRing (etaleLocalRing B X hX s) := isNoetherianRing_etaleLocalRing_of_stalk B hX s
    have : IsReduced (StrictLocalizationOfClosure B hX hs) := isReduced_strictLocalizationOfClosure B hX hs
    have hpA : ((p : ℕ) : StrictLocalizationOfClosure B hX hs) = 0 := by
      rw [← map_natCast (algebraMap (X.presheaf.stalk (underlyingPoint s)) (StrictLocalizationOfClosure B hX hs)),
        ← map_natCast (X.presheaf.germ ⊤ (underlyingPoint s) trivial).hom, hp, map_zero, map_zero]
    calc _ + Order.coheight x ≤ 1 + Order.coheight x :=
          add_le_add (etaleCohomologicalDimensionAt_spec_fractionRing_le_one p _ hpA) le_rfl
      _ = Order.coheight x + 1 := add_comm _ _
      _ ≤ Order.coheight (underlyingPoint s) := coheight_add_one_le_of_specializes hs hne

/-! ### X.5.1 and X.5.2 -/

/-- X.5.1, with `dim X` in place of `cdqc X`: let `X` be a noetherian scheme of characteristic `p` (that is, `p = 0` on `X`), of
dimension at most `d`. Then `cd_p X ≤ d + 1`. (SGA: `cd_p X ≤ cdqc X + 1`, where `cdqc X` is the cohomological dimension for
quasi-coherent sheaves, and `cdqc X ≤ dim X`. So SGA's bound is sharper, and needs no finite dimension; for example SGA gets `cd_p X ≤ 1`
for every affine noetherian `X`. That needs the Artin–Schreier sequence for an ideal sheaf, which is not in the libraries.) The proof is
not SGA's: a rough bound (`etaleCohomologicalDimensionAt_le_two_mul_add_one`), then IX.5.5 in the top degree, step by step downwards. -/
theorem etaleCohomologicalDimensionAt_le_add_one {X : Scheme.{u}} [IsNoetherian X] (hp : (p : Γ(X, ⊤)) = 0) {d : ℕ}
    (hd : topologicalKrullDim X ≤ d) : Scheme.etaleCohomologicalDimensionAt p X ≤ (d + 1 : ℕ) := by
  have : IsLocallyNoetherian X := IsNoetherian.toIsLocallyNoetherian
  have : QuasiSeparatedSpace X := IsLocallyNoetherian.quasiSeparatedSpace
  exact ExposeIX.etaleCohomologicalDimensionAt_le_of_shriekZMod
    ((etaleCohomologicalDimensionAt_le_two_mul_add_one p hp hd).trans_lt (WithTop.coe_lt_top _))
    fun N hN U hU => subsingleton_sheafH_shriekZMod p hp hd (by omega) U hU

/-- X.5.2, first part: let `X` be of finite type over a field `k` of characteristic `p > 0`, of dimension at most `d`. Then
`cd_p X ≤ d + 1`. As in SGA. -/
theorem etaleCohomologicalDimensionAt_le_add_one_of_field (k : Type u) [Field k] [CharP k p] {X : Scheme.{u}}
    (f : X ⟶ Spec (.of k)) [LocallyOfFiniteType f] [CompactSpace X] {d : ℕ} (hd : topologicalKrullDim X ≤ d) :
    Scheme.etaleCohomologicalDimensionAt p X ≤ (d + 1 : ℕ) := by
  obtain ⟨hX, hp⟩ := isNoetherian_and_natCast_eq_zero p k f
  exact etaleCohomologicalDimensionAt_le_add_one p hp hd

/-- X.5.2, second part: let `X` be separated and of finite type over an algebraically closed field `k` of characteristic `p > 0`, of
dimension at most `d`. Then `cd_p X ≤ d`. (SGA: `k` separably closed and `X` quasi-projective; its footnote says that "separated" is
enough. Here `k` is algebraically closed, because Stacks 0A3N is stated so.) -/
theorem etaleCohomologicalDimensionAt_le_of_isAlgClosed (k : Type u) [Field k] [IsAlgClosed k] [CharP k p] {X : Scheme.{u}}
    (f : X ⟶ Spec (.of k)) [LocallyOfFiniteType f] [IsSeparated f] [CompactSpace X] {d : ℕ}
    (hd : topologicalKrullDim X ≤ d) : Scheme.etaleCohomologicalDimensionAt p X ≤ d := by
  obtain ⟨hX, hp⟩ := isNoetherian_and_natCast_eq_zero p k f
  have : IsLocallyNoetherian X := IsNoetherian.toIsLocallyNoetherian
  have : QuasiSeparatedSpace X := IsLocallyNoetherian.quasiSeparatedSpace
  exact ExposeIX.etaleCohomologicalDimensionAt_le_of_shriekZMod
    ((etaleCohomologicalDimensionAt_le_two_mul_add_one p hp hd).trans_lt (WithTop.coe_lt_top _))
    fun N hN U hU => subsingleton_sheafH_shriekZMod_of_isAlgClosed p k f hd (by omega) U hU

end SGA.SGA4.ExposeX
