/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeX.NormalCompleteLocalBase
import SGA.SGA1.ExposeXI.AbelianVariety
import SGA.SGA1.ExposeXI.JacobianFundamentalGroup
import SGA.SGA1.ExposeXI.QuotientOfFullDegree
import StacksFrontier.AlgebraicGeometry.Curves.FunctionFieldCategories
import StacksFrontier.AlgebraicGeometry.Perfect.ProperFlatFamily.GeometricFibresDirectImage
import StacksFrontier.AlgebraicGeometry.Picard.HilbertSchemeCurveSupplement
import StacksFrontier.AlgebraicGeometry.Picard.HilbertSymmetricPower
import StacksFrontier.AlgebraicGeometry.Picard.Jacobian.AbelianVariety.AbelMapCriterion
import StacksFrontier.AlgebraicGeometry.Picard.SymmetricPower.Geometry.HilbertSchemeGeometry
import StacksFrontier.AlgebraicGeometry.PicardScheme.Jacobian.AbelBundleExistsUnconditional
import StacksFrontier.AlgebraicGeometry.ProjModelStructureMap.CoefficientBaseChangeCartesian

/-!
# SGA 1, IX.5.8, last sentence: the fundamental group of the jacobian of a curve

Let `X` be a smooth, proper, connected curve over an algebraically closed field `k`, with a rational point. SGA: if `n` is
large, the symmetric power `Symⁿ(X)` is a bundle of projective spaces over the jacobian `J` of `X`. So `J` and `Symⁿ(X)` have
the same fundamental group, and this group is the abelianization of `π₁(X)`.

The file `JacobianFundamentalGroup` proves this for a given map `Symⁿ(X) ⟶ J`. Here we use the map of Abel and Jacobi, which is
in the Stacks library.

* `symmetricPowerToHilbert`: the map `Xⁿ ⟶ Hilbⁿ(X)`. It is the quotient by the symmetric group
  (`sectionsAreInvariant_symmetricPowerToHilbert`). So `Hilbⁿ(X)` is the symmetric power of `X`.
* `nonempty_symmetricPower_hilbert_equiv`: the fundamental group of `Hilbⁿ(X)` is the abelianization of `π₁(X)`, if `n ≥ 2`.
* `nonempty_curve_jacobian_equiv`: **IX.5.8**. The fundamental group of the jacobian is the abelianization of `π₁(X)`.
* `exists_jacobian`: the jacobian exists.

The jacobian is the group scheme that represents the functor `Pic⁰` of line bundles of degree `0`, rigidified at the rational
point.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry Nat

namespace SGA.SGA1.ExposeXI

namespace SymmetricPower

variable {k : Type u} [Field k] {X : Scheme.{u}} (sX : X ⟶ Spec (.of k))

/-- The map from the product to the power `Xⁿ`. -/
noncomputable def piToPower (n : ℕ) : (∏ᶜ fun _ : Fin n ↦ Over.mk sX).left ⟶ (power sX n).left :=
  lift sX n (∏ᶜ fun _ : Fin n ↦ Over.mk sX).hom (fun i ↦ (Pi.π (fun _ : Fin n ↦ Over.mk sX) i).left)
    fun i ↦ Over.w (Pi.π (fun _ : Fin n ↦ Over.mk sX) i)

/-- The power `Xⁿ`, compared with the product in the category of `k`-schemes. -/
noncomputable def powerIsoPi (n : ℕ) : Over.mk (power sX n).hom ≅ ∏ᶜ fun _ : Fin n ↦ Over.mk sX where
  hom := Pi.lift fun i ↦ Over.homMk (proj sX n i) (proj_comp sX n i)
  inv := Over.homMk (piToPower sX n) (lift_hom _ _ _ _)
  hom_inv_id := by
    let u : Over.mk (power sX n).hom ⟶ ∏ᶜ fun _ : Fin n ↦ Over.mk sX :=
      Pi.lift fun i ↦ Over.homMk (proj sX n i) (proj_comp sX n i)
    have h : u.left ≫ piToPower sX n = 𝟙 _ := by
      refine power_hom_ext sX n _ _ ?_ fun i ↦ ?_
      · rw [Category.assoc, piToPower, lift_hom, Category.id_comp]
        exact Over.w u
      · rw [Category.assoc, piToPower, lift_proj, Category.id_comp, ← Over.comp_left, Pi.lift_π]
        rfl
    exact Over.OverMorphism.ext h
  inv_hom_id := by
    refine Pi.hom_ext _ _ fun i ↦ Over.OverMorphism.ext ?_
    rw [Category.assoc, Pi.lift_π, Category.id_comp]
    change piToPower sX n ≫ proj sX n i = _
    rw [piToPower, lift_proj]

lemma powerIsoPi_hom_π (n : ℕ) (i : Fin n) :
    (powerIsoPi sX n).hom ≫ Pi.π (fun _ : Fin n ↦ Over.mk sX) i = Over.homMk (proj sX n i) (proj_comp sX n i) :=
  Pi.lift_π _ _

/-- The two actions of the symmetric group agree. -/
lemma permute_powerIsoPi (n : ℕ) (γ : ULift.{u} (Equiv.Perm (Fin n))) :
    permute sX n γ ≫ (powerIsoPi sX n).hom.left =
      (powerIsoPi sX n).hom.left ≫ (Stacks.Scheme.fibrePowerPerm (Over.mk sX) n γ.down).left := by
  let p : Over.mk (power sX n).hom ⟶ Over.mk (power sX n).hom := Over.homMk (permute sX n γ) (permute_hom sX n γ)
  have h : p ≫ (powerIsoPi sX n).hom =
      (powerIsoPi sX n).hom ≫ Stacks.Scheme.fibrePowerPerm (Over.mk sX) n γ.down := by
    refine Pi.hom_ext _ _ fun i ↦ ?_
    rw [Category.assoc, Category.assoc, Stacks.Scheme.fibrePowerPerm_comp_π, powerIsoPi_hom_π, powerIsoPi_hom_π]
    exact Over.OverMorphism.ext (permute_proj sX n γ i)
  exact congrArg CommaMorphism.left h

section Curve

variable [IsAlgClosed k] [IsProper sX] [SmoothOfRelativeDimension 1 sX] [ConnectedSpace X]
  {H : ℕ → Over (Spec (.of k))} (hH : ∀ d, Stacks.Hilbert.RepresentsHilbertFunctorOfRank (Over.mk sX) (H d) d)

omit [IsAlgClosed k] [IsProper sX] [ConnectedSpace X] in
lemma smoothOfRelativeDimension_overMk : SmoothOfRelativeDimension 1 (Over.mk sX).hom := ‹_›

include sX in
/-- A smooth, proper, connected curve over an algebraically closed field is a curve in the sense of the Stacks library. -/
lemma isCurve_of_smooth : IsCurve k sX ∧ GeometricallyIrreducible sX := by
  have : Smooth sX := SmoothOfRelativeDimension.smooth 1 sX
  have := geometricallyIntegral_of_smooth_of_isAlgClosed sX
  have h : GeometricallyIrreducible sX := inferInstance
  exact ⟨Stacks.Chow.isCurve_of_smoothOfRelativeDimension_one sX, h⟩

/-- The map `Xⁿ ⟶ Hilbⁿ(X)` that takes `n` points to their sum. -/
noncomputable def symmetricPowerToHilbert (n : ℕ) : (power sX n).left ⟶ (H n).left :=
  have := smoothOfRelativeDimension_overMk sX
  have : IsSeparated (Over.mk sX).hom := inferInstanceAs (IsSeparated sX)
  (powerIsoPi sX n).hom.left ≫ (Stacks.Hilbert.symmetricPowerMap hH n).left

omit [IsAlgClosed k] [ConnectedSpace X] in
lemma permute_symmetricPowerToHilbert (n : ℕ) (γ : ULift.{u} (Equiv.Perm (Fin n))) :
    permute sX n γ ≫ symmetricPowerToHilbert sX hH n = symmetricPowerToHilbert sX hH n := by
  have := smoothOfRelativeDimension_overMk sX
  have : IsSeparated (Over.mk sX).hom := inferInstanceAs (IsSeparated sX)
  rw [symmetricPowerToHilbert, ← Category.assoc, permute_powerIsoPi, Category.assoc,
    Stacks.Hilbert.fibrePowerPerm_left_comp_symmetricPowerMap_left]

omit [IsAlgClosed k] [ConnectedSpace X] in
lemma isFiniteLocallyFreeOfRank_symmetricPowerToHilbert (n : ℕ) :
    Stacks.Morphisms.IsFiniteLocallyFreeOfRank (symmetricPowerToHilbert sX hH n) n ! := by
  have := smoothOfRelativeDimension_overMk sX
  have : IsSeparated (Over.mk sX).hom := inferInstanceAs (IsSeparated sX)
  have : IsIso (powerIsoPi sX n).hom.left := inferInstanceAs (IsIso ((Over.forget _).map (powerIsoPi sX n).hom))
  have := Stacks.Morphisms.isFiniteLocallyFreeOfRank_one_of_isIso (powerIsoPi sX n).hom.left
  have h := Stacks.Morphisms.IsFiniteLocallyFreeOfRank.comp (powerIsoPi sX n).hom.left
    (Stacks.Hilbert.symmetricPowerMap hH n).left 1 n !
  rwa [one_mul] at h

omit [IsAlgClosed k] [ConnectedSpace X] in
lemma surjective_symmetricPowerToHilbert (n : ℕ) : Surjective (symmetricPowerToHilbert sX hH n) := by
  have := isFiniteLocallyFreeOfRank_symmetricPowerToHilbert sX hH n
  obtain ⟨m, hm⟩ : ∃ m, Nat.factorial n = m + 1 := ⟨Nat.factorial n - 1, (Nat.sub_add_cancel n.factorial_pos).symm⟩
  have : Stacks.Morphisms.IsFiniteLocallyFreeOfRank (symmetricPowerToHilbert sX hH n) (m + 1) := hm ▸ this
  exact Stacks.Hilbert.Curve.surjective_of_isFiniteLocallyFreeOfRank_succ (d := m) _

/-- `Hilbⁿ(X)` is the symmetric power of `X`: its functions are the functions on `Xⁿ` invariant under the symmetric group. -/
theorem sectionsAreInvariant_symmetricPowerToHilbert (n : ℕ) (U : (H n).left.Opens) :
    ExposeV.SectionsAreInvariant (permute sX n) (symmetricPowerToHilbert sX hH n)
      (permute_symmetricPowerToHilbert sX hH n) U := by
  have := smoothOfRelativeDimension_overMk sX
  have : IsSeparated (Over.mk sX).hom := inferInstanceAs (IsSeparated sX)
  have : Smooth sX := SmoothOfRelativeDimension.smooth 1 sX
  have : Smooth (Over.mk sX).hom := ‹_›
  obtain ⟨hcurve, hirr⟩ := isCurve_of_smooth sX
  have : GeometricallyIrreducible (Over.mk sX).hom := hirr
  have hint := Stacks.Scheme.isIntegral_fibrePower (Over.mk sX) n
  let ι : (power sX n).left ≅ (∏ᶜ fun _ : Fin n ↦ Over.mk sX).left := (Over.forget _).mapIso (powerIsoPi sX n)
  have hne : Nonempty (power sX n).left := ⟨ι.inv (Classical.arbitrary (∏ᶜ fun _ : Fin n ↦ Over.mk sX).left)⟩
  have hintP : IsIntegral (power sX n).left :=
    @isIntegral_of_isOpenImmersion (power sX n).left (∏ᶜ fun _ : Fin n ↦ Over.mk sX).left ι.hom inferInstance hint hne
  obtain ⟨-, hsm, -, hintH, -⟩ := Stacks.Hilbert.hilbertScheme_isProper_smooth_irreducible_dim sX H hH n
  have : Smooth (H n).hom := SmoothOfRelativeDimension.smooth n (H n).hom
  have := isFiniteLocallyFreeOfRank_symmetricPowerToHilbert sX hH n
  have : IsFinite (symmetricPowerToHilbert sX hH n) := Stacks.Morphisms.isFinite_of_isFiniteLocallyFreeOfRank _ n !
  have := surjective_symmetricPowerToHilbert sX hH n
  have hreg : ExposeX.IsRegularScheme (H n).left := ExposeX.isRegularScheme_of_smooth k (H n).hom
  refine sectionsAreInvariant_of_card_eq_rank (symmetricPowerToHilbert sX hH n) n ! (fun x ↦ ?_)
    (isRightAction_permute sX n) (permute_symmetricPowerToHilbert sX hH n) (fun γ δ h ↦ ?_) ?_ n.factorial_pos U
  · have := hreg x
    infer_instance
  · have : Nonempty (Over.mk sX).left := inferInstanceAs (Nonempty X)
    have hinj := Stacks.Scheme.fibrePowerPerm_left_injective_of_isAlgClosed (Over.mk sX) n
    refine ULift.ext _ _ (hinj ?_)
    have h1 := permute_powerIsoPi sX n γ
    have h2 := permute_powerIsoPi sX n δ
    rw [h, h2] at h1
    have : Epi (powerIsoPi sX n).hom.left := inferInstanceAs (Epi ι.hom)
    exact ((cancel_epi _).1 h1).symm
  · rw [Nat.card_congr Equiv.ulift, Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]

/-- Isomorphic topological groups have isomorphic abelianizations. -/
noncomputable def topologicalAbelianizationCongr {P Q : Type*} [Group P] [Group Q] [TopologicalSpace P] [TopologicalSpace Q]
    [IsTopologicalGroup P] [IsTopologicalGroup Q] (e : P ≃ₜ* Q) : TopologicalAbelianization P ≃ₜ* TopologicalAbelianization Q :=
  have h : (Subgroup.topologicalClosure (commutator P)).map (e.toMulEquiv : P →* Q) =
      Subgroup.topologicalClosure (commutator Q) := by
    apply SetLike.coe_injective
    have h1 : (e.toMulEquiv : P →* Q) '' (commutator P : Set P) = commutator Q := by
      rw [← Subgroup.coe_map, commutator_def, commutator_def, Subgroup.map_commutator, ← MonoidHom.range_eq_map,
        MonoidHom.range_eq_top.2 e.surjective]
    rw [Subgroup.coe_map, Subgroup.topologicalClosure_coe, Subgroup.topologicalClosure_coe, ← h1]
    exact e.toHomeomorph.image_closure _
  { QuotientGroup.congr _ _ e.toMulEquiv h with
    continuous_toFun := (QuotientGroup.isQuotientMap_mk _).continuous_iff.2 (QuotientGroup.continuous_mk.comp e.continuous)
    continuous_invFun :=
      (QuotientGroup.isQuotientMap_mk _).continuous_iff.2 (QuotientGroup.continuous_mk.comp e.symm.continuous) }

include sX hH in
/-- IX.5.8 for a smooth curve: the fundamental group of the symmetric power `Hilbⁿ(X)` is the abelianization of `π₁(X)`, if
`n ≥ 2`. -/
theorem nonempty_symmetricPower_hilbert_equiv {n : ℕ} (hn : 2 ≤ n) {Ω : Type u} [Field Ω] [IsSepClosed Ω]
    (a : Spec (.of Ω) ⟶ X) {Ω' : Type u} [Field Ω'] [IsSepClosed Ω'] (j : Spec (.of Ω') ⟶ (H n).left) :
    Nonempty (TopologicalAbelianization (ExposeV.etaleFundamentalGroup Ω a) ≃ₜ*
      ExposeV.etaleFundamentalGroup Ω' j) := by
  have := isFiniteLocallyFreeOfRank_symmetricPowerToHilbert sX hH n
  have : IsFinite (symmetricPowerToHilbert sX hH n) := Stacks.Morphisms.isFinite_of_isFiniteLocallyFreeOfRank _ (n !)
  have := surjective_symmetricPowerToHilbert sX hH n
  have : LocallyOfFinitePresentation (symmetricPowerToHilbert sX hH n) :=
    ((Stacks.Morphisms.isFiniteLocallyFree_iff_isFinite_flat_locallyOfFinitePresentation _).1
      (Stacks.Morphisms.IsFiniteLocallyFreeOfRank.isFiniteLocallyFree (symmetricPowerToHilbert sX hH n) (n !))).2.2
  -- a point of the diagonal
  let K := AlgebraicClosure Ω
  let a' : Spec (.of K) ⟶ X := Spec.map (CommRingCat.ofHom (algebraMap Ω K)) ≫ a
  let b : ExposeIX.InertiaPoint (power sX n).left :=
    { Ω := K, pt := lift sX n (a' ≫ sX) (fun _ ↦ a') fun _ ↦ rfl }
  have hcon := connectedSpace_power sX n
  have hconH : ConnectedSpace (H n).left :=
    (symmetricPowerToHilbert sX hH n).surjective.connectedSpace (symmetricPowerToHilbert sX hH n).continuous
  obtain ⟨E⟩ := nonempty_symmetricPower_equiv sX hn (symmetricPowerToHilbert sX hH n)
    (permute_symmetricPowerToHilbert sX hH n) (sectionsAreInvariant_symmetricPowerToHilbert sX hH n) b a'
    (fun i ↦ lift_proj n (a' ≫ sX) (fun _ ↦ a') (fun _ ↦ rfl) i)
  obtain ⟨E₁⟩ := ExposeV.etaleFundamentalGroup.nonempty_continuousMulEquiv Ω K a a'
  obtain ⟨E₂⟩ := ExposeV.etaleFundamentalGroup.nonempty_continuousMulEquiv K Ω' (b.pt ≫ symmetricPowerToHilbert sX hH n) j
  exact ⟨((topologicalAbelianizationCongr E₁).trans E).trans E₂⟩

end Curve

section Bundle

/-- A fibre of a bundle of projective spaces is a projective space. -/
theorem nonempty_fibre_iso_projectiveSpace {S P : Scheme.{u}} {f : S ⟶ P} {m : ℕ}
    (hf : Stacks.ProjectiveBundle.IsLocallyProjectiveSpace f m) {K : Type u} [Field K] (p : Spec (.of K) ⟶ P) :
    Nonempty (pullback f p ≅ projectiveSpace K m) := by
  obtain ⟨V, hV, e, he⟩ := hf (p (IsLocalRing.closedPoint K))
  have hrange : Set.range p ⊆ Set.range V.ι := by
    rintro _ ⟨x, rfl⟩
    rw [Scheme.Opens.range_ι, Subsingleton.elim x (IsLocalRing.closedPoint K)]
    exact hV
  let q : Spec (.of K) ⟶ V.toScheme := IsOpenImmersion.lift V.ι p hrange
  have hq : q ≫ V.ι = p := IsOpenImmersion.lift_fac _ _ _
  -- the fibre, computed over `V`
  have h₁ : IsPullback (f ⁻¹ᵁ V).ι (f ∣_ V) f V.ι := (isPullback_morphismRestrict f V).flip
  have h₂ : IsPullback (pullback.fst (f ∣_ V) q ≫ (f ⁻¹ᵁ V).ι) (pullback.snd (f ∣_ V) q) f p := by
    rw [← hq]
    exact (IsPullback.of_hasPullback (f ∣_ V) q).paste_horiz h₁
  have h₃ : IsPullback (pullback.fst (f ∣_ V) q ≫ e.hom) (pullback.snd (f ∣_ V) q)
      (projectiveSpaceOver m V.toScheme ↘ V.toScheme) q := by
    have h₄ : IsPullback e.hom (f ∣_ V) (projectiveSpaceOver m V.toScheme ↘ V.toScheme) (𝟙 _) :=
      IsPullback.of_horiz_isIso ⟨by rw [he, Category.comp_id]⟩
    have h₅ := (IsPullback.of_hasPullback (f ∣_ V) q).paste_horiz h₄
    rwa [Category.comp_id] at h₅
  let i₁ : pullback f p ≅ pullback (f ∣_ V) q := (IsPullback.of_hasPullback f p).isoIsPullback _ _ h₂
  let i₂ : pullback (f ∣_ V) q ≅ pullback (projectiveSpaceOver m V.toScheme ↘ V.toScheme) q :=
    h₃.isoIsPullback _ _ (IsPullback.of_hasPullback _ _)
  exact ⟨i₁ ≪≫ i₂ ≪≫ projectiveSpaceOverBaseChangeIso m q ≪≫ (Stacks.ProjectiveCohomology.projModelIso K m).symm⟩

/-- Let `f : S ⟶ P` be a bundle of projective spaces, with `f` proper and `P` connected and locally noetherian. Then `S` and
`P` have the same fundamental group. -/
theorem nonempty_mulEquiv_of_isLocallyProjectiveSpace {S P : Scheme.{u}} {f : S ⟶ P} {m : ℕ}
    (hf : Stacks.ProjectiveBundle.IsLocallyProjectiveSpace f m) [IsProper f] [IsLocallyNoetherian P] [ConnectedSpace P]
    [ConnectedSpace S] {Ω Ω' : Type u} [Field Ω] [IsSepClosed Ω] [Field Ω'] [IsSepClosed Ω'] (s : Spec (.of Ω) ⟶ S)
    (j : Spec (.of Ω') ⟶ P) :
    Nonempty (ExposeV.etaleFundamentalGroup Ω s ≃ₜ* ExposeV.etaleFundamentalGroup Ω' j) := by
  have hsm : Smooth f := hf.smooth
  have hred : GeometricallyReduced f := inferInstance
  have hsep : ExposeX.IsSeparable f := ⟨⟩
  have hsc {K : Type u} [Field K] [IsAlgClosed K] (p : Spec (.of K) ⟶ P) : IsSimplyConnected (pullback f p) := by
    obtain ⟨e⟩ := nonempty_fibre_iso_projectiveSpace hf p
    exact ProjectiveSpace.isSimplyConnected_of_iso e.symm (ProjectiveSpace.isSimplyConnected_projectiveSpace _ m)
  have hcon : GeometricallyConnected f := ⟨fun K _ p Z fst snd h ↦ by
    let K' := AlgebraicClosure K
    let c : Spec (.of K') ⟶ Spec (.of K) := Spec.map (CommRingCat.ofHom (algebraMap K K'))
    have h₁ : IsPullback (pullback.fst snd c ≫ fst) (pullback.snd snd c) f (c ≫ p) :=
      (IsPullback.of_hasPullback snd c).paste_horiz h
    have h₂ := (hsc (c ≫ p)).1
    let i : pullback f (c ≫ p) ≅ pullback snd c := (IsPullback.of_hasPullback f (c ≫ p)).isoIsPullback _ _ h₁
    have : Surjective c := inferInstance
    exact (i.hom ≫ pullback.fst snd c).surjective.connectedSpace (i.hom ≫ pullback.fst snd c).continuous⟩
  have hc : IsIso f.c := (Stacks.AlgebraicGeometry.ProperFlatStructureSheaf.isIso_c_and_isIso_c_of_isPullback f).1
  have happ (U : P.Opens) : IsIso (f.app U) := inferInstanceAs (IsIso (f.c.app (Opposite.op U)))
  obtain ⟨y⟩ : Nonempty P := ConnectedSpace.toNonempty
  exact nonempty_mulEquiv_of_isSimplyConnected_fibre f happ y (hsc _) s j

end Bundle

section Jacobian

variable [IsAlgClosed k] [IsProper sX] [SmoothOfRelativeDimension 1 sX] [GeometricallyIrreducible sX]
  (hdim : ∀ s : Spec (.of k), topologicalKrullDim ↥(sX.fiber s) ≤ 1) (σ : Spec (.of k) ⟶ X) (hσ : σ ≫ sX = 𝟙 _)

/-- The jacobian of a smooth proper curve with a rational point exists: there is a smooth group scheme that represents the
functor `Pic⁰` of line bundles of degree `0`, rigidified at the point. -/
theorem exists_jacobian : ∃ A : Grp (Over (Spec (.of k))),
    Nonempty (yonedaGrp.obj A ≅ Stacks.RigidifiedPicard.functorZero sX hdim σ hσ) ∧ Smooth A.X.hom := by
  have : Smooth sX := SmoothOfRelativeDimension.smooth 1 sX
  have : IsCurve k sX := Stacks.Chow.isCurve_of_smoothOfRelativeDimension_one sX
  have hdimX : topologicalKrullDim X ≤ 1 := (IsCurve.topologicalKrullDim_eq_one (k := k) (f := sX)).le
  have : GeometricallyIntegral sX := GeometricallyIntegral.of_geometricallyReduced_of_geometricallyIrreducible sX
  have h0:= Stacks.WeilCohomology.curveHasOneDimensionalSections k sX
  have hproj : IsProjectiveMorphism sX := isProjectiveMorphism_of_isProper_of_isCurve k sX
  have HH := fun d ↦ (Stacks.Hilbert.exists_representsHilbertFunctorOfRank_of_isProjectiveMorphism (Over.mk sX) hproj d).some
  have := GenusOne.isEffectiveCartierDivisor sX h0 σ hσ
  let θ₀ : Stacks.Picard.ofScheme X := genus sX • Stacks.Divisors.picardClass
    (Scheme.IdealSheafData.vanishingIdeal
      (⟨{GenusOne.point σ}, GenusOne.isClosed_point sX σ hσ⟩ : TopologicalSpace.Closeds X))
  have hθ₀ : invertibleCurveDegreeHom k sX hdimX θ₀ = genus sX := by
    rw [map_nsmul, invertibleCurveDegreeHom_divisorPicardClass_point k sX hdimX h0 σ hσ, nsmul_eq_mul, mul_one]
  exact Stacks.RigidifiedPicard.exists_smooth_grp_iso_functorZero sX hdimX hdim σ hσ θ₀ hθ₀ (fun d ↦ (HH d).1)
    (fun d ↦ (HH d).2) (fun T c ↦ Stacks.WeilCohomology.cohomologyLocusDivisorExistence k sX T c)
    (fun T Z Z' ↦ Stacks.WeilCohomology.cohomologyLocusDivisorUniqueness k sX T Z Z')
    (fun L _ _ c hc ↦ Stacks.WeilCohomology.prescribedCohomologyTranslate_of_isSepClosed k sX L c _ hc θ₀ hθ₀)

/-- The jacobian is locally of finite type. -/
lemma locallyOfFiniteType_jacobian (J : Grp (Over (Spec (.of k))))
    (e : yonedaGrp.obj J ≅ Stacks.RigidifiedPicard.functorZero sX hdim σ hσ) : LocallyOfFiniteType J.X.hom := by
  obtain ⟨A, ⟨eA⟩, hA⟩ := exists_jacobian sX hdim σ hσ
  let i : J ≅ A := yonedaGrp.preimageIso (e ≪≫ eA.symm)
  let i' : J.X.left ≅ A.X.left := (Over.forget _).mapIso ((Grp.forget _).mapIso i)
  have hw : i'.hom ≫ A.X.hom = J.X.hom := Over.w ((Grp.forget _).mapIso i).hom
  rw [← hw]
  infer_instance

/-- The map of Abel and Jacobi: for some `n ≥ 2`, the symmetric power `Hilbⁿ(X)` is a bundle of projective spaces over the
jacobian. -/
theorem exists_abelJacobi (J : Grp (Over (Spec (.of k))))
    (e : yonedaGrp.obj J ≅ Stacks.RigidifiedPicard.functorZero sX hdim σ hσ) (H : ℕ → Over (Spec (.of k)))
    (hH : ∀ d, Stacks.Hilbert.RepresentsHilbertFunctorOfRank (Over.mk sX) (H d) d) :
    ∃ (n m : ℕ) (f : H n ⟶ J.X), 2 ≤ n ∧ Stacks.ProjectiveBundle.IsLocallyProjectiveSpace f.left m := by
  have : Smooth sX := SmoothOfRelativeDimension.smooth 1 sX
  have : IsCurve k sX := Stacks.Chow.isCurve_of_smoothOfRelativeDimension_one sX
  have hdimX : topologicalKrullDim X ≤ 1 := (IsCurve.topologicalKrullDim_eq_one (k := k) (f := sX)).le
  have : GeometricallyIntegral sX := GeometricallyIntegral.of_geometricallyReduced_of_geometricallyIrreducible sX
  have := locallyOfFiniteType_jacobian sX hdim σ hσ J e
  obtain ⟨n, hn⟩ : ∃ n : ℕ, n = 2 * genus sX + 2 := ⟨_, rfl⟩
  obtain ⟨θ, hθ⟩ := Stacks.RigidifiedPicard.exists_degree_eq sX hdimX hdim σ hσ n
  exact ⟨n, _, _, by omega,
    Stacks.RigidifiedPicard.abelMorphismIsLocallyProjectiveSpace sX hdim σ hσ θ hθ (hH n) J e (by omega)⟩

/-- **IX.5.8, last sentence.** Let `X` be a smooth, proper, connected curve over an algebraically closed field, with a rational
point `σ`. Let `J` be its jacobian: the group scheme that represents the functor `Pic⁰`, rigidified at `σ`. Then the
fundamental group of `J` is the abelianization of `π₁(X)`, for all geometric points.

Differences from SGA: "connected" is written "geometrically irreducible"; for a smooth curve over an algebraically closed field
this is the same (`isCurve_of_smooth`). The condition `hdim` is automatic for a curve; it is part of the definition of the degree
in the Stacks library. -/
theorem nonempty_curve_jacobian_equiv (J : Grp (Over (Spec (.of k))))
    (e : yonedaGrp.obj J ≅ Stacks.RigidifiedPicard.functorZero sX hdim σ hσ) {Ω Ω' : Type u} [Field Ω] [IsSepClosed Ω]
    [Field Ω'] [IsSepClosed Ω'] (a : Spec (.of Ω) ⟶ X) (j : Spec (.of Ω') ⟶ J.X.left) :
    Nonempty (TopologicalAbelianization (ExposeV.etaleFundamentalGroup Ω a) ≃ₜ*
      ExposeV.etaleFundamentalGroup Ω' j) := by
  have : Smooth sX := SmoothOfRelativeDimension.smooth 1 sX
  have : IsCurve k sX := Stacks.Chow.isCurve_of_smoothOfRelativeDimension_one sX
  have hdimX : topologicalKrullDim X ≤ 1 := (IsCurve.topologicalKrullDim_eq_one (k := k) (f := sX)).le
  have : GeometricallyIntegral sX := GeometricallyIntegral.of_geometricallyReduced_of_geometricallyIrreducible sX
  have hproj: IsProjectiveMorphism sX := isProjectiveMorphism_of_isProper_of_isCurve k sX
  have HH := fun d ↦ (Stacks.Hilbert.exists_representsHilbertFunctorOfRank_of_isProjectiveMorphism (Over.mk sX) hproj d).some
  obtain ⟨H, ⟨hH⟩⟩ : ∃ H : ℕ → Over (Spec (.of k)),
      Nonempty (∀ d, Stacks.Hilbert.RepresentsHilbertFunctorOfRank (Over.mk sX) (H d) d) :=
    ⟨fun d ↦ (HH d).1, ⟨fun d ↦ (HH d).2⟩⟩
  obtain ⟨n, m, f, hn, hbun⟩ := exists_abelJacobi sX hdim σ hσ J e H hH
  have hJ := locallyOfFiniteType_jacobian sX hdim σ hσ J e
  obtain ⟨hprop, -, hirrH, -, -⟩ := Stacks.Hilbert.hilbertScheme_isProper_smooth_irreducible_dim sX H hH n
  have hsep : IsSeparated J.X.hom := isSeparated_hom_of_groupScheme_over_field J
  have hf : IsProper f.left := by
    have : IsProper (f.left ≫ J.X.hom) := by rw [Over.w]; exact hprop
    exact IsProper.of_comp f.left J.X.hom
  have hsurj : Surjective f.left := hbun.surjective
  have hconH : ConnectedSpace (H n).left := IrreducibleSpace.connectedSpace _
  have hconJ : ConnectedSpace J.X.left := f.left.surjective.connectedSpace f.left.continuous
  have hnoeth : IsLocallyNoetherian J.X.left := LocallyOfFiniteType.isLocallyNoetherian J.X.hom
  have hint : IsIntegral X := GeometricallyIntegral.isIntegral_of_subsingleton sX
  have hconX : ConnectedSpace X := IrreducibleSpace.connectedSpace _
  -- a geometric point of the symmetric power
  obtain ⟨z⟩ : Nonempty (H n).left := hirrH.toNonempty
  let K := AlgebraicClosure ((H n).left.residueField z)
  let s : Spec (.of K) ⟶ (H n).left :=
    Spec.map (CommRingCat.ofHom (algebraMap ((H n).left.residueField z) K)) ≫ (H n).left.fromSpecResidueField z
  obtain ⟨E₁⟩ := nonempty_symmetricPower_hilbert_equiv sX hH (n := n) (by omega) a s
  obtain ⟨E₂⟩ := nonempty_mulEquiv_of_isLocallyProjectiveSpace hbun s j
  exact ⟨E₁.trans E₂⟩

end Jacobian

end SymmetricPower

end SGA.SGA1.ExposeXI
