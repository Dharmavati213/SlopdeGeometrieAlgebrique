/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA2.ExposeV.SurjectiveScalarChange
import SGA.SGA2.ExposeXII.RelativeDepthVanishing

/-!
# SGA 2, Exposé XII, 1.3: (i) ⇔ (iii) for any projective scheme over a field

Let `X` be proper over a field `k`, `L` an ample invertible module and `F` coherent. Then
`Hⁱ(X, F ⊗ L^m) = 0` for `m` small if and only if `Hⁱ_x(F_x) = 0` for every closed point `x`
(`cohomologyVanishingStatement`).

A power `L^d` embeds `X` in some `ℙʳ_k`. The exponents `m` are split into residue classes modulo `d`, and the
result on `ℙʳ_k` is applied to the direct images of the modules `F ⊗ L^(-b)`, `0 ≤ b < d`.
-/

noncomputable section

universe u

open CategoryTheory Limits Opposite TopologicalSpace AlgebraicGeometry IsLocalRing

namespace SGA.SGA2.ExposeXII

open Stacks.Divisors (twistPow)
open Stacks.Algebraization (tensorPowScheme)
open Stacks.AmpleProjectiveImmersion (projectiveSpaceTwistingSheaf)

section Stalk

/-- `Hⁱ_x(F_x) = 0`. -/
def HasZeroLocalCohomologyAt {X : Scheme.{u}} (F : X.Modules) (i : ℕ) (x : X) : Prop :=
  IsZero ((_root_.localCohomology (maximalIdeal (X.presheaf.stalk x)) i).obj
    (ModuleCat.of (X.presheaf.stalk x) (F.presheaf.stalk x)))

variable {X P : Scheme.{u}}

theorem hasZeroLocalCohomologyAt_congr {F G : X.Modules} {x : X}
    (e : (F.presheaf.stalk x) ≃ₗ[X.presheaf.stalk x] (G.presheaf.stalk x)) (i : ℕ) :
    HasZeroLocalCohomologyAt F i x ↔ HasZeroLocalCohomologyAt G i x :=
  ((_root_.localCohomology (maximalIdeal (X.presheaf.stalk x)) i).mapIso
    (LinearEquiv.toModuleIso e)).isZero_iff

/-- The condition `Hⁱ_x(F_x) = 0` does not change under direct image by a closed immersion. -/
theorem hasZeroLocalCohomologyAt_pushforward [IsLocallyNoetherian X] [IsLocallyNoetherian P]
    (ι : X ⟶ P) [IsClosedImmersion ι] (F : X.Modules) (i : ℕ) (x : X) :
    HasZeroLocalCohomologyAt ((Scheme.Modules.pushforward ι).obj F) i (ι x) ↔
      HasZeroLocalCohomologyAt F i x := by
  let σ : P.presheaf.stalk (ι x) →+* X.presheaf.stalk x := (ι.stalkMap x).hom
  have hσ : Function.Surjective σ := ι.stalkMap_surjective x
  let M : ModuleCat.{u} (X.presheaf.stalk x) := ModuleCat.of _ (F.presheaf.stalk x)
  let e : ((Scheme.Modules.pushforward ι).obj F).presheaf.stalk (ι x) ≃ₗ[P.presheaf.stalk (ι x)]
      ((ModuleCat.restrictScalars σ).obj M) :=
    { pushforwardStalkAddEquiv ι F x with map_smul' := pushforwardStalkAddEquiv_smul ι F x }
  refine (((_root_.localCohomology (maximalIdeal (P.presheaf.stalk (ι x))) i).mapIso
    (LinearEquiv.toModuleIso e) ≪≫
      ExposeV.localRing_localCohomologyScalarChangeIso σ hσ M i).isZero_iff).trans ?_
  let H : ModuleCat.{u} (X.presheaf.stalk x) :=
    (_root_.localCohomology (maximalIdeal (X.presheaf.stalk x)) i).obj M
  have h1 : IsZero ((ModuleCat.restrictScalars σ).obj H) ↔ Subsingleton H :=
    ModuleCat.isZero_iff_subsingleton
  have h2 : IsZero H ↔ Subsingleton H := ModuleCat.isZero_iff_subsingleton
  exact h1.trans h2.symm

/-- The points of a closed subscheme are enough to check that `Hⁱ_y = 0` at the closed points. -/
theorem forall_hasZeroLocalCohomologyAt_pushforward [IsLocallyNoetherian X] [IsLocallyNoetherian P]
    (ι : X ⟶ P) [IsClosedImmersion ι] (F : X.Modules) (i : ℕ) :
    (∀ y : P, IsClosed ({y} : Set P) →
      HasZeroLocalCohomologyAt ((Scheme.Modules.pushforward ι).obj F) i y) ↔
      ∀ x : X, IsClosed ({x} : Set X) → HasZeroLocalCohomologyAt F i x := by
  refine ⟨fun h x hx ↦ ?_, fun h y hy ↦ ?_⟩
  · rw [← hasZeroLocalCohomologyAt_pushforward ι]
    refine h (ι x) ?_
    rw [← Set.image_singleton]
    exact ι.isClosedEmbedding.isClosedMap _ hx
  · by_cases hyr : y ∈ Set.range ι
    · obtain ⟨x, rfl⟩ := hyr
      rw [hasZeroLocalCohomologyAt_pushforward ι]
      refine h x ?_
      have : ({x} : Set X) = ι ⁻¹' {ι x} := by
        ext z
        exact ι.isClosedEmbedding.injective.eq_iff.symm
      rw [this]
      exact hy.preimage ι.continuous
    · have := subsingleton_stalk_pushforward_of_notMem_range ι F y hyr
      exact Functor.map_isZero _ (ModuleCat.isZero_of_subsingleton _)

end Stalk

section Residue

variable {X P : Scheme.{u}} (ι : X ⟶ P) [IsClosedImmersion ι] (L : X.Modules)
  [Stacks.Ample.IsInvertibleModule X L] (M : P.Modules) [Stacks.Ample.IsInvertibleModule P M] (d : ℕ)
  (e : Stacks.Ample.tensorPowModule X L (d : ℤ) ≅ (Scheme.Modules.pullback ι).obj M)

include e in
/-- `Hⁱ(X, F ⊗ L^(-b - dq)) = 0` if and only if `Hⁱ(P, i_*(F ⊗ L^(-b)) ⊗ M^(-q)) = 0`. -/
theorem isZero_Hgroup_twistPow_iff (F : X.Modules) [IsLocallyNoetherian X]
    [SheafOfModules.IsCoherent F] (i b q : ℕ) :
    IsZero (Hgroup X.ringCatSheaf ⊤ i (twistPow L F (-(b : ℤ) + -((d : ℤ) * q)))) ↔
      IsZero (Hgroup P.ringCatSheaf ⊤ i (twistPow M
        ((Scheme.Modules.pushforward ι).obj (twistPow L F (-(b : ℤ)))) (-(q : ℤ)))) := by
  let G : X.Modules := twistPow L F (-(b : ℤ))
  have hG : G.IsQuasicoherent := Stacks.Divisors.isQuasicoherent_twistPow L F (-(b : ℤ))
  let N : X.Modules := (Scheme.Modules.pullback ι).obj (tensorPowScheme P M (-(q : ℤ)))
  have hN : Stacks.Ample.IsInvertibleModule X N :=
    have := Stacks.Algebraization.isInvertibleModule_tensorPowScheme P M (-(q : ℤ))
    Stacks.InvertiblePullback.isInvertibleModule_pullback ι _
  have hNq : N.IsQuasicoherent := Stacks.AmpleGlobalGeneration.isQuasicoherent_of_isInvertibleModule N
  have hqc : (Stacks.RelativeVeryAmple.tensorModules X G N).IsQuasicoherent :=
    @AlgebraicGeometry.tensorSheaf_isQuasicoherent X.toRingedSpace _ _ hG hNq
  exact ((Hfunctor X.ringCatSheaf ⊤ i).mapIso (twistPowSplitIso ι L M d e F b q) ≪≫
    Stacks.AffineCohomologyPushforward.cohomologyPushforwardIsoApp ι i
      (Stacks.RelativeVeryAmple.tensorModules X G N) ≪≫
    (Hfunctor P.ringCatSheaf ⊤ i).mapIso
      (Stacks.AffineProjectionFormula.closedImmersionProjectionFormulaIso ι G
        (tensorPowScheme P M (-(q : ℤ)))).symm).isZero_iff

end Residue

/-- `Hⁱ = 0` in the two models of the cohomology over a field. -/
theorem isZero_cohomologyOverField_iff (k : Type u) [Field k] {X : Scheme.{u}}
    (f : X ⟶ Spec (.of k)) (F : X.Modules) (i : ℕ) :
    IsZero (cohomologyOverField k f F i) ↔ IsZero (Hgroup X.ringCatSheaf ⊤ i F) := by
  rw [ModuleCat.isZero_iff_subsingleton, AddCommGrpCat.isZero_iff_subsingleton]
  exact (cohomologyOverFieldAddEquivHgroup k f F i).toEquiv.subsingleton_congr

/-- **XII.1.3**, (i) ⇔ (iii), for every proper scheme over a field with an ample invertible module (in SGA:
every projective scheme). -/
theorem cohomologyVanishingStatement : CohomologyVanishingStatement.{u} := by
  intro k _ X f _ L _ hL F _ i
  obtain ⟨d, hd, hall⟩ := open Stacks.AlgebraicGeometry.RelativeSerreVanishing in
    exists_isClosedImmersion_projectiveSpaceOver_of_isAmple f L hL
  obtain ⟨r, ι, hι, -, ⟨e⟩⟩ := hall d le_rfl
  let P := projectiveSpaceOver r (Spec (CommRingCat.of k))
  have hP : IsLocallyNoetherian P :=
    LocallyOfFiniteType.isLocallyNoetherian (projectiveSpaceToSpec k r)
  have hX : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  have hFq : F.IsQuasicoherent := _root_.isQuasicoherent_of_isCoherent F
  let M : P.Modules := projectiveTwist k r
  -- the result on projective space, for one residue class
  have key (b : ℕ) : (∃ m₀ : ℤ, ∀ m ≤ m₀, IsZero (Hgroup P.ringCatSheaf ⊤ i (twistPow M
      ((Scheme.Modules.pushforward ι).obj (twistPow L F (-(b : ℤ)))) m))) ↔
      ∀ x : X, IsClosed ({x} : Set X) → HasZeroLocalCohomologyAt F i x := by
    have : SheafOfModules.IsCoherent (twistPow L F (-(b : ℤ))) :=
      Stacks.Divisors.isCoherent_twistPow L F _
    have : SheafOfModules.IsCoherent
        ((Scheme.Modules.pushforward ι).obj (twistPow L F (-(b : ℤ)))) :=
      AlgebraicGeometry.isCoherent_pushforward_of_isClosedImmersion ι _
    have h1 := exists_isZero_projectiveTwist_iff_localCohomology_all k r
      ((Scheme.Modules.pushforward ι).obj (twistPow L F (-(b : ℤ)))) i
    simp only [isZero_cohomologyOverField_iff] at h1
    refine h1.trans ((forall_hasZeroLocalCohomologyAt_pushforward ι _ i).trans ?_)
    exact forall₂_congr fun x _ ↦ hasZeroLocalCohomologyAt_congr (twistPowStalkEquiv L F _ x) i
  have hgoal (m : ℤ) : IsZero (cohomologyOverField k f
      (Stacks.Cohomology.TwistedGradedModule.twist X L F m) i) ↔
      IsZero (Hgroup X.ringCatSheaf ⊤ i (twistPow L F m)) := isZero_cohomologyOverField_iff k f _ i
  simp only [hgoal]
  constructor
  · rintro ⟨m₀, hm₀⟩
    refine (key 0).mp ⟨min m₀ 0, fun m hm ↦ ?_⟩
    obtain ⟨q, rfl⟩ : ∃ q : ℕ, m = -(q : ℤ) := ⟨(-m).toNat, by omega⟩
    refine (isZero_Hgroup_twistPow_iff ι L M d e F i 0 q).mp (hm₀ _ ?_)
    have h1 : (1 : ℤ) * q ≤ (d : ℤ) * q := by
      refine mul_le_mul_of_nonneg_right ?_ (by omega)
      exact_mod_cast hd
    have := hm.trans (min_le_left _ _)
    push_cast
    linarith
  · intro h
    choose m₀ hm₀ using fun b : Fin d ↦ (key b).mpr h
    let Q : ℕ := Finset.univ.sup fun b : Fin d ↦ (-(m₀ b)).toNat
    refine ⟨-((d * (Q + 1) : ℕ) : ℤ), fun m hm ↦ ?_⟩
    obtain ⟨N, rfl⟩ : ∃ N : ℕ, m = -(N : ℤ) := ⟨(-m).toNat, by omega⟩
    have hN : d * (Q + 1) ≤ N := by omega
    let b : Fin d := ⟨N % d, Nat.mod_lt _ hd⟩
    have hQ : Q ≤ N / d := (Nat.le_succ Q).trans ((Nat.le_div_iff_mul_le hd).mpr (by
      rw [mul_comm]
      exact hN))
    have hle : (-(m₀ b)).toNat ≤ N / d :=
      (Finset.le_sup (f := fun b : Fin d ↦ (-(m₀ b)).toNat) (Finset.mem_univ b)).trans hQ
    have h := (isZero_Hgroup_twistPow_iff ι L M d e F i b (N / d)).mpr (hm₀ b _ (by omega))
    have hNd : -((b : ℕ) : ℤ) + -((d : ℤ) * ((N / d : ℕ) : ℤ)) = -(N : ℤ) := by
      have := Nat.mod_add_div N d
      have h' : ((N % d : ℕ) : ℤ) + (d : ℤ) * ((N / d : ℕ) : ℤ) = (N : ℤ) := by exact_mod_cast this
      simp only [b]
      linarith
    rwa [hNd] at h

end SGA.SGA2.ExposeXII
