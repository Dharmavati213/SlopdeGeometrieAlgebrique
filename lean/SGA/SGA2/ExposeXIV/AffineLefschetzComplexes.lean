/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA2.ExposeXIV.AffineLefschetzStatement
import SGA.SGA2.ExposeXIV.EtaleDepthComplexes
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.ProperCohomologicalDimension.Devissage
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.CohomologicalDimension.SupportedSheaves

/-!
# SGA 2, XIV.3.7 (ii) ⇒ (i) for complexes

SGA proves XIV.3.7 (ii) ⇒ (i) with the spectral sequence `Hᵖ(X₁, ℋ^q(F)) ⇒ H^{p+q}(X₁, F)`. Only a vanishing
criterion is used, and it follows from the truncation triangles `τ_{≤a} K → K → τ_{≥a+1} K`, one degree at a time.

* `subsingleton_etaleDerivedCohomology_of_isGE`: if `Hⁱ(X, ℋ^q(K)[-q]) = 0` for all `q` and all `i > N`, and `K` is
  bounded below, then `Hⁱ(X, K) = 0` for `i > N`.
* `subsingleton_etaleDerivedCohomology_of_pointDelta_le`: XIV.3.7, (ii) ⇒ (i), from `AffineLefschetzStatement`.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry Stacks.EtaleCohomology Pretriangulated

attribute [local instance] HasDerivedCategory.standard

namespace SGA.SGA2.ExposeXIV

section Devissage

variable {X : Scheme.{u}}

/-- `Hⁱ(X, -)` is zero on the middle term of a distinguished triangle if it is zero on the two other terms. -/
theorem subsingleton_etaleDerivedCohomology_of_distTriang (T : Triangle (EtaleDerived X))
    (hT : T ∈ distTriang _) (i : ℤ) (h₁ : Subsingleton (etaleDerivedCohomology.{u, 0} X i T.obj₁))
    (h₃ : Subsingleton (etaleDerivedCohomology.{u, 0} X i T.obj₃)) :
    Subsingleton (etaleDerivedCohomology.{u, 0} X i T.obj₂) := by
  have h : ∀ z : etaleDerivedCohomology.{u, 0} X i T.obj₂, z = 0 := by
    intro z
    obtain ⟨w, hw⟩ := Triangle.coyoneda_exact₂ T hT z (Subsingleton.elim _ _)
    rw [hw, Subsingleton.elim w 0, zero_comp]
  exact ⟨fun x y ↦ by rw [h x, h y]⟩

/-- `Hⁱ(X, M[-q]) = H^{i-q}(X, M)` for a sheaf `M`; it is zero if `i < q`. -/
theorem subsingleton_etaleDerivedCohomology_single (M : Sheaf X.smallEtaleTopology AddCommGrpCat.{u + 1})
    (q i : ℤ) (h : ∀ p : ℕ, (p : ℤ) = i - q → Subsingleton (Sheaf.H.{u + 1} M p)) :
    Subsingleton (etaleDerivedCohomology.{u, 0} X i ((DerivedCategory.singleFunctor _ q).obj M)) := by
  by_cases hiq : i < q
  · have hZ : DerivedCategory.TStructure.t.IsLE (etaleConstantIntegers.{u, 0} X i) i :=
      isLE_etaleConstantIntegers X i
    have hM : DerivedCategory.TStructure.t.IsGE ((DerivedCategory.singleFunctor _ q).obj M) q :=
      inferInstanceAs (DerivedCategory.IsGE _ q)
    exact ⟨fun x y ↦ by
      rw [DerivedCategory.TStructure.t.zero_of_isLE_of_isGE x i q hiq hZ hM,
        DerivedCategory.TStructure.t.zero_of_isLE_of_isGE y i q hiq hZ hM]⟩
  · obtain ⟨p, rfl⟩ : ∃ p : ℕ, i = q + p := ⟨(i - q).toNat, by lia⟩
    have hM := (subsingleton_sheafH_iff_etaleDerivedCohomology.{u, 0} X M p).1 (h p (by lia))
    let e : ((DerivedCategory.singleFunctor _ q).obj M)⟦q + (p : ℤ)⟧ ≅
        ((DerivedCategory.singleFunctor _ 0).obj M)⟦(p : ℤ)⟧ :=
      ((DerivedCategory.singleFunctors _).shiftIso (q + p) (-p) q (by lia)).app M ≪≫
        (((DerivedCategory.singleFunctors _).shiftIso p (-p) 0 (by lia)).app M).symm
    rw [(etaleDerivedCohomologyEquivShiftedHom.{u, 0} X p _).toEquiv.subsingleton_congr] at hM
    rw [(etaleDerivedCohomologyEquivShiftedHom.{u, 0} X (q + p) _).toEquiv.subsingleton_congr]
    exact (Iso.homCongr (Iso.refl _) e).subsingleton_congr.2 hM

/-- The condition "`Hⁱ(X, ℋ^q(K)[-q]) = 0` for all `q` and all `i > N`". -/
def CohomologySheavesVanish (N : ℤ) (K : EtaleDerived X) : Prop :=
  ∀ q i : ℤ, N < i → Subsingleton (etaleDerivedCohomology.{u, 0} X i
    ((DerivedCategory.singleFunctor _ q).obj ((DerivedCategory.homologyFunctor _ q).obj K)))

/-- The condition for one degree `q` only depends on `ℋ^q` up to isomorphism, and holds if `ℋ^q = 0`. -/
theorem subsingleton_single_homology_of_iso {K L : EtaleDerived X} (q i : ℤ)
    (e : (DerivedCategory.homologyFunctor _ q).obj K ≅ (DerivedCategory.homologyFunctor _ q).obj L)
    (h : Subsingleton (etaleDerivedCohomology.{u, 0} X i
      ((DerivedCategory.singleFunctor _ q).obj ((DerivedCategory.homologyFunctor _ q).obj L)))) :
    Subsingleton (etaleDerivedCohomology.{u, 0} X i
      ((DerivedCategory.singleFunctor _ q).obj ((DerivedCategory.homologyFunctor _ q).obj K))) :=
  (Iso.homCongr (Iso.refl _) ((DerivedCategory.singleFunctor _ q).mapIso e)).subsingleton_congr.2 h

theorem subsingleton_single_of_isZero {M : Sheaf X.smallEtaleTopology AddCommGrpCat.{u + 1}} (hM : IsZero M)
    (q i : ℤ) :
    Subsingleton (etaleDerivedCohomology.{u, 0} X i ((DerivedCategory.singleFunctor _ q).obj M)) :=
  ⟨fun x y ↦ ((DerivedCategory.singleFunctor _ q).map_isZero hM).eq_of_tgt x y⟩

/-- The truncation `τ_{≤a} K` keeps the condition. -/
theorem CohomologySheavesVanish.truncLE {N : ℤ} {K : EtaleDerived X} (h : CohomologySheavesVanish N K)
    (a : ℤ) : CohomologySheavesVanish N ((DerivedCategory.TStructure.t.truncLE a).obj K) := by
  intro q i hi
  by_cases hq : q ≤ a
  · have := isIso_homology_truncLE K a q hq
    exact subsingleton_single_homology_of_iso q i (asIso ((DerivedCategory.homologyFunctor _ q).map
      ((DerivedCategory.TStructure.t.truncLEι a).app K))) (h q i hi)
  · exact subsingleton_single_of_isZero
      (DerivedCategory.isZero_of_isLE ((DerivedCategory.TStructure.t.truncLE a).obj K) a q (by lia)) q i

/-- The truncation `τ_{≥a} K` keeps the condition. -/
theorem CohomologySheavesVanish.truncGE {N : ℤ} {K : EtaleDerived X} (h : CohomologySheavesVanish N K)
    (a : ℤ) : CohomologySheavesVanish N ((DerivedCategory.TStructure.t.truncGE a).obj K) := by
  intro q i hi
  by_cases hq : a ≤ q
  · have := isIso_homology_truncGE K a q hq
    exact subsingleton_single_homology_of_iso q i (asIso ((DerivedCategory.homologyFunctor _ q).map
      ((DerivedCategory.TStructure.t.truncGEπ a).app K))).symm (h q i hi)
  · exact subsingleton_single_of_isZero
      (DerivedCategory.isZero_of_isGE ((DerivedCategory.TStructure.t.truncGE a).obj K) a q (by lia)) q i

/-- The vanishing for complexes in degrees `[a, a + k]`, by induction on `k`. -/
theorem subsingleton_etaleDerivedCohomology_of_bounded (N : ℤ) :
    ∀ (k : ℕ) (a : ℤ) (K : EtaleDerived X), K.IsGE a → K.IsLE (a + k) → CohomologySheavesVanish N K →
      ∀ i : ℤ, N < i → Subsingleton (etaleDerivedCohomology.{u, 0} X i K) := by
  intro k
  induction k with
  | zero =>
    intro a K hGE hLE hK i hi
    have : K.IsLE a := DerivedCategory.TStructure.t.isLE_of_le K (a + ((0 : ℕ) : ℤ)) a (by lia)
    obtain ⟨M, ⟨e⟩⟩ := DerivedCategory.exists_iso_singleFunctor_obj_of_isGE_of_isLE K a
    let e' : (DerivedCategory.singleFunctor _ a).obj ((DerivedCategory.homologyFunctor _ a).obj K) ≅ K :=
      (DerivedCategory.singleFunctor _ a).mapIso ((DerivedCategory.homologyFunctor _ a).mapIso e ≪≫
        (DerivedCategory.singleFunctorCompHomologyFunctorIso _ a).app M) ≪≫ e.symm
    exact (Iso.homCongr (Iso.refl _) e').subsingleton_congr.1 (hK a i hi)
  | succ k ih =>
    intro a K hGE hLE hK i hi
    have hT := DerivedCategory.TStructure.t.triangleLEGE_distinguished a (a + 1) rfl K
    refine subsingleton_etaleDerivedCohomology_of_distTriang _ hT i ?_ ?_
    · exact ih a _ inferInstance
        (DerivedCategory.TStructure.t.isLE_of_le _ a (a + (k : ℤ)) (by lia)) (hK.truncLE a) i hi
    · have hb : ((DerivedCategory.TStructure.t.truncGE (a + 1)).obj K).IsLE (a + 1 + (k : ℤ)) :=
        DerivedCategory.TStructure.t.isLE_of_le _ (a + ((k + 1 : ℕ) : ℤ)) (a + 1 + (k : ℤ))
          (by push_cast; lia)
      exact ih (a + 1) _ inferInstance hb (hK.truncGE (a + 1)) i hi

/-- **The spectral sequence `Hᵖ(X, ℋ^q(K)) ⇒ H^{p+q}(X, K)` as a vanishing criterion.** Let `K` be bounded below.
If `Hⁱ(X, ℋ^q(K)[-q]) = H^{i-q}(X, ℋ^q(K))` is zero for all `q` and all `i > N`, then `Hⁱ(X, K) = 0` for
`i > N`. -/
theorem subsingleton_etaleDerivedCohomology_of_isGE (N a : ℤ) (K : EtaleDerived X) [K.IsGE a]
    (hK : CohomologySheavesVanish N K) (i : ℤ) (hi : N < i) :
    Subsingleton (etaleDerivedCohomology.{u, 0} X i K) := by
  let b := max a i
  have hT := DerivedCategory.TStructure.t.triangleLEGE_distinguished b (b + 1) rfl K
  refine subsingleton_etaleDerivedCohomology_of_distTriang _ hT i ?_ ?_
  · have hb : ((DerivedCategory.TStructure.t.truncLE b).obj K).IsLE (a + ((b - a).toNat : ℕ)) :=
      DerivedCategory.TStructure.t.isLE_of_le _ b _ (by lia)
    exact subsingleton_etaleDerivedCohomology_of_bounded N _ a _ inferInstance hb (hK.truncLE b) i hi
  · have hZ : DerivedCategory.TStructure.t.IsLE (etaleConstantIntegers.{u, 0} X i) i :=
      isLE_etaleConstantIntegers X i
    have hC : DerivedCategory.TStructure.t.IsGE ((DerivedCategory.TStructure.t.truncGE (b + 1)).obj K)
        (b + 1) := inferInstance
    exact ⟨fun x y ↦ by
      rw [DerivedCategory.TStructure.t.zero_of_isLE_of_isGE x i (b + 1) (by lia) hZ hC,
        DerivedCategory.TStructure.t.zero_of_isLE_of_isGE y i (b + 1) (by lia) hZ hC]⟩

end Devissage

/-- A sheaf whose geometric stalks are all zero is zero. -/
theorem isZero_of_smallEtaleSupport_eq_empty {X : Scheme.{u}}
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u + 1}) (hF : smallEtaleSupport F = ∅) : IsZero F := by
  refine isZero_of_forall_isZero_smallEtaleStalkAb F fun s ↦ ?_
  by_contra h
  have hs : s.hom (IsLocalRing.closedPoint s.residueField) ∈ smallEtaleSupport F := by
    have hpt : s.hom default = s.hom (IsLocalRing.closedPoint s.residueField) :=
      congrArg s.hom (Subsingleton.elim _ _)
    exact hpt ▸ ⟨s, rfl, h⟩
  rw [hF] at hs
  exact hs

/-- **XIV.3.7, (ii) ⇒ (i)**, for complexes, assuming the affine Lefschetz theorem XIV.3.1
(`AffineLefschetzStatement`, which SGA takes from SGA 4 XIX 6.1 bis, proved there with resolution of
singularities). Let `S = Spec A` be strictly local, excellent, of characteristic zero, `f : X ⟶ S` locally of finite
type, and `K` a complex on `X` with degrees bounded below (`K.IsGE a`) whose cohomology sheaves `ℋ^j(K)` are torsion.
Suppose (ii): if a geometric stalk of `ℋ^j(K)` at a point `x` is not zero, then `δ(x) ≤ n - j`; since `δ(x) ≥ 0`
this is written `j ≤ n` and `δ(x) ≤ (n - j).toNat`. Then (i): `Hⁱ(X₁, K) = 0` for `i > n` and every affine scheme
`X₁` étale over `X`.

How this differs from SGA: SGA takes a complex of sheaves of `ℤ/mℤ`-modules (`m` a power of a prime) with
constructible cohomology. Here `K` is an object of the derived category of abelian sheaves, and its cohomology
sheaves need only be torsion. To get SGA's case from this one, one needs that the cohomology of a complex of
`ℤ/mℤ`-modules is the same among abelian sheaves; this is not formalized here. -/
theorem subsingleton_etaleDerivedCohomology_of_pointDelta_le (hL : AffineLefschetzStatement.{u})
    (A : CommRingCat.{u}) [StrictlyHenselianLocalRing A] [Algebra ℚ A] (hA : IsExcellent A) {X : Scheme.{u}}
    (f : X ⟶ Spec A) [LocallyOfFiniteType f] (K : EtaleDerived X) (a : ℤ) [K.IsGE a]
    (hK : ∀ j : ℤ, Stacks.Torsion.torsionSheafProperty X.smallEtaleTopology
      ((DerivedCategory.homologyFunctor _ j).obj K))
    (n : ℤ) (hn : ∀ j : ℤ, ∀ x ∈ smallEtaleSupport ((DerivedCategory.homologyFunctor _ j).obj K),
      j ≤ n ∧ pointDelta f x ≤ (n - j).toNat)
    {X₁ : Scheme.{u}} [IsAffine X₁] (g : X₁ ⟶ X) [Etale g] (i : ℤ) (hi : n < i) :
    Subsingleton (etaleDerivedCohomology.{u, 0} X₁ i ((etaleAbelianDerivedInverseImage.{u, 0} g).obj K)) := by
  have : ((etaleAbelianDerivedInverseImage.{u, 0} g).obj K).IsGE a := isGE_derivedInverseImage g K a inferInstance
  refine subsingleton_etaleDerivedCohomology_of_isGE n a _ (fun q i hi ↦ ?_) i hi
  -- `ℋ^q(g^* K) = g^* ℋ^q(K)`
  let e : (DerivedCategory.homologyFunctor _ q).obj ((etaleAbelianDerivedInverseImage.{u, 0} g).obj K) ≅
      (smallEtalePullbackAb g).obj ((DerivedCategory.homologyFunctor _ q).obj K) :=
    (Functor.mapDerivedCategoryHomologyFunctorIso (etaleAbelianInverseImage.{u, 0} g) q).app K ≪≫
      (Scheme.etalePullbackAbIsoSmallEtalePullbackAb g).app _
  refine (Iso.homCongr (Iso.refl _) ((DerivedCategory.singleFunctor _ q).mapIso e)).subsingleton_congr.2 ?_
  by_cases hq : q ≤ n
  · refine subsingleton_etaleDerivedCohomology_single _ q i fun p hp ↦ ?_
    refine subsingleton_sheafH_of_pointDelta_le hL A hA f _ (hK q) (n - q).toNat
      (fun x hx ↦ (hn q x hx).2) g p (by lia)
  · -- the support of `ℋ^q(K)` is empty, so `ℋ^q(K) = 0`
    have hempty : smallEtaleSupport ((DerivedCategory.homologyFunctor _ q).obj K) = ∅ :=
      Set.eq_empty_of_forall_notMem fun x hx ↦ hq (hn q x hx).1
    exact subsingleton_single_of_isZero
      ((smallEtalePullbackAb g).map_isZero (isZero_of_smallEtaleSupport_eq_empty _ hempty)) q i

end SGA.SGA2.ExposeXIV
