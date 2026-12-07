/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.Etale.AbelianSheaves
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.TorsionEtaleCohomology
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.TorsionHigherDirectImage
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.TorsionInverseImage

/-!
# SGA 4, Exposé IX, 1.1 and 1.2: torsion sheaves on the étale site

SGA works in any topos. Here: the étale site of a scheme `X`.

* 1.1: `IsTorsionFor L F` says that the abelian sheaf `F` is torsion for a set `L` of primes: each
  section is killed, locally, by some `n > 0` with all prime factors in `L`. For `L` the set of all
  primes this is Stacks' `torsionSheafProperty` (`isTorsionFor_univ_iff`).
* 1.2 (ii) and the first part of (iii): `F` is torsion for `L` if and only if `F(U)` is, for all
  quasi-compact étale `U` (`isTorsionFor_iff_of_compactSpace`).
* 1.2 (iv), (v) when `L` is the set of all primes: inverse images and higher direct images of
  torsion sheaves are torsion (`torsion_inverseImage`, `torsion_higherDirectImage`).

Missing: (i); the second part of (iii); (iv) and (v) for a set of primes.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry AlgebraicGeometry.Scheme Opposite

namespace SGA.SGA4.ExposeIX

variable {X : Scheme.{u}}

/-- `n` is a positive integer with all prime factors in `L`. -/
def IsNumberFor (L : Set ℕ) (n : ℕ) : Prop := 0 < n ∧ ∀ q, q.Prime → q ∣ n → q ∈ L

theorem IsNumberFor.one (L : Set ℕ) : IsNumberFor L 1 :=
  ⟨one_pos, fun _ hq h => absurd (Nat.dvd_one.1 h) hq.one_lt.ne'⟩

theorem IsNumberFor.mul {L : Set ℕ} {m n : ℕ} (hm : IsNumberFor L m) (hn : IsNumberFor L n) :
    IsNumberFor L (m * n) :=
  ⟨Nat.mul_pos hm.1 hn.1, fun q hq h => (hq.dvd_mul.1 h).elim (hm.2 q hq) (hn.2 q hq)⟩

theorem IsNumberFor.prod {L : Set ℕ} {ι : Type*} (t : Finset ι) (n : ι → ℕ)
    (h : ∀ i ∈ t, IsNumberFor L (n i)) : IsNumberFor L (∏ i ∈ t, n i) :=
  Finset.prod_induction n (IsNumberFor L) (fun _ _ => .mul) (.one L) h

/-- IX.1.1: `F` is a torsion sheaf for the set of primes `L`: each section is killed, locally, by a
positive integer with all prime factors in `L`. (SGA says that `F` is the colimit of its subsheaves
killed by such integers, which is the same.) -/
def IsTorsionFor (L : Set ℕ) (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u + 1}) : Prop :=
  ∀ (U : X.Etale) (x : F.obj.obj (op U)), ∃ R ∈ X.smallEtaleTopology U,
    ∀ (V : X.Etale) (f : V ⟶ U), R f → ∃ n, IsNumberFor L n ∧ n • F.obj.map f.op x = 0

variable (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u + 1}) (L : Set ℕ)

/-- For the set of all primes, this is Stacks' notion of a torsion sheaf. -/
theorem isTorsionFor_univ_iff :
    IsTorsionFor Set.univ F ↔ Stacks.Torsion.torsionSheafProperty X.smallEtaleTopology F := by
  refine forall_congr' fun U => forall_congr' fun x => exists_congr fun R => and_congr Iff.rfl ?_
  refine forall_congr' fun V => forall_congr' fun f => imp_congr Iff.rfl (exists_congr fun n => ?_)
  exact and_congr ⟨fun h => h.1, fun h => ⟨h, fun _ _ _ => trivial⟩⟩ Iff.rfl

variable {F L}

/-- IX.1.2 (ii): if `F` is a torsion sheaf for `L` and `U` is quasi-compact, each section of `F`
on `U` is killed by a positive integer with all prime factors in `L`. -/
theorem IsTorsionFor.exists_nsmul_eq_zero (hF : IsTorsionFor L F) (U : X.Etale)
    [CompactSpace U.left] (x : F.obj.obj (op U)) : ∃ n, IsNumberFor L n ∧ n • x = 0 := by
  obtain ⟨R, hR, h⟩ := hF U x
  -- the covering `R` as a family
  let ι := Σ V : X.Etale, { f : V ⟶ U // R f }
  let f : ∀ i : ι, i.1 ⟶ U := fun i => i.2.1
  have hf : Sieve.ofArrows _ f ∈ X.smallEtaleTopology U := by
    refine X.smallEtaleTopology.superset_covering ?_ hR
    intro V g hg
    exact ⟨V, 𝟙 V, g, ⟨(⟨V, g, hg⟩ : ι)⟩, Category.id_comp g⟩
  rw [ofArrows_mem_smallEtaleTopology_iff] at hf
  have hopen : ∀ i, IsOpen (Set.range (f i).left) := fun i => (f i).left.isOpenMap.isOpen_range
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover _ hopen hf.ge
  have ht' : Sieve.ofArrows _ (fun i : t => f i) ∈ X.smallEtaleTopology U := by
    rw [ofArrows_mem_smallEtaleTopology_iff]
    refine Set.eq_univ_of_univ_subset (ht.trans ?_)
    simp only [Set.iUnion_subset_iff]
    exact fun i hi => Set.subset_iUnion_of_subset ⟨i, hi⟩ subset_rfl
  choose n hn hnx using fun i : ι => h i.1 i.2.1 i.2.2
  refine ⟨∏ i ∈ t, n i, .prod t n fun i _ => hn i, ?_⟩
  refine (Sheaf.isSeparated F) U _ ht' _ _ ?_
  rintro V _ ⟨_, a, _, ⟨⟨i, hi⟩⟩, rfl⟩
  have h1 : F.obj.map (f i).op ((∏ i ∈ t, n i) • x) = 0 := by
    have hi' : n i • F.obj.map (f i).op x = 0 := hnx i
    obtain ⟨k, hk⟩ := Finset.dvd_prod_of_mem n hi
    rw [map_nsmul, hk, mul_nsmul, hi', smul_zero]
  have h2 : F.obj.map (a ≫ f i).op ((∏ i ∈ t, n i) • x) = 0 := by
    rw [op_comp, Functor.map_comp, ConcreteCategory.comp_apply, h1, map_zero]
  rw [map_zero]
  exact h2

/-- IX.1.2 (ii) and first part of (iii): `F` is a torsion sheaf for `L` if and only if, for each
quasi-compact étale `U`, each section on `U` is killed by a positive integer with all prime factors
in `L`. -/
theorem isTorsionFor_iff_of_compactSpace :
    IsTorsionFor L F ↔ ∀ (U : X.Etale) [CompactSpace U.left] (x : F.obj.obj (op U)),
      ∃ n, IsNumberFor L n ∧ n • x = 0 := by
  refine ⟨fun h U _ x => h.exists_nsmul_eq_zero U x, fun h U x => ?_⟩
  let 𝒰 := U.left.affineCover
  let W : 𝒰.I₀ → X.Etale := fun i => Scheme.Etale.mk (𝒰.f i ≫ U.hom)
  let g : ∀ i, W i ⟶ U := fun i => MorphismProperty.Over.homMk (𝒰.f i) rfl
  refine ⟨Sieve.ofArrows W g, ?_, ?_⟩
  · rw [ofArrows_mem_smallEtaleTopology_iff]
    refine Set.eq_univ_of_forall fun x => ?_
    obtain ⟨i, y, hy⟩ := 𝒰.exists_eq x
    exact Set.mem_iUnion.2 ⟨i, y, hy⟩
  · rintro V _ ⟨_, a, _, ⟨i⟩, rfl⟩
    have : CompactSpace (W i).left := inferInstanceAs (CompactSpace (𝒰.X i))
    obtain ⟨n, hn, hnx⟩ := h (W i) (F.obj.map (g i).op x)
    refine ⟨n, hn, ?_⟩
    rw [op_comp, Functor.map_comp, ConcreteCategory.comp_apply, ← map_nsmul, hnx, map_zero]

section Functoriality

variable {Y : Scheme.{u}} (f : X ⟶ Y)

/-- IX.1.2 (iv) for all primes: the inverse image of a torsion sheaf is a torsion sheaf. -/
theorem torsion_inverseImage (G : Sheaf Y.smallEtaleTopology AddCommGrpCat.{u + 1})
    (hG : Stacks.Torsion.torsionSheafProperty Y.smallEtaleTopology G) :
    Stacks.Torsion.torsionSheafProperty X.smallEtaleTopology ((etalePullbackAb f).obj G) :=
  Stacks.EtaleCohomology.torsionSheafProperty_etaleAbelianInverseImage.{u, 0} f G hG

/-- IX.1.2 (v) for all primes: if `f` is quasi-compact and quasi-separated, the higher direct images
of a torsion sheaf are torsion sheaves. -/
theorem torsion_higherDirectImage [QuasiCompact f] [QuasiSeparated f]
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u + 1})
    (hF : Stacks.Torsion.torsionSheafProperty X.smallEtaleTopology F) (q : ℕ) :
    Stacks.Torsion.torsionSheafProperty Y.smallEtaleTopology
      ((etaleHigherDirectImage f q).obj F) :=
  Stacks.EtaleCohomology.torsionSheafProperty_rightDerived_smallEtaleDirectImageAb.{0, u}
    f q F hF

end Functoriality

end SGA.SGA4.ExposeIX
