/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA4.ExposeIX.TorsionSheavesOnSites
import SGA.SGA4.ExposeX.FieldExtensions
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.CohomologicalDimension.TorsionVanishingBoundTransport

/-!
# SGA 4, Exposé X, 1: the definition of the cohomological dimension

SGA defines `cd_ℓ X` with all `ℓ`-torsion sheaves. An `ℓ`-torsion sheaf is a sheaf in which each section is killed, locally, by a power of
`ℓ`. Our definition `Scheme.etaleCohomologicalDimensionAt` uses only the sheaves killed by one power of `ℓ`. For `X` quasi-compact and
quasi-separated the two definitions agree:

* `etaleCohomologicalDimensionAt_le_iff_isTorsionFor`: `cd_ℓ X ≤ d` if and only if `H^q(X, F) = 0` for all `ℓ`-torsion sheaves `F` and all `q > d`.
* `etaleCohomologicalDimensionAt_eq_iSup`: `cd_ℓ X` is the largest `q` such that `H^q(X, F) ≠ 0` for some `ℓ`-torsion sheaf `F`.

Also `cd_ℓ (∐ X_i) = sup cd_ℓ X_i`, for finite sums (`etaleCohomologicalDimensionAt_sigma`), and two small facts used in Exposé X:
`cd_ℓ` of an integral morphism (`etaleCohomologicalDimensionAt_le_of_isIntegralHom`), and of isomorphic schemes
(`etaleCohomologicalDimensionAt_eq_of_iso`).
-/

universe u

open CategoryTheory Limits Opposite AlgebraicGeometry AlgebraicGeometry.Scheme SGA.SGA4.ExposeIX

namespace SGA.SGA4.ExposeX

variable {X Y : Scheme.{u}} {ℓ : ℕ}

/-- The integers with no prime factor other than the prime `ℓ` are the powers of `ℓ`. -/
theorem exists_eq_pow_of_isNumberFor {n : ℕ} (hn : IsNumberFor {ℓ} n) : ∃ k, n = ℓ ^ k :=
  ⟨_, Nat.eq_prime_pow_of_unique_prime_dvd hn.1.ne' fun {q} hq h ↦ hn.2 q hq h⟩

/-- The powers of a prime `ℓ` have no other prime factor. -/
theorem isNumberFor_pow (hℓ : ℓ.Prime) (k : ℕ) : IsNumberFor {ℓ} (ℓ ^ k) :=
  ⟨pow_pos hℓ.pos k, fun _ hq h ↦ (Nat.prime_dvd_prime_iff_eq hq hℓ).1 (hq.dvd_of_dvd_pow h)⟩

/-- X.1, the definition: let `X` be quasi-compact and quasi-separated, and `ℓ` a prime. Then `cd_ℓ X ≤ d` if and only if `H^q(X, F) = 0` for
every `ℓ`-torsion sheaf `F` and every `q > d`. (SGA does not say "quasi-compact and quasi-separated".) -/
theorem etaleCohomologicalDimensionAt_le_iff_isTorsionFor [CompactSpace X] [QuasiSeparatedSpace X] (hℓ : ℓ.Prime) (d : ℕ∞) :
    etaleCohomologicalDimensionAt ℓ X ≤ d ↔ ∀ F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u + 1},
      IsTorsionFor {ℓ} F → ∀ q : ℕ, d < q → Subsingleton (Sheaf.H.{u + 1} F q) := by
  constructor
  · intro h F hF q hq
    obtain ⟨hc⟩ := nonempty_isColimit_killedCocone_sheafH F hF q
    have hz : ∀ n : NumberFor.{u + 1} {ℓ}, IsZero ((killedSubobjects.{u + 1} {ℓ} F ⋙ Sheaf.functorH.{u + 1, u + 1} X.smallEtaleTopology q).obj n) := by
      intro n
      obtain ⟨k, hk⟩ := exists_eq_pow_of_isNumberFor n.isNumberFor
      have h₁ := (etaleCohomologicalDimensionAt_le_iff d).1 h k ((killedSubobjects.{u + 1} {ℓ} F).obj n)
        ((forall_nsmul_eq_zero_iff_nsmul_id_eq_zero _).2 (hk ▸ nsmul_id_killedSubobjects {ℓ} F n)) q (by exact_mod_cast hq)
      exact AddCommGrpCat.isZero_of_subsingleton (AddCommGrpCat.of (Sheaf.H.{u + 1} ((killedSubobjects.{u + 1} {ℓ} F).obj n) q))
    have hF : IsZero ((Sheaf.functorH.{u + 1, u + 1} X.smallEtaleTopology q).obj F) := by
      refine (IsZero.iff_id_eq_zero _).2 (hc.hom_ext fun n ↦ ?_)
      exact (hz n).eq_of_src _ _
    exact AddCommGrpCat.subsingleton_of_isZero hF
  · intro h
    refine (etaleCohomologicalDimensionAt_le_iff d).2 fun k F hF q hq ↦ h F ?_ q (by exact_mod_cast hq)
    exact fun U x ↦ ⟨⊤, X.smallEtaleTopology.top_mem U, fun V f _ ↦ ⟨ℓ ^ k, isNumberFor_pow hℓ k, hF V _⟩⟩

/-- X.1, the definition: let `X` be quasi-compact and quasi-separated, and `ℓ` a prime. Then `cd_ℓ X` is the largest `q` such that
`H^q(X, F) ≠ 0` for some `ℓ`-torsion sheaf `F`, or `∞` if there is no largest `q`. (SGA does not say "quasi-compact and quasi-separated".) -/
theorem etaleCohomologicalDimensionAt_eq_iSup [CompactSpace X] [QuasiSeparatedSpace X] (hℓ : ℓ.Prime) :
    etaleCohomologicalDimensionAt ℓ X = ⨆ q ∈ {q : ℕ | ∃ F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u + 1},
      IsTorsionFor {ℓ} F ∧ Nontrivial (Sheaf.H.{u + 1} F q)}, (q : ℕ∞) := by
  refine le_antisymm ?_ (iSup₂_le ?_)
  · refine (etaleCohomologicalDimensionAt_le_iff_isTorsionFor hℓ _).2 fun F hF q hq ↦ ?_
    by_contra hne
    exact hq.not_ge (le_iSup₂ (f := fun (q : ℕ) _ ↦ (q : ℕ∞)) q ⟨F, hF, not_subsingleton_iff_nontrivial.1 hne⟩)
  · rintro q ⟨F, hF, hne⟩
    by_contra hq
    exact not_subsingleton_iff_nontrivial.2 hne ((etaleCohomologicalDimensionAt_le_iff_isTorsionFor hℓ _).1 le_rfl F hF q (not_le.1 hq))

/-- If `X ⟶ Y` is integral, then `cd_ℓ X ≤ cd_ℓ Y`. -/
theorem etaleCohomologicalDimensionAt_le_of_isIntegralHom (f : X ⟶ Y) [IsIntegralHom f] :
    etaleCohomologicalDimensionAt ℓ X ≤ etaleCohomologicalDimensionAt ℓ Y :=
  (etaleCohomologicalDimensionAt_le_iff _).2 fun k ↦ (isTorsionVanishingBound_etaleCohomologicalDimensionAt k).of_isIntegralHom f

/-- Isomorphic schemes have the same `cd_ℓ`. -/
theorem etaleCohomologicalDimensionAt_eq_of_iso (e : X ≅ Y) : etaleCohomologicalDimensionAt ℓ X = etaleCohomologicalDimensionAt ℓ Y :=
  le_antisymm (etaleCohomologicalDimensionAt_le_of_isIntegralHom e.hom) (etaleCohomologicalDimensionAt_le_of_isIntegralHom e.inv)

/-- X.1: `cd_ℓ (∐ X_i) = sup cd_ℓ X_i`, for a finite family of schemes. (SGA takes any family.) -/
theorem etaleCohomologicalDimensionAt_sigma {ι : Type} [Finite ι] (Z : ι → Scheme.{u}) (j : ∀ i, Z i ⟶ X) [∀ i, IsOpenImmersion (j i)]
    (hdisj : Pairwise fun i k ↦ Disjoint (Set.range (j i)) (Set.range (j k))) (hcov : ⋃ i, Set.range (j i) = Set.univ) :
    etaleCohomologicalDimensionAt ℓ X = ⨆ i, etaleCohomologicalDimensionAt ℓ (Z i) := by
  refine le_antisymm ?_ (iSup_le fun i ↦ ?_)
  · exact (etaleCohomologicalDimensionAt_le_iff _).2 fun k ↦ isTorsionVanishingBound_of_disjoint_cover j hdisj hcov fun i ↦
      (isTorsionVanishingBound_etaleCohomologicalDimensionAt k).mono (by exact_mod_cast le_iSup (fun i ↦ etaleCohomologicalDimensionAt ℓ (Z i)) i)
  · have hclosed : IsClosed (Set.range (j i)) := by
      have h : Set.range (j i) = (⋃ k ∈ {k | k ≠ i}, Set.range (j k))ᶜ := by
        refine eq_compl_iff_isCompl.2 ⟨?_, ?_⟩
        · refine Set.disjoint_iUnion₂_right.2 fun k hk ↦ hdisj (Ne.symm hk)
        · refine codisjoint_iff.2 (Set.eq_univ_of_forall fun x ↦ ?_)
          obtain ⟨k, hk⟩ := Set.mem_iUnion.1 (hcov ▸ Set.mem_univ x : x ∈ ⋃ k, Set.range (j k))
          rcases eq_or_ne k i with rfl | hne
          · exact Or.inl hk
          · exact Or.inr (Set.mem_biUnion (show k ∈ {k | k ≠ i} from hne) hk)
      rw [h]
      exact (isOpen_biUnion fun k _ ↦ (j k).isOpenEmbedding.isOpen_range).isClosed_compl
    have : IsClosedImmersion (j i) := IsClosedImmersion.of_isPreimmersion _ hclosed
    exact etaleCohomologicalDimensionAt_le_of_isIntegralHom (j i)

end SGA.SGA4.ExposeX
