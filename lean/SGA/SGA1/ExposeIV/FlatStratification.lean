/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeIV.GenericFreeness
import Mathlib.Algebra.Module.Torsion.Basic
import Mathlib.RingTheory.Ideal.Over
import Mathlib.RingTheory.Ideal.MinimalPrime.Noetherian
import Mathlib.RingTheory.Ideal.Quotient.Noetherian
import Mathlib.RingTheory.Spectrum.Prime.Basic


/-!
# A noetherian base is cut into pieces over which a module is flat

SGA 1 IV, the text after IV.6.11: if `Y` is noetherian and `F` is a coherent sheaf on `X` of
finite type over `Y`, then `Y` is a finite disjoint union of locally closed pieces `Y_i` such that,
with the reduced structure on `Y_i`, the restriction of `F` to `X ×_Y Y_i` is flat over `Y_i`.

Here in affine form, for `Y = Spec A`, `X = Spec B` and `F` given by a finite `B`-module `M`
(`exists_free_stratification`): the pieces are `V(P) ∩ D(g)` with `P` prime and `g ∉ P`, with
reduced structure `Spec (A/P)_g`, and over it `M` becomes the free `(A/P)_g`-module `(M / P M)_g`.

The proof is SGA's: by noetherian induction on the closed subset `V(I)`. For a minimal prime `P`
over `I`, generic freeness (IV.6.7, `exists_isFreeAway_of_finiteType`) for `B/PB` over `A/P` gives
`f ∉ P` (`exists_isFreeAway_quotient`); `h` is taken in the other minimal primes over `I` and not
in `P`, so that `V(I) ∩ D(fh) = V(P) ∩ D(fh)`; the rest of `V(I)` is `V(I + (fh))`.
-/

universe u v w

namespace SGA.SGA1.ExposeIV

open Module

variable {A : Type u} [CommRing A] {B : Type w} [CommRing B] [Algebra A B]
  (M : Type v) [AddCommGroup M] [Module A M] [Module B M] [IsScalarTower A B M]

/-- Generic freeness for `M / P M` over `A / P`: for `P` prime there is `f ∉ P` such that
`M / P M` becomes free over `A / P` after inverting `f`. -/
theorem exists_isFreeAway_quotient [IsNoetherianRing A] [Algebra.FiniteType A B]
    [Module.Finite B M] (P : Ideal A) [P.IsPrime] :
    ∃ f : A, f ∉ P ∧ IsFreeAway (Ideal.Quotient.mk P f) (M ⧸ (P • ⊤ : Submodule A M)) := by
  let PB : Ideal B := P.map (algebraMap A B)
  let N : Submodule B M := PB • ⊤
  let _ : Module (A ⧸ P) (M ⧸ N) := Module.compHom _ (algebraMap (A ⧸ P) (B ⧸ PB))
  have : IsScalarTower (A ⧸ P) (B ⧸ PB) (M ⧸ N) :=
    IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  have : IsScalarTower A (A ⧸ P) (M ⧸ N) := IsScalarTower.of_algebraMap_smul fun a x => by
    induction x using Submodule.Quotient.induction_on with
    | H m =>
      change algebraMap (A ⧸ P) (B ⧸ PB) (Ideal.Quotient.mk P a) •
        (Submodule.Quotient.mk m : M ⧸ N) = a • (Submodule.Quotient.mk m : M ⧸ N)
      rw [Ideal.Quotient.algebraMap_quotient_map_quotient, Module.Quotient.mk_smul_mk,
        algebraMap_smul, Submodule.Quotient.mk_smul]
  have : Algebra.FiniteType A (B ⧸ PB) :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ A PB) Ideal.Quotient.mk_surjective
  have : Algebra.FiniteType (A ⧸ P) (B ⧸ PB) :=
    Algebra.FiniteType.of_restrictScalars_finiteType A (A ⧸ P) (B ⧸ PB)
  obtain ⟨f, hf, h⟩ := exists_isFreeAway_of_finiteType (A := A ⧸ P) (B := B ⧸ PB) (M ⧸ N)
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective f
  refine ⟨f, fun hfP => hf (Ideal.Quotient.eq_zero_iff_mem.2 hfP), h.of_linearEquiv ?_⟩
  have hN : N.restrictScalars A = (P • ⊤ : Submodule A M) := by
    rw [Ideal.smul_restrictScalars, Submodule.restrictScalars_top]
  refine LinearEquiv.extendScalarsOfSurjective Ideal.Quotient.mk_surjective ?_
  exact (Submodule.Quotient.restrictScalarsEquiv A N).symm.trans (Submodule.quotEquivOfEq _ _ hN)

/-- The induction behind `exists_free_stratification`: the closed subset `V(I)` is the disjoint
union of finitely many pieces `V(P) ∩ D(g)`, with `I ≤ P` prime, `g ∉ P`, over which `M` becomes
free. -/
theorem exists_stratification_aux [IsNoetherianRing A] [Algebra.FiniteType A B]
    [Module.Finite B M] (I : Ideal A) :
    ∃ s : Finset (Ideal A × A), (∀ x ∈ s, I ≤ x.1 ∧ x.1.IsPrime ∧ x.2 ∉ x.1 ∧
        IsFreeAway (Ideal.Quotient.mk x.1 x.2) (M ⧸ (x.1 • ⊤ : Submodule A M))) ∧
      ∀ q : Ideal A, q.IsPrime → I ≤ q → ∃! x, x ∈ s ∧ x.1 ≤ q ∧ x.2 ∉ q := by
  classical
  induction I using WellFoundedGT.induction with
  | _ I ih =>
  by_cases hI : I = ⊤
  · refine ⟨∅, by simp, fun q hq hIq => ?_⟩
    exact absurd (top_le_iff.1 (hI ▸ hIq)) hq.ne_top
  obtain ⟨m, hm, hIm⟩ := Ideal.exists_le_maximal I hI
  obtain ⟨P, hP, -⟩ := Ideal.exists_minimalPrimes_le hIm
  have hPp : P.IsPrime := hP.1.1
  have hIP : I ≤ P := hP.1.2
  -- an element `h` of the other minimal primes over `I`, not in `P`
  let T : Finset (Ideal A) := (Ideal.finite_minimalPrimes_of_isNoetherianRing A I).toFinset.erase P
  have hTP : ¬ (∏ Q ∈ T, Q) ≤ P := by
    rw [hPp.prod_le]
    rintro ⟨Q, hQ, hQP⟩
    rw [Finset.mem_erase, Set.Finite.mem_toFinset] at hQ
    exact hQ.1 (le_antisymm hQP (hP.2 hQ.2.1 hQP))
  obtain ⟨h, hhT, hhP⟩ := SetLike.not_le_iff_exists.1 hTP
  have hhQ : ∀ Q ∈ T, h ∈ Q := fun Q hQ =>
    (Ideal.prod_le_inf.trans (Finset.inf_le hQ)) hhT
  obtain ⟨f, hfP, hfree⟩ := exists_isFreeAway_quotient M (B := B) P
  let g := f * h
  have hg : g ∉ P := fun hgP => (hPp.mem_or_mem hgP).elim hfP hhP
  have hfree' : IsFreeAway (Ideal.Quotient.mk P g) (M ⧸ (P • ⊤ : Submodule A M)) := by
    rw [map_mul]
    exact hfree.mul_right _
  let I' := I ⊔ Ideal.span {g}
  have hgI' : g ∈ I' := Ideal.mem_sup_right (Ideal.mem_span_singleton_self g)
  have hlt : I < I' := lt_of_le_of_ne le_sup_left fun he => hg (hIP (he ▸ hgI'))
  obtain ⟨s', hs', hu'⟩ := ih I' hlt
  have hns : ∀ x ∈ s', ∀ q : Ideal A, x.1 ≤ q → g ∈ q := fun x hx q hq =>
    hq ((hs' x hx).1 hgI')
  refine ⟨insert (P, g) s', ?_, fun q hq hIq => ?_⟩
  · intro x hx
    rcases Finset.mem_insert.1 hx with rfl | hx
    · exact ⟨hIP, hPp, hg, hfree'⟩
    · obtain ⟨h1, h2⟩ := hs' x hx
      exact ⟨le_sup_left.trans h1, h2⟩
  by_cases hgq : g ∈ q
  · obtain ⟨x, ⟨hx, hxq⟩, hxu⟩ := hu' q hq (sup_le hIq ((Ideal.span_singleton_le_iff_mem _).2 hgq))
    refine ⟨x, ⟨Finset.mem_insert_of_mem hx, hxq⟩, ?_⟩
    rintro y ⟨hy, hyq⟩
    rcases Finset.mem_insert.1 hy with rfl | hy
    · exact absurd hgq hyq.2
    · exact hxu y ⟨hy, hyq⟩
  · have hPq : P ≤ q := by
      obtain ⟨Q, hQ, hQq⟩ := Ideal.exists_minimalPrimes_le hIq
      by_cases hQP : Q = P
      · exact hQP ▸ hQq
      · have hQT : Q ∈ T := by
          rw [Finset.mem_erase, Set.Finite.mem_toFinset]
          exact ⟨hQP, hQ⟩
        exact absurd (Ideal.mul_mem_left _ f (hQq (hhQ Q hQT))) hgq
    refine ⟨(P, g), ⟨Finset.mem_insert_self _ _, hPq, hgq⟩, ?_⟩
    rintro y ⟨hy, hyq⟩
    rcases Finset.mem_insert.1 hy with rfl | hy
    · rfl
    · exact absurd (hns y hy q hyq.1) hgq

/-- IV, the text after IV.6.11, affine form: let `A` be a noetherian ring, `B` a finitely generated
`A`-algebra and `M` a finite `B`-module. Then `Spec A` is the disjoint union of finitely many
locally closed pieces `V(P) ∩ D(g)`, with `P` prime and `g ∉ P`, such that on each piece, with its
reduced structure `Spec (A/P)_g`, the module `M` becomes free: `(M / P M)_g` is a free
`(A/P)_g`-module. -/
theorem exists_free_stratification [IsNoetherianRing A] [Algebra.FiniteType A B]
    [Module.Finite B M] :
    ∃ s : Finset (Ideal A × A), (∀ x ∈ s, x.1.IsPrime ∧ x.2 ∉ x.1 ∧
        Module.Free (Localization.Away (Ideal.Quotient.mk x.1 x.2))
          (LocalizedModule.Away (Ideal.Quotient.mk x.1 x.2) (M ⧸ (x.1 • ⊤ : Submodule A M)))) ∧
      ∀ q : PrimeSpectrum A, ∃! x, x ∈ s ∧ x.1 ≤ q.asIdeal ∧ x.2 ∉ q.asIdeal := by
  obtain ⟨s, hs, hu⟩ := exists_stratification_aux M (A := A) (B := B) ⊥
  refine ⟨s, fun x hx => ?_, fun q => hu q.asIdeal q.isPrime bot_le⟩
  obtain ⟨-, h1, h2, h3⟩ := hs x hx
  exact ⟨h1, h2, h3.free_localizedModule⟩

end SGA.SGA1.ExposeIV
