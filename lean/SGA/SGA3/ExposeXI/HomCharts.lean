/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA3.ExposeXI.NearCentralizers
import SGA.SGA3.ExposeXI.TorsionHoms

/-!
# SGA 3, Exposé XI, §4: preparations for the charts of `Hom(D(M), G)`

* `HomSections.ext_affine`, `HomSections.ext_fpqc`: equality of homomorphisms can be checked on affine schemes, and on fpqc coverings.
* `exists_forall_precomp_eq`: over a noetherian ring, two homomorphisms from `D(M)` are equal if they are equal on `D(M / M ^ n)`, with the same `n`
  for all algebras. This is the form in which SGA uses the density theorem IX 4.7.
* `centralizersAgreeAt_of_field`: the condition on centralizers can be checked over a field.
-/

set_option backward.isDefEq.respectTransparency.types false

universe u

open CategoryTheory Limits Opposite AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
open MonObj SGA.SGA3.ExposeVIII SGA.SGA3.ExposeIX SGA.SGA3.ExposeX GroupScheme GroupPoints
open scoped TensorProduct

namespace SGA.SGA3.ExposeXI

section General

variable {S : Scheme.{u}} {H H' G : Grp (Over S)} {T T' : Over S}

/-- Homomorphisms that agree after a faithfully flat and quasi-compact base change are equal. -/
lemma HomSections.ext_fpqc {φ ψ : HomSections H G T} (f : T' ⟶ T) [Flat f.left] [Surjective f.left] [QuasiCompact f.left]
    (h : φ.res f = ψ.res f) : φ = ψ := by
  refine HomSections.ext_of_sieve (Sieve.generate (Presieve.singleton f)) (SGA.SGA1.ExposeXI.generate_singleton_mem_fpqc f) fun W m hm ↦ ?_
  obtain ⟨V, a, _, ⟨⟩, rfl⟩ := hm
  rw [res_comp, res_comp, h]

/-- A map from the spectrum of a field to the spectrum of a residue field is faithfully flat and quasi-compact. -/
lemma flat_surjective_of_field {X : Scheme.{u}} (x : X) {k : Type u} [Field k] (f : Spec (.of k) ⟶ Spec (X.residueField x)) :
    Flat f ∧ Surjective f ∧ QuasiCompact f := by
  obtain ⟨g, rfl⟩ := Spec.map_surjective f
  refine ⟨?_, ⟨fun y ↦ ⟨IsLocalRing.closedPoint k, Subsingleton.elim (α := PrimeSpectrum (X.residueField x)) _ _⟩⟩, inferInstance⟩
  let := g.hom.toAlgebra
  exact Flat.SpecMap_iff.mpr (RingHom.flat_algebraMap_iff.mpr (inferInstance : Module.Flat (X.residueField x) k))

/-- The set of homomorphisms over `T` is small. -/
instance small_homSections : Small.{u} (HomSections H G T) :=
  small_of_injective (β := (T ⊗ H.X ⟶ G.X)) (f := fun φ ↦ φ.app (fst T H.X) (snd T H.X)) fun φ ψ h ↦ HomSections.ext_app fun Z f x ↦ by
    have h1 (χ : HomSections H G T) : χ.app f x = lift f x ≫ χ.app (fst T H.X) (snd T H.X) := by
      rw [← χ.app_comp, lift_fst, lift_snd]
    rw [h1, h1]
    exact congrArg (lift f x ≫ ·) h

variable {w : H' ⟶ H}

/-- The condition on centralizers holds at a point if the centralizers agree over some field extension of the residue field. -/
theorem centralizersAgreeAt_of_field (hH : IsMultiplicativeType H) (hH' : IsMultiplicativeType H') [Smooth G.X.hom] [IsSeparated G.X.hom]
    (φ : HomSections H G T) {k : Type u} [Field k] (q : Spec (.of k) ⟶ S) (c : Over.mk q ⟶ T) (t : T.left)
    (ht : c.left (IsLocalRing.closedPoint k) = t) (h : ∀ ⦃Z : Over S⦄ (f : Z ⟶ Over.mk q) (g : Z ⟶ G.X),
      Centralizes (precompSections w φ) (f ≫ c) g → Centralizes φ (f ≫ c) g) : CentralizersAgreeAt w φ t := by
  obtain ⟨b, hb⟩ := exists_comp_fromSpecResidueField c.left ht
  let c' : Over.mk q ⟶ Over.mk (T.left.fromSpecResidueField t ≫ T.hom) := Over.homMk b (by
    change b ≫ T.left.fromSpecResidueField t ≫ T.hom = q
    rw [reassoc_of% hb, Over.w c]
    rfl)
  have hc' : c' ≫ residuePoint t = c := Over.OverMorphism.ext hb
  obtain ⟨h1, h2, h3⟩ := flat_surjective_of_field t b
  refine centralizersAgreeAt_of_fibre hH hH' w φ t fun Z f g hg ↦ ?_
  have hsq := IsPullback.of_hasPullback f c'
  have hsql : IsPullback (pullback.fst f c').left (pullback.snd f c').left f.left c'.left := hsq.map (Over.forget S)
  have h1' : Flat (pullback.fst f c').left := MorphismProperty.of_isPullback (P := @Flat) hsql.flip h1
  have h2' : Surjective (pullback.fst f c').left := MorphismProperty.of_isPullback (P := @Surjective) hsql.flip h2
  have h3' : QuasiCompact (pullback.fst f c').left := MorphismProperty.of_isPullback (P := @QuasiCompact) hsql.flip h3
  refine Centralizes.of_fpqc (pullback.fst f c') ?_
  have e : pullback.fst f c' ≫ f ≫ residuePoint t = pullback.snd f c' ≫ c := by
    rw [pullback.condition_assoc, hc']
  have hg' := hg.comp (pullback.fst f c')
  rw [e] at hg' ⊢
  exact h _ _ hg'

/-- Two homomorphisms that agree over a field-valued point agree over the residue field. -/
lemma res_residuePoint_eq_of_field {φ ψ : HomSections H G T} {k : Type u} [Field k] (q : Spec (.of k) ⟶ S) (c : Over.mk q ⟶ T) (t : T.left)
    (ht : c.left (IsLocalRing.closedPoint k) = t) (h : φ.res c = ψ.res c) : φ.res (residuePoint t) = ψ.res (residuePoint t) := by
  obtain ⟨b, hb⟩ := exists_comp_fromSpecResidueField c.left ht
  let c' : Over.mk q ⟶ Over.mk (T.left.fromSpecResidueField t ≫ T.hom) := Over.homMk b (by
    change b ≫ T.left.fromSpecResidueField t ≫ T.hom = q
    rw [reassoc_of% hb, Over.w c]
    rfl)
  have hc' : c' ≫ residuePoint t = c := Over.OverMorphism.ext hb
  obtain ⟨h1, h2, h3⟩ := flat_surjective_of_field t b
  have : Flat c'.left := h1
  have : Surjective c'.left := h2
  have : QuasiCompact c'.left := h3
  refine HomSections.ext_fpqc c' ?_
  rw [← res_comp, ← res_comp, hc', h]

end General

section Affine

variable {R : Type u} [CommRing R] {C : Type u} [CommRing C] [HopfAlgebra R C] {M N : Type u} [CommGroup M] [CommGroup N]
  {B B' : Type u} [CommRing B] [Algebra R B] [CommRing B'] [Algebra R B']

/-- Homomorphisms that agree over all affine schemes are equal. -/
lemma HomSections.ext_affine {H G : Grp (Over (Spec (.of R)))} {T : Over (Spec (.of R))} {φ ψ : HomSections H G T}
    (h : ∀ (D : Type u) [CommRing D] [Algebra R D] (a : specOver R D ⟶ T), φ.res a = ψ.res a) : φ = ψ := by
  refine HomSections.ext_app fun Z f x ↦ hom_ext_affine fun D _ _ a ↦ ?_
  rw [← φ.app_comp, ← ψ.app_comp]
  have h1 := congrArg (fun χ : HomSections H G (specOver R D) ↦ χ.app (𝟙 _) (a ≫ x)) (h D (a ≫ f))
  simp only [HomSections.res_app, Category.id_comp] at h1
  exact h1

lemma mapCoef_ext_iff (b : B →ₐ[R] B') (x y : MonoidAlgebra B M) : mapCoef M b x = mapCoef M b y ↔ ∀ m, b ((x - y).coeff m) = 0 := by
  rw [← sub_eq_zero, ← map_sub]
  constructor
  · intro h m
    rw [← coeff_mapCoef, h]
    rfl
  · intro h
    refine MonoidAlgebra.ext (Finsupp.ext fun m ↦ ?_)
    rw [coeff_mapCoef, h m]
    rfl

/-- The ideal generated by the coefficients of the differences of two maps `C → B[M]`. -/
def diffIdeal (ψ ψ' : C →ₐ[R] MonoidAlgebra B M) : Ideal B := Ideal.span {x | ∃ (c : C) (m : M), (ψ c - ψ' c).coeff m = x}

lemma diffIdeal_le_ker_iff (ψ ψ' : C →ₐ[R] MonoidAlgebra B M) (b : B →ₐ[R] B') :
    diffIdeal ψ ψ' ≤ RingHom.ker b.toRingHom ↔ (mapCoef M b).comp ψ = (mapCoef M b).comp ψ' := by
  rw [diffIdeal, Ideal.span_le]
  constructor
  · intro h
    exact AlgHom.ext fun c ↦ (mapCoef_ext_iff b _ _).mpr fun m ↦ h ⟨c, m, rfl⟩
  · rintro h _ ⟨c, m, rfl⟩
    exact (mapCoef_ext_iff b _ _).mp congr($h c) m

lemma diffIdeal_mapChar_le (ψ ψ' : C →ₐ[R] MonoidAlgebra B M) (q : M →* N) :
    diffIdeal ((mapChar B q).comp ψ) ((mapChar B q).comp ψ') ≤ diffIdeal ψ ψ' := by
  let b : B →ₐ[R] B ⧸ diffIdeal ψ ψ' := Ideal.Quotient.mkₐ R _
  have hb : RingHom.ker b.toRingHom = diffIdeal ψ ψ' := Ideal.Quotient.mkₐ_ker R _
  have h1 := (diffIdeal_le_ker_iff ψ ψ' b).mp hb.ge
  rw [← hb, diffIdeal_le_ker_iff, ← AlgHom.comp_assoc, ← AlgHom.comp_assoc, ← mapChar_comp_mapCoef, AlgHom.comp_assoc, AlgHom.comp_assoc, h1]

/-- The density theorem in the form used in XI 4.5: let `φ, ψ` be two homomorphisms `D(M) ⟶ Spec C` over `Spec B`, with `B` noetherian. There is an
`n > 0` such that, over every `B`-algebra, the homomorphisms are equal if they are equal on `D(M / M ^ n)`. This holds for all multiples of `n`. -/
theorem exists_forall_precomp_eq [Group.FG M] [IsNoetherianRing B] (φ ψ : DiagHom M C (specOver R B)) : ∃ n, 0 < n ∧ ∀ m, n ∣ m →
    ∀ (D : Type u) [CommRing D] [Algebra R D] (b : B →ₐ[R] D),
      precompSections (diagMap R (powProj M m)) (φ.res (specHom b)) = precompSections (diagMap R (powProj M m)) (ψ.res (specHom b)) →
        φ.res (specHom b) = ψ.res (specHom b) := by
  classical
  let J (n : ℕ) : Ideal B := diffIdeal ((mapChar B (powProj M n)).comp (coefHom φ)) ((mapChar B (powProj M n)).comp (coefHom ψ))
  have hJ {m n : ℕ} (h : m ∣ n) : J m ≤ J n := by
    have h1 := diffIdeal_mapChar_le ((mapChar B (powProj M n)).comp (coefHom φ)) ((mapChar B (powProj M n)).comp (coefHom ψ)) (powTrans M h)
    have e (χ : C →ₐ[R] MonoidAlgebra B M) : (mapChar B (powTrans M h)).comp ((mapChar B (powProj M n)).comp χ) =
        (mapChar B (powProj M m)).comp χ := by
      rw [← AlgHom.comp_assoc]
      congr 1
      exact algHom_ext_single fun k r ↦ by
        rw [AlgHom.comp_apply, mapChar_single, mapChar_single, mapChar_single]
        rfl
    rw [e, e] at h1
    exact h1
  obtain ⟨_, ⟨n, hn, rfl⟩, hmax⟩ := set_has_maximal_iff_noetherian.mpr (inferInstanceAs (IsNoetherian B B)) (J '' {n | 0 < n}) ⟨_, 1, (one_pos : 0 < 1), rfl⟩
  have hJn {m : ℕ} (h : n ∣ m) (hm : 0 < m) : J m = J n := by
    by_contra hne
    exact hmax (J m) ⟨m, hm, rfl⟩ (lt_of_le_of_ne (hJ h) (Ne.symm hne))
  -- all coefficients are in `J n`
  have hle : diffIdeal (coefHom φ) (coefHom ψ) ≤ J n := by
    rw [diffIdeal, Ideal.span_le]
    rintro _ ⟨c, k, rfl⟩
    obtain ⟨l, hl, hinj⟩ := MonoidAlgebra.exists_injOn_quotient_pow (insert k (coefHom φ c - coefHom ψ c).coeff.support)
    change _ ∈ J n
    rw [← hJn (Dvd.intro l rfl : n ∣ n * l) (Nat.mul_pos hn hl)]
    refine Ideal.subset_span ⟨c, powProj M (n * l) k, ?_⟩
    rw [AlgHom.comp_apply, AlgHom.comp_apply, ← map_sub]
    by_cases hk : k ∈ (coefHom φ c - coefHom ψ c).coeff.support
    · refine Finsupp.mapDomain_apply' (S := ((coefHom φ c - coefHom ψ c).coeff.support : Set M)) (f := powProj M (n * l)) _ (subset_refl _)
        (fun a ha b hb hab ↦ ?_) hk
      exact hinj (Finset.mem_insert_of_mem ha) (Finset.mem_insert_of_mem hb) (congrArg (powTrans M (Dvd.intro_left n rfl : l ∣ n * l)) hab)
    · rw [Finsupp.notMem_support_iff.mp hk]
      refine Finsupp.notMem_support_iff.mp fun h ↦ ?_
      obtain ⟨a, ha, hak⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support h)
      have := hinj (Finset.mem_insert_of_mem ha) (Finset.mem_insert_self _ _) (congrArg (powTrans M (Dvd.intro_left n rfl : l ∣ n * l)) hak)
      exact hk (this ▸ ha)
  refine ⟨n, hn, fun m hm D _ _ b h ↦ coefHom_injective ?_⟩
  have h1 := congrArg coefHom h
  rw [coefHom_precomp, coefHom_precomp, coefHom_res, coefHom_res, ← AlgHom.comp_assoc, ← AlgHom.comp_assoc, mapChar_comp_mapCoef,
    AlgHom.comp_assoc, AlgHom.comp_assoc, ← diffIdeal_le_ker_iff] at h1
  rw [coefHom_res, coefHom_res, ← diffIdeal_le_ker_iff]
  exact (hle.trans (hJ hm)).trans h1

end Affine

end SGA.SGA3.ExposeXI
