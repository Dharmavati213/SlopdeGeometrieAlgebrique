/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA3.ExposeXIV.RegularSectionsLocal
import SGA.Foundations.CommAlg.FreeAway

/-!
# SGA 3, Exposé XIV, 2.10 and 2.11 over an affine base

Let `L` be a Lie algebra over `A`, finite and projective, whose fibres `L(s)` have locally constant
rank (condition (C₀) of 2.9). For every section `a` of `L`, the set of points `s` at which `a(s)` is
regular is open (`isOpen_setOf_isRegular_fibre_of_projective`).

SGA reduces to a reduced base. We do not: when `L` is free, `a(s)` is regular if and only if the
coefficient of index `rank L(s)` of the characteristic polynomial of `ad(a)`, an element of `A`,
does not vanish at `s` (`isRegular_fibre_iff_coeff_notMem`). Near a point the rank is constant, so
the set is locally a basic open (`isOpen_setOf_isRegular_fibre`). A finite projective `L` is free
over a basic open neighbourhood of each point (`SGA.Foundations.exists_free_away`), and the fibres
and their ranks do not change there (`rank_fibre_baseChange`).

The first assertion of 2.10, on the functor `W(𝔤)`, is not formalized.

**2.11 b)** (`exists_isRegularSection_away`, `exists_isCartanSubalgebra_away`): under (C₂) (the rank
is locally constant, and every quasi-regular section of every `A' ⊗ L` is regular), a regular
element of a fibre `L(s)` is, up to a unit, the value of a section `a` of `L` (as in 2.8); its
regular locus is open by 2.10, so contains some `D(h) ∋ s`; over `A_h` the section `1 ⊗ a` is
quasi-regular, hence regular, and lies in a Cartan subalgebra.

**2.11 a)**, first assertion (`exists_isCartanSubalgebra_span_eq`): a Cartan subalgebra `D₀` of
`L(s)` containing a regular element `x` is the fibre at `s` of a Cartan subalgebra `D` of
`A_h ⊗ L`, for some `h ∉ s`: the image of `D` in `k(s) ⊗ L` spans `D₀`. Take `D = Nil(1 ⊗ a)` for
the section `a` of 2.11 b). Over `k(s)`, `k(s) ⊗ D` is `Nil(1 ⊗ a)` (the projection of 2.6 and
`mem_range_of_pow_eq_zero`), and `Nil(c x) = Nil(x) = D₀` (XIII 4.6 a)).

**2.11 a)**, second assertion (`exists_isCartanSubalgebra_nil_extend`): for a Cartan subalgebra
`D₁` over an `A`-algebra `A₁` (SGA: over a subscheme `S₁`) containing the image of a section `a`
regular at `s`, `Nil(1 ⊗ a)` is a Cartan subalgebra over some `D(h) ∋ s`, equal to `D₁` over
`(A₁)_h`. SGA asks that the fibre `D₀` of `D₁` contain a regular element; a multiple of it by a
unit of `k(s)` is the image of a section of `D₁`, and of a section of `L` if `A → A₁` is onto.
-/

universe u

open TensorProduct

namespace SGA.SGA3.ExposeXIV

variable {A : Type u} [CommRing A] {L : Type u} [LieRing L] [LieAlgebra A L]

/-- At a point `s`, `a(s)` is regular iff the coefficient of index `rank L(s)` of the
characteristic polynomial of `ad(a)` does not vanish at `s`. -/
lemma isRegular_fibre_iff_coeff_notMem [Module.Free A L] [Module.Finite A L]
    (s : PrimeSpectrum A) (a : L) :
    LieAlgebra.IsRegular s.asIdeal.ResidueField ((1 : s.asIdeal.ResidueField) ⊗ₜ[A] a) ↔
      (LieAlgebra.ad A L a).charpoly.coeff
        (LieAlgebra.rank s.asIdeal.ResidueField (s.asIdeal.ResidueField ⊗[A] L)) ∉
        s.asIdeal := by
  set K := s.asIdeal.ResidueField
  have had : LieAlgebra.ad K (K ⊗[A] L) ((1 : K) ⊗ₜ[A] a) = (LieAlgebra.ad A L a).baseChange K :=
    LieModule.toEnd_baseChange (R := A) (A := K) (L := L) (M := L) a
  change Polynomial.coeff (LieAlgebra.ad K (K ⊗[A] L) ((1 : K) ⊗ₜ[A] a)).charpoly _ ≠ 0 ↔ _
  rw [had, LinearMap.charpoly_baseChange, Polynomial.coeff_map, Ne,
    Ideal.algebraMap_residueField_eq_zero]
  rfl

/-- **XIV 2.10**, second assertion, over an affine base and for `L` free: if the rank of the
fibres `L(s)` is locally constant (condition (C₀)), then for every section `a` of `L` the set of
points `s` at which `a(s)` is regular is open. -/
theorem isOpen_setOf_isRegular_fibre [Module.Free A L] [Module.Finite A L]
    (h0 : IsLocallyConstant fun s : PrimeSpectrum A ↦
      LieAlgebra.rank s.asIdeal.ResidueField (s.asIdeal.ResidueField ⊗[A] L)) (a : L) :
    IsOpen {s : PrimeSpectrum A |
      LieAlgebra.IsRegular s.asIdeal.ResidueField ((1 : s.asIdeal.ResidueField) ⊗ₜ[A] a)} := by
  refine isOpen_iff_forall_mem_open.2 fun s₀ hs₀ ↦ ?_
  set r := fun s : PrimeSpectrum A ↦
    LieAlgebra.rank s.asIdeal.ResidueField (s.asIdeal.ResidueField ⊗[A] L)
  set c := (LieAlgebra.ad A L a).charpoly.coeff (r s₀)
  refine ⟨{s | r s = r s₀} ∩ PrimeSpectrum.basicOpen c, fun s ⟨hs, hc⟩ ↦ ?_,
    (h0.isOpen_fiber _).inter (PrimeSpectrum.basicOpen c).isOpen, rfl,
    (isRegular_fibre_iff_coeff_notMem s₀ a).1 hs₀⟩
  rw [Set.mem_ofPred_eq, isRegular_fibre_iff_coeff_notMem]
  change (LieAlgebra.ad A L a).charpoly.coeff (r s) ∉ s.asIdeal
  rw [show r s = r s₀ from hs]
  exact (PrimeSpectrum.mem_basicOpen c s).1 hc


/-- The fibre of `A' ⊗ L` at a point `q` of `Spec A'` has the same rank as the fibre of `L` at
the image of `q`. -/
lemma rank_fibre_baseChange [Module.Finite A L] (A' : Type u) [CommRing A'] [Algebra A A']
    (q : PrimeSpectrum A') :
    LieAlgebra.rank q.asIdeal.ResidueField (q.asIdeal.ResidueField ⊗[A'] (A' ⊗[A] L)) =
      LieAlgebra.rank (q.asIdeal.comap (algebraMap A A')).ResidueField
        ((q.asIdeal.comap (algebraMap A A')).ResidueField ⊗[A] L) := by
  let p : Ideal A := q.asIdeal.comap (algebraMap A A')
  let K := p.ResidueField
  let K' := q.asIdeal.ResidueField
  let : Algebra K K' := (Ideal.ResidueField.map p q.asIdeal (algebraMap A A') rfl).toAlgebra
  have : IsScalarTower A K K' := IsScalarTower.of_algebraMap_eq fun x ↦ by
    change _ = Ideal.ResidueField.map p q.asIdeal (algebraMap A A') rfl _
    rw [Ideal.ResidueField.map_algebraMap, IsScalarTower.algebraMap_apply A A' K']
  rw [← ExposeXIII.rank_baseChange (K := K) (K' := K') (L := K ⊗[A] L),
    ← LieAlgebra.rank_eq_of_lieEquiv (cancelBaseChangeLieEquiv A K K' L)]
  exact (LieAlgebra.rank_eq_of_lieEquiv (cancelBaseChangeLieEquiv A A' K' L)).symm

/-- **XIV 2.10**, second assertion, over an affine base: if `L` is finite projective and the rank
of the fibres `L(s)` is locally constant (condition (C₀)), then for every section `a` of `L` the
set of points `s` at which `a(s)` is regular is open. Reduced to the free case over a basic open
neighbourhood of each point. -/
theorem isOpen_setOf_isRegular_fibre_of_projective [Module.Finite A L] [Module.Projective A L]
    (h0 : IsLocallyConstant fun s : PrimeSpectrum A ↦
      LieAlgebra.rank s.asIdeal.ResidueField (s.asIdeal.ResidueField ⊗[A] L)) (a : L) :
    IsOpen {s : PrimeSpectrum A |
      LieAlgebra.IsRegular s.asIdeal.ResidueField ((1 : s.asIdeal.ResidueField) ⊗ₜ[A] a)} := by
  refine isOpen_iff_forall_mem_open.2 fun s₀ hs₀ ↦ ?_
  obtain ⟨f, hf, hfree⟩ := SGA.Foundations.exists_free_away (M := L) s₀
  set Af := Localization.Away f
  have hemb := PrimeSpectrum.localization_away_isOpenEmbedding Af f
  have h0' : IsLocallyConstant fun q : PrimeSpectrum Af ↦
      LieAlgebra.rank q.asIdeal.ResidueField (q.asIdeal.ResidueField ⊗[Af] (Af ⊗[A] L)) := by
    convert h0.comp_continuous hemb.continuous using 1
    funext q
    exact rank_fibre_baseChange Af q
  have hU := isOpen_setOf_isRegular_fibre h0' ((1 : Af) ⊗ₜ[A] a)
  obtain ⟨q₀, hq₀⟩ : s₀ ∈ Set.range (PrimeSpectrum.comap (algebraMap A Af)) := by
    rw [PrimeSpectrum.localization_away_comap_range Af f]
    exact hf
  refine ⟨PrimeSpectrum.comap (algebraMap A Af) '' _, ?_, hemb.isOpenMap _ hU,
    ⟨q₀, ?_, hq₀⟩⟩
  · rintro _ ⟨q, hq, rfl⟩
    exact (isRegular_fibre_baseChange_iff Af q a).1 hq
  · subst hq₀
    exact (isRegular_fibre_baseChange_iff Af q₀ a).2 hs₀

section C2

variable [Module.Finite A L] [Module.Projective A L]

/-- **XIV 2.11 b)** over an affine base. Suppose condition (C₂) of 2.9: the rank of the fibres is
locally constant, and over every `A'` every quasi-regular section of `A' ⊗ L` is regular. Let `x`
be a regular element of the fibre `L(s)`. Then there are `h ∉ s` and a section `a` of `L`, whose
value at `s` is a nonzero multiple of `x`, such that `1 ⊗ a` is a regular section of `A_h ⊗ L`. In
particular `A_h ⊗ L` has a Cartan subalgebra (`exists_isCartanSubalgebra_away`). -/
theorem exists_isRegularSection_away
    (h0 : IsLocallyConstant fun s : PrimeSpectrum A ↦
      LieAlgebra.rank s.asIdeal.ResidueField (s.asIdeal.ResidueField ⊗[A] L))
    (hC2 : ∀ (A' : Type u) [CommRing A'] [Algebra A A'] (a : A' ⊗[A] L),
      IsQuasiRegular A' a → IsRegularSection A' a)
    (s : PrimeSpectrum A) {x : s.asIdeal.ResidueField ⊗[A] L}
    (hx : LieAlgebra.IsRegular s.asIdeal.ResidueField x) :
    ∃ h ∉ s.asIdeal, ∃ a : L, ∃ c ∉ s.asIdeal,
      algebraMap A s.asIdeal.ResidueField c • x = 1 ⊗ₜ[A] a ∧
      IsRegularSection (Localization.Away h) ((1 : Localization.Away h) ⊗ₜ[A] a) := by
  obtain ⟨c, hc, a, -, hca⟩ := exists_smul_eq_one_tmul s.asIdeal (⊤ : Submodule A L)
    (z := x) (by rw [Submodule.baseChange_top]; trivial)
  have hreg : LieAlgebra.IsRegular s.asIdeal.ResidueField
      ((1 : s.asIdeal.ResidueField) ⊗ₜ[A] a) := by
    rw [← hca, isRegular_smul_iff _ x]
    · exact hx
    · rwa [Ne, Ideal.algebraMap_residueField_eq_zero]
  obtain ⟨_, ⟨h, rfl⟩, hsh, hsub⟩ :=
    PrimeSpectrum.isTopologicalBasis_basic_opens.exists_subset_of_mem_open
      (show s ∈ {s : PrimeSpectrum A | LieAlgebra.IsRegular s.asIdeal.ResidueField
        ((1 : s.asIdeal.ResidueField) ⊗ₜ[A] a)} from hreg)
      (isOpen_setOf_isRegular_fibre_of_projective h0 a)
  have hsub' (t : PrimeSpectrum A) (ht : h ∉ t.asIdeal) :
      LieAlgebra.IsRegular t.asIdeal.ResidueField ((1 : t.asIdeal.ResidueField) ⊗ₜ[A] a) :=
    hsub ht
  set Ah := Localization.Away h
  have hq : IsQuasiRegular Ah ((1 : Ah) ⊗ₜ[A] a) := fun Q' ↦ by
    rw [isRegular_fibre_baseChange_iff Ah Q' a]
    refine hsub' ⟨Q'.asIdeal.comap (algebraMap A Ah), Ideal.IsPrime.comap _⟩ fun hmem ↦ ?_
    exact Q'.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ hmem
      (IsLocalization.Away.algebraMap_isUnit h))
  exact ⟨h, hsh, a, c, hc, hca, hC2 Ah _ hq⟩

/-- **XIV 2.11 b)** over an affine base: under (C₂), every point whose fibre contains a regular
element (for example, a point with infinite residue field) has a basic open neighbourhood over
which `L` has a Cartan subalgebra. -/
theorem exists_isCartanSubalgebra_away
    (h0 : IsLocallyConstant fun s : PrimeSpectrum A ↦
      LieAlgebra.rank s.asIdeal.ResidueField (s.asIdeal.ResidueField ⊗[A] L))
    (hC2 : ∀ (A' : Type u) [CommRing A'] [Algebra A A'] (a : A' ⊗[A] L),
      IsQuasiRegular A' a → IsRegularSection A' a)
    (s : PrimeSpectrum A) {x : s.asIdeal.ResidueField ⊗[A] L}
    (hx : LieAlgebra.IsRegular s.asIdeal.ResidueField x) :
    ∃ h ∉ s.asIdeal, ∃ D : LieSubalgebra (Localization.Away h) (Localization.Away h ⊗[A] L),
      IsCartanSubalgebra (Localization.Away h) D := by
  obtain ⟨h, hsh, -, -, -, -, -, D, hD, -⟩ := exists_isRegularSection_away h0 hC2 s hx
  exact ⟨h, hsh, D, hD⟩

/-- If `a` is regular at `s` (under (C₀) and (C₂)), it is a regular section over some `D(h) ∋ s`,
and regular at every point of `D(h)`. -/
theorem exists_isRegularSection_away_of_isRegular
    (h0 : IsLocallyConstant fun s : PrimeSpectrum A ↦
      LieAlgebra.rank s.asIdeal.ResidueField (s.asIdeal.ResidueField ⊗[A] L))
    (hC2 : ∀ (A' : Type u) [CommRing A'] [Algebra A A'] (a : A' ⊗[A] L),
      IsQuasiRegular A' a → IsRegularSection A' a)
    (s : PrimeSpectrum A) {a : L}
    (ha : LieAlgebra.IsRegular s.asIdeal.ResidueField ((1 : s.asIdeal.ResidueField) ⊗ₜ[A] a)) :
    ∃ h ∉ s.asIdeal, IsRegularSection (Localization.Away h) ((1 : Localization.Away h) ⊗ₜ[A] a) ∧
      ∀ t : PrimeSpectrum A, h ∉ t.asIdeal →
        LieAlgebra.IsRegular t.asIdeal.ResidueField ((1 : t.asIdeal.ResidueField) ⊗ₜ[A] a) := by
  obtain ⟨_, ⟨h, rfl⟩, hsh, hsub⟩ :=
    PrimeSpectrum.isTopologicalBasis_basic_opens.exists_subset_of_mem_open
      (show s ∈ {s : PrimeSpectrum A | LieAlgebra.IsRegular s.asIdeal.ResidueField
        ((1 : s.asIdeal.ResidueField) ⊗ₜ[A] a)} from ha)
      (isOpen_setOf_isRegular_fibre_of_projective h0 a)
  have hsub' (t : PrimeSpectrum A) (ht : h ∉ t.asIdeal) :
      LieAlgebra.IsRegular t.asIdeal.ResidueField ((1 : t.asIdeal.ResidueField) ⊗ₜ[A] a) :=
    hsub ht
  set Ah := Localization.Away h
  have hq : IsQuasiRegular Ah ((1 : Ah) ⊗ₜ[A] a) := fun Q' ↦ by
    rw [isRegular_fibre_baseChange_iff Ah Q' a]
    refine hsub' ⟨Q'.asIdeal.comap (algebraMap A Ah), Ideal.IsPrime.comap _⟩ fun hmem ↦ ?_
    exact Q'.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ hmem
      (IsLocalization.Away.algebraMap_isUnit h))
  exact ⟨h, hsh, hC2 Ah _ hq, hsub'⟩

/-- **XIV 2.11 a)**, second assertion, over an affine base. Let `A → A₁` be a ring map (SGA: `A₁`
is a quotient of `A`, the subscheme `S₁`), `D₁` a Cartan subalgebra of `A₁ ⊗ L`, and `a ∈ L` a
section whose image lies in `D₁` and is regular at `s`. Under (C₀) and (C₂) there is `h ∉ s` such
that `D = Nil(1 ⊗ a)` is a Cartan subalgebra of `A_h ⊗ L` and, over `B = (A₁)_h`,
`B ⊗ D₁ = Nil_B(1 ⊗ a)`: the Cartan subalgebras `D` and `D₁` agree over `Spec B = S₁ ∩ D(h)`. -/
theorem exists_isCartanSubalgebra_nil_extend
    (h0 : IsLocallyConstant fun s : PrimeSpectrum A ↦
      LieAlgebra.rank s.asIdeal.ResidueField (s.asIdeal.ResidueField ⊗[A] L))
    (hC2 : ∀ (A' : Type u) [CommRing A'] [Algebra A A'] (a : A' ⊗[A] L),
      IsQuasiRegular A' a → IsRegularSection A' a)
    {A₁ : Type u} [CommRing A₁] [Algebra A A₁] {D₁ : LieSubalgebra A₁ (A₁ ⊗[A] L)}
    (hD₁ : IsCartanSubalgebra A₁ D₁) (s : PrimeSpectrum A) {a : L}
    (haD : (1 : A₁) ⊗ₜ[A] a ∈ D₁)
    (ha : LieAlgebra.IsRegular s.asIdeal.ResidueField ((1 : s.asIdeal.ResidueField) ⊗ₜ[A] a)) :
    ∃ h ∉ s.asIdeal,
      IsCartanSubalgebra (Localization.Away h)
        (ExposeXIII.nil (Localization.Away h) ((1 : Localization.Away h) ⊗ₜ[A] a)) ∧
      lieSubalgebraBaseChange (Localization.Away (algebraMap A A₁ h)) D₁ =
        ExposeXIII.nil (Localization.Away (algebraMap A A₁ h))
          ((1 : Localization.Away (algebraMap A A₁ h)) ⊗ₜ[A₁] ((1 : A₁) ⊗ₜ[A] a)) := by
  obtain ⟨h, hsh, hreg, hsub⟩ := exists_isRegularSection_away_of_isRegular h0 hC2 s ha
  refine ⟨h, hsh, ?_, ?_⟩
  · obtain ⟨hq, D, hD, haD⟩ := hreg
    have e := eq_nil_of_isCartanSubalgebra hq hD haD
    exact e ▸ hD
  · have hq : IsQuasiRegular (Localization.Away (algebraMap A A₁ h))
        ((1 : Localization.Away (algebraMap A A₁ h)) ⊗ₜ[A₁] ((1 : A₁) ⊗ₜ[A] a)) := fun Q ↦ by
      have e1 := isRegular_fibre_baseChange_iff (A := A₁) (L := A₁ ⊗[A] L)
        (Localization.Away (algebraMap A A₁ h)) Q ((1 : A₁) ⊗ₜ[A] a)
      let Q₁ : PrimeSpectrum A₁ :=
        ⟨Q.asIdeal.comap (algebraMap A₁ (Localization.Away (algebraMap A A₁ h))),
          Ideal.IsPrime.comap _⟩
      have e2 := isRegular_fibre_baseChange_iff (A := A) (L := L) A₁ Q₁ a
      refine e1.2 (e2.2 (hsub ⟨Q₁.asIdeal.comap (algebraMap A A₁), Ideal.IsPrime.comap _⟩ ?_))
      intro hmem
      exact Q.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ hmem
        (IsLocalization.Away.algebraMap_isUnit (algebraMap A A₁ h)))
    exact eq_nil_of_isCartanSubalgebra hq (hD₁.baseChange (Localization.Away (algebraMap A A₁ h)))
      (Submodule.tmul_mem_baseChange_of_mem (1 : Localization.Away (algebraMap A A₁ h)) haD)

end C2

/-- For `h ∉ s`, the map `A_h → k(s)`. -/
noncomputable abbrev awayToResidueField (s : PrimeSpectrum A) {h : A} (hh : h ∉ s.asIdeal) :
    Localization.Away h →ₐ[A] s.asIdeal.ResidueField :=
  IsLocalization.Away.liftAlgHom (f := Algebra.ofId A s.asIdeal.ResidueField) h
    (isUnit_iff_ne_zero.2 (by
      change algebraMap A s.asIdeal.ResidueField h ≠ 0
      rwa [Ne, Ideal.algebraMap_residueField_eq_zero]))

/-- `Nil(c x) = Nil(x)` for a nonzero scalar `c`. -/
lemma nil_smul {K L : Type*} [Field K] [LieRing L] [LieAlgebra K L] {c : K} (hc : c ≠ 0)
    (x : L) : ExposeXIII.nil K (c • x) = ExposeXIII.nil K x := by
  ext y
  rw [ExposeXIII.mem_nil_iff, ExposeXIII.mem_nil_iff]
  refine exists_congr fun n ↦ ?_
  rw [map_smul, smul_pow, LinearMap.smul_apply, smul_eq_zero, or_iff_right (pow_ne_zero n hc)]

section C2a

variable [Module.Finite A L] [Module.Projective A L]

/-- **XIV 2.11 a)**, first assertion, over an affine base. Suppose (C₂) (as in
`exists_isRegularSection_away`). Let `s` be a point and `D₀` a Cartan subalgebra of the fibre
`L(s)` which contains a regular element `x` of `L(s)`. Then there are `h ∉ s` and a Cartan
subalgebra `D` of `A_h ⊗ L` whose fibre at `s` is `D₀`: the image of `D` in `k(s) ⊗ L` spans
`D₀`. -/
theorem exists_isCartanSubalgebra_span_eq
    (h0 : IsLocallyConstant fun s : PrimeSpectrum A ↦
      LieAlgebra.rank s.asIdeal.ResidueField (s.asIdeal.ResidueField ⊗[A] L))
    (hC2 : ∀ (A' : Type u) [CommRing A'] [Algebra A A'] (a : A' ⊗[A] L),
      IsQuasiRegular A' a → IsRegularSection A' a)
    (s : PrimeSpectrum A)
    {D₀ : LieSubalgebra s.asIdeal.ResidueField (s.asIdeal.ResidueField ⊗[A] L)}
    (hD₀ : ExposeXIII.IsCartanOverClosure s.asIdeal.ResidueField D₀)
    {x : s.asIdeal.ResidueField ⊗[A] L} (hxD₀ : x ∈ D₀)
    (hx : LieAlgebra.IsRegular s.asIdeal.ResidueField x) :
    ∃ (h : A) (hh : h ∉ s.asIdeal)
      (D : LieSubalgebra (Localization.Away h) (Localization.Away h ⊗[A] L)),
      IsCartanSubalgebra (Localization.Away h) D ∧
      Submodule.span s.asIdeal.ResidueField
        ((awayToResidueField s hh).toLinearMap.rTensor L '' (D : Set _)) = D₀.toSubmodule := by
  set K := s.asIdeal.ResidueField
  obtain ⟨h, hh, a, c, hc, hca, hreg⟩ := exists_isRegularSection_away h0 hC2 s hx
  set Ah := Localization.Away h
  obtain ⟨hq, D, hD, haD⟩ := hreg
  have hDnil : D = ExposeXIII.nil Ah ((1 : Ah) ⊗ₜ[A] a) := eq_nil_of_isCartanSubalgebra hq hD haD
  refine ⟨h, hh, D, hD, ?_⟩
  -- `D₀ = Nil(x) = Nil(c x)`
  have hD₀nil : D₀ = ExposeXIII.nil K x :=
    (ExposeXIII.existsUnique_isCartanOverClosure hx).unique ⟨hD₀, hxD₀⟩
      ⟨ExposeXIII.isCartanOverClosure_nil hx, (ExposeXIII.mem_nil_iff _ _ _).2 ⟨1, by simp⟩⟩
  have hcK : algebraMap A K c ≠ 0 := by rwa [Ne, Ideal.algebraMap_residueField_eq_zero]
  -- `K` as an `A_h`-algebra
  let ψ := awayToResidueField s hh
  let : Algebra Ah K := ψ.toRingHom.toAlgebra
  have : IsScalarTower A Ah K := IsScalarTower.of_algebraMap_eq fun r ↦ (ψ.commutes r).symm
  let e := cancelBaseChangeLieEquiv A Ah K L
  have he (y : Ah ⊗[A] L) : e ((1 : K) ⊗ₜ y) = ψ.toLinearMap.rTensor L y := by
    induction y using TensorProduct.induction_on with
    | zero => rw [tmul_zero, map_zero, map_zero]
    | add y z hy hz => rw [tmul_add, map_add, map_add, hy, hz]
    | tmul b l =>
      change AlgebraTensorModule.cancelBaseChange A Ah K K L ((1 : K) ⊗ₜ (b ⊗ₜ l)) = _
      rw [AlgebraTensorModule.cancelBaseChange_tmul, LinearMap.rTensor_tmul, Algebra.smul_def,
        mul_one]
      rfl
  -- the image of `K ⊗_{A_h} D` in `K ⊗ L` is the span of the image of `D`
  have himage : (D.toSubmodule.baseChange K).map
      (e.toLieHom : K ⊗[Ah] (Ah ⊗[A] L) →ₗ[K] K ⊗[A] L) =
      Submodule.span K (ψ.toLinearMap.rTensor L '' (D : Set _)) := by
    rw [Submodule.baseChange_eq_span, Submodule.map_span]
    congr 1
    ext z
    constructor
    · rintro ⟨_, ⟨d, hd, rfl⟩, rfl⟩
      exact ⟨d, hd, (he d).symm⟩
    · rintro ⟨d, hd, rfl⟩
      exact ⟨_, ⟨d, hd, rfl⟩, he d⟩
  -- `K ⊗_{A_h} D = Nil(1 ⊗ (1 ⊗ a))`
  set a' : K ⊗[Ah] (Ah ⊗[A] L) := (1 : K) ⊗ₜ[Ah] ((1 : Ah) ⊗ₜ[A] a)
  have hadK : LieAlgebra.ad K (K ⊗[Ah] (Ah ⊗[A] L)) a' =
      (LieAlgebra.ad Ah (Ah ⊗[A] L) ((1 : Ah) ⊗ₜ a)).baseChange K :=
    LieModule.toEnd_baseChange (R := Ah) (A := K) (L := Ah ⊗[A] L) (M := Ah ⊗[A] L) _
  have hDK : D.toSubmodule.baseChange K = (ExposeXIII.nil K a').toSubmodule := by
    apply le_antisymm
    · rw [Submodule.baseChange_eq_span, Submodule.span_le]
      rintro _ ⟨d, hd, rfl⟩
      have hd' : d ∈ ExposeXIII.nil Ah ((1 : Ah) ⊗ₜ[A] a) := by
        rw [← hDnil]
        exact hd
      obtain ⟨n, hn⟩ := (ExposeXIII.mem_nil_iff _ _ _).1 hd'
      refine (ExposeXIII.mem_nil_iff _ _ _).2 ⟨n, ?_⟩
      rw [hadK, ← LinearMap.baseChange_pow, TensorProduct.mk_apply, LinearMap.baseChange_tmul, hn,
        tmul_zero]
    · obtain ⟨π, hπ, hrange, hbij⟩ := (isRegularSection_iff hq).1 ⟨hq, D, hD, haD⟩
      have hrangeD : LinearMap.range π = D.toSubmodule := by rw [hrange, hDnil]
      have hrangeK : LinearMap.range (π.baseChange K) = D.toSubmodule.baseChange K := by
        rw [← range_baseChange_eq, hrangeD]
      have ha' : a' ∈ lieSubalgebraBaseChange K D := Submodule.tmul_mem_baseChange_of_mem _ haD
      have hf (y : K ⊗[Ah] (Ah ⊗[A] L)) :
          LieAlgebra.ad K _ a' (π.baseChange K y) ∈ LinearMap.range (π.baseChange K) := by
        rw [hrangeK]
        have hy : π.baseChange K y ∈ lieSubalgebraBaseChange K D := by
          rw [← LieSubalgebra.mem_toSubmodule, toSubmodule_lieSubalgebraBaseChange, ← hrangeK]
          exact ⟨y, rfl⟩
        exact (lieSubalgebraBaseChange K D).lie_mem ha' hy
      have hinj : Function.Injective
          (idempotentQuotMap (π.baseChange K) (LieAlgebra.ad K (K ⊗[Ah] (Ah ⊗[A] L)) a')) := by
        rw [hadK]
        have hbc : idempotentQuotMap (π.baseChange K)
            ((LieAlgebra.ad Ah (Ah ⊗[A] L) ((1 : Ah) ⊗ₜ a)).baseChange K) =
            (idempotentQuotMap π (LieAlgebra.ad Ah (Ah ⊗[A] L) ((1 : Ah) ⊗ₜ a))).baseChange K := by
          simp only [idempotentQuotMap, LinearMap.baseChange_add, LinearMap.baseChange_comp,
            LinearMap.baseChange_sub, LinearMap.baseChange_id]
        rw [hbc]
        exact (LinearEquiv.baseChange Ah K _ _ (LinearEquiv.ofBijective _ hbij)).injective
      intro z hz
      obtain ⟨n, hn⟩ := (ExposeXIII.mem_nil_iff _ _ _).1 hz
      have := mem_range_of_pow_eq_zero (isIdempotentElem_baseChange hπ K) hf hinj hn
      rwa [hrangeK] at this
  have hea : e a' = (1 : K) ⊗ₜ[A] a := by
    rw [he, LinearMap.rTensor_tmul, AlgHom.toLinearMap_apply, map_one]
  rw [← himage, hDK, map_nil_lieEquiv e a', hea, ← hca, nil_smul hcK x, hD₀nil]

end C2a

end SGA.SGA3.ExposeXIV
