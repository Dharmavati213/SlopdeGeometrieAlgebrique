/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
import Mathlib.AlgebraicGeometry.Noetherian
import Mathlib.RingTheory.Ideal.KrullsHeightTheorem
import SGA.Foundations.Limits.PropertiesLimitSeparated
import SGA.SGA4.ExposeVIII.ConservativePoints

/-!
# SGA 4, Exposé VIII, 3.13 c): points with finite closure

* `isConservative_locallyClosedPoints`: let `X` be locally noetherian, and `E` the set of the points `x` such that `{x}` is locally closed. The stalks at
  geometric points over `E` form a conservative family.
* `finite_closure_iff_isLocallyClosed`: if `X` is noetherian, `{x}` is locally closed if and only if the closure of `x` is finite (EGA IV 10.5.3).
* `isConservative_finiteClosure`: VIII 3.13 c) for `X` noetherian: the points with finite closure are enough.

SGA says 3.13 c) for `X` locally noetherian. This is false if `X` is not quasi-compact. Example, checked by hand: glue infinitely many spectra of discrete
valuation rings of one field `K` along `Spec K`. The points with finite closure are the closed points. Extend the constant sheaf `ℤ` on `Spec K` by zero.
Its stalks at the closed points are zero. For such an `X`, take the points `x` with `{x}` locally closed.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry PrimeSpectrum

namespace SGA.SGA4.ExposeVIII

section Algebra

/-- Let `A` be a noetherian domain and `f ≠ 0`. If `f` lies in every prime ideal other than `0`, then `A` has finitely many prime ideals. -/
theorem finite_primeSpectrum_of_forall_mem {A : Type*} [CommRing A] [IsDomain A] [IsNoetherianRing A] (f : A) (hf : f ≠ 0)
    (h : ∀ q : Ideal A, q.IsPrime → q ≠ ⊥ → f ∈ q) : Finite (PrimeSpectrum A) := by
  have hfin : (Ideal.span {f}).minimalPrimes.Finite := Ideal.finite_minimalPrimes_of_isNoetherianRing A _
  have key (q : Ideal A) (hq : q.IsPrime) (hq0 : q ≠ ⊥) : q ∈ (Ideal.span {f}).minimalPrimes := by
    by_contra hqM
    have hfq : Ideal.span {f} ≤ q := (Ideal.span_singleton_le_iff_mem q).2 (h q hq hq0)
    -- an element of `q` outside all minimal primes over `f`
    have hna : ¬ (q : Set A) ⊆ ⋃ p ∈ (hfin.toFinset : Set (Ideal A)), (p : Set A) := by
      rw [Ideal.subset_union_prime (f := fun p : Ideal A ↦ p) ⊥ ⊥ (fun p hp _ _ ↦ ((hfin.mem_toFinset).1 hp).1.1)]
      rintro ⟨p, hp, hqp⟩
      have hp' := hfin.mem_toFinset.1 hp
      have : q = p := le_antisymm hqp (hp'.2 ⟨hq, hfq⟩ hqp)
      exact hqM (this ▸ hp')
    obtain ⟨a, haq, ha⟩ := Set.not_subset.1 hna
    have haM (p : Ideal A) (hp : p ∈ (Ideal.span {f}).minimalPrimes) : a ∉ p := fun hap ↦
      ha (Set.mem_biUnion (by simpa using hp) hap)
    -- a minimal prime over `a`
    obtain ⟨r, hr, hrq⟩ := Ideal.exists_minimalPrimes_le ((Ideal.span_singleton_le_iff_mem q).2 haq)
    have har : a ∈ r := hr.1.2 (Ideal.mem_span_singleton_self a)
    have hrp : r.IsPrime := hr.1.1
    have hr0 : r ≠ ⊥ := by
      rintro rfl
      obtain ⟨p, hp, -⟩ := Ideal.exists_minimalPrimes_le hfq
      rw [Ideal.mem_bot] at har
      exact haM p hp (har ▸ p.zero_mem)
    obtain ⟨p, hp, hpr⟩ := Ideal.exists_minimalPrimes_le ((Ideal.span_singleton_le_iff_mem r).2 (h r hrp hr0))
    have hpp : p.IsPrime := hp.1.1
    have hp0 : ⊥ < p := bot_lt_iff_ne_bot.2 fun e ↦ hf (by
      have := hp.1.2 (Ideal.mem_span_singleton_self f)
      rwa [e, Ideal.mem_bot] at this)
    have hlt : p < r := lt_of_le_of_ne hpr fun e ↦ haM p hp (e ▸ har)
    have hbot : (⊥ : Ideal A).IsPrime := Ideal.isPrime_bot
    have h₁ := Ideal.height_le_one_of_isPrincipal_of_mem_minimalPrimes (Ideal.span {a}) r hr
    have h₂ : (⊥ : Ideal A).height < p.height := Ideal.height_strict_mono_of_isPrime hp0
    have h₃ : p.height < r.height := Ideal.height_strict_mono_of_isPrime hlt
    have h₄ : (1 : ℕ∞) ≤ p.height := Order.one_le_iff_pos.2 (lt_of_le_of_lt zero_le h₂)
    exact absurd (h₄.trans_lt h₃) (not_lt.2 h₁)
  have hfin' : {q : Ideal A | q.IsPrime}.Finite :=
    (hfin.insert ⊥).subset fun q hq ↦ by
      by_cases hq0 : q = ⊥
      · exact Or.inl hq0
      · exact Or.inr (key q hq hq0)
  have := hfin'.to_subtype
  exact Finite.of_injective (fun q : PrimeSpectrum A ↦ (⟨q.asIdeal, q.isPrime⟩ : {q : Ideal A | q.IsPrime})) fun q q' e ↦
    PrimeSpectrum.ext (congrArg Subtype.val e)

/-- In the spectrum of a noetherian ring, the closure of a locally closed point is finite. -/
theorem finite_closure_primeSpectrum {A : Type*} [CommRing A] [IsNoetherianRing A] {x : PrimeSpectrum A}
    (hx : IsLocallyClosed ({x} : Set (PrimeSpectrum A))) : (closure {x}).Finite := by
  obtain ⟨U, Z, hU, hZ, e⟩ := hx
  have hxU : x ∈ U ∩ Z := e ▸ rfl
  obtain ⟨_, ⟨f, rfl⟩, hxf, hfU⟩ := isTopologicalBasis_basic_opens.exists_subset_of_mem_open hxU.1 hU
  have hclZ : closure {x} ⊆ Z := hZ.closure_subset_iff.2 (Set.singleton_subset_iff.2 hxU.2)
  have hcl : closure {x} = Set.range (comap (Ideal.Quotient.mk x.asIdeal)) := by
    rw [PrimeSpectrum.closure_singleton, range_comap_of_surjective _ _ Ideal.Quotient.mk_surjective, Ideal.mk_ker]
  have hfx : f ∉ x.asIdeal := hxf
  have : Finite (PrimeSpectrum (A ⧸ x.asIdeal)) := by
    refine finite_primeSpectrum_of_forall_mem (Ideal.Quotient.mk x.asIdeal f) (fun h ↦ hfx (Ideal.Quotient.eq_zero_iff_mem.1 h)) fun q hq hq0 ↦ ?_
    by_contra hfq
    let y : PrimeSpectrum A := comap (Ideal.Quotient.mk x.asIdeal) ⟨q, hq⟩
    have hy : y ∈ closure {x} := hcl ▸ ⟨_, rfl⟩
    have hyx : y = x := by
      have : y ∈ U ∩ Z := ⟨hfU hfq, hclZ hy⟩
      rwa [← e] at this
    refine hq0 (le_bot_iff.1 fun b hb ↦ ?_)
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective b
    have hby : b ∈ y.asIdeal := hb
    rw [hyx] at hby
    exact Ideal.Quotient.eq_zero_iff_mem.2 hby
  rw [hcl]
  exact Set.finite_range _

end Algebra

section Topology

/-- In a constructible set, each point lies in a locally closed subset. -/
theorem exists_isLocallyClosed_of_isConstructible {T : Type*} [TopologicalSpace T] {s : Set T} (hs : Topology.IsConstructible s) :
    (∀ x ∈ s, ∃ t, IsLocallyClosed t ∧ x ∈ t ∧ t ⊆ s) ∧ ∀ x ∉ s, ∃ t, IsLocallyClosed t ∧ x ∈ t ∧ t ⊆ sᶜ := by
  induction hs using Topology.IsConstructible.empty_union_induction with
  | open_retrocompact U hU _ =>
    exact ⟨fun x hx ↦ ⟨U, hU.isLocallyClosed, hx, subset_rfl⟩, fun x hx ↦ ⟨Uᶜ, hU.isClosed_compl.isLocallyClosed, hx, subset_rfl⟩⟩
  | union s _ t _ hs ht =>
    refine ⟨?_, fun x hx ↦ ?_⟩
    · rintro x (hx | hx)
      · obtain ⟨a, ha, hxa, has⟩ := hs.1 x hx
        exact ⟨a, ha, hxa, has.trans Set.subset_union_left⟩
      · obtain ⟨a, ha, hxa, has⟩ := ht.1 x hx
        exact ⟨a, ha, hxa, has.trans Set.subset_union_right⟩
    · obtain ⟨a, ha, hxa, has⟩ := hs.2 x fun h ↦ hx (Or.inl h)
      obtain ⟨b, hb, hxb, hbt⟩ := ht.2 x fun h ↦ hx (Or.inr h)
      exact ⟨a ∩ b, ha.inter hb, ⟨hxa, hxb⟩, fun y hy h ↦ h.elim (has hy.1) (hbt hy.2)⟩
  | compl s _ hs =>
    exact ⟨hs.2, fun x hx ↦ by simpa only [compl_compl] using hs.1 x (not_not.1 hx)⟩

/-- A constructible set with one point is locally closed. -/
theorem isLocallyClosed_singleton_of_isConstructible {T : Type*} [TopologicalSpace T] {x : T} (hs : Topology.IsConstructible ({x} : Set T)) :
    IsLocallyClosed ({x} : Set T) := by
  obtain ⟨t, ht, hxt, hts⟩ := (exists_isLocallyClosed_of_isConstructible hs).1 x rfl
  rwa [← hts.antisymm (Set.singleton_subset_iff.2 hxt)]

/-- The closure of a point of an open subset, inside this open subset. -/
theorem preimage_closure_singleton {T S : Type*} [TopologicalSpace T] [TopologicalSpace S] {i : T → S} (hi : Topology.IsOpenEmbedding i) (t : T) :
    i ⁻¹' closure {i t} = closure {t} := by
  rw [hi.isOpenMap.preimage_closure_eq_closure_preimage hi.continuous]
  congr 1
  ext y
  exact hi.injective.eq_iff

end Topology

variable {X : Scheme.{u}}

/-- EGA IV 10.5.3: on a noetherian scheme, the closure of a point `x` is finite if and only if `{x}` is locally closed. -/
theorem finite_closure_iff_isLocallyClosed [IsNoetherian X] (x : X) : (closure {x}).Finite ↔ IsLocallyClosed ({x} : Set X) := by
  constructor
  · intro h
    -- remove the closures of the other points of the closure
    let Z : Set X := ⋃ y ∈ closure {x} \ {x}, closure {y}
    have hZ : IsClosed Z := (h.subset Set.sdiff_subset).isClosed_biUnion fun _ _ ↦ isClosed_closure
    refine ⟨Zᶜ, closure {x}, hZ.isOpen_compl, isClosed_closure, ?_⟩
    ext y
    constructor
    · rintro rfl
      refine ⟨fun hy ↦ ?_, subset_closure rfl⟩
      obtain ⟨z, hz, hyz⟩ := Set.mem_iUnion₂.1 hy
      have h₁ : y ⤳ z := specializes_iff_mem_closure.2 hz.1
      have h₂ : z ⤳ y := specializes_iff_mem_closure.2 hyz
      exact hz.2 (h₁.antisymm h₂).eq.symm
    · rintro ⟨hy, hyx⟩
      by_contra hne
      exact hy (Set.mem_biUnion (⟨hyx, hne⟩ : y ∈ closure {x} \ {x}) (subset_closure rfl))
  · intro h
    let 𝒰 := X.affineOpenCover
    obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover (fun i : 𝒰.I₀ ↦ Set.range (𝒰.f i)) (fun i ↦ (𝒰.f i).isOpenEmbedding.isOpen_range)
      fun x _ ↦ Set.mem_iUnion.2 (𝒰.openCover.exists_eq x)
    have key (i : 𝒰.I₀) : (closure {x} ∩ Set.range (𝒰.f i)).Finite := by
      by_cases hx : x ∈ Set.range (𝒰.f i)
      · obtain ⟨y, rfl⟩ := hx
        have hnoeth : IsNoetherianRing (𝒰.X i) :=
          have : IsLocallyNoetherian (Spec (𝒰.X i)) := isLocallyNoetherian_of_isOpenImmersion (𝒰.f i)
          isLocallyNoetherian_Spec.1 this
        have hy : IsLocallyClosed ({y} : Set (PrimeSpectrum (𝒰.X i))) := by
          have h₁ := h.preimage (𝒰.f i).continuous
          have h₂ : (𝒰.f i) ⁻¹' {𝒰.f i y} = {y} := by
            ext z
            exact (𝒰.f i).isOpenEmbedding.injective.eq_iff
          rwa [h₂] at h₁
        rw [← Set.image_preimage_eq_inter_range]
        refine Set.Finite.image _ ?_
        have h₃ : (𝒰.f i) ⁻¹' closure {𝒰.f i y} = closure {y} := preimage_closure_singleton (𝒰.f i).isOpenEmbedding y
        rw [h₃]
        exact finite_closure_primeSpectrum hy
      · refine Set.Finite.subset Set.finite_empty ?_
        rintro z ⟨hz, hzr⟩
        exact hx ((specializes_iff_mem_closure.2 hz).mem_open (𝒰.f i).isOpenEmbedding.isOpen_range hzr)
    refine (t.finite_toSet.biUnion fun i _ ↦ key i).subset fun y hy ↦ ?_
    obtain ⟨i, hi, hyi⟩ := Set.mem_iUnion₂.1 (ht (Set.mem_univ y))
    exact Set.mem_biUnion hi ⟨hy, hyi⟩

/-- The set of points `x` such that `{x}` is locally closed. -/
def locallyClosedPoints (X : Scheme.{u}) : Set X := {x | IsLocallyClosed ({x} : Set X)}

/-- VIII.3.13 c), in the right form: on a locally noetherian scheme, the points `x` such that `{x}` is locally closed satisfy the condition. -/
theorem isEtaleVeryDense_locallyClosedPoints [IsLocallyNoetherian X] : IsEtaleVeryDense (locallyClosedPoints X) := by
  intro W U hU
  let h : W.left ⟶ X := W.hom
  have hW : Etale h := W.prop
  by_contra hne
  obtain ⟨w₀, hw₀⟩ : ∃ w : W.left, w ∉ U := by
    by_contra hc
    push Not at hc
    exact hne (TopologicalSpace.Opens.ext (Set.eq_univ_of_forall hc))
  -- affine neighbourhoods of `w₀` and of its image
  obtain ⟨V, hV, hhV, -⟩ := exists_isAffineOpen_mem_and_subset (x := h w₀) (U := ⊤) trivial
  obtain ⟨W₁, hW₁, hwW₁, hle⟩ := exists_isAffineOpen_mem_and_subset (x := w₀) (U := h ⁻¹ᵁ V) hhV
  have hVa : IsAffine (V : Scheme.{u}) := hV
  have hWa : IsAffine (W₁ : Scheme.{u}) := hW₁
  have hVn : IsNoetherian (V : Scheme.{u}) :=
    have : IsLocallyNoetherian (V : Scheme.{u}) := isLocallyNoetherian_of_isOpenImmersion V.ι
    { }
  have hlocW : IsLocallyNoetherian W.left := LocallyOfFiniteType.isLocallyNoetherian h
  have hWn : IsNoetherian (W₁ : Scheme.{u}) :=
    have : IsLocallyNoetherian (W₁ : Scheme.{u}) := isLocallyNoetherian_of_isOpenImmersion W₁.ι
    { }
  -- a point of the complement of `U` which is closed in the affine neighbourhood
  obtain ⟨z, hzU, hz⟩ := IsClosed.exists_closed_singleton (X := (W₁ : Scheme.{u})) (S := W₁.ι ⁻¹' (U : Set W.left)ᶜ)
    (U.isOpen.isClosed_compl.preimage W₁.ι.continuous) ⟨⟨w₀, hwW₁⟩, hw₀⟩
  refine hzU (hU (W₁.ι z) ?_)
  -- its image is a locally closed point of `V`
  let g : (W₁ : Scheme.{u}) ⟶ (V : Scheme.{u}) := IsOpenImmersion.lift V.ι (W₁.ι ≫ h) (by
    rintro _ ⟨y, rfl⟩
    rw [Scheme.Opens.range_ι]
    exact hle y.2)
  have hg : g ≫ V.ι = W₁.ι ≫ h := IsOpenImmersion.lift_fac _ _ _
  have hfp : LocallyOfFinitePresentation (g ≫ V.ι) := by
    rw [hg]
    infer_instance
  have hfp' : LocallyOfFinitePresentation g := LocallyOfFinitePresentation.of_comp g V.ι
  have hzc : Topology.IsConstructible ({z} : Set (W₁ : Scheme.{u})) := by
    have h₁ := ((TopologicalSpace.NoetherianSpace.isCompact ({z} : Set (W₁ : Scheme.{u}))ᶜ).isConstructible hz.isOpen_compl).compl
    rwa [compl_compl] at h₁
  have h₂ := g.isConstructible_image hzc
  rw [Set.image_singleton] at h₂
  have h₃ := isLocallyClosed_singleton_of_isConstructible h₂
  have h₄ := h₃.image V.ι.isOpenEmbedding.isInducing V.ι.isOpenEmbedding.isOpen_range.isLocallyClosed
  rw [Set.image_singleton] at h₄
  have h₅ : V.ι (g z) = W.hom (W₁.ι z) := by
    rw [← Scheme.Hom.comp_apply, hg]
    rfl
  rw [h₅] at h₄
  exact h₄

/-- VIII.3.13 c), in the right form: on a locally noetherian scheme, the stalks at geometric points over the points `x` such that `{x}` is locally closed
form a conservative family. -/
theorem isConservative_locallyClosedPoints [IsLocallyNoetherian X] {ι : Type*} {Ω : ι → Type u} [∀ i, Field (Ω i)] [∀ i, IsSepClosed (Ω i)]
    (s : ∀ i, Spec (.of (Ω i)) ⟶ X) (hs : locallyClosedPoints X ⊆ ⋃ i, Set.range (s i)) :
    (ObjectProperty.ofObj (fun i => Scheme.pointSmallEtale (s i))).IsConservativeFamilyOfPoints :=
  isConservative_of_veryDense isEtaleVeryDense_locallyClosedPoints s hs

/-- VIII.3.13 c), for `X` noetherian: the stalks at geometric points over the points with finite closure form a conservative family. -/
theorem isConservative_finiteClosure [IsNoetherian X] {ι : Type*} {Ω : ι → Type u} [∀ i, Field (Ω i)] [∀ i, IsSepClosed (Ω i)]
    (s : ∀ i, Spec (.of (Ω i)) ⟶ X) (hs : {x : X | (closure {x}).Finite} ⊆ ⋃ i, Set.range (s i)) :
    (ObjectProperty.ofObj (fun i => Scheme.pointSmallEtale (s i))).IsConservativeFamilyOfPoints :=
  isConservative_locallyClosedPoints s fun x hx ↦ hs ((finite_closure_iff_isLocallyClosed x).2 hx)

end SGA.SGA4.ExposeVIII
