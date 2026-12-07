/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import Mathlib.RingTheory.AdicCompletion.RingHom
import SGA.SGA3.ExposeXI.OpenImmersions
import SGA.SGA3.ExposeXI.SubgroupSchemeMain

/-!
# SGA 3, Exposé XI, 3.3 and 4.4: adic limits

Let `A` be a complete noetherian local ring with maximal ideal `𝔪`.

* `hom_ext_of_adic`: two morphisms from `Spec A` to a scheme are equal if they agree on all `Spec (A / 𝔪 ^ (n + 1))`.
* `commutesWithAdicLimits_yoneda`: the functor of points of a scheme commutes with adic limits (3.3): a compatible family of morphisms from the schemes
  `Spec (A / 𝔪 ^ (n + 1))` comes from exactly one morphism from `Spec A`.
* `commutesWithAdicLimits_multSubgroupFunctor`: 4.4 for a smooth affine group `G`: a compatible family of subgroups of multiplicative type over the schemes
  `Spec (A / 𝔪 ^ (n + 1))` comes from exactly one subgroup of multiplicative type over `Spec A`.

In SGA 4.4 is a lemma for 4.1, and `G` is any affine group. Here it is deduced from 4.1, whose proof in this project does not use 4.4.
-/

set_option backward.isDefEq.respectTransparency.types false

universe u

open CategoryTheory Limits Opposite AlgebraicGeometry IsLocalRing

namespace SGA.SGA3.ExposeXI

section Scheme

variable {A : Type u} [CommRing A] [IsLocalRing A]

/-- The closed subscheme of `Spec A` defined by `𝔪 ^ (n + 1)`. -/
noncomputable abbrev adicIncl (A : Type u) [CommRing A] [IsLocalRing A] (n : ℕ) : Spec (.of (A ⧸ maximalIdeal A ^ (n + 1))) ⟶ Spec (.of A) :=
  Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (maximalIdeal A ^ (n + 1))))

/-- The inclusion between two of these subschemes. -/
noncomputable abbrev adicTrans (A : Type u) [CommRing A] [IsLocalRing A] (n : ℕ) :
    Spec (.of (A ⧸ maximalIdeal A ^ (n + 1))) ⟶ Spec (.of (A ⧸ maximalIdeal A ^ (n + 1 + 1))) :=
  Spec.map (CommRingCat.ofHom (Ideal.Quotient.factor (Ideal.pow_le_pow_right (n + 1).le_succ)))

lemma adicTrans_adicIncl (n : ℕ) : adicTrans A n ≫ adicIncl A (n + 1) = adicIncl A n := by
  rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
  rfl

instance (n : ℕ) : Nontrivial (A ⧸ maximalIdeal A ^ (n + 1)) :=
  Ideal.Quotient.nontrivial_iff.mpr fun h ↦ (maximalIdeal.isMaximal A).ne_top (top_le_iff.mp (h ▸ Ideal.pow_le_self (Nat.succ_ne_zero n)))

/-- The scheme `Spec (A / 𝔪 ^ (n + 1))` has only one point. -/
lemma subsingleton_adic (n : ℕ) : Subsingleton (Spec (.of (A ⧸ maximalIdeal A ^ (n + 1)))) := by
  refine ⟨fun p q ↦ ?_⟩
  have key (p : PrimeSpectrum (A ⧸ maximalIdeal A ^ (n + 1))) : PrimeSpectrum.comap (Ideal.Quotient.mk (maximalIdeal A ^ (n + 1))) p = closedPoint A := by
    refine PrimeSpectrum.ext ((maximalIdeal.isMaximal A).eq_of_le (PrimeSpectrum.isPrime _).ne_top ?_).symm
    refine (PrimeSpectrum.isPrime (PrimeSpectrum.comap _ p)).le_of_pow_le (n := n + 1) fun a ha ↦ ?_
    change Ideal.Quotient.mk _ a ∈ p.asIdeal
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr ha]
    exact zero_mem _
  exact PrimeSpectrum.comap_injective_of_surjective _ Ideal.Quotient.mk_surjective ((key p).trans (key q).symm)

/-- The image of the point of `Spec (A / 𝔪 ^ (n + 1))` is the closed point of `Spec A`. -/
lemma adicIncl_apply (n : ℕ) (p : Spec (.of (A ⧸ maximalIdeal A ^ (n + 1)))) : adicIncl A n p = closedPoint A := by
  refine PrimeSpectrum.ext ((maximalIdeal.isMaximal A).eq_of_le (PrimeSpectrum.isPrime _).ne_top ?_).symm
  refine (PrimeSpectrum.isPrime (PrimeSpectrum.comap (Ideal.Quotient.mk (maximalIdeal A ^ (n + 1))) p)).le_of_pow_le (n := n + 1) fun a ha ↦ ?_
  change Ideal.Quotient.mk _ a ∈ p.asIdeal
  rw [Ideal.Quotient.eq_zero_iff_mem.mpr ha]
  exact zero_mem _

/-- A map from a local scheme factors through every open subset that contains the image of the closed point. -/
lemma range_subset_of_closedPoint {W : Scheme.{u}} (g : Spec (.of A) ⟶ W) {U : W.Opens} (h : g (closedPoint A) ∈ U) : Set.range g ⊆ U := by
  rintro _ ⟨y, rfl⟩
  exact (specializes_closedPoint (R := A) y |>.map g.continuous).mem_open U.isOpen h

/-- Two morphisms from the spectrum of a local ring that is separated for the `𝔪`-adic topology are equal if they agree on all `Spec (A / 𝔪 ^ (n + 1))`. -/
theorem hom_ext_of_adic [IsHausdorff (maximalIdeal A) A] {W : Scheme.{u}} {g g' : Spec (.of A) ⟶ W} (h : ∀ n, adicIncl A n ≫ g = adicIncl A n ≫ g') :
    g = g' := by
  obtain ⟨p⟩ : Nonempty (Spec (.of (A ⧸ maximalIdeal A ^ (0 + 1)))) := inferInstance
  have hpt : g (closedPoint A) = g' (closedPoint A) := by
    have h1 : (adicIncl A 0 ≫ g) p = (adicIncl A 0 ≫ g') p := by rw [h 0]
    rwa [Scheme.Hom.comp_apply, Scheme.Hom.comp_apply, adicIncl_apply] at h1
  obtain ⟨U, hU, hmem, -⟩ := exists_isAffineOpen_mem_and_subset (X := W) (x := g (closedPoint A)) (U := ⊤) trivial
  let j := hU.fromSpec
  have hj : Set.range j = U := hU.range_fromSpec
  have hg : Set.range g ⊆ Set.range j := hj ▸ range_subset_of_closedPoint g hmem
  have hg' : Set.range g' ⊆ Set.range j := hj ▸ range_subset_of_closedPoint g' (hpt ▸ hmem)
  let l := IsOpenImmersion.lift j g hg
  let l' := IsOpenImmersion.lift j g' hg'
  have hl : l ≫ j = g := IsOpenImmersion.lift_fac _ _ _
  have hl' : l' ≫ j = g' := IsOpenImmersion.lift_fac _ _ _
  have hn (n : ℕ) : adicIncl A n ≫ l = adicIncl A n ≫ l' := by
    rw [← cancel_mono j, Category.assoc, Category.assoc, hl, hl', h n]
  obtain ⟨f, hf⟩ := Spec.map_surjective l
  obtain ⟨f', hf'⟩ := Spec.map_surjective l'
  have hff : f = f' := by
    ext b
    have hA : IsHausdorff (maximalIdeal A) A := inferInstance
    refine eq_of_sub_eq_zero (hA.haus _ fun n ↦ ?_)
    have h1 (n : ℕ) : Ideal.Quotient.mk (maximalIdeal A ^ (n + 1)) (f.hom b) = Ideal.Quotient.mk (maximalIdeal A ^ (n + 1)) (f'.hom b) := by
      have h2 := hn n
      rw [← hf, ← hf', ← Spec.map_comp, ← Spec.map_comp, Spec.map_inj] at h2
      exact congr(($h2).hom b)
    rw [SModEq.zero, smul_eq_mul, Ideal.mul_top]
    exact Ideal.pow_le_pow_right n.le_succ (Ideal.Quotient.eq.mp (h1 n))
  rw [← hl, ← hl', ← hf, ← hf', hff]

/-- A compatible family of morphisms from the schemes `Spec (A / 𝔪 ^ (n + 1))` to a scheme comes from a morphism from `Spec A`, if `A` is complete for the
`𝔪`-adic topology. -/
theorem exists_hom_of_adic [IsAdicComplete (maximalIdeal A) A] {W : Scheme.{u}} (x : ∀ n, Spec (.of (A ⧸ maximalIdeal A ^ (n + 1))) ⟶ W)
    (hx : ∀ n, adicTrans A n ≫ x (n + 1) = x n) : ∃ g : Spec (.of A) ⟶ W, ∀ n, adicIncl A n ≫ g = x n := by
  obtain ⟨p₀⟩ : Nonempty (Spec (.of (A ⧸ maximalIdeal A ^ (0 + 1)))) := inferInstance
  -- all the points have the same image
  have hpt (n : ℕ) (p : Spec (.of (A ⧸ maximalIdeal A ^ (n + 1)))) : x n p = x 0 p₀ := by
    induction n with
    | zero => rw [(subsingleton_adic (A := A) 0).elim p p₀]
    | succ n ih =>
      obtain ⟨q⟩ : Nonempty (Spec (.of (A ⧸ maximalIdeal A ^ (n + 1)))) := inferInstance
      rw [← ih q, ← hx n, Scheme.Hom.comp_apply, (subsingleton_adic (A := A) (n + 1)).elim p (adicTrans A n q)]
  obtain ⟨U, hU, hmem, -⟩ := exists_isAffineOpen_mem_and_subset (X := W) (x := x 0 p₀) (U := ⊤) trivial
  let j := hU.fromSpec
  have hj : Set.range j = U := hU.range_fromSpec
  have hr (n : ℕ) : Set.range (x n) ⊆ Set.range j := by
    rw [hj]
    rintro _ ⟨p, rfl⟩
    rw [hpt n p]
    exact hmem
  let l (n : ℕ) := IsOpenImmersion.lift j (x n) (hr n)
  have hl (n : ℕ) : l n ≫ j = x n := IsOpenImmersion.lift_fac _ _ _
  have hll (n : ℕ) : adicTrans A n ≫ l (n + 1) = l n := by
    rw [← cancel_mono j, Category.assoc, hl, hl, hx]
  -- the ring homomorphisms
  let f (n : ℕ) : Γ(W, U) →+* A ⧸ maximalIdeal A ^ (n + 1) := (Spec.preimage (l n)).hom
  have hf (n : ℕ) : Spec.map (CommRingCat.ofHom (f n)) = l n := Spec.map_preimage (l n)
  have hmono : StrictMono fun n : ℕ ↦ n + 1 := fun a b h ↦ Nat.succ_lt_succ h
  have hff {n : ℕ} : (Ideal.Quotient.factorPow (maximalIdeal A) (hmono.monotone n.le_succ)).comp (f (n + 1)) = f n := by
    have h1 := hll n
    rw [← hf, ← hf, ← Spec.map_comp, Spec.map_inj] at h1
    exact congr(($h1).hom)
  let F := IsAdicComplete.StrictMono.liftRingHom (maximalIdeal A) hmono f hff
  refine ⟨Spec.map (CommRingCat.ofHom F) ≫ j, fun n ↦ ?_⟩
  have h1 : (Ideal.Quotient.mk (maximalIdeal A ^ (n + 1))).comp F = f n :=
    IsAdicComplete.StrictMono.mk_comp_liftRingHom (maximalIdeal A) hmono f hff
  rw [← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp, h1, hf, hl]

end Scheme

variable {S : Scheme.{u}}

/-- XI 3.3: the functor of points of a scheme over `S` commutes with adic limits. -/
theorem commutesWithAdicLimits_yoneda (Y : Over S) : CommutesWithAdicLimits (yoneda.obj Y) := by
  intro A _ _ _ _ t x hx
  have hx' (n : ℕ) : adicTrans A n ≫ (x (n + 1)).left = (x n).left := congrArg CommaMorphism.left (hx n)
  obtain ⟨g, hg⟩ := exists_hom_of_adic (fun n ↦ (x n).left) hx'
  have hgt : g ≫ Y.hom = t := hom_ext_of_adic fun n ↦ by
    rw [← Category.assoc, hg]
    exact Over.w (x n)
  refine ⟨Over.homMk g hgt, fun n ↦ Over.OverMorphism.ext (hg n), fun y hy ↦ Over.OverMorphism.ext (hom_ext_of_adic fun n ↦ ?_)⟩
  exact (congrArg CommaMorphism.left (hy n)).trans (hg n).symm

/-- XI 4.4 for a smooth affine group `G` over `S`: the functor of the subgroups of multiplicative type of `G` commutes with adic limits. Let `A` be a
complete noetherian local ring with maximal ideal `𝔪`, and `Spec A` a scheme over `S`. A compatible family of subgroups of multiplicative type of `G` over
the schemes `Spec (A / 𝔪 ^ (n + 1))` comes from exactly one subgroup of multiplicative type over `Spec A`. (SGA: `G` is any affine group over `Spec A`,
and the subgroups are of finite type.) -/
theorem commutesWithAdicLimits_multSubgroupFunctor (G : Grp (Over S)) [IsAffineHom G.X.hom] [Smooth G.X.hom] :
    CommutesWithAdicLimits (multSubgroupFunctor G) := by
  obtain ⟨Y, y, -, -, hy⟩ := exists_subgroupScheme G
  intro A _ _ _ _ t x hx
  -- the family as a family of maps to the scheme of subgroups
  choose f hf using fun n ↦ (hy (nilOver t (maximalIdeal A ^ (n + 1)))).2 (x n)
  have hcomp {T T' : Over S} (a : T' ⟶ T) (b : T ⟶ Y) : (multSubgroupFunctor G).map (a ≫ b).op y =
      (multSubgroupFunctor G).map a.op ((multSubgroupFunctor G).map b.op y) := (map_map_op (multSubgroupFunctor G) a b y).symm
  have hff (n : ℕ) : nilTrans t (Ideal.pow_le_pow_right (n + 1).le_succ) ≫ f (n + 1) = f n := (hy _).1 (by
    dsimp only
    rw [hcomp]
    refine Eq.trans ?_ (hf n).symm
    rw [← hx n]
    exact congrArg _ (hf (n + 1)))
  obtain ⟨g, hg, hguniq⟩ := commutesWithAdicLimits_yoneda Y t f hff
  have hg' (n : ℕ) : nilIncl t (maximalIdeal A ^ (n + 1)) ≫ g = f n := hg n
  refine ⟨(multSubgroupFunctor G).map g.op y, fun n ↦ ?_, fun z hz ↦ ?_⟩
  · rw [← hcomp, hg']
    exact hf n
  · obtain ⟨g', rfl⟩ := (hy (Over.mk t)).2 z
    have h1 : g' = g := hguniq g' fun n ↦ (hy _).1 (by
      refine (hcomp _ _).trans ((hz n).trans (hf n).symm))
    rw [h1]

end SGA.SGA3.ExposeXI
