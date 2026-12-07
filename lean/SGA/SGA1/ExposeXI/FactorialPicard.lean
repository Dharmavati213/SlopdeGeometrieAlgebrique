/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import Mathlib.RingTheory.UniqueFactorizationDomain.ClassGroup
import SGA.Foundations.Picard.PoleDivisor
import SGA.SGA1.ExposeXI.PicardComparison

/-!
# SGA 1, Exposé XI, 6.5: the spectrum of a factorial ring

XI.6.5 says `H¹(S, μ_n) ≅ Aˣ / Aˣⁿ` if `ₙPic(S) = 0`. SGA's example: `S` is the spectrum of a factorial
ring. We prove that `Pic(S) = 0` if `S` is affine, integral, and the class group of `Γ(S, 𝒪_S)` is trivial
(`Pic_subsingleton_of_classGroup`). A factorial ring has a trivial class group.

The proof: the transition functions `g₀ᵢ` of a line bundle are rational functions. The rational functions
`f` such that `f g₀ᵢ` is regular on `Uᵢ` for all `i` form an invertible fractional ideal. Its generator
gives a trivialization of the line bundle.
-/

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite

namespace SGA.SGA1.ExposeXI

section Algebra

variable {A K : Type*} [CommRing A] [IsDomain A] [Field K] [Algebra A K]
  {ι : Type*} (h : ι → A)

/-- The elements `f` of `K` such that `f aᵢ` lies in `A[1/hᵢ]` for all `i`. -/
def regularSubmodule (a : ι → K) : Submodule A K where
  carrier := {f | ∀ i, ∃ N : ℕ, h i ^ N • (f * a i) ∈ (1 : Submodule A K)}
  add_mem' {f g} hf hg i := by
    obtain ⟨N, hN⟩ := hf i
    obtain ⟨M, hM⟩ := hg i
    refine ⟨N + M, ?_⟩
    rw [add_mul, smul_add]
    refine add_mem ?_ ?_
    · rw [add_comm N M, pow_add, mul_smul]
      exact Submodule.smul_mem _ _ hN
    · rw [pow_add, mul_smul]
      exact Submodule.smul_mem _ _ hM
  zero_mem' i := ⟨0, by simp⟩
  smul_mem' c f hf i := by
    obtain ⟨N, hN⟩ := hf i
    refine ⟨N, ?_⟩
    rw [smul_mul_assoc, smul_comm]
    exact Submodule.smul_mem _ _ hN

variable [IsFractionRing A K]

/-- Let `A` be a domain whose class group is trivial, and let `hᵢ` be finitely many elements which
generate the unit ideal. If `aᵢ` are nonzero rational functions and `aᵢ / aⱼ` is regular on `D(hᵢ hⱼ)` for all
`i`, `j`, then there is a nonzero rational function `f` such that `f aᵢ` and its inverse are regular on `D(hᵢ)`
for all `i`. -/
theorem exists_regular_of_classGroup [Subsingleton (ClassGroup A)] [Finite ι]
    (hspan : Ideal.span (Set.range h) = ⊤) (a : ι → K) (ha : ∀ i, a i ≠ 0)
    (hreg : ∀ i j, ∃ N : ℕ, (h i * h j) ^ N • (a i / a j) ∈ (1 : Submodule A K)) :
    ∃ f : K, f ≠ 0 ∧ (∀ i, ∃ N : ℕ, h i ^ N • (f * a i) ∈ (1 : Submodule A K)) ∧
      ∀ i, ∃ N : ℕ, h i ^ N • (f * a i)⁻¹ ∈ (1 : Submodule A K) := by
  classical
  have := Fintype.ofFinite ι
  let I := regularSubmodule h a
  let J := regularSubmodule h fun i ↦ (a i)⁻¹
  -- one exponent for all pairs
  choose N hN using hreg
  let M : ℕ := ∑ i, ∑ j, N i j
  have hM (i j) : (h i * h j) ^ M • (a i / a j) ∈ (1 : Submodule A K) := by
    have hle : N i j ≤ M :=
      (Finset.single_le_sum (f := fun j ↦ N i j) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)).trans
        (Finset.single_le_sum (f := fun i ↦ ∑ j, N i j) (fun _ _ ↦ Nat.zero_le _)
          (Finset.mem_univ i))
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hle
    rw [hd, add_comm, pow_add, mul_smul]
    exact Submodule.smul_mem _ _ (hN i j)
  have hI (i) : h i ^ M • (a i)⁻¹ ∈ I := fun j ↦ ⟨M, by
    have := hM j i
    rwa [mul_pow, mul_smul, div_eq_inv_mul, ← smul_mul_assoc] at this⟩
  have hJ (i) : h i ^ M • a i ∈ J := fun j ↦ ⟨M, by
    have := hM i j
    rwa [mul_comm (h i), mul_pow, mul_smul, div_eq_mul_inv, ← smul_mul_assoc] at this⟩
  have hIJ : I * J = 1 := by
    refine le_antisymm (Submodule.mul_le.2 fun f hf g hg ↦ ?_) ?_
    · refine Submodule.mem_of_span_eq_top_of_smul_pow_mem _ _ hspan _ ?_
      rintro ⟨_, i, rfl⟩
      obtain ⟨n, hn⟩ := hf i
      obtain ⟨m, hm⟩ := hg i
      refine ⟨n + m, ?_⟩
      have e : h i ^ (n + m) • (f * g) = h i ^ n • (f * a i) * h i ^ m • (g * (a i)⁻¹) := by
        rw [smul_mul_smul_comm, ← pow_add]
        congr 1
        have := ha i
        field_simp
      change h i ^ (n + m) • (f * g) ∈ _
      rw [e]
      simpa using Submodule.mul_mem_mul hn hm
    · rw [Submodule.one_le]
      refine Submodule.mem_of_span_eq_top_of_smul_pow_mem _ _ hspan _ ?_
      rintro ⟨_, i, rfl⟩
      refine ⟨M + M, ?_⟩
      have e : h i ^ (M + M) • (1 : K) = h i ^ M • (a i)⁻¹ * h i ^ M • a i := by
        rw [smul_mul_smul_comm, ← pow_add, inv_mul_cancel₀ (ha i)]
      change h i ^ (M + M) • (1 : K) ∈ _
      rw [e]
      exact Submodule.mul_mem_mul (hI i) (hJ i)
  -- a generator of `I`
  let uI : (Submodule A K)ˣ := ⟨I, J, hIJ, by rw [mul_comm, hIJ]⟩
  let vI : (FractionalIdeal (nonZeroDivisors A) K)ˣ :=
    FractionalIdeal.unitsMulEquivSubmodule.symm uI
  have hvI : ((vI : FractionalIdeal (nonZeroDivisors A) K) : Submodule A K) = I :=
    congrArg Units.val
      ((FractionalIdeal.unitsMulEquivSubmodule (S := nonZeroDivisors A)).apply_symm_apply uI)
  obtain ⟨f, hf⟩ := (ClassGroup.isPrincipal_coeSubmodule_of_isUnit
    (vI : FractionalIdeal (nonZeroDivisors A) K) vI.isUnit).1
  rw [hvI] at hf
  have hfI : f ∈ I := hf ▸ Submodule.mem_span_singleton_self f
  have h1 : (1 : K) ∈ I * J := by rw [hIJ]; exact Submodule.one_le.1 le_rfl
  rw [hf, Submodule.mem_span_singleton_mul] at h1
  obtain ⟨g, hg, hfg⟩ := h1
  have hf0 : f ≠ 0 := by
    rintro rfl
    simp at hfg
  refine ⟨f, hf0, hfI, fun i ↦ ?_⟩
  obtain ⟨n, hn⟩ := hg i
  refine ⟨n, ?_⟩
  rwa [mul_inv, ← eq_inv_of_mul_eq_one_right hfg]

end Algebra

section Geometry

variable {X : Scheme.{u}}

/-- The cocycle condition of a line bundle for germs. -/
lemma germ_g_mul_germ_g (L : X.LineBundle) (i j k : L.ι) (x : X)
    (hij : x ∈ L.U i ⊓ L.U j) (hjk : x ∈ L.U j ⊓ L.U k) (hik : x ∈ L.U i ⊓ L.U k) :
    X.presheaf.germ (L.U i ⊓ L.U j) x hij (L.g i j) *
        X.presheaf.germ (L.U j ⊓ L.U k) x hjk (L.g j k) =
      X.presheaf.germ (L.U i ⊓ L.U k) x hik (L.g i k) := by
  have h : x ∈ L.U i ⊓ L.U j ⊓ L.U k := ⟨hij, hik.2⟩
  have e := congrArg (X.presheaf.germ (L.U i ⊓ L.U j ⊓ L.U k) x h) (L.cocycle i j k)
  rwa [map_mul, TopCat.Presheaf.germ_res_apply, TopCat.Presheaf.germ_res_apply,
    TopCat.Presheaf.germ_res_apply] at e

variable [IsIntegral X] [IsAffine X]

/-- The Picard group of an integral affine scheme is trivial if the class group of its ring is
trivial. -/
theorem Pic_subsingleton_of_classGroup [Subsingleton (ClassGroup Γ(X, ⊤))] :
    Subsingleton X.Pic := by
  suffices H : ∀ L : X.LineBundle, L.class = 1 by
    refine ⟨fun x y ↦ ?_⟩
    obtain ⟨L, rfl⟩ := Scheme.LineBundle.class_surjective X x
    obtain ⟨L', rfl⟩ := Scheme.LineBundle.class_surjective X y
    rw [H, H]
  intro L
  let η := genericPoint X
  let K := X.functionField
  have : Nonempty (⊤ : X.Opens) := ⟨⟨η, trivial⟩⟩
  have : IsFractionRing Γ(X, ⊤) K := functionField_isFractionRing_of_isAffineOpen X ⊤
    (isAffineOpen_top X)
  -- a chart for each point
  have hcov (x : X) : ∃ i, x ∈ L.U i := by
    have : x ∈ ⨆ i, L.U i := by rw [L.iSup_eq_top]; trivial
    exact Opens.mem_iSup.1 this
  have hη {U : X.Opens} {x : X} (hx : x ∈ U) : η ∈ U :=
    ((genericPoint_spec X).mem_open_set_iff U.isOpen).2 ⟨x, trivial, hx⟩
  obtain ⟨i₀, hi₀⟩ := hcov η
  choose c hc using hcov
  -- the rational functions `g₀ᵢ`
  classical
  let a (i : L.ι) : K :=
    if hi : η ∈ L.U i₀ ⊓ L.U i then X.presheaf.germ (L.U i₀ ⊓ L.U i) η hi (L.g i₀ i) else 1
  have ha_eq {i} (hi : η ∈ L.U i₀ ⊓ L.U i) :
      a i = X.presheaf.germ (L.U i₀ ⊓ L.U i) η hi (L.g i₀ i) := dite_eq_left hi
  have ha (i) : a i ≠ 0 := by
    by_cases hi : η ∈ L.U i₀ ⊓ L.U i
    · rw [ha_eq hi]
      exact ((L.g i₀ i).isUnit.map (X.presheaf.germ (L.U i₀ ⊓ L.U i) η hi).hom).ne_zero
    · rw [show a i = 1 from dite_eq_right hi]
      exact one_ne_zero
  -- the ratios of these functions
  have hgerm {U : X.Opens} {x : X} (hx : x ∈ U) (s : Γ(X, U)) :
      algebraMap (X.presheaf.stalk x) K (X.presheaf.germ U x hx s) =
        X.presheaf.germ U η (hη hx) s := by
    have : Nonempty U := ⟨⟨x, hx⟩⟩
    exact Scheme.algebraMap_germ_eq_germToFunctionField X hx s
  have hratio (i j : L.ι) {x : X} (hx : x ∈ L.U i ⊓ L.U j) :
      algebraMap (X.presheaf.stalk x) K (X.presheaf.germ (L.U i ⊓ L.U j) x hx (L.g i j)) =
        a j / a i := by
    have hi : η ∈ L.U i₀ ⊓ L.U i := ⟨hi₀, hη hx.1⟩
    have hj : η ∈ L.U i₀ ⊓ L.U j := ⟨hi₀, hη hx.2⟩
    rw [hgerm hx, eq_div_iff (ha i), ha_eq hi, ha_eq hj, mul_comm]
    exact germ_g_mul_germ_g L i₀ i j η hi (hη hx) hj
  -- basic open sets inside the charts
  have hbasic (x : X) : ∃ s : Γ(X, ⊤), X.basicOpen s ≤ L.U (c x) ∧ x ∈ X.basicOpen s := by
    obtain ⟨s, hs, hx⟩ := (isAffineOpen_top X).exists_basicOpen_le ⟨x, hc x⟩ trivial
    exact ⟨s, hs, hx⟩
  choose s hsU hxs using hbasic
  obtain ⟨t, ht⟩ := (isCompact_univ (X := X)).elim_finite_subcover
    (fun x ↦ (X.basicOpen (s x) : Set X)) (fun x ↦ (X.basicOpen (s x)).isOpen)
    fun x _ ↦ Set.mem_iUnion.2 ⟨x, hxs x⟩
  have ht' (x : X) : ∃ y : t, x ∈ X.basicOpen (s y) := by
    simpa using ht (Set.mem_univ x)
  let h (y : t) : Γ(X, ⊤) := s y
  have hspan : Ideal.span (Set.range h) = ⊤ := by
    rw [← (isAffineOpen_top X).self_le_iSup_basicOpen_iff]
    intro x _
    obtain ⟨y, hy⟩ := ht' x
    exact Opens.mem_iSup.2 ⟨⟨h y, y, rfl⟩, hy⟩
  obtain ⟨f, hf0, hf, hf'⟩ := exists_regular_of_classGroup (K := K) h hspan (fun y ↦ a (c y))
    (fun y ↦ ha _) fun y z ↦ by
      by_cases hne : η ∈ X.basicOpen (h y * h z)
      · have hle : X.basicOpen (h y * h z) ≤ L.U (c z) ⊓ L.U (c y) := by
          rw [Scheme.basicOpen_mul]
          exact le_inf (inf_le_right.trans (hsU z)) (inf_le_left.trans (hsU y))
        let r : Γ(X, X.basicOpen (h y * h z)) :=
          X.presheaf.map (homOfLE hle).op (L.g (c z) (c y))
        have := (isAffineOpen_top X).isLocalization_basicOpen (h y * h z)
        obtain ⟨n, b, hb⟩ := IsLocalization.Away.surj (h y * h z) r
        refine ⟨n, Submodule.mem_one.2 ⟨b, ?_⟩⟩
        have e := congrArg (X.presheaf.germ (X.basicOpen (h y * h z)) η hne) hb
        rw [map_mul, map_pow] at e
        have e₁ (w : Γ(X, ⊤)) : X.presheaf.germ (X.basicOpen (h y * h z)) η hne
            (algebraMap Γ(X, ⊤) Γ(X, X.basicOpen (h y * h z)) w) = algebraMap Γ(X, ⊤) K w :=
          TopCat.Presheaf.germ_res_apply _ _ _ _ _
        have e₂ : X.presheaf.germ (X.basicOpen (h y * h z)) η hne r = a (c y) / a (c z) := by
          rw [← hratio (c z) (c y) (x := η) (hle hne), hgerm (hle hne)]
          exact TopCat.Presheaf.germ_res_apply _ _ _ _ _
        rw [e₁, e₁, e₂] at e
        rw [← e, Algebra.smul_def, map_pow, mul_comm]
      · refine ⟨1, ?_⟩
        have h0 : h y * h z = 0 := by
          rw [← basicOpen_eq_bot_iff, eq_bot_iff]
          intro x hx
          exact hne (hη hx)
        rw [h0, pow_one, zero_smul]
        exact (1 : Submodule Γ(X, ⊤) K).zero_mem
  -- an element of `K` which is regular on `D(h y)` is regular at each point of it
  have hregular (y : t) (w : K) (hw : ∃ N : ℕ, h y ^ N • w ∈ (1 : Submodule Γ(X, ⊤) K)) (x : X)
      (hx : x ∈ X.basicOpen (h y)) : ∃ g : X.presheaf.stalk x, algebraMap _ K g = w := by
    obtain ⟨N, hN⟩ := hw
    obtain ⟨b, hb⟩ := Submodule.mem_one.1 hN
    have hu : IsUnit (X.presheaf.germ ⊤ x trivial (h y)) := (X.mem_basicOpen (h y) x trivial).1 hx
    refine ⟨X.presheaf.germ ⊤ x trivial b * ↑(hu.unit⁻¹) ^ N, ?_⟩
    have hgt (w : Γ(X, ⊤)) : algebraMap (X.presheaf.stalk x) K (X.presheaf.germ ⊤ x trivial w) =
        algebraMap Γ(X, ⊤) K w := hgerm (U := ⊤) trivial w
    have hinv : algebraMap (X.presheaf.stalk x) K ↑(hu.unit⁻¹) =
        (algebraMap Γ(X, ⊤) K (h y))⁻¹ := by
      refine eq_inv_of_mul_eq_one_left ?_
      rw [← hgt, ← map_mul, IsUnit.val_inv_mul, map_one]
    have hne : algebraMap Γ(X, ⊤) K (h y) ≠ 0 := by
      rw [← hgt]
      exact (hu.map _).ne_zero
    rw [map_mul, map_pow, hinv, hgt, hb, Algebra.smul_def, map_pow, mul_right_comm, ← mul_pow,
      mul_inv_cancel₀ hne, one_pow, one_mul]
  -- the trivialization
  have hstalk (i : L.ι) (x : X) (hx : x ∈ L.U i) :
      (∃ g : X.presheaf.stalk x, algebraMap _ K g = f * a i) ∧
        ∃ g : X.presheaf.stalk x, algebraMap _ K g = (f * a i)⁻¹ := by
    obtain ⟨y, hy⟩ := ht' x
    obtain ⟨g₁, hg₁⟩ := hregular y _ (hf y) x hy
    obtain ⟨g₂, hg₂⟩ := hregular y _ (hf' y) x hy
    have h₁ : x ∈ L.U (c y) ⊓ L.U i := ⟨hsU y hy, hx⟩
    have h₂ : x ∈ L.U i ⊓ L.U (c y) := ⟨hx, hsU y hy⟩
    have e₁ := hratio (c y) i h₁
    have e₂ := hratio i (c y) h₂
    refine ⟨⟨g₁ * X.presheaf.germ (L.U (c y) ⊓ L.U i) x h₁ (L.g (c y) i), ?_⟩,
      ⟨g₂ * X.presheaf.germ (L.U i ⊓ L.U (c y)) x h₂ (L.g i (c y)), ?_⟩⟩
    · rw [map_mul, hg₁, e₁, mul_assoc, mul_div_cancel₀ _ (ha (c y))]
    · rw [map_mul, hg₂, e₂, div_eq_mul_inv, mul_inv, mul_inv, mul_assoc,
        inv_mul_cancel_left₀ (ha (c y))]
  choose v hv using fun i ↦ Scheme.exists_unit_of_forall_regular (L.U i) (f * a i)
    (mul_ne_zero hf0 (ha i)) (fun x hx ↦ (hstalk i x hx).1) fun x hx ↦ (hstalk i x hx).2
  refine (Scheme.LineBundle.class_eq_one_iff L).2 ⟨fun i ↦ (v i)⁻¹, fun i j ↦ ?_⟩
  rw [map_inv, map_inv, inv_inv, eq_inv_mul_iff_mul_eq]
  refine Units.ext (TopCat.Presheaf.section_ext X.sheaf _ _ _ fun x hx ↦
    IsFractionRing.injective (X.presheaf.stalk x) X.functionField ?_)
  change algebraMap _ _ (X.presheaf.germ _ x hx (X.presheaf.map _ (v i : Γ(X, L.U i)) *
      (L.g i j : Γ(X, L.U i ⊓ L.U j)))) =
    algebraMap _ _ (X.presheaf.germ _ x hx (X.presheaf.map _ (v j : Γ(X, L.U j))))
  rw [map_mul, TopCat.Presheaf.germ_res_apply, TopCat.Presheaf.germ_res_apply, map_mul,
    hv i x hx.1, hv j x hx.2]
  rw [show (X.presheaf.germ (L.U i ⊓ L.U j) x hx) (L.g i j : Γ(X, L.U i ⊓ L.U j)) = _ from rfl,
    hratio i j hx]
  have := ha i
  field_simp

/-- XI.6.5, example: the Picard group of the spectrum of a factorial ring is trivial. -/
theorem Pic_spec_subsingleton_of_uniqueFactorizationMonoid (A : CommRingCat.{u}) [IsDomain A]
    [UniqueFactorizationMonoid A] : Subsingleton (Spec A).Pic := by
  have : IsIntegral (Spec A) := inferInstance
  have : UniqueFactorizationMonoid Γ(Spec A, ⊤) :=
    (Scheme.ΓSpecIso A).commRingCatIsoToRingEquiv.symm.toMulEquiv.uniqueFactorizationMonoid ‹_›
  have : IsGCDMonoid Γ(Spec A, ⊤) := inferInstance
  exact Pic_subsingleton_of_classGroup

/-- XI.6.5, example of a factorial ring: if `S` is the spectrum of a factorial ring, then
`H¹(S, μ_n) ≅ Γ(S, 𝒪_S)ˣ / Γ(S, 𝒪_S)ˣⁿ`. -/
theorem kummerLeft_bijective_of_uniqueFactorizationMonoid (A : CommRingCat.{u}) [IsDomain A]
    [UniqueFactorizationMonoid A] (n : ℕ) [NeZero n] :
    Function.Bijective (kummerLeft (Spec A) n) :=
  have := Pic_spec_subsingleton_of_uniqueFactorizationMonoid A
  kummerLeft_bijective_of_pic n fun _ _ ↦ Subsingleton.elim _ _

end Geometry

end SGA.SGA1.ExposeXI
