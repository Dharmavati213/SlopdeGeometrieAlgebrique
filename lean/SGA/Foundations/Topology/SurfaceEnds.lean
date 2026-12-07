/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.Topology.SurfaceLocalMonodromy
import SGA.Foundations.Topology.SurfaceFilling
import SGA.Foundations.Topology.SurfaceSchreier
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# Loops around branch points and points over them

Let `p : Y → ℙ¹(ℂ)` be a branched covering of the sphere, `Y` compact Hausdorff, `t` a branch point
and `σ` a loop around `t` at the image of a point `φ₀`. The cycles of `σ` on the fibre correspond to
the points `q` over `t`, the cycle of `q` has length `e_q`, and `σ ^ e_q` lifts to a loop around `q`
(`Complex.BranchedCoveringOfSphere.exists_ends`).

## References

* [O. Forster, *Lectures on Riemann Surfaces*, §4–5][forster1981]
-/

open Set Metric Topology OnePoint Filter
open scoped CategoryTheory

noncomputable section

namespace Complex.BranchedCoveringOfSphere

variable {Y : Type} [TopologicalSpace Y] {p : Y → OnePoint ℂ} {D : BranchedCoveringOfSphere Y p}

/-- The class of `δ · γ · δ⁻¹` is the image of `γ` under the change of base point along `δ⁻¹`. -/
lemma fundamentalGroupMulEquivOfPath_symm_apply {Z : Type*} [TopologicalSpace Z] {x b : Z}
    (δ : Path x b) (γ : FundamentalGroup Z b) :
    FundamentalGroup.fundamentalGroupMulEquivOfPath δ.symm γ =
      (Path.Homotopic.Quotient.mk δ).trans (Path.Homotopic.Quotient.trans γ
        (Path.Homotopic.Quotient.mk δ.symm)) := by
  simp only [FundamentalGroup.fundamentalGroupMulEquivOfPath]
  rw [CategoryTheory.Iso.conj_apply]
  simp only [Path.Homotopic.Quotient.mk''_eq_mk, Path.Homotopic.Quotient.mk_symm,
    CategoryTheory.Groupoid.isoEquivHom_symm_apply_inv,
    CategoryTheory.Groupoid.isoEquivHom_symm_apply_hom]
  rw [← CategoryTheory.Groupoid.inv_eq_inv]
  have h : CategoryTheory.Groupoid.inv (Path.Homotopic.Quotient.mk δ).symm =
      FundamentalGroupoid.fromPath (Path.Homotopic.Quotient.mk δ) := by
    change ((Path.Homotopic.Quotient.mk δ).symm).symm = _
    rw [← Path.Homotopic.Quotient.mk_symm, ← Path.Homotopic.Quotient.mk_symm, Path.symm_symm]
  rw [h]
  rfl

/-- A path can be lifted to a covering, with the end point given by the monodromy. -/
lemma exists_lift {E X : Type*} [TopologicalSpace E] [TopologicalSpace X] {f : C(E, X)}
    (cov : IsCoveringMap f) {x y : X} {γ : Path.Homotopic.Quotient x y} (e : f ⁻¹' {x})
    (e' : f ⁻¹' {y}) (he : cov.monodromy γ e = e') :
    ∃ Γ : Path e.1 e'.1, (Path.Homotopic.Quotient.mk Γ).map f = γ.cast e.2 e'.2 := by
  subst he
  obtain ⟨Γ, hΓ⟩ := Path.Homotopic.Quotient.mk_surjective (cov.liftPathQuotient γ e)
  exact ⟨Γ, by rw [hΓ]; exact cov.map_liftPathQuotient γ e⟩

/-- The image of a conjugate of a loop. -/
lemma map_conj {E X : Type*} [TopologicalSpace E] [TopologicalSpace X] (f : C(E, X)) {x₀ x : E}
    {b : X} (hx : f x = b) (Γ : Path x₀ x) {G : Path.Homotopic.Quotient (f x₀) b}
    (hΓ : (Path.Homotopic.Quotient.mk Γ).map f = G.cast rfl hx) {ℓ : FundamentalGroup E x}
    {C : FundamentalGroup X b} (hℓ : Path.Homotopic.Quotient.map ℓ f =
      Path.Homotopic.Quotient.cast C hx hx) :
    FundamentalGroup.map f x₀ (FundamentalGroup.fundamentalGroupMulEquivOfPath Γ.symm ℓ) =
      G.trans (Path.Homotopic.Quotient.trans C G.symm) := by
  subst hx
  have h1 : (Path.Homotopic.Quotient.mk Γ).map f = G := hΓ.trans (G.cast_rfl_rfl)
  have h2 : Path.Homotopic.Quotient.map ℓ f = C :=
    hℓ.trans (Path.Homotopic.Quotient.cast_rfl_rfl _)
  rw [fundamentalGroupMulEquivOfPath_symm_apply]
  let Γ' : FundamentalGroupoid.mk x₀ ⟶ FundamentalGroupoid.mk x :=
    FundamentalGroupoid.fromPath (Path.Homotopic.Quotient.mk Γ)
  let L : FundamentalGroupoid.mk x ⟶ FundamentalGroupoid.mk x := ℓ
  change (FundamentalGroupoid.map f).map (Γ' ≫ L ≫ CategoryTheory.Groupoid.inv Γ') = _
  rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp,
    CategoryTheory.Groupoid.inv_eq_inv, CategoryTheory.Functor.map_inv,
    ← CategoryTheory.Groupoid.inv_eq_inv]
  have h1' : (FundamentalGroupoid.map f).map Γ' = G := h1
  have h2' : (FundamentalGroupoid.map f).map L = C := h2
  rw [h1', h2']
  rfl

section Local

variable {t : OnePoint ℂ} {R : ℝ} (h : D.LocalRadius t R)
include h

lemma ne_zero_e {q : Y} (hq : p q = t) : (D.e q : ℝ) ≠ 0 :=
  Nat.cast_ne_zero.mpr (D.e_pos q (h.mem_preimage hq)).ne'

/-- Two points with the same `e`-th power differ by a rotation. -/
lemma exists_rotPt_eq {q : Y} (hq : p q = t) {w w' : PuncturedBall (radius D R q)}
    (hw : powPt h hq w = powPt h hq w') : ∃ n : ℕ, rotPt w ((n : ℝ) / D.e q) = w' := by
  have he := (D.e_pos q (h.mem_preimage hq)).ne'
  have hw' : (w : ℂ) ^ D.e q = (w' : ℂ) ^ D.e q := congrArg Subtype.val hw
  have h1 : ((w' : ℂ) / w) ^ D.e q = 1 := by
    rw [div_pow, hw', div_self (pow_ne_zero _ w'.2.2)]
  have : NeZero (D.e q) := ⟨he⟩
  obtain ⟨n, -, hn⟩ := (Complex.isPrimitiveRoot_exp (D.e q) he).eq_pow_of_pow_eq_one h1
  refine ⟨n, Subtype.ext ?_⟩
  rw [coe_rotPt, show (w' : ℂ) = w * (w' / w) from (mul_div_cancel₀ _ w.2.2).symm, ← hn,
    ← exp_nat_mul]
  congr 2
  push_cast
  field_simp

lemma rotPt_eq_iff {q : Y} (hq : p q = t) (w : PuncturedBall (radius D R q)) (n : ℕ) :
    rotPt w ((n : ℝ) / D.e q) = w ↔ D.e q ∣ n := by
  have he := (D.e_pos q (h.mem_preimage hq)).ne'
  have hζ := Complex.isPrimitiveRoot_exp (D.e q) he
  rw [← hζ.pow_eq_one_iff_dvd, Subtype.ext_iff, coe_rotPt, ← exp_nat_mul]
  have : (2 * Real.pi * (((n : ℝ) / D.e q : ℝ) : ℂ) * I : ℂ) = n * (2 * Real.pi * I / D.e q) := by
    push_cast
    ring
  rw [this, mul_eq_left₀ w.2.2]

/-- **The cycles of a small circle on the fibre.** Over the point `w` of the small punctured disc at
`t`: the small circle through `w` acts on the fibre, its cycles correspond to the points `q` over
`t`, and the cycle of `q` has length `e_q`. -/
theorem exists_ends_circ (w : PuncturedBall R) :
    ∃ Q : D.proj ⁻¹' {baseDisc h w} → Y, (∀ x, p (Q x) = t) ∧ (∀ q, p q = t → ∃ x, Q x = q) ∧
      (∀ x x', Q x = Q x' → ∃ n : ℕ, D.isCoveringMap_proj.monodromy (circ h w ^ n) x = x') ∧
      (∀ x (n : ℕ), Q (D.isCoveringMap_proj.monodromy (circ h w ^ n) x) = Q x) ∧
      (∀ x (n : ℕ), D.isCoveringMap_proj.monodromy (circ h w ^ n) x = x ↔ D.e (Q x) ∣ n) ∧
      ∀ x, ∃ c : FundamentalGroup D.Total x.1, D.IsLoopAround ((↑) : D.Total → Y) (Q x) c ∧
        Path.Homotopic.Quotient.map c D.proj =
          Path.Homotopic.Quotient.cast (circ h w ^ D.e (Q x)) x.2 x.2 := by
  choose Q hQ w₀ hw₀ hd using fun x : D.proj ⁻¹' {baseDisc h w} ↦ exists_disc_eq h x.1 w x.2
  -- the action on points of the discs
  have hact (q : Y) (hq : p q = t) (v : PuncturedBall (radius D R q)) (hv : powPt h hq v = w)
      (x : D.proj ⁻¹' {baseDisc h w}) (hx : disc h hq v = x.1) (n : ℕ) :
      (D.isCoveringMap_proj.monodromy (circ h w ^ n) x).1 =
        disc h hq (rotPt v ((n : ℝ) / D.e q)) := by
    subst hv
    obtain ⟨x, hx'⟩ := x
    obtain rfl : disc h hq v = x := hx
    exact congrArg Subtype.val (monodromy_circ_pow h hq v n)
  have hQuniq (q : Y) (hq : p q = t) (v : PuncturedBall (radius D R q))
      (x : D.proj ⁻¹' {baseDisc h w}) (hx : disc h hq v = x.1) : Q x = q :=
    (eq_of_disc_eq h hq (hQ x) (hx.trans (hd x).symm)).symm
  refine ⟨Q, hQ, fun q hq ↦ ?_, fun x x' hxx' ↦ ?_, fun x n ↦ ?_, fun x n ↦ ?_, fun x ↦ ?_⟩
  · -- surjectivity
    have he := (D.e_pos q (h.mem_preimage hq)).ne'
    obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (w : ℂ) (Nat.pos_of_ne_zero he)
    have hz0 : z ≠ 0 := fun h0 ↦ w.2.2 (by rw [mem_singleton_iff, ← hz, h0, zero_pow he])
    let v : PuncturedBall (radius D R q) := ⟨z, by
      refine ⟨mem_ball_zero_iff.mpr (lt_of_pow_lt_pow_left₀ (D.e q) (h.radius_pos q).le ?_), hz0⟩
      rw [h.radius_pow hq, ← norm_pow, hz]
      exact mem_ball_zero_iff.mp w.2.1⟩
    have hv : powPt h hq v = w := Subtype.ext hz
    exact ⟨⟨disc h hq v, by rw [mem_preimage, mem_singleton_iff, proj_disc, hv]⟩,
      hQuniq q hq v _ rfl⟩
  · -- transitivity on the blocks
    obtain ⟨v, hv, hdv⟩ : ∃ v : PuncturedBall (radius D R (Q x)), powPt h (hQ x) v = w ∧
        disc h (hQ x) v = x'.1 := by
      have key : ∀ (q : Y) (hq : p q = t) (hqq : Q x' = q),
          ∃ v : PuncturedBall (radius D R q), powPt h hq v = w ∧ disc h hq v = x'.1 := by
        rintro q hq rfl
        exact ⟨w₀ x', hw₀ x', hd x'⟩
      exact key _ (hQ x) hxx'.symm
    obtain ⟨n, hn⟩ := exists_rotPt_eq h (hQ x) ((hw₀ x).trans hv.symm)
    refine ⟨n, Subtype.ext ?_⟩
    rw [hact _ (hQ x) (w₀ x) (hw₀ x) x (hd x) n, hn, hdv]
  · exact hQuniq _ (hQ x) _ _ (hact _ (hQ x) (w₀ x) (hw₀ x) x (hd x) n).symm
  · rw [← rotPt_eq_iff h (hQ x) (w₀ x) n, Subtype.ext_iff,
      hact _ (hQ x) (w₀ x) (hw₀ x) x (hd x) n, ← hd x]
    exact (disc_injective h (hQ x)).eq_iff
  · have key : ∀ (q : Y) (hq : p q = t) (v : PuncturedBall (radius D R q))
        (hv : powPt h hq v = w) (x : D.Total) (hx : D.proj x = baseDisc h w),
        disc h hq v = x → ∃ c : FundamentalGroup D.Total x,
          D.IsLoopAround ((↑) : D.Total → Y) q c ∧ Path.Homotopic.Quotient.map c D.proj =
            Path.Homotopic.Quotient.cast (circ h w ^ D.e q) hx hx := by
      rintro q hq v rfl _ hx rfl
      exact ⟨loop h hq v, isLoopAround_loop h hq v, map_loop h hq v⟩
    exact key _ (hQ x) (w₀ x) (hw₀ x) x.1 x.2 (hd x)

end Local

open Ribbon.Schreier in
/-- **The points over a branch point and the cycles of a loop around it.** Let `σ` be a loop around
the branch point `t`, at the image of `φ₀ ∈ Y ∖ p⁻¹(B)`. There is a map `Q` from the fibre through
`φ₀` onto the set of points over `t` such that `Q ψ = Q ψ'` iff `ψ` and `ψ'` lie in the same cycle
of `σ`, the cycle of `ψ` has length `e_{Q ψ}`, and if `g • φ₀ = ψ` then `g⁻¹ σ ^ e g` (with
`e = e_{Q ψ}`) is the image of a loop around `Q ψ` at `φ₀`. -/
theorem exists_ends [CompactSpace Y] [T2Space Y] {t : OnePoint ℂ} (ht : t ∈ D.B) (φ₀ : D.Total)
    {σ : FundamentalGroup D.Base (D.proj φ₀)}
    (hσ : IsLoopAroundAt ((↑) : D.Base → OnePoint ℂ) t σ) :
    letI := D.isCoveringMap_proj.fundamentalGroupMulAction (D.proj φ₀)
    ∃ Q : D.proj ⁻¹' {D.proj φ₀} → Y, (∀ ψ, p (Q ψ) = t) ∧ (∀ q, p q = t → ∃ ψ, Q ψ = q) ∧
      (∀ ψ ψ', Q ψ = Q ψ' ↔ SameOrbit σ ψ ψ') ∧
      (∀ ψ, MulAction.period σ ψ = D.e (Q ψ)) ∧
      ∀ ψ (g : FundamentalGroup D.Base (D.proj φ₀)), g • (⟨φ₀, rfl⟩ : D.proj ⁻¹' {D.proj φ₀}) = ψ →
        ∃ c : FundamentalGroup D.Total φ₀, D.IsLoopAround ((↑) : D.Total → Y) (Q ψ) c ∧
          FundamentalGroup.map D.proj φ₀ c = g⁻¹ * σ ^ D.e (Q ψ) * g := by
  let cov := D.isCoveringMap_proj
  let _ := D.isCoveringMap_proj.fundamentalGroupMulAction (D.proj φ₀)
  obtain ⟨R, h⟩ := D.exists_localRadius ht
  obtain ⟨r, hr, hrR, κ, hκ, δ', hσδ⟩ := FundamentalGroup.IsLoopAround.exists_radius_lt hσ h.pos
  let w : PuncturedBall R := ⟨r, by
    rw [mem_ball_zero_iff, norm_real, Real.norm_eq_abs, abs_of_pos hr]; exact hrR,
    ofReal_ne_zero.mpr hr.ne'⟩
  have hκ' (z : ↥(closedBall (0 : ℂ) r \ {0})) :
      κ z = baseDisc h ⟨z, mem_ball_zero_iff.mpr ((mem_closedBall_zero_iff.mp z.2.1).trans_lt hrR),
        z.2.2⟩ := by
    refine Subtype.ext ?_
    have h1 : sphereCoord t (κ z) = z := hκ z
    have h2 := sphereCoordInv_sphereCoord (t := t) (z := κ z) (by rw [h1]; exact z.2.2)
    rw [h1] at h2
    exact h2.symm
  have hb : κ ⟨0 + r, Complex.add_ofReal_mem_closedBall_diff hr⟩ = baseDisc h w := by
    rw [hκ']
    exact congrArg _ (Subtype.ext (zero_add _))
  let δ : Path (D.proj φ₀) (baseDisc h w) := δ'.cast rfl hb.symm
  -- `σ` is the small circle, conjugated by `δ`
  have hσ' : σ = FundamentalGroup.fundamentalGroupMulEquivOfPath δ.symm (circ h w) := by
    rw [hσδ, fundamentalGroupMulEquivOfPath_symm_apply]
    have h1 : ∀ (x : D.Base) (hx : x = baseDisc h w) (d : Path (D.proj φ₀) x) (γ : Path x x),
        (∀ s, γ s = baseDisc h (turn w 1 s)) →
        Path.Homotopic.Quotient.mk ((d.trans γ).trans d.symm) =
          (Path.Homotopic.Quotient.mk (d.cast rfl hx.symm)).trans
            (Path.Homotopic.Quotient.trans (circ h w)
              (Path.Homotopic.Quotient.mk (d.cast rfl hx.symm).symm)) := by
      rintro x rfl d γ hγ
      have h2 : γ = (turn w 1).map (baseDisc h).continuous := Path.ext (funext hγ)
      rw [h2, Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_trans]
      exact CategoryTheory.Category.assoc (FundamentalGroupoid.fromPath (Path.Homotopic.Quotient.mk d))
        (FundamentalGroupoid.fromPath (Path.Homotopic.Quotient.mk
          ((turn w 1).map (baseDisc h).continuous)))
        (FundamentalGroupoid.fromPath (Path.Homotopic.Quotient.mk d.symm))
    refine h1 _ hb δ' _ fun s ↦ ?_
    refine (hκ' _).trans (congrArg _ (Subtype.ext ?_))
    change Complex.circlePath 0 r s = (w : ℂ) * exp (2 * Real.pi * (((1 : ℕ) : ℝ) * s : ℝ) * I)
    rw [Complex.circlePath_apply]
    have : (2 * Real.pi * (((1 : ℕ) : ℝ) * s : ℝ) * I : ℂ) = 2 * Real.pi * I * (s : ℝ) := by
      push_cast
      ring
    rw [this, zero_add]
  set c := circ h w with hc
  obtain ⟨Q, hQ, hsurj, htrans, hinv, hdvd, hloop⟩ := exists_ends_circ h w
  -- transport along `δ`
  let m : D.proj ⁻¹' {D.proj φ₀} → D.proj ⁻¹' {baseDisc h w} :=
    cov.monodromy (Path.Homotopic.Quotient.mk δ)
  let m' : D.proj ⁻¹' {baseDisc h w} → D.proj ⁻¹' {D.proj φ₀} :=
    cov.monodromy (Path.Homotopic.Quotient.mk δ.symm)
  have hmm' (x) : m (m' x) = x := by
    change cov.monodromy _ (cov.monodromy _ x) = x
    rw [← cov.monodromy_trans_apply, Path.Homotopic.Quotient.mk_symm,
      show (Path.Homotopic.Quotient.mk δ).symm.trans (Path.Homotopic.Quotient.mk δ) =
        Path.Homotopic.Quotient.refl _ from
        CategoryTheory.Groupoid.inv_comp (FundamentalGroupoid.fromPath
          (Path.Homotopic.Quotient.mk δ)), cov.monodromy_refl]
    rfl
  have hm'm (ψ) : m' (m ψ) = ψ := by
    change cov.monodromy _ (cov.monodromy _ ψ) = ψ
    rw [← cov.monodromy_trans_apply, Path.Homotopic.Quotient.mk_symm,
      show (Path.Homotopic.Quotient.mk δ).trans (Path.Homotopic.Quotient.mk δ).symm =
        Path.Homotopic.Quotient.refl _ from
        CategoryTheory.Groupoid.comp_inv (FundamentalGroupoid.fromPath
          (Path.Homotopic.Quotient.mk δ)), cov.monodromy_refl]
    rfl
  have hpow (n : ℕ) : σ ^ n =
      FundamentalGroup.fundamentalGroupMulEquivOfPath δ.symm (c ^ n) := by rw [hσ', map_pow]
  have hm (n : ℕ) (ψ : D.proj ⁻¹' {D.proj φ₀}) : σ ^ n • ψ = m' (cov.monodromy (c ^ n) (m ψ)) := by
    rw [hpow, fundamentalGroupMulEquivOfPath_symm_apply]
    change cov.monodromy _ ψ = _
    rw [cov.monodromy_trans_apply, cov.monodromy_trans_apply]
  have hm1 (n : ℕ) (ψ : D.proj ⁻¹' {D.proj φ₀}) : m (σ ^ n • ψ) = cov.monodromy (c ^ n) (m ψ) := by
    rw [hm, hmm']
  refine ⟨Q ∘ m, fun ψ ↦ hQ _, fun q hq ↦ ?_, fun ψ ψ' ↦ ⟨fun hQQ ↦ ?_, ?_⟩, fun ψ ↦ ?_,
    fun ψ g hg ↦ ?_⟩
  · obtain ⟨x, hx⟩ := hsurj q hq
    exact ⟨m' x, by rw [Function.comp_apply, hmm', hx]⟩
  · obtain ⟨n, hn⟩ := htrans _ _ hQQ
    refine ⟨n, ?_⟩
    rw [zpow_natCast, hm, hn, hm'm]
  · rintro ⟨k, rfl⟩
    have h1 (ψ : D.proj ⁻¹' {D.proj φ₀}) : Q (m (σ • ψ)) = Q (m ψ) := by
      have := hm1 1 ψ
      rw [pow_one, pow_one] at this
      rw [this]
      simpa using hinv (m ψ) 1
    have h2 (n : ℕ) (ψ : D.proj ⁻¹' {D.proj φ₀}) : Q (m (σ ^ n • ψ)) = Q (m ψ) := by
      rw [hm1]; exact hinv _ _
    obtain ⟨n, rfl | rfl⟩ := k.eq_nat_or_neg
    · rw [zpow_natCast]; exact (h2 n ψ).symm
    · have := h2 n (σ ^ (-(n : ℤ)) • ψ)
      rw [zpow_neg, zpow_natCast, smul_inv_smul] at this
      rw [zpow_neg, zpow_natCast]
      exact this
  · refine Nat.dvd_antisymm ?_ ?_
    · rw [← MulAction.pow_smul_eq_iff_period_dvd, hm]
      exact (congrArg m' ((hdvd (m ψ) (D.e (Q (m ψ)))).mpr dvd_rfl)).trans (hm'm ψ)
    · refine (hdvd (m ψ) _).mp ?_
      rw [← hm1, MulAction.pow_period_smul]
  · -- the loop
    obtain ⟨ℓ, hℓ, hℓm⟩ := hloop (m ψ)
    -- a path in the covering from `φ₀` to `m ψ`
    have hgm : cov.monodromy (Path.Homotopic.Quotient.trans g (Path.Homotopic.Quotient.mk δ))
        ⟨φ₀, rfl⟩ = m ψ := by
      rw [cov.monodromy_trans_apply, ← hg]
      rfl
    obtain ⟨Γ, hΓ⟩ := exists_lift cov _ _ hgm
    refine ⟨FundamentalGroup.fundamentalGroupMulEquivOfPath Γ.symm ℓ, hℓ.conj Γ.symm, ?_⟩
    rw [map_conj D.proj (m ψ).2 Γ hΓ hℓm]
    change (Path.Homotopic.Quotient.trans g (Path.Homotopic.Quotient.mk δ)).trans
      (Path.Homotopic.Quotient.trans (circ h w ^ D.e (Q (m ψ)))
        (Path.Homotopic.Quotient.trans g (Path.Homotopic.Quotient.mk δ)).symm) =
      Path.Homotopic.Quotient.trans g (Path.Homotopic.Quotient.trans (σ ^ D.e (Q (m ψ)))
        (Path.Homotopic.Quotient.symm g))
    rw [hpow, fundamentalGroupMulEquivOfPath_symm_apply]
    let G : FundamentalGroupoid.mk (D.proj φ₀) ⟶ FundamentalGroupoid.mk (D.proj φ₀) := g
    let d : FundamentalGroupoid.mk (D.proj φ₀) ⟶ FundamentalGroupoid.mk (baseDisc h w) :=
      FundamentalGroupoid.fromPath (Path.Homotopic.Quotient.mk δ)
    let C : FundamentalGroupoid.mk (baseDisc h w) ⟶ FundamentalGroupoid.mk (baseDisc h w) :=
      circ h w ^ D.e (Q (m ψ))
    change (G ≫ d) ≫ C ≫ CategoryTheory.Groupoid.inv (G ≫ d) =
      G ≫ (d ≫ C ≫ CategoryTheory.Groupoid.inv d) ≫ CategoryTheory.Groupoid.inv G
    simp only [CategoryTheory.Groupoid.inv_eq_inv, CategoryTheory.IsIso.inv_comp,
      CategoryTheory.Category.assoc]

end Complex.BranchedCoveringOfSphere
