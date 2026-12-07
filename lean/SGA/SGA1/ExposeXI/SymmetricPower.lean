/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import Mathlib.Data.Finset.NoncommProd
import Mathlib.Topology.Algebra.Group.TopologicalAbelianization
import SGA.Foundations.Fields.GeometricallyConnected
import SGA.SGA1.ExposeIX.QuotientFixedPoint
import SGA.SGA1.ExposeX.ProductGeneral
import SGA.SGA1.ExposeXI.SerreLang

/-!
# SGA 1, IX.5.8: the fundamental group of a symmetric power

Let `X` be a proper connected scheme over an algebraically closed field `k`, and `n ≥ 2`. IX.5.8 says that
the fundamental group of the `n`-th symmetric power of `X` is the abelianization of `π₁(X)`.

* `power`: the power `Xⁿ`, with its projections `proj`.
* `bijective_pointedMap_proj`: `π₁(Xⁿ) = π₁(X)ⁿ`.
* `permute`: the action of the symmetric group.
* `connectedSpace_coincidence`: the points of `Xⁿ` fixed by a permutation form a connected scheme.
* `nonempty_symmetricPower_equiv`: **IX.5.8**, for a quotient `Xⁿ ⟶ S` by the symmetric group that is finite
  and of finite presentation.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry

noncomputable section

namespace SGA.SGA1.ExposeXI.SymmetricPower

open ExposeIX (trivialized mul_inv_mem_trivialized)

section Group

variable {P Q : Type*} [Group P] [Group Q] [TopologicalSpace P] [TopologicalSpace Q]
  [IsTopologicalGroup P] [IsTopologicalGroup Q] {n : ℕ} (p : Fin n → (P →* Q))

/-- The class of an element of `Q` in the abelianization. -/
def toAb : Q →* TopologicalAbelianization Q := QuotientGroup.mk' _

lemma continuous_toAb : Continuous (toAb (Q := Q)) := QuotientGroup.continuous_mk

instance t3Space_ab : T3Space (TopologicalAbelianization Q) :=
  haveI : IsClosed ((commutator Q).topologicalClosure : Set Q) := Subgroup.isClosed_topologicalClosure _
  QuotientGroup.instT3Space _

lemma toAb_surjective : Function.Surjective (toAb (Q := Q)) := QuotientGroup.mk'_surjective _

/-- The product of the classes of the components. -/
def sumAb : P →* TopologicalAbelianization Q := ∏ i, (toAb (Q := Q)).comp (p i)

omit [TopologicalSpace P] [IsTopologicalGroup P] in
lemma sumAb_apply (σ : P) : sumAb p σ = ∏ i, toAb (p i σ) := by
  simp [sumAb, MonoidHom.finsetProd_apply]

omit [IsTopologicalGroup P] in
lemma continuous_sumAb (hp : ∀ i, Continuous (p i)) : Continuous (sumAb p) := by
  have h : (sumAb p : P → TopologicalAbelianization Q) = fun σ ↦ ∏ i, toAb (p i σ) :=
    funext (sumAb_apply p)
  rw [h]
  exact continuous_finsetProd _ fun i _ ↦ continuous_toAb.comp (hp i)

variable (hp : ∀ i, Continuous (p i)) (hbij : Function.Bijective fun (σ : P) (i : Fin n) ↦ p i σ)

/-- `P` is the power `Qⁿ`. -/
def powerEquiv : P ≃* (Fin n → Q) := MulEquiv.ofBijective (MonoidHom.pi p) hbij

/-- The inclusion of the `i`-th factor. -/
def factor (i : Fin n) : Q →* P := (powerEquiv p hbij).symm.toMonoidHom.comp (MonoidHom.mulSingle (fun _ : Fin n ↦ Q) i)

omit [TopologicalSpace P] [TopologicalSpace Q] [IsTopologicalGroup P] [IsTopologicalGroup Q] in
lemma component_factor (i j : Fin n) (x : Q) :
    p j (factor p hbij i x) = (Pi.mulSingle i x : Fin n → Q) j :=
  congrFun ((powerEquiv p hbij).apply_symm_apply (Pi.mulSingle i x)) j

include hp in
omit [IsTopologicalGroup P] [IsTopologicalGroup Q] in
lemma continuous_factor [CompactSpace P] [T2Space Q] (i : Fin n) : Continuous (factor p hbij i) := by
  have h1 : Continuous (powerEquiv p hbij) := continuous_pi fun i ↦ hp i
  have h2 : Continuous (powerEquiv p hbij).symm :=
    h1.continuous_symm_of_equiv_compact_to_t2 (f := (powerEquiv p hbij).toEquiv)
  exact h2.comp (continuous_mulSingle (A := fun _ : Fin n ↦ Q) i)

omit [TopologicalSpace P] [IsTopologicalGroup P] in
lemma sumAb_factor (i : Fin n) (x : Q) : sumAb p (factor p hbij i x) = toAb x := by
  rw [sumAb_apply, Finset.prod_eq_single i]
  · rw [component_factor, Pi.mulSingle_eq_same]
  · intro j _ hj
    rw [component_factor, Pi.mulSingle_eq_of_ne hj, map_one]
  · intro h
    exact absurd (Finset.mem_univ i) h

variable (c : Equiv.Perm (Fin n) → P → P) (hc : ∀ γ i σ, p i (c γ σ) = p (γ⁻¹ i) σ)

include hc in
omit [TopologicalSpace P] [TopologicalSpace Q] [IsTopologicalGroup P] [IsTopologicalGroup Q] in
lemma perm_factor (γ : Equiv.Perm (Fin n)) (i : Fin n) (x : Q) :
    c γ (factor p hbij i x) = factor p hbij (γ i) x := by
  apply hbij.1
  funext j
  change p j _ = p j _
  rw [hc, component_factor, component_factor]
  by_cases h : j = γ i
  · subst h
    rw [show γ⁻¹ (γ i) = i from γ.symm_apply_apply i, Pi.mulSingle_eq_same, Pi.mulSingle_eq_same]
  · rw [Pi.mulSingle_eq_of_ne h, Pi.mulSingle_eq_of_ne]
    intro h'
    exact h (by rw [← h']; exact (γ.apply_symm_apply j).symm)

include hp hbij hc in
/-- Let `P` be the power `Qⁿ`, `n ≥ 2`, with the action of the symmetric group. Making the action trivial
is the same as taking the abelianization of `Q`. -/
theorem trivialized_eq_ker [CompactSpace P] [T2Space Q] (hn : 2 ≤ n) :
    trivialized c = (sumAb p).ker := by
  classical
  apply le_antisymm
  · have hcl : IsClosed ((sumAb p).ker : Set P) := by
      have h1 : ((sumAb p).ker : Set P) = sumAb p ⁻¹' {1} := rfl
      rw [h1]
      exact isClosed_singleton.preimage (continuous_sumAb p hp)
    refine Subgroup.topologicalClosure_minimal _ (Subgroup.normalClosure_le_normal ?_) hcl
    rintro _ ⟨γ, σ, rfl⟩
    change sumAb p (c γ σ * σ⁻¹) = 1
    rw [map_mul, map_inv, mul_inv_eq_one, sumAb_apply, sumAb_apply]
    simp only [hc]
    exact Equiv.prod_comp γ⁻¹ fun i ↦ toAb (p i σ)
  · intro σ hσ
    let q : P →* P ⧸ trivialized c := QuotientGroup.mk' _
    let i₀ : Fin n := ⟨0, by omega⟩
    let i₁ : Fin n := ⟨1, by omega⟩
    have h01 : i₀ ≠ i₁ := fun h ↦ by simpa [i₀, i₁] using congrArg Fin.val h
    -- all factors have the same image
    have hq (i j : Fin n) (x : Q) : q (factor p hbij i x) = q (factor p hbij j x) := by
      have h1 := mul_inv_mem_trivialized c (Equiv.swap i j) (factor p hbij i x)
      rw [perm_factor p hbij c hc, Equiv.swap_apply_left] at h1
      have h2 : q (factor p hbij j x * (factor p hbij i x)⁻¹) = 1 :=
        (QuotientGroup.eq_one_iff _).2 h1
      rw [map_mul, map_inv, mul_inv_eq_one] at h2
      exact h2.symm
    have hcomm (x y : Q) : Commute (factor p hbij i₀ x) (factor p hbij i₁ y) := by
      have h1 : Commute (Pi.mulSingle i₀ x : Fin n → Q) (Pi.mulSingle i₁ y) :=
        Pi.mulSingle_commute (f := fun _ : Fin n ↦ Q) h01 x y
      exact h1.map (powerEquiv p hbij).symm.toMonoidHom
    let r : Q →* P ⧸ trivialized c := q.comp (factor p hbij i₀)
    have hr (x y : Q) : r x * r y = r y * r x := by
      have h1 : r y = q (factor p hbij i₁ y) := hq i₀ i₁ y
      have h2 := congrArg q (hcomm x y).eq
      rw [map_mul, map_mul] at h2
      rw [h1]
      exact h2
    -- so the abelianization maps to the quotient
    have hker : (commutator Q).topologicalClosure ≤ r.ker := by
      have hcl : IsClosed (r.ker : Set Q) := by
        have h1 : (r.ker : Set Q) = factor p hbij i₀ ⁻¹' (trivialized c : Set P) := by
          ext x
          exact QuotientGroup.eq_one_iff _
        rw [h1]
        exact (Subgroup.isClosed_topologicalClosure _).preimage (continuous_factor p hp hbij i₀)
      refine Subgroup.topologicalClosure_minimal _ ?_ hcl
      rw [commutator_def, Subgroup.commutator_le]
      intro x _ y _
      rw [MonoidHom.mem_ker, map_commutatorElement, commutatorElement_eq_one_iff_mul_comm]
      exact hr x y
    let h : TopologicalAbelianization Q →* P ⧸ trivialized c := QuotientGroup.lift _ r hker
    have hh (x : Q) : h (toAb x) = r x := rfl
    -- every element is a product of its components
    have key : q σ = h (sumAb p σ) := by
      let x : Fin n → Q := fun i ↦ p i σ
      have hx : (powerEquiv p hbij).symm x = σ := (powerEquiv p hbij).symm_apply_apply σ
      let f : (Fin n → Q) →* P ⧸ trivialized c := q.comp (powerEquiv p hbij).symm.toMonoidHom
      have hf (i : Fin n) (y : Q) : f (Pi.mulSingle i y) = h (toAb y) := by
        rw [hh]
        exact hq i i₀ y
      have h1 : q σ = f x := by
        change q σ = q ((powerEquiv p hbij).symm x)
        rw [hx]
      have hcom : ∀ i j, Commute (h (toAb (x i))) (h (toAb (x j))) := fun i j ↦ hr (x i) (x j)
      have h3 : f x = Finset.univ.noncommProd (fun i ↦ h (toAb (x i))) fun i _ j _ _ ↦ hcom i j := by
        have h4 := congrArg f (Finset.noncommProd_mulSingle (M := fun _ : Fin n ↦ Q) x)
        rw [Finset.map_noncommProd Finset.univ (fun i ↦ (Pi.mulSingle i (x i) : Fin n → Q))
          (fun i _ j _ _ ↦ Pi.mulSingle_apply_commute x i j) f] at h4
        rw [← h4]
        exact Finset.noncommProd_congr rfl (fun i _ ↦ hf i (x i)) _
      have h5 : h (sumAb p σ) =
          Finset.univ.noncommProd (fun i ↦ h (toAb (x i))) fun i _ j _ _ ↦ hcom i j := by
        rw [sumAb_apply, ← Finset.noncommProd_eq_prod]
        exact Finset.map_noncommProd Finset.univ (fun i ↦ toAb (x i)) (fun _ _ _ _ _ ↦ Commute.all _ _) h
      rw [h1, h3, h5]
    have h2 : q σ = 1 := by rw [key, MonoidHom.mem_ker.1 hσ, map_one]
    exact (QuotientGroup.eq_one_iff σ).1 h2

omit [IsTopologicalGroup P] in
/-- Two surjective continuous homomorphisms from a compact group with the same kernel have isomorphic
images. -/
lemma nonempty_equiv_of_ker_eq {A B : Type*} [Group A] [Group B] [TopologicalSpace A]
    [TopologicalSpace B] [IsTopologicalGroup A] [IsTopologicalGroup B] [CompactSpace P] [T2Space A]
    [T2Space B] (f : P →* A) (g : P →* B) (hf : Continuous f) (hg : Continuous g)
    (hfs : Function.Surjective f) (hgs : Function.Surjective g) (h : f.ker = g.ker) :
    Nonempty (A ≃ₜ* B) := by
  have hA : Topology.IsQuotientMap f := (hf.isClosedMap.isQuotientMap hf hfs)
  let E : A ≃* B := (QuotientGroup.quotientKerEquivOfSurjective f hfs).symm.trans
    ((QuotientGroup.quotientMulEquivOfEq h).trans (QuotientGroup.quotientKerEquivOfSurjective g hgs))
  have hE (x : P) : E (f x) = g x := by
    have h1 : (QuotientGroup.quotientKerEquivOfSurjective f hfs).symm (f x) = (x : P ⧸ f.ker) := by
      rw [MulEquiv.symm_apply_eq]
      rfl
    change QuotientGroup.quotientKerEquivOfSurjective g hgs
      (QuotientGroup.quotientMulEquivOfEq h
        ((QuotientGroup.quotientKerEquivOfSurjective f hfs).symm (f x))) = g x
    rw [h1]
    rfl
  have hEc : Continuous E := by
    rw [hA.continuous_iff]
    exact hg.congr fun x ↦ (hE x).symm
  have hAc : CompactSpace A := hfs.compactSpace hf
  exact ⟨{ E with
    continuous_toFun := hEc
    continuous_invFun := hEc.continuous_symm_of_equiv_compact_to_t2 (f := E.toEquiv) }⟩

end Group

section Power

variable {k : Type u} [Field k] {X : Scheme.{u}} (sX : X ⟶ Spec (.of k))

/-- The power `Xⁿ` over `k`. -/
def power : ℕ → Over (Spec (.of k))
  | 0 => Over.mk (𝟙 _)
  | n + 1 => Over.mk (pullback.fst sX (power n).hom ≫ sX)

/-- The projections of `Xⁿ`. -/
def proj : ∀ n, Fin n → ((power sX n).left ⟶ X)
  | 0, i => i.elim0
  | n + 1, i => Fin.cases (motive := fun _ ↦ pullback sX (power sX n).hom ⟶ X)
      (pullback.fst sX (power sX n).hom) (fun j ↦ pullback.snd sX (power sX n).hom ≫ proj n j) i

lemma proj_zero (n : ℕ) : proj sX (n + 1) 0 = pullback.fst sX (power sX n).hom := rfl

lemma proj_succ (n : ℕ) (j : Fin n) :
    proj sX (n + 1) j.succ = pullback.snd sX (power sX n).hom ≫ proj sX n j := rfl

lemma proj_comp : ∀ n (i : Fin n), proj sX n i ≫ sX = (power sX n).hom
  | 0, i => i.elim0
  | n + 1, i => by
    refine Fin.cases ?_ (fun j ↦ ?_) i
    · rfl
    · change (pullback.snd sX (power sX n).hom ≫ proj sX n j) ≫ sX =
        pullback.fst sX (power sX n).hom ≫ sX
      rw [Category.assoc, proj_comp n j, pullback.condition]

lemma power_hom_ext : ∀ n {T : Scheme.{u}} (u v : T ⟶ (power sX n).left)
    (_ : u ≫ (power sX n).hom = v ≫ (power sX n).hom) (_ : ∀ i, u ≫ proj sX n i = v ≫ proj sX n i),
    u = v
  | 0, T, u, v, h, _ => ((Category.comp_id u).symm.trans h).trans (Category.comp_id v)
  | n + 1, T, u, v, _, h => by
    have key : ∀ (u v : T ⟶ pullback sX (power sX n).hom),
        (∀ i, u ≫ proj sX (n + 1) i = v ≫ proj sX (n + 1) i) → u = v := by
      intro u v h
      have h0 : u ≫ pullback.fst sX (power sX n).hom = v ≫ pullback.fst sX (power sX n).hom := h 0
      refine pullback.hom_ext h0 (power_hom_ext n _ _ ?_ fun j ↦ ?_)
      · rw [Category.assoc, Category.assoc, ← pullback.condition, ← Category.assoc, h0, Category.assoc]
      · rw [Category.assoc, Category.assoc]
        exact h j.succ
    exact key u v h

lemma exists_lift : ∀ n {T : Scheme.{u}} (t : T ⟶ Spec (.of k)) (x : Fin n → (T ⟶ X))
    (_ : ∀ i, x i ≫ sX = t), ∃ u : T ⟶ (power sX n).left, u ≫ (power sX n).hom = t ∧
      ∀ i, u ≫ proj sX n i = x i
  | 0, T, t, x, _ => ⟨t, Category.comp_id t, fun i ↦ i.elim0⟩
  | n + 1, T, t, x, hx => by
    obtain ⟨w, hw, hwx⟩ := exists_lift n t (fun j ↦ x j.succ) fun j ↦ hx j.succ
    let u : T ⟶ pullback sX (power sX n).hom := pullback.lift (x 0) w (by rw [hx, hw])
    refine ⟨u, ?_, fun i ↦ ?_⟩
    · have h1 : u ≫ pullback.fst sX (power sX n).hom ≫ sX = t := by
        rw [← Category.assoc, pullback.lift_fst, hx]
      exact h1
    · refine Fin.cases ?_ (fun j ↦ ?_) i
      · exact pullback.lift_fst _ _ _
      · have h1 : u ≫ pullback.snd sX (power sX n).hom ≫ proj sX n j = x j.succ := by
          rw [← Category.assoc, pullback.lift_snd, hwx]
        exact h1

/-- The morphism to `Xⁿ` with given components. -/
def lift (n : ℕ) {T : Scheme.{u}} (t : T ⟶ Spec (.of k)) (x : Fin n → (T ⟶ X))
    (hx : ∀ i, x i ≫ sX = t) : T ⟶ (power sX n).left := (exists_lift sX n t x hx).choose

variable {sX} in
@[reassoc]
lemma lift_hom (n : ℕ) {T : Scheme.{u}} (t : T ⟶ Spec (.of k)) (x : Fin n → (T ⟶ X))
    (hx : ∀ i, x i ≫ sX = t) : lift sX n t x hx ≫ (power sX n).hom = t :=
  (exists_lift sX n t x hx).choose_spec.1

variable {sX} in
@[reassoc]
lemma lift_proj (n : ℕ) {T : Scheme.{u}} (t : T ⟶ Spec (.of k)) (x : Fin n → (T ⟶ X))
    (hx : ∀ i, x i ≫ sX = t) (i : Fin n) : lift sX n t x hx ≫ proj sX n i = x i :=
  (exists_lift sX n t x hx).choose_spec.2 i

/-- The action of the symmetric group on `Xⁿ`. -/
def permute (n : ℕ) (γ : ULift.{u} (Equiv.Perm (Fin n))) : (power sX n).left ⟶ (power sX n).left :=
  lift sX n (power sX n).hom (fun i ↦ proj sX n (γ.down i)) fun _ ↦ proj_comp sX n _

lemma permute_hom (n : ℕ) (γ : ULift.{u} (Equiv.Perm (Fin n))) :
    permute sX n γ ≫ (power sX n).hom = (power sX n).hom := lift_hom _ _ _ _

lemma permute_proj (n : ℕ) (γ : ULift.{u} (Equiv.Perm (Fin n))) (i : Fin n) :
    permute sX n γ ≫ proj sX n i = proj sX n (γ.down i) := lift_proj _ _ _ _ i

theorem isRightAction_permute (n : ℕ) : ExposeV.IsRightAction (permute sX n) where
  map_one := by
    refine power_hom_ext sX n _ _ ?_ fun i ↦ ?_
    · rw [permute_hom, Category.id_comp]
    · rw [permute_proj, Category.id_comp]
      rfl
  map_mul γ δ := by
    refine power_hom_ext sX n _ _ ?_ fun i ↦ ?_
    · rw [permute_hom, Category.assoc, permute_hom, permute_hom]
    · rw [permute_proj, Category.assoc, permute_proj, permute_proj]
      rfl

/-- The points of `Xⁿ` fixed by a permutation form a connected scheme, if `Xⁿ` is connected. It is a
retract of `Xⁿ`. -/
theorem connectedSpace_coincidence (n : ℕ) [ConnectedSpace (power sX n).left]
    (γ : ULift.{u} (Equiv.Perm (Fin n))) :
    ConnectedSpace (ExposeIX.coincidence (permute sX n) γ) := by
  let W := (power sX n).left
  let g : Equiv.Perm (Fin n) := γ.down
  -- a representative in each cycle
  let r : Fin n → Fin n := fun i ↦ (Quotient.mk (Equiv.Perm.SameCycle.setoid g) i).out
  have hr (i : Fin n) : g.SameCycle (r i) i :=
    Quotient.exact (s := Equiv.Perm.SameCycle.setoid g) (Quotient.out_eq _)
  have hrg (i : Fin n) : r (g i) = r i := by
    have h1 : Quotient.mk (Equiv.Perm.SameCycle.setoid g) (g i) =
        Quotient.mk (Equiv.Perm.SameCycle.setoid g) i :=
      Quotient.sound (Equiv.Perm.sameCycle_apply_left.2 (Equiv.Perm.SameCycle.refl g i))
    exact congrArg Quotient.out h1
  let e : W ⟶ W := lift sX n (power sX n).hom (fun i ↦ proj sX n (r i)) fun _ ↦ proj_comp sX n _
  have he : e ≫ permute sX n γ = e ≫ 𝟙 W := by
    refine power_hom_ext sX n _ _ ?_ fun i ↦ ?_
    · rw [Category.assoc, permute_hom, Category.comp_id]
    · rw [Category.assoc, permute_proj, Category.comp_id, lift_proj, lift_proj]
      exact congrArg (proj sX n) (hrg i)
  let E := equalizer (permute sX n γ) (𝟙 W)
  let ι : E ⟶ W := equalizer.ι (permute sX n γ) (𝟙 W)
  let e' : W ⟶ E := equalizer.lift e he
  have hι (i : Fin n) : ι ≫ proj sX n (g i) = ι ≫ proj sX n i := by
    have h1 : ι ≫ permute sX n γ = ι ≫ 𝟙 W := equalizer.condition _ _
    have h2 := congrArg (· ≫ proj sX n i) h1
    simp only [Category.assoc, Category.id_comp] at h2
    rwa [permute_proj] at h2
  have hpow (m : ℕ) (i : Fin n) : ι ≫ proj sX n ((g ^ m) i) = ι ≫ proj sX n i := by
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [pow_succ', Equiv.Perm.mul_apply, hι, ih]
  have hcyc (i j : Fin n) (h : g.SameCycle i j) : ι ≫ proj sX n j = ι ≫ proj sX n i := by
    obtain ⟨m, -, hm⟩ := h.exists_pow_eq'
    rw [← hm, hpow]
  have hsec : ι ≫ e' = 𝟙 E := by
    rw [← cancel_mono ι, Category.assoc, equalizer.lift_ι, Category.id_comp]
    refine power_hom_ext sX n _ _ ?_ fun i ↦ ?_
    · rw [Category.assoc, lift_hom]
    · rw [Category.assoc, lift_proj]
      exact (hcyc _ _ (hr i)).symm
  have hs : Function.Surjective e' := fun z ↦ ⟨ι z, by
    rw [← Scheme.Hom.comp_apply, hsec]
    rfl⟩
  exact hs.connectedSpace e'.continuous

end Power

section PointedMap

variable {Ω : Type u} [Field Ω] {R S T : Scheme.{u}}

/-- `(f ≫ g)_* = g_* ∘ f_*` for pointed morphisms. -/
theorem pointedMap_comp (f : T ⟶ S) (g : S ⟶ R) (t : Spec (.of Ω) ⟶ T) (s : Spec (.of Ω) ⟶ S)
    (r : Spec (.of Ω) ⟶ R) (h₁ : t ≫ f = s) (h₂ : s ≫ g = r) (h : t ≫ f ≫ g = r)
    (x : ExposeV.etaleFundamentalGroup Ω t) :
    pointedMap Ω g s r h₂ (pointedMap Ω f t s h₁ x) = pointedMap Ω (f ≫ g) t r h x := by
  apply Iso.ext
  refine NatTrans.ext (funext fun Y ↦ ?_)
  let Eg := ExposeV.FEt.pullbackFiberIso Ω g s ≪≫ ExposeV.FEt.fiberCongr Ω h₂
  let Ef := ExposeV.FEt.pullbackFiberIso Ω f t ≪≫ ExposeV.FEt.fiberCongr Ω h₁
  let Efg := ExposeV.FEt.pullbackFiberIso Ω (f ≫ g) t ≪≫ ExposeV.FEt.fiberCongr Ω h
  have pt (u v : Scheme.{u}) (m : u ⟶ v) (a : Spec (.of Ω) ⟶ u) (b : Spec (.of Ω) ⟶ v) (hm : a ≫ m = b)
      (Z : ExposeV.FEt v) (z : (ExposeV.FEt.fiber Ω a).obj ((ExposeV.FEt.pullback m).obj Z)) :
      ExposeV.FEt.fiberPoint Ω ((ExposeV.FEt.pullbackFiberIso Ω m a ≪≫
        ExposeV.FEt.fiberCongr Ω hm).hom.app Z z) =
        ExposeV.FEt.fiberPoint Ω z ≫ ExposeV.FEt.proj m Z := by
    change ExposeV.FEt.fiberPoint Ω ((ExposeV.FEt.fiberCongr Ω hm).hom.app Z
      ((ExposeV.FEt.pullbackFiberIso Ω m a).hom.app Z z)) = _
    rw [ExposeV.FEt.fiberPoint_fiberCongr, ExposeV.FEt.fiberPoint_pullbackFiberIso]
  -- the comparison of the two inverse images
  let q : Y.left ⟶ R := Y.hom
  let κl : pullback (pullback.snd q g) f ⟶ pullback q (f ≫ g) :=
    pullback.lift (pullback.fst _ _ ≫ pullback.fst q g) (pullback.snd _ _) (by
      rw [Category.assoc, pullback.condition, ← Category.assoc, pullback.condition, Category.assoc])
  let κ : (ExposeV.FEt.pullback f).obj ((ExposeV.FEt.pullback g).obj Y) ⟶
      (ExposeV.FEt.pullback (f ≫ g)).obj Y :=
    MorphismProperty.Over.homMk κl (pullback.lift_snd _ _ _)
  have hκ : κ.left ≫ ExposeV.FEt.proj (f ≫ g) Y =
      ExposeV.FEt.proj f ((ExposeV.FEt.pullback g).obj Y) ≫ ExposeV.FEt.proj g Y :=
    pullback.lift_fst _ _ _
  have key (z : (ExposeV.FEt.fiber Ω t).obj ((ExposeV.FEt.pullback f).obj
      ((ExposeV.FEt.pullback g).obj Y))) :
      Efg.hom.app Y ((ExposeV.FEt.fiber Ω t).map κ z) =
        Eg.hom.app Y (Ef.hom.app ((ExposeV.FEt.pullback g).obj Y) z) := by
    apply ExposeV.FEt.fiber_ext_point
    rw [pt, pt, pt, ExposeV.FEt.fiberPoint_map, Category.assoc, hκ, Category.assoc]
  ext y
  obtain ⟨z, rfl⟩ : ∃ z, y = Eg.hom.app Y (Ef.hom.app ((ExposeV.FEt.pullback g).obj Y) z) :=
    ⟨Ef.inv.app _ (Eg.inv.app Y y), by
      have h1 := FintypeCat.inv_hom_id_apply (Ef.app ((ExposeV.FEt.pullback g).obj Y)) (Eg.inv.app Y y)
      have h2 := FintypeCat.inv_hom_id_apply (Eg.app Y) y
      exact h2.symm.trans (congrArg (Eg.hom.app Y) h1.symm)⟩
  have e1 := ExposeV.autMap_hom_app_iso_hom_apply (H := ExposeV.FEt.pullback g) Eg
    (pointedMap Ω f t s h₁ x) Y (Ef.hom.app ((ExposeV.FEt.pullback g).obj Y) z)
  have e2 := ExposeV.autMap_hom_app_iso_hom_apply (H := ExposeV.FEt.pullback f) Ef x
    ((ExposeV.FEt.pullback g).obj Y) z
  have e3 := ExposeV.autMap_hom_app_iso_hom_apply (H := ExposeV.FEt.pullback (f ≫ g)) Efg x Y
    ((ExposeV.FEt.fiber Ω t).map κ z)
  have e4 : x.hom.app ((ExposeV.FEt.pullback (f ≫ g)).obj Y) ((ExposeV.FEt.fiber Ω t).map κ z) =
      (ExposeV.FEt.fiber Ω t).map κ (x.hom.app _ z) := FunctorToFintypeCat.naturality _ _ x.hom κ z
  rw [e4, key, key] at e3
  exact e1.trans ((congrArg (Eg.hom.app Y) e2).trans e3.symm)

end PointedMap

section Main

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Scheme.{u}} (sX : X ⟶ Spec (.of k))
  [IsProper sX] [ConnectedSpace X]

omit [IsProper sX] in
lemma connectedSpace_power : ∀ n, ConnectedSpace (power sX n).left
  | 0 => inferInstanceAs (ConnectedSpace (Spec (.of k)))
  | n + 1 => by
    have := connectedSpace_power n
    have : GeometricallyConnected sX := geometricallyConnected_of_isAlgClosed sX
    have h : ConnectedSpace ↥(pullback sX (power sX n).hom) :=
      GeometricallyConnected.connectedSpace (pullback.snd sX (power sX n).hom)
        (pullback.snd sX (power sX n).hom).isOpenMap
    exact h

omit [IsAlgClosed k] [ConnectedSpace X] in
lemma isProper_power : ∀ n, IsProper (power sX n).hom
  | 0 => inferInstanceAs (IsProper (𝟙 (Spec (.of k))))
  | n + 1 => by
    have := isProper_power n
    exact inferInstanceAs (IsProper (pullback.fst sX (power sX n).hom ≫ sX))

omit [IsAlgClosed k] [ConnectedSpace X] in
lemma isLocallyNoetherian_power (n : ℕ) : IsLocallyNoetherian (power sX n).left :=
  have := isProper_power sX n
  LocallyOfFiniteType.isLocallyNoetherian (power sX n).hom

/-- **X.1.7, for powers**: `π₁(Xⁿ)` is `π₁(X)ⁿ`. -/
theorem bijective_pointedMap_proj {Ω : Type u} [Field Ω] [IsAlgClosed Ω] : ∀ (n : ℕ)
    (c : Spec (.of Ω) ⟶ (power sX n).left) (x : Fin n → (Spec (.of Ω) ⟶ X))
    (h : ∀ i, c ≫ proj sX n i = x i),
    Function.Bijective fun (σ : ExposeV.etaleFundamentalGroup Ω c) (i : Fin n) ↦
      pointedMap Ω (proj sX n i) c (x i) (h i) σ
  | 0, c, x, h => by
    have hsub : Subsingleton (ExposeV.etaleFundamentalGroup Ω c) :=
      (isSimplyConnected_iff_subsingleton Ω (X := Spec (.of k)) c).1
        (isSimplyConnected_spec_of_isSepClosed k)
    exact ⟨fun _ _ _ ↦ Subsingleton.elim _ _, fun y ↦ ⟨1, Subsingleton.elim _ _⟩⟩
  | n + 1, c, x, h => by
    have := connectedSpace_power sX n
    have := isLocallyNoetherian_power sX n
    let fst : (power sX (n + 1)).left ⟶ X := pullback.fst sX (power sX n).hom
    let snd : (power sX (n + 1)).left ⟶ (power sX n).left := pullback.snd sX (power sX n).hom
    have hx0 : c ≫ fst = x 0 := h 0
    have hxj (j : Fin n) : (c ≫ snd) ≫ proj sX n j = x j.succ := (Category.assoc _ _ _).trans (h j.succ)
    have ih := bijective_pointedMap_proj n (c ≫ snd) (fun j ↦ x j.succ) hxj
    have hprod : Function.Bijective fun σ : ExposeV.etaleFundamentalGroup Ω c ↦
        (pointedMap Ω fst c (x 0) hx0 σ, pointedMap Ω snd c (c ≫ snd) rfl σ) := by
      have h1 := ExposeX.bijective_map_prod_of_isAlgClosed sX (power sX n).hom Ω c
      have h2 : ∀ (y : Spec (.of Ω) ⟶ X) (hy : c ≫ fst = y), Function.Bijective
          fun σ : ExposeV.etaleFundamentalGroup Ω c ↦
            (pointedMap Ω fst c y hy σ, pointedMap Ω snd c (c ≫ snd) rfl σ) := by
        rintro _ rfl
        have e1 := pointedMap_eq Ω fst c (c ≫ fst) rfl
        have e2 := pointedMap_eq Ω snd c (c ≫ snd) rfl
        simp only [e1, e2]
        exact h1
      exact h2 (x 0) hx0
    have hcomp (j : Fin n) (σ : ExposeV.etaleFundamentalGroup Ω c) :
        pointedMap Ω (proj sX (n + 1) j.succ) c (x j.succ) (h j.succ) σ =
          pointedMap Ω (proj sX n j) (c ≫ snd) (x j.succ) (hxj j)
            (pointedMap Ω snd c (c ≫ snd) rfl σ) :=
      (pointedMap_comp snd (proj sX n j) c (c ≫ snd) (x j.succ) rfl (hxj j) (h j.succ) σ).symm
    constructor
    · intro σ τ hστ
      refine hprod.1 (Prod.ext (congrFun hστ 0) (ih.1 (funext fun j ↦ ?_)))
      have h3 := congrFun hστ j.succ
      change pointedMap Ω (proj sX (n + 1) j.succ) c (x j.succ) (h j.succ) σ =
        pointedMap Ω (proj sX (n + 1) j.succ) c (x j.succ) (h j.succ) τ at h3
      rw [hcomp, hcomp] at h3
      exact h3
    · intro y
      obtain ⟨w, hw⟩ := ih.2 fun j ↦ y j.succ
      obtain ⟨σ, hσ⟩ := hprod.2 (y 0, w)
      refine ⟨σ, funext fun i ↦ ?_⟩
      refine Fin.cases (motive := fun i ↦ pointedMap Ω (proj sX (n + 1) i) c (x i) (h i) σ = y i)
        (congrArg Prod.fst hσ) (fun j ↦ ?_) i
      have h4 : pointedMap Ω snd c (c ≫ snd) rfl σ = w := congrArg Prod.snd hσ
      rw [hcomp, h4]
      exact congrFun hw j

unseal ExposeIX.fixedPointAction in
omit [IsAlgClosed k] [IsProper sX] [ConnectedSpace X] in
/-- The action of a permutation on `π₁(Xⁿ)` permutes the components. -/
lemma pointedMap_fixedPointAction (n : ℕ) (b : ExposeIX.InertiaPoint (power sX n).left)
    (hb : ∀ γ, b.pt ≫ permute sX n γ = b.pt) (a : Spec (.of b.Ω) ⟶ X)
    (ha : ∀ i, b.pt ≫ proj sX n i = a) (γ : ULift.{u} (Equiv.Perm (Fin n))) (i : Fin n)
    (σ : ExposeV.etaleFundamentalGroup b.Ω b.pt) :
    pointedMap b.Ω (proj sX n i) b.pt a (ha i) (ExposeIX.fixedPointAction b hb γ σ) =
      pointedMap b.Ω (proj sX n (γ.down⁻¹ i)) b.pt a (ha _) σ := by
  have h1 : ExposeIX.fixedPointAction b hb γ σ =
      pointedMap b.Ω (permute sX n γ⁻¹) b.pt b.pt (hb γ⁻¹) σ := rfl
  have h2 : b.pt ≫ permute sX n γ⁻¹ ≫ proj sX n i = a := by rw [permute_proj, ha]
  rw [h1, pointedMap_comp _ _ _ _ _ _ _ h2]
  exact DFunLike.congr_fun (pointedMap_of_eq b.Ω (permute_proj sX n γ⁻¹ i) _ _ _ _) σ

omit [IsAlgClosed k] [IsProper sX] [ConnectedSpace X] in
/-- A geometric point on the diagonal of `Xⁿ`. -/
lemma exists_diagonal (n : ℕ) {Ω : Type u} [Field Ω] (a : Spec (.of Ω) ⟶ X) :
    ∃ c : Spec (.of Ω) ⟶ (power sX n).left, ∀ i, c ≫ proj sX n i = a :=
  ⟨lift sX n (a ≫ sX) (fun _ ↦ a) fun _ ↦ rfl, fun i ↦ lift_proj _ _ _ _ i⟩

omit [IsAlgClosed k] [IsProper sX] [ConnectedSpace X] in
/-- A point of the diagonal is fixed by the permutations. -/
lemma comp_permute_eq (n : ℕ) {Ω : Type u} [Field Ω] (c : Spec (.of Ω) ⟶ (power sX n).left)
    (a : Spec (.of Ω) ⟶ X) (hc : ∀ i, c ≫ proj sX n i = a) (γ : ULift.{u} (Equiv.Perm (Fin n))) :
    c ≫ permute sX n γ = c := by
  refine power_hom_ext sX n _ _ ?_ fun i ↦ ?_
  · rw [Category.assoc, permute_hom]
  · rw [Category.assoc, permute_proj, hc, hc]

/-- **IX.5.8, symmetric powers.** Let `X` be a proper connected scheme over an algebraically closed field
`k`, and `n ≥ 2`. Let `g : Xⁿ ⟶ S` be a quotient by the symmetric group: `g` is finite, surjective and of
finite presentation, and the sections over an open subset of `S` are the invariant sections. Let `b` be a
geometric point of `Xⁿ` on the diagonal, over the geometric point `a` of `X`. Then the fundamental group
of `S` is isomorphic to the abelianization of `π₁(X, a)` (the quotient by the closure of the commutator
subgroup).

SGA does not say when the quotient exists; it does if every finite set of points of `X` lies in an affine
open subset, for instance if `X` is projective (V.1.8). -/
theorem nonempty_symmetricPower_equiv {n : ℕ} (hn : 2 ≤ n) {S : Scheme.{u}}
    (g : (power sX n).left ⟶ S) (hg : ∀ γ, permute sX n γ ≫ g = g) [IsFinite g] [Surjective g]
    [LocallyOfFinitePresentation g]
    (hsec : ∀ U, ExposeV.SectionsAreInvariant (permute sX n) g hg U)
    (b : ExposeIX.InertiaPoint (power sX n).left) (a : Spec (.of b.Ω) ⟶ X)
    (ha : ∀ i, b.pt ≫ proj sX n i = a) :
    Nonempty (TopologicalAbelianization (ExposeV.etaleFundamentalGroup b.Ω a) ≃ₜ*
      ExposeV.etaleFundamentalGroup b.Ω (b.pt ≫ g)) := by
  have hcon := connectedSpace_power sX n
  have hconS : ConnectedSpace S := g.surjective.connectedSpace g.continuous
  have hT := isRightAction_permute sX n
  have hb : ∀ γ, b.pt ≫ permute sX n γ = b.pt := comp_permute_eq sX n b.pt a ha
  have hE := ExposeIX.isEquivalence_quotientCoverings_of_isFinite hT hg hsec
  let p (i : Fin n) : ExposeV.etaleFundamentalGroup b.Ω b.pt →* ExposeV.etaleFundamentalGroup b.Ω a :=
    pointedMap b.Ω (proj sX n i) b.pt a (ha i)
  have hp (i : Fin n) : Continuous (p i) := ExposeV.continuous_autMap _ _
  have hbij : Function.Bijective fun (σ : ExposeV.etaleFundamentalGroup b.Ω b.pt) (i : Fin n) ↦ p i σ :=
    bijective_pointedMap_proj sX n b.pt (fun _ ↦ a) ha
  let c (γ : Equiv.Perm (Fin n)) : ExposeV.etaleFundamentalGroup b.Ω b.pt →
      ExposeV.etaleFundamentalGroup b.Ω b.pt := ExposeIX.fixedPointAction b hb ⟨γ⟩
  have hc (γ : Equiv.Perm (Fin n)) (i : Fin n) (σ : ExposeV.etaleFundamentalGroup b.Ω b.pt) :
      p i (c γ σ) = p (γ⁻¹ i) σ := pointedMap_fixedPointAction sX n b hb a ha ⟨γ⟩ i σ
  have hker : (sumAb p).ker = (ExposeV.etaleFundamentalGroup.map b.Ω g b.pt).ker := by
    rw [← trivialized_eq_ker p hp hbij c hc hn,
      ExposeIX.ker_map_eq_trivialized b hb hT hg hE fun γ _ ↦ connectedSpace_coincidence sX n γ]
    unfold trivialized
    congr 2
    ext x
    exact ⟨fun ⟨γ, σ, h⟩ ↦ ⟨⟨γ⟩, σ, h⟩, fun ⟨γ, σ, h⟩ ↦ ⟨γ.down, σ, h⟩⟩
  have hsurj : Function.Surjective (sumAb p) := fun y ↦ by
    obtain ⟨x, rfl⟩ := toAb_surjective y
    exact ⟨factor p hbij ⟨0, by omega⟩ x, sumAb_factor p hbij _ x⟩
  exact nonempty_equiv_of_ker_eq (sumAb p) (ExposeV.etaleFundamentalGroup.map b.Ω g b.pt)
    (continuous_sumAb p hp) (ExposeV.etaleFundamentalGroup.continuous_map b.Ω g b.pt) hsurj
    (ExposeIX.surjective_map_of_fixedPoint b hb hT hg hE) hker

end Main

end SGA.SGA1.ExposeXI.SymmetricPower
