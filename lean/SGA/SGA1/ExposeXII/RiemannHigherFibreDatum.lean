/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeXII.RiemannHigherFibrePresentation
import SGA.SGA1.ExposeXII.RiemannHigherPresentation
import SGA.SGA1.ExposeXII.RiemannReductionNoether
import SGA.Foundations.Analytic.RiemannSurfacePunctures

/-!
# Every fibre of a family of punctured lines has a presentation datum

Let `E` be a finite covering of the points of `A[X][1/r]`, and `w` a point of `A` with `r_w ≠ 0`. The
part of `E` over `w` is a finite covering of `ℂ` minus the zeros of `r_w`.

* `RiemannHigher.exists_fibrePoly_eq_fiberCharpoly`: a finite covering of `ℂ ∖ S`, connected or not, is
  presented by a polynomial `P ∈ ℂ[X][Y]` which is separable at a given point (the connected case is
  `exists_fibrePoly_eq_fiberCharpoly_of_connected`; add the pieces one by one, after shifting the values).
* `RiemannHigher.exists_presData_fibreMatch`: there is a presentation datum over `ℂ` that presents the
  part of `E` over `w`.

This is step 1 (a) of the induction for XII.5.1 in higher dimension
(`SGA.SGA1.ExposeXII.RiemannHigher`).
-/
noncomputable section

open Polynomial Topology Set

namespace SGA.SGA1.ExposeXII.RiemannHigher

open PuncturedPlane

/-- **A polynomial presentation of a finite covering of `ℂ ∖ S`**, connected or not, which separates the
fibre over `z₀`. -/
theorem exists_fibrePoly_eq_fiberCharpoly {S : Finset ℂ} (z₀ : {z : ℂ // z ∉ S}) (n : ℕ) :
    ∀ {E : Type} [TopologicalSpace E] {p : E → {z : ℂ // z ∉ S}} (_ : IsCoveringMap p)
      (hfin : ∀ z, (p ⁻¹' {z}).Finite), (hfin z₀).toFinset.card = n →
      ∃ (F : E → ℂ) (P : ℂ[X][X]), Continuous F ∧ P.Monic ∧
        (∀ z : {z : ℂ // z ∉ S}, fibrePoly P z = fiberCharpoly hfin F z) ∧
          InjOn F (p ⁻¹' {z₀}) := by
  classical
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro E _ p hp hfin hn
  by_cases hE : PreconnectedSpace E
  · rcases isEmpty_or_nonempty E with h | h
    · refine ⟨fun _ ↦ 0, 1, continuous_const, monic_one, fun z ↦ ?_, fun e ↦ (IsEmpty.false e).elim⟩
      have : (hfin z).toFinset = ∅ := Finset.eq_empty_of_forall_notMem fun e ↦ (IsEmpty.false e).elim
      rw [fiberCharpoly, this, Finset.prod_empty, fibrePoly, Polynomial.map_one]
    · have : ConnectedSpace E := { toPreconnectedSpace := hE, toNonempty := h }
      exact exists_fibrePoly_eq_fiberCharpoly_of_connected hp hfin z₀
  · -- cut `E` into two clopen pieces
    obtain ⟨U, hU, hUne, hUc⟩ : ∃ U : Set E, IsClopen U ∧ U.Nonempty ∧ Uᶜ.Nonempty := by
      by_contra hcon
      push Not at hcon
      refine hE (preconnectedSpace_iff_clopen.mpr fun U hU ↦ ?_)
      rcases U.eq_empty_or_nonempty with h | h
      · exact Or.inl h
      · exact Or.inr (Set.compl_empty_iff.mp (hcon U hU h))
    have : T2Space E := hp.t2Space
    have hp₁ : IsCoveringMap (fun u : U ↦ p u.1) := hp.comp_subtypeVal_of_isClopen hfin hU
    have hp₂ : IsCoveringMap (fun u : (Uᶜ : Set E) ↦ p u.1) :=
      hp.comp_subtypeVal_of_isClopen hfin hU.compl
    have hfin₁ : ∀ z, ((fun u : U ↦ p u.1) ⁻¹' {z}).Finite := fun z ↦
      Set.Finite.preimage (f := (Subtype.val : _ → E)) Subtype.val_injective.injOn (hfin z)
    have hfin₂ : ∀ z, ((fun u : (Uᶜ : Set E) ↦ p u.1) ⁻¹' {z}).Finite := fun z ↦
      Set.Finite.preimage (f := (Subtype.val : _ → E)) Subtype.val_injective.injOn (hfin z)
    -- the fibre of `E` is the union of the fibres of the pieces
    have hfib : ∀ z, (hfin z).toFinset = (hfin₁ z).toFinset.map (Function.Embedding.subtype _) ∪
        (hfin₂ z).toFinset.map (Function.Embedding.subtype _) := fun z ↦ by
      ext e
      simp only [Finite.mem_toFinset, mem_preimage, mem_singleton_iff, Finset.mem_union,
        Finset.mem_map, Function.Embedding.subtype_apply]
      constructor
      · intro he
        by_cases h : e ∈ U
        · exact Or.inl ⟨⟨e, h⟩, he, rfl⟩
        · exact Or.inr ⟨⟨e, h⟩, he, rfl⟩
      · rintro (⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩) <;> exact hu
    have hdisj : ∀ z, Disjoint ((hfin₁ z).toFinset.map (Function.Embedding.subtype _))
        ((hfin₂ z).toFinset.map (Function.Embedding.subtype _)) := fun z ↦ by
      refine Finset.disjoint_left.mpr fun e h₁ h₂ ↦ ?_
      obtain ⟨u, -, rfl⟩ := Finset.mem_map.mp h₁
      obtain ⟨v, -, hv⟩ := Finset.mem_map.mp h₂
      exact v.2 (by rw [show (v : E) = u from hv]; exact u.2)
    have hcard : (hfin z₀).toFinset.card = (hfin₁ z₀).toFinset.card + (hfin₂ z₀).toFinset.card := by
      rw [hfib, Finset.card_union_of_disjoint (hdisj z₀), Finset.card_map, Finset.card_map]
    have hpos₁ : 0 < (hfin₁ z₀).toFinset.card := by
      obtain ⟨u, hu⟩ := hUne
      rw [card_fiber_eq hfin₁ hp₁ z₀ (p u), Finset.card_pos]
      exact ⟨⟨u, hu⟩, by simp⟩
    have hpos₂ : 0 < (hfin₂ z₀).toFinset.card := by
      obtain ⟨u, hu⟩ := hUc
      rw [card_fiber_eq hfin₂ hp₂ z₀ (p u), Finset.card_pos]
      exact ⟨⟨u, hu⟩, by simp⟩
    obtain ⟨F₁, P₁, hF₁, hP₁, hFP₁, hinj₁⟩ := ih _ (by omega) hp₁ hfin₁ rfl
    obtain ⟨F₂, P₂, hF₂, hP₂, hFP₂, hinj₂⟩ := ih _ (by omega) hp₂ hfin₂ rfl
    -- a constant which separates the values on the two fibres
    obtain ⟨c, hc⟩ := Infinite.exists_notMem_finset
      (((hfin₁ z₀).toFinset ×ˢ (hfin₂ z₀).toFinset).image fun uv ↦ F₁ uv.1 - F₂ uv.2)
    let F : E → ℂ := fun e ↦ if h : e ∈ U then F₁ ⟨e, h⟩ else F₂ ⟨e, h⟩ + c
    have hFU : ∀ u : U, F u = F₁ u := fun u ↦ dite_eq_left u.2
    have hFUc : ∀ u : (Uᶜ : Set E), F u = F₂ u + c := fun u ↦ dite_eq_right u.2
    have hFc : Continuous F := by
      refine continuous_iff_continuousAt.mpr fun e ↦ ?_
      by_cases h : e ∈ U
      · refine (continuousOn_iff_continuous_domRestrict.mpr ?_).continuousAt (hU.2.mem_nhds h)
        convert hF₁ using 1
        exact funext hFU
      · refine (continuousOn_iff_continuous_domRestrict.mpr ?_).continuousAt
          (hU.compl.2.mem_nhds h)
        convert hF₂.add_const c using 1
        exact funext hFUc
    refine ⟨F, P₁ * P₂.comp (X - C (C c)), hFc, hP₁.mul (hP₂.comp (monic_X_sub_C _) (by
      rw [natDegree_X_sub_C]; exact one_ne_zero)), fun z ↦ ?_, ?_⟩
    · have hs : fibrePoly (P₂.comp (X - C (C c))) z = (fibrePoly P₂ z).comp (X - C c) := by
        rw [fibrePoly, Polynomial.map_comp, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C,
          coe_evalRingHom, eval_C]
      rw [fibrePoly, Polynomial.map_mul, ← fibrePoly, ← fibrePoly, hs, hFP₁, hFP₂, fiberCharpoly,
        fiberCharpoly, fiberCharpoly, hfib, Finset.prod_union (hdisj z), Finset.prod_map,
        Finset.prod_map, prod_comp]
      refine congrArg₂ (· * ·) (Finset.prod_congr rfl fun u _ ↦ ?_)
        (Finset.prod_congr rfl fun u _ ↦ ?_)
      · rw [Function.Embedding.subtype_apply, hFU]
      · rw [Function.Embedding.subtype_apply, hFUc, sub_comp, X_comp, C_comp, C_add]
        ring
    · intro e he e' he' h
      have hne : ∀ u : U, ∀ v : (Uᶜ : Set E), p u = z₀ → p v = z₀ → F u ≠ F v := by
        intro u v hu hv huv
        rw [hFU, hFUc] at huv
        refine hc (Finset.mem_image.mpr ⟨(u, v), Finset.mem_product.mpr ⟨?_, ?_⟩, ?_⟩)
        · exact (hfin₁ z₀).mem_toFinset.mpr hu
        · exact (hfin₂ z₀).mem_toFinset.mpr hv
        · dsimp only
          rw [huv]; ring
      by_cases hu : e ∈ U <;> by_cases hu' : e' ∈ U
      · have h' : F₁ ⟨e, hu⟩ = F₁ ⟨e', hu'⟩ := by rw [← hFU, ← hFU]; exact h
        exact congrArg Subtype.val (hinj₁ (show (⟨e, hu⟩ : U) ∈ _ from he)
          (show (⟨e', hu'⟩ : U) ∈ _ from he') h')
      · exact (hne ⟨e, hu⟩ ⟨e', hu'⟩ he he' h).elim
      · exact (hne ⟨e', hu'⟩ ⟨e, hu⟩ he' he h.symm).elim
      · have h' : F₂ ⟨e, hu⟩ = F₂ ⟨e', hu'⟩ := by
          have h₁ := hFUc ⟨e, hu⟩
          have h₂ := hFUc ⟨e', hu'⟩
          dsimp only at h₁ h₂
          rw [h₁, h₂] at h
          exact add_right_cancel h
        exact congrArg Subtype.val (hinj₂ (show (⟨e, hu⟩ : (Uᶜ : Set E)) ∈ _ from he)
          (show (⟨e', hu'⟩ : (Uᶜ : Set E)) ∈ _ from he') h')

/-- A continuous bijection over `B` between two local homeomorphisms to `B` is a homeomorphism. -/
lemma isHomeomorph_of_isLocalHomeomorph {X₁ X₂ B : Type*} [TopologicalSpace X₁]
    [TopologicalSpace X₂] [TopologicalSpace B] {q₁ : X₁ → B} {q₂ : X₂ → B}
    (h₁ : IsLocalHomeomorph q₁) (h₂ : IsLocalHomeomorph q₂) {φ : X₁ → X₂} (hφ : Continuous φ)
    (hb : Function.Bijective φ) (hq : ∀ x, q₂ (φ x) = q₁ x) : IsHomeomorph φ := by
  have hc : q₂ ∘ φ = q₁ := funext hq
  have hl : IsLocalHomeomorph φ := IsLocalHomeomorph.of_comp (g := q₂) (by rw [hc]; exact h₁) h₂ hφ
  exact ⟨hφ, hl.isOpenMap, hb⟩

/-- **Step 1 (a)**: over every point `w` of `A` with `r_w ≠ 0`, the covering `E` has a presentation datum
over `ℂ`. -/
theorem exists_presData_fibreMatch {A : Type} [CommRing A] [Algebra ℂ A] (r : A[X])
    (E : TopCat.FiniteCovering (TopCat.of (Points ℂ (Localization.Away r)))) (w : Points ℂ A)
    (hw : r.map w.toRingHom ≠ 0) :
    letI := w.toRingHom.toAlgebra
    ∃ D₀ : PresData r ℂ, FibreMatch r E w D₀.G D₀.P := by
  classical
  let := w.toRingHom.toAlgebra
  let H : ℂ[X] := r.map w.toRingHom
  let S : Finset ℂ := H.roots.toFinset
  have hS : ∀ x, x ∉ S ↔ H.eval x ≠ 0 := fun x ↦ by
    simp only [S, Multiset.mem_toFinset, mem_roots hw, IsRoot.def, ne_eq, H]
  -- the part of `E` over `w`
  let i : {x : ℂ // x ∉ S} → Points ℂ (Localization.Away r) := fun x ↦
    (polyAwayHomeomorph r).symm ⟨(w, x.1), (hS _).mp x.2⟩
  have hi : Continuous i := (polyAwayHomeomorph r).symm.continuous.comp (by fun_prop)
  have hi' : ∀ x, polyAwayHomeomorph r (i x) = ⟨(w, x.1), (hS _).mp x.2⟩ := fun x ↦
    (polyAwayHomeomorph r).apply_symm_apply _
  let Ew : Type := Function.Pullback i E.obj.hom
  let p : Ew → {x : ℂ // x ∉ S} := Function.Pullback.fst
  have hp : IsCoveringMap p := E.isCoveringMap.pullbackFst hi
  have hfin : ∀ z, (p ⁻¹' {z}).Finite := fun z ↦ by
    refine Set.Finite.of_finite_image (f := fun e : Ew ↦ e.1.2)
      ((E.property.2 (i z)).subset ?_) ?_
    · rintro _ ⟨e, he, rfl⟩
      have h₁ : i e.1.1 = E.obj.hom e.1.2 := e.2
      have h₂ : e.1.1 = z := he
      exact h₁.symm.trans (congrArg i h₂)
    · intro e he e' he' h
      exact Subtype.ext (Prod.ext (he.trans he'.symm) h)
  obtain ⟨z₁, hz₁⟩ := S.exists_notMem
  let z₀ : {x : ℂ // x ∉ S} := ⟨z₁, hz₁⟩
  obtain ⟨F, P, hF, hP, hFP, hinj⟩ := exists_fibrePoly_eq_fiberCharpoly z₀ _ hp hfin rfl
  -- the discriminant of `P`
  obtain ⟨a, b, c, hc, hab⟩ : ∃ (a b : ℂ[X][X]) (c : ℂ[X]), c ≠ 0 ∧
      a * P + b * derivative P = C c := by
    by_cases hdeg : P.natDegree = 0
    · refine ⟨1, 0, 1, one_ne_zero, ?_⟩
      rw [hP.natDegree_eq_zero.mp hdeg]
      simp
    · obtain ⟨a, b, -, -, hab⟩ := exists_mul_add_mul_eq_C_resultant P (derivative P) le_rfl
        (natDegree_derivative_le P) (Or.inl hdeg)
      refine ⟨a, b, _, ?_, by rw [mul_comm a, mul_comm b]; exact hab⟩
      intro h0
      have h1 := resultant_map_map (f := P) (g := derivative P) (m := P.natDegree)
        (n := P.natDegree - 1) (evalRingHom (z₀ : ℂ))
      rw [h0, map_zero, ← derivative_map] at h1
      have hsep : (fibrePoly P z₀).Separable := by
        rw [hFP, fiberCharpoly, separable_prod_X_sub_C_iff']
        intro e he e' he' h
        exact hinj ((hfin z₀).mem_toFinset.mp he) ((hfin z₀).mem_toFinset.mp he') h
      have hm : (fibrePoly P z₀).natDegree = P.natDegree := hP.natDegree_map _
      have hd : (derivative (fibrePoly P z₀)).natDegree = P.natDegree - 1 := by
        rw [← hm]
        exact natDegree_derivative _
      have h2 := resultant_ne_zero _ _ hsep
      rw [hm, hd] at h2
      exact h2 h1
  -- the polynomial whose zeros are removed
  let q : ℂ[X] := H * c
  have hq : q ≠ 0 := mul_ne_zero hw hc
  let G : ℂ[X] := punctures q.roots.toFinset
  have hG : G.Monic := monic_prod_of_monic _ _ fun _ _ ↦ monic_X_sub_C _
  have hGsep : G.Separable := by
    refine separable_prod_X_sub_C_iff'.mpr fun x _ y _ h ↦ h
  have hqG : q ∣ G ^ q.natDegree := NoetherCurve.dvd_punctures_roots_pow hq
  obtain ⟨u, hu⟩ := hqG
  obtain ⟨V, V', hV⟩ := hGsep
  let D₀ : PresData r ℂ :=
    { N := q.natDegree
      G := G
      P := P
      U := c * u
      V := V
      V' := V'
      a := C (H * u) * a
      b := C (H * u) * b
      monic_G := hG
      monic_P := hP
      sep_G := hV
      sep_P := by
        rw [mul_assoc, mul_assoc, ← mul_add, hab, ← C_mul, hu]
        congr 1
        ring
      dvd_r := by
        rw [hu]
        change c * u * H = H * c * u
        ring }
  refine ⟨D₀, ?_⟩
  have hGH : ∀ x, G.eval x ≠ 0 → H.eval x ≠ 0 := fun x hx h0 ↦ by
    have := congrArg (eval x) hu
    rw [eval_pow, eval_mul, eval_mul, h0, zero_mul, zero_mul] at this
    exact pow_ne_zero _ hx this
  have hsepx : ∀ x, G.eval x ≠ 0 → (fibrePoly P x).Separable := fun x hx ↦ by
    obtain ⟨a', b', hsepP⟩ : ∃ a' b' : ℂ[X][X], a' * P + b' * derivative P =
      C (G ^ q.natDegree) := ⟨D₀.a, D₀.b, D₀.sep_P⟩
    have := congrArg (Polynomial.map (evalRingHom x)) hsepP
    rw [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_C,
      ← derivative_map] at this
    refine separable_of_mul_add_eq_C this ?_
    rw [coe_evalRingHom, eval_pow]
    exact pow_ne_zero _ hx
  -- the two coverings of `{x | G x ≠ 0}`
  let X₁ : Type := {e : E.obj.left // (polyAwayHomeomorph r (E.obj.hom e)).1.1 = w ∧
      G.eval (polyAwayHomeomorph r (E.obj.hom e)).1.2 ≠ 0}
  let X₂ : Type := {xy : ℂ × ℂ // G.eval xy.1 ≠ 0 ∧ (fibrePoly P xy.1).eval xy.2 = 0}
  let x₁ : X₁ → ℂ := fun e ↦ (polyAwayHomeomorph r (E.obj.hom e.1)).1.2
  have hx₁ : Continuous x₁ := (continuous_snd.comp (continuous_subtype_val.comp
    ((polyAwayHomeomorph r).continuous.comp E.obj.hom.hom.continuous))).comp continuous_subtype_val
  let toEw : X₁ → Ew := fun e ↦ ⟨(⟨x₁ e, (hS _).mpr (hGH _ e.2.2)⟩, e.1), by
    change (polyAwayHomeomorph r).symm _ = E.obj.hom e.1
    rw [Homeomorph.symm_apply_eq]
    exact Subtype.ext (Prod.ext e.2.1.symm rfl)⟩
  have htoEw : Continuous toEw := Continuous.subtype_mk
    ((hx₁.subtype_mk _).prodMk continuous_subtype_val) _
  have hEw : ∀ e : Ew, (polyAwayHomeomorph r (E.obj.hom e.1.2)).1 = (w, (p e : ℂ)) := fun e ↦ by
    have h : i e.1.1 = E.obj.hom e.1.2 := e.2
    rw [← h, hi']
    rfl
  let ofEw : {e : Ew // G.eval (p e : ℂ) ≠ 0} ≃ₜ X₁ :=
    { toFun e := ⟨e.1.1.2, by
        rw [hEw]
        exact ⟨rfl, e.2⟩⟩
      invFun e := ⟨toEw e, e.2.2⟩
      left_inv e := by
        refine Subtype.ext (Subtype.ext (Prod.ext (Subtype.ext ?_) rfl))
        exact congrArg Prod.snd (hEw e.1)
      right_inv e := rfl
      continuous_toFun := by
        refine Continuous.subtype_mk ?_ _
        exact (continuous_snd.comp continuous_subtype_val).comp continuous_subtype_val
      continuous_invFun := htoEw.subtype_mk _ }
  let φ : X₁ → X₂ := fun e ↦ ⟨(x₁ e, F (toEw e)), e.2.2, by
    have h : fibrePoly P (x₁ e) = fiberCharpoly hfin F (p (toEw e)) := hFP (p (toEw e))
    dsimp only
    rw [h]
    exact eval_fiberCharpoly_self hfin F (toEw e)⟩
  have hφ : Continuous φ := Continuous.subtype_mk (hx₁.prodMk (hF.comp htoEw)) _
  have hφb : Function.Bijective φ := by
    constructor
    · intro e e' h
      have hx : x₁ e = x₁ e' := congrArg (fun z : X₂ ↦ z.1.1) h
      have hy : F (toEw e) = F (toEw e') := congrArg (fun z : X₂ ↦ z.1.2) h
      have hpp : p (toEw e) = p (toEw e') := Subtype.ext hx
      have hs := hsepx (x₁ e) e.2.2
      rw [show fibrePoly P (x₁ e) = fiberCharpoly hfin F (p (toEw e)) from hFP (p (toEw e)),
        fiberCharpoly, separable_prod_X_sub_C_iff'] at hs
      have := hs (toEw e) ((hfin _).mem_toFinset.mpr rfl) (toEw e')
        ((hfin _).mem_toFinset.mpr hpp.symm) hy
      exact Subtype.ext (congrArg (fun z : Ew ↦ z.1.2) this)
    · rintro ⟨⟨x, y⟩, hx, hy⟩
      have hxS : x ∉ S := (hS x).mpr (hGH x hx)
      have hy' : (fibrePoly P x).eval y = 0 := hy
      rw [show fibrePoly P x = fiberCharpoly hfin F ⟨x, hxS⟩ from hFP ⟨x, hxS⟩, fiberCharpoly,
        eval_prod, Finset.prod_eq_zero_iff] at hy'
      obtain ⟨e, he, hey⟩ := hy'
      have hpe : p e = ⟨x, hxS⟩ := (hfin _).mem_toFinset.mp he
      have hpe' : (p e : ℂ) = x := congrArg Subtype.val hpe
      rw [eval_sub, eval_X, eval_C, sub_eq_zero] at hey
      let e₁ : X₁ := ofEw ⟨e, by rw [hpe']; exact hx⟩
      have he₁ : toEw e₁ = e := congrArg Subtype.val (ofEw.symm_apply_apply ⟨e, by
        rw [hpe']; exact hx⟩)
      refine ⟨e₁, Subtype.ext (Prod.ext ?_ ?_)⟩
      · exact (congrArg Prod.snd (hEw e)).trans hpe'
      · change F (toEw e₁) = y
        rw [he₁, hey]
  have hl₁ : IsLocalHomeomorph (fun e : X₁ ↦ x₁ e) := by
    have h₁ : IsLocalHomeomorph (fun e : Ew ↦ (p e : ℂ)) :=
      ((Finset.isClosed S).isOpen_compl.isOpenEmbedding_subtypeVal.isLocalHomeomorph).comp
        hp.isLocalHomeomorph
    have ho : IsOpen {e : Ew | G.eval (p e : ℂ) ≠ 0} :=
      isOpen_ne_fun (G.continuous.comp (continuous_subtype_val.comp hp.continuous))
        continuous_const
    have h₂ : IsLocalHomeomorph (fun e : {e : Ew // G.eval (p e : ℂ) ≠ 0} ↦ (p e.1 : ℂ)) :=
      h₁.comp ho.isOpenEmbedding_subtypeVal.isLocalHomeomorph
    have h₃ : IsLocalHomeomorph (fun e : X₁ ↦ (p (ofEw.symm e).1 : ℂ)) :=
      h₂.comp ofEw.symm.isLocalHomeomorph
    exact h₃
  have hl₂ : IsLocalHomeomorph (fun xy : X₂ ↦ xy.1.1) := by
    let Pf : {x : ℂ // G.eval x ≠ 0} → ℂ[X] := fun x ↦ fibrePoly P x.1
    have hcov : IsCoveringMap (RiemannHigher.rootProj Pf) := isCoveringMap_rootSpace (n := P.natDegree)
      (fun x ↦ hP.map _) (fun x ↦ hP.natDegree_map _) (fun k ↦ by
        have : (fun x : {x : ℂ // G.eval x ≠ 0} ↦ (Pf x).coeff k) = fun x ↦ (P.coeff k).eval x.1 := funext fun x ↦ by
          simp only [Pf, fibrePoly, coeff_map, coe_evalRingHom]
        rw [this]
        exact (P.coeff k).continuous.comp continuous_subtype_val) (fun x ↦ hsepx _ x.2)
    have ho : IsOpen {x : ℂ | G.eval x ≠ 0} := isOpen_ne_fun G.continuous continuous_const
    have h₁ : IsLocalHomeomorph (fun y : RiemannHigher.RootSpace Pf ↦
        (show {x : ℂ // G.eval x ≠ 0} from y.1.1).1) :=
      ho.isOpenEmbedding_subtypeVal.isLocalHomeomorph.comp hcov.isLocalHomeomorph
    let h : X₂ ≃ₜ RiemannHigher.RootSpace Pf :=
      { toFun xy := ⟨(⟨xy.1.1, xy.2.1⟩, xy.1.2), xy.2.2⟩
        invFun y := ⟨(y.1.1.1, y.1.2), y.1.1.2, y.2⟩
        left_inv _ := rfl
        right_inv _ := rfl
        continuous_toFun := by fun_prop
        continuous_invFun := by fun_prop }
    exact h₁.comp h.isLocalHomeomorph
  have hhom : IsHomeomorph φ := isHomeomorph_of_isLocalHomeomorph hl₁ hl₂ hφ hφb fun e ↦ rfl
  exact ⟨hhom.homeomorph φ, fun e ↦ rfl⟩

end SGA.SGA1.ExposeXII.RiemannHigher
