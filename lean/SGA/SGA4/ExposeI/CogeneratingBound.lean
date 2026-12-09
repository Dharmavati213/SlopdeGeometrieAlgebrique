/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA4.ExposeI.GeneratingFamiliesCounts

/-!
# SGA 4, Exposé I, 7.12: the number of cogenerators

`exists_small_isCoseparating` (`GeneratingFamiliesCounts`) gives a small cogenerating set of injective
objects. Here, with the bound on their number (`exists_small_isCoseparating_card`): it has at most
`∑_T ∏_{T'} 2^{card(Hom(T', T ⨿ T))²}` elements, `T`, `T'` in `P`. Each term of the sum is at most
SGA's bound `∏_{T, T'} 2^{card(Hom(T', T ⨿ T))²}`, and SGA's bound itself follows
(`exists_small_isCoseparating_card_prod`): a sum of cardinals `≥ 2` is at most their product
(`sum_le_prod_of_two_le`), and each term is `≥ 2` because `Hom(T, T ⨿ T)` is not empty.
-/

universe w v u

open CategoryTheory Limits Opposite

namespace SGA.SGA4.ExposeI

variable {E : Type u} [Category.{v} E] {P : ObjectProperty E}

/-- **I.7.12**, with the number: under the hypotheses of `exists_small_isCoseparating`, there is a
small cogenerating set `Q` of injective objects with at most `∑_T ∏_{T'} 2^{card(Hom(T', T ⨿ T))²}`
elements. -/
theorem exists_small_isCoseparating_card [ObjectProperty.Small.{w} P] [LocallySmall.{w} E]
    (hP : P.IsSeparating) (hI : ∀ X : E, ∃ (I : E) (i : X ⟶ I), Injective I ∧ Mono i)
    [∀ T : {T // P T}, HasBinaryCoproduct T.1 T.1]
    (hE : ∀ (T : {T // P T}) ⦃X : E⦄ (a : T.1 ⨿ T.1 ⟶ X), ∃ (X' : E) (e : T.1 ⨿ T.1 ⟶ X')
      (i : X' ⟶ X), EffectiveEpi e ∧ Mono i ∧ e ≫ i = a) :
    ∃ Q : ObjectProperty E, ObjectProperty.Small.{w} Q ∧ (∀ I, Q I → Injective I) ∧
      Q.IsCoseparating ∧
      Cardinal.lift.{v} (Cardinal.mk (Subtype Q)) ≤ Cardinal.sum fun T : {T // P T} ↦
        Cardinal.prod fun T' : {T // P T} ↦ 2 ^ (Cardinal.mk (T'.1 ⟶ T.1 ⨿ T.1) ^ 2) := by
  let A := Σ T : {T // P T}, {q : Subobject (op (T.1 ⨿ T.1)) // EffectiveEpi q.arrow.unop}
  have hA : Small.{w} A := by
    have : Small.{w} {T // P T} := inferInstanceAs (Small.{w} (Subtype P))
    have (T : {T // P T}) :
        Small.{w} {q : Subobject (op (T.1 ⨿ T.1)) // EffectiveEpi q.arrow.unop} :=
      small_of_injective (f := fun q : {q : Subobject (op (T.1 ⨿ T.1)) //
        EffectiveEpi q.arrow.unop} => pairsOfQuotient P (T.1 ⨿ T.1) q.1)
        fun q q' h => Subtype.ext (pairsOfQuotient_injOn hP _ q.2 q'.2 h)
    exact inferInstance
  choose J j hJ hj using hI
  let F : A → E := fun a ↦ J (unop (a.2.1 : Eᵒᵖ))
  let Q : ObjectProperty E := .ofObj F
  have hQ : ∀ I, Q I → Injective I := by
    rintro _ ⟨a⟩
    exact hJ _
  refine ⟨Q, inferInstance, hQ, (isCoseparating_iff_of_strictEpi hP hQ hE).2 ?_, ?_⟩
  · intro T X e he hne
    have : Epi e := inferInstance
    let q : Subobject (op (T.1 ⨿ T.1)) := Subobject.mk e.op
    let φ : (q : Eᵒᵖ) ≅ op X := Subobject.underlyingIso e.op
    have hφ : φ.hom ≫ e.op = q.arrow := Subobject.underlyingIso_hom_comp_eq_mk _
    have hφ' : e ≫ φ.hom.unop = q.arrow.unop := congrArg Quiver.Hom.unop hφ
    have hq : EffectiveEpi q.arrow.unop := by
      rw [← hφ', effectiveEpi_iff_effectiveEpiFamily]
      have : EffectiveEpiFamily (fun _ : Unit => T.1 ⨿ T.1) (fun _ => e) :=
        (effectiveEpi_iff_effectiveEpiFamily e).1 he
      have : IsIso φ.hom.unop := inferInstanceAs (IsIso φ.unop.hom)
      exact inferInstanceAs
        (EffectiveEpiFamily (fun _ : Unit => T.1 ⨿ T.1) (fun _ => e ≫ φ.hom.unop))
    let a : A := ⟨T, q, hq⟩
    refine ⟨J (unop (q : Eᵒᵖ)), ⟨a⟩, φ.hom.unop ≫ j _, fun h => hne ?_⟩
    have := hj (unop (q : Eᵒᵖ))
    rw [← cancel_mono (φ.hom.unop ≫ j _)]
    simpa only [Category.assoc] using h
  · -- `Q` is the image of `A`, and `A` is counted by I.7.5
    have hsurj : Function.Surjective (fun a : A ↦ (⟨F a, ⟨a⟩⟩ : Subtype Q)) := by
      rintro ⟨_, ⟨a⟩⟩
      exact ⟨a, rfl⟩
    have h1 := Cardinal.lift_mk_le_lift_mk_of_surjective hsurj
    have h2 : Cardinal.mk A ≤ Cardinal.sum fun T : {T // P T} ↦
        Cardinal.prod fun T' : {T // P T} ↦ 2 ^ (Cardinal.mk (T'.1 ⟶ T.1 ⨿ T.1) ^ 2) := by
      rw [Cardinal.mk_sigma]
      exact Cardinal.sum_le_sum _ _ fun T ↦ mk_strictQuotient_le hP (T.1 ⨿ T.1)
    rw [Cardinal.lift_umax, Cardinal.lift_id'.{u, v} (Cardinal.mk A)] at h1
    exact h1.trans h2

/-- A sum of cardinals `≥ 2` is at most their product: `(i, x)` is sent to `a` changed at `i` to
`x` if `x ≠ a i`; to `a` if `x = a i` and `i = i₀`; to `a` changed at `i₀` and `i` to `b i₀`, `b i`
otherwise, where `a i ≠ b i`. -/
theorem sum_le_prod_of_two_le {ι : Type u} (f : ι → Cardinal.{v}) (h : ∀ i, 2 ≤ f i) :
    Cardinal.sum f ≤ Cardinal.prod f := by
  classical
  rcases isEmpty_or_nonempty ι with hι | ⟨⟨i₀⟩⟩
  · exact ((Cardinal.mk_eq_zero (Σ i, (f i).out)).le).trans zero_le
  have h2 : ∀ i, ∃ x y : (f i).out, x ≠ y := fun i ↦
    Cardinal.two_le_iff.1 (by rw [Cardinal.mk_out]; exact h i)
  choose a b hab using h2
  let σ : (Σ i, (f i).out) → ∀ i, (f i).out := fun p ↦
    if p.2 ≠ a p.1 then Function.update a p.1 p.2
    else if p.1 = i₀ then a
    else Function.update (Function.update a i₀ (b i₀)) p.1 (b p.1)
  have hσ : Function.Injective σ := by
    rintro ⟨i, x⟩ ⟨j, y⟩ e
    have ev := fun k ↦ congrFun e k
    simp only [σ] at ev
    by_cases hx : x = a i <;> by_cases hy : y = a j
    · subst hx hy
      by_cases hi : i = i₀ <;> by_cases hj : j = i₀
      · subst hi hj; rfl
      · have := ev i₀
        simp [hi, hj, Ne.symm hj, hab i₀] at this
      · have := ev i₀
        simp [hi, hj, Ne.symm hi, (hab i₀).symm] at this
      · by_cases hij : i = j
        · subst hij; rfl
        · have := ev i
          simp [hi, hj, hij, (hab i).symm] at this
    · subst hx
      by_cases hi : i = i₀
      · have := ev j
        simp [hi, hy, Ne.symm hy] at this
      · by_cases hj : j = i₀
        · subst hj
          have := ev i
          simp [hi, hy, (hab i).symm] at this
        · have := ev i₀
          simp [hi, hy, Ne.symm hi, Ne.symm hj, (hab i₀).symm] at this
    · subst hy
      by_cases hj : j = i₀
      · have := ev i
        simp [hj, hx] at this
      · by_cases hi : i = i₀
        · subst hi
          have := ev j
          simp [hj, hx, hab j] at this
        · have := ev i₀
          simp [hj, hx, Ne.symm hi, Ne.symm hj, hab i₀] at this
    · by_cases hij : i = j
      · subst hij
        have := ev i
        simp [hx, hy] at this
        subst this; rfl
      · have := ev i
        simp [hx, hy, hij] at this
  exact Cardinal.mk_le_of_injective hσ

/-- A product of non-zero cardinals, one of them `≥ 2`, is `≥ 2`. -/
theorem two_le_prod {ι : Type u} (f : ι → Cardinal.{v}) (hf : ∀ i, f i ≠ 0) (i₀ : ι)
    (h : 2 ≤ f i₀) : 2 ≤ Cardinal.prod f := by
  classical
  obtain ⟨x, y, hxy⟩ := Cardinal.two_le_iff.1 (by rw [Cardinal.mk_out]; exact h :
    2 ≤ Cardinal.mk (f i₀).out)
  have : ∀ i, Nonempty (f i).out := fun i ↦
    Cardinal.mk_ne_zero_iff.1 (by rw [Cardinal.mk_out]; exact hf i)
  let g : ∀ i, (f i).out := fun i ↦ Classical.arbitrary _
  show 2 ≤ Cardinal.mk (∀ i, (f i).out)
  refine Cardinal.two_le_iff.2 ⟨Function.update g i₀ x, Function.update g i₀ y, fun e ↦ hxy ?_⟩
  simpa using congrFun e i₀

/-- **I.7.12**, with SGA's number: under the hypotheses of `exists_small_isCoseparating`, there
is a small cogenerating set `Q` of injective objects with at most
`∏_{T, T'} 2^{card(Hom(T', T ⨿ T))²}` elements. -/
theorem exists_small_isCoseparating_card_prod [ObjectProperty.Small.{w} P] [LocallySmall.{w} E]
    (hP : P.IsSeparating) (hI : ∀ X : E, ∃ (I : E) (i : X ⟶ I), Injective I ∧ Mono i)
    [∀ T : {T // P T}, HasBinaryCoproduct T.1 T.1]
    (hE : ∀ (T : {T // P T}) ⦃X : E⦄ (a : T.1 ⨿ T.1 ⟶ X), ∃ (X' : E) (e : T.1 ⨿ T.1 ⟶ X')
      (i : X' ⟶ X), EffectiveEpi e ∧ Mono i ∧ e ≫ i = a) :
    ∃ Q : ObjectProperty E, ObjectProperty.Small.{w} Q ∧ (∀ I, Q I → Injective I) ∧
      Q.IsCoseparating ∧
      Cardinal.lift.{v} (Cardinal.mk (Subtype Q)) ≤ Cardinal.prod fun T : {T // P T} ↦
        Cardinal.prod fun T' : {T // P T} ↦ 2 ^ (Cardinal.mk (T'.1 ⟶ T.1 ⨿ T.1) ^ 2) := by
  obtain ⟨Q, h1, h2, h3, h4⟩ := exists_small_isCoseparating_card hP hI hE
  refine ⟨Q, h1, h2, h3, h4.trans (sum_le_prod_of_two_le _ fun T ↦ ?_)⟩
  refine two_le_prod _ (fun T' ↦ Cardinal.power_ne_zero _ two_ne_zero) T ?_
  have hc : Cardinal.mk (T.1 ⟶ T.1 ⨿ T.1) ≠ 0 := Cardinal.mk_ne_zero_iff.2 ⟨coprod.inl⟩
  calc (2 : Cardinal) = 2 ^ (1 : Cardinal) := (Cardinal.power_one _).symm
    _ ≤ _ := Cardinal.power_le_power_left two_ne_zero
      (Cardinal.one_le_iff_ne_zero.2 (pow_ne_zero 2 hc))

end SGA.SGA4.ExposeI
