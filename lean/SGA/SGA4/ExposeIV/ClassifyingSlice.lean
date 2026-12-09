/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA4.ExposeVI.ClassifyingTopos
import Mathlib.CategoryTheory.Action.Limits

/-!
# SGA 4, Exposé IV, 5.8 and 8.4.3 for the punctual topos: slices and opens of `B_G`

Let `G` be a group, `H` a subgroup and `X = G / H` the homogeneous space, an object of the
classifying topos `B_G` of `G`-sets.

* `fibreFunctor`: SGA's `c^*`, `X' ↦ X' ×_{G/H} {H}`, the fibre over the base point, with its
  action of `H`. It is faithful and full: a map of fibres extends to `X'` by
  `x ↦ a • φ(a⁻¹ • x)` for any lift `a` of the image of `x` (`extendFun`, `extendFun_eq`).
* `indObj`: SGA's `i_!`, the induced `G`-set `G ×^H Y` over `G / H`; its fibre is `Y`
  (`fibreIndIso`).
* `sliceEquivalence`: **5.8.1**, `(B_G)/(G/H) ≃ B_H`.
* `nonempty_isInitial_or_isIso`, `not_isInitial_of_isTerminal`: **8.4.3**, `B_G` has exactly two
  opens, `∅` and the final object.

* `fibreProdIso`: **5.8.2** on inverse images, `c^* ∘ j_X^* ≅ B_i^*`: the fibre over the base
  point of `X × Z → X` is `Z` with the action restricted to `H` (products of `B_G` are those of the
  underlying sets, `prod_ext`, `exists_prod`).

SGA treats a group in any topos `E`; here `E` is the punctual topos. Not done: the slices of
`Top(X)` (5.7).
-/

universe w

open CategoryTheory Limits

namespace SGA.SGA4.ExposeIV.ClassifyingSlice

open SGA.SGA4.ExposeVI.ClassifyingTopos

variable {G : Type w} [Group G] (H : Subgroup G)

/-- The homogeneous space `G / H`. -/
abbrev quotSpace : Action (Type w) G := Action.ofMulAction G (G ⧸ H)

variable {H}

/-- The fibre over the base point `H` of a `G`-set over `G / H`, a set with an action of `H`. -/
def fibre (X : Over (quotSpace H)) : SubMulAction H X.left.V where
  carrier := {x | X.hom.hom x = (QuotientGroup.mk 1 : G ⧸ H)}
  smul_mem' h x hx := by
    change X.hom.hom ((h : G) • x) = _
    rw [hom_smul]
    rw [show X.hom.hom x = (QuotientGroup.mk 1 : G ⧸ H) from hx]
    change (QuotientGroup.mk ((h : G) * 1) : G ⧸ H) = QuotientGroup.mk 1
    rw [mul_one, QuotientGroup.eq, mul_one]
    exact H.inv_mem h.2

lemma mem_fibre {X : Over (quotSpace H)} {x : X.left.V} :
    x ∈ fibre X ↔ X.hom.hom x = (QuotientGroup.mk 1 : G ⧸ H) := Iff.rfl

lemma hom_inv_smul_mem {X : Over (quotSpace H)} {x : X.left.V} {a : G}
    (ha : X.hom.hom x = (QuotientGroup.mk a : G ⧸ H)) : a⁻¹ • x ∈ fibre X := by
  rw [mem_fibre, hom_smul, ha]
  change (QuotientGroup.mk (a⁻¹ * a) : G ⧸ H) = _
  rw [inv_mul_cancel]

variable (H) in
/-- The fibre functor `(B_G)/(G/H) → B_H`, `X ↦ X ×_{G/H} {H}` (SGA's `c^*`). -/
noncomputable def fibreFunctor : Over (quotSpace H) ⥤ Action (Type w) H where
  obj X := Action.ofMulAction H (fibre X)
  map {X Y} f :=
    { hom := TypeCat.ofHom fun x ↦ ⟨f.left.hom x.1, by
        rw [mem_fibre, ← x.2]
        exact ConcreteCategory.congr_hom (congrArg Action.Hom.hom (Over.w f)) x.1⟩
      comm := fun h ↦ by
        ext x
        exact Subtype.ext (hom_smul f.left (h : G) x.1) }

lemma fibreFunctor_map_apply {X Y : Over (quotSpace H)} (f : X ⟶ Y) (x : fibre X) :
    (((fibreFunctor H).map f).hom x).1 = f.left.hom x.1 := rfl

/-- `x = a • (a⁻¹ • x)` with `a⁻¹ • x` in the fibre: points of `X` are translates of points of the
fibre. -/
lemma exists_out (X : Over (quotSpace H)) (x : X.left.V) :
    X.hom.hom x = (QuotientGroup.mk (X.hom.hom x).out : G ⧸ H) :=
  (QuotientGroup.out_eq' _).symm

instance : (fibreFunctor H).Faithful where
  map_injective {X Y} f₁ f₂ h := by
    refine Over.OverMorphism.ext (Action.Hom.ext ?_)
    ext x
    let a := (X.hom.hom x).out
    have hx := hom_inv_smul_mem (exists_out X x)
    have e := congrArg (fun φ : (fibreFunctor H).obj X ⟶ (fibreFunctor H).obj Y ↦
      (φ.hom ⟨a⁻¹ • x, hx⟩).1) h
    change f₁.left.hom (a⁻¹ • x) = f₂.left.hom (a⁻¹ • x) at e
    change f₁.left.hom x = f₂.left.hom x
    calc f₁.left.hom x = f₁.left.hom (a • (a⁻¹ • x)) := by rw [smul_inv_smul]
      _ = a • f₁.left.hom (a⁻¹ • x) := hom_smul _ _ _
      _ = a • f₂.left.hom (a⁻¹ • x) := by rw [e]
      _ = f₂.left.hom (a • (a⁻¹ • x)) := (hom_smul _ _ _).symm
      _ = f₂.left.hom x := by rw [smul_inv_smul]

/-- The extension of a map of fibres: `x ↦ a • φ(a⁻¹ • x)` for a lift `a` of the image of `x` in
`G / H`. -/
noncomputable def extendFun {X Y : Over (quotSpace H)}
    (φ : (fibreFunctor H).obj X ⟶ (fibreFunctor H).obj Y) (x : X.left.V) : Y.left.V :=
  (X.hom.hom x).out • (φ.hom ⟨(X.hom.hom x).out⁻¹ • x, hom_inv_smul_mem (exists_out X x)⟩).1

lemma extendFun_eq {X Y : Over (quotSpace H)} (φ : (fibreFunctor H).obj X ⟶ (fibreFunctor H).obj Y)
    {x : X.left.V} {a : G} (ha : X.hom.hom x = (QuotientGroup.mk a : G ⧸ H)) :
    extendFun φ x = a • (φ.hom ⟨a⁻¹ • x, hom_inv_smul_mem ha⟩).1 := by
  let b := (X.hom.hom x).out
  have hb : (QuotientGroup.mk b : G ⧸ H) = QuotientGroup.mk a := (exists_out X x).symm.trans ha
  have hmem : b⁻¹ * a ∈ H := QuotientGroup.eq.mp hb
  let h : H := ⟨b⁻¹ * a, hmem⟩
  have e : (⟨b⁻¹ • x, hom_inv_smul_mem (exists_out X x)⟩ : fibre X) =
      h • (⟨a⁻¹ • x, hom_inv_smul_mem ha⟩ : fibre X) := by
    refine Subtype.ext ?_
    change b⁻¹ • x = (b⁻¹ * a) • (a⁻¹ • x)
    rw [smul_smul, mul_assoc, mul_inv_cancel, mul_one]
  have h2 : (φ.hom (h • (⟨a⁻¹ • x, hom_inv_smul_mem ha⟩ : fibre X))).1 =
      (b⁻¹ * a) • (φ.hom ⟨a⁻¹ • x, hom_inv_smul_mem ha⟩).1 :=
    congrArg Subtype.val (hom_smul φ h _)
  change b • (φ.hom ⟨b⁻¹ • x, _⟩).1 = _
  rw [e, h2, smul_smul, mul_inv_cancel_left]

lemma phi_congr {X Y : Over (quotSpace H)} (φ : (fibreFunctor H).obj X ⟶ (fibreFunctor H).obj Y)
    {y z : X.left.V} (hy : y ∈ fibre X) (hz : z ∈ fibre X) (h : y = z) :
    (φ.hom ⟨y, hy⟩).1 = (φ.hom ⟨z, hz⟩).1 := by
  subst h
  rfl

instance : (fibreFunctor H).Full where
  map_surjective {X Y} φ := by
    refine ⟨Over.homMk ⟨TypeCat.ofHom (extendFun φ), fun g ↦ ?_⟩ ?_, ?_⟩
    · ext x
      change extendFun φ (g • x) = g • extendFun φ x
      have ha : X.hom.hom (g • x) = (QuotientGroup.mk (g * (X.hom.hom x).out) : G ⧸ H) := by
        rw [hom_smul]
        conv_lhs => rw [exists_out X x]
        rfl
      rw [extendFun_eq φ ha, extendFun_eq φ (exists_out X x), mul_smul,
        phi_congr φ _ (hom_inv_smul_mem (exists_out X x))
          (by rw [mul_inv_rev, mul_smul, inv_smul_smul])]
    · ext x
      change Y.hom.hom (extendFun φ x) = X.hom.hom x
      have hy' := (φ.hom ⟨(X.hom.hom x).out⁻¹ • x, hom_inv_smul_mem (exists_out X x)⟩).2
      rw [extendFun, hom_smul]
      erw [show Y.hom.hom (φ.hom ⟨(X.hom.hom x).out⁻¹ • x,
        hom_inv_smul_mem (exists_out X x)⟩).1 = (QuotientGroup.mk 1 : G ⧸ H) from hy']
      change (QuotientGroup.mk ((X.hom.hom x).out * 1) : G ⧸ H) = _
      rw [mul_one]
      exact QuotientGroup.out_eq' _
    · ext y
      refine Subtype.ext ?_
      change extendFun φ y.1 = (φ.hom y).1
      rw [extendFun_eq φ (show X.hom.hom y.1 = (QuotientGroup.mk 1 : G ⧸ H) from y.2), one_smul,
        phi_congr φ _ y.2 (by rw [inv_one, one_smul])]
      rfl

section Induced

variable (Y : Action (Type w) H)

/-- `G × Y`, with `H` acting by `h • (g, y) = (g h⁻¹, h • y)`. -/
def IndPair (Y : Action (Type w) H) : Type w := G × Y.V

instance : MulAction H (IndPair Y) where
  smul h q := (q.1 * (h : G)⁻¹, h • q.2)
  one_smul q := by
    change (q.1 * (1 : G)⁻¹, (1 : H) • q.2) = q
    rw [inv_one, mul_one, one_smul]
    rfl
  mul_smul h₁ h₂ q := by
    change (q.1 * ((h₁ : G) * h₂)⁻¹, (h₁ * h₂) • q.2) =
      (q.1 * (h₂ : G)⁻¹ * (h₁ : G)⁻¹, h₁ • h₂ • q.2)
    rw [mul_inv_rev, mul_assoc, mul_smul]

/-- The induced `G`-set `G ×^H Y`. -/
abbrev IndSet := MulAction.orbitRel.Quotient H (IndPair Y)

variable {Y} in
/-- The class of `(g, y)`. -/
abbrev indMk (g : G) (y : Y.V) : IndSet Y := Quotient.mk'' (show IndPair Y from (g, y))

lemma indMk_eq_iff {g g' : G} {y y' : Y.V} :
    indMk g y = indMk g' y' ↔ ∃ h : H, g = g' * (h : G)⁻¹ ∧ y = h • y' := by
  unfold indMk
  rw [Quotient.eq'', MulAction.orbitRel_apply]
  constructor
  · rintro ⟨h, e⟩
    exact ⟨h, (Prod.ext_iff.mp e).1.symm, (Prod.ext_iff.mp e).2.symm⟩
  · rintro ⟨h, e1, e2⟩
    exact ⟨h, Prod.ext e1.symm e2.symm⟩

end Induced

section Induced2

variable (Y : Action (Type w) H)

instance : MulAction G (IndSet Y) where
  smul k := Quotient.map' (fun q : IndPair Y ↦ (show IndPair Y from (k * q.1, q.2)))
    fun a b hab ↦ by
      obtain ⟨h, e⟩ := MulAction.orbitRel_apply.1 hab
      refine MulAction.orbitRel_apply.2 ⟨h, ?_⟩
      have e1 := (Prod.ext_iff.mp e).1
      have e2 := (Prod.ext_iff.mp e).2
      change (k * b.1 * (h : G)⁻¹, h • b.2) = (k * a.1, a.2)
      change b.1 * (h : G)⁻¹ = a.1 at e1
      change h • b.2 = a.2 at e2
      rw [mul_assoc, e1, e2]
  one_smul z := by
    induction z using Quotient.inductionOn' with | h q => ?_
    change Quotient.mk'' (show IndPair Y from (1 * q.1, q.2)) = _
    rw [one_mul]
    rfl
  mul_smul k₁ k₂ z := by
    induction z using Quotient.inductionOn' with | h q => ?_
    change Quotient.mk'' (show IndPair Y from (k₁ * k₂ * q.1, q.2)) =
      Quotient.mk'' (show IndPair Y from (k₁ * (k₂ * q.1), q.2))
    rw [mul_assoc]

lemma smul_indMk (k g : G) (y : Y.V) : k • indMk g y = indMk (k * g) y := rfl

/-- The projection `G ×^H Y → G / H`. -/
def indProj (z : IndSet Y) : G ⧸ H :=
  Quotient.liftOn' z (fun q : IndPair Y ↦ (QuotientGroup.mk q.1 : G ⧸ H)) fun a b hab ↦ by
    obtain ⟨h, e⟩ := MulAction.orbitRel_apply.1 hab
    have e1 := (Prod.ext_iff.mp e).1
    change b.1 * (h : G)⁻¹ = a.1 at e1
    change (QuotientGroup.mk a.1 : G ⧸ H) = QuotientGroup.mk b.1
    rw [← e1, QuotientGroup.eq, mul_inv_rev, inv_inv, mul_assoc, inv_mul_cancel, mul_one]
    exact h.2

lemma indProj_indMk (g : G) (y : Y.V) : indProj Y (indMk g y) = QuotientGroup.mk g := rfl

/-- The induced `G`-set, as an object of `B_G` over `G / H` (SGA's `i_!`). -/
noncomputable def indObj : Over (quotSpace H) :=
  Over.mk (Y := Action.ofMulAction G (IndSet Y))
    { hom := TypeCat.ofHom (indProj Y)
      comm := fun k ↦ by
        ext z
        induction z using Quotient.inductionOn' with | h q => ?_
        rfl }

/-- `y ↦ (1, y)`: the fibre of `G ×^H Y` over the base point is `Y`. -/
def toFibre (y : Y.V) : fibre (indObj Y) := ⟨indMk 1 y, rfl⟩

lemma toFibre_bijective : Function.Bijective (toFibre Y) := by
  constructor
  · intro y y' h
    obtain ⟨h, e1, e2⟩ := (indMk_eq_iff Y).1 (congrArg Subtype.val h)
    have : h = 1 := by
      ext
      have := e1
      simpa [eq_comm] using this
    rw [e2, this, one_smul]
  · rintro ⟨z, hz⟩
    induction z using Quotient.inductionOn' with | h q => ?_
    have hq : q.1 ∈ H := by
      have : (QuotientGroup.mk q.1 : G ⧸ H) = QuotientGroup.mk 1 := hz
      rw [QuotientGroup.eq, mul_one] at this
      simpa using this
    refine ⟨(⟨q.1, hq⟩ : H) • q.2, Subtype.ext ?_⟩
    change indMk 1 _ = indMk q.1 q.2
    refine (indMk_eq_iff Y).2 ⟨⟨q.1, hq⟩, ?_, rfl⟩
    simp

end Induced2

section Equivalence

/-- The fibre of `G ×^H Y` over the base point is `Y`, as a set with an action of `H`. -/
noncomputable def fibreIndIso (Y : Action (Type w) H) : Y ≅ (fibreFunctor H).obj (indObj Y) :=
  Action.mkIso (Equiv.ofBijective (toFibre Y) (toFibre_bijective Y)).toIso fun h ↦ by
    ext y
    change toFibre Y (h • y) = h • toFibre Y y
    refine Subtype.ext ?_
    change indMk 1 (h • y) = (h : G) • indMk 1 y
    rw [smul_indMk, mul_one]
    exact (indMk_eq_iff Y).2 ⟨h, by simp, rfl⟩

instance : (fibreFunctor H).EssSurj := ⟨fun Y ↦ ⟨indObj Y, ⟨(fibreIndIso Y).symm⟩⟩⟩

instance : (fibreFunctor H).IsEquivalence where

variable (H) in
/-- **IV 5.8**, for the punctual topos: for a subgroup `H` of a group `G`, the induced topos
`(B_G)/(G/H)` is equivalent to `B_H`, by `X ↦ X ×_{G/H} {H}` (SGA's `c^*`), with quasi-inverse
`Y ↦ G ×^H Y` (SGA's `i_!`). -/
noncomputable def sliceEquivalence : Over (quotSpace H) ≌ Action (Type w) H :=
  (fibreFunctor H).asEquivalence

end Equivalence

section Opens

variable {G : Type w} [Group G]

/-- An empty `G`-set is an initial object of `B_G`. -/
def isInitialOfIsEmpty {U : Action (Type w) G} (hU : IsEmpty U.V) : IsInitial U :=
  IsInitial.ofUniqueHom
    (fun Z ↦ ⟨TypeCat.ofHom fun x ↦ (hU.false x).elim, fun _ ↦ by ext x; exact (hU.false x).elim⟩)
    fun Z f ↦ by ext x; exact (hU.false x).elim

/-- **IV 8.4.3**, for the punctual topos: `B_G` has exactly two opens, `∅` and the final object. A
subobject `U ↪ e` of the final object is initial (empty) or all of `e`. -/
theorem nonempty_isInitial_or_isIso {T U : Action (Type w) G} (hT : IsTerminal T) (m : U ⟶ T)
    [Mono m] : Nonempty (IsInitial U) ∨ IsIso m := by
  rcases isEmpty_or_nonempty U.V with hU | hU
  · exact Or.inl ⟨isInitialOfIsEmpty hU⟩
  · obtain ⟨u⟩ := hU
    right
    have := subsingleton_of_isTerminal hT
    have hm : Mono m.hom := (Action.forget (Type w) G).map_mono m
    have hinj : Function.Injective m.hom := (mono_iff_injective _).1 hm
    have hsurj : Function.Surjective m.hom := fun t ↦ ⟨u, Subsingleton.elim _ _⟩
    have : IsIso m.hom := (isIso_iff_bijective _).2 ⟨hinj, hsurj⟩
    exact Action.isIso_of_hom_isIso m

/-- The final object of `B_G` is not initial: the two opens are distinct. -/
theorem not_isInitial_of_isTerminal {T : Action (Type w) G} (hT : IsTerminal T) :
    IsEmpty (IsInitial T) := by
  refine ⟨fun hI ↦ ?_⟩
  let t : T.V := (hT.from (Action.ofMulAction G G)).hom (1 : G)
  let Ω : Action (Type w) G := Action.trivial G (ULift.{w} Bool)
  let f₁ : T ⟶ Ω := { hom := TypeCat.ofHom fun _ ↦ ULift.up true, comm := fun _ ↦ rfl }
  let f₂ : T ⟶ Ω := { hom := TypeCat.ofHom fun _ ↦ ULift.up false, comm := fun _ ↦ rfl }
  have h := hI.hom_ext f₁ f₂
  have := congrArg ULift.down (ConcreteCategory.congr_hom (congrArg Action.Hom.hom h) t)
  change true = false at this
  exact Bool.true_eq_false.mp this

end Opens

section Prod

variable (A B : Action (Type w) G)

/-- The product `A ⨯ B` in `B_G` is the product of the underlying sets. -/
noncomputable def prodIsLimit :
    IsLimit (BinaryFan.mk ((prod.fst : A ⨯ B ⟶ A).hom) ((prod.snd : A ⨯ B ⟶ B).hom)) :=
  isLimitMapConeBinaryFanEquiv (Action.forget (Type w) G) _ _
    (isLimitOfPreserves (Action.forget (Type w) G) (prodIsProd A B))

variable {A B}

lemma prod_ext {p q : (A ⨯ B).V} (h1 : (prod.fst : A ⨯ B ⟶ A).hom p = (prod.fst : A ⨯ B ⟶ A).hom q)
    (h2 : (prod.snd : A ⨯ B ⟶ B).hom p = (prod.snd : A ⨯ B ⟶ B).hom q) : p = q := by
  have := BinaryFan.IsLimit.hom_ext (prodIsLimit A B)
    (f := TypeCat.ofHom fun _ : PUnit.{w + 1} ↦ p) (g := TypeCat.ofHom fun _ ↦ q)
    (by ext; exact h1) (by ext; exact h2)
  exact ConcreteCategory.congr_hom this PUnit.unit

lemma exists_prod (a : A.V) (b : B.V) : ∃ p : (A ⨯ B).V,
    (prod.fst : A ⨯ B ⟶ A).hom p = a ∧ (prod.snd : A ⨯ B ⟶ B).hom p = b := by
  let c : BinaryFan A.V B.V := BinaryFan.mk (P := PUnit.{w + 1})
    (TypeCat.ofHom fun _ ↦ a) (TypeCat.ofHom fun _ ↦ b)
  let l := (prodIsLimit A B).lift c
  refine ⟨l PUnit.unit, ?_, ?_⟩
  · exact ConcreteCategory.congr_hom ((prodIsLimit A B).fac c ⟨WalkingPair.left⟩) PUnit.unit
  · exact ConcreteCategory.congr_hom ((prodIsLimit A B).fac c ⟨WalkingPair.right⟩) PUnit.unit

end Prod

section Compatibility

variable {H : Subgroup G} (Z : Action (Type w) G)

/-- `j_X^*(Z) = X × Z → X` for `X = G / H`. -/
noncomputable abbrev jObj : Over (quotSpace H) := Over.mk (prod.fst : quotSpace H ⨯ Z ⟶ quotSpace H)

/-- The second projection, on the fibre of `X × Z → X` over the base point. -/
noncomputable def fibreSnd (w : fibre (jObj (H := H) Z)) : Z.V :=
  (prod.snd : quotSpace H ⨯ Z ⟶ Z).hom w.1

lemma fibreSnd_bijective : Function.Bijective (fibreSnd (H := H) Z) := by
  constructor
  · intro w w' h
    exact Subtype.ext (prod_ext (w.2.trans w'.2.symm) h)
  · intro z
    obtain ⟨p, hp1, hp2⟩ := exists_prod (A := quotSpace H) (B := Z)
      (QuotientGroup.mk 1 : G ⧸ H) z
    exact ⟨⟨p, hp1⟩, hp2⟩

/-- **IV 5.8.2**, on inverse images, for the punctual topos: `c^* ∘ j_X^* ≅ B_i^*`. The fibre over
the base point of `X × Z → X` is `Z`, with the action of `H` restricted from `G`. -/
noncomputable def fibreProdIso :
    (fibreFunctor H).obj (jObj Z) ≅ (Action.res (Type w) H.subtype).obj Z :=
  Action.mkIso (Equiv.ofBijective _ (fibreSnd_bijective Z)).toIso fun h ↦ by
    ext w
    change fibreSnd Z (h • w) = (h : G) • fibreSnd Z w
    exact hom_smul _ (h : G) w.1

end Compatibility

end SGA.SGA4.ExposeIV.ClassifyingSlice
