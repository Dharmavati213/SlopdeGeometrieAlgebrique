/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import Mathlib.Algebra.MonoidAlgebra.MapDomain
import Mathlib.AlgebraicGeometry.AffineScheme
import Mathlib.RingTheory.Localization.Away.Basic
import SGA.Foundations.GroupScheme.LocallyConstantUnits

/-!
# The characters of a diagonalizable group

Let `S` be a scheme and `M` a commutative group. Every homomorphism `D_S(M) ⟶ 𝔾_{m,S}` is defined by
a unique locally constant map `S → M` (`constantPairing_left_bijective`). So the pairing of `M_S`
and `D_S(M)` is perfect, and both groups are reflexive.

The proof does not suppose that `S` is affine. On an affine open subset `Spec R`, a character is an
invertible element `g = ∑ gₘ m` of `R[M]` such that `Δ(g) = g ⊗ g`. This means that the `gₘ` are
orthogonal idempotents with sum `1`.

## References

* SGA 3, Exposé VIII, 1.2–1.4.
-/

universe u

open CategoryTheory Limits Opposite TopologicalSpace

namespace MonoidAlgebra

variable {R M : Type*} [CommRing R] [CommGroup M]

lemma coeff_mapDomain_inl_mul_mapDomain_inr (g h : MonoidAlgebra R M) (m n : M) :
    (mapDomainRingHom R (MonoidHom.inl M M) g * mapDomainRingHom R (MonoidHom.inr M M) h).coeff
      (m, n) = g.coeff m * h.coeff n := by
  induction g using MonoidAlgebra.induction_linear with
  | zero => simp
  | add a b ha hb => rw [map_add, add_mul, coeff_add, Finsupp.add_apply, ha, hb, coeff_add,
      Finsupp.add_apply, add_mul]
  | single a r =>
    induction h using MonoidAlgebra.induction_linear with
    | zero => simp
    | add b c hb hc => rw [map_add, mul_add, coeff_add, Finsupp.add_apply, hb, hc, coeff_add,
        Finsupp.add_apply, mul_add]
    | single b s =>
      classical
      simp only [mapDomainRingHom_apply, mapDomain_single, MonoidHom.inl_apply,
        MonoidHom.inr_apply, single_mul_single, Prod.mk_mul_mk, mul_one, one_mul, coeff_single,
        Finsupp.single_apply, Prod.mk.injEq]
      by_cases ha : a = m <;> by_cases hb : b = n <;> simp [ha, hb]

lemma coeff_mapDomain_diag [DecidableEq M] (g : MonoidAlgebra R M) (m n : M) :
    (mapDomainRingHom R ((MonoidHom.id M).prod (MonoidHom.id M)) g).coeff (m, n) =
      if m = n then g.coeff m else 0 := by
  induction g using MonoidAlgebra.induction_linear with
  | zero => simp
  | add a b ha hb =>
    rw [map_add, coeff_add, Finsupp.add_apply, ha, hb, coeff_add, Finsupp.add_apply]
    split_ifs <;> simp
  | single a r =>
    simp only [mapDomainRingHom_apply, mapDomain_single, MonoidHom.prod_apply, MonoidHom.id_apply,
      coeff_single, Finsupp.single_apply, Prod.mk.injEq]
    by_cases h : m = n
    · subst h
      simp
    · simp only [h, ite_false, ite_eq_right_iff, and_imp]
      rintro rfl rfl
      exact absurd rfl h

/-- If a homomorphism kills all the terms of `a` except that of index `m`, then it has the same
value on `a` and on that term. -/
lemma map_eq_map_single {B : Type*} [CommRing B] (F : MonoidAlgebra R M →+* B)
    (a : MonoidAlgebra R M) (m : M) (h : ∀ n, n ≠ m → F (single n (a.coeff n)) = 0) :
    F a = F (single m (a.coeff m)) := by
  have hsum : a = a.coeff.sum fun n r ↦ single n r := by
    ext n
    simp
  conv_lhs => rw [hsum, map_finsuppSum, Finsupp.sum]
  refine Finset.sum_eq_single m (fun n _ hn ↦ h n hn) fun hm ↦ ?_
  rw [Finsupp.notMem_support_iff.mp hm, single_zero, map_zero]

end MonoidAlgebra

namespace AlgebraicGeometry

variable {S : Scheme.{u}} {M : Type u} [CommGroup M] {T : Over S}
  (u : dualSubgroup (characterFunctor S M) (unitsFunctor S) (op T))

/-- The value of a character `u` of `D_T(M)` on a point `χ` of `D_T(M)` over a `T`-scheme `Y`. -/
noncomputable def charValue {Y : Over S} (h : Y ⟶ T) (χ : M →* Γ(Y.left, ⊤)ˣ) : Γ(Y.left, ⊤)ˣ :=
  u.1 (op Y) h.op χ

lemma charValue_mul {Y : Over S} (h : Y ⟶ T) (χ χ' : M →* Γ(Y.left, ⊤)ˣ) :
    charValue u h (χ * χ') = charValue u h χ * charValue u h χ' := map_mul (u.1 (op Y) h.op) χ χ'

lemma charValue_one {Y : Over S} (h : Y ⟶ T) :
    charValue u h (1 : M →* Γ(Y.left, ⊤)ˣ) = 1 := map_one (u.1 (op Y) h.op)

lemma charValue_comp {Y Y' : Over S} (h : Y ⟶ T) (q : Y' ⟶ Y) (χ : M →* Γ(Y.left, ⊤)ˣ) :
    charValue u (q ≫ h) (Scheme.pullbackCharacter q.left χ) =
      Units.map (q.left.appTop.hom : Γ(Y.left, ⊤) →* Γ(Y'.left, ⊤)) (charValue u h χ) :=
  (dualSubgroup.map_apply u h.op q.op χ).symm

section Affine

variable {R : Type u} [CommRing R] (j : Spec (.of R) ⟶ T.left)

/-- A scheme over `Spec R`, as a scheme over `S`. -/
noncomputable abbrev overOfSpec {Y : Scheme.{u}} (k : Y ⟶ Spec (.of R)) : Over S :=
  Over.mk (k ≫ j ≫ T.hom)

/-- The map to `T` of a scheme over `Spec R`. -/
noncomputable abbrev overOfSpecHom {Y : Scheme.{u}} (k : Y ⟶ Spec (.of R)) : overOfSpec j k ⟶ T :=
  Over.homMk (k ≫ j) (Category.assoc _ _ _)

/-- The universal point of the diagonalizable group over `Spec R`. -/
noncomputable def univCharacter (R M : Type u) [CommRing R] [CommGroup M] :
    M →* Γ(Spec (.of (MonoidAlgebra R M)), ⊤)ˣ :=
  MonoidHom.toHomUnits
    (((Scheme.ΓSpecIso (.of (MonoidAlgebra R M))).inv.hom : MonoidAlgebra R M →* _).comp
      (MonoidAlgebra.of R M))

/-- The structure morphism of `Spec R[M]`. -/
noncomputable abbrev specMonoidAlgebraHom (R M : Type u) [CommRing R] [CommGroup M] :
    Spec (.of (MonoidAlgebra R M)) ⟶ Spec (.of R) :=
  Spec.map (CommRingCat.ofHom (algebraMap R (MonoidAlgebra R M)))

/-- The element of `R[M]` defined by a character. -/
noncomputable def charElement : MonoidAlgebra R M :=
  (Scheme.ΓSpecIso (.of (MonoidAlgebra R M))).hom.hom
    (charValue u (overOfSpecHom j (specMonoidAlgebraHom R M)) (univCharacter R M)).1

/-- The value of a character on any point over `Spec R` is given by its element of `R[M]`. -/
lemma charValue_eq {Y : Scheme.{u}} (k : Y ⟶ Spec (.of R)) (χ : M →* Γ(Y, ⊤)ˣ) :
    (charValue u (overOfSpecHom j k) χ).1 =
      ringHomOfCharacter (Over.mk k) χ (charElement u j) := by
  let q : Y ⟶ Spec (.of (MonoidAlgebra R M)) := specHomOfCharacter (Over.mk k) χ
  have hq : q ≫ specMonoidAlgebraHom R M = k := specHomOfCharacter_comp (T := Over.mk k) χ
  have hqr : q.toRingHom = ringHomOfCharacter (Over.mk k) χ :=
    toRingHom_specHomOfCharacter (T := Over.mk k) χ
  let q' : overOfSpec j k ⟶ overOfSpec j (specMonoidAlgebraHom R M) := Over.homMk q (by
    change q ≫ specMonoidAlgebraHom R M ≫ j ≫ T.hom = k ≫ j ≫ T.hom
    rw [← Category.assoc, hq])
  have hq' : q' ≫ overOfSpecHom j (specMonoidAlgebraHom R M) = overOfSpecHom j k := by
    ext1
    change q ≫ specMonoidAlgebraHom R M ≫ j = k ≫ j
    rw [← Category.assoc, hq]
  have hr (a : MonoidAlgebra R M) : q.appTop.hom
      ((Scheme.ΓSpecIso (.of (MonoidAlgebra R M))).inv.hom a) =
        ringHomOfCharacter (Over.mk k) χ a := by
    rw [← hqr]
    rfl
  have hχ : Scheme.pullbackCharacter q (univCharacter R M) = χ := by
    ext m
    refine (hr (MonoidAlgebra.single m 1)).trans ?_
    rw [ringHomOfCharacter_single, map_one, one_mul]
  have e := charValue_comp u (overOfSpecHom j (specMonoidAlgebraHom R M)) q' (univCharacter R M)
  rw [hq'] at e
  have e' : (charValue u (overOfSpecHom j k) χ).1 = q.appTop.hom
      (charValue u (overOfSpecHom j (specMonoidAlgebraHom R M)) (univCharacter R M)).1 :=
    (congrArg (fun c ↦ (charValue u (overOfSpecHom j k) c).1) hχ.symm).trans
      (congrArg Units.val e)
  rw [e', charElement, ← hr]
  exact congrArg q.appTop.hom
    (congr(($((Scheme.ΓSpecIso (.of (MonoidAlgebra R M))).hom_inv_id)).hom
      (charValue u (overOfSpecHom j (specMonoidAlgebraHom R M)) (univCharacter R M)).1)).symm

/-- The character of `M` with values in an algebra, as a character with values in the functions on
its spectrum. -/
noncomputable def specCharacter {B : Type u} [CommRing B] (χ : M →* B) :
    M →* Γ(Spec (.of B), ⊤)ˣ :=
  MonoidHom.toHomUnits (((Scheme.ΓSpecIso (.of B)).inv.hom : B →* _).comp χ)

lemma specCharacter_mul {B : Type u} [CommRing B] (χ χ' : M →* B) :
    specCharacter (χ * χ') = specCharacter χ * specCharacter χ' := by
  ext m
  exact map_mul (Scheme.ΓSpecIso (.of B)).inv.hom (χ m) (χ' m)

lemma ringHomOfCharacter_specCharacter {B : Type u} [CommRing B] (φ : R →+* B) (χ : M →* B)
    (a : MonoidAlgebra R M) :
    (Scheme.ΓSpecIso (.of B)).hom.hom (ringHomOfCharacter
      (Over.mk (Spec.map (CommRingCat.ofHom φ))) (specCharacter χ) a) =
        MonoidAlgebra.liftNCRingHom φ χ (fun _ _ ↦ Commute.all _ _) a := by
  have hk : (Spec.map (CommRingCat.ofHom φ)).toRingHom =
      (Scheme.ΓSpecIso (.of B)).inv.hom.comp φ := by
    rw [Scheme.Hom.toRingHom, ← Scheme.ΓSpecIso_inv_naturality]
    rfl
  have hid (b : B) : (Scheme.ΓSpecIso (.of B)).hom.hom
      ((Scheme.ΓSpecIso (.of B)).inv.hom b) = b :=
    congr(($((Scheme.ΓSpecIso (.of B)).inv_hom_id)).hom b)
  induction a using MonoidAlgebra.induction_linear with
  | zero => simp
  | add a b ha hb => rw [map_add, map_add, map_add, ha, hb]
  | single m r =>
    rw [ringHomOfCharacter_single, map_mul, MonoidAlgebra.liftNCRingHom_single]
    congr 1
    · change (Scheme.ΓSpecIso (.of B)).hom.hom ((Spec.map (CommRingCat.ofHom φ)).toRingHom r) = φ r
      rw [hk]
      exact hid (φ r)
    · exact hid (χ m)

/-- The value of a character on a point with values in an `R`-algebra. -/
lemma charValue_spec {B : Type u} [CommRing B] (φ : R →+* B) (χ : M →* B) :
    (Scheme.ΓSpecIso (.of B)).hom.hom (charValue u
      (overOfSpecHom j (Spec.map (CommRingCat.ofHom φ))) (specCharacter χ)).1 =
        MonoidAlgebra.liftNCRingHom φ χ (fun _ _ ↦ Commute.all _ _) (charElement u j) := by
  rw [charValue_eq, ringHomOfCharacter_specCharacter]

/-- The coefficients of the element defined by a character are orthogonal idempotents. -/
lemma charElement_coeff_mul [DecidableEq M] (m n : M) :
    (charElement u j).coeff m * (charElement u j).coeff n =
      if m = n then (charElement u j).coeff m else 0 := by
  let φ : R →+* MonoidAlgebra R (M × M) := algebraMap R _
  let χ (f : M →* M × M) : M →* MonoidAlgebra R (M × M) := (MonoidAlgebra.of R (M × M)).comp f
  have key (f : M →* M × M) (a : MonoidAlgebra R M) :
      MonoidAlgebra.liftNCRingHom φ (χ f) (fun _ _ ↦ Commute.all _ _) a =
        MonoidAlgebra.mapDomainRingHom R f a := by
    induction a using MonoidAlgebra.induction_linear with
    | zero => simp
    | add a b ha hb => rw [map_add, map_add, ha, hb]
    | single m r =>
      rw [MonoidAlgebra.liftNCRingHom_single]
      simp [φ, χ, MonoidAlgebra.single_mul_single]
  have hmul : χ ((MonoidHom.id M).prod (MonoidHom.id M)) =
      χ (MonoidHom.inl M M) * χ (MonoidHom.inr M M) := by
    ext1 m
    simp [χ, MonoidAlgebra.single_mul_single]
  have h := charValue_mul u (overOfSpecHom j (Spec.map (CommRingCat.ofHom φ)))
    (specCharacter (χ (MonoidHom.inl M M))) (specCharacter (χ (MonoidHom.inr M M)))
  rw [← specCharacter_mul, ← hmul] at h
  have h' := congrArg (fun a : Γ(Spec (.of (MonoidAlgebra R (M × M))), ⊤)ˣ ↦
    (Scheme.ΓSpecIso (.of (MonoidAlgebra R (M × M)))).hom.hom a.1) h
  dsimp only at h'
  rw [Units.val_mul, map_mul, charValue_spec, charValue_spec, charValue_spec, key, key, key] at h'
  have h'' := congrArg (fun a : MonoidAlgebra R (M × M) ↦ a.coeff (m, n)) h'
  dsimp only at h''
  rw [MonoidAlgebra.coeff_mapDomain_diag,
    MonoidAlgebra.coeff_mapDomain_inl_mul_mapDomain_inr] at h''
  exact h''.symm

/-- The sum of the coefficients of the element defined by a character is `1`. -/
lemma charElement_sum : (charElement u j).coeff.sum (fun _ r ↦ r) = 1 := by
  have h := charValue_spec u j (RingHom.id R) (1 : M →* R)
  have h₁ : specCharacter (1 : M →* R) = 1 := by
    ext m
    exact map_one (Scheme.ΓSpecIso (.of R)).inv.hom
  rw [h₁, charValue_one, Units.val_one, map_one] at h
  rw [h]
  simp [MonoidAlgebra.liftNCRingHom, MonoidAlgebra.liftNC, Finsupp.liftAddHom]

end Affine

section Local

/-- If one coefficient of the element of a character is invertible, the character is the evaluation
at the corresponding element of `M`. -/
lemma charValue_eq_of_isUnit {R : Type u} [CommRing R] (j : Spec (.of R) ⟶ T.left)
    {R' : Type u} [CommRing R'] [Algebra R R'] {m : M}
    (hm : IsUnit (algebraMap R R' ((charElement u j).coeff m))) {Y : Scheme.{u}}
    (k : Y ⟶ Spec (.of R')) (χ : M →* Γ(Y, ⊤)ˣ) :
    charValue u (overOfSpecHom j (k ≫ Spec.map (CommRingCat.ofHom (algebraMap R R')))) χ = χ m := by
  classical
  have hmul (n n' : M) := charElement_coeff_mul u j n n'
  have h₁ : algebraMap R R' ((charElement u j).coeff m) = 1 := by
    refine hm.mul_left_cancel ?_
    rw [← map_mul, hmul, ite_eq_left rfl, mul_one]
  have h₂ (n : M) (hn : n ≠ m) : algebraMap R R' ((charElement u j).coeff n) = 0 := by
    refine hm.mul_left_cancel ?_
    rw [← map_mul, hmul, ite_eq_right hn.symm, map_zero, mul_zero]
  have hk (r : R) : (k ≫ Spec.map (CommRingCat.ofHom (algebraMap R R'))).toRingHom r =
      k.toRingHom (algebraMap R R' r) :=
    DFunLike.congr_fun (Scheme.Hom.toRingHom_comp_specMap (A := .of R') (B := .of R) k
      (CommRingCat.ofHom (algebraMap R R'))) r
  have key : ringHomOfCharacter (Over.mk (k ≫ Spec.map (CommRingCat.ofHom (algebraMap R R')))) χ
      (charElement u j) = (χ m : Γ(Y, ⊤)) := by
    have hterm (n : M) (r : R) : ringHomOfCharacter
        (Over.mk (k ≫ Spec.map (CommRingCat.ofHom (algebraMap R R')))) χ
          (MonoidAlgebra.single n r) = k.toRingHom (algebraMap R R' r) * (χ n : Γ(Y, ⊤)) := by
      rw [ringHomOfCharacter_single, ← hk]
      rfl
    generalize ringHomOfCharacter
      (Over.mk (k ≫ Spec.map (CommRingCat.ofHom (algebraMap R R')))) χ = F at hterm ⊢
    rw [MonoidAlgebra.map_eq_map_single F (charElement u j) m fun n hn ↦ by
      rw [hterm, h₂ n hn, map_zero, zero_mul], hterm, h₁, map_one, one_mul]
  exact Units.ext ((charValue_eq u j _ χ).trans key)

/-- In a neighbourhood of every point of `T`, a character of `D_T(M)` is the evaluation at some
element of `M`. -/
lemma exists_opens_charValue_eq (x : T.left) : ∃ (V : T.left.Opens) (m : M), x ∈ V ∧
    ∀ (Y : Over S) (h : Y ⟶ T), (∀ y : Y.left, h.left y ∈ V) →
      ∀ χ : M →* Γ(Y.left, ⊤)ˣ, charValue u h χ = χ m := by
  obtain ⟨W, hW, hxW, -⟩ := exists_isAffineOpen_mem_and_subset (Opens.mem_top x)
  let j : Spec (.of Γ(T.left, W)) ⟶ T.left := hW.fromSpec
  have hxj : x ∈ Set.range j := by
    rw [show Set.range j = (W : Set T.left) from hW.range_fromSpec]
    exact hxW
  obtain ⟨y, hy⟩ := hxj
  let p : PrimeSpectrum Γ(T.left, W) := y
  -- some coefficient does not vanish at the point
  obtain ⟨m, hm⟩ : ∃ m, (charElement u j).coeff m ∉ p.asIdeal := by
    by_contra hcon
    push Not at hcon
    refine p.2.ne_top ((Ideal.eq_top_iff_one _).mpr ?_)
    rw [← charElement_sum u j]
    exact sum_mem fun m _ ↦ hcon m
  let R' := Localization.Away ((charElement u j).coeff m)
  let i : Spec (.of R') ⟶ Spec (.of Γ(T.left, W)) :=
    Spec.map (CommRingCat.ofHom (algebraMap Γ(T.left, W) R'))
  have hi : IsOpenImmersion i := inferInstance
  have hj : IsOpenImmersion j := inferInstanceAs (IsOpenImmersion hW.fromSpec)
  have hij : IsOpenImmersion (i ≫ j) := inferInstance
  have hpi : y ∈ Set.range i := by
    have e : Set.range i = (PrimeSpectrum.basicOpen ((charElement u j).coeff m) :
        Set (PrimeSpectrum Γ(T.left, W))) :=
      PrimeSpectrum.localization_away_comap_range R' _
    rw [e]
    exact hm
  obtain ⟨z, hz⟩ := hpi
  refine ⟨(i ≫ j).opensRange, m, ⟨z, ?_⟩, fun Y h hY χ ↦ ?_⟩
  · rw [Scheme.Hom.comp_apply, hz, hy]
  · let k : Y.left ⟶ Spec (.of R') := IsOpenImmersion.lift (i ≫ j) h.left (by
      rintro _ ⟨y, rfl⟩
      exact hY y)
    have hk : (k ≫ i) ≫ j = h.left := by
      rw [Category.assoc]
      exact IsOpenImmersion.lift_fac _ _ _
    have key := charValue_eq_of_isUnit u j (R' := R') (m := m)
      (IsLocalization.Away.algebraMap_isUnit _) k χ
    let q : Y ⟶ overOfSpec j (k ≫ i) := Over.homMk (𝟙 Y.left) (by
      change 𝟙 _ ≫ (k ≫ i) ≫ j ≫ T.hom = Y.hom
      rw [Category.id_comp, ← Category.assoc, hk, Over.w])
    have hq : q ≫ overOfSpecHom j (k ≫ i) = h := by
      ext1
      change 𝟙 _ ≫ (k ≫ i) ≫ j = h.left
      rw [Category.id_comp, hk]
    have e := charValue_comp u (overOfSpecHom j (k ≫ i)) q χ
    rw [hq] at e
    have hχ : Scheme.pullbackCharacter q.left χ = χ := by
      ext m
      change (Scheme.Hom.appTop (𝟙 Y.left)).hom (χ m : Γ(Y.left, ⊤)) = χ m
      simp
    have e' : charValue u h χ = Units.map (q.left.appTop.hom : _ →* Γ(Y.left, ⊤))
        (charValue u (overOfSpecHom j (k ≫ i)) χ) :=
      (congrArg (charValue u h) hχ.symm).trans e
    rw [e']
    refine (congrArg (Units.map (q.left.appTop.hom : _ →* Γ(Y.left, ⊤))) key).trans ?_
    ext
    change (Scheme.Hom.appTop (𝟙 Y.left)).hom (χ m : Γ(Y.left, ⊤)) = χ m
    simp

end Local

section Bijective

/-- Two elements of `M` which define the same character near a point of `T` are equal. -/
lemma eq_of_charValue_eq {x : T.left} {V V' : T.left.Opens} {m m' : M} (hx : x ∈ V) (hx' : x ∈ V')
    (h : ∀ (Y : Over S) (h : Y ⟶ T), (∀ y : Y.left, h.left y ∈ V) →
      ∀ χ : M →* Γ(Y.left, ⊤)ˣ, charValue u h χ = χ m)
    (h' : ∀ (Y : Over S) (h : Y ⟶ T), (∀ y : Y.left, h.left y ∈ V') →
      ∀ χ : M →* Γ(Y.left, ⊤)ˣ, charValue u h χ = χ m') : m = m' := by
  let κ := T.left.residueField x
  let B := MonoidAlgebra κ M
  let k : Spec (.of B) ⟶ T.left :=
    Spec.map (CommRingCat.ofHom (algebraMap κ B)) ≫ T.left.fromSpecResidueField x
  have hk (y : Spec (.of B)) : k y = x := by
    rw [Scheme.Hom.comp_apply]
    exact T.left.fromSpecResidueField_apply x _
  let Y : Over S := Over.mk (k ≫ T.hom)
  let i : Y ⟶ T := Over.homMk k
  have e := (h Y i (fun y ↦ by rw [show i.left y = x from hk y]; exact hx)
    (specCharacter (MonoidAlgebra.of κ M))).symm.trans
      (h' Y i (fun y ↦ by rw [show i.left y = x from hk y]; exact hx')
        (specCharacter (MonoidAlgebra.of κ M)))
  have e' := congrArg (fun a : Γ(Spec (.of B), ⊤)ˣ ↦
    (Scheme.ΓSpecIso (.of B)).hom.hom a.1) e
  have hid (b : B) : (Scheme.ΓSpecIso (.of B)).hom.hom
      ((Scheme.ΓSpecIso (.of B)).inv.hom b) = b :=
    congr(($((Scheme.ΓSpecIso (.of B)).inv_hom_id)).hom b)
  have e'' : MonoidAlgebra.of κ M m = MonoidAlgebra.of κ M m' :=
    (hid _).symm.trans (e'.trans (hid _))
  exact MonoidAlgebra.of_injective e''

/-- The element of `M` attached by a character of `D_T(M)` to a point of `T`. -/
noncomputable def charIndex (x : T.left) : M := (exists_opens_charValue_eq u x).choose_spec.choose

lemma exists_opens_charIndex (x : T.left) : ∃ V : T.left.Opens, x ∈ V ∧
    ∀ (Y : Over S) (h : Y ⟶ T), (∀ y : Y.left, h.left y ∈ V) →
      ∀ χ : M →* Γ(Y.left, ⊤)ˣ, charValue u h χ = χ (charIndex u x) :=
  ⟨_, (exists_opens_charValue_eq u x).choose_spec.choose_spec⟩

/-- The locally constant map attached to a character of `D_T(M)`. -/
noncomputable def charMap : LocallyConstant T.left M where
  toFun := charIndex u
  isLocallyConstant := (IsLocallyConstant.iff_exists_open _).mpr fun x ↦ by
    obtain ⟨V, hx, hV⟩ := exists_opens_charIndex u x
    refine ⟨V, V.2, hx, fun y hy ↦ ?_⟩
    obtain ⟨V', hy', hV'⟩ := exists_opens_charIndex u y
    exact eq_of_charValue_eq u hy' hy hV' hV

lemma Scheme.res_eq_of_ι_appTop {X : Scheme.{u}} (V : X.Opens) {a b : Γ(X, ⊤)}
    (h : V.ι.appTop.hom a = V.ι.appTop.hom b) : Scheme.res V a = Scheme.res V b := by
  rw [Scheme.Opens.ι_appTop] at h
  exact Scheme.res_res_of_le (V := V.ι ''ᵁ ⊤) (by simp) h

/-- The value of a character is given by the pairing with its locally constant map. -/
lemma charValue_eq_evalUnit {Y : Over S} (h : Y ⟶ T) (χ : M →* Γ(Y.left, ⊤)ˣ) :
    charValue u h χ = Scheme.evalUnit (Scheme.pullbackLocallyConstant h.left (charMap u)) χ := by
  refine Scheme.eq_evalUnit _ χ _ fun y ↦ ?_
  obtain ⟨V, hy, hV⟩ := exists_opens_charIndex u (h.left y)
  let V' : Y.left.Opens := h.left ⁻¹ᵁ V
  refine ⟨V', hy, Scheme.res_eq_of_ι_appTop V' ?_⟩
  let Y' : Over S := Over.mk (V'.ι ≫ Y.hom)
  let q : Y' ⟶ Y := Over.homMk V'.ι
  have e := charValue_comp u h q χ
  rw [hV Y' (q ≫ h) (fun y' ↦ y'.2)] at e
  exact (congrArg Units.val e).symm

/-- Every character of the diagonalizable group `D_T(M)` is defined by a unique locally constant map
from `T` to `M` (SGA 3 VIII 1.3). -/
theorem constantPairing_left_bijective (S : Scheme.{u}) (M : Type u) [CommGroup M]
    (T : (Over S)ᵒᵖ) : Function.Bijective ((constantPairing S M).left T) := by
  induction T with | op T
  constructor
  · intro f f' hf
    refine LocallyConstant.ext fun x ↦ ?_
    have key (g : LocallyConstant T.left M) (Y : Over S) (h : Y ⟶ T)
        (hY : ∀ y : Y.left, h.left y ∈ Scheme.level g (g x)) (χ : M →* Γ(Y.left, ⊤)ˣ) :
        charValue ((constantPairing S M).left (op T) g) h χ = χ (g x) := by
      change Scheme.evalUnit (Scheme.pullbackLocallyConstant h.left g) χ = χ (g x)
      refine (Scheme.eq_evalUnit _ χ _ fun y ↦ ⟨⊤, trivial, ?_⟩).symm
      rw [Scheme.pullbackLocallyConstant_apply, show g (h.left y) = g x from hY y]
    exact eq_of_charValue_eq ((constantPairing S M).left (op T) f) (x := x) rfl rfl (key f)
      (hf ▸ key f')
  · intro u
    refine ⟨charMap u, dualSubgroup.ext fun Y h χ ↦ ?_⟩
    exact (charValue_eq_evalUnit u h.unop χ).symm

/-- Every homomorphism `M_T ⟶ 𝔾_{m,T}` is defined by a unique character of `M` with values in the
invertible functions on `T` (SGA 3 VIII 1.0, formula (1.0.4)). -/
theorem constantPairing_symm_left_bijective (S : Scheme.{u}) (M : Type u) [CommGroup M]
    (T : (Over S)ᵒᵖ) : Function.Bijective ((constantPairing S M).symm.left T) := by
  induction T with | op T
  constructor
  · intro χ χ' h
    refine MonoidHom.ext fun m ↦ ?_
    have e := congr(($h).1 (op T) (𝟙 _) (LocallyConstant.const T.left m))
    have key (χ : M →* Γ(T.left, ⊤)ˣ) : ((constantPairing S M).symm.left (op T) χ).1 (op T) (𝟙 _)
        (LocallyConstant.const T.left m) = χ m := by
      refine Eq.trans ?_ (Scheme.evalUnit_const m χ)
      change Scheme.evalUnit _ (((characterFunctor S M).map (𝟙 (op T))).hom χ) = _
      rw [(characterFunctor S M).map_id]
      rfl
    exact (key χ).symm.trans (e.trans (key χ'))
  · intro φ
    let χ : M →* Γ(T.left, ⊤)ˣ :=
      { toFun m := φ.1 (op T) (𝟙 _) (LocallyConstant.const T.left m)
        map_one' := map_one (φ.1 (op T) (𝟙 _))
        map_mul' m m' := map_mul (φ.1 (op T) (𝟙 _)) (LocallyConstant.const T.left m)
          (LocallyConstant.const T.left m') }
    refine ⟨χ, dualSubgroup.ext fun Y h f ↦ ?_⟩
    obtain ⟨Y⟩ := Y
    let h' : Y ⟶ T := h.unop
    change Scheme.evalUnit (T := Y.left) f (Scheme.pullbackCharacter h'.left χ) = φ.1 (op Y) h f
    refine (Scheme.eq_evalUnit (T := Y.left) f _ _ fun y ↦ ?_).symm
    let V : Y.left.Opens := Scheme.level (T := Y.left) f (f.toFun y)
    refine ⟨V, rfl, Scheme.res_eq_of_ι_appTop V ?_⟩
    let Y' : Over S := Over.mk (V.ι ≫ Y.hom)
    let q : Y' ⟶ Y := Over.homMk V.ι
    have e₁ := dualSubgroup.map_apply φ h q.op f
    have e₂ := dualSubgroup.map_apply φ (𝟙 (op T)) (h ≫ q.op)
      (LocallyConstant.const T.left (f.toFun y))
    have hf : ((constantGroupFunctor S M).map q.op).hom f =
        ((constantGroupFunctor S M).map (h ≫ q.op)).hom
          (LocallyConstant.const T.left (f.toFun y)) :=
      LocallyConstant.ext fun y' ↦ y'.2
    rw [hf] at e₁
    rw [Category.id_comp] at e₂
    have e₃ := congrArg Units.val (e₁.trans e₂.symm)
    refine e₃.trans ?_
    change (q ≫ h').left.appTop.hom _ = V.ι.appTop.hom (h'.left.appTop.hom _)
    have hc : (q ≫ h').left.appTop = h'.left.appTop ≫ V.ι.appTop :=
      Scheme.Hom.comp_appTop V.ι h'.left
    rw [hc]
    rfl

/-- The pairing of `M_S` and `D_S(M)` is perfect. -/
theorem constantPairing_isPerfect (S : Scheme.{u}) (M : Type u) [CommGroup M] :
    (constantPairing S M).IsPerfect :=
  ⟨constantPairing_left_bijective S M, constantPairing_symm_left_bijective S M⟩

/-- The constant group `M_S` is reflexive (SGA 3 VIII 1.2). -/
theorem isReflexive_constantGroupFunctor (S : Scheme.{u}) (M : Type u) [CommGroup M] :
    IsReflexive (constantGroupFunctor S M) (unitsFunctor S) :=
  (constantPairing_isPerfect S M).isReflexive

/-- The diagonalizable group `D_S(M)` is reflexive (SGA 3 VIII 1.2, 1.4). -/
theorem isReflexive_characterFunctor (S : Scheme.{u}) (M : Type u) [CommGroup M] :
    IsReflexive (characterFunctor S M) (unitsFunctor S) :=
  (constantPairing_isPerfect S M).symm.isReflexive

end Bijective

end AlgebraicGeometry
