/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import StacksFrontier.Algebra.Homology.ProductTotalAcyclic
import Mathlib.Algebra.Homology.HomologySequenceLemmas

/-!
# Product total complexes of double complexes of abelian groups

Stacks (09J0) has the product total complex `Tot(K)` of a double complex `K^{p,q}` of abelian
groups, with `p ≥ 0`. Here are its formal properties:

* `Tot` is an additive functor, exact on short exact sequences;
* if `Tot(K)` and the columns `K^{p,•}`, `p ≥ 1`, are acyclic, then so is `K^{0,•}`;
* for an augmented double complex, `Tot` is acyclic iff `M → Tot(K)` is a quasi-isomorphism;
* if `φ : K → L` is a quasi-isomorphism on each column, `Tot(K)` is acyclic iff `Tot(L)` is;
* for a triple complex the order of the two `Tot` does not matter (`flipIso`).
-/

universe u

open CategoryTheory Limits

namespace HomologicalComplex₂.ProductTotal

/-- Double complexes of abelian groups, with first index in `ℕ`. -/
abbrev DoubleComplex := HomologicalComplex₂ AddCommGrpCat.{u} (ComplexShape.up ℕ) (ComplexShape.up ℤ)

variable {K L M : DoubleComplex.{u}}

/-! ### Elements -/

theorem exactAt_succ_iff {C : CochainComplex AddCommGrpCat.{u} ℤ} (a : ℤ) : C.ExactAt (a + 1) ↔
      ∀ z : C.X (a + 1), C.d (a + 1) (a + 1 + 1) z = 0 → ∃ y : C.X a, C.d a (a + 1) y = z := by
  rw [HomologicalComplex.exactAt_iff' _ a (a + 1) (a + 1 + 1) (by simp) (by simp),
    ShortComplex.ab_exact_iff]
  rfl

theorem acyclic_iff {C : CochainComplex AddCommGrpCat.{u} ℤ} : C.Acyclic ↔
    ∀ (a : ℤ) (z : C.X (a + 1)), C.d (a + 1) (a + 1 + 1) z = 0 →
      ∃ y : C.X a, C.d a (a + 1) y = z := by
  refine ⟨fun h a => (exactAt_succ_iff a).1 (h _), fun h i => ?_⟩
  obtain ⟨n, rfl⟩ : ∃ n : ℤ, n + 1 = i := ⟨i - 1, by omega⟩
  exact (exactAt_succ_iff n).2 (h n)

theorem exists_of_acyclic {C : CochainComplex AddCommGrpCat.{u} ℤ} (h : C.Acyclic) {a b c : ℤ}
    (hab : a + 1 = b) (hbc : b + 1 = c) (z : C.X b) (hz : C.d b c z = 0) :
    ∃ y : C.X a, C.d a b y = z := by
  subst hab hbc
  exact acyclic_iff.1 h a z hz

theorem f_d_apply (K : DoubleComplex.{u}) (i j : ℕ) (a b : ℤ) (x : (K.X i).X a) :
    (K.d i j).f b ((K.X i).d a b x) = (K.X j).d a b ((K.d i j).f a x) := by
  rw [← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply, (K.d i j).comm]

theorem f_f_apply (K : DoubleComplex.{u}) (i j k : ℕ) (b : ℤ) (x : (K.X i).X b) :
    (K.d j k).f b ((K.d i j).f b x) = 0 := by
  rw [← ConcreteCategory.comp_apply, ← HomologicalComplex.comp_f, K.d_comp_d]; rfl

theorem d_d_apply {C : CochainComplex AddCommGrpCat.{u} ℤ} (i j k : ℤ) (a : C.X i) :
    C.d j k (C.d i j a) = 0 := by
  rw [← ConcreteCategory.comp_apply, C.d_comp_d]; rfl

theorem hom_f_f_apply (φ : K ⟶ L) (i j : ℕ) (b : ℤ) (x : (K.X i).X b) :
    (φ.f j).f b ((K.d i j).f b x) = (L.d i j).f b ((φ.f i).f b x) := by
  rw [← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply, ← HomologicalComplex.comp_f,
    ← HomologicalComplex.comp_f, φ.comm]

theorem hom_f_d_apply (φ : K ⟶ L) (i : ℕ) (a b : ℤ) (x : (K.X i).X a) :
    (φ.f i).f b ((K.X i).d a b x) = (L.X i).d a b ((φ.f i).f a x) := by
  rw [← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply, (φ.f i).comm]

theorem total_d_zero (K : DoubleComplex.{u}) (n : ℤ) (x : K.productTotal.X n) (q q' : ℤ)
    (hq : q' + 1 = q) (h : ((0 : ℕ) : ℤ) + q = n + 1) (h' : ((0 : ℕ) : ℤ) + q' = n) :
    K.productTotal.d n (n + 1) x ⟨(0, q), h⟩ = (K.X 0).d q' q (x ⟨(0, q'), h'⟩) := by
  rw [productTotal_d]
  exact productTotalD_apply_zero_left K n x q q' hq h h'

theorem total_d_succ (K : DoubleComplex.{u}) (n : ℤ) (x : K.productTotal.X n) (p : ℕ) (q q' : ℤ)
    (hq : q' + 1 = q) (h : ((p + 1 : ℕ) : ℤ) + q = n + 1) (h' : ((p + 1 : ℕ) : ℤ) + q' = n)
    (h'' : (p : ℤ) + q = n) :
    K.productTotal.d n (n + 1) x ⟨(p + 1, q), h⟩ = (K.d p (p + 1)).f q (x ⟨(p, q), h''⟩) +
      (-1 : ℤ) ^ (p + 1) • (K.X (p + 1)).d q' q (x ⟨(p + 1, q'), h'⟩) := by
  rw [productTotal_d]
  exact productTotalD_apply_succ K n x p q q' hq h h'

theorem total_d_zero' (K : DoubleComplex.{u}) (n n' : ℤ) (hn : n + 1 = n')
    (x : K.productTotal.X n) (q q' : ℤ) (hq : q' + 1 = q) (h : ((0 : ℕ) : ℤ) + q = n')
    (h' : ((0 : ℕ) : ℤ) + q' = n) :
    K.productTotal.d n n' x ⟨(0, q), h⟩ = (K.X 0).d q' q (x ⟨(0, q'), h'⟩) := by
  subst hn
  exact total_d_zero K n x q q' hq h h'

theorem total_d_succ' (K : DoubleComplex.{u}) (n n' : ℤ) (hn : n + 1 = n')
    (x : K.productTotal.X n) (p : ℕ) (q q' : ℤ) (hq : q' + 1 = q)
    (h : ((p + 1 : ℕ) : ℤ) + q = n') (h' : ((p + 1 : ℕ) : ℤ) + q' = n) (h'' : (p : ℤ) + q = n) :
    K.productTotal.d n n' x ⟨(p + 1, q), h⟩ = (K.d p (p + 1)).f q (x ⟨(p, q), h''⟩) +
      (-1 : ℤ) ^ (p + 1) • (K.X (p + 1)).d q' q (x ⟨(p + 1, q'), h'⟩) := by
  subst hn
  exact total_d_succ K n x p q q' hq h h' h''

/-! ### Functoriality -/

/-- The map on product total complexes. -/
def map (φ : K ⟶ L) : K.productTotal ⟶ L.productTotal where
  f n := AddCommGrpCat.ofHom
    { toFun := fun x i => (φ.f i.1.1).f i.1.2 (x i)
      map_zero' := funext fun i => map_zero _
      map_add' := fun x y => funext fun i => map_add ((φ.f i.1.1).f i.1.2).hom (x i) (y i) }
  comm' n m hnm := by
    obtain rfl : n + 1 = m := hnm
    rw [productTotal_d, productTotal_d]
    ext x
    funext ⟨⟨p, q⟩, h⟩
    rcases p with _ | p
    · exact (hom_f_d_apply φ _ _ _ _).symm
    · refine ((map_add ((φ.f (p + 1)).f q).hom _ _).trans ?_).symm
      refine congrArg₂ (· + ·) (hom_f_f_apply φ _ _ _ _) ?_
      refine (map_zsmul ((φ.f (p + 1)).f q).hom _ _).trans ?_
      exact congrArg _ (hom_f_d_apply φ _ _ _ _)

@[simp]
theorem map_f_apply (φ : K ⟶ L) (n : ℤ) (x : K.productTotal.X n)
    (i : {pq : ℕ × ℤ // (pq.1 : ℤ) + pq.2 = n}) :
    (map φ).f n x i = (φ.f i.1.1).f i.1.2 (x i) := rfl

variable (u) in
/-- The product total complex, as a functor. -/
def functor : DoubleComplex.{u} ⥤ CochainComplex AddCommGrpCat.{u} ℤ where
  obj K := K.productTotal
  map φ := map φ
  map_id K := by ext n x; rfl
  map_comp φ ψ := by ext n x; rfl

@[simp] theorem functor_obj : (functor.{u}).obj K = K.productTotal := rfl
@[simp] theorem functor_map (φ : K ⟶ L) : (functor.{u}).map φ = map φ := rfl

instance : (functor.{u}).Additive where
  map_add {K L} {f g} := by ext n x; rfl

theorem acyclic_iff_of_iso (e : K ≅ L) : K.productTotal.Acyclic ↔ L.productTotal.Acyclic :=
  ⟨fun h i => (h i).of_iso ((functor.{u}).mapIso e),
    fun h i => (h i).of_iso ((functor.{u}).mapIso e).symm⟩

/-! ### Exactness -/

theorem shortExact_map {T : ShortComplex DoubleComplex.{u}} (hT : T.ShortExact) :
    (T.map functor.{u}).ShortExact := by
  have h (p : ℕ) (q : ℤ) : ((T.map (HomologicalComplex.eval _ _ p)).map
      (HomologicalComplex.eval AddCommGrpCat.{u} (ComplexShape.up ℤ) q)).ShortExact :=
    (hT.map_of_exact (HomologicalComplex.eval (CochainComplex AddCommGrpCat.{u} ℤ)
      (ComplexShape.up ℕ) p)).map_of_exact _
  have hi (p : ℕ) (q : ℤ) : Function.Injective ((T.f.f p).f q) :=
    (AddCommGrpCat.mono_iff_injective _).1 (h p q).mono_f
  have hs (p : ℕ) (q : ℤ) : Function.Surjective ((T.g.f p).f q) :=
    (AddCommGrpCat.epi_iff_surjective _).1 (h p q).epi_g
  have he (p : ℕ) (q : ℤ) (x : (T.X₂.X p).X q) (hx : (T.g.f p).f q x = 0) :
      ∃ y, (T.f.f p).f q y = x := ShortComplex.ab_exact_iff _ |>.1 (h p q).exact x hx
  refine HomologicalComplex.shortExact_of_degreewise_shortExact _ fun n => ?_
  refine @ShortComplex.ShortExact.mk _ _ _ _ ?_ ?_ ?_
  · rw [ShortComplex.ab_exact_iff]
    intro x hx
    choose y hy using fun i : {pq : ℕ × ℤ // (pq.1 : ℤ) + pq.2 = n} =>
      he i.1.1 i.1.2 (x i) (congrFun hx i)
    exact ⟨y, funext hy⟩
  · exact (AddCommGrpCat.mono_iff_injective _).2 fun x y hxy =>
      funext fun i => hi _ _ (congrFun hxy i)
  · refine (AddCommGrpCat.epi_iff_surjective _).2 fun x => ?_
    choose y hy using fun i : {pq : ℕ × ℤ // (pq.1 : ℤ) + pq.2 = n} => hs i.1.1 i.1.2 (x i)
    exact ⟨y, funext hy⟩

/-- If `K → L → M` is a short exact sequence of double complexes and `Tot(M)` is acyclic, then
`Tot(K)` is acyclic iff `Tot(L)` is. -/
theorem acyclic_iff_of_shortExact {T : ShortComplex DoubleComplex.{u}} (hT : T.ShortExact)
    (h : T.X₃.productTotal.Acyclic) : T.X₁.productTotal.Acyclic ↔ T.X₂.productTotal.Acyclic := by
  have hS := shortExact_map hT
  refine ⟨fun h₁ => hS.acyclic_X₂ h₁ h, fun h₂ => hS.acyclic_X₁ ?_⟩
  rw [quasiIso_iff]
  intro i
  rw [quasiIsoAt_iff_exactAt]
  · exact h i
  · exact h₂ i

/-! ### Elements and quasi-isomorphisms -/

theorem exists_of_quasiIso {A B : CochainComplex AddCommGrpCat.{u} ℤ} (φ : A ⟶ B) [QuasiIso φ]
    (n : ℤ) : (∀ m : A.X (n + 1), A.d (n + 1) (n + 1 + 1) m = 0 → ∀ y : B.X n,
      φ.f (n + 1) m = B.d n (n + 1) y → ∃ z : A.X n, A.d n (n + 1) z = m) ∧
    (∀ y : B.X (n + 1), B.d (n + 1) (n + 1 + 1) y = 0 →
      ∃ x : A.X (n + 1), A.d (n + 1) (n + 1 + 1) x = 0 ∧
        ∃ z : B.X n, y = φ.f (n + 1) x + B.d n (n + 1) z) := by
  have hi : IsIso (HomologicalComplex.homologyMap φ (n + 1)) := inferInstance
  have hm : Mono (HomologicalComplex.homologyMap φ (n + 1)) := inferInstance
  have he : Epi (HomologicalComplex.homologyMap φ (n + 1)) := inferInstance
  rw [HomologicalComplex.mono_homologyMap_iff_up_to_refinements φ n (n + 1) (n + 1 + 1)
      (by simp) (by simp)] at hm
  rw [HomologicalComplex.epi_homologyMap_iff_up_to_refinements φ n (n + 1) (n + 1 + 1)
      (by simp) (by simp)] at he
  let F : AddCommGrpCat.{u} := AddCommGrpCat.of (FreeAbelianGroup PUnit.{u + 1})
  let e : F := FreeAbelianGroup.of PUnit.unit
  let g {D : AddCommGrpCat.{u}} (d : D) : F ⟶ D :=
    AddCommGrpCat.ofHom (FreeAbelianGroup.lift fun _ => d)
  have hg {D : AddCommGrpCat.{u}} (d : D) : g d e = d := FreeAbelianGroup.lift_apply_of _ _
  have ext {D : AddCommGrpCat.{u}} {a b : F ⟶ D} (h : a e = b e) : a = b :=
    AddCommGrpCat.hom_ext (FreeAbelianGroup.lift_ext _ _ fun _ => h)
  refine ⟨fun m h₀ y hy => ?_, fun y h₀ => ?_⟩
  · obtain ⟨A', π, hπ, x, hx⟩ := hm (g m) (ext (by simp [hg, h₀])) (g y)
      (ext (by simp [hg, hy]))
    obtain ⟨a, ha⟩ := (AddCommGrpCat.epi_iff_surjective π).1 hπ e
    refine ⟨x a, ?_⟩
    have := ConcreteCategory.congr_hom hx a
    simp only [ConcreteCategory.comp_apply, ha, hg] at this
    exact this.symm
  · obtain ⟨A', π, hπ, x, hx, z, hz⟩ := he (g y) (ext (by simp [hg, h₀]))
    obtain ⟨a, ha⟩ := (AddCommGrpCat.epi_iff_surjective π).1 hπ e
    refine ⟨x a, by simpa using ConcreteCategory.congr_hom hx a, z a, ?_⟩
    have := ConcreteCategory.congr_hom hz a
    simp only [ConcreteCategory.comp_apply, ha, hg] at this
    simpa using this

/-! ### Removing the first column -/

/-- The double complex without its first column. -/
def shift (K : DoubleComplex.{u}) : DoubleComplex.{u} :=
  CochainComplex.of (fun p => K.X (p + 1)) (fun p => K.d (p + 1) (p + 1 + 1))
    (fun _ => K.d_comp_d _ _ _)

@[simp] theorem shift_X (K : DoubleComplex.{u}) (p : ℕ) : (shift K).X p = K.X (p + 1) := rfl

theorem shift_d (K : DoubleComplex.{u}) (p : ℕ) :
    (shift K).d p (p + 1) = K.d (p + 1) (p + 1 + 1) :=
  CochainComplex.of_d (fun p => K.X (p + 1)) (fun p => K.d (p + 1) (p + 1 + 1)) p

/-- The first differential, as a map from the first column to the rest. -/
def first (K : DoubleComplex.{u}) : K.X 0 ⟶ (shift K).X 0 := K.d 0 1

theorem first_comp_d (K : DoubleComplex.{u}) : first K ≫ (shift K).d 0 1 = 0 := by
  rw [shift_d]
  exact K.d_comp_d _ _ _

theorem neg_one_pow_smul_smul {G : Type*} [AddCommGroup G] (k : ℕ) (v : G) :
    (-1 : ℤ) ^ k • (-1 : ℤ) ^ k • v = v := by
  rw [smul_smul, ← mul_pow]
  simp

theorem neg_one_pow_succ_smul {G : Type*} [AddCommGroup G] (k : ℕ) (v : G) :
    (-1 : ℤ) ^ (k + 1) • v = -((-1 : ℤ) ^ k • v) := by
  rw [pow_succ, mul_neg_one, neg_smul]

/-- The element of `Tot(K)` with first component `m` and the others given by `t`, with signs. -/
def mk (K : DoubleComplex.{u}) (n : ℤ) (m : (K.X 0).X (n + 1)) (t : (shift K).productTotal.X n) :
    K.productTotal.X (n + 1)
  | ⟨(0, q), h⟩ => ((K.X 0).XIsoOfEq (by simp at h ⊢; omega)).hom m
  | ⟨(p + 1, q), h⟩ => (-1 : ℤ) ^ p • t ⟨(p, q), by push_cast at h ⊢; omega⟩

theorem mk_zero (n : ℤ) (m : (K.X 0).X (n + 1)) (t : (shift K).productTotal.X n)
    (h : ((0 : ℕ) : ℤ) + (n + 1) = n + 1) : mk K n m t ⟨(0, n + 1), h⟩ = m := by
  simp [mk]

theorem mk_succ (n : ℤ) (m : (K.X 0).X (n + 1)) (t : (shift K).productTotal.X n) (p : ℕ) (q : ℤ)
    (h : ((p + 1 : ℕ) : ℤ) + q = n + 1) (h' : (p : ℤ) + q = n) :
    mk K n m t ⟨(p + 1, q), h⟩ = (-1 : ℤ) ^ p • t ⟨(p, q), h'⟩ := rfl

theorem mk_zero_zero (K : DoubleComplex.{u}) (n : ℤ) : mk K n 0 0 = 0 := by
  funext ⟨⟨p, q⟩, h⟩
  rcases p with _ | p
  · exact map_zero ((K.X 0).XIsoOfEq _).hom.hom
  · exact smul_zero ((-1 : ℤ) ^ p)

theorem mk_surjective (K : DoubleComplex.{u}) (n : ℤ) (x : K.productTotal.X (n + 1)) :
    ∃ m t, mk K n m t = x := by
  refine ⟨x ⟨(0, n + 1), by simp⟩, fun i => (-1 : ℤ) ^ i.1.1 • x ⟨(i.1.1 + 1, i.1.2), ?_⟩, ?_⟩
  · have := i.2
    push_cast
    omega
  · funext ⟨⟨p, q⟩, h⟩
    rcases p with _ | p
    · obtain rfl : n + 1 = q := by push_cast at h; omega
      exact mk_zero _ _ _ _
    · exact neg_one_pow_smul_smul _ _

theorem mk_inj {n : ℤ} {m m' : (K.X 0).X (n + 1)} {t t' : (shift K).productTotal.X n}
    (h : mk K n m t = mk K n m' t') : m = m' ∧ t = t' := by
  refine ⟨?_, funext fun ⟨⟨p, q⟩, hp⟩ => ?_⟩
  · have := congrFun h ⟨(0, n + 1), by simp⟩
    rwa [mk_zero, mk_zero] at this
  · have := congrFun h ⟨(p + 1, q), by push_cast at hp ⊢; omega⟩
    rw [mk_succ _ _ _ _ _ _ hp, mk_succ _ _ _ _ _ _ hp] at this
    have h2 := congrArg (fun z => (-1 : ℤ) ^ p • z) this
    exact ((neg_one_pow_smul_smul _ _).symm.trans h2).trans (neg_one_pow_smul_smul _ _)

theorem toProductTotal_first_zero (n : ℤ) (m : (K.X 0).X n) (h : ((0 : ℕ) : ℤ) + n = n) :
    (toProductTotal (first K) (first_comp_d K)).f n m ⟨(0, n), h⟩ = (K.d 0 1).f n m := by
  change (first K).f n (((K.X 0).XIsoOfEq _).hom m) = _
  simp only [HomologicalComplex.XIsoOfEq_rfl, Iso.refl_hom, first]
  rfl

theorem sign_lemma {G : Type*} [AddCommGroup G] (p : ℕ) (a b : G) :
    (-1 : ℤ) ^ p • a + (-1 : ℤ) ^ (p + 1 + 1) • ((-1 : ℤ) ^ (p + 1) • b) =
      (-1 : ℤ) ^ (p + 1) • (0 - (a + (-1 : ℤ) ^ (p + 1) • b)) := by
  simp only [neg_one_pow_succ_smul, zero_sub, neg_add, smul_add, smul_neg, neg_neg]

theorem d_mk (n : ℤ) (m : (K.X 0).X (n + 1)) (t : (shift K).productTotal.X n) :
    K.productTotal.d (n + 1) (n + 1 + 1) (mk K n m t) =
      mk K (n + 1) ((K.X 0).d _ _ m)
        ((toProductTotal (first K) (first_comp_d K)).f (n + 1) m -
          (shift K).productTotal.d n (n + 1) t) := by
  funext ⟨⟨p, q⟩, h⟩
  rcases p with _ | _ | p
  · obtain rfl : n + 1 + 1 = q := by push_cast at h; omega
    refine (total_d_zero K _ _ _ (n + 1) rfl h (by simp)).trans ?_
    rw [mk_zero, mk_zero]
  · obtain rfl : n + 1 = q := by push_cast at h; omega
    refine (total_d_succ K _ _ 0 (n + 1) n rfl h (by push_cast; omega) (by simp)).trans ?_
    rw [mk_zero, mk_succ _ _ _ 0 _ _ (by simp), mk_succ _ _ _ 0 _ _ (by simp)]
    refine Eq.trans ?_ (congrArg (fun z => (-1 : ℤ) ^ 0 • z)
      (congrArg₂ (· - ·) (toProductTotal_first_zero (K := K) (n + 1) m _)
        (total_d_zero (shift K) n t (n + 1) n rfl _ (by simp)))).symm
    refine Eq.trans ?_ (one_smul ℤ _).symm
    refine Eq.trans ?_ (sub_eq_add_neg _ _).symm
    refine congrArg₂ (· + ·) rfl ?_
    refine (congrArg _ (congrArg ((K.X 1).d n (n + 1)) (one_smul ℤ _))).trans ?_
    exact (neg_one_pow_succ_smul 0 _).trans (congrArg _ (one_smul ℤ _))
  · refine (total_d_succ K _ _ (p + 1) q (q - 1) (by omega) h
      (by push_cast at h ⊢; omega) (by push_cast at h ⊢; omega)).trans ?_
    rw [mk_succ _ _ _ _ _ _ (by push_cast at h ⊢; omega),
      mk_succ _ _ _ _ _ _ (by push_cast at h ⊢; omega),
      mk_succ _ _ _ _ _ _ (by push_cast at h ⊢; omega)]
    have e2 := total_d_succ (shift K) n t p q (q - 1) (by omega) (by push_cast at h ⊢; omega)
      (by push_cast at h ⊢; omega) (by omega)
    rw [shift_d] at e2
    have e1 : (toProductTotal (first K) (first_comp_d K)).f (n + 1) m
        ⟨(p + 1, q), by push_cast at h ⊢; omega⟩ = 0 := rfl
    refine Eq.trans ?_ (congrArg (fun z => (-1 : ℤ) ^ (p + 1) • z)
      ((congrArg₂ (· - ·) e1 e2))).symm
    refine Eq.trans ?_ (sign_lemma p _ _)
    refine congrArg₂ (· + ·) (map_zsmul ((K.d (p + 1) (p + 1 + 1)).f q).hom _ _)
      (congrArg _ (map_zsmul ((K.X (p + 1 + 1)).d (q - 1) q).hom _ _))

/-- `Tot(K)` is acyclic iff the map from the first column to the total complex of the other
columns is a quasi-isomorphism. -/
theorem acyclic_iff_quasiIso : K.productTotal.Acyclic ↔
    QuasiIso (toProductTotal (first K) (first_comp_d K)) := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · rw [quasiIso_iff]
    intro i
    obtain ⟨n, rfl⟩ : ∃ n : ℤ, n + 1 = i := ⟨i - 1, by omega⟩
    refine quasiIsoAt_of_elements _ n (fun y hy => ?_) (fun x hx y hy => ?_)
    · obtain ⟨z, hz⟩ := acyclic_iff.1 h (n + 1) (mk K (n + 1) 0 y) (by
        rw [d_mk, map_zero, map_zero, hy, sub_zero, mk_zero_zero])
      obtain ⟨m, t, rfl⟩ := mk_surjective K n z
      rw [d_mk] at hz
      obtain ⟨h1, h2⟩ := mk_inj hz
      refine ⟨m, h1, -t, ?_⟩
      rw [← h2, map_neg, sub_eq_add_neg]
    · obtain ⟨z, hz⟩ := acyclic_iff.1 h n (mk K n x y) (by
        rw [d_mk, hx, hy, sub_self, mk_zero_zero])
      obtain ⟨n, rfl⟩ : ∃ k : ℤ, k + 1 = n := ⟨n - 1, by omega⟩
      obtain ⟨m, t, rfl⟩ := mk_surjective K n z
      rw [d_mk] at hz
      exact ⟨m, (mk_inj hz).1⟩
  · rw [acyclic_iff]
    intro n z hz
    obtain ⟨m, t, rfl⟩ := mk_surjective K n z
    rw [d_mk] at hz
    have hz' : mk K (n + 1) ((K.X 0).d (n + 1) (n + 1 + 1) m)
        ((toProductTotal (first K) (first_comp_d K)).f (n + 1) m -
          (shift K).productTotal.d n (n + 1) t) = mk K (n + 1) 0 0 := by
      rw [hz, mk_zero_zero]
    obtain ⟨h1, h2⟩ := mk_inj hz'
    obtain ⟨n, rfl⟩ : ∃ k : ℤ, k + 1 = n := ⟨n - 1, by omega⟩
    obtain ⟨m₁, rfl⟩ := (exists_of_quasiIso (toProductTotal (first K) (first_comp_d K)) _).1 m h1 t
      (sub_eq_zero.1 h2)
    obtain ⟨x, hx, w, hw⟩ := (exists_of_quasiIso (toProductTotal (first K) (first_comp_d K)) n).2
      (t - (toProductTotal (first K) (first_comp_d K)).f (n + 1) m₁) (by
        rw [map_sub, ← sub_eq_zero.1 h2, sub_eq_zero, ← ConcreteCategory.comp_apply,
          ← ConcreteCategory.comp_apply, HomologicalComplex.Hom.comm])
    refine ⟨mk K n (m₁ + x) (-w), ?_⟩
    rw [d_mk, map_add, hx, add_zero, map_add, map_neg, sub_neg_eq_add]
    refine congrArg (mk K (n + 1) _) ?_
    rw [add_assoc, ← hw, add_sub_cancel]

/-- If `Tot(K)` and `Tot` of the columns `K^{p,•}`, `p ≥ 1`, are acyclic, then the first column
`K^{0,•}` is acyclic. -/
theorem acyclic_X_zero (hK : K.productTotal.Acyclic) (hK' : (shift K).productTotal.Acyclic) :
    (K.X 0).Acyclic := by
  have := acyclic_iff_quasiIso.1 hK
  intro i
  exact (quasiIsoAt_iff_exactAt' (toProductTotal (first K) (first_comp_d K)) i (hK' i)).1
    inferInstance

/-! ### Triple complexes -/

/-- Triple complexes of abelian groups, with two indices in `ℕ`. -/
abbrev TripleComplex := HomologicalComplex₂ (CochainComplex AddCommGrpCat.{u} ℤ)
  (ComplexShape.up ℕ) (ComplexShape.up ℕ)

/-- The total complex in the last two directions. -/
def inner (E : TripleComplex.{u}) : DoubleComplex.{u} :=
  ((functor.{u}).mapHomologicalComplex (ComplexShape.up ℕ)).obj E

variable (E : TripleComplex.{u})

theorem inner_X (p : ℕ) : (inner E).X p = productTotal (E.X p) := rfl

/-- The component of an element of the total complex of a triple complex. -/
def elt {n : ℤ} (x : (inner E).productTotal.X n) (p q : ℕ) (r : ℤ) (h : (p : ℤ) + (q + r) = n) :
    ((E.X p).X q).X r :=
  (show (productTotal (E.X p)).X (q + r) from x ⟨(p, (q : ℤ) + r), h⟩) ⟨(q, r), rfl⟩

theorem elt_ext {n : ℤ} {x y : (inner E).productTotal.X n}
    (h : ∀ p q r h, elt E x p q r h = elt E y p q r h) : x = y := by
  funext ⟨⟨p, m⟩, hm⟩
  funext ⟨⟨q, r⟩, hr⟩
  obtain rfl : (q : ℤ) + r = m := hr
  exact h p q r hm

theorem elt_congr {n : ℤ} (x : (inner E).productTotal.X n) (p q : ℕ) (m r : ℤ)
    (h : (p : ℤ) + m = n) (h' : (q : ℤ) + r = m) (h'' : (p : ℤ) + (q + r) = n) :
    (show (productTotal (E.X p)).X m from x ⟨(p, m), h⟩) ⟨(q, r), h'⟩ = elt E x p q r h'' := by
  subst h'
  rfl

theorem elt_d_zero_zero {n : ℤ} (x : (inner E).productTotal.X n) (r r' : ℤ) (hr : r' + 1 = r)
    (h : ((0 : ℕ) : ℤ) + ((0 : ℕ) + r) = n + 1) (h' : ((0 : ℕ) : ℤ) + ((0 : ℕ) + r') = n) :
    elt E ((inner E).productTotal.d n (n + 1) x) 0 0 r h =
      ((E.X 0).X 0).d r' r (elt E x 0 0 r' h') := by
  refine (congrFun (total_d_zero (inner E) n x _ (((0 : ℕ) : ℤ) + r') (by omega) h h')
    ⟨(0, r), rfl⟩).trans ?_
  exact total_d_zero' (E.X 0) _ _ (by omega) _ r r' hr rfl rfl

theorem elt_d_zero_succ {n : ℤ} (x : (inner E).productTotal.X n) (q : ℕ) (r r' : ℤ)
    (hr : r' + 1 = r) (h : ((0 : ℕ) : ℤ) + ((q + 1 : ℕ) + r) = n + 1)
    (h' : ((0 : ℕ) : ℤ) + ((q + 1 : ℕ) + r') = n) (h'' : ((0 : ℕ) : ℤ) + (q + r) = n) :
    elt E ((inner E).productTotal.d n (n + 1) x) 0 (q + 1) r h =
      ((E.X 0).d q (q + 1)).f r (elt E x 0 q r h'') +
        (-1 : ℤ) ^ (q + 1) • ((E.X 0).X (q + 1)).d r' r (elt E x 0 (q + 1) r' h') := by
  refine (congrFun (total_d_zero (inner E) n x _ (((q + 1 : ℕ) : ℤ) + r') (by omega) h h')
    ⟨(q + 1, r), rfl⟩).trans ?_
  refine (total_d_succ' (E.X 0) _ _ (by omega) _ q r r' hr rfl rfl
    (by push_cast; omega)).trans ?_
  refine congrArg₂ (· + ·) (congrArg _ (elt_congr E x 0 q _ r _ _ h'')) rfl

theorem elt_d_succ_zero {n : ℤ} (x : (inner E).productTotal.X n) (p : ℕ) (r r' : ℤ)
    (hr : r' + 1 = r) (h : ((p + 1 : ℕ) : ℤ) + ((0 : ℕ) + r) = n + 1)
    (h' : ((p + 1 : ℕ) : ℤ) + ((0 : ℕ) + r') = n) (h'' : (p : ℤ) + ((0 : ℕ) + r) = n) :
    elt E ((inner E).productTotal.d n (n + 1) x) (p + 1) 0 r h =
      ((E.d p (p + 1)).f 0).f r (elt E x p 0 r h'') +
        (-1 : ℤ) ^ (p + 1) • ((E.X (p + 1)).X 0).d r' r (elt E x (p + 1) 0 r' h') := by
  refine (congrFun (total_d_succ (inner E) n x p _ (((0 : ℕ) : ℤ) + r') (by omega) h h' h'')
    ⟨(0, r), rfl⟩).trans ?_
  refine congrArg (fun z : ((E.X (p + 1)).X 0).X r =>
    ((E.d p (p + 1)).f 0).f r (elt E x p 0 r h'') + (-1 : ℤ) ^ (p + 1) • z) ?_
  exact total_d_zero' (E.X (p + 1)) _ _ (by omega) _ r r' hr rfl rfl

theorem elt_d_succ_succ {n : ℤ} (x : (inner E).productTotal.X n) (p q : ℕ) (r r' : ℤ)
    (hr : r' + 1 = r) (h : ((p + 1 : ℕ) : ℤ) + ((q + 1 : ℕ) + r) = n + 1)
    (h' : ((p + 1 : ℕ) : ℤ) + ((q + 1 : ℕ) + r') = n) (h'' : (p : ℤ) + ((q + 1 : ℕ) + r) = n)
    (k : ((p + 1 : ℕ) : ℤ) + (q + r) = n) :
    elt E ((inner E).productTotal.d n (n + 1) x) (p + 1) (q + 1) r h =
      ((E.d p (p + 1)).f (q + 1)).f r (elt E x p (q + 1) r h'') +
        (-1 : ℤ) ^ (p + 1) • (((E.X (p + 1)).d q (q + 1)).f r (elt E x (p + 1) q r k) +
          (-1 : ℤ) ^ (q + 1) • ((E.X (p + 1)).X (q + 1)).d r' r
            (elt E x (p + 1) (q + 1) r' h')) := by
  refine (congrFun (total_d_succ (inner E) n x p _ (((q + 1 : ℕ) : ℤ) + r') (by omega) h h' h'')
    ⟨(q + 1, r), rfl⟩).trans ?_
  refine congrArg (fun z : ((E.X (p + 1)).X (q + 1)).X r =>
    ((E.d p (p + 1)).f (q + 1)).f r (elt E x p (q + 1) r h'') + (-1 : ℤ) ^ (p + 1) • z) ?_
  refine (total_d_succ' (E.X (p + 1)) _ _ (by omega) _ q r r' hr rfl rfl
    (by push_cast; omega)).trans ?_
  exact congrArg₂ (· + ·) (congrArg _ (elt_congr E x (p + 1) q _ r _ _ k)) rfl

/-- Exchange of the two directions, on elements. -/
def swapFun {n : ℤ} (x : (inner E).productTotal.X n) : (inner E.flip).productTotal.X n := fun i =>
  (show (productTotal (E.flip.X i.1.1)).X i.1.2 from fun j =>
    (-1 : ℤ) ^ (j.1.1 * i.1.1) • elt E x j.1.1 i.1.1 j.1.2 (by
      have h1 := i.2
      have h2 := j.2
      omega))

theorem elt_swapFun {n : ℤ} (x : (inner E).productTotal.X n) (p q : ℕ) (r : ℤ)
    (h : (q : ℤ) + (p + r) = n) (h' : (p : ℤ) + (q + r) = n) :
    elt E.flip (swapFun E x) q p r h = (-1 : ℤ) ^ (p * q) • elt E x p q r h' := rfl

/-- Exchange of the two directions, as a map of groups. -/
def swapHom (n : ℤ) : (inner E).productTotal.X n →+ (inner E.flip).productTotal.X n where
  toFun := swapFun E
  map_zero' := elt_ext _ fun q p r h => (elt_swapFun E 0 p q r h (by omega)).trans
    (smul_zero ((-1 : ℤ) ^ (p * q)))
  map_add' x y := elt_ext _ fun q p r h => (elt_swapFun E (x + y) p q r h (by omega)).trans
    (smul_add ((-1 : ℤ) ^ (p * q)) (elt E x p q r (by omega)) (elt E y p q r (by omega)))

theorem swapFun_swapFun {n : ℤ} (x : (inner E).productTotal.X n) :
    swapFun E.flip (swapFun E x) = x := by
  refine elt_ext _ fun p q r h => ?_
  refine (elt_swapFun E.flip (swapFun E x) q p r h (by omega)).trans ?_
  refine (congrArg (fun z => (-1 : ℤ) ^ (q * p) • z)
    (elt_swapFun E x p q r (by omega) h)).trans ?_
  rw [Nat.mul_comm q p]
  exact neg_one_pow_smul_smul _ _

theorem swap_sign₁ {G : Type*} [AddCommGroup G] (p q : ℕ) (a b c : G) :
    (-1 : ℤ) ^ ((p + 1) * (q + 1)) • (a + (-1 : ℤ) ^ (p + 1) • (b + (-1 : ℤ) ^ (q + 1) • c)) =
      (-1 : ℤ) ^ ((p + 1) * q) • b + (-1 : ℤ) ^ (q + 1) • ((-1 : ℤ) ^ (p * (q + 1)) • a +
        (-1 : ℤ) ^ (p + 1) • ((-1 : ℤ) ^ ((p + 1) * (q + 1)) • c)) := by
  simp only [smul_add, smul_smul, ← pow_add]
  have e1 : (-1 : ℤ) ^ ((p + 1) * (q + 1)) = (-1 : ℤ) ^ (q + 1 + p * (q + 1)) := by
    congr 1; ring
  have e2 : (-1 : ℤ) ^ ((p + 1) * (q + 1) + (p + 1)) = (-1 : ℤ) ^ ((p + 1) * q) := by
    rw [show (p + 1) * (q + 1) + (p + 1) = (p + 1) * q + 2 * (p + 1) by ring, pow_add, pow_mul]
    simp
  have e3 : (-1 : ℤ) ^ ((p + 1) * (q + 1) + (p + 1 + (q + 1))) =
      (-1 : ℤ) ^ (q + 1 + (p + 1 + (p + 1) * (q + 1))) := by
    congr 1; ring
  rw [e2, e1, ← e3]
  abel

theorem swap_d {n : ℤ} (x : (inner E).productTotal.X n) :
    (inner E.flip).productTotal.d n (n + 1) (swapFun E x) =
      swapFun E ((inner E).productTotal.d n (n + 1) x) := by
  refine elt_ext _ fun q p r h => ?_
  refine Eq.trans ?_ (elt_swapFun E _ p q r h (by omega)).symm
  obtain ⟨r', hr⟩ : ∃ r' : ℤ, r' + 1 = r := ⟨r - 1, by omega⟩
  rcases p with _ | p <;> rcases q with _ | q
  · refine (elt_d_zero_zero E.flip _ r r' hr h (by push_cast at h ⊢; omega)).trans ?_
    refine Eq.trans ?_ (congrArg (fun z => (-1 : ℤ) ^ (0 * 0) • z)
      (elt_d_zero_zero E x r r' hr _ (by push_cast at h ⊢; omega))).symm
    refine Eq.trans ?_ (one_smul ℤ _).symm
    exact congrArg _ ((elt_swapFun E x 0 0 r' _ (by push_cast at h ⊢; omega)).trans
      (one_smul ℤ _))
  · refine (elt_d_succ_zero E.flip _ q r r' hr h (by push_cast at h ⊢; omega)
      (by push_cast at h ⊢; omega)).trans ?_
    refine Eq.trans ?_ (congrArg (fun z => (-1 : ℤ) ^ (0 * (q + 1)) • z)
      (elt_d_zero_succ E x q r r' hr _ (by push_cast at h ⊢; omega)
        (by push_cast at h ⊢; omega))).symm
    rw [show (-1 : ℤ) ^ (0 * (q + 1)) = 1 by simp]
    refine Eq.trans ?_ (one_smul ℤ _).symm
    refine congrArg₂ (· + ·) (congrArg _ ((elt_swapFun E x 0 q r _
      (by push_cast at h ⊢; omega)).trans ?_)) (congrArg (fun z => (-1 : ℤ) ^ (q + 1) • z)
      (congrArg _ ((elt_swapFun E x 0 (q + 1) r' _ (by push_cast at h ⊢; omega)).trans ?_)))
    · rw [show (-1 : ℤ) ^ (0 * q) = 1 by simp]
      exact one_smul ℤ _
    · rw [show (-1 : ℤ) ^ (0 * (q + 1)) = 1 by simp]
      exact one_smul ℤ _
  · refine (elt_d_zero_succ E.flip _ p r r' hr h (by push_cast at h ⊢; omega)
      (by push_cast at h ⊢; omega)).trans ?_
    refine Eq.trans ?_ (congrArg (fun z => (-1 : ℤ) ^ ((p + 1) * 0) • z)
      (elt_d_succ_zero E x p r r' hr _ (by push_cast at h ⊢; omega)
        (by push_cast at h ⊢; omega))).symm
    rw [show (-1 : ℤ) ^ ((p + 1) * 0) = 1 by simp]
    refine Eq.trans ?_ (one_smul ℤ _).symm
    refine congrArg₂ (· + ·) (congrArg _ ((elt_swapFun E x p 0 r _
      (by push_cast at h ⊢; omega)).trans ?_)) (congrArg (fun z => (-1 : ℤ) ^ (p + 1) • z)
      (congrArg _ ((elt_swapFun E x (p + 1) 0 r' _ (by push_cast at h ⊢; omega)).trans ?_)))
    · rw [show (-1 : ℤ) ^ (p * 0) = 1 by simp]
      exact one_smul ℤ _
    · rw [show (-1 : ℤ) ^ ((p + 1) * 0) = 1 by simp]
      exact one_smul ℤ _
  · refine (elt_d_succ_succ E.flip _ q p r r' hr h (by push_cast at h ⊢; omega)
      (by push_cast at h ⊢; omega) (by push_cast at h ⊢; omega)).trans ?_
    refine Eq.trans ?_ (congrArg (fun z => (-1 : ℤ) ^ ((p + 1) * (q + 1)) • z)
      (elt_d_succ_succ E x p q r r' hr _ (by push_cast at h ⊢; omega)
        (by push_cast at h ⊢; omega) (by push_cast at h ⊢; omega))).symm
    refine Eq.trans ?_ (swap_sign₁ p q _ _ _).symm
    refine congrArg₂ (· + ·) ?_ (congrArg (fun z => (-1 : ℤ) ^ (q + 1) • z)
      (congrArg₂ (· + ·) ?_ (congrArg (fun z => (-1 : ℤ) ^ (p + 1) • z) ?_)))
    · exact map_zsmul (((E.X (p + 1)).d q (q + 1)).f r).hom _ _
    · exact map_zsmul (((E.d p (p + 1)).f (q + 1)).f r).hom _ _
    · exact map_zsmul (((E.X (p + 1)).X (q + 1)).d r' r).hom _ _

/-- The total complex of a triple complex does not depend on the order of the two directions. -/
def flipIso : (inner E).productTotal ≅ (inner E.flip).productTotal where
  hom :=
    { f := fun n => AddCommGrpCat.ofHom (swapHom E n)
      comm' := fun n m hnm => by
        obtain rfl : n + 1 = m := hnm
        ext x
        exact swap_d E x }
  inv :=
    { f := fun n => AddCommGrpCat.ofHom (swapHom E.flip n)
      comm' := fun n m hnm => by
        obtain rfl : n + 1 = m := hnm
        ext x
        exact swap_d E.flip x }
  hom_inv_id := by
    ext n x
    exact swapFun_swapFun E x
  inv_hom_id := by
    ext n x
    exact swapFun_swapFun E.flip x

/-- **Fubini for acyclic complexes.** Let `E^{p,q}` be a triple complex. Assume that the total
complex of each `E^{p,•}` is acyclic, `p ≥ 0`, and that the total complex of each `E^{•,q}` is
acyclic for `q ≥ 1`. Then the total complex of `E^{•,0}` is acyclic. -/
theorem acyclic_flip_X_zero (hp : ∀ p, (productTotal (E.X p)).Acyclic)
    (hq : ∀ q, (productTotal (E.flip.X (q + 1))).Acyclic) :
    (productTotal (E.flip.X 0)).Acyclic := by
  have h1 : (inner E).productTotal.Acyclic := acyclic_productTotal hp
  have h2 : (inner E.flip).productTotal.Acyclic := fun i => (h1 i).of_iso (flipIso E)
  exact acyclic_X_zero h2 (acyclic_productTotal hq)

/-! ### Quasi-isomorphisms on the columns -/

/-- If only the first column is not zero, the total complex is the first column. -/
theorem isIso_toProductTotal_id (hK : ∀ p, IsZero (K.X (p + 1))) :
    IsIso (toProductTotal (𝟙 (K.X 0)) ((hK 0).eq_of_tgt _ _)) := by
  have hX (p : ℕ) (q : ℤ) (x : (K.X (p + 1)).X q) : x = 0 := by
    have hz : IsZero ((K.X (p + 1)).X q) :=
      (HomologicalComplex.eval AddCommGrpCat.{u} (ComplexShape.up ℤ) q).map_isZero (hK p)
    exact ConcreteCategory.congr_hom (hz.eq_of_src (𝟙 _) 0) x
  have h0 (n : ℤ) (x : (K.X 0).X n) (h : ((0 : ℕ) : ℤ) + n = n) :
      (toProductTotal (𝟙 (K.X 0)) ((hK 0).eq_of_tgt _ _)).f n x ⟨(0, n), h⟩ = x := by
    change (𝟙 (K.X 0) : K.X 0 ⟶ K.X 0).f n (((K.X 0).XIsoOfEq (rfl : n = n)).hom x) = _
    simp only [HomologicalComplex.XIsoOfEq_rfl, Iso.refl_hom]
    rfl
  have (n : ℤ) : IsIso ((toProductTotal (𝟙 (K.X 0)) ((hK 0).eq_of_tgt _ _)).f n) := by
    rw [ConcreteCategory.isIso_iff_bijective]
    refine ⟨fun x y hxy => ?_, fun y => ⟨y ⟨(0, n), by simp⟩, ?_⟩⟩
    · exact ((h0 n x (by simp)).symm.trans (congrFun hxy ⟨(0, n), by simp⟩)).trans
        (h0 n y (by simp))
    · funext ⟨⟨p, q⟩, h⟩
      rcases p with _ | p
      · obtain rfl : n = q := by push_cast at h; omega
        exact h0 n _ _
      · exact (hX p q _).trans (hX p q _).symm
  exact HomologicalComplex.Hom.isIso_of_components _

/-- If only the first two columns are not zero, the total complex is acyclic iff the differential
between them is a quasi-isomorphism. -/
theorem acyclic_iff_quasiIso_d (hK : ∀ p, IsZero (K.X (p + 2))) :
    K.productTotal.Acyclic ↔ QuasiIso (K.d 0 1) := by
  rw [acyclic_iff_quasiIso]
  have hi := isIso_toProductTotal_id (K := shift K) hK
  have h : toProductTotal (first K) (first_comp_d K) =
      first K ≫ toProductTotal (𝟙 ((shift K).X 0)) (IsZero.eq_of_tgt (hK 0) _ _) := by
    ext n x
    funext ⟨⟨p, q⟩, h⟩
    rcases p with _ | p
    · obtain rfl : n = q := by push_cast at h; omega
      change (first K).f n (((K.X 0).XIsoOfEq (rfl : n = n)).hom x) =
        HomologicalComplex.Hom.f (𝟙 ((shift K).X 0)) n
          ((((shift K).X 0).XIsoOfEq (rfl : n = n)).hom ((first K).f n x))
      simp only [HomologicalComplex.XIsoOfEq_rfl, Iso.refl_hom]
      rfl
    · rfl
  rw [h, quasiIso_iff_comp_right]
  rfl

section

variable {𝒜 : Type*} [Category 𝒜] [HasZeroMorphisms 𝒜] [HasZeroObject 𝒜] {A B : 𝒜}

open ZeroObject in
/-- The terms of the complex `A → B → 0 → 0 → ⋯`. -/
noncomputable def twoTermX (A B : 𝒜) : ℕ → 𝒜
  | 0 => A
  | 1 => B
  | _ + 2 => 0

/-- The differentials of the complex `A → B → 0 → 0 → ⋯`. -/
noncomputable def twoTermD (φ : A ⟶ B) : ∀ n : ℕ, twoTermX A B n ⟶ twoTermX A B (n + 1)
  | 0 => φ
  | _ + 1 => 0

/-- The complex `A → B → 0 → 0 → ⋯`. -/
noncomputable def twoTerm (φ : A ⟶ B) : CochainComplex 𝒜 ℕ :=
  CochainComplex.of (twoTermX A B) (twoTermD φ) (fun _ => comp_zero)

theorem twoTerm_d (φ : A ⟶ B) : (twoTerm φ).d 0 1 = φ :=
  CochainComplex.of_d (twoTermX A B) (twoTermD φ) 0

end

/-- If `φ : K → L` is a quasi-isomorphism on each column, then `Tot(K) → Tot(L)` is a
quasi-isomorphism. -/
theorem quasiIso_map (φ : K ⟶ L) (h : ∀ p, QuasiIso (φ.f p)) : QuasiIso (map φ) := by
  let E : TripleComplex.{u} := twoTerm φ
  have hz (p : ℕ) : IsZero (E.X (p + 2)) := isZero_zero _
  have hE : (inner E).productTotal.Acyclic := by
    refine fun i => HomologicalComplex.ExactAt.of_iso ?_ (flipIso E).symm
    refine acyclic_productTotal (fun q => ?_) i
    refine (acyclic_iff_quasiIso_d (K := E.flip.X q) fun p => ?_).2 ?_
    · exact (HomologicalComplex.eval _ _ q).map_isZero (hz p)
    · change QuasiIso ((E.d 0 1).f q)
      rw [show E.d 0 1 = φ from twoTerm_d φ]
      exact h q
  have := (acyclic_iff_quasiIso_d (K := inner E)
    fun p => (functor.{u}).map_isZero (hz p)).1 hE
  change QuasiIso ((functor.{u}).map (E.d 0 1)) at this
  rwa [show E.d 0 1 = φ from twoTerm_d φ] at this

/-- If `φ : K → L` is a quasi-isomorphism on each column, then `Tot(K)` is acyclic iff `Tot(L)`
is. -/
theorem acyclic_iff_of_quasiIso (φ : K ⟶ L) (h : ∀ p, QuasiIso (φ.f p)) :
    K.productTotal.Acyclic ↔ L.productTotal.Acyclic := by
  have := quasiIso_map φ h
  refine forall_congr' fun i => ?_
  rw [HomologicalComplex.exactAt_iff_isZero_homology,
    HomologicalComplex.exactAt_iff_isZero_homology]
  exact (asIso (HomologicalComplex.homologyMap (map φ) i)).isZero_iff

end HomologicalComplex₂.ProductTotal
