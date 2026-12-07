/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA4.ExposeIX.TorsionSheaves
import SGA.SGA4.ExposeVI.QuasiCompactExamples
import SGA.SGA4.ExposeVII.Cohomology
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Sweep.RefinedTorsionLocal
import StacksFrontier.CategoryTheory.Sites.Cohomology.Torsion.TorsionSheavesAndAdjunctions

/-!
# SGA 4, Exposé IX, 1.1 and 1.2: torsion sheaves on any site, for a set of primes

Let `L` be a set of primes. An abelian sheaf `F` on a site is an `L`-torsion sheaf if each section is killed, locally, by a
positive integer with all prime factors in `L` (`IsTorsionOn`).

* `isTorsionOn_iff`: `F` is an `L`-torsion sheaf if and only if it is a torsion sheaf and the multiplication by `ℓ` is an isomorphism for
  every prime `ℓ` outside `L`. Most statements for `L` follow from this and from the case of all primes.
* 1.1: SGA's definition with a colimit (`isTorsionOn_iff_isColimit`).
* 1.2 (i): `F` is the sheaf associated to a presheaf of `L`-torsion groups (`isTorsionOn_iff_isIso`, `IsTorsionOn.sheafify`).
* 1.2 (ii): sections on a quasi-compact object (`IsTorsionOn.exists_nsmul_eq_zero`).
* 1.2 (iii), first part, for a site with a family of quasi-compact objects (`isTorsionOn_of_forall`); second part on the étale site of a
  quasi-compact and quasi-separated scheme (`nonempty_isColimit_killedCocone_sheafH`).
* 1.2 (iv): inverse images, for any pair of adjoint functors (`IsTorsionOn.of_adjunction`); on the étale site `isTorsionFor_inverseImage`.
* 1.2 (v): higher direct images on the étale site (`isTorsionFor_higherDirectImage`).

In 1.2 (iii), second part, and in 1.2 (v) we assume "quasi-separated". SGA does not say it, but it is needed for `q = 1`.

Example, checked by hand, not in Lean. Let `T` be the set of natural numbers with one point `∞` added (compact space). Let `k` be an algebraically
closed field, and `A` the ring of locally constant functions from `T` to `k`. Let `W` be `Spec A` without the point `∞`. Glue two copies of `Spec A`
along `W`, and call the result `X`. It is quasi-compact. The group `H¹(X, ℚ/ℤ)` contains the group of all functions from `W` to `ℚ/ℤ`, modulo the
functions which are constant near `∞`. The function `n ↦ 1/n!` is not torsion there.
-/

universe w v u

open CategoryTheory Limits Opposite AlgebraicGeometry AlgebraicGeometry.Scheme
open Stacks.Torsion (IsLocallyAnnihilatedBy torsionSheafProperty)

namespace SGA.SGA4.ExposeIX

section Sites

variable {C : Type u} [Category.{v} C] (J : GrothendieckTopology C) (L : Set ℕ)

/-- IX.1.1, for a presheaf on a site: each section is killed, locally, by a positive integer with all prime factors in `L`. -/
def IsTorsionOn (P : Cᵒᵖ ⥤ AddCommGrpCat.{w}) : Prop := IsLocallyAnnihilatedBy J {n | IsNumberFor L n} P

theorem isTorsionFor_iff_isTorsionOn {X : Scheme.{u}} (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u + 1}) :
    IsTorsionFor L F ↔ IsTorsionOn X.smallEtaleTopology L F.obj := Iff.rfl

variable {J L}

/-- If `P` is `L`-torsion and `P ⟶ Q` is locally surjective, then `Q` is `L`-torsion. -/
theorem IsTorsionOn.of_isLocallySurjective {P Q : Cᵒᵖ ⥤ AddCommGrpCat.{w}} (η : P ⟶ Q) [Presheaf.IsLocallySurjective J η]
    (hP : IsTorsionOn J L P) : IsTorsionOn J L Q := by
  unfold IsTorsionOn at hP ⊢
  rw [Stacks.Torsion.isLocallyAnnihilatedBy_iff_annihilatorSieve_mem] at hP ⊢
  intro U y
  refine J.transitive (Presheaf.imageSieve_mem J η y) _ ?_
  intro V g hg
  obtain ⟨t, ht⟩ := hg
  refine J.superset_covering ?_ (hP V t)
  rintro W h ⟨n, hn, hkill⟩
  refine ⟨n, hn, ?_⟩
  rw [op_comp, Q.map_comp, CategoryTheory.comp_apply, ← ht, ← NatTrans.naturality_apply η h.op, ← map_nsmul, hkill, map_zero]

/-- A presheaf of `L`-torsion groups is `L`-torsion. -/
theorem isTorsionOn_of_forall_obj {P : Cᵒᵖ ⥤ AddCommGrpCat.{w}} (h : ∀ (U : C) (x : P.obj (op U)), ∃ n, IsNumberFor L n ∧ n • x = 0) :
    IsTorsionOn J L P := fun U x ↦
  ⟨⊤, J.top_mem U, fun V f _ ↦ h V (P.map f.op x)⟩

/-- IX.1.2 (iii), first part, "if": `F` is an `L`-torsion sheaf if each object has a covering by objects on which the sections are killed by integers with all
prime factors in `L`. -/
theorem isTorsionOn_of_forall {P : Cᵒᵖ ⥤ AddCommGrpCat.{w}} (S : Set C)
    (hS : ∀ U : C, ∃ R ∈ J U, ∀ (V : C) (f : V ⟶ U), R f → ∃ (W : C) (a : V ⟶ W) (b : W ⟶ U), W ∈ S ∧ a ≫ b = f)
    (h : ∀ U ∈ S, ∀ x : P.obj (op U), ∃ n, IsNumberFor L n ∧ n • x = 0) : IsTorsionOn J L P := fun U x ↦ by
  obtain ⟨R, hR, hRS⟩ := hS U
  refine ⟨R, hR, fun V f hf ↦ ?_⟩
  obtain ⟨W, a, b, hW, rfl⟩ := hRS V f hf
  obtain ⟨n, hn, hx⟩ := h W hW (P.map b.op x)
  refine ⟨n, hn, ?_⟩
  rw [op_comp, P.map_comp, CategoryTheory.comp_apply, ← map_nsmul, hx, map_zero]

/-- IX.1.2 (ii): if `F` is an `L`-torsion sheaf and the object `U` is quasi-compact, each section on `U` is killed by an integer with all prime
factors in `L`. -/
theorem IsTorsionOn.exists_nsmul_eq_zero {F : Sheaf J AddCommGrpCat.{w}} (hF : IsTorsionOn J L F.obj) {U : C} (hU : J.IsQuasiCompactObject U)
    (x : F.obj.obj (op U)) : ∃ n, IsNumberFor L n ∧ n • x = 0 := by
  obtain ⟨R, hR, h⟩ := hF U x
  obtain ⟨m, Y, f, hf, hY⟩ := SGA.SGA4.ExposeVI.isQuasiCompactObject_iff_sieve.1 hU R hR
  choose n hn hnx using fun i ↦ h (Y i) (f i) (hf i)
  refine ⟨∏ i, n i, .prod _ n fun i _ ↦ hn i, ?_⟩
  refine (Sheaf.isSeparated F) U _ hY _ _ ?_
  rintro V _ ⟨_, a, _, ⟨i⟩, rfl⟩
  have h₁ : F.obj.map (f i).op ((∏ i, n i) • x) = 0 := by
    obtain ⟨k, hk⟩ := Finset.dvd_prod_of_mem n (Finset.mem_univ i)
    rw [map_nsmul, hk, mul_nsmul, hnx, smul_zero]
  have h₂ : F.obj.map (a ≫ f i).op ((∏ i, n i) • x) = 0 := by
    rw [op_comp, Functor.map_comp, ConcreteCategory.comp_apply, h₁, map_zero]
  rw [map_zero]
  exact h₂

end Sites

section Criterion

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C} {L : Set ℕ} [HasSheafify J AddCommGrpCat.{w}]

omit [HasSheafify J AddCommGrpCat.{w}] in
theorem nsmul_hom_app_apply {F G : Sheaf J AddCommGrpCat.{w}} (g : F ⟶ G) (n : ℕ) {U : Cᵒᵖ} (x : F.obj.obj U) :
    (n • g).hom.app U x = n • g.hom.app U x := by
  let E := sheafToPresheaf J AddCommGrpCat.{w} ⋙ (evaluation Cᵒᵖ AddCommGrpCat.{w}).obj U
  change (E.map (n • g)) x = n • (E.map g) x
  rw [E.map_nsmul]
  rfl

omit [HasSheafify J AddCommGrpCat.{w}] in
theorem nsmul_id_hom_app_apply {F : Sheaf J AddCommGrpCat.{w}} (n : ℕ) {U : Cᵒᵖ} (x : F.obj.obj U) :
    (n • 𝟙 F).hom.app U x = n • x := nsmul_hom_app_apply (𝟙 F) n x

omit [HasSheafify J AddCommGrpCat.{w}] in
/-- A section which is locally zero is zero. -/
theorem section_eq_zero_of_local {F : Sheaf J AddCommGrpCat.{w}} {U : C} (x : F.obj.obj (op U)) {R : Sieve U} (hR : R ∈ J U)
    (h : ∀ (V : C) (f : V ⟶ U), R f → F.obj.map f.op x = 0) : x = 0 := by
  refine (Sheaf.isSeparated F) U R hR _ _ fun V f hf ↦ ?_
  rw [map_zero]
  exact h V f hf

/-- If the multiplication by the primes outside `L` is injective, then a section killed by `m > 0` is killed by an integer with all prime factors in `L`. -/
theorem exists_isNumberFor_nsmul_eq_zero {A : Type*} [AddCommGroup A] (hA : ∀ ℓ : ℕ, ℓ.Prime → ℓ ∉ L → ∀ x : A, ℓ • x = 0 → x = 0) (x : A) :
    ∀ m : ℕ, 0 < m → m • x = 0 → ∃ n, IsNumberFor L n ∧ n • x = 0 := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro hm hx
    by_cases h : IsNumberFor L m
    · exact ⟨m, h, hx⟩
    · obtain ⟨ℓ, hℓ, ⟨k, rfl⟩, hL⟩ : ∃ ℓ : ℕ, ℓ.Prime ∧ ℓ ∣ m ∧ ℓ ∉ L := by
        by_contra hc
        push Not at hc
        exact h ⟨hm, hc⟩
      have hk : 0 < k := Nat.pos_of_mul_pos_left hm
      refine ih k ?_ hk (hA ℓ hℓ hL (k • x) ?_)
      · exact lt_mul_of_one_lt_left hk hℓ.one_lt
      · rw [smul_smul]
        exact hx

/-- `F` is an `L`-torsion sheaf if and only if it is a torsion sheaf and the multiplication by `ℓ` on `F` is an isomorphism for each prime `ℓ` outside `L`. -/
theorem isTorsionOn_iff (F : Sheaf J AddCommGrpCat.{w}) : IsTorsionOn J L F.obj ↔
    torsionSheafProperty J F ∧ ∀ ℓ : ℕ, ℓ.Prime → ℓ ∉ L → IsIso (ℓ • 𝟙 F) := by
  refine ⟨fun h ↦ ⟨fun U x ↦ ?_, fun ℓ hℓ hL ↦ ?_⟩, fun ⟨h, hL⟩ U x ↦ ?_⟩
  · obtain ⟨R, hR, hx⟩ := h U x
    refine ⟨R, hR, fun V f hf ↦ ?_⟩
    obtain ⟨n, hn, e⟩ := hx V f hf
    exact ⟨n, hn.1, e⟩
  · -- near each point, some integer `n` prime to `ℓ` kills the section
    have hcop (n : ℕ) (hn : IsNumberFor L n) : ℓ.Coprime n :=
      (Nat.Prime.coprime_iff_not_dvd hℓ).2 fun hd ↦ hL (hn.2 ℓ hℓ hd)
    have hbez (n : ℕ) (hn : IsNumberFor L n) {A : Type w} [AddCommGroup A] (x : A) (hx : n • x = 0) :
        x = ℓ • ((Nat.gcdA ℓ n) • x) := by
      have e := Nat.gcd_eq_gcd_ab ℓ n
      rw [(hcop n hn).gcd_eq_one] at e
      have e₁ : ((1 : ℕ) : ℤ) • x = x := by rw [Nat.cast_one, one_smul]
      have e₂ : (n : ℤ) • x = 0 := by rw [natCast_zsmul, hx]
      rw [e, add_smul, mul_comm (n : ℤ), mul_smul _ (n : ℤ), e₂, smul_zero, add_zero, mul_smul, natCast_zsmul] at e₁
      exact e₁.symm
    have hmono : Mono (ℓ • 𝟙 F) := by
      refine Sheaf.mono_of_injective _ fun U ↦ ?_
      rw [injective_iff_map_eq_zero]
      intro x hx
      rw [nsmul_id_hom_app_apply] at hx
      obtain ⟨R, hR, hxR⟩ := h U.unop x
      refine section_eq_zero_of_local x hR fun V f hf ↦ ?_
      obtain ⟨n, hn, e⟩ := hxR V f hf
      rw [hbez n hn _ e, smul_comm, ← map_nsmul, hx, map_zero, smul_zero]
    have hepi : Epi (ℓ • 𝟙 F) := by
      have : Sheaf.IsLocallySurjective (ℓ • 𝟙 F) := ⟨fun {U} x ↦ ?_⟩
      · exact Sheaf.epi_of_isLocallySurjective _
      obtain ⟨R, hR, hxR⟩ := h U x
      refine J.superset_covering (fun V f hf ↦ ?_) hR
      obtain ⟨n, hn, e⟩ := hxR V f hf
      refine ⟨(Nat.gcdA ℓ n) • F.obj.map f.op x, ?_⟩
      exact (nsmul_id_hom_app_apply ℓ _).trans (hbez n hn _ e).symm
    exact isIso_of_mono_of_epi _
  · obtain ⟨R, hR, hx⟩ := h U x
    refine ⟨R, hR, fun V f hf ↦ ?_⟩
    obtain ⟨m, hm, e⟩ := hx V f hf
    refine exists_isNumberFor_nsmul_eq_zero (fun ℓ hℓ hℓL y hy ↦ ?_) _ m hm e
    have := hL ℓ hℓ hℓL
    have hiso : IsIso ((sheafToPresheaf J AddCommGrpCat.{w} ⋙ (evaluation Cᵒᵖ AddCommGrpCat.{w}).obj (op V)).map (ℓ • 𝟙 F)) := inferInstance
    have hmono : Mono ((ℓ • 𝟙 F).hom.app (op V)) := hiso.mono_of_iso
    refine (AddCommGrpCat.mono_iff_injective ((ℓ • 𝟙 F).hom.app (op V))).1 hmono ?_
    rw [map_zero]
    exact (nsmul_id_hom_app_apply ℓ y).trans hy

/-- An additive functor which sends an `L`-torsion sheaf to a torsion sheaf sends it to an `L`-torsion sheaf. -/
theorem IsTorsionOn.map {D : Type*} [Category* D] {K : GrothendieckTopology D} [HasSheafify K AddCommGrpCat.{w}]
    {F : Sheaf J AddCommGrpCat.{w}} (hF : IsTorsionOn J L F.obj) (Φ : Sheaf J AddCommGrpCat.{w} ⥤ Sheaf K AddCommGrpCat.{w}) [Φ.Additive]
    (hΦ : torsionSheafProperty K (Φ.obj F)) : IsTorsionOn K L (Φ.obj F).obj := by
  refine (isTorsionOn_iff _).2 ⟨hΦ, fun ℓ hℓ hL ↦ ?_⟩
  have := ((isTorsionOn_iff _).1 hF).2 ℓ hℓ hL
  have h : IsIso (Φ.map (ℓ • 𝟙 F)) := inferInstance
  rwa [Φ.map_nsmul, Φ.map_id] at h

/-- IX.1.2 (iv), in general: a left adjoint functor between categories of abelian sheaves keeps `L`-torsion sheaves. (For a morphism of topoi, the functor
is the inverse image.) -/
theorem IsTorsionOn.of_adjunction {D : Type*} [Category* D] {K : GrothendieckTopology D} [HasSheafify K AddCommGrpCat.{w}]
    [K.WEqualsLocallyBijective AddCommGrpCat.{w}] {F : Sheaf J AddCommGrpCat.{w}} (hF : IsTorsionOn J L F.obj)
    {Φ : Sheaf J AddCommGrpCat.{w} ⥤ Sheaf K AddCommGrpCat.{w}} {R : Sheaf K AddCommGrpCat.{w} ⥤ Sheaf J AddCommGrpCat.{w}} [R.Additive]
    (adj : Φ ⊣ R) : IsTorsionOn K L (Φ.obj F).obj :=
  have : Φ.Additive := adj.left_adjoint_additive
  hF.map Φ (Stacks.Torsion.torsionSheafProperty_obj_of_adjunction adj ((isTorsionOn_iff _).1 hF).1)

/-- IX.1.2 (i), "if": the sheaf associated to a presheaf of `L`-torsion groups is an `L`-torsion sheaf. -/
theorem IsTorsionOn.sheafify [J.WEqualsLocallyBijective AddCommGrpCat.{w}] {P : Cᵒᵖ ⥤ AddCommGrpCat.{w}} (hP : IsTorsionOn J L P) :
    IsTorsionOn J L ((presheafToSheaf J AddCommGrpCat.{w}).obj P).obj :=
  hP.of_isLocallySurjective (CategoryTheory.toSheafify J P)

/-- The elements of an abelian group killed by an integer with all prime factors in `L`. -/
def torsionSubgroupFor (L : Set ℕ) (A : Type*) [AddCommGroup A] : AddSubgroup A where
  carrier := {x | ∃ n, IsNumberFor L n ∧ n • x = 0}
  zero_mem' := ⟨1, .one L, smul_zero _⟩
  add_mem' := by
    rintro x y ⟨m, hm, hx⟩ ⟨n, hn, hy⟩
    exact ⟨m * n, hm.mul hn, by rw [smul_add, mul_comm, mul_smul, hx, mul_comm, mul_smul, hy, smul_zero, smul_zero, add_zero]⟩
  neg_mem' := by
    rintro x ⟨m, hm, hx⟩
    exact ⟨m, hm, by rw [smul_neg, hx, neg_zero]⟩

/-- The presheaf of the sections killed by integers with all prime factors in `L`. -/
def torsionPresheafFor (L : Set ℕ) (P : Cᵒᵖ ⥤ AddCommGrpCat.{w}) : Cᵒᵖ ⥤ AddCommGrpCat.{w} where
  obj U := AddCommGrpCat.of (torsionSubgroupFor L (P.obj U))
  map {U V} f := AddCommGrpCat.ofHom (((P.map f).hom.comp (torsionSubgroupFor L (P.obj U)).subtype).codRestrict (torsionSubgroupFor L (P.obj V))
    fun x ↦ by
      obtain ⟨n, hn, hx⟩ := x.2
      exact ⟨n, hn, ((map_nsmul (P.map f).hom n x.1).symm.trans (congrArg (P.map f).hom hx)).trans (map_zero _)⟩)
  map_id U := by
    ext (x : torsionSubgroupFor L (P.obj U))
    have h : P.map (𝟙 U) x.1 = x.1 := ConcreteCategory.congr_hom (P.map_id U) x.1
    exact congrArg (Subtype.val : torsionSubgroupFor L (P.obj U) → _) (Subtype.ext h : _ = x)
  map_comp f g := by
    ext (x : torsionSubgroupFor L (P.obj _))
    exact ConcreteCategory.congr_hom (P.map_comp f g) x.1

/-- The inclusion of the presheaf of torsion sections. -/
def torsionPresheafForι (L : Set ℕ) (P : Cᵒᵖ ⥤ AddCommGrpCat.{w}) : torsionPresheafFor L P ⟶ P where
  app U := AddCommGrpCat.ofHom (torsionSubgroupFor L (P.obj U)).subtype
  naturality U V f := by
    ext x
    rfl

/-- IX.1.2 (i): `F` is an `L`-torsion sheaf if and only if it is the sheaf associated to a presheaf of `L`-torsion groups, namely to the presheaf of its
torsion sections. -/
theorem isTorsionOn_iff_isIso [J.WEqualsLocallyBijective AddCommGrpCat.{w}] (F : Sheaf J AddCommGrpCat.{w}) : IsTorsionOn J L F.obj ↔
    IsIso ((presheafToSheaf J AddCommGrpCat.{w}).map (torsionPresheafForι L F.obj)) := by
  have hP : IsTorsionOn J L (torsionPresheafFor L F.obj) := isTorsionOn_of_forall_obj fun U x ↦ by
    obtain ⟨n, hn, hx⟩ := x.2
    exact ⟨n, hn, Subtype.ext hx⟩
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have h₁ : Presheaf.IsLocallyInjective J (torsionPresheafForι L F.obj) :=
      Presheaf.isLocallyInjective_of_injective J _ fun U ↦ Subtype.val_injective
    have h₂ : Presheaf.IsLocallySurjective J (torsionPresheafForι L F.obj) := ⟨fun {U} x ↦ by
      obtain ⟨R, hR, hx⟩ := h U x
      exact J.superset_covering (fun V f hf ↦ ⟨⟨F.obj.map f.op x, hx V f hf⟩, rfl⟩) hR⟩
    exact (J.W_iff (torsionPresheafForι L F.obj)).1 (J.W_of_isLocallyBijective _)
  · have e : (presheafToSheaf J AddCommGrpCat.{w}).obj (torsionPresheafFor L F.obj) ≅ F :=
      asIso ((presheafToSheaf J AddCommGrpCat.{w}).map (torsionPresheafForι L F.obj)) ≪≫ asIso ((sheafificationAdjunction J AddCommGrpCat.{w}).counit.app F)
    have : IsIso ((sheafToPresheaf J AddCommGrpCat.{w}).map e.hom) := inferInstance
    exact (hP.sheafify).of_isLocallySurjective ((sheafToPresheaf J AddCommGrpCat.{w}).map e.hom)

end Criterion

section Colimit

variable (L : Set ℕ)

/-- The integers with all prime factors in `L`, in a given universe, ordered by divisibility. -/
structure NumberFor (L : Set ℕ) : Type w where
  val : ℕ
  isNumberFor : IsNumberFor L val

instance : Preorder (NumberFor.{w} L) where
  le m n := m.val ∣ n.val
  le_refl m := dvd_refl m.val
  le_trans _ _ _ := dvd_trans

instance : Nonempty (NumberFor.{w} L) := ⟨⟨1, .one L⟩⟩

instance : IsDirectedOrder (NumberFor.{w} L) where
  directed m n := ⟨⟨m.val * n.val, m.isNumberFor.mul n.isNumberFor⟩, dvd_mul_right _ _, dvd_mul_left _ _⟩

variable {A : Type*} [Category* A] [Abelian A] (F : A)

/-- The subobjects `ₙF` of `F` killed by the integers `n` with all prime factors in `L`. -/
noncomputable def killedSubobjects : NumberFor.{w} L ⥤ A where
  obj n := kernel (n.val • 𝟙 F)
  map {m n} h := kernel.lift _ (kernel.ι (m.val • 𝟙 F)) (by
    obtain ⟨c, hc⟩ := show m.val ∣ n.val from h.le
    have h₀ : m.val • kernel.ι (m.val • 𝟙 F) = 0 := by
      simpa [Preadditive.comp_nsmul] using kernel.condition (m.val • 𝟙 F)
    rw [Preadditive.comp_nsmul, Category.comp_id, hc, mul_nsmul, h₀, smul_zero])
  map_id n := by
    apply (cancel_mono (kernel.ι (n.val • 𝟙 F))).1
    simp
  map_comp f g := by
    apply (cancel_mono (kernel.ι _)).1
    simp

/-- The inclusions of the `ₙF`. -/
noncomputable def killedCocone : Cocone (killedSubobjects.{w} L F) where
  pt := F
  ι := { app n := kernel.ι (n.val • 𝟙 F)
         naturality _ _ _ := by simp [killedSubobjects] }

/-- The multiplication by `n` is zero on `ₙF`. -/
theorem nsmul_id_killedSubobjects (n : NumberFor.{w} L) : n.val • 𝟙 ((killedSubobjects.{w} L F).obj n) = 0 := by
  change n.val • 𝟙 (kernel (n.val • 𝟙 F)) = 0
  apply (cancel_mono (kernel.ι (n.val • 𝟙 F))).1
  have h₀ := kernel.condition (n.val • 𝟙 F)
  rw [Preadditive.comp_nsmul, Category.comp_id] at h₀
  simpa [Preadditive.nsmul_comp] using h₀

variable {L} {C : Type u} [Category.{v} C] {J : GrothendieckTopology C} [HasSheafify J AddCommGrpCat.{w}]

/-- The subsheaf `ₙF` is an `L`-torsion sheaf. -/
theorem isTorsionOn_killedSubobjects (F : Sheaf J AddCommGrpCat.{w}) (n : NumberFor.{w} L) :
    IsTorsionOn J L ((killedSubobjects.{w} L F).obj n).obj := fun U x ↦ ⟨⊤, J.top_mem U, fun V f _ ↦ ⟨n.val, n.isNumberFor, by
  have h := nsmul_id_hom_app_apply n.val (((killedSubobjects.{w} L F).obj n).obj.map f.op x)
  rw [nsmul_id_killedSubobjects] at h
  exact h.symm⟩⟩

/-- A section killed by `n` comes from `ₙF`. -/
theorem exists_killedCocone_app_eq {F : Sheaf J AddCommGrpCat.{w}} (n : NumberFor.{w} L) {U : C} (x : F.obj.obj (op U)) (hx : n.val • x = 0) :
    ∃ y, ((killedCocone.{w} L F).ι.app n).hom.app (op U) y = x := by
  let E := sheafToPresheaf J AddCommGrpCat.{w} ⋙ (evaluation Cᵒᵖ AddCommGrpCat.{w}).obj (op U)
  have hE : PreservesFiniteLimits E := comp_preservesFiniteLimits _ _
  have hex : (ShortComplex.mk (E.map (kernel.ι (n.val • 𝟙 F))) (E.map (n.val • 𝟙 F)) (by
      rw [← E.map_comp, kernel.condition, E.map_zero])).Exact :=
    ((ShortComplex.exact_kernel (n.val • 𝟙 F)).map_of_mono_of_preservesKernel E inferInstance inferInstance)
  refine ((ShortComplex.ab_exact_iff _).1 hex) x ?_
  exact (nsmul_id_hom_app_apply n.val x).trans hx

/-- IX.1.1, SGA's definition: `F` is an `L`-torsion sheaf if and only if it is the colimit of its subsheaves `ₙF`, for the integers `n` with all prime
factors in `L`. (For a site whose abelian sheaves form a Grothendieck category, for example a small site.) -/
theorem isTorsionOn_iff_isColimit [J.WEqualsLocallyBijective AddCommGrpCat.{w}] [IsGrothendieckAbelian.{w} (Sheaf J AddCommGrpCat.{w})]
    (F : Sheaf J AddCommGrpCat.{w}) : IsTorsionOn J L F.obj ↔ Nonempty (IsColimit (killedCocone.{w} L F)) := by
  constructor
  · intro hF
    let D := killedSubobjects.{w} L F
    let d : colimit D ⟶ F := colimit.desc D (killedCocone.{w} L F)
    have hd (n : NumberFor.{w} L) : colimit.ι D n ≫ d = kernel.ι (n.val • 𝟙 F) := colimit.ι_desc _ _
    -- `d` is a monomorphism, because filtered colimits are exact
    let τ : D ⟶ (Functor.const _).obj F := (killedCocone.{w} L F).ι
    have hτ : Mono τ := by
      have (n : NumberFor.{w} L) : Mono (τ.app n) := inferInstanceAs (Mono (kernel.ι (n.val • 𝟙 F)))
      exact NatTrans.mono_of_mono_app _
    have hmono : Mono d := by
      have h₁ : Mono (colim.map τ) := Functor.map_mono _ _
      have : IsConnected (NumberFor.{w} L) := IsFiltered.isConnected _
      let e := (colimit.isColimit ((Functor.const (NumberFor.{w} L)).obj F)).coconePointUniqueUpToIso (isColimitConstCocone (NumberFor.{w} L) F)
      have h₂ : d = colim.map τ ≫ e.hom := by
        refine colimit.hom_ext fun n ↦ ?_
        have h₃ : colimit.ι ((Functor.const (NumberFor.{w} L)).obj F) n ≫ e.hom = 𝟙 F :=
          IsColimit.comp_coconePointUniqueUpToIso_hom _ _ n
        have h₄ : colimit.ι D n ≫ colim.map τ = τ.app n ≫ colimit.ι ((Functor.const (NumberFor.{w} L)).obj F) n := ι_colimMap τ n
        have h₅ : colimit.ι D n ≫ colim.map τ ≫ e.hom = τ.app n := by
          rw [← Category.assoc, h₄, Category.assoc]
          exact (congrArg (τ.app n ≫ ·) h₃).trans (Category.comp_id _)
        exact (hd n).trans h₅.symm
      rw [h₂]
      exact @mono_comp _ _ _ _ _ (colim.map τ) h₁ e.hom e.isIso_hom.mono_of_iso
    have hepi : Epi d := by
      have : Sheaf.IsLocallySurjective d := ⟨fun {U} x ↦ ?_⟩
      · exact Sheaf.epi_of_isLocallySurjective _
      obtain ⟨R, hR, hx⟩ := hF U x
      refine J.superset_covering (fun V f hf ↦ ?_) hR
      obtain ⟨n, hn, e⟩ := hx V f hf
      obtain ⟨y, hy⟩ := exists_killedCocone_app_eq (L := L) ⟨n, hn⟩ _ e
      refine ⟨(colimit.ι D ⟨n, hn⟩).hom.app (op V) y, Eq.trans ?_ hy⟩
      have h := ConcreteCategory.congr_hom (congr_app ((sheafToPresheaf J AddCommGrpCat.{w}).congr_map (hd ⟨n, hn⟩)) (op V)) y
      exact h
    have : IsIso d := isIso_of_mono_of_epi _
    have hd' : IsIso ((colimit.isColimit D).desc (killedCocone.{w} L F)) := this
    exact ⟨IsColimit.ofPointIso (colimit.isColimit D)⟩
  · rintro ⟨hc⟩
    refine (isTorsionOn_iff F).2 ⟨?_, fun ℓ hℓ hL ↦ ?_⟩
    · refine (Stacks.Torsion.torsionSheafProperty_iff_forall_eq_zero J F).2 fun G hG g ↦ hc.hom_ext fun n ↦ ?_
      refine Eq.trans ?_ (comp_zero (f := (killedCocone.{w} L F).ι.app n)).symm
      exact Stacks.Torsion.eq_zero_of_torsionSheafProperty J ((isTorsionOn_iff _).1 (isTorsionOn_killedSubobjects F n)).1 hG _
    · have hiso (n : NumberFor.{w} L) : IsIso (ℓ • 𝟙 ((killedSubobjects.{w} L F).obj n)) :=
        ((isTorsionOn_iff _).1 (isTorsionOn_killedSubobjects F n)).2 ℓ hℓ hL
      let α : killedSubobjects.{w} L F ⟶ killedSubobjects.{w} L F := ℓ • 𝟙 (killedSubobjects.{w} L F)
      have hα (n : NumberFor.{w} L) : α.app n = ℓ • 𝟙 ((killedSubobjects.{w} L F).obj n) := by
        simp only [α, NatTrans.app_nsmul, NatTrans.id_app]
      have : ∀ n, IsIso (α.app n) := fun n ↦ by
        rw [hα]
        exact hiso n
      have : IsIso α := NatIso.isIso_of_isIso_app α
      have e : (IsColimit.coconePointsIsoOfNatIso hc hc (asIso α)).hom = ℓ • 𝟙 F := hc.hom_ext fun n ↦ by
        rw [IsColimit.comp_coconePointsIsoOfNatIso_hom, asIso_hom, hα, Preadditive.nsmul_comp, Category.id_comp]
        exact ((Preadditive.comp_nsmul _ _ _).trans (congrArg (ℓ • ·) (Category.comp_id _))).symm
      exact e ▸ (IsColimit.coconePointsIsoOfNatIso hc hc (asIso α)).isIso_hom

end Colimit

section Etale

variable {X Y : Scheme.{u}} {L : Set ℕ}

/-- IX.1.2 (iii), second part: for `X` quasi-compact and quasi-separated, and an `L`-torsion sheaf `F`, the group `H^q(X, F)` is the colimit of the groups
`H^q(X, ₙF)`. SGA does not say "quasi-separated". (For an étale `U ⟶ X` in place of `X`, use the restriction of `F` to `U`.) -/
theorem nonempty_isColimit_killedCocone_sheafH [CompactSpace X] [QuasiSeparatedSpace X] (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u + 1})
    (hF : IsTorsionFor L F) (q : ℕ) :
    Nonempty (IsColimit ((Sheaf.functorH.{u + 1, u + 1} X.smallEtaleTopology q).mapCocone (killedCocone.{u + 1} L F))) := by
  obtain ⟨hc⟩ := (isTorsionOn_iff_isColimit F).1 hF
  have := SGA.SGA4.ExposeVII.preservesColimitsOfShape_sheafH X q (NumberFor.{u + 1} L)
  exact ⟨isColimitOfPreserves _ hc⟩

variable (f : X ⟶ Y)

/-- IX.1.2 (iv): the inverse image of an `L`-torsion sheaf is an `L`-torsion sheaf. -/
theorem isTorsionFor_inverseImage (G : Sheaf Y.smallEtaleTopology AddCommGrpCat.{u + 1}) (hG : IsTorsionFor L G) :
    IsTorsionFor L ((etalePullbackAb f).obj G) :=
  IsTorsionOn.map hG (etalePullbackAb f) (torsion_inverseImage f G ((isTorsionOn_iff G).1 hG).1)

/-- IX.1.2 (v): if `f` is quasi-compact and quasi-separated, the higher direct images of an `L`-torsion sheaf are `L`-torsion sheaves. SGA does not say
"quasi-separated". -/
theorem isTorsionFor_higherDirectImage [QuasiCompact f] [QuasiSeparated f] (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u + 1})
    (hF : IsTorsionFor L F) (q : ℕ) : IsTorsionFor L ((etaleHigherDirectImage f q).obj F) :=
  IsTorsionOn.map hF (etaleHigherDirectImage f q) (torsion_higherDirectImage f F ((isTorsionOn_iff F).1 hF).1 q)

end Etale

end SGA.SGA4.ExposeIX
