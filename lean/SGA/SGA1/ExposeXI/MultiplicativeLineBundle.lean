/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import Mathlib.CategoryTheory.Monoidal.Cartesian.Grp
import SGA.SGA1.ExposeXI.TorsorPoints

/-!
# SGA 1, Exposé XI.6.11: multiplicative line bundles on a product

Let `L` be a torsor under a commutative sheaf of groups `M` (a line bundle, if `M = 𝔾_m`) on `S × D`, where `D` is a
commutative group. We write `L.at s d` for the points of `L` over `(s, d)`.

* `MulData L`: products `L.at s d → L.at s d' → L.at s (d d')`, compatible with `M`.
* `MulData.exists_normalized`: if `L` has a section `σ` on `s₀ × D`, the product can be changed so that `σ d σ d' = σ (d d')`.
* `MulData.assoc`, `MulData.comm`: after this change, the product is associative and commutative. Here we suppose that every
  section of `M` over `S × N` comes from `N`, for `N = D × D` and `N = D × (D × D)`.
-/

universe w v u

open CategoryTheory Opposite MonoidalCategory CartesianMonoidalCategory MonObj

namespace SGA.SGA1.ExposeXI

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C] {J : GrothendieckTopology C} {M : Cᵒᵖ ⥤ GrpCat.{w}}
  {S D : C} [GrpObj D]

namespace OverTorsor

variable (L : OverTorsor J M (S ⊗ D))

/-- The points of `L` over `(s, d)`. -/
abbrev «at» {T : C} (s : T ⟶ S) (d : T ⟶ D) : Type w := L.pt (lift s d)

/-- The restriction of points of `L` along `a : T' ⟶ T`. -/
abbrev resAt {T T' : C} {s : T ⟶ S} {d : T ⟶ D} {s' : T' ⟶ S} {d' : T' ⟶ D} (a : T' ⟶ T) (hs : a ≫ s = s')
    (hd : a ≫ d = d') (x : L.at s d) : L.at s' d' :=
  L.res a (by rw [comp_lift, hs, hd]) x

variable {L} in
omit [GrpObj D] in
lemma resAt_smul {T T' : C} {s : T ⟶ S} {d : T ⟶ D} {s' : T' ⟶ S} {d' : T' ⟶ D} (a : T' ⟶ T) (hs : a ≫ s = s')
    (hd : a ≫ d = d') (g : M.obj (op T)) (x : L.at s d) : L.resAt a hs hd (g • x) = M.map a.op g • L.resAt a hs hd x :=
  res_smul _ _ _ _

/-- Products `L.at s d → L.at s d' → L.at s (d d')`, compatible with the action of `M`. -/
structure MulData where
  /-- The product. -/
  mul {T : C} (s : T ⟶ S) {d d' e : T ⟶ D} (h : d * d' = e) (x : L.at s d) (y : L.at s d') : L.at s e
  mul_res {T T' : C} (a : T' ⟶ T) {s : T ⟶ S} {d d' e : T ⟶ D} (h : d * d' = e) {s' : T' ⟶ S} {d₁ d₁' e₁ : T' ⟶ D}
    (hs : a ≫ s = s') (hd : a ≫ d = d₁) (hd' : a ≫ d' = d₁') (he : a ≫ e = e₁) (h₁ : d₁ * d₁' = e₁) (x : L.at s d)
    (y : L.at s d') : L.resAt a hs he (mul s h x y) = mul s' h₁ (L.resAt a hs hd x) (L.resAt a hs hd' y)
  smul_mul {T : C} {s : T ⟶ S} {d d' e : T ⟶ D} (h : d * d' = e) (g g' : M.obj (op T)) (x : L.at s d) (y : L.at s d') :
    mul s h (g • x) (g' • y) = (g * g') • mul s h x y

variable {L}

namespace MulData

variable (μL : L.MulData) (hM : Presieve.IsSheaf J (M ⋙ CategoryTheory.forget GrpCat))
  (hMc : PresheafOfGroups.IsCommutative M) {s₀ : 𝟙_ C ⟶ S} (σ : L.at (toUnit D ≫ s₀) (𝟙 D))

omit [GrpObj D] in
/-- The value of the section `σ` at a point of `D`. -/
def sectionAt (σ : L.at (toUnit D ≫ s₀) (𝟙 D)) {T : C} {s : T ⟶ S} (hs : s = toUnit T ≫ s₀) (d : T ⟶ D) : L.at s d :=
  L.resAt d (by rw [← Category.assoc, comp_toUnit, hs]) (Category.comp_id d) σ

omit [GrpObj D] in
lemma res_sectionAt {T T' : C} (a : T' ⟶ T) {s : T ⟶ S} (hs : s = toUnit T ≫ s₀) {d : T ⟶ D} {s' : T' ⟶ S} {d' : T' ⟶ D}
    (hs' : a ≫ s = s') (hd : a ≫ d = d') (hs'' : s' = toUnit T' ≫ s₀) :
    L.resAt a hs' hd (sectionAt σ hs d) = sectionAt σ hs'' d' := by
  subst hd
  exact res_res _ _ _ _ _ _

/-- The product is normalized if `σ d σ d' = σ (d d')`. -/
def IsNormalized : Prop := ∀ ⦃T : C⦄ {s : T ⟶ S} (hs : s = toUnit T ≫ s₀) (d d' e : T ⟶ D) (h : d * d' = e),
  μL.mul s h (sectionAt σ hs d) (sectionAt σ hs d') = sectionAt σ hs e

include μL hMc in
/-- The product can be changed so that it is normalized. -/
theorem exists_normalized : ∃ μL' : L.MulData, μL'.IsNormalized σ := by
  have hfs : fst D D * snd D D = fst D D * snd D D := rfl
  obtain ⟨v, hv⟩ := exists_smul (μL.mul (toUnit (D ⊗ D) ≫ s₀) hfs (sectionAt σ rfl (fst D D)) (sectionAt σ rfl (snd D D)))
    (sectionAt σ rfl (fst D D * snd D D))
  have hs (T : C) (d d' : T ⟶ D) : lift d d' ≫ toUnit (D ⊗ D) ≫ s₀ = toUnit T ≫ s₀ := by
    rw [← Category.assoc, comp_toUnit]
  refine ⟨
    { mul {T} s {d d' e} h x y := M.map (lift d d').op v • μL.mul s h x y
      mul_res {T T'} a {s d d' e} h {s' d₁ d₁' e₁} hs hd hd' he h₁ x y := by
        rw [resAt_smul, μL.mul_res a h hs hd hd' he h₁]
        subst hd hd'
        rw [← comp_lift, op_comp, M.map_comp]
        rfl
      smul_mul {T s d d' e} h g g' x y := by
        rw [μL.smul_mul, smul_smul, smul_smul, hMc] }, fun T s hs' d d' e h ↦ ?_⟩
  change M.map (lift d d').op v • μL.mul s h _ _ = _
  have he : lift d d' ≫ (fst D D * snd D D) = e := by rw [MonObj.comp_mul, lift_fst, lift_snd, h]
  have hs'' : lift d d' ≫ toUnit (D ⊗ D) ≫ s₀ = s := by rw [hs T d d', hs']
  have := congrArg (L.resAt (lift d d') hs'' he) hv
  rw [resAt_smul, μL.mul_res (lift d d') hfs hs'' (lift_fst _ _) (lift_snd _ _) he h,
    res_sectionAt σ (lift d d') rfl hs'' (lift_fst _ _) hs', res_sectionAt σ (lift d d') rfl hs'' (lift_snd _ _) hs',
    res_sectionAt σ (lift d d') rfl hs'' he hs'] at this
  exact this

include hM hMc in
/-- A normalized product is commutative, if all sections of `M` over `S × (D × D)` come from `D × D`. -/
theorem comm [BraidedCategory C] [IsCommMonObj D] (hn : μL.IsNormalized σ)
    (hS : ∀ f : M.obj (op (S ⊗ (D ⊗ D))), ∃ f₀, f = M.map (snd S (D ⊗ D)).op f₀) {T : C} (s : T ⟶ S) {d d' e : T ⟶ D}
    (h : d * d' = e) (h' : d' * d = e) (x : L.at s d) (y : L.at s d') : μL.mul s h x y = μL.mul s h' y x := by
  have hc {T : C} (d d' : T ⟶ D) : d * d' = d' * d := by
    let _ := Hom.commGroup (X := T) (G := D)
    exact mul_comm (G := T ⟶ D) d d'
  -- the function that measures the failure
  let F ⦃T : C⦄ (p : T ⟶ S ⊗ (D ⊗ D)) : Set (M.obj (op T)) := {v | ∀ (s : T ⟶ S) (d d' e : T ⟶ D) (h : d * d' = e)
    (h' : d' * d = e) (x : L.at s d) (y : L.at s d'), lift s (lift d d') = p → v • μL.mul s h x y = μL.mul s h' y x}
  let F' ⦃T : C⦄ (p : T ⟶ S ⊗ (D ⊗ D)) : Set (M.obj (op T)) := {v | ∃ (s : T ⟶ S) (d d' e : T ⟶ D) (h : d * d' = e)
    (h' : d' * d = e) (x : L.at s d) (y : L.at s d'), lift s (lift d d') = p ∧ v • μL.mul s h x y = μL.mul s h' y x}
  have hF ⦃T : C⦄ (p : T ⟶ S ⊗ (D ⊗ D)) (v : M.obj (op T)) (hv : v ∈ F' p) : v ∈ F p := by
    obtain ⟨s, d, d', e, h, h', x, y, rfl, hv⟩ := hv
    rintro s₁ d₁ d₁' e₁ h₁ h₁' x₁ y₁ hp
    obtain rfl : s₁ = s := by simpa using congrArg (· ≫ fst _ _) hp
    obtain rfl : d₁ = d := by simpa using congrArg (· ≫ snd _ _ ≫ fst _ _) hp
    obtain rfl : d₁' = d' := by simpa using congrArg (· ≫ snd _ _ ≫ snd _ _) hp
    obtain rfl : e₁ = e := h₁.symm.trans h
    obtain ⟨g, rfl⟩ := exists_smul x x₁
    obtain ⟨g', rfl⟩ := exists_smul y y₁
    rw [μL.smul_mul, μL.smul_mul, smul_smul, hMc _ g' g, hMc _ v, ← smul_smul, hv]
  obtain ⟨H, hH⟩ := exists_glue hM F' (by
    rintro T T' p a v ⟨s, d, d', e, h, h', x, y, rfl, hv⟩
    have hd : (a ≫ d) * (a ≫ d') = a ≫ e := by rw [← MonObj.comp_mul, h]
    have hd' : (a ≫ d') * (a ≫ d) = a ≫ e := by rw [← MonObj.comp_mul, h']
    refine ⟨a ≫ s, a ≫ d, a ≫ d', a ≫ e, hd, hd', L.resAt a rfl rfl x, L.resAt a rfl rfl y, by
      rw [comp_lift, comp_lift], ?_⟩
    rw [← μL.mul_res a h rfl rfl rfl rfl hd, ← μL.mul_res a h' rfl rfl rfl rfl hd', ← hv, resAt_smul]) (by
    intro T p v hv v' hv'
    obtain ⟨s, d, d', e, h, h', x, y, hp, hv⟩ := hv
    exact smul_left_inj (hv.trans (hF p v' hv' s d d' e h h' x y hp).symm)) (by
    obtain ⟨R, hR, hz⟩ := L.exists_local (lift (fst S (D ⊗ D)) (snd S (D ⊗ D) ≫ fst D D))
    obtain ⟨R', hR', hz'⟩ := L.exists_local (lift (fst S (D ⊗ D)) (snd S (D ⊗ D) ≫ snd D D))
    refine ⟨R ⊓ R', J.intersection_covering hR hR', fun V f hf ↦ ?_⟩
    obtain ⟨x⟩ := hz f hf.1
    obtain ⟨y⟩ := hz' f hf.2
    let s : V ⟶ S := f ≫ fst _ _
    let d : V ⟶ D := f ≫ snd _ _ ≫ fst _ _
    let d' : V ⟶ D := f ≫ snd _ _ ≫ snd _ _
    let x' : L.at s d := L.res (𝟙 V) (by rw [Category.id_comp, comp_lift]) x
    let y' : L.at s d' := L.res (𝟙 V) (by rw [Category.id_comp, comp_lift]) y
    obtain ⟨v, hv⟩ := exists_smul (μL.mul s rfl x' y') (μL.mul s (hc d' d) y' x')
    refine ⟨v, s, d, d', d * d', rfl, hc d' d, x', y', ?_, hv⟩
    simp [s, d, d', ← comp_lift])
  obtain ⟨H₀, rfl⟩ := hS H
  -- at the point `s₀` the function is trivial
  have h₀ : H₀ = 1 := by
    let p : D ⊗ D ⟶ S ⊗ (D ⊗ D) := lift (toUnit _ ≫ s₀) (𝟙 _)
    have h1 := hH p 1 ⟨toUnit _ ≫ s₀, fst D D, snd D D, _, rfl, hc _ _, sectionAt σ rfl _, sectionAt σ rfl _, by
      rw [lift_fst_snd], by rw [one_smul, hn rfl _ _ _ rfl, hn rfl _ _ _ (hc _ _)]⟩
    have h2 : M.map p.op (M.map (snd S (D ⊗ D)).op H₀) = H₀ := by
      have e : p ≫ snd S (D ⊗ D) = 𝟙 _ := lift_snd _ _
      change (M.map (snd S (D ⊗ D)).op ≫ M.map p.op) H₀ = H₀
      rw [← M.map_comp, ← op_comp, e, op_id, M.map_id]
      rfl
    rw [← h2, ← h1]
  obtain ⟨v, hv⟩ := exists_smul (μL.mul s h x y) (μL.mul s h' y x)
  have h1 := hH (lift s (lift d d')) v ⟨s, d, d', e, h, h', x, y, rfl, hv⟩
  rw [h₀, map_one, map_one] at h1
  rw [← hv, h1, one_smul]

include hM hMc in
/-- A normalized product is associative, if all sections of `M` over `S × (D × (D × D))` come from `D × (D × D)`. -/
theorem assoc (hn : μL.IsNormalized σ)
    (hS : ∀ f : M.obj (op (S ⊗ (D ⊗ (D ⊗ D)))), ∃ f₀, f = M.map (snd S (D ⊗ (D ⊗ D))).op f₀) {T : C} (s : T ⟶ S)
    {a b c ab bc e : T ⟶ D} (hab : a * b = ab) (hbc : b * c = bc) (h : ab * c = e) (h' : a * bc = e) (x : L.at s a)
    (y : L.at s b) (z : L.at s c) : μL.mul s h (μL.mul s hab x y) z = μL.mul s h' x (μL.mul s hbc y z) := by
  let F' ⦃T : C⦄ (p : T ⟶ S ⊗ (D ⊗ (D ⊗ D))) : Set (M.obj (op T)) := {v | ∃ (s : T ⟶ S) (a b c ab bc e : T ⟶ D)
    (hab : a * b = ab) (hbc : b * c = bc) (h : ab * c = e) (h' : a * bc = e) (x : L.at s a) (y : L.at s b) (z : L.at s c),
    lift s (lift a (lift b c)) = p ∧ v • μL.mul s h (μL.mul s hab x y) z = μL.mul s h' x (μL.mul s hbc y z)}
  have hF ⦃T : C⦄ (p : T ⟶ S ⊗ (D ⊗ (D ⊗ D))) (v : M.obj (op T)) (hv : v ∈ F' p) (s : T ⟶ S) (a b c ab bc e : T ⟶ D)
      (hab : a * b = ab) (hbc : b * c = bc) (h : ab * c = e) (h' : a * bc = e) (x : L.at s a) (y : L.at s b) (z : L.at s c)
      (hp : lift s (lift a (lift b c)) = p) :
      v • μL.mul s h (μL.mul s hab x y) z = μL.mul s h' x (μL.mul s hbc y z) := by
    obtain ⟨s₁, a₁, b₁, c₁, ab₁, bc₁, e₁, hab₁, hbc₁, h₁, h₁', x₁, y₁, z₁, rfl, hv⟩ := hv
    obtain rfl : s = s₁ := by simpa using congrArg (· ≫ fst _ _) hp
    obtain rfl : a = a₁ := by simpa using congrArg (· ≫ snd _ _ ≫ fst _ _) hp
    obtain rfl : b = b₁ := by simpa using congrArg (· ≫ snd _ _ ≫ snd _ _ ≫ fst _ _) hp
    obtain rfl : c = c₁ := by simpa using congrArg (· ≫ snd _ _ ≫ snd _ _ ≫ snd _ _) hp
    obtain rfl : ab = ab₁ := hab.symm.trans hab₁
    obtain rfl : bc = bc₁ := hbc.symm.trans hbc₁
    obtain rfl : e = e₁ := h.symm.trans h₁
    obtain ⟨g, rfl⟩ := exists_smul x₁ x
    obtain ⟨g', rfl⟩ := exists_smul y₁ y
    obtain ⟨g'', rfl⟩ := exists_smul z₁ z
    rw [μL.smul_mul, μL.smul_mul, μL.smul_mul, μL.smul_mul, smul_smul, hMc _ v, ← smul_smul, hv, _root_.mul_assoc]
  obtain ⟨H, hH⟩ := exists_glue hM F' (by
    rintro T T' p t v ⟨s, a, b, c, ab, bc, e, hab, hbc, h, h', x, y, z, rfl, hv⟩
    have hab₁ : (t ≫ a) * (t ≫ b) = t ≫ ab := by rw [← MonObj.comp_mul, hab]
    have hbc₁ : (t ≫ b) * (t ≫ c) = t ≫ bc := by rw [← MonObj.comp_mul, hbc]
    have h₁ : (t ≫ ab) * (t ≫ c) = t ≫ e := by rw [← MonObj.comp_mul, h]
    have h₁' : (t ≫ a) * (t ≫ bc) = t ≫ e := by rw [← MonObj.comp_mul, h']
    refine ⟨t ≫ s, t ≫ a, t ≫ b, t ≫ c, t ≫ ab, t ≫ bc, t ≫ e, hab₁, hbc₁, h₁, h₁', L.resAt t rfl rfl x,
      L.resAt t rfl rfl y, L.resAt t rfl rfl z, by rw [comp_lift, comp_lift, comp_lift], ?_⟩
    rw [← μL.mul_res t hab rfl rfl rfl rfl hab₁, ← μL.mul_res t hbc rfl rfl rfl rfl hbc₁,
      ← μL.mul_res t h rfl rfl rfl rfl h₁, ← μL.mul_res t h' rfl rfl rfl rfl h₁', ← hv, resAt_smul]) (by
    intro T p v hv v' hv'
    obtain ⟨s, a, b, c, ab, bc, e, hab, hbc, h, h', x, y, z, hp, hv⟩ := hv
    exact smul_left_inj (hv.trans (hF p v' hv' s a b c ab bc e hab hbc h h' x y z hp).symm)) (by
    obtain ⟨R, hR, hz⟩ := L.exists_local (lift (fst S (D ⊗ (D ⊗ D))) (snd S (D ⊗ (D ⊗ D)) ≫ fst _ _))
    obtain ⟨R', hR', hz'⟩ := L.exists_local (lift (fst S (D ⊗ (D ⊗ D))) (snd S (D ⊗ (D ⊗ D)) ≫ snd _ _ ≫ fst _ _))
    obtain ⟨R'', hR'', hz''⟩ := L.exists_local (lift (fst S (D ⊗ (D ⊗ D))) (snd S (D ⊗ (D ⊗ D)) ≫ snd _ _ ≫ snd _ _))
    refine ⟨R ⊓ (R' ⊓ R''), J.intersection_covering hR (J.intersection_covering hR' hR''), fun V f hf ↦ ?_⟩
    obtain ⟨x⟩ := hz f hf.1
    obtain ⟨y⟩ := hz' f hf.2.1
    obtain ⟨z⟩ := hz'' f hf.2.2
    let s : V ⟶ S := f ≫ fst _ _
    let a : V ⟶ D := f ≫ snd _ _ ≫ fst _ _
    let b : V ⟶ D := f ≫ snd _ _ ≫ snd _ _ ≫ fst _ _
    let c : V ⟶ D := f ≫ snd _ _ ≫ snd _ _ ≫ snd _ _
    let x' : L.at s a := L.res (𝟙 V) (by rw [Category.id_comp, comp_lift]) x
    let y' : L.at s b := L.res (𝟙 V) (by rw [Category.id_comp, comp_lift]) y
    let z' : L.at s c := L.res (𝟙 V) (by rw [Category.id_comp, comp_lift]) z
    obtain ⟨v, hv⟩ := exists_smul (μL.mul s rfl (μL.mul s rfl x' y') z')
      (μL.mul s (_root_.mul_assoc a b c).symm x' (μL.mul s rfl y' z'))
    refine ⟨v, s, a, b, c, a * b, b * c, a * b * c, rfl, rfl, rfl, (_root_.mul_assoc a b c).symm, x', y', z', ?_, hv⟩
    simp [s, a, b, c, ← comp_lift])
  obtain ⟨H₀, rfl⟩ := hS H
  have h₀ : H₀ = 1 := by
    let p : D ⊗ (D ⊗ D) ⟶ S ⊗ (D ⊗ (D ⊗ D)) := lift (toUnit _ ≫ s₀) (𝟙 _)
    have h1 := hH p 1 ⟨toUnit _ ≫ s₀, fst _ _, snd _ _ ≫ fst _ _, snd _ _ ≫ snd _ _, _, _, _, rfl, rfl, rfl,
      (_root_.mul_assoc _ _ _).symm, sectionAt σ rfl _, sectionAt σ rfl _, sectionAt σ rfl _, by
        rw [← comp_lift, lift_fst_snd, Category.comp_id, lift_fst_snd], by
        rw [one_smul, hn rfl _ _ _ rfl, hn rfl _ _ _ rfl, hn rfl _ _ _ rfl, hn rfl _ _ _ (_root_.mul_assoc _ _ _).symm]⟩
    have h2 : M.map p.op (M.map (snd S (D ⊗ (D ⊗ D))).op H₀) = H₀ := by
      have e : p ≫ snd S (D ⊗ (D ⊗ D)) = 𝟙 _ := lift_snd _ _
      change (M.map (snd S (D ⊗ (D ⊗ D))).op ≫ M.map p.op) H₀ = H₀
      rw [← M.map_comp, ← op_comp, e, op_id, M.map_id]
      rfl
    rw [← h2, ← h1]
  obtain ⟨v, hv⟩ := exists_smul (μL.mul s h (μL.mul s hab x y) z) (μL.mul s h' x (μL.mul s hbc y z))
  have h1 := hH (lift s (lift a (lift b c))) v ⟨s, a, b, c, ab, bc, e, hab, hbc, h, h', x, y, z, rfl, hv⟩
  rw [h₀, map_one, map_one] at h1
  rw [← hv, h1, one_smul]

end MulData

end OverTorsor

end SGA.SGA1.ExposeXI
