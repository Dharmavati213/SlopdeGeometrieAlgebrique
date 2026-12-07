/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeXI.BundleOver
import SGA.SGA1.ExposeXI.AbelianVarietyExtension

/-!
# SGA 1, Exposé XI.2: primitive bundles are extensions (Serre's argument)

Let `A` be a commutative group and `G` a commutative group, in a category with finite products and a subcanonical
topology. Suppose that every map `A × A ⟶ G` or `A × (A × A) ⟶ G` which is trivial on the axes is trivial (`IsRigid`).

* `exists_grpObj_of_primitive`: let `E` be a principal bundle on `A` with group `G`, with a point `e` over the origin,
  and let `m : E × E ⟶ E` be a map over the law of `A` with `m (g x, h y) = g h m (x, y)`. Then `E` has the structure of a
  commutative group with origin `e`, for which `E ⟶ A` is a homomorphism and `g • x = (g • e) x`.
* `isMonHom_of_equivariant`: a map of bundles `E ⟶ E'` between two such groups is a homomorphism, if it preserves the
  origin.
-/

universe v u

open CategoryTheory Limits Opposite MonoidalCategory CartesianMonoidalCategory MonObj

namespace SGA.SGA1.ExposeXI

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C] [BraidedCategory C] {J : GrothendieckTopology C}
  [J.Subcanonical]

/-- A map `A × B ⟶ G` that is trivial on `A × b₀` and on `1 × B` is trivial. -/
def IsRigid (A B G : C) [MonObj A] [MonObj G] (b₀ : 𝟙_ C ⟶ B) : Prop :=
  ∀ f : A ⊗ B ⟶ G, lift (𝟙 A) (toUnit A ≫ b₀) ≫ f = 1 → lift (toUnit B ≫ η[A]) (𝟙 B) ≫ f = 1 → f = 1

variable {A G E : C} [GrpObj A] [GrpObj G] [ModObj G E] {π : E ⟶ A}

omit [BraidedCategory C] [ModObj G E] in
/-- A map `E × F ⟶ G` that is trivial on the axes is trivial, if it only depends on the images in `A` and `B`. -/
lemma eq_one_of_isRigid {B F : C} {ρ : F ⟶ B} (hπ : LocallyLifts J π) (hρ : LocallyLifts J ρ) {f₀ : 𝟙_ C ⟶ F}
    (hr : IsRigid A B G (f₀ ≫ ρ)) {e : 𝟙_ C ⟶ E} (he : e ≫ π = η[A]) (d : E ⊗ F ⟶ G)
    (hd : ∀ ⦃T : C⦄ (x x' : T ⟶ E) (y y' : T ⟶ F), x ≫ π = x' ≫ π → y ≫ ρ = y' ≫ ρ → lift x y ≫ d = lift x' y' ≫ d)
    (h₁ : lift (𝟙 E) (toUnit E ≫ f₀) ≫ d = 1) (h₂ : lift (toUnit F ≫ e) (𝟙 F) ≫ d = 1) : d = 1 := by
  obtain ⟨d', hd'⟩ := (hπ.tensorHom hρ).exists_desc d fun T z z' hz ↦ by
    have hz₁ : (z ≫ fst E F) ≫ π = (z' ≫ fst E F) ≫ π := by
      simpa using congrArg (· ≫ fst A B) hz
    have hz₂ : (z ≫ snd E F) ≫ ρ = (z' ≫ snd E F) ≫ ρ := by
      simpa using congrArg (· ≫ snd A B) hz
    have := hd _ _ _ _ hz₁ hz₂
    rwa [← comp_lift, ← comp_lift, lift_fst_snd, Category.comp_id, Category.comp_id] at this
  have hd1 : d' = 1 := by
    refine hr d' (hπ.hom_ext ?_) (hρ.hom_ext ?_)
    · rw [← Category.assoc, comp_lift, Category.comp_id, ← Category.assoc, comp_toUnit, MonObj.comp_one, ← h₁, ← hd',
        ← Category.assoc _ (π ⊗ₘ ρ), lift_map, Category.id_comp, Category.assoc]
    · rw [← Category.assoc, comp_lift, Category.comp_id, ← Category.assoc, comp_toUnit, MonObj.comp_one, ← h₂, ← hd',
        ← Category.assoc _ (π ⊗ₘ ρ), lift_map, Category.id_comp, Category.assoc, he]
  rw [← hd', hd1, MonObj.comp_one]

variable [IsCommMonObj G]

omit [J.Subcanonical] [GrpObj A] [ModObj G E] in
lemma hom_mul_comm {T : C} (a b : T ⟶ G) : a * b = b * a := by
  let _ := Hom.commGroup (X := T) (G := G)
  exact mul_comm (G := T ⟶ G) a b

omit [J.Subcanonical] in
/-- The law of a primitive bundle can be changed so that a given point over the origin is the unit. -/
theorem IsBundleOver.exists_normalized (h : IsBundleOver J G π) {e : 𝟙_ C ⟶ E} (he : e ≫ π = η[A]) (m : E ⊗ E ⟶ E)
    (hm : m ≫ π = (π ⊗ₘ π) ≫ μ[A])
    (hsmul : ∀ ⦃T : C⦄ (g g' : T ⟶ G) (x y : T ⟶ E), lift (g • x) (g' • y) ≫ m = (g * g') • (lift x y ≫ m)) :
    ∃ m' : E ⊗ E ⟶ E, m' ≫ π = (π ⊗ₘ π) ≫ μ[A] ∧
      (∀ ⦃T : C⦄ (g g' : T ⟶ G) (x y : T ⟶ E), lift (g • x) (g' • y) ≫ m' = (g * g') • (lift x y ≫ m')) ∧
      (∀ ⦃T : C⦄ (x : T ⟶ E), lift x (toUnit T ≫ e) ≫ m' = x) ∧
      (∀ ⦃T : C⦄ (x : T ⟶ E), lift (toUnit T ≫ e) x ≫ m' = x) := by
  -- first make the square of `e` equal to `e`
  obtain ⟨g₀, hg₀⟩ := h.exists_smul (lift e e ≫ m) e (by
    rw [Category.assoc, hm, ← Category.assoc, lift_map, he, ← Hom.mul_def, MonObj.one_eq_one, _root_.mul_one])
  obtain ⟨m₁, hm₁⟩ : ∃ m₁ : E ⊗ E ⟶ E, ∀ ⦃T : C⦄ (x y : T ⟶ E),
      lift x y ≫ m₁ = (toUnit T ≫ g₀) • (lift x y ≫ m) :=
    ⟨(toUnit _ ≫ g₀) • m, fun T x y ↦ by rw [ModObj.comp_smul, ← Category.assoc, comp_toUnit]⟩
  have hs₁ ⦃T : C⦄ (g g' : T ⟶ G) (x y : T ⟶ E) : lift (g • x) (g' • y) ≫ m₁ = (g * g') • (lift x y ≫ m₁) := by
    rw [hm₁, hm₁, hsmul, smul_smul, smul_smul, hom_mul_comm]
  have hπ₁ ⦃T : C⦄ (x y : T ⟶ E) : (lift x y ≫ m₁) ≫ π = (x ≫ π) * (y ≫ π) := by
    rw [hm₁, h.smul_comp, Category.assoc, hm, ← Category.assoc, lift_map, Hom.mul_def]
  have he₁ : lift e e ≫ m₁ = e := by
    rw [hm₁, toUnit_unique (toUnit (𝟙_ C)) (𝟙 _), Category.id_comp, hg₀]
  have hone {T : C} : (toUnit T ≫ e) ≫ π = 1 := by rw [Category.assoc, he, Hom.one_def]
  -- then correct the law on both axes
  obtain ⟨a, ha⟩ := h.exists_smul (lift (𝟙 E) (toUnit E ≫ e) ≫ m₁) (𝟙 E) (by
    rw [hπ₁, hone, _root_.mul_one])
  obtain ⟨b, hb⟩ := h.exists_smul (lift (toUnit E ≫ e) (𝟙 E) ≫ m₁) (𝟙 E) (by
    rw [hπ₁, hone, _root_.one_mul])
  have ha' ⦃T : C⦄ (x : T ⟶ E) : (x ≫ a) • (lift x (toUnit T ≫ e) ≫ m₁) = x := by
    have := congrArg (x ≫ ·) ha
    simp only [ModObj.comp_smul, Category.comp_id] at this
    rwa [← Category.assoc, comp_lift, Category.comp_id, ← Category.assoc, comp_toUnit] at this
  have hb' ⦃T : C⦄ (x : T ⟶ E) : (x ≫ b) • (lift (toUnit T ≫ e) x ≫ m₁) = x := by
    have := congrArg (x ≫ ·) hb
    simp only [ModObj.comp_smul, Category.comp_id] at this
    rwa [← Category.assoc, comp_lift, Category.comp_id, ← Category.assoc, comp_toUnit] at this
  have hainv ⦃T : C⦄ (g : T ⟶ G) (x : T ⟶ E) : (g • x) ≫ a = x ≫ a := by
    refine h.smul_injective (x := lift (g • x) (toUnit T ≫ e) ≫ m₁) ?_
    have e₁ := hs₁ g 1 x (toUnit T ≫ e)
    rw [one_smul, _root_.mul_one] at e₁
    rw [ha', e₁, smul_smul, hom_mul_comm, ← smul_smul, ha']
  have hbinv ⦃T : C⦄ (g : T ⟶ G) (x : T ⟶ E) : (g • x) ≫ b = x ≫ b := by
    refine h.smul_injective (x := lift (toUnit T ≫ e) (g • x) ≫ m₁) ?_
    have e₁ := hs₁ 1 g (toUnit T ≫ e) x
    rw [one_smul, _root_.one_mul] at e₁
    rw [hb', e₁, smul_smul, hom_mul_comm, ← smul_smul, hb']
  have haone {T : C} : (toUnit T ≫ e) ≫ a = 1 := by
    refine h.smul_injective (x := toUnit T ≫ e) ?_
    have := ha' (toUnit T ≫ e)
    rw [← comp_lift, Category.assoc (toUnit T) (lift e e), he₁] at this
    rw [one_smul]
    exact this
  have hbone {T : C} : (toUnit T ≫ e) ≫ b = 1 := by
    refine h.smul_injective (x := toUnit T ≫ e) ?_
    have := hb' (toUnit T ≫ e)
    rw [← comp_lift, Category.assoc (toUnit T) (lift e e), he₁] at this
    rw [one_smul]
    exact this
  obtain ⟨m₂, hm₂⟩ : ∃ m₂ : E ⊗ E ⟶ E, ∀ ⦃T : C⦄ (x y : T ⟶ E),
      lift x y ≫ m₂ = ((x ≫ a) * (y ≫ b)) • (lift x y ≫ m₁) :=
    ⟨((fst E E ≫ a) * (snd E E ≫ b)) • m₁, fun T x y ↦ by
      rw [ModObj.comp_smul, MonObj.comp_mul, lift_fst_assoc, lift_snd_assoc]⟩
  refine ⟨m₂, ?_, fun T g g' x y ↦ ?_, fun T x ↦ ?_, fun T x ↦ ?_⟩
  · have := congrArg (· ≫ π) (hm₂ (fst E E) (snd E E))
    simp only [lift_fst_snd, Category.id_comp] at this
    have h₁ := hm₁ (fst E E) (snd E E)
    simp only [lift_fst_snd, Category.id_comp] at h₁
    rw [this, h.smul_comp, h₁, h.smul_comp, hm]
  · rw [hm₂, hm₂, hs₁, hainv, hbinv, smul_smul, smul_smul, hom_mul_comm]
  · rw [hm₂, hbone, _root_.mul_one, ha']
  · rw [hm₂, haone, _root_.one_mul, hb']

section Law

variable (h : IsBundleOver J G π) {e : 𝟙_ C ⟶ E} (he : e ≫ π = η[A]) (m : E ⊗ E ⟶ E)
  (hm : m ≫ π = (π ⊗ₘ π) ≫ μ[A])
  (hsmul : ∀ ⦃T : C⦄ (g g' : T ⟶ G) (x y : T ⟶ E), lift (g • x) (g' • y) ≫ m = (g * g') • (lift x y ≫ m))
  (hone₁ : ∀ ⦃T : C⦄ (x : T ⟶ E), lift x (toUnit T ≫ e) ≫ m = x)
  (hone₂ : ∀ ⦃T : C⦄ (x : T ⟶ E), lift (toUnit T ≫ e) x ≫ m = x)

include hm in
omit [J.Subcanonical] [GrpObj G] [ModObj G E] [IsCommMonObj G] [BraidedCategory C] in
lemma lift_comp_comp_bundle ⦃T : C⦄ (x y : T ⟶ E) : (lift x y ≫ m) ≫ π = (x ≫ π) * (y ≫ π) := by
  rw [Category.assoc, hm, ← Category.assoc, lift_map, Hom.mul_def]

include h he hm hsmul hone₁ hone₂ in
/-- The law of a primitive bundle is associative. -/
theorem IsBundleOver.assoc_of_isRigid (hr : IsRigid A (A ⊗ A) G (lift η[A] η[A])) ⦃T : C⦄ (x y z : T ⟶ E) :
    lift (lift x y ≫ m) z ≫ m = lift x (lift y z ≫ m) ≫ m := by
  have hπ := lift_comp_comp_bundle m hm
  let x₀ : E ⊗ (E ⊗ E) ⟶ E := fst _ _
  let y₀ : E ⊗ (E ⊗ E) ⟶ E := snd _ _ ≫ fst _ _
  let z₀ : E ⊗ (E ⊗ E) ⟶ E := snd _ _ ≫ snd _ _
  obtain ⟨d, hd⟩ := h.exists_smul (lift (lift x₀ y₀ ≫ m) z₀ ≫ m) (lift x₀ (lift y₀ z₀ ≫ m) ≫ m) (by
    rw [hπ, hπ, hπ, hπ, _root_.mul_assoc])
  have hd' ⦃T : C⦄ (x y z : T ⟶ E) : (lift x (lift y z) ≫ d) • (lift (lift x y ≫ m) z ≫ m) =
      lift x (lift y z ≫ m) ≫ m := by
    have := congrArg (lift x (lift y z) ≫ ·) hd
    simp only [ModObj.comp_smul] at this
    simpa [x₀, y₀, z₀, comp_lift_assoc] using this
  have hsnd : (lift e e) ≫ (π ⊗ₘ π) = lift η[A] η[A] := by rw [lift_map, he]
  have hd1 : d = 1 := by
    refine eq_one_of_isRigid h.locallyLifts (h.locallyLifts.tensorHom h.locallyLifts) (f₀ := lift e e)
      (by rwa [hsnd]) he d (fun T x x' y y' hx hy ↦ ?_) ?_ ?_
    · obtain ⟨g, rfl⟩ := h.exists_smul x x' hx
      obtain ⟨y₁, y₂, rfl⟩ : ∃ y₁ y₂, y = lift y₁ y₂ := ⟨y ≫ fst _ _, y ≫ snd _ _, by rw [← comp_lift]; simp⟩
      obtain ⟨y₁', y₂', rfl⟩ : ∃ y₁ y₂, y' = lift y₁ y₂ := ⟨y' ≫ fst _ _, y' ≫ snd _ _, by rw [← comp_lift]; simp⟩
      obtain ⟨g₁, rfl⟩ := h.exists_smul y₁ y₁' (by simpa using congrArg (· ≫ fst _ _) hy)
      obtain ⟨g₂, rfl⟩ := h.exists_smul y₂ y₂' (by simpa using congrArg (· ≫ snd _ _) hy)
      refine h.smul_injective (x := lift (lift (g • x) (g₁ • y₁) ≫ m) (g₂ • y₂) ≫ m) ?_
      rw [hd', hsmul, hsmul, hsmul, hsmul, smul_smul, hom_mul_comm _ (g * g₁ * g₂), ← smul_smul, hd',
        _root_.mul_assoc]
    · refine h.smul_injective (x := lift (lift (𝟙 E) (toUnit E ≫ e) ≫ m) (toUnit E ≫ e) ≫ m) ?_
      rw [← comp_lift] at *
      have := hd' (𝟙 E) (toUnit E ≫ e) (toUnit E ≫ e)
      rw [← comp_lift] at this
      rw [this, one_smul, hone₁, hone₁, comp_lift, hone₁, hone₁]
    · refine h.smul_injective (x := lift (lift (toUnit (E ⊗ E) ≫ e) (fst E E) ≫ m) (snd E E) ≫ m) ?_
      have := hd' (toUnit (E ⊗ E) ≫ e) (fst E E) (snd E E)
      rw [lift_fst_snd] at this
      rw [this, one_smul, hone₂, hone₂, lift_fst_snd]
  have := hd' x y z
  rw [hd1, MonObj.comp_one, one_smul] at this
  exact this

include h he hm hsmul hone₁ hone₂ in
/-- The law of a primitive bundle is commutative. -/
theorem IsBundleOver.comm_of_isRigid [IsCommMonObj A] (hr : IsRigid A A G η[A]) ⦃T : C⦄ (x y : T ⟶ E) :
    lift x y ≫ m = lift y x ≫ m := by
  have hπ := lift_comp_comp_bundle m hm
  obtain ⟨d, hd⟩ := h.exists_smul (lift (fst E E) (snd E E) ≫ m) (lift (snd E E) (fst E E) ≫ m) (by
    rw [hπ, hπ, hom_mul_comm])
  have hd' ⦃T : C⦄ (x y : T ⟶ E) : (lift x y ≫ d) • (lift x y ≫ m) = lift y x ≫ m := by
    have := congrArg (lift x y ≫ ·) hd
    simp only [ModObj.comp_smul] at this
    simpa [comp_lift_assoc] using this
  have hd1 : d = 1 := by
    refine eq_one_of_isRigid h.locallyLifts h.locallyLifts (f₀ := e) (by rwa [he]) he d (fun T x x' y y' hx hy ↦ ?_) ?_ ?_
    · obtain ⟨g, rfl⟩ := h.exists_smul x x' hx
      obtain ⟨g₁, rfl⟩ := h.exists_smul y y' hy
      refine h.smul_injective (x := lift (g • x) (g₁ • y) ≫ m) ?_
      rw [hd', hsmul, hsmul, smul_smul, hom_mul_comm _ (g * g₁), ← smul_smul, hd', hom_mul_comm]
    · refine h.smul_injective (x := lift (𝟙 E) (toUnit E ≫ e) ≫ m) ?_
      rw [hd', hone₁, hone₂, one_smul]
    · refine h.smul_injective (x := lift (toUnit E ≫ e) (𝟙 E) ≫ m) ?_
      rw [hd', hone₁, hone₂, one_smul]
  have := hd' x y
  rw [hd1, MonObj.comp_one, one_smul] at this
  exact this

include h he hm hsmul in
omit [IsCommMonObj G] [BraidedCategory C] in
/-- The law of a primitive bundle has inverses. -/
theorem IsBundleOver.exists_inv : ∃ i : E ⟶ E, lift i (𝟙 E) ≫ m = toUnit E ≫ e := by
  have hπ := lift_comp_comp_bundle m hm
  have hone {T : C} : (toUnit T ≫ e) ≫ π = 1 := by rw [Category.assoc, he, Hom.one_def]
  have huniq ⦃T : C⦄ (x y y' : T ⟶ E) (hy : lift y x ≫ m = toUnit T ≫ e) (hy' : lift y' x ≫ m = toUnit T ≫ e) :
      y = y' := by
    have e₁ := hπ y x
    have e₂ := hπ y' x
    rw [hy, hone] at e₁
    rw [hy', hone] at e₂
    obtain ⟨g, rfl⟩ := h.exists_smul y y' (mul_right_cancel (e₁.symm.trans e₂))
    have e₃ := hsmul g 1 y x
    rw [one_smul, _root_.mul_one, hy', hy] at e₃
    have : g = 1 := h.smul_injective (x := toUnit T ≫ e) (by rw [← e₃, one_smul])
    rw [this, one_smul]
  obtain ⟨R, hR, hz⟩ := h.locallyLifts (π ≫ ι[A])
  have hz' ⦃V : C⦄ (f : V ⟶ E) (hf : R f) : ∃ y : V ⟶ E, lift y f ≫ m = toUnit V ≫ e := by
    obtain ⟨z, hz⟩ := hz f hf
    obtain ⟨g, hg⟩ := h.exists_smul (lift z f ≫ m) (toUnit V ≫ e) (by
      rw [hπ, hone, hz, ← Category.assoc, ← Hom.inv_def, inv_mul_cancel])
    refine ⟨g • z, ?_⟩
    have e₃ := hsmul g 1 z f
    rwa [one_smul, _root_.mul_one, hg] at e₃
  choose y hy using hz'
  let x : Presieve.FamilyOfElements (yoneda.obj E) (R : Presieve E) := fun V f hf ↦ y f hf
  have hx : x.Compatible := by
    intro V₁ V₂ T g₁ g₂ a₁ a₂ h₁ h₂ e'
    change g₁ ≫ y a₁ h₁ = g₂ ≫ y a₂ h₂
    refine huniq (g₁ ≫ a₁) _ _ ?_ ?_
    · rw [← comp_lift, Category.assoc, hy, ← Category.assoc, comp_toUnit]
    · rw [e', ← comp_lift, Category.assoc, hy, ← Category.assoc, comp_toUnit]
  obtain ⟨i, hi, -⟩ := GrothendieckTopology.Subcanonical.isSheaf_of_isRepresentable (yoneda.obj E) R hR x hx
  refine ⟨i, ?_⟩
  refine ((GrothendieckTopology.Subcanonical.isSheaf_of_isRepresentable (yoneda.obj E) R hR).isSeparatedFor.ext
    fun V f hf ↦ ?_)
  have e₁ : f ≫ i = y f hf := hi f hf
  change f ≫ lift i (𝟙 E) ≫ m = f ≫ toUnit E ≫ e
  rw [← Category.assoc, comp_lift, e₁, Category.comp_id, hy, ← Category.assoc, comp_toUnit]

end Law

/-- XI.2 (Serre's argument): let `E` be a principal bundle on `A` with group `G`, with a point `e` over the origin. If its
class is primitive, i.e. if there is a map `m : E × E ⟶ E` as below, then `E` is a commutative group with origin `e`, the
map `E ⟶ A` is a homomorphism, and `g : G` acts as the translation by `g • e`. -/
theorem IsBundleOver.exists_grpObj_of_primitive [IsCommMonObj A] (h : IsBundleOver J G π) {e : 𝟙_ C ⟶ E}
    (he : e ≫ π = η[A]) (hr : IsRigid A A G η[A]) (hr' : IsRigid A (A ⊗ A) G (lift η[A] η[A])) (m : E ⊗ E ⟶ E)
    (hm : m ≫ π = (π ⊗ₘ π) ≫ μ[A])
    (hsmul : ∀ ⦃T : C⦄ (g g' : T ⟶ G) (x y : T ⟶ E), lift (g • x) (g' • y) ≫ m = (g * g') • (lift x y ≫ m)) :
    ∃ _ : GrpObj E, η[E] = e ∧ IsCommMonObj E ∧ IsMonHom π ∧
      ∀ ⦃T : C⦄ (g : T ⟶ G) (x : T ⟶ E), g • x = (g • (toUnit T ≫ e)) * x := by
  obtain ⟨m, hm, hsmul, hone₁, hone₂⟩ := h.exists_normalized he m hm hsmul
  obtain ⟨i, hi⟩ := h.exists_inv he m hm hsmul
  have hassoc := h.assoc_of_isRigid he m hm hsmul hone₁ hone₂ hr'
  have hcomm := h.comm_of_isRigid he m hm hsmul hone₁ hone₂ hr
  let H : GrpObj E := grpObjOfUniversal (hassoc (fst _ _ ≫ fst _ _) (fst _ _ ≫ snd _ _) (snd (E ⊗ E) E))
    (hone₂ (𝟙 E)) hi
  have hη : η[E] = e := grpObjOfUniversal_one _ _ _
  have hμ : μ[E] = m := grpObjOfUniversal_mul _ _ _
  refine ⟨H, hη, ⟨?_⟩, ⟨?_, ?_⟩, fun T g x ↦ ?_⟩
  · rw [hμ]
    have := hcomm (snd E E) (fst E E)
    have hβ : (β_ E E).hom = lift (snd E E) (fst E E) := by ext1 <;> simp
    rw [hβ, this, lift_fst_snd, Category.id_comp]
  · rw [hη, he]
  · rw [hμ, hm]
  · rw [Hom.mul_def, hμ]
    have := hsmul g 1 (toUnit T ≫ e) x
    rw [one_smul, _root_.mul_one, hone₂] at this
    exact this.symm

omit [J.Subcanonical] [GrpObj A] [IsCommMonObj G] in
/-- If `G` acts by translations, then `(g x) (g' y) = (g g') (x y)`. -/
lemma smul_mul_smul_of_translation [GrpObj E] [IsCommMonObj E]
    (hE : ∀ ⦃T : C⦄ (g : T ⟶ G) (x : T ⟶ E), g • x = (g • (1 : T ⟶ E)) * x) ⦃T : C⦄ (g g' : T ⟶ G) (x y : T ⟶ E) :
    (g • x) * (g' • y) = (g * g') • (x * y) := by
  let _ := Hom.commGroup (X := T) (G := E)
  rw [hE g x, hE g' y, hE (g * g'), mul_smul, hE g (g' • 1)]
  exact mul_mul_mul_comm (G := T ⟶ E) _ _ _ _

/-- XI.2: let `E` and `E'` be groups which are bundles on `A` with group `G`, such that the projections are homomorphisms
and `G` acts by translations. A map of bundles `E ⟶ E'` which preserves the origin is a homomorphism. -/
theorem IsBundleOver.isMonHom_of_equivariant [GrpObj E] [IsMonHom π] (h : IsBundleOver J G π)
    (hE : ∀ ⦃T : C⦄ (g : T ⟶ G) (x : T ⟶ E), g • x = (g • (1 : T ⟶ E)) * x) {E' : C} [ModObj G E'] [GrpObj E']
    [IsCommMonObj E] [IsCommMonObj E'] {π' : E' ⟶ A} [IsMonHom π'] (h' : IsBundleOver J G π')
    (hE' : ∀ ⦃T : C⦄ (g : T ⟶ G) (x : T ⟶ E'), g • x = (g • (1 : T ⟶ E')) * x)
    (hr : IsRigid A A G η[A]) (f : E ⟶ E') (hf : f ≫ π' = π)
    (hsmul : ∀ ⦃T : C⦄ (g : T ⟶ G) (x : T ⟶ E), (g • x) ≫ f = g • (x ≫ f)) (hη : η[E] ≫ f = η[E']) : IsMonHom f := by
  have hone {T : C} : (1 : T ⟶ E) ≫ f = 1 := by rw [Hom.one_def, Category.assoc, hη, Hom.one_def]
  have hs := smul_mul_smul_of_translation hE
  have hs' := smul_mul_smul_of_translation hE'
  obtain ⟨d, hd⟩ := h'.exists_smul ((fst E E ≫ f) * (snd E E ≫ f)) ((fst E E * snd E E) ≫ f) (by
    rw [MonObj.mul_comp, Category.assoc, Category.assoc, Category.assoc, hf, MonObj.mul_comp])
  have hd' ⦃T : C⦄ (x y : T ⟶ E) : (lift x y ≫ d) • ((x ≫ f) * (y ≫ f)) = (x * y) ≫ f := by
    have := congrArg (lift x y ≫ ·) hd
    simp only [ModObj.comp_smul, MonObj.comp_mul, lift_fst_assoc, lift_snd_assoc] at this
    rw [this, ← Category.assoc, MonObj.comp_mul, lift_fst, lift_snd]
  have hd1 : d = 1 := by
    refine eq_one_of_isRigid h.locallyLifts h.locallyLifts (f₀ := η[E]) (by rwa [IsMonHom.one_hom])
      (IsMonHom.one_hom π) d (fun T x x' y y' hx hy ↦ ?_) ?_ ?_
    · obtain ⟨g, rfl⟩ := h.exists_smul x x' hx
      obtain ⟨g₁, rfl⟩ := h.exists_smul y y' hy
      refine h'.smul_injective (x := ((g • x) ≫ f) * ((g₁ • y) ≫ f)) ?_
      rw [hd', hs, hsmul, hsmul, hsmul, hs', smul_smul, hom_mul_comm _ (g * g₁), ← smul_smul, hd']
    · refine h'.smul_injective (x := (𝟙 E ≫ f) * ((toUnit E ≫ η[E]) ≫ f)) ?_
      rw [hd', one_smul, ← Hom.one_def, hone, _root_.mul_one, _root_.mul_one]
    · refine h'.smul_injective (x := ((toUnit E ≫ η[E]) ≫ f) * (𝟙 E ≫ f)) ?_
      rw [hd', one_smul, ← Hom.one_def, hone, _root_.one_mul, _root_.one_mul]
  refine ⟨hη, ?_⟩
  have := hd' (fst E E) (snd E E)
  rw [hd1, MonObj.comp_one, one_smul, Hom.mul_def, Hom.mul_def, lift_fst_snd, Category.id_comp] at this
  rw [← this]
  congr 1
  ext1 <;> simp

end SGA.SGA1.ExposeXI
