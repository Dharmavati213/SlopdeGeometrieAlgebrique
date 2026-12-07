/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA3.ExposeX.PointFamilies

/-!
# Lifting groups of multiplicative type along a universal homeomorphism

Let `j : S₀ ⟶ S` be a universal homeomorphism, and `P ⟶ S` a morphism which has sections locally for the fpqc topology.

* `exists_lift_of_covering`: let `H₀` be a group scheme over `S₀`, and `A` a group of multiplicative type over `P`, such that `A` and
  `H₀` have isomorphic base changes to `P ×_S S₀`. There is a group of multiplicative type `H` over `S` with `H_P ≅ A` and
  `H_{S₀} ≅ H₀`. This is the argument of SGA 3 X 2.1 for the second assertion.
-/

universe u

open CategoryTheory Limits Opposite AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
open MonObj SGA.SGA3.ExposeVIII SGA.SGA3.ExposeIX GroupScheme

namespace SGA.SGA3.ExposeX

variable {S : Scheme.{u}}

section LocalSections

variable {P : Over S}

/-- "Having sections locally for the fpqc topology" is stable under base change. -/
lemma HasLocalSections.baseChange (hP : HasLocalSections P) (J : Over S) :
    HasLocalSections (S := J.left) (Over.mk (snd P J).left) := fun s ↦ by
  obtain ⟨U, B, f, σ, hs, h1, h2, h3, hσ⟩ := hP (J.hom s)
  let f₀ : pullback f (J.hom ∣_ U) ⟶ J.hom ⁻¹ᵁ U := pullback.snd f (J.hom ∣_ U)
  let σ₀ : pullback f (J.hom ∣_ U) ⟶ pullback P.hom J.hom :=
    pullback.lift (pullback.fst f (J.hom ∣_ U) ≫ σ) (f₀ ≫ (J.hom ⁻¹ᵁ U).ι) (by
      rw [Category.assoc, Category.assoc, hσ, ← morphismRestrict_ι, pullback.condition_assoc])
  exact ⟨J.hom ⁻¹ᵁ U, _, f₀, σ₀, hs, inferInstance, inferInstance, inferInstance, pullback.lift_snd _ _ _⟩

/-- Being of multiplicative type can be checked on a morphism which has sections locally for the fpqc topology. -/
theorem isMultiplicativeType_of_hasLocalSections (hP : HasLocalSections P) {H : Grp (Over S)}
    (h : IsMultiplicativeType ((GroupScheme.baseChange P.hom).obj H)) : IsMultiplicativeType H :=
  isMultiplicativeType_of_fpqc_local fun s ↦ by
    obtain ⟨U, B, f, σ, hs, h1, h2, h3, hσ⟩ := hP s
    exact ⟨U, B, f, hs, h1, h2, h3, (h.baseChange σ).of_comp' hσ⟩

/-- A flat and surjective morphism which is locally of finite presentation has sections locally for the fpqc topology. -/
theorem hasLocalSections_of_flat [Flat P.hom] [Surjective P.hom] [LocallyOfFinitePresentation P.hom] : HasLocalSections P :=
  fun s ↦ by
    obtain ⟨y, rfl⟩ := P.hom.surjective s
    obtain ⟨U, W, g, h, hU, h1, h2, h3, h4⟩ := exists_fpqc_of_flat P.hom ⊤ y trivial
    exact ⟨U, W, g, h ≫ (⊤ : P.left.Opens).ι, hU, h1, h2, h3, (Category.assoc _ _ _).trans h4⟩

end LocalSections

section Cast

variable {P : Over S} {A : Grp (Over P.left)} {Z Z' : Over S}

/-- The points over equal maps. -/
noncomputable def ptsCast {a a' : Z ⟶ P} (e : a = a') : PtsOver A a ≃* PtsOver A a' :=
  MonoidHom.toMulEquiv (pull (𝟙 Z) ((Category.id_comp a).trans e)) (pull (𝟙 Z) ((Category.id_comp a').trans e.symm))
    (MonoidHom.ext fun _ ↦ ptsOver_ext ((Category.id_comp _).trans (Category.id_comp _)))
    (MonoidHom.ext fun _ ↦ ptsOver_ext ((Category.id_comp _).trans (Category.id_comp _)))

lemma ptsCast_left {a a' : Z ⟶ P} (e : a = a') (x : PtsOver A a) : (ptsCast e x).left = x.left := Category.id_comp _

lemma ptsCast_symm_left {a a' : Z ⟶ P} (e : a = a') (x : PtsOver A a') : ((ptsCast e).symm x).left = x.left :=
  Category.id_comp _

end Cast

section Lift

variable {S₀ : Scheme.{u}} {j : S₀ ⟶ S} {P : Over S} {A : Grp (Over P.left)} {H₀ : Grp (Over (Over.mk j).left)}
  (e₀ : (GroupScheme.baseChange (fst P (Over.mk j)).left).obj A ≅ (GroupScheme.baseChange (snd P (Over.mk j)).left).obj H₀)
  {Z Z' Z'' : Over S}

/-- The identification of the points of `A` and `H₀` over a map to `P ×_S S₀`. -/
noncomputable def epsPair (m : Z ⟶ P ⊗ Over.mk j) : PtsOver A (m ≫ fst P (Over.mk j)) ≃* PtsOver H₀ (m ≫ snd P (Over.mk j)) :=
  ((pE A (fst P (Over.mk j)) m).symm.trans (postcompMulEquiv e₀ (overLeft m))).trans (pE H₀ (snd P (Over.mk j)) m)

lemma epsPair_pull (m : Z ⟶ P ⊗ Over.mk j) (k : Z' ⟶ Z) (x : PtsOver A (m ≫ fst P (Over.mk j))) :
    epsPair e₀ (k ≫ m) (pull k (Category.assoc k m _).symm x) = pull k (Category.assoc k m _).symm (epsPair e₀ m x) := by
  have h1 := pE_symm_pull (fst P (Over.mk j)) m k x
  have h2 := pE_comp (snd P (Over.mk j)) m k (postcompMulEquiv e₀ (overLeft m) ((pE A (fst P (Over.mk j)) m).symm x))
  refine Eq.trans ?_ h2
  refine congrArg (pE H₀ (snd P (Over.mk j)) (k ≫ m)) ?_
  refine (congrArg (postcompMulEquiv e₀ (overLeft (k ≫ m))) h1).trans ?_
  exact Category.assoc (overLeftMap m k) ((pE A (fst P (Over.mk j)) m).symm x) e₀.hom.hom.hom

/-- The identification of the points of `A` over `a` with the points of `H₀` over `c`. -/
noncomputable def eps (a : Z ⟶ P) (c : Z ⟶ Over.mk j) : PtsOver A a ≃* PtsOver H₀ c :=
  ((ptsCast (lift_fst a c).symm).trans (epsPair e₀ (lift a c))).trans (ptsCast (lift_snd a c))

lemma eps_left (k : Z' ⟶ Z) {a : Z ⟶ P} {c : Z ⟶ Over.mk j} {a' : Z' ⟶ P} {c' : Z' ⟶ Over.mk j} (ha : k ≫ a = a') (hc : k ≫ c = c')
    (x : PtsOver A a) : (eps e₀ a' c' (pull k ha x)).left = k.left ≫ (eps e₀ a c x).left := by
  subst ha hc
  have key {m : Z ⟶ P ⊗ Over.mk j} {m' : Z' ⟶ P ⊗ Over.mk j} (hm : k ≫ m = m') (y : PtsOver A (m ≫ fst P (Over.mk j)))
      (y' : PtsOver A (m' ≫ fst P (Over.mk j))) (hy : y'.left = k.left ≫ y.left) :
      (epsPair e₀ m' y').left = k.left ≫ (epsPair e₀ m y).left := by
    subst hm
    have e : y' = pull k (Category.assoc k m _).symm y := ptsOver_ext hy
    rw [e, epsPair_pull]
    rfl
  refine (ptsCast_left (lift_snd (k ≫ a) (k ≫ c)) _).trans ((key (comp_lift k a c) (ptsCast (lift_fst a c).symm x)
    (ptsCast (lift_fst (k ≫ a) (k ≫ c)).symm (pull k rfl x)) ?_).trans
      (congrArg (k.left ≫ ·) (ptsCast_left (lift_snd a c) _).symm))
  rw [ptsCast_left, ptsCast_left, pull_left]

lemma eps_pull (k : Z' ⟶ Z) {a : Z ⟶ P} {c : Z ⟶ Over.mk j} {a' : Z' ⟶ P} {c' : Z' ⟶ Over.mk j} (ha : k ≫ a = a') (hc : k ≫ c = c')
    (x : PtsOver A a) : eps e₀ a' c' (pull k ha x) = pull k hc (eps e₀ a c x) := ptsOver_ext (eps_left e₀ k ha hc x)

lemma eps_symm_pull (k : Z' ⟶ Z) {a : Z ⟶ P} {c : Z ⟶ Over.mk j} {a' : Z' ⟶ P} {c' : Z' ⟶ Over.mk j} (ha : k ≫ a = a')
    (hc : k ≫ c = c') (x : PtsOver H₀ c) : (eps e₀ a' c').symm (pull k hc x) = pull k ha ((eps e₀ a c).symm x) := by
  refine (eps e₀ a' c').injective ?_
  rw [MulEquiv.apply_symm_apply, eps_pull e₀ k ha hc, MulEquiv.apply_symm_apply]

/-- The identification of the points of `A` over `a` and over `b`, for schemes over `S₀`. -/
noncomputable def trJ (a b : Z ⟶ P) (c : Z ⟶ Over.mk j) : PtsOver A a ≃* PtsOver A b := (eps e₀ a c).trans (eps e₀ b c).symm

lemma trJ_pull (k : Z' ⟶ Z) {a b : Z ⟶ P} {c : Z ⟶ Over.mk j} {a' b' : Z' ⟶ P} {c' : Z' ⟶ Over.mk j} (ha : k ≫ a = a')
    (hb : k ≫ b = b') (hc : k ≫ c = c') (x : PtsOver A a) : trJ e₀ a' b' c' (pull k ha x) = pull k hb (trJ e₀ a b c x) := by
  change (eps e₀ b' c').symm (eps e₀ a' c' (pull k ha x)) = pull k hb ((eps e₀ b c).symm (eps e₀ a c x))
  rw [eps_pull e₀ k ha hc, eps_symm_pull e₀ k hb hc]

lemma trJ_trJ (a b d : Z ⟶ P) (c : Z ⟶ Over.mk j) (x : PtsOver A a) : trJ e₀ b d c (trJ e₀ a b c x) = trJ e₀ a d c x := by
  change (eps e₀ d c).symm (eps e₀ b c ((eps e₀ b c).symm (eps e₀ a c x))) = (eps e₀ d c).symm (eps e₀ a c x)
  rw [MulEquiv.apply_symm_apply]

lemma trJ_self (a : Z ⟶ P) (c : Z ⟶ Over.mk j) (x : PtsOver A a) : trJ e₀ a a c x = x :=
  MulEquiv.symm_apply_apply (eps e₀ a c) x

variable (hj : IsUniversalHomeomorph j) (hA : IsMultiplicativeType A)

include hj hA in
/-- The identification on `P × P`, over `S`. -/
lemma exists_trUniv : ∃ ψ : PtsHom A A (fst P P) (snd P P), ∀ ⦃Z : Over S⦄ (m : Z ⟶ P ⊗ P) (c : Z ⟶ Over.mk j) (x),
    ψ.app m x = trJ e₀ (m ≫ fst P P) (m ≫ snd P P) c x := by
  obtain ⟨ψ, hψ⟩ := PtsHom.exists_of_universalHomeomorph (a := fst P P) (b := snd P P) hj hA hA
    (fun Z m c ↦ (trJ e₀ (m ≫ fst P P) (m ≫ snd P P) c).toMonoidHom)
    fun Z Z' m c k x ↦ trJ_pull e₀ k (Category.assoc k m _).symm (Category.assoc k m _).symm rfl x
  exact ⟨ψ, fun Z m c x ↦ by rw [hψ m c]; rfl⟩

/-- A natural family on `P × P`, as identifications of the points over two maps to `P`. -/
noncomputable def trOf (ψ : PtsHom A A (fst P P) (snd P P)) (a b : Z ⟶ P) : PtsOver A a →* PtsOver A b :=
  ((ptsCast (lift_snd a b)).toMonoidHom.comp (ψ.app (lift a b))).comp (ptsCast (lift_fst a b).symm).toMonoidHom

lemma trOf_left (ψ : PtsHom A A (fst P P) (snd P P)) (a b : Z ⟶ P) (x : PtsOver A a) :
    (trOf ψ a b x).left = (ψ.app (lift a b) (ptsCast (lift_fst a b).symm x)).left :=
  ptsCast_left (lift_snd a b) _

lemma trOf_pull (ψ : PtsHom A A (fst P P) (snd P P)) (k : Z' ⟶ Z) {a b : Z ⟶ P} {a' b' : Z' ⟶ P} (ha : k ≫ a = a') (hb : k ≫ b = b')
    (x : PtsOver A a) : trOf ψ a' b' (pull k ha x) = pull k hb (trOf ψ a b x) := by
  subst ha hb
  refine ptsOver_ext ?_
  rw [pull_left, trOf_left, trOf_left]
  refine ψ.app_left k (comp_lift k a b).symm _ _ ?_
  rw [ptsCast_left, ptsCast_left, pull_left]

lemma trOf_eq_trJ {ψ : PtsHom A A (fst P P) (snd P P)} (hψ : ∀ ⦃Z : Over S⦄ (m : Z ⟶ P ⊗ P) (c : Z ⟶ Over.mk j) (x),
    ψ.app m x = trJ e₀ (m ≫ fst P P) (m ≫ snd P P) c x) (a b : Z ⟶ P) (c : Z ⟶ Over.mk j) (x : PtsOver A a) :
    trOf ψ a b x = trJ e₀ a b c x := by
  refine ptsOver_ext ?_
  rw [trOf_left, hψ _ c]
  have h1 := trJ_pull e₀ (𝟙 Z) (a' := lift a b ≫ fst P P) (b' := lift a b ≫ snd P P) (c' := c)
    (by rw [Category.id_comp, lift_fst]) (by rw [Category.id_comp, lift_snd]) (Category.id_comp c) x
  exact (congrArg (fun y : PtsOver A _ ↦ y.left) h1).trans (Category.id_comp _)

include hj hA in
/-- The descent datum on `A` defined by the isomorphism over `P ×_S S₀`. -/
lemma exists_groupDescent : ∃ D : GroupDescent A, ∀ ⦃Z : Over S⦄ (a b : Z ⟶ P) (c : Z ⟶ Over.mk j) (x : PtsOver A a),
    D.tr a b x = trJ e₀ a b c x := by
  obtain ⟨ψ, hψ⟩ := exists_trUniv e₀ hj hA
  have hid {Z : Over S} {a : Z ⟶ P} :
      Function.Injective (pull (G' := A) (𝟙 Z) (a := a) (a' := 𝟙 Z ≫ a) (rfl : 𝟙 Z ≫ a = 𝟙 Z ≫ a)) :=
    fun x y h ↦ ptsOver_ext (((Category.id_comp _).symm.trans congr(($h).left)).trans (Category.id_comp _))
  refine ⟨⟨fun a b ↦ trOf ψ a b, fun h e e' x ↦ trOf_pull ψ h e e' x, fun {Z} a b d x ↦ ?_, fun {Z} a x ↦ ?_⟩,
    fun Z a b c x ↦ trOf_eq_trJ e₀ hψ a b c x⟩
  · let Φ : PtsHom A A a d :=
      ⟨fun Z' h ↦ (trOf ψ (h ≫ b) (h ≫ d)).comp (trOf ψ (h ≫ a) (h ≫ b)), fun Z' Z'' h k x ↦ by
        rw [MonoidHom.comp_apply, MonoidHom.comp_apply, trOf_pull ψ k _ (Category.assoc k h b).symm, trOf_pull ψ k]⟩
    let Φ' : PtsHom A A a d := ⟨fun Z' h ↦ trOf ψ (h ≫ a) (h ≫ d), fun Z' Z'' h k x ↦ trOf_pull ψ k _ _ x⟩
    have hΦ : Φ = Φ' := PtsHom.ext_of_universalHomeomorph hj hA hA fun Z' h c ↦ MonoidHom.ext fun x ↦ by
      change trOf ψ (h ≫ b) (h ≫ d) (trOf ψ (h ≫ a) (h ≫ b) x) = trOf ψ (h ≫ a) (h ≫ d) x
      rw [trOf_eq_trJ e₀ hψ _ _ c, trOf_eq_trJ e₀ hψ _ _ c, trOf_eq_trJ e₀ hψ _ _ c, trJ_trJ]
    have h1 := congrArg (fun Θ : PtsHom A A a d ↦ Θ.app (𝟙 Z) (pull (𝟙 Z) rfl x)) hΦ
    have h2 : trOf ψ (𝟙 Z ≫ b) (𝟙 Z ≫ d) (trOf ψ (𝟙 Z ≫ a) (𝟙 Z ≫ b) (pull (𝟙 Z) rfl x)) =
      trOf ψ (𝟙 Z ≫ a) (𝟙 Z ≫ d) (pull (𝟙 Z) rfl x) := h1
    rw [trOf_pull ψ (𝟙 Z) rfl rfl, trOf_pull ψ (𝟙 Z) rfl rfl, trOf_pull ψ (𝟙 Z) rfl rfl] at h2
    exact hid h2
  · let Φ : PtsHom A A a a := ⟨fun Z' h ↦ trOf ψ (h ≫ a) (h ≫ a), fun Z' Z'' h k x ↦ trOf_pull ψ k _ _ x⟩
    let Φ' : PtsHom A A a a := ⟨fun Z' h ↦ MonoidHom.id _, fun Z' Z'' h k x ↦ rfl⟩
    have hΦ : Φ = Φ' := PtsHom.ext_of_universalHomeomorph hj hA hA fun Z' h c ↦ MonoidHom.ext fun x ↦ by
      change trOf ψ (h ≫ a) (h ≫ a) x = x
      rw [trOf_eq_trJ e₀ hψ _ _ c, trJ_self]
    have h1 := congrArg (fun Θ : PtsHom A A a a ↦ Θ.app (𝟙 Z) (pull (𝟙 Z) rfl x)) hΦ
    have h2 : trOf ψ (𝟙 Z ≫ a) (𝟙 Z ≫ a) (pull (𝟙 Z) rfl x) = pull (𝟙 Z) rfl x := h1
    rw [trOf_pull ψ (𝟙 Z) rfl rfl] at h2
    exact hid h2

section Iso

variable {H : Grp (Over S)} (e : (GroupScheme.baseChange P.hom).obj H ≅ A)

/-- The identification of the points of `H` with the points of `H₀`, if one has a map to `P`. -/
noncomputable def ptsH (a : Z ⟶ P) (c : Z ⟶ Over.mk j) : (Z ⟶ H.X) ≃* PtsOver H₀ c :=
  ((leftPoints H a).trans (postcompMulEquiv e (overLeft a))).trans (eps e₀ a c)

lemma ptsH_apply (a : Z ⟶ P) (c : Z ⟶ Over.mk j) (x : Z ⟶ H.X) :
    ptsH e₀ e a c x = eps e₀ a c (leftPoints H a x ≫ e.hom.hom.hom) := rfl

lemma ptsH_pull (k : Z' ⟶ Z) {a : Z ⟶ P} {c : Z ⟶ Over.mk j} {a' : Z' ⟶ P} {c' : Z' ⟶ Over.mk j} (ha : k ≫ a = a') (hc : k ≫ c = c')
    (x : Z ⟶ H.X) : ptsH e₀ e a' c' (k ≫ x) = pull k hc (ptsH e₀ e a c x) := by
  subst ha hc
  rw [ptsH_apply, ptsH_apply, ← eps_pull e₀ k rfl rfl, leftPoints_comp]
  exact congrArg (eps e₀ (k ≫ a) (k ≫ c)) (Category.assoc _ _ _)

lemma ptsH_symm_pull (k : Z' ⟶ Z) {a : Z ⟶ P} {c : Z ⟶ Over.mk j} {a' : Z' ⟶ P} {c' : Z' ⟶ Over.mk j} (ha : k ≫ a = a')
    (hc : k ≫ c = c') (x : PtsOver H₀ c) : (ptsH e₀ e a' c').symm (pull k hc x) = k ≫ (ptsH e₀ e a c).symm x := by
  refine (ptsH e₀ e a' c').injective ?_
  rw [MulEquiv.apply_symm_apply, ptsH_pull e₀ e k ha hc, MulEquiv.apply_symm_apply]

/-- The group scheme over `S₀` defined by `H`. -/
noncomputable abbrev redJ (j : S₀ ⟶ S) (H : Grp (Over S)) : Grp (Over (Over.mk j).left) := (GroupScheme.baseChange j).obj H

/-- `P ×_S S₀`, as a scheme over `S₀`. -/
noncomputable abbrev coverJ (j : S₀ ⟶ S) (P : Over S) : Over (Over.mk j).left := Over.mk (snd P (Over.mk j)).left

/-- A scheme over `S₀`, as a scheme over `S` with a map to `S₀`. -/
noncomputable abbrev mapJ (Y : Over (Over.mk j).left) : (Over.map j).obj Y ⟶ Over.mk j := Over.homMk Y.hom rfl

/-- The map to `P` defined by a map to `P ×_S S₀`. -/
noncomputable abbrev mapP {Y : Over (Over.mk j).left} (y : Y ⟶ coverJ j P) : (Over.map j).obj Y ⟶ P :=
  Over.homMk (y.left ≫ (fst P (Over.mk j)).left) (by
    have h1 : (fst P (Over.mk j)).left ≫ P.hom = (snd P (Over.mk j)).left ≫ j :=
      (Over.w (fst P (Over.mk j))).trans (Over.w (snd P (Over.mk j))).symm
    have h2 : y.left ≫ (snd P (Over.mk j)).left = Y.hom := Over.w y
    change (y.left ≫ (fst P (Over.mk j)).left) ≫ P.hom = Y.hom ≫ j
    rw [Category.assoc, h1, reassoc_of% h2])

/-- The points of `H_{S₀}` are the points of `H₀`, if one has a map to `P`. -/
noncomputable def ptsJ {Y : Over (Over.mk j).left} (y : Y ⟶ coverJ j P) : (Y ⟶ (redJ j H).X) ≃* (Y ⟶ H₀.X) :=
  (GroupScheme.pointsMulEquiv j H.X Y).trans (ptsH e₀ e (mapP y) (mapJ Y))

lemma ptsJ_comp {Y Y' : Over (Over.mk j).left} (y : Y ⟶ coverJ j P) (k : Y' ⟶ Y) (x : Y ⟶ (redJ j H).X) :
    ptsJ e₀ e (k ≫ y) (k ≫ x) = k ≫ ptsJ e₀ e y x := by
  have h1 := GroupScheme.pointsMulEquiv_comp j H.X k x
  refine (congrArg (ptsH e₀ e (mapP (k ≫ y)) (mapJ Y')) h1).trans ?_
  have e1 : (Over.map j).map k ≫ mapP y = mapP (k ≫ y) := Over.OverMorphism.ext (Category.assoc _ _ _).symm
  have e2 : (Over.map j).map k ≫ mapJ Y = mapJ Y' := Over.OverMorphism.ext (Over.w k)
  exact (ptsH_pull e₀ e ((Over.map j).map k) e1 e2 _).trans (ptsOver_ext rfl)

lemma ptsJ_symm_comp {Y Y' : Over (Over.mk j).left} (y : Y ⟶ coverJ j P) (k : Y' ⟶ Y) (x : Y ⟶ H₀.X) :
    (ptsJ e₀ e (k ≫ y)).symm (k ≫ x) = k ≫ (ptsJ e₀ e y).symm x := by
  refine (ptsJ e₀ e (k ≫ y)).injective ?_
  rw [MulEquiv.apply_symm_apply, ptsJ_comp, MulEquiv.apply_symm_apply]

variable (D : GroupDescent A) (hD : ∀ ⦃Z : Over S⦄ (a b : Z ⟶ P) (c : Z ⟶ Over.mk j) (x : PtsOver A a), D.tr a b x = trJ e₀ a b c x)
  (he : ∀ ⦃Z : Over S⦄ (a b : Z ⟶ P) (x : Z ⟶ H.X), D.tr a b (leftPoints H a x ≫ e.hom.hom.hom) = leftPoints H b x ≫ e.hom.hom.hom)

include hD he in
lemma ptsH_eq (a b : Z ⟶ P) (c : Z ⟶ Over.mk j) : ptsH e₀ e a c = ptsH e₀ e b c := by
  refine MulEquiv.ext fun x ↦ ?_
  rw [ptsH_apply, ptsH_apply, ← he a b x, hD a b c]
  exact (MulEquiv.apply_symm_apply (eps e₀ b c) _).symm

include hD he in
/-- The group `H` is a lifting of `H₀`. -/
lemma nonempty_redJ_iso (hP : HasLocalSections P) : Nonempty (redJ j H ≅ H₀) := by
  have hP₀ : HasLocalSections (coverJ j P) := hP.baseChange (Over.mk j)
  have hind {Y : Over (Over.mk j).left} (y y' : Y ⟶ coverJ j P) : ptsJ e₀ e y = ptsJ e₀ e y' :=
    congrArg ((GroupScheme.pointsMulEquiv j H.X Y).trans) (ptsH_eq e₀ e D hD he (mapP y) (mapP y') (mapJ Y))
  let φ : HomSections (redJ j H) H₀ (coverJ j P) := HomSections.mk' (fun Y y x ↦ ptsJ e₀ e y x) (fun Y y x x' ↦ map_mul _ _ _)
    fun Y Y' y k x ↦ ptsJ_comp e₀ e y k x
  let ψ : HomSections H₀ (redJ j H) (coverJ j P) := HomSections.mk' (fun Y y x ↦ (ptsJ e₀ e y).symm x)
    (fun Y y x x' ↦ map_mul (ptsJ e₀ e y).symm _ _) fun Y Y' y k x ↦ ptsJ_symm_comp e₀ e y k x
  obtain ⟨u, hu⟩ := exists_sectionOf_eq hP₀ φ (HomSections.ext_app fun Y f x ↦ by
    change ptsJ e₀ e (f ≫ fst _ _) x = ptsJ e₀ e (f ≫ snd _ _) x
    rw [hind])
  obtain ⟨v, hv⟩ := exists_sectionOf_eq hP₀ ψ (HomSections.ext_app fun Y f x ↦ by
    change (ptsJ e₀ e (f ≫ fst _ _)).symm x = (ptsJ e₀ e (f ≫ snd _ _)).symm x
    rw [hind])
  have hu' {Y : Over (Over.mk j).left} (y : Y ⟶ coverJ j P) (x : Y ⟶ (redJ j H).X) : x ≫ u.hom.hom = ptsJ e₀ e y x :=
    congrArg (fun χ : HomSections (redJ j H) H₀ (coverJ j P) ↦ χ.app y x) hu
  have hv' {Y : Over (Over.mk j).left} (y : Y ⟶ coverJ j P) (x : Y ⟶ H₀.X) : x ≫ v.hom.hom = (ptsJ e₀ e y).symm x :=
    congrArg (fun χ : HomSections H₀ (redJ j H) (coverJ j P) ↦ χ.app y x) hv
  refine ⟨⟨u, v, sectionOf_injective hP₀ (HomSections.ext_app fun Y y x ↦ ?_),
    sectionOf_injective hP₀ (HomSections.ext_app fun Y y x ↦ ?_)⟩⟩
  · refine (Category.assoc x u.hom.hom v.hom.hom).symm.trans ?_
    rw [hu' y, hv' y, MulEquiv.symm_apply_apply]
    exact (Category.comp_id x).symm
  · refine (Category.assoc x v.hom.hom u.hom.hom).symm.trans ?_
    rw [hv' y, hu' y, MulEquiv.apply_symm_apply]
    exact (Category.comp_id x).symm

end Iso

include e₀ hj hA in
/-- X 2.1, the lifting of groups. Let `j : S₀ ⟶ S` be a universal homeomorphism, and `P ⟶ S` a morphism with sections locally for the
fpqc topology. Let `H₀` be a group scheme over `S₀`, and `A` a group of multiplicative type over `P`, with isomorphic base changes to
`P ×_S S₀`. There is a group of multiplicative type `H` over `S` with `H_P ≅ A` and `H_{S₀} ≅ H₀`. -/
theorem exists_lift_of_covering (hP : HasLocalSections P) : ∃ H : Grp (Over S), IsMultiplicativeType H ∧
    Nonempty ((GroupScheme.baseChange P.hom).obj H ≅ A) ∧ Nonempty ((GroupScheme.baseChange j).obj H ≅ H₀) := by
  obtain ⟨D, hD⟩ := exists_groupDescent e₀ hj hA
  have := hA.isAffineHom
  obtain ⟨H, e, -, he⟩ := D.exists_grp hP
  exact ⟨H, isMultiplicativeType_of_hasLocalSections hP (hA.of_iso e), ⟨e⟩, nonempty_redJ_iso e₀ e D hD he hP⟩

end Lift

end SGA.SGA3.ExposeX
