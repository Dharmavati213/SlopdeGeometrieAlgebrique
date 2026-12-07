/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA3.ExposeX.ClassificationPrincipal

/-!
# Homomorphisms between groups over different bases

Let `P` and `Q` be `S`-schemes, `A` a group scheme over `P`, and `B` a group scheme over `Q`. Let `a : Z ⟶ P` and `b : Z ⟶ Q` be maps
of `S`-schemes. A homomorphism over `Z` from `a^* A` to `b^* B` is a natural family of homomorphisms `A(Z') → B(Z')`, for all
`Z`-schemes `Z'` (`PtsHom`).

* `PtsHom.ext_of_universalHomeomorph`, `PtsHom.exists_of_universalHomeomorph`: if `A` and `B` are of multiplicative type and
  `j : S₀ ⟶ S` is a universal homeomorphism, such a homomorphism is determined by its restriction to `Z ×_S S₀`, and every
  homomorphism over `Z ×_S S₀` is obtained (X 2.1).
-/

universe u

open CategoryTheory Limits Opposite AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
open MonObj SGA.SGA3.ExposeVIII SGA.SGA3.ExposeIX GroupScheme

namespace SGA.SGA3.ExposeX

variable {S : Scheme.{u}} {P Q : Over S} {A : Grp (Over P.left)} {B : Grp (Over Q.left)} {Z Z' Z'' : Over S}

section PointsEquiv

/-- The points of `p^* A` over `m` are the points of `A` over `m ≫ p`. -/
noncomputable def pE (A : Grp (Over P.left)) (p : Z ⟶ P) (m : Z' ⟶ Z) :
    (overLeft m ⟶ ((GroupScheme.baseChange p.left).obj A).X) ≃* PtsOver A (m ≫ p) :=
  GroupScheme.pointsMulEquiv p.left A.X (overLeft m)

lemma pE_left (p : Z ⟶ P) (m : Z' ⟶ Z) (x : overLeft m ⟶ ((GroupScheme.baseChange p.left).obj A).X) :
    (pE A p m x).left = x.left ≫ pullback.fst A.X.hom p.left := GroupScheme.pointsMulEquiv_apply_left _ _ _ _

lemma pE_comp (p : Z ⟶ P) (m : Z' ⟶ Z) (k : Z'' ⟶ Z') (x : overLeft m ⟶ ((GroupScheme.baseChange p.left).obj A).X) :
    pE A p (k ≫ m) (overLeftMap m k ≫ x) = pull k (Category.assoc k m p).symm (pE A p m x) := by
  refine ptsOver_ext ?_
  rw [pE_left, pull_left, pE_left]
  exact Category.assoc _ _ _

lemma pE_symm_pull (p : Z ⟶ P) (m : Z' ⟶ Z) (k : Z'' ⟶ Z') (x : PtsOver A (m ≫ p)) :
    (pE A p (k ≫ m)).symm (pull k (Category.assoc k m p).symm x) = overLeftMap m k ≫ (pE A p m).symm x := by
  refine (pE A p (k ≫ m)).injective ?_
  rw [MulEquiv.apply_symm_apply, pE_comp, MulEquiv.apply_symm_apply]

end PointsEquiv

/-- A homomorphism over `Z` from `a^* A` to `b^* B`, as a natural family of homomorphisms between groups of points. -/
@[ext]
structure PtsHom (A : Grp (Over P.left)) (B : Grp (Over Q.left)) (a : Z ⟶ P) (b : Z ⟶ Q) where
  /-- The homomorphism for a `Z`-scheme. -/
  app ⦃Z' : Over S⦄ (h : Z' ⟶ Z) : PtsOver A (h ≫ a) →* PtsOver B (h ≫ b)
  nat ⦃Z' Z'' : Over S⦄ (h : Z' ⟶ Z) (k : Z'' ⟶ Z') (x : PtsOver A (h ≫ a)) :
    app (k ≫ h) (pull k (Category.assoc k h a).symm x) = pull k (Category.assoc k h b).symm (app h x)

variable {a : Z ⟶ P} {b : Z ⟶ Q}

section Family

variable {J : Over S} (φ : ∀ ⦃Z' : Over S⦄ (h : Z' ⟶ Z) (_ : Z' ⟶ J), PtsOver A (h ≫ a) →* PtsOver B (h ≫ b))
  (hφ : ∀ ⦃Z' Z'' : Over S⦄ (h : Z' ⟶ Z) (c : Z' ⟶ J) (k : Z'' ⟶ Z') (x : PtsOver A (h ≫ a)),
    φ (k ≫ h) (k ≫ c) (pull k (Category.assoc k h a).symm x) = pull k (Category.assoc k h b).symm (φ h c x))

include hφ in
lemma family_left {h : Z' ⟶ Z} {c : Z' ⟶ J} {h' : Z'' ⟶ Z} {c' : Z'' ⟶ J} (k : Z'' ⟶ Z') (hh : h' = k ≫ h) (hc : c' = k ≫ c)
    (x : PtsOver A (h ≫ a)) (x' : PtsOver A (h' ≫ a)) (hx : x'.left = k.left ≫ x.left) :
    (φ h' c' x').left = k.left ≫ (φ h c x).left := by
  subst hh hc
  have e : x' = pull k (Category.assoc k h a).symm x := ptsOver_ext hx
  rw [e, hφ]
  rfl

end Family

lemma PtsHom.app_left (φ : PtsHom A B a b) {h : Z' ⟶ Z} {h' : Z'' ⟶ Z} (k : Z'' ⟶ Z') (hh : h' = k ≫ h)
    (x : PtsOver A (h ≫ a)) (x' : PtsOver A (h' ≫ a)) (hx : x'.left = k.left ≫ x.left) :
    (φ.app h' x').left = k.left ≫ (φ.app h x).left :=
  family_left (J := 𝟙_ (Over S)) (fun _ h _ ↦ φ.app h) (fun _ _ h _ k x ↦ φ.nat h k x) (c := toUnit _) (c' := toUnit _) k hh
    (toUnit_unique _ _) x x' hx

section Sections

/-- The `Z`-scheme, as an `S`-scheme over `Z`. -/
noncomputable abbrev downHom (Y : Over Z.left) : (Over.map Z.hom).obj Y ⟶ Z := Over.homMk Y.hom rfl

/-- A natural family, as a homomorphism of group schemes over `Z`. -/
noncomputable def PtsHom.toSections (φ : PtsHom A B a b) :
    HomSections ((GroupScheme.baseChange a.left).obj A) ((GroupScheme.baseChange b.left).obj B) (𝟙_ (Over Z.left)) :=
  HomSections.mk' (fun Y _ x ↦ (pE B b (downHom Y)).symm (φ.app (downHom Y) (pE A a (downHom Y) x)))
    (fun Y _ x y ↦ by
      have h1 := map_mul (pE A a (downHom Y)) x y
      exact ((congrArg (fun z ↦ (pE B b (downHom Y)).symm (φ.app (downHom Y) z)) h1).trans
        (congrArg (pE B b (downHom Y)).symm (map_mul (φ.app (downHom Y)) _ _))).trans (map_mul (pE B b (downHom Y)).symm _ _))
    fun Y Y' _ k x ↦ by
      have e : downHom Y' = (Over.map Z.hom).map k ≫ downHom Y := Over.OverMorphism.ext (Over.w k).symm
      refine (pE B b (downHom Y')).injective ?_
      refine (MulEquiv.apply_symm_apply (pE B b (downHom Y')) _).trans (ptsOver_ext ?_)
      refine (φ.app_left ((Over.map Z.hom).map k) e (pE A a (downHom Y) x) _ ?_).trans ?_
      · exact (pE_left a (downHom Y') (k ≫ x)).trans ((Category.assoc _ _ _).trans
          (congrArg (k.left ≫ ·) (pE_left a (downHom Y) x).symm))
      · refine Eq.trans ?_ (pE_left b (downHom Y') _).symm
        refine Eq.trans ?_ (Category.assoc _ _ _).symm
        refine congrArg (k.left ≫ ·) ?_
        refine Eq.trans ?_ (pE_left b (downHom Y) _)
        rw [MulEquiv.apply_symm_apply]

/-- A homomorphism of group schemes over `Z`, as a natural family. -/
noncomputable def PtsHom.ofSections (Φ : HomSections ((GroupScheme.baseChange a.left).obj A)
    ((GroupScheme.baseChange b.left).obj B) (𝟙_ (Over Z.left))) : PtsHom A B a b where
  app Z' h := (pE B b h).toMonoidHom.comp ((Φ.1 (op (overLeft h)) (toUnit _).op).comp (pE A a h).symm.toMonoidHom)
  nat Z' Z'' h k x := by
    have h1 : Φ.app (toUnit (overLeft (k ≫ h))) (overLeftMap h k ≫ (pE A a h).symm x) =
        overLeftMap h k ≫ Φ.app (toUnit (overLeft h)) ((pE A a h).symm x) := by
      rw [← Φ.app_comp, toUnit_unique (toUnit (overLeft (k ≫ h))) (overLeftMap h k ≫ toUnit (overLeft h))]
    change pE B b (k ≫ h) (Φ.app (toUnit (overLeft (k ≫ h))) ((pE A a (k ≫ h)).symm (pull k _ x))) =
      pull k _ (pE B b h (Φ.app (toUnit (overLeft h)) ((pE A a h).symm x)))
    rw [pE_symm_pull, h1, pE_comp]

lemma PtsHom.ofSections_app (Φ : HomSections ((GroupScheme.baseChange a.left).obj A)
    ((GroupScheme.baseChange b.left).obj B) (𝟙_ (Over Z.left))) (h : Z' ⟶ Z) (x : PtsOver A (h ≫ a)) :
    (PtsHom.ofSections Φ).app h x = pE B b h (Φ.app (toUnit _) ((pE A a h).symm x)) := rfl

lemma PtsHom.toSections_app (φ : PtsHom A B a b) (Y : Over Z.left) (f : Y ⟶ 𝟙_ (Over Z.left))
    (x : Y ⟶ ((GroupScheme.baseChange a.left).obj A).X) :
    φ.toSections.app f x = (pE B b (downHom Y)).symm (φ.app (downHom Y) (pE A a (downHom Y) x)) := rfl

/-- A natural family is determined by the homomorphism of group schemes. -/
lemma PtsHom.toSections_injective : Function.Injective (PtsHom.toSections (A := A) (B := B) (a := a) (b := b)) := by
  intro φ ψ hφψ
  refine PtsHom.ext (funext fun Z' ↦ funext fun h ↦ MonoidHom.ext fun x ↦ ptsOver_ext ?_)
  have key (θ : PtsHom A B a b) : (θ.app (downHom (overLeft h)) (show PtsOver A (downHom (overLeft h) ≫ a) from x)).left =
      (θ.app h x).left := by
    refine (θ.app_left (overLeftIso h).hom ?_ x _ ?_).trans (Category.id_comp _)
    · exact Over.OverMorphism.ext (Category.id_comp _).symm
    · exact (Category.id_comp _).symm
  have h1 := congrArg (fun Φ : HomSections ((GroupScheme.baseChange a.left).obj A) ((GroupScheme.baseChange b.left).obj B)
    (𝟙_ (Over Z.left)) ↦ pE B b (downHom (overLeft h)) (Φ.app (toUnit (overLeft h))
      ((pE A a (downHom (overLeft h))).symm (show PtsOver A (downHom (overLeft h) ≫ a) from x)))) hφψ
  have h2 (θ : PtsHom A B a b) : pE B b (downHom (overLeft h)) (θ.toSections.app (toUnit (overLeft h))
      ((pE A a (downHom (overLeft h))).symm (show PtsOver A (downHom (overLeft h) ≫ a) from x))) =
      θ.app (downHom (overLeft h)) (show PtsOver A (downHom (overLeft h) ≫ a) from x) := by
    refine (MulEquiv.apply_symm_apply (pE B b (downHom (overLeft h))) _).trans ?_
    exact congrArg (θ.app (downHom (overLeft h))) (MulEquiv.apply_symm_apply (pE A a (downHom (overLeft h))) _)
  have h3 := ((h2 φ).symm.trans h1).trans (h2 ψ)
  rw [← key φ, ← key ψ, h3]

end Sections

section UniversalHomeomorph

variable {S₀ : Scheme.{u}} {j : S₀ ⟶ S} (hj : IsUniversalHomeomorph j)

/-- The base change of `j` to `Z`. -/
noncomputable abbrev jZ (j : S₀ ⟶ S) (Z : Over S) : Over Z.left := Over.mk (fst Z (Over.mk j)).left

/-- A scheme over the base change of `j` to `Z` is a scheme over `S₀`. -/
noncomputable abbrev downJ {Y : Over Z.left} (f : Y ⟶ jZ j Z) : (Over.map Z.hom).obj Y ⟶ Over.mk j :=
  Over.homMk (f.left ≫ (snd Z (Over.mk j)).left) (by
    have h1 : (snd Z (Over.mk j)).left ≫ j = (fst Z (Over.mk j)).left ≫ Z.hom :=
      (Over.w (snd Z (Over.mk j))).trans (Over.w (fst Z (Over.mk j))).symm
    have h2 : f.left ≫ (fst Z (Over.mk j)).left = Y.hom := Over.w f
    change (f.left ≫ (snd Z (Over.mk j)).left) ≫ j = Y.hom ≫ Z.hom
    rw [Category.assoc, h1, reassoc_of% h2])

include hj in
/-- X 2.1, in terms of natural families: uniqueness. -/
theorem PtsHom.ext_of_universalHomeomorph (hA : IsMultiplicativeType A) (hB : IsMultiplicativeType B) {φ ψ : PtsHom A B a b}
    (h : ∀ ⦃Z' : Over S⦄ (h : Z' ⟶ Z) (_ : Z' ⟶ Over.mk j), φ.app h = ψ.app h) : φ = ψ := by
  refine PtsHom.toSections_injective ((bijective_res (j := (fst Z (Over.mk j)).left) (hj.pullback_fst Z.hom)
    (hA.baseChange a.left) (hB.baseChange b.left)).1 (HomSections.ext_app fun Y f x ↦ ?_))
  rw [HomSections.res_app, HomSections.res_app, PtsHom.toSections_app, PtsHom.toSections_app, h (downHom Y) (downJ f)]

include hj in
/-- X 2.1, in terms of natural families: existence. A homomorphism over `Z ×_S S₀` from `a^* A` to `b^* B` comes from a homomorphism
over `Z`. -/
theorem PtsHom.exists_of_universalHomeomorph (hA : IsMultiplicativeType A) (hB : IsMultiplicativeType B)
    (φ : ∀ ⦃Z' : Over S⦄ (h : Z' ⟶ Z) (_ : Z' ⟶ Over.mk j), PtsOver A (h ≫ a) →* PtsOver B (h ≫ b))
    (hφ : ∀ ⦃Z' Z'' : Over S⦄ (h : Z' ⟶ Z) (c : Z' ⟶ Over.mk j) (k : Z'' ⟶ Z') (x : PtsOver A (h ≫ a)),
      φ (k ≫ h) (k ≫ c) (pull k (Category.assoc k h a).symm x) = pull k (Category.assoc k h b).symm (φ h c x)) :
    ∃ ψ : PtsHom A B a b, ∀ ⦃Z' : Over S⦄ (h : Z' ⟶ Z) (c : Z' ⟶ Over.mk j), ψ.app h = φ h c := by
  let Φ₀ : HomSections ((GroupScheme.baseChange a.left).obj A) ((GroupScheme.baseChange b.left).obj B) (jZ j Z) :=
    HomSections.mk' (fun Y f x ↦ (pE B b (downHom Y)).symm (φ (downHom Y) (downJ f) (pE A a (downHom Y) x)))
      (fun Y f x y ↦ by
        have h1 := map_mul (pE A a (downHom Y)) x y
        exact ((congrArg (fun z ↦ (pE B b (downHom Y)).symm (φ (downHom Y) (downJ f) z)) h1).trans
          (congrArg (pE B b (downHom Y)).symm (map_mul (φ (downHom Y) (downJ f)) _ _))).trans
            (map_mul (pE B b (downHom Y)).symm _ _))
      fun Y Y' f k x ↦ by
        have e : downHom Y' = (Over.map Z.hom).map k ≫ downHom Y := Over.OverMorphism.ext (Over.w k).symm
        have e' : downJ (k ≫ f) = (Over.map Z.hom).map k ≫ downJ f := Over.OverMorphism.ext (Category.assoc _ _ _)
        refine (pE B b (downHom Y')).injective ?_
        refine (MulEquiv.apply_symm_apply (pE B b (downHom Y')) _).trans (ptsOver_ext ?_)
        refine (family_left φ hφ ((Over.map Z.hom).map k) e e' (pE A a (downHom Y) x) _ ?_).trans ?_
        · exact (pE_left a (downHom Y') (k ≫ x)).trans ((Category.assoc _ _ _).trans
            (congrArg (k.left ≫ ·) (pE_left a (downHom Y) x).symm))
        · refine Eq.trans ?_ (pE_left b (downHom Y') _).symm
          refine Eq.trans ?_ (Category.assoc _ _ _).symm
          refine congrArg (k.left ≫ ·) ?_
          refine Eq.trans ?_ (pE_left b (downHom Y) _)
          rw [MulEquiv.apply_symm_apply]
  obtain ⟨Φ, hΦ⟩ := (bijective_res (j := (fst Z (Over.mk j)).left) (hj.pullback_fst Z.hom)
    (hA.baseChange a.left) (hB.baseChange b.left)).2 Φ₀
  refine ⟨PtsHom.ofSections Φ, fun Z' h c ↦ MonoidHom.ext fun x ↦ ptsOver_ext ?_⟩
  let f : overLeft h ⟶ jZ j Z := Over.homMk (lift h c).left (by
    change (lift h c).left ≫ (fst Z (Over.mk j)).left = h.left
    rw [← Over.comp_left, lift_fst])
  have h1 : Φ.app (toUnit (overLeft h)) ((pE A a h).symm x) = Φ₀.app f ((pE A a h).symm x) := by
    rw [← hΦ, HomSections.res_app, toUnit_unique (toUnit (overLeft h)) (f ≫ toUnit _)]
  rw [PtsHom.ofSections_app, h1]
  have h2 : pE B b h (Φ₀.app f ((pE A a h).symm x)) = φ (downHom (overLeft h)) (downJ f)
      (show PtsOver A (downHom (overLeft h) ≫ a) from x) := by
    refine (MulEquiv.apply_symm_apply (pE B b (downHom (overLeft h))) _).trans ?_
    exact congrArg (φ (downHom (overLeft h)) (downJ f)) (MulEquiv.apply_symm_apply (pE A a h) _)
  have h3 : (φ (downHom (overLeft h)) (downJ f) (show PtsOver A (downHom (overLeft h) ≫ a) from x)).left = (φ h c x).left := by
    refine (family_left φ hφ (overLeftIso h).hom ?_ ?_ x _ ?_).trans (Category.id_comp _)
    · exact Over.OverMorphism.ext (Category.id_comp _).symm
    · refine Over.OverMorphism.ext ?_
      change (lift h c).left ≫ (snd Z (Over.mk j)).left = 𝟙 _ ≫ c.left
      rw [← Over.comp_left, lift_snd, Category.id_comp]
    · exact (Category.id_comp _).symm
  exact (congrArg (fun y : PtsOver B (h ≫ b) ↦ y.left) h2).trans h3

end UniversalHomeomorph

end SGA.SGA3.ExposeX
