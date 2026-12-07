/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import Mathlib.Algebra.TrivSqZeroExt.Basic
import Mathlib.CategoryTheory.Limits.Constructions.Over.Connected
import SGA.Foundations.GroupScheme.Diagonalizable
import SGA.Foundations.GroupScheme.PushoutLocal
import SGA.Foundations.GroupScheme.SquareZero

/-!
# Square-zero thickenings of schemes

* `structureRing S`: the ring functor `O_S` on the category of schemes over `S`. Its value at `T` is
  the ring of functions `Γ(T, 𝒪_T)`.
* The category `Over S` has square-zero thickenings for `O_S`: for a module `M` over `A = Γ(T,
  𝒪_T)`, the scheme `I(T, M)` is `T ×_{Spec A} Spec(A ⊕ M)` (SGA 3 II 2.1).
* `isSplit_structureRing`: the functions on `I(T, M)` are the sums `a + m` with `a ∈ Γ(T, 𝒪_T)` and
  `m ∈ M`, for `M` free of finite type.

## References

* SGA 3, Exposé II, §2.
-/

universe u

open CategoryTheory Limits Opposite

/-- The ring `A ⊕ M` with `M · M = 0`. (This is `TrivSqZeroExt A M`, with its ring structure for a
module over a commutative ring.) -/
def SquareZeroRing (A M : Type u) : Type u := TrivSqZeroExt A M

namespace SquareZeroRing

variable (A M : Type u) [CommRing A] [AddCommGroup M] [Module A M]

/-- The action of the opposite ring. -/
@[reducible] def opModule : Module Aᵐᵒᵖ M :=
  Module.compHom M ((RingHom.id A).fromOpposite fun _ _ ↦ mul_comm _ _)

instance : CommRing (SquareZeroRing A M) :=
  letI := opModule A M
  haveI : IsCentralScalar A M := ⟨fun _ _ ↦ rfl⟩
  inferInstanceAs (CommRing (TrivSqZeroExt A M))

/-- The inclusion of `A`. -/
def inl : A →+* SquareZeroRing A M :=
  letI := opModule A M
  TrivSqZeroExt.inlHom A M

/-- The inclusion of `M`. -/
def inr : M →+ SquareZeroRing A M where
  toFun := (TrivSqZeroExt.inr : M → TrivSqZeroExt A M)
  map_zero' := rfl
  map_add' := TrivSqZeroExt.inr_add A

variable {A M}

/-- The component of an element in `A`. -/
def fst (x : SquareZeroRing A M) : A := TrivSqZeroExt.fst x

/-- The component of an element in `M`. -/
def snd (x : SquareZeroRing A M) : M := TrivSqZeroExt.snd x

lemma eq_add (x : SquareZeroRing A M) : inl A M x.fst + inr A M x.snd = x :=
  TrivSqZeroExt.inl_fst_add_inr_snd_eq x

lemma inr_mul_inr (m n : M) : inr A M m * inr A M n = 0 :=
  letI := opModule A M
  TrivSqZeroExt.inr_mul_inr A m n

lemma inl_mul_inr (a : A) (m : M) : inl A M a * inr A M m = inr A M (a • m) :=
  letI := opModule A M
  TrivSqZeroExt.inl_mul_inr a m

lemma fst_add_inr (a : A) (m : M) : fst (inl A M a + inr A M m) = a := by
  change a + 0 = a
  rw [add_zero]

lemma snd_add_inr (a : A) (m : M) : snd (inl A M a + inr A M m) = m := by
  change 0 + m = m
  rw [zero_add]

variable {B : Type u} [CommRing B]

/-- A map out of `A ⊕ M`. -/
def lift (f : A →+* B) (φ : M →+ B) (h : ∀ a m, φ (a • m) = f a * φ m)
    (h' : ∀ m n, φ m * φ n = 0) : SquareZeroRing A M →+* B where
  toFun x := f x.fst + φ x.snd
  map_one' := by
    change f 1 + φ 0 = 1
    simp
  map_zero' := by
    change f 0 + φ 0 = 0
    simp
  map_add' x y := by
    change f (x.fst + y.fst) + φ (x.snd + y.snd) = _
    simp only [map_add]
    abel
  map_mul' x y := by
    change f (x.fst * y.fst) + φ (x.fst • y.snd + y.fst • x.snd) = _
    rw [map_mul, map_add, h, h, add_mul, mul_add, mul_add, h', add_zero, mul_comm (φ x.snd),
      add_assoc]

lemma lift_inl (f : A →+* B) (φ : M →+ B) (h h') (a : A) : lift f φ h h' (inl A M a) = f a := by
  change f a + φ 0 = f a
  simp

lemma lift_inr (f : A →+* B) (φ : M →+ B) (h h') (m : M) : lift f φ h h' (inr A M m) = φ m := by
  change f 0 + φ m = φ m
  simp

lemma ringHom_ext {f g : SquareZeroRing A M →+* B} (h : ∀ a, f (inl A M a) = g (inl A M a))
    (h' : ∀ m, f (inr A M m) = g (inr A M m)) : f = g := by
  ext x
  rw [← eq_add x, map_add, map_add, h, h']

end SquareZeroRing

namespace AlgebraicGeometry

variable (S : Scheme.{u})

/-- The ring functor `O_S` on schemes over `S`: its value at `T` is `Γ(T, 𝒪_T)`. -/
noncomputable def structureRing : (Over S)ᵒᵖ ⥤ CommRingCat.{u} := (Over.forget S).op ⋙ Scheme.Γ

variable {S}

lemma structureRing_obj (T : Over S) : (structureRing S).obj (op T) = Γ(T.left, ⊤) := rfl

lemma structureRing_res {T T' : Over S} (f : T' ⟶ T) :
    SquareZero.res (structureRing S) f = f.left.appTop.hom := rfl

namespace SquareZeroScheme

variable (T : Over S) (M : Type u) [AddCommGroup M] [Module ((structureRing S).obj (op T)) M]

/-- The ring `Γ(T, 𝒪_T) ⊕ M`. -/
noncomputable abbrev ring : CommRingCat.{u} := .of (SquareZeroRing ((structureRing S).obj (op T)) M)

/-- The map `Spec(Γ(T, 𝒪_T) ⊕ M) ⟶ Spec Γ(T, 𝒪_T)`. -/
noncomputable abbrev specMap : Spec (ring T M) ⟶ Spec Γ(T.left, ⊤) :=
  Spec.map (CommRingCat.ofHom (SquareZeroRing.inl ((structureRing S).obj (op T)) M))

/-- The scheme `I(T, M)` over `S`. -/
noncomputable def obj : Over S := Over.mk (pullback.fst T.left.toSpecΓ (specMap T M) ≫ T.hom)

/-- The projection `I(T, M) ⟶ T`. -/
noncomputable def proj : obj T M ⟶ T := Over.homMk (pullback.fst _ _)

/-- The projection `I(T, M) ⟶ Spec(Γ(T, 𝒪_T) ⊕ M)`. -/
noncomputable def toSpec : (obj T M).left ⟶ Spec (ring T M) := pullback.snd _ _

lemma condition : (proj T M).left ≫ T.left.toSpecΓ = toSpec T M ≫ specMap T M :=
  pullback.condition

lemma toRingHom_toSpecΓ (X : Scheme.{u}) (a : Γ(X, ⊤)) : X.toSpecΓ.toRingHom a = a := by
  have := Scheme.Hom.toRingHom_toSpecΓ_comp (T := X) (𝟙 Γ(X, ⊤))
  rw [Spec.map_id, Category.comp_id] at this
  rw [this]
  rfl

lemma toRingHom_toSpec_inl (a : (structureRing S).obj (op T)) :
    (toSpec T M).toRingHom (SquareZeroRing.inl _ M a) =
      SquareZero.res (structureRing S) (proj T M) a := by
  have h := congr(Scheme.Hom.toRingHom $(condition T M) a)
  rw [Scheme.Hom.toRingHom_comp, Scheme.Hom.toRingHom_comp_specMap] at h
  exact h.symm.trans (congrArg (proj T M).left.appTop.hom (toRingHom_toSpecΓ T.left a))

/-- The elements of `M` as functions on `I(T, M)`. -/
noncomputable def coord : M →+ (structureRing S).obj (op (obj T M)) :=
  (toSpec T M).toRingHom.toAddMonoidHom.comp (SquareZeroRing.inr _ M)

variable {T M}

lemma coord_apply (m : M) : coord T M m = (toSpec T M).toRingHom (SquareZeroRing.inr _ M m) := rfl

variable {T' : Over S}

lemma hom_ext {g g' : T' ⟶ obj T M} (h : g ≫ proj T M = g' ≫ proj T M)
    (h' : ∀ m, SquareZero.res (structureRing S) g (coord T M m) =
      SquareZero.res (structureRing S) g' (coord T M m)) : g = g' := by
  ext1
  refine pullback.hom_ext congr(($h).left) (Scheme.Hom.toRingHom_injective ?_)
  change (g.left ≫ toSpec T M).toRingHom = (g'.left ≫ toSpec T M).toRingHom
  rw [Scheme.Hom.toRingHom_comp, Scheme.Hom.toRingHom_comp]
  refine SquareZeroRing.ringHom_ext (fun a ↦ ?_) h'
  rw [RingHom.comp_apply, RingHom.comp_apply, toRingHom_toSpec_inl]
  have := congr(SquareZero.res (structureRing S) $h a)
  rwa [SquareZero.res_comp, SquareZero.res_comp] at this

variable (f : T' ⟶ T) (φ : M →+ (structureRing S).obj (op T'))
  (hφ : ∀ a m, φ (a • m) = SquareZero.res (structureRing S) f a * φ m)
  (hφ' : ∀ m n, φ m * φ n = 0)

/-- The map of schemes `T' ⟶ Spec(Γ(T, 𝒪_T) ⊕ M)` defined by a map of modules. -/
noncomputable def toSpecOfLin : T'.left ⟶ Spec (ring T M) :=
  T'.left.toSpecΓ ≫ Spec.map (CommRingCat.ofHom (SquareZeroRing.lift
    (SquareZero.res (structureRing S) f) φ hφ hφ'))

lemma toRingHom_toSpecOfLin : (toSpecOfLin f φ hφ hφ').toRingHom =
    SquareZeroRing.lift (SquareZero.res (structureRing S) f) φ hφ hφ' :=
  Scheme.Hom.toRingHom_toSpecΓ_comp _

/-- The map `T' ⟶ I(T, M)` with given components. -/
noncomputable def lift : T' ⟶ obj T M :=
  Over.homMk (pullback.lift f.left (toSpecOfLin f φ hφ hφ') (by
    refine Scheme.Hom.toRingHom_injective ?_
    rw [Scheme.Hom.toRingHom_comp, Scheme.Hom.toRingHom_comp_specMap, toRingHom_toSpecOfLin]
    ext a
    exact (congrArg f.left.appTop.hom (toRingHom_toSpecΓ T.left a)).trans
      (SquareZeroRing.lift_inl (M := M) _ φ hφ hφ' a).symm))
    ((pullback.lift_fst_assoc _ _ _ _).trans (Over.w f))

lemma lift_proj : lift f φ hφ hφ' ≫ proj T M = f := by
  ext1
  exact pullback.lift_fst _ _ _

lemma res_lift_coord (m : M) :
    SquareZero.res (structureRing S) (lift f φ hφ hφ') (coord T M m) = φ m := by
  have h : ((lift f φ hφ hφ').left ≫ toSpec T M).toRingHom =
      SquareZeroRing.lift (SquareZero.res (structureRing S) f) φ hφ hφ' := by
    rw [← toRingHom_toSpecOfLin]
    exact congrArg _ (pullback.lift_snd _ _ _)
  have := congr($h (SquareZeroRing.inr _ M m))
  rw [Scheme.Hom.toRingHom_comp, SquareZeroRing.lift_inr] at this
  exact this

end SquareZeroScheme

open SquareZeroScheme in
/-- Schemes over `S` have square-zero thickenings (SGA 3 II 2.1). -/
noncomputable instance : SquareZero (structureRing S) where
  obj T M := SquareZeroScheme.obj T M
  proj T M := proj T M
  coord T M := coord T M
  coord_smul {T M _ _} a m := by
    rw [← toRingHom_toSpec_inl, coord_apply, coord_apply, ← SquareZeroRing.inl_mul_inr]
    exact map_mul (toSpec T M).toRingHom _ _
  coord_mul_coord {T M _ _} m n := by
    refine (map_mul (toSpec T M).toRingHom _ _).symm.trans ?_
    rw [SquareZeroRing.inr_mul_inr]
    exact map_zero (toSpec T M).toRingHom
  lift f φ hφ hφ' := lift f φ hφ hφ'
  lift_proj := lift_proj
  res_lift_coord := res_lift_coord
  hom_ext := hom_ext

open SquareZero

section Affine

variable (T : Over S) [IsAffine T.left] (M : Type u) [AddCommGroup M]
  [Module ((structureRing S).obj (op T)) M]

/-- If `T` is affine, so is `I(T, M)`. -/
instance isAffine_I : IsAffine (I (structureRing S) T M).left :=
  inferInstanceAs (IsAffine (pullback T.left.toSpecΓ (SquareZeroScheme.specMap T M)))

instance isIso_toSpec : IsIso (SquareZeroScheme.toSpec T M) :=
  inferInstanceAs (IsIso (pullback.snd T.left.toSpecΓ (SquareZeroScheme.specMap T M)))

/-- If `T` is affine, the functions on `I(T, M)` are the sums `a + m`, for any module `M`. -/
lemma bijective_of_isAffine : Function.Bijective
    fun p : (structureRing S).obj (op T) × M ↦
      res (structureRing S) (ρ (structureRing S) T M) p.1 + coord T M p.2 := by
  have hb : Function.Bijective (SquareZeroScheme.toSpec T M).toRingHom := by
    have : IsIso (SquareZeroScheme.toSpec T M).appTop := by
      have := isIso_toSpec T M
      exact inferInstanceAs (IsIso ((SquareZeroScheme.toSpec T M).app ⊤))
    exact ConcreteCategory.bijective_of_isIso ((Scheme.ΓSpecIso (SquareZeroScheme.ring T M)).inv ≫
      (SquareZeroScheme.toSpec T M).appTop)
  have h (p : (structureRing S).obj (op T) × M) :
      res (structureRing S) (ρ (structureRing S) T M) p.1 + coord T M p.2 =
        (SquareZeroScheme.toSpec T M).toRingHom
          (SquareZeroRing.inl _ M p.1 + SquareZeroRing.inr _ M p.2) := by
    rw [map_add, SquareZeroScheme.toRingHom_toSpec_inl]
    rfl
  refine ⟨fun p q hpq ↦ ?_, fun s ↦ ?_⟩
  · have := hb.1 ((h p).symm.trans (hpq.trans (h q)))
    refine Prod.ext ?_ ?_
    · simpa only [SquareZeroRing.fst_add_inr] using congrArg SquareZeroRing.fst this
    · simpa only [SquareZeroRing.snd_add_inr] using congrArg SquareZeroRing.snd this
  · obtain ⟨x, hx⟩ := hb.2 s
    exact ⟨(x.fst, x.snd), (h _).trans ((congrArg _ x.eq_add).trans hx)⟩

end Affine

section Local

/-- The part of `T` over an affine open `U`. -/
noncomputable abbrev overOpen (T : Over S) (U : T.left.affineOpens) : Over S :=
  Over.mk (U.1.ι ≫ T.hom)

/-- The inclusion of the part of `T` over an affine open. -/
noncomputable abbrev overOpenι (T : Over S) (U : T.left.affineOpens) : overOpen T U ⟶ T :=
  Over.homMk U.1.ι

instance (T : Over S) (U : T.left.affineOpens) : IsAffine (overOpen T U).left := U.2

/-- A pullback square over `S` is a pullback square of schemes. -/
lemma isPullback_left {A B C D : Over S} {f : A ⟶ B} {g : A ⟶ C} {h : B ⟶ D} {k : C ⟶ D}
    (H : IsPullback f g h k) : IsPullback f.left g.left h.left k.left :=
  H.map (Over.forget S)

/-- A function on `T` is determined by its restrictions to the affine opens. -/
lemma eq_of_res_overOpenι {T : Over S} {a b : (structureRing S).obj (op T)}
    (h : ∀ U, res (structureRing S) (overOpenι T U) a = res (structureRing S) (overOpenι T U) b) :
    a = b :=
  Scheme.OpenCover.ext_elem a b T.left.directedAffineCover h

/-- The polynomial ring in one variable over `ℤ`, in the universe `u`. -/
private noncomputable abbrev polyRing : CommRingCat.{u} := .of (ULift.{u} (Polynomial ℤ))

/-- A function as a map to the affine line. -/
private noncomputable def toLine {X : Scheme.{u}} (a : Γ(X, ⊤)) : X ⟶ Spec polyRing.{u} :=
  X.toSpecΓ ≫ Spec.map (CommRingCat.ofHom
    ((Polynomial.eval₂RingHom (Int.castRingHom Γ(X, ⊤)) a).comp ULift.ringEquiv.toRingHom))

private lemma toRingHom_toLine {X : Scheme.{u}} (a : Γ(X, ⊤)) :
    (toLine a).toRingHom ⟨Polynomial.X⟩ = a := by
  rw [toLine, Scheme.Hom.toRingHom_toSpecΓ_comp]
  exact Polynomial.eval₂_X _ _

private lemma line_ext {X : Scheme.{u}} {f g : X ⟶ Spec polyRing.{u}}
    (h : f.toRingHom ⟨Polynomial.X⟩ = g.toRingHom ⟨Polynomial.X⟩) : f = g := by
  refine Scheme.Hom.toRingHom_injective ?_
  have : f.toRingHom.comp ULift.ringEquiv.symm.toRingHom =
      g.toRingHom.comp ULift.ringEquiv.symm.toRingHom :=
    Polynomial.ringHom_ext' (RingHom.ext_int _ _) h
  ext ⟨x⟩
  exact congr($this x)

/-- Functions on the affine opens of `T` that agree for `U ≤ V` glue. The functions may live on
schemes `Z U` with `Z U = U ×_T Y`, for a scheme `Y` over `T`. -/
lemma exists_glue_res {T Y : Over S} (p : Y ⟶ T) {Z : T.left.affineOpens → Over S}
    {a : ∀ U, Z U ⟶ Y} {b : ∀ U, Z U ⟶ overOpen T U}
    (h : ∀ U, IsPullback (a U) (b U) p (overOpenι T U)) (s : ∀ U, (structureRing S).obj (op (Z U)))
    (hs : ∀ (U V : T.left.affineOpens) (_ : U ≤ V) (k : Z U ⟶ Z V), k ≫ a V = a U →
      res (structureRing S) k (s V) = s U) :
    ∃ t : (structureRing S).obj (op Y), ∀ U, res (structureRing S) (a U) t = s U := by
  obtain ⟨f, hf⟩ := AffineLocal.exists_glue p.left (fun U ↦ isPullback_left (h U))
    (fun U ↦ toLine (s U)) (fun U V hUV k hk ↦ line_ext (by
      let k' : Z U ⟶ Z V := Over.homMk k (by
        rw [← Over.w (a V), reassoc_of% hk, Over.w])
      have hk' : k' ≫ a V = a U := by ext1; exact hk
      have := hs U V hUV k' hk'
      rw [Scheme.Hom.toRingHom_comp, RingHom.comp_apply]
      exact (congrArg k.appTop.hom (toRingHom_toLine (s V))).trans
        (this.trans (toRingHom_toLine (s U)).symm)))
  refine ⟨f.toRingHom ⟨Polynomial.X⟩, fun U ↦ ?_⟩
  have := congr(Scheme.Hom.toRingHom $(hf U) ⟨Polynomial.X⟩)
  rw [Scheme.Hom.toRingHom_comp, RingHom.comp_apply] at this
  exact this.trans (toRingHom_toLine (s U))

/-- Functions on a scheme `Y` over `T` are determined by their restrictions over the affine opens of
`T`. -/
lemma eq_of_res_isPullback {T Y : Over S} (p : Y ⟶ T) {Z : T.left.affineOpens → Over S}
    {a : ∀ U, Z U ⟶ Y} {b : ∀ U, Z U ⟶ overOpen T U}
    (h : ∀ U, IsPullback (a U) (b U) p (overOpenι T U)) {s t : (structureRing S).obj (op Y)}
    (hst : ∀ U, res (structureRing S) (a U) s = res (structureRing S) (a U) t) : s = t := by
  have := AffineLocal.hom_ext p.left (fun U ↦ isPullback_left (h U)) (f := toLine s)
    (g := toLine t) (fun U ↦ line_ext (by
      rw [Scheme.Hom.toRingHom_comp, Scheme.Hom.toRingHom_comp, RingHom.comp_apply,
        RingHom.comp_apply]
      exact (congrArg (a U).left.appTop.hom (toRingHom_toLine s)).trans
        ((hst U).trans (congrArg (a U).left.appTop.hom (toRingHom_toLine t)).symm)))
  exact (toRingHom_toLine s).symm.trans (congr(Scheme.Hom.toRingHom $this ⟨Polynomial.X⟩).trans
    (toRingHom_toLine t))

end Local

section Split

variable (T : Over S) {M : Type u} [AddCommGroup M] [Module ((structureRing S).obj (op T)) M]
  {ι : Type u} [Finite ι] (b : Module.Basis ι ((structureRing S).obj (op T)) M)

/-- The restriction of a free module with basis `ι` along `f : T' ⟶ T`. -/
noncomputable def resBasis {T T' : Over S} {M : Type u} [AddCommGroup M]
    [Module ((structureRing S).obj (op T)) M] {ι : Type u} [Finite ι] (f : T' ⟶ T)
    (b : Module.Basis ι ((structureRing S).obj (op T)) M) :
    M →+ (ι → (structureRing S).obj (op T')) where
  toFun m i := res (structureRing S) f (b.repr m i)
  map_zero' := by ext; simp
  map_add' _ _ := by ext; simp

lemma resBasis_smul {T T' : Over S} {M : Type u} [AddCommGroup M]
    [Module ((structureRing S).obj (op T)) M] {ι : Type u} [Finite ι] (f : T' ⟶ T)
    (b : Module.Basis ι ((structureRing S).obj (op T)) M) (a : (structureRing S).obj (op T))
    (m : M) : resBasis f b (a • m) = res (structureRing S) f a • resBasis f b m := by
  ext i
  simp [resBasis]

open Classical in
lemma resBasis_basis {T T' : Over S} {M : Type u} [AddCommGroup M]
    [Module ((structureRing S).obj (op T)) M] {ι : Type u} [Finite ι] (f : T' ⟶ T)
    (b : Module.Basis ι ((structureRing S).obj (op T)) M) (i : ι) :
    resBasis f b (b i) = Pi.basisFun ((structureRing S).obj (op T')) ι i := by
  have := Fintype.ofFinite ι
  ext j
  simp only [resBasis, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Module.Basis.repr_self,
    Pi.basisFun_apply, Finsupp.single_apply, Pi.single_apply]
  by_cases h : i = j <;> simp [h, eq_comm]

/-- The map `I(T', ι → O(T')) ⟶ I(T, M)` defined by a basis of `M`. -/
noncomputable def mapBasis {T T' : Over S} {M : Type u} [AddCommGroup M]
    [Module ((structureRing S).obj (op T)) M] {ι : Type u} [Finite ι] (f : T' ⟶ T)
    (b : Module.Basis ι ((structureRing S).obj (op T)) M) :
    I (structureRing S) T' (ι → (structureRing S).obj (op T')) ⟶ I (structureRing S) T M :=
  SquareZero.map (structureRing S) f (resBasis f b) (resBasis_smul f b)

lemma isPullback_mapBasis {T T' : Over S} {M : Type u} [AddCommGroup M]
    [Module ((structureRing S).obj (op T)) M] {ι : Type u} [Finite ι] (f : T' ⟶ T)
    (b : Module.Basis ι ((structureRing S).obj (op T)) M) :
    IsPullback (mapBasis f b) (ρ (structureRing S) T' _) (ρ (structureRing S) T M) f :=
  isPullback_map _ f _ _ b (Pi.basisFun _ _) (resBasis_basis f b)

/-- The functions on `I(T, M)` are the sums `a + m` with `a ∈ Γ(T, 𝒪_T)` and `m ∈ M`, for `M` free
of finite type. -/
instance isSplit_structureRing : IsSplit (structureRing S) where
  bijective T M _ _ _ _ := by
    let b := Module.Free.chooseBasis ((structureRing S).obj (op T)) M
    have key (U : T.left.affineOpens) (p : (structureRing S).obj (op T) × M) :
        res (structureRing S) (mapBasis (overOpenι T U) b)
          (res (structureRing S) (ρ (structureRing S) T M) p.1 + coord T M p.2) =
        res (structureRing S) (ρ (structureRing S) (overOpen T U) _)
          (res (structureRing S) (overOpenι T U) p.1) +
          coord (overOpen T U) _ (resBasis (overOpenι T U) b p.2) := by
      rw [map_add, ← res_comp, mapBasis, map_ρ, res_comp, res_map_coord]
    have hm {m n : M} (h : ∀ U, resBasis (overOpenι T U) b m = resBasis (overOpenι T U) b n) :
        m = n := b.repr.injective (Finsupp.ext fun i ↦ eq_of_res_overOpenι fun U ↦ congrFun (h U) i)
    refine ⟨fun p q hpq ↦ ?_, fun s ↦ ?_⟩
    · have h (U : T.left.affineOpens) := (bijective_of_isAffine (overOpen T U)
        (Module.Free.ChooseBasisIndex ((structureRing S).obj (op T)) M →
          (structureRing S).obj (op (overOpen T U)))).1
        (a₁ := (res (structureRing S) (overOpenι T U) p.1, resBasis (overOpenι T U) b p.2))
        (a₂ := (res (structureRing S) (overOpenι T U) q.1, resBasis (overOpenι T U) b q.2))
        ((key U p).symm.trans ((congrArg _ hpq).trans (key U q)))
      exact Prod.ext (eq_of_res_overOpenι fun U ↦ congr(($(h U)).1)) (hm fun U ↦ congr(($(h U)).2))
    · -- the local components
      have h (U : T.left.affineOpens) := (bijective_of_isAffine (overOpen T U)
        (Module.Free.ChooseBasisIndex ((structureRing S).obj (op T)) M →
          (structureRing S).obj (op (overOpen T U)))).2
        (res (structureRing S) (mapBasis (overOpenι T U) b) s)
      choose p hp using h
      have hid (U : T.left.affineOpens) : IsPullback (overOpenι T U) (𝟙 _) (𝟙 T) (overOpenι T U) :=
        IsPullback.of_vert_isIso ⟨by simp⟩
      have hc (U V : T.left.affineOpens) (k : overOpen T U ⟶ overOpen T V)
          (hk : k ≫ overOpenι T V = overOpenι T U) :
          (res (structureRing S) k (p V).1, fun i ↦ res (structureRing S) k ((p V).2 i)) = p U := by
        refine (bijective_of_isAffine (overOpen T U) _).1 ?_
        refine Eq.trans ?_ (hp U).symm
        let g : (Module.Free.ChooseBasisIndex ((structureRing S).obj (op T)) M →
            (structureRing S).obj (op (overOpen T V))) →+
            (Module.Free.ChooseBasisIndex ((structureRing S).obj (op T)) M →
            (structureRing S).obj (op (overOpen T U))) :=
          (res (structureRing S) k).toAddMonoidHom.compLeft _
        have hg (a : (structureRing S).obj (op (overOpen T V))) m :
            g (a • m) = res (structureRing S) k a • g m := by
          ext i
          exact map_mul (res (structureRing S) k) _ _
        have e : SquareZero.map (structureRing S) k g hg ≫ mapBasis (overOpenι T V) b =
            mapBasis (overOpenι T U) b := by
          rw [mapBasis, mapBasis, map_map]
          congr 1
          ext m i
          change res _ k (res _ (overOpenι T V) _) = res _ (overOpenι T U) _
          rw [← res_comp, hk]
        rw [← e, res_comp, ← hp V, map_add, ← res_comp, map_ρ, res_comp, res_map_coord]
        rfl
      obtain ⟨a, ha⟩ := exists_glue_res (𝟙 T) hid (fun U ↦ (p U).1)
        (fun U V _ k hk ↦ congr(($(hc U V k hk)).1))
      have hmi (i : Module.Free.ChooseBasisIndex ((structureRing S).obj (op T)) M) :=
        exists_glue_res (𝟙 T) hid (fun U ↦ (p U).2 i)
          (fun U V _ k hk ↦ congr(($(hc U V k hk)).2 i))
      choose m hm' using hmi
      refine ⟨(a, b.equivFun.symm m), ?_⟩
      refine eq_of_res_isPullback (ρ (structureRing S) T M)
        (fun U ↦ isPullback_mapBasis (overOpenι T U) b) fun U ↦ ?_
      refine (key U (a, b.equivFun.symm m)).trans (Eq.trans ?_ (hp U))
      have e : resBasis (overOpenι T U) b (b.equivFun.symm m) = (p U).2 := by
        ext i
        have : b.repr (b.equivFun.symm m) i = m i := congrFun (b.equivFun.apply_symm_apply m) i
        change res _ _ (b.repr (b.equivFun.symm m) i) = _
        rw [this, hm']
      rw [ha, e]

end Split

end AlgebraicGeometry
