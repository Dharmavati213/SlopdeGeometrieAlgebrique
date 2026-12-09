/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.GroupScheme.LieScheme
import SGA.SGA3.ExposeVIIA.Frobenius
import StacksFrontier.AlgebraicGeometry.Morphisms.UniversalHomeomorphism.Affine.Basic

/-!
# SGA 3, Exposé VII_A, 4.1–4.1.4: points of the Frobenius kernel, Lie algebras, iterates

Let `S` be a scheme of characteristic `p`, and write `fr(T)` for the absolute Frobenius of a scheme `T`.

* `comp_relativeFrobenius_eq_iff` (4.1 (†)): two points of `X` over `T` have the same image in `X^{(p)}` iff they are equal after composition with `fr(T)`.
* `absoluteFrobenius_thickening` and `lie_comp_relativeFrobenius` (4.1.2): `fr` of the thickening `I(T, M)` factors through `T`. So
  `Lie(G) = Lie(ker Fr)`.
* `twistPow`, `frPow` (4.1.3): the iterates of the Frobenius morphism, for group schemes a homomorphism (`isMonHom_frPow`).
  `frPowKernel`: the kernel; `HasHeightLE`: height `≤ n`. The kernel is characteristic (`comp_frPow_of_functorial`).
  `Fr^n` is a universal homeomorphism (`universalHomeomorphism_frPow`), so a group of height `≤ n` is
  integral, hence affine, over the base (`isIntegralHom_of_hasHeightLE`).
* `comp_relativeFrobenius_eq_iff_of_functions` (4.1.4): for an affine scheme over the base, two points have the same image iff their functions have the
  same `p`-th powers. (For the additive group: the kernel is `α_p`.)
* `comp_relativeFrobenius_diagonalizable_iff` (4.1.4 a)): for a diagonalizable group the Frobenius kernel is given by `x^p = 1`.
-/

set_option backward.isDefEq.respectTransparency.types false

universe u

open CategoryTheory Limits AlgebraicGeometry AlgebraicGeometry.GroupScheme MonoidalCategory
open CartesianMonoidalCategory MonObj Stacks.Frobenius Opposite

namespace SGA.SGA3.ExposeVIIA

variable {S : Scheme.{u}} (p : ℕ) [Fact p.Prime] (hS : IsInCharacteristic S p)

section Points

/-- VII_A 4.1 (†): two points of `X` over `T` have the same image in `X^{(p)}` iff they are equal after composition with `fr(T)`. -/
theorem comp_relativeFrobenius_eq_iff {X T : Over S} (a b : T ⟶ X) :
    a ≫ relativeFrobenius S p hS X = b ≫ relativeFrobenius S p hS X ↔
      absoluteFrobenius T.left p (isInCharacteristic_of_hom T.hom p hS) ≫ a.left =
        absoluteFrobenius T.left p (isInCharacteristic_of_hom T.hom p hS) ≫ b.left := by
  have key (c : T ⟶ X) : (c ≫ relativeFrobenius S p hS X).left ≫ pullback.fst X.hom (absoluteFrobenius S p hS) =
      absoluteFrobenius T.left p (isInCharacteristic_of_hom T.hom p hS) ≫ c.left := by
    rw [Over.comp_left, Category.assoc, relativeFrobenius_fst, absoluteFrobenius_naturality c.left p (isInCharacteristic_of_hom T.hom p hS)]
  constructor
  · intro h
    rw [← key, ← key, h]
  · intro h
    refine Over.OverMorphism.ext (pullback.hom_ext ((key a).trans (h.trans (key b).symm)) ?_)
    exact (Over.w (a ≫ relativeFrobenius S p hS X)).trans (Over.w (b ≫ relativeFrobenius S p hS X)).symm

variable (G : Over S) [GrpObj G]

/-- VII_A 4.1.2: a point of `G` over `T` is in the Frobenius kernel iff it is trivial after composition with `fr(T)`. -/
theorem comp_relativeFrobenius_eq_one_iff {T : Over S} (a : T ⟶ G) :
    a ≫ relativeFrobenius S p hS G = 1 ↔
      absoluteFrobenius T.left p (isInCharacteristic_of_hom T.hom p hS) ≫ a.left =
        absoluteFrobenius T.left p (isInCharacteristic_of_hom T.hom p hS) ≫ (1 : T ⟶ G).left := by
  have h1 : (1 : T ⟶ G) ≫ relativeFrobenius S p hS G = 1 := MonObj.one_comp _
  rw [← h1]
  exact comp_relativeFrobenius_eq_iff p hS a 1

end Points

section Lie

open SquareZero

variable (T : Over S) (M : Type u) [AddCommGroup M] [Module ((structureRing S).obj (op T)) M]

/-- Two morphisms to an affine scheme are equal if they are equal on functions. -/
lemma absoluteFrobenius_comp_Spec {X : Scheme.{u}} (hX : IsInCharacteristic X p) {A : CommRingCat.{u}} (f g : X ⟶ Spec A)
    (h : ∀ a : A, f.toRingHom a ^ p = g.toRingHom a) : absoluteFrobenius X p hX ≫ f = g := by
  refine Scheme.Hom.toRingHom_injective ?_
  ext a
  rw [Scheme.Hom.toRingHom_comp, RingHom.comp_apply, ← h a]
  exact absoluteFrobenius_app_apply X p hX ⊤ _

/-- VII_A 4.1.2, for all thickenings (SGA: for the dual numbers): the absolute Frobenius of `I(T, M)` is the composite of the projection to `T`, the
absolute Frobenius of `T` and the zero section. -/
theorem absoluteFrobenius_thickening :
    absoluteFrobenius (I (structureRing S) T M).left p (isInCharacteristic_of_hom (I (structureRing S) T M).hom p hS) =
      (ρ (structureRing S) T M).left ≫ absoluteFrobenius T.left p (isInCharacteristic_of_hom T.hom p hS) ≫ (zero (structureRing S) T M).left := by
  have hzero : (zero (structureRing S) T M).left ≫ (ρ (structureRing S) T M).left = 𝟙 _ := by
    rw [← Over.comp_left, zero_ρ, Over.id_left]
  refine pullback.hom_ext (f := T.left.toSpecΓ) (g := SquareZeroScheme.specMap T M) ?_ ?_
  · change _ ≫ (ρ (structureRing S) T M).left = _ ≫ (ρ (structureRing S) T M).left
    rw [Category.assoc, Category.assoc, hzero, Category.comp_id,
      absoluteFrobenius_naturality _ p (isInCharacteristic_of_hom (I (structureRing S) T M).hom p hS)]
  · change _ ≫ SquareZeroScheme.toSpec T M = _ ≫ SquareZeroScheme.toSpec T M
    rw [Category.assoc, Category.assoc]
    refine absoluteFrobenius_comp_Spec p _ _ _ fun x ↦ ?_
    obtain ⟨a, m, rfl⟩ : ∃ a m, x = SquareZeroRing.inl ((structureRing S).obj (op T)) M a + SquareZeroRing.inr _ M m :=
      ⟨_, _, (SquareZeroRing.eq_add x).symm⟩
    -- functions on the thickening, restricted to the zero section
    have hinl : ((zero (structureRing S) T M).left ≫ SquareZeroScheme.toSpec T M).toRingHom (SquareZeroRing.inl _ M a) = a := by
      rw [Scheme.Hom.toRingHom_comp, RingHom.comp_apply, SquareZeroScheme.toRingHom_toSpec_inl]
      exact res_zero_ρ (structureRing S) M a
    have hinr : ((zero (structureRing S) T M).left ≫ SquareZeroScheme.toSpec T M).toRingHom (SquareZeroRing.inr _ M m) = 0 := by
      rw [Scheme.Hom.toRingHom_comp, RingHom.comp_apply]
      exact res_zero_coord (structureRing S) M m
    have hz : ((zero (structureRing S) T M).left ≫ SquareZeroScheme.toSpec T M).toRingHom
        (SquareZeroRing.inl ((structureRing S).obj (op T)) M a + SquareZeroRing.inr _ M m) = a :=
      (map_add _ _ _).trans ((congrArg₂ (· + ·) hinl hinr).trans (add_zero _))
    have h2 : (absoluteFrobenius T.left p (isInCharacteristic_of_hom T.hom p hS)).appTop.hom a = a ^ p :=
      absoluteFrobenius_app_apply T.left p _ ⊤ a
    have h3 : ((ρ (structureRing S) T M).left ≫ absoluteFrobenius T.left p (isInCharacteristic_of_hom T.hom p hS) ≫
        (zero (structureRing S) T M).left ≫ SquareZeroScheme.toSpec T M).toRingHom
          (SquareZeroRing.inl ((structureRing S).obj (op T)) M a + SquareZeroRing.inr _ M m) =
        res (structureRing S) (ρ (structureRing S) T M) (a ^ p) := by
      rw [Scheme.Hom.toRingHom_comp, Scheme.Hom.toRingHom_comp, RingHom.comp_apply, RingHom.comp_apply, hz, h2]
      rfl
    rw [h3]
    have hp0 : ((p : ℕ) : (structureRing S).obj (op (I (structureRing S) T M))) = 0 :=
      isInCharacteristic_of_hom (I (structureRing S) T M).hom p hS
    set u : (structureRing S).obj (op (I (structureRing S) T M)) := res (structureRing S) (ρ (structureRing S) T M) a with hu
    set v : (structureRing S).obj (op (I (structureRing S) T M)) := coord T M m with hv
    have hx : (SquareZeroScheme.toSpec T M).toRingHom (SquareZeroRing.inl ((structureRing S).obj (op T)) M a + SquareZeroRing.inr _ M m) = u + v :=
      (map_add _ _ _).trans (congrArg₂ (· + ·) (SquareZeroScheme.toRingHom_toSpec_inl T M a) rfl)
    have hm : v ^ p = 0 := by
      obtain ⟨q, hq⟩ : ∃ q, p = q + 2 := ⟨p - 2, by have := (Fact.out : p.Prime).two_le; omega⟩
      rw [hq, pow_add, pow_two, hv, coord_mul_coord, mul_zero]
    obtain ⟨r, hr⟩ := exists_add_pow_prime_eq (Fact.out : p.Prime) u v
    have h4 : (u + v) ^ p = res (structureRing S) (ρ (structureRing S) T M) (a ^ p) := by
      rw [hr, hm, hp0, add_zero, zero_mul, zero_mul, zero_mul, add_zero, hu, ← map_pow]
    exact (congrArg (· ^ p) hx).trans h4

variable (G : Over S) [GrpObj G]

/-- VII_A 4.1.2, for all modules `M` (SGA: for the dual numbers): elements of the Lie algebra of `G` are points of the Frobenius kernel. Since the Lie
algebra of the Frobenius kernel consists of the points of the kernel which are in the Lie algebra of `G`, this is `Lie(G) = Lie(ker Fr)`. -/
theorem lie_comp_relativeFrobenius (x : I (structureRing S) T M ⟶ G) (hx : zero (structureRing S) T M ≫ x = 1) :
    x ≫ relativeFrobenius S p hS G = 1 := by
  rw [comp_relativeFrobenius_eq_one_iff, absoluteFrobenius_thickening p hS]
  have h1 : (zero (structureRing S) T M ≫ (1 : I (structureRing S) T M ⟶ G)) = 1 := MonObj.comp_one _
  have h2 : (zero (structureRing S) T M).left ≫ x.left = (zero (structureRing S) T M).left ≫ (1 : I (structureRing S) T M ⟶ G).left :=
    congrArg CommaMorphism.left (hx.trans h1.symm)
  rw [Category.assoc, Category.assoc, Category.assoc, Category.assoc, h2]

/-- VII_A 4.1.2: an element of the Lie algebra of `G` comes from exactly one point of the Frobenius kernel, and this point is in the Lie algebra of the
kernel. -/
theorem existsUnique_lie_frobeniusKernel (x : I (structureRing S) T M ⟶ G) (hx : zero (structureRing S) T M ≫ x = 1) :
    ∃! y : I (structureRing S) T M ⟶ frobeniusKernel p hS G, y ≫ frobeniusKernelι p hS G = x ∧
      (zero (structureRing S) T M ≫ y) ≫ frobeniusKernelι p hS G = 1 := by
  obtain ⟨y, hy⟩ := (exists_fac_frobeniusKernel_iff p hS G x).mpr (lie_comp_relativeFrobenius p hS T M G x hx)
  refine ⟨y, ⟨hy, by rw [Category.assoc, hy, hx]⟩, fun y' hy' ↦ ?_⟩
  refine (isPullback_frobeniusKernel p hS G).hom_ext ?_ (toUnit_unique _ _)
  rw [hy'.1, hy]

end Lie

section Iterates

/-- VII_A 4.1.3: the iterated twists `X^{(p^n)}`. -/
noncomputable def twistPow (X : Over S) : ℕ → Over S
  | 0 => X
  | n + 1 => (frobeniusTwist S p hS).obj (twistPow X n)

/-- VII_A 4.1.3: the iterated Frobenius morphism `Fr^n : X ⟶ X^{(p^n)}`. -/
noncomputable def frPow (X : Over S) : (n : ℕ) → (X ⟶ twistPow p hS X n)
  | 0 => 𝟙 X
  | n + 1 => frPow X n ≫ relativeFrobenius S p hS (twistPow p hS X n)

/-- The iterated absolute Frobenius morphism `fr(T)^n`. -/
noncomputable def absPow (T : Scheme.{u}) (hT : IsInCharacteristic T p) : ℕ → (T ⟶ T)
  | 0 => 𝟙 T
  | n + 1 => absoluteFrobenius T p hT ≫ absPow T hT n

/-- VII_A 4.1.3: `Fr(X^{(p)})` is the twist of `Fr(X)`, after the projection `X^{(p^2)} ⟶ X^{(p)}`. Here as in SGA's square: the two composites
`X^{(p)} ⟶ X^{(p)}` are equal. -/
theorem relativeFrobenius_twist_fst (X : Over S) :
    (relativeFrobenius S p hS ((frobeniusTwist S p hS).obj X)).left ≫
        pullback.fst ((frobeniusTwist S p hS).obj X).hom (absoluteFrobenius S p hS) =
      pullback.fst X.hom (absoluteFrobenius S p hS) ≫ (relativeFrobenius S p hS X).left := by
  rw [relativeFrobenius_fst]
  refine pullback.hom_ext ?_ ?_
  · rw [Category.assoc, relativeFrobenius_fst]
    exact absoluteFrobenius_naturality (pullback.fst X.hom (absoluteFrobenius S p hS)) p
        (isInCharacteristic_of_hom ((frobeniusTwist S p hS).obj X).hom p hS) (isInCharacteristic_of_hom X.hom p hS)
  · rw [Category.assoc, relativeFrobenius_snd, pullback.condition]
    exact absoluteFrobenius_naturality (pullback.snd X.hom (absoluteFrobenius S p hS)) p
        (isInCharacteristic_of_hom ((frobeniusTwist S p hS).obj X).hom p hS) hS

/-- VII_A 4.1.3: the iterated Frobenius morphism is functorial: it commutes with morphisms, through the iterated twists of the morphism. -/
theorem exists_frPow_comp {X Y : Over S} (f : X ⟶ Y) (n : ℕ) :
    ∃ f' : twistPow p hS X n ⟶ twistPow p hS Y n, frPow p hS X n ≫ f' = f ≫ frPow p hS Y n := by
  induction n with
  | zero => exact ⟨f, (Category.id_comp f).trans (Category.comp_id f).symm⟩
  | succ n ih =>
    obtain ⟨f', hf'⟩ := ih
    refine ⟨(frobeniusTwist S p hS).map f', ?_⟩
    change (frPow p hS X n ≫ relativeFrobenius S p hS _) ≫ _ = f ≫ frPow p hS Y n ≫ relativeFrobenius S p hS _
    rw [Category.assoc, relativeFrobenius_naturality, ← Category.assoc, hf', Category.assoc]

/-- VII_A 4.1 (†) for the iterates: two points of `X` over `T` have the same image in `X^{(p^n)}` iff they are equal after composition with `fr(T)^n`. -/
theorem comp_frPow_eq_iff {X T : Over S} (a b : T ⟶ X) (n : ℕ) :
    a ≫ frPow p hS X n = b ≫ frPow p hS X n ↔
      absPow p T.left (isInCharacteristic_of_hom T.hom p hS) n ≫ a.left = absPow p T.left (isInCharacteristic_of_hom T.hom p hS) n ≫ b.left := by
  induction n generalizing T with
  | zero =>
    change a ≫ 𝟙 X = b ≫ 𝟙 X ↔ 𝟙 _ ≫ a.left = 𝟙 _ ≫ b.left
    rw [Category.comp_id, Category.comp_id, Category.id_comp, Category.id_comp]
    exact ⟨fun h ↦ h ▸ rfl, fun h ↦ Over.OverMorphism.ext h⟩
  | succ n ih =>
    change a ≫ frPow p hS X n ≫ relativeFrobenius S p hS (twistPow p hS X n) = b ≫ frPow p hS X n ≫ relativeFrobenius S p hS (twistPow p hS X n) ↔ _
    rw [← Category.assoc, ← Category.assoc]
    refine (comp_relativeFrobenius_eq_iff p hS (a ≫ frPow p hS X n) (b ≫ frPow p hS X n)).trans ?_
    -- the points `fr(T) ≫ a` and `fr(T) ≫ b` over the scheme `T` with the structure morphism `fr(T) ≫ T ⟶ S`
    let F := absoluteFrobenius T.left p (isInCharacteristic_of_hom T.hom p hS)
    let T' : Over S := Over.mk (F ≫ T.hom)
    let φ : T' ⟶ T := Over.homMk F rfl
    have e₁ : (F ≫ (a ≫ frPow p hS X n).left = F ≫ (b ≫ frPow p hS X n).left) ↔
        (φ ≫ a) ≫ frPow p hS X n = (φ ≫ b) ≫ frPow p hS X n := by
      rw [Category.assoc, Category.assoc]
      exact ⟨fun h ↦ Over.OverMorphism.ext h, fun h ↦ congrArg CommaMorphism.left h⟩
    refine e₁.trans ((ih (φ ≫ a) (φ ≫ b)).trans ?_)
    have e₂ (m : ℕ) : F ≫ absPow p T.left (isInCharacteristic_of_hom T.hom p hS) m = absPow p T.left (isInCharacteristic_of_hom T.hom p hS) m ≫ F := by
      induction m with
      | zero => exact (Category.comp_id _).trans (Category.id_comp _).symm
      | succ m hm =>
        change F ≫ F ≫ _ = (F ≫ _) ≫ F
        rw [Category.assoc, ← hm]
    change absPow p T.left _ n ≫ F ≫ a.left = absPow p T.left _ n ≫ F ≫ b.left ↔ (F ≫ absPow p T.left _ n) ≫ a.left = (F ≫ absPow p T.left _ n) ≫ b.left
    rw [e₂, Category.assoc, Category.assoc]

variable (G : Over S) [GrpObj G]

/-- VII_A 4.1.3: the iterated twists of a group scheme are group schemes. -/
noncomputable instance twistPowGrpObj : (n : ℕ) → GrpObj (twistPow p hS G n)
  | 0 => inferInstanceAs (GrpObj G)
  | n + 1 =>
    letI := twistPowGrpObj n
    inferInstanceAs (GrpObj ((frobeniusTwist S p hS).obj (twistPow p hS G n)))

/-- VII_A 4.1.3: the iterated Frobenius morphism of a group scheme is a homomorphism. -/
instance isMonHom_frPow (n : ℕ) : IsMonHom (frPow p hS G n) := by
  induction n with
  | zero => exact inferInstanceAs (IsMonHom (𝟙 G))
  | succ n ih =>
    have := isMonHom_relativeFrobenius p hS (twistPow p hS G n)
    exact inferInstanceAs (IsMonHom (frPow p hS G n ≫ relativeFrobenius S p hS (twistPow p hS G n)))

/-- VII_A 4.1.3: the kernel of the iterated Frobenius homomorphism. -/
noncomputable def frPowKernel (n : ℕ) : Over S := pullback (frPow p hS G n) η[_]

/-- The inclusion of the kernel of the iterated Frobenius homomorphism. -/
noncomputable def frPowKernelι (n : ℕ) : frPowKernel p hS G n ⟶ G := pullback.fst (frPow p hS G n) η[_]

/-- VII_A 4.1.3: the kernel of the iterated Frobenius homomorphism is a group scheme. -/
noncomputable instance (n : ℕ) : GrpObj (frPowKernel p hS G n) := GrpObj.ofRepresentableBy _ _ (kerRepresentableBy (frPow p hS G n))

/-- VII_A 4.1.3: a point `a` of `G` over `T` is in the kernel of `Fr^n` iff `a` is trivial after composition with `fr(T)^n`. -/
theorem comp_frPow_eq_one_iff {T : Over S} (a : T ⟶ G) (n : ℕ) :
    a ≫ frPow p hS G n = 1 ↔
      absPow p T.left (isInCharacteristic_of_hom T.hom p hS) n ≫ a.left =
        absPow p T.left (isInCharacteristic_of_hom T.hom p hS) n ≫ (1 : T ⟶ G).left := by
  have h1 : (1 : T ⟶ G) ≫ frPow p hS G n = 1 := MonObj.one_comp _
  rw [← h1]
  exact comp_frPow_eq_iff p hS a 1 n

/-- The inclusion of the kernel of the iterated Frobenius homomorphism, followed by this homomorphism, is trivial. -/
lemma frPowKernelι_comp (n : ℕ) : frPowKernelι p hS G n ≫ frPow p hS G n = 1 := by
  refine (pullback.condition (f := frPow p hS G n) (g := η[twistPow p hS G n])).trans ?_
  rw [Hom.one_def]
  congr 1
  exact toUnit_unique _ _

/-- The points of the kernel of the iterated Frobenius homomorphism. -/
lemma exists_fac_frPowKernel_iff {T : Over S} (a : T ⟶ G) (n : ℕ) :
    (∃ l : T ⟶ frPowKernel p hS G n, l ≫ frPowKernelι p hS G n = a) ↔ a ≫ frPow p hS G n = 1 := by
  constructor
  · rintro ⟨l, rfl⟩
    rw [Category.assoc, frPowKernelι_comp, MonObj.comp_one]
  · intro h
    exact ⟨pullback.lift a (toUnit T) (by rw [h, Hom.one_def]), pullback.lift_fst _ _ _⟩

/-- VII_A 4.1.3: height `≤ n`: the iterated Frobenius homomorphism `Fr^n` is trivial. -/
def HasHeightLE (n : ℕ) : Prop := frPow p hS G n = 1

/-- VII_A 4.1.3: `G` has height `≤ n` iff it is equal to the kernel of `Fr^n`. -/
theorem hasHeightLE_iff (n : ℕ) : HasHeightLE p hS G n ↔ IsIso (frPowKernelι p hS G n) := by
  have hm : Mono (frPowKernelι p hS G n) := by
    have : IsSplitMono (η[twistPow p hS G n] : 𝟙_ (Over S) ⟶ _) := ⟨⟨toUnit _, toUnit_unique _ _⟩⟩
    exact inferInstanceAs (Mono (pullback.fst (frPow p hS G n) η[_]))
  constructor
  · intro h
    obtain ⟨l, hl⟩ := (exists_fac_frPowKernel_iff p hS G (𝟙 G) n).mpr (by rw [Category.id_comp]; exact h)
    exact ⟨l, (cancel_mono (frPowKernelι p hS G n)).mp (by rw [Category.assoc, hl, Category.comp_id, Category.id_comp]), hl⟩
  · intro h
    have := (exists_fac_frPowKernel_iff p hS G (frPowKernelι p hS G n) n).mp ⟨𝟙 _, Category.id_comp _⟩
    rw [HasHeightLE, ← cancel_epi (frPowKernelι p hS G n), this, MonObj.comp_one]

/-- Height `≤ 1` in the sense of `Frobenius`. -/
theorem hasHeightLE_one_iff : HasHeightLE p hS G 1 ↔ HasHeightLEOne p hS G := by
  change 𝟙 G ≫ relativeFrobenius S p hS G = 1 ↔ relativeFrobenius S p hS G = 1
  rw [Category.id_comp]

/-- The iterated Frobenius `Fr^n` is a universal homeomorphism. -/
theorem universalHomeomorphism_frPow (X : Over S) (n : ℕ) :
    UniversalHomeomorphism (frPow p hS X n).left := by
  induction n with
  | zero => exact universalHomeomorphism_of_isIso (𝟙 X.left)
  | succ n ih =>
    exact universalHomeomorphism_comp _ _ ih
      (relativeFrobenius_universalHomeomorphism S p hS (twistPow p hS X n))

/-- A group scheme of height `≤ n` is integral, hence affine, over the base. -/
theorem isIntegralHom_of_hasHeightLE (n : ℕ) (h : HasHeightLE p hS G n) : IsIntegralHom G.hom :=
  have := universalHomeomorphism_frPow p hS G n
  isIntegralHom_of_eq_one (frPow p hS G n) h

variable {G} (H : Over S) [GrpObj H]

/-- VII_A 4.1.3, lemma: the kernel of `Fr^n` is characteristic. Let `t : T ⟶ S` be a scheme over `S`, and `φ` a homomorphism, functorial in `T'`, from
the points of `G` to the points of `H` over all schemes `T'` over `T`. Then `φ` sends points of the kernel of `Fr^n` to points of the kernel of `Fr^n`. (SGA:
`G = H`.) -/
theorem comp_frPow_of_functorial {T : Scheme.{u}} (t : T ⟶ S)
    (φ : (Over.map t).op ⋙ yonedaGrpObj G ⟶ (Over.map t).op ⋙ yonedaGrpObj H) (n : ℕ) {T' : Over T} (a : (Over.map t).obj T' ⟶ G)
    (ha : a ≫ frPow p hS G n = 1) : (show (Over.map t).obj T' ⟶ H from (φ.app (op T')).hom a) ≫ frPow p hS H n = 1 := by
  rw [comp_frPow_eq_one_iff] at ha ⊢
  set F := absPow p T'.left (isInCharacteristic_of_hom ((Over.map t).obj T').hom p hS) n with hF
  let T'' : Over T := Over.mk (F ≫ T'.hom)
  let ψ : T'' ⟶ T' := Over.homMk F rfl
  have hn (b : (Over.map t).obj T' ⟶ G) : (φ.app (op T'')).hom (((Over.map t).map ψ) ≫ b) =
      ((Over.map t).map ψ) ≫ (show (Over.map t).obj T' ⟶ H from (φ.app (op T')).hom b) :=
    congr($(φ.naturality ψ.op).hom b)
  have h1 : ((Over.map t).map ψ) ≫ a = ((Over.map t).map ψ) ≫ 1 := Over.OverMorphism.ext ha
  have h2 := hn a
  rw [h1, hn 1] at h2
  have h3 : (show (Over.map t).obj T' ⟶ H from (φ.app (op T')).hom (1 : (Over.map t).obj T' ⟶ G)) = 1 := map_one (φ.app (op T')).hom
  rw [h3] at h2
  exact congrArg CommaMorphism.left h2.symm

/-- VII_A 4.1.3, lemma, over the base: a homomorphism sends the kernel of `Fr^n` to the kernel of `Fr^n`. -/
theorem exists_frPowKernel_map (u : G ⟶ H) [IsMonHom u] (n : ℕ) :
    ∃ v : frPowKernel p hS G n ⟶ frPowKernel p hS H n, v ≫ frPowKernelι p hS H n = frPowKernelι p hS G n ≫ u := by
  have h := (exists_fac_frPowKernel_iff p hS G (frPowKernelι p hS G n) n).mp ⟨𝟙 _, Category.id_comp _⟩
  obtain ⟨u', hu'⟩ := exists_frPow_comp p hS u n
  rw [exists_fac_frPowKernel_iff, comp_frPow_eq_one_iff]
  rw [comp_frPow_eq_one_iff] at h
  rw [Over.comp_left, ← Category.assoc, h, Category.assoc, ← Over.comp_left, MonObj.one_comp]

end Iterates

section Affine

variable {A : CommRingCat.{u}} {X : Over S} (e : X.left ⟶ Spec A)

/-- VII_A 4.1.4: let `X ⟶ Spec A` be a monomorphism over which points of `X` are determined (for example, `X = S × Spec A`). Two points `x, y` of `X` over `T`
have the same image in `X^{(p)}` iff the functions satisfy `x(a)^p = y(a)^p`, and the structure morphisms agree. -/
theorem comp_relativeFrobenius_eq_iff_of_functions {T : Over S} (x y : T ⟶ X)
    (he : ∀ {Z : Scheme.{u}} (f g : Z ⟶ X.left), f ≫ e = g ≫ e → f ≫ X.hom = g ≫ X.hom → f = g) :
    x ≫ relativeFrobenius S p hS X = y ≫ relativeFrobenius S p hS X ↔
      ∀ a : A, (x.left ≫ e).toRingHom a ^ p = (y.left ≫ e).toRingHom a ^ p := by
  rw [comp_relativeFrobenius_eq_iff]
  have hfun (z : T ⟶ X) (a : A) : ((absoluteFrobenius T.left p (isInCharacteristic_of_hom T.hom p hS) ≫ z.left) ≫ e).toRingHom a =
      (z.left ≫ e).toRingHom a ^ p := by
    rw [Category.assoc, Scheme.Hom.toRingHom_comp, RingHom.comp_apply]
    exact absoluteFrobenius_app_apply T.left p _ ⊤ _
  constructor
  · intro h a
    rw [← hfun, ← hfun, h]
  · intro h
    refine he _ _ (Scheme.Hom.toRingHom_injective ?_) ?_
    · ext a
      rw [hfun, hfun, h]
    · rw [Category.assoc, Category.assoc, Over.w, Over.w]

end Affine

section Diagonalizable

variable {M : Type u} [CommGroup M]

/-- VII_A 4.1.4 a): a point `x` of the group `D_S(M)` is in the Frobenius kernel iff `x^p = 1`. For `M = ℤ` the group is the multiplicative group, and the
kernel is `μ_p`. (SGA also says: `G^{(p)} = G`, and the Frobenius homomorphism is `x ↦ x^p`; this is
`exists_twist_iso_diagonalizable` in `FrobeniusDiagonalizable`.) -/
theorem comp_relativeFrobenius_diagonalizable_iff {T : Over S} (x : T ⟶ diagonalizableGroup S M) :
    x ≫ relativeFrobenius S p hS (diagonalizableGroup S M) = 1 ↔ x ^ p = 1 := by
  rw [comp_relativeFrobenius_eq_one_iff]
  let F := absoluteFrobenius T.left p (isInCharacteristic_of_hom T.hom p hS)
  let T' : Over S := Over.mk (F ≫ T.hom)
  let φ : T' ⟶ T := Over.homMk F rfl
  have e₁ : (F ≫ x.left = F ≫ (1 : T ⟶ diagonalizableGroup S M).left) ↔ φ ≫ x = φ ≫ (1 : T ⟶ diagonalizableGroup S M) :=
    ⟨fun h ↦ Over.OverMorphism.ext h, fun h ↦ congrArg CommaMorphism.left h⟩
  have hF (a : Γ(T.left, ⊤)) : F.appTop.hom a = a ^ p := absoluteFrobenius_app_apply T.left p _ ⊤ a
  have e₂ : diagonalizableGroupPoints T' (φ ≫ x) = 1 ↔ ∀ m, diagonalizableGroupPoints T x m ^ p = 1 := by
    rw [diagonalizableGroupPoints_comp]
    constructor
    · intro h m
      have := congrArg Units.val (DFunLike.congr_fun h m)
      refine Units.ext ?_
      rw [Units.val_pow_eq_pow_val]
      exact (hF _).symm.trans this
    · intro h
      refine MonoidHom.ext fun m ↦ Units.ext ?_
      refine (hF _).trans ?_
      rw [← Units.val_pow_eq_pow_val, h]
      rfl
  refine e₁.trans ?_
  rw [MonObj.comp_one, ← MulEquiv.map_eq_one_iff (diagonalizableGroupPoints T'), e₂, ← MulEquiv.map_eq_one_iff (diagonalizableGroupPoints T), map_pow]
  exact ⟨fun h ↦ MonoidHom.ext h, fun h m ↦ DFunLike.congr_fun h m⟩

end Diagonalizable

end SGA.SGA3.ExposeVIIA
