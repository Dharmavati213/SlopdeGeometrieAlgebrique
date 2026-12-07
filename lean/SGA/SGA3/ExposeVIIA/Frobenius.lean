/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.GroupScheme.Basic
import SGA.Foundations.GroupScheme.GroupFunctor
import StacksFrontier.AlgebraicGeometry.Variety.Frobenius.RelativeUniversalHomeomorphism

/-!
# SGA 3, Exposé VII_A, 4.1: the Frobenius homomorphism of a group scheme

Let `S` be a scheme of characteristic `p`. The twist `X^{(p)}` and the relative Frobenius morphism
`Fr : X ⟶ X^{(p)}` are those of the Stacks Project (0CC9).

* 4.1: `Fr` is functorial (`relativeFrobenius_comp_map`).
* 4.1.2: the twist `G^{(p)}` of a group scheme is a group scheme, and `Fr : G ⟶ G^{(p)}` is a homomorphism
  (`isMonHom_relativeFrobenius`). Its kernel `frobeniusKernel G` is a group scheme. It is an invariant
  subgroup, and homomorphisms send Frobenius kernels to Frobenius kernels (`exists_frobeniusKernel_map`).
* 4.1.3, for `n = 1`: a group scheme has height `≤ 1` if its Frobenius homomorphism is trivial.

Missing: 4.1.1, `Lie(G) = Lie` of the kernel (4.1.2), the iterates (4.1.3), 4.1.4, 4.2, 4.3.
-/

set_option backward.isDefEq.respectTransparency.types false

universe u

open CategoryTheory Limits AlgebraicGeometry AlgebraicGeometry.GroupScheme MonoidalCategory
open CartesianMonoidalCategory MonObj Stacks.Frobenius

namespace SGA.SGA3.ExposeVIIA

variable {S : Scheme.{u}} (p : ℕ) [Fact p.Prime] (hS : IsInCharacteristic S p)

/-- VII_A 4.1: the relative Frobenius morphism is functorial. -/
theorem relativeFrobenius_comp_map {X Y : Over S} (f : X ⟶ Y) :
    relativeFrobenius S p hS X ≫ (frobeniusTwist S p hS).map f = f ≫ relativeFrobenius S p hS Y :=
  relativeFrobenius_naturality S p hS f

variable (G H : Over S) [GrpObj G] [GrpObj H]

/-- VII_A 4.1.2: the twist `G^{(p)}` of a group scheme is a group scheme. -/
noncomputable instance : GrpObj ((frobeniusTwist S p hS).obj G) :=
  GroupScheme.grpObjPullbackObj (absoluteFrobenius S p hS) G

/-- The twist of a homomorphism is a homomorphism. -/
instance {G H : Over S} [GrpObj G] [GrpObj H] (u : G ⟶ H) [IsMonHom u] :
    IsMonHom ((frobeniusTwist S p hS).map u) :=
  GroupScheme.isMonHom_pullback_map (absoluteFrobenius S p hS) u

variable {G} in
/-- The Frobenius morphism and the product of points. -/
lemma mul_comp_relativeFrobenius {T : Over S} (a b : T ⟶ G) :
    (a * b) ≫ relativeFrobenius S p hS G =
      (a ≫ relativeFrobenius S p hS G) * (b ≫ relativeFrobenius S p hS G) := by
  have h : (frobeniusTwist S p hS).map (a * b) =
      (frobeniusTwist S p hS).map a * (frobeniusTwist S p hS).map b :=
    Functor.map_mul (F := Over.pullback (absoluteFrobenius S p hS)) a b
  rw [← relativeFrobenius_naturality, h, MonObj.comp_mul, relativeFrobenius_naturality,
    relativeFrobenius_naturality]

/-- VII_A 4.1.2: the relative Frobenius morphism `G ⟶ G^{(p)}` is a homomorphism. -/
instance isMonHom_relativeFrobenius : IsMonHom (relativeFrobenius S p hS G) where
  one_hom := by
    have h1 : (η[G] : 𝟙_ (Over S) ⟶ G) * η[G] = η[G] := by
      have : (η[G] : 𝟙_ (Over S) ⟶ G) = 1 := by rw [Hom.one_def, toUnit_unit, Category.id_comp]
      rw [this, _root_.mul_one]
    have h2 := mul_comp_relativeFrobenius p hS (η[G] : 𝟙_ (Over S) ⟶ G) η[G]
    rw [h1, left_eq_mul] at h2
    rw [h2, Hom.one_def, toUnit_unit, Category.id_comp]
  mul_hom := by
    have h := mul_comp_relativeFrobenius p hS (fst G G) (snd G G)
    have e1 : fst G G * snd G G = μ[G] := by rw [Hom.mul_def, lift_fst_snd, Category.id_comp]
    rw [e1] at h
    rw [h, Hom.mul_def]
    congr 1

/-- VII_A 4.1.2: the kernel of the Frobenius homomorphism, as a scheme over `S`. -/
noncomputable def frobeniusKernel : Over S := pullback (relativeFrobenius S p hS G) η[_]

/-- The inclusion of the kernel of the Frobenius homomorphism. -/
noncomputable def frobeniusKernelι : frobeniusKernel p hS G ⟶ G :=
  pullback.fst (relativeFrobenius S p hS G) η[_]

/-- The kernel of the Frobenius homomorphism is a kernel. -/
lemma isPullback_frobeniusKernel :
    IsPullback (frobeniusKernelι p hS G) (toUnit _) (relativeFrobenius S p hS G) η[_] := by
  have h := IsPullback.of_hasPullback (relativeFrobenius S p hS G)
    (η[(frobeniusTwist S p hS).obj G] : 𝟙_ (Over S) ⟶ _)
  rwa [toUnit_unique (pullback.snd (relativeFrobenius S p hS G) _) (toUnit _)] at h

/-- VII_A 4.1.2: the kernel of the Frobenius homomorphism is a group scheme. -/
noncomputable instance : GrpObj (frobeniusKernel p hS G) :=
  GrpObj.ofRepresentableBy _ _ (kerRepresentableBy (relativeFrobenius S p hS G))

/-- A point of `G` is a point of the Frobenius kernel iff its image by Frobenius is trivial. -/
lemma exists_fac_frobeniusKernel_iff {T : Over S} (a : T ⟶ G) :
    (∃ l : T ⟶ frobeniusKernel p hS G, l ≫ frobeniusKernelι p hS G = a) ↔
      a ≫ relativeFrobenius S p hS G = 1 := by
  constructor
  · rintro ⟨l, rfl⟩
    rw [Category.assoc, (isPullback_frobeniusKernel p hS G).w, Hom.one_def, ← Category.assoc,
      toUnit_unique (l ≫ toUnit _) (toUnit T)]
  · intro h
    refine ⟨(isPullback_frobeniusKernel p hS G).lift a (toUnit T) (by rw [h, Hom.one_def]), ?_⟩
    exact (isPullback_frobeniusKernel p hS G).lift_fst _ _ _

/-- VII_A 4.1.2: the Frobenius kernel is an invariant subgroup. -/
theorem frobeniusKernel_invariant {T : Over S} (g : T ⟶ G) (f : T ⟶ frobeniusKernel p hS G) :
    ∃ f' : T ⟶ frobeniusKernel p hS G, f' ≫ frobeniusKernelι p hS G =
      g * (f ≫ frobeniusKernelι p hS G) * g⁻¹ := by
  have hf := (exists_fac_frobeniusKernel_iff p hS G _).mp ⟨f, rfl⟩
  rw [exists_fac_frobeniusKernel_iff, MonObj.mul_comp, MonObj.mul_comp, hf, _root_.mul_one,
    GrpObj.inv_comp, mul_inv_cancel]

variable {G H} in
/-- VII_A 4.1.2: a homomorphism `G ⟶ H` sends the Frobenius kernel of `G` to that of `H`. -/
theorem exists_frobeniusKernel_map (u : G ⟶ H) [IsMonHom u] :
    ∃ v : frobeniusKernel p hS G ⟶ frobeniusKernel p hS H,
      v ≫ frobeniusKernelι p hS H = frobeniusKernelι p hS G ≫ u := by
  have h := (exists_fac_frobeniusKernel_iff p hS G (frobeniusKernelι p hS G)).mp
    ⟨𝟙 _, Category.id_comp _⟩
  rw [exists_fac_frobeniusKernel_iff, Category.assoc, ← relativeFrobenius_naturality,
    ← Category.assoc, h, MonObj.one_comp]

/-- VII_A 4.1.3, for `n = 1`: a group scheme has height `≤ 1` if its Frobenius homomorphism is trivial. -/
def HasHeightLEOne : Prop := relativeFrobenius S p hS G = 1

/-- A group scheme has height `≤ 1` iff it is equal to its Frobenius kernel. -/
theorem hasHeightLEOne_iff : HasHeightLEOne p hS G ↔ IsIso (frobeniusKernelι p hS G) := by
  have hm : Mono (frobeniusKernelι p hS G) := by
    have : IsSplitMono (η[(frobeniusTwist S p hS).obj G] : 𝟙_ (Over S) ⟶ _) :=
      ⟨⟨toUnit _, toUnit_unique _ _⟩⟩
    exact inferInstanceAs (Mono (pullback.fst (relativeFrobenius S p hS G) η[_]))
  constructor
  · intro h
    obtain ⟨l, hl⟩ := (exists_fac_frobeniusKernel_iff p hS G (𝟙 G)).mpr (by
      rw [Category.id_comp]
      exact h)
    exact ⟨l, by rw [← cancel_mono (frobeniusKernelι p hS G), Category.assoc, hl, Category.comp_id,
      Category.id_comp], hl⟩
  · intro h
    have := (exists_fac_frobeniusKernel_iff p hS G (𝟙 G)).mp
      ⟨inv (frobeniusKernelι p hS G), IsIso.inv_hom_id _⟩
    rwa [Category.id_comp] at this

end SGA.SGA3.ExposeVIIA
