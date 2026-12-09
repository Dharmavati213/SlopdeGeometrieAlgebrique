/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.GroupScheme.Basic
import SGA.Foundations.GroupScheme.GroupFunctor
import StacksFrontier.AlgebraicGeometry.Variety.Frobenius.RelativeUniversalHomeomorphism
import StacksFrontier.AlgebraicGeometry.Scheme.UniversallyInjectiveSection
import StacksFrontier.AlgebraicGeometry.Topologies.EtaleUniversalHomeomorphism

/-!
# SGA 3, Exposé VII_A, 4.1: the Frobenius homomorphism of a group scheme

Let `S` be a scheme of characteristic `p`. The twist `X^{(p)}` and the relative Frobenius morphism
`Fr : X ⟶ X^{(p)}` are those of the Stacks Project (0CC9).

* 4.1: `Fr` is functorial (`relativeFrobenius_comp_map`).
* 4.1.2: the twist `G^{(p)}` of a group scheme is a group scheme, and `Fr : G ⟶ G^{(p)}` is a homomorphism
  (`isMonHom_relativeFrobenius`). Its kernel `frobeniusKernel G` is a group scheme. It is an invariant
  subgroup, and homomorphisms send Frobenius kernels to Frobenius kernels (`exists_frobeniusKernel_map`).
* 4.1.3, for `n = 1`: a group scheme has height `≤ 1` if its Frobenius homomorphism is trivial.
* A group scheme of height `≤ 1` is integral, hence affine, over the base
  (`isIntegralHom_of_hasHeightLEOne`, `isAffineHom_of_hasHeightLEOne`: its structure morphism is a
  universal homeomorphism); over a field it has one point (`injective_hom_of_hasHeightLEOne`,
  `isAffine_of_hasHeightLEOne`). So 7.4 and 8.1.2 need no hypothesis "affine".

* 4.1.1: the twist commutes with base change (`frobeniusTwistBaseChangeIso`), and so does `Fr`
  (`relativeFrobenius_comp_frobeniusTwistBaseChangeMap`).

`Lie(G) = Lie` of the kernel (4.1.2) and the iterates (4.1.3) are in `FrobeniusIterates`, 4.1.4 a)
in `FrobeniusDiagonalizable`. In 4.1.1, `Fr` corresponds to `Fr_T` in the explicit form
`isPullback_frobeniusTwistBaseChangeMap` (`(X_T)^(p/T) = X^(p/S) ×_S T` through an explicit map) and
`relativeFrobenius_comp_frobeniusTwistBaseChangeMap` (`Fr_{X_T/T}` is the base change of
`Fr_{X/S}`); not yet through `frobeniusTwistBaseChangeIso`. Missing: 4.1.4 d), 4.2, 4.3.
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

namespace SGA.SGA3.ExposeVIIA

variable {S : Scheme.{u}} (p : ℕ) [Fact p.Prime] (hS : IsInCharacteristic S p)

/-- A group scheme of height `≤ 1` is injective over the base: its Frobenius, a homeomorphism,
factors through the base. -/
theorem injective_hom_of_hasHeightLEOne (G : Over S) [GrpObj G] (h : HasHeightLEOne p hS G) :
    Function.Injective G.hom := by
  intro a b hab
  have hF : IsHomeomorph (relativeFrobenius S p hS G).left :=
    (relativeFrobenius_universalHomeomorphism S p hS G).universally_isHomeomorph
      _ _ _ IsPullback.of_id_snd
  have h1 : (relativeFrobenius S p hS G).left = G.hom ≫
      (η[(frobeniusTwist S p hS).obj G] : 𝟙_ (Over S) ⟶ _).left := by
    rw [h, Hom.one_def, Over.comp_left]
    congr 1
  refine hF.injective ?_
  rw [h1, Scheme.Hom.comp_apply, Scheme.Hom.comp_apply, hab]

/-- Let `f : G ⟶ H` be a morphism over `S` to a monoid object, which is a universal homeomorphism
and equal to `1` (it factors through the unit section). Then `G` is integral over `S`: composed
with the unit section of `H`, a mono, `G ⟶ S` is `f`; so it is universally closed, universally
injective and surjective (it has a section if `G` is a group), hence a universal homeomorphism. -/
theorem isIntegralHom_of_eq_one {G H : Over S} [GrpObj G] [MonObj H] (f : G ⟶ H)
    [UniversalHomeomorphism f.left] (h : f = 1) : IsIntegralHom G.hom := by
  let e : S ⟶ H.left := (η[H] : 𝟙_ (Over S) ⟶ H).left
  have h1 : f.left = G.hom ≫ e := by
    rw [h, Hom.one_def, Over.comp_left]
    congr 1
  have hF := (universalHomeomorphism_iff_integral_universallyInjective_surjective f.left).mp
    inferInstance
  have : Mono e := by
    have : e ≫ H.hom = 𝟙 S := Over.w _
    exact mono_of_mono_fac this
  have : UniversallyClosed (G.hom ≫ e) := by
    rw [← h1]
    exact (IsIntegralHom.iff_universallyClosed_and_isAffineHom.mp hF.1).1
  have hc : UniversallyClosed G.hom := UniversallyClosed.of_comp_of_isSeparated G.hom e
  have hi : UniversallyInjective G.hom :=
    universallyInjective_of_comp G.hom e (by rw [← h1]; exact hF.2.1)
  have hs : Surjective G.hom := by
    have : (η[G] : 𝟙_ (Over S) ⟶ G).left ≫ G.hom = 𝟙 S := Over.w _
    refine ⟨fun s ↦ ⟨(η[G] : 𝟙_ (Over S) ⟶ G).left s, ?_⟩⟩
    rw [← Scheme.Hom.comp_apply, this]
    rfl
  have : UniversalHomeomorphism G.hom := ⟨fun X' Y' i₁ i₂ f' hsq ↦ by
    have : UniversallyClosed f' := MorphismProperty.of_isPullback hsq.flip hc
    have : UniversallyInjective f' := MorphismProperty.of_isPullback hsq.flip hi
    have : Surjective f' := MorphismProperty.of_isPullback hsq.flip hs
    exact isHomeomorph_iff_continuous_isClosedMap_bijective.mpr
      ⟨f'.continuous, f'.isClosedMap, f'.injective, f'.surjective⟩⟩
  exact Stacks.Etale.isIntegralHom_of_universalHomeomorphism G.hom

/-- A group scheme of height `≤ 1` over any base `S` of characteristic `p` is integral, hence
affine, over `S`, its Frobenius being a universal homeomorphism. (VII_A 7.4 and 8.1.2 are stated
for groups that are not assumed affine.) -/
theorem isIntegralHom_of_hasHeightLEOne (G : Over S) [GrpObj G] (h : HasHeightLEOne p hS G) :
    IsIntegralHom G.hom :=
  isIntegralHom_of_eq_one (relativeFrobenius S p hS G) h

/-- A group scheme of height `≤ 1` is affine over the base. -/
theorem isAffineHom_of_hasHeightLEOne (G : Over S) [GrpObj G] (h : HasHeightLEOne p hS G) :
    IsAffineHom G.hom :=
  have := isIntegralHom_of_hasHeightLEOne p hS G h
  inferInstance

/-- A group scheme of height `≤ 1` over a field has one point, so it is affine. (VII_A 8.1.2 is
stated for groups that are not assumed affine.) -/
theorem isAffine_of_hasHeightLEOne {k : Type u} [Field k] (hk : IsInCharacteristic (Spec (.of k)) p)
    (G : Over (Spec (.of k))) [GrpObj G] (h : HasHeightLEOne p hk G) : IsAffine G.left := by
  have : Subsingleton (Spec (.of k)) := inferInstanceAs (Subsingleton (PrimeSpectrum k))
  have hsub : Subsingleton G.left :=
    ⟨fun a b ↦ injective_hom_of_hasHeightLEOne p hk G h (Subsingleton.elim _ _)⟩
  obtain ⟨s⟩ : Nonempty (Spec (.of k)) := inferInstanceAs (Nonempty (PrimeSpectrum k))
  let x : G.left := (η[G] : 𝟙_ (Over (Spec (.of k))) ⟶ G).left s
  obtain ⟨_, ⟨U, hU, rfl⟩, hxU, -⟩ :=
    G.left.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ x) isOpen_univ
  have hU' : U = ⊤ := by
    refine eq_top_iff.mpr fun y _ ↦ ?_
    rwa [Subsingleton.elim y x]
  rw [hU'] at hU
  have : IsAffine (⊤ : G.left.Opens) := hU
  exact IsAffine.of_isIso G.left.topIso.inv

section BaseChange

variable {T : Scheme.{u}} (t : T ⟶ S)

/-- **VII_A 4.1.1**: the Frobenius twist commutes with base change: for `t : T → S`,
`(X_T)^(p/T) ≅ (X^(p/S))_T`, naturally in `X`, since `t ∘ fr(T) = fr(S) ∘ t`. -/
noncomputable def frobeniusTwistBaseChangeIso :
    Over.pullback t ⋙ frobeniusTwist T p (isInCharacteristic_of_hom t p hS) ≅
      frobeniusTwist S p hS ⋙ Over.pullback t :=
  (Over.pullbackComp (absoluteFrobenius T p (isInCharacteristic_of_hom t p hS)) t).symm ≪≫
    eqToIso (congrArg (fun g : T ⟶ S ↦ (Over.pullback g : Over S ⥤ Over T))
      (absoluteFrobenius_naturality t p (isInCharacteristic_of_hom t p hS) hS)) ≪≫
    Over.pullbackComp t (absoluteFrobenius S p hS)

variable (X : Over S)

/-- The map `(X_T)^{(p/T)} ⟶ X^{(p/S)}` over `t : T ⟶ S`. -/
noncomputable def frobeniusTwistBaseChangeMap :
    ((frobeniusTwist T p (isInCharacteristic_of_hom t p hS)).obj
      ((Over.pullback t).obj X)).left ⟶ ((frobeniusTwist S p hS).obj X).left :=
  pullback.map (pullback.snd X.hom t) (absoluteFrobenius T p (isInCharacteristic_of_hom t p hS))
    X.hom (absoluteFrobenius S p hS) (pullback.fst X.hom t) t t pullback.condition.symm
    (absoluteFrobenius_naturality t p (isInCharacteristic_of_hom t p hS) hS)

/-- **VII_A 4.1.1**: the Frobenius twist commutes with base change: `(X_T)^{(p/T)}` is the fibre
product `X^{(p/S)} ×_S T`. -/
theorem isPullback_frobeniusTwistBaseChangeMap :
    IsPullback (frobeniusTwistBaseChangeMap p hS t X)
      ((frobeniusTwist T p (isInCharacteristic_of_hom t p hS)).obj ((Over.pullback t).obj X)).hom
      ((frobeniusTwist S p hS).obj X).hom t := by
  have hT := isInCharacteristic_of_hom t p hS
  -- the outer square, over `fr(T) ≫ t = t ≫ fr(S)`
  have hA : IsPullback (pullback.fst (pullback.snd X.hom t) (absoluteFrobenius T p hT))
      (pullback.snd (pullback.snd X.hom t) (absoluteFrobenius T p hT)) (pullback.snd X.hom t)
      (absoluteFrobenius T p hT) := IsPullback.of_hasPullback _ _
  have hB : IsPullback (pullback.fst X.hom t) (pullback.snd X.hom t) X.hom t :=
    IsPullback.of_hasPullback _ _
  have hC : IsPullback (pullback.fst X.hom (absoluteFrobenius S p hS))
      (pullback.snd X.hom (absoluteFrobenius S p hS)) X.hom (absoluteFrobenius S p hS) :=
    IsPullback.of_hasPullback _ _
  have hAB := hA.paste_horiz hB
  rw [absoluteFrobenius_naturality t p hT hS] at hAB
  have e : frobeniusTwistBaseChangeMap p hS t X ≫ pullback.fst X.hom (absoluteFrobenius S p hS) =
      pullback.fst (pullback.snd X.hom t) (absoluteFrobenius T p hT) ≫ pullback.fst X.hom t :=
    pullback.lift_fst _ _ _
  rw [← e] at hAB
  exact IsPullback.of_right hAB (pullback.lift_snd _ _ _) hC

/-- **VII_A 4.1.1**: under `(X_T)^{(p/T)} = X^{(p/S)} ×_S T`, the relative Frobenius of `X_T`
over `T` is the base change of that of `X` over `S`. -/
theorem relativeFrobenius_comp_frobeniusTwistBaseChangeMap :
    (relativeFrobenius T p (isInCharacteristic_of_hom t p hS) ((Over.pullback t).obj X)).left ≫
        frobeniusTwistBaseChangeMap p hS t X =
      pullback.fst X.hom t ≫ (relativeFrobenius S p hS X).left := by
  have hT := isInCharacteristic_of_hom t p hS
  have h1 := relativeFrobenius_fst T p hT ((Over.pullback t).obj X)
  have h2 := relativeFrobenius_snd T p hT ((Over.pullback t).obj X)
  change _ ≫ pullback.fst (pullback.snd X.hom t) (absoluteFrobenius T p hT) = _ at h1
  change _ ≫ pullback.snd (pullback.snd X.hom t) (absoluteFrobenius T p hT) =
    pullback.snd X.hom t at h2
  unfold frobeniusTwistBaseChangeMap
  apply pullback.hom_ext
  · rw [Category.assoc, pullback.lift_fst, ← Category.assoc, h1, Category.assoc,
      relativeFrobenius_fst]
    exact (absoluteFrobenius_naturality _ p _ _)
  · rw [Category.assoc, pullback.lift_snd, ← Category.assoc, h2, Category.assoc,
      relativeFrobenius_snd]
    exact pullback.condition.symm

end BaseChange

end SGA.SGA3.ExposeVIIA
