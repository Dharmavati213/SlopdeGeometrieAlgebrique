/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeXI.PrincipalBundle
import SGA.SGA1.ExposeXI.Representability
import SGA.SGA3.ExposeVIII.LocalRepresentability

/-!
# Conditions that define a closed subscheme are local for the fpqc topology

Let `B` be a scheme, and `P` a condition on maps `Z ⟶ B`.

* `exists_fpqc_of_mem`: a covering sieve for the fpqc topology contains, near every point, a finite family of affine schemes that is faithfully flat.
* `IsFpqcLocalCondition P`: the condition `P` is stable under composition, and can be checked on fpqc coverings.
* `IsClosedOn P g`: over `g : B' ⟶ B`, the condition defines a closed subscheme of `B'`.
* `IsFpqcLocalCondition.isClosedOn`: if an fpqc local condition defines a closed subscheme locally for the fpqc topology, it defines a closed
  subscheme of `B`.

## References

* SGA 1, Exposé VIII, 1.9; SGA 3, Exposé VIII, 1.7.3.
-/

set_option backward.isDefEq.respectTransparency.types false

universe u

open CategoryTheory Limits Opposite AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
open SGA.SGA1.ExposeXI

namespace SGA.SGA3.ExposeXI

variable {B : Scheme.{u}}

/-- A covering sieve for the fpqc topology contains, near every point, a finite family of affine schemes which is faithfully flat and
quasi-compact. -/
lemma exists_fpqc_of_mem {R : Sieve B} (hR : R ∈ Scheme.fpqcTopology B) (b : B) :
    ∃ (U : B.Opens) (J : Type u) (_ : Finite J) (V : J → Scheme.{u}) (v : ∀ j, V j ⟶ U), b ∈ U ∧ (∀ j, IsAffine (V j)) ∧
      (∀ j, R (v j ≫ U.ι)) ∧ Flat (Sigma.desc v) ∧ Surjective (Sigma.desc v) ∧ QuasiCompact (Sigma.desc v) := by
  obtain ⟨R', hR', hle⟩ := Precoverage.mem_toGrothendieck_iff_of_isStableUnderComposition.1 hR
  obtain ⟨𝒱, h𝒱, rfl⟩ := Scheme.mem_propQCPrecoverage_iff_exists_quasiCompactCover.1 hR'
  obtain ⟨_, ⟨(U : B.Opens), hU, rfl⟩, hbU, -⟩ := B.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ b) isOpen_univ
  obtain ⟨n, a, V, hV, hVU⟩ : ∃ (n : ℕ) (a : Fin n → 𝒱.I₀) (V : ∀ k, (𝒱.X (a k)).Opens), (∀ k, IsAffineOpen (V k)) ∧
      ⋃ k, 𝒱.f (a k) '' V k = (U : Set B) :=
    QuasiCompactCover.exists_isAffineOpen_of_isCompact 𝒱.toPreZeroHypercover hU.isCompact
  have hsub (k : Fin n) : Set.range ((V k).ι ≫ 𝒱.f (a k)) ⊆ Set.range U.ι := by
    rw [Scheme.Opens.range_ι, Scheme.Hom.comp_base, TopCat.coe_comp, Set.range_comp, Scheme.Opens.range_ι, ← hVU]
    exact Set.subset_iUnion (fun k ↦ 𝒱.f (a k) '' V k) k
  let W (k : ULift.{u} (Fin n)) : Scheme.{u} := V k.down
  let v (k : ULift.{u} (Fin n)) : W k ⟶ U := IsOpenImmersion.lift U.ι ((V k.down).ι ≫ 𝒱.f (a k.down)) (hsub k.down)
  have hv (k : ULift.{u} (Fin n)) : v k ≫ U.ι = (V k.down).ι ≫ 𝒱.f (a k.down) := IsOpenImmersion.lift_fac _ _ _
  have hflat (k : ULift.{u} (Fin n)) : Flat (v k) := by
    refine MorphismProperty.of_postcomp @Flat (W' := @IsOpenImmersion) (v k) U.ι inferInstance ?_
    rw [hv]
    have : Flat (𝒱.f (a k.down)) := 𝒱.map_prop _
    infer_instance
  have haff (k : ULift.{u} (Fin n)) : IsAffine (W k) := hV k.down
  refine ⟨U, ULift.{u} (Fin n), inferInstance, W, v, hbU, haff, fun k ↦ ?_, inferInstance, ⟨fun x ↦ ?_⟩, ?_⟩
  · rw [hv]
    exact R.downward_closed (hle _ _ (Presieve.ofArrows.mk (a k.down))) _
  · have hx : U.ι x ∈ ⋃ k, 𝒱.f (a k) '' V k := by
      rw [hVU, Scheme.Opens.ι_apply]
      exact x.2
    obtain ⟨_, ⟨k, rfl⟩, y, hy, hyx⟩ := hx
    refine ⟨(Sigma.ι W ⟨k⟩) ⟨y, hy⟩, U.ι.isOpenEmbedding.injective ?_⟩
    have e : (Sigma.desc v) ((Sigma.ι W ⟨k⟩) ⟨y, hy⟩) = v ⟨k⟩ ⟨y, hy⟩ := by
      rw [← Scheme.Hom.comp_apply, Sigma.ι_desc]
    rw [e, ← Scheme.Hom.comp_apply, hv, Scheme.Hom.comp_apply, ← hyx]
    rfl
  · have : IsAffine U.toScheme := hU
    exact (HasAffineProperty.iff_of_isAffine (P := @QuasiCompact)).mpr inferInstance

/-- A condition on maps to `B` which is stable under composition and can be checked on fpqc coverings. -/
structure IsFpqcLocalCondition (P : ∀ ⦃Z : Scheme.{u}⦄, (Z ⟶ B) → Prop) : Prop where
  comp ⦃Z Z' : Scheme.{u}⦄ (k : Z' ⟶ Z) (p : Z ⟶ B) : P p → P (k ≫ p)
  of_mem ⦃Z : Scheme.{u}⦄ (p : Z ⟶ B) (R : Sieve Z) : R ∈ Scheme.fpqcTopology Z → (∀ ⦃Z' : Scheme.{u}⦄ (k : Z' ⟶ Z), R k → P (k ≫ p)) → P p

/-- Over `g : B' ⟶ B`, the condition `P` defines a closed subscheme of `B'`. -/
def IsClosedOn (P : ∀ ⦃Z : Scheme.{u}⦄, (Z ⟶ B) → Prop) {B' : Scheme.{u}} (g : B' ⟶ B) : Prop :=
  ∃ (C : Scheme.{u}) (c : C ⟶ B'), IsClosedImmersion c ∧ ∀ ⦃Z : Scheme.{u}⦄ (p : Z ⟶ B'), P (p ≫ g) ↔ ∃ l : Z ⟶ C, l ≫ c = p

variable {P : ∀ ⦃Z : Scheme.{u}⦄, (Z ⟶ B) → Prop}

/-- The condition stays closed after a base change. -/
lemma IsClosedOn.comp {B' B'' : Scheme.{u}} {g : B' ⟶ B} (h : IsClosedOn P g) (k : B'' ⟶ B') : IsClosedOn P (k ≫ g) := by
  obtain ⟨C, c, hc, hC⟩ := h
  refine ⟨pullback c k, pullback.snd c k, inferInstance, fun Z p ↦ ?_⟩
  rw [← Category.assoc, hC]
  constructor
  · rintro ⟨l, hl⟩
    exact ⟨pullback.lift l p hl, pullback.lift_snd _ _ _⟩
  · rintro ⟨l, rfl⟩
    exact ⟨l ≫ pullback.fst c k, by rw [Category.assoc, pullback.condition, Category.assoc]⟩

namespace IsFpqcLocalCondition

variable (hP : IsFpqcLocalCondition P)

/-- The functor on the schemes over `B` which has one value on `Z` if `P` holds for the structure map of `Z`, and no value otherwise. -/
def functor : (Over B)ᵒᵖ ⥤ Type u where
  obj Z := ULift (PLift (P Z.unop.hom))
  map {Z Z'} f := TypeCat.ofHom fun x : ULift (PLift (P Z.unop.hom)) ↦
    ⟨⟨by have h := hP.comp f.unop.left _ x.down.down; rwa [Over.w f.unop] at h⟩⟩

instance (Z : (Over B)ᵒᵖ) : Subsingleton (hP.functor.obj Z) := inferInstanceAs (Subsingleton (ULift (PLift (P Z.unop.hom))))

lemma isSheaf_functor : Presieve.IsSheaf (fpqc B) hP.functor := by
  intro T R hR x hx
  rw [GrothendieckTopology.mem_over_iff] at hR
  refine ⟨⟨⟨hP.of_mem T.hom _ hR fun Z k hk ↦ ?_⟩⟩, fun Z k hk ↦ Subsingleton.elim _ _, fun _ _ ↦ Subsingleton.elim _ _⟩
  rw [Sieve.overEquiv_iff] at hk
  exact (x _ hk).down.down

include hP in
/-- Let `P` be a condition on maps to `B` which is local for the fpqc topology. If it defines a closed subscheme locally for the fpqc topology,
it defines a closed subscheme of `B`. -/
theorem isClosedOn (h : ∀ b : B, ∃ (U : B.Opens) (B' : Scheme.{u}) (g : B' ⟶ U), b ∈ U ∧ Flat g ∧ Surjective g ∧ QuasiCompact g ∧
    IsClosedOn P (g ≫ U.ι)) : IsClosedOn P (𝟙 B) := by
  obtain ⟨X, hX, ⟨r⟩⟩ := exists_representableBy_of_isAffinelyRepresentedOn hP.isSheaf_functor fun b ↦ by
    obtain ⟨U, B', g, hb, _, _, _, C, c, hc, hC⟩ := h b
    refine ⟨U, hb, ?_⟩
    let gₒ : Over.mk (g ≫ U.ι) ⟶ Over.mk U.ι := Over.homMk g rfl
    let X' : Over B := Over.mk (c ≫ g ≫ U.ι)
    let a : X' ⟶ Over.mk (g ≫ U.ι) := Over.homMk c rfl
    have i1 : Surjective gₒ.left := ‹Surjective g›
    have i2 : Flat gₒ.left := ‹Flat g›
    have i3 : QuasiCompact gₒ.left := ‹QuasiCompact g›
    have i4 : IsAffineHom a.left := inferInstanceAs (IsAffineHom c)
    let u' : hP.functor.obj (op X') := ⟨⟨(hC c).mpr ⟨𝟙 _, Category.id_comp _⟩⟩⟩
    have hrep : RepresentsOver hP.functor a u' := by
      intro Z t
      refine ⟨fun φ ψ _ ↦ Subtype.ext (Over.OverMorphism.ext ?_), fun x ↦ ?_⟩
      · rw [← cancel_mono c]
        exact congrArg CommaMorphism.left (φ.2.trans ψ.2.symm)
      · have hx : P (t.left ≫ g ≫ U.ι) := by
          have h1 := x.down.down
          rwa [← Over.w t] at h1
        obtain ⟨l, hl⟩ := (hC t.left).mp hx
        refine ⟨⟨Over.homMk l ?_, Over.OverMorphism.ext hl⟩, Subsingleton.elim _ _⟩
        change l ≫ c ≫ g ≫ U.ι = Z.hom
        rw [← Category.assoc, hl]
        exact Over.w t
    obtain ⟨Y, f, u, -, hf, hu, -, -⟩ := RepresentsOver.descend hP.isSheaf_functor gₒ hrep
    exact ⟨Y, f, u, hf, hu⟩
  have hPX : P X.hom := (r.homEquiv (𝟙 X)).down.down
  have hfac ⦃Z : Scheme.{u}⦄ (p : Z ⟶ B) : P p ↔ ∃ l : Z ⟶ X.left, l ≫ X.hom = p := by
    constructor
    · intro hp
      let k : Over.mk p ⟶ X := r.homEquiv.symm (⟨⟨hp⟩⟩ : hP.functor.obj (op (Over.mk p)))
      exact ⟨k.left, Over.w k⟩
    · rintro ⟨l, rfl⟩
      exact hP.comp l _ hPX
  have hmono : Mono X.hom := ⟨fun {Z} k k' hk ↦ by
    have e : (Over.homMk k rfl : Over.mk (k ≫ X.hom) ⟶ X) = Over.homMk k' hk.symm := r.homEquiv.injective (Subsingleton.elim _ _)
    exact congrArg CommaMorphism.left e⟩
  refine ⟨X.left, X.hom, ?_, fun Z p ↦ by rw [Category.comp_id]; exact hfac p⟩
  choose U B' g hb hg1 hg2 hg3 C c hc hC using h
  refine (IsZariskiLocalAtTarget.iff_of_iSup_eq_top (P := @IsClosedImmersion) U
    (top_unique fun b _ ↦ TopologicalSpace.Opens.mem_iSup.mpr ⟨b, hb b⟩)).mpr fun b ↦ ?_
  obtain ⟨l, hl⟩ := (hfac (c b ≫ g b ≫ (U b).ι)).mp ((hC b (c b)).mpr ⟨𝟙 _, Category.id_comp _⟩)
  have hlift ⦃Z : Scheme.{u}⦄ (x : Z ⟶ X.left) (y : Z ⟶ B' b) (hxy : x ≫ X.hom = y ≫ g b ≫ (U b).ι) : ∃ k : Z ⟶ C b, k ≫ l = x ∧ k ≫ c b = y := by
    obtain ⟨k, hk⟩ := (hC b y).mp (by rw [← hxy]; exact hP.comp _ _ hPX)
    exact ⟨k, by rw [← cancel_mono X.hom, Category.assoc, hl, hxy, ← hk, Category.assoc], hk⟩
  choose k hk1 hk2 using hlift
  have hsq : IsPullback l (c b) X.hom (g b ≫ (U b).ι) :=
    ⟨⟨hl⟩, ⟨PullbackCone.IsLimit.mk _ (fun s ↦ k s.fst s.snd s.condition) (fun s ↦ hk1 _ _ _) (fun s ↦ hk2 _ _ _)
      fun s m _ hm ↦ by rw [← cancel_mono (c b), hm, hk2]⟩⟩
  have hsq' := IsPullback.of_right' hsq (isPullback_morphismRestrict X.hom (U b)).flip
  exact MorphismProperty.of_isPullback_of_descendsAlong (P := @IsClosedImmersion)
    (Q := (@Surjective ⊓ @Flat ⊓ @QuasiCompact : MorphismProperty Scheme.{u})) hsq'.flip ⟨⟨hg2 b, hg1 b⟩, hg3 b⟩ (hc b)

end IsFpqcLocalCondition

end SGA.SGA3.ExposeXI
