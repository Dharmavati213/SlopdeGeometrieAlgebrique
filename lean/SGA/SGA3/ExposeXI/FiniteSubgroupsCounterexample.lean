/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA3.ExposeXI.SubgroupTorsion

/-!
# SGA 3, Exposé XI, 3.12 a): the scheme of the finite subgroups of multiplicative type is not affine

SGA 3 XI 3.12 a) says: let `G` be an affine group over `S`, which is of finite presentation. The functor of the subgroups of `G` which are of
multiplicative type and finite is represented by a scheme which is affine over `S`. The word "affine" is wrong. Take `G = 𝔾ₘ`. Its finite subgroups of
multiplicative type are the groups `μ_n`, one for each `n`, and there are infinitely many. A scheme which is affine over a quasi-compact base is
quasi-compact, and over a quasi-compact scheme a finite group of multiplicative type is killed by one integer.

* `finiteSubgroupFunctor G`: the functor of 3.12 a).
* `IsFiniteMultSubgroup.exists_pow_eq_one`: over a quasi-compact scheme, a finite subgroup of multiplicative type is killed by an integer `n > 0`.
* `not_quasiCompact_of_represents_finiteSubgroups`: over a nonempty base, no scheme which is quasi-compact over `S` represents the functor for
  `G = 𝔾ₘ`.
* `not_isAffineHom_of_represents_finiteSubgroups`: so no scheme affine over `S` does.
-/

set_option backward.isDefEq.respectTransparency.types false

universe u

open CategoryTheory Limits Opposite AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
open MonObj SGA.SGA3.ExposeVIII SGA.SGA3.ExposeIX SGA.SGA3.ExposeX GroupScheme

namespace SGA.SGA3.ExposeXI

variable {S : Scheme.{u}} {G : Grp (Over S)} {T T' : Over S}

/-- XI 3.12 a): a subgroup of `G_T` which is of multiplicative type and finite over `T`. -/
def IsFiniteMultSubgroup (K : SubgroupSections G T) : Prop :=
  ∃ (H : Grp (Over T.left)) (h : H ⟶ (GroupScheme.baseChange T.hom).obj G), IsMultiplicativeType H ∧ IsFinite H.X.hom ∧
    Mono h.hom.hom ∧ SubgroupSections.image h = K

lemma IsFiniteMultSubgroup.isMultSubgroup {K : SubgroupSections G T} (hK : IsFiniteMultSubgroup K) : IsMultSubgroup K := by
  obtain ⟨H, h, hH, hf, hm, rfl⟩ := hK
  exact ⟨H, h, hH, inferInstance, hm, rfl⟩

lemma IsFiniteMultSubgroup.res {K : SubgroupSections G T} (hK : IsFiniteMultSubgroup K) (g : T' ⟶ T) : IsFiniteMultSubgroup (K.res g) := by
  obtain ⟨H, h, hH, hft, hm, rfl⟩ := hK
  have key (X : Scheme.{u}) (a : X ⟶ T.left) (q : X ⟶ S) (hq : a ≫ T.hom = q) :
      IsFiniteMultSubgroup ((SubgroupSections.image h).res (Over.homMk a hq : Over.mk q ⟶ T)) := by
    subst hq
    refine ⟨(GroupScheme.baseChange a).obj H, pullHom a h, hH.baseChange a, ?_, mono_pullHom a h, image_pullHom a h⟩
    exact inferInstanceAs (IsFinite (pullback.snd H.X.hom a))
  exact key T'.left g.left T'.hom (Over.w g)

variable (G) in
/-- XI 3.12 a): the functor of the subgroups of multiplicative type which are finite over the base. -/
def finiteSubgroupFunctor : (Over S)ᵒᵖ ⥤ Type (u + 1) where
  obj T := {K : SubgroupSections G T.unop // IsFiniteMultSubgroup K}
  map {T _} f := TypeCat.ofHom fun K : {K : SubgroupSections G T.unop // IsFiniteMultSubgroup K} ↦ ⟨K.1.res f.unop, K.2.res f.unop⟩
  map_id _ := ConcreteCategory.hom_ext _ _ fun _ ↦ Subtype.ext (SubgroupSections.res_id _)
  map_comp _ _ := ConcreteCategory.hom_ext _ _ fun _ ↦ Subtype.ext (SubgroupSections.res_comp _ _ _)

/-- Over a quasi-compact scheme, a finite subgroup of multiplicative type is killed by an integer `n > 0`. -/
theorem IsFiniteMultSubgroup.exists_pow_eq_one [CompactSpace T.left] {K : SubgroupSections G T} (hK : IsFiniteMultSubgroup K) :
    ∃ n : ℕ, 0 < n ∧ ∀ ⦃Z : Over S⦄ (f : Z ⟶ T) (x : Z ⟶ G.X), x ∈ K.carrier f → x ^ n = 1 := by
  obtain ⟨H, h, hH, hft, hm, rfl⟩ := hK
  obtain ⟨-, n, hn, hpow⟩ := hH.isFinite_iff_pow_eq_one.mp hft
  refine ⟨n, hn, fun Z f x ⟨y, hy⟩ ↦ (leftPoints G f).injective ?_⟩
  have h1 : y ^ n = 1 := by
    have h2 := MonObj.comp_pow (𝟙 H.X) n y
    rw [hpow, MonObj.comp_one, Category.comp_id] at h2
    exact h2.symm
  rw [map_pow, map_one, ← hy]
  refine (MonObj.pow_comp (M := H.X) (N := ((GroupScheme.baseChange T.hom).obj G).X) y n h.hom.hom).symm.trans ?_
  rw [h1]
  exact MonObj.one_comp (M := H.X) (N := ((GroupScheme.baseChange T.hom).obj G).X) h.hom.hom

section Counterexample

/-- The group `ℤ / n`, written multiplicatively. -/
abbrev CyclicChar (n : ℕ) : Type u := Multiplicative (ULift.{u} (ZMod n))

/-- The map `ℤ ⟶ ℤ / n`. -/
def cyclicProj (n : ℕ) : Multiplicative (ULift.{u} ℤ) →* CyclicChar.{u} n :=
  AddMonoidHom.toMultiplicative (AddEquiv.ulift.symm.toAddMonoidHom.comp ((Int.castAddHom (ZMod n)).comp AddEquiv.ulift.toAddMonoidHom))

lemma cyclicProj_surjective (n : ℕ) : Function.Surjective (cyclicProj.{u} n) := fun x ↦ by
  obtain ⟨a, ha⟩ := ZMod.intCast_surjective (Multiplicative.toAdd x).down
  exact ⟨Multiplicative.ofAdd ⟨a⟩, congrArg (fun z : ZMod n ↦ (Multiplicative.ofAdd (ULift.up z) : CyclicChar n)) ha⟩

/-- The group `𝔾ₘ` over `S`, as the group `D(ℤ)`. -/
noncomputable abbrev multGroup (S : Scheme.{u}) : Grp (Over S) := Grp.mk (diagonalizableGroup S (Multiplicative (ULift.{u} ℤ)))

/-- The subgroup `μ_n` of `𝔾ₘ`, over an `S`-scheme `T`. -/
noncomputable def rootsSubgroup (n : ℕ) (T : Over S) : SubgroupSections (multGroup S) T :=
  imageSections (constSections (Grp.ofHom (diagonalizableMap S (cyclicProj.{u} n))) T)

lemma mono_diagonalizableMap_cyclicProj (n : ℕ) : Mono (diagonalizableMap S (cyclicProj.{u} n)) := by
  have h1 := isClosedImmersion_diagonalizableMap (S := S) (u := cyclicProj.{u} n) (cyclicProj_surjective n)
  exact (Over.forget S).mono_of_mono_map (inferInstanceAs (Mono (diagonalizableMap S (cyclicProj.{u} n)).left))

lemma isFiniteMultSubgroup_rootsSubgroup (n : ℕ) [NeZero n] (T : Over S) : IsFiniteMultSubgroup (rootsSubgroup n T) := by
  let D : Grp (Over S) := Grp.mk (diagonalizableGroup S (CyclicChar.{u} n))
  let φ : HomSections D (multGroup S) T := constSections (Grp.ofHom (diagonalizableMap S (cyclicProj.{u} n))) T
  have hmono := mono_diagonalizableMap_cyclicProj (S := S) n
  have hφ : IsMonoSections φ := fun _ _ _ _ hxy ↦ (cancel_mono (diagonalizableMap S (cyclicProj.{u} n))).mp hxy
  have hD : IsMultiplicativeType D := isMultiplicativeType_diagonalizableGroup S _
  have hfin : IsFinite (diagonalizableGroup S (CyclicChar.{u} n)).hom := by
    have : Finite (CyclicChar.{u} n) := inferInstanceAs (Finite (ULift.{u} (ZMod n)))
    refine (hD.isFinite_iff).mpr fun s N _ hN ↦ ?_
    have h1 : HasType D s (CyclicChar.{u} n) :=
      ⟨S.residueField s, inferInstance, S.fromSpecResidueField s, ⟨IsLocalRing.closedPoint _, S.fromSpecResidueField_apply s _⟩,
        (isSplitBy_diagonalizableGroup S _).baseChange _⟩
    obtain ⟨e⟩ := h1.unique hN
    exact Finite.of_equiv _ e.toEquiv
  exact ⟨(GroupScheme.baseChange T.hom).obj D, homOfSectionsOver φ, hD.baseChange _,
    inferInstanceAs (IsFinite (pullback.snd (diagonalizableGroup S (CyclicChar.{u} n)).hom T.hom)), mono_homOfSectionsOver hφ,
    image_homOfSectionsOver φ⟩

/-- Over a nonempty scheme, the subgroup `μ_n` is killed by `m` only if `n` divides `m`. -/
lemma dvd_of_rootsSubgroup_pow {n m : ℕ} {T : Over S} [Nonempty T.left]
    (h : ∀ ⦃Z : Over S⦄ (f : Z ⟶ T) (x : Z ⟶ (multGroup S).X), x ∈ (rootsSubgroup n T).carrier f → x ^ m = 1) : n ∣ m := by
  let M := CyclicChar.{u} n
  have hmono := mono_diagonalizableMap_cyclicProj (S := S) n
  have h1 : constSections (Grp.ofHom (diagonalizableMap S (powMonoidHom m : M →* M))) T = constSections (Grp.ofHom (diagonalizableMap S (1 : M →* M))) T := by
    refine HomSections.ext_app fun Z f (x : Z ⟶ diagonalizableGroup S M) ↦ ?_
    change x ≫ diagonalizableMap S (powMonoidHom m : M →* M) = x ≫ diagonalizableMap S (1 : M →* M)
    have h2 : (x ≫ diagonalizableMap S (cyclicProj.{u} n)) ^ m = 1 := h f _ ⟨x, rfl⟩
    have h3 : x ^ m = 1 := by
      rw [← cancel_mono (diagonalizableMap S (cyclicProj.{u} n)), MonObj.pow_comp, h2, MonObj.one_comp]
    refine (diagonalizableGroupPoints Z).injective ?_
    rw [diagonalizableGroupPoints_diagonalizableMap, diagonalizableGroupPoints_diagonalizableMap]
    have h4 : diagonalizableGroupPoints Z x ^ m = 1 := by rw [← map_pow, h3, map_one]
    refine MonoidHom.ext fun a ↦ ?_
    change diagonalizableGroupPoints Z x (a ^ m) = diagonalizableGroupPoints Z x 1
    rw [map_pow, map_one]
    exact DFunLike.congr_fun h4 a
  have h5 := eq_of_constSections_diagonalizable h1
  have h6 := DFunLike.congr_fun h5 (Multiplicative.ofAdd (ULift.up (1 : ZMod n)) : M)
  have h7 : ((m • (1 : ZMod n)) : ZMod n) = 0 := congrArg (fun x : M ↦ (Multiplicative.toAdd x).down) h6
  rw [nsmul_one] at h7
  exact (ZMod.natCast_eq_zero_iff m n).mp h7

/-- XI 3.12 a) is false as printed ("affine"): let `S` be nonempty. No scheme `Y` which is quasi-compact over `S` represents the functor of the finite
subgroups of multiplicative type of `𝔾ₘ`. (Here it is enough that every subgroup comes from some map to `Y`.) -/
theorem not_quasiCompact_of_represents_finiteSubgroups [Nonempty S] (Y : Over S) (y : (finiteSubgroupFunctor (multGroup S)).obj (op Y))
    (hy : ∀ T : Over S, Function.Surjective fun f : T ⟶ Y ↦ (finiteSubgroupFunctor (multGroup S)).map f.op y) : ¬ QuasiCompact Y.hom := by
  intro hqc
  obtain ⟨s⟩ := ‹Nonempty S›
  obtain ⟨U, hU, hs, -⟩ := exists_isAffineOpen_mem_and_subset (x := s) (U := ⊤) trivial
  -- the part of `Y` over `U` is quasi-compact
  let V : Over S := Over.mk (pullback.fst Y.hom U.ι ≫ Y.hom)
  let a : V ⟶ Y := Over.homMk (pullback.fst Y.hom U.ι) rfl
  have hUc : CompactSpace U := isCompact_iff_compactSpace.mp hU.isCompact
  have hVc : CompactSpace V.left := by
    have h1 : QuasiCompact (pullback.snd Y.hom U.ι) := inferInstance
    exact QuasiCompact.compactSpace_of_compactSpace (pullback.snd Y.hom U.ι)
  obtain ⟨n, hn, hpow⟩ := (y.2.res a).exists_pow_eq_one
  -- the subgroup `μ_{n + 1}` over `U`
  let T : Over S := Over.mk U.ι
  have hne : Nonempty T.left := ⟨⟨s, hs⟩⟩
  obtain ⟨f, hf⟩ := hy T ⟨rootsSubgroup (n + 1) T, isFiniteMultSubgroup_rootsSubgroup (n + 1) T⟩
  have hf' : y.1.res f = rootsSubgroup (n + 1) T := congrArg Subtype.val hf
  let g : T ⟶ V := Over.homMk (pullback.lift f.left (𝟙 _) (by
    rw [Category.id_comp]
    exact Over.w f)) (by
      change pullback.lift _ _ _ ≫ pullback.fst _ _ ≫ Y.hom = U.ι
      rw [pullback.lift_fst_assoc]
      exact Over.w f)
  have hga : g ≫ a = f := Over.OverMorphism.ext (pullback.lift_fst _ _ _)
  have hdvd : n + 1 ∣ n := dvd_of_rootsSubgroup_pow (T := T) fun Z k x hx ↦ by
    rw [← hf', ← hga, SubgroupSections.res_comp] at hx
    exact hpow (k ≫ g) x hx
  exact absurd (Nat.le_of_dvd hn hdvd) (by omega)

/-- XI 3.12 a) is false as printed: over a nonempty base, no affine scheme represents the functor of the finite subgroups of multiplicative type of
`𝔾ₘ`. -/
theorem not_isAffineHom_of_represents_finiteSubgroups [Nonempty S] (Y : Over S) (y : (finiteSubgroupFunctor (multGroup S)).obj (op Y))
    (hy : ∀ T : Over S, Function.Bijective fun f : T ⟶ Y ↦ (finiteSubgroupFunctor (multGroup S)).map f.op y) : ¬ IsAffineHom Y.hom :=
  fun _ ↦ not_quasiCompact_of_represents_finiteSubgroups Y y (fun T ↦ (hy T).2) inferInstance

end Counterexample

end SGA.SGA3.ExposeXI
