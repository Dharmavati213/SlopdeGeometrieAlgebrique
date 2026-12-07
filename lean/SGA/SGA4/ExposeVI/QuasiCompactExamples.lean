/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import Mathlib.AlgebraicGeometry.Sites.Etale
import Mathlib.AlgebraicGeometry.Sites.Fpqc
import Mathlib.CategoryTheory.Sites.Over
import Mathlib.CategoryTheory.Sites.Spaces
import SGA.SGA4.ExposeIV.LocalNature
import SGA.SGA4.ExposeVI.QuasiCompactInTopos
import StacksFrontier.CategoryTheory.Sites.QuasiCompact

/-!
# SGA 4, Exposé VI, 1.1–1.6: quasi-compact objects of a site, and examples

* 1.1: the definition of SGA is the same as the one of the Stacks library
  (`isQuasiCompactObject_iff_finite_subfamily`).
* 1.3 for a site (`isQuasiCompactObject_of_finite_cover`).
* 1.5.1 for a site (`isQuasiCompactObject_iff_over`).
* 1.5.3: the quasi-compact objects of a topos form an essentially small category.
* 1.6.1, first sentence: the quasi-compact open subsets of a topological space.
* 1.6.2: the quasi-compact schemes, for the Zariski, étale, fppf and fpqc topologies.
-/

universe w v u

open CategoryTheory Limits TopologicalSpace

namespace SGA.SGA4.ExposeVI

section Sites

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C} {X : C}

/-- An object `X` of a site is quasi-compact if and only if every covering sieve of `X` contains a
finite family that covers `X`. -/
theorem isQuasiCompactObject_iff_sieve : J.IsQuasiCompactObject X ↔
    ∀ S ∈ J X, ∃ (n : ℕ) (Y : Fin n → C) (f : ∀ i, Y i ⟶ X),
      (∀ i, S (f i)) ∧ Sieve.ofArrows Y f ∈ J X := by
  constructor
  · intro h S hS
    let 𝒰 : PreZeroHypercover.{max u v} X :=
      { I₀ := Σ Y : C, {f : Y ⟶ X // S f}
        X := fun i => i.1
        f := fun i => i.2.1 }
    have hU : 𝒰.sieve₀ ∈ J X := by
      refine J.superset_covering (fun Y f hf => ?_) hS
      exact Sieve.ofArrows_mk 𝒰.X 𝒰.f ⟨Y, f, hf⟩
    obtain ⟨𝒱, φ, hV, hfin⟩ := h 𝒰 hU
    have := hfin.to_subtype
    obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin (Set.range φ.s₀)
    refine ⟨n, fun i => (e.symm i).1.1, fun i => (e.symm i).1.2.1, fun i => (e.symm i).1.2.2, ?_⟩
    refine J.superset_covering ?_ hV
    rw [PreZeroHypercover.sieve₀, Sieve.ofArrows, Sieve.generate_le_iff]
    rintro _ _ ⟨i⟩
    refine (Sieve.mem_ofArrows_iff _ _ _).2 ⟨e ⟨φ.s₀ i, i, rfl⟩, ?_⟩
    have key : ∀ x : Set.range φ.s₀, x = ⟨φ.s₀ i, i, rfl⟩ →
        ∃ a : 𝒱.X i ⟶ x.1.1, 𝒱.f i = a ≫ x.1.2.1 := by
      rintro _ rfl
      exact ⟨φ.h₀ i, (φ.w₀ i).symm⟩
    exact key _ (e.symm_apply_apply _)
  · intro h 𝒰 hU
    obtain ⟨n, Y, f, hf, hc⟩ := h _ hU
    choose j a ha using fun i => (Sieve.mem_ofArrows_iff _ _ _).1 (hf i)
    refine ⟨{ I₀ := ULift (Fin n), X := fun i => Y i.down, f := fun i => f i.down },
      { s₀ := fun i => j i.down, h₀ := fun i => a i.down, w₀ := fun i => (ha i.down).symm },
      J.superset_covering ?_ hc, Set.finite_range _⟩
    rw [Sieve.ofArrows, Sieve.generate_le_iff]
    intro W g hg
    obtain ⟨i⟩ := hg
    exact (Sieve.mem_ofArrows_iff _ _ _).2 ⟨⟨i⟩, 𝟙 _, (Category.id_comp _).symm⟩

/-- VI.1.1: the definition of SGA. An object `X` of a site is quasi-compact if and only if every
covering family of `X` has a finite covering subfamily. -/
theorem isQuasiCompactObject_iff_finite_subfamily : J.IsQuasiCompactObject X ↔
    ∀ (ι : Type (max u v)) (Y : ι → C) (f : ∀ i, Y i ⟶ X), Sieve.ofArrows Y f ∈ J X →
      ∃ s : Set ι, s.Finite ∧ Sieve.ofArrows (fun i : s => Y i.1) (fun i : s => f i.1) ∈ J X := by
  rw [isQuasiCompactObject_iff_sieve]
  constructor
  · intro h ι Y f hf
    obtain ⟨n, Z, g, hg, hc⟩ := h _ hf
    choose j a ha using fun i => (Sieve.mem_ofArrows_iff _ _ _).1 (hg i)
    refine ⟨Set.range j, Set.finite_range j, J.superset_covering ?_ hc⟩
    rw [Sieve.ofArrows, Sieve.generate_le_iff]
    rintro _ _ ⟨i⟩
    exact (Sieve.mem_ofArrows_iff _ _ _).2 ⟨⟨j i, i, rfl⟩, a i, ha i⟩
  · intro h S hS
    obtain ⟨s, hs, hc⟩ := h (Σ Y : C, {f : Y ⟶ X // S f}) (fun i => i.1) (fun i => i.2.1)
      (J.superset_covering (fun Y f hf => Sieve.ofArrows_mk
        (fun i : Σ Y : C, {f : Y ⟶ X // S f} => i.1) (fun i => i.2.1) ⟨Y, f, hf⟩) hS)
    have := hs.to_subtype
    obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin s
    refine ⟨n, fun i => (e.symm i).1.1, fun i => (e.symm i).1.2.1, fun i => (e.symm i).1.2.2,
      J.superset_covering ?_ hc⟩
    rw [Sieve.ofArrows, Sieve.generate_le_iff]
    rintro _ _ ⟨i⟩
    have key : ∀ x : s, x = i → ∃ a : i.1.1 ⟶ x.1.1, i.1.2.1 = a ≫ x.1.2.1 := by
      rintro _ rfl
      exact ⟨𝟙 _, (Category.id_comp _).symm⟩
    exact (Sieve.mem_ofArrows_iff _ _ _).2 ⟨e i, key _ (e.symm_apply_apply i)⟩

/-- VI.1.3: an object of a site with a finite covering family of quasi-compact objects is
quasi-compact. -/
theorem isQuasiCompactObject_of_finite_cover {ι : Type*} [Finite ι] {Y : ι → C}
    (f : ∀ i, Y i ⟶ X) (hf : Sieve.ofArrows Y f ∈ J X) (hY : ∀ i, J.IsQuasiCompactObject (Y i)) :
    J.IsQuasiCompactObject X := by
  rw [isQuasiCompactObject_iff_sieve]
  intro S hS
  choose n Z g hg hc using fun i => isQuasiCompactObject_iff_sieve.1 (hY i) (S.pullback (f i))
    (J.pullback_stable (f i) hS)
  obtain ⟨m, ⟨e⟩⟩ := Finite.exists_equiv_fin (Σ i, Fin (n i))
  refine ⟨m, fun k => Z _ (e.symm k).2, fun k => g _ (e.symm k).2 ≫ f (e.symm k).1,
    fun k => hg _ _, ?_⟩
  refine J.transitive hf _ ?_
  rintro W _ ⟨_, a, _, ⟨i⟩, rfl⟩
  rw [Sieve.pullback_comp]
  refine J.pullback_stable a (J.superset_covering ?_ (hc i))
  rw [Sieve.ofArrows, Sieve.generate_le_iff]
  rintro _ _ ⟨k⟩
  have key : ∀ x : Σ i, Fin (n i), x = ⟨i, k⟩ → ∃ a : Z i k ⟶ Z x.1 x.2,
      g i k ≫ f i = a ≫ g x.1 x.2 ≫ f x.1 := by
    rintro _ rfl
    exact ⟨𝟙 _, (Category.id_comp _).symm⟩
  exact (Sieve.mem_ofArrows_iff _ _ _).2 ⟨e ⟨i, k⟩, key _ (e.symm_apply_apply _)⟩

/-- VI.1.5.1, for a site: an object `Y` of the induced site `C/X` is quasi-compact if and only if
its source is quasi-compact in `C`. -/
theorem isQuasiCompactObject_over_iff (Y : Over X) :
    (J.over X).IsQuasiCompactObject Y ↔ J.IsQuasiCompactObject Y.left := by
  rw [isQuasiCompactObject_iff_sieve, isQuasiCompactObject_iff_sieve]
  constructor
  · intro h S hS
    obtain ⟨n, Z, f, hf, hc⟩ := h ((Sieve.overEquiv Y).symm S) (by
      rw [GrothendieckTopology.mem_over_iff, OrderIso.apply_symm_apply]
      exact hS)
    refine ⟨n, fun i => (Z i).left, fun i => (f i).left,
      fun i => (Sieve.overEquiv_symm_iff _ _).1 (hf i), ?_⟩
    rw [← Sieve.overEquiv_ofArrows]
    exact hc
  · intro h S hS
    obtain ⟨n, Z, f, hf, hc⟩ := h (Sieve.overEquiv Y S) hS
    refine ⟨n, fun i => Over.mk (f i ≫ Y.hom), fun i => Over.homMk (f i),
      fun i => (Sieve.overEquiv_iff _ _).1 (hf i), ?_⟩
    rw [GrothendieckTopology.mem_over_iff, Sieve.overEquiv_ofArrows]
    exact hc

/-- VI.1.5.1, for a site: an object `X` is quasi-compact if and only if the final object of the
induced site `C/X` is. -/
theorem isQuasiCompactObject_iff_over :
    J.IsQuasiCompactObject X ↔ (J.over X).IsQuasiCompactObject (Over.mk (𝟙 X)) :=
  (isQuasiCompactObject_over_iff (Over.mk (𝟙 X))).symm

end Sites

namespace Topos

open ExposeIV

variable {E : Type u} [Category.{w} E] [IsTopos E]

variable (E) in
/-- VI.1.5.3: the quasi-compact objects of a topos form an essentially small category: up to
isomorphism, there is only a small set of them. -/
theorem essentiallySmall_quasiCompact : ObjectProperty.EssentiallySmall.{w} (quasiCompact E) := by
  obtain ⟨P, hP, hsep⟩ := exists_small_isSeparating E
  have := wellPowered_topos E
  -- a quasi-compact object is the quotient of a finite sum by a subobject of its square
  let A : (Σ n : ℕ, Fin n → Subtype P) → E := fun t => ∐ fun i : ULift.{w} (Fin t.1) => (t.2 i.down).1
  let I := Σ t : (Σ n : ℕ, Fin n → Subtype P), Subobject (A t ⨯ A t)
  have : Small.{w} (Subtype P) := hP
  let Q : I → E := fun i => coequalizer (i.2.arrow ≫ prod.fst) (i.2.arrow ≫ prod.snd)
  refine ⟨ObjectProperty.ofObj Q, inferInstance, fun X hX => ?_⟩
  obtain ⟨κ, _, G, f, hG, hf⟩ := IsQuasiCompact.exists_finite_cover hsep hX
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin κ
  let t : Σ n : ℕ, Fin n → Subtype P := ⟨n, fun i => ⟨G (e.symm i), hG _⟩⟩
  let π : A t ⟶ X := Sigma.desc fun i => f (e.symm i.down)
  have hπ : Epi π := EpimorphicFamily.desc_iff.2 (hf.reindex (fun i : ULift.{w} (Fin n) =>
    e.symm i.down) (e.symm.surjective.comp ULift.down_surjective))
  let m : pullback π π ⟶ A t ⨯ A t := prod.lift (pullback.fst π π) (pullback.snd π π)
  have hm : Mono m := ⟨fun a b hab => pullback.hom_ext
    (by simpa [m] using congrArg (· ≫ prod.fst) hab)
    (by simpa [m] using congrArg (· ≫ prod.snd) hab)⟩
  refine ⟨Q ⟨t, Subobject.mk m⟩, ObjectProperty.ofObj_apply Q _, ⟨?_⟩⟩
  -- the epimorphism `π` is the quotient by its kernel pair
  have hcol : IsColimit (Cofork.ofπ π (pullback.condition (f := π) (g := π))) := by
    have : IsRegularEpi π := by
      have := (IsTopos.exactness E).effectiveEpi π
      infer_instance
    exact isColimitCoforkOfEffectiveEpi π _ (pullback.isLimit π π)
  have h₁ : (Subobject.mk m).arrow ≫ prod.fst =
      (Subobject.underlyingIso m).hom ≫ pullback.fst π π := by
    rw [← Subobject.underlyingIso_hom_comp_eq_mk, Category.assoc, prod.lift_fst]
  have h₂ : (Subobject.mk m).arrow ≫ prod.snd =
      (Subobject.underlyingIso m).hom ≫ pullback.snd π π := by
    rw [← Subobject.underlyingIso_hom_comp_eq_mk, Category.assoc, prod.lift_snd]
  have hw : ((Subobject.mk m).arrow ≫ prod.fst) ≫ π = ((Subobject.mk m).arrow ≫ prod.snd) ≫ π := by
    rw [h₁, h₂, Category.assoc, Category.assoc, pullback.condition]
  have hcol' : IsColimit (Cofork.ofπ π hw) := Cofork.IsColimit.mk _
    (fun s => Cofork.IsColimit.desc hcol s.π (by
      rw [← cancel_epi (Subobject.underlyingIso m).hom, ← Category.assoc, ← Category.assoc]
      exact (congrArg (· ≫ s.π) h₁).symm.trans (s.condition.trans (congrArg (· ≫ s.π) h₂))))
    (fun s => Cofork.IsColimit.π_desc' hcol _ _)
    (fun s l hl => by
      rw [← cancel_epi π]
      exact hl.trans (Cofork.IsColimit.π_desc' hcol _ _).symm)
  exact hcol'.coconePointUniqueUpToIso (colimit.isColimit _)

end Topos

section Spaces

/-- VI.1.6.1, first sentence: an open subset `U` of a topological space `T` is a quasi-compact object
of the site of open subsets of `T` if and only if `U` is compact (which does not include "Hausdorff"
here). -/
theorem isQuasiCompactObject_opens_iff {T : Type u} [TopologicalSpace T] (U : Opens T) :
    (Opens.grothendieckTopology T).IsQuasiCompactObject U ↔ IsCompact (U : Set T) := by
  rw [isQuasiCompactObject_iff_sieve]
  constructor
  · intro h
    rw [isCompact_iff_finite_subcover]
    intro ι V hV hUV
    let W : ι → Opens T := fun i => ⟨V i ∩ U, (hV i).inter U.2⟩
    obtain ⟨n, Z, f, hf, hc⟩ := h (Sieve.ofArrows W fun i => homOfLE Set.inter_subset_right)
      (fun x hx => by
        obtain ⟨i, hi⟩ := Set.mem_iUnion.1 (hUV hx)
        exact ⟨W i, _, Sieve.ofArrows_mk W _ i, hi, hx⟩)
    choose j a _ using fun i => (Sieve.mem_ofArrows_iff _ _ _).1 (hf i)
    classical
    refine ⟨Finset.univ.image j, fun x hx => ?_⟩
    obtain ⟨Y, g, hg, hxY⟩ := hc x hx
    obtain ⟨i, b, _⟩ := (Sieve.mem_ofArrows_iff _ _ _).1 hg
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Set.iUnion_exists,
      Set.iUnion_iUnion_eq', Set.mem_iUnion]
    exact ⟨i, (leOfHom (b ≫ a i) hxY).1⟩
  · intro hU S hS
    choose V f hf hx using fun x : U => hS x.1 x.2
    obtain ⟨s, hs⟩ := hU.elim_finite_subcover (fun x : U => (V x : Set T)) (fun x => (V x).2)
      (fun x hxU => Set.mem_iUnion.2 ⟨⟨x, hxU⟩, hx _⟩)
    obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin s
    refine ⟨n, fun i => V (e.symm i).1, fun i => f (e.symm i).1, fun i => hf _, fun x hxU => ?_⟩
    obtain ⟨y, hy, hxy⟩ := Set.mem_iUnion₂.1 (hs hxU)
    refine ⟨V (e.symm (e ⟨y, hy⟩)).1, f _, Sieve.ofArrows_mk (fun i => V (e.symm i).1)
      (fun i => f (e.symm i).1) (e ⟨y, hy⟩), ?_⟩
    rw [e.symm_apply_apply]
    exact hxy

end Spaces

section Schemes

open AlgebraicGeometry
open AlgebraicGeometry.Scheme (propQCTopology propQCPrecoverage zariskiTopology precoverage
  grothendieckTopology)

variable (P : MorphismProperty Scheme.{u}) [P.IsMultiplicative] [P.IsStableUnderBaseChange]

/-- A covering sieve contains a quasi-compact covering by arrows with property `P`. -/
theorem exists_quasiCompactCover_of_mem {X : Scheme.{u}} {S : Sieve X}
    (hS : S ∈ propQCTopology P X) :
    ∃ 𝒰 : Scheme.Cover.{u + 1} (precoverage P) X, QuasiCompactCover 𝒰.toPreZeroHypercover ∧
      ∀ i, S (𝒰.f i) := by
  rw [propQCTopology, Precoverage.mem_toGrothendieck_iff_of_isStableUnderComposition] at hS
  obtain ⟨R, hR, hle⟩ := hS
  obtain ⟨𝒰, h𝒰, rfl⟩ := Scheme.mem_propQCPrecoverage_iff_exists_quasiCompactCover.1 hR
  exact ⟨𝒰, h𝒰, fun i => hle _ _ (Presieve.ofArrows.mk i)⟩

/-- An affine scheme is a quasi-compact object, for the topology defined by the quasi-compact
coverings with a property `P`. -/
theorem isQuasiCompactObject_of_isAffine [P.RespectsLeft @IsOpenImmersion] (X : Scheme.{u})
    [IsAffine X] :
    (propQCTopology P).IsQuasiCompactObject X := by
  rw [isQuasiCompactObject_iff_sieve]
  intro S hS
  obtain ⟨𝒰, _, h𝒰⟩ := exists_quasiCompactCover_of_mem P hS
  obtain ⟨𝒱, φ, _, _⟩ := QuasiCompactCover.exists_hom.{u + 1} 𝒰
  have : Finite 𝒱.I₀ := ‹_›
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin 𝒱.I₀
  have hQ : QuasiCompactCover 𝒱.cover.toPreZeroHypercover := inferInstance
  have hS' : ∀ i, S (𝒱.cover.f i) := fun i => by
    rw [← φ.w₀ i]
    exact S.downward_closed (h𝒰 _) _
  refine ⟨n, fun i => 𝒱.cover.X (e.symm i), fun i => 𝒱.cover.f (e.symm i), fun i => hS' _, ?_⟩
  · have h : Sieve.generate 𝒱.cover.presieve₀ ∈ propQCTopology P X :=
      Precoverage.generate_mem_toGrothendieck
        (Scheme.mem_propQCPrecoverage_iff_exists_quasiCompactCover.2 ⟨𝒱.cover, hQ, rfl⟩)
    refine (propQCTopology P).superset_covering ?_ h
    rw [Sieve.generate_le_iff]
    rintro _ _ ⟨i⟩
    have key : ∀ j, j = i → ∃ a : 𝒱.cover.X i ⟶ 𝒱.cover.X j, 𝒱.cover.f i = a ≫ 𝒱.cover.f j := by
      rintro _ rfl
      exact ⟨𝟙 _, (Category.id_comp _).symm⟩
    exact (Sieve.mem_ofArrows_iff _ _ _).2 ⟨e i, key _ (e.symm_apply_apply i)⟩

/-- VI.1.6.2, general form: for the topology on the category of schemes defined by the quasi-compact
coverings with a property `P`, a scheme is a quasi-compact object if and only if it is a
quasi-compact scheme. `P` contains the identities, and is stable under composition and base change;
the topology is finer than the Zariski topology. -/
theorem isQuasiCompactObject_propQCTopology_iff [P.RespectsLeft @IsOpenImmersion]
    (hZ : zariskiTopology ≤ propQCTopology P) (X : Scheme.{u}) :
    (propQCTopology P).IsQuasiCompactObject X ↔ CompactSpace X := by
  constructor
  · intro h
    obtain ⟨n, Y, f, hf, hc⟩ := isQuasiCompactObject_iff_sieve.1 h
      (Sieve.ofArrows X.affineCover.X X.affineCover.f)
      (hZ X X.affineCover.mem_grothendieckTopology)
    choose j a ha using fun i => (Sieve.mem_ofArrows_iff _ _ _).1 (hf i)
    obtain ⟨𝒰, _, h𝒰⟩ := exists_quasiCompactCover_of_mem P hc
    have hK : IsCompact (⋃ i : Fin n, Set.range (X.affineCover.f (j i))) :=
      isCompact_iUnion fun i => isCompact_range (X.affineCover.f (j i)).continuous
    refine ⟨hK.of_isClosed_subset isClosed_univ fun x _ => ?_⟩
    obtain ⟨y, hy⟩ := 𝒰.covers x
    obtain ⟨i, b, hb⟩ := (Sieve.mem_ofArrows_iff _ _ _).1 (h𝒰 (𝒰.idx x))
    refine Set.mem_iUnion.2 ⟨i, (b ≫ a i) y, Eq.trans ?_ hy⟩
    rw [← Scheme.Hom.comp_apply, Category.assoc, ← ha i, ← hb]
  · intro _
    let 𝒱 := X.affineCover.finiteSubcover
    have hV : Sieve.ofArrows 𝒱.X 𝒱.f ∈ propQCTopology P X := hZ X 𝒱.mem_grothendieckTopology
    have hI : Finite 𝒱.I₀ := Fintype.finite inferInstance
    exact isQuasiCompactObject_of_finite_cover 𝒱.f hV fun i => by
      have : IsAffine (𝒱.X i) := inferInstanceAs (IsAffine (X.affineCover.X _))
      exact isQuasiCompactObject_of_isAffine P _

/-- VI.1.6.2, for the fpqc topology: a scheme is a quasi-compact object if and only if it is a
quasi-compact scheme. -/
theorem isQuasiCompactObject_fpqcTopology_iff (X : Scheme.{u}) :
    Scheme.fpqcTopology.IsQuasiCompactObject X ↔ CompactSpace X :=
  have : MorphismProperty.RespectsLeft (@Flat.{u}) @IsOpenImmersion :=
    ⟨fun i (_ : IsOpenImmersion i) f hf =>
      MorphismProperty.comp_mem (@Flat) i f (inferInstance : Flat i) hf⟩
  isQuasiCompactObject_propQCTopology_iff @Flat Scheme.zariskiTopology_le_fpqcTopology X

omit [P.IsMultiplicative] [P.IsStableUnderBaseChange] in
/-- If the arrows with property `P` are open, every covering by such arrows is quasi-compact. -/
theorem propQCTopology_eq_of_isOpenMap (hP : ∀ ⦃X Y : Scheme.{u}⦄ (f : X ⟶ Y), P f → IsOpenMap f) :
    propQCTopology P = grothendieckTopology P := by
  refine le_antisymm (Precoverage.toGrothendieck_mono Scheme.propQCPrecoverage_le_precoverage)
    (Precoverage.toGrothendieck_mono ?_)
  exact le_inf (Scheme.precoverage_le_qcPrecoverage_of_isOpenMap hP) le_rfl

/-- VI.1.6.2, for a topology defined by the coverings with a property `P` that makes maps open, and
that open immersions have. -/
theorem isQuasiCompactObject_grothendieckTopology_iff
    (hP : ∀ ⦃X Y : Scheme.{u}⦄ (f : X ⟶ Y), P f → IsOpenMap f) (hO : @IsOpenImmersion ≤ P)
    (X : Scheme.{u}) : (grothendieckTopology P).IsQuasiCompactObject X ↔ CompactSpace X := by
  have : P.RespectsLeft @IsOpenImmersion := ⟨fun i hi f hf => P.comp_mem i f (hO i hi) hf⟩
  rw [← propQCTopology_eq_of_isOpenMap P hP]
  refine isQuasiCompactObject_propQCTopology_iff P ?_ X
  rw [propQCTopology_eq_of_isOpenMap P hP]
  exact Scheme.grothendieckTopology_monotone hO

/-- VI.1.6.2, for the Zariski topology. -/
theorem isQuasiCompactObject_zariskiTopology_iff (X : Scheme.{u}) :
    zariskiTopology.IsQuasiCompactObject X ↔ CompactSpace X :=
  isQuasiCompactObject_grothendieckTopology_iff @IsOpenImmersion
    (fun _ _ f (_ : IsOpenImmersion f) => f.isOpenEmbedding.isOpenMap) le_rfl X

/-- VI.1.6.2, for the étale topology. -/
theorem isQuasiCompactObject_etaleTopology_iff (X : Scheme.{u}) :
    Scheme.etaleTopology.IsQuasiCompactObject X ↔ CompactSpace X :=
  isQuasiCompactObject_grothendieckTopology_iff @Etale
    (fun _ _ f (_ : Etale f) => f.isOpenMap) (fun _ _ _ (_ : IsOpenImmersion _) => inferInstance) X

/-- VI.1.6.2, for the fppf topology. -/
theorem isQuasiCompactObject_fppfTopology_iff (X : Scheme.{u}) :
    Scheme.fppfTopology.IsQuasiCompactObject X ↔ CompactSpace X :=
  have : (@Flat ⊓ @LocallyOfFinitePresentation : MorphismProperty Scheme.{u}).IsMultiplicative :=
    { id_mem := fun _ => ⟨inferInstance, inferInstance⟩
      comp_mem := fun _ _ hf hg => ⟨MorphismProperty.comp_mem _ _ _ hf.1 hg.1,
        MorphismProperty.comp_mem _ _ _ hf.2 hg.2⟩ }
  have : (@Flat ⊓ @LocallyOfFinitePresentation :
      MorphismProperty Scheme.{u}).IsStableUnderBaseChange :=
    ⟨fun h hg => ⟨MorphismProperty.of_isPullback (P := @Flat) h hg.1,
      MorphismProperty.of_isPullback (P := @LocallyOfFinitePresentation) h hg.2⟩⟩
  isQuasiCompactObject_grothendieckTopology_iff (@Flat ⊓ @LocallyOfFinitePresentation)
    (fun _ _ f (h : Flat f ∧ LocallyOfFinitePresentation f) =>
      have := h.1
      have := h.2
      f.isOpenMap)
    (fun _ _ f (_ : IsOpenImmersion f) => ⟨(inferInstance : Flat f),
      (inferInstance : LocallyOfFinitePresentation f)⟩) X

end Schemes

end SGA.SGA4.ExposeVI
