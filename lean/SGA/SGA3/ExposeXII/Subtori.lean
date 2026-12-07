/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import Mathlib.Algebra.DualNumber
import SGA.SGA3.ExposeXI.SubgroupSchemeMain
import SGA.SGA3.ExposeXII.SubgroupTypes

/-!
# SGA 3, Exposé XII, preliminaries: subtori and their ranks

Let `G` be a group scheme over `S`.

* `HasRankAt K t r`: the subgroup `K` of `G_T` is of type `ℤ ^ r` at `t`. `IsTorusSubgroup K`: the subgroup `K` is a torus (IX 1.3).
* `HasRankAt.le_of_le`: the rank of a subtorus is at most the rank of the torus. `eq_of_le_of_hasRankAt`: if the ranks are equal, so are the tori.
* `exists_rank_bound_of_field`: the ranks of the subtori of an affine algebraic group over a field are bounded.
-/

set_option backward.isDefEq.respectTransparency.types false

universe u

open CategoryTheory Limits Opposite AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory IsLocalRing
open MonObj SGA.SGA3.ExposeVIII SGA.SGA3.ExposeIX SGA.SGA3.ExposeX SGA.SGA3.ExposeXI GroupScheme GroupPoints

namespace SGA.SGA3.ExposeXII

variable {S : Scheme.{u}} {G : Grp (Over S)} {T T' : Over S}

section Rank

/-- The group `ℤ ^ r` of the characters of a split torus of rank `r`. -/
abbrev TorusChar (r : ℕ) : Type u := Multiplicative (ULift.{u} (Fin r) → ℤ)

instance (r : ℕ) : Group.FG (TorusChar.{u} r) := by
  have : AddGroup.FG (ULift.{u} (Fin r) → ℤ) := Module.Finite.iff_addGroup_fg.mp inferInstance
  infer_instance

/-- A surjective homomorphism from `ℤ ^ r'` to `ℤ ^ r`: we have `r ≤ r'`. -/
lemma le_of_surjective_torusChar {r r' : ℕ} {v : TorusChar.{u} r' →* TorusChar.{u} r} (hv : Function.Surjective v) : r ≤ r' := by
  let w : (ULift.{u} (Fin r') → ℤ) →ₗ[ℤ] (ULift.{u} (Fin r) → ℤ) := (MonoidHom.toAdditive v).toIntLinearMap
  have h1 := LinearMap.finrank_le_finrank_of_surjective (f := w) hv
  rwa [Module.finrank_fintype_fun_eq_card, Module.finrank_fintype_fun_eq_card, Fintype.card_ulift, Fintype.card_ulift, Fintype.card_fin,
    Fintype.card_fin] at h1

lemma eq_of_mulEquiv_torusChar {r r' : ℕ} (e : TorusChar.{u} r ≃* TorusChar.{u} r') : r = r' :=
  le_antisymm (le_of_surjective_torusChar (v := e.symm.toMonoidHom) e.symm.surjective) (le_of_surjective_torusChar (v := e.toMonoidHom) e.surjective)

/-- The subgroup `K` of `G_T` is a torus of rank `r` at the point `t`: it is of type `ℤ ^ r` at `t`. -/
abbrev HasRankAt (K : SubgroupSections G T) (t : T.left) (r : ℕ) : Prop := HasTypeAt K t (TorusChar.{u} r)

/-- The rank of a torus at a point is unique. -/
lemma HasRankAt.eq {K : SubgroupSections G T} {t : T.left} {r r' : ℕ} (h : HasRankAt K t r) (h' : HasRankAt K t r') : r = r' := by
  obtain ⟨e⟩ := HasTypeAt.unique h h'
  exact eq_of_mulEquiv_torusChar e

/-- IX 1.3: the subgroup `K` of `G_T` is a torus: it is a subgroup of multiplicative type, of type `ℤ ^ r` at every point. -/
def IsTorusSubgroup (K : SubgroupSections G T) : Prop := IsMultSubgroup K ∧ ∀ t : T.left, ∃ r : ℕ, HasRankAt K t r

/-- The image of a group `H` of multiplicative type is a torus iff `H` is. -/
theorem isTorusSubgroup_image_iff {H : Grp (Over T.left)} (h : H ⟶ (GroupScheme.baseChange T.hom).obj G) (hH : IsMultiplicativeType H)
    [LocallyOfFiniteType H.X.hom] [Mono h.hom.hom] : IsTorusSubgroup (SubgroupSections.image h) ↔ IsTorus H := by
  rw [isTorus_iff]
  refine ⟨fun hT ↦ ⟨hH, fun t ↦ ?_⟩, fun hT ↦ ⟨⟨H, h, hH, inferInstance, inferInstance, rfl⟩, fun t ↦ ?_⟩⟩
  · obtain ⟨r, hr⟩ := hT.2 t
    exact ⟨r, (hasTypeAt_image_iff h hH t).mp hr⟩
  · obtain ⟨r, hr⟩ := hT.2 t
    exact ⟨r, (hasTypeAt_image_iff h hH t).mpr hr⟩

/-- A subgroup of `G_T` is a torus iff it is the image of a monomorphism from a torus of finite type over `T`. -/
theorem isTorusSubgroup_iff {K : SubgroupSections G T} : IsTorusSubgroup K ↔ ∃ (H : Grp (Over T.left)) (h : H ⟶ (GroupScheme.baseChange T.hom).obj G),
    IsTorus H ∧ LocallyOfFiniteType H.X.hom ∧ Mono h.hom.hom ∧ SubgroupSections.image h = K := by
  constructor
  · intro hK
    obtain ⟨H, h, hH, hft, hm, rfl⟩ := hK.1
    exact ⟨H, h, (isTorusSubgroup_image_iff h hH).mp hK, hft, hm, rfl⟩
  · rintro ⟨H, h, hH, hft, hm, rfl⟩
    exact (isTorusSubgroup_image_iff h hH.isMultiplicativeType).mpr hH

lemma IsTorusSubgroup.res {K : SubgroupSections G T} (hK : IsTorusSubgroup K) (g : T' ⟶ T) : IsTorusSubgroup (K.res g) := by
  refine ⟨hK.1.res g, fun t' ↦ ?_⟩
  obtain ⟨r, hr⟩ := hK.2 (g.left t')
  exact ⟨r, (hasTypeAt_res_iff g t').mpr hr⟩

lemma IsTorusSubgroup.conj [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom] {K : SubgroupSections G T} (hK : IsTorusSubgroup K) (g : T ⟶ G.X) :
    IsTorusSubgroup (conjSubgroup g K) := by
  refine ⟨hK.1.conj g, fun t ↦ ?_⟩
  obtain ⟨r, hr⟩ := hK.2 t
  exact ⟨r, hr.conj g⟩

/-- The points where a subgroup of multiplicative type is a torus of rank `r` form an open and closed set. -/
lemma isClopen_hasRankAt {K : SubgroupSections G T} (hK : IsMultSubgroup K) (r : ℕ) : IsClopen {t : T.left | HasRankAt K t r} := isClopen_hasTypeAt hK

/-- The rank of a subtorus is at most the rank of the torus. -/
theorem HasRankAt.le_of_le {K K' : SubgroupSections G T} (hle : K ≤ K') {t : T.left} {r r' : ℕ} (h : HasRankAt K t r) (h' : HasRankAt K' t r') :
    r ≤ r' := by
  obtain ⟨k, _, q, c, φ, hc, hφ, e⟩ := h
  obtain ⟨k', _, q', c', φ', hc', hφ', e'⟩ := h'
  obtain ⟨l, _, p, d, d', hdd, -, -⟩ := exists_common_point c c' (closedPoint k) (closedPoint k') (hc.trans hc'.symm)
  obtain ⟨v, hv, -⟩ := exists_surjective_of_le (hφ.res d) (hφ'.res d') (by
    rw [← res_imageSections, ← res_imageSections, ← e, ← e', ← SubgroupSections.res_comp, ← SubgroupSections.res_comp, ← hdd]
    exact res_mono hle _)
  exact le_of_surjective_torusChar hv

/-- If `K ≤ K'` are tori of the same rank at every point, they are equal. -/
theorem eq_of_le_of_hasRankAt {K K' : SubgroupSections G T} (hK : IsMultSubgroup K) (hK' : IsMultSubgroup K') (hle : K ≤ K')
    (h : ∀ t : T.left, ∃ r : ℕ, HasRankAt K t r ∧ HasRankAt K' t r) : K = K' :=
  eq_of_le_of_hasTypeAt hK hK' hle fun t ↦ by
    obtain ⟨r, hr, hr'⟩ := h t
    exact ⟨TorusChar.{u} r, inferInstance, inferInstance, hr, hr'⟩

end Rank

section Bound

variable {k : Type u} [Field k] {r : ℕ}

/-- The character `m ↦ 1 + (m · a) ε` of `ℤ ^ r` with values in the dual numbers. -/
noncomputable def tangentChar (a : ULift.{u} (Fin r) → k) : TorusChar.{u} r →* DualNumber k where
  toFun m := 1 + TrivSqZeroExt.inr (∑ i, ((Multiplicative.toAdd m) i : k) * a i)
  map_one' := by
    have h : (∑ i, ((Multiplicative.toAdd (1 : TorusChar.{u} r)) i : k) * a i) = 0 := Finset.sum_eq_zero fun i _ ↦ by
      rw [toAdd_one, Pi.zero_apply, Int.cast_zero, zero_mul]
    rw [h, TrivSqZeroExt.inr_zero, add_zero]
  map_mul' m n := by
    have h : (∑ i, ((Multiplicative.toAdd (m * n)) i : k) * a i) =
        (∑ i, ((Multiplicative.toAdd m) i : k) * a i) + ∑ i, ((Multiplicative.toAdd n) i : k) * a i := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [toAdd_mul, Pi.add_apply, Int.cast_add, add_mul]
    rw [h]
    refine TrivSqZeroExt.ext ?_ ?_
    · simp
    · simp [add_comm]

/-- The map `k[ℤ ^ r] → k[ε]` defined by a tangent vector at the unit element. -/
noncomputable def tangentMap (a : ULift.{u} (Fin r) → k) : MonoidAlgebra k (TorusChar.{u} r) →ₐ[k] DualNumber k :=
  evalChar (Algebra.ofId k (DualNumber k)) (tangentChar a)

lemma tangentMap_single (a : ULift.{u} (Fin r) → k) (m : TorusChar.{u} r) (x : k) : tangentMap a (MonoidAlgebra.single m x) =
    algebraMap k (DualNumber k) x * (1 + TrivSqZeroExt.inr (∑ i, ((Multiplicative.toAdd m) i : k) * a i)) := evalChar_single _ _ _ _

/-- The first component of `tangentMap a x` does not depend on `a`. -/
lemma fst_tangentMap (a b : ULift.{u} (Fin r) → k) (x : MonoidAlgebra k (TorusChar.{u} r)) :
    (tangentMap a x).fst = (tangentMap b x).fst := by
  induction x using MonoidAlgebra.induction_linear with
  | zero => rw [map_zero, map_zero]
  | add x y hx hy => rw [map_add, map_add, TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_add, hx, hy]
  | single m x =>
    rw [tangentMap_single, tangentMap_single]
    simp

/-- The second component of `tangentMap a x` is linear in `a`. -/
noncomputable def tangentCoef (x : MonoidAlgebra k (TorusChar.{u} r)) : (ULift.{u} (Fin r) → k) →ₗ[k] k where
  toFun a := (tangentMap a x).snd
  map_add' a b := by
    induction x using MonoidAlgebra.induction_linear with
    | zero => simp
    | add x y hx hy =>
      rw [map_add, map_add, map_add, TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_add, hx, hy]
      ring
    | single m x =>
      rw [tangentMap_single, tangentMap_single, tangentMap_single]
      simp [Finset.sum_add_distrib, mul_add, TrivSqZeroExt.algebraMap_eq_inl]
      ring
  map_smul' c a := by
    induction x using MonoidAlgebra.induction_linear with
    | zero => simp
    | add x y hx hy =>
      rw [map_add, map_add, TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_add, hx, hy, smul_add]
    | single m x =>
      rw [tangentMap_single, tangentMap_single]
      simp only [TrivSqZeroExt.algebraMap_eq_inl, TrivSqZeroExt.snd_mul, TrivSqZeroExt.fst_inl, TrivSqZeroExt.snd_inl, TrivSqZeroExt.snd_add,
        TrivSqZeroExt.snd_one, TrivSqZeroExt.snd_inr, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, zero_add]
      have h : ∑ i, ((Multiplicative.toAdd m) i : k) * (c * a i) = c * ∑ i, ((Multiplicative.toAdd m) i : k) * a i := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ ↦ by ring
      rw [h]
      simp
      ring

lemma tangentCoef_apply (x : MonoidAlgebra k (TorusChar.{u} r)) (a : ULift.{u} (Fin r) → k) : tangentCoef x a = (tangentMap a x).snd := rfl

/-- The tangent vector is determined by the map. -/
lemma tangentMap_injective : Function.Injective (tangentMap (k := k) (r := r)) := fun a b hab ↦ funext fun i ↦ by
  classical
  have h1 := congrArg (fun f : MonoidAlgebra k (TorusChar.{u} r) →ₐ[k] DualNumber k ↦
    (f (MonoidAlgebra.single (Multiplicative.ofAdd (Pi.single i 1)) 1)).snd) hab
  rw [tangentMap_single, tangentMap_single] at h1
  have h2 (c : ULift.{u} (Fin r) → k) :
      ∑ j, ((Multiplicative.toAdd (Multiplicative.ofAdd (Pi.single i 1 : ULift.{u} (Fin r) → ℤ))) j : k) * c j = c i := by
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hj
      rw [toAdd_ofAdd, Pi.single_eq_of_ne hj, Int.cast_zero, zero_mul]
    · exact fun h ↦ absurd (Finset.mem_univ i) h
  rw [h2, h2] at h1
  simpa using h1

/-- Let `C` be an algebra generated by `d` elements over a field `k`. If a map `ψ : C → k[ℤ ^ r]` is such that a map `k[ℤ ^ r] → k[ε]` is determined
by its composite with `ψ`, then `r ≤ d`. -/
lemma le_of_generators {C : Type u} [CommRing C] [Algebra k C] (s : Finset C) (hs : Algebra.adjoin k (s : Set C) = ⊤)
    (ψ : C →ₐ[k] MonoidAlgebra k (TorusChar.{u} r))
    (hψ : ∀ f g : MonoidAlgebra k (TorusChar.{u} r) →ₐ[k] DualNumber k, f.comp ψ = g.comp ψ → f = g) : r ≤ s.card := by
  let L : (ULift.{u} (Fin r) → k) →ₗ[k] (s → k) := LinearMap.pi fun c ↦ tangentCoef (ψ c)
  have hL : Function.Injective L := fun a b hab ↦ tangentMap_injective (hψ _ _ (AlgHom.ext_of_adjoin_eq_top hs fun c hc ↦ ?_))
  · have h1 := LinearMap.finrank_le_finrank_of_injective hL
    rwa [Module.finrank_fintype_fun_eq_card, Module.finrank_fintype_fun_eq_card, Fintype.card_ulift, Fintype.card_fin, Fintype.card_coe] at h1
  · refine TrivSqZeroExt.ext (fst_tangentMap a b (ψ c)) ?_
    exact congrFun hab ⟨c, hc⟩

/-- The ranks of the subtori of an affine algebraic group over a field are bounded. -/
theorem exists_rank_bound_of_field [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom] (q : Spec (.of k) ⟶ S) : ∃ d : ℕ, ∀ (r : ℕ)
    (φ : HomSections (Grp.mk (diagonalizableGroup S (TorusChar.{u} r))) G (Over.mk q)), IsMonoSections φ → r ≤ d := by
  let G' := (GroupScheme.baseChange q).obj G
  have i1 : IsAffineHom G'.X.hom := MorphismProperty.pullback_snd (P := @IsAffineHom) G.X.hom q inferInstance
  have i2 : LocallyOfFiniteType G'.X.hom := inferInstanceAs (LocallyOfFiniteType (pullback.snd G.X.hom q))
  obtain ⟨C, _, _, ⟨eG⟩⟩ := exists_specGrp_iso (R := CommRingCat.of k) G'
  have hft : Algebra.FiniteType k C := by
    have hiso : IsIso eG.inv.hom.hom.left := by
      have : IsIso eG.inv.hom.hom := inferInstanceAs (IsIso ((Grp.forget _).mapIso eG).inv)
      exact inferInstanceAs (IsIso ((Over.forget _).map eG.inv.hom.hom))
    have h1 : LocallyOfFiniteType (Spec.map (CommRingCat.ofHom (algebraMap k C))) := by
      have h2 : eG.inv.hom.hom.left ≫ G'.X.hom = (specGrp k C).X.hom := Over.w _
      have : LocallyOfFiniteType (specGrp k C).X.hom := by
        rw [← h2]
        infer_instance
      exact this
    rw [HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)] at h1
    exact (RingHom.finiteType_algebraMap (A := k) (B := C)).mp h1
  obtain ⟨s, hs⟩ := hft.out
  refine ⟨s.card, fun r φ hφ ↦ ?_⟩
  -- the monomorphism as a homomorphism of groups over the field
  let D := (GroupScheme.baseChange q).obj (Grp.mk (diagonalizableGroup S (TorusChar.{u} r)))
  let i : specGrp k (MonoidAlgebra k (TorusChar.{u} r)) ≅ D :=
    (diagonalizableGroupSpecIso k).symm ≪≫ (baseChangeDiagonalizableGroupIso q).symm
  let w : specGrp k (MonoidAlgebra k (TorusChar.{u} r)) ⟶ specGrp k C := i.hom ≫ homOfSectionsOver φ ≫ eG.hom
  have m1 : Mono i.hom.hom.hom := inferInstanceAs (Mono ((Grp.forget _).mapIso i).hom)
  have m2 : Mono (homOfSectionsOver φ).hom.hom := mono_homOfSectionsOver hφ
  have m3 : Mono eG.hom.hom.hom := inferInstanceAs (Mono ((Grp.forget _).mapIso eG).hom)
  have m4 : Mono w.hom.hom := inferInstanceAs (Mono (i.hom.hom.hom ≫ (homOfSectionsOver φ).hom.hom ≫ eG.hom.hom.hom))
  let χ : DiagHom (TorusChar.{u} r) C (ExposeXI.specOver k k) := constSections w (ExposeXI.specOver k k)
  have hχ : IsMonoSections χ := fun _ _ _ _ hxy ↦ (cancel_mono w.hom.hom).mp hxy
  refine le_of_generators s hs (coefHom χ) fun f g hfg ↦ ?_
  have hc : f.comp (constAlg k (TorusChar.{u} r) k) = g.comp (constAlg k (TorusChar.{u} r) k) := AlgHom.ext fun x ↦ by
    have h1 : constAlg k (TorusChar.{u} r) k x = algebraMap k _ x := rfl
    rw [AlgHom.comp_apply, AlgHom.comp_apply, h1, AlgHom.commutes, AlgHom.commutes]
  refine algHom_ext_const_univ hc (specPt_injective (hχ (specHom (f.comp (constAlg k (TorusChar.{u} r) k))) ?_))
  refine (app_specHom_specPt χ f).trans ?_
  rw [hfg, hc]
  exact (app_specHom_specPt χ g).symm

end Bound

end SGA.SGA3.ExposeXII
