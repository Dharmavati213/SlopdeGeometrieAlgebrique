/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import Mathlib.Algebra.Category.Grp.Zero
import Mathlib.Algebra.Homology.ShortComplex.Ab
import SGA.Foundations.GroupScheme.GroupFunctorCohomologyVanishing

/-!
# Cocycles and classes in the cohomology of group functors

Let `M` be a `G`-`O`-module. A cochain of degree `n` is a family of maps `G(T)ⁿ → M(T)`, compatible with restriction.

* `GModule.globalD`: the differential of cochains.
* `GModule.cocycles n`: the cochains of degree `n` with differential zero.
* `GModule.toCohomology n`: the class in `Hⁿ⁺¹(G, M)` of a cocycle of degree `n + 1`. Every class comes from a cocycle
  (`toCohomology_surjective`), and the class is zero if and only if the cocycle is a coboundary
  (`toCohomology_eq_zero_iff`).
* `GroupCochain.d_one_apply`, `d_two_apply`, `d_three_apply`: the differential in low degrees.

## References

* SGA 3, Exposé I, 5.1.
-/

universe t w v u

open CategoryTheory Opposite Limits

namespace GroupCochain

variable {Γ : Type*} [Monoid Γ] {A : Type*} [AddCommGroup A] [DistribMulAction Γ A]

lemma d_one_apply (f : (Fin 1 → Γ) → A) (x y : Γ) : d 1 f ![x, y] = x • f ![y] - f ![x * y] + f ![x] := by
  have h₀ : Fin.contractNth (0 : Fin 2) (· * ·) ![x, y] = ![x * y] := by
    ext i; fin_cases i; rfl
  have h₁ : Fin.contractNth (1 : Fin 2) (· * ·) ![x, y] = ![x] := by
    ext i; fin_cases i; rfl
  have h₂ : Fin.tail ![x, y] = ![y] := rfl
  rw [d_apply, contractSum, Fin.sum_univ_two, h₀, h₁, h₂]
  simp
  abel

lemma d_two_apply (f : (Fin 2 → Γ) → A) (x y z : Γ) :
    d 2 f ![x, y, z] = x • f ![y, z] - f ![x * y, z] + f ![x, y * z] - f ![x, y] := by
  have h₀ : Fin.contractNth (0 : Fin 3) (· * ·) ![x, y, z] = ![x * y, z] := by
    ext i; fin_cases i <;> rfl
  have h₁ : Fin.contractNth (1 : Fin 3) (· * ·) ![x, y, z] = ![x, y * z] := by
    ext i; fin_cases i <;> rfl
  have h₂ : Fin.contractNth (2 : Fin 3) (· * ·) ![x, y, z] = ![x, y] := by
    ext i; fin_cases i <;> rfl
  have h₃ : Fin.tail ![x, y, z] = ![y, z] := rfl
  rw [d_apply, contractSum, Fin.sum_univ_three, h₀, h₁, h₂, h₃]
  simp [pow_succ]
  abel

lemma d_three_apply (f : (Fin 3 → Γ) → A) (x y z w : Γ) :
    d 3 f ![x, y, z, w] = x • f ![y, z, w] - f ![x * y, z, w] + f ![x, y * z, w] - f ![x, y, z * w] + f ![x, y, z] := by
  have h₀ : Fin.contractNth (0 : Fin 4) (· * ·) ![x, y, z, w] = ![x * y, z, w] := by
    ext i; fin_cases i <;> rfl
  have h₁ : Fin.contractNth (1 : Fin 4) (· * ·) ![x, y, z, w] = ![x, y * z, w] := by
    ext i; fin_cases i <;> rfl
  have h₂ : Fin.contractNth (2 : Fin 4) (· * ·) ![x, y, z, w] = ![x, y, z * w] := by
    ext i; fin_cases i <;> rfl
  have h₃ : Fin.contractNth (3 : Fin 4) (· * ·) ![x, y, z, w] = ![x, y, z] := by
    ext i; fin_cases i <;> rfl
  have h₄ : Fin.tail ![x, y, z, w] = ![y, z, w] := rfl
  rw [d_apply, contractSum, Fin.sum_univ_four, h₀, h₁, h₂, h₃, h₄]
  simp [pow_succ]
  abel

end GroupCochain

namespace CategoryTheory.GModule

variable {C : Type u} [Category.{v} C] {O : Cᵒᵖ ⥤ RingCat.{w}} {G : Cᵒᵖ ⥤ GrpCat.{w}} (M : GModule.{t} O G)

/-- The differential of cochains which are families of maps `G(T)ⁿ → M(T)` (SGA 3 I 5.1). -/
def globalD (n : ℕ) :
    globalMaps (groupPower G n) M.module →+ globalMaps (groupPower G (n + 1)) M.module where
  toFun φ := ⟨fun T ↦ GroupCochain.d n (φ.1 T), fun _ _ h g ↦
    GroupCochain.map_d_apply (G.map h).hom (M.module.restrictₛₗ h).toAddMonoidHom
      (M.restrict_smul h) (fun g ↦ φ.2 h g) g⟩
  map_zero' := Subtype.ext (funext fun _ ↦ map_zero (GroupCochain.d n))
  map_add' _ _ := Subtype.ext (funext fun _ ↦ map_add (GroupCochain.d n) _ _)

lemma globalD_apply {n : ℕ} (φ : globalMaps (groupPower G n) M.module) (T : Cᵒᵖ) :
    (M.globalD n φ).1 T = GroupCochain.d n (φ.1 T) := rfl

lemma globalD_globalD (n : ℕ) (φ : globalMaps (groupPower G n) M.module) : M.globalD (n + 1) (M.globalD n φ) = 0 :=
  Subtype.ext (funext fun T ↦ GroupCochain.d_d n (φ.1 T))

/-- The cocycles of degree `n`: the group `Zⁿ(G, M)`. -/
def cocycles (n : ℕ) : AddSubgroup (globalMaps (groupPower G n) M.module) := (M.globalD n).ker

lemma mem_cocycles {n : ℕ} {φ : globalMaps (groupPower G n) M.module} : φ ∈ M.cocycles n ↔ M.globalD n φ = 0 :=
  AddMonoidHom.mem_ker

/-- The coboundary of a cochain, as a cocycle. -/
def toCocycles (n : ℕ) : globalMaps (groupPower G n) M.module →+ M.cocycles (n + 1) :=
  (M.globalD n).codRestrict _ (M.globalD_globalD n)

lemma toCocycles_coe (n : ℕ) (φ : globalMaps (groupPower G n) M.module) :
    (M.toCocycles n φ).1 = M.globalD n φ := rfl

section Class

/-- The part of the complex of cochains which computes `Hⁿ⁺¹`. -/
noncomputable abbrev cochainsSc (n : ℕ) : ShortComplex AddCommGrpCat.{max u v w t} :=
  ((globalCochainsFunctor.{t} O G).obj M).sc' n (n + 1) (n + 2)

/-- The cochains of degree `n + 1`, as an object of the short complex which computes `Hⁿ⁺¹`. -/
def cochainsEquiv (n : ℕ) :
    (internalMaps (groupPower G n) M.module).globalSectionsSubgroup ≃+ globalMaps (groupPower G n) M.module :=
  globalMapsEquiv _ _

lemma cochainsSc_f (n : ℕ) : (M.cochainsSc n).f = (PresheafOfModules.globalSections C O).map (M.cochainsDHom n) :=
  congrArg (PresheafOfModules.globalSections C O).map (M.cochains_d n)

lemma cochainsSc_g (n : ℕ) :
    (M.cochainsSc n).g = (PresheafOfModules.globalSections C O).map (M.cochainsDHom (n + 1)) :=
  congrArg (PresheafOfModules.globalSections C O).map (M.cochains_d (n + 1))

lemma cochainsEquiv_f (n : ℕ) (s : (internalMaps (groupPower G n) M.module).globalSectionsSubgroup) :
    M.cochainsEquiv (n + 1) ((M.cochainsSc n).f.hom s) = M.globalD n (M.cochainsEquiv n s) :=
  congrArg (M.cochainsEquiv (n + 1)) congr(($(M.cochainsSc_f n)).hom s)

lemma cochainsEquiv_g (n : ℕ) (s : (internalMaps (groupPower G (n + 1)) M.module).globalSectionsSubgroup) :
    M.cochainsEquiv (n + 2) ((M.cochainsSc n).g.hom s) = M.globalD (n + 1) (M.cochainsEquiv (n + 1) s) :=
  congrArg (M.cochainsEquiv (n + 2)) congr(($(M.cochainsSc_g n)).hom s)

/-- The cocycles of degree `n + 1` are the cycles of the short complex. -/
noncomputable def cocyclesEquiv (n : ℕ) : M.cocycles (n + 1) ≃+ AddMonoidHom.ker (M.cochainsSc n).g.hom where
  toFun z := ⟨(M.cochainsEquiv (n + 1)).symm z.1, AddMonoidHom.mem_ker.mpr
    ((M.cochainsEquiv (n + 2)).injective (((M.cochainsEquiv_g n _).trans (congrArg (M.globalD (n + 1))
      ((M.cochainsEquiv (n + 1)).apply_symm_apply z.1))).trans
        ((M.mem_cocycles.mp z.2).trans (map_zero (M.cochainsEquiv (n + 2))).symm)))⟩
  invFun s := ⟨M.cochainsEquiv (n + 1) s.1, M.mem_cocycles.mpr ((M.cochainsEquiv_g n _).symm.trans
    ((congrArg _ (AddMonoidHom.mem_ker.mp s.2)).trans (map_zero (M.cochainsEquiv (n + 2)))))⟩
  left_inv z := Subtype.ext ((M.cochainsEquiv (n + 1)).apply_symm_apply z.1)
  right_inv s := Subtype.ext ((M.cochainsEquiv (n + 1)).symm_apply_apply s.1)
  map_add' z z' := Subtype.ext (map_add (M.cochainsEquiv (n + 1)).symm z.1 z'.1)

/-- The isomorphism of `Hⁿ⁺¹(G, M)` with cocycles modulo coboundaries. -/
noncomputable def cohomologyIso (n : ℕ) : (cohomology.{t} O G (n + 1)).obj M ≅
    AddCommGrpCat.of (AddMonoidHom.ker (M.cochainsSc n).g.hom ⧸ AddMonoidHom.range (M.cochainsSc n).abToCycles) :=
  ((globalCochainsFunctor.{t} O G).obj M).homologyIsoSc' n (n + 1) (n + 2) (by simp) (by simp) ≪≫
    (M.cochainsSc n).abHomologyIso

/-- The class in `Hⁿ⁺¹(G, M)` of a cocycle. -/
noncomputable def toCohomology (n : ℕ) : M.cocycles (n + 1) →+ (cohomology.{t} O G (n + 1)).obj M :=
  (M.cohomologyIso n).inv.hom.comp ((QuotientAddGroup.mk' _).comp (M.cocyclesEquiv n).toAddMonoidHom)

/-- Every class is the class of a cocycle. -/
lemma toCohomology_surjective (n : ℕ) : Function.Surjective (M.toCohomology n) := by
  intro c
  obtain ⟨s, hs⟩ := QuotientAddGroup.mk_surjective ((M.cohomologyIso n).hom.hom c)
  refine ⟨(M.cocyclesEquiv n).symm s, ?_⟩
  change (M.cohomologyIso n).inv.hom (QuotientAddGroup.mk (M.cocyclesEquiv n ((M.cocyclesEquiv n).symm s))) = c
  rw [AddEquiv.apply_symm_apply, hs]
  exact congr($((M.cohomologyIso n).hom_inv_id).hom c)

/-- The class of a cocycle is zero if and only if the cocycle is a coboundary. -/
lemma toCohomology_eq_zero_iff {n : ℕ} (z : M.cocycles (n + 1)) :
    M.toCohomology n z = 0 ↔ ∃ φ, M.globalD n φ = z.1 := by
  have h₁ : M.toCohomology n z = 0 ↔ (QuotientAddGroup.mk (M.cocyclesEquiv n z) :
      AddMonoidHom.ker (M.cochainsSc n).g.hom ⧸ AddMonoidHom.range (M.cochainsSc n).abToCycles) = 0 := by
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · have h' := congrArg (M.cohomologyIso n).hom.hom h
      rw [map_zero] at h'
      rw [← h']
      exact (congr($((M.cohomologyIso n).inv_hom_id).hom _)).symm
    · change (M.cohomologyIso n).inv.hom (QuotientAddGroup.mk (M.cocyclesEquiv n z)) = 0
      rw [h, map_zero]
  rw [h₁, QuotientAddGroup.eq_zero_iff]
  constructor
  · rintro ⟨s, hs⟩
    refine ⟨M.cochainsEquiv n s, (M.cochainsEquiv_f n s).symm.trans ?_⟩
    exact (congrArg (M.cochainsEquiv (n + 1)) (congrArg Subtype.val hs)).trans (AddEquiv.apply_symm_apply _ _)
  · rintro ⟨φ, hφ⟩
    refine ⟨(M.cochainsEquiv n).symm φ, Subtype.ext ((M.cochainsEquiv (n + 1)).injective ?_)⟩
    refine (M.cochainsEquiv_f n _).trans ?_
    refine (congrArg (M.globalD n) ((M.cochainsEquiv n).apply_symm_apply φ)).trans (hφ.trans ?_)
    exact ((M.cochainsEquiv (n + 1)).apply_symm_apply _).symm

/-- If `Hⁿ⁺¹(G, M) = 0`, every cocycle of degree `n + 1` is a coboundary. -/
lemma exists_globalD_eq {n : ℕ} (hM : IsZero ((cohomology.{t} O G (n + 1)).obj M)) (z : M.cocycles (n + 1)) :
    ∃ φ, M.globalD n φ = z.1 := by
  rw [← toCohomology_eq_zero_iff]
  have : Subsingleton ((cohomology.{t} O G (n + 1)).obj M) := AddCommGrpCat.subsingleton_of_isZero hM
  exact Subsingleton.elim _ _

/-- Two cocycles have the same class if and only if they differ by a coboundary. -/
lemma toCohomology_eq_iff {n : ℕ} (z z' : M.cocycles (n + 1)) :
    M.toCohomology n z = M.toCohomology n z' ↔ ∃ φ, z'.1 = z.1 + M.globalD n φ := by
  rw [eq_comm, ← sub_eq_zero, ← map_sub, toCohomology_eq_zero_iff]
  exact exists_congr fun φ ↦ ⟨fun h ↦ by rw [h]; exact (add_sub_cancel z.1 z'.1).symm,
    fun h ↦ (eq_sub_iff_add_eq'.mpr h.symm)⟩

end Class

end CategoryTheory.GModule
