/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.GroupScheme.GroupCohomologyComparison
import SGA.Foundations.GroupScheme.HomLifting


/-!
# Lifting homomorphisms of group functors: the set of all liftings

Continuation of `SGA.Foundations.GroupScheme.HomLifting`. Let `1 → M → E → Q` be an exact
sequence of group functors with `M` commutative, and `f : H ⟶ Q` a homomorphism. `HomLift` is the
set of the homomorphisms `H ⟶ E` which lift `f` (SGA's `E`).

* `homLiftEquivCocycles` (SGA 3 III 1.2.4 (ii)): if there is a lifting `g₀`, then `g ↦ d(g₀, g)` is
  a bijection of the liftings with `Z¹(H, M)`; its inverse is `z ↦ z · g₀`.
* `homLiftQuotEquivH1` (1.2.4 (ii)): modulo conjugation by the sections of `M`, the liftings are in
  bijection with `H¹(H, M)`.
* `conjugatesEquiv` (1.2.4 (iii)): the conjugates of one lifting by the sections of `M` are in
  bijection with `Γ(M) / H⁰(H, M)`, where `H⁰(H, M)` (`invariantSections`) is the group of the
  invariant global sections.
* `sectionsQuotEquiv`: a good comparison of modules (`GModuleComparison.IsGood`) gives
  `Γ(L) / H⁰(H', L) ≃ Γ(M) / H⁰(H, M)`, as in SGA 3 III 1.1.2.
-/

universe t t' w w' v v' u u'

open CategoryTheory Opposite Limits CategoryTheory.GModule

namespace CategoryTheory.HomLiftingData

variable {C : Type u} [Category.{v} C] {O : Cᵒᵖ ⥤ RingCat.{w}}
variable {H E Q : Cᵒᵖ ⥤ GrpCat.{w}} {M : GModule.{t} O H} {L : HomLiftingData H E Q M}

variable (L) in
/-- The set `E` of SGA: the morphisms of group functors `H → E` which lift `f`. -/
abbrev HomLift : Type _ := {g : H ⟶ E // g ≫ L.v = L.f}

namespace HomLift

/-- A lifting homomorphism, as a lift. -/
abbrev toMapLift (g : L.HomLift) : L.MapLift := MapLift.ofHom g.1 g.2

lemma isHom (g : L.HomLift) : g.toMapLift.IsHom := MapLift.isHom_ofHom g.1 g.2

lemma ext_toMapLift {g g' : L.HomLift} (h : g.toMapLift = g'.toMapLift) : g = g' := by
  refine Subtype.ext (NatTrans.ext (funext fun U ↦ ?_))
  ext x
  exact congrFun (congrFun (congrArg MapLift.toFun h) U) x

/-- A lift which is a homomorphism, as a lifting homomorphism. -/
def ofMapLift (s : L.MapLift) (hs : s.IsHom) : L.HomLift :=
  ⟨s.toHom hs, MapLift.toHom_comp s hs⟩

@[simp] lemma toMapLift_ofMapLift (s : L.MapLift) (hs : s.IsHom) :
    (ofMapLift s hs).toMapLift = s :=
  MapLift.ext rfl

end HomLift

open HomLift

/-- **SGA 3 III 1.2.4 (ii)** (and 2.1 (ii)): the homomorphisms which lift `f` form a principal
homogeneous set under `Z¹(H, M)`. Given one of them, `g₀`, the map `g ↦ d(g₀, g)` is a bijection
with the cocycles of degree `1`; its inverse is `z ↦ z · g₀`. -/
noncomputable def homLiftEquivCocycles (g₀ : L.HomLift) : L.HomLift ≃ M.cocycles 1 where
  toFun g := ⟨diff g₀.toMapLift g.toMapLift, diff_mem_cocycles g₀.isHom g.isHom⟩
  invFun z := ofMapLift (twist g₀.toMapLift z.1) ((isHom_twist_iff _ g₀.isHom _).mpr z.2)
  left_inv g := ext_toMapLift (by rw [toMapLift_ofMapLift, twist_diff])
  right_inv z := Subtype.ext (by simp only [toMapLift_ofMapLift]; exact diff_twist _ _)

lemma homLiftEquivCocycles_symm_toMapLift (g₀ : L.HomLift) (z : M.cocycles 1) :
    ((homLiftEquivCocycles g₀).symm z).toMapLift = twist g₀.toMapLift z.1 :=
  toMapLift_ofMapLift _ _

/-- Two lifting homomorphisms are conjugate by a global section of `M`, i.e. by a section of `E`
which is trivial in `Q`. -/
def IsConj (g g' : L.HomLift) : Prop := ∃ m, conjLift m g.toMapLift = g'.toMapLift

/-- **SGA 3 III 1.2.4 (ii)** (and 2.1 (ii)): modulo conjugation by the sections of `M`, the
homomorphisms which lift `f` form a principal homogeneous set under `H¹(H, M)`: given one of them,
`g₀`, the class of `d(g₀, g)` in `H¹(H, M)` is a bijection of the conjugacy classes with `H¹`. -/
noncomputable def homLiftQuotEquivH1 (g₀ : L.HomLift) :
    Quot (IsConj (L := L)) ≃ (GModule.cohomology.{t} O H 1).obj M :=
  Equiv.ofBijective
    (Quot.lift (fun g ↦ M.toCohomology 0 (homLiftEquivCocycles g₀ g)) fun g g' h ↦
      (toCohomology_diff_eq_iff g₀.isHom g.isHom g'.isHom).mpr h)
    ⟨fun q q' ↦ Quot.induction_on₂ q q' fun g g' h ↦
      Quot.sound ((toCohomology_diff_eq_iff g₀.isHom g.isHom g'.isHom).mp h),
     fun c ↦ by
      obtain ⟨s, hs, hc⟩ := exists_toCohomology_diff g₀.isHom c
      refine ⟨Quot.mk _ (ofMapLift s hs), ?_⟩
      refine Eq.trans ?_ hc
      change M.toCohomology 0 ⟨_, _⟩ = M.toCohomology 0 ⟨_, _⟩
      simp only [toMapLift_ofMapLift]⟩

variable (M) in
/-- `H⁰(H, M)`: the global sections of `M` which are invariant under `H`. -/
def invariantSections : AddSubgroup M.module.globalSectionsSubgroup where
  carrier := {m | ∀ (U : Cᵒᵖ) (h : H.obj U), h • m.1 U = m.1 U}
  zero_mem' U h := smul_zero h
  add_mem' {m m'} hm hm' U h := by
    change h • (m.1 U + m'.1 U) = m.1 U + m'.1 U
    rw [smul_add, hm U h, hm' U h]
  neg_mem' {m} hm U h := by
    change h • -m.1 U = -m.1 U
    rw [smul_neg, hm U h]

/-- Two global sections give the same conjugate of `s` if and only if their difference is in
`H⁰(H, M)`. -/
lemma conjLift_eq_conjLift_iff (m m' : M.module.globalSectionsSubgroup) (s : L.MapLift) :
    conjLift m s = conjLift m' s ↔ -m + m' ∈ invariantSections M := by
  rw [conj_eq_conj_iff, ← neg_mem_iff, neg_add_rev, neg_neg, neg_add_eq_sub]
  rfl

/-- The map `Γ(M) / H⁰(H, M) → {conjugates of s}`. -/
noncomputable def conjugatesMap (s : L.MapLift) :
    M.module.globalSectionsSubgroup ⧸ invariantSections M →
      Set.range fun m : M.module.globalSectionsSubgroup ↦ conjLift m s :=
  fun q ↦ ⟨Quotient.liftOn' q (fun m ↦ conjLift m s) fun m m' h ↦
      (conjLift_eq_conjLift_iff m m' s).mpr (QuotientAddGroup.leftRel_apply.mp h),
    by
      induction q using QuotientAddGroup.induction_on with
      | H m => exact ⟨m, rfl⟩⟩

/-- **SGA 3 III 1.2.4 (iii)** (and 2.1 (iii)): the conjugates of a lift `s` by the global sections
of `M` are in bijection with `Γ(M) / H⁰(H, M)`, by `m ↦ m · s · m⁻¹`. -/
noncomputable def conjugatesEquiv (s : L.MapLift) :
    M.module.globalSectionsSubgroup ⧸ invariantSections M ≃
      Set.range fun m : M.module.globalSectionsSubgroup ↦ conjLift m s :=
  Equiv.ofBijective (conjugatesMap s)
    ⟨fun q q' h ↦ by
      induction q using QuotientAddGroup.induction_on with
      | H m =>
        induction q' using QuotientAddGroup.induction_on with
        | H m' =>
          exact QuotientAddGroup.eq.mpr
            ((conjLift_eq_conjLift_iff m m' s).mp (congrArg Subtype.val h)),
     fun ⟨_, m, hm⟩ ↦ ⟨QuotientAddGroup.mk m, Subtype.ext hm⟩⟩

lemma conjugatesEquiv_mk (s : L.MapLift) (m : M.module.globalSectionsSubgroup) :
    (conjugatesEquiv s (QuotientAddGroup.mk m) : L.MapLift) = conjLift m s := rfl

section Comparison

/-- A global section of `M`, as a cochain of degree `0`: this is a bijection. -/
def zeroCochainEquiv : M.module.globalSectionsSubgroup ≃+ globalMaps (groupPower H 0) M.module where
  toFun := zeroCochain
  invFun c := ⟨fun U ↦ c.1 U default, fun _ V φ ↦
    (c.2 φ default).trans (congrArg (c.1 V) (Subsingleton.elim _ _))⟩
  left_inv _ := rfl
  right_inv c := Subtype.ext (funext fun U ↦ funext fun _ ↦
    congrArg (c.1 U) (Subsingleton.elim _ _))
  map_add' _ _ := rfl

/-- `H⁰(H, M)` is the group of the cocycles of degree `0`. -/
lemma mem_invariantSections_iff (m : M.module.globalSectionsSubgroup) :
    m ∈ invariantSections M ↔ zeroCochain m ∈ M.cocycles 0 := by
  rw [M.mem_cocycles]
  constructor
  · intro h
    refine Subtype.ext (funext fun U ↦ funext fun g ↦ ?_)
    refine (GroupCochain.d_zero_apply _ _).trans ?_
    exact sub_eq_zero.mpr (h U (g 0))
  · intro h U x
    have h' : GroupCochain.d 0 ((zeroCochain (H := H) m).1 U) ![x] = 0 :=
      congrArg (fun c ↦ c.1 U ![x]) h
    rw [GroupCochain.d_zero_apply] at h'
    exact sub_eq_zero.mp h'

lemma map_invariantSections :
    (invariantSections M).map (zeroCochainEquiv (M := M)).toAddMonoidHom = M.cocycles 0 := by
  ext c
  obtain ⟨m, rfl⟩ := (zeroCochainEquiv (M := M)).surjective c
  rw [AddSubgroup.mem_map_equiv, AddEquiv.symm_apply_apply]
  exact mem_invariantSections_iff m

variable (M) in
/-- `Γ(M) / H⁰(H, M) ≃ C⁰ / Z⁰`. -/
noncomputable def sectionsQuotEquivCochains :
    M.module.globalSectionsSubgroup ⧸ invariantSections M ≃+
      globalMaps (groupPower H 0) M.module ⧸ M.cocycles 0 :=
  QuotientAddGroup.congr _ _ zeroCochainEquiv map_invariantSections

variable {C' : Type u'} [Category.{v'} C'] {O' : C'ᵒᵖ ⥤ RingCat.{w'}} {H' : C'ᵒᵖ ⥤ GrpCat.{w'}}
  {N : GModule.{t'} O' H'} {Φ : GModuleComparison M N}

lemma map_cocycles_zero (hΦ : Φ.IsGood) :
    (N.cocycles 0).map (GModuleComparison.equiv hΦ 0).toAddMonoidHom = M.cocycles 0 := by
  ext c
  obtain ⟨ψ, rfl⟩ := (GModuleComparison.equiv hΦ 0).surjective c
  rw [AddSubgroup.mem_map_equiv, AddEquiv.symm_apply_apply, GModuleComparison.equiv_apply,
    GModuleComparison.map_mem_cocycles_iff hΦ]

/-- A good comparison of modules gives `Γ(N) / H⁰(H', N) ≃ Γ(M) / H⁰(H, M)`. -/
noncomputable def sectionsQuotEquiv (hΦ : Φ.IsGood) :
    N.module.globalSectionsSubgroup ⧸ invariantSections N ≃+
      M.module.globalSectionsSubgroup ⧸ invariantSections M :=
  (sectionsQuotEquivCochains N).trans
    ((QuotientAddGroup.congr _ _ (GModuleComparison.equiv hΦ 0) (map_cocycles_zero hΦ)).trans
      (sectionsQuotEquivCochains M).symm)

end Comparison

end CategoryTheory.HomLiftingData
