/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeXI.ConstantGroupTorsors
import SGA.SGA1.ExposeXI.ArtinSchreierWitt
import SGA.Foundations.GroupScheme.LocallyConstantUnits

/-!
# SGA 1, XI.6.11: cyclic coverings of degree `pⁿ`

Let `S` be a nonempty scheme of characteristic `p`. The sheaf `(ℤ/pⁿ)_S` of Witt vectors fixed by
the Frobenius (`ZpnS`) is the sheaf of locally constant maps to `ℤ/pⁿ` (`locallyConstantIsoZpnS`).
So for connected `S`, `H¹(S, (ℤ/pⁿ)_S)` is the set of continuous homomorphisms `π₁(S, s̄) → ℤ/pⁿ`
(`h1ZpnSEquivContinuousMonoidHom`).
-/

universe u

open CategoryTheory Opposite Limits AlgebraicGeometry TopologicalSpace

namespace SGA.SGA1.ExposeXI

open ArtinSchreierWitt

variable (S : Scheme.{u}) (p : ℕ) [hp : Fact p.Prime] (n : ℕ) (hS : (p : Γ(S, ⊤)) = 0)

section Sections

variable [Nonempty S]

include hS in
lemma charP_sections : CharP Γ(S, ⊤) p := by
  have : Nonempty (⊤ : S.Opens) := ⟨⟨Classical.arbitrary S, trivial⟩⟩
  exact (CharP.charP_iff_prime_eq_zero hp.out).2 hS

/-- The Witt vector over `Γ(S, 𝒪_S)` given by an element of `ℤ/pⁿ`. -/
noncomputable def constWitt : ZMod (p ^ n) →+* TruncatedWittVector p n Γ(S, ⊤) :=
  letI := charP_sections S p hS
  zmodPowHom n Γ(S, ⊤)

variable {S p n}

/-- Over a nonzero ring, different elements of `ℤ/pⁿ` give different Witt vectors. -/
lemma wittMap_constWitt_injective {R : Type*} [CommRing R] [Nontrivial R] (φ : Γ(S, ⊤) →+* R) :
    Function.Injective fun m ↦ wittMap φ (constWitt S p n hS m) := by
  have : CharP R p := (CharP.charP_iff_prime_eq_zero hp.out).2
    (by rw [← map_natCast φ, hS, map_zero])
  have h : (wittMap φ).comp (constWitt S p n hS) = zmodPowHom n R := Subsingleton.elim _ _
  intro a b hab
  refine zmodPowHom_injective n R ?_
  rw [← h]
  exact hab

/-- A Witt vector over a domain fixed by the Frobenius comes from `ℤ/pⁿ`. -/
lemma exists_wittMap_constWitt {R : Type*} [CommRing R] [IsDomain R] (φ : Γ(S, ⊤) →+* R)
    (x : TruncatedWittVector p n R) (hx : ∀ i, x.coeff i ^ p = x.coeff i) :
    ∃ m, wittMap φ (constWitt S p n hS m) = x := by
  have : CharP R p := (CharP.charP_iff_prime_eq_zero hp.out).2
    (by rw [← map_natCast φ, hS, map_zero])
  have h : (wittMap φ).comp (constWitt S p n hS) = zmodPowHom n R := Subsingleton.elim _ _
  obtain ⟨m, rfl⟩ := (wittFrob_eq_self_iff_mem_range n R x).mp ((wittFrob_eq_self_iff _ x).mpr hx)
  exact ⟨m, congrArg (fun g ↦ g m) h⟩

lemma coeff_constWitt_pow (m : ZMod (p ^ n)) (i : Fin n) :
    (constWitt S p n hS m).coeff i ^ p = (constWitt S p n hS m).coeff i := by
  have := charP_sections S p hS
  change (zmodPowHom n Γ(S, ⊤) m).coeff i ^ p = (zmodPowHom n Γ(S, ⊤) m).coeff i
  rw [coeff_zmodPowHom, ← map_pow, ZMod.pow_card]

variable (T : Over S)

/-- The ring homomorphism `Γ(S, 𝒪_S) → Γ(V, 𝒪_T)` for an open subset `V` of an `S`-scheme `T`. -/
noncomputable def toSections (V : T.left.Opens) : Γ(S, ⊤) →+* Γ(T.left, V) :=
  (Scheme.res V).comp T.hom.appTop.hom

omit [Nonempty S] in
/-- Two Witt vectors which agree near every point are equal. -/
lemma witt_ext {a b : TruncatedWittVector p n Γ(T.left, ⊤)}
    (h : ∀ x : T.left, ∃ V : T.left.Opens, x ∈ V ∧
      wittMap (Scheme.res V) a = wittMap (Scheme.res V) b) : a = b := by
  ext i
  refine Scheme.res_ext fun x ↦ ?_
  obtain ⟨V, hx, hV⟩ := h x
  refine ⟨V, hx, ?_⟩
  rw [← coeff_wittMap, hV, coeff_wittMap]

/-- The open subset where a locally constant map has a given value. -/
def levelSet {M : Type} {T : Scheme.{u}} (f : LocallyConstant T M) (m : M) : T.Opens :=
  ⟨f ⁻¹' {m}, f.isLocallyConstant _⟩

/-- The Witt vector over `Γ(T, 𝒪_T)` given by a locally constant map from `T` to `ℤ/pⁿ`. -/
noncomputable def evalWitt (f : LocallyConstant T.left (Multiplicative (ZMod (p ^ n)))) :
    TruncatedWittVector p n Γ(T.left, ⊤) :=
  TruncatedWittVector.mk p fun i ↦ Scheme.evalSection (f.map ULift.up.{u}) fun m ↦
    T.hom.appTop.hom ((constWitt S p n hS (Multiplicative.toAdd m.down)).coeff i)

lemma res_evalWitt (f : LocallyConstant T.left (Multiplicative (ZMod (p ^ n))))
    {m : Multiplicative (ZMod (p ^ n))} {V : T.left.Opens} (hV : V ≤ levelSet f m) :
    wittMap (Scheme.res V) (evalWitt hS T f) =
      wittMap (toSections T V) (constWitt S p n hS (Multiplicative.toAdd m)) := by
  have hV' : V ≤ Scheme.level (f.map ULift.up.{u}) (ULift.up m) := fun x hx ↦
    congrArg ULift.up (hV hx)
  ext i
  rw [coeff_wittMap, coeff_wittMap, evalWitt, TruncatedWittVector.coeff_mk,
    Scheme.res_evalSection (f.map ULift.up.{u}) _ hV']
  rfl

omit [Nonempty S] in
/-- Agreement of Witt vectors passes to smaller open subsets. -/
lemma wittMap_res_of_le {V V' : T.left.Opens} (h : V' ≤ V)
    {a b : TruncatedWittVector p n Γ(T.left, ⊤)}
    (hab : wittMap (Scheme.res V) a = wittMap (Scheme.res V) b) :
    wittMap (Scheme.res V') a = wittMap (Scheme.res V') b := by
  ext i
  rw [coeff_wittMap, coeff_wittMap]
  refine Scheme.res_res_of_le h ?_
  rw [← coeff_wittMap, hab, coeff_wittMap]

omit [Nonempty S] in
lemma wittMap_toSections (V : T.left.Opens) (x : TruncatedWittVector p n Γ(S, ⊤)) :
    wittMap (toSections T V) x = wittMap (Scheme.res V) (wittMap T.hom.appTop.hom x) :=
  wittMap_comp _ _ _

/-- A Witt vector which is equal to `m` where `f = m` is `evalWitt f`. -/
lemma eq_evalWitt (f : LocallyConstant T.left (Multiplicative (ZMod (p ^ n))))
    (a : TruncatedWittVector p n Γ(T.left, ⊤))
    (h : ∀ x : T.left, ∃ V : T.left.Opens, x ∈ V ∧ wittMap (Scheme.res V) a =
      wittMap (toSections T V) (constWitt S p n hS (Multiplicative.toAdd (f x)))) :
    a = evalWitt hS T f := by
  refine witt_ext T fun x ↦ ?_
  obtain ⟨V, hx, hV⟩ := h x
  refine ⟨V ⊓ levelSet f (f x), ⟨hx, rfl⟩, ?_⟩
  rw [res_evalWitt hS T f inf_le_right, wittMap_toSections]
  refine wittMap_res_of_le T inf_le_left ?_
  rw [hV, wittMap_toSections]

/-- `evalWitt` as a homomorphism of groups. -/
noncomputable def evalWittHom : LocallyConstant T.left (Multiplicative (ZMod (p ^ n))) →*
    Multiplicative (TruncatedWittVector p n Γ(T.left, ⊤)) where
  toFun f := Multiplicative.ofAdd (evalWitt hS T f)
  map_one' := by
    refine congrArg Multiplicative.ofAdd (eq_evalWitt hS T 1 0 fun x ↦ ⟨⊤, trivial, ?_⟩).symm
    rw [map_zero]
    change _ = wittMap _ (constWitt S p n hS 0)
    rw [map_zero, map_zero]
  map_mul' f g := by
    rw [← ofAdd_add]
    refine congrArg Multiplicative.ofAdd (eq_evalWitt hS T (f * g) _ fun x ↦
      ⟨levelSet f (f x) ⊓ levelSet g (g x), ⟨rfl, rfl⟩, ?_⟩).symm
    rw [map_add, res_evalWitt hS T f inf_le_left, res_evalWitt hS T g inf_le_right,
      ← map_add, ← map_add]
    rfl

/-- The Witt vectors `evalWitt f` are fixed by the Frobenius. -/
lemma wittFrob_evalWitt (f : LocallyConstant T.left (Multiplicative (ZMod (p ^ n)))) :
    wittFrob (natCast_eq_zero_of_over S p hS T) (evalWitt hS T f) = evalWitt hS T f := by
  rw [wittFrob_eq_self_iff]
  intro i
  refine Scheme.res_ext fun x ↦ ⟨levelSet f (f x), rfl, ?_⟩
  rw [map_pow, ← coeff_wittMap, res_evalWitt hS T f le_rfl, coeff_wittMap, ← map_pow,
    coeff_constWitt_pow]

lemma evalWitt_injective : Function.Injective (evalWitt (p := p) (n := n) hS T) := by
  intro f g hfg
  ext x
  let V := levelSet f (f x) ⊓ levelSet g (g x)
  have hx : x ∈ V := ⟨rfl, rfl⟩
  have : Nonempty V := ⟨⟨x, hx⟩⟩
  have h₁ := res_evalWitt hS T f (V := V) inf_le_left
  have h₂ := res_evalWitt hS T g (V := V) inf_le_right
  rw [hfg, h₂] at h₁
  exact (Multiplicative.toAdd.injective (wittMap_constWitt_injective hS (toSections T V) h₁)).symm

/-- Every Witt vector over `Γ(T, 𝒪_T)` fixed by the Frobenius comes from a locally constant map. -/
lemma exists_evalWitt (a : TruncatedWittVector p n Γ(T.left, ⊤))
    (ha : ∀ i, a.coeff i ^ p = a.coeff i) : ∃ f, evalWitt hS T f = a := by
  -- the value at a point
  let ev (x : T.left) : Γ(T.left, ⊤) →+* T.left.residueField x :=
    (T.left.evaluation ⊤ x trivial).hom
  choose f hf using fun x ↦ exists_wittMap_constWitt (n := n) hS ((ev x).comp T.hom.appTop.hom)
    (wittMap (ev x) a) fun i ↦ by rw [coeff_wittMap, ← map_pow, ha i]
  -- the difference of the coefficients
  let d (m : ZMod (p ^ n)) (i : Fin n) : Γ(T.left, ⊤) :=
    a.coeff i - T.hom.appTop.hom ((constWitt S p n hS m).coeff i)
  have hd (m : ZMod (p ^ n)) (x : T.left) : f x = m ↔ ∀ i, x ∉ T.left.basicOpen (d m i) := by
    have h₁ : f x = m ↔ wittMap ((ev x).comp T.hom.appTop.hom) (constWitt S p n hS m) =
        wittMap (ev x) a := by
      rw [← hf x]
      exact ⟨fun h ↦ by rw [h], fun h ↦ (wittMap_constWitt_injective hS _ h).symm⟩
    rw [h₁, TruncatedWittVector.ext_iff]
    refine forall_congr' fun i ↦ ?_
    have h₂ : x ∉ T.left.basicOpen (d m i) ↔ ev x (d m i) = 0 := by
      rw [not_iff_comm]
      exact (T.left.evaluation_ne_zero_iff_mem_basicOpen (U := ⊤) x trivial (d m i))
    rw [h₂, coeff_wittMap, coeff_wittMap, map_sub, sub_eq_zero, eq_comm]
    rfl
  have hclosed (m : ZMod (p ^ n)) : IsClosed (f ⁻¹' {m}) := by
    have : f ⁻¹' {m} = ⋂ i, (T.left.basicOpen (d m i) : Set T.left)ᶜ := by
      ext x
      simpa using hd m x
    rw [this]
    exact isClosed_iInter fun i ↦ (T.left.basicOpen (d m i)).2.isClosed_compl
  have hopen (m : ZMod (p ^ n)) : IsOpen (f ⁻¹' {m}) := by
    have : (f ⁻¹' {m})ᶜ = ⋃ m' : {m' // m' ≠ m}, f ⁻¹' {m'.1} := by
      ext x
      simp
    rw [← isClosed_compl_iff, this]
    exact isClosed_iUnion_of_finite fun m' ↦ hclosed m'.1
  let F : LocallyConstant T.left (Multiplicative (ZMod (p ^ n))) :=
    ⟨fun x ↦ Multiplicative.ofAdd (f x), by
      rw [IsLocallyConstant.iff_isOpen_fiber]
      exact fun m ↦ hopen m.toAdd⟩
  refine ⟨F, (eq_evalWitt hS T F a fun x ↦ ⟨levelSet F (F x), rfl, ?_⟩).symm⟩
  let V := levelSet F (F x)
  have hV (y : T.left) (hy : y ∈ V) : f y = f x := Multiplicative.ofAdd.injective hy
  ext i
  rw [coeff_wittMap, coeff_wittMap]
  change Scheme.res V (a.coeff i) =
    Scheme.res V (T.hom.appTop.hom ((constWitt S p n hS (f x)).coeff i))
  rw [← sub_eq_zero, ← map_sub]
  change Scheme.res V (d (f x) i) = 0
  -- `e = d` satisfies `eᵖ = e` and is not invertible at any point of `V`
  set e : Γ(T.left, V) := Scheme.res V (d (f x) i) with he
  have hT := natCast_eq_zero_of_over S p hS T
  have hdp : d (f x) i ^ p = d (f x) i := by
    rw [← powHom_apply hT, map_sub, powHom_apply, powHom_apply, ha i, ← map_pow,
      coeff_constWitt_pow]
  have hep : e * (1 - e ^ (p - 1)) = 0 := by
    have : e ^ p = e := by rw [he, ← map_pow, hdp]
    rw [mul_sub, mul_one, ← pow_succ', Nat.sub_add_cancel hp.out.one_le, this, sub_self]
  have hu : IsUnit (1 - e ^ (p - 1)) := by
    refine T.left.toRingedSpace.isUnit_of_isUnit_germ V _ fun y hy ↦ ?_
    have hne : ¬ IsUnit (T.left.presheaf.germ V y hy e) := by
      have h₁ : y ∉ T.left.basicOpen (d (f x) i) := (hd (f x) y).mp (hV y hy) i
      rw [Scheme.mem_basicOpen (U := ⊤) _ _ y trivial] at h₁
      rwa [he, Scheme.res, T.left.presheaf.germ_res_apply]
    rw [map_sub, map_one, map_pow]
    refine (IsLocalRing.isUnit_or_isUnit_one_sub_self _).resolve_left fun h ↦ hne ?_
    exact (isUnit_pow_iff (Nat.sub_ne_zero_of_lt hp.out.one_lt)).mp h
  exact (hu.mul_left_eq_zero).mp hep

end Sections

section Iso

variable [Nonempty S]

variable {S p n} in
/-- The sections of `(ℤ/pⁿ)_S` given by locally constant maps. -/
noncomputable def evalZpnS (T : (Over S)ᵒᵖ) :
    LocallyConstant T.unop.left (Multiplicative (ZMod (p ^ n))) →* (ZpnS S p n hS).obj T :=
  let f : LocallyConstant T.unop.left (Multiplicative (ZMod (p ^ n))) →* (Wn S p n).obj T :=
    evalWittHom (p := p) (n := n) hS T.unop
  f.codRestrict _ fun g ↦ by
    rw [MonoidHom.mem_ker]
    exact (mem_ZpnS_iff S p n hS T _).mpr (wittFrob_evalWitt hS T.unop g)

variable {S p n} in
lemma evalZpnS_val (T : (Over S)ᵒᵖ)
    (f : LocallyConstant T.unop.left (Multiplicative (ZMod (p ^ n)))) :
    (evalZpnS hS T f).1 = Multiplicative.ofAdd (evalWitt hS T.unop f) := rfl

variable {S p n} in
lemma evalZpnS_bijective (T : (Over S)ᵒᵖ) :
    Function.Bijective (evalZpnS (p := p) (n := n) hS T) := by
  refine ⟨fun f g h ↦ ?_, fun a ↦ ?_⟩
  · have h' := congrArg (fun y : (ZpnS S p n hS).obj T ↦ y.1) h
    rw [evalZpnS_val, evalZpnS_val] at h'
    exact evalWitt_injective hS T.unop (Multiplicative.ofAdd.injective h')
  · obtain ⟨a, ha⟩ := a
    obtain ⟨f, hf⟩ := exists_evalWitt hS T.unop (Multiplicative.toAdd a)
      ((wittFrob_eq_self_iff _ _).mp ((mem_ZpnS_iff S p n hS T _).mp ha))
    exact ⟨f, Subtype.ext (congrArg Multiplicative.ofAdd hf)⟩

variable {S p n} in
/-- Pullback of the Witt vector given by a locally constant map. -/
lemma wittMap_evalWitt {T T' : Over S} (g : T' ⟶ T)
    (f : LocallyConstant T.left (Multiplicative (ZMod (p ^ n)))) :
    wittMap g.left.appTop.hom (evalWitt hS T f) =
      evalWitt hS T' (f.comap ⟨g.left, g.left.continuous⟩) := by
  refine eq_evalWitt hS T' _ _ fun x ↦ ⟨g.left ⁻¹ᵁ levelSet f (f (g.left x)), rfl, ?_⟩
  rw [wittMap_toSections]
  ext i
  rw [coeff_wittMap, coeff_wittMap, coeff_wittMap, coeff_wittMap]
  have h : Scheme.res (levelSet f (f (g.left x))) ((evalWitt hS T f).coeff i) =
      Scheme.res (levelSet f (f (g.left x))) (T.hom.appTop.hom
        ((constWitt S p n hS (Multiplicative.toAdd (f (g.left x)))).coeff i)) := by
    rw [← coeff_wittMap, res_evalWitt hS T f le_rfl, coeff_wittMap]
    rfl
  refine (Scheme.res_appTop g.left _ h).trans ?_
  have hw : T'.hom.appTop = T.hom.appTop ≫ g.left.appTop := by
    rw [← Scheme.Hom.comp_appTop, Over.w g]
  rw [hw]
  rfl

/-- XI.6.11: the sheaf `(ℤ/pⁿ)_S` of Witt vectors fixed by the Frobenius is the sheaf of locally
constant maps to `ℤ/pⁿ`. -/
noncomputable def locallyConstantIsoZpnS :
    locallyConstantMapsOver (Multiplicative (ZMod (p ^ n))) S ≅ ZpnS S p n hS :=
  NatIso.ofComponents (fun T ↦ (MulEquiv.ofBijective (evalZpnS hS T)
    (evalZpnS_bijective hS T)).toGrpIso) fun {T T'} g ↦ by
      ext f
      refine Subtype.ext ?_
      exact congrArg Multiplicative.ofAdd (wittMap_evalWitt hS g.unop f).symm

end Iso

section Cohomology

variable [ConnectedSpace S] {Ω : Type u} [Field Ω] [IsSepClosed Ω] (s : Spec (.of Ω) ⟶ S)

/-- XI.6.11, with XI.5 `(*)`: for a connected scheme `S` of characteristic `p` and a geometric point
`s̄`, `H¹(S, (ℤ/pⁿ)_S)` is the set of continuous homomorphisms `π₁(S, s̄) → ℤ/pⁿ`. Here
`(ℤ/pⁿ)_S` is the sheaf of Witt vectors of length `n` fixed by the Frobenius, and `ℤ/pⁿ` is any
discrete group `D` identified with `ℤ/pⁿ`. -/
noncomputable def h1ZpnSEquivContinuousMonoidHom {D : Type*} [Group D] [TopologicalSpace D]
    [DiscreteTopology D] (eD : Multiplicative (ZMod (p ^ n)) ≃* D) :
    CategoryTheory.H1 (fpqc S) (ZpnS S p n hS) ≃
      ContinuousMonoidHom (Aut (ExposeV.FEt.fiber Ω s)) D :=
  haveI : NeZero (p ^ n) := ⟨pow_ne_zero n hp.out.ne_zero⟩
  h1EquivContinuousMonoidHomOfConstant (Multiplicative (ZMod (p ^ n))) S s mul_comm
    (locallyConstantIsoZpnS S p n hS) (isSheaf_ZpnS S p n hS) eD

end Cohomology

end SGA.SGA1.ExposeXI
