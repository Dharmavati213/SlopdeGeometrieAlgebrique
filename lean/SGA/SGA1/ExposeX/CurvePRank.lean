/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.Cohomology.GenusStacks
import SGA.Foundations.Cohomology.ProperFiniteness
import SGA.SGA1.ExposeX.CurveGenus
import SGA.SGA1.ExposeXI.AdditiveExtensions
import SGA.SGA1.ExposeXI.ArtinSchreierCohomology
import SGA.SGA1.ExposeXI.ArtinSchreierWittCoverings
import SGA.SGA1.ExposeXI.FermatDegeneration

/-!
# SGA 1, X.2.8: coverings of degree `p` in characteristic `p`

Let `X` be a proper connected scheme over an algebraically closed field `k` of characteristic `p`, with `Γ(X, 𝒪) = k`, and let
`g = dim H¹(X, 𝒪_X)`.

* `natCard_fixed_le`: if `Φ` is an additive map on a vector space of dimension `g` with `Φ(c x) = cᵖ Φ(x)`, then `Φ x = x` has
  at most `pᵍ` solutions.
* `natCard_monoidHom_le_pow_genus`: if `X` is smooth, `π₁(X)` has at most `pᵍ` continuous homomorphisms to the group with `p`
  elements.
* `not_isProLSurfaceGroup_curve_of_charP` (X.2.8): if `X` is a smooth curve of genus `g ≥ 1`, its fundamental group is not a
  profinite surface group, so the last assertion of X.2.6 does not hold in characteristic `p`.
* `isEmpty_fundamentalGroup_equiv_curve` (X.2.5): two smooth proper curves of the same genus `g ≥ 1`, one in characteristic `p`
  and one over a field where `p ≠ 0`, have fundamental groups that are not isomorphic.
* `not_isProLSurfaceGroup_fermatCubic`, `isEmpty_fundamentalGroup_equiv_fermatCubic`: the same for the cubic
  `x³ + y³ + z³ = 0`, which has genus `1`.

SGA gives no proof of X.2.8; it points to elliptic curves, and for X.2.5 to the points of finite order of an abelian variety
(XI.2). The proof here uses Artin–Schreier theory (XI.6.8) instead: these homomorphisms are elements of `H¹(X, 𝒪_X)` fixed by
the Frobenius.
-/

universe u

open CategoryTheory Limits Opposite AlgebraicGeometry

namespace SGA.SGA1.ExposeX

open ExposeXI

section Algebra

/-- Let `Φ` be an additive map on a finite dimensional vector space with `Φ(c x) = cᵖ Φ(x)`. The equation `Φ x = x` has at most
`pᵍ` solutions, where `g` is the dimension. -/
theorem natCard_fixed_le {k V : Type*} [Field k] [AddCommGroup V] [Module k V] [FiniteDimensional k V] {p : ℕ} (hp : 1 < p)
    (Φ : V →+ V) (hΦ : ∀ (c : k) (x : V), Φ (c • x) = c ^ p • Φ x) :
    Finite {x : V // Φ x = x} ∧ Nat.card {x : V // Φ x = x} ≤ p ^ Module.finrank k V := by
  classical
  -- a basis of the span of the solutions, made of solutions
  obtain ⟨b, hbF, hspan, hli⟩ := exists_linearIndependent k {x : V | Φ x = x}
  have hbfin : Finite b := hli.finite
  let _ : Fintype b := Fintype.ofFinite b
  have hcard : Fintype.card b ≤ Module.finrank k V := hli.fintype_card_le_finrank
  -- the solutions of `cᵖ = c`
  let C := {c : k // c ^ p = c}
  have hC : Finite C ∧ Nat.card C ≤ p := by
    let P : Polynomial k := Polynomial.X ^ p - Polynomial.X
    have hP : P ≠ 0 := FiniteField.X_pow_card_sub_X_ne_zero k hp
    have hroot (c : C) : c.1 ∈ P.roots.toFinset := by
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hP]
      simp [P, c.2]
    have hinj : Function.Injective fun c : C ↦ (⟨c.1, hroot c⟩ : P.roots.toFinset) := fun c c' h ↦
      Subtype.ext (congrArg (fun z : P.roots.toFinset ↦ z.1) h)
    refine ⟨Finite.of_injective _ hinj, (Nat.card_le_card_of_injective _ hinj).trans ?_⟩
    rw [Nat.card_eq_fintype_card, Fintype.card_coe]
    refine (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' P).trans ?_)
    exact (FiniteField.X_pow_card_sub_X_natDegree_eq k hp).le
  obtain ⟨_, hCp⟩ := hC
  -- a solution is a combination of the basis with coefficients in `C`
  have key (x : {x : V // Φ x = x}) : ∃ c : b → C, ∑ i, (c i).1 • (i : V) = x.1 := by
    have hx : x.1 ∈ Submodule.span k b := hspan ▸ Submodule.subset_span x.2
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun k).1
      (show x.1 ∈ Submodule.span k (Set.range ((↑) : b → V)) by rwa [Subtype.range_coe])
    have hc' : ∑ i, c i ^ p • (i : V) = ∑ i, c i • (i : V) := by
      have h := congrArg Φ hc
      rw [map_sum, x.2, ← hc] at h
      refine Eq.trans (Finset.sum_congr rfl fun i _ ↦ ?_) h
      rw [hΦ, hbF i.2]
    have hcoef (i : b) : c i ^ p = c i := by
      have h := Fintype.linearIndependent_iff.1 hli (fun i ↦ c i ^ p - c i) (by
        simp only [sub_smul, Finset.sum_sub_distrib]
        rw [hc', sub_self])
      exact sub_eq_zero.1 (h i)
    exact ⟨fun i ↦ ⟨c i, hcoef i⟩, hc⟩
  choose c hc using key
  have hinj : Function.Injective c := fun x y h ↦ Subtype.ext (by rw [← hc x, ← hc y, h])
  refine ⟨Finite.of_injective c hinj, (Nat.card_le_card_of_injective c hinj).trans ?_⟩
  rw [Nat.card_fun, Nat.card_eq_fintype_card (α := b)]
  exact (Nat.pow_le_pow_left hCp _).trans (Nat.pow_le_pow_right (by omega) hcard)

end Algebra

section Frobenius

variable (S : Scheme.{u}) (p : ℕ) [hp : Fact p.Prime] (hS : (p : Γ(S, ⊤)) = 0)

omit hp in
include hS in
lemma natCast_eq_zero_of_open (U : S.Opens) : (p : Γ(S, U)) = 0 := by
  rw [← map_natCast (S.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op).hom, hS, map_zero]

/-- The Frobenius `a ↦ aᵖ` of the abelian sheaf `𝒪_S`. -/
noncomputable def frobAb : structureAbSheaf S ⟶ structureAbSheaf S where
  hom :=
    { app U := AddCommGrpCat.ofHom (show Γ(S, U.unop) →+ Γ(S, U.unop) from
        { toFun a := a ^ p
          map_zero' := zero_pow hp.out.ne_zero
          map_add' a b := ArtinSchreier.add_pow_of_natCast_eq_zero hp.out (natCast_eq_zero_of_open S p hS U.unop) a b })
      naturality U V f := by
        ext a
        exact (map_pow (S.presheaf.map f).hom _ p).symm }

/-- The Frobenius on the Zariski sheaf of sections of `𝔾_a`. -/
noncomputable def frobZariski : zariskiSheaf (Ga S) ⟶ zariskiSheaf (Ga S) :=
  Functor.whiskerLeft (opensToOver S).op (frobGa S p hS)

/-- The Frobenius on the abelian sheaf `𝒪_S`, written multiplicatively. -/
noncomputable def frobGrp : (structureAbSheaf S).toGrpPresheaf ⟶ (structureAbSheaf S).toGrpPresheaf :=
  Functor.whiskerRight (frobAb S p hS).hom (AddCommGrpCat.toCommGrp ⋙ forget₂ CommGrpCat GrpCat)

lemma zariskiGaIso_frob : frobZariski S p hS ≫ (zariskiGaIso S).hom = (zariskiGaIso S).hom ≫ frobGrp S p hS := by
  ext U x
  exact map_pow U.unop.topIso.hom.hom (show Γ(U.unop.toScheme, ⊤) from Multiplicative.toAdd x) p

/-- The identification of `H¹(S, 𝔾_a)` with `H¹(S, 𝒪_S)` is compatible with the Frobenius. -/
theorem h1GaEquivH_frob (c : H1 (fpqc S) (Ga S)) :
    h1GaEquivH S (H1.map (frobGa S p hS) (isSheaf_Ga S) c) = Sheaf.H.map (frobAb S p hS) 1 (h1GaEquivH S c) := by
  obtain ⟨Q, rfl⟩ := H1.mk_surjective c
  let Q' : Torsor (fpqc S) (Ga S) := Q.changeGroup (frobGa S p hS) (isSheaf_Ga S)
  let a : Torsor.HomOver (frobGa S p hS) Q Q' := Torsor.toChangeGroup (frobGa S p hS) (isSheaf_Ga S) Q
  -- step 1: the restriction to the Zariski site
  have h₁ : h1GaEquivZariski Q'.class =
      H1.map (frobZariski S p hS) isSheaf_zariskiSheaf_Ga (h1GaEquivZariski Q.class) := by
    rw [h1GaEquivZariski_class, h1GaEquivZariski_class, eq_comm]
    refine (H1.map_class_eq_class_iff _ _ _ _).2 ⟨{ hom := Functor.whiskerLeft (opensToOver S).op a.hom, map_smul := ?_ }⟩
    intro U g x
    exact a.map_smul _ g x
  -- step 2: the abelian sheaf
  have h₂ (d : H1 (Opens.grothendieckTopology S) (zariskiSheaf (Ga S))) :
      zariskiH1GaEquiv S (H1.map (frobZariski S p hS) isSheaf_zariskiSheaf_Ga d) =
        H1.map (frobGrp S p hS) (structureAbSheaf S).isSheaf_toGrpPresheaf (zariskiH1GaEquiv S d) := by
    change H1.map _ _ (H1.map _ _ d) = H1.map _ _ (H1.map _ _ d)
    rw [H1.map_map, H1.map_map, zariskiGaIso_frob]
  -- step 3: torsors and cohomology
  have h₃ (d : H1 (Opens.grothendieckTopology S) (structureAbSheaf S).toGrpPresheaf) :
      (structureAbSheaf S).h1EquivH (H1.map (frobGrp S p hS) (structureAbSheaf S).isSheaf_toGrpPresheaf d) =
        Sheaf.H.map (frobAb S p hS) 1 ((structureAbSheaf S).h1EquivH d) := by
    obtain ⟨P, rfl⟩ := H1.mk_surjective d
    let b := Torsor.toChangeGroup (frobGrp S p hS) (structureAbSheaf S).isSheaf_toGrpPresheaf P
    exact (Stacks.Cohomology.Torsors.torsorIsoClassesEquivH1_naturality (frobAb S p hS) P.toAbelianTorsor
      (P.changeGroup (frobGrp S p hS) (structureAbSheaf S).isSheaf_toGrpPresheaf).toAbelianTorsor b.hom
      (fun U h s ↦ b.map_smul U h s)).symm
  change (structureAbSheaf S).h1EquivH (zariskiH1GaEquiv S (h1GaEquivZariski Q'.class)) = _
  rw [h₁, h₂, h₃]
  rfl

/-- The number of classes of `H¹(S, 𝒪_S)` fixed by the Frobenius, if `S` is proper over a field of characteristic `p`. -/
theorem natCard_fixed_frobAb_le {k : Type u} [Field k] (f : S ⟶ Spec (.of k)) [IsProper f] :
    Finite {x : Sheaf.H.{u} (structureAbSheaf S) 1 // Sheaf.H.map (frobAb S p hS) 1 x = x} ∧
      Nat.card {x : Sheaf.H.{u} (structureAbSheaf S) 1 // Sheaf.H.map (frobAb S p hS) 1 x = x} ≤
        p ^ AlgebraicGeometry.genus f := by
  let M : S.Modules := structureModule S
  have hloc : IsLocallyNoetherian S := LocallyOfFiniteType.isLocallyNoetherian f
  let _ : Module k (M.H 1) := M.moduleOver f 1 ⊤
  have hM : M.IsCoherent := CohomologyAux.isCoherent_unitModule S
  have hfin : Module.Finite k (M.H 1) := properFinitenessStatement (.of k) S f M 1
  -- the Frobenius on the vector space `H¹(S, 𝒪_S)`
  let Φ : M.H 1 →+ M.H 1 := (Sheaf.H'.map (frobAb S p hS) 1 ⊤).hom
  have hΦ (c : k) (x : M.H 1) : Φ (c • x) = c ^ p • Φ x := by
    have h₁ : M.smulHom (f.specStructureRingHom c) ≫ frobAb S p hS =
        frobAb S p hS ≫ M.smulHom (f.specStructureRingHom (c ^ p)) := by
      refine Scheme.Modules.toAbSheaf_hom_ext fun V s ↦ ?_
      let s' : Γ(S, V) := s
      let c' : Γ(S, ⊤) := f.specStructureRingHom c
      change (S.presheaf.map (homOfLE (le_top : V ≤ ⊤)).op c' * s') ^ p =
        S.presheaf.map (homOfLE (le_top : V ≤ ⊤)).op (f.specStructureRingHom (c ^ p)) * s' ^ p
      rw [mul_pow, map_pow, map_pow]
    change Sheaf.H'.map (frobAb S p hS) 1 ⊤ (Sheaf.H'.map (M.smulHom (f.specStructureRingHom c)) 1 ⊤ x) =
      Sheaf.H'.map (M.smulHom (f.specStructureRingHom (c ^ p))) 1 ⊤ (Sheaf.H'.map (frobAb S p hS) 1 ⊤ x)
    exact (Sheaf.H'.map_comp_apply _ _ x).symm.trans
      ((congrArg (fun a ↦ Sheaf.H'.map a 1 ⊤ x) h₁).trans (Sheaf.H'.map_comp_apply _ _ x))
  obtain ⟨hf, hle⟩ := natCard_fixed_le hp.out.one_lt Φ hΦ
  -- transport to `Sheaf.H`
  let e : M.H 1 ≃+ Sheaf.H.{u} (structureAbSheaf S) 1 := Scheme.Modules.H.addEquivSheafH M 1
  have he (x : M.H 1) : e (Φ x) = Sheaf.H.map (frobAb S p hS) 1 (e x) :=
    Sheaf.H'.addEquivH_naturality _ _ _
  let E : {x : M.H 1 // Φ x = x} ≃ {x : Sheaf.H.{u} (structureAbSheaf S) 1 // Sheaf.H.map (frobAb S p hS) 1 x = x} :=
    e.toEquiv.subtypeEquiv fun x ↦ by
      change Φ x = x ↔ Sheaf.H.map (frobAb S p hS) 1 (e x) = e x
      rw [← he, e.injective.eq_iff]
  refine ⟨Finite.of_equiv _ E, ?_⟩
  rw [← Nat.card_congr E]
  refine hle.trans (Nat.pow_le_pow_right hp.out.pos ?_)
  rw [← Scheme.Hom.genus_eq_stacks]
  rfl

end Frobenius

section Homomorphisms

variable (S : Scheme.{u}) (p : ℕ) [hp : Fact p.Prime] (hS : (p : Γ(S, ⊤)) = 0)

/-- The Witt vectors of length `1` are the elements of the ring. -/
noncomputable def coeffZeroHom {A : Type*} [CommRing A] : TruncatedWittVector p 1 A →+ A where
  toFun x := x.coeff 0
  map_zero' := TruncatedWittVector.coeff_zero p 1 A 0
  map_add' x y := by
    obtain ⟨X, rfl⟩ := WittVector.truncate_surjective (p := p) 1 A x
    obtain ⟨Y, rfl⟩ := WittVector.truncate_surjective (p := p) 1 A y
    rw [← map_add, WittVector.coeff_truncate, WittVector.coeff_truncate, WittVector.coeff_truncate]
    exact WittVector.add_coeff_zero X Y

omit hp in
lemma coeffZero_injective {A : Type*} : Function.Injective fun x : TruncatedWittVector p 1 A ↦ x.coeff 0 := by
  intro x y h
  refine TruncatedWittVector.ext fun i ↦ ?_
  rw [Subsingleton.elim i 0]
  exact h

variable {S p} in
/-- A section of the sheaf of Witt vectors fixed by the Frobenius, as a Witt vector. -/
noncomputable def wittVal {T : (Over S)ᵒᵖ} (x : (ZpnS S p 1 hS).obj T) : TruncatedWittVector p 1 Γ(T.unop.left, ⊤) :=
  Multiplicative.toAdd (Subtype.val x : Multiplicative (TruncatedWittVector p 1 Γ(T.unop.left, ⊤)))

variable {S p} in
lemma wittVal_injective {T : (Over S)ᵒᵖ} : Function.Injective (wittVal hS (T := T)) := fun _ _ h ↦ Subtype.ext h

variable {S p} in
lemma wittVal_pow {T : (Over S)ᵒᵖ} (x : (ZpnS S p 1 hS).obj T) : (wittVal hS x).coeff 0 ^ p = (wittVal hS x).coeff 0 :=
  (ArtinSchreierWitt.wittFrob_eq_self_iff _ _).1 ((mem_ZpnS_iff S p 1 hS T _).1 x.2) 0

variable {S p} in
/-- The section of the kernel of `a ↦ a - aᵖ` given by a function `a` with `aᵖ = a`. -/
noncomputable def mkZp {T : (Over S)ᵒᵖ} (a : Γ(T.unop.left, ⊤)) (h : a ^ p = a) : (ZpS S p hS).obj T :=
  ⟨Multiplicative.ofAdd a, MonoidHom.mem_ker.2
    ((wpGa_app_apply S p hS T a).trans (congrArg Multiplicative.ofAdd (sub_eq_zero.2 h.symm)))⟩

variable {S p} in
lemma mkZp_injective {T : (Over S)ᵒᵖ} {a b : Γ(T.unop.left, ⊤)} {ha : a ^ p = a} {hb : b ^ p = b}
    (h : mkZp hS a ha = mkZp hS b hb) : a = b := congrArg Subtype.val h

variable {S p} in
lemma mkZp_congr {T : (Over S)ᵒᵖ} {a b : Γ(T.unop.left, ⊤)} {ha : a ^ p = a} {hb : b ^ p = b} (h : a = b) :
    mkZp hS a ha = mkZp hS b hb := Subtype.ext h

variable {S p} in
/-- The first component of a Witt vector of length `1` fixed by the Frobenius. -/
noncomputable def zpnSOneApp (T : (Over S)ᵒᵖ) : (ZpnS S p 1 hS).obj T →* (ZpS S p hS).obj T :=
  MonoidHom.mk' (fun x ↦ mkZp hS ((wittVal hS x).coeff 0) (wittVal_pow hS x)) fun x y ↦
    Subtype.ext ((coeffZeroHom p).map_add (wittVal hS x) (wittVal hS y))

variable {S p} in
lemma zpnSOneApp_apply (T : (Over S)ᵒᵖ) (x : (ZpnS S p 1 hS).obj T) :
    zpnSOneApp hS T x = mkZp hS ((wittVal hS x).coeff 0) (wittVal_pow hS x) := rfl

variable {S p} in
lemma zpnSOneApp_bijective (T : (Over S)ᵒᵖ) : Function.Bijective (zpnSOneApp hS T) := by
  constructor
  · intro x y h
    rw [zpnSOneApp_apply, zpnSOneApp_apply] at h
    exact wittVal_injective hS (coeffZero_injective p (mkZp_injective hS h))
  · intro y
    let a : Γ(T.unop.left, ⊤) := Multiplicative.toAdd (Subtype.val y : Multiplicative Γ(T.unop.left, ⊤))
    have ha : a ^ p = a := by
      have h : Multiplicative.ofAdd (a - a ^ p) = Multiplicative.ofAdd 0 := (wpGa_app_apply S p hS T a).symm.trans y.2
      exact (sub_eq_zero.1 (Multiplicative.ofAdd.injective h)).symm
    let w : TruncatedWittVector p 1 Γ(T.unop.left, ⊤) := TruncatedWittVector.mk p fun _ ↦ a
    have hw (i : Fin 1) : w.coeff i = a := TruncatedWittVector.coeff_mk _ _
    have hm : (wpWn S p 1 hS).app T (Multiplicative.ofAdd w) = 1 :=
      (mem_ZpnS_iff S p 1 hS T w).2 ((ArtinSchreierWitt.wittFrob_eq_self_iff _ w).2 fun i ↦ by rw [hw, ha])
    refine ⟨⟨Multiplicative.ofAdd w, MonoidHom.mem_ker.2 hm⟩, ?_⟩
    exact Subtype.ext (hw 0)

/-- The sheaf of the Witt vectors of length `1` fixed by the Frobenius is the kernel of `a ↦ a - aᵖ`. -/
noncomputable def zpnSOneIso : ZpnS S p 1 hS ≅ ZpS S p hS :=
  NatIso.ofComponents (fun T ↦ (MulEquiv.ofBijective (zpnSOneApp hS T) (zpnSOneApp_bijective hS T)).toGrpIso)
    fun f ↦ GrpCat.hom_ext (MonoidHom.ext fun x ↦ Subtype.ext
      (ArtinSchreierWitt.coeff_wittMap f.unop.left.appTop.hom (wittVal hS x) 0))

/-- Artin–Schreier theory: the continuous homomorphisms from `π₁(S)` to `ℤ/p` are classes in `H¹(S, 𝒪_S)` fixed by the
Frobenius, if every global function is of the form `b - bᵖ`. -/
theorem exists_injective_homs [ConnectedSpace S] (h : ∀ a : Γ(S, ⊤), ∃ b, b - b ^ p = a) {Ω : Type u} [Field Ω]
    [IsSepClosed Ω] (s : Spec (.of Ω) ⟶ S) {D : Type*} [Group D] [TopologicalSpace D] [DiscreteTopology D]
    (eD : Multiplicative (ZMod p) ≃* D) :
    ∃ j : ContinuousMonoidHom (Aut (ExposeV.FEt.fiber Ω s)) D →
        {x : Sheaf.H.{u} (structureAbSheaf S) 1 // Sheaf.H.map (frobAb S p hS) 1 x = x}, Function.Injective j := by
  let eD' : Multiplicative (ZMod (p ^ 1)) ≃* D :=
    (AddEquiv.toMultiplicative (ZMod.ringEquivCongr (pow_one p)).toAddEquiv).trans eD
  let E₁ := h1ZpnSEquivContinuousMonoidHom S p 1 hS s eD'
  -- `H¹` of the two forms of the sheaf `ℤ/p`
  let E₂ : CategoryTheory.H1 (fpqc S) (ZpnS S p 1 hS) ≃ CategoryTheory.H1 (fpqc S) (ZpS S p hS) :=
    { toFun := H1.map (zpnSOneIso S p hS).hom (isSheaf_ZpS S p hS)
      invFun := H1.map (zpnSOneIso S p hS).inv (isSheaf_ZpnS S p 1 hS)
      left_inv c := by rw [H1.map_map, Iso.hom_inv_id, H1.map_id]
      right_inv c := by rw [H1.map_map, Iso.inv_hom_id, H1.map_id] }
  have hr := (artinSchreierRight_bijective S p hS h).1
  have hfix (x : (wpH1 S p hS).ker) : Sheaf.H.map (frobAb S p hS) 1 (h1GaEquivH S x.1) = h1GaEquivH S x.1 := by
    rw [← h1GaEquivH_frob]
    exact congrArg (h1GaEquivH S) ((mem_wpH1_ker_iff S p hS x.1).1 x.2)
  refine ⟨fun ρ ↦ ⟨h1GaEquivH S (artinSchreierRight S p hS (E₂ (E₁.symm ρ))).1, hfix _⟩, fun ρ ρ' e ↦ ?_⟩
  have e₁ := (h1GaEquivH S).injective (congrArg Subtype.val e)
  exact E₁.symm.injective (E₂.injective (hr (Subtype.ext e₁)))

end Homomorphisms

section Curve

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Scheme.{u}} (f : X ⟶ Spec (.of k)) [IsProper f] [ConnectedSpace X]
  (p : ℕ) [hp : Fact p.Prime]

/-- Let `X` be a smooth proper connected scheme over an algebraically closed field of characteristic `p`, and
`g = dim H¹(X, 𝒪_X)`. Then `π₁(X)` has at most `pᵍ` continuous homomorphisms to a group with `p` elements. -/
theorem natCard_monoidHom_le_pow_genus [Smooth f] [CharP k p] {A : Type*} [CommGroup A] [TopologicalSpace A]
    [DiscreteTopology A] (eA : A ≃* Multiplicative (ZMod p)) {Ω : Type u} [Field Ω] [IsAlgClosed Ω] (s : Spec (.of Ω) ⟶ X) :
    Nat.card {ρ : ExposeV.etaleFundamentalGroup Ω s →* A // Continuous ρ} ≤ p ^ AlgebraicGeometry.genus f := by
  -- the global functions are the constants
  have hred : IsReduced X := ExposeII.isReduced_of_smooth_of_isReduced f
  have hiso : IsIso f.appTop := isIso_app_of_isProper f ⊤
  let c : k →+* Γ(X, ⊤) := ((Scheme.ΓSpecIso (.of k)).inv ≫ f.appTop).hom
  have hc : Function.Surjective c :=
    (ConcreteCategory.bijective_of_isIso ((Scheme.ΓSpecIso (.of k)).inv ≫ f.appTop)).2
  have hS : (p : Γ(X, ⊤)) = 0 := by rw [← map_natCast c, CharP.cast_eq_zero, map_zero]
  have hsol (a : Γ(X, ⊤)) : ∃ b, b - b ^ p = a := by
    obtain ⟨a, rfl⟩ := hc a
    let P : Polynomial k := Polynomial.X ^ p - Polynomial.X + Polynomial.C a
    have hP : P.degree ≠ 0 := by
      intro h0
      have h1 := Polynomial.natDegree_eq_of_degree_eq_some h0
      rw [ExposeXI.ArtinSchreier.natDegree_eq hp.out a] at h1
      exact hp.out.ne_zero h1
    obtain ⟨b, hb⟩ := IsAlgClosed.exists_root P hP
    refine ⟨c b, ?_⟩
    rw [← map_pow, ← map_sub]
    congr 1
    have : b ^ p - b + a = 0 := by simpa [P, Polynomial.IsRoot] using hb
    linear_combination -this
  obtain ⟨j, hj⟩ := exists_injective_homs X p hS hsol s eA.symm
  obtain ⟨hfin, hle⟩ := natCard_fixed_frobAb_le X p hS f
  let E : {ρ : ExposeV.etaleFundamentalGroup Ω s →* A // Continuous ρ} ≃ ContinuousMonoidHom (Aut (ExposeV.FEt.fiber Ω s)) A :=
    { toFun ρ := ⟨ρ.1, ρ.2⟩
      invFun ρ := ⟨ρ.toMonoidHom, ρ.continuous_toFun⟩
      left_inv _ := rfl
      right_inv _ := rfl }
  rw [Nat.card_congr E]
  exact (Nat.card_le_card_of_injective j hj).trans hle

include hp in
/-- X.2.8, for all curves: let `X` be a smooth proper connected curve of genus `≥ 1` over an algebraically closed field of
characteristic `p`. The last assertion of X.2.6 is false for `X`: its fundamental group is not the profinite group with
generators `sᵢ, tᵢ` (`i < n`) and the only relation `∏ sᵢ tᵢ sᵢ⁻¹ tᵢ⁻¹ = 1`, for any number `n`. (SGA: "as one sees already
in the case of elliptic curves", which are the curves of genus `1`.) -/
theorem not_isProLSurfaceGroup_curve_of_charP [SmoothOfRelativeDimension 1 f] [CharP k p]
    (hg : 1 ≤ AlgebraicGeometry.genus f) {Ω : Type u} [Field Ω] [IsAlgClosed Ω] (s : Spec (.of Ω) ⟶ X) (n : ℕ)
    (x y : Fin n → ExposeV.etaleFundamentalGroup Ω s) :
    ¬ ExposeXIII.IsProLSurfaceGroup.{u} Set.univ x y (Fin.elim0 : Fin 0 → _) := by
  intro h
  have hsm : Smooth f := SmoothOfRelativeDimension.smooth 1 f
  -- a prime number which is not zero in the field
  obtain ⟨ℓ, hℓ, hℓk⟩ : ∃ ℓ : ℕ, ℓ.Prime ∧ (ℓ : k) ≠ 0 := by
    obtain ⟨ℓ, hℓp, hℓ⟩ := Nat.exists_infinite_primes (p + 1)
    refine ⟨ℓ, hℓ, fun h0 ↦ ?_⟩
    have := (Nat.prime_dvd_prime_iff_eq hp.out hℓ).1 ((CharP.cast_eq_zero_iff k p ℓ).1 h0)
    omega
  have hn : n = AlgebraicGeometry.genus f := genus_eq_of_isProLSurfaceGroup f hℓ (Set.mem_univ ℓ) hℓk h
  have : NeZero p := ⟨hp.out.ne_zero⟩
  let A := ULift.{u} (Multiplicative (ZMod p))
  let _ : TopologicalSpace A := ⊥
  have : DiscreteTopology A := ⟨rfl⟩
  have hcard : Nat.card A = p := by
    rw [Nat.card_ulift, Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
  have h1 := natCard_monoidHom_of_isProLSurfaceGroup h A ⟨inferInstance, fun _ _ _ ↦ Set.mem_univ _⟩
  have h2 := natCard_monoidHom_le_pow_genus f p (A := A) MulEquiv.ulift s
  rw [h1, hcard, hn, Nat.pow_le_pow_iff_right hp.out.one_lt] at h2
  omega

include hp in
/-- X.2.5: two smooth proper connected curves of the same genus `g ≥ 1`, over algebraically closed fields `k` of characteristic
`p` and `k₁` in which `p` is not zero, have fundamental groups that are not isomorphic. So if they are the geometric fibres of
a smooth proper family, the specialization map of X.2.4 is not an isomorphism. -/
theorem isEmpty_fundamentalGroup_equiv_curve [SmoothOfRelativeDimension 1 f] [CharP k p]
    {k₁ : Type u} [Field k₁] [IsAlgClosed k₁] {X₁ : Scheme.{u}} (f₁ : X₁ ⟶ Spec (.of k₁)) [IsProper f₁] [ConnectedSpace X₁]
    [SmoothOfRelativeDimension 1 f₁] (hk₁ : (p : k₁) ≠ 0) (hg : 1 ≤ AlgebraicGeometry.genus f)
    (hgg : AlgebraicGeometry.genus f₁ = AlgebraicGeometry.genus f) {Ω Ω₁ : Type u} [Field Ω] [IsAlgClosed Ω] [Field Ω₁]
    [IsAlgClosed Ω₁] (s : Spec (.of Ω) ⟶ X) (s₁ : Spec (.of Ω₁) ⟶ X₁) :
    IsEmpty (ExposeV.etaleFundamentalGroup Ω₁ s₁ ≃ₜ* ExposeV.etaleFundamentalGroup Ω s) := by
  refine ⟨fun e ↦ ?_⟩
  have hsm : Smooth f := SmoothOfRelativeDimension.smooth 1 f
  have : NeZero p := ⟨hp.out.ne_zero⟩
  let A := ULift.{u} (Multiplicative (ZMod p))
  let _ : TopologicalSpace A := ⊥
  have : DiscreteTopology A := ⟨rfl⟩
  have h1 := natCard_monoidHom_curve f₁ p hk₁ A MulEquiv.ulift Ω₁ s₁
  have h2 := natCard_monoidHom_le_pow_genus f p (A := A) MulEquiv.ulift s
  let E : {ρ : ExposeV.etaleFundamentalGroup Ω₁ s₁ →* A // Continuous ρ} ≃
      {ρ : ExposeV.etaleFundamentalGroup Ω s →* A // Continuous ρ} :=
    { toFun ρ := ⟨ρ.1.comp e.symm.toMulEquiv.toMonoidHom, ρ.2.comp e.symm.continuous⟩
      invFun ρ := ⟨ρ.1.comp e.toMulEquiv.toMonoidHom, ρ.2.comp e.continuous⟩
      left_inv ρ := Subtype.ext (MonoidHom.ext fun x ↦ congrArg ρ.1 (e.symm_apply_apply x))
      right_inv ρ := Subtype.ext (MonoidHom.ext fun x ↦ congrArg ρ.1 (e.apply_symm_apply x)) }
  rw [← Nat.card_congr E, h1, hgg, Nat.pow_le_pow_iff_right hp.out.one_lt] at h2
  omega

end Curve

section Fermat

open ExposeXI.FermatHypersurface MvPolynomial
open ProjHypersurface (toSpec)

/-- A smooth plane curve is a proper connected curve. -/
lemma fermatCubic_properties (k : Type u) [Field k] [IsAlgClosed k] (h3 : (3 : k) ≠ 0) :
    IsProper (toSpec (eqn k 3 3) (eqn_isHomogeneous k 3 3)) ∧ ConnectedSpace (hypersurface k 3 3) ∧
      SmoothOfRelativeDimension 1 (toSpec (eqn k 3 3) (eqn_isHomogeneous k 3 3)) ∧
      AlgebraicGeometry.genus (toSpec (eqn k 3 3) (eqn_isHomogeneous k 3 3)) = 1 := by
  have h3' : ((3 : ℕ) : k) ≠ 0 := by exact_mod_cast h3
  have hsm : Smooth (toSpec (eqn k 3 3) (eqn_isHomogeneous k 3 3)) := smooth_toSpec h3'
  have hirr : Irreducible (eqn k 3 3 : MvPolynomial (Var.{u} 3) k) := by
    have h1 := irreducible_fermatPoly k (by norm_num : 2 ≤ 3) h3' 0
    rw [← ExposeXI.FermatDegeneration.rename_eqn.{u}] at h1
    exact (MulEquiv.irreducible_iff (renameEquiv k Equiv.ulift.{u}).toMulEquiv).1 h1
  have hint := PlaneCurve.isIntegral_hypersurface Equiv.ulift.{u} (eqn_isHomogeneous k 3 3) hirr (by norm_num)
  refine ⟨inferInstance, inferInstance, ?_, ?_⟩
  · exact PlaneCurve.smoothOfRelativeDimension_toSpec Equiv.ulift.{u} (eqn_isHomogeneous k 3 3) hirr (by norm_num)
  · rw [PlaneCurve.genus_toSpec Equiv.ulift.{u} (eqn_isHomogeneous k 3 3) hirr (by norm_num)]

/-- X.2.8, an explicit curve of genus `1`: over an algebraically closed field of characteristic `p ≠ 3`, the fundamental group
of the cubic `x³ + y³ + z³ = 0` is not a profinite surface group. -/
theorem not_isProLSurfaceGroup_fermatCubic (k : Type u) [Field k] [IsAlgClosed k] (p : ℕ) [Fact p.Prime] [CharP k p]
    (h3 : (3 : k) ≠ 0) {Ω : Type u} [Field Ω] [IsAlgClosed Ω] (s : Spec (.of Ω) ⟶ hypersurface k 3 3) (n : ℕ)
    (x y : Fin n → ExposeV.etaleFundamentalGroup Ω s) :
    ¬ ExposeXIII.IsProLSurfaceGroup.{u} Set.univ x y (Fin.elim0 : Fin 0 → _) := by
  obtain ⟨_, _, _, hg⟩ := fermatCubic_properties k h3
  exact not_isProLSurfaceGroup_curve_of_charP (toSpec (eqn k 3 3) (eqn_isHomogeneous k 3 3)) p hg.ge s n x y

/-- X.2.5, an explicit example: the cubics `x³ + y³ + z³ = 0` over an algebraically closed field of characteristic `p ≠ 3` and
over one in which `3 p` is not zero have fundamental groups that are not isomorphic. These two curves are fibres of one smooth
proper family, the cubic `x³ + y³ + z³ = 0` over `ℤ[1/3]`. (That the fibres of this family are these cubics is not proved
here.) -/
theorem isEmpty_fundamentalGroup_equiv_fermatCubic (k k₁ : Type u) [Field k] [IsAlgClosed k] [Field k₁] [IsAlgClosed k₁]
    (p : ℕ) [Fact p.Prime] [CharP k p] (h3 : (3 : k) ≠ 0) (h3' : (3 : k₁) ≠ 0) (hp : (p : k₁) ≠ 0) {Ω Ω₁ : Type u} [Field Ω]
    [IsAlgClosed Ω] [Field Ω₁] [IsAlgClosed Ω₁] (s : Spec (.of Ω) ⟶ hypersurface k 3 3)
    (s₁ : Spec (.of Ω₁) ⟶ hypersurface k₁ 3 3) :
    IsEmpty (ExposeV.etaleFundamentalGroup Ω₁ s₁ ≃ₜ* ExposeV.etaleFundamentalGroup Ω s) := by
  obtain ⟨_, _, _, hg⟩ := fermatCubic_properties k h3
  obtain ⟨_, _, _, hg₁⟩ := fermatCubic_properties k₁ h3'
  exact isEmpty_fundamentalGroup_equiv_curve (toSpec (eqn k 3 3) (eqn_isHomogeneous k 3 3)) p
    (toSpec (eqn k₁ 3 3) (eqn_isHomogeneous k₁ 3 3)) hp hg.ge (hg₁.trans hg.symm) s s₁

end Fermat

end SGA.SGA1.ExposeX
