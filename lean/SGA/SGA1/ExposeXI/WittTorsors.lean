/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import Mathlib.RingTheory.WittVector.Identities
import SGA.SGA1.ExposeXI.AdditiveTorsors
import SGA.SGA1.ExposeXI.ArtinSchreierWittCoverings

/-!
# SGA 1, XI.6.11: torsors under the Witt vectors

`W_n` is the sheaf of Witt vectors of length `n` on the fpqc site of a scheme `S`.

* `witt_isShortExact`: the sequence `0 → 𝔾_a → W_{n+1} → W_n → 0` is exact. The first map puts a
  function in the last coefficient.
* `H1_Wn_eq_trivialClass_of_isAffine`: if `S` is affine, every `W_n`-torsor is trivial. (Induction
  on `n`, starting from `H¹(S, 𝔾_a) = 0`.)
* `isLocallyTrivial_Wn`, `h1WnEquivZariski`: every `W_n`-torsor is locally trivial, so
  `H¹(S, W_n)` is the same for the fpqc and the Zariski topology.
* `artinSchreierWittLeft_bijective_of_isAffine`: if `S` is affine of characteristic `p`, then
  `H¹(S, ℤ/pⁿ) ≅ W_n(Γ(S, 𝒪_S)) / ℘`.
* `wittQuotientEquivContinuousMonoidHom`: if moreover `S` is connected, then
  `W_n(Γ(S, 𝒪_S)) / ℘` is the set of continuous homomorphisms `π₁(S) → ℤ/pⁿ`.
-/

universe u

open CategoryTheory Opposite Limits AlgebraicGeometry

namespace SGA.SGA1.ExposeXI

open ArtinSchreierWitt

namespace ArtinSchreierWitt

variable {p : ℕ} [hp : Fact p.Prime] {R S : Type*} [CommRing R] [CommRing S]

/-- The Witt vector of length `n + 1` with last coefficient `a` and all the others `0`. -/
def wittTop (p n : ℕ) {R : Type*} [CommRing R] (a : R) : TruncatedWittVector p (n + 1) R :=
  TruncatedWittVector.mk p fun i ↦ if (i : ℕ) = n then a else 0

omit hp in
lemma coeff_wittTop (n : ℕ) (a : R) (i : Fin (n + 1)) :
    (wittTop p n a).coeff i = if (i : ℕ) = n then a else 0 :=
  TruncatedWittVector.coeff_mk _ _

/-- `wittTop a` comes from the iterated Verschiebung of any Witt vector with first coefficient `a`.
-/
lemma wittTop_eq_truncate (n : ℕ) (x : WittVector p R) :
    wittTop p n (x.coeff 0) =
      WittVector.truncate (n + 1) ((WittVector.verschiebung : WittVector p R → _)^[n] x) := by
  refine TruncatedWittVector.ext (p := p) fun i ↦ ?_
  rw [coeff_wittTop, WittVector.coeff_truncate]
  split_ifs with h
  · have := WittVector.iterate_verschiebung_coeff x n 0
    rw [Nat.zero_add] at this
    rw [h, this]
  · exact (WittVector.iterate_verschiebung_coeff_eq_zero x
      (lt_of_le_of_ne (Nat.lt_succ_iff.mp i.2) h)).symm

/-- `wittTop` is additive. -/
lemma wittTop_add (n : ℕ) (a b : R) : wittTop p n (a + b) = wittTop p n a + wittTop p n b := by
  have ha : (WittVector.teichmuller p a).coeff 0 = a := WittVector.teichmuller_coeff_zero p a
  have hb : (WittVector.teichmuller p b).coeff 0 = b := WittVector.teichmuller_coeff_zero p b
  have hab : (WittVector.teichmuller p a + WittVector.teichmuller p b).coeff 0 = a + b := by
    rw [WittVector.add_coeff_zero, ha, hb]
  have key (k : ℕ) (x y : WittVector p R) :
      (WittVector.verschiebung : WittVector p R → _)^[k] (x + y) =
        (WittVector.verschiebung : WittVector p R → _)^[k] x +
          (WittVector.verschiebung : WittVector p R → _)^[k] y := by
    induction k generalizing x y with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply, Function.iterate_succ_apply,
        Function.iterate_succ_apply, map_add, ih]
  calc wittTop p n (a + b)
      = wittTop p n ((WittVector.teichmuller p a + WittVector.teichmuller p b).coeff 0) := by
        rw [hab]
    _ = wittTop p n ((WittVector.teichmuller p a).coeff 0) +
          wittTop p n ((WittVector.teichmuller p b).coeff 0) := by
        rw [wittTop_eq_truncate, wittTop_eq_truncate, wittTop_eq_truncate, key, map_add]
    _ = _ := by rw [ha, hb]

omit hp in
lemma wittTop_injective (n : ℕ) : Function.Injective (wittTop p n (R := R)) := fun a b h ↦ by
  have := congrArg (fun x ↦ x.coeff (Fin.last n)) h
  simpa [coeff_wittTop] using this

lemma wittMap_wittTop (n : ℕ) (f : R →+* S) (a : R) :
    wittMap f (wittTop p n a) = wittTop p n (f a) := by
  refine TruncatedWittVector.ext (p := p) fun i ↦ ?_
  rw [coeff_wittMap, coeff_wittTop, coeff_wittTop]
  split_ifs
  · rfl
  · exact map_zero f

/-- The Witt vectors of length `n + 1` whose first `n` coefficients vanish. -/
lemma truncate_eq_zero_iff (n : ℕ) (x : TruncatedWittVector p (n + 1) R) :
    TruncatedWittVector.truncate (Nat.le_succ n) x = 0 ↔ ∃ a, wittTop p n a = x := by
  constructor
  · intro h
    refine ⟨x.coeff (Fin.last n), TruncatedWittVector.ext (p := p) fun i ↦ ?_⟩
    rw [coeff_wittTop]
    split_ifs with hi
    · congr 1
      exact Fin.ext hi.symm
    · have hi' : (i : ℕ) < n := lt_of_le_of_ne (Nat.lt_succ_iff.mp i.2) hi
      have h1 := congrArg (fun y ↦ y.coeff (⟨i, hi'⟩ : Fin n)) h
      simp only [TruncatedWittVector.coeff_truncate, TruncatedWittVector.coeff_zero] at h1
      exact h1.symm
  · rintro ⟨a, rfl⟩
    refine TruncatedWittVector.ext (p := p) fun i ↦ ?_
    rw [TruncatedWittVector.coeff_truncate, coeff_wittTop, TruncatedWittVector.coeff_zero,
      ite_eq_right_iff.mpr]
    intro h
    exact absurd h (ne_of_lt i.2)

end ArtinSchreierWitt

section Sequence

variable (S : Scheme.{u}) (p : ℕ) [hp : Fact p.Prime] (n : ℕ)

/-- XI.6.11: the map `W_{n+1} → W_n` that forgets the last coefficient. -/
noncomputable def wittTrunc : Wn S p (n + 1) ⟶ Wn S p n where
  app T := GrpCat.ofHom (AddMonoidHom.toMultiplicative
    (TruncatedWittVector.truncate (p := p) (R := Γ(T.unop.left, ⊤)) (Nat.le_succ n)).toAddMonoidHom)
  naturality T T' f := by
    refine GrpCat.hom_ext (MonoidHom.ext fun x ↦ ?_)
    let y : TruncatedWittVector p (n + 1) Γ(T.unop.left, ⊤) := x
    refine TruncatedWittVector.ext (p := p) fun i ↦ ?_
    change (TruncatedWittVector.truncate (Nat.le_succ n)
      (wittMap f.unop.left.appTop.hom y)).coeff i = (wittMap f.unop.left.appTop.hom
        (TruncatedWittVector.truncate (Nat.le_succ n) y)).coeff i
    rw [TruncatedWittVector.coeff_truncate, coeff_wittMap, coeff_wittMap,
      TruncatedWittVector.coeff_truncate]

/-- XI.6.11: the map `𝔾_a → W_{n+1}` that puts a function in the last coefficient. -/
noncomputable def wittLast : Ga S ⟶ Wn S p (n + 1) where
  app T := GrpCat.ofHom (AddMonoidHom.toMultiplicative
    (AddMonoidHom.mk' (wittTop p n (R := Γ(T.unop.left, ⊤))) (wittTop_add n)))
  naturality T T' f := by
    refine GrpCat.hom_ext (MonoidHom.ext fun x ↦ ?_)
    exact (wittMap_wittTop n f.unop.left.appTop.hom
      (show Γ(T.unop.left, ⊤) from x)).symm

/-- XI.6.11: the sequence `0 → 𝔾_a → W_{n+1} → W_n → 0` is exact. -/
theorem witt_isShortExact :
    PresheafOfGroups.IsShortExact (fpqc S) (wittLast S p n) (wittTrunc S p n) where
  injective T := fun a b h ↦ wittTop_injective (p := p) n (R := Γ(T.unop.left, ⊤)) h
  exact T g := truncate_eq_zero_iff (p := p) n (R := Γ(T.unop.left, ⊤)) g
  locallySurjective T c := by
    refine ⟨⊤, (fpqc S).top_mem T, fun V f _ ↦ ?_⟩
    obtain ⟨x, hx⟩ := TruncatedWittVector.truncate_surjective (p := p) (R := Γ(V.left, ⊤))
      (Nat.le_succ n) ((Wn S p n).map f.op c)
    exact ⟨x, hx⟩

end Sequence

section Affine

variable (p : ℕ) [hp : Fact p.Prime]

/-- XI.6.11: if `S` is affine, every torsor under `W_n` is trivial: `H¹(S, W_n) = 0`. -/
theorem H1_Wn_eq_trivialClass_of_isAffine (S : Scheme.{u}) [IsAffine S] (n : ℕ)
    (c : CategoryTheory.H1 (fpqc S) (Wn S p n)) :
    c = CategoryTheory.H1.trivialClass _ _ (isSheaf_Wn S p n) := by
  induction n with
  | zero =>
    obtain ⟨P, rfl⟩ := CategoryTheory.H1.mk_surjective c
    refine (Torsor.class_eq_trivialClass_iff_of_isTerminal Over.mkIdTerminal _ P).2 ?_
    -- there is at most one section over each `T`, so sections glue
    have hsub (T : (Over S)ᵒᵖ) : Subsingleton (P.obj.obj T) := ⟨fun x y ↦ by
      obtain ⟨g, hg, -⟩ := P.existsUnique_smul T x y
      have h1 : g = 1 := by
        have : Subsingleton (TruncatedWittVector p 0 Γ(T.unop.left, ⊤)) :=
          inferInstanceAs (Subsingleton (Fin 0 → Γ(T.unop.left, ⊤)))
        exact Subsingleton.elim (α := TruncatedWittVector p 0 Γ(T.unop.left, ⊤)) _ _
      rw [← hg, h1, P.one_smul]⟩
    obtain ⟨R, hR, hP⟩ := P.locallyNonempty (Over.mk (𝟙 S))
    obtain ⟨x, -⟩ := P.isSheaf R hR (fun V f hf ↦ (hP f hf).some)
      fun _ _ Z _ _ _ _ _ _ _ ↦ Subsingleton.elim _ _
    exact ⟨x⟩
  | succ n ih =>
    obtain ⟨P, rfl⟩ := CategoryTheory.H1.mk_surjective c
    obtain ⟨Q, hQ⟩ := ((witt_isShortExact S p n).map_p_eq_trivialClass_iff
      (isSheaf_Wn S p (n + 1)) (isSheaf_Wn S p n) P).mp (ih _)
    rw [H1_Ga_eq_trivialClass_of_isAffine Q.class, CategoryTheory.H1.map_trivialClass] at hQ
    exact hQ.symm

/-- XI.6.11: a torsor under `W_n` has a section over every affine `S`-scheme. -/
theorem nonempty_section_Wn {S : Scheme.{u}} (n : ℕ) (Q : Torsor (fpqc S) (Wn S p n))
    {A : CommRingCat.{u}} (a : Spec A ⟶ S) : Nonempty (Q.obj.obj (op (Over.mk a))) := by
  let Q' : Torsor (fpqc (Spec A)) (Wn (Spec A) p n) := Q.restrict (fpqc (Spec A)) (Over.map a)
  have h := H1_Wn_eq_trivialClass_of_isAffine p (Spec A) n Q'.class
  obtain ⟨x⟩ := (Torsor.class_eq_trivialClass_iff_of_isTerminal Over.mkIdTerminal _ Q').1 h
  exact ⟨Q.obj.map (Over.homMk (𝟙 _) (by simp) :
    Over.mk a ⟶ (Over.map a).obj (Over.mk (𝟙 (Spec A)))).op x⟩

variable {S : Scheme.{u}} (n : ℕ)

/-- XI.6.11: every fpqc torsor under `W_n` is locally trivial for the Zariski topology. -/
theorem isLocallyTrivial_Wn (Q : Torsor (fpqc S) (Wn S p n)) : IsLocallyTrivial Q := fun x ↦ by
  obtain ⟨_, ⟨U, hU, rfl⟩, hxU, -⟩ :=
    S.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ x) isOpen_univ
  obtain ⟨s⟩ := nonempty_section_Wn p n Q hU.fromSpec
  exact ⟨U, hxU, ⟨Q.obj.map (Over.homMk hU.isoSpec.hom hU.isoSpec_hom_fromSpec :
    (opensToOver S).obj U ⟶ Over.mk hU.fromSpec).op s⟩⟩

/-- XI.6.11: `H¹(S, W_n)` is the same for the fpqc and the Zariski topology. -/
noncomputable def h1WnEquivZariski :
    CategoryTheory.H1 (fpqc S) (Wn S p n) ≃
      CategoryTheory.H1 (Opens.grothendieckTopology S) (zariskiSheaf (Wn S p n)) :=
  h1EquivOfLocallyTrivial (isSheaf_Wn S p n) (isLocallyTrivial_Wn p n)

variable (S) in
/-- XI.6.11: if `S` is affine of characteristic `p`, then `H¹(S, ℤ/pⁿ) ≅ W_n(Γ(S, 𝒪_S)) / ℘`. -/
theorem artinSchreierWittLeft_bijective_of_isAffine [IsAffine S] (hS : (p : Γ(S, ⊤)) = 0) :
    Function.Bijective (artinSchreierWittLeft S p n hS) :=
  artinSchreierWittLeft_bijective S p n hS
    fun x _ ↦ H1_Wn_eq_trivialClass_of_isAffine p S n x

/-- XI.6.11, Artin–Schreier–Witt theory: let `S` be a connected affine scheme of characteristic `p`.
The quotient of `W_n(Γ(S, 𝒪_S))` by the Witt vectors `v - F v` is the set of continuous
homomorphisms `π₁(S, s̄) → ℤ/pⁿ`. Here `ℤ/pⁿ` is any discrete group `D` identified with `ℤ/pⁿ`. -/
noncomputable def wittQuotientEquivContinuousMonoidHom [IsAffine S] (hS : (p : Γ(S, ⊤)) = 0)
    [ConnectedSpace S] {Ω : Type u} [Field Ω] [IsSepClosed Ω] (s : Spec (.of Ω) ⟶ S)
    {D : Type*} [Group D] [TopologicalSpace D] [DiscreteTopology D]
    (eD : Multiplicative (ZMod (p ^ n)) ≃* D) :
    Multiplicative (TruncatedWittVector p n Γ(S, ⊤)) ⧸ (wpWnΓ S p n hS).range ≃
      ContinuousMonoidHom (Aut (ExposeV.FEt.fiber Ω s)) D :=
  (Equiv.ofBijective _ (artinSchreierWittLeft_bijective_of_isAffine p S n hS)).trans
    (h1ZpnSEquivContinuousMonoidHom S p n hS s eD)

end Affine

end SGA.SGA1.ExposeXI
