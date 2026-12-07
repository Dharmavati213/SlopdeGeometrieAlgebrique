/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import Mathlib.AlgebraicGeometry.Modules.Sheaf
import Mathlib.Topology.Sheaves.SheafCondition.UniqueGluing
import SGA.SGA1.ExposeXI.GeneralLinearTorsors

/-!
# SGA 1, Exposé XI.5.3: the torsor of frames of a locally free Module of rank `n`

XI.5.3 ends with: "`H¹(S, GL(n)_S)` is identified with the set of classes, up to isomorphism, of
locally free Modules of rank `n` over `S`". This file builds one half of the dictionary, from
Modules to torsors under the Zariski sheaf `GL_n(𝒪_S)`.

* `GLnOpens S n`: the sheaf of groups `U ↦ GL_n(Γ(S, U))` on the open subsets of `S`, isomorphic
  to the Zariski sheaf of sections of `GL_{n,S}` (`zariskiGLnIso`).
* `IsFrame M s`: a family `s` of `n` sections of `M` over `U` is a frame if its restriction to
  every open `V ⊆ U` is a basis of `Γ(M, V)` over `Γ(S, V)`. Frames over `U` are the same as
  isomorphisms `𝒪_Uⁿ ≅ M|_U`.
* `IsLocallyFreeOfRank M n`: `M` has frames of `n` sections locally on `S`. (The file
  `GeneralLinearLocallyFreeStacks` proves that this is `IsFiniteLocallyFreeOfRank M n`, Stacks
  Project Tag 01C6.)
* `frameTorsor M hM`: the torsor of frames of a locally free Module of rank `n`, on which
  `g ∈ GL_n(Γ(S, U))` acts on the left by `(g • s)ᵢ = ∑ⱼ (g⁻¹)ⱼᵢ sⱼ`. It is the torsor
  `Isom(M, 𝒪_Sⁿ)` with `g` acting by composition, a frame `s` being read as the inverse of the
  isomorphism `𝒪ⁿ ≅ M` it defines.
-/

universe u

open CategoryTheory Opposite AlgebraicGeometry TopologicalSpace Matrix

namespace SGA.SGA1.ExposeXI

section Algebra

variable {R N : Type*} [CommRing R] [AddCommGroup N] [Module R N] {n : ℕ}

/-- The tuple `(∑ⱼ Bⱼᵢ sⱼ)ᵢ`: the row `s` of elements of a module multiplied on the right by the
matrix `B`. -/
def tupleMul (s : Fin n → N) (B : Matrix (Fin n) (Fin n) R) : Fin n → N :=
  fun i ↦ ∑ j, B j i • s j

lemma tupleMul_apply (s : Fin n → N) (B : Matrix (Fin n) (Fin n) R) (i : Fin n) :
    tupleMul s B i = Fintype.linearCombination R s fun j ↦ B j i :=
  (Fintype.linearCombination_apply R _ _).symm

lemma tupleMul_one (s : Fin n → N) : tupleMul s (1 : Matrix (Fin n) (Fin n) R) = s := by
  funext i
  simp [tupleMul, Matrix.one_apply, ite_smul]

lemma tupleMul_mul (s : Fin n → N) (A B : Matrix (Fin n) (Fin n) R) :
    tupleMul s (A * B) = tupleMul (tupleMul s A) B := by
  funext i
  simp only [tupleMul, Matrix.mul_apply, Finset.sum_smul, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦ by rw [mul_comm]

/-- `∑ᵢ cᵢ (s B)ᵢ = ∑ⱼ (B c)ⱼ sⱼ`. -/
lemma linearCombination_tupleMul (s : Fin n → N) (B : Matrix (Fin n) (Fin n) R)
    (c : Fin n → R) :
    Fintype.linearCombination R (tupleMul s B) c = Fintype.linearCombination R s (B *ᵥ c) := by
  simp only [Fintype.linearCombination_apply, tupleMul, Matrix.mulVec, dotProduct,
    Finset.sum_smul, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by rw [mul_comm]

/-- A basis multiplied by an invertible matrix is a basis. -/
lemma bijective_linearCombination_tupleMul {s : Fin n → N}
    (hs : Function.Bijective (Fintype.linearCombination R s)) (g : GL (Fin n) R) :
    Function.Bijective
      (Fintype.linearCombination R (tupleMul s (g : Matrix (Fin n) (Fin n) R))) := by
  have h : (Fintype.linearCombination R (tupleMul s (g : Matrix (Fin n) (Fin n) R)) : _ → N) =
      Fintype.linearCombination R s ∘ fun c ↦ (g : Matrix (Fin n) (Fin n) R) *ᵥ c :=
    funext fun c ↦ linearCombination_tupleMul s _ c
  rw [h]
  refine hs.comp (Function.bijective_iff_has_inverse.2
    ⟨fun c ↦ ((g⁻¹ : GL (Fin n) R) : Matrix (Fin n) (Fin n) R) *ᵥ c, fun c ↦ ?_, fun c ↦ ?_⟩)
  · beta_reduce
    rw [Matrix.mulVec_mulVec, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.one_mulVec]
  · beta_reduce
    rw [Matrix.mulVec_mulVec, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.one_mulVec]

/-- Every tuple is a basis multiplied by a unique matrix. -/
lemma existsUnique_tupleMul_eq {s : Fin n → N}
    (hs : Function.Bijective (Fintype.linearCombination R s)) (t : Fin n → N) :
    ∃! A : Matrix (Fin n) (Fin n) R, tupleMul s A = t := by
  choose c hc using fun i ↦ hs.2 (t i)
  refine ⟨Matrix.of fun j i ↦ c i j, funext fun i ↦ ?_, fun A hA ↦ ?_⟩
  · rw [tupleMul_apply]
    exact hc i
  · ext j i
    have : (fun j ↦ A j i) = c i := hs.1 (by rw [← tupleMul_apply, hA, hc])
    exact congrFun this j

/-- Two bases differ by a unique invertible matrix. -/
lemma existsUnique_gl_tupleMul_eq {s t : Fin n → N}
    (hs : Function.Bijective (Fintype.linearCombination R s))
    (ht : Function.Bijective (Fintype.linearCombination R t)) :
    ∃! g : GL (Fin n) R, tupleMul s ((g⁻¹ : GL (Fin n) R) : Matrix (Fin n) (Fin n) R) = t := by
  obtain ⟨A, hA, hA'⟩ := existsUnique_tupleMul_eq hs t
  obtain ⟨B, hB, -⟩ := existsUnique_tupleMul_eq ht s
  have hAB : A * B = 1 :=
    (existsUnique_tupleMul_eq hs s).unique (by rw [tupleMul_mul, hA, hB]) (tupleMul_one s)
  have hBA : B * A = 1 :=
    (existsUnique_tupleMul_eq ht t).unique (by rw [tupleMul_mul, hB, hA]) (tupleMul_one t)
  refine ⟨⟨B, A, hBA, hAB⟩, hA, fun g hg ↦ ?_⟩
  apply inv_injective
  exact Units.ext (hA' _ hg)

variable {R' N' : Type*} [CommRing R'] [AddCommGroup N'] [Module R' N'] (ρ : R →+* R')
  (ρN : N →+ N') (hρ : ∀ (a : R) (m : N), ρN (a • m) = ρ a • ρN m)

include hρ in
lemma map_tupleMul (s : Fin n → N) (B : Matrix (Fin n) (Fin n) R) (i : Fin n) :
    ρN (tupleMul s B i) = tupleMul (fun j ↦ ρN (s j)) (B.map ρ) i := by
  simp [tupleMul, hρ]

include hρ in
lemma map_linearCombination (s : Fin n → N) (c : Fin n → R) :
    ρN (Fintype.linearCombination R s c) =
      Fintype.linearCombination R' (fun j ↦ ρN (s j)) fun j ↦ ρ (c j) := by
  simp [Fintype.linearCombination_apply, hρ]

end Algebra

section Sections

variable {S : Scheme.{u}}

/-- Restriction of functions to a smaller open subset. -/
noncomputable abbrev resO {U V : S.Opens} (h : V ≤ U) : Γ(S, U) →+* Γ(S, V) :=
  (S.presheaf.map (homOfLE h).op).hom

lemma resO_resO {U V W : S.Opens} (h : V ≤ U) (h' : W ≤ V) (a : Γ(S, U)) :
    resO h' (resO h a) = resO (h'.trans h) a := by
  change (S.presheaf.map (homOfLE h).op ≫ S.presheaf.map (homOfLE h').op) a = _
  rw [← Functor.map_comp]
  rfl

lemma resO_rfl {U : S.Opens} (a : Γ(S, U)) : resO le_rfl a = a := by
  change (S.presheaf.map (𝟙 (op U))) a = a
  rw [S.presheaf.map_id]
  rfl

/-- Two functions which agree locally are equal. -/
lemma resO_ext {V : S.Opens} {a b : Γ(S, V)}
    (h : ∀ x ∈ V, ∃ (W : S.Opens) (hW : W ≤ V), x ∈ W ∧ resO hW a = resO hW b) : a = b := by
  choose W hW hxW hab using h
  exact S.sheaf.eq_of_locally_eq' (fun x : V ↦ W x.1 x.2) V (fun x ↦ homOfLE (hW x.1 x.2))
    (fun x hx ↦ Opens.mem_iSup.2 ⟨⟨x, hx⟩, hxW x hx⟩) a b fun x ↦ hab x.1 x.2

/-- Compatible functions on the members of an open cover glue. -/
lemma exists_resO_eq {ι : Type u} {V : S.Opens} (W : ι → S.Opens) (hW : ∀ i, W i ≤ V)
    (hcov : ∀ x ∈ V, ∃ i, x ∈ W i) (a : ∀ i, Γ(S, W i))
    (ha : ∀ i j, resO (inf_le_left : W i ⊓ W j ≤ W i) (a i) =
      resO (inf_le_right : W i ⊓ W j ≤ W j) (a j)) :
    ∃ b : Γ(S, V), ∀ i, resO (hW i) b = a i := by
  obtain ⟨b, hb, -⟩ := S.sheaf.existsUnique_gluing' W V (fun i ↦ homOfLE (hW i))
    (fun x hx ↦ Opens.mem_iSup.2 (hcov x hx)) a fun i j ↦ ha i j
  exact ⟨b, hb⟩

variable (M : S.Modules)

/-- Restriction of sections of a Module to a smaller open subset. -/
noncomputable abbrev resM {U V : S.Opens} (h : V ≤ U) : Γ(M, U) →+ Γ(M, V) :=
  (M.presheaf.map (homOfLE h).op).hom

lemma resM_resM {U V W : S.Opens} (h : V ≤ U) (h' : W ≤ V) (m : Γ(M, U)) :
    resM M h' (resM M h m) = resM M (h'.trans h) m := by
  change (M.presheaf.map (homOfLE h).op ≫ M.presheaf.map (homOfLE h').op) m = _
  rw [← Functor.map_comp]
  rfl

lemma resM_rfl {U : S.Opens} (m : Γ(M, U)) : resM M le_rfl m = m := by
  change (M.presheaf.map (𝟙 (op U))) m = m
  rw [M.presheaf.map_id]
  rfl

lemma resM_smul {U V : S.Opens} (h : V ≤ U) (a : Γ(S, U)) (m : Γ(M, U)) :
    resM M h (a • m) = resO h a • resM M h m :=
  Scheme.Modules.map_smul M (homOfLE h) a m

/-- Two sections which agree locally are equal. -/
lemma resM_ext {V : S.Opens} {a b : Γ(M, V)}
    (h : ∀ x ∈ V, ∃ (W : S.Opens) (hW : W ≤ V), x ∈ W ∧ resM M hW a = resM M hW b) : a = b := by
  choose W hW hxW hab using h
  exact TopCat.Sheaf.eq_of_locally_eq' ⟨M.presheaf, M.isSheaf⟩ (fun x : V ↦ W x.1 x.2) V
    (fun x ↦ homOfLE (hW x.1 x.2))
    (fun x hx ↦ Opens.mem_iSup.2 ⟨⟨x, hx⟩, hxW x hx⟩) a b fun x ↦ hab x.1 x.2

/-- Compatible sections on the members of an open cover glue. -/
lemma exists_resM_eq {ι : Type u} {V : S.Opens} (W : ι → S.Opens) (hW : ∀ i, W i ≤ V)
    (hcov : ∀ x ∈ V, ∃ i, x ∈ W i) (a : ∀ i, Γ(M, W i))
    (ha : ∀ i j, resM M (inf_le_left : W i ⊓ W j ≤ W i) (a i) =
      resM M (inf_le_right : W i ⊓ W j ≤ W j) (a j)) :
    ∃ b : Γ(M, V), ∀ i, resM M (hW i) b = a i := by
  obtain ⟨b, hb, -⟩ := TopCat.Sheaf.existsUnique_gluing' ⟨M.presheaf, M.isSheaf⟩ W V
    (fun i ↦ homOfLE (hW i)) (fun x hx ↦ Opens.mem_iSup.2 (hcov x hx)) a fun i j ↦ ha i j
  exact ⟨b, hb⟩

end Sections

section Frames

variable {S : Scheme.{u}} (M : S.Modules) {n : ℕ}

/-- XI.5.3: a family `s` of `n` sections of `M` over `U` is a frame if its restriction to every
open `V ⊆ U` is a basis of `Γ(M, V)` over `Γ(S, V)`, i.e. if it defines an isomorphism
`𝒪_Uⁿ ≅ M|_U`. -/
def IsFrame {U : S.Opens} (s : Fin n → Γ(M, U)) : Prop :=
  ∀ (V : S.Opens) (h : V ≤ U),
    Function.Bijective (Fintype.linearCombination Γ(S, V) fun i ↦ resM M h (s i))

/-- XI.5.3: a Module `M` on `S` is locally free of rank `n` if every point of `S` has an open
neighbourhood over which `M` has a frame of `n` sections, i.e. over which `M` is isomorphic to
`𝒪ⁿ`. -/
def IsLocallyFreeOfRank (n : ℕ) : Prop :=
  ∀ x : S, ∃ (U : S.Opens) (_ : x ∈ U) (s : Fin n → Γ(M, U)), IsFrame M s

variable {M}

lemma resM_linearCombination {U V : S.Opens} (h : V ≤ U) (s : Fin n → Γ(M, U))
    (c : Fin n → Γ(S, U)) :
    resM M h (Fintype.linearCombination Γ(S, U) s c) =
      Fintype.linearCombination Γ(S, V) (fun i ↦ resM M h (s i)) fun i ↦ resO h (c i) :=
  map_linearCombination (resO h) (resM M h) (resM_smul M h) s c

lemma resM_tupleMul {U V : S.Opens} (h : V ≤ U) (s : Fin n → Γ(M, U))
    (B : Matrix (Fin n) (Fin n) Γ(S, U)) (i : Fin n) :
    resM M h (tupleMul s B i) = tupleMul (fun j ↦ resM M h (s j)) (B.map (resO h)) i :=
  map_tupleMul (resO h) (resM M h) (resM_smul M h) s B i

lemma IsFrame.res {U V : S.Opens} {s : Fin n → Γ(M, U)} (hs : IsFrame M s) (h : V ≤ U) :
    IsFrame M fun i ↦ resM M h (s i) := fun W hW ↦ by
  have := hs W (hW.trans h)
  simpa only [resM_resM] using this

lemma IsFrame.bijective {U : S.Opens} {s : Fin n → Γ(M, U)} (hs : IsFrame M s) :
    Function.Bijective (Fintype.linearCombination Γ(S, U) s) := by
  simpa only [resM_rfl] using hs U le_rfl

lemma IsFrame.mulMatrix {U : S.Opens} {s : Fin n → Γ(M, U)} (hs : IsFrame M s)
    (g : GL (Fin n) Γ(S, U)) :
    IsFrame M (tupleMul s (g : Matrix (Fin n) (Fin n) Γ(S, U))) := fun V h ↦ by
  have := bijective_linearCombination_tupleMul (hs V h)
    (Matrix.GeneralLinearGroup.map (resO h) g)
  have e : (fun i ↦ resM M h (tupleMul s (g : Matrix (Fin n) (Fin n) Γ(S, U)) i)) =
      tupleMul (fun j ↦ resM M h (s j)) ((Matrix.GeneralLinearGroup.map (resO h) g :
        GL (Fin n) Γ(S, V)) : Matrix (Fin n) (Fin n) Γ(S, V)) :=
    funext fun i ↦ resM_tupleMul h s _ i
  rw [e]
  exact this

/-- Being a frame is a local property. -/
lemma isFrame_of_locally {U : S.Opens} {s : Fin n → Γ(M, U)}
    (h : ∀ x ∈ U, ∃ (W : S.Opens) (hW : W ≤ U), x ∈ W ∧ IsFrame M fun i ↦ resM M hW (s i)) :
    IsFrame M s := by
  intro V hV
  choose W hW hxW hf using h
  have key (x : S) (hx : x ∈ U) (T : S.Opens) (hT : T ≤ V ⊓ W x hx) :
      Function.Bijective (Fintype.linearCombination Γ(S, T)
        fun i ↦ resM M ((hT.trans inf_le_left).trans hV) (s i)) := by
    have := hf x hx T (hT.trans inf_le_right)
    simpa only [resM_resM] using this
  constructor
  · intro c c' hcc
    funext j
    refine resO_ext fun x hx ↦ ⟨V ⊓ W x (hV hx), inf_le_left, ⟨hx, hxW x (hV hx)⟩, ?_⟩
    have h1 := congrArg (resM M (inf_le_left : V ⊓ W x (hV hx) ≤ V)) hcc
    rw [resM_linearCombination, resM_linearCombination] at h1
    simp only [resM_resM] at h1
    exact congrFun ((key x (hV hx) _ le_rfl).1 h1) j
  · intro m
    have hloc (x : V) : ∃ c : Fin n → Γ(S, V ⊓ W x.1 (hV x.2)),
        Fintype.linearCombination Γ(S, V ⊓ W x.1 (hV x.2))
          (fun i ↦ resM M ((le_refl _).trans inf_le_left |>.trans hV) (s i)) c =
          resM M inf_le_left m :=
      (key x.1 (hV x.2) _ le_rfl).2 _
    choose c hc using hloc
    have hcompat (x y : V) :
        (fun j ↦ resO (inf_le_left : (V ⊓ W x.1 (hV x.2)) ⊓ (V ⊓ W y.1 (hV y.2)) ≤ _) (c x j)) =
          fun j ↦ resO (inf_le_right : (V ⊓ W x.1 (hV x.2)) ⊓ (V ⊓ W y.1 (hV y.2)) ≤ _)
            (c y j) := by
      apply (key x.1 (hV x.2) ((V ⊓ W x.1 (hV x.2)) ⊓ (V ⊓ W y.1 (hV y.2))) inf_le_left).1
      have h1 := congrArg (resM M (inf_le_left :
        (V ⊓ W x.1 (hV x.2)) ⊓ (V ⊓ W y.1 (hV y.2)) ≤ _)) (hc x)
      have h2 := congrArg (resM M (inf_le_right :
        (V ⊓ W x.1 (hV x.2)) ⊓ (V ⊓ W y.1 (hV y.2)) ≤ _)) (hc y)
      rw [resM_linearCombination, resM_resM] at h1 h2
      simp only [resM_resM] at h1 h2
      exact h1.trans h2.symm
    choose b hb using fun j ↦ exists_resO_eq (fun x : V ↦ V ⊓ W x.1 (hV x.2))
      (fun _ ↦ inf_le_left) (fun x hx ↦ ⟨⟨x, hx⟩, hx, hxW x (hV hx)⟩) (fun x ↦ c x j)
      (fun x y ↦ congrFun (hcompat x y) j)
    refine ⟨b, resM_ext M fun x hx ↦ ⟨V ⊓ W x (hV hx), inf_le_left, ⟨hx, hxW x (hV hx)⟩, ?_⟩⟩
    rw [resM_linearCombination]
    simp only [resM_resM]
    rw [← hc ⟨x, hx⟩]
    congr 1
    funext j
    exact hb j ⟨x, hx⟩

end Frames

section Torsor

variable (S : Scheme.{u}) (n : ℕ)

/-- XI.5.3: the sheaf of groups `GL_n(𝒪_S)` on the topological space `S`,
`U ↦ GL_n(Γ(S, U))`. -/
noncomputable def GLnOpens : S.Opensᵒᵖ ⥤ GrpCat.{u} where
  obj U := GrpCat.of (GL (Fin n) Γ(S, U.unop))
  map f := GrpCat.ofHom (Matrix.GeneralLinearGroup.map (S.presheaf.map f).hom)
  map_id U := by
    refine GrpCat.hom_ext (MonoidHom.ext fun x ↦ Units.ext ?_)
    ext i j
    change (S.presheaf.map (𝟙 U)) ((x : Matrix _ _ _) i j) = (x : Matrix _ _ _) i j
    rw [S.presheaf.map_id]
    rfl
  map_comp f g := by
    refine GrpCat.hom_ext (MonoidHom.ext fun x ↦ Units.ext ?_)
    ext i j
    change (S.presheaf.map (f ≫ g)) ((x : Matrix _ _ _) i j) =
      (S.presheaf.map g) ((S.presheaf.map f) ((x : Matrix _ _ _) i j))
    rw [S.presheaf.map_comp]
    rfl

variable {S n}

/-- A section of `GL_n(𝒪_S)` over `U`, as an invertible matrix. -/
abbrev glOpensVal {U : S.Opensᵒᵖ} (g : (GLnOpens S n).obj U) : GL (Fin n) Γ(S, U.unop) := g

variable (M : S.Modules)

variable (n) in
/-- XI.5.3: the presheaf of frames of `n` sections of a Module `M`. -/
noncomputable def frameFunctor : S.Opensᵒᵖ ⥤ Type u where
  obj U := {s : Fin n → Γ(M, U.unop) // IsFrame M s}
  map {U V} f := ↾fun s ↦ ⟨fun i ↦ resM M (leOfHom f.unop) (s.1 i), s.2.res _⟩
  map_id U := by
    ext s i
    exact resM_rfl M (s.1 i)
  map_comp f g := by
    ext s i
    exact (resM_resM M (leOfHom f.unop) (leOfHom g.unop) (s.1 i)).symm

variable {M}

lemma frameFunctor_map_val {U V : S.Opensᵒᵖ} (f : U ⟶ V) (s : (frameFunctor n M).obj U)
    (i : Fin n) :
    ((frameFunctor n M).map f s).1 i = resM M (leOfHom f.unop) (s.1 i) :=
  rfl

variable (M n) in
/-- XI.5.3: frames glue. -/
lemma isSheaf_frameFunctor :
    Presieve.IsSheaf (Opens.grothendieckTopology S) (frameFunctor n M) := by
  intro U R hR x hx
  let ι := Σ V : S.Opens, {f : V ⟶ U // R f}
  let W : ι → S.Opens := fun i ↦ i.1
  have hW : ∀ i : ι, W i ≤ U := fun i ↦ leOfHom i.2.1
  have hcov : ∀ y ∈ U, ∃ i : ι, y ∈ W i := fun y hy ↦ by
    obtain ⟨V, f, hf, hyV⟩ := hR y hy
    exact ⟨⟨V, f, hf⟩, hyV⟩
  let xs : ∀ i : ι, (frameFunctor n M).obj (op (W i)) := fun i ↦ x i.2.1 i.2.2
  have hcompat (i j : ι) (k : Fin n) :
      resM M (inf_le_left : W i ⊓ W j ≤ W i) ((xs i).1 k) =
        resM M (inf_le_right : W i ⊓ W j ≤ W j) ((xs j).1 k) := by
    have := hx (homOfLE inf_le_left : W i ⊓ W j ⟶ W i) (homOfLE inf_le_right : W i ⊓ W j ⟶ W j)
      i.2.2 j.2.2 (Subsingleton.elim _ _)
    exact congrFun (congrArg Subtype.val this) k
  choose t ht using fun k ↦ exists_resM_eq M W hW hcov (fun i ↦ (xs i).1 k)
    (fun i j ↦ hcompat i j k)
  have htf : IsFrame M t := isFrame_of_locally fun y hy ↦ by
    obtain ⟨i, hi⟩ := hcov y hy
    refine ⟨W i, hW i, hi, ?_⟩
    have : (fun k ↦ resM M (hW i) (t k)) = (xs i).1 := funext fun k ↦ ht k i
    rw [this]
    exact (xs i).2
  refine ⟨⟨t, htf⟩, fun V f hf ↦ Subtype.ext (funext fun k ↦ ht k ⟨V, f, hf⟩),
    fun t' ht' ↦ Subtype.ext (funext fun k ↦ ?_)⟩
  refine resM_ext M fun y hy ↦ ?_
  obtain ⟨i, hi⟩ := hcov y hy
  refine ⟨W i, hW i, hi, ?_⟩
  rw [ht k i]
  exact congrFun (congrArg Subtype.val (ht' i.2.1 i.2.2)) k

/-- XI.5.3: the torsor of frames of a locally free Module `M` of rank `n`, under `GL_n(𝒪_S)`:
`g` acts on a frame `s` by `(g • s)ᵢ = ∑ⱼ (g⁻¹)ⱼᵢ sⱼ`. In terms of the isomorphism
`ψ : M|_U ≅ 𝒪_Uⁿ` with `ψ(sᵢ) = eᵢ`, this is `g • ψ = g ∘ ψ`: it is the torsor `Isom(M, 𝒪ⁿ)`. -/
noncomputable def frameTorsor (hM : IsLocallyFreeOfRank M n) :
    Torsor (Opens.grothendieckTopology S) (GLnOpens S n) where
  obj := frameFunctor n M
  isSheaf := isSheaf_frameFunctor n M
  smul U g s := ⟨tupleMul s.1 (((glOpensVal g)⁻¹ : GL (Fin n) Γ(S, U.unop)) :
    Matrix (Fin n) (Fin n) Γ(S, U.unop)), s.2.mulMatrix _⟩
  one_smul U s := Subtype.ext (by
    change tupleMul s.1 (((1 : GL (Fin n) Γ(S, U.unop))⁻¹ : GL (Fin n) Γ(S, U.unop)) :
      Matrix (Fin n) (Fin n) Γ(S, U.unop)) = s.1
    rw [inv_one, Units.val_one, tupleMul_one])
  mul_smul U g h s := Subtype.ext (by
    change tupleMul s.1 (((glOpensVal g * glOpensVal h)⁻¹ : GL (Fin n) Γ(S, U.unop)) :
      Matrix (Fin n) (Fin n) Γ(S, U.unop)) = tupleMul (tupleMul s.1 _) _
    rw [_root_.mul_inv_rev, Units.val_mul, tupleMul_mul])
  map_smul {U V} f g s := Subtype.ext (funext fun i ↦
    resM_tupleMul (leOfHom f.unop) s.1 _ i)
  existsUnique_smul U s t := by
    obtain ⟨g, hg, hg'⟩ := existsUnique_gl_tupleMul_eq s.2.bijective t.2.bijective
    exact ⟨g, Subtype.ext hg, fun g' h ↦ hg' g' (congrArg Subtype.val h)⟩
  locallyNonempty U := by
    refine ⟨(frameFunctor n M).nonemptySieve' U, fun x hx ↦ ?_, fun V f hf ↦ hf⟩
    obtain ⟨W, hxW, s, hs⟩ := hM x
    exact ⟨U ⊓ W, homOfLE inf_le_left,
      ⟨⟨fun i ↦ resM M inf_le_right (s i), hs.res _⟩⟩, hx, hxW⟩

lemma frameTorsor_smul_val (hM : IsLocallyFreeOfRank M n) {U : S.Opensᵒᵖ}
    (g : (GLnOpens S n).obj U) (s : (frameTorsor hM).obj.obj U) :
    (g • s).1 = tupleMul s.1 (((glOpensVal g)⁻¹ : GL (Fin n) Γ(S, U.unop)) :
      Matrix (Fin n) (Fin n) Γ(S, U.unop)) :=
  rfl

end Torsor

end SGA.SGA1.ExposeXI
