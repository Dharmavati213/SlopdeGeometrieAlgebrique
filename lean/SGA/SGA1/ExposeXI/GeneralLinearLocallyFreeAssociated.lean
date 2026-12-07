/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeXI.GeneralLinearLocallyFreeFrames

/-!
# SGA 1, Exposé XI.5.3: the locally free Module of rank `n` associated with a `GL_n(𝒪_S)`-torsor

The second half of the dictionary of XI.5.3 between locally free Modules of rank `n` and torsors
under the Zariski sheaf `GL_n(𝒪_S)`: from torsors to Modules.

For a torsor `P` under `GL_n(𝒪_S)`, the associated Module `P ×^{GL_n} 𝒪ⁿ` is built without
sheafification, as the sheaf of `GL_n`-equivariant morphisms `P ⟶ 𝒪ⁿ`: a section over `U` is a
family of maps `κ_V : P(V) → Γ(S, V)ⁿ` for `V ⊆ U`, compatible with restriction and with
`κ_V (g • p) = g κ_V(p)` (`assocModule`).

* `isFrame_assocBasis`: a section `p` of `P` over `U` gives the frame of `assocModule P` over `U`
  whose `i`-th member sends `q = g • p` to the `i`-th column of `g`;
* `isLocallyFreeOfRank_assocModule`: `assocModule P` is locally free of rank `n`;
* `toFrameTorsor`: `P` is isomorphic to the torsor of frames of `assocModule P`.
-/

universe u

open CategoryTheory Opposite AlgebraicGeometry TopologicalSpace Matrix

namespace SGA.SGA1.ExposeXI

variable {S : Scheme.{u}} {n : ℕ}

section Restriction

/-- Restriction of invertible matrices of functions to a smaller open subset. -/
noncomputable abbrev glRes {U V : S.Opens} (h : V ≤ U) :
    GL (Fin n) Γ(S, U) →* GL (Fin n) Γ(S, V) :=
  Matrix.GeneralLinearGroup.map (resO h)

lemma resO_mulVec {U V : S.Opens} (h : V ≤ U) (A : Matrix (Fin n) (Fin n) Γ(S, U))
    (v : Fin n → Γ(S, U)) (j : Fin n) :
    resO h ((A *ᵥ v) j) = ((A.map (resO h)) *ᵥ fun l ↦ resO h (v l)) j := by
  simp [Matrix.mulVec, dotProduct]

variable (P : Torsor (Opens.grothendieckTopology S) (GLnOpens S n))

/-- Restriction of sections of a torsor to a smaller open subset. -/
abbrev resP {U V : S.Opens} (h : V ≤ U) (p : P.obj.obj (op U)) : P.obj.obj (op V) :=
  P.obj.map (homOfLE h).op p

lemma resP_resP {U V W : S.Opens} (h : V ≤ U) (h' : W ≤ V) (p : P.obj.obj (op U)) :
    resP P h' (resP P h p) = resP P (h'.trans h) p := by
  change (P.obj.map (homOfLE h).op ≫ P.obj.map (homOfLE h').op) p = _
  rw [← Functor.map_comp]
  rfl

lemma resP_rfl {U : S.Opens} (p : P.obj.obj (op U)) : resP P le_rfl p = p := by
  change (P.obj.map (𝟙 (op U))) p = p
  rw [P.obj.map_id]
  rfl

lemma resP_smul {U V : S.Opens} (h : V ≤ U) (g : (GLnOpens S n).obj (op U))
    (p : P.obj.obj (op U)) :
    resP P h (g • p) = (show (GLnOpens S n).obj (op V) from glRes h (glOpensVal g)) •
      resP P h p :=
  P.map_smul' (homOfLE h).op g p

lemma glOpensVal_diff_resP {U V : S.Opens} (h : V ≤ U) (p q : P.obj.obj (op U)) :
    glOpensVal (P.diff (resP P h p) (resP P h q)) = glRes h (glOpensVal (P.diff p q)) :=
  (P.map_diff (homOfLE h).op p q).symm

end Restriction

section Module

variable (P : Torsor (Opens.grothendieckTopology S) (GLnOpens S n))

/-- Families of maps `P(V) → Γ(S, V)ⁿ` for `V ⊆ U`. They form a module over `Γ(S, U)`, a
function on `U` acting on `Γ(S, V)ⁿ` through its restriction to `V`. -/
def AssocPre (U : S.Opens) : Type u :=
  ∀ V : {V : S.Opens // V ≤ U}, P.obj.obj (op V.1) → Fin n → Γ(S, V.1)

variable {P} in
lemma AssocPre.ext {U : S.Opens} {κ κ' : AssocPre P U} (h : ∀ V p i, κ V p i = κ' V p i) :
    κ = κ' :=
  funext fun V ↦ funext fun p ↦ funext fun i ↦ h V p i

noncomputable instance (U : S.Opens) : AddCommGroup (AssocPre P U) :=
  inferInstanceAs (AddCommGroup
    (∀ V : {V : S.Opens // V ≤ U}, P.obj.obj (op V.1) → Fin n → Γ(S, V.1)))

noncomputable instance (U : S.Opens) : Module Γ(S, U) (AssocPre P U) where
  smul a κ := fun V p i ↦ resO V.2 a * κ V p i
  one_smul κ := AssocPre.ext fun V p i ↦ by
    change resO V.2 1 * κ V p i = κ V p i
    rw [map_one, one_mul]
  mul_smul a b κ := AssocPre.ext fun V p i ↦ by
    change resO V.2 (a * b) * κ V p i = resO V.2 a * (resO V.2 b * κ V p i)
    rw [map_mul, mul_assoc]
  smul_zero a := AssocPre.ext fun V p i ↦ by
    change resO V.2 a * 0 = 0
    rw [mul_zero]
  smul_add a κ κ' := AssocPre.ext fun V p i ↦ by
    change resO V.2 a * (κ V p i + κ' V p i) = resO V.2 a * κ V p i + resO V.2 a * κ' V p i
    rw [mul_add]
  add_smul a b κ := AssocPre.ext fun V p i ↦ by
    change resO V.2 (a + b) * κ V p i = resO V.2 a * κ V p i + resO V.2 b * κ V p i
    rw [map_add, add_mul]
  zero_smul κ := AssocPre.ext fun V p i ↦ by
    change resO V.2 0 * κ V p i = 0
    rw [map_zero, zero_mul]

/-- The sections over `U` of the Module associated with the torsor `P`: the families of maps
`κ_V : P(V) → Γ(S, V)ⁿ`, `V ⊆ U`, which are compatible with restriction and equivariant,
`κ_V (g • p) = g κ_V(p)`. -/
noncomputable def assocSubmodule (U : S.Opens) : Submodule Γ(S, U) (AssocPre P U) where
  carrier := {κ |
    (∀ (V W : S.Opens) (hV : V ≤ U) (hW : W ≤ V) (p : P.obj.obj (op V)) (i : Fin n),
      κ ⟨W, hW.trans hV⟩ (resP P hW p) i = resO hW (κ ⟨V, hV⟩ p i)) ∧
    ∀ (V : S.Opens) (hV : V ≤ U) (g : (GLnOpens S n).obj (op V)) (p : P.obj.obj (op V)),
      κ ⟨V, hV⟩ (g • p) =
        (glOpensVal g : Matrix (Fin n) (Fin n) Γ(S, V)) *ᵥ κ ⟨V, hV⟩ p}
  add_mem' := by
    rintro κ κ' ⟨h1, h2⟩ ⟨h1', h2'⟩
    refine ⟨fun V W hV hW p i ↦ ?_, fun V hV g p ↦ ?_⟩
    · change κ ⟨W, hW.trans hV⟩ (resP P hW p) i + κ' ⟨W, hW.trans hV⟩ (resP P hW p) i =
        resO hW (κ ⟨V, hV⟩ p i + κ' ⟨V, hV⟩ p i)
      rw [map_add, h1, h1']
    · change κ ⟨V, hV⟩ (g • p) + κ' ⟨V, hV⟩ (g • p) =
        (glOpensVal g : Matrix (Fin n) (Fin n) Γ(S, V)) *ᵥ (κ ⟨V, hV⟩ p + κ' ⟨V, hV⟩ p)
      rw [h2, h2', Matrix.mulVec_add]
  zero_mem' := by
    refine ⟨fun V W hV hW p i ↦ ?_, fun V hV g p ↦ ?_⟩
    · change (0 : Γ(S, W)) = resO hW (0 : Γ(S, V))
      rw [map_zero]
    · change (0 : Fin n → Γ(S, V)) =
        (glOpensVal g : Matrix (Fin n) (Fin n) Γ(S, V)) *ᵥ (0 : Fin n → Γ(S, V))
      rw [Matrix.mulVec_zero]
  smul_mem' := by
    rintro a κ ⟨h1, h2⟩
    refine ⟨fun V W hV hW p i ↦ ?_, fun V hV g p ↦ ?_⟩
    · change resO (hW.trans hV) a * κ ⟨W, hW.trans hV⟩ (resP P hW p) i =
        resO hW (resO hV a * κ ⟨V, hV⟩ p i)
      rw [map_mul, h1, resO_resO]
    · change resO hV a • κ ⟨V, hV⟩ (g • p) =
        (glOpensVal g : Matrix (Fin n) (Fin n) Γ(S, V)) *ᵥ (resO hV a • κ ⟨V, hV⟩ p)
      rw [h2, Matrix.mulVec_smul]

/-- Restriction of sections of the associated Module. -/
noncomputable def assocRestrict {U U' : S.Opens} (h : U' ≤ U) :
    assocSubmodule P U →+ assocSubmodule P U' where
  toFun κ := ⟨fun V p ↦ κ.1 ⟨V.1, V.2.trans h⟩ p,
    fun V W hV hW p i ↦ κ.2.1 V W (hV.trans h) hW p i, fun V hV g p ↦ κ.2.2 V (hV.trans h) g p⟩
  map_zero' := rfl
  map_add' _ _ := rfl

/-- The presheaf of abelian groups underlying the Module associated with `P`. -/
noncomputable def assocPresheaf : S.Opensᵒᵖ ⥤ Ab.{u} where
  obj U := AddCommGrpCat.of (assocSubmodule P U.unop)
  map f := AddCommGrpCat.ofHom (assocRestrict P (leOfHom f.unop))
  map_id U := by
    ext κ
    rfl
  map_comp f g := by
    ext κ
    rfl

noncomputable instance (X : S.Opensᵒᵖ) :
    Module (S.ringCatSheaf.obj.obj X) ((assocPresheaf P).obj X) :=
  inferInstanceAs (Module Γ(S, X.unop) (assocSubmodule P X.unop))

lemma assocPresheaf_map_smul ⦃X Y : S.Opensᵒᵖ⦄ (f : X ⟶ Y) (r : S.ringCatSheaf.obj.obj X)
    (m : (assocPresheaf P).obj X) :
    (assocPresheaf P).map f (r • m) = S.ringCatSheaf.obj.map f r • (assocPresheaf P).map f m := by
  refine Subtype.ext (AssocPre.ext fun V p i ↦ ?_)
  change resO (V.2.trans (leOfHom f.unop)) (show Γ(S, X.unop) from r) *
    (show assocSubmodule P X.unop from m).1 ⟨V.1, V.2.trans (leOfHom f.unop)⟩ p i =
    resO V.2 (resO (leOfHom f.unop) (show Γ(S, X.unop) from r)) *
      (show assocSubmodule P X.unop from m).1 ⟨V.1, V.2.trans (leOfHom f.unop)⟩ p i
  rw [resO_resO]

end Module

section Sheaf

variable (P : Torsor (Opens.grothendieckTopology S) (GLnOpens S n))

/-- Sections of the Module associated with `P` glue. -/
lemma isSheaf_assocPresheaf : TopCat.Presheaf.IsSheaf (assocPresheaf P) := by
  rw [TopCat.Presheaf.isSheaf_iff_isSheafUniqueGluing]
  intro ι U sf hsf
  let κ : ∀ i, assocSubmodule P (U i) := sf
  have hκ (i k : ι) (T : S.Opens) (hi : T ≤ U i) (hk : T ≤ U k) (p : P.obj.obj (op T)) :
      (κ i).1 ⟨T, hi⟩ p = (κ k).1 ⟨T, hk⟩ p :=
    congrArg (fun z : assocSubmodule P (U i ⊓ U k) ↦ z.1 ⟨T, le_inf hi hk⟩ p) (hsf i k)
  have key (V : S.Opens) (hV : V ≤ iSup U) (p : P.obj.obj (op V)) (j : Fin n) :
      ∃ a : Γ(S, V), ∀ i, resO (inf_le_left : V ⊓ U i ≤ V) a =
        (κ i).1 ⟨V ⊓ U i, inf_le_right⟩ (resP P inf_le_left p) j := by
    refine exists_resO_eq (fun i ↦ V ⊓ U i) (fun _ ↦ inf_le_left) (fun x hx ↦ ?_) _ fun i k ↦ ?_
    · obtain ⟨i, hi⟩ := Opens.mem_iSup.1 (hV hx)
      exact ⟨i, hx, hi⟩
    · rw [← (κ i).2.1 _ _ inf_le_right inf_le_left, ← (κ k).2.1 _ _ inf_le_right inf_le_right,
        resP_resP, resP_resP]
      exact congrFun (hκ i k _ _ _ _) j
  choose a ha using key
  have hloc (V : S.Opens) (hV : V ≤ iSup U) (b b' : Γ(S, V))
      (h : ∀ i, resO (inf_le_left : V ⊓ U i ≤ V) b = resO inf_le_left b') : b = b' :=
    resO_ext fun x hx ↦ by
      obtain ⟨i, hi⟩ := Opens.mem_iSup.1 (hV hx)
      exact ⟨V ⊓ U i, inf_le_left, ⟨hx, hi⟩, h i⟩
  have ha' (i : ι) (V : S.Opens) (hV : V ≤ U i) (p : P.obj.obj (op V)) (j : Fin n) :
      a V (hV.trans (le_iSup U i)) p j = (κ i).1 ⟨V, hV⟩ p j := by
    refine resO_ext fun x hx ↦ ⟨V ⊓ U i, inf_le_left, ⟨hx, hV hx⟩, ?_⟩
    rw [ha, (κ i).2.1 V (V ⊓ U i) hV inf_le_left p j]
  have h1 (V W : S.Opens) (hV : V ≤ iSup U) (hW : W ≤ V) (p : P.obj.obj (op V)) (i : Fin n) :
      a W (hW.trans hV) (resP P hW p) i = resO hW (a V hV p i) := by
    refine hloc W (hW.trans hV) _ _ fun k ↦ ?_
    have e : resO (inf_le_left : W ⊓ U k ≤ W) (resO hW (a V hV p i)) =
        resO (inf_le_inf_right (U k) hW) (resO (inf_le_left : V ⊓ U k ≤ V) (a V hV p i)) := by
      rw [resO_resO, resO_resO]
    rw [ha, e, ha, ← (κ k).2.1 (V ⊓ U k) (W ⊓ U k) inf_le_right (inf_le_inf_right (U k) hW),
      resP_resP, resP_resP]
  have h2 (V : S.Opens) (hV : V ≤ iSup U) (g : (GLnOpens S n).obj (op V))
      (p : P.obj.obj (op V)) :
      a V hV (g • p) = (glOpensVal g : Matrix (Fin n) (Fin n) Γ(S, V)) *ᵥ a V hV p := by
    funext j
    refine hloc V hV _ _ fun k ↦ ?_
    rw [ha, resO_mulVec, resP_smul, (κ k).2.2]
    simp only [ha]
    rfl
  refine ⟨(⟨fun V p ↦ a V.1 V.2 p, h1, h2⟩ : assocSubmodule P (iSup U)), fun i ↦ ?_,
    fun s' hs' ↦ ?_⟩
  · exact Subtype.ext (AssocPre.ext fun V p j ↦ ha' i V.1 V.2 p j)
  · let s'' : assocSubmodule P (iSup U) := s'
    change s'' = _
    refine Subtype.ext (AssocPre.ext fun V p j ↦ hloc V.1 V.2 _ _ fun k ↦ ?_)
    change resO _ (s''.1 V p j) = resO _ (a V.1 V.2 p j)
    rw [ha, ← s''.2.1 V.1 (V.1 ⊓ U k) V.2 inf_le_left p j]
    exact congrArg (fun z : assocSubmodule P (U k) ↦
      z.1 ⟨V.1 ⊓ U k, inf_le_right⟩ (resP P inf_le_left p) j) (hs' k)

/-- XI.5.3: the Module associated with a torsor `P` under `GL_n(𝒪_S)`, the twist of `𝒪_Sⁿ` by
`P`: its sections over `U` are the `GL_n`-equivariant morphisms `P|_U ⟶ 𝒪_Uⁿ`. -/
noncomputable def assocModule : S.Modules :=
  SheafOfModules.mk (PresheafOfModules.ofPresheaf (R := S.ringCatSheaf.obj) (assocPresheaf P)
    (assocPresheaf_map_smul P)) (isSheaf_assocPresheaf P)

end Sheaf

section Evaluation

variable {P : Torsor (Opens.grothendieckTopology S) (GLnOpens S n)} {U : S.Opens}

/-- The value of a section `κ` of the associated Module at a section `p` of the torsor over a
smaller open subset. -/
def assocEv (κ : Γ(assocModule P, U)) (V : S.Opens) (hV : V ≤ U) (p : P.obj.obj (op V)) :
    Fin n → Γ(S, V) :=
  (show assocSubmodule P U from κ).1 ⟨V, hV⟩ p

lemma assocEv_resP (κ : Γ(assocModule P, U)) (V W : S.Opens) (hV : V ≤ U) (hW : W ≤ V)
    (p : P.obj.obj (op V)) (i : Fin n) :
    assocEv κ W (hW.trans hV) (resP P hW p) i = resO hW (assocEv κ V hV p i) :=
  (show assocSubmodule P U from κ).2.1 V W hV hW p i

lemma assocEv_torsor_smul (κ : Γ(assocModule P, U)) (V : S.Opens) (hV : V ≤ U)
    (g : (GLnOpens S n).obj (op V)) (p : P.obj.obj (op V)) :
    assocEv κ V hV (g • p) =
      (glOpensVal g : Matrix (Fin n) (Fin n) Γ(S, V)) *ᵥ assocEv κ V hV p :=
  (show assocSubmodule P U from κ).2.2 V hV g p

lemma assocEv_add (κ κ' : Γ(assocModule P, U)) (V : S.Opens) (hV : V ≤ U)
    (p : P.obj.obj (op V)) :
    assocEv (κ + κ') V hV p = assocEv κ V hV p + assocEv κ' V hV p :=
  rfl

lemma assocEv_zero (V : S.Opens) (hV : V ≤ U) (p : P.obj.obj (op V)) :
    assocEv (0 : Γ(assocModule P, U)) V hV p = 0 :=
  rfl

lemma assocEv_smul (a : Γ(S, U)) (κ : Γ(assocModule P, U)) (V : S.Opens) (hV : V ≤ U)
    (p : P.obj.obj (op V)) :
    assocEv (a • κ) V hV p = resO hV a • assocEv κ V hV p :=
  rfl

lemma assocEv_resM {U' : S.Opens} (h : U' ≤ U) (κ : Γ(assocModule P, U)) (V : S.Opens)
    (hV : V ≤ U') (p : P.obj.obj (op V)) :
    assocEv (resM (assocModule P) h κ) V hV p = assocEv κ V (hV.trans h) p :=
  rfl

lemma assocEv_ext {κ κ' : Γ(assocModule P, U)}
    (h : ∀ (V : S.Opens) (hV : V ≤ U) (p : P.obj.obj (op V)),
      assocEv κ V hV p = assocEv κ' V hV p) : κ = κ' :=
  Subtype.ext (AssocPre.ext fun V p i ↦ congrFun (h V.1 V.2 p) i)

/-- Constructor for sections of the associated Module. -/
def assocMk (f : ∀ V : S.Opens, V ≤ U → P.obj.obj (op V) → Fin n → Γ(S, V))
    (h1 : ∀ (V W : S.Opens) (hV : V ≤ U) (hW : W ≤ V) (p : P.obj.obj (op V)) (i : Fin n),
      f W (hW.trans hV) (resP P hW p) i = resO hW (f V hV p i))
    (h2 : ∀ (V : S.Opens) (hV : V ≤ U) (g : (GLnOpens S n).obj (op V)) (p : P.obj.obj (op V)),
      f V hV (g • p) = (glOpensVal g : Matrix (Fin n) (Fin n) Γ(S, V)) *ᵥ f V hV p) :
    Γ(assocModule P, U) :=
  (⟨fun V p ↦ f V.1 V.2 p, h1, h2⟩ : assocSubmodule P U)

lemma assocEv_sum {ι : Type*} (t : Finset ι) (κ : ι → Γ(assocModule P, U)) (V : S.Opens)
    (hV : V ≤ U) (p : P.obj.obj (op V)) :
    assocEv (∑ i ∈ t, κ i) V hV p = ∑ i ∈ t, assocEv (κ i) V hV p :=
  map_sum (⟨⟨fun κ ↦ assocEv κ V hV p, assocEv_zero V hV p⟩,
    fun κ κ' ↦ assocEv_add κ κ' V hV p⟩ : Γ(assocModule P, U) →+ (Fin n → Γ(S, V))) κ t

lemma assocEv_linearCombination (s : Fin n → Γ(assocModule P, U)) (c : Fin n → Γ(S, U))
    (V : S.Opens) (hV : V ≤ U) (p : P.obj.obj (op V)) :
    assocEv (Fintype.linearCombination Γ(S, U) s c) V hV p =
      ∑ i, resO hV (c i) • assocEv (s i) V hV p := by
  rw [Fintype.linearCombination_apply, assocEv_sum]
  rfl

end Evaluation

section Basis

variable {P : Torsor (Opens.grothendieckTopology S) (GLnOpens S n)} {U : S.Opens}

/-- The frame of the associated Module attached to a section `p` of the torsor: its `i`-th
member sends `q = g • p` to the `i`-th column of `g`. -/
noncomputable def assocBasis (p : P.obj.obj (op U)) (i : Fin n) : Γ(assocModule P, U) :=
  assocMk (fun V hV q j ↦
      (glOpensVal (P.diff (resP P hV p) q) : Matrix (Fin n) (Fin n) Γ(S, V)) j i)
    (fun V W hV hW q j ↦ by
      rw [← resP_resP P hV hW p, glOpensVal_diff_resP]
      rfl)
    (fun V hV g q ↦ by
      funext j
      rw [Torsor.diff_smul_right]
      rfl)

lemma assocEv_assocBasis (p : P.obj.obj (op U)) (i : Fin n) (V : S.Opens) (hV : V ≤ U)
    (q : P.obj.obj (op V)) :
    assocEv (assocBasis p i) V hV q = fun j ↦
      (glOpensVal (P.diff (resP P hV p) q) : Matrix (Fin n) (Fin n) Γ(S, V)) j i :=
  rfl

lemma resM_assocBasis {V : S.Opens} (h : V ≤ U) (p : P.obj.obj (op U)) (i : Fin n) :
    resM (assocModule P) h (assocBasis p i) = assocBasis (resP P h p) i :=
  assocEv_ext fun W hW q ↦ by
    rw [assocEv_resM, assocEv_assocBasis, assocEv_assocBasis, resP_resP]

lemma assocEv_linearCombination_assocBasis (p : P.obj.obj (op U)) (c : Fin n → Γ(S, U))
    (V : S.Opens) (hV : V ≤ U) (q : P.obj.obj (op V)) :
    assocEv (Fintype.linearCombination Γ(S, U) (assocBasis p) c) V hV q =
      (glOpensVal (P.diff (resP P hV p) q) : Matrix (Fin n) (Fin n) Γ(S, V)) *ᵥ
        fun i ↦ resO hV (c i) := by
  rw [assocEv_linearCombination]
  funext j
  simp only [assocEv_assocBasis, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec,
    dotProduct]
  exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _

lemma bijective_linearCombination_assocBasis (p : P.obj.obj (op U)) :
    Function.Bijective (Fintype.linearCombination Γ(S, U) (assocBasis p)) := by
  have hev (c : Fin n → Γ(S, U)) :
      assocEv (Fintype.linearCombination Γ(S, U) (assocBasis p) c) U le_rfl p = c := by
    rw [assocEv_linearCombination_assocBasis, resP_rfl, Torsor.diff_self]
    simp only [resO_rfl]
    exact Matrix.one_mulVec c
  refine ⟨fun c c' h ↦ ?_, fun κ ↦ ⟨assocEv κ U le_rfl p, assocEv_ext fun V hV q ↦ ?_⟩⟩
  · rw [← hev c, ← hev c', h]
  · rw [assocEv_linearCombination_assocBasis]
    have hq : q = P.diff (resP P hV p) q • resP P hV p := (P.diff_smul _ _).symm
    conv_rhs => rw [hq, assocEv_torsor_smul]
    congr 1
    funext i
    exact (assocEv_resP κ U V le_rfl hV p i).symm

/-- XI.5.3: a section of the torsor `P` over `U` defines a frame of the associated Module over
`U`. -/
theorem isFrame_assocBasis (p : P.obj.obj (op U)) :
    IsFrame (assocModule P) (assocBasis p) := by
  intro V h
  have e : (fun i ↦ resM (assocModule P) h (assocBasis p i)) = assocBasis (resP P h p) :=
    funext fun i ↦ resM_assocBasis h p i
  rw [e]
  exact bijective_linearCombination_assocBasis (resP P h p)

variable (P) in
/-- XI.5.3: the Module associated with a torsor under `GL_n(𝒪_S)` is locally free of rank
`n`. -/
theorem isLocallyFreeOfRank_assocModule : IsLocallyFreeOfRank (assocModule P) n := fun x ↦ by
  obtain ⟨R, hR, hne⟩ := P.locallyNonempty ⊤
  obtain ⟨V, f, hf, hxV⟩ := hR x trivial
  obtain ⟨p⟩ := hne f hf
  exact ⟨V, hxV, assocBasis p, isFrame_assocBasis p⟩

variable (P) in
/-- XI.5.3: a torsor `P` under `GL_n(𝒪_S)` is the torsor of frames of its associated Module. -/
noncomputable def toFrameTorsor : P ⟶ frameTorsor (isLocallyFreeOfRank_assocModule P) where
  hom :=
    { app U := ↾fun p ↦ ⟨assocBasis p, isFrame_assocBasis p⟩
      naturality U V f := by
        ext p
        apply Subtype.ext
        funext i
        exact (resM_assocBasis (leOfHom f.unop) p i).symm }
  map_smul U g p := Subtype.ext (funext fun i ↦ assocEv_ext fun V hV q ↦ by
    change assocEv (assocBasis (g • p) i) V hV q = assocEv (tupleMul (assocBasis p)
      (((glOpensVal g)⁻¹ : GL (Fin n) Γ(S, U.unop)) : Matrix (Fin n) (Fin n) Γ(S, U.unop)) i)
      V hV q
    rw [tupleMul_apply, assocEv_linearCombination]
    funext j
    simp only [assocEv_assocBasis, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [resP_smul, Torsor.diff_smul_left]
    refine Eq.trans (?_ : _ = ∑ l,
      (glOpensVal (P.diff (resP P hV p) q) : Matrix (Fin n) (Fin n) Γ(S, V)) j l *
        resO hV ((((glOpensVal g)⁻¹ : GL (Fin n) Γ(S, U.unop)) :
          Matrix (Fin n) (Fin n) Γ(S, U.unop)) l i))
      (Finset.sum_congr rfl fun l _ ↦ mul_comm _ _)
    rfl)

end Basis

end SGA.SGA1.ExposeXI
