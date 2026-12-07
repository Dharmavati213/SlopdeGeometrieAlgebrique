/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeXIII.RigidTorsorAutomorphism
import SGA.SGA1.ExposeXIII.RigidTorsorTransition

/-!
# SGA 1, Exposé XIII, 4.3: rigidified torsors which agree near a point

* `RigidTorsor.exists_hom_mul`: near a point, a map of torsors `A ⟶ B` is a map of rigidified torsors, from `A` with the trivialization multiplied by an
  element of the group.
* `RigidTorsor.AgreeAt`: two rigidified torsors have a common restriction near a point. This relation is an equivalence, and is compatible with restrictions.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry Opposite
open AlgebraicGeometry.Scheme (SectionMap locConstGroup etaleRestrictTorsor)

-- See the comment in `SGA.Foundations.Etale.Functoriality`.
set_option backward.isDefEq.respectTransparency false

namespace SGA.SGA1.ExposeXIII

namespace RigidTorsor

variable {X S : Scheme.{u}} {f : X ⟶ S} {o : S ⟶ X} {ho : o ≫ f = 𝟙 S} {C : Type u} [Group C] {U V W : S.Etale}

section Mul

variable {a : V ⟶ U} {A : RigidTorsor ho C U} {B : RigidTorsor ho C V}

/-- A map of torsors changes the trivializations by a locally constant function. -/
theorem exists_τ_eq_mul {Θ : SectionMap (overMap f a) A.P.obj B.P.obj}
    (hΘ : SectionMap.IsEquivariant (G := locConstGroup (overEtale f U) C) (G' := locConstGroup (overEtale f V) C) (P := A.P) (P' := B.P)
      (lcMap C (overMap f a)) Θ) : ∃ ρ : LocallyConstant V.left C, ∀ {K : (overEtale f U).Etale} {M : (overEtale f V).Etale} {k : M.left ⟶ K.left}
    (hk : k ≫ K.hom = M.hom ≫ overMap f a) {N : V.left.Etale} {l : N.left ⟶ M.left} (hl : l ≫ M.hom = N.hom ≫ secAt ho V) {N' : U.left.Etale}
    (_ : N' = (Scheme.Etale.map a.left).obj N) (l' : N'.left ⟶ K.left) (hl' : l' ≫ K.hom = N'.hom ≫ secAt ho U) (i : N.left ⟶ N'.left)
    (_ : i ≫ N'.hom = N.hom ≫ a.left) (_ : i ≫ l' = l ≫ k) (x : A.P.obj.obj (op K)) (n : N.left),
      (show LocallyConstant N.left C from B.τ.app l hl (Θ.app k hk x)) n =
        (show LocallyConstant N'.left C from A.τ.app l' hl' x) (i n) * ρ (N.hom n) := by
  obtain ⟨ρ, hρ⟩ := exists_ratio hΘ
  refine ⟨ρ, fun {K M k} hk {N l} hl {N'} hN' l' hl' i hi hil x n ↦ ?_⟩
  subst hN'
  have e₁ : (show LocallyConstant N.left C from A.τ.app (V := (Scheme.Etale.map a.left).obj N) (l ≫ k) (secAt_comp a hk hl) x) n =
      (show LocallyConstant N.left C from A.τ.app (V := (Scheme.Etale.map a.left).obj N) l' hl' x) (i n) :=
    A.τ_congr (N := (Scheme.Etale.map a.left).obj N) (N' := (Scheme.Etale.map a.left).obj N)
      (MorphismProperty.Over.homMk i hi) l' hl' (l ≫ k) (secAt_comp a hk hl) hil x n
  refine Eq.trans ?_ (congrArg₂ (fun u v : C ↦ u * v) e₁ (hρ hk hl x n))
  exact (mul_inv_cancel_left _ _).symm

/-- Near a point, a map of torsors `A ⟶ B` is a map of rigidified torsors, from `A` with the trivialization multiplied by an element of the group. -/
theorem exists_hom_mul {Θ : SectionMap (overMap f a) A.P.obj B.P.obj}
    (hΘ : SectionMap.IsEquivariant (G := locConstGroup (overEtale f U) C) (G' := locConstGroup (overEtale f V) C) (P := A.P) (P' := B.P)
      (lcMap C (overMap f a)) Θ) (v : V.left) : ∃ (V' : S.Etale) (b : V' ⟶ V) (v' : V'.left) (z : C), b.left v' = v ∧
        Nonempty (Hom (b ≫ a) (A.mul z) (B.restrict b)) := by
  obtain ⟨ρ, hρ⟩ := exists_τ_eq_mul hΘ
  let O : V.left.Opens := ⟨ρ ⁻¹' {ρ v}, ρ.isLocallyConstant _⟩
  obtain ⟨v', hv'⟩ := mem_range_openEtaleι V O (w := v) rfl
  let V' := openEtale V O
  let b : V' ⟶ V := openEtaleι V O
  refine ⟨V', b, v', ρ v, hv', nonempty_hom_mul_of_forall (isEquivariant_comp_toRestrict hΘ b) ?_⟩
  intro K M k hk N l hl hl' x n
  let k₁ : M.left ⟶ ((Scheme.Etale.pullback (overMap f a)).obj K).left :=
    pullback.lift k (M.hom ≫ overMap f b) (by rw [hk, Category.assoc, overMap_comp])
  have hk₁ : k₁ ≫ pullback.fst K.hom (overMap f a) = k := pullback.lift_fst _ _ _
  have hk₂ : k₁ ≫ ((Scheme.Etale.pullback (overMap f a)).obj K).hom = M.hom ≫ overMap f b := pullback.lift_snd _ _ _
  have e₁ := congrArg (fun φ : LocallyConstant N.left C ↦ φ n) (τ_comp_toRestrict (B := B) (Θ := Θ) b k hk l hl x hk₁ hk₂)
  have hl₂ := secAt_comp b hk₂ hl
  have hl₃ : ((l ≫ k₁) ≫ pullback.fst K.hom (overMap f a)) ≫ K.hom = ((Scheme.Etale.map a.left).obj ((Scheme.Etale.map b.left).obj N)).hom ≫
      secAt ho U := by
    have h₁ : (l ≫ k₁) ≫ pullback.fst K.hom (overMap f a) = l ≫ k := by rw [Category.assoc, hk₁]
    rw [h₁, hl']
    exact congrArg (· ≫ secAt ho U) (Category.assoc _ _ _).symm
  have e₂ := hρ (K := K) (M := (Scheme.Etale.pullback (overMap f a)).obj K) (k := pullback.fst K.hom (overMap f a)) pullback.condition
    (N := (Scheme.Etale.map b.left).obj N) (l := l ≫ k₁) hl₂ rfl ((l ≫ k₁) ≫ pullback.fst K.hom (overMap f a)) hl₃ (𝟙 _) (Category.id_comp _)
    (Category.id_comp _) x n
  refine e₁.trans (e₂.trans ?_)
  have e₃ : ρ (((Scheme.Etale.map b.left).obj N).hom n) = ρ v :=
    (congrArg ρ (Scheme.Hom.comp_apply N.hom b.left n)).trans (openEtaleι_mem V O (N.hom n))
  rw [e₃]
  refine congrArg (· * ρ v) ?_
  exact congrArg (fun φ : LocallyConstant N.left C ↦ φ n) (A.τ_map_comp a b hl₃ hl' (by rw [Category.assoc, hk₁]) x)

end Mul

section Change

variable {a : V ⟶ U} {A : RigidTorsor ho C U} {B : RigidTorsor ho C V}

/-- A map along an equal map. -/
lemma Hom.nonempty_of_eq {a' : V ⟶ U} (h : a = a') (φ : Hom a A B) : Nonempty (Hom a' A B) := h ▸ ⟨φ⟩

/-- A map of rigidified torsors, if both trivializations are multiplied by `z`. -/
noncomputable def Hom.mul (φ : Hom a A B) (z : C) : Hom a (A.mul z) (B.mul z) where
  Θ := φ.Θ
  smul := φ.smul
  τ {_ _} k hk {N} l hl hl' x := congrArg (fun φ : LocallyConstant N.left C ↦ φ * LocallyConstant.const N.left z) (φ.τ k hk l hl hl' x)

/-- A map from `A`, with the trivialization multiplied twice. -/
noncomputable def Hom.ofMulMul {z z' z'' : C} (h : z * z' = z'') (φ : Hom a ((A.mul z).mul z') B) : Hom a (A.mul z'') B where
  Θ := φ.Θ
  smul := φ.smul
  τ {_ _} k hk {N} l hl hl' x := (φ.τ k hk l hl hl' x).trans (LocallyConstant.ext fun n ↦
    (mul_assoc ((show LocallyConstant N.left C from A.τ.app (V := (Scheme.Etale.map a.left).obj N) (l ≫ k) hl' x) n) z z').trans
      (congrArg (_ * ·) h))

/-- A map from `A`, with the trivialization multiplied by `1`. -/
noncomputable def Hom.ofMulOne (φ : Hom a (A.mul 1) B) : Hom a A B where
  Θ := φ.Θ
  smul := φ.smul
  τ {_ _} k hk {N} l hl hl' x := (φ.τ k hk l hl hl' x).trans (LocallyConstant.ext fun n ↦
    mul_one ((show LocallyConstant N.left C from A.τ.app (V := (Scheme.Etale.map a.left).obj N) (l ≫ k) hl' x) n))

end Change

section Agree

variable {U₁ U₂ U₃ N : S.Etale}

/-- Two rigidified torsors have a common restriction near a point. -/
def AgreeAt (a : N ⟶ U₁) (A : RigidTorsor ho C U₁) (b : N ⟶ U₂) (B : RigidTorsor ho C U₂) (n : N.left) : Prop :=
  ∃ (N' : S.Etale) (e : N' ⟶ N) (n' : N'.left), e.left n' = n ∧ ∃ D : RigidTorsor ho C N', Nonempty (Hom (e ≫ a) A D) ∧ Nonempty (Hom (e ≫ b) B D)

variable {a : N ⟶ U₁} {A : RigidTorsor ho C U₁} {b : N ⟶ U₂} {B : RigidTorsor ho C U₂} {c : N ⟶ U₃} {D : RigidTorsor ho C U₃} {n : N.left}

lemma AgreeAt.of_hom {E : RigidTorsor ho C N} (φ : Hom a A E) (ψ : Hom b B E) (n : N.left) : AgreeAt a A b B n :=
  ⟨N, 𝟙 N, n, rfl, E, φ.nonempty_of_eq (Category.id_comp a).symm, ψ.nonempty_of_eq (Category.id_comp b).symm⟩

lemma AgreeAt.refl (a : N ⟶ U₁) (A : RigidTorsor ho C U₁) (n : N.left) : AgreeAt a A a A n := .of_hom (A.toRestrict a) (A.toRestrict a) n

lemma AgreeAt.symm (h : AgreeAt a A b B n) : AgreeAt b B a A n := by
  obtain ⟨N', e, n', hn, E, φ, ψ⟩ := h
  exact ⟨N', e, n', hn, E, ψ, φ⟩

lemma AgreeAt.trans (h : AgreeAt a A b B n) (h' : AgreeAt b B c D n) : AgreeAt a A c D n := by
  obtain ⟨N₁, e₁, n₁, hn₁, E₁, ⟨φ₁⟩, ⟨ψ₁⟩⟩ := h
  obtain ⟨N₂, e₂, n₂, hn₂, E₂, ⟨φ₂⟩, ⟨ψ₂⟩⟩ := h'
  obtain ⟨N', s, s', z, hs, hz, hz'⟩ := Scheme.Etale.exists_fibreProd_of_left_eq e₁ e₂ n₁ n₂ (hn₁.trans hn₂.symm)
  obtain ⟨χ⟩ := exists_common_restriction ψ₁ φ₂ s s' (by rw [← Category.assoc, hs, Category.assoc])
  refine ⟨N', s ≫ e₁, z, ?_, E₁.restrict s, ?_, ?_⟩
  · exact (Scheme.Hom.comp_apply s.left e₁.left z).trans ((congrArg e₁.left hz).trans hn₁)
  · exact (φ₁.comp (E₁.toRestrict s)).nonempty_of_eq (Category.assoc _ _ _).symm
  · exact (ψ₂.comp χ).nonempty_of_eq (by rw [hs, Category.assoc])

lemma AgreeAt.precomp {N' : S.Etale} (e : N' ⟶ N) {n' : N'.left} (h : AgreeAt a A b B (e.left n')) : AgreeAt (e ≫ a) A (e ≫ b) B n' := by
  obtain ⟨N₁, e₁, n₁, hn₁, E₁, ⟨φ₁⟩, ⟨ψ₁⟩⟩ := h
  obtain ⟨N₂, s, s', z, hs, hz, hz'⟩ := Scheme.Etale.exists_fibreProd_of_left_eq e₁ e n₁ n' hn₁
  refine ⟨N₂, s', z, hz', E₁.restrict s, ?_, ?_⟩
  · exact (φ₁.comp (E₁.toRestrict s)).nonempty_of_eq (by rw [← Category.assoc, hs, Category.assoc])
  · exact (ψ₁.comp (E₁.toRestrict s)).nonempty_of_eq (by rw [← Category.assoc, hs, Category.assoc])

lemma AgreeAt.of_precomp {N' : S.Etale} (e : N' ⟶ N) {n' : N'.left} (h : AgreeAt (e ≫ a) A (e ≫ b) B n') : AgreeAt a A b B (e.left n') := by
  obtain ⟨N₁, e₁, n₁, hn₁, E₁, ⟨φ₁⟩, ⟨ψ₁⟩⟩ := h
  refine ⟨N₁, e₁ ≫ e, n₁, (Scheme.Hom.comp_apply _ _ _).trans (congrArg e.left hn₁), E₁, ?_, ?_⟩
  · exact φ₁.nonempty_of_eq (Category.assoc _ _ _).symm
  · exact ψ₁.nonempty_of_eq (Category.assoc _ _ _).symm

lemma AgreeAt.mul (h : AgreeAt a A b B n) (z : C) : AgreeAt a (A.mul z) b (B.mul z) n := by
  obtain ⟨N', e, n', hn, E, ⟨φ⟩, ⟨ψ⟩⟩ := h
  exact ⟨N', e, n', hn, E.mul z, ⟨φ.mul z⟩, ⟨ψ.mul z⟩⟩

lemma AgreeAt.mul_mul {z z' : C} (h : AgreeAt a (A.mul z) b (B.mul z') n) : AgreeAt a (A.mul (z * z'⁻¹)) b B n := by
  obtain ⟨N', e, n', hn, E, ⟨φ⟩, ⟨ψ⟩⟩ := h
  exact ⟨N', e, n', hn, E.mul z'⁻¹, ⟨(φ.mul z'⁻¹).ofMulMul rfl⟩, ⟨((ψ.mul z'⁻¹).ofMulMul (mul_inv_cancel z')).ofMulOne⟩⟩

lemma AgreeAt.of_mul_mul {z z' : C} (h : AgreeAt a (A.mul (z * z'⁻¹)) b B n) : AgreeAt a (A.mul z) b (B.mul z') n := by
  obtain ⟨N', e, n', hn, E, ⟨φ⟩, ⟨ψ⟩⟩ := h
  exact ⟨N', e, n', hn, E.mul z', ⟨(φ.mul z').ofMulMul (inv_mul_cancel_right z z')⟩, ⟨ψ.mul z'⟩⟩

/-- A rigidified torsor and its restriction. -/
lemma AgreeAt.of_restrict {N₁ : S.Etale} {d : N₁ ⟶ U₁} {A' : RigidTorsor ho C N₁} (φ : Hom d A A') (e : N ⟶ N₁) (n : N.left) :
    AgreeAt (e ≫ d) A e A' n := .of_hom (φ.comp (A'.toRestrict e)) (A'.toRestrict e) n

end Agree

section Common

/-- Finitely many étale neighbourhoods of a point have a common refinement. -/
lemma exists_common_nbhd {T : Scheme.{u}} {W : T.Etale} (w : W.left) {ι : Type u} [Finite ι] (V : ι → T.Etale) (a : ∀ i, V i ⟶ W) (v : ∀ i, (V i).left)
    (hv : ∀ i, (a i).left (v i) = w) : ∃ (Z : T.Etale) (d : Z ⟶ W) (c : ∀ i, Z ⟶ V i) (z : Z.left), d.left z = w ∧ ∀ i, c i ≫ a i = d := by
  revert V a v hv
  refine Finite.induction_empty_option (P := fun ι ↦ ∀ (V : ι → T.Etale) (a : ∀ i, V i ⟶ W) (v : ∀ i, (V i).left) (_ : ∀ i, (a i).left (v i) = w),
    ∃ (Z : T.Etale) (d : Z ⟶ W) (c : ∀ i, Z ⟶ V i) (z : Z.left), d.left z = w ∧ ∀ i, c i ≫ a i = d) ?_ ?_ ?_ ι
  · intro α β e h V a v hv
    obtain ⟨Z, d, c, z, hz, hd⟩ := h (fun i ↦ V (e i)) (fun i ↦ a (e i)) (fun i ↦ v (e i)) (fun i ↦ hv (e i))
    refine ⟨Z, d, fun i ↦ c (e.symm i) ≫ eqToHom (by rw [Equiv.apply_symm_apply]), z, hz, fun i ↦ ?_⟩
    obtain ⟨j, rfl⟩ := e.surjective i
    have h₁ : ∀ (k : α) (hk : k = j), (c k ≫ eqToHom (by rw [hk])) ≫ a (e j) = d := by
      rintro k rfl
      rw [eqToHom_refl, Category.comp_id, hd]
    exact h₁ _ (e.symm_apply_apply j)
  · intro V a v hv
    exact ⟨W, 𝟙 W, fun i ↦ i.elim, w, rfl, fun i ↦ i.elim⟩
  · intro α _ h V a v hv
    obtain ⟨Z, d, c, z, hz, hd⟩ := h (fun i ↦ V (some i)) (fun i ↦ a (some i)) (fun i ↦ v (some i)) (fun i ↦ hv (some i))
    obtain ⟨Z', p, q, z', hpq, hz', hz''⟩ := Scheme.Etale.exists_fibreProd_of_left_eq d (a none) z (v none) (hz.trans (hv none).symm)
    refine ⟨Z', p ≫ d, fun i ↦ Option.rec q (fun j ↦ p ≫ c j) i, z', ?_, fun i ↦ ?_⟩
    · exact (Scheme.Hom.comp_apply p.left d.left z').trans ((congrArg d.left hz').trans hz)
    · cases i with
      | none => exact hpq.symm
      | some j => exact (Category.assoc _ _ _).trans (congrArg (p ≫ ·) (hd j))

end Common

end RigidTorsor

end SGA.SGA1.ExposeXIII
