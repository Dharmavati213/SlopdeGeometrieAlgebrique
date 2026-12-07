/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.Etale.TorsorCech
import SGA.Foundations.Etale.TorsorReduction
import SGA.SGA1.ExposeXIII.RigidTorsorUnique

/-!
# SGA 1, Exposé XIII, 4.3: gluing rigidified torsors

Let `f : X ⟶ S` be `0`-acyclic, with a section. Let `A i` be rigidified torsors on `X ×_S U i`, for schemes `U i` étale over `S`, and `x i` a section of
`A i` over `W i`, étale over `X ×_S U i`. Suppose that, near each point of `U i ×_S U j`, the rigidified torsors `A i` and `A j` have a common restriction.

* `IsTransition`: the value at a point of the function `c` such that `x i = c • x j`, after the identification of `A i` and `A j`.
* `IsTransition.unique`: there is at most one value. (It exists: `exists_isTransition` in `RigidTorsorGluing`.)
-/

universe u

open CategoryTheory Limits AlgebraicGeometry Opposite
open AlgebraicGeometry.Scheme (SectionMap locConstGroup)

-- See the comment in `SGA.Foundations.Etale.Functoriality`.
set_option backward.isDefEq.respectTransparency false

namespace SGA.SGA1.ExposeXIII

namespace RigidTorsor

variable {X S : Scheme.{u}} {f : X ⟶ S} {o : S ⟶ X} {ho : o ≫ f = 𝟙 S} {C : Type u} [Group C]

/-- Two maps of rigidified torsors along equal maps are equal. -/
lemma Hom.app_eq_of_eq (hf : IsZeroAcyclic f) {U V : S.Etale} {a a' : V ⟶ U} (h : a = a') {A : RigidTorsor ho C U} {B : RigidTorsor ho C V}
    (φ : Hom a A B) (φ' : Hom a' A B) {K : (overEtale f U).Etale} {M : (overEtale f V).Etale} (k : M.left ⟶ K.left)
    (hk : k ≫ K.hom = M.hom ≫ overMap f a) (hk' : k ≫ K.hom = M.hom ≫ overMap f a') (x : A.P.obj.obj (op K)) :
    φ.Θ.app k hk x = φ'.Θ.app k hk' x := by
  subst h
  exact φ.app_eq hf φ' k hk x

/-- The difference of two sections, after a map of rigidified torsors. -/
lemma Hom.diff_app {U V : S.Etale} {a : V ⟶ U} {A : RigidTorsor ho C U} {B : RigidTorsor ho C V} (φ : Hom a A B) {K : (overEtale f U).Etale}
    {M : (overEtale f V).Etale} (k : M.left ⟶ K.left) (hk : k ≫ K.hom = M.hom ≫ overMap f a) (x y : A.P.obj.obj (op K)) (m : M.left) :
    (show LocallyConstant M.left C from B.P.diff (φ.Θ.app k hk x) (φ.Θ.app k hk y)) m =
      (show LocallyConstant K.left C from A.P.diff x y) (k m) := by
  have h : B.P.diff (φ.Θ.app k hk x) (φ.Θ.app k hk y) =
      (lcMap C (overMap f a)).gapp (G := locConstGroup (overEtale f U) C) (G' := locConstGroup (overEtale f V) C) k hk (A.P.diff x y) := by
    refine B.P.diff_eq_iff.2 ?_
    rw [← φ.smul k hk, A.P.diff_smul]
  exact congrArg (fun ψ : LocallyConstant M.left C ↦ ψ m) h

variable {I : Type u} {U : I → S.Etale} (A : ∀ i, RigidTorsor ho C (U i)) {W : ∀ i, (overEtale f (U i)).Etale}
  (x : ∀ i, (A i).P.obj.obj (op (W i)))

/-- The scheme `W i`, as an étale scheme over `X`. -/
noncomputable abbrev overX (W : ∀ i, (overEtale f (U i)).Etale) (i : I) : X.Etale := (Scheme.Etale.map (overProj f (U i))).obj (W i)

/-- The value at a point `t` of the function `c` such that `x i = c • x j` on `T`. -/
def IsTransition (i j : I) {T : X.Etale} (p : T ⟶ overX W i) (q : T ⟶ overX W j) (t : T.left) (c : C) : Prop :=
  ∃ (N : S.Etale) (a : N ⟶ U i) (b : N ⟶ U j) (B : RigidTorsor ho C N) (φ : Hom a (A i) B) (ψ : Hom b (A j) B) (M : (overEtale f N).Etale)
    (r : M.left ⟶ T.left) (_ : r ≫ T.hom = M.hom ≫ overProj f N) (hp : (r ≫ p.left) ≫ (W i).hom = M.hom ≫ overMap f a)
    (hq : (r ≫ q.left) ≫ (W j).hom = M.hom ≫ overMap f b) (m : M.left), r m = t ∧
      (show LocallyConstant M.left C from B.P.diff (ψ.Θ.app (r ≫ q.left) hq (x j)) (φ.Θ.app (r ≫ p.left) hp (x i))) m = c

/-- Two rigidified torsors with a common restriction, at two places with the same image, have a common restriction over the fibre product. -/
lemma exists_common_restriction {U₁ N N' : S.Etale} {a : N ⟶ U₁} {a' : N' ⟶ U₁} {A₁ : RigidTorsor ho C U₁} {B : RigidTorsor ho C N}
    {B' : RigidTorsor ho C N'} (φ : Hom a A₁ B) (φ' : Hom a' A₁ B') {N'' : S.Etale} (s : N'' ⟶ N) (s' : N'' ⟶ N') (h : s ≫ a = s' ≫ a') :
    Nonempty (Hom s' B' (B.restrict s)) := by
  have χ : Hom (s' ≫ a') A₁ (B.restrict s) := h ▸ φ.comp (B.toRestrict s)
  exact φ'.exists_lift χ

variable {A x}

/-- The value of the transition function is unique. -/
theorem IsTransition.unique (hf : IsZeroAcyclic f) {i j : I} {T : X.Etale} {p : T ⟶ overX W i} {q : T ⟶ overX W j} {t : T.left} {c c' : C}
    (h : IsTransition A x i j p q t c) (h' : IsTransition A x i j p q t c') : c = c' := by
  obtain ⟨N, a, b, B, φ, ψ, M, r, hr, hp, hq, m, hm, rfl⟩ := h
  obtain ⟨N', a', b', B', φ', ψ', M', r', hr', hp', hq', m', hm', rfl⟩ := h'
  -- the fibre products
  let e := Scheme.Etale.prodLift a b
  let e' := Scheme.Etale.prodLift a' b'
  let N'' := Scheme.Etale.fibreOver e e'
  let s : N'' ⟶ N := Scheme.Etale.fibreOverFst e e'
  let s' : N'' ⟶ N' := Scheme.Etale.fibreOverSnd e e'
  have hs : s ≫ e = s' ≫ e' := Scheme.Etale.fibreOver_condition e e'
  have hsa : s ≫ a = s' ≫ a' := by
    have h₁ := congrArg (· ≫ Scheme.Etale.fibreFst (U i) (U j)) hs
    simpa only [Category.assoc, e, e', Scheme.Etale.prodLift_fst] using h₁
  have hsb : s ≫ b = s' ≫ b' := by
    have h₁ := congrArg (· ≫ Scheme.Etale.fibreSnd (U i) (U j)) hs
    simpa only [Category.assoc, e, e', Scheme.Etale.prodLift_snd] using h₁
  obtain ⟨z, hz, hz'⟩ := Scheme.Pullback.exists_preimage_pullback (f := r) (g := r') m m' (hm.trans hm'.symm)
  let k : pullback r r' ⟶ M.left := pullback.fst r r'
  let k' : pullback r r' ⟶ M'.left := pullback.snd r r'
  have hkr : k ≫ r = k' ≫ r' := pullback.condition
  have hTe : Etale T.hom := T.prop
  have hMe : Etale (r ≫ T.hom) := by
    have : Etale M.hom := M.prop
    rw [hr]; infer_instance
  have hMe' : Etale (r' ≫ T.hom) := by
    have : Etale M'.hom := M'.prop
    rw [hr']; infer_instance
  have hre : Etale r := Etale.of_comp r T.hom
  have hre' : Etale r' := Etale.of_comp r' T.hom
  -- the map to `N''`
  let nM := M.hom ≫ overBase f N
  let nM' := M'.hom ≫ overBase f N'
  have hna : (k ≫ nM) ≫ a.left = (k' ≫ nM') ≫ a'.left := by
    have h₁ : M.hom ≫ overMap f a ≫ overBase f (U i) = (r ≫ p.left) ≫ (W i).hom ≫ overBase f (U i) := by rw [← Category.assoc, ← hp, Category.assoc]
    have h₂ : M'.hom ≫ overMap f a' ≫ overBase f (U i) = (r' ≫ p.left) ≫ (W i).hom ≫ overBase f (U i) := by
      rw [← Category.assoc, ← hp', Category.assoc]
    rw [overMap_base] at h₁ h₂
    simp only [nM, nM', Category.assoc]
    rw [h₁, h₂, Category.assoc, Category.assoc, reassoc_of% hkr]
  have hnb : (k ≫ nM) ≫ b.left = (k' ≫ nM') ≫ b'.left := by
    have h₁ : M.hom ≫ overMap f b ≫ overBase f (U j) = (r ≫ q.left) ≫ (W j).hom ≫ overBase f (U j) := by rw [← Category.assoc, ← hq, Category.assoc]
    have h₂ : M'.hom ≫ overMap f b' ≫ overBase f (U j) = (r' ≫ q.left) ≫ (W j).hom ≫ overBase f (U j) := by
      rw [← Category.assoc, ← hq', Category.assoc]
    rw [overMap_base] at h₁ h₂
    simp only [nM, nM', Category.assoc]
    rw [h₁, h₂, Category.assoc, Category.assoc, reassoc_of% hkr]
  have hne : (k ≫ nM) ≫ e.left = (k' ≫ nM') ≫ e'.left := by
    refine pullback.hom_ext (f := (U i).hom) (g := (U j).hom) ?_ ?_
    · have h₁ : e.left ≫ (Scheme.Etale.fibreFst (U i) (U j)).left = a.left := congrArg (fun ρ ↦ ρ.left) (Scheme.Etale.prodLift_fst a b)
      have h₂ : e'.left ≫ (Scheme.Etale.fibreFst (U i) (U j)).left = a'.left := congrArg (fun ρ ↦ ρ.left) (Scheme.Etale.prodLift_fst a' b')
      refine (Category.assoc _ _ _).trans ((congrArg ((k ≫ nM) ≫ ·) h₁).trans (hna.trans ?_))
      exact ((Category.assoc _ _ _).trans (congrArg ((k' ≫ nM') ≫ ·) h₂)).symm
    · have h₁ : e.left ≫ (Scheme.Etale.fibreSnd (U i) (U j)).left = b.left := congrArg (fun ρ ↦ ρ.left) (Scheme.Etale.prodLift_snd a b)
      have h₂ : e'.left ≫ (Scheme.Etale.fibreSnd (U i) (U j)).left = b'.left := congrArg (fun ρ ↦ ρ.left) (Scheme.Etale.prodLift_snd a' b')
      refine (Category.assoc _ _ _).trans ((congrArg ((k ≫ nM) ≫ ·) h₁).trans (hnb.trans ?_))
      exact ((Category.assoc _ _ _).trans (congrArg ((k' ≫ nM') ≫ ·) h₂)).symm
  let n'' : pullback r r' ⟶ N''.left := pullback.lift (k ≫ nM) (k' ≫ nM') hne
  have hn₁ : n'' ≫ s.left = k ≫ nM := pullback.lift_fst _ _ _
  have hn₂ : n'' ≫ s'.left = k' ≫ nM' := pullback.lift_snd _ _ _
  have hfac : n'' ≫ N''.hom = (k ≫ M.hom ≫ overProj f N) ≫ f := by
    rw [← MorphismProperty.Over.w s, reassoc_of% hn₁, Category.assoc, Category.assoc, Category.assoc]
    exact congrArg (fun ρ ↦ k ≫ M.hom ≫ ρ) pullback.condition
  let g : pullback r r' ⟶ overEtale f N'' := pullback.lift n'' (k ≫ M.hom ≫ overProj f N) hfac
  have hg₁ : g ≫ overBase f N'' = n'' := pullback.lift_fst _ _ _
  have hg₂ : g ≫ overProj f N'' = k ≫ M.hom ≫ overProj f N := pullback.lift_snd _ _ _
  have hge : Etale g := by
    have : Etale (g ≫ overProj f N'') := by rw [hg₂, ← hr]; infer_instance
    exact Etale.of_comp g (overProj f N'')
  let Q : (overEtale f N'').Etale := Scheme.Etale.mk g
  have hk : k ≫ M.hom = Q.hom ≫ overMap f s := by
    change k ≫ M.hom = g ≫ overMap f s
    apply pullback.hom_ext
    · change (k ≫ M.hom) ≫ overBase f N = (g ≫ overMap f s) ≫ overBase f N
      rw [Category.assoc, Category.assoc, overMap_base, reassoc_of% hg₁, hn₁]
    · change (k ≫ M.hom) ≫ overProj f N = (g ≫ overMap f s) ≫ overProj f N
      rw [Category.assoc, Category.assoc, overMap_proj, hg₂]
  have hk' : k' ≫ M'.hom = Q.hom ≫ overMap f s' := by
    change k' ≫ M'.hom = g ≫ overMap f s'
    apply pullback.hom_ext
    · change (k' ≫ M'.hom) ≫ overBase f N' = (g ≫ overMap f s') ≫ overBase f N'
      rw [Category.assoc, Category.assoc, overMap_base, reassoc_of% hg₁, hn₂]
    · change (k' ≫ M'.hom) ≫ overProj f N' = (g ≫ overMap f s') ≫ overProj f N'
      rw [Category.assoc, Category.assoc, overMap_proj, hg₂, ← hr, ← hr', reassoc_of% hkr]
  -- the two restrictions to `N''`
  obtain ⟨β'⟩ := exists_common_restriction φ φ' s s' hsa
  let β := B.toRestrict s
  have e₁ := β.diff_app (M := Q) k hk (ψ.Θ.app (r ≫ q.left) hq (x j)) (φ.Θ.app (r ≫ p.left) hp (x i)) z
  have e₂ := β'.diff_app (M := Q) k' hk' (ψ'.Θ.app (r' ≫ q.left) hq' (x j)) (φ'.Θ.app (r' ≫ p.left) hp' (x i)) z
  have hkp : (k ≫ r ≫ p.left) ≫ (W i).hom = Q.hom ≫ overMap f (s ≫ a) := by
    rw [Category.assoc, hp, reassoc_of% hk, overMap_comp]
  have hkp' : (k ≫ r ≫ p.left) ≫ (W i).hom = Q.hom ≫ overMap f (s' ≫ a') := by rw [← hsa]; exact hkp
  have hkq : (k ≫ r ≫ q.left) ≫ (W j).hom = Q.hom ≫ overMap f (s ≫ b) := by
    rw [Category.assoc, hq, reassoc_of% hk, overMap_comp]
  have hkq' : (k ≫ r ≫ q.left) ≫ (W j).hom = Q.hom ≫ overMap f (s' ≫ b') := by rw [← hsb]; exact hkq
  have d₁ : β.Θ.app (V := Q) k hk (φ.Θ.app (r ≫ p.left) hp (x i)) = β'.Θ.app (V := Q) k' hk' (φ'.Θ.app (r' ≫ p.left) hp' (x i)) := by
    refine (φ.Θ.comp_app β.Θ _ (overMap_comp f a s) (N := Q) (r ≫ p.left) hp k hk (k ≫ r ≫ p.left) hkp rfl (x i)).symm.trans ?_
    refine ((φ.comp β).app_eq_of_eq hf hsa (φ'.comp β') (M := Q) (k ≫ r ≫ p.left) hkp hkp' (x i)).trans ?_
    exact φ'.Θ.comp_app β'.Θ _ (overMap_comp f a' s') (N := Q) (r' ≫ p.left) hp' k' hk' (k ≫ r ≫ p.left) hkp' (by rw [reassoc_of% hkr]) (x i)
  have d₂ : β.Θ.app (V := Q) k hk (ψ.Θ.app (r ≫ q.left) hq (x j)) = β'.Θ.app (V := Q) k' hk' (ψ'.Θ.app (r' ≫ q.left) hq' (x j)) := by
    refine (ψ.Θ.comp_app β.Θ _ (overMap_comp f b s) (N := Q) (r ≫ q.left) hq k hk (k ≫ r ≫ q.left) hkq rfl (x j)).symm.trans ?_
    refine ((ψ.comp β).app_eq_of_eq hf hsb (ψ'.comp β') (M := Q) (k ≫ r ≫ q.left) hkq hkq' (x j)).trans ?_
    exact ψ'.Θ.comp_app β'.Θ _ (overMap_comp f b' s') (N := Q) (r' ≫ q.left) hq' k' hk' (k ≫ r ≫ q.left) hkq' (by rw [reassoc_of% hkr]) (x j)
  rw [d₁, d₂, e₂] at e₁
  rw [← hz, ← hz']
  exact e₁.symm

end RigidTorsor

end SGA.SGA1.ExposeXIII
