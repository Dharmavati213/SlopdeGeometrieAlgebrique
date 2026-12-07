/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeXIII.RigidTorsorTransition

/-!
# SGA 1, Exposé XIII, 4.3: gluing rigidified torsors, continued

* `IsTransition.trans`, `IsTransition.precomp`: the transition functions form a cocycle.
* `exists_gluing`: let `S₁` be étale over `S`, and `A i` rigidified torsors on `X ×_S U i`, for schemes `U i` étale over `S₁`. If they agree locally on
  the fibre products `U i ×_{S₁} U j`, they come from a torsor on `X ×_S S₁`.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry Opposite
open AlgebraicGeometry.Scheme (SectionMap locConstGroup isSheaf_locConstGroup etaleRestrictTorsor)

-- See the comment in `SGA.Foundations.Etale.Functoriality`.
set_option backward.isDefEq.respectTransparency false

namespace SGA.SGA1.ExposeXIII

namespace RigidTorsor

variable {X S : Scheme.{u}} {f : X ⟶ S} {o : S ⟶ X} {ho : o ≫ f = 𝟙 S} {C : Type u} [Group C]

section Etale

/-- A common étale scheme over two étale schemes `M ⟶ X ×_S N` and `M' ⟶ X ×_S N'` with maps to an étale scheme `T` over `X`. -/
lemma exists_common_etale {N N' K₀ : S.Etale} (e : N ⟶ K₀) (e' : N' ⟶ K₀) {M : (overEtale f N).Etale} {M' : (overEtale f N').Etale} {T : X.Etale}
    (r : M.left ⟶ T.left) (hr : r ≫ T.hom = M.hom ≫ overProj f N) (r' : M'.left ⟶ T.left) (hr' : r' ≫ T.hom = M'.hom ≫ overProj f N')
    (he : ∀ {L : Scheme.{u}} (k : L ⟶ M.left) (k' : L ⟶ M'.left), k ≫ r = k' ≫ r' →
      (k ≫ M.hom ≫ overBase f N) ≫ e.left = (k' ≫ M'.hom ≫ overBase f N') ≫ e'.left) (m : M.left) (m' : M'.left) (hm : r m = r' m') :
    ∃ (Q : (overEtale f (Scheme.Etale.fibreOver e e')).Etale) (k : Q.left ⟶ M.left) (k' : Q.left ⟶ M'.left) (z : Q.left),
      k ≫ M.hom = Q.hom ≫ overMap f (Scheme.Etale.fibreOverFst e e') ∧ k' ≫ M'.hom = Q.hom ≫ overMap f (Scheme.Etale.fibreOverSnd e e') ∧
        k ≫ r = k' ≫ r' ∧ k z = m ∧ k' z = m' := by
  let N'' := Scheme.Etale.fibreOver e e'
  let s : N'' ⟶ N := Scheme.Etale.fibreOverFst e e'
  let s' : N'' ⟶ N' := Scheme.Etale.fibreOverSnd e e'
  obtain ⟨z, hz, hz'⟩ := Scheme.Pullback.exists_preimage_pullback (f := r) (g := r') m m' hm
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
  let n'' : pullback r r' ⟶ N''.left := pullback.lift (k ≫ M.hom ≫ overBase f N) (k' ≫ M'.hom ≫ overBase f N') (he k k' hkr)
  have hn₁ : n'' ≫ s.left = k ≫ M.hom ≫ overBase f N := pullback.lift_fst _ _ _
  have hn₂ : n'' ≫ s'.left = k' ≫ M'.hom ≫ overBase f N' := pullback.lift_snd _ _ _
  have hfac : n'' ≫ N''.hom = (k ≫ M.hom ≫ overProj f N) ≫ f := by
    rw [← MorphismProperty.Over.w s, reassoc_of% hn₁, Category.assoc, Category.assoc]
    exact congrArg (fun ρ ↦ k ≫ M.hom ≫ ρ) pullback.condition
  let g : pullback r r' ⟶ overEtale f N'' := pullback.lift n'' (k ≫ M.hom ≫ overProj f N) hfac
  have hg₁ : g ≫ overBase f N'' = n'' := pullback.lift_fst _ _ _
  have hg₂ : g ≫ overProj f N'' = k ≫ M.hom ≫ overProj f N := pullback.lift_snd _ _ _
  have hge : Etale g := by
    have : Etale (g ≫ overProj f N'') := by rw [hg₂, ← hr]; infer_instance
    exact Etale.of_comp g (overProj f N'')
  refine ⟨Scheme.Etale.mk g, k, k', z, ?_, ?_, hkr, hz, hz'⟩
  · change k ≫ M.hom = g ≫ overMap f s
    apply pullback.hom_ext
    · change (k ≫ M.hom) ≫ overBase f N = (g ≫ overMap f s) ≫ overBase f N
      rw [Category.assoc, Category.assoc, overMap_base, reassoc_of% hg₁, hn₁]
    · change (k ≫ M.hom) ≫ overProj f N = (g ≫ overMap f s) ≫ overProj f N
      rw [Category.assoc, Category.assoc, overMap_proj, hg₂]
  · change k' ≫ M'.hom = g ≫ overMap f s'
    apply pullback.hom_ext
    · change (k' ≫ M'.hom) ≫ overBase f N' = (g ≫ overMap f s') ≫ overBase f N'
      rw [Category.assoc, Category.assoc, overMap_base, reassoc_of% hg₁, hn₂]
    · change (k' ≫ M'.hom) ≫ overProj f N' = (g ≫ overMap f s') ≫ overProj f N'
      rw [Category.assoc, Category.assoc, overMap_proj, hg₂, ← hr, ← hr', reassoc_of% hkr]

end Etale

variable {I : Type u} {U : I → S.Etale} {A : ∀ i, RigidTorsor ho C (U i)} {W : ∀ i, (overEtale f (U i)).Etale}
  {x : ∀ i, (A i).P.obj.obj (op (W i))}

/-- The map from an étale scheme over `X` to `U i`. -/
noncomputable def toBase {i : I} {T : X.Etale} (p : T ⟶ overX W i) : T.left ⟶ (U i).left := p.left ≫ (W i).hom ≫ overBase f (U i)

lemma toBase_hom {i : I} {T : X.Etale} (p : T ⟶ overX W i) : toBase p ≫ (U i).hom = T.hom ≫ f := by
  have h₁ : p.left ≫ (W i).hom ≫ overProj f (U i) = T.hom := MorphismProperty.Over.w p
  rw [← h₁]
  simp only [toBase, Category.assoc]
  exact congrArg (fun ρ ↦ p.left ≫ (W i).hom ≫ ρ) pullback.condition

/-- A map from an étale scheme over `X ×_S N` to `T` gives the base map. -/
lemma comp_toBase {i : I} {T : X.Etale} (p : T ⟶ overX W i) {N : S.Etale} {a : N ⟶ U i} {M : (overEtale f N).Etale} {r : M.left ⟶ T.left}
    (hp : (r ≫ p.left) ≫ (W i).hom = M.hom ≫ overMap f a) : r ≫ toBase p = (M.hom ≫ overBase f N) ≫ a.left := by
  have h₁ : ((r ≫ p.left) ≫ (W i).hom) ≫ overBase f (U i) = (M.hom ≫ overMap f a) ≫ overBase f (U i) := by rw [hp]
  rw [Category.assoc M.hom, overMap_base] at h₁
  simpa only [toBase, Category.assoc] using h₁

variable {S₁ : S.Etale} (γ : ∀ i, U i ⟶ S₁)

/-- The condition that the rigidified torsors `A i` agree locally on the fibre products `U i ×_{S₁} U j`. -/
def AgreeLocally (A : ∀ i, RigidTorsor ho C (U i)) : Prop :=
  ∀ (i j : I) (M : S.Etale) (a : M ⟶ U i) (b : M ⟶ U j), a ≫ γ i = b ≫ γ j → ∀ m : M.left, ∃ (N : S.Etale) (e : N ⟶ M) (n : N.left),
    e.left n = m ∧ ∃ B : RigidTorsor ho C N, Nonempty (Hom (e ≫ a) (A i) B) ∧ Nonempty (Hom (e ≫ b) (A j) B)

variable {γ}

/-- The value of the transition function exists. -/
theorem exists_isTransition (hA : AgreeLocally γ A) {i j : I} {T : X.Etale} (p : T ⟶ overX W i) (q : T ⟶ overX W j)
    (hpq : toBase p ≫ (γ i).left = toBase q ≫ (γ j).left) (t : T.left) : ∃ c, IsTransition A x i j p q t c := by
  let M₀ := Scheme.Etale.fibreOver (γ i) (γ j)
  let μ : T.left ⟶ M₀.left := pullback.lift (toBase p) (toBase q) hpq
  have hμ₁ : μ ≫ (Scheme.Etale.fibreOverFst (γ i) (γ j)).left = toBase p := pullback.lift_fst _ _ _
  have hμ₂ : μ ≫ (Scheme.Etale.fibreOverSnd (γ i) (γ j)).left = toBase q := pullback.lift_snd _ _ _
  obtain ⟨N, e, n, hn, B, ⟨φ⟩, ⟨ψ⟩⟩ := hA i j M₀ (Scheme.Etale.fibreOverFst (γ i) (γ j)) (Scheme.Etale.fibreOverSnd (γ i) (γ j))
    (Scheme.Etale.fibreOver_condition (γ i) (γ j)) (μ t)
  obtain ⟨z, hz, -⟩ := Scheme.Pullback.exists_preimage_pullback (f := μ) (g := e.left) t n hn.symm
  have hTe : Etale T.hom := T.prop
  let r : pullback μ e.left ⟶ T.left := pullback.fst μ e.left
  let ν : pullback μ e.left ⟶ N.left := pullback.snd μ e.left
  have hμ : μ ≫ M₀.hom = T.hom ≫ f := by
    rw [← MorphismProperty.Over.w (Scheme.Etale.fibreOverFst (γ i) (γ j)), reassoc_of% hμ₁, toBase_hom]
  let g : pullback μ e.left ⟶ overEtale f N := pullback.lift ν (r ≫ T.hom) (by
    rw [← MorphismProperty.Over.w e, ← pullback.condition_assoc, hμ, Category.assoc])
  have hg₁ : g ≫ overBase f N = ν := pullback.lift_fst _ _ _
  have hg₂ : g ≫ overProj f N = r ≫ T.hom := pullback.lift_snd _ _ _
  have hge : Etale g := by
    have : Etale (g ≫ overProj f N) := by rw [hg₂]; infer_instance
    exact Etale.of_comp g (overProj f N)
  let M : (overEtale f N).Etale := Scheme.Etale.mk g
  have key {l : I} (b : M₀ ⟶ U l) (y : T ⟶ overX W l) (hb : μ ≫ b.left = toBase y) : (r ≫ y.left) ≫ (W l).hom = M.hom ≫ overMap f (e ≫ b) := by
    change (r ≫ y.left) ≫ (W l).hom = g ≫ overMap f (e ≫ b)
    apply pullback.hom_ext
    · change ((r ≫ y.left) ≫ (W l).hom) ≫ overBase f (U l) = (g ≫ overMap f (e ≫ b)) ≫ overBase f (U l)
      rw [Category.assoc g, overMap_base, reassoc_of% hg₁]
      change _ = ν ≫ e.left ≫ b.left
      rw [← pullback.condition_assoc, hb]
      simp only [toBase, Category.assoc, r]
    · change ((r ≫ y.left) ≫ (W l).hom) ≫ overProj f (U l) = (g ≫ overMap f (e ≫ b)) ≫ overProj f (U l)
      rw [Category.assoc g, overMap_proj, hg₂]
      simp only [Category.assoc]
      exact congrArg (r ≫ ·) (MorphismProperty.Over.w y)
  exact ⟨_, N, e ≫ Scheme.Etale.fibreOverFst (γ i) (γ j), e ≫ Scheme.Etale.fibreOverSnd (γ i) (γ j), B, φ, ψ, M, r, hg₂.symm,
    key _ p hμ₁, key _ q hμ₂, z, hz, rfl⟩

/-- The transition function is locally constant. -/
theorem IsTransition.exists_isOpen {i j : I} {T : X.Etale} {p : T ⟶ overX W i} {q : T ⟶ overX W j} {t : T.left} {c : C}
    (h : IsTransition A x i j p q t c) : ∃ O : Set T.left, IsOpen O ∧ t ∈ O ∧ ∀ t' ∈ O, IsTransition A x i j p q t' c := by
  obtain ⟨N, a, b, B, φ, ψ, M, r, hr, hp, hq, m, rfl, hc⟩ := h
  have hTe : Etale T.hom := T.prop
  have hre : Etale r := by
    have : Etale (r ≫ T.hom) := by
      have : Etale M.hom := M.prop
      rw [hr]; infer_instance
    exact Etale.of_comp r T.hom
  let d : LocallyConstant M.left C := B.P.diff (ψ.Θ.app (r ≫ q.left) hq (x j)) (φ.Θ.app (r ≫ p.left) hp (x i))
  refine ⟨r '' (d ⁻¹' {c}), r.isOpenMap _ (d.isLocallyConstant _), ⟨m, hc, rfl⟩, ?_⟩
  rintro _ ⟨m', hm', rfl⟩
  exact ⟨N, a, b, B, φ, ψ, M, r, hr, hp, hq, m', rfl, hm'⟩

/-- The transition function is compatible with changes of the étale scheme. -/
theorem IsTransition.precomp {i j : I} {T T' : X.Etale} {p : T ⟶ overX W i} {q : T ⟶ overX W j} (h : T' ⟶ T) {t' : T'.left} {c : C}
    (H : IsTransition A x i j p q (h.left t') c) : IsTransition A x i j (h ≫ p) (h ≫ q) t' c := by
  obtain ⟨N, a, b, B, φ, ψ, M, r, hr, hp, hq, m, hm, hc⟩ := H
  obtain ⟨z, hz, hz'⟩ := Scheme.Pullback.exists_preimage_pullback (f := r) (g := h.left) m t' hm
  have hM : Etale M.hom := M.prop
  let k : pullback r h.left ⟶ M.left := pullback.fst r h.left
  let r' : pullback r h.left ⟶ T'.left := pullback.snd r h.left
  have hkr : k ≫ r = r' ≫ h.left := pullback.condition
  let M' : (overEtale f N).Etale := Scheme.Etale.mk (k ≫ M.hom)
  let κ : M' ⟶ M := MorphismProperty.Over.homMk k rfl
  have hp' : (r' ≫ (h ≫ p).left) ≫ (W i).hom = M'.hom ≫ overMap f a := by
    change (r' ≫ h.left ≫ p.left) ≫ (W i).hom = (k ≫ M.hom) ≫ overMap f a
    rw [Category.assoc k, ← hp, ← reassoc_of% hkr, Category.assoc, Category.assoc]
  have hq' : (r' ≫ (h ≫ q).left) ≫ (W j).hom = M'.hom ≫ overMap f b := by
    change (r' ≫ h.left ≫ q.left) ≫ (W j).hom = (k ≫ M.hom) ≫ overMap f b
    rw [Category.assoc k, ← hq, ← reassoc_of% hkr, Category.assoc, Category.assoc]
  refine ⟨N, a, b, B, φ, ψ, M', r', ?_, hp', hq', z, hz', ?_⟩
  · change r' ≫ T'.hom = (k ≫ M.hom) ≫ overProj f N
    rw [← MorphismProperty.Over.w h, ← reassoc_of% hkr, hr, Category.assoc]
  · have hkp : k ≫ r ≫ p.left = r' ≫ (h ≫ p).left := by
      change k ≫ r ≫ p.left = r' ≫ h.left ≫ p.left
      rw [reassoc_of% hkr]
    have hkq : k ≫ r ≫ q.left = r' ≫ (h ≫ q).left := by
      change k ≫ r ≫ q.left = r' ≫ h.left ≫ q.left
      rw [reassoc_of% hkr]
    have e₁ : B.P.obj.map κ.op (φ.Θ.app (V := M) (r ≫ p.left) hp (x i)) = φ.Θ.app (V := M') (r' ≫ (h ≫ p).left) hp' (x i) :=
      φ.Θ.map_app (W := W i) (V := M) (V' := M') (r ≫ p.left) hp κ (r' ≫ (h ≫ p).left) hp' hkp (x i)
    have e₂ : B.P.obj.map κ.op (ψ.Θ.app (V := M) (r ≫ q.left) hq (x j)) = ψ.Θ.app (V := M') (r' ≫ (h ≫ q).left) hq' (x j) :=
      ψ.Θ.map_app (W := W j) (V := M) (V' := M') (r ≫ q.left) hq κ (r' ≫ (h ≫ q).left) hq' hkq (x j)
    rw [← e₁, ← e₂, ← B.P.map_diff]
    refine Eq.trans ?_ hc
    exact congrArg (show LocallyConstant M.left C from B.P.diff (ψ.Θ.app (r ≫ q.left) hq (x j)) (φ.Θ.app (r ≫ p.left) hp (x i))) hz

/-- The cocycle condition for the transition functions. -/
theorem IsTransition.trans (hf : IsZeroAcyclic f) {i j l : I} {T : X.Etale} {p : T ⟶ overX W i} {q : T ⟶ overX W j} {w : T ⟶ overX W l}
    {t : T.left} {c c' : C} (H : IsTransition A x i j p q t c) (H' : IsTransition A x j l q w t c') : IsTransition A x i l p w t (c * c') := by
  obtain ⟨N, a, b, B, φ, ψ, M, r, hr, hp, hq, m, hm, rfl⟩ := H
  obtain ⟨N', a', b', B', φ', ψ', M', r', hr', hp', hq', m', hm', rfl⟩ := H'
  obtain ⟨Q, k, k', z, hk, hk', hkr, hz, hz'⟩ := exists_common_etale b a' r hr r' hr' (fun κ κ' hκ ↦ by
    have h₁ := comp_toBase q hq
    have h₂ := comp_toBase q hp'
    rw [Category.assoc, ← h₁, Category.assoc κ', ← h₂, reassoc_of% hκ]) m m' (hm.trans hm'.symm)
  let s := Scheme.Etale.fibreOverFst b a'
  let s' := Scheme.Etale.fibreOverSnd b a'
  have hs : s ≫ b = s' ≫ a' := Scheme.Etale.fibreOver_condition b a'
  obtain ⟨β'⟩ := exists_common_restriction ψ φ' s s' hs
  let β := B.toRestrict s
  have e₁ := β.diff_app (M := Q) k hk (ψ.Θ.app (r ≫ q.left) hq (x j)) (φ.Θ.app (r ≫ p.left) hp (x i)) z
  have e₂ := β'.diff_app (M := Q) k' hk' (ψ'.Θ.app (r' ≫ w.left) hq' (x l)) (φ'.Θ.app (r' ≫ q.left) hp' (x j)) z
  have hkq : (k ≫ r ≫ q.left) ≫ (W j).hom = Q.hom ≫ overMap f (s ≫ b) := by
    rw [Category.assoc, hq, reassoc_of% hk, overMap_comp]
  have hkq' : (k ≫ r ≫ q.left) ≫ (W j).hom = Q.hom ≫ overMap f (s' ≫ a') := by rw [← hs]; exact hkq
  have d : β.Θ.app (V := Q) k hk (ψ.Θ.app (r ≫ q.left) hq (x j)) = β'.Θ.app (V := Q) k' hk' (φ'.Θ.app (r' ≫ q.left) hp' (x j)) := by
    refine (ψ.Θ.comp_app β.Θ _ (overMap_comp f b s) (N := Q) (r ≫ q.left) hq k hk (k ≫ r ≫ q.left) hkq rfl (x j)).symm.trans ?_
    refine ((ψ.comp β).app_eq_of_eq hf hs (φ'.comp β') (M := Q) (k ≫ r ≫ q.left) hkq hkq' (x j)).trans ?_
    exact φ'.Θ.comp_app β'.Θ _ (overMap_comp f a' s') (N := Q) (r' ≫ q.left) hp' k' hk' (k ≫ r ≫ q.left) hkq' (by rw [reassoc_of% hkr]) (x j)
  have hkp : ((k ≫ r) ≫ p.left) ≫ (W i).hom = Q.hom ≫ overMap f (s ≫ a) := by
    rw [Category.assoc, Category.assoc, ← Category.assoc r, hp, reassoc_of% hk, overMap_comp]
  have hkw : ((k ≫ r) ≫ w.left) ≫ (W l).hom = Q.hom ≫ overMap f (s' ≫ b') := by
    rw [hkr, Category.assoc, Category.assoc, ← Category.assoc r', hq', reassoc_of% hk', overMap_comp]
  refine ⟨_, s ≫ a, s' ≫ b', B.restrict s, φ.comp β, ψ'.comp β', Q, k ≫ r, ?_, hkp, hkw, z, ?_, ?_⟩
  · rw [Category.assoc, hr, reassoc_of% hk, overMap_proj]
  · rw [Scheme.Hom.comp_apply, hz, hm]
  · have d₁ : (φ.comp β).Θ.app (V := Q) ((k ≫ r) ≫ p.left) hkp (x i) = β.Θ.app (V := Q) k hk (φ.Θ.app (r ≫ p.left) hp (x i)) :=
      φ.Θ.comp_app β.Θ _ (overMap_comp f a s) (N := Q) (r ≫ p.left) hp k hk _ hkp (Category.assoc _ _ _).symm (x i)
    have d₂ : (ψ'.comp β').Θ.app (V := Q) ((k ≫ r) ≫ w.left) hkw (x l) = β'.Θ.app (V := Q) k' hk' (ψ'.Θ.app (r' ≫ w.left) hq' (x l)) :=
      ψ'.Θ.comp_app β'.Θ _ (overMap_comp f b' s') (N := Q) (r' ≫ w.left) hq' k' hk' _ hkw (by rw [hkr, Category.assoc]) (x l)
    rw [d₁, d₂, ← (B.restrict s).P.diff_mul_diff _ (β.Θ.app (V := Q) k hk (ψ.Θ.app (r ≫ q.left) hq (x j))) _]
    rw [hz] at e₁
    rw [hz'] at e₂
    refine congrArg₂ (· * ·) e₁ ?_
    rw [d]
    exact e₂

lemma overMap_id (V : S.Etale) : overMap f (𝟙 V) = 𝟙 _ := by
  apply pullback.hom_ext
  · change overMap f (𝟙 V) ≫ overBase f V = 𝟙 _ ≫ overBase f V
    rw [overMap_base, Category.id_comp]
    exact Category.comp_id _
  · change overMap f (𝟙 V) ≫ overProj f V = 𝟙 _ ≫ overProj f V
    rw [overMap_proj, Category.id_comp]

/-- The transition function for two sections of one rigidified torsor is their difference. -/
theorem isTransition_self {i : I} {M : (overEtale f (U i)).Etale} (p q : M ⟶ W i) (t : M.left) :
    IsTransition A x i i (T := (Scheme.Etale.map (overProj f (U i))).obj M) ((Scheme.Etale.map (overProj f (U i))).map p)
      ((Scheme.Etale.map (overProj f (U i))).map q) t
      ((show LocallyConstant M.left C from (A i).P.diff ((A i).P.obj.map q.op (x i)) ((A i).P.obj.map p.op (x i))) t) := by
  have hw (y : M ⟶ W i) : (𝟙 M.left ≫ y.left) ≫ (W i).hom = M.hom ≫ overMap f (𝟙 (U i)) := by
    rw [overMap_id, Category.id_comp]
    exact (MorphismProperty.Over.w y).trans (Category.comp_id _).symm
  have h₁ : 𝟙 M.left ≫ M.hom = M.hom ≫ overMap f (𝟙 (U i)) := by
    rw [overMap_id]
    exact (Category.id_comp _).trans (Category.comp_id _).symm
  let β := (A i).toRestrict (𝟙 (U i))
  refine ⟨U i, 𝟙 _, 𝟙 _, (A i).restrict (𝟙 _), β, β, M, 𝟙 _, Category.id_comp _, hw p, hw q, t, rfl, ?_⟩
  have e (y : M ⟶ W i) : β.Θ.app (V := M) (𝟙 M.left ≫ y.left) (hw y) (x i) = β.Θ.app (V := M) (𝟙 M.left) h₁ ((A i).P.obj.map y.op (x i)) :=
    (β.Θ.app_map (W := W i) (W' := M) (V := M) (𝟙 M.left) h₁ y _ (hw y) rfl (x i)).symm
  exact (congrArg₂ (fun u v ↦ (show LocallyConstant M.left C from ((A i).restrict (𝟙 (U i))).P.diff u v) t) (e q) (e p)).trans
    (β.diff_app (M := M) (𝟙 M.left) h₁ _ _ t)

variable (γ) in
/-- The scheme `W i`, as an étale scheme over `X ×_S S₁`. -/
noncomputable abbrev overX₁ (W : ∀ i, (overEtale f (U i)).Etale) (i : I) : (overEtale f S₁).Etale :=
  (Scheme.Etale.map (overMap f (γ i))).obj (W i)

/-- A map of étale schemes over `X ×_S S₁`, as a map of étale schemes over `X`. -/
noncomputable def toX {i : I} {T : (overEtale f S₁).Etale} (p : T ⟶ overX₁ γ W i) :
    (Scheme.Etale.map (overProj f S₁)).obj T ⟶ overX W i :=
  MorphismProperty.Over.homMk p.left (by
    have h₁ : p.left ≫ (W i).hom ≫ overMap f (γ i) = T.hom := MorphismProperty.Over.w p
    change p.left ≫ (W i).hom ≫ overProj f (U i) = T.hom ≫ overProj f S₁
    rw [← h₁, Category.assoc, Category.assoc, overMap_proj])

lemma toBase_toX {i : I} {T : (overEtale f S₁).Etale} (p : T ⟶ overX₁ γ W i) : toBase (toX p) ≫ (γ i).left = T.hom ≫ overBase f S₁ := by
  have h₁ : p.left ≫ (W i).hom ≫ overMap f (γ i) = T.hom := MorphismProperty.Over.w p
  rw [← h₁]
  change (p.left ≫ (W i).hom ≫ overBase f (U i)) ≫ (γ i).left = _
  simp only [Category.assoc, overMap_base]

lemma toX_comp {i : I} {T T' : (overEtale f S₁).Etale} (h : T' ⟶ T) (p : T ⟶ overX₁ γ W i) :
    toX (h ≫ p) = (Scheme.Etale.map (overProj f S₁)).map h ≫ toX p := rfl

lemma exists_isTransition_toX (hA : AgreeLocally γ A) {i j : I} {T : (overEtale f S₁).Etale} (p : T ⟶ overX₁ γ W i) (q : T ⟶ overX₁ γ W j)
    (t : T.left) : ∃ c, IsTransition A x i j (toX p) (toX q) t c :=
  exists_isTransition hA (toX p) (toX q) ((toBase_toX p).trans (toBase_toX q).symm) t

/-- The cocycle of the transition functions. -/
noncomputable def transitionCocycle (hf : IsZeroAcyclic f) (hA : AgreeLocally γ A) (x : ∀ i, (A i).P.obj.obj (op (W i))) :
    PresheafOfGroups.OneCocycle (locConstGroup (overEtale f S₁) C) (overX₁ γ W) where
  ev i j T p q := (⟨fun t ↦ (exists_isTransition_toX (x := x) hA p q t).choose, by
    rw [IsLocallyConstant.iff_exists_open]
    intro t
    obtain ⟨O, hO, ht, h⟩ := (exists_isTransition_toX (x := x) hA p q t).choose_spec.exists_isOpen
    exact ⟨O, hO, ht, fun t' ht' ↦ (exists_isTransition_toX (x := x) hA p q t').choose_spec.unique hf (h t' ht')⟩⟩ : LocallyConstant T.left C)
  ev_precomp i j T T' h p q := LocallyConstant.ext fun t' ↦
    ((exists_isTransition_toX (x := x) hA p q (h.left t')).choose_spec.precomp ((Scheme.Etale.map (overProj f S₁)).map h)).unique hf
      (exists_isTransition_toX (x := x) hA (h ≫ p) (h ≫ q) t').choose_spec
  ev_trans i j l T p q w := LocallyConstant.ext fun t ↦
    ((exists_isTransition_toX (x := x) hA p q t).choose_spec.trans hf (exists_isTransition_toX (x := x) hA q w t).choose_spec).unique hf
      (exists_isTransition_toX (x := x) hA p w t).choose_spec

/-- **Gluing of rigidified torsors**: let `S₁` be étale over `S`, and `A i` rigidified torsors on `X ×_S U i`, with `U i` étale over `S₁`, which agree
locally on the fibre products over `S₁`. If the `U i` cover `S₁`, there is a torsor on `X ×_S S₁` which is isomorphic to `A i` on each `X ×_S U i`. -/
theorem exists_gluing (hf : IsZeroAcyclic f) (hA : AgreeLocally γ A) (x : ∀ i, (A i).P.obj.obj (op (W i)))
    (hW : ∀ i, Function.Surjective (W i).hom) (hcov : ∀ s : S₁.left, ∃ (i : I) (u : (U i).left), (γ i).left u = s) :
    ∃ P : Torsor (overEtale f S₁).smallEtaleTopology (locConstGroup (overEtale f S₁) C), ∀ i,
      Nonempty ((etaleRestrictTorsor (overMap f (γ i)) P : Torsor (overEtale f (U i)).smallEtaleTopology
        (locConstGroup (overEtale f (U i)) C)) ≅ (A i).P) := by
  have hX : (overEtale f S₁).smallEtaleTopology.CoversTop (overX₁ γ W) := fun T ↦ (Scheme.mem_smallEtaleTopology_iff _ _).2 fun t ↦ by
    let z := T.hom t
    obtain ⟨i, u, hu⟩ := hcov (overBase f S₁ z)
    obtain ⟨y, -, hy⟩ := Scheme.Pullback.exists_preimage_pullback (f := (γ i).left) (g := overBase f S₁) u z hu
    let m : pullback (γ i).left (overBase f S₁) ⟶ overEtale f (U i) := pullback.lift (pullback.fst _ _) (pullback.snd _ _ ≫ overProj f S₁) (by
      rw [← MorphismProperty.Over.w (γ i), pullback.condition_assoc, Category.assoc]
      exact congrArg (pullback.snd _ _ ≫ ·) pullback.condition)
    have hm : m ≫ overMap f (γ i) = pullback.snd _ _ := by
      apply pullback.hom_ext
      · change (m ≫ overMap f (γ i)) ≫ overBase f S₁ = _ ≫ overBase f S₁
        rw [Category.assoc, overMap_base, ← Category.assoc, show m ≫ overBase f (U i) = pullback.fst _ _ from pullback.lift_fst _ _ _,
          pullback.condition]
      · change (m ≫ overMap f (γ i)) ≫ overProj f S₁ = _ ≫ overProj f S₁
        rw [Category.assoc, overMap_proj]
        exact pullback.lift_snd _ _ _
    obtain ⟨w, hw⟩ := hW i (m y)
    have hwz : (overX₁ γ W i).hom w = z := by
      refine (Scheme.Hom.comp_apply _ _ w).trans ((congrArg _ hw).trans ?_)
      exact (Scheme.Hom.comp_apply _ _ y).symm.trans (congr($hm y).trans hy)
    obtain ⟨v, hv, -⟩ := Scheme.Pullback.exists_preimage_pullback (f := T.hom) (g := (overX₁ γ W i).hom) t w hwz.symm
    exact ⟨Scheme.Etale.fibreProd T (overX₁ γ W i), Scheme.Etale.fibreFst _ _, v, ⟨i, ⟨Scheme.Etale.fibreSnd _ _⟩⟩, hv⟩
  let δ := transitionCocycle hf hA x
  let P := δ.torsor (isSheaf_locConstGroup _ C) hX
  let e := δ.torsorSection (isSheaf_locConstGroup _ C) hX
  refine ⟨P, fun i ↦ ?_⟩
  let R : Torsor (overEtale f (U i)).smallEtaleTopology (locConstGroup (overEtale f (U i)) C) := etaleRestrictTorsor (overMap f (γ i)) P
  have hU : (overEtale f (U i)).smallEtaleTopology.CoversTop (fun _ : PUnit.{u + 1} ↦ W i) := fun T ↦
    (Scheme.mem_smallEtaleTopology_iff _ _).2 fun t ↦ by
      obtain ⟨w, hw⟩ := hW i (T.hom t)
      obtain ⟨z, hz, -⟩ := Scheme.Pullback.exists_preimage_pullback (f := T.hom) (g := (W i).hom) t w hw.symm
      exact ⟨Scheme.Etale.fibreProd T (W i), Scheme.Etale.fibreFst _ _, z, ⟨⟨⟩, ⟨Scheme.Etale.fibreSnd _ _⟩⟩, hz⟩
  let eR : ∀ _ : PUnit.{u + 1}, R.obj.obj (op (W i)) := fun _ ↦ e i
  have hco : (R.cocycle eR).IsCohomologous ((A i).P.cocycle fun _ : PUnit.{u + 1} ↦ x i) := by
    refine ⟨1, fun _ _ M p q ↦ ?_⟩
    have h₁ : (R.cocycle eR).ev ⟨⟩ ⟨⟩ p q = ((A i).P.cocycle fun _ : PUnit.{u + 1} ↦ x i).ev ⟨⟩ ⟨⟩ p q := by
      let p₁ : (Scheme.Etale.map (overMap f (γ i))).obj M ⟶ overX₁ γ W i := (Scheme.Etale.map (overMap f (γ i))).map p
      let q₁ : (Scheme.Etale.map (overMap f (γ i))).obj M ⟶ overX₁ γ W i := (Scheme.Etale.map (overMap f (γ i))).map q
      refine (δ.torsor_cocycle_ev (isSheaf_locConstGroup _ C) hX i i p₁ q₁).trans ?_
      let h : (Scheme.Etale.map (overProj f S₁)).obj ((Scheme.Etale.map (overMap f (γ i))).obj M) ⟶ (Scheme.Etale.map (overProj f (U i))).obj M :=
        MorphismProperty.Over.homMk (𝟙 _) (by
          refine (Category.id_comp _).trans ?_
          change M.hom ≫ overProj f (U i) = (M.hom ≫ overMap f (γ i)) ≫ overProj f S₁
          rw [Category.assoc, overMap_proj])
      refine LocallyConstant.ext fun t ↦ ?_
      have hh (y : M ⟶ W i) : h ≫ (Scheme.Etale.map (overProj f (U i))).map y = toX ((Scheme.Etale.map (overMap f (γ i))).map y) :=
        MorphismProperty.Over.Hom.ext (Category.id_comp _)
      have hself := (isTransition_self (A := A) (x := x) p q t).precomp h (t' := t)
      rw [hh, hh] at hself
      exact ((exists_isTransition_toX (x := x) hA p₁ q₁ t).choose_spec).unique hf hself
    simp [h₁]
  exact R.nonempty_iso_of_isCohomologous eR hU _ hco

end RigidTorsor

end SGA.SGA1.ExposeXIII
