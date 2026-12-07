/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.Etale.TorsorReduction
import SGA.SGA1.ExposeXIII.RigidTorsorUnique

/-!
# SGA 1, Exposé XIII, 4.3: trivializations along the section, near a point

* `RigidTorsor.exists_of_torsor`: every torsor on `X ×_S U` has a trivialization along the section, near each point of `U`.
* `RigidTorsor.mul`: a trivialization can be multiplied by an element of the group.
* `RigidTorsor.exists_ratio`: a map of torsors changes the trivializations by a locally constant function.
* `RigidTorsor.nonempty_hom_mul_of_forall`: where this function is constant, the map is a map of rigidified torsors, if the trivialization of the source is
  multiplied by its value.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry Opposite
open AlgebraicGeometry.Scheme (SectionMap locConstGroup etaleRestrictTorsor)

-- See the comment in `SGA.Foundations.Etale.Functoriality`.
set_option backward.isDefEq.respectTransparency false

namespace SGA.SGA1.ExposeXIII

namespace RigidTorsor

variable {X S : Scheme.{u}} {f : X ⟶ S} {o : S ⟶ X} {ho : o ≫ f = 𝟙 S} {C : Type u} [Group C] {U V : S.Etale}

section OfSection

variable (P : Torsor (overEtale f U).smallEtaleTopology (locConstGroup (overEtale f U) C)) {W : (overEtale f U).Etale} (σ : U.left ⟶ W.left)
  (hσ : σ ≫ W.hom = secAt ho U) (y : P.obj.obj (op W))

/-- The map to the fibre product, along the section. -/
noncomputable def alongSection {K : (overEtale f U).Etale} {N : U.left.Etale} (k : N.left ⟶ K.left) (hk : k ≫ K.hom = N.hom ≫ secAt ho U) :
    N.left ⟶ (Scheme.Etale.fibreProd K W).left :=
  pullback.lift k (N.hom ≫ σ) (by rw [hk, Category.assoc, hσ])

/-- The trivialization along the section given by a section of the torsor near the section. -/
noncomputable def ofSection : RigidTorsor ho C U where
  P := P
  τ :=
    { app := fun {K N} k hk x ↦ LocallyConstant.comap ⟨alongSection σ hσ k hk, (alongSection σ hσ k hk).continuous⟩
        (show LocallyConstant (Scheme.Etale.fibreProd K W).left C from
          P.diff (P.obj.map (Scheme.Etale.fibreSnd K W).op y) (P.obj.map (Scheme.Etale.fibreFst K W).op x))
      map_app := fun {K N N'} k hk a k' hk' h x ↦ LocallyConstant.ext fun n ↦ by
        refine congrArg (show LocallyConstant (Scheme.Etale.fibreProd K W).left C from
          P.diff (P.obj.map (Scheme.Etale.fibreSnd K W).op y) (P.obj.map (Scheme.Etale.fibreFst K W).op x)) ?_
        refine (Scheme.Hom.comp_apply a.left (alongSection σ hσ k hk) n).symm.trans ?_
        have e : a.left ≫ alongSection σ hσ k hk = alongSection σ hσ k' hk' := by
          refine pullback.hom_ext (f := K.hom) (g := W.hom) ?_ ?_
          · simp only [alongSection, Category.assoc, pullback.lift_fst]
            exact h
          · simp only [alongSection, Category.assoc, pullback.lift_snd]
            rw [← Category.assoc]
            exact congrArg (· ≫ σ) (MorphismProperty.Over.w a)
        exact congr($e n)
      app_map := fun {K K' N} k hk b k' hk' h x ↦ LocallyConstant.ext fun n ↦ by
        let β : Scheme.Etale.fibreProd K' W ⟶ Scheme.Etale.fibreProd K W :=
          Scheme.Etale.prodLift (Scheme.Etale.fibreFst K' W ≫ b) (Scheme.Etale.fibreSnd K' W)
        have h₁ : β ≫ Scheme.Etale.fibreFst K W = Scheme.Etale.fibreFst K' W ≫ b := Scheme.Etale.prodLift_fst _ _
        have h₂ : β ≫ Scheme.Etale.fibreSnd K W = Scheme.Etale.fibreSnd K' W := Scheme.Etale.prodLift_snd _ _
        have e₁ : P.diff (P.obj.map (Scheme.Etale.fibreSnd K' W).op y) (P.obj.map (Scheme.Etale.fibreFst K' W).op (P.obj.map b.op x)) =
            (locConstGroup (overEtale f U) C).map β.op
              (P.diff (P.obj.map (Scheme.Etale.fibreSnd K W).op y) (P.obj.map (Scheme.Etale.fibreFst K W).op x)) := by
          rw [P.map_diff, ← Functor.map_comp_apply, ← Functor.map_comp_apply, ← Functor.map_comp_apply, ← op_comp, ← op_comp, ← op_comp, h₁, h₂]
        have e₂ : alongSection σ hσ k hk ≫ β.left = alongSection σ hσ k' hk' := by
          refine pullback.hom_ext (f := K.hom) (g := W.hom) ?_ ?_
          · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (congrArg (fun r ↦ r.left) h₁)).trans ?_)
            refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ b.left) (pullback.lift_fst _ _ _)).trans ?_)
            exact h.trans (pullback.lift_fst _ _ _).symm
          · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (congrArg (fun r ↦ r.left) h₂)).trans ?_)
            exact (pullback.lift_snd _ _ _).trans (pullback.lift_snd _ _ _).symm
        refine (congrArg (fun φ : LocallyConstant (Scheme.Etale.fibreProd K' W).left C ↦ φ (alongSection σ hσ k hk n)) e₁).trans ?_
        refine congrArg (show LocallyConstant (Scheme.Etale.fibreProd K W).left C from
          P.diff (P.obj.map (Scheme.Etale.fibreSnd K W).op y) (P.obj.map (Scheme.Etale.fibreFst K W).op x)) ?_
        exact (Scheme.Hom.comp_apply _ _ n).symm.trans congr($e₂ n) }
  smul {K N} k hk h x := LocallyConstant.ext fun n ↦ by
    have e₁ : P.diff (P.obj.map (Scheme.Etale.fibreSnd K W).op y) (P.obj.map (Scheme.Etale.fibreFst K W).op (h • x)) =
        (locConstGroup (overEtale f U) C).map (Scheme.Etale.fibreFst K W).op h *
          P.diff (P.obj.map (Scheme.Etale.fibreSnd K W).op y) (P.obj.map (Scheme.Etale.fibreFst K W).op x) := by
      rw [P.map_smul', P.diff_smul_right]
    refine (congrArg (fun φ : LocallyConstant (Scheme.Etale.fibreProd K W).left C ↦ φ (alongSection σ hσ k hk n)) e₁).trans ?_
    refine congrArg (· * _) (congrArg (show LocallyConstant K.left C from h) ?_)
    have e₂ : alongSection σ hσ k hk ≫ (Scheme.Etale.fibreFst K W).left = k := pullback.lift_fst _ _ _
    exact (Scheme.Hom.comp_apply _ _ n).symm.trans congr($e₂ n)

end OfSection

/-- Every torsor has a trivialization along the section, near each point. -/
theorem exists_of_torsor (P : Torsor (overEtale f U).smallEtaleTopology (locConstGroup (overEtale f U) C)) (u : U.left) :
    ∃ (V : S.Etale) (a : V ⟶ U) (v : V.left) (A : RigidTorsor ho C V), a.left v = u ∧ A.P = etaleRestrictTorsor (overMap f a) P := by
  obtain ⟨W, c, w, ⟨y⟩, hw⟩ := (Scheme.mem_smallEtaleTopology_iff _ _).1 (P.nonemptySieve_mem (Scheme.Etale.top _)) (secAt ho U u)
  have hc : c.left = W.hom := (Category.comp_id _).symm.trans (MorphismProperty.Over.w c)
  have hWe : Etale W.hom := W.prop
  have hU : Etale U.hom := U.prop
  obtain ⟨v, -, hv⟩ := Scheme.Pullback.exists_preimage_pullback (f := W.hom) (g := secAt ho U) w u (congr($hc.symm w).trans hw)
  let V : S.Etale := Scheme.Etale.mk (pullback.snd W.hom (secAt ho U) ≫ U.hom)
  let a : V ⟶ U := MorphismProperty.Over.homMk (pullback.snd W.hom (secAt ho U)) rfl
  let W' := (Scheme.Etale.pullback (overMap f a)).obj W
  have hcond : pullback.fst W.hom (secAt ho U) ≫ W.hom = secAt ho V ≫ overMap f a := by
    rw [secAt_overMap]
    exact pullback.condition
  let σ : V.left ⟶ W'.left := pullback.lift (pullback.fst W.hom (secAt ho U)) (secAt ho V) hcond
  let r : (Scheme.Etale.map (overMap f a)).obj W' ⟶ W := MorphismProperty.Over.homMk (pullback.fst W.hom (overMap f a)) pullback.condition
  exact ⟨V, a, v, ofSection (etaleRestrictTorsor (overMap f a) P) σ (pullback.lift_snd _ _ _) (P.obj.map r.op y), hv, rfl⟩

/-- The trivialization multiplied by an element of the group. -/
noncomputable def mul (A : RigidTorsor ho C U) (z : C) : RigidTorsor ho C U where
  P := A.P
  τ :=
    { app := fun {_ N} k hk x ↦ (show LocallyConstant N.left C from A.τ.app k hk x) * LocallyConstant.const N.left z
      map_app := fun {_ _ N'} k hk a k' hk' h x ↦ congrArg (fun φ : LocallyConstant N'.left C ↦ φ * LocallyConstant.const N'.left z)
        (A.τ.map_app k hk a k' hk' h x)
      app_map := fun {_ _ N} k hk b k' hk' h x ↦ congrArg (fun φ : LocallyConstant N.left C ↦ φ * LocallyConstant.const N.left z)
        (A.τ.app_map k hk b k' hk' h x) }
  smul {_ N} k hk h x := (congrArg (fun φ : LocallyConstant N.left C ↦ φ * LocallyConstant.const N.left z) (A.smul k hk h x)).trans
    (mul_assoc (G := LocallyConstant N.left C) _ _ _)

/-- The trivialization over an étale scheme, seen as an étale scheme over `U` in two ways. -/
lemma τ_map_comp {W : S.Etale} (A : RigidTorsor ho C U) (a : V ⟶ U) (b : W ⟶ V) {K : (overEtale f U).Etale} {N : W.left.Etale}
    {j j' : N.left ⟶ K.left} (hj : j ≫ K.hom = ((Scheme.Etale.map a.left).obj ((Scheme.Etale.map b.left).obj N)).hom ≫ secAt ho U)
    (hj' : j' ≫ K.hom = ((Scheme.Etale.map (b ≫ a).left).obj N).hom ≫ secAt ho U) (h : j = j') (x : A.P.obj.obj (op K)) :
    A.τ.app (V := (Scheme.Etale.map a.left).obj ((Scheme.Etale.map b.left).obj N)) j hj x =
      A.τ.app (V := (Scheme.Etale.map (b ≫ a).left).obj N) j' hj' x :=
  A.τ.map_app (V := (Scheme.Etale.map a.left).obj ((Scheme.Etale.map b.left).obj N)) (V' := (Scheme.Etale.map (b ≫ a).left).obj N) j hj
    (MorphismProperty.Over.homMk (𝟙 _) ((Category.id_comp _).trans (Category.assoc _ _ _))) j' hj' ((Category.id_comp _).trans h) x

section Ratio

variable {a : V ⟶ U} {A : RigidTorsor ho C U} {B : RigidTorsor ho C V} (Θ : SectionMap (overMap f a) A.P.obj B.P.obj)

/-- The trivialization of `B` after a map `A ⟶ B` of torsors, divided by the one of `A`. -/
noncomputable def ratio {K : (overEtale f U).Etale} {M : (overEtale f V).Etale} {k : M.left ⟶ K.left} (hk : k ≫ K.hom = M.hom ≫ overMap f a)
    {N : V.left.Etale} {l : N.left ⟶ M.left} (hl : l ≫ M.hom = N.hom ≫ secAt ho V) (x : A.P.obj.obj (op K)) : LocallyConstant N.left C :=
  (show LocallyConstant N.left C from A.τ.app (V := (Scheme.Etale.map a.left).obj N) (l ≫ k) (secAt_comp a hk hl) x)⁻¹ *
    (show LocallyConstant N.left C from B.τ.app l hl (Θ.app k hk x))

/-- The ratio is compatible with restrictions. -/
lemma ratio_restrict {K K' : (overEtale f U).Etale} {M M' : (overEtale f V).Etale} {k : M.left ⟶ K.left} (hk : k ≫ K.hom = M.hom ≫ overMap f a)
    {k' : M'.left ⟶ K'.left} (hk' : k' ≫ K'.hom = M'.hom ≫ overMap f a) {N N' : V.left.Etale} {l : N.left ⟶ M.left}
    (hl : l ≫ M.hom = N.hom ≫ secAt ho V) {l' : N'.left ⟶ M'.left} (hl' : l' ≫ M'.hom = N'.hom ≫ secAt ho V) (bK : K' ⟶ K) (bM : M' ⟶ M)
    (bN : N' ⟶ N) (h₁ : k' ≫ bK.left = bM.left ≫ k) (h₂ : l' ≫ bM.left = bN.left ≫ l) (x : A.P.obj.obj (op K)) (n : N'.left) :
    ratio Θ hk' hl' (A.P.obj.map bK.op x) n = ratio Θ hk hl x (bN.left n) := by
  have hMk : (bM.left ≫ k) ≫ K.hom = M'.hom ≫ overMap f a := by rw [Category.assoc, hk, ← Category.assoc, MorphismProperty.Over.w bM]
  have hNl : (bN.left ≫ l) ≫ M.hom = N'.hom ≫ secAt ho V := by rw [Category.assoc, hl, ← Category.assoc, MorphismProperty.Over.w bN]
  have e₁ : B.P.obj.map bM.op (Θ.app k hk x) = Θ.app k' hk' (A.P.obj.map bK.op x) :=
    (Θ.map_app k hk bM _ hMk rfl x).trans (Θ.app_map k' hk' bK _ hMk h₁ x).symm
  have e₂ : B.τ.app l' hl' (Θ.app k' hk' (A.P.obj.map bK.op x)) = B.τ.app (bN.left ≫ l) hNl (Θ.app k hk x) := by
    rw [← e₁]
    exact B.τ.app_map l' hl' bM _ hNl h₂ _
  have e₃ := B.τ_congr bN l hl _ hNl rfl (Θ.app k hk x) n
  have hNk : (bN.left ≫ l ≫ k) ≫ K.hom = ((Scheme.Etale.map a.left).obj N').hom ≫ secAt ho U := by
    have h := secAt_comp a (K := K) (M := M) hk (N := N') hNl
    rwa [Category.assoc] at h
  have e₄ : A.τ.app (V := (Scheme.Etale.map a.left).obj N') (l' ≫ k') (secAt_comp a hk' hl') (A.P.obj.map bK.op x) =
      A.τ.app (V := (Scheme.Etale.map a.left).obj N') (bN.left ≫ l ≫ k) hNk x :=
    A.τ.app_map (V := (Scheme.Etale.map a.left).obj N') (l' ≫ k') (secAt_comp a hk' hl') bK _ hNk (by
      rw [Category.assoc, h₁, reassoc_of% h₂]) x
  have e₅ := A.τ_congr (N := (Scheme.Etale.map a.left).obj N) (N' := (Scheme.Etale.map a.left).obj N') ((Scheme.Etale.map a.left).map bN)
    (l ≫ k) (secAt_comp a hk hl) _ hNk rfl x n
  exact congrArg₂ (fun c d : C ↦ c⁻¹ * d) ((congrArg (fun φ : LocallyConstant N'.left C ↦ φ n) e₄).trans e₅)
    ((congrArg (fun φ : LocallyConstant N'.left C ↦ φ n) e₂).trans e₃)

variable {Θ} (hΘ : SectionMap.IsEquivariant (G := locConstGroup (overEtale f U) C) (G' := locConstGroup (overEtale f V) C) (P := A.P) (P' := B.P)
  (lcMap C (overMap f a)) Θ)

include hΘ in
/-- The ratio does not change if the section is multiplied by a function. -/
lemma ratio_smul {K : (overEtale f U).Etale} {M : (overEtale f V).Etale} {k : M.left ⟶ K.left} (hk : k ≫ K.hom = M.hom ≫ overMap f a)
    {N : V.left.Etale} {l : N.left ⟶ M.left} (hl : l ≫ M.hom = N.hom ≫ secAt ho V) (g : (locConstGroup (overEtale f U) C).obj (op K))
    (x : A.P.obj.obj (op K)) : ratio Θ hk hl (g • x) = ratio Θ hk hl x := by
  let g₁ : LocallyConstant N.left C := (lcMap C (secAt ho U)).gapp (G := locConstGroup (overEtale f U) C) (G' := locConstGroup U.left C)
    (V := (Scheme.Etale.map a.left).obj N) (l ≫ k) (secAt_comp a hk hl) g
  have e₁ : (show LocallyConstant N.left C from A.τ.app (V := (Scheme.Etale.map a.left).obj N) (l ≫ k) (secAt_comp a hk hl) (g • x)) =
      g₁ * (show LocallyConstant N.left C from A.τ.app (V := (Scheme.Etale.map a.left).obj N) (l ≫ k) (secAt_comp a hk hl) x) := A.smul _ _ g x
  have e₂ : (show LocallyConstant N.left C from B.τ.app l hl (Θ.app k hk (g • x))) =
      g₁ * (show LocallyConstant N.left C from B.τ.app l hl (Θ.app k hk x)) := by
    refine (congrArg (B.τ.app l hl) (hΘ k hk g x)).trans ((B.smul l hl _ _).trans ?_)
    refine congrArg (fun φ : LocallyConstant N.left C ↦ φ * (show LocallyConstant N.left C from B.τ.app l hl (Θ.app k hk x))) ?_
    exact LocallyConstant.ext fun n ↦ congrArg (show LocallyConstant K.left C from g) (Scheme.Hom.comp_apply l k n).symm
  refine (congrArg₂ (fun u v : LocallyConstant N.left C ↦ u⁻¹ * v) e₁ e₂).trans ?_
  exact (congrArg (· * _) (mul_inv_rev g₁ _)).trans ((mul_assoc _ _ _).trans (congrArg (_ * ·) (inv_mul_cancel_left g₁ _)))

include hΘ in
/-- A map of torsors changes the trivializations by a locally constant function. -/
theorem exists_ratio : ∃ ρ : LocallyConstant V.left C, ∀ {K : (overEtale f U).Etale} {M : (overEtale f V).Etale} {k : M.left ⟶ K.left}
    (hk : k ≫ K.hom = M.hom ≫ overMap f a) {N : V.left.Etale} {l : N.left ⟶ M.left} (hl : l ≫ M.hom = N.hom ≫ secAt ho V)
    (x : A.P.obj.obj (op K)) (n : N.left), ratio Θ hk hl x n = ρ (N.hom n) := by
  -- the value at a point
  let R (v : V.left) (c : C) : Prop := ∃ (K : (overEtale f U).Etale) (M : (overEtale f V).Etale) (k : M.left ⟶ K.left)
    (hk : k ≫ K.hom = M.hom ≫ overMap f a) (N : V.left.Etale) (l : N.left ⟶ M.left) (hl : l ≫ M.hom = N.hom ≫ secAt ho V)
    (x : A.P.obj.obj (op K)) (n : N.left), N.hom n = v ∧ ratio Θ hk hl x n = c
  have hex (v : V.left) : ∃ c, R v c := by
    obtain ⟨K, c, p, ⟨x⟩, hp⟩ := (Scheme.mem_smallEtaleTopology_iff _ _).1 (A.P.nonemptySieve_mem (Scheme.Etale.top _))
      (overMap f a (secAt ho V v))
    have hc : c.left = K.hom := (Category.comp_id _).symm.trans (MorphismProperty.Over.w c)
    obtain ⟨m, -, hm⟩ := Scheme.Pullback.exists_preimage_pullback (f := K.hom) (g := overMap f a) p (secAt ho V v) (congr($hc.symm p).trans hp)
    let M := (Scheme.Etale.pullback (overMap f a)).obj K
    obtain ⟨n, -, hn⟩ := Scheme.Pullback.exists_preimage_pullback (f := M.hom) (g := secAt ho V) m v hm
    exact ⟨_, K, M, pullback.fst _ _, pullback.condition, (Scheme.Etale.pullback (secAt ho V)).obj M, pullback.fst _ _, pullback.condition, x, n,
      hn, rfl⟩
  have huniq {v : V.left} {c c' : C} (h : R v c) (h' : R v c') : c = c' := by
    obtain ⟨K, M, k, hk, N, l, hl, x, n, hn, rfl⟩ := h
    obtain ⟨K', M', k', hk', N', l', hl', x', n', hn', rfl⟩ := h'
    obtain ⟨z, hz, hz'⟩ := Scheme.Pullback.exists_preimage_pullback (f := N.hom) (g := N'.hom) n n' (hn.trans hn'.symm)
    let K'' := Scheme.Etale.fibreProd K K'
    let M'' := Scheme.Etale.fibreProd M M'
    let N'' := Scheme.Etale.fibreProd N N'
    have hMk : ((Scheme.Etale.fibreFst M M').left ≫ k) ≫ K.hom = M''.hom ≫ overMap f a := by
      rw [Category.assoc, hk, ← Category.assoc, MorphismProperty.Over.w (Scheme.Etale.fibreFst M M')]
    have hMk' : ((Scheme.Etale.fibreSnd M M').left ≫ k') ≫ K'.hom = M''.hom ≫ overMap f a := by
      rw [Category.assoc, hk', ← Category.assoc, MorphismProperty.Over.w (Scheme.Etale.fibreSnd M M')]
    let k'' : M''.left ⟶ K''.left := pullback.lift _ _ (hMk.trans hMk'.symm)
    have h₁ : k'' ≫ (Scheme.Etale.fibreFst K K').left = (Scheme.Etale.fibreFst M M').left ≫ k := pullback.lift_fst _ _ _
    have h₁' : k'' ≫ (Scheme.Etale.fibreSnd K K').left = (Scheme.Etale.fibreSnd M M').left ≫ k' := pullback.lift_snd _ _ _
    have hk'' : k'' ≫ K''.hom = M''.hom ≫ overMap f a := by
      rw [← MorphismProperty.Over.w (Scheme.Etale.fibreFst K K'), reassoc_of% h₁]
      simpa only [Category.assoc] using hMk
    have hNl : ((Scheme.Etale.fibreFst N N').left ≫ l) ≫ M.hom = N''.hom ≫ secAt ho V := by
      rw [Category.assoc, hl, ← Category.assoc, MorphismProperty.Over.w (Scheme.Etale.fibreFst N N')]
    have hNl' : ((Scheme.Etale.fibreSnd N N').left ≫ l') ≫ M'.hom = N''.hom ≫ secAt ho V := by
      rw [Category.assoc, hl', ← Category.assoc, MorphismProperty.Over.w (Scheme.Etale.fibreSnd N N')]
    let l'' : N''.left ⟶ M''.left := pullback.lift _ _ (hNl.trans hNl'.symm)
    have h₂ : l'' ≫ (Scheme.Etale.fibreFst M M').left = (Scheme.Etale.fibreFst N N').left ≫ l := pullback.lift_fst _ _ _
    have h₂' : l'' ≫ (Scheme.Etale.fibreSnd M M').left = (Scheme.Etale.fibreSnd N N').left ≫ l' := pullback.lift_snd _ _ _
    have hl'' : l'' ≫ M''.hom = N''.hom ≫ secAt ho V := by
      rw [← MorphismProperty.Over.w (Scheme.Etale.fibreFst M M'), reassoc_of% h₂]
      simpa only [Category.assoc] using hNl
    let y := A.P.obj.map (Scheme.Etale.fibreFst K K').op x
    let y' := A.P.obj.map (Scheme.Etale.fibreSnd K K').op x'
    have e₁ : ratio Θ hk'' hl'' y z = ratio Θ hk hl x n :=
      (ratio_restrict Θ hk hk'' hl hl'' (Scheme.Etale.fibreFst K K') (Scheme.Etale.fibreFst M M') (Scheme.Etale.fibreFst N N') h₁ h₂ x z).trans
        (congrArg (ratio Θ hk hl x) hz)
    have e₂ : ratio Θ hk'' hl'' y' z = ratio Θ hk' hl' x' n' :=
      (ratio_restrict Θ hk' hk'' hl' hl'' (Scheme.Etale.fibreSnd K K') (Scheme.Etale.fibreSnd M M') (Scheme.Etale.fibreSnd N N') h₁' h₂' x' z).trans
        (congrArg (ratio Θ hk' hl' x') hz')
    have e₃ : ratio Θ hk'' hl'' y' = ratio Θ hk'' hl'' y := by
      rw [← A.P.diff_smul y y']
      exact ratio_smul hΘ hk'' hl'' _ y
    rw [← e₁, ← e₂, e₃]
  let ρ (v : V.left) : C := (hex v).choose
  have hρ : IsLocallyConstant ρ := by
    rw [IsLocallyConstant.iff_exists_open]
    intro v
    obtain ⟨K, M, k, hk, N, l, hl, x, n, hn, hc⟩ := (hex v).choose_spec
    have hN : Etale N.hom := N.prop
    refine ⟨N.hom '' (ratio Θ hk hl x ⁻¹' {ρ v}), N.hom.isOpenMap _ ((ratio Θ hk hl x).isLocallyConstant _), ⟨n, hc, hn⟩, ?_⟩
    rintro _ ⟨n', hn', rfl⟩
    exact huniq (hex _).choose_spec ⟨K, M, k, hk, N, l, hl, x, n', rfl, hn'⟩
  exact ⟨⟨ρ, hρ⟩, fun {K M k} hk {N l} hl x n ↦ huniq ⟨K, M, k, hk, N, l, hl, x, n, rfl, rfl⟩ (hex _).choose_spec⟩

/-- The trivialization of `B`, if the ratio is constant. -/
lemma τ_eq_mul_const {K : (overEtale f U).Etale} {M : (overEtale f V).Etale} {k : M.left ⟶ K.left} (hk : k ≫ K.hom = M.hom ≫ overMap f a)
    {N : V.left.Etale} {l : N.left ⟶ M.left} (hl : l ≫ M.hom = N.hom ≫ secAt ho V) (x : A.P.obj.obj (op K)) {z : C}
    (hz : ∀ n, ratio Θ hk hl x n = z) (n : N.left) : (show LocallyConstant N.left C from B.τ.app l hl (Θ.app k hk x)) n =
      (show LocallyConstant N.left C from A.τ.app (V := (Scheme.Etale.map a.left).obj N) (l ≫ k) (secAt_comp a hk hl) x) n * z := by
  rw [← hz n]
  exact (mul_inv_cancel_left _ _).symm

include hΘ in
/-- A map of torsors, followed by the map to a restriction. -/
lemma isEquivariant_comp_toRestrict {V' : S.Etale} (b : V' ⟶ V) :
    SectionMap.IsEquivariant (G := locConstGroup (overEtale f U) C) (G' := locConstGroup (overEtale f V') C) (P := A.P)
      (P' := (B.restrict b).P) (lcMap C (overMap f (b ≫ a)))
        (Θ.comp (B.toRestrict b).Θ (overMap f (b ≫ a)) (overMap_comp f a b)) := by
  intro K M k hk h x
  refine (hΘ.comp (B.toRestrict b).smul (overMap f (b ≫ a)) (overMap_comp f a b) k hk h x).trans ?_
  exact congrArg (· • _) (lcMap_comp_gapp (overMap f a) (overMap f b) _ (overMap_comp f a b) k hk h)

/-- The trivialization after a map of torsors, followed by the map to a restriction. -/
lemma τ_comp_toRestrict {V' : S.Etale} (b : V' ⟶ V) {K : (overEtale f U).Etale} {M : (overEtale f V').Etale} (k : M.left ⟶ K.left)
    (hk : k ≫ K.hom = M.hom ≫ overMap f (b ≫ a)) {N : V'.left.Etale} (l : N.left ⟶ M.left) (hl : l ≫ M.hom = N.hom ≫ secAt ho V')
    (x : A.P.obj.obj (op K)) {k₁ : M.left ⟶ ((Scheme.Etale.pullback (overMap f a)).obj K).left} (hk₁ : k₁ ≫ pullback.fst K.hom (overMap f a) = k)
    (hk₂ : k₁ ≫ ((Scheme.Etale.pullback (overMap f a)).obj K).hom = M.hom ≫ overMap f b) :
    (B.restrict b).τ.app l hl ((Θ.comp (B.toRestrict b).Θ (overMap f (b ≫ a)) (overMap_comp f a b)).app k hk x) =
      B.τ.app (V := (Scheme.Etale.map b.left).obj N) (l ≫ k₁) (secAt_comp b hk₂ hl)
        (Θ.app (V := (Scheme.Etale.pullback (overMap f a)).obj K) (pullback.fst K.hom (overMap f a)) pullback.condition x) := by
  refine (congrArg ((B.restrict b).τ.app l hl) (Θ.comp_app (B.toRestrict b).Θ _ (overMap_comp f a b)
    (V := (Scheme.Etale.pullback (overMap f a)).obj K) (pullback.fst K.hom (overMap f a)) pullback.condition k₁ hk₂ k hk hk₁ x)).trans ?_
  exact (B.toRestrict b).τ k₁ hk₂ l hl (secAt_comp b hk₂ hl) _

/-- A map from `A`, with the trivialization multiplied by `z`. -/
lemma nonempty_hom_mul_of_forall {V' : S.Etale} {c : V' ⟶ U} {D : RigidTorsor ho C V'} {Ξ : SectionMap (overMap f c) A.P.obj D.P.obj}
    (hΞ : SectionMap.IsEquivariant (G := locConstGroup (overEtale f U) C) (G' := locConstGroup (overEtale f V') C) (P := A.P) (P' := D.P)
      (lcMap C (overMap f c)) Ξ) {z : C}
    (hz : ∀ {K : (overEtale f U).Etale} {M : (overEtale f V').Etale} (k : M.left ⟶ K.left) (hk : k ≫ K.hom = M.hom ≫ overMap f c)
      {N : V'.left.Etale} (l : N.left ⟶ M.left) (hl : l ≫ M.hom = N.hom ≫ secAt ho V')
      (hl' : (l ≫ k) ≫ K.hom = ((Scheme.Etale.map c.left).obj N).hom ≫ secAt ho U) (x : A.P.obj.obj (op K)) (n : N.left),
        (show LocallyConstant N.left C from D.τ.app l hl (Ξ.app k hk x)) n =
          (show LocallyConstant N.left C from A.τ.app (V := (Scheme.Etale.map c.left).obj N) (l ≫ k) hl' x) n * z) :
    Nonempty (Hom c (A.mul z) D) :=
  ⟨⟨Ξ, hΞ, fun {_ _} k hk {_} l hl hl' x ↦ LocallyConstant.ext (hz k hk l hl hl' x)⟩⟩

end Ratio

end RigidTorsor

end SGA.SGA1.ExposeXIII
