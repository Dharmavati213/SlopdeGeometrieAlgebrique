/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeXIII.RigidTorsor

/-!
# SGA 1, Exposé XIII, 4.3: rigidified torsors have no automorphisms

Let `f : X ⟶ S` be `0`-acyclic, with a section `o`.

* `eq_univ_of_isClopen_of_secAt_mem`: an open and closed part of `X ×_S U` which contains the section is everything.
* `RigidTorsor.Hom.app_eq`: two maps of rigidified torsors along the same map are equal.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry Opposite
open AlgebraicGeometry.Scheme (SectionMap etalePullback etaleAdjunction etaleUnitApp locConstGroup)

-- See the comment in `SGA.Foundations.Etale.Functoriality`.
set_option backward.isDefEq.respectTransparency false

namespace SGA.SGA1.ExposeXIII

variable {X S : Scheme.{u}} {f : X ⟶ S} {o : S ⟶ X} {ho : o ≫ f = 𝟙 S}

/-- If `f` is `0`-acyclic, an open and closed part of `X ×_S U` which contains the section is everything. -/
theorem eq_univ_of_isClopen_of_secAt_mem (hf : IsZeroAcyclic f) (U : S.Etale) {D : Set (overEtale f U)} (hD : IsClopen D)
    (hs : ∀ u, secAt ho U u ∈ D) : D = Set.univ := by
  classical
  let B := ULift.{u} Bool
  let A := (constantSheaf S.smallEtaleTopology (Type u)).obj B
  obtain ⟨κ⟩ := Scheme.nonempty_constantValue (Iso.refl A)
  let κ' := constantValuePullback κ f
  let P (W : S.Etale) : X.Etale := (Scheme.Etale.pullback f).obj W
  have hu : IsIso ((etaleAdjunction f).unit.app A) := hf A
  have hb : Function.Bijective (etaleUnitApp f A U) :=
    Scheme.RestrictsBijectively.bijective_hom_app (asIso ((etaleAdjunction f).unit.app A)) (op U)
  have hunit (W : S.Etale) (e : B) : etaleUnitApp f A W (κ.γ W e) = κ'.γ (P W) e := by
    let j : W ⟶ Scheme.Etale.top S := (Scheme.Etale.isTerminalTop S).from W
    have hj : j.left = W.hom := (Category.comp_id _).symm.trans (MorphismProperty.Over.w j)
    have e₁ := (sheafUnitMap f A).app_map (V := P W) (pullback.fst W.hom f) pullback.condition j ((P W).hom ≫ f) (Category.comp_id _)
      (by rw [hj]; exact pullback.condition) (κ.γ _ e)
    rw [κ.map_γ] at e₁
    refine Eq.trans ?_ e₁
    exact (Scheme.SectionMap.ofFamily_app_fst _ _ W (κ.γ W e)).symm
  -- the value of the image of a section
  have hval (y : A.obj.obj (op U)) (z : (P U).left) : κ'.val (etaleUnitApp f A U y) z = κ.val y (overBase f U z) := by
    obtain ⟨V, a, ⟨v, hv⟩, hy⟩ := κ.val_spec y (overBase f U z)
    obtain ⟨z', -, hz'⟩ := Scheme.Pullback.exists_preimage_pullback (f := a.left) (g := overBase f U) v z hv
    let m : pullback a.left (overBase f U) ⟶ (P V).left := pullback.lift (pullback.fst _ _) (pullback.snd _ _ ≫ overProj f U) (by
      rw [← MorphismProperty.Over.w a, pullback.condition_assoc, Category.assoc]
      exact congrArg (pullback.snd _ _ ≫ ·) pullback.condition)
    have hm : m ≫ ((Scheme.Etale.pullback f).map a).left = pullback.snd a.left (overBase f U) := by
      refine pullback.hom_ext (f := U.hom) (g := f) ?_ ?_
      · refine (Category.assoc _ _ _).trans ((congrArg (m ≫ ·) (Scheme.Etale.pullback_map_left_fst f a)).trans ?_)
        refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ a.left) (pullback.lift_fst _ _ _)).trans ?_)
        exact pullback.condition
      · refine (Category.assoc _ _ _).trans ((congrArg (m ≫ ·) (Scheme.Etale.pullback_map_left_snd f a)).trans ?_)
        exact pullback.lift_snd _ _ _
    refine κ'.val_eq _ z ((Scheme.Etale.pullback f).map a) (m z') ?_ ?_
    · exact (Scheme.Hom.comp_apply _ _ z').symm.trans (congr($hm z').trans hz')
    · refine ((Scheme.isInverseImageMap_unit f A).naturality a y).trans ?_
      rw [hy]
      exact hunit V _
  -- the function with value `true` on `D`
  let F : (P U).left → B := fun p ↦ ⟨decide (p ∈ D)⟩
  have hF : IsLocallyConstant F := by
    rw [IsLocallyConstant.iff_exists_open]
    intro p
    by_cases hp : p ∈ D
    · refine ⟨D, hD.2, hp, fun q hq ↦ ?_⟩
      have hq' : q ∈ D := hq
      simp only [F, hp, hq']
    · refine ⟨Dᶜ, hD.compl.2, hp, fun q hq ↦ ?_⟩
      have hq' : q ∉ D := hq
      simp only [F, hp, hq']
  obtain ⟨x, hx⟩ := κ'.exists_val_eq F hF
  obtain ⟨y, rfl⟩ := hb.2 x
  have hy (z : (P U).left) : F z = κ.val y (overBase f U z) := by rw [← hx, hval]
  refine Set.eq_univ_of_forall fun z ↦ ?_
  let u := overBase f U z
  have h₁ : overBase f U (secAt ho U u) = u := by
    rw [← Scheme.Hom.comp_apply, secAt_base]
    rfl
  have h₂ : F z = F (secAt ho U u) := by rw [hy, hy, h₁]
  have h₃ : decide (z ∈ D) = decide (secAt ho U u ∈ D) := congrArg ULift.down h₂
  simpa [hs u] using h₃

namespace RigidTorsor

variable {C : Type u} [Group C] {U V : S.Etale} {a : V ⟶ U} {A : RigidTorsor ho C U} {B : RigidTorsor ho C V}

/-- Two maps of rigidified torsors along the same map are equal. -/
theorem Hom.app_eq (hf : IsZeroAcyclic f) (φ φ' : Hom a A B) {K : (overEtale f U).Etale} {M : (overEtale f V).Etale} (k : M.left ⟶ K.left)
    (hk : k ≫ K.hom = M.hom ≫ overMap f a) (x : A.P.obj.obj (op K)) : φ.Θ.app k hk x = φ'.Θ.app k hk x := by
  -- the difference of the two maps
  let d {K : (overEtale f U).Etale} {M : (overEtale f V).Etale} (k : M.left ⟶ K.left) (hk : k ≫ K.hom = M.hom ≫ overMap f a)
    (x : A.P.obj.obj (op K)) : LocallyConstant M.left C := B.P.diff (φ.Θ.app k hk x) (φ'.Θ.app k hk x)
  have hd {K : (overEtale f U).Etale} {M : (overEtale f V).Etale} (k : M.left ⟶ K.left) (hk : k ≫ K.hom = M.hom ≫ overMap f a)
      (x : A.P.obj.obj (op K)) : (show (locConstGroup (overEtale f V) C).obj (op M) from d k hk x) • φ.Θ.app k hk x = φ'.Θ.app k hk x :=
    B.P.diff_smul _ _
  -- it does not depend on the section, up to conjugation
  have hdep {z : overEtale f V} {K K' : (overEtale f U).Etale} {M M' : (overEtale f V).Etale} (k : M.left ⟶ K.left)
      (hk : k ≫ K.hom = M.hom ≫ overMap f a) (x : A.P.obj.obj (op K)) (k' : M'.left ⟶ K'.left) (hk' : k' ≫ K'.hom = M'.hom ≫ overMap f a)
      (x' : A.P.obj.obj (op K')) (m : M.left) (m' : M'.left) (hm : M.hom m = z) (hm' : M'.hom m' = z) (h : d k hk x m = 1) :
      d k' hk' x' m' = 1 := by
    let L := Scheme.Etale.fibreProd K K'
    let N := Scheme.Etale.fibreProd M M'
    obtain ⟨n, hn, hn'⟩ := Scheme.Pullback.exists_preimage_pullback (f := M.hom) (g := M'.hom) m m' (hm.trans hm'.symm)
    let r := Scheme.Etale.fibreFst M M'
    let r' := Scheme.Etale.fibreSnd M M'
    have hrk : (r.left ≫ k) ≫ K.hom = N.hom ≫ overMap f a := by rw [Category.assoc, hk, ← Category.assoc, MorphismProperty.Over.w r]
    have hrk' : (r'.left ≫ k') ≫ K'.hom = N.hom ≫ overMap f a := by rw [Category.assoc, hk', ← Category.assoc, MorphismProperty.Over.w r']
    let l : N.left ⟶ L.left := pullback.lift (r.left ≫ k) (r'.left ≫ k') (hrk.trans hrk'.symm)
    have hl₁ : l ≫ (Scheme.Etale.fibreFst K K').left = r.left ≫ k := pullback.lift_fst _ _ _
    have hl₂ : l ≫ (Scheme.Etale.fibreSnd K K').left = r'.left ≫ k' := pullback.lift_snd _ _ _
    have hl : l ≫ L.hom = N.hom ≫ overMap f a := by
      rw [← MorphismProperty.Over.w (Scheme.Etale.fibreFst K K'), reassoc_of% hl₁]
      simpa only [Category.assoc] using hrk
    let y := A.P.obj.map (Scheme.Etale.fibreFst K K').op x
    let y' := A.P.obj.map (Scheme.Etale.fibreSnd K K').op x'
    let g := A.P.diff y y'
    have hg : g • y = y' := A.P.diff_smul y y'
    have e₁ (χ : Hom a A B) : χ.Θ.app l hl y = B.P.obj.map r.op (χ.Θ.app k hk x) :=
      (χ.Θ.app_map l hl (Scheme.Etale.fibreFst K K') _ hrk hl₁ x).trans (χ.Θ.map_app k hk r _ hrk rfl x).symm
    have e₂ (χ : Hom a A B) : χ.Θ.app l hl y' = B.P.obj.map r'.op (χ.Θ.app k' hk' x') :=
      (χ.Θ.app_map l hl (Scheme.Etale.fibreSnd K K') _ hrk' hl₂ x').trans (χ.Θ.map_app k' hk' r' _ hrk' rfl x').symm
    have hdl : d l hl y n = 1 := by
      have h₁ : (show (locConstGroup (overEtale f V) C).obj (op N) from d l hl y) = (locConstGroup (overEtale f V) C).map r.op (d k hk x) := by
        refine B.P.diff_eq_iff.2 ?_
        rw [e₁, e₁]
        exact (B.P.map_smul' r.op _ _).symm.trans (congrArg _ (hd k hk x))
      refine (congrArg (fun ψ : LocallyConstant N.left C ↦ ψ n) h₁).trans ?_
      exact (congrArg (d k hk x) hn).trans h
    have hdl' : d l hl y' n = d k' hk' x' m' := by
      have h₁ : (show (locConstGroup (overEtale f V) C).obj (op N) from d l hl y') =
          (locConstGroup (overEtale f V) C).map r'.op (d k' hk' x') := by
        refine B.P.diff_eq_iff.2 ?_
        rw [e₂, e₂]
        exact (B.P.map_smul' r'.op _ _).symm.trans (congrArg _ (hd k' hk' x'))
      refine (congrArg (fun ψ : LocallyConstant N.left C ↦ ψ n) h₁).trans ?_
      exact congrArg (d k' hk' x') hn'
    let γ : (locConstGroup (overEtale f V) C).obj (op N) :=
      (lcMap C (overMap f a)).gapp (G := locConstGroup (overEtale f U) C) (G' := locConstGroup (overEtale f V) C) l hl g
    have hconj : (show (locConstGroup (overEtale f V) C).obj (op N) from d l hl y') =
        γ * (show (locConstGroup (overEtale f V) C).obj (op N) from d l hl y) * γ⁻¹ := by
      refine B.P.diff_eq_iff.2 ?_
      rw [← hg, φ.smul l hl g y, φ'.smul l hl g y, ← hd l hl y, smul_smul, smul_smul, inv_mul_cancel_right]
    rw [← hdl', show d l hl y' n = (show LocallyConstant N.left C from γ) n * d l hl y n * ((show LocallyConstant N.left C from γ) n)⁻¹ from
      congrArg (fun ψ : LocallyConstant N.left C ↦ ψ n) hconj, hdl, mul_one, mul_inv_cancel]
  -- the two open sets
  let D : Set (overEtale f V) := {z | ∃ (K : (overEtale f U).Etale) (M : (overEtale f V).Etale) (k : M.left ⟶ K.left)
    (hk : k ≫ K.hom = M.hom ≫ overMap f a) (x : A.P.obj.obj (op K)) (m : M.left), M.hom m = z ∧ d k hk x m = 1}
  have hex (z : overEtale f V) : ∃ (K : (overEtale f U).Etale) (M : (overEtale f V).Etale) (k : M.left ⟶ K.left)
      (_ : k ≫ K.hom = M.hom ≫ overMap f a) (_ : A.P.obj.obj (op K)) (m : M.left), M.hom m = z := by
    obtain ⟨K, c, p, ⟨x⟩, hp⟩ := (Scheme.mem_smallEtaleTopology_iff _ _).1 (A.P.nonemptySieve_mem (Scheme.Etale.top _)) (overMap f a z)
    have hc : c.left = K.hom := (Category.comp_id _).symm.trans (MorphismProperty.Over.w c)
    obtain ⟨m, -, hm⟩ := Scheme.Pullback.exists_preimage_pullback (f := K.hom) (g := overMap f a) p z (congr($hc.symm p).trans hp)
    exact ⟨K, (Scheme.Etale.pullback (overMap f a)).obj K, pullback.fst _ _, pullback.condition, x, m, hm⟩
  have hopen (P : C → Prop) : IsOpen {z : overEtale f V | ∃ (K : (overEtale f U).Etale) (M : (overEtale f V).Etale) (k : M.left ⟶ K.left)
      (hk : k ≫ K.hom = M.hom ≫ overMap f a) (x : A.P.obj.obj (op K)) (m : M.left), M.hom m = z ∧ P (d k hk x m)} := by
    rw [isOpen_iff_forall_mem_open]
    rintro _ ⟨K, M, k, hk, x, m, rfl, hm⟩
    have hM : Etale M.hom := M.prop
    refine ⟨M.hom '' (d k hk x ⁻¹' {c | P c}), ?_, M.hom.isOpenMap _ ((d k hk x).isLocallyConstant _), ⟨m, hm, rfl⟩⟩
    rintro _ ⟨m', hm', rfl⟩
    exact ⟨K, M, k, hk, x, m', rfl, hm'⟩
  have hD : IsClopen D := by
    refine ⟨isOpen_compl_iff.1 ((congrArg IsOpen (Set.ext fun z ↦ ?_)).mp (hopen (· ≠ 1))), hopen (· = 1)⟩
    constructor
    · rintro ⟨K, M, k, hk, x, m, hm, h⟩ ⟨K', M', k', hk', x', m', hm', h'⟩
      exact h (hdep k' hk' x' k hk x m' m hm' hm h')
    · intro hz
      obtain ⟨K, M, k, hk, x, m, hm⟩ := hex z
      exact ⟨K, M, k, hk, x, m, hm, fun h ↦ hz ⟨K, M, k, hk, x, m, hm, h⟩⟩
  have hDu : D = Set.univ := by
    refine eq_univ_of_isClopen_of_secAt_mem (ho := ho) hf V hD fun v ↦ ?_
    obtain ⟨K, M, k, hk, x, m, hm⟩ := hex (secAt ho V v)
    refine ⟨K, M, k, hk, x, m, hm, ?_⟩
    obtain ⟨n, hn, -⟩ := Scheme.Pullback.exists_preimage_pullback (f := M.hom) (g := secAt ho V) m v hm
    let N := (Scheme.Etale.pullback (secAt ho V)).obj M
    let l : N.left ⟶ M.left := pullback.fst M.hom (secAt ho V)
    have hl : l ≫ M.hom = N.hom ≫ secAt ho V := pullback.condition
    have e₁ := φ.τ k hk l hl (secAt_comp a hk hl) x
    have e₂ := φ'.τ k hk l hl (secAt_comp a hk hl) x
    rw [← hd k hk x, B.smul, ← e₁] at e₂
    have e₃ := mul_eq_right.1 e₂
    have e₄ : d k hk x (l n) = 1 := congrArg (fun ψ : LocallyConstant N.left C ↦ ψ n) e₃
    exact (congrArg (d k hk x) hn).symm.trans e₄
  -- so the difference is trivial
  have h₁ : (show (locConstGroup (overEtale f V) C).obj (op M) from d k hk x) = 1 := by
    refine LocallyConstant.ext fun m ↦ ?_
    have hm : M.hom m ∈ D := hDu ▸ Set.mem_univ _
    obtain ⟨K', M', k', hk', x', m', hm', h'⟩ := hm
    exact hdep k' hk' x' k hk x m' m hm' rfl h'
  rw [← hd k hk x, h₁, one_smul]

end RigidTorsor

end SGA.SGA1.ExposeXIII
