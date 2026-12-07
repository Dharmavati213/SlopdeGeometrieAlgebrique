/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeXIII.DirectImageR1Sheaf
import SGA.SGA1.ExposeXIII.RigidTorsorNear
import SGA.SGA1.ExposeXIII.SpecializationR1

/-!
# SGA 1, Exposé XIII, 4.3: finitely many rigidified torsors near a point

Let `C` be a finite group. Suppose that `R¹f_* C` and the sheaves of automorphisms of the rigidified torsors are locally constant with finite values.

* `RigidTorsor.exists_representatives`: near each point of `S`, there are finitely many rigidified torsors, such that each rigidified torsor agrees, near
  each point, with exactly one of them.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry Opposite
open AlgebraicGeometry.Scheme (SectionMap locConstGroup isSheaf_locConstGroup etaleRestrictTorsor ConstantValue)

-- See the comment in `SGA.Foundations.Etale.Functoriality`.
set_option backward.isDefEq.respectTransparency false

namespace SGA.SGA1.ExposeXIII

namespace RigidTorsor

variable {X S : Scheme.{u}} {f : X ⟶ S} {o : S ⟶ X} {ho : o ≫ f = 𝟙 S} {C : Type u} [Group C] {U V W : S.Etale}

section Restriction

variable {a : V ⟶ U} {A : RigidTorsor ho C U} {B : RigidTorsor ho C V}

/-- The torsor of a rigidified torsor, in the form used for `R¹f_* C`. -/
abbrev toR1 (A : RigidTorsor ho C U) : R1Torsor f (locConstGroup X C) U := A.P

lemma r1SectionMap_gapp {K : (overEtale f U).Etale} {M : (overEtale f V).Etale} (k : M.left ⟶ K.left) (hk : k ≫ K.hom = M.hom ≫ overMap f a)
    (g : (locConstGroup (overEtale f U) C).obj (op K)) :
    ((idOn (locConstGroup X C) (overProj f V)).restrictSource (overProj f U) (overMap f a) (overMap_proj f a)).gapp (G := restrictGroup (locConstGroup X C) (overProj f U))
      (G' := restrictGroup (locConstGroup X C) (overProj f V)) k hk g =
      (lcMap C (overMap f a)).gapp (G := locConstGroup (overEtale f U) C) (G' := locConstGroup (overEtale f V) C) k hk g :=
  LocallyConstant.ext fun _ ↦ rfl

lemma isRestriction_of_hom (φ : Hom a A B) : IsRestriction a A.toR1 B.toR1 := by
  refine ⟨φ.Θ, ?_⟩
  intro K M k hk g x
  have h := φ.smul k hk g x
  rw [← r1SectionMap_gapp] at h
  exact h

lemma isRestriction_restrict (A : RigidTorsor ho C U) (a : V ⟶ U) : IsRestriction a A.toR1 (A.restrict a).toR1 := isRestriction_of_hom (A.toRestrict a)

lemma isRestriction_of_isEquivariant {P : Torsor (overEtale f U).smallEtaleTopology (locConstGroup (overEtale f U) C)}
    {Q : Torsor (overEtale f V).smallEtaleTopology (locConstGroup (overEtale f V) C)} {Θ : SectionMap (overMap f a) P.obj Q.obj}
    (hΘ : SectionMap.IsEquivariant (G := locConstGroup (overEtale f U) C) (G' := locConstGroup (overEtale f V) C) (P := P) (P' := Q)
      (lcMap C (overMap f a)) Θ) : IsRestriction (F := locConstGroup X C) a P Q := by
  refine ⟨Θ, ?_⟩
  intro K M k hk g x
  have h := hΘ k hk g x
  rw [← r1SectionMap_gapp] at h
  exact h

lemma isRestriction_etaleRestrictTorsor (P : Torsor (overEtale f U).smallEtaleTopology (locConstGroup (overEtale f U) C)) (a : V ⟶ U)
    {Q : Torsor (overEtale f V).smallEtaleTopology (locConstGroup (overEtale f V) C)} (h : Q = etaleRestrictTorsor (overMap f a) P) :
    IsRestriction (F := locConstGroup X C) a P Q := by
  subst h
  exact isRestriction_of_isEquivariant (Θ := (SectionMap.id P.obj).restrictTarget (overMap f a) (overMap f a) (Category.comp_id _))
    fun _ _ _ _ _ _ ↦ P.map_smul' _ _ _

/-- A restriction of the torsor of `A` gives a map of torsors. -/
lemma exists_isEquivariant_of_isRestriction {Q : R1Torsor f (locConstGroup X C) V} (h : IsRestriction a A.toR1 Q) (i : Q ≅ B.toR1) :
    ∃ Θ : SectionMap (overMap f a) A.P.obj B.P.obj, SectionMap.IsEquivariant (G := locConstGroup (overEtale f U) C)
      (G' := locConstGroup (overEtale f V) C) (P := A.P) (P' := B.P) (lcMap C (overMap f a)) Θ := by
  obtain ⟨Θ, hΘ⟩ := h.of_iso (Iso.refl _) i
  refine ⟨Θ, ?_⟩
  intro K M k hk g x
  have h := hΘ k hk g x
  rw [r1SectionMap_gapp] at h
  exact h

end Restriction

section Family

/-- The class in `R¹f_* C` of the torsor of a rigidified torsor. -/
noncomputable def r1Class (A : RigidTorsor ho C U) : (directImageR1 f (isSheaf_locConstGroup X C)).obj.obj (op U) :=
  directImageR1Class f (isSheaf_locConstGroup X C) U A.toR1

lemma map_r1Class {a : V ⟶ U} {A : RigidTorsor ho C U} {B : RigidTorsor ho C V} (φ : Hom a A B) :
    (directImageR1 f (isSheaf_locConstGroup X C)).obj.map a.op A.r1Class = B.r1Class :=
  (isDirectImageR1_directImageR1 f (isSheaf_locConstGroup X C)).map_eq a _ _ (isRestriction_of_hom φ)

/-- A rigidified torsor with the same class as `A` near a point agrees there with `A`, with the trivialization multiplied by an element of the group. -/
theorem exists_agreeAt_mul {a : V ⟶ U} {A : RigidTorsor ho C U} {B : RigidTorsor ho C V} {V' : S.Etale} (b : V' ⟶ V) (v' : V'.left)
    (h : (directImageR1 f (isSheaf_locConstGroup X C)).obj.map b.op B.r1Class =
      (directImageR1 f (isSheaf_locConstGroup X C)).obj.map (b ≫ a).op A.r1Class) : ∃ z, AgreeAt a (A.mul z) (𝟙 V) B (b.left v') := by
  have hF := isSheaf_locConstGroup X C
  have hA := isDirectImageR1_directImageR1 f hF
  have h₁ : (directImageR1 f hF).obj.map b.op (directImageR1Class f hF V B.toR1) =
      (directImageR1 f hF).obj.map b.op (directImageR1Class f hF V (A.restrict a).toR1) := by
    refine h.trans ?_
    rw [op_comp, Functor.map_comp_apply]
    exact congrArg _ (map_r1Class (A.toRestrict a))
  obtain ⟨V₀, v, hv, ⟨v₀, hv₀⟩, ⟨φ⟩⟩ := hA.isLocallyIsoOverAt_of_map_eq (hF := hF) b h₁ v'
  let c : etaleOver V v ⟶ V := etaleOverHom V v
  obtain ⟨i⟩ := (isRestriction_restrict B c).nonempty_iso_of_etaleRestrictTorsor (isRestriction_restrict (A.restrict a) c) φ
  obtain ⟨Θ, hΘ⟩ := exists_isEquivariant_of_isRestriction (B := B.restrict c)
    ((isRestriction_restrict A a).comp (isRestriction_restrict (A.restrict a) c)) i.symm
  obtain ⟨V₁, d, v₁, z, hv₁, ⟨χ⟩⟩ := exists_hom_mul hΘ v₀
  refine ⟨z, V₁, d ≫ c, v₁, ?_, _, χ.nonempty_of_eq (Category.assoc _ _ _).symm, ?_⟩
  · exact (Scheme.Hom.comp_apply d.left c.left v₁).trans ((congrArg c.left hv₁).trans hv₀)
  · exact ((B.toRestrict c).comp ((B.restrict c).toRestrict d)).nonempty_of_eq (Category.comp_id _).symm

/-- Near each point of `S`, there are finitely many rigidified torsors, such that the class of each rigidified torsor is, near each point, the class of
exactly one of them. -/
theorem exists_family (hR : Scheme.IsLocallyConstantFiniteSheaf (directImageR1 f (isSheaf_locConstGroup X C))) (s : S) :
    ∃ (U : S.Etale) (u : U.left) (E : Type u) (_ : Finite E) (A : E → RigidTorsor ho C U), U.hom u = s ∧
      (∀ (V : S.Etale) (a : V ⟶ U) (B : RigidTorsor ho C V) (v : V.left), ∃ t z, AgreeAt a ((A t).mul z) (𝟙 V) B v) ∧
      ∀ (V : S.Etale) (a : V ⟶ U) (v : V.left) (t t' : E) (z z' : C), AgreeAt a ((A t).mul z) a ((A t').mul z') v → t = t' := by
  have hF := isSheaf_locConstGroup X C
  have hA := isDirectImageR1_directImageR1 f hF
  let R := directImageR1 f hF
  obtain ⟨W₀, e, he, w₀, hw₀, E, hE, ⟨i⟩⟩ := hR s
  let W₁ : S.Etale := (Scheme.Etale.map e).obj (Scheme.Etale.top W₀)
  obtain ⟨κ⟩ := Scheme.nonempty_constantValue (i.symm ≪≫ (Scheme.etalePullbackIsoRestrict e).app R)
  let γ (t : E) : R.obj.obj (op W₁) := κ.γ (Scheme.Etale.top W₀) t
  -- a rigidified torsor for each section
  have h₁ (t : E) : ∃ (V : S.Etale) (a : V ⟶ W₁) (v : V.left) (A : RigidTorsor ho C V), a.left v = w₀ ∧ R.obj.map a.op (γ t) = A.r1Class := by
    obtain ⟨V, a, P, ⟨v, hv⟩, hP⟩ := hA.exists_local W₁ (γ t) w₀
    obtain ⟨V', a', v', A, hv', hAP⟩ := exists_of_torsor (ho := ho) P v
    refine ⟨V', a' ≫ a, v', A, (Scheme.Hom.comp_apply a'.left a.left v').trans ((congrArg a.left hv').trans hv), ?_⟩
    rw [op_comp, Functor.map_comp_apply, hP]
    exact hA.map_eq a' P A.toR1 (isRestriction_etaleRestrictTorsor P a' hAP)
  choose V a v A₀ hv hA₀ using h₁
  obtain ⟨U, d, c, u, hu, hc⟩ := exists_common_nbhd (T := S) (W := W₁) w₀ V a v hv
  let A (t : E) : RigidTorsor ho C U := (A₀ t).restrict (c t)
  have hAγ (t : E) : (A t).r1Class = R.obj.map d.op (γ t) := by
    rw [← hc t, op_comp, Functor.map_comp_apply, hA₀]
    exact (map_r1Class ((A₀ t).toRestrict (c t))).symm
  refine ⟨U, u, E, hE, A, ?_, fun N b B n ↦ ?_, fun N b n t t' z z' hagree ↦ ?_⟩
  · have h₂ : d.left ≫ W₁.hom = U.hom := MorphismProperty.Over.w d
    have h₃ : W₁.hom = e := Category.id_comp e
    refine (congr($h₂ u)).symm.trans ((Scheme.Hom.comp_apply _ _ u).trans ((congrArg W₁.hom hu).trans ?_))
    exact (congr($h₃ w₀)).trans hw₀
  · -- the class of `B` is, near `n`, one of the sections `γ t`
    have hNe : Etale N.hom := N.prop
    let j := b ≫ d
    have hj := etale_left j
    let Y : W₀.Etale := Scheme.Etale.mk j.left
    let y : (Scheme.Etale.map e).obj Y ⟶ N := MorphismProperty.Over.homMk (𝟙 _) (by
      refine (Category.id_comp _).trans ((MorphismProperty.Over.w j).symm.trans ?_)
      exact congrArg (j.left ≫ ·) (Category.id_comp e))
    obtain ⟨Y', a', t, ⟨y', hy'⟩, ha'⟩ := κ.exists_local Y (R.obj.map y.op B.r1Class) n
    let g : (Scheme.Etale.map e).obj Y' ⟶ N := (Scheme.Etale.map e).map a' ≫ y
    have hg : g.left y' = n := (Scheme.Hom.comp_apply a'.left (𝟙 _) y').trans hy'
    have h₂ : R.obj.map g.op B.r1Class = R.obj.map (g ≫ b).op (A t).r1Class := by
      rw [hAγ, op_comp, Functor.map_comp_apply]
      refine ha'.trans ?_
      rw [← Functor.map_comp_apply, ← op_comp]
      let j' : Y' ⟶ Scheme.Etale.top W₀ := (Scheme.Etale.isTerminalTop W₀).from Y'
      refine (κ.map_γ j' t).symm.trans ?_
      have h₃ : (Scheme.Etale.map e).map j' = (g ≫ b) ≫ d := by
        refine MorphismProperty.Over.Hom.ext ?_
        have h₄ : j'.left = Y'.hom := (Category.comp_id _).symm.trans (MorphismProperty.Over.w j')
        have h₅ : a'.left ≫ j.left = Y'.hom := MorphismProperty.Over.w a'
        refine h₄.trans (h₅.symm.trans ?_)
        change _ = ((a'.left ≫ 𝟙 _) ≫ b.left) ≫ d.left
        rw [Category.comp_id, Category.assoc]
        rfl
      exact congrArg (fun r ↦ R.obj.map r.op (γ t)) h₃
    obtain ⟨z, hz⟩ := exists_agreeAt_mul g y' h₂
    exact ⟨t, z, hg ▸ hz⟩
  · obtain ⟨N', g, n', -, D, ⟨φ⟩, ⟨ψ⟩⟩ := hagree
    have h₂ : R.obj.map (g ≫ b).op (A t).r1Class = R.obj.map (g ≫ b).op (A t').r1Class :=
      (map_r1Class φ).trans (map_r1Class ψ).symm
    rw [hAγ, hAγ, ← Functor.map_comp_apply, ← Functor.map_comp_apply, ← op_comp] at h₂
    let j := (g ≫ b) ≫ d
    have hj := etale_left j
    let Y : W₀.Etale := Scheme.Etale.mk j.left
    let y : (Scheme.Etale.map e).obj Y ⟶ N' := MorphismProperty.Over.homMk (𝟙 _) (by
      refine (Category.id_comp _).trans ((MorphismProperty.Over.w j).symm.trans ?_)
      exact congrArg (j.left ≫ ·) (Category.id_comp e))
    let j' : Y ⟶ Scheme.Etale.top W₀ := (Scheme.Etale.isTerminalTop W₀).from Y
    have h₃ : (Scheme.Etale.map e).map j' = y ≫ j := MorphismProperty.Over.Hom.ext (by
      have h₄ : j'.left = Y.hom := (Category.comp_id _).symm.trans (MorphismProperty.Over.w j')
      exact h₄.trans (Category.id_comp _).symm)
    have h₄ (t : E) : κ.γ Y t = R.obj.map y.op (R.obj.map j.op (γ t)) := by
      rw [← Functor.map_comp_apply, ← op_comp, ← h₃]
      exact (κ.map_γ j' t).symm
    refine κ.γ_injective Y n' ?_
    rw [h₄, h₄]
    exact congrArg _ h₂

end Family

section Representatives

/-- Near each point of `U`, whether `A` agrees with `A`, with the trivialization multiplied by `z`, does not depend on the point. -/
theorem exists_nbhd_agreeAt {A : RigidTorsor ho C U} (hAut : Scheme.IsLocallyConstantFiniteSheaf A.autSheaf) (u : U.left) :
    ∃ (W : S.Etale) (d : W ⟶ U) (w : W.left), d.left w = u ∧ ∀ (V : S.Etale) (a : V ⟶ W) (v : V.left) (z : C),
      AgreeAt (a ≫ d) (A.mul z) (a ≫ d) A v → ∀ w' : W.left, AgreeAt d (A.mul z) d A w' := by
  obtain ⟨W₀, w, hw, H⟩ := exists_nbhd_aut hAut u
  have hW₀ : Etale W₀.hom := W₀.prop
  let W : S.Etale := etaleOver U W₀.hom
  let d : W ⟶ U := etaleOverHom U W₀.hom
  refine ⟨W, d, w, hw, fun V a v z hagree w' ↦ ?_⟩
  obtain ⟨N, e, n, hn, D, ⟨φ⟩, ⟨ψ⟩⟩ := hagree
  obtain ⟨h, hh⟩ := exists_isValue_of_hom φ ψ
  have hpt : (e ≫ a ≫ d).left n = W₀.hom ((e ≫ a).left n) := Scheme.Hom.comp_apply (e ≫ a).left d.left n
  obtain ⟨h', hh'⟩ := H _ h n ((e ≫ a).left n) z hpt (hh n)
  let i : Scheme.Etale.mk d.left ⟶ W₀ := MorphismProperty.Over.homMk (𝟙 _) (Category.id_comp _)
  obtain ⟨χ⟩ := nonempty_hom_of_isValue (a := d) (h := A.autSheaf.obj.map i.op h') fun v' ↦ IsValue.map i (hh' _)
  exact .of_hom χ (A.toRestrict d) w'

/-- **Representatives**: let `C` be a finite group such that `R¹f_* C` and the sheaves of automorphisms of the rigidified torsors are locally constant with
finite values. Near each point of `S`, there are finitely many rigidified torsors, such that each rigidified torsor agrees, near each point, with exactly one
of them. -/
theorem exists_representatives [Finite C] (hR : Scheme.IsLocallyConstantFiniteSheaf (directImageR1 f (isSheaf_locConstGroup X C)))
    (hAut : ∀ (U : S.Etale) (A : RigidTorsor ho C U), Scheme.IsLocallyConstantFiniteSheaf A.autSheaf) (s : S) :
    ∃ (U : S.Etale) (u : U.left) (J : Type u) (_ : Finite J) (A : J → RigidTorsor ho C U), U.hom u = s ∧
      (∀ (V : S.Etale) (a : V ⟶ U) (B : RigidTorsor ho C V) (v : V.left), ∃ j, AgreeAt a (A j) (𝟙 V) B v) ∧
      ∀ (V : S.Etale) (a : V ⟶ U) (v : V.left) (j j' : J), AgreeAt a (A j) a (A j') v → j = j' := by
  obtain ⟨U₁, u₁, E, hE, A₁, hu₁, hex, huniq⟩ := exists_family hR s
  choose W d w hw H using fun t ↦ exists_nbhd_agreeAt (hAut U₁ (A₁ t)) u₁
  obtain ⟨U, b, c, u, hu, hc⟩ := exists_common_nbhd (T := S) u₁ W d w hw
  -- all the rigidified torsors
  let B (j : E × C) : RigidTorsor ho C U := ((A₁ j.1).restrict b).mul j.2
  have hB (j : E × C) {N : S.Etale} (a : N ⟶ U) (n : N.left) : AgreeAt (a ≫ b) ((A₁ j.1).mul j.2) a (B j) n :=
    .of_restrict (((A₁ j.1).toRestrict b).mul j.2) a n
  let r : Setoid (E × C) :=
    { r j j' := ∀ p : U.left, AgreeAt (𝟙 U) (B j) (𝟙 U) (B j') p
      iseqv := ⟨fun j p ↦ .refl _ _ p, fun h p ↦ (h p).symm, fun h h' p ↦ (h p).trans (h' p)⟩ }
  have hr {j j' : E × C} (h : r j j') {N : S.Etale} (a : N ⟶ U) (n : N.left) : AgreeAt a (B j) a (B j') n := by
    have h₁ := AgreeAt.precomp a (h (a.left n))
    rwa [Category.comp_id] at h₁
  refine ⟨U, u, Quotient r, inferInstance, fun q ↦ B q.out, ?_, fun V a D v ↦ ?_, fun V a v q q' h ↦ ?_⟩
  · have h₂ : b.left ≫ U₁.hom = U.hom := MorphismProperty.Over.w b
    exact (congr($h₂ u)).symm.trans ((Scheme.Hom.comp_apply _ _ u).trans ((congrArg U₁.hom hu).trans hu₁))
  · obtain ⟨t, z, htz⟩ := hex V (a ≫ b) D v
    refine ⟨Quotient.mk r (t, z), ?_⟩
    exact (hr (Quotient.mk_out (s := r) (t, z)) a v).trans ((hB (t, z) a v).symm.trans htz)
  · rw [← Quotient.out_eq q, ← Quotient.out_eq q']
    refine Quotient.sound (s := r) fun p ↦ ?_
    obtain ⟨⟨t, z⟩, hq⟩ : ∃ j, j = q.out := ⟨_, rfl⟩
    obtain ⟨⟨t', z'⟩, hq'⟩ : ∃ j, j = q'.out := ⟨_, rfl⟩
    change AgreeAt a (B q.out) a (B q'.out) v at h
    rw [← hq, ← hq'] at h ⊢
    have h₁ : AgreeAt (a ≫ b) ((A₁ t).mul z) (a ≫ b) ((A₁ t').mul z') v := (hB (t, z) a v).trans (h.trans (hB (t', z') a v).symm)
    obtain rfl := huniq V (a ≫ b) v t t' z z' h₁
    have h₂ := h₁.mul_mul
    have h₃ : AgreeAt ((a ≫ c t) ≫ d t) ((A₁ t).mul (z * z'⁻¹)) ((a ≫ c t) ≫ d t) (A₁ t) v := by
      have h₄ : (a ≫ c t) ≫ d t = a ≫ b := by rw [Category.assoc, hc]
      rwa [h₄]
    have h₅ := H t V (a ≫ c t) v (z * z'⁻¹) h₃ ((c t).left p)
    have h₆ := (AgreeAt.precomp (c t) h₅).of_mul_mul
    rw [hc t, ← Category.id_comp b] at h₆
    exact (hB (t, z) (𝟙 U) p).symm.trans (h₆.trans (hB (t, z') (𝟙 U) p))

end Representatives

end RigidTorsor

end SGA.SGA1.ExposeXIII
