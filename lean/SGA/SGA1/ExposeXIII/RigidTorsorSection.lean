/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeXIII.RigidTorsorCovering

/-!
# SGA 1, Exposé XIII, 4.3.1: a section of `R¹f_* C` comes from a torsor, after an étale covering

Let `f : X ⟶ S` be `0`-acyclic with a section `o`, and `C` a finite group. Suppose that the sheaves of automorphisms of the torsors with a trivialization along `o` are locally constant
with finite values.

* `RigidTorsor.exists_covering_of_section`: for each section `z` of `R¹f_* C` over `S`, there are a surjective étale covering `S₁` of `S` and a torsor under `C` on `X ×_S S₁`, whose class
  is the restriction of `z` to `S₁`.

As in SGA, the covering `S₁` classifies the torsors of class `z` with a trivialization along `o`.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry Opposite
open AlgebraicGeometry.Scheme (SectionMap locConstGroup isSheaf_locConstGroup etaleRestrictTorsor etalePullback etaleYoneda locConstConstantGroup)

-- See the comment in `SGA.Foundations.Etale.Functoriality`.
set_option backward.isDefEq.respectTransparency false

namespace SGA.SGA1.ExposeXIII

namespace RigidTorsor

variable {X S : Scheme.{u}} {f : X ⟶ S} {o : S ⟶ X} {ho : o ≫ f = 𝟙 S} {C : Type u} [Group C]

/-- Near a point of `S`, let finitely many members of the family be such that each restriction of a member of the family agrees, near each point, with exactly one of them. Then the
sheaf of the family is constant there. -/
theorem nonempty_germSheaf_iso_of_family {I : Type u} {U : I → S.Etale} {A : ∀ i, RigidTorsor ho C (U i)} {U' : S.Etale} {J : Type u} (k : J → I)
    (e : ∀ j, U' ⟶ U (k j))
    (hex : ∀ (V : S.Etale) (a : V ⟶ U') (i : I) (d : V ⟶ U i) (v : V.left), ∃ j, AgreeAt (a ≫ e j) (A (k j)) d (A i) v)
    (huniq : ∀ (V : S.Etale) (a : V ⟶ U') (v : V.left) (j j' : J), AgreeAt (a ≫ e j) (A (k j)) (a ≫ e j') (A (k j')) v → j = j') :
    Nonempty ((etalePullback U'.hom).obj (germSheaf A) ≅ (constantSheaf U'.left.smallEtaleTopology (Type u)).obj J) := by
  have hU' : Etale U'.hom := U'.prop
  let x (j : J) : (germSheaf A).obj.obj (op U') := germ A (k j) (e j)
  let a : Scheme.Etale.mk U'.hom ⟶ U' := MorphismProperty.Over.homMk (𝟙 _) (Category.id_comp _)
  refine nonempty_iso_constantSheaf_of_forall_isGoodAt (x := x) a fun p ↦ ⟨fun j j' W b w _ h ↦ ?_, fun W b w y _ ↦ ?_⟩
  · rw [map_germ, map_germ, germ_eq_iff] at h
    exact huniq W b w j j' (h w)
  · obtain ⟨W', c, w', i, d, hw', hc⟩ := exists_germ y w
    obtain ⟨j, N, g, n, hn, D, ⟨φ⟩, ⟨ψ⟩⟩ := hex W' (c ≫ b) i d w'
    refine ⟨j, N, g ≫ c, ⟨n, (Scheme.Hom.comp_apply _ _ _).trans ((congrArg c.left hn).trans hw')⟩, ?_⟩
    rw [op_comp, Functor.map_comp_apply, hc, map_germ, map_germ, germ_eq_iff]
    intro n'
    exact .of_hom ψ ((φ.nonempty_of_eq (by simp only [Category.assoc])).some) n'

/-- Let an étale scheme `S₁` represent the sheaf of a family of rigidified torsors. Then there is a torsor on `X ×_S S₁` which is, over a covering of `S₁`, the restriction of members of the
family. -/
theorem exists_torsor_gluing_of_etaleYoneda_iso [Finite C] (hf : IsZeroAcyclic f) {I : Type u} {U : I → S.Etale} {A : ∀ i, RigidTorsor ho C (U i)} {S₁ : S.Etale}
    (i : (etaleYoneda S).obj S₁ ≅ germSheaf A) : ∃ P : Torsor (overEtale f S₁).smallEtaleTopology (locConstGroup (overEtale f S₁) C), ∀ t : S₁.left,
      ∃ (V : S.Etale) (a : V ⟶ S₁) (v : V.left) (k : I) (c : V ⟶ U k), a.left v = t ∧ IsRestriction (F := locConstGroup X C) a P ((A k).restrict c).toR1 := by
  let g : (germSheaf A).obj.obj (op S₁) := i.hom.hom.app (op S₁) (𝟙 S₁)
  -- the universal section is, locally, a member of the family
  choose V a v k c hv hc using fun t ↦ exists_germ g t
  let D (t : S₁.left) : RigidTorsor ho C (V t) := (A (k t)).restrict (c t)
  have hD : AgreeLocally a D := by
    intro t t' M b b' hbb m
    have h₁ : germ A (k t) (b ≫ c t) = germ A (k t') (b' ≫ c t') := by
      rw [← map_germ, ← map_germ, ← hc, ← hc, ← Functor.map_comp_apply, ← Functor.map_comp_apply, ← op_comp, ← op_comp, hbb]
    have h₂ := germ_eq_iff.1 h₁ m
    exact (AgreeAt.of_restrict ((A (k t)).toRestrict (c t)) b m).symm.trans
      (h₂.trans (AgreeAt.of_restrict ((A (k t')).toRestrict (c t')) b' m))
  -- a torsor has a section over a surjective étale scheme
  have hsec (t : S₁.left) : ∃ (W : (overEtale f (V t)).Etale) (_ : (D t).P.obj.obj (op W)), Function.Surjective W.hom := by
    obtain ⟨E, hE, ρ, hρ, ε, -, -⟩ := exists_isTorsorAction (locConstConstantGroup (overEtale f (V t)) C) (isSheaf_locConstGroup _ C) (D t).P
    exact ⟨E, ε E (𝟙 E), hρ.surjective.surj⟩
  choose W x hW using hsec
  obtain ⟨P, hP⟩ := exists_gluing hf hD x hW fun t ↦ ⟨t, v t, hv t⟩
  refine ⟨P, fun t ↦ ⟨V t, a t, v t, k t, c t, hv t, ?_⟩⟩
  obtain ⟨z⟩ := hP t
  exact (isRestriction_etaleRestrictTorsor P (a t) rfl).of_iso (Iso.refl _) z

/-- The image of a point under the map to the final étale scheme. -/
lemma from_top_left_apply (N : S.Etale) (n : N.left) : ((Scheme.Etale.isTerminalTop S).from N).left n = N.hom n := by
  have h₁ : ((Scheme.Etale.isTerminalTop S).from N).left = N.hom := (Category.comp_id _).symm.trans (MorphismProperty.Over.w _)
  exact congr($h₁ n)

/-- Near each point of `S`, the rigidified torsors whose class is a given section `z` of `R¹f_* C` agree locally with exactly one of finitely many. -/
theorem exists_representatives_of_section [Finite C] (hAut : ∀ (U : S.Etale) (A : RigidTorsor ho C U), Scheme.IsLocallyConstantFiniteSheaf A.autSheaf)
    (z : (directImageR1 f (isSheaf_locConstGroup X C)).obj.obj (op (Scheme.Etale.top S))) (s : S) :
    ∃ (U : S.Etale) (u : U.left) (J : Type u) (_ : Finite J) (_ : Nonempty J) (A : J → RigidTorsor ho C U), U.hom u = s ∧
      (∀ j, (A j).r1Class = (directImageR1 f (isSheaf_locConstGroup X C)).obj.map ((Scheme.Etale.isTerminalTop S).from U).op z) ∧
      (∀ (V : S.Etale) (a : V ⟶ U) (B : RigidTorsor ho C V) (v : V.left),
        B.r1Class = (directImageR1 f (isSheaf_locConstGroup X C)).obj.map ((Scheme.Etale.isTerminalTop S).from V).op z → ∃ j, AgreeAt a (A j) (𝟙 V) B v) ∧
      ∀ (V : S.Etale) (a : V ⟶ U) (v : V.left) (j j' : J), AgreeAt a (A j) a (A j') v → j = j' := by
  have hA := isDirectImageR1_directImageR1 f (isSheaf_locConstGroup X C)
  let R := directImageR1 f (isSheaf_locConstGroup X C)
  -- a rigidified torsor of class `z`
  obtain ⟨V, a, P, ⟨v, hv⟩, hP⟩ := hA.exists_local (Scheme.Etale.top S) z s
  obtain ⟨V', a', v', A₀, hv', hAP⟩ := exists_of_torsor (ho := ho) P v
  have hA₀ : A₀.r1Class = R.obj.map ((Scheme.Etale.isTerminalTop S).from V').op z := by
    have h₁ : (Scheme.Etale.isTerminalTop S).from V' = a' ≫ a := (Scheme.Etale.isTerminalTop S).hom_ext _ _
    rw [h₁, op_comp, Functor.map_comp_apply, hP]
    exact (hA.map_eq a' P A₀.toR1 (isRestriction_etaleRestrictTorsor P a' hAP)).symm
  obtain ⟨U, b, u, hu, H⟩ := exists_nbhd_agreeAt (hAut V' A₀) v'
  let B (c : C) : RigidTorsor ho C U := (A₀.restrict b).mul c
  have hBc (c : C) : (B c).r1Class = R.obj.map ((Scheme.Etale.isTerminalTop S).from U).op z := by
    have h₁ : (Scheme.Etale.isTerminalTop S).from U = b ≫ (Scheme.Etale.isTerminalTop S).from V' := (Scheme.Etale.isTerminalTop S).hom_ext _ _
    rw [h₁, op_comp, Functor.map_comp_apply, ← hA₀]
    exact (map_r1Class (A₀.toRestrict b)).symm
  have hB (c : C) {N : S.Etale} (a : N ⟶ U) (n : N.left) : AgreeAt (a ≫ b) (A₀.mul c) a (B c) n := .of_restrict ((A₀.toRestrict b).mul c) a n
  let r : Setoid (ULift.{u} C) :=
    { r j j' := ∀ p : U.left, AgreeAt (𝟙 U) (B j.down) (𝟙 U) (B j'.down) p
      iseqv := ⟨fun j p ↦ .refl _ _ p, fun h p ↦ (h p).symm, fun h h' p ↦ (h p).trans (h' p)⟩ }
  have hr {j j' : ULift.{u} C} (h : r j j') {N : S.Etale} (a : N ⟶ U) (n : N.left) : AgreeAt a (B j.down) a (B j'.down) n := by
    have h₁ := AgreeAt.precomp a (h (a.left n))
    rwa [Category.comp_id] at h₁
  refine ⟨U, u, Quotient r, inferInstance, ⟨Quotient.mk r ⟨1⟩⟩, fun q ↦ B q.out.down, ?_, fun q ↦ hBc _, fun V₁ a₁ D n hD ↦ ?_, fun V₁ a₁ n q q' h ↦ ?_⟩
  · have h₂ : b.left ≫ V'.hom = U.hom := MorphismProperty.Over.w b
    have h₃ : V'.hom v' = s := by
      rw [← from_top_left_apply, show (Scheme.Etale.isTerminalTop S).from V' = a' ≫ a from (Scheme.Etale.isTerminalTop S).hom_ext _ _]
      exact (Scheme.Hom.comp_apply a'.left a.left v').trans ((congrArg a.left hv').trans hv)
    exact (congr($h₂ u)).symm.trans ((Scheme.Hom.comp_apply _ _ u).trans ((congrArg V'.hom hu).trans h₃))
  · have h₁ : R.obj.map (𝟙 V₁).op D.r1Class = R.obj.map (𝟙 V₁ ≫ a₁ ≫ b).op A₀.r1Class := by
      rw [Category.id_comp, op_id, Functor.map_id_apply, hD, hA₀, ← Functor.map_comp_apply, ← op_comp]
      exact congrArg (fun q ↦ R.obj.map (Quiver.Hom.op q) z) ((Scheme.Etale.isTerminalTop S).hom_ext _ _)
    obtain ⟨c, hc⟩ := exists_agreeAt_mul (a := a₁ ≫ b) (A := A₀) (B := D) (𝟙 V₁) n h₁
    have hc' : AgreeAt (a₁ ≫ b) (A₀.mul c) (𝟙 V₁) D n := hc
    exact ⟨Quotient.mk r ⟨c⟩, (hr (Quotient.mk_out (s := r) ⟨c⟩) a₁ n).trans ((hB c a₁ n).symm.trans hc')⟩
  · rw [← Quotient.out_eq q, ← Quotient.out_eq q']
    refine Quotient.sound (s := r) fun p ↦ ?_
    obtain ⟨⟨c⟩, hq⟩ : ∃ j, j = q.out := ⟨_, rfl⟩
    obtain ⟨⟨c'⟩, hq'⟩ : ∃ j, j = q'.out := ⟨_, rfl⟩
    change AgreeAt a₁ (B q.out.down) a₁ (B q'.out.down) n at h
    rw [← hq, ← hq'] at h ⊢
    have h₁ : AgreeAt (a₁ ≫ b) (A₀.mul c) (a₁ ≫ b) (A₀.mul c') n := (hB c a₁ n).trans (h.trans (hB c' a₁ n).symm)
    have h₅ := H V₁ a₁ n (c * c'⁻¹) h₁.mul_mul p
    have h₆ := h₅.of_mul_mul
    rw [← Category.id_comp b] at h₆
    exact (hB c (𝟙 U) p).symm.trans (h₆.trans (hB c' (𝟙 U) p))

/-- **XIII 4.3.1**: let `f : X ⟶ S` be `0`-acyclic with a section `o`, and `C` a finite group, such that the sheaves of automorphisms of the torsors with a trivialization along `o` are locally
constant with finite values. For each section `z` of `R¹f_* C` over `S`, there are a surjective étale covering `S₁` of `S` and a torsor under `C` on `X ×_S S₁`, whose class in
`R¹f_* C` is the restriction of `z` to `S₁`. (In SGA the hypothesis is: `f` is locally `0`-acyclic, `C` is cohomologically proper in dimension `≤ 0`, and the direct image of the stack of
torsors is constructible, that is, these sheaves of automorphisms, seen on `S`, are constructible. By 1.16 they are then locally constant.) -/
theorem exists_covering_of_section [Finite C] (hf : IsZeroAcyclic f) (hAut : ∀ (U : S.Etale) (A : RigidTorsor ho C U), Scheme.IsLocallyConstantFiniteSheaf A.autSheaf)
    (z : (directImageR1 f (isSheaf_locConstGroup X C)).obj.obj (op (Scheme.Etale.top S))) :
    ∃ (S₁ : S.Etale) (_ : IsFinite S₁.hom) (_ : Surjective S₁.hom) (P : R1Torsor f (locConstGroup X C) S₁),
      directImageR1Class f (isSheaf_locConstGroup X C) S₁ P =
        (directImageR1 f (isSheaf_locConstGroup X C)).obj.map ((Scheme.Etale.isTerminalTop S).from S₁).op z := by
  have hR := isDirectImageR1_directImageR1 f (isSheaf_locConstGroup X C)
  let R := directImageR1 f (isSheaf_locConstGroup X C)
  choose U u J hJ hJ' A hu hcl hex huniq using fun s ↦ exists_representatives_of_section (ho := ho) hAut z s
  obtain ⟨U', hU'⟩ : ∃ U' : (Σ s : S, J s) → S.Etale, U' = fun k ↦ U k.1 := ⟨_, rfl⟩
  subst hU'
  obtain ⟨A', hA'⟩ : ∃ A' : ∀ k : Σ s : S, J s, RigidTorsor ho C (U k.1), ∀ s j, A' ⟨s, j⟩ = A s j := ⟨fun k ↦ A k.1 k.2, fun _ _ ↦ rfl⟩
  have hcl' (k : Σ s : S, J s) : (A' k).r1Class = R.obj.map ((Scheme.Etale.isTerminalTop S).from (U k.1)).op z := by
    obtain ⟨s, j⟩ := k
    rw [hA']
    exact hcl s j
  have hclr (k : Σ s : S, J s) {V : S.Etale} (c : V ⟶ U k.1) : ((A' k).restrict c).r1Class = R.obj.map ((Scheme.Etale.isTerminalTop S).from V).op z := by
    rw [show (Scheme.Etale.isTerminalTop S).from V = c ≫ (Scheme.Etale.isTerminalTop S).from (U k.1) from (Scheme.Etale.isTerminalTop S).hom_ext _ _, op_comp,
      Functor.map_comp_apply, ← hcl' k]
    exact (map_r1Class ((A' k).toRestrict c)).symm
  -- the sheaf is represented by a covering
  have hconst (s : S) : Nonempty ((etalePullback (U s).hom).obj (germSheaf A') ≅ (constantSheaf (U s).left.smallEtaleTopology (Type u)).obj (J s)) := by
    refine nonempty_germSheaf_iso_of_family (A := A') (U' := U s) (fun j ↦ ⟨s, j⟩) (fun _ ↦ 𝟙 _) (fun V a k d v ↦ ?_) fun V a v j j' h ↦ ?_
    · obtain ⟨j, hj⟩ := hex s V a ((A' k).restrict d) v (hclr k d)
      refine ⟨j, ?_⟩
      rw [Category.comp_id, hA']
      exact hj.trans (.of_hom ((A' k).restrict d |>.toRestrict (𝟙 V)) ((((A' k).toRestrict d).comp (((A' k).restrict d).toRestrict (𝟙 V))).nonempty_of_eq
        (Category.id_comp d)).some v)
    · rw [Category.comp_id, hA', hA'] at h
      exact huniq s V a v j j' h
  have hlc : Scheme.IsLocallyConstantFiniteSheaf (germSheaf A') := fun s ↦ ⟨(U s).left, (U s).hom, (U s).prop, u s, hu s, J s, hJ s, hconst s⟩
  obtain ⟨S₁, hS₁, ⟨i⟩⟩ := exists_etaleYoneda_iso hlc
  obtain ⟨P, hP⟩ := exists_torsor_gluing_of_etaleYoneda_iso hf i
  refine ⟨S₁, hS₁, ⟨fun s ↦ ?_⟩, P, ?_⟩
  · -- the sheaf has a section near `s`
    obtain ⟨j⟩ := hJ' s
    let x : (germSheaf A').obj.obj (op (U s)) := germ A' ⟨s, j⟩ (𝟙 (U s))
    let d : U s ⟶ S₁ := i.inv.hom.app (op (U s)) x
    refine ⟨d.left (u s), ?_⟩
    have h₁ : d.left ≫ S₁.hom = (U s).hom := MorphismProperty.Over.w d
    exact (Scheme.Hom.comp_apply d.left S₁.hom (u s)).symm.trans ((congr($h₁ (u s))).trans (hu s))
  · refine Scheme.eq_of_etaleAgreementLocus_eq_univ (F := R) fun t ↦ ?_
    obtain ⟨V, a, v, k, c, hv, h⟩ := hP t
    refine ⟨V, a, v, ?_, hv⟩
    rw [← Functor.map_comp_apply, ← op_comp, show a ≫ (Scheme.Etale.isTerminalTop S).from S₁ = (Scheme.Etale.isTerminalTop S).from V from
      (Scheme.Etale.isTerminalTop S).hom_ext _ _]
    exact (hR.map_eq a P _ h).trans (hclr k c)

end RigidTorsor

end SGA.SGA1.ExposeXIII
