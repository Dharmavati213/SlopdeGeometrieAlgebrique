/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeXIII.ConstantGroupTorsor
import SGA.SGA1.ExposeXIII.RigidTorsorFinite
import SGA.SGA1.ExposeXIII.RigidTorsorGluing

/-!
# SGA 1, Exposé XIII, 4.3: the covering which classifies the rigidified torsors

* `RigidTorsor.germSheaf`: the sheaf on `S` of the rigidified torsors which agree locally with the members of a family.
* `RigidTorsor.exists_covering`: let `C` be a finite group, such that `R¹f_* C` and the sheaves of automorphisms of the rigidified torsors are locally
  constant with finite values. Then there are an étale covering `S₁` of `S` and a torsor `P` on `X ×_S S₁`, such that each rigidified torsor is, near each
  point, the inverse image of `P` by a map to `S₁`.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry Opposite
open AlgebraicGeometry.Scheme (SectionMap locConstGroup isSheaf_locConstGroup etaleRestrictTorsor etalePullback etaleYoneda locConstConstantGroup)

-- See the comment in `SGA.Foundations.Etale.Functoriality`.
set_option backward.isDefEq.respectTransparency false

namespace SGA.SGA1.ExposeXIII

namespace RigidTorsor

variable {X S : Scheme.{u}} {f : X ⟶ S} {o : S ⟶ X} {ho : o ≫ f = 𝟙 S} {C : Type u} [Group C]

section Sheaf

variable {I : Type u} {U : I → S.Etale} (A : ∀ i, RigidTorsor ho C (U i))

/-- Two restrictions of members of the family agree near each point. -/
def germSetoid (V : S.Etale) : Setoid (Σ i, (V ⟶ U i)) where
  r p q := ∀ v : V.left, AgreeAt p.2 (A p.1) q.2 (A q.1) v
  iseqv := ⟨fun _ v ↦ .refl _ _ v, fun h v ↦ (h v).symm, fun h h' v ↦ (h v).trans (h' v)⟩

/-- The presheaf of the restrictions of the members of the family, where restrictions are equal if they agree near each point. -/
def germPresheaf : S.Etaleᵒᵖ ⥤ Type u where
  obj V := Quotient (germSetoid A V.unop)
  map a := ↾(Quotient.map (sa := germSetoid A _) (sb := germSetoid A _) (fun p ↦ ⟨p.1, a.unop ≫ p.2⟩) fun _ _ h v ↦ AgreeAt.precomp a.unop (h (a.unop.left v)))
  map_id V := ConcreteCategory.hom_ext _ _ fun c ↦ by
    induction c using Quotient.inductionOn with | _ p
    refine congrArg (Quotient.mk (germSetoid A V.unop)) (Sigma.ext rfl (heq_of_eq (Category.id_comp p.2)))
  map_comp {V V' V''} a b := ConcreteCategory.hom_ext _ _ fun c ↦ by
    induction c using Quotient.inductionOn with | _ p
    refine congrArg (Quotient.mk (germSetoid A V''.unop)) (Sigma.ext rfl (heq_of_eq ?_))
    exact Category.assoc b.unop a.unop p.2

/-- The sheaf of the rigidified torsors which agree locally with the members of the family. -/
noncomputable def germSheaf : Sheaf S.smallEtaleTopology (Type u) := (presheafToSheaf S.smallEtaleTopology (Type u)).obj (germPresheaf A)

/-- The section of the sheaf given by a restriction of a member of the family. -/
noncomputable def germ {V : S.Etale} (i : I) (a : V ⟶ U i) : (germSheaf A).obj.obj (op V) :=
  (toSheafify S.smallEtaleTopology (germPresheaf A)).app (op V) (Quotient.mk (germSetoid A V) ⟨i, a⟩)

variable {A}

lemma map_germ {V V' : S.Etale} (b : V' ⟶ V) (i : I) (a : V ⟶ U i) : (germSheaf A).obj.map b.op (germ A i a) = germ A i (b ≫ a) :=
  (NatTrans.naturality_apply (toSheafify S.smallEtaleTopology (germPresheaf A)) b.op _).symm

lemma exists_germ {V : S.Etale} (x : (germSheaf A).obj.obj (op V)) (v : V.left) :
    ∃ (V' : S.Etale) (b : V' ⟶ V) (v' : V'.left) (i : I) (a : V' ⟶ U i), b.left v' = v ∧ (germSheaf A).obj.map b.op x = germ A i a := by
  have hs : Presheaf.IsLocallySurjective S.smallEtaleTopology (toSheafify S.smallEtaleTopology (germPresheaf A)) :=
    (S.smallEtaleTopology.W_toSheafify (germPresheaf A)).isLocallySurjective
  obtain ⟨V', b, v', ⟨y, hy⟩, hv⟩ := (Scheme.mem_smallEtaleTopology_iff _ _).1
    (Presheaf.imageSieve_mem S.smallEtaleTopology (toSheafify S.smallEtaleTopology (germPresheaf A)) x) v
  obtain ⟨⟨i, a⟩, rfl⟩ := Quotient.exists_rep y
  exact ⟨V', b, v', i, a, hv, hy.symm⟩

theorem germ_eq_iff {V : S.Etale} {i j : I} {a : V ⟶ U i} {b : V ⟶ U j} : germ A i a = germ A j b ↔ ∀ v, AgreeAt a (A i) b (A j) v := by
  refine ⟨fun h v ↦ ?_, fun h ↦ congrArg _ (Quotient.sound (s := germSetoid A V) h)⟩
  have hs : Presheaf.IsLocallyInjective S.smallEtaleTopology (toSheafify S.smallEtaleTopology (germPresheaf A)) :=
    (S.smallEtaleTopology.W_toSheafify (germPresheaf A)).isLocallyInjective
  obtain ⟨V', c, v', hc, hv⟩ := (Scheme.mem_smallEtaleTopology_iff _ _).1
    (Presheaf.equalizerSieve_mem S.smallEtaleTopology (toSheafify S.smallEtaleTopology (germPresheaf A)) (X := op V) _ _ h) v
  have h₁ := Quotient.exact (s := germSetoid A V') hc
  exact hv ▸ AgreeAt.of_precomp c (h₁ v')

end Sheaf

section LocallyConstant

/-- Near a point of `S`, let finitely many members of the family be such that each rigidified torsor agrees, near each point, with exactly one of them. Then
the sheaf is constant there. -/
theorem nonempty_germSheaf_iso {I : Type u} {U : I → S.Etale} {A : ∀ i, RigidTorsor ho C (U i)} {U' : S.Etale} {J : Type u} (k : J → I)
    (e : ∀ j, U' ⟶ U (k j))
    (hex : ∀ (V : S.Etale) (a : V ⟶ U') (B : RigidTorsor ho C V) (v : V.left), ∃ j, AgreeAt (a ≫ e j) (A (k j)) (𝟙 V) B v)
    (huniq : ∀ (V : S.Etale) (a : V ⟶ U') (v : V.left) (j j' : J), AgreeAt (a ≫ e j) (A (k j)) (a ≫ e j') (A (k j')) v → j = j') :
    Nonempty ((etalePullback U'.hom).obj (germSheaf A) ≅ (constantSheaf U'.left.smallEtaleTopology (Type u)).obj J) := by
  have hU' : Etale U'.hom := U'.prop
  let x (j : J) : (germSheaf A).obj.obj (op U') := germ A (k j) (e j)
  let a : Scheme.Etale.mk U'.hom ⟶ U' := MorphismProperty.Over.homMk (𝟙 _) (Category.id_comp _)
  refine nonempty_iso_constantSheaf_of_forall_isGoodAt (x := x) a fun p ↦ ⟨fun j j' W b w _ h ↦ ?_, fun W b w y _ ↦ ?_⟩
  · rw [map_germ, map_germ, germ_eq_iff] at h
    exact huniq W b w j j' (h w)
  · obtain ⟨W', c, w', i, d, hw', hc⟩ := exists_germ y w
    obtain ⟨j, hj⟩ := hex W' (c ≫ b) ((A i).restrict d) w'
    have h₁ : AgreeAt ((c ≫ b) ≫ e j) (A (k j)) d (A i) w' :=
      hj.trans (.of_hom ((A i).restrict d |>.toRestrict (𝟙 W')) ((((A i).toRestrict d).comp (((A i).restrict d).toRestrict (𝟙 W'))).nonempty_of_eq
        (Category.id_comp d)).some w')
    obtain ⟨N, g, n, hn, D, ⟨φ⟩, ⟨ψ⟩⟩ := h₁
    refine ⟨j, N, g ≫ c, ⟨n, (Scheme.Hom.comp_apply _ _ _).trans ((congrArg c.left hn).trans hw')⟩, ?_⟩
    rw [op_comp, Functor.map_comp_apply, hc, map_germ, map_germ, germ_eq_iff]
    intro n'
    exact .of_hom ψ ((φ.nonempty_of_eq (by simp only [Category.assoc])).some) n'

end LocallyConstant

section Covering

section Family

variable {I : Type u} {U : I → S.Etale} {A : ∀ i, RigidTorsor ho C (U i)} {S₁ : S.Etale}

/-- Let an étale scheme `S₁` represent the sheaf of the rigidified torsors which agree locally with the members of a family. Then there is a torsor on
`X ×_S S₁` such that each restriction of a member of the family is, near each point, the inverse image of it by the map to `S₁` which corresponds to the
restriction. -/
theorem exists_torsor_of_etaleYoneda_iso [Finite C] (hf : IsZeroAcyclic f) (i : (etaleYoneda S).obj S₁ ≅ germSheaf A) :
    ∃ P : Torsor (overEtale f S₁).smallEtaleTopology (locConstGroup (overEtale f S₁) C), ∀ (V : S.Etale) (k : I) (a : V ⟶ U k) (v : V.left),
      ∃ (V' : S.Etale) (b : V' ⟶ V) (v' : V'.left) (c : V' ⟶ S₁) (E : RigidTorsor ho C V'), b.left v' = v ∧ Nonempty (Hom (b ≫ a) (A k) E) ∧
        IsRestriction (F := locConstGroup X C) c P E.toR1 := by
  let g : (germSheaf A).obj.obj (op S₁) := i.hom.hom.app (op S₁) (𝟙 S₁)
  have hg {V : S.Etale} (x : (germSheaf A).obj.obj (op V)) : ∃ c : V ⟶ S₁, (germSheaf A).obj.map c.op g = x := by
    obtain ⟨c, hc⟩ := (Torsor.bijective_hom_app_of_isIso i.hom (op V)).2 x
    refine ⟨c, ?_⟩
    have h₁ := NatTrans.naturality_apply i.hom.hom c.op (𝟙 S₁)
    refine h₁.symm.trans (Eq.trans ?_ hc)
    exact congrArg (i.hom.hom.app (op V)) (Category.comp_id c)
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
  refine ⟨P, fun N j q n ↦ ?_⟩
  obtain ⟨d, hd⟩ := hg (germ A j q)
  let t := d.left n
  obtain ⟨N₃, r, r', n₃, hr, hn₃, -⟩ := Scheme.Etale.exists_fibreProd_of_left_eq d (a t) n (v t) (hv t).symm
  have h₁ : germ A j (r ≫ q) = germ A (k t) (r' ≫ c t) := by
    rw [← map_germ, ← map_germ, ← hd, ← hc, ← Functor.map_comp_apply, ← Functor.map_comp_apply, ← op_comp, ← op_comp, hr]
  obtain ⟨N₄, l, n₄, hn₄, E, ⟨φ⟩, ⟨ψ⟩⟩ := germ_eq_iff.1 h₁ n₃
  obtain ⟨ω⟩ := Hom.exists_lift (b := l ≫ r') ((A (k t)).toRestrict (c t)) (ψ.nonempty_of_eq (by simp only [Category.assoc])).some
  refine ⟨N₄, l ≫ r, n₄, (l ≫ r) ≫ d, E, ?_, φ.nonempty_of_eq (by simp only [Category.assoc]), ?_⟩
  · exact (Scheme.Hom.comp_apply l.left r.left n₄).trans ((congrArg r.left hn₄).trans hn₃)
  · obtain ⟨z⟩ := hP t
    have h₂ : IsRestriction (F := locConstGroup X C) (a t) P (D t).toR1 :=
      (isRestriction_etaleRestrictTorsor P (a t) rfl).of_iso (Iso.refl _) z
    have h₃ : IsRestriction (F := locConstGroup X C) ((l ≫ r') ≫ a t) P E.toR1 := h₂.comp (isRestriction_of_hom ω)
    have h₄ : (l ≫ r') ≫ a t = (l ≫ r) ≫ d := by rw [Category.assoc, ← hr, Category.assoc]
    rw [← h₄]
    exact h₃

end Family

/-- **The covering which classifies the rigidified torsors**: let `C` be a finite group, such that `R¹f_* C` and the sheaves of automorphisms of the
rigidified torsors are locally constant with finite values. Then there are an étale covering `S₁` of `S` and a torsor `P` under `C` on `X ×_S S₁`, such
that each rigidified torsor is, near each point, the inverse image of `P` by a map to `S₁`. -/
theorem exists_covering [Finite C] (hf : IsZeroAcyclic f)
    (hR : Scheme.IsLocallyConstantFiniteSheaf (directImageR1 f (isSheaf_locConstGroup X C)))
    (hAut : ∀ (U : S.Etale) (A : RigidTorsor ho C U), Scheme.IsLocallyConstantFiniteSheaf A.autSheaf) :
    ∃ (S₁ : S.Etale) (_ : IsFinite S₁.hom) (P : Torsor (overEtale f S₁).smallEtaleTopology (locConstGroup (overEtale f S₁) C)),
      ∀ (V : S.Etale) (B : RigidTorsor ho C V) (v : V.left), ∃ (V' : S.Etale) (b : V' ⟶ V) (v' : V'.left) (c : V' ⟶ S₁), b.left v' = v ∧
        IsRestriction (F := locConstGroup X C) c P (B.restrict b).toR1 := by
  choose U u J hJ A hu hex huniq using fun s ↦ exists_representatives (ho := ho) hR hAut s
  obtain ⟨U', hU'⟩ : ∃ U' : (Σ s : S, J s) → S.Etale, U' = fun k ↦ U k.1 := ⟨_, rfl⟩
  subst hU'
  obtain ⟨A', hA'⟩ : ∃ A' : ∀ k : Σ s : S, J s, RigidTorsor ho C (U k.1), ∀ s j, A' ⟨s, j⟩ = A s j := ⟨fun k ↦ A k.1 k.2, fun _ _ ↦ rfl⟩
  -- the sheaf is represented by a covering
  have hlc : Scheme.IsLocallyConstantFiniteSheaf (germSheaf A') := by
    intro s
    refine ⟨(U s).left, (U s).hom, (U s).prop, u s, hu s, J s, hJ s, ?_⟩
    refine nonempty_germSheaf_iso (A := A') (U' := U s) (fun j ↦ ⟨s, j⟩) (fun _ ↦ 𝟙 _) (fun V a B v ↦ ?_) fun V a v j j' h ↦ ?_
    · obtain ⟨j, hj⟩ := hex s V a B v
      exact ⟨j, by rw [Category.comp_id, hA']; exact hj⟩
    · rw [Category.comp_id, hA', hA'] at h
      exact huniq s V a v j j' h
  obtain ⟨S₁, hS₁, ⟨i⟩⟩ := exists_etaleYoneda_iso hlc
  obtain ⟨P, hP⟩ := exists_torsor_of_etaleYoneda_iso hf i
  refine ⟨S₁, hS₁, P, fun N B n ↦ ?_⟩
  -- near the point, `B` agrees with a member of the family
  let s : S := N.hom n
  obtain ⟨N₁, p, q, n₁, -, hn₁, -⟩ := Scheme.Etale.exists_fibreProd_of_left_eq ((Scheme.Etale.isTerminalTop S).from N)
    ((Scheme.Etale.isTerminalTop S).from (U s)) n (u s) (by
      have h₁ : ((Scheme.Etale.isTerminalTop S).from N).left = N.hom := (Category.comp_id _).symm.trans (MorphismProperty.Over.w _)
      have h₂ : ((Scheme.Etale.isTerminalTop S).from (U s)).left = (U s).hom := (Category.comp_id _).symm.trans (MorphismProperty.Over.w _)
      exact congr($h₁ n).trans ((hu s).symm.trans congr($h₂ (u s)).symm))
  obtain ⟨j, hj⟩ := hex s N₁ q (B.restrict p) n₁
  obtain ⟨N₂, e, n₂, hn₂, D₂, ⟨φ₂⟩, ⟨ψ₂⟩⟩ := hj
  obtain ⟨N₃, r, n₃, d, E, hn₃, ⟨φ⟩, hE⟩ := hP N₂ ⟨s, j⟩ (e ≫ q) n₂
  rw [hA'] at φ
  obtain ⟨χ⟩ := Hom.exists_lift (b := r) φ₂ φ
  let b : N₃ ⟶ N := r ≫ e ≫ p
  refine ⟨N₃, b, n₃, d, ?_, ?_⟩
  · refine (Scheme.Hom.comp_apply r.left (e ≫ p).left n₃).trans ((Scheme.Hom.comp_apply e.left p.left _).trans ?_)
    rw [hn₃, hn₂, hn₁]
  · have hBE : Nonempty (Hom b B E) := (((B.toRestrict p).comp ψ₂).comp χ).nonempty_of_eq (by simp only [b, Category.assoc, Category.id_comp])
    obtain ⟨η⟩ := hBE
    obtain ⟨y, -⟩ := exists_iso_of_isEquivariant η.smul (B.toRestrict b).smul
    exact hE.of_iso (Iso.refl _) y

end Covering

end RigidTorsor

end SGA.SGA1.ExposeXIII
