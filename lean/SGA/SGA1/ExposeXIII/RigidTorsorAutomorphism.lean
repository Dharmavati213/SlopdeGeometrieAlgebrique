/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.Etale.TorsorHomSheafEtale
import SGA.SGA1.ExposeXIII.LocalValues
import SGA.SGA1.ExposeXIII.RigidTorsorLocal

/-!
# SGA 1, Exposé XIII, 4.3: automorphisms of a torsor, along the section

Let `A` be a rigidified torsor on `X ×_S U`, and `f_* Aut(A)` the sheaf on `U` of the automorphisms of the torsor (without the trivialization).

* `RigidTorsor.IsValue h v c`: at the point `v`, the automorphism `h` multiplies the trivialization by `c`.
* `RigidTorsor.exists_value`: every automorphism has a value at each point, and the value is a locally constant function.
* `RigidTorsor.exists_nbhd_aut`: if `f_* Aut(A)` is locally constant with finite values, then near each point the set of values does not depend on the
  point.
* `RigidTorsor.nonempty_hom_of_isValue`, `RigidTorsor.exists_isValue_of_hom`: an automorphism with the value `c` is the same as a map of rigidified torsors
  from `A`, with the trivialization multiplied by `c`, to `A`.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry Opposite
open AlgebraicGeometry.Scheme (SectionMap locConstGroup etaleRestrictTorsor etalePushforward ConstantValue)

-- See the comment in `SGA.Foundations.Etale.Functoriality`.
set_option backward.isDefEq.respectTransparency false

namespace SGA.SGA1.ExposeXIII

section Eval

variable {T : Scheme.{u}} {G : T.Etaleᵒᵖ ⥤ GrpCat.{u}} {P : Torsor T.smallEtaleTopology G} {V K K' : T.Etale}

/-- The value of an automorphism over `V` at a section over `K`, for `K ⟶ V`. -/
noncomputable def autEval (h : (Torsor.homSheaf P P).obj.obj (op V)) (k : K ⟶ V) (x : P.obj.obj (op K)) : P.obj.obj (op K) :=
  Torsor.homEvalAt (Torsor.homSheafEquiv P P K ((Torsor.homSheaf P P).obj.map k.op h)) x

lemma autEval_smul (h : (Torsor.homSheaf P P).obj.obj (op V)) (k : K ⟶ V) (g : G.obj (op K)) (x : P.obj.obj (op K)) :
    autEval h k (g • x) = g • autEval h k x :=
  Torsor.homEvalAt_smul _ g x

lemma homSheafEquiv_map (h : (Torsor.homSheaf P P).obj.obj (op V)) (k : K ⟶ V) :
    Torsor.homSheafEquiv P P K ((Torsor.homSheaf P P).obj.map k.op h) = Torsor.homRestrict P P k (Torsor.homSheafEquiv P P V h) := by
  obtain ⟨φ, rfl⟩ := (Torsor.homSheafEquiv P P V).symm.surjective h
  rw [Equiv.apply_symm_apply]
  exact (congrArg (Torsor.homSheafEquiv P P K) (Torsor.homPresheaf_map P P k φ)).trans (Equiv.apply_symm_apply _ _)

lemma autEval_eq (h : (Torsor.homSheaf P P).obj.obj (op V)) (k : K ⟶ V) (x : P.obj.obj (op K)) :
    autEval h k x = Torsor.homEvalAt (Torsor.homRestrict P P k (Torsor.homSheafEquiv P P V h)) x :=
  congrArg (fun φ ↦ Torsor.homEvalAt φ x) (homSheafEquiv_map h k)

lemma autEval_map (h : (Torsor.homSheaf P P).obj.obj (op V)) (k : K ⟶ V) (b : K' ⟶ K) (x : P.obj.obj (op K)) :
    autEval h (b ≫ k) (P.obj.map b.op x) = P.obj.map b.op (autEval h k x) := by
  have e : (Torsor.homSheaf P P).obj.map (b ≫ k).op h = (Torsor.homSheaf P P).obj.map b.op ((Torsor.homSheaf P P).obj.map k.op h) := by
    rw [op_comp, Functor.map_comp_apply]
  refine (congrArg (fun φ ↦ Torsor.homEvalAt (Torsor.homSheafEquiv P P K' φ) (P.obj.map b.op x)) e).trans ?_
  refine (congrArg (fun φ ↦ Torsor.homEvalAt φ (P.obj.map b.op x)) (homSheafEquiv_map _ b)).trans ?_
  exact Torsor.homEvalAt_homRestrict b _ x

lemma autEval_comp {V' : T.Etale} (h : (Torsor.homSheaf P P).obj.obj (op V)) (t : V' ⟶ V) (k : K ⟶ V') (x : P.obj.obj (op K)) :
    autEval ((Torsor.homSheaf P P).obj.map t.op h) k x = autEval h (k ≫ t) x := by
  have e : (Torsor.homSheaf P P).obj.map (k ≫ t).op h = (Torsor.homSheaf P P).obj.map k.op ((Torsor.homSheaf P P).obj.map t.op h) := by
    rw [op_comp, Functor.map_comp_apply]
  exact (congrArg (fun φ ↦ Torsor.homEvalAt (Torsor.homSheafEquiv P P K φ) x) e).symm

/-- The value of an automorphism given by an automorphism of the restriction. -/
lemma autEval_overHomOfRestrict {V₀ : Scheme.{u}} {v : V₀ ⟶ T} [Etale v] (j : etaleRestrictTorsor v P ⟶ etaleRestrictTorsor v P) (M : V₀.Etale)
    (k : (Scheme.Etale.map v).obj M ⟶ Scheme.Etale.mk v) (hk : k.left = M.hom) (x : P.obj.obj (op ((Scheme.Etale.map v).obj M))) :
    autEval ((Torsor.homSheafEquiv P P (Scheme.Etale.mk v)).symm (Scheme.overHomOfRestrict v j)) k x = j.hom.app (op M) x := by
  let E := Scheme.etaleOfOver v (Over.mk k)
  let b : M ⟶ E := MorphismProperty.Over.homMk (𝟙 _) ((Category.id_comp _).trans hk)
  have hb : (Scheme.Etale.map v).map b = Scheme.etaleOfOverInv v (Over.mk k) := MorphismProperty.Over.Hom.ext rfl
  refine (autEval_eq _ k x).trans ?_
  rw [Equiv.apply_symm_apply]
  change P.obj.map (Scheme.etaleOfOverInv v (Over.mk k)).op (j.hom.app (op E) (P.obj.map (Scheme.etaleOfOverHom v (Over.mk k)).op x)) = _
  rw [← hb]
  refine (NatTrans.naturality_apply j.hom b.op _).symm.trans (congrArg (j.hom.app (op M)) ?_)
  change P.obj.map ((Scheme.Etale.map v).map b).op (P.obj.map (Scheme.etaleOfOverHom v (Over.mk k)).op x) = x
  rw [hb, ← Functor.map_comp_apply, ← op_comp, Scheme.etaleOfOverInv_hom]
  exact Functor.map_id_apply P.obj _ x

end Eval

namespace RigidTorsor

variable {X S : Scheme.{u}} {f : X ⟶ S} {o : S ⟶ X} {ho : o ≫ f = 𝟙 S} {C : Type u} [Group C] {U : S.Etale}

/-- The scheme `X ×_S V`, for `V` étale over `U`, as an étale scheme over `X ×_S U`. -/
noncomputable abbrev overObj (f : X ⟶ S) {U : S.Etale} (V : U.left.Etale) : (overEtale f U).Etale := (Scheme.Etale.pullback (overBase f U)).obj V

/-- The projection `X ×_S V ⟶ V`. -/
noncomputable abbrev overObjBase (f : X ⟶ S) {U : S.Etale} (V : U.left.Etale) : (overObj f V).left ⟶ V.left := pullback.fst V.hom (overBase f U)

/-- The sheaf on `U` of the automorphisms of the torsor of `A`. -/
noncomputable abbrev autSheaf (A : RigidTorsor ho C U) : Sheaf U.left.smallEtaleTopology (Type u) :=
  (etalePushforward (overBase f U)).obj (Torsor.homSheaf A.P A.P)

variable {A : RigidTorsor ho C U} {V V' : U.left.Etale}

/-- At the point `v`, the automorphism `h` multiplies the trivialization by `c`. -/
def IsValue (A : RigidTorsor ho C U) {V : U.left.Etale} (h : A.autSheaf.obj.obj (op V)) (v : V.left) (c : C) : Prop :=
  ∃ (K : (overEtale f U).Etale) (k : K ⟶ overObj f V) (x : A.P.obj.obj (op K)) (N : U.left.Etale) (l : N.left ⟶ K.left)
    (hl : l ≫ K.hom = N.hom ≫ secAt ho U) (n : N.left), (l ≫ k.left ≫ overObjBase f V) n = v ∧
      (show LocallyConstant N.left C from A.τ.app l hl (autEval h k x)) n = (show LocallyConstant N.left C from A.τ.app l hl x) n * c

lemma base_eq {K : (overEtale f U).Etale} (k : K ⟶ overObj f V) {N : U.left.Etale} {l : N.left ⟶ K.left}
    (hl : l ≫ K.hom = N.hom ≫ secAt ho U) : (l ≫ k.left ≫ overObjBase f V) ≫ V.hom = N.hom := by
  have h₁ : k.left ≫ (overObj f V).hom = K.hom := MorphismProperty.Over.w k
  have h₂ : overObjBase f V ≫ V.hom = (overObj f V).hom ≫ overBase f U := pullback.condition
  rw [Category.assoc, Category.assoc, h₂, reassoc_of% h₁, reassoc_of% hl, secAt_base]
  exact Category.comp_id _

/-- The value can be computed with any section. -/
theorem IsValue.forall {h : A.autSheaf.obj.obj (op V)} {v : V.left} {c : C} (H : IsValue A h v c) {K : (overEtale f U).Etale}
    (k : K ⟶ overObj f V) (x : A.P.obj.obj (op K)) {N : U.left.Etale} (l : N.left ⟶ K.left) (hl : l ≫ K.hom = N.hom ≫ secAt ho U) (n : N.left)
    (hn : (l ≫ k.left ≫ overObjBase f V) n = v) :
    (show LocallyConstant N.left C from A.τ.app l hl (autEval h k x)) n = (show LocallyConstant N.left C from A.τ.app l hl x) n * c := by
  obtain ⟨K', k', x', N', l', hl', n', hn', H'⟩ := H
  let q : N ⟶ V := MorphismProperty.Over.homMk (l ≫ k.left ≫ overObjBase f V) (base_eq k hl)
  let q' : N' ⟶ V := MorphismProperty.Over.homMk (l' ≫ k'.left ≫ overObjBase f V) (base_eq k' hl')
  obtain ⟨N'', p, p', z, hpq, hz, hz'⟩ := Scheme.Etale.exists_fibreProd_of_left_eq q q' n n' (hn.trans hn'.symm)
  let K'' := Scheme.Etale.fibreOver k k'
  have hpl : (p.left ≫ l) ≫ K.hom = N''.hom ≫ secAt ho U := by rw [Category.assoc, hl, ← Category.assoc, MorphismProperty.Over.w p]
  have hpl' : (p'.left ≫ l') ≫ K'.hom = N''.hom ≫ secAt ho U := by rw [Category.assoc, hl', ← Category.assoc, MorphismProperty.Over.w p']
  have hpp : p.left ≫ l ≫ k.left ≫ overObjBase f V = p'.left ≫ l' ≫ k'.left ≫ overObjBase f V := congrArg (fun r ↦ r.left) hpq
  have hcomm : (p.left ≫ l) ≫ k.left = (p'.left ≫ l') ≫ k'.left := by
    refine pullback.hom_ext (f := V.hom) (g := overBase f U) ?_ ?_
    · simpa only [Category.assoc] using hpp
    · have h₁ : k.left ≫ (overObj f V).hom = K.hom := MorphismProperty.Over.w k
      have h₂ : k'.left ≫ (overObj f V).hom = K'.hom := MorphismProperty.Over.w k'
      refine (Category.assoc _ _ _).trans ((congrArg ((p.left ≫ l) ≫ ·) h₁).trans (hpl.trans ?_))
      exact ((Category.assoc _ _ _).trans ((congrArg ((p'.left ≫ l') ≫ ·) h₂).trans hpl')).symm
  let l'' : N''.left ⟶ K''.left := pullback.lift (p.left ≫ l) (p'.left ≫ l') hcomm
  let r : K'' ⟶ K := Scheme.Etale.fibreOverFst k k'
  let r' : K'' ⟶ K' := Scheme.Etale.fibreOverSnd k k'
  have hr : l'' ≫ r.left = p.left ≫ l := pullback.lift_fst _ _ _
  have hr' : l'' ≫ r'.left = p'.left ≫ l' := pullback.lift_snd _ _ _
  have hrr : r ≫ k = r' ≫ k' := Scheme.Etale.fibreOver_condition k k'
  have hl'' : l'' ≫ K''.hom = N''.hom ≫ secAt ho U := by
    rw [← MorphismProperty.Over.w r, reassoc_of% hr]
    simpa only [Category.assoc] using hpl
  -- the trivializations on the fibre product
  have e (y : A.P.obj.obj (op K)) : (show LocallyConstant N''.left C from A.τ.app l'' hl'' (A.P.obj.map r.op y)) z =
      (show LocallyConstant N.left C from A.τ.app l hl y) n := by
    have e₁ := A.τ.app_map l'' hl'' r (p.left ≫ l) hpl hr y
    rw [e₁, A.τ_congr p l hl (p.left ≫ l) hpl rfl y z, hz]
  have e' (y : A.P.obj.obj (op K')) : (show LocallyConstant N''.left C from A.τ.app l'' hl'' (A.P.obj.map r'.op y)) z =
      (show LocallyConstant N'.left C from A.τ.app l' hl' y) n' := by
    have e₁ := A.τ.app_map l'' hl'' r' (p'.left ≫ l') hpl' hr' y
    rw [e₁, A.τ_congr p' l' hl' (p'.left ≫ l') hpl' rfl y z, hz']
  let g := A.P.diff (A.P.obj.map r'.op x') (A.P.obj.map r.op x)
  have hg : g • A.P.obj.map r'.op x' = A.P.obj.map r.op x := A.P.diff_smul _ _
  have hev : A.P.obj.map r.op (autEval h k x) = g • A.P.obj.map r'.op (autEval h k' x') := by
    rw [← autEval_map, ← hg, autEval_smul, hrr, autEval_map]
  rw [← e, ← e, hev, ← hg]
  have s₁ := congrArg (fun φ : LocallyConstant N''.left C ↦ φ z) (A.smul l'' hl'' g (A.P.obj.map r'.op (autEval h k' x')))
  have s₂ := congrArg (fun φ : LocallyConstant N''.left C ↦ φ z) (A.smul l'' hl'' g (A.P.obj.map r'.op x'))
  refine s₁.trans ?_
  refine Eq.trans ?_ (congrArg (· * c) s₂).symm
  refine (congrArg (_ * ·) ((e' _).trans H')).trans ?_
  refine (mul_assoc _ _ _).symm.trans ?_
  exact congrArg (fun t ↦ _ * t * c) (e' x').symm

/-- There is at most one value. -/
theorem IsValue.unique {h : A.autSheaf.obj.obj (op V)} {v : V.left} {c c' : C} (H : IsValue A h v c) (H' : IsValue A h v c') : c = c' := by
  obtain ⟨K, k, x, N, l, hl, n, hn, e⟩ := H'
  exact mul_left_cancel ((H.forall k x l hl n hn).symm.trans e)

/-- The value of a restriction. -/
lemma IsValue.of_map {h : A.autSheaf.obj.obj (op V)} (b : V' ⟶ V) {v : V'.left} {c : C} (H : IsValue A (A.autSheaf.obj.map b.op h) v c) :
    IsValue A h (b.left v) c := by
  obtain ⟨K, k, x, N, l, hl, n, hn, e⟩ := H
  let t : overObj f V' ⟶ overObj f V := (Scheme.Etale.pullback (overBase f U)).map b
  refine ⟨K, k ≫ t, x, N, l, hl, n, ?_, ?_⟩
  · have ht : t.left ≫ overObjBase f V = overObjBase f V' ≫ b.left := Scheme.Etale.pullback_map_left_fst _ _
    have h₁ : l ≫ (k ≫ t).left ≫ overObjBase f V = (l ≫ k.left ≫ overObjBase f V') ≫ b.left := by
      change l ≫ (k.left ≫ t.left) ≫ overObjBase f V = _
      rw [Category.assoc, ht, Category.assoc, Category.assoc]
    rw [h₁, Scheme.Hom.comp_apply, hn]
  · rw [← autEval_comp h t k x]
    exact e

/-- The value exists. -/
theorem exists_isValue (h : A.autSheaf.obj.obj (op V)) (v : V.left) : ∃ c, IsValue A h v c := by
  let σ : V.left ⟶ (overObj f V).left := pullback.lift (𝟙 _) (V.hom ≫ secAt ho U) (by
    rw [Category.assoc, secAt_base, Category.id_comp]
    exact (Category.comp_id _).symm)
  have hσ : σ ≫ overObjBase f V = 𝟙 _ := pullback.lift_fst _ _ _
  have hσ' : σ ≫ (overObj f V).hom = V.hom ≫ secAt ho U := pullback.lift_snd _ _ _
  obtain ⟨K, k, z, ⟨x⟩, hz⟩ := (Scheme.mem_smallEtaleTopology_iff _ _).1 (A.P.nonemptySieve_mem (overObj f V)) (σ v)
  have hk := etale_left k
  have hV : Etale V.hom := V.prop
  obtain ⟨n, -, hn⟩ := Scheme.Pullback.exists_preimage_pullback (f := k.left) (g := σ) z v hz
  let N : U.left.Etale := Scheme.Etale.mk (pullback.snd k.left σ ≫ V.hom)
  let l : N.left ⟶ K.left := pullback.fst k.left σ
  have hl : l ≫ K.hom = N.hom ≫ secAt ho U := by
    change pullback.fst k.left σ ≫ K.hom = (pullback.snd k.left σ ≫ V.hom) ≫ secAt ho U
    rw [← MorphismProperty.Over.w k, pullback.condition_assoc, hσ', Category.assoc]
  refine ⟨_, K, k, x, N, l, hl, n, ?_, (mul_inv_cancel_left _ _).symm⟩
  have h₁ : l ≫ k.left ≫ overObjBase f V = pullback.snd k.left σ := by
    change pullback.fst k.left σ ≫ k.left ≫ overObjBase f V = _
    rw [pullback.condition_assoc, hσ, Category.comp_id]
  exact congr($h₁ n).trans hn

/-- The points where an automorphism has a given value form an open set. -/
lemma isOpen_isValue (h : A.autSheaf.obj.obj (op V)) (c : C) : IsOpen {v | IsValue A h v c} := by
  rw [isOpen_iff_forall_mem_open]
  rintro _ ⟨K, k, x, N, l, hl, n, rfl, e⟩
  let q : N ⟶ V := MorphismProperty.Over.homMk (l ≫ k.left ≫ overObjBase f V) (base_eq k hl)
  have hq := etale_left q
  let φ : LocallyConstant N.left C := A.τ.app l hl (autEval h k x)
  let ψ : LocallyConstant N.left C := A.τ.app l hl x
  have hO : IsOpen {m | φ m = ψ m * c} :=
    (φ.isLocallyConstant.prodMk (ψ.map (· * c)).isLocallyConstant) {p | p.1 = p.2}
  refine ⟨q.left '' {m | φ m = ψ m * c}, ?_, q.left.isOpenMap _ hO, ⟨n, e, rfl⟩⟩
  rintro _ ⟨m, hm, rfl⟩
  exact ⟨K, k, x, N, l, hl, m, rfl, hm⟩

/-- The value of an automorphism is a locally constant function. -/
theorem exists_value (h : A.autSheaf.obj.obj (op V)) : ∃ ρ : LocallyConstant V.left C, ∀ v, IsValue A h v (ρ v) := by
  let ρ (v : V.left) : C := (exists_isValue h v).choose
  have hρ (v) : IsValue A h v (ρ v) := (exists_isValue h v).choose_spec
  refine ⟨⟨ρ, (IsLocallyConstant.iff_exists_open _).2 fun v ↦ ⟨_, isOpen_isValue h (ρ v), hρ v, fun v' hv' ↦ (hρ v').unique hv'⟩⟩, hρ⟩

/-- The value of a restriction. -/
lemma IsValue.map {h : A.autSheaf.obj.obj (op V)} (b : V' ⟶ V) {v : V'.left} {c : C} (H : IsValue A h (b.left v) c) :
    IsValue A (A.autSheaf.obj.map b.op h) v c := by
  obtain ⟨c', hc'⟩ := exists_isValue (A.autSheaf.obj.map b.op h) v
  rwa [H.unique (hc'.of_map b)]

/-- If the sheaf of automorphisms is locally constant with finite values, then near each point the set of the values does not depend on the point. -/
theorem exists_nbhd_aut (hH : Scheme.IsLocallyConstantFiniteSheaf A.autSheaf) (u : U.left) : ∃ (W : U.left.Etale) (w : W.left), W.hom w = u ∧
    ∀ (V : U.left.Etale) (h : A.autSheaf.obj.obj (op V)) (v : V.left) (w' : W.left) (c : C), V.hom v = W.hom w' → IsValue A h v c →
      ∃ h' : A.autSheaf.obj.obj (op W), ∀ w'', IsValue A h' w'' c := by
  obtain ⟨W₀, e, he, w₀, hw₀, E, hE, ⟨i⟩⟩ := hH u
  let W₁ : U.left.Etale := (Scheme.Etale.map e).obj (Scheme.Etale.top W₀)
  obtain ⟨κ⟩ := Scheme.nonempty_constantValue (i.symm ≪≫ (Scheme.etalePullbackIsoRestrict e).app A.autSheaf)
  let γ (t : E) : A.autSheaf.obj.obj (op W₁) := κ.γ (Scheme.Etale.top W₀) t
  choose ρ hρ using fun t ↦ exists_value (γ t)
  -- the open part of `W₁` where the values are the same as at `w₀`
  let O : W₁.left.Opens := ⟨⋂ t, ρ t ⁻¹' {ρ t w₀}, isOpen_iInter_of_finite fun t ↦ (ρ t).isLocallyConstant _⟩
  have hO (w : W₁.left) (hw : w ∈ O) (t : E) : ρ t w = ρ t w₀ := Set.mem_iInter.1 hw t
  obtain ⟨w, hw⟩ := mem_range_openEtaleι W₁ O (w := w₀) (Set.mem_iInter.2 fun t ↦ rfl)
  refine ⟨openEtale W₁ O, w, ?_, fun V h v w' c hvw hc ↦ ?_⟩
  · refine (Scheme.Hom.comp_apply _ _ w).trans ((congrArg W₁.hom hw).trans ?_)
    exact (Scheme.Hom.comp_apply _ _ w₀).trans hw₀
  -- near `v`, the automorphism `h` is one of the sections `γ t`
  let y : W₁.left := (openEtaleι W₁ O).left w'
  have hy : y ∈ O := openEtaleι_mem W₁ O w'
  have hvy : V.hom v = W₁.hom y := hvw.trans (Scheme.Hom.comp_apply _ _ w')
  obtain ⟨z, hz, hz'⟩ := Scheme.Pullback.exists_preimage_pullback (f := V.hom) (g := W₁.hom) v y hvy
  have hVe : Etale V.hom := V.prop
  let Z : W₀.Etale := Scheme.Etale.mk (pullback.snd V.hom W₁.hom)
  let p : (Scheme.Etale.map e).obj Z ⟶ V := MorphismProperty.Over.homMk (pullback.fst V.hom W₁.hom) (by
    refine pullback.condition.trans ?_
    exact congrArg (pullback.snd V.hom W₁.hom ≫ ·) (Category.id_comp e))
  let j : Z ⟶ Scheme.Etale.top W₀ := (Scheme.Etale.isTerminalTop W₀).from Z
  have hj : j.left = pullback.snd V.hom W₁.hom := (Category.comp_id _).symm.trans (MorphismProperty.Over.w j)
  obtain ⟨Z', a, t, ⟨z', hz'a⟩, ha⟩ := κ.exists_local Z (A.autSheaf.obj.map p.op h) z
  have e₁ : IsValue A (A.autSheaf.obj.map ((Scheme.Etale.map e).map a).op (A.autSheaf.obj.map p.op h)) z' c := by
    refine IsValue.map _ (IsValue.map _ ?_)
    have h₁ : p.left (a.left z') = v := (congrArg p.left hz'a).trans hz
    exact h₁ ▸ hc
  have e₂ : A.autSheaf.obj.map ((Scheme.Etale.map e).map a).op (A.autSheaf.obj.map p.op h) =
      A.autSheaf.obj.map ((Scheme.Etale.map e).map (a ≫ j)).op (γ t) := by
    refine ha.trans ?_
    exact (κ.map_γ (a ≫ j) t).symm
  rw [e₂] at e₁
  have e₃ := e₁.of_map
  have e₄ : ((Scheme.Etale.map e).map (a ≫ j)).left z' = y := by
    refine (Scheme.Hom.comp_apply a.left j.left z').trans ?_
    rw [hz'a, hj]
    exact hz'
  have e₅ : ρ t w₀ = c := by
    rw [← hO y hy t]
    exact (hρ t y).unique (e₄ ▸ e₃)
  refine ⟨A.autSheaf.obj.map (openEtaleι W₁ O).op (γ t), fun w'' ↦ IsValue.map _ ?_⟩
  have e₆ := hρ t ((openEtaleι W₁ O).left w'')
  rwa [hO _ (openEtaleι_mem W₁ O w'') t, e₅] at e₆

section Hom

variable {V : S.Etale} (a : V ⟶ U)

/-- A scheme étale over `X ×_S V`, over the scheme `X ×_S V`. -/
noncomputable def toOverObj (M : (overEtale f V).Etale) : (Scheme.Etale.map (overMap f a)).obj M ⟶ overObj f (Scheme.Etale.mk a.left) :=
  MorphismProperty.Over.homMk (pullback.lift (M.hom ≫ overBase f V) (M.hom ≫ overMap f a) (by
    refine (Category.assoc _ _ _).trans ?_
    rw [Category.assoc, overMap_base]
    rfl)) (pullback.lift_snd _ _ _)

/-- A map of étale schemes over `X ×_S V ⟶ X ×_S U`, over `X ×_S U`. -/
noncomputable abbrev ofOverMap {K : (overEtale f U).Etale} {M : (overEtale f V).Etale} (k : M.left ⟶ K.left) (hk : k ≫ K.hom = M.hom ≫ overMap f a) :
    (Scheme.Etale.map (overMap f a)).obj M ⟶ K := MorphismProperty.Over.homMk k hk

variable (h : A.autSheaf.obj.obj (op (Scheme.Etale.mk a.left)))

/-- The map from a torsor to its restriction, given by an automorphism. -/
noncomputable def autMap : SectionMap (overMap f a) A.P.obj (A.restrict a).P.obj where
  app {K M} k hk x := autEval (P := A.P) (K := (Scheme.Etale.map (overMap f a)).obj M) h (toOverObj a M) (A.P.obj.map (ofOverMap a k hk).op x)
  map_app {K M M'} k hk b k' hk' hb x := by
    refine (autEval_map h (toOverObj a M) ((Scheme.Etale.map (overMap f a)).map b) (A.P.obj.map (ofOverMap a k hk).op x)).symm.trans ?_
    have e₁ : (Scheme.Etale.map (overMap f a)).map b ≫ toOverObj a M = toOverObj a M' := by
      refine MorphismProperty.Over.Hom.ext (pullback.hom_ext ?_ ?_)
      · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pullback.lift_fst _ _ _)).trans (Eq.trans ?_ (pullback.lift_fst _ _ _).symm))
        exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ overBase f V) (MorphismProperty.Over.w b))
      · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pullback.lift_snd _ _ _)).trans (Eq.trans ?_ (pullback.lift_snd _ _ _).symm))
        exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ overMap f a) (MorphismProperty.Over.w b))
    have e₂ : (Scheme.Etale.map (overMap f a)).map b ≫ ofOverMap a k hk = ofOverMap a k' hk' := MorphismProperty.Over.Hom.ext hb
    rw [e₁, ← Functor.map_comp_apply, ← op_comp, e₂]
  app_map {K K' M} k hk b k' hk' hb x := by
    have e₂ : ofOverMap a k hk ≫ b = ofOverMap a k' hk' := MorphismProperty.Over.Hom.ext hb
    rw [← Functor.map_comp_apply, ← op_comp, e₂]

lemma isEquivariant_autMap : SectionMap.IsEquivariant (G := locConstGroup (overEtale f U) C) (G' := locConstGroup (overEtale f V) C) (P := A.P)
    (P' := (A.restrict a).P) (lcMap C (overMap f a)) (autMap a h) := by
  intro K M k hk g x
  refine (congrArg (autEval h (toOverObj a M)) (A.P.map_smul' (ofOverMap a k hk).op g x)).trans ?_
  exact autEval_smul h (toOverObj a M) _ _

variable {a h}

/-- An automorphism with the value `c` at each point is a map of rigidified torsors. -/
theorem nonempty_hom_of_isValue {c : C} (H : ∀ v, IsValue A h v c) : Nonempty (Hom a (A.mul c) (A.restrict a)) := by
  refine ⟨⟨autMap a h, isEquivariant_autMap a h, fun {K M} k hk {N} l hl hl' x ↦ LocallyConstant.ext fun n ↦ ?_⟩⟩
  have hl₁ : l ≫ ((Scheme.Etale.map (overMap f a)).obj M).hom = ((Scheme.Etale.map a.left).obj N).hom ≫ secAt ho U := by
    change l ≫ M.hom ≫ overMap f a = (N.hom ≫ a.left) ≫ secAt ho U
    rw [reassoc_of% hl, secAt_overMap, Category.assoc]
  have e₁ := (H ((l ≫ (toOverObj a M).left ≫ overObjBase f (Scheme.Etale.mk a.left)) n)).forall (toOverObj a M)
    (A.P.obj.map (ofOverMap a k hk).op x) (N := (Scheme.Etale.map a.left).obj N) l hl₁ n rfl
  refine e₁.trans (congrArg (fun φ : LocallyConstant N.left C ↦ φ n * c) ?_)
  exact A.τ.app_map (W := K) (W' := (Scheme.Etale.map (overMap f a)).obj M) (V := (Scheme.Etale.map a.left).obj N) l hl₁ (ofOverMap a k hk) (l ≫ k) hl'
    rfl x

/-- Two maps of rigidified torsors, from `A` and from `A` with the trivialization multiplied by `z`, give an automorphism with the value `z`. -/
theorem exists_isValue_of_hom {D : RigidTorsor ho C V} {z : C} (φ : Hom a (A.mul z) D) (ψ : Hom a A D) :
    ∃ h : A.autSheaf.obj.obj (op (Scheme.Etale.mk a.left)), ∀ v, IsValue A h v z := by
  obtain ⟨i₁, hi₁⟩ := exists_iso_of_isEquivariant (A.toRestrict a).smul φ.smul
  obtain ⟨i₂, hi₂⟩ := exists_iso_of_isEquivariant (A.toRestrict a).smul ψ.smul
  let j : (A.restrict a).P ≅ (A.restrict a).P := i₁ ≪≫ i₂.symm
  let h' := (Torsor.homSheafEquiv A.P A.P (Scheme.Etale.mk (overMap f a))).symm (Scheme.overHomOfRestrict (overMap f a) j.hom)
  let t : overObj f (Scheme.Etale.mk a.left) ⟶ Scheme.Etale.mk (overMap f a) := MorphismProperty.Over.homMk
    (pullback.lift (pullback.fst a.left (overBase f U)) (pullback.snd a.left (overBase f U) ≫ overProj f U) (by
      rw [← MorphismProperty.Over.w a, pullback.condition_assoc, Category.assoc]
      exact congrArg (pullback.snd a.left (overBase f U) ≫ ·) pullback.condition)) (by
      change _ ≫ overMap f a = pullback.snd a.left (overBase f U)
      apply pullback.hom_ext
      · change (_ ≫ overMap f a) ≫ overBase f U = _ ≫ overBase f U
        refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (overMap_base f a)).trans ?_)
        refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ a.left) (pullback.lift_fst _ _ _)).trans ?_)
        exact pullback.condition
      · change (_ ≫ overMap f a) ≫ overProj f U = _ ≫ overProj f U
        rw [Category.assoc, overMap_proj]
        exact pullback.lift_snd _ _ _)
  refine ⟨(Torsor.homSheaf A.P A.P).obj.map t.op h', fun v ↦ ?_⟩
  -- near the point of the section, the torsor `A` has a section
  obtain ⟨K₀, c₀, z₀, ⟨x₀⟩, hz₀⟩ := (Scheme.mem_smallEtaleTopology_iff _ _).1 (A.P.nonemptySieve_mem (Scheme.Etale.top _))
    (overMap f a (secAt ho V v))
  have hc₀ : c₀.left = K₀.hom := (Category.comp_id _).symm.trans (MorphismProperty.Over.w c₀)
  obtain ⟨m, -, hm⟩ := Scheme.Pullback.exists_preimage_pullback (f := K₀.hom) (g := overMap f a) z₀ (secAt ho V v) (congr($hc₀.symm z₀).trans hz₀)
  let M := (Scheme.Etale.pullback (overMap f a)).obj K₀
  obtain ⟨n, -, hn⟩ := Scheme.Pullback.exists_preimage_pullback (f := M.hom) (g := secAt ho V) m v hm
  let N := (Scheme.Etale.pullback (secAt ho V)).obj M
  let l : N.left ⟶ M.left := pullback.fst M.hom (secAt ho V)
  have hl : l ≫ M.hom = N.hom ≫ secAt ho V := pullback.condition
  let k : M.left ⟶ K₀.left := pullback.fst K₀.hom (overMap f a)
  have hk : k ≫ K₀.hom = M.hom ≫ overMap f a := pullback.condition
  let x : (A.restrict a).P.obj.obj (op M) := A.P.obj.map (ofOverMap a k hk).op x₀
  have hx : (A.toRestrict a).Θ.app k hk x₀ = x := rfl
  have hl₁ : l ≫ ((Scheme.Etale.map (overMap f a)).obj M).hom = ((Scheme.Etale.map a.left).obj N).hom ≫ secAt ho U := by
    change l ≫ M.hom ≫ overMap f a = (N.hom ≫ a.left) ≫ secAt ho U
    rw [reassoc_of% hl, secAt_overMap, Category.assoc]
  refine ⟨_, toOverObj a M, x, (Scheme.Etale.map a.left).obj N, l, hl₁, n, ?_, ?_⟩
  · have h₁ : l ≫ (toOverObj a M).left ≫ overObjBase f (Scheme.Etale.mk a.left) = N.hom := by
      have h₂ : (toOverObj a M).left ≫ overObjBase f (Scheme.Etale.mk a.left) = M.hom ≫ overBase f V := pullback.lift_fst _ _ _
      rw [h₂, reassoc_of% hl, secAt_base]
      exact Category.comp_id _
    exact congr($h₁ n).trans hn
  -- the value of the automorphism at `x`
  let y := φ.Θ.app k hk x₀
  let y' := ψ.Θ.app k hk x₀
  let g := D.P.diff y' y
  have hg : g • y' = y := D.P.diff_smul y' y
  have e₁ : autEval ((Torsor.homSheaf A.P A.P).obj.map t.op h') (toOverObj a M) x = j.hom.hom.app (op M) x := by
    refine (autEval_comp h' t (toOverObj a M) x).trans ?_
    refine autEval_overHomOfRestrict j.hom M (toOverObj a M ≫ t) ?_ x
    refine pullback.hom_ext ?_ ?_
    · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pullback.lift_fst _ _ _)).trans ?_)
      exact pullback.lift_fst _ _ _
    · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pullback.lift_snd _ _ _)).trans ?_)
      refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ overProj f U) (pullback.lift_snd _ _ _)).trans ?_)
      rw [Category.assoc, overMap_proj]
  have e₂ : j.hom.hom.app (op M) x = g • x := by
    have e₃ : i₁.hom.hom.app (op M) x = y := hi₁ k hk x₀
    have e₄ : i₂.hom.hom.app (op M) x = y' := hi₂ k hk x₀
    have e₅ : i₂.inv.hom.app (op M) (i₂.hom.hom.app (op M) x) = x := congrArg (fun r ↦ r.hom.app (op M) x) i₂.hom_inv_id
    change i₂.inv.hom.app (op M) (i₁.hom.hom.app (op M) x) = _
    rw [e₃, ← hg]
    refine (Torsor.hom_map_smul i₂.inv (U := op M) g y').trans ?_
    rw [← e₄, e₅]
  have e₆ : A.τ.app (W := (Scheme.Etale.map (overMap f a)).obj M) (V := (Scheme.Etale.map a.left).obj N) l hl₁ x =
      A.τ.app (V := (Scheme.Etale.map a.left).obj N) (l ≫ k) (secAt_comp a hk hl) x₀ :=
    A.τ.app_map (W := K₀) (W' := (Scheme.Etale.map (overMap f a)).obj M) (V := (Scheme.Etale.map a.left).obj N) l hl₁ (ofOverMap a k hk) (l ≫ k) (secAt_comp a hk hl) rfl x₀
  have e₇ := (A.restrict a).smul l hl g x
  have e₈ := D.smul l hl g y'
  have e₉ := ψ.τ k hk l hl (secAt_comp a hk hl) x₀
  have e₁₀ := φ.τ k hk l hl (secAt_comp a hk hl) x₀
  rw [hg] at e₈
  have e₁₁ : (show LocallyConstant N.left C from A.τ.app (W := (Scheme.Etale.map (overMap f a)).obj M) (V := (Scheme.Etale.map a.left).obj N) l hl₁
      (g • x)) = (show LocallyConstant N.left C from A.τ.app (W := (Scheme.Etale.map (overMap f a)).obj M) (V := (Scheme.Etale.map a.left).obj N) l hl₁ x) * LocallyConstant.const N.left z := by
    let γ : LocallyConstant N.left C := (lcMap C (secAt ho V)).gapp (G := locConstGroup (overEtale f V) C) (G' := locConstGroup V.left C) l hl g
    refine e₇.trans ((congrArg (fun φ : LocallyConstant N.left C ↦ γ * φ) (e₆.trans e₉.symm)).trans (e₈.symm.trans (e₁₀.trans ?_)))
    exact congrArg (fun φ : LocallyConstant N.left C ↦ φ * LocallyConstant.const N.left z) e₆.symm
  refine (congrArg (fun r ↦ (show LocallyConstant N.left C from A.τ.app (W := (Scheme.Etale.map (overMap f a)).obj M) (V := (Scheme.Etale.map a.left).obj N) l hl₁ r) n) (e₁.trans e₂)).trans ?_
  exact congrArg (fun φ : LocallyConstant N.left C ↦ φ n) e₁₁

end Hom

end RigidTorsor

end SGA.SGA1.ExposeXIII
