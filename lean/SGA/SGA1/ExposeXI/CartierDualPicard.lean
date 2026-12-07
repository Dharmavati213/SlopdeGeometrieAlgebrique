/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeXI.CartierDualTorsors

/-!
# SGA 1, Exposé XI.6.11: `H¹(S, G) ≅ Hom(D(G), Pic_S)`, the formal part

The setting is the one of `CartierDualTorsors`: `D` is a commutative group, `M` is a commutative sheaf of groups, and `G` is
the sheaf of homomorphisms from `D` to `M`. Let `s₀` be a point of `S`.

* `injective_toPicHom`: the map `H¹(S, G) → Hom(D, Pic_S)` is injective, if every `M`-torsor on `D` is trivial, every
  `G`-torsor on the final object is trivial, and every section of `M` on `S × (D × D)` comes from `D × D`.
* `multiplicativeTorsor`: let `L` be an `M`-torsor on `S × D` with a product. The sections of `L` on `T × D` that respect the
  product form a `G`-torsor on `S`, if they exist locally.
* `surjective_toPicHom`: the map is surjective, if moreover such sections exist locally.
-/

universe w v u

open CategoryTheory Opposite MonoidalCategory CartesianMonoidalCategory MonObj

namespace SGA.SGA1.ExposeXI

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C} {M : Cᵒᵖ ⥤ GrpCat.{w}} [CartesianMonoidalCategory C]
  [BraidedCategory C] {S D : C} [GrpObj D] [IsCommMonObj D] [IsCommSheaf J M] {G : Cᵒᵖ ⥤ GrpCat.{w}} [IsCommSheaf J G]
  (θ : G ≅ dualGroup J M D) (s₀ : 𝟙_ C ⟶ S)

section Injective

include s₀ in
/-- XI.6.11, injectivity: a torsor whose image in `Hom(D, Pic_S)` is trivial is trivial. -/
theorem injective_toPicHom (hD : ∀ Q : OverTorsor J M D, Nonempty (Q.pt (𝟙 D)))
    (hG : ∀ P : OverTorsor J G (𝟙_ C), Nonempty (P.pt (𝟙 _)))
    (hS : ∀ f : M.obj (op (S ⊗ (D ⊗ D))), ∃ f₀, f = M.map (snd S (D ⊗ D)).op f₀) :
    Function.Injective (toPicHom (S := S) θ) := by
  rw [injective_iff_map_eq_one]
  intro c hc
  obtain ⟨P, rfl⟩ := OverTorsor.cls_surjective c
  -- the line bundle is trivial
  have h₁ : pairClass θ (snd S D) (sheafH1Map (fst S D) P.cls) = 1 := by
    have h := toPicHom_app_id θ P.cls
    rw [hc] at h
    obtain ⟨c', hc'⟩ := (QuotientGroup.eq_one_iff _).1 h.symm
    obtain ⟨Q, rfl⟩ := OverTorsor.cls_surjective c'
    rw [← hc', (OverTorsor.cls_eq_one_iff Q).2 (hD Q), map_one]
  let triv : OverTorsor J M (S ⊗ D) := Torsor.trivial _ _ (IsCommSheaf.isSheaf_over J M (S ⊗ D))
  obtain ⟨φ⟩ := (pairClass_cls_eq_iff θ (snd S D) (P.overMap (fst S D)) triv).1 h₁
  -- the values of the trivialization
  let f {T : C} {s : T ⟶ S} (x : P.pt s) (d : T ⟶ D) : M.obj (op T) :=
    OverTorsor.mapPt φ (lift s d) (P.res (𝟙 T) (by rw [Category.id_comp, lift_fst]) x : P.pt (lift s d ≫ fst S D))
  have hfres {T T' : C} {s : T ⟶ S} {s' : T' ⟶ S} (a : T' ⟶ T) (hs : a ≫ s = s') (x : P.pt s) (d : T ⟶ D) :
      M.map a.op (f x d) = f (P.res a hs x) (a ≫ d) := by
    have h := OverTorsor.mapPt_res φ a (by rw [comp_lift, hs] : a ≫ lift s d = lift s' (a ≫ d))
      (P.res (𝟙 T) (by rw [Category.id_comp, lift_fst]) x : P.pt (lift s d ≫ fst S D))
    refine Eq.trans h.symm (congrArg (OverTorsor.mapPt φ _) ?_)
    have h₁ : (a ≫ 𝟙 T) ≫ s = lift s' (a ≫ d) ≫ fst S D := by rw [Category.comp_id, hs, lift_fst]
    have h₂ : (𝟙 T' ≫ a) ≫ s = lift s' (a ≫ d) ≫ fst S D := by rw [Category.id_comp, hs, lift_fst]
    have h₃ : a ≫ lift s d ≫ fst S D = lift s' (a ≫ d) ≫ fst S D := by rw [← Category.assoc, comp_lift, hs]
    have h₄ : 𝟙 T ≫ s = lift s d ≫ fst S D := by rw [Category.id_comp, lift_fst]
    have h₅ : 𝟙 T' ≫ s' = lift s' (a ≫ d) ≫ fst S D := by rw [Category.id_comp, lift_fst]
    refine Eq.trans (OverTorsor.res_res (Q := P) (𝟙 T) h₄ a h₃ x h₁) ?_
    refine Eq.trans ?_ (OverTorsor.res_res (Q := P) a hs (𝟙 T') h₅ x h₂).symm
    exact OverTorsor.res_congr h₁ (by rw [Category.comp_id, Category.id_comp]) _
  have hfsmul {T : C} {s : T ⟶ S} (g : G.obj (op T)) (x : P.pt s) (d : T ⟶ D) :
      f (g • x) d = pair θ g d * f x d := by
    have h := OverTorsor.mapPt_smul φ (lift s d) g
      (P.res (𝟙 T) (by rw [Category.id_comp, lift_fst]) x : P.pt (lift s d ≫ fst S D))
    have e : (P.res (𝟙 T) (by rw [Category.id_comp, lift_fst]) (g • x) : P.pt (lift s d ≫ fst S D)) =
        g • P.res (𝟙 T) (by rw [Category.id_comp, lift_fst]) x := by
      rw [OverTorsor.res_smul, op_id, G.map_id]
      rfl
    change OverTorsor.mapPt φ (lift s d) _ = _
    refine (congrArg (OverTorsor.mapPt φ (lift s d)) e).trans (h.trans ?_)
    rw [overApp_pairHom, lift_snd]
    rfl
  -- the failure to be multiplicative only depends on the points of `D`
  have hcomm {T : C} (a b : M.obj (op T)) : a * b = b * a := IsCommSheaf.isCommutative J (op T) a b
  let F ⦃T : C⦄ (p : T ⟶ S ⊗ (D ⊗ D)) : Set (M.obj (op T)) := {v | ∃ (s : T ⟶ S) (d d' : T ⟶ D) (x : P.pt s),
    lift s (lift d d') = p ∧ v * (f x d * f x d') = f x (d * d')}
  obtain ⟨H, hH⟩ := OverTorsor.exists_glue (IsCommSheaf.isSheaf (J := J) (M := M)) F (by
    rintro T T' p a v ⟨s, d, d', x, rfl, hv⟩
    refine ⟨a ≫ s, a ≫ d, a ≫ d', P.res a rfl x, by rw [comp_lift, comp_lift], ?_⟩
    rw [← hfres, ← hfres, ← MonObj.comp_mul, ← hfres, ← hv, map_mul, map_mul]) (by
    rintro T p v ⟨s, d, d', x, rfl, hv⟩ v' ⟨s₁, d₁, d₁', x₁, hp, hv'⟩
    obtain rfl : s₁ = s := by simpa using congrArg (· ≫ fst _ _) hp
    obtain rfl : d₁ = d := by simpa using congrArg (· ≫ snd _ _ ≫ fst _ _) hp
    obtain rfl : d₁' = d' := by simpa using congrArg (· ≫ snd _ _ ≫ snd _ _) hp
    obtain ⟨g, rfl⟩ := OverTorsor.exists_smul x x₁
    rw [hfsmul, hfsmul, hfsmul, pair_mul_right, ← hv] at hv'
    refine mul_right_cancel (b := pair θ g d₁ * pair θ g d₁' * (f x d₁ * f x d₁')) ?_
    have e₁ : pair θ g d₁ * f x d₁ * (pair θ g d₁' * f x d₁') =
        pair θ g d₁ * pair θ g d₁' * (f x d₁ * f x d₁') := by
      rw [_root_.mul_assoc, _root_.mul_assoc, ← _root_.mul_assoc (f x d₁), hcomm (f x d₁) (pair θ g d₁'),
        _root_.mul_assoc]
    rw [e₁] at hv'
    rw [hv', ← _root_.mul_assoc v, ← _root_.mul_assoc _ v, hcomm v (pair θ g d₁ * pair θ g d₁')]) (by
    obtain ⟨R, hR, hz⟩ := P.exists_local (fst S (D ⊗ D))
    refine ⟨R, hR, fun V a ha ↦ ?_⟩
    obtain ⟨x⟩ := hz a ha
    refine ⟨f x ((a ≫ snd _ _ ≫ fst _ _) * (a ≫ snd _ _ ≫ snd _ _)) *
      (f x (a ≫ snd _ _ ≫ fst _ _) * f x (a ≫ snd _ _ ≫ snd _ _))⁻¹, a ≫ fst _ _, _, _, x, ?_, inv_mul_cancel_right _ _⟩
    simp [← comp_lift])
  obtain ⟨H₀, rfl⟩ := hS H
  have hfmul {T : C} {s : T ⟶ S} (x : P.pt s) (d d' : T ⟶ D) :
      f x (d * d') = M.map (lift d d').op H₀ * (f x d * f x d') := by
    have h := hH (lift s (lift d d')) (f x (d * d') * (f x d * f x d')⁻¹)
      ⟨s, d, d', x, rfl, inv_mul_cancel_right _ _⟩
    have e : M.map (lift s (lift d d')).op (M.map (snd S (D ⊗ D)).op H₀) = M.map (lift d d').op H₀ := by
      change (M.map (snd S (D ⊗ D)).op ≫ M.map (lift s (lift d d')).op) H₀ = _
      rw [← M.map_comp, ← op_comp, lift_snd]
    rw [e] at h
    rw [← h, inv_mul_cancel_right]
  -- divide by the value at the point `s₀`
  obtain ⟨x₀⟩ := hG (P.overMap s₀)
  let x₁ : P.pt (𝟙 _ ≫ s₀) := x₀
  let y (T : C) : P.pt (toUnit T ≫ s₀) := P.res (toUnit T) (by rw [Category.id_comp]) x₁
  have hy {T T' : C} (a : T' ⟶ T) (ha : a ≫ toUnit T ≫ s₀ = toUnit T' ≫ s₀) : P.res a ha (y T) = y T' := by
    refine (OverTorsor.res_res _ _ _ _ _ (by rw [Category.id_comp, ← ha, Category.assoc])).trans ?_
    exact OverTorsor.res_congr _ (comp_toUnit a) _
  let k {T : C} {s : T ⟶ S} (x : P.pt s) : M.obj (op (T ⊗ D)) :=
    f (P.res (fst T D) rfl x) (snd T D) * (f (y (T ⊗ D)) (snd T D))⁻¹
  have hk {T T' : C} {s : T ⟶ S} (x : P.pt s) (t : T' ⟶ T) (d : T' ⟶ D) :
      ev (k x) t d = f (P.res t rfl x) d * (f (y T') d)⁻¹ := by
    rw [ev, map_mul, map_inv, hfres (lift t d) (s' := t ≫ s) (by rw [← Category.assoc, lift_fst]),
      hfres (lift t d) (s' := toUnit T' ≫ s₀) (by rw [← Category.assoc, comp_toUnit]), hy, lift_snd]
    congr 2
    refine (OverTorsor.res_res _ _ _ _ _ (by rw [lift_fst])).trans ?_
    exact OverTorsor.res_congr _ (lift_fst _ _) _
  have hkmult {T : C} {s : T ⟶ S} (x : P.pt s) : IsMult (k x) := fun T' t d d' ↦ by
    rw [hk, hk, hk, hfmul, hfmul, mul_inv_rev, mul_inv_rev]
    generalize M.map (lift d d').op H₀ = A
    generalize f (P.res t rfl x) d = B
    generalize f (P.res t rfl x) d' = B'
    generalize f (y T') d = E
    generalize f (y T') d' = E'
    let _ : CommGroup (M.obj (op T')) := { (inferInstance : Group (M.obj (op T'))) with mul_comm := hcomm }
    have h (A B B' E E' : M.obj (op T')) : A * (B * B') * (E'⁻¹ * E⁻¹ * A⁻¹) = B * E⁻¹ * (B' * E'⁻¹) := by
      rw [hcomm A, hcomm _ A⁻¹, _root_.mul_assoc, ← _root_.mul_assoc A, mul_inv_cancel, _root_.one_mul, hcomm E'⁻¹,
        _root_.mul_assoc, _root_.mul_assoc, ← _root_.mul_assoc B', hcomm B' E⁻¹, _root_.mul_assoc]
    exact h A B B' E E'
  -- the trivialization of `P`
  let g {T : C} (s : T ⟶ S) (x : P.pt s) : G.obj (op T) :=
    θ.inv.app (op T) (show (dualGroup J M D).obj (op T) from ⟨k x, hkmult x⟩)
  have hθ {T : C} (z : (dualGroup J M D).obj (op T)) : θ.hom.app (op T) (θ.inv.app (op T) z) = z := by
    rw [← ConcreteCategory.comp_apply, ← NatTrans.comp_app, θ.inv_hom_id]; rfl
  have hθ' {T : C} (z : G.obj (op T)) : θ.inv.app (op T) (θ.hom.app (op T) z) = z := by
    rw [← ConcreteCategory.comp_apply, ← NatTrans.comp_app, θ.hom_inv_id]; rfl
  have he {T : C} (s : T ⟶ S) (x : P.pt s) : (show dualSubgroup J M D T from θ.hom.app (op T) (g s x)).1 = k x :=
    congrArg Subtype.val (hθ (show (dualGroup J M D).obj (op T) from ⟨k x, hkmult x⟩))
  have hfid {T : C} {s s' : T ⟶ S} (hs : s = s') (x : P.pt s) (h : 𝟙 T ≫ s = s') (d : T ⟶ D) :
      f (P.res (𝟙 T) h x) d = f x d := by
    subst hs
    rw [OverTorsor.res_id]
  have hpair {T : C} (s : T ⟶ S) (x : P.pt s) (d : T ⟶ D) : pair θ (g s x) d = f x d * (f (y T) d)⁻¹ := by
    rw [pair, he, hk, hfid (Category.id_comp s).symm]
  have hinj {T : C} {a b : G.obj (op T)} (h : pair θ (G.map (fst T D).op a) (snd T D) =
      pair θ (G.map (fst T D).op b) (snd T D)) : a = b := by
    rw [← ev_hom_app, ← ev_hom_app] at h
    have e := ext_of_ev h
    have e' : θ.hom.app (op T) a = θ.hom.app (op T) b := Subtype.ext e
    rw [← hθ' a, ← hθ' b, e']
  have hgres {T T' : C} {s : T ⟶ S} {s' : T' ⟶ S} (a : T' ⟶ T) (hs : a ≫ s = s') (x : P.pt s) :
      G.map a.op (g s x) = g s' (P.res a hs x) := by
    subst hs
    refine hinj ?_
    have e₁ : G.map (fst T' D).op (G.map a.op (g s x)) = G.map (fst T' D ≫ a).op (g s x) := by
      rw [op_comp, G.map_comp]; rfl
    rw [e₁, ← ev_hom_app, ← ev_hom_app, he, he, hk, hk]
    have e₂ : f (P.res (fst T' D ≫ a) rfl x) (snd T' D) = f (P.res (fst T' D) rfl (P.res a rfl x)) (snd T' D) := by
      rw [OverTorsor.res_res (h'' := Category.assoc _ _ _)]
      have h (s₁ : T' ⊗ D ⟶ S) (hs₁ : (fst T' D ≫ a) ≫ s = s₁) :
          f (P.res (fst T' D ≫ a) rfl x) (snd T' D) = f (P.res (fst T' D ≫ a) hs₁ x) (snd T' D) := by
        subst hs₁
        rfl
      exact h _ _
    rw [e₂]
  have hgsmul {T : C} {s : T ⟶ S} (a : G.obj (op T)) (x : P.pt s) : g s (a • x) = a * g s x := by
    refine hinj ?_
    rw [hgres (fst T D) rfl, map_mul, pair_mul_left, hgres (fst T D) rfl, OverTorsor.res_smul, hpair, hpair, hfsmul,
      _root_.mul_assoc]
  let trivG : OverTorsor J G S := Torsor.trivial _ _ (IsCommSheaf.isSheaf_over J G S)
  let ψ : Torsor.HomOver (𝟙 _) P trivG := OverTorsor.ofPt (Q' := trivG) (𝟙 _) (fun T s x ↦ g s x)
    (fun T T' s a x ↦ (hgres a rfl x).symm) (fun T s a x ↦ hgsmul a x)
  exact (Torsor.class_eq_class_iff _ _).2 ⟨asIso ψ.toHom⟩

end Injective

end SGA.SGA1.ExposeXI
