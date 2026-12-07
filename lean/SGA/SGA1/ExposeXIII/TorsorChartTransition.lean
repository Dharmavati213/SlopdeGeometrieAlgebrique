/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeXIII.TorsorChart

/-!
# SGA 1, Exposé XIII, 1.8: transitions between charts

Operations on the transitions of `SGA.SGA1.ExposeXIII.TorsorChart`.

* `TorsorChart.IsTransition.restrict`, `TorsorChart.IsTransition.mul`: restrictions and composites.
* `TorsorChart.translate`: the translation of a chart by a section of `G`.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry Opposite
open AlgebraicGeometry.Scheme (SectionMap section_eq_of_local existsUnique_section_of_cover)

-- See the comment in `SGA.Foundations.Etale.Functoriality`.
set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace SGA.SGA1.ExposeXIII

variable {X X' Y Y' : Scheme.{u}} {f : X ⟶ Y} {f' : X' ⟶ Y'} {m : X' ⟶ X} {k : Y' ⟶ Y} {w : m ≫ f = f' ≫ k}
  {F G : X.Etaleᵒᵖ ⥤ GrpCat.{u}} {φ : F ⟶ G} {hG : Presieve.IsSheaf X.smallEtaleTopology (G ⋙ forget GrpCat)}
  {A : Sheaf X.smallEtaleTopology (Type u)} {π : (Torsor.trivial X.smallEtaleTopology G hG).obj ⟶ A.obj}
  {F' : X'.Etaleᵒᵖ ⥤ GrpCat.{u}} {Φ : SectionMap m (F ⋙ forget GrpCat) (F' ⋙ forget GrpCat)} {P' : Torsor X'.smallEtaleTopology F'}
  {N N₁ N₂ : Y'.Etale} {V V₁ V₂ : Y.Etale} {n : N.left ⟶ V.left} {hn : n ≫ V.hom = N.hom ≫ k}
  {n₁ : N₁.left ⟶ V₁.left} {hn₁ : n₁ ≫ V₁.hom = N₁.hom ≫ k} {n₂ : N₂.left ⟶ V₂.left} {hn₂ : n₂ ≫ V₂.hom = N₂.hom ≫ k}
  {e e₁ e₂ e₃ : A.obj.obj (op ((Scheme.Etale.pullback f).obj V))}

namespace TorsorChart

lemma Θ_eq_of_eq (θ : TorsorChart w φ π Φ P' n hn e) {K : X.Etale} {κ κ' : K ⟶ (Scheme.Etale.pullback f).obj V} {M : X'.Etale}
    {μ μ' : M ⟶ (Scheme.Etale.pullback f').obj N} {j : M.left ⟶ K.left} (hκ : κ = κ') (hμ : μ = μ')
    (hc : j ≫ κ.left = μ.left ≫ SectionMap.directImageMap w n hn) (hc' : j ≫ κ'.left = μ'.left ≫ SectionMap.directImageMap w n hn)
    (x : G.obj (op K)) (hx : quo π x = A.obj.map κ.op e) (hx' : quo π x = A.obj.map κ'.op e) :
    θ.Θ ⟨K, κ, M, μ, j, hc⟩ x hx = θ.Θ ⟨K, κ', M, μ', j, hc'⟩ x hx' := by
  subst hκ hμ
  rfl

section Transition

variable {θ₁ : TorsorChart w φ π Φ P' n hn e₁} {θ₂ : TorsorChart w φ π Φ P' n hn e₂} {θ₃ : TorsorChart w φ π Φ P' n hn e₃}
  {β β' : G.obj (op ((Scheme.Etale.pullback f).obj V))}

/-- The restriction of a transition. -/
lemma IsTransition.restrict (hβ : θ₁.IsTransition θ₂ β) (p : N₁ ⟶ N) (a : V₁ ⟶ V) (h : n₁ ≫ a.left = p.left ≫ n) :
    (θ₁.restrict (hn₁ := hn₁) p a h).IsTransition (θ₂.restrict (hn₁ := hn₁) p a h) (G.map ((Scheme.Etale.pullback f).map a).op β) := by
  have h₁ {K : X.Etale} (κ : K ⟶ (Scheme.Etale.pullback f).obj V₁) : G.map κ.op (G.map ((Scheme.Etale.pullback f).map a).op β) =
      G.map (κ ≫ (Scheme.Etale.pullback f).map a).op β := by
    rw [← Functor.map_comp_apply, ← op_comp]
  refine ⟨fun K κ x hx ↦ ?_, fun b x hx ↦ ?_⟩
  · rw [h₁]
    exact (hβ.choose _ x (hx.trans (map_map_section _ _ _))).trans (map_map_section _ _ _).symm
  · refine Eq.trans ?_ (hβ.choose_spec (b.push p a h) x (hx.trans (map_map_section _ _ _)))
    exact θ₂.Θ_congr (b.push p a h) (congrArg (x * ·) (h₁ b.κ)) _ _

/-- The composite of transitions. -/
lemma IsTransition.mul (hβ : θ₁.IsTransition θ₂ β) (hβ' : θ₂.IsTransition θ₃ β') : θ₁.IsTransition θ₃ (β * β') := by
  refine ⟨fun K κ x hx ↦ ?_, fun b x hx ↦ ?_⟩
  · rw [map_mul, ← mul_assoc]
    exact hβ'.choose κ _ (hβ.choose κ x hx)
  · have h₁ := hβ.choose_spec b x hx
    have h₂ := hβ'.choose_spec b _ (hβ.choose b.κ x hx)
    exact (θ₃.Θ_congr b (by rw [map_mul, mul_assoc]) _ _).trans (h₂.trans h₁)

/-- A transition between restrictions of restrictions. -/
lemma IsTransition.of_restrict_restrict {M : Y'.Etale} {W : Y.Etale} {l : M.left ⟶ W.left} {hl : l ≫ W.hom = M.hom ≫ k}
    {e₀ : A.obj.obj (op ((Scheme.Etale.pullback f).obj W))}
    {θ : TorsorChart w φ π Φ P' n hn e} {θ₀ : TorsorChart w φ π Φ P' l hl e₀} {p : N₁ ⟶ N} {a : V₁ ⟶ V} {h : n₁ ≫ a.left = p.left ≫ n}
    {q : N₁ ⟶ M} {b : V₁ ⟶ W} {h' : n₁ ≫ b.left = q.left ≫ l} {r : N₂ ⟶ N₁} {c : V₂ ⟶ V₁} {h₂ : n₂ ≫ c.left = r.left ≫ n₁}
    {γ : G.obj (op ((Scheme.Etale.pullback f).obj V₂))}
    (hγ : ((θ.restrict (hn₁ := hn₁) p a h).restrict (hn₁ := hn₂) r c h₂).IsTransition ((θ₀.restrict (hn₁ := hn₁) q b h').restrict (hn₁ := hn₂) r c h₂) γ)
    (s : N₂ ⟶ N) (hs : r ≫ p = s) (d : V₂ ⟶ V) (hd : c ≫ a = d) (t : N₂ ⟶ M) (ht : r ≫ q = t) (d' : V₂ ⟶ W) (hd' : c ≫ b = d')
    (h₃ : n₂ ≫ d.left = s.left ≫ n) (h₄ : n₂ ≫ d'.left = t.left ≫ l) :
    (θ.restrict (hn₁ := hn₂) s d h₃).IsTransition (θ₀.restrict (hn₁ := hn₂) t d' h₄) γ := by
  subst hs hd ht hd'
  have E₁ (z : A.obj.obj (op ((Scheme.Etale.pullback f).obj V))) : A.obj.map ((Scheme.Etale.pullback f).map c).op
      (A.obj.map ((Scheme.Etale.pullback f).map a).op z) = A.obj.map ((Scheme.Etale.pullback f).map (c ≫ a)).op z := by
    rw [map_map_section, Functor.map_comp]
  have E₂ (z : A.obj.obj (op ((Scheme.Etale.pullback f).obj W))) : A.obj.map ((Scheme.Etale.pullback f).map c).op
      (A.obj.map ((Scheme.Etale.pullback f).map b).op z) = A.obj.map ((Scheme.Etale.pullback f).map (c ≫ b)).op z := by
    rw [map_map_section, Functor.map_comp]
  have hcl ⦃K : X.Etale⦄ (κ : K ⟶ (Scheme.Etale.pullback f).obj V₂) (x : G.obj (op K))
      (hx : quo π x = A.obj.map κ.op (A.obj.map ((Scheme.Etale.pullback f).map (c ≫ a)).op e)) :
      quo π (x * G.map κ.op γ) = A.obj.map κ.op (A.obj.map ((Scheme.Etale.pullback f).map (c ≫ b)).op e₀) := by
    rw [← E₂]
    exact hγ.choose κ x (hx.trans (congrArg (A.obj.map κ.op) (E₁ e).symm))
  refine ⟨hcl, fun b₀ x hx ↦ ?_⟩
  -- the two images of a probe are the same probe, up to the names of the maps
  have hx' : quo π x = A.obj.map b₀.κ.op (A.obj.map ((Scheme.Etale.pullback f).map c).op (A.obj.map ((Scheme.Etale.pullback f).map a).op e)) :=
    hx.trans (congrArg (A.obj.map b₀.κ.op) (E₁ e).symm)
  have h₅ := hγ.choose_spec b₀ x hx'
  have key {M₀ : Y'.Etale} {W₀ : Y.Etale} {l₀ : M₀.left ⟶ W₀.left} {hl₀ : l₀ ≫ W₀.hom = M₀.hom ≫ k} {e' : A.obj.obj (op ((Scheme.Etale.pullback f).obj W₀))}
      (ψ : TorsorChart w φ π Φ P' l₀ hl₀ e') (q₀ : N₁ ⟶ M₀) (a₀ : V₁ ⟶ W₀) (h₀ : n₁ ≫ a₀.left = q₀.left ≫ l₀)
      (h₀' : n₂ ≫ (c ≫ a₀).left = (r ≫ q₀).left ≫ l₀) (y : G.obj (op b₀.K))
      (hy : quo π y = A.obj.map ((b₀.push (hn := hn₁) r c h₂).push q₀ a₀ h₀).κ.op e') (hy' : quo π y = A.obj.map (b₀.push (r ≫ q₀) (c ≫ a₀) h₀').κ.op e') :
      (show P'.obj.obj (op b₀.M) from ψ.Θ ((b₀.push (hn := hn₁) r c h₂).push q₀ a₀ h₀) y hy) = ψ.Θ (b₀.push (r ≫ q₀) (c ≫ a₀) h₀') y hy' := by
    refine ψ.Θ_eq_of_eq (K := b₀.K) (M := b₀.M) (j := b₀.j) ?_ ?_ ((b₀.push (hn := hn₁) r c h₂).push q₀ a₀ h₀).hc (b₀.push (r ≫ q₀) (c ≫ a₀) h₀').hc y hy hy'
    · change (b₀.κ ≫ _) ≫ _ = b₀.κ ≫ (Scheme.Etale.pullback f).map (c ≫ a₀)
      rw [Functor.map_comp, Category.assoc]
    · change (b₀.μ ≫ _) ≫ _ = b₀.μ ≫ (Scheme.Etale.pullback f').map (r ≫ q₀)
      rw [Functor.map_comp, Category.assoc]
  have hy₀ : quo π (x * G.map b₀.κ.op γ) = A.obj.map ((b₀.κ ≫ (Scheme.Etale.pullback f).map c) ≫ (Scheme.Etale.pullback f).map b).op e₀ := by
    refine (hγ.choose b₀.κ x hx').trans ?_
    rw [map_map_section, map_map_section]
  have hy₁ : quo π x = A.obj.map ((b₀.κ ≫ (Scheme.Etale.pullback f).map c) ≫ (Scheme.Etale.pullback f).map a).op e := by
    refine hx'.trans ?_
    rw [map_map_section, map_map_section]
  have e₄ := key θ₀ q b h' h₄ (x * G.map b₀.κ.op γ) hy₀ ((hcl b₀.κ x hx).trans (map_map_section _ _ _))
  have e₅ := key θ p a h h₃ x hy₁ (hx.trans (map_map_section _ _ _))
  exact e₄.symm.trans (h₅.trans e₅)

end Transition

section Translate

variable (hA : Torsor.IsQuotient φ (Torsor.trivial X.smallEtaleTopology G hG) A π)

include hA in
omit hn in
/-- The translation of a section of the quotient by a section of `G`. -/
lemma exists_quo_translate_iff {E : X.Etale} (e : A.obj.obj (op E)) (β : G.obj (op E)) : ∃ e' : A.obj.obj (op E),
    ∀ ⦃K : X.Etale⦄ (κ : K ⟶ E) (x : G.obj (op K)), quo π x = A.obj.map κ.op e ↔ quo π (x * G.map κ.op β) = A.obj.map κ.op e' := by
  obtain ⟨e', he'⟩ := exists_quo_translate hA e β
  refine ⟨e', fun K κ x ↦ ⟨he' κ x, fun hx ↦ section_eq_of_local A fun z ↦ ?_⟩⟩
  obtain ⟨K₁, a, y, z₁, hz, hy⟩ := exists_quo_eq hA (A.obj.map κ.op e) z
  refine ⟨K₁, a, z₁, hz, ?_⟩
  rw [← hy]
  rw [map_map_section] at hy
  have h₁ := he' (a ≫ κ) y hy
  have h₂ : quo π (G.map a.op x * G.map (a ≫ κ).op β) = A.obj.map (a ≫ κ).op e' := by
    rw [op_comp, Functor.map_comp_apply, ← map_mul, ← map_quo, hx, Functor.map_comp_apply]
  have h₃ := quo_mul_right hA (h₁.trans h₂.symm) (G.map (a ≫ κ).op β)⁻¹
  rw [mul_inv_cancel_right, mul_inv_cancel_right] at h₃
  rw [map_quo, h₃]

variable {e' : A.obj.obj (op ((Scheme.Etale.pullback f).obj V))} {y : G.obj (op ((Scheme.Etale.pullback f).obj V))}

lemma quo_mul_inv (he' : ∀ ⦃K : X.Etale⦄ (κ : K ⟶ (Scheme.Etale.pullback f).obj V) (x : G.obj (op K)),
      quo π x = A.obj.map κ.op e ↔ quo π (x * G.map κ.op y) = A.obj.map κ.op e') {K : X.Etale} (κ : K ⟶ (Scheme.Etale.pullback f).obj V) (x : G.obj (op K))
      (hx : quo π x = A.obj.map κ.op e') : quo π (x * (G.map κ.op y)⁻¹) = A.obj.map κ.op e := by
  refine (he' κ _).2 ?_
  rw [inv_mul_cancel_right, hx]

/-- The translation of a chart by a section of `G`. -/
def translate (θ : TorsorChart w φ π Φ P' n hn e) (he' : ∀ ⦃K : X.Etale⦄ (κ : K ⟶ (Scheme.Etale.pullback f).obj V) (x : G.obj (op K)),
      quo π x = A.obj.map κ.op e ↔ quo π (x * G.map κ.op y) = A.obj.map κ.op e') : TorsorChart w φ π Φ P' n hn e' where
  Θ b x hx := θ.Θ b (x * (G.map b.κ.op y)⁻¹) (quo_mul_inv he' b.κ x hx)
  natural b b' s t hs ht hst x hx hx' := by
    have h₁ : G.map s.op (x * (G.map b.κ.op y)⁻¹) = G.map s.op x * (G.map b'.κ.op y)⁻¹ := by
      rw [map_mul, map_inv, ← Functor.map_comp_apply, ← op_comp, hs]
    have h₂ : quo π (G.map s.op (x * (G.map b.κ.op y)⁻¹)) = A.obj.map b'.κ.op e := by
      rw [h₁]
      exact quo_mul_inv he' b'.κ _ hx'
    exact (θ.natural b b' s t hs ht hst _ (quo_mul_inv he' b.κ x hx) h₂).trans (θ.Θ_congr b' h₁ _ _)
  smul b g x hx hx' := by
    have h₁ : φ.app (op b.K) g * x * (G.map b.κ.op y)⁻¹ = φ.app (op b.K) g * (x * (G.map b.κ.op y)⁻¹) := mul_assoc _ _ _
    exact (θ.Θ_congr b h₁ _ (by rw [← h₁]; exact quo_mul_inv he' b.κ _ hx')).trans (θ.smul b g _ _ _)

/-- The translation is a transition. -/
lemma isTransition_translate (θ : TorsorChart w φ π Φ P' n hn e) (he' : ∀ ⦃K : X.Etale⦄ (κ : K ⟶ (Scheme.Etale.pullback f).obj V) (x : G.obj (op K)),
      quo π x = A.obj.map κ.op e ↔ quo π (x * G.map κ.op y) = A.obj.map κ.op e') : θ.IsTransition (θ.translate he') y :=
  ⟨fun _ κ x hx ↦ (he' κ x).1 hx, fun b _ _ ↦ θ.Θ_congr b (mul_inv_cancel_right _ _) _ _⟩

/-- The translation is a transition. -/
lemma isTransition_translate_inv (θ : TorsorChart w φ π Φ P' n hn e) (he' : ∀ ⦃K : X.Etale⦄ (κ : K ⟶ (Scheme.Etale.pullback f).obj V) (x : G.obj (op K)),
      quo π x = A.obj.map κ.op e ↔ quo π (x * G.map κ.op y) = A.obj.map κ.op e') : (θ.translate he').IsTransition θ y⁻¹ := by
  refine ⟨fun K κ x hx ↦ ?_, fun b x hx ↦ ?_⟩
  · rw [map_inv]
    exact quo_mul_inv he' κ x hx
  · exact θ.Θ_congr b (by rw [map_inv]) _ _

end Translate

end TorsorChart

end SGA.SGA1.ExposeXIII
