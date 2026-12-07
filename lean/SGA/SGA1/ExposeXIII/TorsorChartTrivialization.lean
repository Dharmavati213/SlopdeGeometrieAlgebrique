/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.Etale.TorsorCech
import SGA.SGA1.ExposeXIII.TorsorChartCocycle

/-!
# SGA 1, Exposé XIII, 1.8: charts with trivial transitions

* `CompatibleCharts`: a family of charts over `O` with transitions `1`.
* `exists_compatibleCharts`: if the torsor of the cocycle of transitions has a section over `O`, the charts can be changed over `O` such that the transitions
  become `1`.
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
  {I : Type u} {N : I → Y'.Etale} {V : I → Y.Etale} {n : ∀ i, (N i).left ⟶ (V i).left} {hn : ∀ i, n i ≫ (V i).hom = (N i).hom ≫ k}
  {e : ∀ i, A.obj.obj (op ((Scheme.Etale.pullback f).obj (V i)))} (θ : ∀ i, TorsorChart w φ π Φ P' (n i) (hn i) (e i))
  (hA : Torsor.IsQuotient φ (Torsor.trivial X.smallEtaleTopology G hG) A π) (hφ : ∀ U, Function.Injective (φ.app U))
  (HΦ : Φ.IsInverseImage) (hΦ : Φ.IsGroupMap)
  (HB : ∀ {N : Y'.Etale} {V : Y.Etale} (n : N.left ⟶ V.left) (hn : n ≫ V.hom = N.hom ≫ k) (e₁ e₂ : A.obj.obj (op ((Scheme.Etale.pullback f).obj V))),
    IsIso ((Scheme.etaleBaseChangeMap (SectionMap.directImageMap_fst w n hn)).app (Torsor.homSheaf (chartTorsor hA hφ e₁) (chartTorsor hA hφ e₂))))
  {B' : Y'.Etaleᵒᵖ ⥤ GrpCat.{u}} (hB' : Presieve.IsSheaf Y'.smallEtaleTopology (B' ⋙ forget GrpCat))
  {Ψ : SectionMap k (pushforwardGroup f G ⋙ forget GrpCat) (B' ⋙ forget GrpCat)} (HΨ : Ψ.IsInverseImage) (hΨ : Ψ.IsGroupMap)

/-- A family of charts with transitions `1`. -/
structure CompatibleCharts (w : m ≫ f = f' ≫ k) (φ : F ⟶ G) (π : (Torsor.trivial X.smallEtaleTopology G hG).obj ⟶ A.obj)
    (Φ : SectionMap m (F ⋙ forget GrpCat) (F' ⋙ forget GrpCat)) (P' : Torsor X'.smallEtaleTopology F') (O : Y'.Etale) where
  /-- The indices. -/
  J : Type u
  /-- The étale schemes over `Y'`. -/
  N : J → Y'.Etale
  /-- The étale schemes over `Y`. -/
  V : J → Y.Etale
  /-- The maps. -/
  n (j : J) : (N j).left ⟶ (V j).left
  hn (j : J) : n j ≫ (V j).hom = (N j).hom ≫ k
  /-- The sections of the quotient. -/
  e (j : J) : A.obj.obj (op ((Scheme.Etale.pullback f).obj (V j)))
  /-- The charts. -/
  θ (j : J) : TorsorChart w φ π Φ P' (n j) (hn j) (e j)
  /-- The maps to `O`. -/
  c (j : J) : N j ⟶ O
  compatible : IsCompatibleFamily θ c
  covers (y : O.left) : ∃ (j : J) (z : (N j).left), (c j).left z = y

include hA hφ HΦ hΦ HB HΨ hΨ in
/-- If the torsor of the cocycle of transitions has a section over `O`, the charts can be changed over `O` such that the transitions become `1`. -/
theorem exists_compatibleCharts (hN : Y'.smallEtaleTopology.CoversTop N) (hN' : ∀ y : Y', ∃ (i : I) (z : (N i).left), (N i).hom z = y)
    (γ : PresheafOfGroups.OneCocycle B' N) (hγ : ∀ (i j : I) (N₁ : Y'.Etale) (p : N₁ ⟶ N i) (q : N₁ ⟶ N j) (V₁ : Y.Etale)
      (a : V₁ ⟶ V i) (a' : V₁ ⟶ V j) (n₁ : N₁.left ⟶ V₁.left) (hn₁ : n₁ ≫ V₁.hom = N₁.hom ≫ k) (β : G.obj (op ((Scheme.Etale.pullback f).obj V₁))),
        IsTransitionOn θ i j p q a a' n₁ β → γ.ev i j p q = Ψ.gapp (G := pushforwardGroup f G) n₁ hn₁ β)
    {O : Y'.Etale} (t : (γ.torsor hB' hN).obj.obj (op O)) : Nonempty (CompatibleCharts w φ π Φ P' O) := by
  let T := γ.torsor hB' hN
  let s (i : I) := γ.torsorSection hB' hN i
  -- the coordinates of the section
  let M (i : I) : Y'.Etale := Scheme.Etale.fibreProd (N i) O
  let y (i : I) : B'.obj (op (M i)) := T.diff (T.obj.map (Scheme.Etale.fibreSnd (N i) O).op t) (T.obj.map (Scheme.Etale.fibreFst (N i) O).op (s i))
  have hy (i j : I) {Z : Y'.Etale} (p : Z ⟶ M i) (q : Z ⟶ M j) (hpq : p ≫ Scheme.Etale.fibreSnd (N i) O = q ≫ Scheme.Etale.fibreSnd (N j) O) :
      γ.ev i j (p ≫ Scheme.Etale.fibreFst (N i) O) (q ≫ Scheme.Etale.fibreFst (N j) O) * B'.map q.op (y j) = B'.map p.op (y i) := by
    rw [← γ.torsor_cocycle_ev hB' hN, Torsor.cocycle_ev]
    simp only [y]
    rw [T.map_diff, T.map_diff, ← Functor.map_comp_apply, ← Functor.map_comp_apply, ← Functor.map_comp_apply, ← Functor.map_comp_apply,
      ← op_comp, ← op_comp, ← op_comp, ← op_comp, hpq]
    exact T.diff_mul_diff _ _ _
  -- they come locally from sections of `f_* G`
  let J := Σ i, (M i).left
  have hloc (τ : J) := HΨ.exists_local (M τ.1) (y τ.1) τ.2
  choose Nτ r Vτ nτ hnτ yτ hr hyτ using hloc
  let W (τ : J) : Y.Etale := Scheme.Etale.fibreProd (V τ.1) (Vτ τ)
  have hl₁ (τ : J) : ((r τ ≫ Scheme.Etale.fibreFst (N τ.1) O).left ≫ n τ.1) ≫ (V τ.1).hom = (Nτ τ).hom ≫ k := Scheme.Etale.comp_hom_eq _ (hn τ.1)
  let l (τ : J) : (Nτ τ).left ⟶ (W τ).left := Scheme.Etale.overProdLift _ (hl₁ τ) _ (hnτ τ)
  have hl (τ : J) : l τ ≫ (W τ).hom = (Nτ τ).hom ≫ k := Scheme.Etale.overProdLift_hom _ (hl₁ τ) _ (hnτ τ)
  have hlf (τ : J) : l τ ≫ (Scheme.Etale.fibreFst (V τ.1) (Vτ τ)).left = (r τ ≫ Scheme.Etale.fibreFst (N τ.1) O).left ≫ n τ.1 :=
    Scheme.Etale.overProdLift_fst _ (hl₁ τ) _ (hnτ τ)
  have hls (τ : J) : l τ ≫ (Scheme.Etale.fibreSnd (V τ.1) (Vτ τ)).left = nτ τ := Scheme.Etale.overProdLift_snd _ (hl₁ τ) _ (hnτ τ)
  let x (τ : J) : G.obj (op ((Scheme.Etale.pullback f).obj (W τ))) := (pushforwardGroup f G).map (Scheme.Etale.fibreSnd (V τ.1) (Vτ τ)).op (yτ τ)
  have hx (τ : J) : B'.map (r τ).op (y τ.1) = Ψ.gapp (G := pushforwardGroup f G) (l τ) (hl τ) (x τ) :=
    (hyτ τ).trans (Ψ.app_map (l τ) (hl τ) (Scheme.Etale.fibreSnd (V τ.1) (Vτ τ)) (nτ τ) (hnτ τ) (hls τ) (yτ τ)).symm
  choose e' he' using fun τ : J ↦ TorsorChart.exists_quo_translate_iff hA
    (A.obj.map ((Scheme.Etale.pullback f).map (Scheme.Etale.fibreFst (V τ.1) (Vτ τ))).op (e τ.1)) (x τ)
  let θ₀ (τ : J) := (θ τ.1).restrict (hn₁ := hl τ) _ _ (hlf τ)
  let θ' (τ : J) : TorsorChart w φ π Φ P' (l τ) (hl τ) (e' τ) := (θ₀ τ).translate (he' τ)
  refine ⟨⟨J, Nτ, W, l, hl, e', θ', fun τ ↦ r τ ≫ Scheme.Etale.fibreSnd (N τ.1) O, ?_, fun z ↦ ?_⟩⟩
  · intro τ σ N₀ p q hpq z
    obtain ⟨N₁, r₁, z₁, V₁, a, a', n₁, β, hz₁, hβ⟩ := exists_isTransitionOn (θ := θ) hA hφ HΦ hΦ HB τ.1 σ.1
      ((p ≫ r τ) ≫ Scheme.Etale.fibreFst (N τ.1) O) ((q ≫ r σ) ≫ Scheme.Etale.fibreFst (N σ.1) O) z
    have hn₁ : n₁ ≫ V₁.hom = N₁.hom ≫ k := hβ.choose
    have hna : n₁ ≫ a.left = (r₁ ≫ (p ≫ r τ) ≫ Scheme.Etale.fibreFst (N τ.1) O).left ≫ n τ.1 := hβ.choose_spec.choose
    have hna' : n₁ ≫ a'.left = (r₁ ≫ (q ≫ r σ) ≫ Scheme.Etale.fibreFst (N σ.1) O).left ≫ n σ.1 := hβ.choose_spec.choose_spec.choose
    -- the common part of the étale schemes over `Y`
    let Va := Scheme.Etale.fibreProdOver a (Scheme.Etale.fibreFst (V τ.1) (Vτ τ))
    let ua : Va ⟶ V₁ := Scheme.Etale.overFst _ _
    let va : Va ⟶ W τ := Scheme.Etale.overSnd _ _
    have hua : ua ≫ a = va ≫ Scheme.Etale.fibreFst (V τ.1) (Vτ τ) := Scheme.Etale.over_condition _ _
    let V₂ := Scheme.Etale.fibreProdOver (ua ≫ a') (Scheme.Etale.fibreFst (V σ.1) (Vτ σ))
    let u : V₂ ⟶ Va := Scheme.Etale.overFst _ _
    let vσ : V₂ ⟶ W σ := Scheme.Etale.overSnd _ _
    have huσ : u ≫ ua ≫ a' = vσ ≫ Scheme.Etale.fibreFst (V σ.1) (Vτ σ) := Scheme.Etale.over_condition _ _
    have hna₂ : n₁ ≫ a.left = ((r₁ ≫ p).left ≫ l τ) ≫ (Scheme.Etale.fibreFst (V τ.1) (Vτ τ)).left := by
      refine hna.trans (Eq.trans ?_ (Category.assoc _ _ _).symm)
      refine Eq.trans ?_ (congrArg ((r₁ ≫ p).left ≫ ·) (hlf τ)).symm
      change (r₁.left ≫ (p.left ≫ (r τ).left) ≫ _) ≫ _ = (r₁.left ≫ p.left) ≫ ((r τ).left ≫ _) ≫ _
      simp only [Category.assoc]
    let na : N₁.left ⟶ Va.left := Scheme.Etale.overLift _ _ hna₂
    have hna₃ : na ≫ ua.left = n₁ := Scheme.Etale.overLift_fst _ _ hna₂
    have hna₄ : na ≫ va.left = (r₁ ≫ p).left ≫ l τ := Scheme.Etale.overLift_snd _ _ hna₂
    have hnb : na ≫ (ua ≫ a').left = ((r₁ ≫ q).left ≫ l σ) ≫ (Scheme.Etale.fibreFst (V σ.1) (Vτ σ)).left := by
      change na ≫ ua.left ≫ a'.left = _
      rw [reassoc_of% hna₃]
      refine hna'.trans (Eq.trans ?_ (Category.assoc _ _ _).symm)
      refine Eq.trans ?_ (congrArg ((r₁ ≫ q).left ≫ ·) (hlf σ)).symm
      change (r₁.left ≫ (q.left ≫ (r σ).left) ≫ _) ≫ _ = (r₁.left ≫ q.left) ≫ ((r σ).left ≫ _) ≫ _
      simp only [Category.assoc]
    let n₂ : N₁.left ⟶ V₂.left := Scheme.Etale.overLift _ _ hnb
    have hn₂u : n₂ ≫ u.left = na := Scheme.Etale.overLift_fst _ _ hnb
    have hn₂σ : n₂ ≫ vσ.left = (r₁ ≫ q).left ≫ l σ := Scheme.Etale.overLift_snd _ _ hnb
    have hn₂ : n₂ ≫ V₂.hom = N₁.hom ≫ k := Scheme.Etale.overLift_hom _ _ hnb (Scheme.Etale.comp_hom_eq (r₁ ≫ q) (hl σ))
    have hn₂τ : n₂ ≫ (u ≫ va).left = (r₁ ≫ p).left ≫ l τ := by
      change n₂ ≫ u.left ≫ va.left = _
      rw [reassoc_of% hn₂u, hna₄]
    have hn₂₁ : n₂ ≫ (u ≫ ua).left = (𝟙 N₁ : N₁ ⟶ N₁).left ≫ n₁ := by
      change n₂ ≫ u.left ≫ ua.left = 𝟙 _ ≫ n₁
      rw [reassoc_of% hn₂u, hna₃, Category.id_comp]
    -- the relation between the three sections
    have t₀ := hβ.restrict (𝟙 N₁) (u ≫ ua) n₂ hn₂ hn₂₁ _ rfl _ rfl
    rw [Category.id_comp, Category.id_comp] at t₀
    have e₁ := hγ _ _ _ _ _ _ _ _ _ hn₂ _ t₀
    have e₂ := hy τ.1 σ.1 (r₁ ≫ p ≫ r τ) (r₁ ≫ q ≫ r σ) (by
      simp only [Category.assoc]
      rw [hpq])
    have e₃ : B'.map (r₁ ≫ p ≫ r τ).op (y τ.1) = Ψ.gapp (G := pushforwardGroup f G) n₂ hn₂ ((pushforwardGroup f G).map (u ≫ va).op (x τ)) := by
      refine Eq.trans ?_ (Ψ.map_app_eq (l τ) (hl τ) (r₁ ≫ p) (u ≫ va) n₂ hn₂ hn₂τ (x τ))
      refine Eq.trans ?_ (congrArg (B'.map (r₁ ≫ p).op) (hx τ))
      rw [← Functor.map_comp_apply, ← op_comp, Category.assoc]
    have e₄ : B'.map (r₁ ≫ q ≫ r σ).op (y σ.1) = Ψ.gapp (G := pushforwardGroup f G) n₂ hn₂ ((pushforwardGroup f G).map vσ.op (x σ)) := by
      refine Eq.trans ?_ (Ψ.map_app_eq (l σ) (hl σ) (r₁ ≫ q) vσ n₂ hn₂ hn₂σ (x σ))
      refine Eq.trans ?_ (congrArg (B'.map (r₁ ≫ q).op) (hx σ))
      rw [← Functor.map_comp_apply, ← op_comp, Category.assoc]
    have e₅ : Ψ.gapp (G := pushforwardGroup f G) n₂ hn₂ ((pushforwardGroup f G).map (u ≫ ua).op β * (pushforwardGroup f G).map vσ.op (x σ)) =
        Ψ.gapp (G := pushforwardGroup f G) n₂ hn₂ ((pushforwardGroup f G).map (u ≫ va).op (x τ)) := by
      rw [hΨ, ← e₃, ← e₂, ← e₄]
      refine congrArg (· * _) (e₁.symm.trans ?_)
      simp only [Category.assoc]
    obtain ⟨N₃, r₃, V₃, b, n₃, z₃, hn₃, hnb₃, hz₃, e₆⟩ := HΨ.exists_map_eq e₅ z₁
    -- the conclusion
    have h₁ : n₃ ≫ (b ≫ u ≫ va).left = ((r₃ ≫ r₁) ≫ p).left ≫ l τ := by
      change n₃ ≫ b.left ≫ (u ≫ va).left = ((r₃.left ≫ r₁.left) ≫ p.left) ≫ l τ
      rw [reassoc_of% hnb₃, hn₂τ, Category.assoc, Category.assoc]
      exact congrArg (r₃.left ≫ ·) (Category.assoc _ _ _)
    have h₂ : n₃ ≫ (b ≫ vσ).left = ((r₃ ≫ r₁) ≫ q).left ≫ l σ := by
      change n₃ ≫ b.left ≫ vσ.left = ((r₃.left ≫ r₁.left) ≫ q.left) ≫ l σ
      rw [reassoc_of% hnb₃, hn₂σ, Category.assoc, Category.assoc]
      exact congrArg (r₃.left ≫ ·) (Category.assoc _ _ _)
    have h₃ : n₃ ≫ (b ≫ u ≫ ua).left = r₃.left ≫ n₁ := by
      change n₃ ≫ b.left ≫ (u ≫ ua).left = _
      rw [reassoc_of% hnb₃, hn₂₁]
      exact congrArg (r₃.left ≫ ·) (Category.id_comp n₁)
    obtain ⟨_, k₁, k₂, t₃⟩ := hβ.restrict r₃ (b ≫ u ≫ ua) n₃ hn₃ h₃ ((b ≫ u ≫ va) ≫ Scheme.Etale.fibreFst (V τ.1) (Vτ τ))
      (by simp only [Category.assoc, hua]) ((b ≫ vσ) ≫ Scheme.Etale.fibreFst (V σ.1) (Vτ σ)) (by simp only [Category.assoc, huσ])
    have t₁ := (TorsorChart.isTransition_translate_inv (θ₀ τ) (he' τ)).restrict (hn₁ := hn₃) ((r₃ ≫ r₁) ≫ p) (b ≫ u ≫ va) h₁
    have t₂ := ((θ τ.1).isTransition_restrict_restrict (hn₁ := hl τ) (hn₂ := hn₃) (h := hlf τ) (h₂ := h₁) (r₃ ≫ r₁ ≫ (p ≫ r τ) ≫ Scheme.Etale.fibreFst (N τ.1) O)
      (by simp only [Category.assoc]) _ rfl k₁).1
    have t₄ := ((θ σ.1).isTransition_restrict_restrict (hn₁ := hl σ) (hn₂ := hn₃) (h := hlf σ) (h₂ := h₂) (r₃ ≫ r₁ ≫ (q ≫ r σ) ≫ Scheme.Etale.fibreFst (N σ.1) O)
      (by simp only [Category.assoc]) _ rfl k₂).2
    have t₅ := (TorsorChart.isTransition_translate (θ₀ σ) (he' σ)).restrict (hn₁ := hn₃) ((r₃ ≫ r₁) ≫ q) (b ≫ vσ) h₂
    have t₆ := (((t₁.mul t₂).mul t₃).mul t₄).mul t₅
    refine ⟨N₃, r₃ ≫ r₁, z₃, V₃, b ≫ u ≫ va, b ≫ vσ, n₃, hn₃, h₁, h₂, ?_, ?_⟩
    · change (r₃.left ≫ r₁.left) z₃ = z
      rw [Scheme.Hom.comp_apply, hz₃, hz₁]
    · refine Eq.mp (congrArg _ ?_) t₆
      have e₇ : (pushforwardGroup f G).map (b ≫ u ≫ ua).op β * (pushforwardGroup f G).map (b ≫ vσ).op (x σ) =
          (pushforwardGroup f G).map (b ≫ u ≫ va).op (x τ) := by
        have e₈ : (pushforwardGroup f G).map b.op ((pushforwardGroup f G).map (u ≫ ua).op β * (pushforwardGroup f G).map vσ.op (x σ)) =
          (pushforwardGroup f G).map b.op ((pushforwardGroup f G).map (u ≫ va).op (x τ)) := e₆
        have hm {U₁ U₂ U₃ : Y.Etale} (c : U₁ ⟶ U₂) (d : U₂ ⟶ U₃) (z : (pushforwardGroup f G).obj (op U₃)) :
            (pushforwardGroup f G).map c.op ((pushforwardGroup f G).map d.op z) = (pushforwardGroup f G).map (c ≫ d).op z := by
          rw [← Functor.map_comp_apply, ← op_comp]
        rw [map_mul] at e₈
        refine (congrArg₂ (· * ·) (hm b (u ≫ ua) β) (hm b vσ (x σ))).symm.trans (e₈.trans ?_)
        exact hm b (u ≫ va) (x τ)
      rw [mul_one, mul_one, mul_assoc, map_inv, inv_mul_eq_one]
      exact e₇.symm
  · obtain ⟨i, z₀, hz₀⟩ := hN' (O.hom z)
    obtain ⟨z₁, hz₁, hz₁'⟩ := Scheme.Pullback.exists_preimage_pullback (f := (N i).hom) (g := O.hom) z₀ z hz₀
    obtain ⟨z₂, hz₂⟩ := hr ⟨i, z₁⟩
    refine ⟨⟨i, z₁⟩, z₂, ?_⟩
    change ((r ⟨i, z₁⟩).left ≫ (Scheme.Etale.fibreSnd (N i) O).left) z₂ = z
    rw [Scheme.Hom.comp_apply, hz₂]
    exact hz₁'

end SGA.SGA1.ExposeXIII
