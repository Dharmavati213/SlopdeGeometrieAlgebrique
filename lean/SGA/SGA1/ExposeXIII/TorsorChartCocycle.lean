/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeXIII.TorsorChartGluing

/-!
# SGA 1, Exposé XIII, 1.8: the cocycle of a family of charts

* `IsTransitionOn`: a transition between two charts of a family, over some part of the base.
* `exists_oneCocycle`: the transitions of a family of charts give a cocycle with values in the inverse image of the sheaf of groups `f_* G`.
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

section Compare

variable {N N₁ N₂ : Y'.Etale} {V V₁ V₂ : Y.Etale} {n : N.left ⟶ V.left} {hn : n ≫ V.hom = N.hom ≫ k}
  {n₁ : N₁.left ⟶ V₁.left} {hn₁ : n₁ ≫ V₁.hom = N₁.hom ≫ k} {n₂ : N₂.left ⟶ V₂.left} {hn₂ : n₂ ≫ V₂.hom = N₂.hom ≫ k}
  {e : A.obj.obj (op ((Scheme.Etale.pullback f).obj V))}

/-- `1` is a transition from a chart to itself. -/
lemma TorsorChart.isTransition_one (θ : TorsorChart w φ π Φ P' n hn e) : θ.IsTransition θ 1 := by
  refine ⟨fun K κ x hx ↦ ?_, fun b x hx ↦ θ.Θ_congr b (by rw [map_one, mul_one]) _ _⟩
  rw [map_one, mul_one]
  exact hx

/-- The restriction of a restriction, compared with the restriction. -/
lemma TorsorChart.isTransition_restrict_restrict (θ : TorsorChart w φ π Φ P' n hn e) {p : N₁ ⟶ N} {a : V₁ ⟶ V} {h : n₁ ≫ a.left = p.left ≫ n}
    {r : N₂ ⟶ N₁} {c : V₂ ⟶ V₁} {h₂ : n₂ ≫ c.left = r.left ≫ n₁} (s : N₂ ⟶ N) (hs : r ≫ p = s) (d : V₂ ⟶ V) (hd : c ≫ a = d)
    (h₃ : n₂ ≫ d.left = s.left ≫ n) :
    ((θ.restrict (hn₁ := hn₁) p a h).restrict (hn₁ := hn₂) r c h₂).IsTransition (θ.restrict (hn₁ := hn₂) s d h₃) 1 ∧
      (θ.restrict (hn₁ := hn₂) s d h₃).IsTransition ((θ.restrict (hn₁ := hn₁) p a h).restrict (hn₁ := hn₂) r c h₂) 1 := by
  subst hs hd
  have E₁ : A.obj.map ((Scheme.Etale.pullback f).map c).op (A.obj.map ((Scheme.Etale.pullback f).map a).op e) =
      A.obj.map ((Scheme.Etale.pullback f).map (c ≫ a)).op e := by
    rw [map_map_section, Functor.map_comp]
  have key (b₀ : Probe w n₂ hn₂) (y : G.obj (op b₀.K)) (hy : quo π y = A.obj.map (((b₀.κ ≫ (Scheme.Etale.pullback f).map c) ≫
      (Scheme.Etale.pullback f).map a)).op e) (hy' : quo π y = A.obj.map (b₀.κ ≫ (Scheme.Etale.pullback f).map (c ≫ a)).op e) :
      (show P'.obj.obj (op b₀.M) from θ.Θ ((b₀.push (hn := hn₁) r c h₂).push p a h) y hy) = θ.Θ (b₀.push (r ≫ p) (c ≫ a) h₃) y hy' := by
    refine θ.Θ_eq_of_eq (K := b₀.K) (M := b₀.M) (j := b₀.j) ?_ ?_ ((b₀.push (hn := hn₁) r c h₂).push p a h).hc (b₀.push (r ≫ p) (c ≫ a) h₃).hc y hy hy'
    · change (b₀.κ ≫ _) ≫ _ = b₀.κ ≫ (Scheme.Etale.pullback f).map (c ≫ a)
      rw [Functor.map_comp, Category.assoc]
    · change (b₀.μ ≫ _) ≫ _ = b₀.μ ≫ (Scheme.Etale.pullback f').map (r ≫ p)
      rw [Functor.map_comp, Category.assoc]
  have hcl ⦃K : X.Etale⦄ (κ : K ⟶ (Scheme.Etale.pullback f).obj V₂) {x : G.obj (op K)} : quo π x = A.obj.map κ.op
      (A.obj.map ((Scheme.Etale.pullback f).map c).op (A.obj.map ((Scheme.Etale.pullback f).map a).op e)) ↔
      quo π (x * G.map κ.op 1) = A.obj.map κ.op (A.obj.map ((Scheme.Etale.pullback f).map (c ≫ a)).op e) := by
    rw [map_one, mul_one, E₁]
  have hcl' ⦃K : X.Etale⦄ (κ : K ⟶ (Scheme.Etale.pullback f).obj V₂) {x : G.obj (op K)} : quo π x = A.obj.map κ.op
      (A.obj.map ((Scheme.Etale.pullback f).map (c ≫ a)).op e) ↔
      quo π (x * G.map κ.op 1) = A.obj.map κ.op (A.obj.map ((Scheme.Etale.pullback f).map c).op (A.obj.map ((Scheme.Etale.pullback f).map a).op e)) := by
    rw [map_one, mul_one, E₁]
  have h₄ ⦃K : X.Etale⦄ (κ : K ⟶ (Scheme.Etale.pullback f).obj V₂) (x : G.obj (op K)) : x * G.map κ.op 1 = x := by rw [map_one, mul_one]
  have h₅ (b₀ : Probe w n₂ hn₂) (x : G.obj (op b₀.K)) (hx : quo π x = A.obj.map b₀.κ.op
      (A.obj.map ((Scheme.Etale.pullback f).map c).op (A.obj.map ((Scheme.Etale.pullback f).map a).op e))) :
      quo π x = A.obj.map ((b₀.κ ≫ (Scheme.Etale.pullback f).map c) ≫ (Scheme.Etale.pullback f).map a).op e := by
    rw [hx, map_map_section, map_map_section]
  refine ⟨⟨fun K κ x hx ↦ (hcl κ).1 hx, fun b₀ x hx ↦ ?_⟩, ⟨fun K κ x hx ↦ (hcl' κ).1 hx, fun b₀ x hx ↦ ?_⟩⟩
  · have hx' : quo π x = A.obj.map (b₀.κ ≫ (Scheme.Etale.pullback f).map (c ≫ a)).op e := by
      rw [hx, E₁, map_map_section]
    refine (θ.Θ_congr (b₀.push (r ≫ p) (c ≫ a) h₃) (h₄ b₀.κ x) _ hx').trans ?_
    exact (key b₀ x (h₅ b₀ x hx) hx').symm
  · have hx₀ : quo π x = A.obj.map b₀.κ.op
        (A.obj.map ((Scheme.Etale.pullback f).map c).op (A.obj.map ((Scheme.Etale.pullback f).map a).op e)) := by rw [hx, E₁]
    refine (θ.Θ_congr ((b₀.push (hn := hn₁) r c h₂).push p a h) (h₄ b₀.κ x) _ (h₅ b₀ x hx₀)).trans ?_
    exact key b₀ x (h₅ b₀ x hx₀) (hx.trans (map_map_section _ _ _))

end Compare

/-- The map to a product. -/
def prodHom {S : Scheme.{u}} {V V₁ V₂ : S.Etale} (a : V ⟶ V₁) (a' : V ⟶ V₂) : V ⟶ Scheme.Etale.fibreProd V₁ V₂ :=
  MorphismProperty.Over.homMk (pullback.lift a.left a'.left (by rw [MorphismProperty.Over.w a, MorphismProperty.Over.w a'])) (by
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ V₁.hom) (pullback.lift_fst _ _ _)).trans ?_)
    exact MorphismProperty.Over.w a)

lemma prodHom_fst {S : Scheme.{u}} {V V₁ V₂ : S.Etale} (a : V ⟶ V₁) (a' : V ⟶ V₂) : prodHom a a' ≫ Scheme.Etale.fibreFst V₁ V₂ = a :=
  MorphismProperty.Over.Hom.ext (pullback.lift_fst _ _ _)

lemma prodHom_snd {S : Scheme.{u}} {V V₁ V₂ : S.Etale} (a : V ⟶ V₁) (a' : V ⟶ V₂) : prodHom a a' ≫ Scheme.Etale.fibreSnd V₁ V₂ = a' :=
  MorphismProperty.Over.Hom.ext (pullback.lift_snd _ _ _)

lemma fibreProd_hom_ext {S Z : Scheme.{u}} {V₁ V₂ : S.Etale} {z z' : Z ⟶ (Scheme.Etale.fibreProd V₁ V₂).left}
    (h₁ : z ≫ (Scheme.Etale.fibreFst V₁ V₂).left = z' ≫ (Scheme.Etale.fibreFst V₁ V₂).left)
    (h₂ : z ≫ (Scheme.Etale.fibreSnd V₁ V₂).left = z' ≫ (Scheme.Etale.fibreSnd V₁ V₂).left) : z = z' := pullback.hom_ext h₁ h₂

section Cocycle

variable {I : Type u} {N : I → Y'.Etale} {V : I → Y.Etale} {n : ∀ i, (N i).left ⟶ (V i).left} {hn : ∀ i, n i ≫ (V i).hom = (N i).hom ≫ k}
  {e : ∀ i, A.obj.obj (op ((Scheme.Etale.pullback f).obj (V i)))} (θ : ∀ i, TorsorChart w φ π Φ P' (n i) (hn i) (e i))

/-- A transition between two charts of a family, over `N₁` and `V₁`. -/
def IsTransitionOn (i j : I) {N₁ : Y'.Etale} (p : N₁ ⟶ N i) (q : N₁ ⟶ N j) {V₁ : Y.Etale} (a : V₁ ⟶ V i) (a' : V₁ ⟶ V j) (n₁ : N₁.left ⟶ V₁.left)
    (β : G.obj (op ((Scheme.Etale.pullback f).obj V₁))) : Prop :=
  ∃ (hn₁ : n₁ ≫ V₁.hom = N₁.hom ≫ k) (h : n₁ ≫ a.left = p.left ≫ n i) (h' : n₁ ≫ a'.left = q.left ≫ n j),
    ((θ i).restrict (hn₁ := hn₁) p a h).IsTransition ((θ j).restrict (hn₁ := hn₁) q a' h') β

variable {θ} (hA : Torsor.IsQuotient φ (Torsor.trivial X.smallEtaleTopology G hG) A π) (hφ : ∀ U, Function.Injective (φ.app U))
  (HΦ : Φ.IsInverseImage) (hΦ : Φ.IsGroupMap)
  (HB : ∀ {N : Y'.Etale} {V : Y.Etale} (n : N.left ⟶ V.left) (hn : n ≫ V.hom = N.hom ≫ k) (e₁ e₂ : A.obj.obj (op ((Scheme.Etale.pullback f).obj V))),
    IsIso ((Scheme.etaleBaseChangeMap (SectionMap.directImageMap_fst w n hn)).app (Torsor.homSheaf (chartTorsor hA hφ e₁) (chartTorsor hA hφ e₂))))

/-- The restriction of a transition. -/
lemma IsTransitionOn.restrict {i j : I} {N₁ N₂ : Y'.Etale} {p : N₁ ⟶ N i} {q : N₁ ⟶ N j} {V₁ V₂ : Y.Etale} {a : V₁ ⟶ V i} {a' : V₁ ⟶ V j}
    {n₁ : N₁.left ⟶ V₁.left} {β : G.obj (op ((Scheme.Etale.pullback f).obj V₁))} (hβ : IsTransitionOn θ i j p q a a' n₁ β) (r : N₂ ⟶ N₁) (c : V₂ ⟶ V₁)
    (n₂ : N₂.left ⟶ V₂.left) (hn₂ : n₂ ≫ V₂.hom = N₂.hom ≫ k) (h₂ : n₂ ≫ c.left = r.left ≫ n₁) (d : V₂ ⟶ V i) (hd : c ≫ a = d) (d' : V₂ ⟶ V j)
    (hd' : c ≫ a' = d') : IsTransitionOn θ i j (r ≫ p) (r ≫ q) d d' n₂ (G.map ((Scheme.Etale.pullback f).map c).op β) := by
  obtain ⟨hn₁, h, h', hβ⟩ := hβ
  have h₃ : n₂ ≫ d.left = (r ≫ p).left ≫ n i := by
    subst hd
    change n₂ ≫ c.left ≫ a.left = (r.left ≫ p.left) ≫ n i
    rw [reassoc_of% h₂, h, Category.assoc]
  have h₄ : n₂ ≫ d'.left = (r ≫ q).left ≫ n j := by
    subst hd'
    change n₂ ≫ c.left ≫ a'.left = (r.left ≫ q.left) ≫ n j
    rw [reassoc_of% h₂, h', Category.assoc]
  exact ⟨hn₂, h₃, h₄, (hβ.restrict (hn₁ := hn₂) r c h₂).of_restrict_restrict _ rfl d hd _ rfl d' hd' h₃ h₄⟩

include hA hφ HΦ hΦ HB

/-- There is a transition near each point. -/
lemma exists_isTransitionOn (i j : I) {N₀ : Y'.Etale} (p : N₀ ⟶ N i) (q : N₀ ⟶ N j) (y : N₀.left) :
    ∃ (N₁ : Y'.Etale) (r : N₁ ⟶ N₀) (y₁ : N₁.left) (V₁ : Y.Etale) (a : V₁ ⟶ V i) (a' : V₁ ⟶ V j) (n₁ : N₁.left ⟶ V₁.left)
      (β : G.obj (op ((Scheme.Etale.pullback f).obj V₁))), r.left y₁ = y ∧ IsTransitionOn θ i j (r ≫ p) (r ≫ q) a a' n₁ β := by
  have h₁ : (p.left ≫ n i) ≫ (V i).hom = N₀.hom ≫ k := Scheme.Etale.comp_hom_eq p (hn i)
  have h₂ : (q.left ≫ n j) ≫ (V j).hom = N₀.hom ≫ k := Scheme.Etale.comp_hom_eq q (hn j)
  let l := Scheme.Etale.overProdLift _ h₁ _ h₂
  have hl := Scheme.Etale.overProdLift_hom _ h₁ _ h₂
  have hl₁ : l ≫ (Scheme.Etale.fibreFst (V i) (V j)).left = p.left ≫ n i := Scheme.Etale.overProdLift_fst _ h₁ _ h₂
  have hl₂ : l ≫ (Scheme.Etale.fibreSnd (V i) (V j)).left = q.left ≫ n j := Scheme.Etale.overProdLift_snd _ h₁ _ h₂
  have := HB l hl
  obtain ⟨N₁, r, V₁, a, n₁, hn₁, h, y₁, β, hy, hβ⟩ := TorsorChart.exists_isTransition hA hφ HΦ hΦ ((θ i).restrict (hn₁ := hl) p _ hl₁)
    ((θ j).restrict (hn₁ := hl) q _ hl₂) y
  have h₃ : n₁ ≫ (a ≫ Scheme.Etale.fibreFst (V i) (V j)).left = (r ≫ p).left ≫ n i := by
    change n₁ ≫ a.left ≫ _ = (r.left ≫ p.left) ≫ n i
    rw [reassoc_of% h, hl₁, Category.assoc]
  have h₄ : n₁ ≫ (a ≫ Scheme.Etale.fibreSnd (V i) (V j)).left = (r ≫ q).left ≫ n j := by
    change n₁ ≫ a.left ≫ _ = (r.left ≫ q.left) ≫ n j
    rw [reassoc_of% h, hl₂, Category.assoc]
  exact ⟨N₁, r, y₁, V₁, _, _, n₁, β, hy, hn₁, h₃, h₄, hβ.of_restrict_restrict _ rfl _ rfl _ rfl _ rfl h₃ h₄⟩

variable {B' : Y'.Etaleᵒᵖ ⥤ GrpCat.{u}} (hB' : Presieve.IsSheaf Y'.smallEtaleTopology (B' ⋙ forget GrpCat))
  {Ψ : SectionMap k (pushforwardGroup f G ⋙ forget GrpCat) (B' ⋙ forget GrpCat)} (HΨ : Ψ.IsInverseImage) (hΨ : Ψ.IsGroupMap)

include hB' in
/-- Two transitions have the same image in the inverse image of `f_* G`. -/
lemma IsTransitionOn.app_eq {i j : I} {N₁ : Y'.Etale} {p : N₁ ⟶ N i} {q : N₁ ⟶ N j} {V₁ V₂ : Y.Etale} {a : V₁ ⟶ V i} {a' : V₁ ⟶ V j}
    {c : V₂ ⟶ V i} {c' : V₂ ⟶ V j} {n₁ : N₁.left ⟶ V₁.left} {n₂ : N₁.left ⟶ V₂.left} {β : G.obj (op ((Scheme.Etale.pullback f).obj V₁))}
    {β₂ : G.obj (op ((Scheme.Etale.pullback f).obj V₂))} (hβ : IsTransitionOn θ i j p q a a' n₁ β) (hβ₂ : IsTransitionOn θ i j p q c c' n₂ β₂)
    (hn₁ : n₁ ≫ V₁.hom = N₁.hom ≫ k) (hn₂ : n₂ ≫ V₂.hom = N₁.hom ≫ k) : Ψ.gapp (G := pushforwardGroup f G) n₁ hn₁ β = Ψ.gapp (G := pushforwardGroup f G) n₂ hn₂ β₂ := by
  refine section_eq_of_local (PresheafOfGroups.toSheaf B' hB') fun y ↦ ?_
  have hn : n₁ ≫ (prodHom a a').left = n₂ ≫ (prodHom c c').left := by
    obtain ⟨_, h₁, h₂, -⟩ := hβ
    obtain ⟨_, h₃, h₄, -⟩ := hβ₂
    have E₁ : (prodHom a a').left ≫ (Scheme.Etale.fibreFst _ _).left = a.left := congrArg (fun r ↦ r.left) (prodHom_fst a a')
    have E₂ : (prodHom a a').left ≫ (Scheme.Etale.fibreSnd _ _).left = a'.left := congrArg (fun r ↦ r.left) (prodHom_snd a a')
    have E₃ : (prodHom c c').left ≫ (Scheme.Etale.fibreFst _ _).left = c.left := congrArg (fun r ↦ r.left) (prodHom_fst c c')
    have E₄ : (prodHom c c').left ≫ (Scheme.Etale.fibreSnd _ _).left = c'.left := congrArg (fun r ↦ r.left) (prodHom_snd c c')
    refine fibreProd_hom_ext ?_ ?_
    · rw [Category.assoc, Category.assoc, E₁, E₃, h₁, h₃]
    · rw [Category.assoc, Category.assoc, E₂, E₄, h₂, h₄]
  let V₃ := Scheme.Etale.fibreProdOver (prodHom a a') (prodHom c c')
  let u₁ : V₃ ⟶ V₁ := Scheme.Etale.overFst _ _
  let u₂ : V₃ ⟶ V₂ := Scheme.Etale.overSnd _ _
  let n₃ : N₁.left ⟶ V₃.left := Scheme.Etale.overLift n₁ n₂ hn
  have hn₃ : n₃ ≫ V₃.hom = N₁.hom ≫ k := Scheme.Etale.overLift_hom n₁ n₂ hn hn₂
  have hu : u₁ ≫ prodHom a a' = u₂ ≫ prodHom c c' := Scheme.Etale.over_condition _ _
  have hu₁ : u₂ ≫ c = u₁ ≫ a := by rw [← prodHom_fst a a', ← prodHom_fst c c', reassoc_of% hu]
  have hu₂ : u₂ ≫ c' = u₁ ≫ a' := by rw [← prodHom_snd a a', ← prodHom_snd c c', reassoc_of% hu]
  have hnu₁ : n₃ ≫ u₁.left = n₁ := Scheme.Etale.overLift_fst n₁ n₂ hn
  have hnu₂ : n₃ ≫ u₂.left = n₂ := Scheme.Etale.overLift_snd n₁ n₂ hn
  obtain ⟨_, h₁, h₂, t₁⟩ := hβ.restrict (𝟙 N₁) u₁ n₃ hn₃ (hnu₁.trans (Category.id_comp _).symm) (u₁ ≫ a) rfl (u₁ ≫ a') rfl
  obtain ⟨_, h₃, h₄, t₂⟩ := hβ₂.restrict (𝟙 N₁) u₂ n₃ hn₃ (hnu₂.trans (Category.id_comp _).symm) (u₁ ≫ a) hu₁ (u₁ ≫ a') hu₂
  have := HB n₃ hn₃
  obtain ⟨V₄, b, v, hv, hb⟩ := TorsorChart.IsTransition.exists_map_eq hA hφ HΦ hΦ t₁ t₂ y
  obtain ⟨N₄, r, n₄, y₄, hn₄, hr, hy, -⟩ := Scheme.Etale.exists_lift_of_apply_eq n₃ hn₃ b y v hv
  refine ⟨N₄, r, y₄, hy, ?_⟩
  have hb₁ : n₄ ≫ (b ≫ u₁).left = r.left ≫ n₁ := by
    change n₄ ≫ b.left ≫ u₁.left = _
    rw [reassoc_of% hr, hnu₁]
  have hb₂ : n₄ ≫ (b ≫ u₂).left = r.left ≫ n₂ := by
    change n₄ ≫ b.left ≫ u₂.left = _
    rw [reassoc_of% hr, hnu₂]
  have e₁ := Ψ.map_app_eq n₁ hn₁ r (b ≫ u₁) n₄ hn₄ hb₁ β
  have e₂ := Ψ.map_app_eq n₂ hn₂ r (b ≫ u₂) n₄ hn₄ hb₂ β₂
  refine e₁.trans (Eq.trans ?_ e₂.symm)
  refine congrArg (Ψ.app n₄ hn₄) ?_
  have e₃ {V₅ : Y.Etale} (u : V₃ ⟶ V₅) (z : G.obj (op ((Scheme.Etale.pullback f).obj V₅))) : (pushforwardGroup f G).map (b ≫ u).op z =
      G.map ((Scheme.Etale.pullback f).map b).op (G.map ((Scheme.Etale.pullback f).map u).op z) := by
    rw [← Functor.map_comp_apply, ← op_comp, ← Functor.map_comp]
    rfl
  exact (e₃ u₁ β).trans (hb.trans (e₃ u₂ β₂).symm)

include hB' hΨ in
/-- The transitions of a family of charts give a cocycle with values in the inverse image of `f_* G`. -/
theorem exists_oneCocycle : ∃ γ : PresheafOfGroups.OneCocycle B' N, ∀ (i j : I) (N₁ : Y'.Etale) (p : N₁ ⟶ N i) (q : N₁ ⟶ N j) (V₁ : Y.Etale)
    (a : V₁ ⟶ V i) (a' : V₁ ⟶ V j) (n₁ : N₁.left ⟶ V₁.left) (hn₁ : n₁ ≫ V₁.hom = N₁.hom ≫ k) (β : G.obj (op ((Scheme.Etale.pullback f).obj V₁))),
      IsTransitionOn θ i j p q a a' n₁ β → γ.ev i j p q = Ψ.gapp (G := pushforwardGroup f G) n₁ hn₁ β := by
  let S := PresheafOfGroups.toSheaf B' hB'
  have key (i j : I) (N₀ : Y'.Etale) (p : N₀ ⟶ N i) (q : N₀ ⟶ N j) : ∃! x : B'.obj (op N₀), ∀ (N₁ : Y'.Etale) (r : N₁ ⟶ N₀) (V₁ : Y.Etale)
      (a : V₁ ⟶ V i) (a' : V₁ ⟶ V j) (n₁ : N₁.left ⟶ V₁.left) (hn₁ : n₁ ≫ V₁.hom = N₁.hom ≫ k) (β : G.obj (op ((Scheme.Etale.pullback f).obj V₁))),
        IsTransitionOn θ i j (r ≫ p) (r ≫ q) a a' n₁ β → B'.map r.op x = Ψ.gapp (G := pushforwardGroup f G) n₁ hn₁ β := by
    choose N₁ r y₁ V₁ a a' n₁ β hy hβ using exists_isTransitionOn (θ := θ) hA hφ HΦ hΦ HB i j p q
    have hn₁ (y : N₀.left) : n₁ y ≫ (V₁ y).hom = (N₁ y).hom ≫ k := (hβ y).choose
    -- the comparison of two transitions on a common refinement
    have hcomp {Z₁ Z₂ Z : Y'.Etale} {r₁ : Z₁ ⟶ N₀} {r₂ : Z₂ ⟶ N₀} {W₁ W₂ : Y.Etale} {d₁ : W₁ ⟶ V i} {d₁' : W₁ ⟶ V j} {d₂ : W₂ ⟶ V i} {d₂' : W₂ ⟶ V j}
        {l₁ : Z₁.left ⟶ W₁.left} {l₂ : Z₂.left ⟶ W₂.left} {β₁ : G.obj (op ((Scheme.Etale.pullback f).obj W₁))}
        {β₂ : G.obj (op ((Scheme.Etale.pullback f).obj W₂))} (h₁ : IsTransitionOn θ i j (r₁ ≫ p) (r₁ ≫ q) d₁ d₁' l₁ β₁)
        (h₂ : IsTransitionOn θ i j (r₂ ≫ p) (r₂ ≫ q) d₂ d₂' l₂ β₂) (hl₁ : l₁ ≫ W₁.hom = Z₁.hom ≫ k) (hl₂ : l₂ ≫ W₂.hom = Z₂.hom ≫ k)
        (u : Z ⟶ Z₁) (v : Z ⟶ Z₂) (huv : u ≫ r₁ = v ≫ r₂) :
        B'.map u.op (Ψ.gapp (G := pushforwardGroup f G) l₁ hl₁ β₁) = B'.map v.op (Ψ.gapp (G := pushforwardGroup f G) l₂ hl₂ β₂) := by
      have hid {W : Y.Etale} (z : G.obj (op ((Scheme.Etale.pullback f).obj W))) : G.map ((Scheme.Etale.pullback f).map (𝟙 W)).op z = z := by
        rw [CategoryTheory.Functor.map_id]
        exact map_id_op z
      have t₁ := h₁.restrict u (𝟙 W₁) (u.left ≫ l₁) (Scheme.Etale.comp_hom_eq u hl₁) (Category.comp_id _) d₁ (Category.id_comp _) d₁' (Category.id_comp _)
      have t₂ := h₂.restrict v (𝟙 W₂) (v.left ≫ l₂) (Scheme.Etale.comp_hom_eq v hl₂) (Category.comp_id _) d₂ (Category.id_comp _) d₂' (Category.id_comp _)
      rw [hid] at t₁ t₂
      rw [← Category.assoc, ← Category.assoc, huv] at t₁
      rw [← Category.assoc, ← Category.assoc] at t₂
      have e₁ := t₁.app_eq hA hφ HΦ hΦ HB hB' (Ψ := Ψ) t₂ (Scheme.Etale.comp_hom_eq u hl₁) (Scheme.Etale.comp_hom_eq v hl₂)
      exact (Ψ.map_app l₁ hl₁ u _ (Scheme.Etale.comp_hom_eq u hl₁) rfl β₁).trans
        (e₁.trans (Ψ.map_app l₂ hl₂ v _ (Scheme.Etale.comp_hom_eq v hl₂) rfl β₂).symm)
    obtain ⟨x, hx, hxu⟩ := existsUnique_section_of_cover S N₀ N₁ r (fun y ↦ ⟨y, y₁ y, hy y⟩)
      (fun y ↦ Ψ.gapp (G := pushforwardGroup f G) (n₁ y) (hn₁ y) (β y)) fun y y' Z u v huv ↦ hcomp (hβ y) (hβ y') (hn₁ y) (hn₁ y') u v huv
    refine ⟨x, fun Z rZ W d d' l hl β₀ hβ₀ ↦ section_eq_of_local S fun z ↦ ?_, fun x' hx' ↦ hxu x' fun y ↦ hx' _ _ _ _ _ _ (hn₁ y) _ (hβ y)⟩
    obtain ⟨t, ht₁, ht₂⟩ := Scheme.Etale.exists_over_point (a := r (rZ.left z)) (b := rZ) (y₁ _) z (hy _)
    refine ⟨_, Scheme.Etale.overSnd (r (rZ.left z)) rZ, t, ht₂, ?_⟩
    have hc := Scheme.Etale.over_condition (r (rZ.left z)) rZ
    have e₁ := hcomp (hβ (rZ.left z)) hβ₀ (hn₁ _) hl (Scheme.Etale.overFst (r (rZ.left z)) rZ) (Scheme.Etale.overSnd (r (rZ.left z)) rZ) hc
    refine Eq.trans ?_ e₁
    have e₂ : B'.map (r (rZ.left z)).op x = Ψ.gapp (G := pushforwardGroup f G) (n₁ (rZ.left z)) (hn₁ _) (β _) := hx (rZ.left z)
    rw [← e₂]
    change B'.map _ (B'.map _ x) = _
    rw [← Functor.map_comp_apply, ← Functor.map_comp_apply, ← op_comp, ← op_comp, hc]
  choose b hb hbu using key
  -- it is enough to compare near each point, on transitions
  have hloc (i j : I) {N₀ : Y'.Etale} (p : N₀ ⟶ N i) (q : N₀ ⟶ N j) {N₁ : Y'.Etale} (r : N₁ ⟶ N₀) : B'.map r.op (b i j N₀ p q) = b i j N₁ (r ≫ p) (r ≫ q) := by
    refine hbu i j N₁ _ _ _ fun N₂ r₂ V₂ a a' n₂ hn₂ β hβ ↦ ?_
    rw [← Functor.map_comp_apply, ← op_comp]
    rw [← Category.assoc, ← Category.assoc] at hβ
    exact hb i j N₀ p q N₂ (r₂ ≫ r) V₂ a a' n₂ hn₂ β hβ
  have hval (i j : I) (N₁ : Y'.Etale) (p : N₁ ⟶ N i) (q : N₁ ⟶ N j) (V₁ : Y.Etale) (a : V₁ ⟶ V i) (a' : V₁ ⟶ V j) (n₁ : N₁.left ⟶ V₁.left)
      (hn₁ : n₁ ≫ V₁.hom = N₁.hom ≫ k) (β : G.obj (op ((Scheme.Etale.pullback f).obj V₁))) (hβ : IsTransitionOn θ i j p q a a' n₁ β) :
      b i j N₁ p q = Ψ.gapp (G := pushforwardGroup f G) n₁ hn₁ β := by
    have h₁ := hb i j N₁ p q N₁ (𝟙 N₁) V₁ a a' n₁ hn₁ β (by rwa [Category.id_comp, Category.id_comp])
    rwa [op_id, Functor.map_id_apply] at h₁
  refine ⟨{ ev := fun i j N₀ p q ↦ b i j N₀ p q, ev_precomp := fun i j N₀ N₁ r p q ↦ hloc i j p q r, ev_trans := fun i j l N₀ p q t ↦ ?_ }, hval⟩
  refine section_eq_of_local S (V := N₀) fun y ↦ ?_
  obtain ⟨N₁, r, y₁, V₁, a, a', n₁, β, hy, hβ⟩ := exists_isTransitionOn (θ := θ) hA hφ HΦ hΦ HB i j p q y
  obtain ⟨N₂, r₂, y₂, V₂, c, c', n₂, β₂, hy₂, hβ₂⟩ := exists_isTransitionOn (θ := θ) hA hφ HΦ hΦ HB j l (r ≫ q) (r ≫ t) y₁
  have hn₁ : n₁ ≫ V₁.hom = N₁.hom ≫ k := hβ.choose
  have hn₂ : n₂ ≫ V₂.hom = N₂.hom ≫ k := hβ₂.choose
  have hna : n₁ ≫ a'.left = (r ≫ q).left ≫ n j := hβ.choose_spec.choose_spec.choose
  have hnc : n₂ ≫ c.left = (r₂ ≫ r ≫ q).left ≫ n j := hβ₂.choose_spec.choose
  -- the common part over `V j`
  let V₃ := Scheme.Etale.fibreProdOver a' c
  let u₁ : V₃ ⟶ V₁ := Scheme.Etale.overFst _ _
  let u₂ : V₃ ⟶ V₂ := Scheme.Etale.overSnd _ _
  have hu : u₁ ≫ a' = u₂ ≫ c := Scheme.Etale.over_condition _ _
  have hn : (r₂.left ≫ n₁) ≫ a'.left = n₂ ≫ c.left := by
    rw [Category.assoc, hna, hnc]
    exact (Category.assoc _ _ _).symm
  let n₃ : N₂.left ⟶ V₃.left := Scheme.Etale.overLift (r₂.left ≫ n₁) n₂ hn
  have hn₃ : n₃ ≫ V₃.hom = N₂.hom ≫ k := Scheme.Etale.overLift_hom _ n₂ hn hn₂
  have t₁ := hβ.restrict r₂ u₁ n₃ hn₃ (Scheme.Etale.overLift_fst _ n₂ hn) (u₁ ≫ a) rfl (u₁ ≫ a') rfl
  have t₂ := hβ₂.restrict (𝟙 N₂) u₂ n₃ hn₃ ((Scheme.Etale.overLift_snd _ n₂ hn).trans (Category.id_comp _).symm) (u₁ ≫ a') hu.symm (u₂ ≫ c') rfl
  rw [Category.id_comp, Category.id_comp] at t₂
  have t₃ : IsTransitionOn θ i l (r₂ ≫ r ≫ p) (r₂ ≫ r ≫ t) (u₁ ≫ a) (u₂ ≫ c') n₃
      (G.map ((Scheme.Etale.pullback f).map u₁).op β * G.map ((Scheme.Etale.pullback f).map u₂).op β₂) := by
    obtain ⟨_, h₁, h₂, s₁⟩ := t₁
    obtain ⟨_, h₃, h₄, s₂⟩ := t₂
    exact ⟨hn₃, h₁, h₄, s₁.mul s₂⟩
  refine ⟨N₂, r₂ ≫ r, y₂, ?_, ?_⟩
  · change (r₂.left ≫ r.left) y₂ = y
    rw [Scheme.Hom.comp_apply, hy₂, hy]
  · change B'.map (r₂ ≫ r).op (b i j N₀ p q * b j l N₀ q t) = B'.map (r₂ ≫ r).op (b i l N₀ p t)
    rw [map_mul, hloc, hloc, hloc, Category.assoc, Category.assoc, Category.assoc, hval _ _ _ _ _ _ _ _ _ hn₃ _ t₁, hval _ _ _ _ _ _ _ _ _ hn₃ _ t₂,
      hval _ _ _ _ _ _ _ _ _ hn₃ _ t₃]
    exact (hΨ n₃ hn₃ _ _).symm

end Cocycle

end SGA.SGA1.ExposeXIII
