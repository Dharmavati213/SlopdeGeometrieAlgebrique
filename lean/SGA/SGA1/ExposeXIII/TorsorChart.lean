/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.Etale.SectionsPointwiseSepClosed
import SGA.SGA1.ExposeXIII.CohomologicalPropernessQuotient

/-!
# SGA 1, Exposé XIII, 1.8: charts of a torsor

Consider a commutative square `m ≫ f = f' ≫ k`, with `f : X ⟶ Y`, `m : X' ⟶ X` and `k : Y' ⟶ Y`. Let `F` be a subgroup of a sheaf of groups `G` on `X`, and
`F'` the inverse image of `F` on `X'`. A section `e` of the quotient `G/F` gives a torsor under `F`.

* `quo`: the class in `G/F` of a section of `G`. `exists_quo_translate`: `G` acts on `G/F`.
* `Probe`: an étale `K` over `X ×_Y V`, an étale `M` over `X' ×_{Y'} N`, and a map `M ⟶ K`.
* `TorsorChart`: a map from the torsor of `e` (over `X ×_Y V`) to a given torsor `P'` (over `X' ×_{Y'} N`).
* `TorsorChart.IsTransition`: a section `β` of `G` which gives a map between the torsors of two charts of the same torsor `P'`.
* `TorsorChart.exists_isTransition`, `TorsorChart.IsTransition.exists_map_eq`: if the base change maps of the sheaves of maps of torsors are isomorphisms, then
  near each point there is exactly one transition.

So the "gerbe" of the torsors under `F` is described by the sheaf of sets `f_*(G/F)` with the action of the sheaf of groups `f_* G`.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry Opposite
open AlgebraicGeometry.Scheme (SectionMap etaleRestrictTorsor TorsorHomCompat torsorHomEv torsorHomMk section_eq_of_local
  existsUnique_section_of_cover)

-- See the comment in `SGA.Foundations.Etale.Functoriality`.
set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace SGA.SGA1.ExposeXIII

section Quotient

variable {X : Scheme.{u}} {F G : X.Etaleᵒᵖ ⥤ GrpCat.{u}} {φ : F ⟶ G} {hG : Presieve.IsSheaf X.smallEtaleTopology (G ⋙ forget GrpCat)}
  {A : Sheaf X.smallEtaleTopology (Type u)} (π : (Torsor.trivial X.smallEtaleTopology G hG).obj ⟶ A.obj)

/-- The class modulo `F` of a section of `G`. -/
def quo {K : X.Etale} (x : G.obj (op K)) : A.obj.obj (op K) := π.app (op K) x

lemma map_quo {K K' : X.Etale} (a : K' ⟶ K) (x : G.obj (op K)) : A.obj.map a.op (quo π x) = quo π (G.map a.op x) :=
  (NatTrans.naturality_apply π a.op x).symm

variable {π} (hA : Torsor.IsQuotient φ (Torsor.trivial X.smallEtaleTopology G hG) A π)

include hA

lemma quo_eq_iff {K : X.Etale} (x y : G.obj (op K)) : quo π x = quo π y ↔ ∃ g : F.obj (op K), φ.app (op K) g * x = y :=
  hA.app_eq_iff (U := op K) x y

lemma quo_mul_left {K : X.Etale} (g : F.obj (op K)) (x : G.obj (op K)) : quo π (φ.app (op K) g * x) = quo π x :=
  ((quo_eq_iff hA x _).2 ⟨g, rfl⟩).symm

lemma quo_mul_right {K : X.Etale} {x y : G.obj (op K)} (h : quo π x = quo π y) (β : G.obj (op K)) : quo π (x * β) = quo π (y * β) := by
  obtain ⟨g, rfl⟩ := (quo_eq_iff hA x y).1 h
  rw [mul_assoc, quo_mul_left hA]

/-- Every section of the quotient comes locally from a section of `G`. -/
lemma exists_quo_eq {K : X.Etale} (e : A.obj.obj (op K)) (z : K.left) : ∃ (K₁ : X.Etale) (a : K₁ ⟶ K) (x : G.obj (op K₁)) (z₁ : K₁.left),
    a.left z₁ = z ∧ quo π x = A.obj.map a.op e := by
  obtain ⟨R, hR, h⟩ := hA.exists_local e
  obtain ⟨K₁, a, z₁, ha, hz⟩ := (Scheme.mem_smallEtaleTopology_iff _ _).1 hR z
  obtain ⟨x, hx⟩ := h a ha
  exact ⟨K₁, a, x, z₁, hz, hx⟩

/-- The translation of a section of the quotient by a section of `G`. -/
lemma exists_quo_translate {K : X.Etale} (e : A.obj.obj (op K)) (β : G.obj (op K)) : ∃ e' : A.obj.obj (op K),
    ∀ ⦃K₁ : X.Etale⦄ (a : K₁ ⟶ K) (x : G.obj (op K₁)), quo π x = A.obj.map a.op e → quo π (x * G.map a.op β) = A.obj.map a.op e' := by
  choose K₁ a x z hz hx using exists_quo_eq hA e
  obtain ⟨e', he', -⟩ := existsUnique_section_of_cover A K K₁ a (fun v ↦ ⟨v, z v, hz v⟩) (fun v ↦ quo π (x v * G.map (a v).op β))
    fun v v' Z p q hpq ↦ by
      rw [map_quo, map_quo, map_mul, map_mul, ← Functor.map_comp_apply, ← Functor.map_comp_apply, ← op_comp, ← op_comp, hpq]
      refine quo_mul_right hA ?_ _
      rw [← map_quo, ← map_quo, hx, hx, ← Functor.map_comp_apply, ← Functor.map_comp_apply, ← op_comp, ← op_comp, hpq]
  refine ⟨e', fun K₂ b y hy ↦ section_eq_of_local A fun v ↦ ?_⟩
  obtain ⟨t, ht₁, ht₂⟩ := Scheme.Etale.exists_over_point (a := a (b.left v)) (b := b) (z (b.left v)) v (hz _)
  refine ⟨_, Scheme.Etale.overSnd (a (b.left v)) b, t, ht₂, ?_⟩
  have hc := Scheme.Etale.over_condition (a (b.left v)) b
  rw [map_quo, map_mul, ← Functor.map_comp_apply, ← Functor.map_comp_apply, ← op_comp, ← hc, op_comp, Functor.map_comp_apply,
    Functor.map_comp_apply, he', map_quo, map_mul]
  refine quo_mul_right hA ?_ _
  rw [← map_quo, hy, ← map_quo, hx, ← Functor.map_comp_apply, ← Functor.map_comp_apply, ← op_comp, ← op_comp, hc]

end Quotient

section Probe

variable {X X' Y Y' : Scheme.{u}} {f : X ⟶ Y} {f' : X' ⟶ Y'} {m : X' ⟶ X} {k : Y' ⟶ Y} (w : m ≫ f = f' ≫ k)

/-- An étale `K` over the inverse image of `V` and an étale `M` over the inverse image of `N`, with a map `M ⟶ K`. -/
structure Probe {N : Y'.Etale} {V : Y.Etale} (n : N.left ⟶ V.left) (hn : n ≫ V.hom = N.hom ≫ k) where
  /-- The scheme étale over `X`. -/
  K : X.Etale
  /-- The map to the inverse image of `V`. -/
  κ : K ⟶ (Scheme.Etale.pullback f).obj V
  /-- The scheme étale over `X'`. -/
  M : X'.Etale
  /-- The map to the inverse image of `N`. -/
  μ : M ⟶ (Scheme.Etale.pullback f').obj N
  /-- The map from `M` to `K`. -/
  j : M.left ⟶ K.left
  hc : j ≫ κ.left = μ.left ≫ SectionMap.directImageMap w n hn

variable {w} {N N₁ : Y'.Etale} {V V₁ : Y.Etale} {n : N.left ⟶ V.left} {hn : n ≫ V.hom = N.hom ≫ k}
  {n₁ : N₁.left ⟶ V₁.left} {hn₁ : n₁ ≫ V₁.hom = N₁.hom ≫ k}

lemma Probe.hj (b : Probe w n hn) : b.j ≫ b.K.hom = b.M.hom ≫ m := by
  have h₁ : b.κ.left ≫ ((Scheme.Etale.pullback f).obj V).hom = b.K.hom := MorphismProperty.Over.w b.κ
  have h₂ : b.μ.left ≫ ((Scheme.Etale.pullback f').obj N).hom = b.M.hom := MorphismProperty.Over.w b.μ
  rw [← h₁, reassoc_of% b.hc, ← h₂, Category.assoc]
  exact congrArg (b.μ.left ≫ ·) (SectionMap.directImageMap_hom w n hn)

lemma directImageMap_comp (p : N₁ ⟶ N) (a : V₁ ⟶ V) (h : n₁ ≫ a.left = p.left ≫ n) :
    SectionMap.directImageMap w n₁ hn₁ ≫ ((Scheme.Etale.pullback f).map a).left =
      ((Scheme.Etale.pullback f').map p).left ≫ SectionMap.directImageMap w n hn := by
  apply pullback.hom_ext
  · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (Scheme.Etale.pullback_map_left_fst f a)).trans ?_)
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ a.left) (SectionMap.directImageMap_fst w n₁ hn₁)).trans ?_)
    refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) h).trans ?_)
    refine Eq.trans ?_ (Category.assoc _ _ _).symm
    refine Eq.trans ?_ (congrArg (_ ≫ ·) (SectionMap.directImageMap_fst w n hn)).symm
    refine Eq.trans ?_ (Category.assoc _ _ _)
    exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ n) (Scheme.Etale.pullback_map_left_fst f' p).symm)
  · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (Scheme.Etale.pullback_map_left_snd f a)).trans ?_)
    refine (SectionMap.directImageMap_hom w n₁ hn₁).trans ?_
    refine Eq.trans ?_ (Category.assoc _ _ _).symm
    refine Eq.trans ?_ (congrArg (_ ≫ ·) (SectionMap.directImageMap_hom w n hn)).symm
    refine Eq.trans ?_ (Category.assoc _ _ _)
    exact congrArg (· ≫ m) (Scheme.Etale.pullback_map_left_snd f' p).symm

/-- The image of a probe. -/
def Probe.push (b : Probe w n₁ hn₁) (p : N₁ ⟶ N) (a : V₁ ⟶ V) (h : n₁ ≫ a.left = p.left ≫ n) : Probe w n hn where
  K := b.K
  κ := b.κ ≫ (Scheme.Etale.pullback f).map a
  M := b.M
  μ := b.μ ≫ (Scheme.Etale.pullback f').map p
  j := b.j
  hc := by
    change b.j ≫ b.κ.left ≫ ((Scheme.Etale.pullback f).map a).left = (b.μ.left ≫ ((Scheme.Etale.pullback f').map p).left) ≫ _
    rw [reassoc_of% b.hc, directImageMap_comp p a h, Category.assoc]

/-- The restriction of a probe to étale schemes. -/
def Probe.refine (b : Probe w n hn) {K₁ : X.Etale} (s : K₁ ⟶ b.K) {M₁ : X'.Etale} (t : M₁ ⟶ b.M) (j₁ : M₁.left ⟶ K₁.left)
    (hj₁ : j₁ ≫ s.left = t.left ≫ b.j) : Probe w n hn where
  K := K₁
  κ := s ≫ b.κ
  M := M₁
  μ := t ≫ b.μ
  j := j₁
  hc := by
    change j₁ ≫ s.left ≫ b.κ.left = (t.left ≫ b.μ.left) ≫ _
    rw [reassoc_of% hj₁, b.hc, Category.assoc]

end Probe

section Chart

variable {X X' Y Y' : Scheme.{u}} {f : X ⟶ Y} {f' : X' ⟶ Y'} {m : X' ⟶ X} {k : Y' ⟶ Y} (w : m ≫ f = f' ≫ k)
  {F G : X.Etaleᵒᵖ ⥤ GrpCat.{u}} (φ : F ⟶ G) {hG : Presieve.IsSheaf X.smallEtaleTopology (G ⋙ forget GrpCat)}
  {A : Sheaf X.smallEtaleTopology (Type u)} (π : (Torsor.trivial X.smallEtaleTopology G hG).obj ⟶ A.obj)
  {F' : X'.Etaleᵒᵖ ⥤ GrpCat.{u}} (Φ : SectionMap m (F ⋙ forget GrpCat) (F' ⋙ forget GrpCat)) (P' : Torsor X'.smallEtaleTopology F')

/-- A section `e` of `G/F` over the inverse image of `V` gives a torsor under `F`. A chart is a map from this torsor to the torsor `P'`, over the inverse
image of `N`. -/
structure TorsorChart {N : Y'.Etale} {V : Y.Etale} (n : N.left ⟶ V.left) (hn : n ≫ V.hom = N.hom ≫ k)
    (e : A.obj.obj (op ((Scheme.Etale.pullback f).obj V))) where
  /-- The map of torsors. -/
  Θ (b : Probe w n hn) (x : G.obj (op b.K)) (hx : quo π x = A.obj.map b.κ.op e) : P'.obj.obj (op b.M)
  natural (b b' : Probe w n hn) (s : b'.K ⟶ b.K) (t : b'.M ⟶ b.M) (hs : s ≫ b.κ = b'.κ) (ht : t ≫ b.μ = b'.μ) (hst : b'.j ≫ s.left = t.left ≫ b.j)
    (x : G.obj (op b.K)) (hx : quo π x = A.obj.map b.κ.op e) (hx' : quo π (G.map s.op x) = A.obj.map b'.κ.op e) :
    P'.obj.map t.op (Θ b x hx) = Θ b' (G.map s.op x) hx'
  smul (b : Probe w n hn) (g : F.obj (op b.K)) (x : G.obj (op b.K)) (hx : quo π x = A.obj.map b.κ.op e)
    (hx' : quo π (φ.app (op b.K) g * x) = A.obj.map b.κ.op e) : Θ b (φ.app (op b.K) g * x) hx' = Φ.gapp b.j b.hj g • Θ b x hx

variable {w φ π Φ P'} {N N₁ : Y'.Etale} {V V₁ : Y.Etale} {n : N.left ⟶ V.left} {hn : n ≫ V.hom = N.hom ≫ k}
  {n₁ : N₁.left ⟶ V₁.left} {hn₁ : n₁ ≫ V₁.hom = N₁.hom ≫ k} {e e₁ e₂ : A.obj.obj (op ((Scheme.Etale.pullback f).obj V))}

lemma map_id_op {K : X.Etale} (x : G.obj (op K)) : G.map (𝟙 K).op x = x := by
  rw [op_id]
  exact Functor.map_id_apply G (op K) x

lemma TorsorChart.Θ_congr (θ : TorsorChart w φ π Φ P' n hn e) (b : Probe w n hn) {x x' : G.obj (op b.K)} (h : x = x')
    (hx : quo π x = A.obj.map b.κ.op e) (hx' : quo π x' = A.obj.map b.κ.op e) : θ.Θ b x hx = θ.Θ b x' hx' := by
  subst h
  rfl

/-- The restriction of a chart. -/
def TorsorChart.restrict (θ : TorsorChart w φ π Φ P' n hn e) (p : N₁ ⟶ N) (a : V₁ ⟶ V) (h : n₁ ≫ a.left = p.left ≫ n) :
    TorsorChart w φ π Φ P' n₁ hn₁ (A.obj.map ((Scheme.Etale.pullback f).map a).op e) where
  Θ b x hx := θ.Θ (b.push p a h) x (hx.trans (by
    rw [← Functor.map_comp_apply, ← op_comp]
    rfl))
  natural b b' s t hs ht hst x hx hx' := θ.natural (b.push p a h) (b'.push p a h) s t (by
      change s ≫ b.κ ≫ _ = b'.κ ≫ _
      rw [reassoc_of% hs]) (by
      change t ≫ b.μ ≫ _ = b'.μ ≫ _
      rw [reassoc_of% ht]) hst x _ _
  smul b g x hx hx' := θ.smul (b.push p a h) g x _ _

/-- The multiplication on the right by `β` is a map between the torsors of two charts, which is compatible with the maps to `P'`. -/
def TorsorChart.IsTransition (θ₁ : TorsorChart w φ π Φ P' n hn e₁) (θ₂ : TorsorChart w φ π Φ P' n hn e₂)
    (β : G.obj (op ((Scheme.Etale.pullback f).obj V))) : Prop :=
  ∃ hβ : ∀ ⦃K : X.Etale⦄ (κ : K ⟶ (Scheme.Etale.pullback f).obj V) (x : G.obj (op K)), quo π x = A.obj.map κ.op e₁ →
      quo π (x * G.map κ.op β) = A.obj.map κ.op e₂,
    ∀ (b : Probe w n hn) (x : G.obj (op b.K)) (hx : quo π x = A.obj.map b.κ.op e₁),
      θ₂.Θ b (x * G.map b.κ.op β) (hβ b.κ x hx) = θ₁.Θ b x hx

section Lift

variable (hA : Torsor.IsQuotient φ (Torsor.trivial X.smallEtaleTopology G hG) A π) (hφ : ∀ U, Function.Injective (φ.app U))

instance etale_pullback_obj_hom (V : Y.Etale) : Etale ((Scheme.Etale.pullback f).obj V).hom := ((Scheme.Etale.pullback f).obj V).prop

/-- The torsor under `F` given by a section `e` of `G/F`. -/
def chartTorsor (e : A.obj.obj (op ((Scheme.Etale.pullback f).obj V))) :
    Torsor ((Scheme.Etale.pullback f).obj V).left.smallEtaleTopology (restrictGroup F ((Scheme.Etale.pullback f).obj V).hom) :=
  (hA.restrict ((Scheme.Etale.pullback f).obj V).left.smallEtaleTopology (Scheme.Etale.map ((Scheme.Etale.pullback f).obj V).hom)).fiberTorsor
    (fun _ ↦ hφ _) (sectionOver A _ e) (map_sectionOver A _ e)

/-- The section of `G` given by a section of this torsor. -/
def chartVal {e : A.obj.obj (op ((Scheme.Etale.pullback f).obj V))} {K : ((Scheme.Etale.pullback f).obj V).left.Etale}
    (x : (chartTorsor hA hφ e).obj.obj (op K)) : G.obj (op ((Scheme.Etale.map ((Scheme.Etale.pullback f).obj V).hom).obj K)) := x.1

/-- The structure map of a scheme étale over the inverse image of `V`. -/
def overHom {E : X.Etale} [Etale E.hom] (K : E.left.Etale) : (Scheme.Etale.map E.hom).obj K ⟶ E := MorphismProperty.Over.homMk K.hom rfl

lemma quo_chartVal {K : ((Scheme.Etale.pullback f).obj V).left.Etale} (x : (chartTorsor hA hφ e).obj.obj (op K)) :
    quo π (chartVal hA hφ x) = A.obj.map (overHom K).op e := x.2

/-- A section of the torsor, given by a section of `G`. -/
def chartMk {K : ((Scheme.Etale.pullback f).obj V).left.Etale} (x : G.obj (op ((Scheme.Etale.map ((Scheme.Etale.pullback f).obj V).hom).obj K)))
    (hx : quo π x = A.obj.map (overHom K).op e) : (chartTorsor hA hφ e).obj.obj (op K) := ⟨x, hx⟩

lemma map_chartVal {K K' : ((Scheme.Etale.pullback f).obj V).left.Etale} (a : K' ⟶ K) (x : (chartTorsor hA hφ e).obj.obj (op K)) :
    chartVal hA hφ ((chartTorsor hA hφ e).obj.map a.op x) = G.map ((Scheme.Etale.map _).map a).op (chartVal hA hφ x) := rfl

lemma chartVal_smul {K : ((Scheme.Etale.pullback f).obj V).left.Etale} (g : (restrictGroup F ((Scheme.Etale.pullback f).obj V).hom).obj (op K))
    (x : (chartTorsor hA hφ e).obj.obj (op K)) : chartVal hA hφ (g • x) =
      φ.app (op ((Scheme.Etale.map ((Scheme.Etale.pullback f).obj V).hom).obj K)) g * chartVal hA hφ x := rfl

lemma chartVal_injective {K : ((Scheme.Etale.pullback f).obj V).left.Etale} {x y : (chartTorsor hA hφ e).obj.obj (op K)}
    (h : chartVal hA hφ x = chartVal hA hφ y) : x = y := Subtype.ext h

/-- The probe of a map `M ⟶ K` of schemes étale over the inverse images. -/
def probeOf {K : ((Scheme.Etale.pullback f).obj V).left.Etale} {M : ((Scheme.Etale.pullback f').obj N).left.Etale} (j : M.left ⟶ K.left)
    (hj : j ≫ K.hom = M.hom ≫ SectionMap.directImageMap w n hn) : Probe w n hn where
  K := (Scheme.Etale.map ((Scheme.Etale.pullback f).obj V).hom).obj K
  κ := overHom K
  M := (Scheme.Etale.map ((Scheme.Etale.pullback f').obj N).hom).obj M
  μ := overHom M
  j := j
  hc := hj

/-- A chart, as a map of sections. -/
def TorsorChart.sectionMap (θ : TorsorChart w φ π Φ P' n hn e) : SectionMap (SectionMap.directImageMap w n hn) (chartTorsor hA hφ e).obj
    (etaleRestrictTorsor ((Scheme.Etale.pullback f').obj N).hom P').obj where
  app j hj x := θ.Θ (probeOf j hj) (chartVal hA hφ x) (quo_chartVal hA hφ x)
  map_app {K M M'} j hj a j' hj' h x := by
    have h₁ := θ.natural (probeOf j hj) (probeOf j' hj') (𝟙 _) ((Scheme.Etale.map _).map a) (Category.id_comp _)
      (MorphismProperty.Over.Hom.ext (MorphismProperty.Over.w a)) ((Category.comp_id _).trans h.symm) (chartVal hA hφ x) (quo_chartVal hA hφ x)
      ((congrArg (quo π) (map_id_op (chartVal hA hφ x))).trans (quo_chartVal hA hφ x))
    exact h₁.trans (θ.Θ_congr (probeOf j' hj') (map_id_op (chartVal hA hφ x)) _ _)
  app_map {K K' M} j hj b j' hj' h x := by
    have h₁ := θ.natural (probeOf j' hj') (probeOf j hj) ((Scheme.Etale.map _).map b) (𝟙 _) (MorphismProperty.Over.Hom.ext (MorphismProperty.Over.w b))
      (Category.id_comp _) (h.trans (Category.id_comp _).symm) (chartVal hA hφ x) (quo_chartVal hA hφ x)
      (quo_chartVal hA hφ ((chartTorsor hA hφ e).obj.map b.op x))
    refine h₁.symm.trans ?_
    exact (congrArg (fun r ↦ P'.obj.map r (θ.Θ (probeOf j' hj') (chartVal hA hφ x) (quo_chartVal hA hφ x))) op_id).trans
      (Functor.map_id_apply P'.obj _ _)

lemma TorsorChart.isEquivariant_sectionMap (θ : TorsorChart w φ π Φ P' n hn e) :
    SectionMap.IsEquivariant (G := restrictGroup F ((Scheme.Etale.pullback f).obj V).hom) (G' := restrictGroup F' ((Scheme.Etale.pullback f').obj N).hom)
      (P := chartTorsor hA hφ e) (P' := etaleRestrictTorsor ((Scheme.Etale.pullback f').obj N).hom P')
      (Φ.restrict ((Scheme.Etale.pullback f).obj V).hom ((Scheme.Etale.pullback f').obj N).hom (SectionMap.directImageMap w n hn)
        (SectionMap.directImageMap_hom w n hn)) (θ.sectionMap hA hφ) :=
  fun _ _ j hj g x ↦ θ.smul (probeOf j hj) g (chartVal hA hφ x) (quo_chartVal hA hφ x) (quo_chartVal hA hφ (g • x))

/-- A local map between the torsors of two sections of `G/F` is the multiplication on the right by a section of `G`. -/
theorem exists_torsorHomEv_eq_mul {K₀ : ((Scheme.Etale.pullback f).obj V).left.Etale}
    (ι : (Torsor.homSheaf (chartTorsor hA hφ e₁) (chartTorsor hA hφ e₂)).obj.obj (op K₀)) :
    ∃ β : G.obj (op ((Scheme.Etale.map ((Scheme.Etale.pullback f).obj V).hom).obj K₀)),
      ∀ ⦃K : ((Scheme.Etale.pullback f).obj V).left.Etale⦄ (κ : K ⟶ K₀) (x : (chartTorsor hA hφ e₁).obj.obj (op K)),
        chartVal hA hφ (torsorHomEv ((Torsor.homSheaf _ _).obj.map κ.op ι) x) = chartVal hA hφ x * G.map ((Scheme.Etale.map _).map κ).op β := by
  let E := (Scheme.Etale.pullback f).obj V
  let GE : Sheaf E.left.smallEtaleTopology (Type u) := PresheafOfGroups.toSheaf (restrictGroup G E.hom) (isSheaf_restrictGroup hG E.hom)
  let D := Torsor.homSheaf (chartTorsor hA hφ e₁) (chartTorsor hA hφ e₂)
  let I := Σ K : E.left.Etale, (K ⟶ K₀) × (chartTorsor hA hφ e₁).obj.obj (op K)
  let s (i : I) : GE.obj.obj (op i.1) := (chartVal hA hφ i.2.2)⁻¹ * chartVal hA hφ (torsorHomEv (D.obj.map i.2.1.op ι) i.2.2)
  have hmap {K K' : E.left.Etale} (a : K' ⟶ K) (κ : K ⟶ K₀) (x : (chartTorsor hA hφ e₁).obj.obj (op K)) :
      GE.obj.map a.op (s ⟨K, κ, x⟩) = s ⟨K', a ≫ κ, (chartTorsor hA hφ e₁).obj.map a.op x⟩ := by
    change G.map ((Scheme.Etale.map _).map a).op (_ * _) = _
    rw [map_mul, map_inv, ← map_chartVal, ← map_chartVal, Scheme.map_torsorHomEv, ← Functor.map_comp_apply, ← op_comp]
  have hindep {K : E.left.Etale} (κ : K ⟶ K₀) (x y : (chartTorsor hA hφ e₁).obj.obj (op K)) : s ⟨K, κ, x⟩ = s ⟨K, κ, y⟩ := by
    let g := (chartTorsor hA hφ e₁).diff x y
    have hg : g • x = y := (chartTorsor hA hφ e₁).diff_smul x y
    change _ * _ = _ * _
    rw [← hg, Scheme.torsorHomEv_smul, chartVal_smul, chartVal_smul]
    group
  obtain ⟨β, hβ, -⟩ := existsUnique_section_of_cover GE K₀ (fun i : I ↦ i.1) (fun i ↦ i.2.1) (fun v ↦ by
    obtain ⟨K, κ, z, ⟨x⟩, hz⟩ := (Scheme.mem_smallEtaleTopology_iff _ _).1 ((chartTorsor hA hφ e₁).nonemptySieve_mem K₀) v
    exact ⟨⟨K, κ, x⟩, z, hz⟩) s fun ⟨K, κ, x⟩ ⟨K', κ', x'⟩ Z p q hpq ↦ by
      rw [hmap, hmap]
      change s ⟨Z, p ≫ κ, _⟩ = s ⟨Z, q ≫ κ', _⟩
      change p ≫ κ = q ≫ κ' at hpq
      rw [hpq]
      exact hindep _ _ _
  refine ⟨β, fun K κ x ↦ ?_⟩
  have h₁ : G.map ((Scheme.Etale.map _).map κ).op β = (chartVal hA hφ x)⁻¹ * chartVal hA hφ (torsorHomEv (D.obj.map κ.op ι) x) := hβ ⟨K, κ, x⟩
  rw [h₁, mul_inv_cancel_left]

/-- A section `β` of `G` such that the multiplication by `β` on the right sends `e₁` to `e₂` gives a local map between the torsors. -/
theorem exists_torsorHomEv_of_mul {K₀ : ((Scheme.Etale.pullback f).obj V).left.Etale}
    (β : G.obj (op ((Scheme.Etale.map ((Scheme.Etale.pullback f).obj V).hom).obj K₀)))
    (hβ : ∀ ⦃K : ((Scheme.Etale.pullback f).obj V).left.Etale⦄ (κ : K ⟶ K₀) (x : (chartTorsor hA hφ e₁).obj.obj (op K)),
      quo π (chartVal hA hφ x * G.map ((Scheme.Etale.map _).map κ).op β) = A.obj.map (overHom K).op e₂) :
    ∃ ι : (Torsor.homSheaf (chartTorsor hA hφ e₁) (chartTorsor hA hφ e₂)).obj.obj (op K₀),
      ∀ ⦃K : ((Scheme.Etale.pullback f).obj V).left.Etale⦄ (κ : K ⟶ K₀) (x : (chartTorsor hA hφ e₁).obj.obj (op K)),
        chartVal hA hφ (torsorHomEv ((Torsor.homSheaf _ _).obj.map κ.op ι) x) = chartVal hA hφ x * G.map ((Scheme.Etale.map _).map κ).op β := by
  let D := Torsor.homSheaf (chartTorsor hA hφ e₁) (chartTorsor hA hφ e₂)
  let y {K : ((Scheme.Etale.pullback f).obj V).left.Etale} (κ : K ⟶ K₀) (x : (chartTorsor hA hφ e₁).obj.obj (op K)) :
      (chartTorsor hA hφ e₂).obj.obj (op K) := chartMk hA hφ _ (hβ κ x)
  have hy {K : ((Scheme.Etale.pullback f).obj V).left.Etale} (κ : K ⟶ K₀) (x : (chartTorsor hA hφ e₁).obj.obj (op K)) :
      chartVal hA hφ (y κ x) = chartVal hA hφ x * G.map ((Scheme.Etale.map _).map κ).op β := rfl
  have hymap {K K' : ((Scheme.Etale.pullback f).obj V).left.Etale} (a : K' ⟶ K) (κ : K ⟶ K₀) (x : (chartTorsor hA hφ e₁).obj.obj (op K)) :
      (chartTorsor hA hφ e₂).obj.map a.op (y κ x) = y (a ≫ κ) ((chartTorsor hA hφ e₁).obj.map a.op x) := by
    refine chartVal_injective hA hφ ?_
    rw [map_chartVal, hy, hy, map_mul, ← map_chartVal, Functor.map_comp, op_comp, Functor.map_comp_apply]
  have hindep {K : ((Scheme.Etale.pullback f).obj V).left.Etale} (κ : K ⟶ K₀) (x x' : (chartTorsor hA hφ e₁).obj.obj (op K)) :
      torsorHomMk x (y κ x) = torsorHomMk x' (y κ x') := by
    let g := (chartTorsor hA hφ e₁).diff x x'
    have hg : g • x = x' := (chartTorsor hA hφ e₁).diff_smul x x'
    have h₁ : y κ x' = g • y κ x := by
      refine chartVal_injective hA hφ ?_
      rw [hy, ← hg, chartVal_smul, chartVal_smul, hy, mul_assoc]
    rw [h₁, ← hg, Scheme.torsorHomMk_smul]
  let I := Σ K : ((Scheme.Etale.pullback f).obj V).left.Etale, (K ⟶ K₀) × (chartTorsor hA hφ e₁).obj.obj (op K)
  obtain ⟨ι, hι, -⟩ := existsUnique_section_of_cover D K₀ (fun i : I ↦ i.1) (fun i ↦ i.2.1) (fun v ↦ by
    obtain ⟨K, κ, z, ⟨x⟩, hz⟩ := (Scheme.mem_smallEtaleTopology_iff _ _).1 ((chartTorsor hA hφ e₁).nonemptySieve_mem K₀) v
    exact ⟨⟨K, κ, x⟩, z, hz⟩) (fun i ↦ torsorHomMk i.2.2 (y i.2.1 i.2.2)) fun ⟨K, κ, x⟩ ⟨K', κ', x'⟩ Z p q hpq ↦ by
      change p ≫ κ = q ≫ κ' at hpq
      change D.obj.map p.op (torsorHomMk x (y κ x)) = D.obj.map q.op (torsorHomMk x' (y κ' x'))
      rw [Scheme.map_torsorHomMk, Scheme.map_torsorHomMk, hymap, hymap, hpq]
      exact hindep _ _ _
  refine ⟨ι, fun K κ x ↦ ?_⟩
  have h₁ : D.obj.map κ.op ι = torsorHomMk x (y κ x) := hι ⟨K, κ, x⟩
  rw [h₁, Scheme.torsorHomEv_torsorHomMk, hy]

section Iso

lemma injective_map_iso {T : Scheme.{u}} (B : T.Etaleᵒᵖ ⥤ Type u) {K K' : T.Etale} (r : K ≅ K') : Function.Injective (B.map r.hom.op) := fun u v huv ↦ by
  have h₂ := congrArg (B.map r.inv.op) huv
  rwa [← Functor.map_comp_apply, ← Functor.map_comp_apply, ← op_comp, Iso.inv_hom_id, op_id, Functor.map_id_apply, Functor.map_id_apply] at h₂

/-- The inverse image of `V` is cartesian. -/
lemma isPullback_pullback_obj (V : Y.Etale) : IsPullback ((Scheme.Etale.pullback f).obj V).hom (pullback.fst V.hom f) f V.hom :=
  (IsPullback.of_hasPullback V.hom f).flip

variable (f) in
/-- The two ways to write the inverse image of a scheme étale over `V`. -/
def pullbackOver (V₁ : V.left.Etale) : (Scheme.Etale.map ((Scheme.Etale.pullback f).obj V).hom).obj ((Scheme.Etale.pullback (pullback.fst V.hom f)).obj V₁) ≅
    (Scheme.Etale.pullback f).obj ((Scheme.Etale.map V.hom).obj V₁) :=
  haveI : Etale V.hom := V.prop
  Scheme.etalePullbackMapIso (isPullback_pullback_obj V) V₁

lemma pullbackOver_inv_fst (V₁ : V.left.Etale) :
    (pullbackOver f V₁).inv.left ≫ pullback.fst V₁.hom (pullback.fst V.hom f) = pullback.fst (V₁.hom ≫ V.hom) f := by
  have : Etale V.hom := V.prop
  have h₁ := Scheme.etalePullbackMapIso_hom_left_fst (isPullback_pullback_obj (f := f) V) V₁
  have h₂ : (pullbackOver f V₁).inv.left ≫ (pullbackOver f V₁).hom.left = 𝟙 _ := congrArg (fun r ↦ r.left) (pullbackOver f V₁).inv_hom_id
  refine (congrArg ((pullbackOver f V₁).inv.left ≫ ·) h₁).symm.trans ?_
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ pullback.fst (V₁.hom ≫ V.hom) f) h₂).trans ?_)
  exact Category.id_comp _

lemma pullbackOver_inv_snd (V₁ : V.left.Etale) (a : (Scheme.Etale.map V.hom).obj V₁ ⟶ V) (ha : a.left = V₁.hom) :
    (pullbackOver f V₁).inv.left ≫ pullback.snd V₁.hom (pullback.fst V.hom f) = ((Scheme.Etale.pullback f).map a).left := by
  apply pullback.hom_ext
  · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) pullback.condition.symm).trans ?_)
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ V₁.hom) (pullbackOver_inv_fst V₁)).trans ?_)
    exact (congrArg (pullback.fst (V₁.hom ≫ V.hom) f ≫ ·) ha.symm).trans (Scheme.Etale.pullback_map_left_fst f a).symm
  · refine Eq.trans ?_ (Scheme.Etale.pullback_map_left_snd f a).symm
    have h₁ : (pullbackOver f V₁).inv.left ≫ ((Scheme.Etale.map ((Scheme.Etale.pullback f).obj V).hom).obj
      ((Scheme.Etale.pullback (pullback.fst V.hom f)).obj V₁)).hom = pullback.snd (V₁.hom ≫ V.hom) f := MorphismProperty.Over.w (pullbackOver f V₁).inv
    exact (Category.assoc _ _ _).trans h₁

/-- A map to an étale scheme `E`, as a scheme étale over `E`. -/
def asOver {E K : X.Etale} [Etale E.hom] (κ : K ⟶ E) : E.left.Etale :=
  haveI : Etale κ.left := Scheme.etale_etaleHom_left κ
  Scheme.Etale.mk κ.left

/-- The scheme `K` does not change. -/
def asOverIso {E K : X.Etale} [Etale E.hom] (κ : K ⟶ E) : (Scheme.Etale.map E.hom).obj (asOver κ) ≅ K :=
  MorphismProperty.Over.isoMk (Iso.refl _) ((Category.id_comp _).trans (MorphismProperty.Over.w κ).symm)

lemma asOverIso_comp {E K : X.Etale} [Etale E.hom] (κ : K ⟶ E) : (asOverIso κ).hom ≫ κ = overHom (asOver κ) :=
  MorphismProperty.Over.Hom.ext (Category.id_comp _)

/-- The map to the inverse image of a scheme étale over `V`. -/
def asOverMap (V₁ : V.left.Etale) (a : (Scheme.Etale.map V.hom).obj V₁ ⟶ V) (ha : a.left = V₁.hom) {K : X.Etale}
    (κ : K ⟶ (Scheme.Etale.pullback f).obj ((Scheme.Etale.map V.hom).obj V₁)) :
    asOver (κ ≫ (Scheme.Etale.pullback f).map a) ⟶ (Scheme.Etale.pullback (pullback.fst V.hom f)).obj V₁ :=
  MorphismProperty.Over.homMk (κ.left ≫ (pullbackOver f V₁).inv.left) (by
    refine (Category.assoc _ _ _).trans ?_
    exact congrArg (κ.left ≫ ·) (pullbackOver_inv_snd V₁ a ha))

lemma map_asOverMap (V₁ : V.left.Etale) (a : (Scheme.Etale.map V.hom).obj V₁ ⟶ V) (ha : a.left = V₁.hom) {K : X.Etale}
    (κ : K ⟶ (Scheme.Etale.pullback f).obj ((Scheme.Etale.map V.hom).obj V₁)) :
    (Scheme.Etale.map _).map (asOverMap V₁ a ha κ) = (asOverIso (κ ≫ (Scheme.Etale.pullback f).map a)).hom ≫ κ ≫ (pullbackOver f V₁).inv :=
  MorphismProperty.Over.Hom.ext (Category.id_comp _).symm

/-- The map from the trace of a probe, for schemes étale over `N` and `V`. -/
lemma asOverMap_comm {N₁ : N.left.Etale} {V₁ : V.left.Etale} {l : N₁.left ⟶ V₁.left} (hl : l ≫ V₁.hom = N₁.hom ≫ n)
    (a : (Scheme.Etale.map V.hom).obj V₁ ⟶ V) (ha : a.left = V₁.hom) (p : (Scheme.Etale.map N.hom).obj N₁ ⟶ N) (hp : p.left = N₁.hom)
    (hn₁ : l ≫ ((Scheme.Etale.map V.hom).obj V₁).hom = ((Scheme.Etale.map N.hom).obj N₁).hom ≫ k)
    (b : Probe w (N := (Scheme.Etale.map N.hom).obj N₁) (V := (Scheme.Etale.map V.hom).obj V₁) l hn₁)
    (hj : b.j ≫ (asOver (b.κ ≫ (Scheme.Etale.pullback f).map a)).hom = (asOver (b.μ ≫ (Scheme.Etale.pullback f').map p)).hom ≫
        SectionMap.directImageMap w n hn) :
    b.j ≫ (asOverMap V₁ a ha b.κ).left = (asOverMap N₁ p hp b.μ).left ≫ SectionMap.directImageMap (SectionMap.directImageMap_fst w n hn) l hl := by
  have A₁ : (asOverMap V₁ a ha b.κ).left ≫ pullback.fst V₁.hom (pullback.fst V.hom f) = b.κ.left ≫ pullback.fst (V₁.hom ≫ V.hom) f :=
    (Category.assoc _ _ _).trans (congrArg (b.κ.left ≫ ·) (pullbackOver_inv_fst V₁))
  have A₂ : (asOverMap N₁ p hp b.μ).left ≫ pullback.fst N₁.hom (pullback.fst N.hom f') = b.μ.left ≫ pullback.fst (N₁.hom ≫ N.hom) f' :=
    (Category.assoc _ _ _).trans (congrArg (b.μ.left ≫ ·) (pullbackOver_inv_fst N₁))
  have A₃ := SectionMap.directImageMap_fst (W := (Scheme.Etale.map V.hom).obj V₁) (V := (Scheme.Etale.map N.hom).obj N₁) w l hn₁
  have A₄ : SectionMap.directImageMap (SectionMap.directImageMap_fst w n hn) l hl ≫ pullback.fst V₁.hom (pullback.fst V.hom f) =
      pullback.fst N₁.hom (pullback.fst N.hom f') ≫ l := SectionMap.directImageMap_fst (SectionMap.directImageMap_fst w n hn) l hl
  have A₅ : SectionMap.directImageMap (SectionMap.directImageMap_fst w n hn) l hl ≫ pullback.snd V₁.hom (pullback.fst V.hom f) =
      pullback.snd N₁.hom (pullback.fst N.hom f') ≫ SectionMap.directImageMap w n hn :=
    SectionMap.directImageMap_hom (SectionMap.directImageMap_fst w n hn) l hl
  have A₆ : (asOverMap V₁ a ha b.κ).left ≫ pullback.snd V₁.hom (pullback.fst V.hom f) = (asOver (b.κ ≫ (Scheme.Etale.pullback f).map a)).hom :=
    MorphismProperty.Over.w (asOverMap V₁ a ha b.κ)
  have A₇ : (asOverMap N₁ p hp b.μ).left ≫ pullback.snd N₁.hom (pullback.fst N.hom f') = (asOver (b.μ ≫ (Scheme.Etale.pullback f').map p)).hom :=
    MorphismProperty.Over.w (asOverMap N₁ p hp b.μ)
  have A₈ := b.hc
  have B₁ : b.j ≫ (asOverMap V₁ a ha b.κ).left ≫ pullback.fst V₁.hom (pullback.fst V.hom f) =
      (asOverMap N₁ p hp b.μ).left ≫ SectionMap.directImageMap (SectionMap.directImageMap_fst w n hn) l hl ≫ pullback.fst V₁.hom (pullback.fst V.hom f) := by
    refine (congrArg (b.j ≫ ·) A₁).trans ?_
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ pullback.fst (V₁.hom ≫ V.hom) f) A₈).trans ?_)
    refine (Category.assoc _ _ _).trans ((congrArg (b.μ.left ≫ ·) A₃).trans ?_)
    refine Eq.trans ?_ (congrArg ((asOverMap N₁ p hp b.μ).left ≫ ·) A₄).symm
    refine Eq.trans ?_ (Category.assoc _ _ _)
    exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ l) A₂.symm)
  have B₂ : b.j ≫ (asOverMap V₁ a ha b.κ).left ≫ pullback.snd V₁.hom (pullback.fst V.hom f) =
      (asOverMap N₁ p hp b.μ).left ≫ SectionMap.directImageMap (SectionMap.directImageMap_fst w n hn) l hl ≫ pullback.snd V₁.hom (pullback.fst V.hom f) := by
    rw [A₆, A₅, hj, reassoc_of% A₇]
  exact pullback.hom_ext ((Category.assoc _ _ _).trans (B₁.trans (Category.assoc _ _ _).symm))
    ((Category.assoc _ _ _).trans (B₂.trans (Category.assoc _ _ _).symm))

end Iso

lemma map_map_section {E E₁ K : X.Etale} (c : E₁ ⟶ E) (κ : K ⟶ E₁) (z : A.obj.obj (op E)) : A.obj.map κ.op (A.obj.map c.op z) = A.obj.map (κ ≫ c).op z := by
  rw [← Functor.map_comp_apply, ← op_comp]

/-- A section `β₀` which is a local map between the torsors, seen over the inverse image of a scheme étale over `V`. -/
lemma exists_mul_eq_torsorHomEv {V₁ : V.left.Etale} (a : (Scheme.Etale.map V.hom).obj V₁ ⟶ V) (ha : a.left = V₁.hom)
    {ι : (Torsor.homSheaf (chartTorsor hA hφ e₁) (chartTorsor hA hφ e₂)).obj.obj (op ((Scheme.Etale.pullback (pullback.fst V.hom f)).obj V₁))}
    {β₀ : G.obj (op ((Scheme.Etale.map ((Scheme.Etale.pullback f).obj V).hom).obj ((Scheme.Etale.pullback (pullback.fst V.hom f)).obj V₁)))}
    (hβ₀ : ∀ ⦃K : ((Scheme.Etale.pullback f).obj V).left.Etale⦄ (κ : K ⟶ (Scheme.Etale.pullback (pullback.fst V.hom f)).obj V₁)
      (x : (chartTorsor hA hφ e₁).obj.obj (op K)),
        chartVal hA hφ (torsorHomEv ((Torsor.homSheaf _ _).obj.map κ.op ι) x) = chartVal hA hφ x * G.map ((Scheme.Etale.map _).map κ).op β₀)
    {K : X.Etale} (κ : K ⟶ (Scheme.Etale.pullback f).obj ((Scheme.Etale.map V.hom).obj V₁)) (x : G.obj (op K))
    (hx : quo π x = A.obj.map (κ ≫ (Scheme.Etale.pullback f).map a).op e₁) :
    ∃ hx₁ : quo π (G.map (asOverIso (κ ≫ (Scheme.Etale.pullback f).map a)).hom.op x) =
        A.obj.map (overHom (asOver (κ ≫ (Scheme.Etale.pullback f).map a))).op e₁,
      G.map (asOverIso (κ ≫ (Scheme.Etale.pullback f).map a)).hom.op (x * G.map κ.op (G.map (pullbackOver f V₁).inv.op β₀)) =
        chartVal hA hφ (torsorHomEv ((Torsor.homSheaf _ _).obj.map (asOverMap V₁ a ha κ).op ι) (chartMk hA hφ _ hx₁)) ∧
      quo π (x * G.map κ.op (G.map (pullbackOver f V₁).inv.op β₀)) = A.obj.map (κ ≫ (Scheme.Etale.pullback f).map a).op e₂ := by
  have hx₁ : quo π (G.map (asOverIso (κ ≫ (Scheme.Etale.pullback f).map a)).hom.op x) =
      A.obj.map (overHom (asOver (κ ≫ (Scheme.Etale.pullback f).map a))).op e₁ := by
    rw [← map_quo, hx, ← Functor.map_comp_apply, ← op_comp, asOverIso_comp]
  have h₁ : G.map (asOverIso (κ ≫ (Scheme.Etale.pullback f).map a)).hom.op (x * G.map κ.op (G.map (pullbackOver f V₁).inv.op β₀)) =
        chartVal hA hφ (torsorHomEv ((Torsor.homSheaf _ _).obj.map (asOverMap V₁ a ha κ).op ι) (chartMk hA hφ _ hx₁)) := by
    rw [hβ₀, map_asOverMap, map_mul]
    refine congrArg (_ * ·) ?_
    simp only [← Functor.map_comp_apply, ← op_comp]
  refine ⟨hx₁, h₁, injective_map_iso A.obj (asOverIso (κ ≫ (Scheme.Etale.pullback f).map a)) ?_⟩
  refine (map_quo π _ _).trans ((congrArg (quo π) h₁).trans ((quo_chartVal hA hφ _).trans ?_))
  rw [map_map_section, asOverIso_comp]

variable (HΦ : Φ.IsInverseImage) (hΦ : Φ.IsGroupMap) (θ₁ : TorsorChart w φ π Φ P' n hn e₁) (θ₂ : TorsorChart w φ π Φ P' n hn e₂)

include hA hφ in
/-- The multiplication by `β`, if the local map is compatible with the maps to `P'`. -/
lemma TorsorChart.isTransition_of_torsorHomCompat {N₁ : N.left.Etale} {V₁ : V.left.Etale} {l : N₁.left ⟶ V₁.left} (hl : l ≫ V₁.hom = N₁.hom ≫ n)
    (a : (Scheme.Etale.map V.hom).obj V₁ ⟶ V) (ha : a.left = V₁.hom) (p : (Scheme.Etale.map N.hom).obj N₁ ⟶ N) (hp : p.left = N₁.hom)
    (h : l ≫ a.left = p.left ≫ n)
    (hn₁ : l ≫ ((Scheme.Etale.map V.hom).obj V₁).hom = ((Scheme.Etale.map N.hom).obj N₁).hom ≫ k)
    {ι : (Torsor.homSheaf (chartTorsor hA hφ e₁) (chartTorsor hA hφ e₂)).obj.obj (op ((Scheme.Etale.pullback (pullback.fst V.hom f)).obj V₁))}
    (hι : TorsorHomCompat (θ₁.sectionMap hA hφ) (θ₂.sectionMap hA hφ) (SectionMap.directImageMap (SectionMap.directImageMap_fst w n hn) l hl) ι)
    {β₀ : G.obj (op ((Scheme.Etale.map ((Scheme.Etale.pullback f).obj V).hom).obj ((Scheme.Etale.pullback (pullback.fst V.hom f)).obj V₁)))}
    (hβ₀ : ∀ ⦃K : ((Scheme.Etale.pullback f).obj V).left.Etale⦄ (κ : K ⟶ (Scheme.Etale.pullback (pullback.fst V.hom f)).obj V₁)
      (x : (chartTorsor hA hφ e₁).obj.obj (op K)),
        chartVal hA hφ (torsorHomEv ((Torsor.homSheaf _ _).obj.map κ.op ι) x) = chartVal hA hφ x * G.map ((Scheme.Etale.map _).map κ).op β₀) :
    (θ₁.restrict (hn₁ := hn₁) p a h).IsTransition (θ₂.restrict (hn₁ := hn₁) p a h) (G.map (pullbackOver f V₁).inv.op β₀) := by
  refine ⟨fun K κ x hx ↦ ?_, fun b x hx ↦ ?_⟩
  · obtain ⟨-, -, h₂⟩ := exists_mul_eq_torsorHomEv hA hφ a ha hβ₀ κ x (hx.trans (map_map_section _ _ _))
    exact h₂.trans (map_map_section _ _ _).symm
  · have hx' := hx.trans (map_map_section _ _ _)
    obtain ⟨hx₁, e₃, hx₂⟩ := exists_mul_eq_torsorHomEv hA hφ a ha hβ₀ b.κ x hx'
    let r := asOverIso (b.κ ≫ (Scheme.Etale.pullback f).map a)
    let r' := asOverIso (b.μ ≫ (Scheme.Etale.pullback f').map p)
    have hj : b.j ≫ (asOver (b.κ ≫ (Scheme.Etale.pullback f).map a)).hom = (asOver (b.μ ≫ (Scheme.Etale.pullback f').map p)).hom ≫
        SectionMap.directImageMap w n hn := (b.push p a h).hc
    have e₄ := hι (asOverMap V₁ a ha b.κ) (asOverMap N₁ p hp b.μ) b.j hj (asOverMap_comm hl a ha p hp hn₁ b hj) (chartMk hA hφ _ hx₁)
    have h₁ : r.hom ≫ b.κ ≫ (Scheme.Etale.pullback f).map a = overHom _ := asOverIso_comp _
    have h₂ : r'.hom ≫ b.μ ≫ (Scheme.Etale.pullback f').map p = overHom _ := asOverIso_comp _
    have h₃ : b.j ≫ r.hom.left = r'.hom.left ≫ b.j := (Category.comp_id _).trans (Category.id_comp _).symm
    have e₅ := θ₁.natural (b.push p a h) (probeOf (K := asOver (b.κ ≫ (Scheme.Etale.pullback f).map a)) (M := asOver (b.μ ≫ (Scheme.Etale.pullback f').map p)) b.j hj) r.hom r'.hom h₁ h₂ h₃ x hx' hx₁
    have hx₃ : quo π (G.map r.hom.op (x * G.map b.κ.op (G.map (pullbackOver f V₁).inv.op β₀))) = A.obj.map (overHom _).op e₂ :=
      (congrArg (quo π) e₃).trans (quo_chartVal hA hφ _)
    have e₆ := θ₂.natural (b.push p a h) (probeOf (K := asOver (b.κ ≫ (Scheme.Etale.pullback f).map a)) (M := asOver (b.μ ≫ (Scheme.Etale.pullback f').map p)) b.j hj) r.hom r'.hom h₁ h₂ h₃ _ hx₂ hx₃
    refine injective_map_iso P'.obj r' ?_
    refine e₆.trans (Eq.trans ?_ e₅.symm)
    exact (θ₂.Θ_congr (probeOf (K := asOver (b.κ ≫ (Scheme.Etale.pullback f).map a)) (M := asOver (b.μ ≫ (Scheme.Etale.pullback f').map p)) b.j hj) e₃ hx₃ (quo_chartVal hA hφ _)).trans e₄

include HΦ hΦ

/-- Near each point there is a transition between two charts of the same torsor. -/
theorem TorsorChart.exists_isTransition
    [IsIso ((Scheme.etaleBaseChangeMap (SectionMap.directImageMap_fst w n hn)).app (Torsor.homSheaf (chartTorsor hA hφ e₁) (chartTorsor hA hφ e₂)))]
    (y : N.left) : ∃ (N₁ : Y'.Etale) (p : N₁ ⟶ N) (V₁ : Y.Etale) (a : V₁ ⟶ V) (n₁ : N₁.left ⟶ V₁.left)
    (hn₁ : n₁ ≫ V₁.hom = N₁.hom ≫ k) (h : n₁ ≫ a.left = p.left ≫ n) (y₁ : N₁.left) (β : G.obj (op ((Scheme.Etale.pullback f).obj V₁))),
      p.left y₁ = y ∧ (θ₁.restrict (hn₁ := hn₁) p a h).IsTransition (θ₂.restrict (hn₁ := hn₁) p a h) β := by
  have hV : Etale V.hom := V.prop
  have hN : Etale N.hom := N.prop
  obtain ⟨N₁, y₁, V₁, l, hl, ι, hy, hι⟩ := Scheme.exists_torsorHomCompat
    (HΦ.restrict ((Scheme.Etale.pullback f).obj V).hom ((Scheme.Etale.pullback f').obj N).hom _ (SectionMap.directImageMap_hom w n hn))
    (hΦ.restrict ((Scheme.Etale.pullback f).obj V).hom ((Scheme.Etale.pullback f').obj N).hom _ (SectionMap.directImageMap_hom w n hn))
    (θ₁.isEquivariant_sectionMap hA hφ) (θ₂.isEquivariant_sectionMap hA hφ) (SectionMap.directImageMap_fst w n hn) y
  obtain ⟨β₀, hβ₀⟩ := exists_torsorHomEv_eq_mul hA hφ ι
  have hn₁ : l ≫ ((Scheme.Etale.map V.hom).obj V₁).hom = ((Scheme.Etale.map N.hom).obj N₁).hom ≫ k := by
    change l ≫ V₁.hom ≫ V.hom = (N₁.hom ≫ N.hom) ≫ k
    rw [reassoc_of% hl, hn, Category.assoc]
  exact ⟨_, overHom N₁, _, overHom V₁, l, hn₁, hl, y₁, _, hy,
    TorsorChart.isTransition_of_torsorHomCompat hA hφ θ₁ θ₂ hl (overHom V₁) rfl (overHom N₁) rfl hl hn₁ hι hβ₀⟩

omit HΦ hΦ in
include hA hφ in
/-- A transition, as a map of torsors. -/
lemma TorsorChart.IsTransition.exists_torsorHomCompat {θ₁ : TorsorChart w φ π Φ P' n hn e₁} {θ₂ : TorsorChart w φ π Φ P' n hn e₂}
    {β : G.obj (op ((Scheme.Etale.pullback f).obj V))} (hβ : θ₁.IsTransition θ₂ β) (K₀ : ((Scheme.Etale.pullback f).obj V).left.Etale) :
    ∃ ι : (Torsor.homSheaf (chartTorsor hA hφ e₁) (chartTorsor hA hφ e₂)).obj.obj (op K₀),
      (∀ ⦃K : ((Scheme.Etale.pullback f).obj V).left.Etale⦄ (κ : K ⟶ K₀) (x : (chartTorsor hA hφ e₁).obj.obj (op K)),
        chartVal hA hφ (torsorHomEv ((Torsor.homSheaf _ _).obj.map κ.op ι) x) = chartVal hA hφ x * G.map (overHom K).op β) ∧
      ∀ (M₀ : ((Scheme.Etale.pullback f').obj N).left.Etale) (j : M₀.left ⟶ K₀.left),
        TorsorHomCompat (θ₁.sectionMap hA hφ) (θ₂.sectionMap hA hφ) j ι := by
  have hover {K : ((Scheme.Etale.pullback f).obj V).left.Etale} (κ : K ⟶ K₀) :
      G.map ((Scheme.Etale.map _).map κ).op (G.map (overHom K₀).op β) = G.map (overHom K).op β := by
    rw [← Functor.map_comp_apply, ← op_comp]
    exact congrArg (fun r : _ ⟶ (Scheme.Etale.pullback f).obj V ↦ G.map r.op β) (MorphismProperty.Over.Hom.ext (MorphismProperty.Over.w κ))
  obtain ⟨ι, hι⟩ := exists_torsorHomEv_of_mul hA hφ (e₁ := e₁) (e₂ := e₂) (G.map (overHom K₀).op β) fun K κ x ↦ by
    rw [hover]
    exact hβ.choose (overHom K) (chartVal hA hφ x) (quo_chartVal hA hφ x)
  have hι' ⦃K : ((Scheme.Etale.pullback f).obj V).left.Etale⦄ (κ : K ⟶ K₀) (x : (chartTorsor hA hφ e₁).obj.obj (op K)) :
      chartVal hA hφ (torsorHomEv ((Torsor.homSheaf _ _).obj.map κ.op ι) x) = chartVal hA hφ x * G.map (overHom K).op β :=
    (hι κ x).trans (congrArg (_ * ·) (hover κ))
  refine ⟨ι, hι', fun M₀ j K₁ κ M₁ μ j₁ hj₁ _ p ↦ ?_⟩
  exact (θ₂.Θ_congr (probeOf j₁ hj₁) (hι' κ p) (quo_chartVal hA hφ _) _).trans
    (hβ.choose_spec (probeOf j₁ hj₁) (chartVal hA hφ p) (quo_chartVal hA hφ p))

/-- Two transitions between the same charts are equal near each point. -/
theorem TorsorChart.IsTransition.exists_map_eq {θ₁ : TorsorChart w φ π Φ P' n hn e₁} {θ₂ : TorsorChart w φ π Φ P' n hn e₂}
    [IsIso ((Scheme.etaleBaseChangeMap (SectionMap.directImageMap_fst w n hn)).app (Torsor.homSheaf (chartTorsor hA hφ e₁) (chartTorsor hA hφ e₂)))]
    {β β' : G.obj (op ((Scheme.Etale.pullback f).obj V))} (hβ : θ₁.IsTransition θ₂ β) (hβ' : θ₁.IsTransition θ₂ β') (y : N.left) :
    ∃ (V₁ : Y.Etale) (a : V₁ ⟶ V) (v : V₁.left), a.left v = n y ∧
      G.map ((Scheme.Etale.pullback f).map a).op β = G.map ((Scheme.Etale.pullback f).map a).op β' := by
  have hV : Etale V.hom := V.prop
  have hN : Etale N.hom := N.prop
  let V₀ : V.left.Etale := Scheme.Etale.top V.left
  let N₀ : N.left.Etale := Scheme.Etale.top N.left
  let l : N₀.left ⟶ V₀.left := n
  have hl : l ≫ V₀.hom = N₀.hom ≫ n := (Category.comp_id _).trans (Category.id_comp _).symm
  let K₀ := (Scheme.Etale.pullback (pullback.fst V.hom f)).obj V₀
  obtain ⟨ι, hι, hιc⟩ := hβ.exists_torsorHomCompat hA hφ K₀
  obtain ⟨ι', hι', hιc'⟩ := hβ'.exists_torsorHomCompat hA hφ K₀
  obtain ⟨V₁, b, v, hv, e⟩ := Scheme.exists_map_eq_of_torsorHomCompat
    (HΦ.restrict ((Scheme.Etale.pullback f).obj V).hom ((Scheme.Etale.pullback f').obj N).hom _ (SectionMap.directImageMap_hom w n hn))
    (hΦ.restrict ((Scheme.Etale.pullback f).obj V).hom ((Scheme.Etale.pullback f').obj N).hom _ (SectionMap.directImageMap_hom w n hn))
    (θ₁.isEquivariant_sectionMap hA hφ) (θ₂.isEquivariant_sectionMap hA hφ) (SectionMap.directImageMap_fst w n hn) hl (hιc _ _) (hιc' _ _) y
  let K₁ := (Scheme.Etale.pullback (pullback.fst V.hom f)).obj V₁
  -- the two sections are equal over the inverse image of `V₁`
  let GE : Sheaf ((Scheme.Etale.pullback f).obj V).left.smallEtaleTopology (Type u) :=
    PresheafOfGroups.toSheaf (restrictGroup G ((Scheme.Etale.pullback f).obj V).hom) (isSheaf_restrictGroup hG _)
  have h₁ : G.map (overHom K₁).op β = G.map (overHom K₁).op β' := by
    refine section_eq_of_local GE (V := K₁) fun z ↦ ?_
    obtain ⟨K, κ, z₁, ⟨x⟩, hz⟩ := (Scheme.mem_smallEtaleTopology_iff _ _).1 ((chartTorsor hA hφ e₁).nonemptySieve_mem K₁) z
    refine ⟨K, κ, z₁, hz, ?_⟩
    have e₁ := hι (κ ≫ (Scheme.Etale.pullback (pullback.fst V.hom f)).map b) x
    have e₂ := hι' (κ ≫ (Scheme.Etale.pullback (pullback.fst V.hom f)).map b) x
    have e₃ : (Torsor.homSheaf _ _).obj.map (κ ≫ (Scheme.Etale.pullback (pullback.fst V.hom f)).map b).op ι =
        (Torsor.homSheaf _ _).obj.map (κ ≫ (Scheme.Etale.pullback (pullback.fst V.hom f)).map b).op ι' := by
      rw [op_comp, Functor.map_comp_apply, Functor.map_comp_apply, e]
    rw [e₃] at e₁
    have e₄ := mul_left_cancel (e₁.symm.trans e₂)
    have e₅ (γ : G.obj (op ((Scheme.Etale.pullback f).obj V))) : G.map ((Scheme.Etale.map _).map κ).op (G.map (overHom K₁).op γ) =
        G.map (overHom K).op γ := by
      refine (Functor.map_comp_apply G (overHom K₁).op ((Scheme.Etale.map _).map κ).op γ).symm.trans ?_
      exact congrArg (fun r : _ ⟶ (Scheme.Etale.pullback f).obj V ↦ G.map r.op γ) (MorphismProperty.Over.Hom.ext (MorphismProperty.Over.w κ))
    exact (e₅ β).trans (e₄.trans (e₅ β').symm)
  refine ⟨(Scheme.Etale.map V.hom).obj V₁, overHom V₁, v, ?_, ?_⟩
  · have hb : b.left = V₁.hom := (Category.comp_id _).symm.trans (MorphismProperty.Over.w b)
    exact (congr($hb.symm v)).trans hv
  · have e₆ (γ : G.obj (op ((Scheme.Etale.pullback f).obj V))) : G.map ((Scheme.Etale.pullback f).map (overHom V₁)).op γ =
        G.map (pullbackOver f V₁).inv.op (G.map (overHom K₁).op γ) := by
      rw [← Functor.map_comp_apply, ← op_comp]
      refine congrArg (fun r : _ ⟶ (Scheme.Etale.pullback f).obj V ↦ G.map r.op γ) (MorphismProperty.Over.Hom.ext ?_)
      exact (pullbackOver_inv_snd V₁ (overHom V₁) rfl).symm
    rw [e₆, e₆, h₁]

end Lift

end Chart

end SGA.SGA1.ExposeXIII
