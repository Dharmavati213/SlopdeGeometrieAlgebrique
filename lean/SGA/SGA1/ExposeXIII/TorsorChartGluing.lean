/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeXIII.TorsorChartTransition

/-!
# SGA 1, Exposé XIII, 1.8: gluing of charts

* `IsCompatibleFamily`: a family of charts such that, near each point, `1` is a transition between any two of them.
* `exists_section_of_isCompatibleFamily`: such a family gives a section of the inverse image of the sheaf of sets `f_*(G/F)`.
* `exists_torsorChart_of_isCompatibleFamily`: where this section comes from a section of `f_*(G/F)`, the charts glue to one chart.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry Opposite
open AlgebraicGeometry.Scheme (SectionMap section_eq_of_local existsUnique_section_of_cover)

-- See the comment in `SGA.Foundations.Etale.Functoriality`.
set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace SGA.SGA1.ExposeXIII

section Lift

variable {T T' : Scheme.{u}} {m : T' ⟶ T} {U V W : T.Etale} {a : U ⟶ W} {b : V ⟶ W} {N : T'.Etale}
  (κ₁ : N ⟶ (Scheme.Etale.pullback m).obj U) (κ₂ : N ⟶ (Scheme.Etale.pullback m).obj V)
  (h : κ₁ ≫ (Scheme.Etale.pullback m).map a = κ₂ ≫ (Scheme.Etale.pullback m).map b)

/-- A map to the inverse image of a fibre product. -/
def liftFibreOver : N ⟶ (Scheme.Etale.pullback m).obj (Scheme.Etale.fibreProdOver a b) :=
  MorphismProperty.Over.homMk (pullback.lift (pullback.lift (κ₁.left ≫ pullback.fst U.hom m) (κ₂.left ≫ pullback.fst V.hom m) (by
      have h₁ : κ₁.left ≫ ((Scheme.Etale.pullback m).map a).left = κ₂.left ≫ ((Scheme.Etale.pullback m).map b).left := congrArg (fun r ↦ r.left) h
      have h₂ := Scheme.Etale.pullback_map_left_fst m a
      have h₃ := Scheme.Etale.pullback_map_left_fst m b
      rw [Category.assoc, Category.assoc, ← h₂, ← h₃, reassoc_of% h₁])) N.hom (by
    have h₁ : κ₂.left ≫ pullback.snd V.hom m = N.hom := MorphismProperty.Over.w κ₂
    change pullback.lift _ _ _ ≫ pullback.snd a.left b.left ≫ V.hom = _
    rw [pullback.lift_snd_assoc, Category.assoc, pullback.condition, reassoc_of% h₁])) (pullback.lift_snd _ _ _)

lemma liftFibreOver_fst : liftFibreOver κ₁ κ₂ h ≫ (Scheme.Etale.pullback m).map (Scheme.Etale.overFst a b) = κ₁ := by
  refine MorphismProperty.Over.Hom.ext (pullback.hom_ext ?_ ?_)
  · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (Scheme.Etale.pullback_map_left_fst _ _)).trans ?_)
    refine (pullback.lift_fst_assoc _ _ _ _).trans ?_
    exact pullback.lift_fst _ _ _
  · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (Scheme.Etale.pullback_map_left_snd _ _)).trans ?_)
    exact (pullback.lift_snd _ _ _).trans (MorphismProperty.Over.w κ₁).symm

lemma liftFibreOver_snd : liftFibreOver κ₁ κ₂ h ≫ (Scheme.Etale.pullback m).map (Scheme.Etale.overSnd a b) = κ₂ := by
  refine MorphismProperty.Over.Hom.ext (pullback.hom_ext ?_ ?_)
  · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (Scheme.Etale.pullback_map_left_fst _ _)).trans ?_)
    refine (pullback.lift_fst_assoc _ _ _ _).trans ?_
    exact pullback.lift_snd _ _ _
  · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (Scheme.Etale.pullback_map_left_snd _ _)).trans ?_)
    exact (pullback.lift_snd _ _ _).trans (MorphismProperty.Over.w κ₂).symm

/-- A map to the inverse image of a product is determined by its components. -/
lemma pullback_fibreProd_hom_ext {U V : T.Etale} {Z : Scheme.{u}} {z z' : Z ⟶ ((Scheme.Etale.pullback m).obj (Scheme.Etale.fibreProd U V)).left}
    (h₁ : z ≫ ((Scheme.Etale.pullback m).map (Scheme.Etale.fibreFst U V)).left = z' ≫ ((Scheme.Etale.pullback m).map (Scheme.Etale.fibreFst U V)).left)
    (h₂ : z ≫ ((Scheme.Etale.pullback m).map (Scheme.Etale.fibreSnd U V)).left = z' ≫ ((Scheme.Etale.pullback m).map (Scheme.Etale.fibreSnd U V)).left) :
    z = z' := by
  have key {W : T.Etale} (a : Scheme.Etale.fibreProd U V ⟶ W) (h : z ≫ ((Scheme.Etale.pullback m).map a).left = z' ≫ ((Scheme.Etale.pullback m).map a).left) :
      (z ≫ pullback.fst (Scheme.Etale.fibreProd U V).hom m) ≫ a.left = (z' ≫ pullback.fst (Scheme.Etale.fibreProd U V).hom m) ≫ a.left := by
    have h₃ := Scheme.Etale.pullback_map_left_fst m a
    rw [Category.assoc, Category.assoc, ← h₃, reassoc_of% h]
  have h₃ := Scheme.Etale.pullback_map_left_snd m (Scheme.Etale.fibreFst U V)
  refine pullback.hom_ext (pullback.hom_ext (key _ h₁) (key _ h₂)) ?_
  refine (congrArg (z ≫ ·) h₃).symm.trans (Eq.trans ?_ (congrArg (z' ≫ ·) h₃))
  rw [reassoc_of% h₁]

/-- The point of the base under a point of an étale scheme over an inverse image. -/
def etaleBasePt {E : T.Etale} (κ : N ⟶ (Scheme.Etale.pullback m).obj E) (z : N.left) : E.left := pullback.fst E.hom m (κ.left z)

lemma etaleBasePt_comp {E E₁ : T.Etale} (κ : N ⟶ (Scheme.Etale.pullback m).obj E) (a : E ⟶ E₁) (z : N.left) :
    etaleBasePt (κ ≫ (Scheme.Etale.pullback m).map a) z = a.left (etaleBasePt κ z) := by
  have h₁ : (κ ≫ (Scheme.Etale.pullback m).map a).left ≫ pullback.fst E₁.hom m = (κ.left ≫ pullback.fst E.hom m) ≫ a.left :=
    (Category.assoc _ _ _).trans ((congrArg (κ.left ≫ ·) (Scheme.Etale.pullback_map_left_fst m a)).trans (Category.assoc _ _ _).symm)
  have h₂ := congr($h₁ z)
  rw [Scheme.Hom.comp_apply, Scheme.Hom.comp_apply, Scheme.Hom.comp_apply] at h₂
  exact h₂

lemma etaleBasePt_precomp {E : T.Etale} {N₁ : T'.Etale} (t : N₁ ⟶ N) (κ : N ⟶ (Scheme.Etale.pullback m).obj E) (z : N₁.left) :
    etaleBasePt (t ≫ κ) z = etaleBasePt κ (t.left z) :=
  congrArg (pullback.fst E.hom m) (Scheme.Hom.comp_apply t.left κ.left z)

/-- Refine `N` such that the map to the inverse image of `U` lifts to the inverse image of `V`. -/
lemma exists_lift_pullback (κ : N ⟶ (Scheme.Etale.pullback m).obj U) (c : V ⟶ U) (z : N.left) (v : V.left) (hv : c.left v = etaleBasePt κ z) :
    ∃ (N₁ : T'.Etale) (t : N₁ ⟶ N) (κ₁ : N₁ ⟶ (Scheme.Etale.pullback m).obj V) (z₁ : N₁.left),
      t.left z₁ = z ∧ κ₁ ≫ (Scheme.Etale.pullback m).map c = t ≫ κ ∧ etaleBasePt κ₁ z₁ = v := by
  have hk : (κ.left ≫ pullback.fst U.hom m) ≫ U.hom = N.hom ≫ m := by
    have h₁ : κ.left ≫ pullback.snd U.hom m = N.hom := MorphismProperty.Over.w κ
    rw [Category.assoc, pullback.condition, reassoc_of% h₁]
  obtain ⟨N₁, t, k₁, z₁, hk₁, hkc, hz, hv₁⟩ := Scheme.Etale.exists_lift_of_apply_eq (κ.left ≫ pullback.fst U.hom m) hk c z v
    (hv.trans (Scheme.Hom.comp_apply _ _ _).symm)
  refine ⟨N₁, t, Scheme.Etale.toPullback k₁ hk₁, z₁, hz, Scheme.Etale.toPullback_hom_ext ?_, ?_⟩
  · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (Scheme.Etale.pullback_map_left_fst m c)).trans ?_)
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ c.left) (Scheme.Etale.toPullback_left_fst k₁ hk₁)).trans ?_)
    exact hkc.trans (Category.assoc _ _ _).symm
  · exact (Scheme.Hom.comp_apply _ _ _).symm.trans ((congr($(Scheme.Etale.toPullback_left_fst k₁ hk₁) z₁)).trans hv₁)

end Lift

section Family

variable {X X' Y Y' : Scheme.{u}} {f : X ⟶ Y} {f' : X' ⟶ Y'} {m : X' ⟶ X} {k : Y' ⟶ Y} {w : m ≫ f = f' ≫ k}
  {F G : X.Etaleᵒᵖ ⥤ GrpCat.{u}} {φ : F ⟶ G} {hG : Presieve.IsSheaf X.smallEtaleTopology (G ⋙ forget GrpCat)}
  {A : Sheaf X.smallEtaleTopology (Type u)} {π : (Torsor.trivial X.smallEtaleTopology G hG).obj ⟶ A.obj}
  {F' : X'.Etaleᵒᵖ ⥤ GrpCat.{u}} {Φ : SectionMap m (F ⋙ forget GrpCat) (F' ⋙ forget GrpCat)} {P' : Torsor X'.smallEtaleTopology F'}

/-- If `1` is a transition between two charts, the charts have the same section of the quotient. -/
lemma TorsorChart.IsTransition.eq_of_one (hA : Torsor.IsQuotient φ (Torsor.trivial X.smallEtaleTopology G hG) A π) {N : Y'.Etale} {V : Y.Etale}
    {n : N.left ⟶ V.left} {hn : n ≫ V.hom = N.hom ≫ k} {e₁ e₂ : A.obj.obj (op ((Scheme.Etale.pullback f).obj V))}
    {θ₁ : TorsorChart w φ π Φ P' n hn e₁} {θ₂ : TorsorChart w φ π Φ P' n hn e₂} (h : θ₁.IsTransition θ₂ 1) : e₁ = e₂ := by
  refine section_eq_of_local A fun z ↦ ?_
  obtain ⟨K, a, x, z₁, hz, hx⟩ := exists_quo_eq hA e₁ z
  refine ⟨K, a, z₁, hz, ?_⟩
  have h₁ := h.choose a x hx
  rw [map_one, mul_one] at h₁
  exact hx.symm.trans h₁

variable {I : Type u} {N : I → Y'.Etale} {V : I → Y.Etale} {n : ∀ i, (N i).left ⟶ (V i).left} {hn : ∀ i, n i ≫ (V i).hom = (N i).hom ≫ k}
  {e : ∀ i, A.obj.obj (op ((Scheme.Etale.pullback f).obj (V i)))} (θ : ∀ i, TorsorChart w φ π Φ P' (n i) (hn i) (e i))
  {O : Y'.Etale} (c : ∀ i, N i ⟶ O)

/-- A family of charts such that `1` is, near each point, a transition between any two of them. -/
def IsCompatibleFamily : Prop :=
  ∀ (i j : I) (N₀ : Y'.Etale) (p : N₀ ⟶ N i) (q : N₀ ⟶ N j), p ≫ c i = q ≫ c j → ∀ y : N₀.left,
    ∃ (N₁ : Y'.Etale) (r : N₁ ⟶ N₀) (y₁ : N₁.left) (V₁ : Y.Etale) (a : V₁ ⟶ V i) (a' : V₁ ⟶ V j) (n₁ : N₁.left ⟶ V₁.left)
      (hn₁ : n₁ ≫ V₁.hom = N₁.hom ≫ k) (h : n₁ ≫ a.left = (r ≫ p).left ≫ n i) (h' : n₁ ≫ a'.left = (r ≫ q).left ≫ n j),
        r.left y₁ = y ∧ ((θ i).restrict (hn₁ := hn₁) (r ≫ p) a h).IsTransition ((θ j).restrict (hn₁ := hn₁) (r ≫ q) a' h') 1

variable {θ c} (hA : Torsor.IsQuotient φ (Torsor.trivial X.smallEtaleTopology G hG) A π) (hθ : IsCompatibleFamily θ c)
  (hcov : ∀ y : O.left, ∃ (i : I) (z : (N i).left), (c i).left z = y) {E' : Sheaf Y'.smallEtaleTopology (Type u)}
  {Ψ : SectionMap k ((Scheme.Etale.pullback f).op ⋙ A.obj) E'.obj}

include hA hθ hcov in
/-- A compatible family of charts gives a section of the inverse image of `f_*(G/F)`. -/
theorem exists_section_of_isCompatibleFamily : ∃ ε : E'.obj.obj (op O), ∀ i, E'.obj.map (c i).op ε = Ψ.app (n i) (hn i) (e i) := by
  refine (existsUnique_section_of_cover E' O N c hcov (fun i ↦ Ψ.app (n i) (hn i) (e i)) fun i j Z p q hpq ↦ ?_).exists
  refine section_eq_of_local E' fun y ↦ ?_
  obtain ⟨N₁, r, y₁, V₁, a, a', n₁, hn₁, h, h', hy, ht⟩ := hθ i j Z p q hpq y
  refine ⟨N₁, r, y₁, hy, ?_⟩
  rw [← Functor.map_comp_apply, ← Functor.map_comp_apply, ← op_comp, ← op_comp, Ψ.map_app_eq (n i) (hn i) (r ≫ p) a n₁ hn₁ h,
    Ψ.map_app_eq (n j) (hn j) (r ≫ q) a' n₁ hn₁ h']
  exact congrArg (Ψ.app n₁ hn₁) (ht.eq_of_one hA)

section Glue

variable {Ns : Y'.Etale} {Vs : Y.Etale} {ns : Ns.left ⟶ Vs.left} {hns : ns ≫ Vs.hom = Ns.hom ≫ k} (b : Ns ⟶ O)
  (ε : A.obj.obj (op ((Scheme.Etale.pullback f).obj Vs)))

variable (π hn e c) in
/-- A chart of the family near a part of a probe, over which the sections of the quotient are the same. -/
structure LocalDatum (hns : ns ≫ Vs.hom = Ns.hom ≫ k) (b : Ns ⟶ O) (b₀ : Probe w ns hns) (x : G.obj (op b₀.K)) where
  /-- The index of the chart. -/
  i : I
  /-- The probe of the chart. -/
  b₁ : Probe w (n i) (hn i)
  /-- The map to the given probe. -/
  s : b₁.K ⟶ b₀.K
  /-- The map to the given probe. -/
  t : b₁.M ⟶ b₀.M
  hst : b₁.j ≫ s.left = t.left ≫ b₀.j
  hx : quo π (G.map s.op x) = A.obj.map b₁.κ.op (e i)
  hO : b₁.μ ≫ (Scheme.Etale.pullback f').map (c i) = t ≫ b₀.μ ≫ (Scheme.Etale.pullback f').map b

/-- The section of `P'` given by a local datum. -/
def LocalDatum.val (θ : ∀ i, TorsorChart w φ π Φ P' (n i) (hn i) (e i)) {b : Ns ⟶ O} {b₀ : Probe w ns hns} {x : G.obj (op b₀.K)} (d : LocalDatum π hn e c hns b b₀ x) : P'.obj.obj (op d.b₁.M) :=
  (θ d.i).Θ d.b₁ (G.map d.s.op x) d.hx

include hθ in
/-- Two local data give the same section, where they are both defined. -/
lemma LocalDatum.map_val_eq {b : Ns ⟶ O} {b₀ : Probe w ns hns} {x : G.obj (op b₀.K)} (d₁ d₂ : LocalDatum π hn e c hns b b₀ x) {Z : X'.Etale}
    (p : Z ⟶ d₁.b₁.M) (q : Z ⟶ d₂.b₁.M) (hpq : p ≫ d₁.t = q ≫ d₂.t) : P'.obj.map p.op (d₁.val θ) = P'.obj.map q.op (d₂.val θ) := by
  refine section_eq_of_local P'.toSheaf fun z ↦ ?_
  -- the point of the base
  have hO : (p ≫ d₁.b₁.μ) ≫ (Scheme.Etale.pullback f').map (c d₁.i) = (q ≫ d₂.b₁.μ) ≫ (Scheme.Etale.pullback f').map (c d₂.i) := by
    rw [Category.assoc, Category.assoc, d₁.hO, d₂.hO, reassoc_of% hpq]
  let N₀ := Scheme.Etale.fibreProdOver (c d₁.i) (c d₂.i)
  let ν := liftFibreOver (p ≫ d₁.b₁.μ) (q ≫ d₂.b₁.μ) hO
  obtain ⟨N₁, r, y₁, V₁, a, a', n₁, hn₁, h, h', hy, ht⟩ := hθ d₁.i d₂.i N₀ _ _ (Scheme.Etale.over_condition _ _) (etaleBasePt ν z)
  obtain ⟨Z₁, t, ν₁, z₁, hz, hν, -⟩ := exists_lift_pullback ν r z y₁ hy
  refine ⟨Z₁, t, z₁, hz, ?_⟩
  -- the scheme over `X`
  let W := Scheme.Etale.fibreProd (V d₁.i) (V d₂.i)
  let Ka := Scheme.Etale.fibreProdOver d₁.s d₂.s
  let fa := Scheme.Etale.overFst d₁.s d₂.s
  let sa := Scheme.Etale.overSnd d₁.s d₂.s
  let κa : Ka ⟶ (Scheme.Etale.pullback f).obj W := Scheme.Etale.liftFibreProd (fa ≫ d₁.b₁.κ) (sa ≫ d₂.b₁.κ)
  let aa : V₁ ⟶ W := MorphismProperty.Over.homMk (pullback.lift a.left a'.left (by
    rw [MorphismProperty.Over.w a, MorphismProperty.Over.w a'])) (by
      refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ (V d₁.i).hom) (pullback.lift_fst _ _ _)).trans ?_)
      exact MorphismProperty.Over.w a)
  have haa₁ : aa ≫ Scheme.Etale.fibreFst _ _ = a := MorphismProperty.Over.Hom.ext (pullback.lift_fst _ _ _)
  have haa₂ : aa ≫ Scheme.Etale.fibreSnd _ _ = a' := MorphismProperty.Over.Hom.ext (pullback.lift_snd _ _ _)
  let K₁ := Scheme.Etale.fibreProdOver κa ((Scheme.Etale.pullback f).map aa)
  let κ₁ : K₁ ⟶ (Scheme.Etale.pullback f).obj V₁ := Scheme.Etale.overSnd _ _
  let g : K₁ ⟶ Ka := Scheme.Etale.overFst _ _
  have hg : g ≫ κa = κ₁ ≫ (Scheme.Etale.pullback f).map aa := Scheme.Etale.over_condition _ _
  have hg₁ : (g ≫ fa) ≫ d₁.b₁.κ = κ₁ ≫ (Scheme.Etale.pullback f).map a := by
    have h₁ : κa ≫ (Scheme.Etale.pullback f).map (Scheme.Etale.fibreFst _ _) = fa ≫ d₁.b₁.κ := Scheme.Etale.liftFibreProd_fst _ _
    rw [Category.assoc, ← h₁, reassoc_of% hg, ← Functor.map_comp, haa₁]
  have hg₂ : (g ≫ sa) ≫ d₂.b₁.κ = κ₁ ≫ (Scheme.Etale.pullback f).map a' := by
    have h₁ : κa ≫ (Scheme.Etale.pullback f).map (Scheme.Etale.fibreSnd _ _) = sa ≫ d₂.b₁.κ := Scheme.Etale.liftFibreProd_snd _ _
    rw [Category.assoc, ← h₁, reassoc_of% hg, ← Functor.map_comp, haa₂]
  have hfs : fa ≫ d₁.s = sa ≫ d₂.s := Scheme.Etale.over_condition _ _
  have hμ₁ : ν₁ ≫ (Scheme.Etale.pullback f').map (r ≫ Scheme.Etale.overFst (c d₁.i) (c d₂.i)) = (t ≫ p) ≫ d₁.b₁.μ := by
    rw [Functor.map_comp, reassoc_of% hν, liftFibreOver_fst, Category.assoc]
  have hμ₂ : ν₁ ≫ (Scheme.Etale.pullback f').map (r ≫ Scheme.Etale.overSnd (c d₁.i) (c d₂.i)) = (t ≫ q) ≫ d₂.b₁.μ := by
    rw [Functor.map_comp, reassoc_of% hν, liftFibreOver_snd, Category.assoc]
  -- the map from `Z₁`
  have hja : ((t ≫ p).left ≫ d₁.b₁.j) ≫ d₁.s.left = ((t ≫ q).left ≫ d₂.b₁.j) ≫ d₂.s.left := by
    have h₁ : (t ≫ p).left ≫ d₁.t.left = (t ≫ q).left ≫ d₂.t.left := congrArg (fun r ↦ (t ≫ r).left) hpq
    rw [Category.assoc, Category.assoc, d₁.hst, d₂.hst, reassoc_of% h₁]
  let ja : Z₁.left ⟶ Ka.left := Scheme.Etale.overLift _ _ hja
  have hja₁ : ja ≫ fa.left = (t ≫ p).left ≫ d₁.b₁.j := Scheme.Etale.overLift_fst _ _ hja
  have hja₂ : ja ≫ sa.left = (t ≫ q).left ≫ d₂.b₁.j := Scheme.Etale.overLift_snd _ _ hja
  have hjκ : ja ≫ κa.left = (ν₁.left ≫ SectionMap.directImageMap w n₁ hn₁) ≫ ((Scheme.Etale.pullback f).map aa).left := by
    have h₁ : κa.left ≫ ((Scheme.Etale.pullback f).map (Scheme.Etale.fibreFst (V d₁.i) (V d₂.i))).left = fa.left ≫ d₁.b₁.κ.left :=
      congrArg (fun r ↦ r.left) (Scheme.Etale.liftFibreProd_fst (fa ≫ d₁.b₁.κ) (sa ≫ d₂.b₁.κ))
    have h₂ : κa.left ≫ ((Scheme.Etale.pullback f).map (Scheme.Etale.fibreSnd (V d₁.i) (V d₂.i))).left = sa.left ≫ d₂.b₁.κ.left :=
      congrArg (fun r ↦ r.left) (Scheme.Etale.liftFibreProd_snd (fa ≫ d₁.b₁.κ) (sa ≫ d₂.b₁.κ))
    have key {i : I} {d : V₁ ⟶ V i} {v : N₁ ⟶ N i} (hd : n₁ ≫ d.left = v.left ≫ n i) {u : Z₁ ⟶ (Scheme.Etale.pullback f').obj (N i)}
        (hu : ν₁ ≫ (Scheme.Etale.pullback f').map v = u) : (ν₁.left ≫ SectionMap.directImageMap w n₁ hn₁) ≫ ((Scheme.Etale.pullback f).map d).left =
          u.left ≫ SectionMap.directImageMap w (n i) (hn i) := by
      have h₃ : ν₁.left ≫ ((Scheme.Etale.pullback f').map v).left = u.left := congrArg (fun r ↦ r.left) hu
      rw [Category.assoc, directImageMap_comp v d hd, reassoc_of% h₃]
    have hcomp (d : V₁ ⟶ W) {i : I} (v : W ⟶ V i) : ((Scheme.Etale.pullback f).map d).left ≫ ((Scheme.Etale.pullback f).map v).left =
        ((Scheme.Etale.pullback f).map (d ≫ v)).left := congrArg (fun r ↦ r.left) ((Scheme.Etale.pullback f).map_comp d v).symm
    refine pullback_fibreProd_hom_ext ?_ ?_
    · refine (Category.assoc _ _ _).trans ((congrArg (ja ≫ ·) h₁).trans ?_)
      refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ d₁.b₁.κ.left) hja₁).trans ?_)
      refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) d₁.b₁.hc).trans ?_)
      refine Eq.trans ?_ (Category.assoc _ _ _).symm
      refine Eq.trans ?_ (congrArg (_ ≫ ·) (hcomp aa _)).symm
      rw [haa₁]
      refine Eq.trans ?_ (key h hμ₁).symm
      exact (Category.assoc _ _ _).symm
    · refine (Category.assoc _ _ _).trans ((congrArg (ja ≫ ·) h₂).trans ?_)
      refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ d₂.b₁.κ.left) hja₂).trans ?_)
      refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) d₂.b₁.hc).trans ?_)
      refine Eq.trans ?_ (Category.assoc _ _ _).symm
      refine Eq.trans ?_ (congrArg (_ ≫ ·) (hcomp aa _)).symm
      rw [haa₂]
      refine Eq.trans ?_ (key h' hμ₂).symm
      exact (Category.assoc _ _ _).symm
  let j₁ : Z₁.left ⟶ K₁.left := Scheme.Etale.overLift _ _ hjκ
  have hj₁ : j₁ ≫ g.left = ja := Scheme.Etale.overLift_fst _ _ hjκ
  have hj₂ : j₁ ≫ κ₁.left = ν₁.left ≫ SectionMap.directImageMap w n₁ hn₁ := Scheme.Etale.overLift_snd _ _ hjκ
  let B : Probe w n₁ hn₁ := ⟨K₁, κ₁, Z₁, ν₁, j₁, hj₂⟩
  let y := G.map (g ≫ fa).op (G.map d₁.s.op x)
  have hy₁ : quo π y = A.obj.map B.κ.op (A.obj.map ((Scheme.Etale.pullback f).map a).op (e d₁.i)) := by
    rw [← map_quo, d₁.hx, map_map_section, map_map_section, hg₁]
  have e₁ := ht.choose_spec B y hy₁
  -- the two sections are given by the same probe
  have hj₃ : j₁ ≫ (g ≫ fa).left = (t ≫ p).left ≫ d₁.b₁.j := by
    change j₁ ≫ g.left ≫ fa.left = _
    rw [reassoc_of% hj₁, hja₁]
  have hj₄ : j₁ ≫ (g ≫ sa).left = (t ≫ q).left ≫ d₂.b₁.j := by
    change j₁ ≫ g.left ≫ sa.left = _
    rw [reassoc_of% hj₁, hja₂]
  have hy₂ : y = G.map (g ≫ sa).op (G.map d₂.s.op x) := by
    simp only [y]
    rw [← Functor.map_comp_apply, ← Functor.map_comp_apply, ← op_comp, ← op_comp, Category.assoc, hfs, Category.assoc]
  let B₁ : Probe w (n d₁.i) (hn d₁.i) := B.push (r ≫ Scheme.Etale.overFst (c d₁.i) (c d₂.i)) a h
  let B₂ : Probe w (n d₂.i) (hn d₂.i) := B.push (r ≫ Scheme.Etale.overSnd (c d₁.i) (c d₂.i)) a' h'
  have hx₁ : quo π (G.map (g ≫ fa).op (G.map d₁.s.op x)) = A.obj.map B₁.κ.op (e d₁.i) :=
    hy₁.trans (map_map_section _ _ _)
  have hx₂ : quo π (G.map (g ≫ sa).op (G.map d₂.s.op x)) = A.obj.map B₂.κ.op (e d₂.i) := by
    rw [← map_quo, d₂.hx, map_map_section, hg₂]
    rfl
  have e₂ := (θ d₁.i).natural d₁.b₁ B₁ (g ≫ fa) (t ≫ p) hg₁ hμ₁.symm hj₃ _ d₁.hx hx₁
  have e₃ := (θ d₂.i).natural d₂.b₁ B₂ (g ≫ sa) (t ≫ q) hg₂ hμ₂.symm hj₄ _ d₂.hx hx₂
  refine (Functor.map_comp_apply P'.obj p.op t.op _).symm.trans (Eq.trans ?_ (Functor.map_comp_apply P'.obj q.op t.op _))
  refine e₂.trans (Eq.trans ?_ e₃.symm)
  refine e₁.symm.trans ((θ d₂.i).Θ_congr B₂ ?_ _ _)
  rw [map_one, mul_one]
  exact hy₂

variable (HΨ : Ψ.IsInverseImage) {ε₀ : E'.obj.obj (op O)} (hε₀ : ∀ i, E'.obj.map (c i).op ε₀ = Ψ.app (n i) (hn i) (e i)) {b : Ns ⟶ O}
  {ε : A.obj.obj (op ((Scheme.Etale.pullback f).obj Vs))} (hε : E'.obj.map b.op ε₀ = Ψ.app ns hns ε)

include HΨ hε₀ hε hcov in
/-- There is a local datum near each point. -/
lemma exists_localDatum (b₀ : Probe w ns hns) (x : G.obj (op b₀.K)) (hx : quo π x = A.obj.map b₀.κ.op ε) (z : b₀.M.left) :
    ∃ (d : LocalDatum π hn e c hns b b₀ x) (z₁ : d.b₁.M.left), d.t.left z₁ = z := by
  obtain ⟨i, y, hy⟩ := hcov (b.left (etaleBasePt b₀.μ z))
  -- the part of `N i` over `Ns`
  let N₁ := Scheme.Etale.fibreProdOver (c i) b
  let p := Scheme.Etale.overFst (c i) b
  let q := Scheme.Etale.overSnd (c i) b
  have hpq : p ≫ c i = q ≫ b := Scheme.Etale.over_condition _ _
  obtain ⟨y₁, hy₁, hy₁'⟩ := Scheme.Etale.exists_over_point (a := c i) (b := b) y (etaleBasePt b₀.μ z) hy
  -- near the point, the two sections of the quotient are equal
  have h₁ : (p.left ≫ n i) ≫ (V i).hom = N₁.hom ≫ k := Scheme.Etale.comp_hom_eq p (hn i)
  have h₂ : (q.left ≫ ns) ≫ Vs.hom = N₁.hom ≫ k := Scheme.Etale.comp_hom_eq q hns
  let W := Scheme.Etale.fibreProd (V i) Vs
  let l := Scheme.Etale.overProdLift _ h₁ _ h₂
  have hl := Scheme.Etale.overProdLift_hom _ h₁ _ h₂
  have hl₁ : l ≫ (Scheme.Etale.fibreFst (V i) Vs).left = p.left ≫ n i := Scheme.Etale.overProdLift_fst _ h₁ _ h₂
  have hl₂ : l ≫ (Scheme.Etale.fibreSnd (V i) Vs).left = q.left ≫ ns := Scheme.Etale.overProdLift_snd _ h₁ _ h₂
  have h₃ : Ψ.app l hl (((Scheme.Etale.pullback f).op ⋙ A.obj).map (Scheme.Etale.fibreFst (V i) Vs).op (e i)) =
      Ψ.app l hl (((Scheme.Etale.pullback f).op ⋙ A.obj).map (Scheme.Etale.fibreSnd (V i) Vs).op ε) := by
    rw [← Ψ.map_app_eq (n i) (hn i) p _ l hl hl₁, ← Ψ.map_app_eq ns hns q _ l hl hl₂, ← hε₀, ← hε, ← Functor.map_comp_apply,
      ← Functor.map_comp_apply, ← op_comp, ← op_comp, hpq]
  obtain ⟨N₂, r, V₂, v, l₂, y₂, hl₂', hlv, hy₂, h₄⟩ := HΨ.exists_map_eq h₃ y₁
  -- the part of the probe
  obtain ⟨M₁, t, μ₁, z₁, hz, hμ₁, -⟩ := exists_lift_pullback b₀.μ (r ≫ q) z y₂ (by
    change (r.left ≫ q.left) y₂ = _
    rw [Scheme.Hom.comp_apply, hy₂, hy₁'])
  let K₁ := Scheme.Etale.fibreProdOver b₀.κ ((Scheme.Etale.pullback f).map (v ≫ Scheme.Etale.fibreSnd (V i) Vs))
  let s : K₁ ⟶ b₀.K := Scheme.Etale.overFst _ _
  let κ₁ : K₁ ⟶ (Scheme.Etale.pullback f).obj V₂ := Scheme.Etale.overSnd _ _
  have hs : s ≫ b₀.κ = κ₁ ≫ (Scheme.Etale.pullback f).map (v ≫ Scheme.Etale.fibreSnd (V i) Vs) := Scheme.Etale.over_condition _ _
  have hv₁ : l₂ ≫ (v ≫ Scheme.Etale.fibreFst (V i) Vs).left = (r ≫ p).left ≫ n i := by
    change l₂ ≫ v.left ≫ _ = (r.left ≫ p.left) ≫ n i
    rw [reassoc_of% hlv, hl₁, Category.assoc]
  have hv₂ : l₂ ≫ (v ≫ Scheme.Etale.fibreSnd (V i) Vs).left = (r ≫ q).left ≫ ns := by
    change l₂ ≫ v.left ≫ _ = (r.left ≫ q.left) ≫ ns
    rw [reassoc_of% hlv, hl₂, Category.assoc]
  have hj : (t.left ≫ b₀.j) ≫ b₀.κ.left = (μ₁.left ≫ SectionMap.directImageMap w l₂ hl₂') ≫
      ((Scheme.Etale.pullback f).map (v ≫ Scheme.Etale.fibreSnd (V i) Vs)).left := by
    have h₅ : μ₁.left ≫ ((Scheme.Etale.pullback f').map (r ≫ q)).left = t.left ≫ b₀.μ.left := congrArg (fun r ↦ r.left) hμ₁
    rw [Category.assoc, b₀.hc, Category.assoc, directImageMap_comp (hn := hns) (r ≫ q) (v ≫ Scheme.Etale.fibreSnd (V i) Vs) hv₂, reassoc_of% h₅]
  let j₁ : M₁.left ⟶ K₁.left := Scheme.Etale.overLift _ _ hj
  have hj₁ : j₁ ≫ s.left = t.left ≫ b₀.j := Scheme.Etale.overLift_fst _ _ hj
  have hj₂ : j₁ ≫ κ₁.left = μ₁.left ≫ SectionMap.directImageMap w l₂ hl₂' := Scheme.Etale.overLift_snd _ _ hj
  let B : Probe w l₂ hl₂' := ⟨K₁, κ₁, M₁, μ₁, j₁, hj₂⟩
  have h₄' : A.obj.map ((Scheme.Etale.pullback f).map (v ≫ Scheme.Etale.fibreFst (V i) Vs)).op (e i) =
      A.obj.map ((Scheme.Etale.pullback f).map (v ≫ Scheme.Etale.fibreSnd (V i) Vs)).op ε := by
    rw [Functor.map_comp, Functor.map_comp, ← map_map_section, ← map_map_section]
    exact h₄
  refine ⟨⟨i, B.push (r ≫ p) (v ≫ Scheme.Etale.fibreFst (V i) Vs) hv₁, s, t, hj₁, ?_, ?_⟩, z₁, hz⟩
  · change quo π (G.map s.op x) = A.obj.map (κ₁ ≫ (Scheme.Etale.pullback f).map (v ≫ Scheme.Etale.fibreFst (V i) Vs)).op (e i)
    rw [← map_quo, hx, map_map_section, hs, ← map_map_section, ← map_map_section, h₄']
  · change (μ₁ ≫ (Scheme.Etale.pullback f').map (r ≫ p)) ≫ (Scheme.Etale.pullback f').map (c i) = t ≫ b₀.μ ≫ (Scheme.Etale.pullback f').map b
    rw [← Category.assoc t, ← hμ₁, Category.assoc, Category.assoc, ← Functor.map_comp, ← Functor.map_comp, Category.assoc, Category.assoc, hpq]

include hA hθ HΨ hε₀ hε hcov in
/-- The charts of a compatible family give a chart over every part of the base where the section of the inverse image comes from a section. -/
theorem exists_torsorChart_of_isCompatibleFamily : Nonempty (TorsorChart w φ π Φ P' ns hns ε) := by
  have key (b₀ : Probe w ns hns) (x : G.obj (op b₀.K)) (hx : quo π x = A.obj.map b₀.κ.op ε) :
      ∃! p' : P'.obj.obj (op b₀.M), ∀ d : ULift.{u + 1} (LocalDatum π hn e c hns b b₀ x), P'.obj.map d.down.t.op p' = d.down.val θ :=
    existsUnique_section_of_cover P'.toSheaf b₀.M (fun d : ULift.{u + 1} (LocalDatum π hn e c hns b b₀ x) ↦ d.down.b₁.M) (fun d ↦ d.down.t)
      (fun z ↦ by
        obtain ⟨d, z₁, hz⟩ := exists_localDatum hcov HΨ hε₀ hε b₀ x hx z
        exact ⟨⟨d⟩, z₁, hz⟩) (fun d ↦ d.down.val θ) fun d₁ d₂ Z p q hpq ↦ LocalDatum.map_val_eq hθ d₁.down d₂.down p q hpq
  choose Θ hΘ hΘu using key
  refine ⟨⟨Θ, fun b₀ b' s t hs ht hst x hx hx' ↦ ?_, fun b₀ g x hx hx' ↦ ?_⟩⟩
  · refine hΘu b' (G.map s.op x) hx' _ fun d ↦ ?_
    have hG₁ : G.map (d.down.s ≫ s).op x = G.map d.down.s.op (G.map s.op x) := by rw [op_comp, Functor.map_comp_apply]
    let d₂ : LocalDatum π hn e c hns b b₀ x :=
      { i := d.down.i
        b₁ := d.down.b₁
        s := d.down.s ≫ s
        t := d.down.t ≫ t
        hst := by
          change d.down.b₁.j ≫ d.down.s.left ≫ s.left = (d.down.t.left ≫ t.left) ≫ b₀.j
          rw [reassoc_of% d.down.hst, hst, Category.assoc]
        hx := (congrArg (quo π) hG₁).trans d.down.hx
        hO := by rw [d.down.hO, ← ht, Category.assoc, Category.assoc] }
    have h₁ := hΘ b₀ x hx ⟨d₂⟩
    refine Eq.trans ?_ (h₁.trans ((θ d.down.i).Θ_congr d.down.b₁ hG₁ _ _))
    change _ = P'.obj.map (d.down.t ≫ t).op _
    rw [op_comp, Functor.map_comp_apply]
  · refine (hΘu b₀ _ hx' _ fun d ↦ ?_).symm
    have hG₁ : G.map d.down.s.op (φ.app (op b₀.K) g * x) = φ.app (op d.down.b₁.K) (F.map d.down.s.op g) * G.map d.down.s.op x := by
      rw [map_mul, NatTrans.naturality_apply]
    have hx₂ : quo π (G.map d.down.s.op x) = A.obj.map d.down.b₁.κ.op (e d.down.i) := by
      rw [← d.down.hx, hG₁, quo_mul_left hA]
    let d₂ : LocalDatum π hn e c hns b b₀ x := ⟨d.down.i, d.down.b₁, d.down.s, d.down.t, d.down.hst, hx₂, d.down.hO⟩
    have h₁ : P'.obj.map d.down.t.op (Θ b₀ x hx) = (θ d.down.i).Θ d.down.b₁ (G.map d.down.s.op x) hx₂ := hΘ b₀ x hx ⟨d₂⟩
    have h₂ : F'.map d.down.t.op (Φ.gapp b₀.j b₀.hj g) = Φ.gapp d.down.b₁.j d.down.b₁.hj (F.map d.down.s.op g) :=
      Φ.map_app_eq b₀.j b₀.hj d.down.t d.down.s d.down.b₁.j d.down.b₁.hj d.down.hst g
    have hx₃ : quo π (φ.app (op d.down.b₁.K) (F.map d.down.s.op g) * G.map d.down.s.op x) = A.obj.map d.down.b₁.κ.op (e d.down.i) := by
      rw [quo_mul_left hA, hx₂]
    have h₃ : d.down.val θ = Φ.gapp d.down.b₁.j d.down.b₁.hj (F.map d.down.s.op g) • (θ d.down.i).Θ d.down.b₁ (G.map d.down.s.op x) hx₂ :=
      ((θ d.down.i).Θ_congr d.down.b₁ hG₁ _ hx₃).trans ((θ d.down.i).smul d.down.b₁ (F.map d.down.s.op g) (G.map d.down.s.op x) hx₂ hx₃)
    rw [P'.map_smul', h₁, h₂, h₃]

end Glue

end Family

end SGA.SGA1.ExposeXIII
