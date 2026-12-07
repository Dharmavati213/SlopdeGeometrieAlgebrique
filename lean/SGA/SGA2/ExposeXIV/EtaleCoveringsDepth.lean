/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA2.ExposeXIV.LocallyConstantDepth

/-!
# SGA 2, XIV.1.4 (second part) and XIV.1.6 d): étale depth and étale coverings

Let `U` be an open subset of `X`, with complement `Y`. For `W` étale over `X`, let `Φ_W` be the functor which sends an
étale covering of `W` to its restriction to the part `W_U` over `U`.

* `forall_hasEtaleDepth_one_iff_faithful`: `prof_Y(X) ≥ 1` if and only if all the `Φ_W` are faithful;
* `forall_hasEtaleDepth_two_iff_fullyFaithful`: `prof_Y(X) ≥ 2` if and only if all the `Φ_W` are fully faithful;
* `hasHomotopicalDepthThree_iff_isEquivalence`: `prof hop_Y(X) ≥ 3` if and only if all the `Φ_W` are equivalences, for `U`
  retrocompact;
* `isPurePair_of_hasHomotopicalDepthThree` (XIV.1.6 d)): if `prof hop_Y(X) ≥ 3`, the pair `(X, Y)` is pure.

To extend an étale covering of `W_U` of degree `n`, we use the torsor of its numberings by `1, …, n`, as in SGA.
-/

noncomputable section

universe u

open CategoryTheory Limits Opposite AlgebraicGeometry AlgebraicGeometry.Scheme
open SGA.SGA1.ExposeV SGA.SGA1.ExposeXIII

namespace SGA.SGA2.ExposeXIV

-- As in `SGA.Foundations.Etale.Functoriality`.
set_option backward.isDefEq.respectTransparency false

/-! ### Morphisms of étale coverings -/

section Morphisms

variable {T : Scheme.{u}} (V : T.Opens)

/-- An étale covering, as an étale scheme. -/
abbrev coveringEt (E : FEt T) : T.Etale := (Etale.ofFiniteEtale T).obj E

/-- The morphisms between étale coverings over `V`. -/
def openPartHomEquiv (E' E : FEt T) : (openPart V (coveringEt E') ⟶ coveringEt E) ≃
    ((FEt.pullback V.ι).obj E' ⟶ (FEt.pullback V.ι).obj E) where
  toFun s := MorphismProperty.Over.homMk (pullback.lift s.left (pullback.snd E'.hom V.ι) (by
    have hs : s.left ≫ E.hom = (openPart V (coveringEt E')).hom := MorphismProperty.Over.w s
    exact hs)) (pullback.lift_snd _ _ _)
  invFun ψ := MorphismProperty.Over.homMk (ψ.left ≫ pullback.fst E.hom V.ι) (by
    have hψ : ψ.left ≫ pullback.snd E.hom V.ι = pullback.snd E'.hom V.ι := MorphismProperty.Over.w ψ
    rw [Category.assoc]
    refine (congrArg (ψ.left ≫ ·) pullback.condition).trans ?_
    rw [← Category.assoc, hψ]
    rfl)
  left_inv s := MorphismProperty.Over.Hom.ext (pullback.lift_fst _ _ _)
  right_inv ψ := by
    refine MorphismProperty.Over.Hom.ext (pullback.hom_ext (pullback.lift_fst _ _ _) ?_)
    refine (pullback.lift_snd _ _ _).trans ?_
    exact (MorphismProperty.Over.w ψ).symm

/-- The restriction of morphisms of étale coverings to `V`, with the sheaf represented by the target. -/
theorem openPartHomEquiv_restrict (E' E : FEt T) (f : E' ⟶ E) :
    openPartHomEquiv V E' E (openPartι V (coveringEt E') ≫ (Etale.ofFiniteEtale T).map f) =
      (FEt.pullback V.ι).map f := by
  refine MorphismProperty.Over.Hom.ext (pullback.hom_ext ?_ ?_)
  · refine (pullback.lift_fst _ _ _).trans (Eq.symm ?_)
    exact pullback.lift_fst _ _ _
  · refine (pullback.lift_snd _ _ _).trans (Eq.symm ?_)
    exact pullback.lift_snd _ _ _

theorem pullback_map_eq_comp (E' E : FEt T) : (fun f : E' ⟶ E ↦ (FEt.pullback V.ι).map f) =
    openPartHomEquiv V E' E ∘ (((etaleYoneda T).obj (coveringEt E)).obj.map (openPartι V (coveringEt E')).op) ∘
      (Etale.ofFiniteEtaleFullyFaithful T).homEquiv := by
  funext f
  exact (openPartHomEquiv_restrict V E' E f).symm

theorem injective_pullback_map_iff (E' E : FEt T) :
    Function.Injective (fun f : E' ⟶ E ↦ (FEt.pullback V.ι).map f) ↔
      Function.Injective (((etaleYoneda T).obj (coveringEt E)).obj.map (openPartι V (coveringEt E')).op) := by
  rw [pullback_map_eq_comp, (openPartHomEquiv V E' E).injective.of_comp_iff,
    (Etale.ofFiniteEtaleFullyFaithful T).homEquiv.injective_comp]

theorem bijective_pullback_map_iff (E' E : FEt T) :
    Function.Bijective (fun f : E' ⟶ E ↦ (FEt.pullback V.ι).map f) ↔
      Function.Bijective (((etaleYoneda T).obj (coveringEt E)).obj.map (openPartι V (coveringEt E')).op) := by
  rw [pullback_map_eq_comp, Function.Bijective.of_comp_iff' (openPartHomEquiv V E' E).bijective,
    Function.Bijective.of_comp_iff _ (Etale.ofFiniteEtaleFullyFaithful T).homEquiv.bijective]

variable {V}

theorem hasEtaleDepth_coveringEt {n : ℕ} (h : ∀ (K : Type u) [Finite K], HasEtaleDepth V (constSheaf T K) n)
    (E : FEt T) : HasEtaleDepth V ((etaleYoneda T).obj (coveringEt E)) n :=
  hasEtaleDepth_of_isLocallyConstantFiniteSheaf h (isLocallyConstantFiniteSheaf_finiteEtaleSheaf E)

theorem faithful_pullback_of_depth (h : ∀ (K : Type u) [Finite K], HasEtaleDepth V (constSheaf T K) 1) :
    (FEt.pullback V.ι).Faithful :=
  ⟨fun {E' E} f g hfg ↦ (injective_pullback_map_iff V E' E).2
    (((hasEtaleDepth_iff V _ 1).1 (hasEtaleDepth_coveringEt h E) _).1 le_rfl) hfg⟩

theorem full_pullback_of_depth (h : ∀ (K : Type u) [Finite K], HasEtaleDepth V (constSheaf T K) 2) :
    (FEt.pullback V.ι).Full :=
  ⟨fun {E' E} ↦ ((bijective_pullback_map_iff V E' E).2
    (((hasEtaleDepth_iff V _ 2).1 (hasEtaleDepth_coveringEt h E) _).2 le_rfl)).2⟩

/-- The trivial étale covering. -/
abbrev trivialFEt (T : Scheme.{u}) : FEt T := MorphismProperty.Over.mk ⊤ (𝟙 T) ⟨inferInstance, inferInstanceAs (Etale (𝟙 T))⟩

theorem hasSectionDepth_one_of_faithful [(FEt.pullback V.ι).Faithful] {F : Sheaf T.smallEtaleTopology (Type u)}
    (hF : IsLocallyConstantFiniteSheaf F) : HasSectionDepth V F 1 := by
  obtain ⟨E, hE, ⟨e⟩⟩ := exists_etaleYoneda_iso hF
  refine HasSectionDepth.of_iso e ⟨fun _ ↦ ?_, fun h ↦ by lia⟩
  exact (injective_pullback_map_iff V (trivialFEt T) (toFEt E)).1 fun f g hfg ↦ (FEt.pullback V.ι).map_injective hfg

theorem hasSectionDepth_two_of_fullyFaithful [(FEt.pullback V.ι).Full] [(FEt.pullback V.ι).Faithful]
    {F : Sheaf T.smallEtaleTopology (Type u)} (hF : IsLocallyConstantFiniteSheaf F) : HasSectionDepth V F 2 := by
  obtain ⟨E, hE, ⟨e⟩⟩ := exists_etaleYoneda_iso hF
  exact (hasSectionDepth_etaleYoneda V (Functor.FullyFaithful.ofFullyFaithful _) E).of_iso e

end Morphisms

/-! ### Numberings -/

section Frames

variable {X Y : Scheme.{u}}

/-- A scheme étale over a scheme étale over `Y`, seen over `X`, where `g : Y ⟶ X` is étale. -/
theorem exists_etale_lift (g : Y ⟶ X) [Etale g] {M : Y.Etale} {V' : X.Etale} (b : V' ⟶ (Etale.map g).obj M) :
    ∃ (M' : Y.Etale) (b' : M' ⟶ M) (i : (Etale.map g).obj M' ⟶ V') (k : V' ⟶ (Etale.map g).obj M'),
      i ≫ b = (Etale.map g).map b' ∧ k ≫ i = 𝟙 _ ∧ i ≫ k = 𝟙 _ ∧
      ∀ v : V'.left, ∃ m' : M'.left, b'.left m' = b.left v ∧ i.left m' = v := by
  have hbM : b.left ≫ M.hom ≫ g = V'.hom := MorphismProperty.Over.w b
  have hV' : Etale V'.hom := V'.prop
  have hbe : Etale (b.left ≫ M.hom) := by
    have h₃ : Etale ((b.left ≫ M.hom) ≫ g) := by rw [Category.assoc, hbM]; exact hV'
    exact Etale.of_comp _ g
  let M' : Y.Etale := Etale.mk (b.left ≫ M.hom)
  have e : (b.left ≫ M.hom) ≫ g = V'.hom := (Category.assoc _ _ _).trans hbM
  let i : (Etale.map g).obj M' ⟶ V' := MorphismProperty.Over.homMk (𝟙 _) ((Category.id_comp _).trans e.symm)
  let k : V' ⟶ (Etale.map g).obj M' := MorphismProperty.Over.homMk (𝟙 _) ((Category.id_comp _).trans e)
  exact ⟨M', MorphismProperty.Over.homMk b.left rfl, i, k, MorphismProperty.Over.Hom.ext (Category.id_comp _),
    MorphismProperty.Over.Hom.ext (Category.id_comp _), MorphismProperty.Over.Hom.ext (Category.id_comp _),
    fun v ↦ ⟨v, rfl, rfl⟩⟩

variable {F : Sheaf X.smallEtaleTopology (Type u)} {K : Type u}

/-- A numbering of `F` gives a numbering of the restriction of `F`. -/
theorem _root_.AlgebraicGeometry.Scheme.IsFrame.restrict (g : Y ⟶ X) [Etale g] {M : Y.Etale} {s : K → F.obj.obj (op ((Etale.map g).obj M))}
    (h : IsFrame F s) : IsFrame ((etaleRestrict g).obj F) (M := M) s where
  eq_of_map_eq a v i j hij := h.eq_of_map_eq ((Etale.map g).map a) v hij
  exists_local {M₁} a x v := by
    obtain ⟨V', b, i, ⟨v', hv'⟩, hb⟩ := h.exists_local ((Etale.map g).map a) x v
    obtain ⟨M', b', c, -, hc, -, -, hp⟩ := exists_etale_lift g b
    obtain ⟨m', hm', -⟩ := hp v'
    refine ⟨M', b', i, ⟨m', hm'.trans hv'⟩, ?_⟩
    change F.obj.map ((Etale.map g).map b').op x = F.obj.map ((Etale.map g).map (b' ≫ a)).op (s i)
    rw [Functor.map_comp, ← hc, op_comp, Functor.map_comp_apply, hb, ← Functor.map_comp_apply, ← op_comp,
      Category.assoc]

/-- A numbering of the restriction of `F` gives a numbering of `F`. -/
theorem _root_.AlgebraicGeometry.Scheme.IsFrame.of_restrict (g : Y ⟶ X) [Etale g] {M : Y.Etale} {s : K → F.obj.obj (op ((Etale.map g).obj M))}
    (h : IsFrame ((etaleRestrict g).obj F) (M := M) s) : IsFrame F s where
  eq_of_map_eq {V'} a v i j hij := by
    obtain ⟨M', a', c, -, hc, -, -, hp⟩ := exists_etale_lift g a
    obtain ⟨m', -, -⟩ := hp v
    refine h.eq_of_map_eq a' m' ?_
    have h₁ := congrArg (F.obj.map c.op) hij
    rw [← Functor.map_comp_apply, ← Functor.map_comp_apply, ← op_comp, hc] at h₁
    exact h₁
  exists_local {V'} a x v := by
    obtain ⟨M', a', c, k, hc, hk, -, hp⟩ := exists_etale_lift g a
    obtain ⟨m', -, hm'⟩ := hp v
    obtain ⟨M'', b, i, ⟨m'', hm''⟩, hb⟩ := h.exists_local a' (F.obj.map c.op x) m'
    refine ⟨(Etale.map g).obj M'', (Etale.map g).map b ≫ c, i, ⟨m'', ?_⟩, ?_⟩
    · exact (Scheme.Hom.comp_apply b.left c.left m'').trans ((congrArg c.left hm'').trans hm')
    · have h₁ : F.obj.map ((Etale.map g).map b).op (F.obj.map c.op x) = F.obj.map ((Etale.map g).map (b ≫ a')).op (s i) :=
        hb
      rw [op_comp, Functor.map_comp_apply, h₁, Functor.map_comp, ← hc, Category.assoc]

/-- Renumbering. -/
theorem _root_.AlgebraicGeometry.Scheme.IsFrame.reindex {K' : Type u} (e : K' ≃ K) {M : X.Etale} {s : K → F.obj.obj (op M)} (h : IsFrame F s) :
    IsFrame F (s ∘ e) where
  eq_of_map_eq a v i j hij := e.injective (h.eq_of_map_eq a v hij)
  exists_local a x v := by
    obtain ⟨V', b, i, hv, hb⟩ := h.exists_local a x v
    exact ⟨V', b, e.symm i, hv, by rw [hb, Function.comp_apply, e.apply_symm_apply]⟩

/-- Two numberings near the same point have the same number of elements. -/
theorem _root_.AlgebraicGeometry.Scheme.IsFrame.card_eq {K' : Type u} [Finite K] [Finite K'] {M M' : X.Etale} {s : K → F.obj.obj (op M)}
    {s' : K' → F.obj.obj (op M')} (h : IsFrame F s) (h' : IsFrame F s') (m : M.left) (m' : M'.left)
    (hm : M.hom m = M'.hom m') : Nat.card K = Nat.card K' := by
  -- injections in both directions
  have key {K₁ K₂ : Type u} [Finite K₂] {M₁ M₂ : X.Etale} {s₁ : K₁ → F.obj.obj (op M₁)} {s₂ : K₂ → F.obj.obj (op M₂)}
      (h₁ : IsFrame F s₁) (h₂ : IsFrame F s₂) (m₁ : M₁.left) (m₂ : M₂.left) (hm : M₁.hom m₁ = M₂.hom m₂) :
      Nat.card K₁ ≤ Nat.card K₂ := by
    let c : M₁ ⟶ Etale.top X := (Etale.isTerminalTop X).from M₁
    let d : M₂ ⟶ Etale.top X := (Etale.isTerminalTop X).from M₂
    have hc : c.left = M₁.hom := (Category.comp_id _).symm.trans (MorphismProperty.Over.w c)
    have hd : d.left = M₂.hom := (Category.comp_id _).symm.trans (MorphismProperty.Over.w d)
    obtain ⟨Z, p, q, z, -, -, -⟩ := Etale.exists_fibreProd_of_left_eq c d m₁ m₂ (by rw [hc, hd]; exact hm)
    choose V b k hv hb using fun i : K₁ ↦ h₂.exists_local q (F.obj.map p.op (s₁ i)) z
    refine Nat.card_le_card_of_injective k fun i j hij ↦ ?_
    obtain ⟨v, hv₁⟩ := hv i
    obtain ⟨v', hv₂⟩ := hv j
    obtain ⟨Z', p', q', z', hpq, -, -⟩ := Etale.exists_fibreProd_of_left_eq (b i) (b j) v v' (hv₁.trans hv₂.symm)
    refine h₁.eq_of_map_eq ((p' ≫ b i) ≫ p) z' ?_
    have e₁ (l : K₁) : F.obj.map ((p' ≫ b i) ≫ p).op (s₁ l) = F.obj.map (p' ≫ b i).op (F.obj.map p.op (s₁ l)) := by
      rw [op_comp, Functor.map_comp_apply]
    have e₂ : F.obj.map (p' ≫ b i).op (F.obj.map p.op (s₁ i)) = F.obj.map p'.op (F.obj.map (b i ≫ q).op (s₂ (k i))) := by
      rw [op_comp, Functor.map_comp_apply, hb i]
    have e₃ : F.obj.map (p' ≫ b i).op (F.obj.map p.op (s₁ j)) = F.obj.map q'.op (F.obj.map (b j ≫ q).op (s₂ (k j))) := by
      rw [hpq, op_comp, Functor.map_comp_apply, hb j]
    rw [e₁, e₁, e₂, e₃, ← Functor.map_comp_apply, ← Functor.map_comp_apply, ← op_comp, ← op_comp, ← Category.assoc,
      ← Category.assoc, hpq, hij]
  exact le_antisymm (key h h' m m' hm) (key h' h m' m hm.symm)

/-- A locally constant sheaf with finite values has a numbering near each point. -/
theorem exists_frame (hF : IsLocallyConstantFiniteSheaf F) (x : X) :
    ∃ (M : X.Etale) (m : M.left) (K : Type u), M.hom m = x ∧ Finite K ∧ Nonempty ((framePresheaf F K).obj (op M)) := by
  obtain ⟨M, e, he, m, hm, K, hK, ⟨i⟩⟩ := hF x
  obtain ⟨κ⟩ : Nonempty (ConstantValue ((etaleRestrict e).obj F) K) :=
    nonempty_constantValue (i.symm ≪≫ (etalePullbackIsoRestrict e).app F)
  exact ⟨(Etale.map e).obj (Etale.top M), m, K, by
    refine (Scheme.Hom.comp_apply (𝟙 M) e m).trans ?_
    exact hm, hK, ⟨⟨_, IsFrame.of_restrict e (κ.isFrame (Etale.top M))⟩⟩⟩

/-- A section of a numbered sheaf is, near each point, one of the sections of the numbering. -/
theorem _root_.AlgebraicGeometry.Scheme.IsFrame.exists_index {M : X.Etale} {s : K → F.obj.obj (op M)} (h : IsFrame F s) (x : F.obj.obj (op M)) :
    ∃ f : LocallyConstant M.left K, x = selectSection F f.isLocallyConstant s := by
  choose V a k hm ha using fun m : M.left ↦ h.exists_local (𝟙 M) x m
  simp only [Category.comp_id] at ha
  have huniq (m : M.left) (v : (V m).left) : k ((a m).left v) = k m := by
    obtain ⟨v₁, hv₁⟩ := hm ((a m).left v)
    obtain ⟨Z, p, q, z, hpq, -, -⟩ := Etale.exists_fibreProd_of_left_eq (a m) (a ((a m).left v)) v v₁ hv₁.symm
    refine h.eq_of_map_eq (p ≫ a m) z ?_
    have e₁ : F.obj.map (p ≫ a m).op x = F.obj.map (p ≫ a m).op (s (k m)) := by
      rw [op_comp, Functor.map_comp_apply, Functor.map_comp_apply, ha m]
    have e₂ : F.obj.map (p ≫ a m).op x = F.obj.map (p ≫ a m).op (s (k ((a m).left v))) := by
      rw [hpq, op_comp, Functor.map_comp_apply, Functor.map_comp_apply, ha _]
    exact e₂.symm.trans e₁
  have hk : IsLocallyConstant k := by
    rw [IsLocallyConstant.iff_exists_open]
    intro m
    have hae : Etale (a m).left := by
      have hU : Etale M.hom := M.prop
      have hV : Etale (V m).hom := (V m).prop
      have h₁ : Etale ((a m).left ≫ M.hom) := by rw [MorphismProperty.Over.w (a m)]; exact hV
      exact Etale.of_comp (a m).left M.hom
    refine ⟨Set.range (a m).left, (a m).left.isOpenMap.isOpen_range, hm m, ?_⟩
    rintro _ ⟨v, rfl⟩
    exact huniq m v
  refine ⟨⟨k, hk⟩, section_ext_of_local F fun m ↦ ⟨V m, a m, hm m, ?_⟩⟩
  rw [selectSection_map F hk s (a m) (k m) (huniq m)]
  exact ha m

end Frames

/-! ### Extension of étale coverings -/

section Extension

variable {T : Scheme.{u}} {V : T.Opens}

variable (V) in
/-- For `W` étale over `T`, the torsors under constant finite groups on the part `W_V` over `V` are trivial locally on
`W`. -/
def TorsorsLocallyTrivial : Prop :=
  ∀ (W : T.Etale) (C : Type u) [Group C] [Finite C],
    ∀ R : Torsor (W.hom ⁻¹ᵁ V).toScheme.smallEtaleTopology (locConstGroup (W.hom ⁻¹ᵁ V).toScheme C),
      R.IsLocallyTrivialAlong W.left.smallEtaleTopology (Etale.pullback (W.hom ⁻¹ᵁ V).ι)

/-- For `W'` étale over `W`, and `W` étale over `T`: the part of `W'` over `V` maps to the part of `W'` over `W_V`. -/
theorem nonempty_openPart_hom (W : T.Etale) (W' : W.left.Etale) : haveI : Etale W.hom := W.prop
    haveI : Etale (W.hom ∣_ V) := inferInstanceAs (Etale (W.hom ∣_ V))
    Nonempty ((Etale.pullback V.ι).obj ((Etale.map W.hom).obj W') ⟶
      (Etale.map (W.hom ∣_ V)).obj ((Etale.pullback (W.hom ⁻¹ᵁ V).ι).obj W')) := by
  have hW : Etale W.hom := W.prop
  let V₁ : W.left.Opens := W.hom ⁻¹ᵁ V
  let j : V₁.toScheme ⟶ V.toScheme := W.hom ∣_ V
  have hj : j ≫ V.ι = V₁.ι ≫ W.hom := morphismRestrict_ι _ _
  have hfst : Set.range (pullback.fst (W'.hom ≫ W.hom) V.ι ≫ W'.hom) ⊆ Set.range V₁.ι := by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨z, rfl⟩
    change W.hom _ ∈ V
    have h₁ : W.hom ((pullback.fst (W'.hom ≫ W.hom) V.ι ≫ W'.hom) z) = V.ι (pullback.snd (W'.hom ≫ W.hom) V.ι z) := by
      have e₁ : (pullback.fst (W'.hom ≫ W.hom) V.ι ≫ W'.hom) ≫ W.hom = pullback.snd (W'.hom ≫ W.hom) V.ι ≫ V.ι :=
        (Category.assoc _ _ _).trans pullback.condition
      refine (Scheme.Hom.comp_apply (pullback.fst (W'.hom ≫ W.hom) V.ι ≫ W'.hom) W.hom z).symm.trans ?_
      exact (congrArg (fun k : pullback (W'.hom ≫ W.hom) V.ι ⟶ T ↦ k z) e₁).trans (Scheme.Hom.comp_apply _ _ z)
    rw [h₁]
    exact (pullback.snd (W'.hom ≫ W.hom) V.ι z).2
  let l : pullback (W'.hom ≫ W.hom) V.ι ⟶ V₁.toScheme := IsOpenImmersion.lift V₁.ι _ hfst
  have hl : l ≫ V₁.ι = pullback.fst (W'.hom ≫ W.hom) V.ι ≫ W'.hom := IsOpenImmersion.lift_fac _ _ _
  exact ⟨MorphismProperty.Over.homMk (pullback.lift (pullback.fst (W'.hom ≫ W.hom) V.ι) l hl.symm) (by
    change pullback.lift _ l _ ≫ pullback.snd W'.hom V₁.ι ≫ j = pullback.snd (W'.hom ≫ W.hom) V.ι
    rw [pullback.lift_snd_assoc, ← cancel_mono V.ι, Category.assoc, hj, reassoc_of% hl, pullback.condition])⟩

/-- A locally constant sheaf with finite values on `V` has a numbering over `N_V`, for `N` étale over `T`, near each point
of `T`. -/
theorem exists_frame_openPart [QuasiCompact V.ι] (hT : TorsorsLocallyTrivial V)
    (h : ∀ (K : Type u) [Finite K], HasEtaleDepth V (constSheaf T K) 2)
    {F : Sheaf V.toScheme.smallEtaleTopology (Type u)} (hF : IsLocallyConstantFiniteSheaf F) (t : T) :
    ∃ (N : T.Etale) (m : N.left) (K : Type u), N.hom m = t ∧ Finite K ∧
      Nonempty ((framePresheaf F K).obj (op ((Etale.pullback V.ι).obj N))) := by
  -- the number of elements of the fibres
  choose M m K hm hK hs using exists_frame hF
  let d (v : V.toScheme) : ℕ := Nat.card (K v)
  have hd (v : V.toScheme) (M' : V.toScheme.Etale) (m' : M'.left) (K' : Type u) (hK' : Finite K')
      (s' : (framePresheaf F K').obj (op M')) (hm' : M'.hom m' = v) : d v = Nat.card K' := by
    have := hK v
    obtain ⟨s⟩ := hs v
    exact s.2.card_eq s'.2 (m v) m' ((hm v).trans hm'.symm)
  have hdl : IsLocallyConstant d := by
    rw [IsLocallyConstant.iff_exists_open]
    intro v
    have hMe : Etale (M v).hom := (M v).prop
    refine ⟨Set.range (M v).hom, (M v).hom.isOpenMap.isOpen_range, ⟨m v, hm v⟩, ?_⟩
    rintro _ ⟨m', rfl⟩
    obtain ⟨s⟩ := hs v
    exact hd _ (M v) m' (K v) (hK v) s rfl
  -- near `t`, this number is bounded
  obtain ⟨T₀, hT₀, htT₀⟩ : ∃ T₀ : T.Opens, IsAffineOpen T₀ ∧ t ∈ T₀ := by
    obtain ⟨_, ⟨T₀, hT₀, rfl⟩, htT₀, -⟩ := T.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ t) isOpen_univ
    exact ⟨T₀, hT₀, htT₀⟩
  have hcomp : IsCompact (V.ι ⁻¹' (T₀ : Set T)) := (quasiCompact_iff_forall_isAffineOpen.1 ‹QuasiCompact V.ι›) T₀ hT₀
  obtain ⟨B, hB⟩ : ∃ B : ℕ, ∀ v : V.toScheme, V.ι v ∈ T₀ → d v ≤ B := by
    have h₁ : IsCompact (d '' (V.ι ⁻¹' (T₀ : Set T))) := hcomp.image hdl.continuous
    obtain ⟨B, hB⟩ := h₁.finite_of_discrete.bddAbove
    exact ⟨B, fun v hv ↦ hB ⟨v, hv, rfl⟩⟩
  -- it extends to a locally constant function near `t`
  let W₀ : T.Etale := Etale.mk T₀.ι
  have hzT (z : (openPart V W₀).left) : V.ι (pullback.snd T₀.ι V.ι z) ∈ T₀ := by
    have h₁ : T₀.ι (pullback.fst T₀.ι V.ι z) = V.ι (pullback.snd T₀.ι V.ι z) := by
      rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, pullback.condition]
    rw [← h₁]
    exact (pullback.fst T₀.ι V.ι z).2
  let δ : LocallyConstant (openPart V W₀).left (ULift.{u} (Fin (B + 1))) :=
    ⟨fun z ↦ ⟨⟨d (pullback.snd T₀.ι V.ι z), Nat.lt_succ_of_le (hB _ (hzT z))⟩⟩, by
      refine IsLocallyConstant.desc _ (fun x : ULift.{u} (Fin (B + 1)) ↦ (x.down : ℕ)) ?_ fun x y hxy ↦
        ULift.ext _ _ (Fin.ext hxy)
      exact hdl.comp_continuous (pullback.snd T₀.ι V.ι).continuous⟩
  obtain ⟨κ⟩ := nonempty_constantValue_constSheaf T (ULift.{u} (Fin (B + 1)))
  obtain ⟨g, hg⟩ := (((hasEtaleDepth_iff_locallyConstant κ 2).1 (h _) (openPartι V W₀)
    (isOpenPart_openPartι V W₀)).2 le_rfl).2 δ
  let t₀ : T₀.toScheme := ⟨t, htT₀⟩
  let n : ℕ := (g t₀).down
  let O : T₀.toScheme.Opens := ⟨g ⁻¹' {g t₀}, g.isLocallyConstant _⟩
  let W : T.Etale := Etale.mk (O.ι ≫ T₀.ι)
  have hW : Etale W.hom := W.prop
  let V₁ : W.left.Opens := W.hom ⁻¹ᵁ V
  let j : V₁.toScheme ⟶ V.toScheme := W.hom ∣_ V
  have hj : j ≫ V.ι = V₁.ι ≫ W.hom := morphismRestrict_ι _ _
  have hje : Etale j := inferInstanceAs (Etale (W.hom ∣_ V))
  have hdj (x : V₁.toScheme) : d (j x) = n := by
    have hx : T₀.ι (O.ι (V₁.ι x)) = V.ι (j x) := by
      rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply j, hj, Scheme.Hom.comp_apply]
      rfl
    obtain ⟨z, hz₁, hz₂⟩ := Pullback.exists_preimage_pullback (f := T₀.ι) (g := V.ι) (O.ι (V₁.ι x)) (j x) hx
    have h₁ : g (pullback.fst T₀.ι V.ι z) = δ z := congrArg (fun k : LocallyConstant _ _ ↦ k z) hg
    rw [hz₁] at h₁
    have h₂ : g (O.ι (V₁.ι x)) = g t₀ := (V₁.ι x).2
    have h₃ : ((δ z).down : ℕ) = d (j x) := congrArg d hz₂
    rw [← h₃, ← h₁, h₂]
  -- the torsor of numberings
  let F₁ := (etaleRestrict j).obj F
  have hfr : ∀ x : V₁.toScheme, ∃ (Z : V₁.toScheme.Etale) (z : Z.left), Z.hom z = x ∧
      Nonempty ((framePresheaf F₁ (ULift.{u} (Fin n))).obj (op Z)) := by
    intro x
    have hKx := hK (j x)
    obtain ⟨s⟩ := hs (j x)
    obtain ⟨z, hz₁, hz₂⟩ := Pullback.exists_preimage_pullback (f := (M (j x)).hom) (g := j) (m (j x)) x (hm (j x))
    let e : ULift.{u} (Fin n) ≃ K (j x) := Equiv.ulift.trans (Finite.equivFinOfCardEq (hdj x)).symm
    let Z := (Etale.pullback j).obj (M (j x))
    let c : (Etale.map j).obj Z ⟶ M (j x) := (Etale.mapPullbackAdj j).counit.app (M (j x))
    exact ⟨Z, z, hz₂, ⟨⟨_, IsFrame.restrict j ((s.2.reindex e).map c)⟩⟩⟩
  let R := frameTorsor F₁ (ULift.{u} (Fin n)) hfr
  let tW : W.left := ⟨t₀, rfl⟩
  have htW : W.hom tW = t := by
    refine (Scheme.Hom.comp_apply O.ι T₀.ι tW).trans ?_
    rfl
  obtain ⟨W', a, w', ⟨r⟩, hw'⟩ := (mem_smallEtaleTopology_iff _ _).1
    (hT W (Equiv.Perm (ULift.{u} (Fin n))) R (Etale.top W.left)) tW
  have hW'h : W'.hom w' = tW := by
    have h₁ : a.left = W'.hom := (Category.comp_id _).symm.trans (MorphismProperty.Over.w a)
    rw [← h₁]
    exact hw'
  -- a numbering over `N_V`
  obtain ⟨c⟩ := nonempty_openPart_hom (V := V) W W'
  refine ⟨(Etale.map W.hom).obj W', w', ULift.{u} (Fin n), ?_, inferInstance,
    ⟨⟨_, (IsFrame.of_restrict j (M := (Etale.pullback V₁.ι).obj W') r.2).map c⟩⟩⟩
  exact (Scheme.Hom.comp_apply W'.hom W.hom w').trans ((congrArg W.hom hW'h).trans htW)

/-- A locally constant sheaf with finite values on `V` has a locally constant direct image on `T`. -/
theorem isLocallyConstantFiniteSheaf_pushforward_of_frames
    (h : ∀ (K : Type u) [Finite K], HasEtaleDepth V (constSheaf T K) 2)
    {F : Sheaf V.toScheme.smallEtaleTopology (Type u)}
    (hfr : ∀ t : T, ∃ (N : T.Etale) (m : N.left) (K : Type u), N.hom m = t ∧ Finite K ∧
      Nonempty ((framePresheaf F K).obj (op ((Etale.pullback V.ι).obj N)))) :
    IsLocallyConstantFiniteSheaf ((etalePushforward V.ι).obj F) := by
  have hdense : Dense (V : Set T) :=
    (hasEtaleDepth_one_constantSheaf_iff (E := ULift.{u} Bool)).1 ((h _).mono V _ one_le_two)
  refine isLocallyConstantFiniteSheaf_of_frames fun t ↦ ?_
  obtain ⟨N, m, K, hm, hK, ⟨s⟩⟩ := hfr t
  refine ⟨N, m, K, hm, hK, ⟨⟨s.1, ?_⟩⟩⟩
  constructor
  · intro M a u i j hij
    -- `M_V` is not empty
    have hM : Etale M.hom := M.prop
    obtain ⟨_, ⟨u', rfl⟩, hu'⟩ : ((Set.range M.hom) ∩ (V : Set T)).Nonempty :=
      hdense.inter_open_nonempty _ M.hom.isOpenMap.isOpen_range ⟨_, u, rfl⟩
    obtain ⟨z, -, -⟩ := Pullback.exists_preimage_pullback (f := M.hom) (g := V.ι) u' ⟨_, hu'⟩ rfl
    exact s.2.eq_of_map_eq ((Etale.pullback V.ι).map a) z hij
  · intro M a x u
    obtain ⟨f, hf⟩ := (s.2.map ((Etale.pullback V.ι).map a)).exists_index x
    obtain ⟨κ⟩ := nonempty_constantValue_constSheaf T K
    let f' : LocallyConstant (openPart V M).left K := f
    obtain ⟨g, hg⟩ := (((hasEtaleDepth_iff_locallyConstant κ 2).1 (h _) (openPartι V M)
      (isOpenPart_openPartι V M)).2 le_rfl).2 f'
    obtain ⟨M', b, hu, hb⟩ := exists_etale_of_isLocallyConstant g.isLocallyConstant u
    refine ⟨M', b, g u, hu, ?_⟩
    have h₁ : F.obj.map ((Etale.pullback V.ι).map b).op (selectSection F f.isLocallyConstant
        fun i ↦ F.obj.map ((Etale.pullback V.ι).map a).op (s.1 i)) =
        F.obj.map ((Etale.pullback V.ι).map b).op (F.obj.map ((Etale.pullback V.ι).map a).op (s.1 (g u))) := by
      refine selectSection_map F f.isLocallyConstant _ _ (g u) fun z ↦ ?_
      have h₂ : g (pullback.fst M.hom V.ι (((Etale.pullback V.ι).map b).left z)) = f (((Etale.pullback V.ι).map b).left z) :=
        congrArg (fun k : LocallyConstant (openPart V M).left K ↦ k (((Etale.pullback V.ι).map b).left z)) hg
      have h₃ : ((Etale.pullback V.ι).map b).left ≫ pullback.fst M.hom V.ι = pullback.fst M'.hom V.ι ≫ b.left :=
        pullback.lift_fst _ _ _
      refine h₂.symm.trans ?_
      have h₄ : pullback.fst M.hom V.ι (((Etale.pullback V.ι).map b).left z) = b.left (pullback.fst M'.hom V.ι z) := by
        refine (Scheme.Hom.comp_apply ((Etale.pullback V.ι).map b).left (pullback.fst M.hom V.ι) z).symm.trans ?_
        exact (congrArg (fun k : pullback M'.hom V.ι ⟶ M.left ↦ k z) h₃).trans (Scheme.Hom.comp_apply _ _ z)
      exact (congrArg g h₄).trans (hb _)
    change F.obj.map ((Etale.pullback V.ι).map b).op x = F.obj.map ((Etale.pullback V.ι).map (b ≫ a)).op (s.1 (g u))
    rw [Functor.map_comp, op_comp, Functor.map_comp_apply, ← h₁, ← hf]

/-- For an open immersion, `M → (M ×_T V)` is an isomorphism, for `M` étale over `V`. -/
theorem isIso_mapPullbackAdj_unit (M : V.toScheme.Etale) : IsIso ((Etale.mapPullbackAdj V.ι).unit.app M) := by
  let r : (Etale.pullback V.ι).obj ((Etale.map V.ι).obj M) ⟶ M :=
    MorphismProperty.Over.homMk (pullback.fst (M.hom ≫ V.ι) V.ι) (by
      change pullback.fst (M.hom ≫ V.ι) V.ι ≫ M.hom = pullback.snd (M.hom ≫ V.ι) V.ι
      rw [← cancel_mono V.ι, Category.assoc, pullback.condition])
  have h₁ : ((Etale.mapPullbackAdj V.ι).unit.app M).left ≫ pullback.fst (M.hom ≫ V.ι) V.ι = 𝟙 _ :=
    Etale.mapPullbackAdj_unit_app_left_fst V.ι M
  have h₂ : ((Etale.mapPullbackAdj V.ι).unit.app M).left ≫ pullback.snd (M.hom ≫ V.ι) V.ι = M.hom :=
    Etale.mapPullbackAdj_unit_app_left_snd V.ι M
  refine ⟨r, MorphismProperty.Over.Hom.ext h₁, MorphismProperty.Over.Hom.ext (pullback.hom_ext ?_ ?_)⟩
  · refine (Category.assoc _ _ _).trans ?_
    refine (congrArg (pullback.fst (M.hom ≫ V.ι) V.ι ≫ ·) h₁).trans ?_
    exact (Category.comp_id _).trans (Category.id_comp _).symm
  · refine (Category.assoc _ _ _).trans ?_
    refine (congrArg (pullback.fst (M.hom ≫ V.ι) V.ι ≫ ·) h₂).trans ?_
    refine Eq.trans ?_ (Category.id_comp _).symm
    rw [← cancel_mono V.ι, Category.assoc, pullback.condition]
    rfl

/-- For an open immersion `i`, `F → i_* F → i^* i_* F` is an isomorphism. -/
def restrictPushforwardIso (F : Sheaf V.toScheme.smallEtaleTopology (Type u)) :
    (etaleRestrict V.ι).obj ((etalePushforward V.ι).obj F) ≅ F :=
  (fullyFaithfulSheafToPresheaf _ _).preimageIso (NatIso.ofComponents
    (fun M ↦ F.obj.mapIso ((@asIso _ _ _ _ _ (isIso_mapPullbackAdj_unit M.unop)).op))
    (fun {M M'} b ↦ by
      change F.obj.map ((Etale.pullback V.ι).map ((Etale.map V.ι).map b.unop)).op ≫ F.obj.map _ =
        F.obj.map _ ≫ F.obj.map b
      rw [← F.obj.map_comp, ← F.obj.map_comp]
      exact congrArg (fun k : M'.unop ⟶ _ ↦ F.obj.map k.op) ((Etale.mapPullbackAdj V.ι).unit.naturality b.unop).symm))

/-- An étale covering of `V` extends to `T`, if it has a numbering over `N_V`, for `N` étale over `T`, near each point of
`T`. -/
theorem mem_essImage_of_frames (h : ∀ (K : Type u) [Finite K], HasEtaleDepth V (constSheaf T K) 2) (E : FEt V.toScheme)
    (hfr : ∀ t : T, ∃ (N : T.Etale) (m : N.left) (K : Type u), N.hom m = t ∧ Finite K ∧
      Nonempty ((framePresheaf ((finiteEtaleSheaf V.toScheme).obj E) K).obj (op ((Etale.pullback V.ι).obj N)))) :
    (FEt.pullback V.ι).essImage E := by
  let F := (finiteEtaleSheaf V.toScheme).obj E
  obtain ⟨E', hE', ⟨e⟩⟩ := exists_etaleYoneda_iso (isLocallyConstantFiniteSheaf_pushforward_of_frames h hfr)
  let i : (finiteEtaleSheaf V.toScheme).obj ((FEt.pullback V.ι).obj (toFEt E')) ≅ F :=
    (etalePullbackYonedaIso V.ι E').symm ≪≫ (etalePullback V.ι).mapIso e ≪≫
      (etalePullbackIsoRestrict V.ι).app _ ≪≫ restrictPushforwardIso F
  exact ⟨toFEt E', ⟨(finiteEtaleSheafFullyFaithful V.toScheme).preimageIso i⟩⟩

/-- Étale coverings of `V` extend to `T`. -/
theorem essSurj_pullback_of_depth [QuasiCompact V.ι] (hT : TorsorsLocallyTrivial V)
    (h : ∀ (K : Type u) [Finite K], HasEtaleDepth V (constSheaf T K) 2) : (FEt.pullback V.ι).EssSurj where
  mem_essImage E := mem_essImage_of_frames h E fun t ↦
    exists_frame_openPart hT h (isLocallyConstantFiniteSheaf_finiteEtaleSheaf E) t

end Extension

/-! ### XIV.1.4 and XIV.1.6 d) -/

section Theorems

variable {X : Scheme.{u}} (U : X.Opens)

/-- The functor `Φ_W` of XIV.1.4: the restriction of the étale coverings of `W` to the part `W_U` over `U`. -/
abbrev coveringRestrict (W : X.Etale) : FEt W.left ⥤ FEt (W.hom ⁻¹ᵁ U).toScheme := FEt.pullback (W.hom ⁻¹ᵁ U).ι

/-- **XIV.1.4, second part, `n = 1`**: the constant sheaves with finite values have étale `Y`-depth `≥ 1` if and only if,
for every `W` étale over `X`, the restriction of étale coverings from `W` to `W_U` is faithful. (By XIV.1.6 b), it is enough
to take one constant sheaf with at least two values.) -/
theorem forall_hasEtaleDepth_one_iff_faithful :
    (∀ (K : Type u) [Finite K], HasEtaleDepth U (constSheaf X K) 1) ↔ ∀ W : X.Etale, (coveringRestrict U W).Faithful := by
  refine ⟨fun h W ↦ ?_, fun h K _ ↦ (hasEtaleDepth_iff_hasSectionDepth U _ 1).2 fun W ↦ ?_⟩
  · have : Etale W.hom := W.prop
    exact faithful_pullback_of_depth fun K _ ↦ hasEtaleDepth_constSheaf_etale (h K) W.hom
  · have : Etale W.hom := W.prop
    have := h W
    exact hasSectionDepth_one_of_faithful (((isLocallyConstantFiniteSheaf_constantSheaf X K).etalePullback W.hom).of_iso
      ((etalePullbackIsoRestrict W.hom).app _))

/-- **XIV.1.4, second part, `n = 2`**: the constant sheaves with finite values have étale `Y`-depth `≥ 2` if and only if,
for every `W` étale over `X`, the restriction of étale coverings from `W` to `W_U` is fully faithful. -/
theorem forall_hasEtaleDepth_two_iff_fullyFaithful :
    (∀ (K : Type u) [Finite K], HasEtaleDepth U (constSheaf X K) 2) ↔
      ∀ W : X.Etale, (coveringRestrict U W).Full ∧ (coveringRestrict U W).Faithful := by
  refine ⟨fun h W ↦ ?_, fun h K _ ↦ (hasEtaleDepth_iff_hasSectionDepth U _ 2).2 fun W ↦ ?_⟩
  · have : Etale W.hom := W.prop
    have h₁ (K : Type u) [Finite K] : HasEtaleDepth (W.hom ⁻¹ᵁ U) (constSheaf W.left K) 2 :=
      hasEtaleDepth_constSheaf_etale (h K) W.hom
    exact ⟨full_pullback_of_depth h₁, faithful_pullback_of_depth fun K _ ↦ (h₁ K).mono _ _ one_le_two⟩
  · have : Etale W.hom := W.prop
    have := (h W).1
    have := (h W).2
    exact hasSectionDepth_two_of_fullyFaithful (((isLocallyConstantFiniteSheaf_constantSheaf X K).etalePullback
      W.hom).of_iso ((etalePullbackIsoRestrict W.hom).app _))

variable {U}

/-- If `prof hop_Y(X) ≥ 3`, the constant sheaves with finite values have étale `Y`-depth `≥ 2`. -/
theorem HasHomotopicalDepthThree.hasEtaleDepth_two (h : HasHomotopicalDepthThree U {p | p.Prime}) (K : Type u)
    [Finite K] : HasEtaleDepth U (constSheaf X K) 2 := by
  classical
  -- a finite group with at least two elements, which contains `K` as a set
  let C : Type u := Equiv.Perm (ULift.{u} (Fin 2) ⊕ K)
  have hC : IsLGroup {p | p.Prime} C := ⟨inferInstance, fun p hp _ ↦ hp⟩
  let G := locConstGroup X C
  have hG := isSheaf_locConstGroup X C
  have h₁ := h C hC G hG ⟨locConstConstantGroup X C⟩
  let A := PresheafOfGroups.toSheaf G hG
  let γ := locConstConstantGroup X C
  let κ : ConstantValue A C :=
    { γ := fun W c ↦ γ.γ W c
      map_γ := fun a c ↦ γ.map_γ a c
      exists_local := fun W x w ↦ γ.exists_local W x w
      γ_injective := fun W w ↦ γ.γ_injective W w }
  have hA : HasEtaleDepth U A 2 := h₁.1.mono U _ (by lia)
  obtain ⟨κ'⟩ := nonempty_constantValue_constSheaf X C
  have hC2 : HasEtaleDepth U (constSheaf X C) 2 := (hasEtaleDepth_iff_of_constantValue κ κ' 2).1 hA
  have : Nontrivial C := by
    refine ⟨⟨1, Equiv.swap (Sum.inl ⟨0⟩) (Sum.inl ⟨1⟩), fun e ↦ ?_⟩⟩
    have e₁ : (Sum.inl ⟨0⟩ : ULift.{u} (Fin 2) ⊕ K) = Sum.inl ⟨1⟩ :=
      (congrArg (fun σ : C ↦ σ (Sum.inl ⟨0⟩)) e).trans (Equiv.swap_apply_left _ _)
    have e₂ : (0 : Fin 2) = 1 := congrArg ULift.down (Sum.inl_injective e₁)
    exact absurd e₂ (by decide)
  have hd : Dense (U : Set X) := (hasEtaleDepth_one_constantSheaf_iff (E := C)).1 (hC2.mono U _ one_le_two)
  let ι : K → C := fun k ↦ Equiv.swap (Sum.inl ⟨0⟩) (Sum.inr k)
  have hι : Function.Injective ι := by
    intro k k' hk
    have e₁ : (Sum.inr k : ULift.{u} (Fin 2) ⊕ K) = Sum.inr k' :=
      (Equiv.swap_apply_left _ _).symm.trans
        ((congrArg (fun σ : C ↦ σ (Sum.inl ⟨0⟩)) hk).trans (Equiv.swap_apply_left _ _))
    exact Sum.inr_injective e₁
  exact hasEtaleDepth_constantSheaf_of_injective hι hd hC2

/-- If `prof hop_Y(X) ≥ 3`, torsors under constant finite groups are locally trivial, over every étale scheme. -/
theorem HasHomotopicalDepthThree.torsorsLocallyTrivial (h : HasHomotopicalDepthThree U {p | p.Prime}) (W₀ : X.Etale) :
    TorsorsLocallyTrivial (W₀.hom ⁻¹ᵁ U) := by
  intro W C _ _ R
  have hW₀ : Etale W₀.hom := W₀.prop
  have h₁ := (hasEtaleDepthGroup_iff_locallyTrivial U (locConstGroup X C) (isSheaf_locConstGroup X C) 3).1
    (h C ⟨inferInstance, fun p hp _ ↦ hp⟩ _ _ ⟨locConstConstantGroup X C⟩)
  exact h₁.2 le_rfl ((Etale.map W₀.hom).obj W) R

variable (U)

/-- **XIV.1.4, second part, `n = 3`**: `prof hop_Y(X) ≥ 3` if and only if, for every `W` étale over `X`, the restriction of
étale coverings from `W` to `W_U` is an equivalence.

Compared with SGA: `U` is retrocompact (used only in the direction "only if"). -/
theorem hasHomotopicalDepthThree_iff_isEquivalence [QuasiCompact U.ι] :
    HasHomotopicalDepthThree U {p | p.Prime} ↔ ∀ W : X.Etale, (coveringRestrict U W).IsEquivalence := by
  constructor
  · intro h W
    have : Etale W.hom := W.prop
    have hqc : QuasiCompact (W.hom ⁻¹ᵁ U).ι :=
      MorphismProperty.of_isPullback (isPullback_morphismRestrict W.hom U) ‹QuasiCompact U.ι›
    have h₁ (K : Type u) [Finite K] : HasEtaleDepth (W.hom ⁻¹ᵁ U) (constSheaf W.left K) 2 :=
      hasEtaleDepth_constSheaf_etale (h.hasEtaleDepth_two K) W.hom
    have e₁ : (coveringRestrict U W).Full := full_pullback_of_depth h₁
    have e₂ : (coveringRestrict U W).Faithful := faithful_pullback_of_depth fun K _ ↦ (h₁ K).mono _ _ one_le_two
    have e₃ : (coveringRestrict U W).EssSurj := essSurj_pullback_of_depth (h.torsorsLocallyTrivial W) h₁
    exact { }
  · rintro h C _ ⟨hC, -⟩ G hG ⟨γ⟩
    have h₂ := (forall_hasEtaleDepth_two_iff_fullyFaithful U).2 fun W ↦ ⟨(h W).full, (h W).faithful⟩
    have hdense : Dense (U : Set X) :=
      (hasEtaleDepth_one_constantSheaf_iff (E := ULift.{u} Bool)).1 ((h₂ _).mono U _ one_le_two)
    have hfin := γ.isLocallyConstantFiniteSheaf hG
    have h₃ : HasEtaleDepth U (PresheafOfGroups.toSheaf G hG) 2 := hasEtaleDepth_of_isLocallyConstantFiniteSheaf h₂ hfin
    refine (hasEtaleDepthGroup_iff_locallyTrivial U G hG 3).2 ⟨fun W W' i hi ↦ ?_, fun _ W ↦ ?_⟩
    · exact ⟨fun _ ↦ (h₃ i hi).1 one_le_two, fun _ ↦ (h₃ i hi).2 le_rfl⟩
    · have hW : Etale W.hom := W.prop
      intro _ R M
      have := h W
      -- the torsor is represented by an étale covering of `W_U`, which extends to `W`
      let V : W.left.Opens := W.hom ⁻¹ᵁ U
      have hG₁ := isSheaf_restrictGroup hG W.hom
      have hfin₁ : IsLocallyConstantFiniteSheaf (⟨restrictGroup (restrictGroup G W.hom) V.ι ⋙ CategoryTheory.forget GrpCat,
          (isSheaf_iff_isSheaf_of_type _ _).2 (isSheaf_restrictGroup hG₁ V.ι)⟩ :
          Sheaf V.toScheme.smallEtaleTopology (Type u)) :=
        (((hfin.etalePullback W.hom).of_iso ((etalePullbackIsoRestrict W.hom).app _)).etalePullback V.ι).of_iso
          ((etalePullbackIsoRestrict V.ι).app _)
      obtain ⟨E, hE, ⟨e⟩⟩ := exists_etaleYoneda_iso (isLocallyConstantFiniteSheaf_torsor
        (isSheaf_restrictGroup hG₁ V.ι) hfin₁ R)
      let D := (coveringRestrict U W).objPreimage (toFEt E)
      let i : (coveringRestrict U W).obj D ≅ toFEt E := (coveringRestrict U W).objObjPreimageIso (toFEt E)
      have hD : IsFinite D.hom := D.prop.1
      have hDe : Etale D.hom := D.prop.2
      -- it is surjective
      have hV : Dense (V : Set W.left) := hdense.preimage (W.hom : W.left ⟶ X).isOpenMap
      have hsurj : Function.Surjective D.hom := by
        have hcl : IsClosed (Set.range D.hom) := D.hom.isClosedMap.isClosed_range
        have hsub : (V : Set W.left) ⊆ Set.range D.hom := by
          intro v hv
          obtain ⟨N, a, n, ⟨x⟩, hn⟩ := (mem_smallEtaleTopology_iff _ _).1
            (R.nonemptySieve_mem (Etale.top V.toScheme)) ⟨v, hv⟩
          obtain ⟨b, -⟩ := (RestrictsBijectively.bijective_hom_app e (op N)).2 x
          let p : V.toScheme := ⟨v, hv⟩
          have hb : b.left ≫ E.hom = N.hom := MorphismProperty.Over.w b
          have hi : i.inv.left ≫ ((coveringRestrict U W).obj D).hom = E.hom := MorphismProperty.Over.w i.inv
          have ha : a.left = N.hom := (Category.comp_id _).symm.trans (MorphismProperty.Over.w a)
          have hcond : pullback.fst D.hom V.ι ≫ D.hom = pullback.snd D.hom V.ι ≫ V.ι := pullback.condition
          refine ⟨pullback.fst D.hom V.ι (i.inv.left (b.left n)), ?_⟩
          have e₁ : D.hom (pullback.fst D.hom V.ι (i.inv.left (b.left n))) =
              V.ι (pullback.snd D.hom V.ι (i.inv.left (b.left n))) :=
            (Scheme.Hom.comp_apply _ _ _).symm.trans
              ((congrArg (fun k : pullback D.hom V.ι ⟶ W.left ↦ k (i.inv.left (b.left n))) hcond).trans
                (Scheme.Hom.comp_apply _ _ _))
          have e₂ : pullback.snd D.hom V.ι (i.inv.left (b.left n)) = E.hom (b.left n) :=
            (Scheme.Hom.comp_apply _ _ _).symm.trans (congrArg (fun k : E.left ⟶ V.toScheme ↦ k (b.left n)) hi)
          have e₃ : E.hom (b.left n) = N.hom n :=
            (Scheme.Hom.comp_apply _ _ _).symm.trans (congrArg (fun k : N.left ⟶ V.toScheme ↦ k n) hb)
          have e₄ : N.hom n = p := (congrArg (fun k : N.left ⟶ V.toScheme ↦ k n) ha).symm.trans hn
          rw [e₁, e₂, e₃, e₄]
          rfl
        have h₄ := hcl.closure_subset_iff.2 hsub
        rw [hV.closure_eq] at h₄
        exact fun x ↦ h₄ (Set.mem_univ x)
      -- over the covering, the torsor has a section
      let D' : W.left.Etale := Etale.mk D.hom
      let s : (Etale.pullback V.ι).obj D' ⟶ E := MorphismProperty.Over.homMk i.hom.left (MorphismProperty.Over.w i.hom)
      refine (mem_smallEtaleTopology_iff _ _).2 fun m ↦ ?_
      obtain ⟨z, hz⟩ := hsurj (M.hom m)
      let c : M ⟶ Etale.top W.left := (Etale.isTerminalTop W.left).from M
      let d : D' ⟶ Etale.top W.left := (Etale.isTerminalTop W.left).from D'
      have hc : c.left = M.hom := (Category.comp_id _).symm.trans (MorphismProperty.Over.w c)
      have hd : d.left = D.hom := (Category.comp_id _).symm.trans (MorphismProperty.Over.w d)
      obtain ⟨Z, p, q, z', -, hp, -⟩ := Etale.exists_fibreProd_of_left_eq c d m z (by rw [hc, hd]; exact hz.symm)
      exact ⟨Z, p, z', ⟨e.hom.hom.app (op ((Etale.pullback V.ι).obj Z)) ((Etale.pullback V.ι).map q ≫ s)⟩, hp⟩

/-- **XIV.1.6 d)**: if `prof hop_Y(X) ≥ 3`, the pair `(X, Y)` is pure in the sense of X.3.1: for every open subset `V` of `X`,
the étale coverings of `V` and of `V ∩ U` are the same. Here `Y` is the closed subset `Z`, and `U = X ∖ Z` is retrocompact (SGA
does not say this). -/
theorem isPurePair_of_hasHomotopicalDepthThree (Z : TopologicalSpace.Closeds X)
    [QuasiCompact (Scheme.Opens.ι (X := X) Z.compl)]
    (h : HasHomotopicalDepthThree (X := X) Z.compl {p | p.Prime}) : ExposeX.IsPurePair X Z := by
  intro V
  let W : X.Etale := Etale.mk V.ι
  have h₁ : (coveringRestrict (X := X) Z.compl W).IsEquivalence :=
    (hasHomotopicalDepthThree_iff_isEquivalence (X := X) Z.compl).1 h W
  -- the open subset `V ∩ U` of `X`, and the inverse image of `U` in `V`
  let O : V.toScheme.Opens := V.ι ⁻¹ᵁ Z.compl
  let e : O.toScheme ≅ (V ⊓ Z.compl : X.Opens).toScheme :=
    IsOpenImmersion.isoOfRangeEq (O.ι ≫ V.ι) (V ⊓ Z.compl : X.Opens).ι (by
      rw [Scheme.Opens.range_ι]
      ext x
      constructor
      · rintro ⟨y, rfl⟩
        exact ⟨(O.ι y).2, y.2⟩
      · rintro ⟨hx, hx'⟩
        exact ⟨⟨⟨x, hx⟩, hx'⟩, rfl⟩)
  have he : e.hom ≫ X.homOfLE (inf_le_left : V ⊓ Z.compl ≤ V) = O.ι := by
    rw [← cancel_mono V.ι, Category.assoc, Scheme.homOfLE_ι]
    exact IsOpenImmersion.isoOfRangeEq_hom_fac _ _ _
  have h₂ : (FEt.pullback (X.homOfLE (inf_le_left : V ⊓ Z.compl ≤ V)) ⋙ FEt.pullback e.hom).IsEquivalence := by
    have h₃ : (FEt.pullback (e.hom ≫ X.homOfLE (inf_le_left : V ⊓ Z.compl ≤ V))).IsEquivalence := by
      rw [he]
      exact h₁
    exact Functor.isEquivalence_of_iso
      (MorphismProperty.Over.pullbackComp e.hom (X.homOfLE (inf_le_left : V ⊓ Z.compl ≤ V)))
  exact Functor.isEquivalence_of_comp_right _ (FEt.pullback e.hom)

end Theorems

end SGA.SGA2.ExposeXIV
