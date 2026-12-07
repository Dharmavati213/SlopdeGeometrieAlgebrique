/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeXIII.CoveringThroughSection
import SGA.SGA1.ExposeXIII.ProperHomotopySequence
import SGA.SGA1.ExposeV.FundamentalGroupCovering

/-!
# SGA 1, Exposé XIII, 4.1: the homotopy exact sequence of a morphism that need not be proper

* `IsLGaloisQuotient`: an étale covering is a quotient of a Galois covering whose group is an `L`-group.
* `ker_le_map_subtype_of_section`: the main step. An open subgroup of `π₁(X)`, of the kind that occurs in XIII 4.1, which contains the image of
  `π₁(X_s)`, contains the kernel of `π₁(X) → π₁(S)`.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry Opposite PreGaloisCategory
open AlgebraicGeometry.Scheme (etalePushforward etaleYoneda)

-- See the comment in `SGA.Foundations.Etale.Functoriality`.
set_option backward.isDefEq.respectTransparency false

namespace SGA.SGA1.ExposeXIII

open SGA.SGA1.ExposeV (finiteEtaleHom)

section Class

variable (L : Set ℕ) {X : Scheme.{u}}

/-- The étale covering `E` of `X` is connected, and it is a quotient of a Galois covering whose group is an `L`-group. In terms of the fundamental
group: the stabilizer of a point of a fibre of `E` contains an open normal subgroup `N` of `π₁(X, x)`, such that `π₁(X, x) / N` is an
`L`-group. (`N` gives the Galois covering, and the stabilizer gives `E`.) -/
def IsLGaloisQuotient (E : FEt X) : Prop :=
  ConnectedSpace E.left ∧ ∃ (Ω : Type u) (_ : Field Ω) (_ : IsSepClosed Ω) (x : Spec (.of Ω) ⟶ X) (e : (ExposeV.FEt.fiber Ω x).obj E)
    (N : Subgroup (FundamentalGroup x)), N.Normal ∧ IsOpen (N : Set (FundamentalGroup x)) ∧ IsLIndex L N ∧
      N ≤ MulAction.stabilizer (FundamentalGroup x) e

/-- An étale covering, as an object of the étale site. -/
noncomputable abbrev fEtObj (E : FEt X) : X.Etale :=
  haveI : Etale E.hom := E.prop.2
  Scheme.Etale.mk E.hom

end Class

section Over

variable {X : Scheme.{u}} {E E' : FEt X} (φ : E ⟶ E')

/-- A map of étale coverings is finite étale. -/
lemma finiteEtaleHom_left : finiteEtaleHom φ.left := by
  have h₁ : finiteEtaleHom E.hom := E.prop
  have h₂ : finiteEtaleHom E'.hom := E'.prop
  have hE : IsFinite E.hom := h₁.1
  have hE' : IsFinite E'.hom := h₂.1
  have hEe : Etale E.hom := h₁.2
  have hEe' : Etale E'.hom := h₂.2
  have hw : φ.left ≫ E'.hom = E.hom := MorphismProperty.Over.w φ
  have f₁ : IsFinite (φ.left ≫ E'.hom) := by rw [hw]; exact hE
  have f₂ : Etale (φ.left ≫ E'.hom) := by rw [hw]; exact hEe
  exact ⟨IsFinite.of_comp φ.left E'.hom, Etale.of_comp φ.left E'.hom⟩

/-- The source of a map `E ⟶ E'` of étale coverings, as a covering of `E'`. -/
noncomputable abbrev overCovering : FEt E'.left := MorphismProperty.Over.mk ⊤ φ.left (finiteEtaleHom_left φ)

variable {Ω : Type u} [Field Ω] {x : Spec (.of Ω) ⟶ E'.left}

/-- A fixed point under the action of `π₁(E')`: let `z` be a point of the fibre of `E` over `x`, and let `σ` be an element of `π₁(E', x)` whose
image in `π₁(X)` fixes `z`. Then `σ` fixes the point `z'` of the fibre of `E`, as a covering of `E'`. -/
lemma smul_eq_of_map_smul_eq {z : (ExposeV.FEt.fiber Ω (x ≫ E'.hom)).obj E} {z' : (ExposeV.FEt.fiber Ω x).obj (overCovering φ)}
    (h : ExposeV.FEt.fiberPoint Ω z' = ExposeV.FEt.fiberPoint Ω z) (σ : FundamentalGroup x)
    (hσ : FundamentalGroup.map E'.hom x σ • z = z) : σ • z' = z' := by
  -- the graph of the map
  let j : overCovering φ ⟶ (ExposeV.FEt.pullback E'.hom).obj E := MorphismProperty.Over.homMk
    (pullback.lift (𝟙 E.left) φ.left ((Category.id_comp E.hom).trans (MorphismProperty.Over.w φ).symm)) (pullback.lift_snd _ _ _) trivial
  let F' := ExposeV.FEt.fiber Ω x
  have hj : j.left ≫ pullback.fst E.hom E'.hom = 𝟙 _ := pullback.lift_fst _ _ _
  have hpt (y : F'.obj (overCovering φ)) : ExposeV.FEt.fiberPoint Ω (fiberEquiv (ExposeV.FEt.pullback E'.hom) (fiberPullbackIso E'.hom x) E
      (F'.map j y)) = ExposeV.FEt.fiberPoint Ω y := by
    have h₁ := ExposeV.FEt.fiberPoint_pullbackFiberIso Ω E'.hom x E (F'.map j y)
    refine h₁.trans ?_
    rw [ExposeV.FEt.fiberPoint_map, Category.assoc]
    exact (congrArg (_ ≫ ·) hj).trans (Category.comp_id _)
  have hz : fiberEquiv (ExposeV.FEt.pullback E'.hom) (fiberPullbackIso E'.hom x) E (F'.map j z') = z :=
    ExposeV.FEt.fiber_ext_point Ω ((hpt z').trans h)
  apply ExposeV.FEt.fiber_ext_point Ω
  rw [← hpt, ← hpt]
  congr 1
  rw [← mulAction_naturality, fiberEquiv_smul]
  refine Eq.trans ?_ hz.symm
  rw [hz]
  exact hσ

/-- A geometric point of a covering gives an element of the fibre. -/
lemma exists_fiberPoint_eq {Z : Scheme.{u}} {Ω : Type u} [Field Ω] {x : Spec (.of Ω) ⟶ Z} {E : FEt Z} (t : Spec (.of Ω) ⟶ E.left)
    (ht : t ≫ E.hom = x) : ∃ e : (ExposeV.FEt.fiber Ω x).obj E, ExposeV.FEt.fiberPoint Ω e = t :=
  ⟨((ExposeV.FEt.fiberInclIso Ω x).app E).toEquiv.symm (Over.homMk t ht), ExposeV.pointOfIso_toEquiv_symm _ _⟩

/-- A geometric point of a finite étale scheme gives an element of the fibre. -/
lemma exists_fiberPoint_mk_eq {Z P : Scheme.{u}} {q : P ⟶ Z} (hq : finiteEtaleHom q) {Ω : Type u} [Field Ω] {x : Spec (.of Ω) ⟶ Z}
    (t : Spec (.of Ω) ⟶ P) (ht : t ≫ q = x) :
    ∃ e : (ExposeV.FEt.fiber Ω x).obj (MorphismProperty.Over.mk ⊤ q hq), ExposeV.FEt.fiberPoint Ω e = t := by
  subst ht
  exact ⟨ExposeV.FEt.coveringPoint Ω q hq t, ExposeV.FEt.fiberPoint_coveringPoint Ω q hq t⟩

/-- Let `E ⟶ E'` be a map of coverings of `X`, with `E` connected, and `x` a point of `E'`. Let `V` be a subgroup of `π₁(X)` which contains the
image of `π₁(E', x)`, and `W` an open normal subgroup of `V`, with `V / W` an `L`-group, which fixes a point of `E` over `x`. Then `E` is a
quotient of a Galois covering of `E'` whose group is an `L`-group. -/
lemma isLGaloisQuotient_overCovering (L : Set ℕ) [IsSepClosed Ω] [ConnectedSpace E.left] {V : Subgroup (FundamentalGroup (x ≫ E'.hom))}
    (hV : ∀ σ : FundamentalGroup x, FundamentalGroup.map E'.hom x σ ∈ V) (W : Subgroup V) [W.Normal] (hWo : IsOpen (W : Set V))
    (hWL : IsLIndex L W) (e : (ExposeV.FEt.fiber Ω (x ≫ E'.hom)).obj E) (he : ExposeV.FEt.fiberPoint Ω e ≫ φ.left = x)
    (hWe : ∀ v ∈ W, (v : FundamentalGroup (x ≫ E'.hom)) • e = e) : IsLGaloisQuotient L (overCovering φ) := by
  obtain ⟨e', he'⟩ := exists_fiberPoint_mk_eq (finiteEtaleHom_left φ) (ExposeV.FEt.fiberPoint Ω e) he
  let c : FundamentalGroup x →* V := (FundamentalGroup.map E'.hom x).codRestrict V hV
  have hcc : Continuous c := (FundamentalGroup.continuous_map E'.hom x).subtype_mk _
  have hN : (W.comap c).Normal := inferInstance
  have ho : IsOpen ((W.comap c : Subgroup (FundamentalGroup x)) : Set (FundamentalGroup x)) := hWo.preimage hcc
  have hl : IsLIndex L (W.comap c) := hWL.comap c
  have hfix : W.comap c ≤ MulAction.stabilizer (FundamentalGroup x) e' := by
    intro σ hσ
    have h₁ : FundamentalGroup.map E'.hom x σ • e = e := hWe (c σ) hσ
    exact MulAction.mem_stabilizer_iff.2 (smul_eq_of_map_smul_eq φ he' σ h₁)
  have hconn : ConnectedSpace (overCovering φ).left := ‹ConnectedSpace E.left›
  exact ⟨hconn, Ω, inferInstance, inferInstance, x, e', W.comap c, hN, ho, hl, hfix⟩

end Over

section Main

variable {X S : Scheme.{u}} {f : X ⟶ S}

/-- A map from a connected scheme over `Spec Ω₀` to a scheme étale and separated over `Spec Ω₀` is constant, for `Ω₀` separably closed. -/
lemma exists_point_of_connectedSpace {Ω₀ : Type u} [Field Ω₀] [IsSepClosed Ω₀] {Z P : Scheme.{u}} [ConnectedSpace Z] (p : P ⟶ Spec (.of Ω₀))
    [Etale p] [IsSeparated p] (q : Z ⟶ P) : ∃ t : Spec (.of Ω₀) ⟶ P, t ≫ p = 𝟙 _ ∧ q = (q ≫ p) ≫ t := by
  obtain ⟨z⟩ : Nonempty Z := inferInstance
  obtain ⟨t, ht, htz⟩ := Scheme.exists_fac_of_etale_of_isSepClosed p (𝟙 (Spec (.of Ω₀))) (q z) (Subsingleton.elim (α := ↥(Spec (.of Ω₀))) _ _)
  refine ⟨t, ht, ?_⟩
  obtain ⟨w, -, -⟩ := Scheme.Pullback.exists_preimage_pullback (f := q) (g := t) z (IsLocalRing.closedPoint Ω₀)
    (htz.symm.trans (congrArg t (Subsingleton.elim (α := ↥(Spec (.of Ω₀))) _ _)))
  have : Nonempty ↥(pullback q t) := ⟨w⟩
  refine ExposeX.eq_of_comp_eq_of_connectedSpace p ?_ (pullback.fst q t) ?_
  · rw [Category.assoc, ht, Category.comp_id]
  · simp only [Category.assoc]
    rw [pullback.condition_assoc, reassoc_of% ht, pullback.condition]

/-- The geometric part of the main step: let `S₀` be a covering of `S`, `X' = X ×_S S₀`, `E` a covering of `X'`, and `σ` a section of `E` over the
geometric fibre `X_s`. If the direct image of `E` on `S₀` is locally constant with finite values, and `E` is cohomologically proper, there are a
covering `T` of `S` and a map `ψ : X ×_S T ⟶ E` over `X`, whose value over some point of `T` over `s` is `σ`. -/
lemma exists_map_of_section {Ω₀ : Type u} [Field Ω₀] [IsSepClosed Ω₀] {s : Spec (.of Ω₀) ⟶ S} {Xs : Scheme.{u}} [ConnectedSpace Xs]
    {m : Xs ⟶ X} {fs : Xs ⟶ Spec (.of Ω₀)} (hXs : IsPullback m fs f s) (S₀ : FEt S) (E : (pullback S₀.hom f).Etale) (σ : Xs ⟶ E.left)
    (hσ : σ ≫ E.hom ≫ pullback.snd S₀.hom f = m)
    (hcp : IsCohomologicallyProperLEZero (𝟙 S₀.left) (pullback.fst S₀.hom f) ((etaleYoneda _).obj E))
    (hlc : Scheme.IsLocallyConstantFiniteSheaf ((etalePushforward (pullback.fst S₀.hom f)).obj ((etaleYoneda _).obj E))) :
    ∃ (T : FEt S) (t : Spec (.of Ω₀) ⟶ T.left) (ψ : pullback T.hom f ⟶ E.left) (k : Xs ⟶ pullback T.hom f),
      ψ ≫ E.hom ≫ pullback.snd S₀.hom f = pullback.snd T.hom f ∧ t ≫ T.hom = s ∧ k ≫ pullback.fst T.hom f = fs ≫ t ∧
        k ≫ pullback.snd T.hom f = m ∧ k ≫ ψ = σ := by
  let X' : Scheme.{u} := pullback S₀.hom f
  let f' : X' ⟶ S₀.left := pullback.fst S₀.hom f
  let g : X' ⟶ X := pullback.snd S₀.hom f
  let m' : Xs ⟶ X' := σ ≫ E.hom
  have hm'g : m' ≫ g = m := by rw [Category.assoc, hσ]
  have hS₀f : finiteEtaleHom S₀.hom := S₀.prop
  have hS₀i : IsFinite S₀.hom := hS₀f.1
  have hS₀e : Etale S₀.hom := hS₀f.2
  have hfg : f' ≫ S₀.hom = g ≫ f := pullback.condition
  -- the point of `S₀`
  let q : Xs ⟶ pullback S₀.hom s := pullback.lift (m' ≫ f') fs (by rw [Category.assoc, hfg, ← Category.assoc, hm'g, hXs.w])
  obtain ⟨t₁, ht₁, hq⟩ := exists_point_of_connectedSpace (pullback.snd S₀.hom s) q
  have hqs : q ≫ pullback.snd S₀.hom s = fs := pullback.lift_snd _ _ _
  have hqf : q ≫ pullback.fst S₀.hom s = m' ≫ f' := pullback.lift_fst _ _ _
  let s' : Spec (.of Ω₀) ⟶ S₀.left := t₁ ≫ pullback.fst S₀.hom s
  have hs' : s' ≫ S₀.hom = s := by rw [Category.assoc, pullback.condition, reassoc_of% ht₁]
  have hm'f : m' ≫ f' = fs ≫ s' := by rw [← hqf, hq, hqs, Category.assoc]
  have hsq : IsPullback m' fs f' s' := by
    refine IsPullback.of_right (h₁₂ := g) (h₂₂ := S₀.hom) (v₁₃ := f) ?_ hm'f (IsPullback.of_hasPullback S₀.hom f).flip
    rw [hm'g, hs']
    exact hXs
  obtain ⟨T, hT, t, ht, ψ, hψ, k, hk₁, hk₂, hk₃⟩ := exists_covering_through_section hsq.w E (hcp.isIso_etaleBaseChangeMap hsq) hlc σ rfl
  have hTe : Etale T.hom := T.prop
  let T₀ : FEt S := MorphismProperty.Over.mk ⊤ (T.hom ≫ S₀.hom) ⟨inferInstance, inferInstance⟩
  let c : pullback (T.hom ≫ S₀.hom) f ⟶ pullback T.hom f' := pullback.lift (pullback.fst _ _)
    (pullback.lift (pullback.fst _ _ ≫ T.hom) (pullback.snd _ _) (by rw [Category.assoc, pullback.condition])) (by rw [pullback.lift_fst])
  have hc₁ : c ≫ pullback.fst T.hom f' = pullback.fst _ _ := pullback.lift_fst _ _ _
  have hc₂ : c ≫ pullback.snd T.hom f' ≫ g = pullback.snd _ _ := by
    rw [← Category.assoc, pullback.lift_snd, pullback.lift_snd]
  have hc₃ : c ≫ pullback.snd T.hom f' ≫ f' = pullback.fst _ _ ≫ T.hom := by
    rw [← Category.assoc, pullback.lift_snd, pullback.lift_fst]
  let k₀ : Xs ⟶ pullback (T.hom ≫ S₀.hom) f := pullback.lift (fs ≫ t) m (by
    rw [Category.assoc, ← Category.assoc t, ht, hs', hXs.w])
  have hk₀₁ : k₀ ≫ pullback.fst _ _ = fs ≫ t := pullback.lift_fst _ _ _
  have hk₀₂ : k₀ ≫ pullback.snd _ _ = m := pullback.lift_snd _ _ _
  have hkc : k₀ ≫ c = k := by
    refine pullback.hom_ext ?_ ?_
    · rw [Category.assoc, hc₁, hk₀₁, hk₁]
    · refine pullback.hom_ext ?_ ?_
      · change ((k₀ ≫ c) ≫ pullback.snd T.hom f') ≫ f' = (k ≫ pullback.snd T.hom f') ≫ f'
        rw [Category.assoc, Category.assoc, hc₃, reassoc_of% hk₀₁, ht, hk₂, hm'f]
      · change ((k₀ ≫ c) ≫ pullback.snd T.hom f') ≫ g = (k ≫ pullback.snd T.hom f') ≫ g
        rw [Category.assoc, Category.assoc, hc₂, hk₀₂, hk₂, hm'g]
  refine ⟨T₀, t, c ≫ ψ, k₀, ?_, ?_, hk₀₁, hk₀₂, ?_⟩
  · rw [Category.assoc, reassoc_of% hψ, hc₂]
    rfl
  · change t ≫ T.hom ≫ S₀.hom = s
    rw [reassoc_of% ht, hs']
  · rw [← Category.assoc, hkc, hk₃]

/-- **The main step of XIII 4.1.** Let `f : X ⟶ S` be universally locally `0`-acyclic, such that the quotients `E` of Galois coverings with
group an `L`-group, over the schemes `X ×_S S'`, are cohomologically proper in dimension `≤ 0` and have constructible direct images. Let `V` be
an open subgroup of `π₁(X, y)` which contains the kernel of `π₁(X, y) → π₁(S)`, `W` an open normal subgroup of `V` such that `V / W` is an
`L`-group, and `U` a subgroup between `W` and `V`. Suppose that each covering of `X` with a point fixed by `U` has a section over the
geometric fibre `X_s`, through this point. Then `U` contains the kernel of `π₁(X, y) → π₁(S)`. -/
theorem ker_le_of_section [ConnectedSpace X] [ConnectedSpace S] (hf : f.IsUniversallyLocallyZeroAcyclic) (L : Set ℕ)
    (hE : ∀ (S' : FEt S) (E : FEt (pullback S'.hom f)), IsLGaloisQuotient L E →
      IsCohomologicallyProperLEZero (𝟙 S'.left) (pullback.fst S'.hom f) ((etaleYoneda _).obj (fEtObj E)) ∧
        IsEtaleLocallyConstructible ((etalePushforward (pullback.fst S'.hom f)).obj ((etaleYoneda _).obj (fEtObj E))))
    {Ω₀ : Type u} [Field Ω₀] [IsSepClosed Ω₀] {s : Spec (.of Ω₀) ⟶ S} {Xs : Scheme.{u}} [ConnectedSpace Xs] {m : Xs ⟶ X}
    {fs : Xs ⟶ Spec (.of Ω₀)} (hXs : IsPullback m fs f s) {Ω : Type u} [Field Ω] [IsSepClosed Ω] (y : Spec (.of Ω) ⟶ X)
    (a : Spec (.of Ω) ⟶ Xs) (ha : a ≫ m = y) (V : Subgroup (FundamentalGroup y)) (hVo : IsOpen (V : Set (FundamentalGroup y)))
    (hK : (FundamentalGroup.map f y).ker ≤ V) (W : Subgroup V) [W.Normal] (hWo : IsOpen (W : Set V)) (hWL : IsLIndex L W)
    (U : Subgroup (FundamentalGroup y)) (hWU : W.map V.subtype ≤ U) (hUV : U ≤ V)
    (hsec : ∀ (E₀ : FEt X) (e : (ExposeV.FEt.fiber Ω y).obj E₀), U ≤ MulAction.stabilizer (FundamentalGroup y) e →
      ∃ σ : Xs ⟶ E₀.left, σ ≫ E₀.hom = m ∧ a ≫ σ = ExposeV.FEt.fiberPoint Ω e) :
    (FundamentalGroup.map f y).ker ≤ U := by
  let H := ExposeV.FEt.pullback f
  -- the covering `S₀` of `S` given by `V`
  obtain ⟨V₀, hV₀⟩ := exists_openSubgroup_comap_eq (ExposeV.FEt.fiber Ω (y ≫ f)) (FundamentalGroup.map f y) (FundamentalGroup.continuous_map f y)
    V hVo hK
  obtain ⟨S₀, s₀, hS₀, hs₀⟩ := exists_isConnected_stabilizer_eq (ExposeV.FEt.fiber Ω (y ≫ f)) V₀
  let x₀ : (ExposeV.FEt.fiber Ω y).obj (H.obj S₀) := (fiberEquiv H (fiberPullbackIso f y) S₀).symm s₀
  have hx₀ : MulAction.stabilizer (FundamentalGroup y) x₀ = V := by
    rw [← hV₀, ← hs₀]
    exact stabilizer_fiberEquiv_symm H (fiberPullbackIso f y) s₀
  -- the covering `E₀` of `X` given by `U`
  have hWo' : IsOpen ((W.map V.subtype : Subgroup (FundamentalGroup y)) : Set (FundamentalGroup y)) := by
    rw [Subgroup.coe_map]
    exact hVo.isOpenEmbedding_subtypeVal.isOpenMap _ hWo
  have hUo : IsOpen (U : Set (FundamentalGroup y)) := Subgroup.isOpen_mono hWU hWo'
  obtain ⟨E₀, e, hE₀, he⟩ := exists_isConnected_stabilizer_eq (ExposeV.FEt.fiber Ω y) ⟨U, hUo⟩
  have heU : MulAction.stabilizer (FundamentalGroup y) e = U := he
  obtain ⟨φ, hφ⟩ := exists_hom_of_stabilizer_le (ExposeV.FEt.fiber Ω y) e x₀ (by
    rw [hx₀]
    exact heU.trans_le hUV)
  -- the point of `X' = X ×_S S₀`
  obtain ⟨x', hx'⟩ : ∃ x' : Spec (.of Ω) ⟶ (H.obj S₀).left, x' = ExposeV.FEt.fiberPoint Ω x₀ := ⟨_, rfl⟩
  have hx'y : x' ≫ (H.obj S₀).hom = y := by
    rw [hx']
    exact ExposeV.FEt.fiberPoint_comp Ω x₀
  subst hx'y
  -- the covering `E₀` of `X'`
  let X' : Scheme.{u} := pullback S₀.hom f
  let f' : X' ⟶ S₀.left := pullback.fst S₀.hom f
  let g : X' ⟶ X := pullback.snd S₀.hom f
  let E : FEt X' := overCovering φ
  have hgE : φ.left ≫ g = E₀.hom := MorphismProperty.Over.w φ
  have hpe : ExposeV.FEt.fiberPoint Ω e ≫ φ.left = x' :=
    (ExposeV.FEt.fiberPoint_map Ω φ e).symm.trans ((congrArg (ExposeV.FEt.fiberPoint Ω) hφ).trans hx'.symm)
  have hc : finiteEtaleHom g := (H.obj S₀).prop
  -- it is a quotient of a Galois covering whose group is an `L`-group
  have hE₀c : ConnectedSpace E₀.left := ExposeV.FEt.connectedSpace_of_isConnected E₀
  have hrange (σ : FundamentalGroup x') : FundamentalGroup.map g x' σ ∈ V := by
    rw [← hx₀]
    have h₁ := (ExposeV.etaleFundamentalGroup.injective_map_and_range_eq_stabilizer Ω g hc x').2
    have h₂ : ExposeV.FEt.coveringPoint Ω g hc x' = x₀ :=
      ExposeV.FEt.fiber_ext_point Ω ((ExposeV.FEt.fiberPoint_coveringPoint Ω g hc x').trans hx')
    rw [h₂] at h₁
    exact h₁ ▸ ⟨σ, rfl⟩
  have hEL : IsLGaloisQuotient L E := isLGaloisQuotient_overCovering φ L hrange W hWo hWL e hpe fun v hv ↦ by
    have h₁ : (v : FundamentalGroup (x' ≫ (H.obj S₀).hom)) ∈ U := hWU ⟨v, hv, rfl⟩
    rw [← heU] at h₁
    exact h₁
  obtain ⟨hcp, hcons⟩ := hE S₀ E hEL
  have hEf : IsFinite (fEtObj E).hom := (finiteEtaleHom_left φ).1
  have hlc := isLocallyConstantFiniteSheaf_pushforward
    (Scheme.isLocallyConstantFiniteSheaf_etaleYoneda (fEtObj E)).isLocallyConstantSheaf hcp
    (hf.of_isPullback (IsPullback.of_hasPullback S₀.hom f).flip) hcons
  -- the section over the geometric fibre
  obtain ⟨σ, hσ, hσa⟩ := hsec E₀ e heU.ge
  obtain ⟨T, t, ψ, k, hψ, ht, hk₁, hk₂, hk₃⟩ := exists_map_of_section hXs S₀ (fEtObj E) σ (by
    rw [← hσ]
    exact congrArg (σ ≫ ·) hgE) hcp hlc
  -- the map of coverings of `X`, and the point of the fibre
  let ψ₀ : H.obj T ⟶ E₀ := MorphismProperty.Over.homMk ψ (by
    refine Eq.trans ?_ hψ
    exact congrArg (ψ ≫ ·) hgE.symm) trivial
  obtain ⟨z, hz⟩ := exists_fiberPoint_eq (x := x' ≫ (H.obj S₀).hom) (E := H.obj T) (a ≫ k) (by
    refine (Category.assoc _ _ _).trans ((congrArg (a ≫ ·) hk₂).trans ha))
  have hze : (ExposeV.FEt.fiber Ω (x' ≫ (H.obj S₀).hom)).map ψ₀ z = e := by
    refine ExposeV.FEt.fiber_ext_point Ω ((ExposeV.FEt.fiberPoint_map Ω ψ₀ z).trans ?_)
    rw [hz]
    refine (Category.assoc _ _ _).trans ((congrArg (a ≫ ·) hk₃).trans hσa)
  intro κ hκ
  have h₁ : κ • z = z := smul_eq_of_mem_ker H (fiberPullbackIso f (x' ≫ (H.obj S₀).hom)) hκ z
  have h₂ : κ • e = e := by rw [← hze, mulAction_naturality, h₁]
  have h₃ : κ ∈ MulAction.stabilizer (FundamentalGroup (x' ≫ (H.obj S₀).hom)) e := h₂
  rwa [heU] at h₃

end Main

end SGA.SGA1.ExposeXIII
