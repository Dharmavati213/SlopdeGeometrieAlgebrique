/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeIX.ComponentPoints
import SGA.SGA1.ExposeV.FundamentalGroupCovering

/-!
# Functoriality of the fundamental group, with free base points

`ExposeV.etaleFundamentalGroup.map Ω f t` has target `π₁(S, t ≫ f)`. Its composites live over
different, only propositionally equal, base points. Here the target is `π₁(S, s)` for any `s` with
`t ≫ f = s`:

* `piMap f h : π₁(T, t) →* π₁(S, s)` for `h : t ≫ f = s`, with `piMap_comp`;
* `fiberPoint_piMap_smul`: how it acts on geometric points;
* `fiberMk`: the point of a fibre given by a morphism `Spec Ω ⟶ X`;
* `bijective_piMap_of_isOpenImmersion`: it is bijective for the inclusion of an open and closed
  subscheme;
* `exists_smul_eq_of_connectedSpace`: `π₁` acts transitively on the geometric points of a connected
  étale covering (the base need not be connected); `exists_smul_eq_iff`: the orbits of `π₁` on the
  geometric points of an étale covering are the connected components;
* `injective_piMap_and_range_eq_stabilizer`: V.7 (the fundamental group of an étale covering).
-/

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry PreGaloisCategory

namespace SGA.SGA1.ExposeIX

open ExposeV (FEt finiteEtaleHom etaleFundamentalGroup)

variable {R S T : Scheme.{u}} {Ω : Type u} [Field Ω]

/-- The homomorphism `π₁(f) : π₁(T, t) → π₁(S, s)` for `f ∘ t = s`. -/
noncomputable def piMap (f : T ⟶ S) {t : Spec (.of Ω) ⟶ T} {s : Spec (.of Ω) ⟶ S}
    (h : t ≫ f = s) : etaleFundamentalGroup Ω t →* etaleFundamentalGroup Ω s :=
  ExposeV.autMap (ExposeV.FEt.pullback f)
    (ExposeV.FEt.pullbackFiberIso Ω f t ≪≫ ExposeV.FEt.fiberCongr Ω h)

lemma piMap_rfl (f : T ⟶ S) (t : Spec (.of Ω) ⟶ T) :
    piMap f (rfl : t ≫ f = t ≫ f) = etaleFundamentalGroup.map Ω f t := by
  unfold piMap etaleFundamentalGroup.map
  congr 1

lemma continuous_piMap (f : T ⟶ S) {t : Spec (.of Ω) ⟶ T} {s : Spec (.of Ω) ⟶ S}
    (h : t ≫ f = s) : Continuous (piMap f h) :=
  ExposeV.continuous_autMap _ _

section Points

open ExposeV (FEt.fiberPoint FEt.proj)

lemma fiberPoint_iso_hom (f : T ⟶ S) {t : Spec (.of Ω) ⟶ T} {s : Spec (.of Ω) ⟶ S}
    (h : t ≫ f = s) (X : FEt S) (x : (FEt.fiber Ω t).obj ((FEt.pullback f).obj X)) :
    FEt.fiberPoint Ω ((ExposeV.FEt.pullbackFiberIso Ω f t ≪≫
      ExposeV.FEt.fiberCongr Ω h).hom.app X x) = FEt.fiberPoint Ω x ≫ FEt.proj f X :=
  (ExposeV.FEt.fiberPoint_fiberCongr Ω h X _).trans
    (ExposeV.FEt.fiberPoint_pullbackFiberIso Ω f t X x)

/-- A geometric point of `X` over `f ∘ t` comes from a geometric point of `f^• X` over `t`. -/
lemma exists_fiberPoint_comp_proj (f : T ⟶ S) {t : Spec (.of Ω) ⟶ T} {s : Spec (.of Ω) ⟶ S}
    (h : t ≫ f = s) {X : FEt S} (x : (FEt.fiber Ω s).obj X) :
    ∃ x' : (FEt.fiber Ω t).obj ((FEt.pullback f).obj X),
      FEt.fiberPoint Ω x' ≫ FEt.proj f X = FEt.fiberPoint Ω x := by
  obtain ⟨x', rfl⟩ := ((ConcreteCategory.isIso_iff_bijective
    ((ExposeV.FEt.pullbackFiberIso Ω f t ≪≫ ExposeV.FEt.fiberCongr Ω h).hom.app X)).1
      inferInstance).2 x
  exact ⟨x', (fiberPoint_iso_hom f h X x').symm⟩

/-- The action of `π₁(f)(σ)` on the geometric points of `X` is the action of `σ` on the geometric
points of `f^• X`. -/
lemma fiberPoint_piMap_smul (f : T ⟶ S) {t : Spec (.of Ω) ⟶ T} {s : Spec (.of Ω) ⟶ S}
    (h : t ≫ f = s) (σ : etaleFundamentalGroup Ω t) {X : FEt S} {x : (FEt.fiber Ω s).obj X}
    {x' : (FEt.fiber Ω t).obj ((FEt.pullback f).obj X)}
    (hx : FEt.fiberPoint Ω x' ≫ FEt.proj f X = FEt.fiberPoint Ω x) :
    FEt.fiberPoint Ω (piMap f h σ • x) = FEt.fiberPoint Ω (σ • x') ≫ FEt.proj f X := by
  have hx' : (ExposeV.FEt.pullbackFiberIso Ω f t ≪≫ ExposeV.FEt.fiberCongr Ω h).hom.app X x' =
      x := ExposeV.FEt.fiber_ext_point Ω ((fiberPoint_iso_hom f h X x').trans hx)
  rw [← hx', ← fiberPoint_iso_hom f h X]
  exact congrArg _ (ExposeV.autMap_hom_app_iso_hom_apply
    (ExposeV.FEt.pullbackFiberIso Ω f t ≪≫ ExposeV.FEt.fiberCongr Ω h) σ X x')

lemma fiberPoint_smul_map {s : Spec (.of Ω) ⟶ S} (σ : etaleFundamentalGroup Ω s) {X Y : FEt S}
    (φ : X ⟶ Y) (x : (FEt.fiber Ω s).obj X) :
    FEt.fiberPoint Ω (σ • (FEt.fiber Ω s).map φ x) = FEt.fiberPoint Ω (σ • x) ≫ φ.left := by
  rw [← ExposeV.FEt.fiberPoint_map]
  exact congrArg (fun y ↦ FEt.fiberPoint Ω y) (mulAction_naturality _ σ φ x)

lemma aut_ext_fiberPoint {s : Spec (.of Ω) ⟶ S} {σ τ : etaleFundamentalGroup Ω s}
    (h : ∀ (X : FEt S) (x : (FEt.fiber Ω s).obj X),
      FEt.fiberPoint Ω (σ • x) = FEt.fiberPoint Ω (τ • x)) : σ = τ := by
  apply Iso.ext
  ext X x
  exact ExposeV.FEt.fiber_ext_point Ω (h X x)

lemma pullback_fst_fst_comp (f : T ⟶ S) (g : S ⟶ R) {Z : Scheme.{u}} (a : Z ⟶ R) :
    (pullback.fst (pullback.snd a g) f ≫ pullback.fst a g) ≫ a =
      pullback.snd (pullback.snd a g) f ≫ f ≫ g := by
  rw [Category.assoc, pullback.condition, ← Category.assoc, pullback.condition, Category.assoc]

/-- Functoriality: `π₁(g ∘ f) = π₁(g) ∘ π₁(f)`. -/
theorem piMap_comp (f : T ⟶ S) (g : S ⟶ R) {t : Spec (.of Ω) ⟶ T} {s : Spec (.of Ω) ⟶ S}
    {r : Spec (.of Ω) ⟶ R} (h : t ≫ f = s) (h' : s ≫ g = r) {k : T ⟶ R} (hk : f ≫ g = k) :
    (piMap g h').comp (piMap f h) = piMap k (t := t) (s := r)
      (by rw [← hk, ← Category.assoc, h, h']) := by
  subst hk
  ext σ : 1
  refine aut_ext_fiberPoint fun X x ↦ ?_
  obtain ⟨x₁, hx₁⟩ := exists_fiberPoint_comp_proj g h' x
  obtain ⟨x₂, hx₂⟩ := exists_fiberPoint_comp_proj f h x₁
  let φ : (FEt.pullback f).obj ((FEt.pullback g).obj X) ⟶ (FEt.pullback (f ≫ g)).obj X :=
    MorphismProperty.Over.homMk (pullback.lift
      (pullback.fst (pullback.snd X.hom g) f ≫ pullback.fst X.hom g)
      (pullback.snd (pullback.snd X.hom g) f)
      (pullback_fst_fst_comp f g X.hom)) (pullback.lift_snd _ _ _)
  have hφ : φ.left ≫ FEt.proj (f ≫ g) X = FEt.proj f ((FEt.pullback g).obj X) ≫ FEt.proj g X :=
    pullback.lift_fst _ _ _
  have h₃ : FEt.fiberPoint Ω ((FEt.fiber Ω t).map φ x₂) ≫ FEt.proj (f ≫ g) X =
      FEt.fiberPoint Ω x := by
    rw [ExposeV.FEt.fiberPoint_map, Category.assoc, hφ, ← Category.assoc, hx₂, hx₁]
  rw [MonoidHom.comp_apply, fiberPoint_piMap_smul g h' _ hx₁, fiberPoint_piMap_smul f h _ hx₂,
    fiberPoint_piMap_smul (f ≫ g) _ _ h₃, fiberPoint_smul_map, Category.assoc, Category.assoc, hφ]

lemma piMap_comp_apply (f : T ⟶ S) (g : S ⟶ R) {t : Spec (.of Ω) ⟶ T} {s : Spec (.of Ω) ⟶ S}
    {r : Spec (.of Ω) ⟶ R} (h : t ≫ f = s) (h' : s ≫ g = r) {k : T ⟶ R} (hk : f ≫ g = k)
    (σ : etaleFundamentalGroup Ω t) :
    piMap g h' (piMap f h σ) = piMap k (t := t) (s := r)
      (by rw [← hk, ← Category.assoc, h, h']) σ :=
  DFunLike.congr_fun (piMap_comp f g h h' hk) σ

end Points

/-- `π₁(f)` is bijective if the inverse image functor `f^•` is an equivalence. -/
theorem bijective_piMap_of_isEquivalence (f : T ⟶ S) [(FEt.pullback f).IsEquivalence]
    {t : Spec (.of Ω) ⟶ T} {s : Spec (.of Ω) ⟶ S} (h : t ≫ f = s) :
    Function.Bijective (piMap f h) :=
  ExposeV.autMap_bijective _ _

/-- For `U` open and closed in `T`, the fundamental groups of `U` and of `T` at a point of `U` are
the same. -/
theorem bijective_piMap_ι (U : T.Opens) (hU : IsClosed (U : Set T)) {t : Spec (.of Ω) ⟶ U}
    {s : Spec (.of Ω) ⟶ T} (h : t ≫ U.ι = s) : Function.Bijective (piMap U.ι h) := by
  have hdef : piMap U.ι h = ((ExposeV.FEt.pullbackFiberIso Ω U.ι t ≪≫
      ExposeV.FEt.fiberCongr Ω h).conjAut.toMonoidHom).comp
        (autMap (ExposeV.FEt.pullback U.ι) (FEt.fiber Ω t)) := rfl
  rw [hdef, MonoidHom.coe_comp]
  exact (MulEquiv.bijective _).comp
    ⟨injective_autMap_restrict U hU _, surjective_autMap_restrict U hU _⟩

/-- For a morphism `f` that is an open and a closed immersion, `π₁(f)` is bijective. -/
theorem bijective_piMap_of_isOpenImmersion (f : T ⟶ S) [IsOpenImmersion f] [IsClosedImmersion f]
    {t : Spec (.of Ω) ⟶ T} {s : Spec (.of Ω) ⟶ S} (h : t ≫ f = s) :
    Function.Bijective (piMap f h) := by
  have hU : IsClosed (f.opensRange : Set S) := f.isClosedEmbedding.isClosed_range
  let e := f.isoOpensRange
  have he : e.hom ≫ f.opensRange.ι = f := f.isoOpensRange_hom_ι
  have : (FEt.pullback e.hom).IsEquivalence :=
    (ExposeV.FEt.pullbackEquivalence e.symm).isEquivalence_functor
  rw [← piMap_comp e.hom f.opensRange.ι (t := t) (s := t ≫ e.hom) rfl
    (by rw [Category.assoc, he, h]) he, MonoidHom.coe_comp]
  exact (bijective_piMap_ι _ hU _).comp (bijective_piMap_of_isEquivalence e.hom rfl)

/-- Let `Z` be a connected étale covering of `S` (any scheme). Then `π₁(S, s)` acts transitively on
the geometric points of `Z` over `s`. -/
theorem exists_smul_eq_of_connectedSpace [IsSepClosed Ω] {s : Spec (.of Ω) ⟶ S} (Z : FEt S)
    [ConnectedSpace Z.left] (z₁ z₂ : (FEt.fiber Ω s).obj Z) :
    ∃ σ : etaleFundamentalGroup Ω s, σ • z₁ = z₂ := by
  have : IsFinite Z.hom := Z.prop.1
  have : Etale Z.hom := Z.prop.2
  let U : S.Opens := ⟨Set.range Z.hom, Z.hom.isOpenMap.isOpen_range⟩
  have : ConnectedSpace ((𝟭 Scheme.{u}).obj Z.left) := ‹ConnectedSpace Z.left›
  have hUc : _root_.IsConnected (U : Set S) := isConnected_range Z.hom.continuous
  have : ConnectedSpace U := _root_.isConnected_iff_connectedSpace.mp hUc
  have hZ : Set.range Z.hom ⊆ Set.range U.ι := by rw [Scheme.Opens.range_ι]; rfl
  let l : Z.left ⟶ U := IsOpenImmersion.lift U.ι Z.hom hZ
  have hl : l ≫ U.ι = Z.hom := IsOpenImmersion.lift_fac _ _ _
  let t : Spec (.of Ω) ⟶ U := ExposeV.FEt.fiberPoint Ω z₁ ≫ l
  have ht : t ≫ U.ι = s := by
    rw [Category.assoc, hl]
    exact ExposeV.FEt.fiberPoint_comp Ω z₁
  let Z₀ : FEt U := (FEt.pullback U.ι).obj Z
  have : Surjective (ExposeV.FEt.proj U.ι Z) := ⟨fun z ↦ by
    let r : Z.left ⟶ pullback Z.hom U.ι := pullback.lift (𝟙 _) l (by rw [Category.id_comp, hl])
    have hr : r ≫ pullback.fst Z.hom U.ι = 𝟙 _ := pullback.lift_fst _ _ _
    refine ⟨r z, ?_⟩
    change (r ≫ pullback.fst Z.hom U.ι) z = z
    rw [hr]
    rfl⟩
  have : IsOpenImmersion (ExposeV.FEt.proj U.ι Z) :=
    inferInstanceAs (IsOpenImmersion (pullback.fst Z.hom U.ι))
  have : IsIso (ExposeV.FEt.proj U.ι Z) :=
    (isIso_iff_isOpenImmersion_and_surjective _).mpr ⟨inferInstance, inferInstance⟩
  have : ConnectedSpace Z₀.left :=
    (Scheme.homeoOfIso (asIso (ExposeV.FEt.proj U.ι Z))).symm.surjective.connectedSpace
      (Scheme.homeoOfIso (asIso (ExposeV.FEt.proj U.ι Z))).symm.continuous
  have : PreGaloisCategory.IsConnected Z₀ := ExposeV.FEt.isConnected_of_connectedSpace Z₀
  obtain ⟨x₁, hx₁⟩ := exists_fiberPoint_comp_proj U.ι ht z₁
  obtain ⟨x₂, hx₂⟩ := exists_fiberPoint_comp_proj U.ι ht z₂
  obtain ⟨σ, hσ⟩ := MulAction.exists_smul_eq (Aut (FEt.fiber Ω t)) x₁ x₂
  refine ⟨piMap U.ι ht σ, ExposeV.FEt.fiber_ext_point Ω ?_⟩
  rw [fiberPoint_piMap_smul U.ι ht σ hx₁, ← hx₂]
  exact congrArg (fun x ↦ ExposeV.FEt.fiberPoint Ω x ≫ ExposeV.FEt.proj U.ι Z) hσ

/-- The geometric point of `X` over `s` given by a morphism `x : Spec Ω ⟶ X`. -/
noncomputable def fiberMk {s : Spec (.of Ω) ⟶ S} (X : FEt S) (x : Spec (.of Ω) ⟶ X.left)
    (hx : x ≫ X.hom = s) : (FEt.fiber Ω s).obj X :=
  (ExposeV.FEt.fiberEquiv Ω s X).symm (Over.homMk x hx)

@[simp]
lemma fiberPoint_fiberMk {s : Spec (.of Ω) ⟶ S} (X : FEt S) (x : Spec (.of Ω) ⟶ X.left)
    (hx : x ≫ X.hom = s) : ExposeV.FEt.fiberPoint Ω (fiberMk X x hx) = x :=
  ExposeV.pointOfIso_toEquiv_symm _ _

/-- Let `Z` be an étale covering of `S` whose components are open. Two geometric points of `Z` over
`s` are conjugate under `π₁(S, s)` if and only if they lie in the same connected component. -/
theorem exists_smul_eq_iff [IsSepClosed Ω] {s : Spec (.of Ω) ⟶ S} (Z : FEt S)
    [LocallyConnectedSpace Z.left] (z₁ z₂ : (FEt.fiber Ω s).obj Z) :
    (∃ σ : etaleFundamentalGroup Ω s, σ • z₁ = z₂) ↔
      (ConnectedComponents.mk (centre (ExposeV.FEt.fiberPoint Ω z₁)) :
        ConnectedComponents Z.left) =
        ConnectedComponents.mk (centre (ExposeV.FEt.fiberPoint Ω z₂)) := by
  let U : Z.left.Opens := ⟨connectedComponent (centre (ExposeV.FEt.fiberPoint Ω z₁)),
    isOpen_connectedComponent⟩
  have hU : IsClosed (U : Set Z.left) := isClosed_connectedComponent
  have : ConnectedSpace U :=
    _root_.isConnected_iff_connectedSpace.mp isConnected_connectedComponent
  let W : FEt S := ExposeV.FEt.restrict Z U hU
  let ι : W ⟶ Z := ExposeV.FEt.restrictι Z U hU
  have hlift (z : (FEt.fiber Ω s).obj Z) (hz : centre (ExposeV.FEt.fiberPoint Ω z) ∈ U) :
      ∃ w, (FEt.fiber Ω s).map ι w = z := by
    have hr : Set.range (ExposeV.FEt.fiberPoint Ω z) ⊆ Set.range U.ι := by
      rw [Scheme.Opens.range_ι]
      rintro _ ⟨x, rfl⟩
      rw [apply_eq_centre]
      exact hz
    obtain ⟨l, hl⟩ : ∃ l : Spec (.of Ω) ⟶ U, l ≫ U.ι = ExposeV.FEt.fiberPoint Ω z :=
      ⟨IsOpenImmersion.lift U.ι (ExposeV.FEt.fiberPoint Ω z) hr, IsOpenImmersion.lift_fac _ _ _⟩
    refine ⟨fiberMk W l ?_, ExposeV.FEt.fiber_ext_point Ω ?_⟩
    · refine (Category.assoc l U.ι Z.hom).symm.trans ?_
      rw [hl]
      exact ExposeV.FEt.fiberPoint_comp Ω z
    · rw [ExposeV.FEt.fiberPoint_map]
      exact (congrArg (fun v : Spec (.of Ω) ⟶ U ↦ v ≫ U.ι) (fiberPoint_fiberMk W l _)).trans hl
  obtain ⟨w₁, hw₁⟩ := hlift z₁ mem_connectedComponent
  rw [eq_comm (b := ConnectedComponents.mk (centre (ExposeV.FEt.fiberPoint Ω z₂))),
    ConnectedComponents.coe_eq_coe']
  constructor
  · rintro ⟨σ, rfl⟩
    rw [← hw₁, fiberPoint_smul_map, hw₁]
    have hmem (v : Spec (.of Ω) ⟶ U) : centre (v ≫ U.ι) ∈ U := by
      rw [centre_comp]
      exact (centre v).2
    exact hmem (ExposeV.FEt.fiberPoint Ω (σ • w₁))
  · intro h
    obtain ⟨w₂, hw₂⟩ := hlift z₂ h
    have : ConnectedSpace W.left := ‹ConnectedSpace U›
    obtain ⟨σ, hσ⟩ := exists_smul_eq_of_connectedSpace W w₁ w₂
    exact ⟨σ, by rw [← hw₁, mulAction_naturality, hσ, hw₂]⟩

/-- V.7, with free base points: if `q : S' ⟶ S` is an étale covering and `q ∘ t = s`, then
`π₁(q) : π₁(S', t) → π₁(S, s)` is injective, with image the stabilizer of the point `t` of the fibre
of `S'` over `s`. -/
theorem injective_piMap_and_range_eq_stabilizer {S' : Scheme.{u}} (q : S' ⟶ S)
    (hq : finiteEtaleHom q) {t : Spec (.of Ω) ⟶ S'} {s : Spec (.of Ω) ⟶ S} (h : t ≫ q = s)
    (z : (FEt.fiber Ω s).obj (MorphismProperty.Over.mk ⊤ q hq))
    (hz : ExposeV.FEt.fiberPoint Ω z = t) :
    Function.Injective (piMap q h) ∧
      (piMap q h).range = MulAction.stabilizer (etaleFundamentalGroup Ω s) z := by
  subst h
  have hz' : z = ExposeV.FEt.coveringPoint Ω q hq t := ExposeV.FEt.fiber_ext_point Ω
    (hz.trans (ExposeV.FEt.fiberPoint_coveringPoint Ω q hq t).symm)
  rw [hz', piMap_rfl]
  exact etaleFundamentalGroup.injective_map_and_range_eq_stabilizer Ω q hq t

end SGA.SGA1.ExposeIX
