/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import Mathlib.CategoryTheory.Galois.Full
import SGA.SGA1.ExposeIX.DescentPresentation
import SGA.SGA1.ExposeIX.FiniteEtaleDescentDiagram
import SGA.SGA1.ExposeV.FundamentalGroupBasePoint
import SGA.SGA1.ExposeV.MultiGaloisLocallyConnected

/-!
# SGA 1, IX.5: geometric points in the connected components

A scheme `T` is a *sum of connected schemes* if its connected components are open, that is, if
`ConnectedComponents T` is discrete (for example if `T` is locally noetherian). The category of
étale coverings of `T` is then a multi-Galois category (V.9). IX.5 chooses a geometric point in
every component. This file puts this into the form used in `DescentPresentation`:

* `ComponentPoints T E`: a family of geometric points of `T`, indexed by `E`, with exactly one point
  in every connected component;
* `ComponentPoints.isMultiFiber`: the fibre functors at these points make the category of étale
  coverings of `T` a multi-Galois category (`IsMultiFiber`);
* `ComponentPoints.surjective_autMap`, `ComponentPoints.injective_autMap`: for the group `π_{t}`
  attached to a point of a component it does not matter whether one uses the étale coverings of
  `T`, as SGA does here, or those of the component;
* `ComponentPoints.nonempty_iso_fiber`: there is a path between two geometric points of the same
  component.
-/

universe u v₁ v₂ u₁ u₂ w

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry PreGaloisCategory

namespace SGA.SGA1.ExposeIX

open ExposeV (FEt finiteEtaleHom)

/-- Let `L ⊣ R` be an adjunction whose unit is an isomorphism. Then every automorphism of `R ⋙ F`
comes from an automorphism of `F`. -/
lemma surjective_autMap_of_adjunction {C : Type u₁} [Category.{v₁} C] {C' : Type u₂}
    [Category.{v₂} C'] {L : C' ⥤ C} {R : C ⥤ C'} (adj : L ⊣ R) [IsIso adj.unit]
    (F : C' ⥤ FintypeCat.{w}) : Function.Surjective (autMap R F) := by
  intro σ
  let e : F ≅ L ⋙ R ⋙ F := Functor.isoWhiskerRight (asIso adj.unit) F
  have key (X : C) : F.map (adj.unit.app (R.obj X)) ≫ σ.hom.app (L.obj (R.obj X)) ≫
      e.inv.app (R.obj X) = σ.hom.app X := by
    have h1 : F.map (adj.unit.app (R.obj X)) ≫ F.map (R.map (adj.counit.app X)) = 𝟙 _ := by
      rw [← F.map_comp, adj.right_triangle_components]
      exact F.map_id _
    have h3 : F.map (adj.unit.app (R.obj X)) ≫ e.inv.app (R.obj X) = 𝟙 _ :=
      e.hom_inv_id_app (R.obj X)
    have h2 : e.inv.app (R.obj X) = F.map (R.map (adj.counit.app X)) := by
      have : IsIso (F.map (adj.unit.app (R.obj X))) := inferInstance
      rw [← cancel_epi (F.map (adj.unit.app (R.obj X))), h1, h3]
    have h4 : F.map (R.map (adj.counit.app X)) ≫ σ.hom.app X =
        σ.hom.app (L.obj (R.obj X)) ≫ F.map (R.map (adj.counit.app X)) :=
      σ.hom.naturality (adj.counit.app X)
    rw [h2, ← h4, ← Category.assoc, h1]
    exact Category.id_comp _
  refine ⟨e ≪≫ Functor.isoWhiskerLeft L σ ≪≫ e.symm, ?_⟩
  ext X x
  exact ConcreteCategory.congr_hom (key X) x

/-- Let `L ⊣ R` be an adjunction whose unit is an isomorphism. Then an automorphism of `F` is
determined by the automorphism of `R ⋙ F` it induces. -/
lemma injective_autMap_of_adjunction {C : Type u₁} [Category.{v₁} C] {C' : Type u₂}
    [Category.{v₂} C'] {L : C' ⥤ C} {R : C ⥤ C'} (adj : L ⊣ R) [IsIso adj.unit]
    (F : C' ⥤ FintypeCat.{w}) : Function.Injective (autMap R F) := by
  intro σ τ h
  ext Y y
  have h1 : σ.hom.app (R.obj (L.obj Y)) = τ.hom.app (R.obj (L.obj Y)) :=
    congrArg (fun ρ : Aut (R ⋙ F) ↦ ρ.hom.app (L.obj Y)) h
  have h2 (ρ : Aut F) : ρ.hom.app Y =
      F.map (adj.unit.app Y) ≫ ρ.hom.app (R.obj (L.obj Y)) ≫ inv (F.map (adj.unit.app Y)) := by
    rw [← Category.assoc, IsIso.eq_comp_inv]
    exact (ρ.hom.naturality (adj.unit.app Y)).symm
  rw [h2 σ, h2 τ, h1]

section Pi

variable {C : Type u₁} [Category.{v₁} C] {E : Type*} {B : E → Type u₂} [∀ i, Category.{v₂} (B i)]
  [∀ i, GaloisCategory (B i)] (R : ∀ i, C ⥤ B i) (G : ∀ i, B i ⥤ FintypeCat.{w})
  [∀ i, FiberFunctor (G i)] {F : E → C ⥤ FintypeCat.{w}} (e : ∀ i, R i ⋙ G i ≅ F i)

omit [∀ i, GaloisCategory (B i)] [∀ i, FiberFunctor (G i)] in
/-- The actions of `Aut (G i)` and of `Aut (F i)`, compared. -/
lemma conjAut_autMap_smul (i : E) (τ : Aut (G i)) (Y : C) (y : (G i).obj ((R i).obj Y)) :
    (e i).conjAut (autMap (R i) (G i) τ) • (e i).hom.app Y y = (e i).hom.app Y (τ • y) := by
  change ((e i).conjAut (autMap (R i) (G i) τ)).hom.app Y ((e i).hom.app Y y) = _
  rw [Iso.conjAut_hom, Iso.conj_apply]
  simp [mulAction_def]

include e in
/-- A product of Galois categories is a multi-Galois category. -/
theorem isMultiFiber_of_pi (hfaith : (Functor.pi' R).Faithful) (hfull : (Functor.pi' R).Full)
    (hess : (Functor.pi' R).EssSurj) (hsurj : ∀ i, Function.Surjective (autMap (R i) (G i))) :
    IsMultiFiber F := by
  have hinj (i : E) (Y : C) : Function.Injective ((e i).hom.app Y) :=
    Function.LeftInverse.injective (g := (e i).inv.app Y) fun x ↦ by simp
  have hsec (i : E) (Y : C) (y : (F i).obj Y) : (e i).hom.app Y ((e i).inv.app Y y) = y := by simp
  refine ⟨⟨⟨fun {Y Z f g} h ↦ hfaith.map_injective (funext fun i ↦ ?_)⟩, fun {Y Z} h hh ↦ ?_⟩,
    fun T _ _ hT ↦ ?_⟩
  · apply (G i).map_injective
    refine FintypeCat.hom_ext _ _ fun y ↦ hinj i Z ?_
    have n1 := NatTrans.naturality_apply (e i).hom f y
    have n2 := NatTrans.naturality_apply (e i).hom g y
    rw [h i] at n1
    exact n1.trans n2.symm
  · have hloc (i : E) : ∃ f : (R i).obj Y ⟶ (R i).obj Z, ∀ y,
        (e i).hom.app Z ((G i).map f y) = h i ((e i).hom.app Y y) := by
      let m : (functorToAction (G i)).obj ((R i).obj Y) ⟶
          (functorToAction (G i)).obj ((R i).obj Z) :=
        { hom := FintypeCat.homMk fun y ↦ (e i).inv.app Z (h i ((e i).hom.app Y y))
          comm := fun τ ↦ by
            refine FintypeCat.hom_ext _ _ fun y ↦ hinj i Z ?_
            change (e i).hom.app Z ((e i).inv.app Z (h i ((e i).hom.app Y (τ • y)))) =
              (e i).hom.app Z (τ • (e i).inv.app Z (h i ((e i).hom.app Y y)))
            refine (hsec i Z _).trans (Eq.trans ?_ (conjAut_autMap_smul R G e i τ Z _))
            refine (congrArg (h i) (conjAut_autMap_smul R G e i τ Y y).symm).trans ?_
            rw [hh, hsec] }
      obtain ⟨f, hf⟩ := (functorToAction (G i)).map_surjective m
      refine ⟨f, fun y ↦ ?_⟩
      have h1 : (G i).map f = m.hom := congrArg Action.Hom.hom hf
      rw [h1]
      exact hsec i Z _
    choose f hf using hloc
    obtain ⟨φ, hφ⟩ := hfull.map_surjective (X := Y) (Y := Z) f
    refine ⟨φ, fun i y ↦ ?_⟩
    have hi : (R i).map φ = f i := congrFun hφ i
    have n := NatTrans.naturality_apply (e i).hom φ ((e i).inv.app Y y)
    have h1 := hf i ((e i).inv.app Y y)
    rw [hsec] at h1
    have h2 : (e i).hom.app Z ((G i).map ((R i).map φ) ((e i).inv.app Y y)) =
        (F i).map φ ((e i).hom.app Y ((e i).inv.app Y y)) := n
    rw [hsec, hi, h1] at h2
    exact h2.symm
  · -- the group `Aut (G i)` acts on `T i` through `Aut (F i)`
    let c (i : E) : Aut (G i) →* Aut (F i) := (e i).conjAut.toMonoidHom.comp (autMap (R i) (G i))
    have hc (i : E) : Continuous (c i) := (continuous_conjAut _).comp (continuous_autMap _ _)
    have hloc (i : E) : ∃ (Z : B i) (b : (G i).obj Z ≃ T i),
        ∀ (τ : Aut (G i)) y, b (τ • y) = c i τ • b y := by
      let _ : MulAction (Aut (G i)) (T i) := MulAction.compHom (T i) (c i)
      exact exists_fiber_equiv (G i) (T i) fun x ↦ (hT i x).preimage (hc i)
    choose Z b hb using hloc
    let Y := (Functor.pi' R).objPreimage Z
    let θ : (Functor.pi' R).obj Y ≅ Z := (Functor.pi' R).objObjPreimageIso Z
    let θ' (i : E) : (R i).obj Y ≅ Z i := (Pi.eval B i).mapIso θ
    refine ⟨Y, fun i ↦ ((FintypeCat.equivEquivIso.symm ((e i).symm.app Y)).trans
      (FintypeCat.equivEquivIso.symm ((G i).mapIso (θ' i)))).trans (b i), fun i σ y ↦ ?_⟩
    obtain ⟨σ', rfl⟩ := (e i).conjAut.surjective σ
    obtain ⟨τ, rfl⟩ := hsurj i σ'
    change b i ((G i).map (θ' i).hom ((e i).inv.app Y (c i τ • y))) =
      c i τ • b i ((G i).map (θ' i).hom ((e i).inv.app Y y))
    rw [← hb]
    congr 1
    have h1 : (e i).inv.app Y (c i τ • y) = τ • (e i).inv.app Y y := by
      apply hinj i Y
      rw [hsec, ← conjAut_autMap_smul R G e, hsec]
      rfl
    rw [h1]
    exact (NatTrans.naturality_apply τ.hom (θ' i).hom _).symm

end Pi

section Restriction

variable {T : Scheme.{u}} (U : T.Opens) (hU : IsClosed (U : Set T))

include hU in
lemma finiteEtaleHom_ι : finiteEtaleHom U.ι := by
  have : IsClosedImmersion U.ι := IsClosedImmersion.of_isPreimmersion _ (by
    rw [Scheme.Opens.range_ι]
    exact hU)
  exact ⟨inferInstance, inferInstance⟩

include hU in
/-- For `U` open and closed in `T`, the restriction of étale coverings to `U` has a left adjoint
whose unit is an isomorphism (extension by the empty covering). -/
lemma exists_adjunction_restrict : ∃ (L : FEt U ⥤ FEt T)
    (adj : L ⊣ ExposeV.FEt.pullback U.ι), IsIso adj.unit := by
  have hf := finiteEtaleHom_ι U hU
  let L := MorphismProperty.Over.map (P := finiteEtaleHom) ⊤ hf
  let adj : L ⊣ ExposeV.FEt.pullback U.ι := MorphismProperty.Over.mapPullbackAdj _ ⊤ U.ι hf trivial
  have : L.Faithful := ⟨fun {A B f g} h ↦ by
    ext
    exact congrArg (fun φ ↦ φ.left) h⟩
  have : L.Full := ⟨fun {A B} φ ↦ by
    have hw : φ.left ≫ B.hom = A.hom := by
      have h1 : φ.left ≫ B.hom ≫ U.ι = A.hom ≫ U.ι := MorphismProperty.Over.w φ
      exact (cancel_mono U.ι).mp ((Category.assoc _ _ _).trans h1)
    exact ⟨MorphismProperty.Over.homMk φ.left hw, by ext; rfl⟩⟩
  exact ⟨L, adj, inferInstance⟩

include hU in
/-- For `U` open and closed in `T`, the automorphisms of a fibre functor of the étale coverings of
`T` that only depends on the restriction to `U` come from automorphisms of the fibre functor of the
étale coverings of `U`. -/
lemma surjective_autMap_restrict (F : FEt U ⥤ FintypeCat.{w}) :
    Function.Surjective (autMap (ExposeV.FEt.pullback U.ι) F) := by
  obtain ⟨L, adj, _⟩ := exists_adjunction_restrict U hU
  exact surjective_autMap_of_adjunction adj F

include hU in
/-- For `U` open and closed in `T`, an automorphism of a fibre functor of the étale coverings of `U`
is determined by its action on the restrictions of étale coverings of `T`. -/
lemma injective_autMap_restrict (F : FEt U ⥤ FintypeCat.{w}) :
    Function.Injective (autMap (ExposeV.FEt.pullback U.ι) F) := by
  obtain ⟨L, adj, _⟩ := exists_adjunction_restrict U hU
  exact injective_autMap_of_adjunction adj F

end Restriction

/-- The point of `T` at which a geometric point is centred. -/
noncomputable def centre {T : Scheme.{u}} {Ω : Type u} [Field Ω] (t : Spec (.of Ω) ⟶ T) : T :=
  t (show Spec (.of Ω) from IsLocalRing.closedPoint Ω)

lemma apply_eq_centre {T : Scheme.{u}} {Ω : Type u} [Field Ω] (t : Spec (.of Ω) ⟶ T)
    (z : Spec (.of Ω)) : t z = centre t :=
  congrArg t (Subsingleton.elim (α := PrimeSpectrum Ω) _ _)

lemma centre_comp {T T' : Scheme.{u}} {Ω : Type u} [Field Ω] (t : Spec (.of Ω) ⟶ T) (f : T ⟶ T') :
    centre (t ≫ f) = f (centre t) :=
  Scheme.Hom.comp_apply t f _

/-- IX.5: a geometric point in every connected component of `T` (exactly one, for every component).
The index set `E` plays the role of the set of connected components. -/
structure ComponentPoints (T : Scheme.{u}) (E : Type u) where
  /-- the field of the geometric point -/
  Ω : E → Type u
  [field : ∀ i, Field (Ω i)]
  [isSepClosed : ∀ i, IsSepClosed (Ω i)]
  /-- the geometric point -/
  pt (i : E) : Spec (CommRingCat.of (Ω i)) ⟶ T
  bijective : Function.Bijective fun i ↦
    (ConnectedComponents.mk (centre (pt i)) : ConnectedComponents T)

namespace ComponentPoints

attribute [instance] field isSepClosed

variable {T : Scheme.{u}} {E : Type u} (p : ComponentPoints T E)

/-- The component of the geometric point `pt i`. -/
noncomputable def comp (i : E) : ConnectedComponents T :=
  ConnectedComponents.mk (centre (p.pt i))

/-- The fibre functors of the étale coverings of `T` at the chosen geometric points. -/
noncomputable abbrev fiber (i : E) : FEt T ⥤ FintypeCat.{u} := ExposeV.FEt.fiber (p.Ω i) (p.pt i)

lemma centre_geometricPointAt (T : Scheme.{u}) (x : T) :
    centre (ExposeV.geometricPointAt T x) = x := by
  rw [ExposeV.geometricPointAt, centre_comp]
  exact Scheme.fromSpecResidueField_apply x _

/-- Every scheme has geometric points in all its components. -/
theorem nonempty (T : Scheme.{u}) : Nonempty (ComponentPoints T (ConnectedComponents T)) := by
  choose x hx using ConnectedComponents.surjective_coe (α := T)
  have h (c : ConnectedComponents T) : (ConnectedComponents.mk
      (centre (ExposeV.geometricPointAt T (x c))) : ConnectedComponents T) = c := by
    rw [centre_geometricPointAt]
    exact hx c
  exact ⟨{ Ω := fun c ↦ AlgebraicClosure (T.residueField (x c))
           pt := fun c ↦ ExposeV.geometricPointAt T (x c)
           bijective := ⟨fun c c' hc ↦ (h c).symm.trans (hc.trans (h c')), fun c ↦ ⟨c, h c⟩⟩ }⟩

section Opens

variable [DiscreteTopology (ConnectedComponents T)]

/-- The component of the geometric point `pt i`, as an open subscheme. -/
noncomputable def opens (i : E) : T.Opens :=
  ⟨ConnectedComponents.mk ⁻¹' {p.comp i},
    (isOpen_discrete _).preimage ConnectedComponents.continuous_coe⟩

lemma isClosed_opens (i : E) : IsClosed (p.opens i : Set T) :=
  (isClosed_discrete {p.comp i}).preimage ConnectedComponents.continuous_coe

lemma iSup_opens : iSup p.opens = ⊤ := by
  ext x
  simp only [TopologicalSpace.Opens.coe_iSup, Set.mem_iUnion, TopologicalSpace.Opens.coe_top,
    Set.mem_univ, iff_true]
  obtain ⟨i, hi⟩ := p.bijective.2 (ConnectedComponents.mk x)
  exact ⟨i, hi.symm⟩

lemma pairwise_disjoint_opens : Pairwise (Function.onFun Disjoint p.opens) := by
  intro i j hij
  rw [Function.onFun, disjoint_iff]
  ext x
  simp only [TopologicalSpace.Opens.coe_inf, Set.mem_inter_iff, TopologicalSpace.Opens.coe_bot,
    Set.mem_empty_iff_false, iff_false, not_and]
  intro hi hj
  exact hij (p.bijective.1 (Eq.trans (Set.mem_singleton_iff.mp hi).symm
    (Set.mem_singleton_iff.mp hj)))

instance (i : E) : ConnectedSpace (p.opens i) := by
  have h : (p.opens i : Set T) = connectedComponent (centre (p.pt i)) :=
    connectedComponents_preimage_singleton
  have := isConnected_connectedComponent (x := centre (p.pt i))
  rw [← h] at this
  exact _root_.isConnected_iff_connectedSpace.mp this

/-- A geometric point of `T` in the component of `pt i`, as a point of the open subscheme. -/
noncomputable def liftPoint (i : E) {Ω : Type u} [Field Ω] (t : Spec (.of Ω) ⟶ T)
    (ht : ConnectedComponents.mk (centre t) = p.comp i) :
    Spec (.of Ω) ⟶ p.opens i :=
  IsOpenImmersion.lift (p.opens i).ι t (by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨x, rfl⟩
    rw [apply_eq_centre]
    exact ht)

lemma liftPoint_ι (i : E) {Ω : Type u} [Field Ω] (t : Spec (.of Ω) ⟶ T)
    (ht : ConnectedComponents.mk (centre t) = p.comp i) :
    p.liftPoint i t ht ≫ (p.opens i).ι = t :=
  IsOpenImmersion.lift_fac _ _ _

/-- The fibre functor at a geometric point of a component only depends on the restriction to the
component. -/
noncomputable def restrictFiberIso (i : E) {Ω : Type u} [Field Ω] (t : Spec (.of Ω) ⟶ T)
    (ht : ConnectedComponents.mk (centre t) = p.comp i) :
    ExposeV.FEt.pullback (p.opens i).ι ⋙ ExposeV.FEt.fiber Ω (p.liftPoint i t ht) ≅
      ExposeV.FEt.fiber Ω t :=
  ExposeV.FEt.pullbackFiberIso Ω _ _ ≪≫ ExposeV.FEt.fiberCongr Ω (p.liftPoint_ι i t ht)

/-- IX.5: there is a "class of paths" between two geometric points of the same component. -/
theorem nonempty_iso_fiber (i : E) {Ω : Type u} [Field Ω] [IsSepClosed Ω] (t : Spec (.of Ω) ⟶ T)
    (ht : ConnectedComponents.mk (centre t) = p.comp i) :
    Nonempty (ExposeV.FEt.fiber Ω t ≅ p.fiber i) := by
  obtain ⟨γ⟩ := ExposeV.etalePaths.nonempty Ω (p.Ω i) (p.liftPoint i t ht)
    (p.liftPoint i (p.pt i) rfl)
  exact ⟨(p.restrictFiberIso i t ht).symm ≪≫ Functor.isoWhiskerLeft _ γ ≪≫
    p.restrictFiberIso i (p.pt i) rfl⟩

/-- The restriction of étale coverings to a component, with the fibre functor at the chosen
point. -/
noncomputable abbrev localFiber (i : E) : FEt (p.opens i) ⥤ FintypeCat.{u} :=
  ExposeV.FEt.fiber (p.Ω i) (p.liftPoint i (p.pt i) rfl)

/-- The identification of the fibre functor at `pt i` with the fibre functor of the component. -/
noncomputable def localIso (i : E) :
    ExposeV.FEt.pullback (p.opens i).ι ⋙ p.localFiber i ≅ p.fiber i :=
  p.restrictFiberIso i (p.pt i) rfl

/-- IX.5: the group `π_{t}` attached to the geometric point of a component of `T` (the automorphisms
of the fibre functor of the étale coverings of `T`) is the fundamental group of the component:
surjectivity. -/
theorem surjective_autMap (i : E) :
    Function.Surjective (autMap (ExposeV.FEt.pullback (p.opens i).ι) (p.localFiber i)) :=
  surjective_autMap_restrict _ (p.isClosed_opens i) _

/-- IX.5: the group `π_{t}` attached to the geometric point of a component of `T` (the automorphisms
of the fibre functor of the étale coverings of `T`) is the fundamental group of the component:
injectivity. -/
theorem injective_autMap (i : E) :
    Function.Injective (autMap (ExposeV.FEt.pullback (p.opens i).ι) (p.localFiber i)) :=
  injective_autMap_restrict _ (p.isClosed_opens i) _

/-- IX.5, V.9: the étale coverings of a sum of connected schemes form a multi-Galois category, with
the fibre functors at one geometric point of every component. -/
theorem isMultiFiber : IsMultiFiber p.fiber :=
  isMultiFiber_of_pi (fun i ↦ ExposeV.FEt.pullback (p.opens i).ι) p.localFiber p.localIso
    (ExposeV.FEt.restrictFamily_faithful p.iSup_opens)
    (ExposeV.FEt.restrictFamily_full p.iSup_opens p.pairwise_disjoint_opens)
    (ExposeV.FEt.restrictFamily_essSurj_of_pairwise_disjoint p.iSup_opens
      p.pairwise_disjoint_opens) p.surjective_autMap

/-- The index of the component that contains a point. -/
noncomputable def index (x : T) : E := (p.bijective.2 (ConnectedComponents.mk x)).choose

omit [DiscreteTopology (ConnectedComponents T)] in
lemma comp_index (x : T) : p.comp (p.index x) = ConnectedComponents.mk x :=
  (p.bijective.2 (ConnectedComponents.mk x)).choose_spec

omit [DiscreteTopology (ConnectedComponents T)] in
lemma index_eq {x y : T}
    (h : (ConnectedComponents.mk x : ConnectedComponents T) = ConnectedComponents.mk y) :
    p.index x = p.index y :=
  p.bijective.1 ((p.comp_index x).trans (h.trans (p.comp_index y).symm))

omit [DiscreteTopology (ConnectedComponents T)] in
lemma mk_centre_index (x : T) :
    (ConnectedComponents.mk (centre (p.pt (p.index x))) : ConnectedComponents T) =
      ConnectedComponents.mk x :=
  p.comp_index x

end Opens

end ComponentPoints

end SGA.SGA1.ExposeIX
