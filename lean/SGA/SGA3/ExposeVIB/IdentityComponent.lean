/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.GroupScheme.GroupFunctor
import SGA.SGA3.ExposeVIA.DenseOpen
import SGA.SGA3.ExposeVIB.Fibres
import StacksFrontier.AlgebraicGeometry.MoreMorphisms.ConnectedComponentSection.BaseChange
import StacksFrontier.AlgebraicGeometry.MoreMorphisms.ConnectedComponentSection.GroupScheme

/-!
# SGA 3, Exposé VI_B, 3.1–3.4: the identity component of a group scheme

Let `G` be a group scheme over `S`. Stacks' `GroupScheme.neutralLocus G` is the union of the connected
components of the neutral elements of the fibres of `G` (SGA writes it `G⁰` with a line below).

* 3.1, 3.4: `neutralSubgroup G` is the subgroup functor `G⁰` of `G`: its points are the points of `G`
  with values in `neutralLocus G`. (SGA also considers group functors whose fibres are schemes.)
* 3.3: the formation of `G⁰` commutes with base change.
* 3.2 (ii) b): for a subgroup `G ⊂ G'` given by an immersion, `G'⁰ ⊂ G` implies `G⁰ = G'⁰`
  (`image_neutralLocus_eq_of_subset`).
* 3.4: if `neutralLocus G` is open, it represents `G⁰`.
* 3.10.1: an open subgroup scheme contains `neutralLocus G`, and on each fibre the connected
  component of the unit in the open subgroup is that of `G`
  (`connectedComponentIn_eq_connectedComponent`), which is `G⁰ = H⁰`. (SGA assumes that the fibres
  of `G` are locally of finite type. This is not needed.)
-/

set_option backward.isDefEq.respectTransparency.types false

universe u

open CategoryTheory Limits Opposite AlgebraicGeometry AlgebraicGeometry.GroupScheme MonoidalCategory
open CartesianMonoidalCategory MonObj Topology

namespace SGA.SGA3.ExposeVIB

/-- The square of the second projections `Z × T ⟶ T` and `Z × Y ⟶ Y` is cartesian. -/
lemma isPullback_whiskerLeft_snd_left {S : Scheme.{u}} (Z : Over S) {T Y : Over S} (a : T ⟶ Y) :
    IsPullback (Z ◁ a).left (snd Z T).left (snd Z Y).left a.left := by
  have : IsPullback (Z ◁ a) (snd Z T) (snd Z Y) a := by
    refine IsPullback.of_isLimit' ⟨whiskerLeft_snd _ _⟩ (PullbackCone.IsLimit.mk _
      (fun s ↦ lift (s.fst ≫ fst Z Y) s.snd) (fun s ↦ ?_) (fun s ↦ lift_snd _ _)
      (fun s m h₁ h₂ ↦ ?_))
    · refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
      · rw [Category.assoc, whiskerLeft_fst, lift_fst]
      · rw [Category.assoc, whiskerLeft_snd, lift_snd_assoc, s.condition]
    · refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
      · rw [lift_fst, ← h₁, Category.assoc, whiskerLeft_fst]
      · rw [h₂, lift_snd]
  exact this.map (Over.forget _)

section Field

variable {k : Type u} [Field k] (G : Grp (Over (Spec (.of k))))

/-- The connected component of the neutral element is stable under multiplication. -/
lemma mul_mem_connectedComponent (p : (G.X ⊗ G.X).left)
    (h₁ : (fst G.X G.X).left p ∈ connectedComponent (identityPoint k G))
    (h₂ : (snd G.X G.X).left p ∈ connectedComponent (identityPoint k G)) :
    (fst G.X G.X * snd G.X G.X).left p ∈ connectedComponent (identityPoint k G) := by
  let j : (ExposeVIA.neutralComponent G).carrier.X ⟶ G.X := (ExposeVIA.neutralComponent G).ι.hom.hom
  have hj : IsMonHom j := inferInstanceAs (IsMonHom (ExposeVIA.neutralComponent G).ι.hom.hom)
  have hjr : Set.range j.left = connectedComponent (identityPoint k G) :=
    ExposeVIA.range_neutralComponent G
  rw [← hjr] at h₁ h₂ ⊢
  obtain ⟨a, ha⟩ := h₁
  obtain ⟨b, hb⟩ := h₂
  obtain ⟨q, -, hq⟩ := AlgebraicGeometry.Scheme.exists_preimage_of_isPullback
    (isPullback_fst_left j G.X) a p ha
  have hqb : (snd _ G.X).left q = j.left b := by
    rw [hb, ← hq, ← Scheme.Hom.comp_apply, ← Over.comp_left, whiskerRight_snd]
  obtain ⟨r, hr, -⟩ := AlgebraicGeometry.Scheme.exists_preimage_of_isPullback
    (isPullback_whiskerLeft_snd_left (ExposeVIA.neutralComponent G).carrier.X j) q b hqb
  refine ⟨(fst _ _ * snd _ _ : (ExposeVIA.neutralComponent G).carrier.X ⊗ _ ⟶ _).left r, ?_⟩
  rw [← hq, ← hr, ← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply,
    ← Over.comp_left, ← Over.comp_left, ← Over.comp_left]
  congr 3
  rw [MonObj.mul_comp, MonObj.comp_mul, MonObj.comp_mul, whiskerRight_fst,
    whiskerRight_snd, whiskerLeft_fst_assoc, whiskerLeft_snd]

/-- The connected component of the neutral element is stable under inversion. -/
lemma inv_mem_connectedComponent (x : G.X.left) (h : x ∈ connectedComponent (identityPoint k G)) :
    (ι[G.X] : G.X ⟶ G.X).left x ∈ connectedComponent (identityPoint k G) := by
  refine (isPreconnected_connectedComponent.image _
    (ι[G.X] : G.X ⟶ G.X).left.continuous.continuousOn).subset_connectedComponent
      ⟨identityPoint k G, mem_connectedComponent, ?_⟩ ⟨x, h, rfl⟩
  change (ι[G.X] : G.X ⟶ G.X).left (pt η[G.X]) = pt η[G.X]
  rw [← pt_comp]
  congr 1
  have h1 : (η[G.X] : 𝟙_ _ ⟶ G.X) = 1 := by rw [Hom.one_def, toUnit_unit, Category.id_comp]
  rw [h1, ← Hom.inv_def, inv_one]

end Field

variable {S : Scheme.{u}} (G : Over S) [GrpObj G]

/-- The unit section of a base change. -/
lemma one_left_comp_fst {S' : Scheme.{u}} (f : S' ⟶ S) :
    (η[(Over.pullback f).obj G] : 𝟙_ (Over S') ⟶ _).left ≫ pullback.fst G.hom f =
      f ≫ (η[G] : 𝟙_ (Over S) ⟶ G).left := by
  have h1 : (η[(Over.pullback f).obj G] : 𝟙_ (Over S') ⟶ _) = 1 := by
    rw [Hom.one_def, toUnit_unit, Category.id_comp]
  have h2 := congrArg (·.left) (map_one (pointsMulEquiv f G (𝟙_ (Over S'))))
  rw [← h1] at h2
  have h3 := pointsMulEquiv_apply_left f G (𝟙_ (Over S')) η[(Over.pullback f).obj G]
  rw [h3] at h2
  refine h2.trans ?_
  rw [Hom.one_def, Over.comp_left, toUnit_left_eq]
  congr 1

/-- VI_B 3.3, on the level of sets: the formation of `neutralLocus G` commutes with base change. -/
theorem neutralLocus_pullback {S' : Scheme.{u}} (f : S' ⟶ S) :
    neutralLocus ((Over.pullback f).obj G) = pullback.fst G.hom f ⁻¹' neutralLocus G :=
  ConnectedAlongSection.locus_eq_preimage_of_isPullback (.ofGrpObj G)
    (.ofGrpObj ((Over.pullback f).obj G)) (pullback.fst G.hom f) f
    (IsPullback.of_hasPullback G.hom f) (one_left_comp_fst G f)

/-- The fibre of a group scheme, as a bundled group scheme over the residue field. -/
noncomputable abbrev fibreGrp (s : S) : Grp (Over (Spec (.of (S.residueField s)))) :=
  Grp.mk (fibre G s)

/-- A point of the fibre is in `neutralLocus G` iff it is in the connected component of the neutral
element of the fibre. -/
lemma fibreFst_mem_neutralLocus_iff (s : S) (y : (fibre G s).left) :
    fibreFst G s y ∈ neutralLocus G ↔
      y ∈ connectedComponent (identityPoint (S.residueField s) (fibreGrp G s)) := by
  have h := fiberι_preimage_neutralLocus G s (identityPoint (S.residueField s) (fibreGrp G s)) (by
    change pullback.fst G.hom (S.fromSpecResidueField s)
      ((η[fibre G s] : 𝟙_ _ ⟶ fibre G s).left (⊥ : PrimeSpectrum (S.residueField s))) = _
    rw [← Scheme.Hom.comp_apply, one_left_comp_fst, Scheme.Hom.comp_apply]
    congr 1
    exact S.fromSpecResidueField_apply _ _)
  exact Set.ext_iff.mp h y

/-- The projection of the fibre of `T`, as a morphism of `S`-schemes. -/
noncomputable def fibreProj (T : Over S) (s : S) :
    (Over.map (S.fromSpecResidueField s)).obj (fibre T s) ⟶ T :=
  Over.homMk (fibreFst T s) pullback.condition

/-- The point of the fibre of `G` defined by a point `a : T ⟶ G`. -/
noncomputable def fibrePoint {T : Over S} (a : T ⟶ G) (s : S) : fibre T s ⟶ fibre G s :=
  (pointsMulEquiv (S.fromSpecResidueField s) G (fibre T s)).symm (fibreProj T s ≫ a)

variable {G}

lemma fibrePoint_left_comp {T : Over S} (a : T ⟶ G) (s : S) :
    (fibrePoint G a s).left ≫ fibreFst G s = fibreFst T s ≫ a.left := by
  rw [← pointsMulEquiv_apply_left, fibrePoint, MulEquiv.apply_symm_apply]
  rfl

lemma fibrePoint_mul {T : Over S} (a b : T ⟶ G) (s : S) :
    fibrePoint G (a * b) s = fibrePoint G a s * fibrePoint G b s := by
  rw [fibrePoint, MonObj.comp_mul, map_mul]
  rfl

lemma fibrePoint_one {T : Over S} (s : S) :
    fibrePoint G (1 : T ⟶ G) s = toUnit _ ≫ η[fibre G s] := by
  rw [fibrePoint, MonObj.comp_one]
  exact map_one (pointsMulEquiv (S.fromSpecResidueField s) G (fibre T s)).symm

lemma fibrePoint_inv {T : Over S} (a : T ⟶ G) (s : S) :
    fibrePoint G a⁻¹ s = fibrePoint G a s ≫ ι[fibre G s] := by
  rw [fibrePoint, GrpObj.comp_inv]
  exact map_inv (pointsMulEquiv (S.fromSpecResidueField s) G (fibre T s)).symm _

/-- A point `a` of `G` has values in `neutralLocus G` iff its fibres have values in the connected
components of the neutral elements. -/
lemma mem_neutralLocus_iff_fibrePoint {T : Over S} (a : T ⟶ G) (s : S) (t : (fibre T s).left) :
    a.left (fibreFst T s t) ∈ neutralLocus G ↔ (fibrePoint G a s).left t ∈
      connectedComponent (identityPoint (S.residueField s) (fibreGrp G s)) := by
  rw [← fibreFst_mem_neutralLocus_iff, ← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply,
    fibrePoint_left_comp]

/-- VI_B 3.4: `neutralLocus G` is stable under multiplication. -/
theorem mul_mem_neutralLocus {T : Over S} (a b : T ⟶ G) (t : T.left)
    (ha : a.left t ∈ neutralLocus G) (hb : b.left t ∈ neutralLocus G) :
    (a * b).left t ∈ neutralLocus G := by
  obtain ⟨t', ht'⟩ := exists_fibreFst_eq T t
  rw [← ht', mem_neutralLocus_iff_fibrePoint] at ha hb ⊢
  rw [fibrePoint_mul]
  have h := mul_mem_connectedComponent (fibreGrp G (T.hom t))
    ((lift (fibrePoint G a (T.hom t)) (fibrePoint G b (T.hom t))).left t')
    (by rw [← Scheme.Hom.comp_apply, ← Over.comp_left, lift_fst]; exact ha)
    (by rw [← Scheme.Hom.comp_apply, ← Over.comp_left, lift_snd]; exact hb)
  rwa [← Scheme.Hom.comp_apply, ← Over.comp_left, MonObj.comp_mul, lift_fst, lift_snd] at h

/-- VI_B 3.4: `neutralLocus G` is stable under inversion. -/
theorem inv_mem_neutralLocus {T : Over S} (a : T ⟶ G) (t : T.left)
    (ha : a.left t ∈ neutralLocus G) : (a⁻¹).left t ∈ neutralLocus G := by
  obtain ⟨t', ht'⟩ := exists_fibreFst_eq T t
  rw [← ht', mem_neutralLocus_iff_fibrePoint] at ha ⊢
  rw [fibrePoint_inv, Over.comp_left, Scheme.Hom.comp_apply]
  exact inv_mem_connectedComponent (fibreGrp G (T.hom t)) _ ha

/-- VI_B 3.4: `neutralLocus G` contains the unit section. -/
theorem one_mem_neutralLocus {T : Over S} (t : T.left) :
    (1 : T ⟶ G).left t ∈ neutralLocus G := by
  obtain ⟨t', ht'⟩ := exists_fibreFst_eq T t
  rw [← ht', mem_neutralLocus_iff_fibrePoint]
  rw [fibrePoint_one, Over.comp_left, Scheme.Hom.comp_apply]
  have h2 : Subsingleton (𝟙_ (Over (Spec (.of (S.residueField (T.hom t)))))).left :=
    inferInstanceAs (Subsingleton (PrimeSpectrum _))
  rw [Subsingleton.elim ((toUnit (fibre T (T.hom t))).left t')
    (⊥ : PrimeSpectrum (S.residueField (T.hom t)))]
  exact mem_connectedComponent

/-- The unit section has values in `neutralLocus G`. -/
lemma one_left_mem_neutralLocus (s : S) :
    (η[G] : 𝟙_ (Over S) ⟶ G).left s ∈ neutralLocus G := by
  have h1 : (η[G] : 𝟙_ _ ⟶ G) = 1 := by rw [Hom.one_def, toUnit_unit, Category.id_comp]
  rw [h1]
  exact one_mem_neutralLocus (T := 𝟙_ (Over S)) s

variable (G)

/-- VI_B 3.1 and 3.4, for a group scheme `G`: the identity component `G⁰`, a subgroup functor of `G`.
Its points are the points of `G` with values in `neutralLocus G`. -/
noncomputable def neutralSubgroup : SubgroupFunctor (yonedaGrpObj G) where
  obj T :=
    { carrier := {a : T.unop ⟶ G | ∀ t : T.unop.left, a.left t ∈ neutralLocus G}
      mul_mem' := fun ha hb t ↦ mul_mem_neutralLocus _ _ t (ha t) (hb t)
      one_mem' := fun t ↦ one_mem_neutralLocus t
      inv_mem' := fun ha t ↦ inv_mem_neutralLocus _ t (ha t) }
  map_mem {T T'} f a ha t := by
    change (f.unop ≫ (a : T.unop ⟶ G)).left t ∈ neutralLocus G
    rw [Over.comp_left, Scheme.Hom.comp_apply]
    exact ha _

variable {G} in
lemma mem_neutralSubgroup_iff {T : Over S} (a : T ⟶ G) :
    a ∈ (neutralSubgroup G).obj (op T) ↔ ∀ t : T.left, a.left t ∈ neutralLocus G := Iff.rfl

/-- VI_B 3.1: a homomorphism `G ⟶ H` sends `G⁰` to `H⁰`. -/
theorem map_mem_neutralLocus {H : Over S} [GrpObj H] (u : G ⟶ H) [IsMonHom u] {x : G.left}
    (hx : x ∈ neutralLocus G) : u.left x ∈ neutralLocus H := by
  obtain ⟨y, hy⟩ := exists_fibreFst_eq G x
  have h1 : u.left x = fibreFst H (G.hom x) ((fibreMap u (G.hom x)).left y) := by
    rw [← Scheme.Hom.comp_apply, ← (isPullback_fibreMap u _).w, Scheme.Hom.comp_apply, hy]
  rw [← hy, fibreFst_mem_neutralLocus_iff] at hx
  rw [h1, fibreFst_mem_neutralLocus_iff]
  refine (isPreconnected_connectedComponent.image _
    (fibreMap u (G.hom x)).left.continuous.continuousOn).subset_connectedComponent
      ⟨_, mem_connectedComponent, ?_⟩ ⟨y, hx, rfl⟩
  change (fibreMap u (G.hom x)).left (pt η[fibre G (G.hom x)]) = pt η[fibre H (G.hom x)]
  rw [← pt_comp, IsMonHom.one_hom]

/-- VI_B 3.3: the formation of `G⁰` commutes with base change. A point of `G_{S'}` with values in an
`S'`-scheme `T` is a point of `(G_{S'})⁰` iff the corresponding point of `G` is a point of `G⁰`. -/
theorem mem_neutralSubgroup_pullback_iff {S' : Scheme.{u}} (f : S' ⟶ S) {T : Over S'}
    (a : T ⟶ (Over.pullback f).obj G) :
    a ∈ (neutralSubgroup ((Over.pullback f).obj G)).obj (op T) ↔
      pointsMulEquiv f G T a ∈ (neutralSubgroup G).obj (op ((Over.map f).obj T)) := by
  rw [mem_neutralSubgroup_iff, mem_neutralSubgroup_iff]
  refine forall_congr' fun t ↦ ?_
  rw [neutralLocus_pullback, pointsMulEquiv_apply_left, Scheme.Hom.comp_apply]
  rfl

/-- VI_B 3.4: if `neutralLocus G` is the underlying set of an open subset `V`, then `G⁰` is represented
by the open subscheme `V`. -/
theorem mem_neutralSubgroup_iff_exists_fac (V : G.left.Opens) (hV : (V : Set G.left) = neutralLocus G)
    {T : Over S} (a : T ⟶ G) :
    a ∈ (neutralSubgroup G).obj (op T) ↔
      ∃ l : T ⟶ Over.mk (V.ι ≫ G.hom), l ≫ (Over.homMk V.ι : Over.mk (V.ι ≫ G.hom) ⟶ G) = a := by
  rw [mem_neutralSubgroup_iff]
  constructor
  · intro h
    have hr : Set.range a.left ⊆ Set.range V.ι := by
      rw [Scheme.Opens.range_ι, hV]
      rintro _ ⟨t, rfl⟩
      exact h t
    refine ⟨Over.homMk (IsOpenImmersion.lift V.ι a.left hr) ?_, ?_⟩
    · change IsOpenImmersion.lift V.ι a.left hr ≫ V.ι ≫ G.hom = T.hom
      rw [IsOpenImmersion.lift_fac_assoc, Over.w]
    · ext1
      exact IsOpenImmersion.lift_fac _ _ _
  · rintro ⟨l, rfl⟩ t
    rw [← hV]
    exact (l.left t).2

/-- VI_B 3.10.1 and the proof of 3.5: let `W` be an open subset of `G` which contains the unit point
over `s`. Every point of `neutralLocus G` over `s` is the product of two points of `W` which are in
`neutralLocus G`. (SGA assumes that the fibres of `G` are locally of finite type. This is not needed,
since the connected component of the neutral element is irreducible in any case.) -/
theorem exists_mul_eq_of_mem_neutralLocus (W : G.left.Opens) (x : G.left) (hx : x ∈ neutralLocus G)
    (hW : (η[G] : 𝟙_ (Over S) ⟶ G).left (G.hom x) ∈ W) :
    ∃ p : (G ⊗ G).left, (fst G G * snd G G).left p = x ∧ (fst G G).left p ∈ W ∧
      (snd G G).left p ∈ W ∧ (fst G G).left p ∈ neutralLocus G ∧
      (snd G G).left p ∈ neutralLocus G := by
  let s := G.hom x
  let g := S.fromSpecResidueField s
  let Gs := fibreGrp G s
  let G₀ := (ExposeVIA.neutralComponent Gs).carrier.X
  let j : G₀ ⟶ fibre G s := (ExposeVIA.neutralComponent Gs).ι.hom.hom
  have hj : IsMonHom j := inferInstanceAs (IsMonHom (ExposeVIA.neutralComponent Gs).ι.hom.hom)
  have hjr : Set.range j.left = connectedComponent (identityPoint (S.residueField s) Gs) :=
    ExposeVIA.range_neutralComponent Gs
  have hirr : IrreducibleSpace G₀.left := ExposeVIA.irreducibleSpace_neutralComponent Gs
  obtain ⟨y, hy⟩ := exists_fibreFst_eq G x
  rw [← hy, fibreFst_mem_neutralLocus_iff] at hx
  obtain ⟨z, hz⟩ : y ∈ Set.range j.left := hjr ▸ hx
  -- the points of `G₀` in `W`
  let V : G₀.left.Opens := j.left ⁻¹ᵁ (fibreFst G s ⁻¹ᵁ W)
  have hVne : (V : Set G₀.left).Nonempty := by
    refine ⟨pt η[G₀], ?_⟩
    change fibreFst G s (j.left (pt η[G₀])) ∈ W
    rw [← pt_comp, IsMonHom.one_hom]
    change pullback.fst G.hom (S.fromSpecResidueField s)
      ((η[fibre G s] : 𝟙_ _ ⟶ fibre G s).left (⊥ : PrimeSpectrum (S.residueField s))) ∈ W
    rw [← Scheme.Hom.comp_apply, one_left_comp_fst, Scheme.Hom.comp_apply]
    have h1 : S.fromSpecResidueField s (⊥ : PrimeSpectrum (S.residueField s)) = s :=
      S.fromSpecResidueField_apply _ _
    rw [h1]
    exact hW
  have hVd : Dense (V : Set G₀.left) := V.isOpen.dense hVne
  obtain ⟨p, hp, hp1, hp2⟩ := ExposeVIA.exists_mul_eq_of_dense G₀ hVd hVd z
  let a : (Over.map g).obj (G₀ ⊗ G₀) ⟶ G := pointsMulEquiv g G _ (fst G₀ G₀ ≫ j)
  let b : (Over.map g).obj (G₀ ⊗ G₀) ⟶ G := pointsMulEquiv g G _ (snd G₀ G₀ ≫ j)
  have hab : a * b = pointsMulEquiv g G _ (μ[G₀] ≫ j) := by
    rw [← map_mul, IsMonHom.mul_hom]
    congr 1
  have hal : a.left = ((fst G₀ G₀).left ≫ j.left) ≫ fibreFst G s :=
    pointsMulEquiv_apply_left g G _ _
  have hbl : b.left = ((snd G₀ G₀).left ≫ j.left) ≫ fibreFst G s :=
    pointsMulEquiv_apply_left g G _ _
  have habl : (a * b).left = (μ[G₀].left ≫ j.left) ≫ fibreFst G s := by
    rw [hab]
    exact pointsMulEquiv_apply_left g G _ _
  have hmem : ∀ w : G₀.left, fibreFst G s (j.left w) ∈ neutralLocus G := fun w ↦ by
    rw [fibreFst_mem_neutralLocus_iff, ← hjr]
    exact ⟨w, rfl⟩
  let p' : ((Over.map g).obj (G₀ ⊗ G₀)).left := p
  refine ⟨(lift a b).left p', ?_, ?_, ?_, ?_, ?_⟩
  · rw [← Scheme.Hom.comp_apply, ← Over.comp_left, MonObj.comp_mul, lift_fst, lift_snd, habl]
    change fibreFst G s (j.left (μ[G₀].left p)) = x
    rw [hp, hz, hy]
  · rw [← Scheme.Hom.comp_apply, ← Over.comp_left, lift_fst, hal]
    exact hp1
  · rw [← Scheme.Hom.comp_apply, ← Over.comp_left, lift_snd, hbl]
    exact hp2
  · rw [← Scheme.Hom.comp_apply, ← Over.comp_left, lift_fst, hal]
    exact hmem _
  · rw [← Scheme.Hom.comp_apply, ← Over.comp_left, lift_snd, hbl]
    exact hmem _

/-- VI_B 3.10.1, first assertion: an open subgroup scheme `V` of `G` contains `neutralLocus G`. (SGA
assumes that the fibres of `G` are locally of finite type. This is not needed.) -/
theorem neutralLocus_subset (V : G.left.Opens) (hV : IsOpenSubgroup V) (hS : G.hom '' V = Set.univ) : neutralLocus G ⊆ V := by
  intro x hx
  obtain ⟨p, rfl, h1, h2, -, -⟩ := exists_mul_eq_of_mem_neutralLocus G V x hx
    (hV.one_mem (hS.ge (Set.mem_univ _)))
  exact hV.mul_mem p h1 h2

/-- VI_B 3.10.1, second assertion, `G⁰ = H⁰`: for an open subgroup scheme `V` of `G` and a point `s`
of `S`, the connected component of the unit in the fibre `V_s` (an open subset of `G_s`) is the
connected component of the unit in `G_s`. -/
theorem connectedComponentIn_eq_connectedComponent (V : G.left.Opens) (hV : IsOpenSubgroup V)
    (hS : G.hom '' V = Set.univ) (s : S) :
    connectedComponentIn (fibreFst G s ⁻¹' V) (identityPoint (S.residueField s) (fibreGrp G s)) =
      connectedComponent (identityPoint (S.residueField s) (fibreGrp G s)) := by
  have hsub : connectedComponent (identityPoint (S.residueField s) (fibreGrp G s)) ⊆
      fibreFst G s ⁻¹' V := fun y hy ↦
    neutralLocus_subset G V hV hS ((fibreFst_mem_neutralLocus_iff G s y).2 hy)
  refine le_antisymm ?_ (isPreconnected_connectedComponent.subset_connectedComponentIn
    mem_connectedComponent hsub)
  exact isPreconnected_connectedComponentIn.subset_connectedComponent
    (mem_connectedComponentIn (hsub mem_connectedComponent))

/-- **VI_B 3.2 (ii) b)**, with a hypothesis on the fibres: let `u : G ⟶ G'` be a homomorphism of
group schemes over `S` which is an immersion on every fibre. If `G'⁰ ⊂ u(G)`, then `u` maps
`neutralLocus G` onto `neutralLocus G'`. On each fibre, the preimage of `G'⁰_s` is homeomorphic to
it, so it is connected, and it contains the unit. -/
theorem image_neutralLocus_eq_of_subset_of_fibres {G G' : Over S} [GrpObj G] [GrpObj G']
    (u : G ⟶ G') [IsMonHom u] (hu : ∀ s, IsImmersion (fibreMap u s).left)
    (h : neutralLocus G' ⊆ Set.range u.left) :
    u.left '' neutralLocus G = neutralLocus G' := by
  refine subset_antisymm (Set.image_subset_iff.mpr fun x hx ↦ map_mem_neutralLocus G u hx) ?_
  intro y hy
  obtain ⟨z, hz⟩ := exists_fibreFst_eq G' y
  generalize G'.hom y = s at z hz
  subst hz
  rw [fibreFst_mem_neutralLocus_iff] at hy
  set φ := (fibreMap u s).left
  have hpb := isPullback_fibreMap u s
  have : IsImmersion φ := hu s
  set e' := identityPoint (S.residueField s) (fibreGrp G' s)
  set C' := connectedComponent e'
  -- the component of the unit of `G'_s` lies in the image of `G_s`
  have hC' : C' ⊆ Set.range φ := by
    intro w hw
    have hw' : fibreFst G' s w ∈ Set.range u.left :=
      h ((fibreFst_mem_neutralLocus_iff G' s w).mpr hw)
    obtain ⟨x, hx⟩ := hw'
    obtain ⟨p, -, hp⟩ := Scheme.Pullback.exists_preimage_pullback x w hx
    refine ⟨hpb.isoPullback.inv p, ?_⟩
    rw [← Scheme.Hom.comp_apply, IsPullback.isoPullback_inv_snd, hp]
  have he : φ (identityPoint (S.residueField s) (fibreGrp G s)) = e' := by
    change (fibreMap u s).left (pt η[fibre G s]) = pt η[fibre G' s]
    rw [← pt_comp, IsMonHom.one_hom]
  -- its preimage is connected and contains the unit
  have hconn : _root_.IsPreconnected (φ ⁻¹' C') := by
    rw [← φ.isEmbedding.isInducing.isPreconnected_image, Set.image_preimage_eq_of_subset hC']
    exact isPreconnected_connectedComponent
  obtain ⟨v, rfl⟩ := hC' hy
  have hv : v ∈ connectedComponent (identityPoint (S.residueField s) (fibreGrp G s)) :=
    hconn.subset_connectedComponent (show _ ∈ φ ⁻¹' C' by rw [Set.mem_preimage, he]; exact
      mem_connectedComponent) hy
  refine ⟨fibreFst G s v, (fibreFst_mem_neutralLocus_iff G s v).mpr hv, ?_⟩
  rw [← Scheme.Hom.comp_apply, hpb.w, Scheme.Hom.comp_apply]

/-- **VI_B 3.2 (ii) b)**: let `u : G ⟶ G'` be a homomorphism of group schemes over `S` which is an
immersion (a subgroup `G ⊂ G'`). If `G'⁰ ⊂ G`, then `G⁰ = G'⁰`: `u` maps `neutralLocus G` onto
`neutralLocus G'`. -/
theorem image_neutralLocus_eq_of_subset {G G' : Over S} [GrpObj G] [GrpObj G'] (u : G ⟶ G')
    [IsMonHom u] [IsImmersion u.left] (h : neutralLocus G' ⊆ Set.range u.left) :
    u.left '' neutralLocus G = neutralLocus G' :=
  image_neutralLocus_eq_of_subset_of_fibres u (fun s ↦ MorphismProperty.of_isPullback
    (P := @IsImmersion) (isPullback_fibreMap u s) inferInstance) h

end SGA.SGA3.ExposeVIB
