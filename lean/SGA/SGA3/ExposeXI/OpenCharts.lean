/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import Mathlib.AlgebraicGeometry.Sites.Representability
import SGA.SGA1.ExposeXI.Representability

/-!
# SGA 3, Exposé XI, 3.5: gluing charts

Let `F` be a functor on the schemes over `S`, and a sheaf for the topology fpqc.

* `IsOpenChart F v`: a section `v` of `F` over `X` is an open chart: the morphism `X ⟶ F` is representable by open immersions.
* `exists_representing_of_charts`: if open charts cover `F` (on points with values in fields), the functor `F` is represented by a scheme, and the
  charts are open subschemes of it.

This is the second half of the proof of 3.5. The first half (monomorphisms that are infinitesimally étale are open charts) is 3.1.
-/

set_option backward.isDefEq.respectTransparency.types false

universe w u

open CategoryTheory Limits Opposite AlgebraicGeometry
open SGA.SGA1.ExposeXI

namespace SGA.SGA3.ExposeXI

variable {S : Scheme.{u}} (F : (Over S)ᵒᵖ ⥤ Type w)

section Charts

/-- The inclusion of an open subset of `T`, as a map of `S`-schemes. -/
noncomputable abbrev openIncl {T : Over S} (O : T.left.Opens) : Over.mk (O.ι ≫ T.hom) ⟶ T := Over.homMk O.ι rfl

/-- The point `t` of an `S`-scheme, as a map from the spectrum of its residue field. -/
noncomputable abbrev residuePoint {T : Over S} (t : T.left) : Over.mk (T.left.fromSpecResidueField t ≫ T.hom) ⟶ T :=
  Over.homMk (T.left.fromSpecResidueField t) rfl

variable {F} in
/-- A section `v ∈ F(X)` is an open chart if the morphism `X ⟶ F` is representable by open immersions: for every `φ ∈ F(T)` there is an open subset
`O` of `T`, and a map `g : O ⟶ X` with `g^* v = φ | O`, such that `O` is the fibre product of `T` and `X` over `F`. -/
def IsOpenChart {X : Over S} (v : F.obj (op X)) : Prop :=
  ∀ ⦃T : Over S⦄ (φ : F.obj (op T)), ∃ (O : T.left.Opens) (g : Over.mk (O.ι ≫ T.hom) ⟶ X), F.map g.op v = F.map (openIncl O).op φ ∧
    ∀ ⦃T' : Over S⦄ (f : T' ⟶ T) (g' : T' ⟶ X), F.map g'.op v = F.map f.op φ →
      ∃ f' : T' ⟶ Over.mk (O.ι ≫ T.hom), f' ≫ openIncl O = f ∧ f' ≫ g = g'

variable {F} in
/-- Two maps to an open chart with the same pull-back are equal. -/
lemma IsOpenChart.hom_ext {X : Over S} {v : F.obj (op X)} (hv : IsOpenChart v) {T : Over S} {g g' : T ⟶ X}
    (h : F.map g.op v = F.map g'.op v) : g = g' := by
  obtain ⟨O, k, hk, hO⟩ := hv (F.map g.op v)
  have hid : F.map g.op v = F.map (𝟙 T).op (F.map g.op v) := by
    rw [op_id, CategoryTheory.Functor.map_id]
    rfl
  obtain ⟨f₁, h₁, h₁'⟩ := hO (𝟙 T) g hid
  obtain ⟨f₂, h₂, h₂'⟩ := hO (𝟙 T) g' (h.symm.trans hid)
  have : Mono (openIncl O) := (Over.forget S).mono_of_mono_map (inferInstanceAs (Mono O.ι))
  have e : f₁ = f₂ := (cancel_mono (openIncl O)).mp (h₁.trans h₂.symm)
  rw [← h₁', ← h₂', e]

end Charts

section Total

omit F in
lemma map_map_op (F : (Over S)ᵒᵖ ⥤ Type w) {T T' T'' : Over S} (g : T'' ⟶ T') (f : T' ⟶ T) (x : F.obj (op T)) :
    F.map g.op (F.map f.op x) = F.map (g ≫ f).op x := by
  rw [op_comp, F.map_comp]
  rfl

omit F in
lemma map_id_op (F : (Over S)ᵒᵖ ⥤ Type w) {T : Over S} (f : T ⟶ T) (hf : f.left = 𝟙 _) (x : F.obj (op T)) : F.map f.op x = x := by
  have e : f = 𝟙 T := Over.OverMorphism.ext hf
  rw [e, op_id, F.map_id]
  rfl

omit F in
lemma map_congr_op (F : (Over S)ᵒᵖ ⥤ Type w) {T T' : Over S} {f f' : T' ⟶ T} (h : f.left = f'.left) (x : F.obj (op T)) :
    F.map f.op x = F.map f'.op x := by
  rw [Over.OverMorphism.ext h]

/-- A pair of a map `s : T ⟶ S` and an element of `F(T, s)`. -/
structure TotalPoint (T : Scheme.{u}) where
  /-- The map to `S`. -/
  toBase : T ⟶ S
  /-- The element of `F`. -/
  point : F.obj (op (Over.mk toBase))

namespace TotalPoint

variable {F}

/-- The pull-back of a pair. -/
noncomputable def pull {T T' : Scheme.{u}} (f : T' ⟶ T) (x : TotalPoint F T) : TotalPoint F T' :=
  ⟨f ≫ x.toBase, F.map (Over.homMk f rfl : Over.mk (f ≫ x.toBase) ⟶ Over.mk x.toBase).op x.point⟩

lemma ext_iff {T : Scheme.{u}} {x y : TotalPoint F T} : x = y ↔ ∃ h : x.toBase = y.toBase,
    F.map (Over.homMk (𝟙 T) (by rw [← h]; exact Category.id_comp _) : Over.mk y.toBase ⟶ Over.mk x.toBase).op x.point = y.point := by
  constructor
  · rintro rfl
    exact ⟨rfl, map_id_op F _ rfl _⟩
  · obtain ⟨s, a⟩ := x
    obtain ⟨s', a'⟩ := y
    rintro ⟨h, h'⟩
    obtain rfl : s = s' := h
    obtain rfl : a = a' := (map_id_op F _ rfl _).symm.trans h'
    rfl

lemma pull_id {T : Scheme.{u}} (x : TotalPoint F T) : x.pull (𝟙 T) = x := by
  refine ext_iff.mpr ⟨Category.id_comp _, ?_⟩
  refine (map_map_op F _ _ _).trans (map_id_op F _ ?_ _)
  exact Category.id_comp _

lemma pull_comp {T T' T'' : Scheme.{u}} (f : T' ⟶ T) (g : T'' ⟶ T') (x : TotalPoint F T) : x.pull (g ≫ f) = (x.pull f).pull g := by
  refine ext_iff.mpr ⟨Category.assoc _ _ _, ?_⟩
  refine (map_map_op F _ _ _).trans (Eq.trans (map_congr_op F ?_ _) (map_map_op F _ _ _).symm)
  exact Category.id_comp _

/-- An element of `F(T)` gives a pair. -/
noncomputable def ofPoint {T : Over S} (x : F.obj (op T)) : TotalPoint F T.left := ⟨T.hom, x⟩

/-- An element of `F` over `T`, from a pair whose first part is the structure map of `T`. -/
lemma exists_eq_ofPoint {T : Over S} (x : TotalPoint F T.left) (h : x.toBase = T.hom) : ∃ a : F.obj (op T), ofPoint a = x := by
  obtain ⟨s, a⟩ := x
  obtain rfl : s = T.hom := h
  exact ⟨a, rfl⟩

lemma ofPoint_injective {T : Over S} {a a' : F.obj (op T)} (h : ofPoint a = ofPoint a') : a = a' := by
  obtain ⟨h1, h2⟩ := ext_iff.mp h
  exact (map_id_op F _ rfl _).symm.trans h2

lemma pull_ofPoint {T T' : Over S} (f : T' ⟶ T) (a : F.obj (op T)) : (ofPoint a).pull f.left = ofPoint (F.map f.op a) := by
  refine ext_iff.mpr ⟨Over.w f, ?_⟩
  exact (map_map_op F _ _ _).trans (map_congr_op F (Category.id_comp _) _)

end TotalPoint

open TotalPoint

instance [∀ T, Small.{u} (F.obj T)] (T : Scheme.{u}) : Small.{u} (TotalPoint F T) :=
  small_of_injective (β := Σ s : T ⟶ S, F.obj (op (Over.mk s))) (f := fun x ↦ ⟨x.toBase, x.point⟩) fun x y h ↦ by
    obtain ⟨s, a⟩ := x
    obtain ⟨s', a'⟩ := y
    cases h
    rfl

/-- The functor on all schemes which sends `T` to the pairs of a map `s : T ⟶ S` and an element of `F(T, s)`. -/
noncomputable def totalFunctor [∀ T, Small.{u} (F.obj T)] : Scheme.{u}ᵒᵖ ⥤ Type u where
  obj T := Shrink.{u} (TotalPoint F T.unop)
  map {T T'} f := TypeCat.ofHom fun x : Shrink.{u} (TotalPoint F T.unop) ↦ equivShrink _ (((equivShrink _).symm x).pull f.unop)
  map_id T := by
    refine ConcreteCategory.hom_ext _ _ fun x ↦ (equivShrink _).symm.injective ?_
    exact ((equivShrink _).symm_apply_apply _).trans (pull_id _)
  map_comp f g := by
    refine ConcreteCategory.hom_ext _ _ fun x ↦ (equivShrink _).symm.injective ?_
    refine ((equivShrink _).symm_apply_apply _).trans ((pull_comp _ _ _).trans ?_)
    refine Eq.symm (((equivShrink _).symm_apply_apply _).trans ?_)
    exact congrArg (pull g.unop) ((equivShrink _).symm_apply_apply _)

variable {F}

/-- The functor of pairs is a sheaf for the Zariski topology, if `F` is a sheaf for the topology fpqc. -/
lemma isSheaf_totalFunctor [∀ T, Small.{u} (F.obj T)] (hF : Presieve.IsSheaf (fpqc S) F) :
    Presieve.IsSheaf Scheme.zariskiTopology (totalFunctor F) := by
  intro T R hR
  have hR' : R ∈ Scheme.fpqcTopology T := Scheme.zariskiTopology_le_fpqcTopology T hR
  intro x hx
  -- the pairs of the family
  let y (Z : Scheme.{u}) (f : Z ⟶ T) (hf : R f) : TotalPoint F Z := (equivShrink _).symm (x f hf)
  have hy {Z Z' : Scheme.{u}} (f : Z ⟶ T) (hf : R f) (g : Z' ⟶ Z) : (y Z f hf).pull g = y Z' (g ≫ f) (R.downward_closed hf g) := by
    have h1 := (Presieve.compatible_iff_sieveCompatible x).mp hx f g hf
    change _ = (equivShrink _).symm (x (g ≫ f) _)
    rw [h1]
    exact ((equivShrink _).symm_apply_apply _).symm
  -- the maps to `S` glue
  have hs : Presieve.IsSheaf Scheme.zariskiTopology.{u} (yoneda.obj S) := GrothendieckTopology.Subcanonical.isSheaf_of_isRepresentable _
  obtain ⟨s, hs, hs'⟩ := hs R hR (fun Z f hf ↦ (y Z f hf).toBase) ((Presieve.compatible_iff_sieveCompatible _).mpr
    fun Z Z' f g hf ↦ (congrArg TotalPoint.toBase (hy f hf g)).symm)
  let T₀ : Over S := Over.mk s
  have hsf {Z : Over S} (f : Z ⟶ T₀) (hf : R f.left) : (y Z.left f.left hf).toBase = Z.hom := (hs f.left hf).symm.trans (Over.w f)
  choose a ha using fun (Z : Over S) (f : Z ⟶ T₀) (hf : R f.left) ↦ exists_eq_ofPoint (y Z.left f.left hf) (hsf f hf)
  let R₀ : Sieve T₀ := (Sieve.overEquiv T₀).symm R
  have hR₀ : R₀ ∈ fpqc S T₀ := GrothendieckTopology.overEquiv_symm_mem_over _ _ _ hR'
  have hmem {Z : Over S} (f : Z ⟶ T₀) : R₀ f ↔ R f.left := Sieve.overEquiv_symm_iff _ _
  obtain ⟨b, hb, hb'⟩ := hF R₀ hR₀ (fun Z f hf ↦ a Z f ((hmem f).mp hf)) ((Presieve.compatible_iff_sieveCompatible _).mpr
    fun Z Z' f g hf ↦ by
      refine ofPoint_injective ?_
      rw [ha, ← pull_ofPoint, ha, hy]
      rfl)
  refine ⟨equivShrink _ (ofPoint b), fun Z f hf ↦ ?_, fun c hc ↦ ?_⟩
  · refine (equivShrink _).symm.injective (((equivShrink _).symm_apply_apply _).trans ?_)
    rw [Equiv.symm_apply_apply]
    let f₀ : Over.mk (f ≫ s) ⟶ T₀ := Over.homMk f rfl
    refine (pull_ofPoint f₀ b).trans ?_
    have h2 : F.map f₀.op b = a _ f₀ hf := hb f₀ ((hmem f₀).mpr hf)
    rw [h2]
    exact ha _ f₀ hf
  · refine (equivShrink _).symm.injective ?_
    rw [Equiv.symm_apply_apply]
    let c' : TotalPoint F T := (equivShrink _).symm c
    have hc' {Z : Scheme.{u}} (f : Z ⟶ T) (hf : R f) : c'.pull f = y Z f hf :=
      ((equivShrink _).symm_apply_apply _).symm.trans (congrArg (equivShrink _).symm (hc f hf))
    have h1 : c'.toBase = s := hs' c'.toBase fun Z f hf ↦ congrArg TotalPoint.toBase (hc' f hf)
    obtain ⟨d, hd⟩ := exists_eq_ofPoint (T := T₀) c' h1
    change c' = _
    rw [← hd]
    refine congrArg ofPoint (hb' d fun Z f hf ↦ ofPoint_injective ?_)
    rw [ha, ← pull_ofPoint, hd]
    exact hc' f.left _

end Total

section Main

open TotalPoint

variable {F} [∀ T, Small.{u} (F.obj T)]

/-- The map from a scheme to the functor of pairs defined by an element of `F`. -/
noncomputable def chartHom {X : Over S} (v : F.obj (op X)) : yoneda.obj X.left ⟶ totalFunctor F :=
  yonedaEquiv.symm (equivShrink _ (ofPoint v))

lemma chartHom_app {X : Over S} (v : F.obj (op X)) {T : Scheme.{u}} (g : T ⟶ X.left) :
    (chartHom v).app (op T) g = equivShrink _ ((ofPoint v).pull g) := by
  exact congrArg (fun z : TotalPoint F X.left ↦ equivShrink _ (z.pull g)) ((equivShrink (TotalPoint F X.left)).symm_apply_apply (ofPoint v))

/-- Every map from a scheme to the functor of pairs comes from an element of `F`. -/
lemma exists_chartHom {T : Scheme.{u}} (f : yoneda.obj T ⟶ totalFunctor F) : ∃ (t : T ⟶ S) (φ : F.obj (op (Over.mk t))), chartHom φ = f := by
  let z : TotalPoint F T := (equivShrink _).symm (yonedaEquiv f)
  refine ⟨z.toBase, z.point, yonedaEquiv.injective ?_⟩
  refine (Equiv.apply_symm_apply _ _).trans ?_
  exact (equivShrink _).apply_symm_apply _

lemma chartHom_app_eq_iff {X X' : Over S} (v : F.obj (op X)) (v' : F.obj (op X')) {T : Scheme.{u}} (g : T ⟶ X.left) (g' : T ⟶ X'.left) :
    (chartHom v).app (op T) g = (chartHom v').app (op T) g' ↔ ∃ (t : T ⟶ S) (h : g ≫ X.hom = t) (h' : g' ≫ X'.hom = t),
      F.map (Over.homMk g h : Over.mk t ⟶ X).op v = F.map (Over.homMk g' h' : Over.mk t ⟶ X').op v' := by
  rw [chartHom_app, chartHom_app]
  refine (equivShrink (TotalPoint F T)).apply_eq_iff_eq.trans ?_
  constructor
  · intro e
    have h : g ≫ X.hom = g' ≫ X'.hom := congrArg TotalPoint.toBase e
    refine ⟨g' ≫ X'.hom, h, rfl, ofPoint_injective ?_⟩
    rw [← pull_ofPoint, ← pull_ofPoint]
    exact e
  · rintro ⟨t, h, h', e⟩
    have e' := congrArg ofPoint e
    rw [← pull_ofPoint, ← pull_ofPoint] at e'
    exact e'

/-- An open chart is an open immersion. -/
lemma isOpenImmersion_chartHom {X : Over S} {v : F.obj (op X)} (hv : IsOpenChart v) : IsOpenImmersion.presheaf (chartHom v) := by
  refine MorphismProperty.relative.of_exists fun T f ↦ ?_
  obtain ⟨t, φ, rfl⟩ := exists_chartHom f
  obtain ⟨O, g, hg, hO⟩ := hv φ
  refine ⟨(O : Scheme.{u}), yoneda.map g.left, O.ι, ?_, inferInstanceAs (IsOpenImmersion O.ι)⟩
  refine IsPullback.of_forall_isPullback_app fun Z ↦ ?_
  refine (Types.isPullback_iff _ _ _ _).mpr ⟨?_, ?_, ?_⟩
  · refine ConcreteCategory.hom_ext _ _ fun (k : Z.unop ⟶ (O : Scheme.{u})) ↦ ?_
    refine (chartHom_app_eq_iff v φ (k ≫ g.left) (k ≫ O.ι)).mpr ⟨(k ≫ O.ι) ≫ t, ?_, rfl, ?_⟩
    · exact (Category.assoc _ _ _).trans ((congrArg (k ≫ ·) (Over.w g)).trans (Category.assoc _ _ _).symm)
    · let k' : Over.mk ((k ≫ O.ι) ≫ t) ⟶ Over.mk (O.ι ≫ (Over.mk t).hom) := Over.homMk k (Category.assoc _ _ _).symm
      exact (map_map_op F k' g v).symm.trans ((congrArg (F.map k'.op) hg).trans (map_map_op F k' (openIncl (T := Over.mk t) O) φ))
  · rintro (k : Z.unop ⟶ (O : Scheme.{u})) (k' : Z.unop ⟶ (O : Scheme.{u})) h
    exact (cancel_mono O.ι).mp h.2
  · rintro (a : Z.unop ⟶ X.left) (b : Z.unop ⟶ T) h
    obtain ⟨s, h₁, h₂, h₃⟩ := (chartHom_app_eq_iff v φ a b).mp h
    obtain ⟨f', hf', hf''⟩ := hO _ _ h₃
    exact ⟨f'.left, congrArg CommaMorphism.left hf'', congrArg CommaMorphism.left hf'⟩

/-- XI 3.5, second half: let `F` be a sheaf for the topology fpqc on schemes over `S` (with small sets of sections), and `(X_i, v_i)` a family of
open charts of `F`. Suppose that every section of `F` over an `S`-scheme `T` comes from a chart near every point of `T`: for every `t ∈ T` its value
at the residue field of `t` comes from some chart. Then `F` is represented by a scheme `Y`, and the `X_i` are open subschemes which cover `Y`. -/
theorem exists_representing_of_charts (hF : Presieve.IsSheaf (fpqc S) F) {ι : Type u} (X : ι → Over S) (v : ∀ i, F.obj (op (X i)))
    (hv : ∀ i, IsOpenChart (v i)) (hcov : ∀ ⦃T : Over S⦄ (φ : F.obj (op T)) (t : T.left), ∃ (i : ι)
      (g : Over.mk (T.left.fromSpecResidueField t ≫ T.hom) ⟶ X i), F.map g.op (v i) = F.map (residuePoint t).op φ) :
    ∃ (Y : Over S) (y : F.obj (op Y)), (∀ T : Over S, Function.Bijective fun f : T ⟶ Y ↦ F.map f.op y) ∧
      (∀ i, ∃ g : X i ⟶ Y, IsOpenImmersion g.left ∧ F.map g.op y = v i) ∧
      ∀ z : Y.left, ∃ (i : ι) (g : X i ⟶ Y) (x : (X i).left), g.left x = z ∧ F.map g.op y = v i := by
  let E : Sheaf Scheme.zariskiTopology.{u} (Type u) := ⟨totalFunctor F, (isSheaf_iff_isSheaf_of_type _ _).mpr (isSheaf_totalFunctor hF)⟩
  let f (i : ι) : yoneda.obj (X i).left ⟶ E.1 := chartHom (v i)
  have hf (i : ι) : IsOpenImmersion.presheaf (f i) := isOpenImmersion_chartHom (hv i)
  -- near every point of a scheme, a section comes from a chart
  have hnear {T : Over S} (φ : F.obj (op T)) (t : T.left) : ∃ (i : ι) (O : T.left.Opens) (g : Over.mk (O.ι ≫ T.hom) ⟶ X i), t ∈ O ∧
      F.map g.op (v i) = F.map (openIncl O).op φ := by
    obtain ⟨i, g, hg⟩ := hcov φ t
    obtain ⟨O, k, hk, hO⟩ := hv i φ
    refine ⟨i, O, k, ?_, hk⟩
    obtain ⟨f', hf', -⟩ := hO _ g hg
    have h1 : f'.left ≫ O.ι = T.left.fromSpecResidueField t := congrArg CommaMorphism.left hf'
    have h2 : O.ι (f'.left (IsLocalRing.closedPoint _)) = t := by
      rw [← Scheme.Hom.comp_apply, h1, T.left.fromSpecResidueField_apply]
    rw [← h2]
    exact (f'.left _).2
  have hsurj : Presheaf.IsLocallySurjective Scheme.zariskiTopology (Sigma.desc f) := by
    refine ⟨fun {T} e ↦ ?_⟩
    obtain ⟨t, φ, hφ⟩ := exists_chartHom (yonedaEquiv.symm e)
    choose i O g htO hg using hnear φ
    let 𝒰 : T.OpenCover := Scheme.openCoverOfIsOpenCover T O
      (TopologicalSpace.IsOpenCover.mk (top_unique fun z _ ↦ TopologicalSpace.Opens.mem_iSup.mpr ⟨z, htO z⟩))
    refine Scheme.zariskiTopology.superset_covering ?_ 𝒰.mem_grothendieckTopology
    rintro Z _ ⟨_, c, _, ⟨z⟩, rfl⟩
    refine ⟨(Sigma.ι (fun i ↦ yoneda.obj (X i).left) (i z)).app _ (c ≫ (g z).left), ?_⟩
    have h1 : (Sigma.desc f).app (op Z) ((Sigma.ι (fun i ↦ yoneda.obj (X i).left) (i z)).app _ (c ≫ (g z).left)) =
        (f (i z)).app (op Z) (c ≫ (g z).left) := by
      rw [← ConcreteCategory.comp_apply, ← NatTrans.comp_app, Sigma.ι_desc]
    refine h1.trans ?_
    have h2 : (chartHom φ).app (op Z) (c ≫ (O z).ι) = E.1.map (c ≫ (O z).ι).op e := by
      rw [hφ]
      rfl
    refine Eq.trans ?_ h2
    refine (chartHom_app_eq_iff _ _ _ _).mpr ⟨(c ≫ (O z).ι) ≫ t, ?_, rfl, ?_⟩
    · exact (Category.assoc _ _ _).trans ((congrArg (c ≫ ·) (Over.w (g z))).trans (Category.assoc _ _ _).symm)
    · let k' : Over.mk ((c ≫ (O z).ι) ≫ t) ⟶ Over.mk ((O z).ι ≫ (Over.mk t).hom) := Over.homMk c (Category.assoc _ _ _).symm
      exact (map_map_op F k' (g z) _).symm.trans ((congrArg (F.map k'.op) (hg z)).trans (map_map_op F k' (openIncl (T := Over.mk t) (O z)) φ))
  obtain ⟨Y₀, ⟨r⟩⟩ := Scheme.LocalRepresentability.isRepresentable (F := E) hf
  let z : TotalPoint F Y₀ := (equivShrink _).symm (r.homEquiv (𝟙 Y₀))
  let Y : Over S := Over.mk z.toBase
  have hz {T : Scheme.{u}} (k : T ⟶ Y₀) : z.pull k = (equivShrink _).symm (r.homEquiv k) := by
    have h1 : r.homEquiv k = E.1.map k.op (r.homEquiv (𝟙 Y₀)) := by
      rw [← r.homEquiv_comp, Category.comp_id]
    rw [h1]
    exact ((equivShrink _).symm_apply_apply _).symm
  have hbij (T : Over S) : Function.Bijective fun f : T ⟶ Y ↦ F.map f.op z.point := by
    constructor
    · intro k k' h
      refine Over.OverMorphism.ext (r.homEquiv.injective ((equivShrink _).symm.injective ?_))
      rw [← hz, ← hz]
      have h' := congrArg ofPoint h
      dsimp only at h'
      rw [← pull_ofPoint, ← pull_ofPoint] at h'
      exact h'
    · intro a
      obtain ⟨k, hk⟩ := r.homEquiv.surjective (equivShrink _ (ofPoint a))
      have h1 : z.pull k = ofPoint a := by
        rw [hz, hk, Equiv.symm_apply_apply]
      refine ⟨Over.homMk k (congrArg TotalPoint.toBase h1), ofPoint_injective ?_⟩
      dsimp only
      rw [← pull_ofPoint]
      exact h1
  have hopen (i : ι) {g : X i ⟶ Y} (hg : F.map g.op z.point = v i) : IsOpenImmersion g.left := by
    obtain ⟨O, k, hk, hO⟩ := hv i (T := Y) z.point
    obtain ⟨f', hf', hf''⟩ := hO g (𝟙 (X i)) ((map_id_op F (𝟙 (X i)) rfl _).trans hg.symm)
    have h1 : k ≫ g = openIncl (T := Y) O := (hbij _).1 (by
      dsimp only
      rw [← map_map_op, ← hk]
      exact congrArg (F.map k.op) hg)
    have hm : Mono (openIncl (T := Y) O) := (Over.forget S).mono_of_mono_map (inferInstanceAs (Mono O.ι))
    have h2 : k ≫ f' = 𝟙 _ := by
      rw [← cancel_mono (openIncl (T := Y) O), Category.assoc, hf', h1, Category.id_comp]
    have h3 : IsIso f'.left := ⟨k.left, congrArg CommaMorphism.left hf'', congrArg CommaMorphism.left h2⟩
    have h4 : g.left = f'.left ≫ O.ι := (congrArg CommaMorphism.left hf').symm
    rw [h4]
    infer_instance
  refine ⟨Y, z.point, hbij, fun i ↦ ?_, fun p ↦ ?_⟩
  · obtain ⟨g, hg⟩ := (hbij (X i)).2 (v i)
    exact ⟨g, hopen i hg, hg⟩
  · obtain ⟨i, O, g, hp, hg⟩ := hnear (T := Y) z.point p
    obtain ⟨k, hk⟩ := (hbij (X i)).2 (v i)
    refine ⟨i, k, g.left ⟨p, hp⟩, ?_, hk⟩
    have h1 : g ≫ k = openIncl (T := Y) O := (hbij _).1 (by
      dsimp only
      rw [← map_map_op, ← hg]
      exact congrArg (F.map g.op) hk)
    have h2 := congrArg (fun q : Over.mk (O.ι ≫ Y.hom) ⟶ Y ↦ q.left ⟨p, hp⟩) h1
    rw [← Scheme.Hom.comp_apply]
    exact h2

end Main

end SGA.SGA3.ExposeXI
