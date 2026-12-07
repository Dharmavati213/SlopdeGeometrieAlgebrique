/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeV.QuotientDescent
import SGA.SGA3.ExposeV.FiniteGroups
import SGA.SGA3.ExposeX.HomDescent
import SGA.SGA3.ExposeXI.ClosedConditionDescent
import SGA.SGA3.ExposeXI.OpenCharts

/-!
# SGA 3, Exposé XI: how to make open charts

Let `F` be a functor on the schemes over `S`, and a sheaf for the topology fpqc.

* `isOpenChart_of_local`: a section `v ∈ F(X)` is an open chart, if `X ⟶ F` is a monomorphism, and if maps to `X` can be lifted locally for the
  topology fppf.
* `exists_union_chart`: the union of a family of open charts is an open chart.
* `exists_quotient_chart`: let a finite group act freely on `E`, and let `E ⟶ F` be invariant. If the points of `E` with the same image in `F` are
  conjugate, and if maps to `E` can be lifted locally, then the quotient of `E` is an open chart of `F`.

The last statement replaces the quotient `F' / Γ` in the proofs of 3.12 a) and 4.1.
-/

set_option backward.isDefEq.respectTransparency.types false

universe w u

open CategoryTheory Limits Opposite AlgebraicGeometry
open SGA.SGA1.ExposeXI (fpqc)
open SGA.SGA3.ExposeX (isSheaf_yoneda)

namespace SGA.SGA3.ExposeXI

variable {S : Scheme.{u}} {F : (Over S)ᵒᵖ ⥤ Type w}

section Local

/-- A family of flat maps, locally of finite presentation, whose images cover `Y`, generates a covering sieve for the topology fpqc. -/
lemma mem_fpqc_of_flat {B : Over S} (R : Sieve B) (h : ∀ y : B.left, ∃ (V : Over S) (k : V ⟶ B) (x : V.left), k.left x = y ∧ Flat k.left ∧
    LocallyOfFinitePresentation k.left ∧ R k) : R ∈ fpqc S B := by
  choose V k x hx h1 h2 hR using h
  rw [GrothendieckTopology.mem_over_iff]
  refine Scheme.fppfTopology_le_fpqcTopology _ ?_
  let 𝒰 : Scheme.Cover.{u} (Scheme.precoverage (@Flat ⊓ @LocallyOfFinitePresentation)) B.left :=
    Scheme.Cover.mkOfCovers B.left (fun y ↦ (V y).left) (fun y ↦ (k y).left) (fun y ↦ ⟨y, x y, hx y⟩) fun y ↦ ⟨h1 y, h2 y⟩
  refine GrothendieckTopology.superset_covering _ ?_ 𝒰.mem_grothendieckTopology
  rintro Z _ ⟨_, c, _, ⟨y⟩, rfl⟩
  rw [Sieve.overEquiv_iff]
  let c' : Over.mk ((c ≫ (k y).left) ≫ B.hom) ⟶ V y := Over.homMk c (by
    change c ≫ (V y).hom = (c ≫ (k y).left) ≫ B.hom
    rw [Category.assoc]
    exact congrArg (c ≫ ·) (Over.w (k y)).symm)
  have e : (Over.homMk (c ≫ (k y).left) rfl : Over.mk ((c ≫ (k y).left) ≫ B.hom) ⟶ B) = c' ≫ k y := Over.OverMorphism.ext rfl
  change R (Over.homMk (c ≫ (k y).left) rfl : Over.mk ((c ≫ (k y).left) ≫ B.hom) ⟶ B)
  rw [e]
  exact R.downward_closed (hR y) c'

variable (hF : Presieve.IsSheaf (fpqc S) F)
include hF

/-- A section `v ∈ F(X)` is an open chart if maps to `X` with the same image in `F` are equal, and if maps to `X` can be lifted locally: let `φ ∈ F(T)`
come from a map to `X` after a base change `f : T' ⟶ T`. Then for every point in the image of `f`, the section `φ` comes from a map to `X` over
a flat scheme of finite presentation over `T` whose image contains the point. -/
theorem isOpenChart_of_local {X : Over S} (v : F.obj (op X)) (hu : ∀ ⦃T : Over S⦄ (g g' : T ⟶ X), F.map g.op v = F.map g'.op v → g = g')
    (hl : ∀ ⦃T T' : Over S⦄ (φ : F.obj (op T)) (f : T' ⟶ T) (g' : T' ⟶ X), F.map g'.op v = F.map f.op φ → ∀ t' : T'.left,
      ∃ (V : Over S) (h : V ⟶ T) (x : V.left) (g : V ⟶ X), h.left x = f.left t' ∧ Flat h.left ∧ LocallyOfFinitePresentation h.left ∧
        F.map g.op v = F.map h.op φ) : IsOpenChart v := by
  intro T φ
  -- the open subset over which `φ` comes from `X` locally
  let s : Set T.left := {t | ∃ (V : Over S) (h : V ⟶ T) (x : V.left) (g : V ⟶ X), h.left x = t ∧ Flat h.left ∧
    LocallyOfFinitePresentation h.left ∧ F.map g.op v = F.map h.op φ}
  have hs : IsOpen s := isOpen_iff_mem_nhds.mpr fun t ⟨V, h, x, g, hx, h1, h2, h3⟩ ↦ by
    refine Filter.mem_of_superset (h.left.isOpenMap.isOpen_range.mem_nhds ⟨x, hx⟩) ?_
    rintro _ ⟨y, rfl⟩
    exact ⟨V, h, y, g, rfl, h1, h2, h3⟩
  let O : T.left.Opens := ⟨s, hs⟩
  let Y : Over S := Over.mk (O.ι ≫ T.hom)
  let i : Y ⟶ T := openIncl O
  have hmi : Mono i := (Over.forget S).mono_of_mono_map (inferInstanceAs (Mono O.ι))
  have hfac ⦃Z : Over S⦄ (f : Z ⟶ T) (hf : Set.range f.left ⊆ s) : ∃ f' : Z ⟶ Y, f' ≫ i = f := by
    have hr : Set.range f.left ⊆ Set.range O.ι := by
      rw [Scheme.Opens.range_ι]
      exact hf
    refine ⟨Over.homMk (IsOpenImmersion.lift O.ι f.left hr) ?_, Over.OverMorphism.ext (IsOpenImmersion.lift_fac _ _ _)⟩
    change _ ≫ O.ι ≫ T.hom = _
    rw [IsOpenImmersion.lift_fac_assoc, Over.w f]
  -- the sieve of the maps to `O` over which `φ` comes from `X`
  let R : Sieve Y :=
    { arrows Z k := ∃ e : Z ⟶ X, F.map e.op v = F.map (k ≫ i).op φ
      downward_closed := by
        rintro Z Z' k ⟨e, he⟩ g
        exact ⟨g ≫ e, by rw [← map_map_op, he, map_map_op, Category.assoc]⟩ }
  have hR : R ∈ fpqc S Y := by
    refine mem_fpqc_of_flat R fun y ↦ ?_
    obtain ⟨V, h, x, g, hx, h1, h2, h3⟩ : O.ι y ∈ s := y.2
    obtain ⟨h', hh'⟩ := hfac h (by
      rintro _ ⟨z, rfl⟩
      exact ⟨V, h, z, g, rfl, h1, h2, h3⟩)
    have hl : h'.left ≫ O.ι = h.left := congrArg CommaMorphism.left hh'
    refine ⟨V, h', x, O.ι.isOpenEmbedding.injective ?_, ?_, ?_, g, by rw [hh', h3]⟩
    · rw [← Scheme.Hom.comp_apply, hl, hx]
    · refine MorphismProperty.of_postcomp @Flat (W' := @IsOpenImmersion) h'.left O.ι inferInstance ?_
      rw [hl]
      exact h1
    · refine MorphismProperty.of_postcomp @LocallyOfFinitePresentation (W' := @IsOpenImmersion) h'.left O.ι inferInstance ?_
      rw [hl]
      exact h2
  choose e he using fun (Z : Over S) (k : Z ⟶ Y) (hk : R k) ↦ (hk : ∃ e : Z ⟶ X, F.map e.op v = F.map (k ≫ i).op φ)
  obtain ⟨g, hg, -⟩ := isSheaf_yoneda X R hR (fun Z k hk ↦ e Z k hk) ((Presieve.compatible_iff_sieveCompatible _).mpr fun Z Z' k m hk ↦ by
    refine hu _ _ ?_
    change F.map (e Z' (m ≫ k) _).op v = F.map (m ≫ e Z k hk).op v
    rw [← map_map_op, he, he, map_map_op, Category.assoc])
  have hg' ⦃Z : Over S⦄ (k : Z ⟶ Y) (hk : R k) : k ≫ g = e Z k hk := hg k hk
  refine ⟨O, g, ?_, fun T' f g' hfg ↦ ?_⟩
  · refine (hF R hR).isSeparatedFor.ext fun Z k hk ↦ ?_
    rw [map_map_op, hg' k hk, he, map_map_op]
  · obtain ⟨f', hf'⟩ := hfac f (by
      rintro _ ⟨t', rfl⟩
      obtain ⟨V, h, x, g, hx, h1, h2, h3⟩ := hl φ f g' hfg t'
      exact ⟨V, h, x, g, hx, h1, h2, h3⟩)
    refine ⟨f', hf', ?_⟩
    have hk : R f' := ⟨g', by rw [hf', hfg]⟩
    rw [hg' f' hk]
    exact hu _ _ (by rw [he, hf', hfg])

end Local

section Union

/-- The points of `T` near which a section comes from an open chart: it is enough that the section comes from the chart after some base change. -/
lemma IsOpenChart.exists_residue {X : Over S} {v : F.obj (op X)} (hv : IsOpenChart v) {T T' : Over S} (φ : F.obj (op T)) (f : T' ⟶ T) (g' : T' ⟶ X)
    (h : F.map g'.op v = F.map f.op φ) (t' : T'.left) : ∃ g : Over.mk (T.left.fromSpecResidueField (f.left t') ≫ T.hom) ⟶ X,
      F.map g.op v = F.map (residuePoint (f.left t')).op φ := by
  obtain ⟨O, g, hg, hO⟩ := hv φ
  obtain ⟨f', hf', -⟩ := hO f g' h
  have h1 : f'.left ≫ O.ι = f.left := congrArg CommaMorphism.left hf'
  have ht : f.left t' ∈ O := by
    rw [← h1, Scheme.Hom.comp_apply]
    exact (f'.left t').2
  have hr : Set.range (T.left.fromSpecResidueField (f.left t')) ⊆ Set.range O.ι := by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨y, rfl⟩
    rw [T.left.fromSpecResidueField_apply]
    exact ht
  let l : Over.mk (T.left.fromSpecResidueField (f.left t') ≫ T.hom) ⟶ Over.mk (O.ι ≫ T.hom) := Over.homMk (IsOpenImmersion.lift O.ι _ hr) (by
    change IsOpenImmersion.lift O.ι _ hr ≫ O.ι ≫ T.hom = _
    rw [IsOpenImmersion.lift_fac_assoc]
    rfl)
  have hl : l ≫ openIncl O = residuePoint (f.left t') := Over.OverMorphism.ext (IsOpenImmersion.lift_fac _ _ _)
  exact ⟨l ≫ g, by rw [← map_map_op, hg, map_map_op, hl]⟩

/-- Near a point where a section comes from an open chart, it comes from the chart. -/
lemma IsOpenChart.exists_opens {X : Over S} {v : F.obj (op X)} (hv : IsOpenChart v) {T T' : Over S} (φ : F.obj (op T)) (f : T' ⟶ T) (g' : T' ⟶ X)
    (h : F.map g'.op v = F.map f.op φ) (t' : T'.left) : ∃ (O : T.left.Opens) (g : Over.mk (O.ι ≫ T.hom) ⟶ X), f.left t' ∈ O ∧
      F.map g.op v = F.map (openIncl O).op φ := by
  obtain ⟨O, g, hg, hO⟩ := hv φ
  obtain ⟨f', hf', -⟩ := hO f g' h
  have h1 : f'.left ≫ O.ι = f.left := congrArg CommaMorphism.left hf'
  refine ⟨O, g, ?_, hg⟩
  rw [← h1, Scheme.Hom.comp_apply]
  exact (f'.left t').2

variable {ι : Type u} (X : ι → Over S) (v : ∀ i, F.obj (op (X i)))

/-- A section that comes from one of the charts `v i` near every point. -/
def IsCoveredBy ⦃T : Over S⦄ (φ : F.obj (op T)) : Prop :=
  ∀ t : T.left, ∃ (i : ι) (O : T.left.Opens) (g : Over.mk (O.ι ≫ T.hom) ⟶ X i), t ∈ O ∧ F.map g.op (v i) = F.map (openIncl O).op φ

variable {X v}

lemma IsCoveredBy.map {T T' : Over S} {φ : F.obj (op T)} (hφ : IsCoveredBy X v φ) (f : T' ⟶ T) : IsCoveredBy X v (F.map f.op φ) := fun t' ↦ by
  obtain ⟨i, O, g, ht, hg⟩ := hφ (f.left t')
  let f' : Over.mk ((f.left ⁻¹ᵁ O).ι ≫ T'.hom) ⟶ Over.mk (O.ι ≫ T.hom) := Over.homMk (f.left ∣_ O) (by
    change f.left ∣_ O ≫ O.ι ≫ T.hom = (f.left ⁻¹ᵁ O).ι ≫ T'.hom
    rw [morphismRestrict_ι_assoc, Over.w])
  refine ⟨i, f.left ⁻¹ᵁ O, f' ≫ g, ht, ?_⟩
  have h1 : f' ≫ openIncl O = openIncl (f.left ⁻¹ᵁ O) ≫ f := Over.OverMorphism.ext (morphismRestrict_ι f.left O)
  rw [← map_map_op, hg, map_map_op, map_map_op, h1]

/-- The functor of the sections that come from the charts. -/
def coveredFunctor (X : ι → Over S) (v : ∀ i, F.obj (op (X i))) : (Over S)ᵒᵖ ⥤ Type w where
  obj T := {φ : F.obj T // IsCoveredBy X v (T := T.unop) φ}
  map {T T'} f := TypeCat.ofHom fun φ : {φ : F.obj T // IsCoveredBy X v (T := T.unop) φ} ↦ ⟨F.map f φ.1, φ.2.map f.unop⟩
  map_id T := ConcreteCategory.hom_ext _ _ fun φ ↦ Subtype.ext (by
    change F.map (𝟙 T) φ.1 = φ.1
    rw [F.map_id]
    rfl)
  map_comp f g := ConcreteCategory.hom_ext _ _ fun φ ↦ Subtype.ext (by
    change F.map (f ≫ g) φ.1 = F.map g (F.map f φ.1)
    rw [F.map_comp]
    rfl)

/-- A point of `T` is in the image of a member of a covering sieve. -/
lemma exists_point_of_mem {T : Over S} {R : Sieve T} (hR : R ∈ fpqc S T) (t : T.left) : ∃ (T' : Over S) (f : T' ⟶ T) (t' : T'.left),
    R f ∧ f.left t' = t := by
  obtain ⟨U, J, _, V, k, ht, -, hk, h1, h2, h3⟩ := exists_fpqc_of_mem ((GrothendieckTopology.mem_over_iff _ _).mp hR) t
  obtain ⟨z, hz⟩ := (Sigma.desc k).surjective ⟨t, ht⟩
  obtain ⟨y, hy⟩ := (sigmaOpenCover V).covers z
  let j : J := (sigmaOpenCover V).idx z
  refine ⟨Over.mk ((k j ≫ U.ι) ≫ T.hom), Over.homMk (k j ≫ U.ι) rfl, y, (Sieve.overEquiv_iff _ _).mp (hk j), ?_⟩
  have hy' : Sigma.ι V j y = z := hy
  change (k j ≫ U.ι) y = t
  have e : k j ≫ U.ι = Sigma.ι V j ≫ Sigma.desc k ≫ U.ι := by rw [Sigma.ι_desc_assoc]
  rw [e, Scheme.Hom.comp_apply, hy', Scheme.Hom.comp_apply, hz]
  rfl

lemma isSheaf_coveredFunctor (hF : Presieve.IsSheaf (fpqc S) F) (hv : ∀ i, IsOpenChart (v i)) : Presieve.IsSheaf (fpqc S) (coveredFunctor X v) := by
  intro T R hR x hx
  have hx' := (Presieve.compatible_iff_sieveCompatible x).mp hx
  obtain ⟨φ, hφ, hφ'⟩ := hF R hR (fun Z k hk ↦ (x k hk).1) ((Presieve.compatible_iff_sieveCompatible _).mpr fun Z Z' k m hk ↦
    congrArg Subtype.val (hx' k m hk))
  have hcov : IsCoveredBy X v φ := fun t ↦ by
    obtain ⟨T', f, t', hf, rfl⟩ := exists_point_of_mem hR t
    obtain ⟨i, O, g, ht, hg⟩ := (x f hf).2 t'
    have h1 : F.map f.op φ = (x f hf).1 := hφ f hf
    rw [← h1, map_map_op] at hg
    obtain ⟨O', g', hO', hg'⟩ := (hv i).exists_opens φ (openIncl O ≫ f) g hg ⟨t', ht⟩
    exact ⟨i, O', g', hO', hg'⟩
  refine ⟨⟨φ, hcov⟩, fun Z k hk ↦ Subtype.ext (hφ k hk), fun ψ hψ ↦ Subtype.ext (hφ' ψ.1 fun Z k hk ↦ congrArg Subtype.val (hψ k hk))⟩

/-- The union of a family of open charts is an open chart. -/
theorem exists_union_chart [∀ T, Small.{u} (F.obj T)] (hF : Presieve.IsSheaf (fpqc S) F) (hv : ∀ i, IsOpenChart (v i)) :
    ∃ (Y : Over S) (y : F.obj (op Y)), IsOpenChart y ∧ (∀ i, ∃ g : X i ⟶ Y, IsOpenImmersion g.left ∧ F.map g.op y = v i) ∧
      ∀ z : Y.left, ∃ (i : ι) (g : X i ⟶ Y) (x : (X i).left), g.left x = z ∧ F.map g.op y = v i := by
  let E := coveredFunctor X v
  have hsmall (T : (Over S)ᵒᵖ) : Small.{u} (E.obj T) := inferInstanceAs (Small.{u} {φ : F.obj T // IsCoveredBy X v (T := T.unop) φ})
  have hmem (i : ι) : IsCoveredBy X v (v i) := fun x ↦ by
    refine ⟨i, ⊤, openIncl ⊤, trivial, rfl⟩
  let v' (i : ι) : E.obj (op (X i)) := ⟨v i, hmem i⟩
  have hv' (i : ι) : IsOpenChart (F := E) (v' i) := by
    intro T φ
    obtain ⟨O, g, hg, hO⟩ := hv i φ.1
    exact ⟨O, g, Subtype.ext hg, fun T' f g' h ↦ hO f g' (congrArg Subtype.val h)⟩
  obtain ⟨Y, y, hy, hopen, hcov⟩ := exists_representing_of_charts (isSheaf_coveredFunctor hF hv) X v' hv' fun T φ t ↦ by
    obtain ⟨i, O, g, ht, hg⟩ := φ.2 t
    obtain ⟨g', hg'⟩ := (hv i).exists_residue φ.1 (openIncl O) g hg ⟨t, ht⟩
    exact ⟨i, g', Subtype.ext hg'⟩
  refine ⟨Y, y.1, ?_, fun i ↦ ?_, fun z ↦ ?_⟩
  · refine isOpenChart_of_local hF y.1 (fun T g g' h ↦ (hy T).1 (Subtype.ext h)) fun T T' φ f g' h t' ↦ ?_
    obtain ⟨i, g, x, hx, hg⟩ := hcov (g'.left t')
    obtain ⟨g₀, hg₀, hg₀'⟩ := hopen i
    obtain rfl : g = g₀ := (hy _).1 (hg.trans hg₀'.symm)
    -- near `t'`, the map `g'` goes to the chart
    let W : T'.left.Opens := g'.left ⁻¹ᵁ g.left.opensRange
    have hW : Set.range (W.ι ≫ g'.left) ⊆ Set.range g.left := by
      rintro _ ⟨w, rfl⟩
      exact w.2
    let l : Over.mk (W.ι ≫ T'.hom) ⟶ X i := Over.homMk (IsOpenImmersion.lift g.left (W.ι ≫ g'.left) hW) (by
      rw [← Over.w g, IsOpenImmersion.lift_fac_assoc, Category.assoc, Over.w]
      rfl)
    have hl : l ≫ g = openIncl W ≫ g' := Over.OverMorphism.ext (IsOpenImmersion.lift_fac _ _ _)
    have hi : F.map g.op y.1 = v i := congrArg Subtype.val hg
    obtain ⟨O, k, hO, hk⟩ := (hv i).exists_opens φ (openIncl W ≫ f) l (by
      rw [← hi, map_map_op, hl, ← map_map_op, h, map_map_op]) ⟨t', ⟨x, hx⟩⟩
    refine ⟨Over.mk (O.ι ≫ T.hom), openIncl O, ⟨f.left t', hO⟩, k ≫ g, rfl, inferInstanceAs (Flat O.ι),
      inferInstanceAs (LocallyOfFinitePresentation O.ι), ?_⟩
    rw [← map_map_op, hi, hk]
  · obtain ⟨g, hg, hg'⟩ := hopen i
    exact ⟨g, hg, congrArg Subtype.val hg'⟩
  · obtain ⟨i, g, x, hx, hg⟩ := hcov z
    exact ⟨i, g, x, hx, congrArg Subtype.val hg⟩

end Union

section Quotient

open SGA.SGA1.ExposeV (IsRightAction IsAdmissible SectionsAreInvariant)

variable (hF : Presieve.IsSheaf (fpqc S) F)

include hF in
/-- Two sections of a sheaf are equal if they are equal near every point. -/
lemma eq_of_forall_opens {T : Over S} {x y : F.obj (op T)} (h : ∀ t : T.left, ∃ O : T.left.Opens, t ∈ O ∧
    F.map (openIncl O).op x = F.map (openIncl O).op y) : x = y := by
  let R : Sieve T :=
    { arrows Z k := F.map k.op x = F.map k.op y
      downward_closed {Z Z'} k hk m := by rw [← map_map_op, hk, map_map_op] }
  have hR : R ∈ fpqc S T := mem_fpqc_of_flat R fun t ↦ by
    obtain ⟨O, ht, hO⟩ := h t
    exact ⟨Over.mk (O.ι ≫ T.hom), openIncl O, ⟨t, ht⟩, rfl, inferInstanceAs (Flat O.ι), inferInstanceAs (LocallyOfFinitePresentation O.ι), hO⟩
  exact (hF R hR).isSeparatedFor.ext fun Z k hk ↦ hk

/-- Two maps are equal if they are equal near every point. -/
lemma hom_eq_of_forall_opens {T Y : Over S} {x y : T ⟶ Y} (h : ∀ t : T.left, ∃ O : T.left.Opens, t ∈ O ∧ openIncl O ≫ x = openIncl O ≫ y) : x = y :=
  eq_of_forall_opens (F := yoneda.obj Y) (isSheaf_yoneda Y) h

/-- Two maps are equal if they are equal after flat base changes of finite presentation whose images cover the source. -/
lemma hom_eq_of_flat {T Y : Over S} {x y : T ⟶ Y} (h : ∀ t : T.left, ∃ (V : Over S) (k : V ⟶ T) (v : V.left), k.left v = t ∧ Flat k.left ∧
    LocallyOfFinitePresentation k.left ∧ k ≫ x = k ≫ y) : x = y := by
  let R : Sieve T :=
    { arrows Z k := k ≫ x = k ≫ y
      downward_closed {Z Z'} k hk m := by rw [Category.assoc, hk, Category.assoc] }
  exact (isSheaf_yoneda Y R (mem_fpqc_of_flat R h)).isSeparatedFor.ext fun Z k hk ↦ hk

variable {Δ : Type u} [Group Δ] [Finite Δ] {E : Over S} {ρ : Δ → (E ⟶ E)}

/-- The quotient of a scheme over `S` by a free and admissible action of a finite group: two points with the same image are conjugate, near every
point. -/
lemma exists_finite_quotient (h1 : ρ 1 = 𝟙 E) (hm : ∀ g h, ρ (g * h) = ρ g ≫ ρ h) (hadm : IsAdmissible fun g ↦ (ρ g).left)
    [LocallyOfFiniteType E.hom] (hfree : ∀ ⦃T : Over S⦄ (a : T ⟶ E) (_ : T.left) (g : Δ), a ≫ ρ g = a → g = 1) :
    ∃ (Q : Over S) (q : E ⟶ Q), IsFinite q.left ∧ Etale q.left ∧ Surjective q.left ∧ (∀ g, ρ g ≫ q = q) ∧
      ∀ ⦃T : Over S⦄ (a b : T ⟶ E), a ≫ q = b ≫ q → ∀ t : T.left, ∃ (O : T.left.Opens) (g : Δ), t ∈ O ∧
        openIncl O ≫ a = openIncl O ≫ b ≫ ρ g := by
  have hT : IsRightAction fun g ↦ (ρ g).left := ⟨by rw [h1]; rfl, fun g h ↦ by rw [hm]; rfl⟩
  obtain ⟨Y, p, hTp, hp, hsec⟩ := hadm
  have hTp' (g : Δ) : (ρ g).left ≫ p = p := hTp g
  have hq := SGA.SGA1.ExposeV.isQuotient_of_sectionsAreInvariant hT fun U _ ↦ hsec U
  have hE : ∀ g, (ρ g).left ≫ E.hom = E.hom := fun g ↦ Over.w (ρ g)
  let Q : Over S := Over.mk (hq.desc E.hom hE)
  let q : E ⟶ Q := Over.homMk p (hq.fac E.hom hE)
  have hfin : IsFinite p := by
    have : LocallyOfFiniteType (p ≫ Q.hom) := by
      have e : p ≫ Q.hom = E.hom := Over.w q
      rw [e]
      infer_instance
    exact SGA.SGA1.ExposeV.isFinite_of_locallyOfFiniteType_comp hT hTp (fun U _ ↦ hsec U) Q.hom
  have hin : ∀ x g, g ∈ SGA.SGA1.ExposeV.inertiaGroup (fun g ↦ (ρ g).left) x → g = 1 := fun x g hg ↦ by
    refine hfree (residuePoint x) (IsLocalRing.closedPoint (E.left.residueField x)) g (Over.OverMorphism.ext ?_)
    exact hg
  have het : Etale p := SGA.SGA1.ExposeV.etale_of_inertiaGroup_eq hT hTp hsec hin
  have htfae := (SGA.SGA1.ExposeV.principalCovering_tfae hT hTp).out 1 4
  obtain ⟨hs, -, -, hiso⟩ := htfae.mp ⟨hfin, hsec, hin⟩
  refine ⟨Q, q, hfin, het, hs, fun g ↦ Over.OverMorphism.ext (hTp g), fun T a b hab t ↦ ?_⟩
  have hab' : b.left ≫ p = a.left ≫ p := congrArg CommaMorphism.left hab.symm
  let Φ : ∐ (fun _ : Δ ↦ E.left) ⟶ pullback p p := Sigma.desc fun h : Δ ↦ pullback.lift (𝟙 E.left) (ρ h).left (by rw [Category.id_comp, hTp'])
  have hΦ : IsIso Φ := hiso
  have hiΦ : IsIso Φ := hΦ
  let m : T.left ⟶ ∐ (fun _ : Δ ↦ E.left) := pullback.lift b.left a.left hab' ≫ inv Φ
  obtain ⟨y, hy⟩ := (sigmaOpenCover fun _ : Δ ↦ E.left).covers (m t)
  let g : Δ := (sigmaOpenCover fun _ : Δ ↦ E.left).idx (m t)
  let ιg : E.left ⟶ ∐ (fun _ : Δ ↦ E.left) := Sigma.ι (fun _ : Δ ↦ E.left) g
  let O : T.left.Opens := m ⁻¹ᵁ ιg.opensRange
  have hr : Set.range (O.ι ≫ m) ⊆ Set.range ιg := by
    rintro _ ⟨z, rfl⟩
    exact z.2
  let w : O.toScheme ⟶ E.left := IsOpenImmersion.lift ιg (O.ι ≫ m) hr
  have hw : w ≫ ιg = O.ι ≫ m := IsOpenImmersion.lift_fac _ _ _
  have hw' : w ≫ pullback.lift (𝟙 E.left) (ρ g).left (by rw [Category.id_comp, hTp']) =
      O.ι ≫ pullback.lift b.left a.left hab' := by
    have e1 : ιg ≫ Φ = pullback.lift (𝟙 E.left) (ρ g).left (by rw [Category.id_comp, hTp']) := Sigma.ι_desc _ _
    rw [← e1, reassoc_of% hw]
    change O.ι ≫ (pullback.lift b.left a.left _ ≫ inv Φ) ≫ Φ = _
    rw [Category.assoc, IsIso.inv_hom_id, Category.comp_id]
  have hb : w = O.ι ≫ b.left := by
    have e2 := congrArg (· ≫ pullback.fst p p) hw'
    simpa only [Category.assoc, pullback.lift_fst, Category.comp_id] using e2
  have ha : w ≫ (ρ g).left = O.ι ≫ a.left := by
    have e2 := congrArg (· ≫ pullback.snd p p) hw'
    simpa only [Category.assoc, pullback.lift_snd] using e2
  refine ⟨O, g, ⟨y, hy⟩, Over.OverMorphism.ext ?_⟩
  change O.ι ≫ a.left = O.ι ≫ b.left ≫ (ρ g).left
  rw [← ha, hb, Category.assoc]

include hF in
/-- Let a finite group act freely and admissibly on `E`, and let `K ∈ F(E)` be invariant. Suppose that two points of `E` with the same image in `F` are
conjugate near every point, and that maps to `E` can be lifted locally. Then the quotient `Q` of `E` is an open chart of `F`. -/
theorem exists_quotient_chart (h1 : ρ 1 = 𝟙 E) (hm : ∀ g h, ρ (g * h) = ρ g ≫ ρ h) (hadm : IsAdmissible fun g ↦ (ρ g).left)
    [LocallyOfFiniteType E.hom] (hfree : ∀ ⦃T : Over S⦄ (a : T ⟶ E) (_ : T.left) (g : Δ), a ≫ ρ g = a → g = 1) (K : F.obj (op E))
    (hK : ∀ g, F.map (ρ g).op K = K)
    (hcon : ∀ ⦃T : Over S⦄ (a b : T ⟶ E), F.map a.op K = F.map b.op K → ∀ t : T.left, ∃ (O : T.left.Opens) (g : Δ), t ∈ O ∧
      openIncl O ≫ a = openIncl O ≫ b ≫ ρ g)
    (hl : ∀ ⦃T T' : Over S⦄ (φ : F.obj (op T)) (f : T' ⟶ T) (g' : T' ⟶ E), F.map g'.op K = F.map f.op φ → ∀ t' : T'.left,
      ∃ (V : Over S) (h : V ⟶ T) (x : V.left) (g : V ⟶ E), h.left x = f.left t' ∧ Flat h.left ∧ LocallyOfFinitePresentation h.left ∧
        F.map g.op K = F.map h.op φ) :
    ∃ (Q : Over S) (q : E ⟶ Q) (k : F.obj (op Q)), IsFinite q.left ∧ Etale q.left ∧ Surjective q.left ∧ F.map q.op k = K ∧ IsOpenChart k := by
  obtain ⟨Q, q, hfin, het, hs, hinv, hconj⟩ := exists_finite_quotient h1 hm hadm hfree
  -- maps to `E` with the same image in `Q` have the same image in `F`
  have hKq ⦃T : Over S⦄ (a b : T ⟶ E) (hab : a ≫ q = b ≫ q) : F.map a.op K = F.map b.op K := eq_of_forall_opens hF fun t ↦ by
    obtain ⟨O, g, ht, hO⟩ := hconj a b hab t
    refine ⟨O, ht, ?_⟩
    rw [map_map_op, map_map_op, hO, ← Category.assoc, ← map_map_op, hK]
  have hqK ⦃T : Over S⦄ (a b : T ⟶ E) (hab : F.map a.op K = F.map b.op K) : a ≫ q = b ≫ q := hom_eq_of_forall_opens fun t ↦ by
    obtain ⟨O, g, ht, hO⟩ := hcon a b hab t
    exact ⟨O, ht, by rw [← Category.assoc, hO, Category.assoc, Category.assoc, hinv]⟩
  -- the section over `Q`
  let R : Sieve Q :=
    { arrows Z k := ∃ e : Z ⟶ E, e ≫ q = k
      downward_closed := by
        rintro Z Z' k ⟨e, rfl⟩ m
        exact ⟨m ≫ e, Category.assoc _ _ _⟩ }
  have hR : R ∈ fpqc S Q := mem_fpqc_of_flat R fun y ↦ by
    obtain ⟨x, hx⟩ := q.left.surjective y
    exact ⟨E, q, x, hx, inferInstance, inferInstance, 𝟙 E, Category.id_comp _⟩
  choose e he using fun (Z : Over S) (k : Z ⟶ Q) (hk : R k) ↦ (hk : ∃ e : Z ⟶ E, e ≫ q = k)
  obtain ⟨k, hk, -⟩ := hF R hR (fun Z k hk ↦ F.map (e Z k hk).op K) ((Presieve.compatible_iff_sieveCompatible _).mpr fun Z Z' k m hk ↦ by
    change F.map (e Z' (m ≫ k) _).op K = F.map m.op (F.map (e Z k hk).op K)
    rw [map_map_op]
    exact hKq _ _ (by rw [he, Category.assoc, he]))
  have hqk : F.map q.op k = K := by
    have h2 : F.map q.op k = F.map (e E q ⟨𝟙 E, Category.id_comp _⟩).op K := hk q ⟨𝟙 E, Category.id_comp _⟩
    rw [h2, hKq (e E q ⟨𝟙 E, Category.id_comp _⟩) (𝟙 E) (by rw [he, Category.id_comp]), op_id, F.map_id]
    rfl
  -- maps to `Q` lift to `E` locally
  have hlift {T : Over S} (g : T ⟶ Q) (t : T.left) : ∃ (V : Over S) (h : V ⟶ T) (x : V.left) (e : V ⟶ E), h.left x = t ∧ Flat h.left ∧
      LocallyOfFinitePresentation h.left ∧ e ≫ q = h ≫ g := by
    let V : Over S := Over.mk (pullback.fst g.left q.left ≫ T.hom)
    let h : V ⟶ T := Over.homMk (pullback.fst g.left q.left) rfl
    let e : V ⟶ E := Over.homMk (pullback.snd g.left q.left) (by
      change pullback.snd g.left q.left ≫ E.hom = pullback.fst g.left q.left ≫ T.hom
      rw [← Over.w q, ← Over.w g, pullback.condition_assoc])
    obtain ⟨x, hx⟩ := (pullback.fst g.left q.left).surjective t
    exact ⟨V, h, x, e, hx, inferInstanceAs (Flat (pullback.fst g.left q.left)), inferInstanceAs (LocallyOfFinitePresentation (pullback.fst g.left q.left)),
      Over.OverMorphism.ext pullback.condition.symm⟩
  refine ⟨Q, q, k, hfin, het, hs, hqk, isOpenChart_of_local hF k (fun T g g' hgg ↦ ?_) fun T T' φ f g' hfg t' ↦ ?_⟩
  · refine hom_eq_of_flat fun t ↦ ?_
    obtain ⟨V, h, x, e, hx, hh1, hh2, he⟩ := hlift g t
    obtain ⟨V', h', x', e', hx', hh1', hh2', he'⟩ := hlift (h ≫ g') x
    refine ⟨V', h' ≫ h, x', ?_, ?_, ?_, ?_⟩
    · rw [Over.comp_left, Scheme.Hom.comp_apply, hx', hx]
    · rw [Over.comp_left]
      infer_instance
    · rw [Over.comp_left]
      infer_instance
    · have h2 : F.map (h' ≫ e).op K = F.map e'.op K := by
        rw [← hqk, map_map_op, map_map_op, he', Category.assoc, he, ← Category.assoc, ← Category.assoc, ← map_map_op F (h' ≫ h) g, hgg, map_map_op]
      have h3 := hqK _ _ h2
      rw [Category.assoc, he, he'] at h3
      rw [Category.assoc, Category.assoc, h3]
  · obtain ⟨V, h, x, e, hx, hh1, hh2, he⟩ := hlift g' t'
    obtain ⟨W, w, y, g, hy, hw1, hw2, hg⟩ := hl φ (h ≫ f) e (by rw [← hqk, map_map_op, he, ← map_map_op, hfg, map_map_op]) x
    refine ⟨W, w, y, g ≫ q, ?_, hw1, hw2, ?_⟩
    · rw [hy, Over.comp_left, Scheme.Hom.comp_apply, hx]
    · rw [← map_map_op, hqk, hg]

end Quotient

end SGA.SGA3.ExposeXI
