/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA3.ExposeXI.FiniteQuotientChart
import SGA.SGA3.ExposeXI.SubgroupCharts

/-!
# SGA 3, Exposé XI, 4.1: charts of pairs

Let `G` be a smooth affine group over `S`, and `H'` a group of multiplicative type and of finite type. A pair over `T` is a subgroup `K` of
multiplicative type of `G_T` with a homomorphism `H' ⟶ G` over `T` whose values lie in `K`.

* `pairFunctor H' G`: the functor of pairs. `isSheaf_pairFunctor`: it is a sheaf for the topology fpqc.
* `chartPair`: let `w : H' ⟶ H` be a homomorphism, with `H = D(M)`, and `v : H ⟶ G` a monomorphism over `U`. The pair of the image of `v` and
  the restriction of `v` to `H'`, composed with an automorphism of `H'`.
* `isOpenChart_chartPair`: if `U` is an open subscheme of the scheme of homomorphisms `H' ⟶ G`, if the restriction of `v` to `H'` is the universal
  homomorphism, and if the condition on centralizers holds, then this pair is an open chart.
-/

set_option backward.isDefEq.respectTransparency.types false

universe u

open CategoryTheory Limits Opposite AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory IsLocalRing
open MonObj SGA.SGA3.ExposeVIII SGA.SGA3.ExposeIX SGA.SGA3.ExposeX GroupScheme
open SGA.SGA1.ExposeXI (fpqc)

namespace SGA.SGA3.ExposeXI

variable {S : Scheme.{u}} {H' H G : Grp (Over S)} {T T' : Over S}

section Functor

variable (H' G) in
/-- The functor of the pairs of a subgroup `K` of multiplicative type of `G_T`, and a homomorphism `H' ⟶ G` over `T` with values in `K`. -/
noncomputable def pairFunctor : (Over S)ᵒᵖ ⥤ Type (u + 1) where
  obj T := {p : (multSubgroupFunctor G).obj T × HomSections H' G T.unop //
    ∀ ⦃Z : Over S⦄ (f : Z ⟶ T.unop) (y : Z ⟶ H'.X), p.2.app f y ∈ p.1.1.carrier f}
  map {T T'} g := TypeCat.ofHom fun p : {p : (multSubgroupFunctor G).obj T × HomSections H' G T.unop //
    ∀ ⦃Z : Over S⦄ (f : Z ⟶ T.unop) (y : Z ⟶ H'.X), p.2.app f y ∈ p.1.1.carrier f} ↦
      ⟨((multSubgroupFunctor G).map g p.1.1, p.1.2.res g.unop), fun _ f y ↦ p.2 (f ≫ g.unop) y⟩
  map_id T := ConcreteCategory.hom_ext _ _ fun p ↦ Subtype.ext (Prod.ext (by
    change (multSubgroupFunctor G).map (𝟙 T) p.1.1 = p.1.1
    rw [CategoryTheory.Functor.map_id]
    rfl) (res_id _))
  map_comp g h := ConcreteCategory.hom_ext _ _ fun p ↦ Subtype.ext (Prod.ext (by
    change (multSubgroupFunctor G).map (g ≫ h) p.1.1 = (multSubgroupFunctor G).map h ((multSubgroupFunctor G).map g p.1.1)
    rw [CategoryTheory.Functor.map_comp]
    rfl) (res_comp _ _ _))

/-- The subgroup of a pair. -/
noncomputable def pairSubgroup (p : (pairFunctor H' G).obj (op T)) : SubgroupSections G T := p.1.1.1

/-- The homomorphism of a pair. -/
noncomputable def pairHom (p : (pairFunctor H' G).obj (op T)) : HomSections H' G T := p.1.2

lemma pair_ext {p p' : (pairFunctor H' G).obj (op T)} (h : pairSubgroup p = pairSubgroup p') (h' : pairHom p = pairHom p') : p = p' :=
  Subtype.ext (Prod.ext (Subtype.ext h) h')

lemma isMultSubgroup_pairSubgroup (p : (pairFunctor H' G).obj (op T)) : IsMultSubgroup (pairSubgroup p) := p.1.1.2

lemma pairHom_mem (p : (pairFunctor H' G).obj (op T)) {Z : Over S} (f : Z ⟶ T) (y : Z ⟶ H'.X) :
    (pairHom p).app f y ∈ (pairSubgroup p).carrier f := p.2 f y

lemma pairSubgroup_map (g : T' ⟶ T) (p : (pairFunctor H' G).obj (op T)) :
    pairSubgroup ((pairFunctor H' G).map g.op p) = (pairSubgroup p).res g := rfl

lemma pairHom_map (g : T' ⟶ T) (p : (pairFunctor H' G).obj (op T)) : pairHom ((pairFunctor H' G).map g.op p) = (pairHom p).res g := rfl

/-- A pair, from its members. -/
noncomputable def mkPair (K : SubgroupSections G T) (hK : IsMultSubgroup K) (φ : HomSections H' G T)
    (h : ∀ ⦃Z : Over S⦄ (f : Z ⟶ T) (y : Z ⟶ H'.X), φ.app f y ∈ K.carrier f) : (pairFunctor H' G).obj (op T) := ⟨(⟨K, hK⟩, φ), h⟩

instance small_pairFunctor [IsAffineHom G.X.hom] (T : (Over S)ᵒᵖ) : Small.{u} ((pairFunctor H' G).obj T) :=
  have : Small.{u} (HomSections H' G T.unop) := small_homFunctor T
  inferInstanceAs (Small.{u} {p : (multSubgroupFunctor G).obj T × HomSections H' G T.unop //
    ∀ ⦃Z : Over S⦄ (f : Z ⟶ T.unop) (y : Z ⟶ H'.X), p.2.app f y ∈ p.1.1.carrier f})

/-- The functor of pairs is a sheaf for the topology fpqc. -/
theorem isSheaf_pairFunctor [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom] : Presieve.IsSheaf (fpqc S) (pairFunctor H' G) := by
  intro T R hR x hx
  have hx' := (Presieve.compatible_iff_sieveCompatible x).mp hx
  obtain ⟨K, hK, hKu⟩ := isSheaf_multSubgroupFunctor (G := G) R hR (fun Z k hk ↦ (x k hk).1.1)
    ((Presieve.compatible_iff_sieveCompatible _).mpr fun Z Z' k m hk ↦ congrArg (fun p ↦ p.1.1) (hx' k m hk))
  obtain ⟨φ, hφ, hφu⟩ := isSheaf_homFunctor (H := H') (G := G) R hR (fun Z k hk ↦ (x k hk).1.2)
    ((Presieve.compatible_iff_sieveCompatible _).mpr fun Z Z' k m hk ↦ congrArg (fun p ↦ p.1.2) (hx' k m hk))
  have hmem : ∀ ⦃Z : Over S⦄ (f : Z ⟶ T) (y : Z ⟶ H'.X), HomSections.app φ f y ∈ K.1.carrier f := fun Z f y ↦ by
    refine K.2.mem_of_sieve f _ (GrothendieckTopology.pullback_stable _ f hR) fun Z' k hk ↦ ?_
    have h1 := (x (k ≫ f) hk).2 (𝟙 Z') (k ≫ y)
    have h2 : K.1.res (k ≫ f) = (x (k ≫ f) hk).1.1.1 := congrArg Subtype.val (hK (k ≫ f) hk)
    have h3 : HomSections.res (k ≫ f) φ = (x (k ≫ f) hk).1.2 := hφ (k ≫ f) hk
    rw [← h2, ← h3, SubgroupSections.mem_res, HomSections.res_app, Category.id_comp, HomSections.app_comp] at h1
    exact h1
  refine ⟨⟨(K, φ), hmem⟩, fun Z k hk ↦ Subtype.ext (Prod.ext (hK k hk) (hφ k hk)), fun p hp ↦ Subtype.ext (Prod.ext ?_ ?_)⟩
  · exact hKu p.1.1 fun Z k hk ↦ congrArg (fun p ↦ p.1.1) (hp k hk)
  · exact hφu p.1.2 fun Z k hk ↦ congrArg (fun p ↦ p.1.2) (hp k hk)

end Functor

section Lift

/-- A map that sends all points to an open subset factors through it. -/
lemma exists_lift_openIncl (c : T' ⟶ T) (O : T.left.Opens) (h : ∀ x, c.left x ∈ O) : ∃ c₁ : T' ⟶ Over.mk (O.ι ≫ T.hom), c₁ ≫ openIncl O = c := by
  have hr : Set.range c.left ⊆ Set.range O.ι := by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨x, rfl⟩
    exact h x
  refine ⟨Over.homMk (IsOpenImmersion.lift O.ι c.left hr) ?_, Over.OverMorphism.ext (IsOpenImmersion.lift_fac _ _ _)⟩
  change _ ≫ O.ι ≫ T.hom = _
  rw [IsOpenImmersion.lift_fac_assoc, Over.w c]

lemma openIncl_lift_apply {c : T' ⟶ T} {O : T.left.Opens} {c₁ : T' ⟶ Over.mk (O.ι ≫ T.hom)} (h : c₁ ≫ openIncl O = c) (x : T'.left) :
    O.ι (c₁.left x) = c.left x := by
  rw [← h]
  rfl

end Lift

section Chart

variable {M : Type u} [CommGroup M] [Group.FG M] (hH : IsSplitBy H M) (w : H' ⟶ H) (β : H' ≅ H')

omit [Group.FG M] in
include hH in
lemma isMultiplicativeType_of_isSplitBy : IsMultiplicativeType H := isMultiplicativeType_of_isDiagonalizable hH.isDiagonalizable

include hH in
lemma locallyOfFiniteType_of_isSplitBy : LocallyOfFiniteType H.X.hom := by
  obtain ⟨e⟩ := hH
  have h1 : LocallyOfFiniteType (diagonalizableGroup S M).hom := inferInstance
  have hi : IsIso e.hom.hom.hom.left := inferInstanceAs (IsIso ((Over.forget S).mapIso ((Grp.forget _).mapIso e)).hom)
  have h2 : e.hom.hom.hom.left ≫ (diagonalizableGroup S M).hom = H.X.hom := Over.w e.hom.hom.hom
  rw [← h2]
  infer_instance

variable {U : Over S} {v : HomSections H G U} (hv : IsMonoSections v)

/-- The pair of the image of `v : H ⟶ G`, and the restriction of `v` along `w : H' ⟶ H`, composed with an automorphism of `H'`. -/
noncomputable def chartPair : (pairFunctor H' G).obj (op U) :=
  have : LocallyOfFiniteType H.X.hom := locallyOfFiniteType_of_isSplitBy hH
  mkPair (imageSections v) (isMultSubgroup_imageSections (isMultiplicativeType_of_isSplitBy hH) hv)
    (precompSections β.hom (precompSections w v)) fun _ _ y ↦ ⟨(y ≫ β.hom.hom.hom) ≫ w.hom.hom, rfl⟩

lemma pairSubgroup_chartPair : pairSubgroup (chartPair hH w β hv) = imageSections v := rfl

lemma pairHom_chartPair : pairHom (chartPair hH w β hv) = precompSections β.hom (precompSections w v) := rfl

omit [Group.FG M] in
lemma precompSections_hom_inv (φ : HomSections H' G T) : precompSections β.hom (precompSections β.inv φ) = φ := HomSections.ext_app fun Z f y ↦ by
  have h1 : β.hom.hom.hom ≫ β.inv.hom.hom = 𝟙 _ := congr(($(β.hom_inv_id)).hom.hom)
  rw [precompSections_app, precompSections_app, Category.assoc, h1, Category.comp_id]

omit [Group.FG M] in
lemma precompSections_inv_hom (φ : HomSections H' G T) : precompSections β.inv (precompSections β.hom φ) = φ := HomSections.ext_app fun Z f y ↦ by
  have h1 : β.inv.hom.hom ≫ β.hom.hom.hom = 𝟙 _ := congr(($(β.inv_hom_id)).hom.hom)
  rw [precompSections_app, precompSections_app, Category.assoc, h1, Category.comp_id]

variable (hH' : IsMultiplicativeType H') [LocallyOfFiniteType H'.X.hom] [Smooth G.X.hom] [IsAffineHom G.X.hom]
  {Z : Over S} (ζ : HomSections H' G Z) (hζ : ∀ (T : Over S) (φ : HomSections H' G T), ∃! f : T ⟶ Z, ζ.res f = φ)
  (i : U ⟶ Z) [IsOpenImmersion i.left] (hvi : precompSections w v = ζ.res i) (hcen : ∀ x, CentralizersAgreeAt w v x)

include hH' hζ hvi hcen in
/-- Let `Z` represent `Hom(H', G)`, and let `U` be an open subscheme of `Z`. Let `v : H ⟶ G` be a monomorphism over `U`, whose restriction to `H'` is
the universal homomorphism. If the condition on centralizers holds for `v` at all points, the pair defined by `v` is an open chart of the functor
of pairs. -/
theorem isOpenChart_chartPair : IsOpenChart (F := pairFunctor H' G) (chartPair hH w β hv) := by
  have hmH := isMultiplicativeType_of_isSplitBy hH
  have hfH : LocallyOfFiniteType H.X.hom := locallyOfFiniteType_of_isSplitBy hH
  have hmi : Mono i := (Over.forget S).mono_of_mono_map (inferInstanceAs (Mono i.left))
  have hft : LocallyOfFiniteType G.X.hom := inferInstance
  refine isOpenChart_of_local isSheaf_pairFunctor _ (fun T g g' h ↦ ?_) fun T T' p f g' h t' ↦ ?_
  · have h1 : (precompSections β.hom (precompSections w v)).res g = (precompSections β.hom (precompSections w v)).res g' := congrArg pairHom h
    have h2 : precompSections w (v.res g) = precompSections w (v.res g') := by
      rw [← precompSections_inv_hom β (precompSections w (v.res g)), ← precompSections_inv_hom β (precompSections w (v.res g'))]
      exact congrArg (precompSections β.inv) h1
    rw [← cancel_mono i]
    refine (hζ T _).unique (y₁ := g ≫ i) (y₂ := g' ≫ i) rfl ?_
    rw [res_comp, res_comp, ← hvi]
    exact h2.symm
  · let K := pairSubgroup p
    let ι' : HomSections H' G T := precompSections β.inv (pairHom p)
    have hKf : K.res f = imageSections (v.res g') := (congrArg pairSubgroup h).symm
    have hιf : ι'.res f = precompSections w (v.res g') := by
      have h1 : (pairHom p).res f = precompSections β.hom (precompSections w (v.res g')) := (congrArg pairHom h).symm
      rw [← precompSections_inv_hom β (precompSections w (v.res g')), ← h1]
      rfl
    -- over an étale neighbourhood, `K` is the image of a homomorphism `φ` from `H`
    let k : Type u := T'.left.residueField t'
    let c₀ : Over.mk (T'.left.fromSpecResidueField t' ≫ T'.hom) ⟶ T' := residuePoint t'
    obtain ⟨V, l, φ, k', _, q', c', j, hl, hlj, hφ, hKφ, hφc⟩ := (isMultSubgroup_pairSubgroup p).exists_etale_of_field hH (k := k)
      (T'.left.fromSpecResidueField t' ≫ T'.hom) (c₀ ≫ f) (φ₀ := v.res (c₀ ≫ g')) (hv.res _) (by
        rw [SubgroupSections.res_comp]
        exact congrArg (SubgroupSections.res c₀) hKf)
    have hjpt : (j ≫ c₀).left (closedPoint k') = t' := by
      change (T'.left.fromSpecResidueField t') (j.left (closedPoint k')) = t'
      exact T'.left.fromSpecResidueField_apply _ _
    -- the homomorphism `ι'` factors through `φ`
    obtain ⟨κ, hκ⟩ := exists_factor_sections hφ (ι'.res l) fun Z g y ↦ by
      rw [← hKφ]
      exact pairHom_mem p (g ≫ l) (y ≫ β.inv.hom.hom)
    have hκc : κ.res c' = (constSections w V).res c' := by
      refine compSections_injective (hφ.res c') ?_
      rw [← res_compSections, hκ, ← res_compSections, compSections_constSections, ← res_comp, hlj, res_comp, res_comp, hιf]
      change precompSections w ((v.res g').res c₀ |>.res j) = precompSections w (φ.res c')
      rw [hφc, res_comp]
    obtain ⟨W, hW, hκW⟩ := exists_opens_res_eq_of_isMultiplicativeType hH' hmH κ (constSections w V) q' c' (c'.left (closedPoint k')) rfl hκc
    let V₁ : Over S := Over.mk (W.ι ≫ V.hom)
    let φ₁ : HomSections H G V₁ := φ.res (openIncl W)
    have hιφ : ι'.res (openIncl W ≫ l) = precompSections w φ₁ := by
      rw [res_comp, ← hκ, res_compSections, hκW]
      rfl
    obtain ⟨c₁, hc₁⟩ := exists_lift_openIncl c' W fun x ↦ by
      rwa [Subsingleton.elim (α := PrimeSpectrum k') x (closedPoint k')]
    -- the map to `Z`
    obtain ⟨a, ha, -⟩ := hζ V₁ (precompSections w φ₁)
    have hva {X : Over S} (g : X ⟶ U) : ζ.res (g ≫ i) = precompSections w (v.res g) := by
      rw [res_comp, ← hvi]
      rfl
    have hca : c₁ ≫ a = (j ≫ c₀ ≫ g') ≫ i := by
      refine (hζ _ (precompSections w (v.res (j ≫ c₀ ≫ g')))).unique ?_ (hva _)
      rw [res_comp, ha]
      change precompSections w ((φ.res (openIncl W)).res c₁) = _
      rw [← res_comp, hc₁, hφc, ← res_comp]
    -- the part of `V₁` that maps to `U`
    let O : V₁.left.Opens := a.left ⁻¹ᵁ i.left.opensRange
    have hO (x : (Over.mk q').left) : c₁.left x ∈ O := by
      have h1 : a.left (c₁.left x) = i.left ((j ≫ c₀ ≫ g').left x) := by
        rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply]
        exact congrArg (fun m : Over.mk q' ⟶ Z ↦ m.left x) hca
      exact ⟨_, h1.symm⟩
    let V₂ : Over S := Over.mk (O.ι ≫ V₁.hom)
    obtain ⟨c₂, hc₂⟩ := exists_lift_openIncl c₁ O hO
    have hrO : Set.range (O.ι ≫ a.left) ⊆ Set.range i.left := by
      rintro _ ⟨x, rfl⟩
      exact x.2
    let g₂ : V₂ ⟶ U := Over.homMk (IsOpenImmersion.lift i.left (O.ι ≫ a.left) hrO) (by
      rw [← Over.w i, IsOpenImmersion.lift_fac_assoc, Category.assoc, Over.w a]
      rfl)
    have hg₂ : g₂ ≫ i = openIncl O ≫ a := Over.OverMorphism.ext (IsOpenImmersion.lift_fac _ _ _)
    have hcg : c₂ ≫ g₂ = j ≫ c₀ ≫ g' := by
      rw [← cancel_mono i, Category.assoc, hg₂, ← Category.assoc, hc₂, hca]
    let φ₂ : HomSections H G V₂ := φ₁.res (openIncl O)
    have hwφ : precompSections w (v.res g₂) = precompSections w φ₂ := by
      rw [← hva, hg₂, res_comp, ha]
      rfl
    have hpt : (v.res g₂).res c₂ = φ₂.res c₂ := by
      change _ = ((φ.res (openIncl W)).res (openIncl O)).res c₂
      rw [← res_comp, hcg, ← res_comp, ← res_comp, hc₂, hc₁, hφc, ← res_comp]
    let x₂ : V₂.left := c₂.left (closedPoint k')
    obtain ⟨W₃, hW₃, hW₃'⟩ := exists_res_eq_of_centralizersAgreeAt hmH hH' w (v.res g₂) φ₂ x₂ hwφ
      (res_residuePoint_eq_of_field q' c₂ x₂ rfl hpt) ((hcen _).res g₂ rfl)
    let V₃ : Over S := Over.mk (W₃.ι ≫ V₂.hom)
    let o : V₃ ⟶ V := openIncl W₃ ≫ openIncl O ≫ openIncl W
    have hox : o.left ⟨x₂, hW₃⟩ = c'.left (closedPoint k') := by
      have h1 := openIncl_lift_apply hc₁ (closedPoint k')
      have h2 := openIncl_lift_apply hc₂ (closedPoint k')
      change W.ι (O.ι x₂) = _
      rw [h2, h1]
    have hoi : IsOpenImmersion o.left := inferInstanceAs (IsOpenImmersion (W₃.ι ≫ O.ι ≫ W.ι))
    refine ⟨V₃, o ≫ l, ⟨x₂, hW₃⟩, openIncl W₃ ≫ g₂, ?_, ?_, ?_, pair_ext ?_ ?_⟩
    · rw [Over.comp_left, Scheme.Hom.comp_apply, hox, ← hjpt]
      have h1 := congrArg (fun m : Over.mk q' ⟶ T ↦ m.left (closedPoint k')) hlj
      exact h1
    · rw [Over.comp_left]
      infer_instance
    · rw [Over.comp_left]
      infer_instance
    · rw [pairSubgroup_map, pairSubgroup_chartPair, pairSubgroup_map, res_imageSections, res_comp, hW₃', SubgroupSections.res_comp]
      change _ = (K.res l).res o
      rw [hKφ, res_imageSections]
      change imageSections (((φ.res (openIncl W)).res (openIncl O)).res (openIncl W₃)) = _
      rw [← res_comp, ← res_comp]
      rfl
    · rw [pairHom_map, pairHom_chartPair, pairHom_map]
      change precompSections β.hom (precompSections w (v.res (openIncl W₃ ≫ g₂))) = _
      rw [res_comp, hW₃', ← precompSections_hom_inv β ((pairHom p).res (o ≫ l))]
      refine congrArg (precompSections β.hom) ?_
      change (precompSections w φ₁).res (openIncl W₃ ≫ openIncl O) = ι'.res (o ≫ l)
      rw [← hιφ, ← res_comp]
      simp only [o, Category.assoc]

end Chart

end SGA.SGA3.ExposeXI
