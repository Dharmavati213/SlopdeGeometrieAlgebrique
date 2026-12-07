/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import Mathlib.CategoryTheory.ShrinkYoneda
import SGA.SGA3.ExposeX.QuasiIsotrivial
import SGA.SGA3.ExposeXI.HomSchemeAnyBase
import SGA.SGA3.ExposeXI.HomSchemeQuasiAffine
import SGA.SGA3.ExposeXI.QuasiAffineDescent

/-!
# SGA 3, Exposé XI, 4.2

* `exists_homScheme_of_isMultiplicativeType`: 4.2. Let `H` be a group of multiplicative type and of finite type over any scheme `S`, and `G` a
  smooth affine group. The functor `Hom(H, G)` is represented by a smooth separated scheme over `S`.
* `exists_etale_lift_hom_of_isMultiplicativeType`: 5.8 b).

Over an étale covering, `H` is diagonalizable, and the theorem is known (`HomSchemeAnyBase`). The scheme descends, because its quasi-compact open
subschemes are quasi-affine (`HomSchemeQuasiAffine`, `QuasiAffineDescent`).
-/

set_option backward.isDefEq.respectTransparency.types false

universe u

open CategoryTheory Limits Opposite AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
open MonObj SGA.SGA3.ExposeVIII SGA.SGA3.ExposeIX SGA.SGA3.ExposeX GroupScheme
open SGA.SGA1.ExposeXI (RepresentsOver)

namespace SGA.SGA3.ExposeXI

section Shrink

variable {S : Scheme.{u}} (H G : Grp (Over S))

/-- The functor `Hom(H, G)`, with values in small sets. -/
noncomputable def smallHomFunctor : (Over S)ᵒᵖ ⥤ Type u where
  obj T := Shrink.{u} ((homFunctor H G).obj T)
  map f := TypeCat.ofHom fun x ↦ equivShrink _ ((homFunctor H G).map f ((equivShrink _).symm x))
  map_id T := by
    refine ConcreteCategory.hom_ext _ _ fun x ↦ (equivShrink _).symm.injective ?_
    refine ((equivShrink _).symm_apply_apply _).trans ?_
    rw [CategoryTheory.Functor.map_id]
    rfl
  map_comp f g := by
    refine ConcreteCategory.hom_ext _ _ fun x ↦ (equivShrink _).symm.injective ?_
    refine ((equivShrink _).symm_apply_apply _).trans ?_
    refine Eq.symm (((equivShrink _).symm_apply_apply _).trans ?_)
    rw [CategoryTheory.Functor.map_comp]
    exact congrArg ((homFunctor H G).map g) ((equivShrink _).symm_apply_apply _)

variable {H G}

/-- A homomorphism over `T`, as an element of `smallHomFunctor`. -/
noncomputable def toSmall {T : Over S} (φ : HomSections H G T) : (smallHomFunctor H G).obj (op T) := equivShrink ((homFunctor H G).obj (op T)) φ

/-- An element of `smallHomFunctor`, as a homomorphism over `T`. -/
noncomputable def ofSmall {T : Over S} (x : (smallHomFunctor H G).obj (op T)) : HomSections H G T :=
  (equivShrink ((homFunctor H G).obj (op T))).symm x

lemma ofSmall_toSmall {T : Over S} (φ : HomSections H G T) : ofSmall (toSmall φ) = φ :=
  (equivShrink ((homFunctor H G).obj (op T))).symm_apply_apply φ

lemma toSmall_ofSmall {T : Over S} (x : (smallHomFunctor H G).obj (op T)) : toSmall (ofSmall x) = x :=
  (equivShrink ((homFunctor H G).obj (op T))).apply_symm_apply x

lemma ofSmall_map {T T' : Over S} (f : T' ⟶ T) (x : (smallHomFunctor H G).obj (op T)) :
    ofSmall ((smallHomFunctor H G).map f.op x) = (ofSmall x).res f :=
  (equivShrink ((homFunctor H G).obj (op T'))).symm_apply_apply _

lemma isSheaf_smallHomFunctor : Presieve.IsSheaf (SGA.SGA1.ExposeXI.fpqc S) (smallHomFunctor H G) := by
  refine Presieve.isSheaf_of_nat_equiv (P₁ := homFunctor H G) (fun T ↦ equivShrink ((homFunctor H G).obj (op T))) (fun T T' f x ↦ ?_)
    isSheaf_homFunctor
  refine (equivShrink ((homFunctor H G).obj (op T))).symm.injective ?_
  refine ((equivShrink _).symm_apply_apply _).trans ?_
  refine Eq.symm (((equivShrink _).symm_apply_apply _).trans ?_)
  exact congrArg ((homFunctor H G).map f.op) ((equivShrink _).symm_apply_apply x)

end Shrink

section Descent

variable {S S' : Scheme.{u}} (g : S' ⟶ S) {H G : Grp (Over S)}

/-- If `Y'` represents `Hom` of the base changes to `S'`, then `Y'` represents the restriction of `Hom(H, G)` to the schemes over `S'`. -/
lemma representsOver_of_baseChange {Y' : Over S'} (y' : HomSections ((GroupScheme.baseChange g).obj H) ((GroupScheme.baseChange g).obj G) Y')
    (hy' : ∀ (T : Over S') (φ : HomSections ((GroupScheme.baseChange g).obj H) ((GroupScheme.baseChange g).obj G) T), ∃! f : T ⟶ Y', y'.res f = φ) :
    RepresentsOver (smallHomFunctor H G) (mapPt g Y') (toSmall (pullSections g y')) := by
  intro Z t
  let Z' : Over S' := Over.mk t.left
  let e : (Over.map g).obj Z' ≅ Z := Over.isoMk (Iso.refl _) ((Category.id_comp _).trans (Over.w t).symm)
  -- the value of the functor at a map over `t`
  have hval (φ : {φ : Z ⟶ (Over.map g).obj Y' // φ ≫ mapPt g Y' = t}) : ∃ φ' : Z' ⟶ Y', φ'.left = φ.1.left ∧
      (ofSmall ((smallHomFunctor H G).map φ.1.op (toSmall (pullSections g y')))).res e.hom = pullSections g (y'.res φ') := by
    let φ' : Z' ⟶ Y' := Over.homMk φ.1.left congr(($(φ.2)).left)
    refine ⟨φ', rfl, ?_⟩
    rw [ofSmall_map, ofSmall_toSmall, ← res_comp, ← res_pullSections]
    congr 1
  constructor
  · intro φ ψ h
    obtain ⟨φ', hφ, hφ'⟩ := hval φ
    obtain ⟨ψ', hψ, hψ'⟩ := hval ψ
    have h1 : pullSections g (y'.res φ') = pullSections g (y'.res ψ') := by
      rw [← hφ', ← hψ']
      exact congrArg (fun x ↦ (ofSmall x).res e.hom) h
    have h2 : φ' = ψ' := (hy' Z' _).unique rfl (pullSections_injective g h1).symm
    refine Subtype.ext (Over.OverMorphism.ext ?_)
    rw [← hφ, ← hψ, h2]
  · intro x
    obtain ⟨f, hf, -⟩ := hy' Z' (pushSections g e.hom (ofSmall x))
    let φ : Z ⟶ (Over.map g).obj Y' := e.inv ≫ (Over.map g).map f
    have hφ : φ ≫ mapPt g Y' = t := by
      refine Over.OverMorphism.ext ?_
      change (𝟙 _ ≫ f.left) ≫ Y'.hom = t.left
      rw [Category.id_comp]
      exact Over.w f
    refine ⟨⟨φ, hφ⟩, ?_⟩
    change (smallHomFunctor H G).map φ.op _ = x
    rw [← toSmall_ofSmall ((smallHomFunctor H G).map φ.op _), ofSmall_map, ofSmall_toSmall, res_comp, res_pullSections, hf,
      pullSections_pushSections, ← res_comp, Iso.inv_hom_id, HomSections.ext_app (φ := HomSections.res (𝟙 Z) (ofSmall x)) (ψ := ofSmall x)
        (fun W f y ↦ by rw [HomSections.res_app, Category.comp_id]), toSmall_ofSmall]

/-- 4.2 over an affine base, if `H` is diagonalizable over an affine faithfully flat covering of finite presentation. -/
theorem exists_homScheme_of_cover [IsAffine S] (A : CommRingCat.{u}) (g : Spec A ⟶ S) [Flat g] [Surjective g] [LocallyOfFinitePresentation g]
    {M : Type u} [CommGroup M] [Group.FG M] (hH : IsSplitBy ((GroupScheme.baseChange g).obj H) M) [Smooth G.X.hom] [IsAffineHom G.X.hom] :
    ∃ (Y : Over S) (y : HomSections H G Y), Smooth Y.hom ∧ ∀ (T : Over S) (φ : HomSections H G T), ∃! f : T ⟶ Y, y.res f = φ := by
  let G' := (GroupScheme.baseChange g).obj G
  have hG1 : Smooth G'.X.hom := inferInstanceAs (Smooth (pullback.snd G.X.hom g))
  have hG2 : IsAffineHom G'.X.hom := inferInstanceAs (IsAffineHom (pullback.snd G.X.hom g))
  obtain ⟨Y', y', h1, h2, hy'⟩ := exists_homScheme_of_split (G := G') hH
  -- the quasi-compact open subschemes are quasi-affine
  have hqa (W : Y'.left.Opens) (hW : IsCompact (W : Set Y'.left)) : W.toScheme.IsQuasiAffine := by
    obtain ⟨eH⟩ := IsSplitBy.exists_specGrp_iso (R := A) hH
    obtain ⟨C, _, _, ⟨eG⟩⟩ := exists_specGrp_iso (R := A) G'
    have hiso : IsIso eG.inv.hom.hom.left := by
      have : IsIso eG.inv.hom.hom := inferInstanceAs (IsIso ((Grp.forget _).mapIso eG).inv)
      exact inferInstanceAs (IsIso ((Over.forget (Spec A)).map eG.inv.hom.hom))
    have hft : Algebra.FiniteType A C := by
      have h3 : LocallyOfFiniteType (Spec.map (CommRingCat.ofHom (algebraMap A C))) := by
        have h4 : eG.inv.hom.hom.left ≫ G'.X.hom = (specGrp A C).X.hom := Over.w _
        have : LocallyOfFiniteType (specGrp A C).X.hom := by
          rw [← h4]
          infer_instance
        exact this
      rw [HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)] at h3
      exact (RingHom.finiteType_algebraMap (A := A) (B := C)).mp h3
    exact isQuasiAffine_of_isCompact (R := A) (C := C) (M := M) _ (existsUnique_transSections eH.symm eG.symm y' hy') W hW
  have hrep := representsOver_of_baseChange g y' hy'
  let gₒ : Over.mk g ⟶ 𝟙_ (Over S) := Over.homMk g (Category.comp_id _)
  have i1 : Surjective gₒ.left := ‹Surjective g›
  have i2 : Flat gₒ.left := ‹Flat g›
  have i3 : LocallyOfFinitePresentation gₒ.left := ‹LocallyOfFinitePresentation g›
  have i4 : IsAffine (𝟙_ (Over S)).left := ‹IsAffine S›
  have i5 : IsAffine (Over.mk g).left := inferInstanceAs (IsAffine (Spec A))
  obtain ⟨Y, f, u, k, hu, hsq, -⟩ := exists_descend_of_quasiAffine isSheaf_smallHomFunctor gₒ hqa hrep
  refine ⟨Y, ofSmall u, ?_, fun T φ ↦ ?_⟩
  · have hf : f.left = Y.hom := by simpa using! Over.w f
    rw [← hf]
    have h3 : Smooth (mapPt g Y').left := h1
    have : QuasiCompact g := inferInstance
    exact MorphismProperty.of_isPullback_of_descendsAlong (P := @Smooth)
      (Q := (@Surjective ⊓ @Flat ⊓ @QuasiCompact : MorphismProperty Scheme.{u})) hsq.flip ⟨⟨i1, i2⟩, this⟩ h3
  · obtain ⟨⟨a, ha⟩, ha'⟩ := (hu (toUnit T)).2 (toSmall φ)
    refine ⟨a, ?_, fun b hb ↦ ?_⟩
    · have h3 := congrArg ofSmall ha'
      dsimp only at h3 ⊢
      rw [ofSmall_toSmall] at h3
      rw [← h3]
      exact (ofSmall_map a u).symm
    · refine congrArg Subtype.val ((hu (toUnit T)).1 (a₁ := ⟨b, toUnit_unique _ _⟩) (a₂ := ⟨a, ha⟩) ?_)
      refine Eq.trans ?_ ha'.symm
      dsimp only at hb ⊢
      rw [← hb, ← toSmall_ofSmall ((smallHomFunctor H G).map b.op u), ofSmall_map]

end Descent

section Main

variable {S : Scheme.{u}} {H G : Grp (Over S)}

/-- 4.2 over a neighbourhood of a point of an affine base. -/
lemma exists_homScheme_near (A : CommRingCat.{u}) {H G : Grp (Over (Spec A))} (hH : IsMultiplicativeType H) [LocallyOfFiniteType H.X.hom]
    [Smooth G.X.hom] [IsAffineHom G.X.hom] (s : Spec A) : ∃ (U : Scheme.{u}) (q : U ⟶ Spec A) (Y : Over U)
      (y : HomSections ((GroupScheme.baseChange q).obj H) ((GroupScheme.baseChange q).obj G) Y), IsOpenImmersion q ∧ s ∈ Set.range q ∧ Smooth Y.hom ∧
        ∀ (T : Over U) (φ : HomSections ((GroupScheme.baseChange q).obj H) ((GroupScheme.baseChange q).obj G) T), ∃! f : T ⟶ Y, y.res f = φ := by
  obtain ⟨V, f, v, hf, hv, M, _, hM⟩ := exists_etale_isDiagonalizable hH s
  obtain ⟨_, ⟨B, hB, rfl⟩, hvB, -⟩ := V.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ v) isOpen_univ
  let C : CommRingCat.{u} := Γ(V, B)
  let i : Spec C ⟶ V := IsAffineOpen.fromSpec hB
  have hi : IsOpenImmersion i := inferInstanceAs (IsOpenImmersion (IsAffineOpen.fromSpec hB))
  have hir : Set.range i = B := IsAffineOpen.range_fromSpec hB
  let k : Spec C ⟶ Spec A := i ≫ f
  have hke : Etale k := inferInstance
  -- a principal open subset in the image
  have hsk : s ∈ Set.range k := by
    obtain ⟨z, hz⟩ := hir.ge hvB
    exact ⟨z, by rw [Scheme.Hom.comp_apply, hz, hv]⟩
  obtain ⟨_, ⟨_, ⟨r, rfl⟩, rfl⟩, hsr, hr⟩ := (PrimeSpectrum.isBasis_basic_opens (R := A)).exists_subset_of_mem_open hsk k.isOpenMap.isOpen_range
  let U : (Spec A).Opens := PrimeSpectrum.basicOpen r
  have hU : IsAffineOpen U := IsAffineOpen.Spec_basicOpen r
  have hUa : IsAffine U.toScheme := hU
  let P := pullback k U.ι
  let g₀ : P ⟶ U := pullback.snd k U.ι
  have hP : IsAffine P := inferInstance
  have hg₀ : Surjective g₀ := by
    refine ⟨fun x ↦ ?_⟩
    obtain ⟨z, hz⟩ := hr x.2
    obtain ⟨p, -, hp⟩ := AlgebraicGeometry.Scheme.Pullback.exists_preimage_pullback (f := k) (g := U.ι) z x hz
    exact ⟨p, hp⟩
  let D : CommRingCat.{u} := Γ(P, ⊤)
  let g : Spec D ⟶ U := P.isoSpec.inv ≫ g₀
  have hgs : Surjective g := inferInstance
  have hgf : Flat g := inferInstance
  have hgp : LocallyOfFinitePresentation g := inferInstance
  -- `H` is diagonalizable over the covering
  have hMk : IsSplitBy ((GroupScheme.baseChange k).obj H) M := IsSplitBy.of_comp hM i rfl
  have hMP : IsSplitBy ((GroupScheme.baseChange g).obj ((GroupScheme.baseChange U.ι).obj H)) M := by
    refine IsSplitBy.baseChange_of_eq (k := g ≫ U.ι) ?_ rfl
    refine IsSplitBy.of_comp hMk (P.isoSpec.inv ≫ pullback.fst k U.ι) ?_
    rw [Category.assoc, pullback.condition, Category.assoc]
  have hne : Nonempty (Spec D) := by
    obtain ⟨z⟩ : Nonempty U.toScheme := ⟨⟨s, hsr⟩⟩
    obtain ⟨p, -⟩ := g.surjective z
    exact ⟨p⟩
  have hfg : LocallyOfFiniteType ((GroupScheme.baseChange g).obj ((GroupScheme.baseChange U.ι).obj H)).X.hom := by
    have : LocallyOfFiniteType ((GroupScheme.baseChange U.ι).obj H).X.hom := inferInstanceAs (LocallyOfFiniteType (pullback.snd H.X.hom U.ι))
    exact inferInstanceAs (LocallyOfFiniteType (pullback.snd ((GroupScheme.baseChange U.ι).obj H).X.hom g))
  have : Group.FG M := IsSplitBy.fg (𝟙 (Spec D)) (IsSplitBy.baseChange hMP (𝟙 _))
  have hG1 : Smooth ((GroupScheme.baseChange U.ι).obj G).X.hom := inferInstanceAs (Smooth (pullback.snd G.X.hom U.ι))
  have hG2 : IsAffineHom ((GroupScheme.baseChange U.ι).obj G).X.hom := inferInstanceAs (IsAffineHom (pullback.snd G.X.hom U.ι))
  obtain ⟨Y, y, hY, hy⟩ := exists_homScheme_of_cover (H := (GroupScheme.baseChange U.ι).obj H) (G := (GroupScheme.baseChange U.ι).obj G) D g hMP
  exact ⟨U, U.ι, Y, y, inferInstance, by rw [Scheme.Opens.range_ι]; exact hsr, hY, hy⟩

/-- XI 4.2: let `H` be a group of multiplicative type and of finite type over `S`, and `G` a smooth affine group over `S`. The functor `Hom(H, G)` is
represented by a scheme which is smooth and separated over `S`. -/
theorem exists_homScheme_of_isMultiplicativeType (hH : IsMultiplicativeType H) [LocallyOfFiniteType H.X.hom] [Smooth G.X.hom]
    [IsAffineHom G.X.hom] : ∃ (Y : Over S) (y : HomSections H G Y), Smooth Y.hom ∧ IsSeparated Y.hom ∧
      ∀ (T : Over S) (φ : HomSections H G T), ∃! f : T ⟶ Y, y.res f = φ := by
  -- charts over open subschemes
  have hloc (s : S) : ∃ (U : Scheme.{u}) (q : U ⟶ S) (Y : Over U)
      (y : HomSections ((GroupScheme.baseChange q).obj H) ((GroupScheme.baseChange q).obj G) Y), IsOpenImmersion q ∧ s ∈ Set.range q ∧ Smooth Y.hom ∧
        ∀ (T : Over U) (φ : HomSections ((GroupScheme.baseChange q).obj H) ((GroupScheme.baseChange q).obj G) T), ∃! f : T ⟶ Y, y.res f = φ := by
    obtain ⟨_, ⟨V, hV, rfl⟩, hsV, -⟩ := S.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ s) isOpen_univ
    let A : CommRingCat.{u} := Γ(S, V)
    let p : Spec A ⟶ S := IsAffineOpen.fromSpec hV
    have hp : IsOpenImmersion p := inferInstanceAs (IsOpenImmersion (IsAffineOpen.fromSpec hV))
    have hpr : Set.range p = V := IsAffineOpen.range_fromSpec hV
    obtain ⟨z, hz⟩ := hpr.ge hsV
    have hH1 : LocallyOfFiniteType ((GroupScheme.baseChange p).obj H).X.hom := inferInstanceAs (LocallyOfFiniteType (pullback.snd H.X.hom p))
    have hG1 : Smooth ((GroupScheme.baseChange p).obj G).X.hom := inferInstanceAs (Smooth (pullback.snd G.X.hom p))
    have hG2 : IsAffineHom ((GroupScheme.baseChange p).obj G).X.hom := inferInstanceAs (IsAffineHom (pullback.snd G.X.hom p))
    obtain ⟨U, q, Y, y, hq, ⟨w, hw⟩, hY, hy⟩ := exists_homScheme_near A (G := (GroupScheme.baseChange p).obj G) (hH.baseChange p) z
    refine ⟨U, q ≫ p, Y, _, inferInstance, ⟨w, by rw [Scheme.Hom.comp_apply, hw, hz]⟩, hY,
      existsUnique_transSections (GroupScheme.baseChangeComp p q H) (GroupScheme.baseChangeComp p q G) y hy⟩
  choose U q Y y hq hs hY hy using hloc
  have hsmall (T : (Over S)ᵒᵖ) : Small.{u} ((homFunctor H G).obj T) := small_homFunctor T
  have hchart (s : S) : IsOpenChart (F := homFunctor H G) (pullSections (q s) (y s)) := isOpenChart_pullSections (q s) (y s) (hy s)
  obtain ⟨Z, z, hz, hopen, hcov⟩ := exists_representing_of_charts (F := homFunctor H G) isSheaf_homFunctor
    (fun s : S ↦ (Over.map (q s)).obj (Y s)) (fun s ↦ pullSections (q s) (y s)) hchart fun T φ t ↦ by
      let s : S := T.hom t
      have hr : Set.range (T.left.fromSpecResidueField t ≫ T.hom) ⊆ Set.range (q s) := by
        rintro _ ⟨w, rfl⟩
        rw [Scheme.Hom.comp_apply, T.left.fromSpecResidueField_apply]
        exact hs s
      let W : Over (U s) := Over.mk (IsOpenImmersion.lift (q s) (T.left.fromSpecResidueField t ≫ T.hom) hr)
      have hW : W.hom ≫ q s = T.left.fromSpecResidueField t ≫ T.hom := IsOpenImmersion.lift_fac _ _ _
      let d : (Over.map (q s)).obj W ⟶ T := Over.homMk (T.left.fromSpecResidueField t) hW.symm
      let c : Over.mk (T.left.fromSpecResidueField t ≫ T.hom) ⟶ (Over.map (q s)).obj W := Over.homMk (𝟙 _) ((Category.id_comp _).trans hW)
      have hcd : c ≫ d = residuePoint t := Over.OverMorphism.ext (Category.id_comp _)
      obtain ⟨g, hg, -⟩ := hy s W (pushSections (q s) d φ)
      refine ⟨s, c ≫ (Over.map (q s)).map g, ?_⟩
      change (pullSections (q s) (y s)).res (c ≫ (Over.map (q s)).map g) = HomSections.res (residuePoint t) φ
      rw [res_comp, res_pullSections, hg, pullSections_pushSections, ← res_comp, hcd]
  have hz' (T : Over S) (φ : HomSections H G T) : ∃! f : T ⟶ Z, HomSections.res f z = φ := by
    obtain ⟨f, hf⟩ := (hz T).2 φ
    exact ⟨f, hf, fun g hg ↦ (hz T).1 (hg.trans hf.symm)⟩
  -- `Z` is locally of finite presentation, since the charts are
  have hfp : LocallyOfFinitePresentation Z.hom := by
    choose j g x hx hg using hcov
    have hgo (p : Z.left) : IsOpenImmersion (g p).left := by
      obtain ⟨g', hg', h'⟩ := hopen (j p)
      have : g p = g' := (hz _).1 ((hg p).trans h'.symm)
      rw [this]
      exact hg'
    refine (IsZariskiLocalAtSource.iff_of_iSup_eq_top (P := @LocallyOfFinitePresentation) (fun p : Z.left ↦ (g p).left.opensRange)
      (top_unique fun p _ ↦ TopologicalSpace.Opens.mem_iSup.mpr ⟨p, x p, hx p⟩)).mpr fun p ↦ ?_
    have h1 : (g p).left.opensRange.ι ≫ Z.hom = (g p).left.isoOpensRange.inv ≫ ((Over.map (q (j p))).obj (Y (j p))).hom := by
      rw [← Over.w (g p), ← Category.assoc, Scheme.Hom.isoOpensRange_inv_comp]
    rw [h1]
    have := hY (j p)
    have := hq (j p)
    have h2 : LocallyOfFinitePresentation ((Over.map (q (j p))).obj (Y (j p))).hom :=
      inferInstanceAs (LocallyOfFinitePresentation ((Y (j p)).hom ≫ q (j p)))
    infer_instance
  have : IsSeparated G.X.hom := inferInstance
  exact ⟨Z, z, smooth_of_universal hH z hz', isSeparated_of_universal hH z hz', hz'⟩

/-- XI 5.8 b): let `H` be a group of multiplicative type and of finite type over `S`, and `G` a smooth affine group. A homomorphism `H ⟶ G` over the
residue field of a point `s` extends to an étale neighbourhood `U` of `s`. Here `c` is a point of `U` over `s` with the same residue field, and the
homomorphism `φ` over `U` has the given value at `c`. -/
theorem exists_etale_lift_hom_of_isMultiplicativeType (hH : IsMultiplicativeType H) [LocallyOfFiniteType H.X.hom] [Smooth G.X.hom]
    [IsAffineHom G.X.hom] (s : S) (φ₀ : HomSections H G (Over.mk (S.fromSpecResidueField s))) : ∃ (U : Scheme.{u}) (f : U ⟶ S)
      (c : Over.mk (S.fromSpecResidueField s) ⟶ Over.mk f) (φ : HomSections H G (Over.mk f)), Etale f ∧ φ.res c = φ₀ := by
  obtain ⟨Y, y, hs, hsep, hy⟩ := exists_homScheme_of_isMultiplicativeType (G := G) hH
  obtain ⟨x, hx, -⟩ := hy _ φ₀
  obtain ⟨U, i, c, het, hc⟩ := exists_etale_of_rational_point Y.hom s x.left (Over.w x)
  let i' : Over.mk (i ≫ Y.hom) ⟶ Y := Over.homMk i rfl
  let c' : Over.mk (S.fromSpecResidueField s) ⟶ Over.mk (i ≫ Y.hom) := Over.homMk c (by
    change c ≫ i ≫ Y.hom = S.fromSpecResidueField s
    rw [← Category.assoc, hc]
    exact Over.w x)
  have hci : c' ≫ i' = x := Over.OverMorphism.ext hc
  exact ⟨U, i ≫ Y.hom, c', y.res i', het, by rw [← res_comp, hci, hx]⟩

end Main

end SGA.SGA3.ExposeXI
