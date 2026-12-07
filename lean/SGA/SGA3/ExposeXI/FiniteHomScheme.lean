/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA3.ExposeXI.HomSchemeGeneral

/-!
# SGA 3, Exposé XI, 3.12 b)

* `exists_finiteHomScheme`: 3.12 b). Let `H` be a finite group of multiplicative type over any scheme `S`, and `G` an affine group scheme. The functor
  `Hom(H, G)` is represented by a scheme which is affine over `S`. If `G` is of finite type over `S`, so is this scheme.

Over an étale covering, `H` is diagonalizable, and the theorem is known (`TorsionHoms`). Affine schemes descend, and the local pieces can be glued
(`exists_homScheme_of_local`).
-/

set_option backward.isDefEq.respectTransparency.types false

universe u

open CategoryTheory Limits Opposite AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
open MonObj SGA.SGA3.ExposeVIII SGA.SGA3.ExposeIX SGA.SGA3.ExposeX GroupScheme GroupPoints
open SGA.SGA1.ExposeXI (RepresentsOver)

namespace SGA.SGA3.ExposeXI

section Gluing

variable {S : Scheme.{u}} {H G : Grp (Over S)}

/-- If `Hom(H, G)` is represented by schemes over the members of an open covering of `S`, it is represented by a scheme over `S`. A property of morphisms
which is local on the target passes from the pieces to the whole. -/
theorem exists_homScheme_of_local (P : MorphismProperty Scheme.{u}) [IsZariskiLocalAtTarget P]
    (hloc : ∀ s : S, ∃ (U : Scheme.{u}) (q : U ⟶ S) (Y : Over U)
      (y : HomSections ((GroupScheme.baseChange q).obj H) ((GroupScheme.baseChange q).obj G) Y), IsOpenImmersion q ∧ s ∈ Set.range q ∧ P Y.hom ∧
        ∀ (T : Over U) (φ : HomSections ((GroupScheme.baseChange q).obj H) ((GroupScheme.baseChange q).obj G) T), ∃! f : T ⟶ Y, y.res f = φ) :
    ∃ (Z : Over S) (z : HomSections H G Z), P Z.hom ∧ ∀ (T : Over S) (φ : HomSections H G T), ∃! f : T ⟶ Z, z.res f = φ := by
  choose U q Y y hq hs hY hy using hloc
  have hsmall (T : (Over S)ᵒᵖ) : Small.{u} ((homFunctor H G).obj T) := small_homFunctor T
  have hchart (s : S) : IsOpenChart (F := homFunctor H G) (pullSections (q s) (y s)) := isOpenChart_pullSections (q s) (y s) (hy s)
  obtain ⟨Z, z, hz, -, -⟩ := exists_representing_of_charts (F := homFunctor H G) isSheaf_homFunctor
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
  refine ⟨Z, z, ?_, hz'⟩
  -- over each piece, the two representing schemes are isomorphic
  refine (IsZariskiLocalAtTarget.iff_of_iSup_eq_top (P := P) (fun s : S ↦ (q s).opensRange)
    (top_unique fun s _ ↦ TopologicalSpace.Opens.mem_iSup.mpr ⟨s, hs s⟩)).mpr fun s ↦ ?_
  have hrep := existsUnique_pushSections (q s) z hz'
  let z' := pushSections (q s) (counitMap (q s) Z) z
  obtain ⟨a, ha, -⟩ := hy s _ z'
  obtain ⟨b, hb, -⟩ := hrep _ (y s)
  have ha : (y s).res a = z' := ha
  have hb : z'.res b = y s := hb
  have hid {T : Over (U s)} (φ : HomSections ((GroupScheme.baseChange (q s)).obj H) ((GroupScheme.baseChange (q s)).obj G) T) :
      φ.res (𝟙 T) = φ := HomSections.ext_app fun W f x ↦ by rw [HomSections.res_app, Category.comp_id]
  have hab : a ≫ b = 𝟙 _ := (hrep _ z').unique (y₁ := a ≫ b) (y₂ := 𝟙 _) (by
    change z'.res (a ≫ b) = z'
    rw [res_comp, hb, ha]) (hid z')
  have hba : b ≫ a = 𝟙 _ := (hy s _ (y s)).unique (y₁ := b ≫ a) (y₂ := 𝟙 _) (by
    rw [res_comp, ha, hb]) (hid (y s))
  have hai : IsIso a := ⟨b, hab, hba⟩
  have hal : IsIso a.left := (Over.forget _).map_isIso a
  have h1 : P (pullback.snd Z.hom (q s)) := by
    have h2 : a.left ≫ (Y s).hom = pullback.snd Z.hom (q s) := Over.w a
    rw [← h2]
    exact (P.cancel_left_of_respectsIso a.left _).mpr (hY s)
  have hqs := hq s
  -- the restriction of `Z` to the open subset is the base change along `q s`
  have hsq : IsPullback (pullback.fst Z.hom (q s)) (pullback.snd Z.hom (q s) ≫ (q s).isoOpensRange.hom) Z.hom (q s).opensRange.ι := by
    refine IsPullback.of_iso (IsPullback.of_hasPullback Z.hom (q s)) (Iso.refl _) (Iso.refl _) (q s).isoOpensRange (Iso.refl _) ?_ ?_ ?_ ?_
    · simp
    · simp
    · simp
    · simp [Scheme.Hom.isoOpensRange_hom_ι]
  let e := hsq.isoIsPullback _ _ (isPullback_morphismRestrict Z.hom (q s).opensRange).flip
  have he : e.hom ≫ (Z.hom ∣_ (q s).opensRange) = pullback.snd Z.hom (q s) ≫ (q s).isoOpensRange.hom :=
    IsPullback.isoIsPullback_hom_snd _ _ _ _
  rw [← P.cancel_left_of_respectsIso e.hom, he, P.cancel_right_of_respectsIso]
  exact h1

end Gluing

section Cover

/-- Near every point of an affine scheme, a group of multiplicative type and of finite type is diagonalizable over an affine étale covering. -/
lemma exists_affine_cover_near (A : CommRingCat.{u}) {H : Grp (Over (Spec A))} (hH : IsMultiplicativeType H) [LocallyOfFiniteType H.X.hom]
    (s : Spec A) : ∃ (U : (Spec A).Opens) (D : CommRingCat.{u}) (g : Spec D ⟶ U.toScheme) (M : Type u) (_ : CommGroup M), s ∈ U ∧
      IsAffine U.toScheme ∧ Surjective g ∧ Etale g ∧ Nonempty (Spec D) ∧
        IsSplitBy ((GroupScheme.baseChange g).obj ((GroupScheme.baseChange U.ι).obj H)) M := by
  obtain ⟨V, f, v, hf, hv, M, _, hM⟩ := exists_etale_isDiagonalizable hH s
  obtain ⟨_, ⟨B, hB, rfl⟩, hvB, -⟩ := V.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ v) isOpen_univ
  let C : CommRingCat.{u} := Γ(V, B)
  let i : Spec C ⟶ V := IsAffineOpen.fromSpec hB
  have hi : IsOpenImmersion i := inferInstanceAs (IsOpenImmersion (IsAffineOpen.fromSpec hB))
  have hir : Set.range i = B := IsAffineOpen.range_fromSpec hB
  let k : Spec C ⟶ Spec A := i ≫ f
  have hke : Etale k := inferInstance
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
  have hg₀e : Etale g₀ := inferInstance
  let D : CommRingCat.{u} := Γ(P, ⊤)
  let g : Spec D ⟶ U := P.isoSpec.inv ≫ g₀
  have hMk : IsSplitBy ((GroupScheme.baseChange k).obj H) M := IsSplitBy.of_comp hM i rfl
  have hMP : IsSplitBy ((GroupScheme.baseChange g).obj ((GroupScheme.baseChange U.ι).obj H)) M := by
    refine IsSplitBy.baseChange_of_eq (k := g ≫ U.ι) ?_ rfl
    refine IsSplitBy.of_comp hMk (P.isoSpec.inv ≫ pullback.fst k U.ι) ?_
    rw [Category.assoc, pullback.condition, Category.assoc]
  have hgs : Surjective g := inferInstance
  refine ⟨U, D, g, M, inferInstance, hsr, hUa, hgs, inferInstance, ?_, hMP⟩
  obtain ⟨p, -⟩ := g.surjective ⟨s, hsr⟩
  exact ⟨p⟩

variable {S : Scheme.{u}} {H G : Grp (Over S)}

/-- 3.12 b) over an affine base, if `H` is diagonalizable over an affine faithfully flat covering. -/
lemma exists_finiteHomScheme_of_cover [IsAffine S] (A : CommRingCat.{u}) (g : Spec A ⟶ S) [Flat g] [Surjective g]
    {N : Type u} [CommGroup N] [Finite N] (hH : IsSplitBy ((GroupScheme.baseChange g).obj H) N) [IsAffineHom G.X.hom] :
    ∃ (Y : Over S) (y : HomSections H G Y), (IsAffineHom Y.hom ∧ (LocallyOfFiniteType G.X.hom → LocallyOfFiniteType Y.hom)) ∧
      ∀ (T : Over S) (φ : HomSections H G T), ∃! f : T ⟶ Y, y.res f = φ := by
  let G' := (GroupScheme.baseChange g).obj G
  have hG2 : IsAffineHom G'.X.hom := inferInstanceAs (IsAffineHom (pullback.snd G.X.hom g))
  obtain ⟨eH⟩ := IsSplitBy.exists_specGrp_iso (R := A) hH
  obtain ⟨C, _, _, ⟨eG⟩⟩ := exists_specGrp_iso (R := A) G'
  let Y' : Over (Spec A) := specOver A (HomAlg A C N)
  have hy' := existsUnique_transSections eH eG (univHom A C N) existsUnique_univHom
  have hrep := representsOver_of_baseChange g _ hy'
  let gₒ : Over.mk g ⟶ 𝟙_ (Over S) := Over.homMk g (Category.comp_id _)
  have i1 : Surjective gₒ.left := ‹Surjective g›
  have i2 : Flat gₒ.left := ‹Flat g›
  have i3 : QuasiCompact gₒ.left := inferInstanceAs (QuasiCompact g)
  have i4 : IsAffineHom (mapPt g Y').left := inferInstanceAs (IsAffineHom (Spec.map _))
  obtain ⟨Y, f, u, k, haff, hu, hsq, -⟩ := RepresentsOver.descend isSheaf_smallHomFunctor gₒ hrep
  have hf : f.left = Y.hom := by simpa using! Over.w f
  refine ⟨Y, ofSmall u, ⟨hf ▸ haff, fun hG ↦ ?_⟩, fun T φ ↦ ?_⟩
  · have hiso : IsIso eG.inv.hom.hom.left := by
      have : IsIso eG.inv.hom.hom := inferInstanceAs (IsIso ((Grp.forget _).mapIso eG).inv)
      exact inferInstanceAs (IsIso ((Over.forget (Spec A)).map eG.inv.hom.hom))
    have hft : Algebra.FiniteType A C := by
      have h3 : LocallyOfFiniteType (Spec.map (CommRingCat.ofHom (algebraMap A C))) := by
        have h4 : eG.inv.hom.hom.left ≫ G'.X.hom = (specGrp A C).X.hom := Over.w _
        have h5 : LocallyOfFiniteType G'.X.hom := inferInstanceAs (LocallyOfFiniteType (pullback.snd G.X.hom g))
        have : LocallyOfFiniteType (specGrp A C).X.hom := by
          rw [← h4]
          infer_instance
        exact this
      rw [HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)] at h3
      exact (RingHom.finiteType_algebraMap (A := A) (B := C)).mp h3
    have h6 : LocallyOfFiniteType (mapPt g Y').left := by
      change LocallyOfFiniteType (Spec.map _)
      rw [HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)]
      exact (RingHom.finiteType_algebraMap (A := A) (B := HomAlg A C N)).mpr inferInstance
    rw [← hf]
    exact MorphismProperty.of_isPullback_of_descendsAlong (P := @LocallyOfFiniteType)
      (Q := (@Surjective ⊓ @Flat ⊓ @QuasiCompact : MorphismProperty Scheme.{u})) hsq.flip ⟨⟨i1, i2⟩, i3⟩ h6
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

/-- 3.12 b) near a point. -/
lemma exists_finiteHomScheme_near (hH : IsMultiplicativeType H) [IsFinite H.X.hom] [IsAffineHom G.X.hom] (s : S) :
    ∃ (U : Scheme.{u}) (q : U ⟶ S) (Y : Over U) (y : HomSections ((GroupScheme.baseChange q).obj H) ((GroupScheme.baseChange q).obj G) Y),
      IsOpenImmersion q ∧ s ∈ Set.range q ∧ (IsAffineHom Y.hom ∧ (LocallyOfFiniteType G.X.hom → LocallyOfFiniteType Y.hom)) ∧
        ∀ (T : Over U) (φ : HomSections ((GroupScheme.baseChange q).obj H) ((GroupScheme.baseChange q).obj G) T), ∃! f : T ⟶ Y, y.res f = φ := by
  obtain ⟨_, ⟨V, hV, rfl⟩, hsV, -⟩ := S.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ s) isOpen_univ
  let A : CommRingCat.{u} := Γ(S, V)
  let p : Spec A ⟶ S := IsAffineOpen.fromSpec hV
  have hp : IsOpenImmersion p := inferInstanceAs (IsOpenImmersion (IsAffineOpen.fromSpec hV))
  have hpr : Set.range p = V := IsAffineOpen.range_fromSpec hV
  obtain ⟨z, hz⟩ := hpr.ge hsV
  let H₁ := (GroupScheme.baseChange p).obj H
  let G₁ := (GroupScheme.baseChange p).obj G
  have hH1 : IsFinite H₁.X.hom := inferInstanceAs (IsFinite (pullback.snd H.X.hom p))
  have hG1 : IsAffineHom G₁.X.hom := inferInstanceAs (IsAffineHom (pullback.snd G.X.hom p))
  obtain ⟨U, D, g, N, _, hzU, hUa, hgs, hge, hne, hN⟩ := exists_affine_cover_near A (H := H₁) (hH.baseChange p) z
  let H₂ := (GroupScheme.baseChange U.ι).obj H₁
  let G₂ := (GroupScheme.baseChange U.ι).obj G₁
  have hH2 : IsFinite H₂.X.hom := inferInstanceAs (IsFinite (pullback.snd H₁.X.hom U.ι))
  have hG2 : IsAffineHom G₂.X.hom := inferInstanceAs (IsAffineHom (pullback.snd G₁.X.hom U.ι))
  have hfin : Finite N := (isFinite_diagonalizableGroup_iff (Spec D) N).mp (hN.of_hom (P := @IsFinite) hH2)
  obtain ⟨Y, y, hY, hy⟩ := exists_finiteHomScheme_of_cover (H := H₂) (G := G₂) D g hN
  have hft : LocallyOfFiniteType G.X.hom → LocallyOfFiniteType Y.hom := fun h ↦ by
    have h5 : LocallyOfFiniteType G₁.X.hom := inferInstanceAs (LocallyOfFiniteType (pullback.snd G.X.hom p))
    exact hY.2 (inferInstanceAs (LocallyOfFiniteType (pullback.snd G₁.X.hom U.ι)))
  exact ⟨U, U.ι ≫ p, Y, _, inferInstance, ⟨⟨z, hzU⟩, by rw [Scheme.Hom.comp_apply]; exact hz⟩, ⟨hY.1, hft⟩,
    existsUnique_transSections (GroupScheme.baseChangeComp p U.ι H) (GroupScheme.baseChangeComp p U.ι G) y hy⟩

/-- XI 3.12 b): let `H` be a finite group of multiplicative type over `S`, and `G` an affine group scheme over `S`. The functor `Hom(H, G)` is represented
by a scheme which is affine over `S`. -/
theorem exists_finiteHomScheme (hH : IsMultiplicativeType H) [IsFinite H.X.hom] [IsAffineHom G.X.hom] :
    ∃ (Y : Over S) (y : HomSections H G Y), IsAffineHom Y.hom ∧ ∀ (T : Over S) (φ : HomSections H G T), ∃! f : T ⟶ Y, y.res f = φ := by
  refine exists_homScheme_of_local @IsAffineHom fun s ↦ ?_
  obtain ⟨U, q, Y, y, h1, h2, h3, h4⟩ := exists_finiteHomScheme_near (G := G) hH s
  exact ⟨U, q, Y, y, h1, h2, h3.1, h4⟩

/-- XI 3.12 b), "of finite type": if moreover `G` is of finite type over `S`, then `Hom(H, G)` is represented by a scheme which is affine and of finite
type over `S`. (SGA also has "of finite presentation". This is not done here.) -/
theorem exists_finiteHomScheme_of_finiteType (hH : IsMultiplicativeType H) [IsFinite H.X.hom] [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom] :
    ∃ (Y : Over S) (y : HomSections H G Y), IsAffineHom Y.hom ∧ LocallyOfFiniteType Y.hom ∧
      ∀ (T : Over S) (φ : HomSections H G T), ∃! f : T ⟶ Y, y.res f = φ := by
  obtain ⟨Y, y, ⟨h1, h2⟩, h3⟩ := exists_homScheme_of_local (H := H) (G := G) (@IsAffineHom ⊓ @LocallyOfFiniteType) fun s ↦ by
    obtain ⟨U, q, Y, y, h1, h2, h3, h4⟩ := exists_finiteHomScheme_near (G := G) hH s
    exact ⟨U, q, Y, y, h1, h2, ⟨h3.1, h3.2 inferInstance⟩, h4⟩
  exact ⟨Y, y, h1, h2, h3⟩

end Cover

end SGA.SGA3.ExposeXI
