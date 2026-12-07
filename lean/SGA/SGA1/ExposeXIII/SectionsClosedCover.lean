/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import Mathlib.Topology.Spectral.ConstructibleTopology
import SGA.Foundations.Limits.FiniteEtale
import SGA.SGA1.ExposeX.SpecializationGeometric
import SGA.SGA1.ExposeXIII.SectionsThroughPoints

/-!
# Trivial coverings over the branches of a local scheme

Let `O` be a ring, `q : U ⟶ Spec O` flat, quasi-compact, surjective, with geometrically connected
fibres, and `π : V ⟶ U` étale. This file glues the triviality of `π` (in the form `HasSections`:
a section through every point) from closed subschemes of `Spec O`, or from integral extensions.

* `hasSections_of_isIntegral`: from a finite family of integral `O`-algebras `C j` which cover
  `Spec O` and such that the `Spec (C i ⊗ C j)` are connected.
* `exists_fg_hasSections`: for `O` local and `π` finite, if `π` is trivial over `O/𝔭`, it is trivial
  over `O/I` for some finitely generated `I ⊆ 𝔭`.
* `exists_finset_forall_exists_le`: if each minimal prime `𝔭` contains a finitely generated ideal
  `I 𝔭`, finitely many of the closed subsets `V(I 𝔭)` cover `Spec O` (compactness of the
  constructible topology). So `O` may have infinitely many minimal primes.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry TopologicalSpace Opposite Topology

namespace SGA.SGA1.ExposeXIII

open SGA.SGA1.ExposeIX

variable {O : CommRingCat.{u}} {U V : Scheme.{u}} (q : U ⟶ Spec O) (π : V ⟶ U)

section Integral

variable {J : Type u} {C : J → CommRingCat.{u}} (φ : ∀ j, O ⟶ C j)

/-- `U_{C i} ×_U U_{C j}` is connected when `Spec (C i) ×_{Spec O} Spec (C j)` is. -/
lemma connectedSpace_pullback_fst_fst [GeometricallyConnected q] [UniversallySubmersive q]
    (i j : J) [ConnectedSpace ↥(pullback (Spec.map (φ i)) (Spec.map (φ j)))] :
    ConnectedSpace ↥(pullback (pullback.fst q (Spec.map (φ i)))
      (pullback.fst q (Spec.map (φ j)))) := by
  let cᵢ := pullback.fst q (Spec.map (φ i))
  let cⱼ := pullback.fst q (Spec.map (φ j))
  have sq₁ : IsPullback (pullback.snd cᵢ cⱼ ≫ pullback.snd q (Spec.map (φ j)))
      (pullback.fst cᵢ cⱼ) (Spec.map (φ j)) (pullback.snd q (Spec.map (φ i)) ≫ Spec.map (φ i)) := by
    have := ((IsPullback.of_hasPullback cᵢ cⱼ).flip.paste_horiz
      (IsPullback.of_hasPullback q (Spec.map (φ j))).flip)
    rwa [pullback.condition] at this
  have sq₂ := (IsPullback.of_hasPullback (Spec.map (φ i)) (Spec.map (φ j))).flip
  let r : pullback cᵢ cⱼ ⟶ pullback (Spec.map (φ i)) (Spec.map (φ j)) :=
    sq₂.lift (pullback.snd cᵢ cⱼ ≫ pullback.snd q (Spec.map (φ j)))
      (pullback.fst cᵢ cⱼ ≫ pullback.snd q (Spec.map (φ i))) (by rw [sq₁.w, Category.assoc])
  have sq₃ : IsPullback r (pullback.fst cᵢ cⱼ) (pullback.fst (Spec.map (φ i)) (Spec.map (φ j)))
      (pullback.snd q (Spec.map (φ i))) := by
    refine IsPullback.of_right (h₁₂ := pullback.snd (Spec.map (φ i)) (Spec.map (φ j)))
      (h₂₂ := Spec.map (φ i)) (v₁₃ := Spec.map (φ j)) ?_ ?_ sq₂
    · rw [sq₂.lift_fst]
      exact sq₁
    · exact sq₂.lift_snd _ _ _
  have : GeometricallyConnected r := MorphismProperty.of_isPullback (P := @GeometricallyConnected)
    sq₃.flip (inferInstance : GeometricallyConnected (pullback.snd q (Spec.map (φ i))))
  have : UniversallySubmersive r := MorphismProperty.of_isPullback
    (P := @UniversallySubmersive) sq₃.flip
    (inferInstance : UniversallySubmersive (pullback.snd q (Spec.map (φ i))))
  exact connectedSpace_of_universallySubmersive r

/-- Gluing of trivial coverings along a finite family of integral `O`-algebras `C j`, jointly
surjective on spectra, such that the `Spec (C i) ×_{Spec O} Spec (C j)` are connected and some point
of `Spec O` lifts to all the `Spec (C j)`. -/
theorem hasSections_of_isIntegral [GeometricallyConnected q] [UniversallySubmersive q] [Etale π]
    [IsSeparated π] [Finite J] (hφ : ∀ j, (φ j).hom.IsIntegral)
    (hcov : ∀ x : Spec O, ∃ j, x ∈ Set.range (Spec.map (φ j))) (x₀ : Spec O)
    (hx₀ : ∀ j, x₀ ∈ Set.range (Spec.map (φ j)))
    (hconn : ∀ i j, ConnectedSpace ↥(pullback (Spec.map (φ i)) (Spec.map (φ j))))
    (h : ∀ j, HasSections (pullback.snd π (pullback.fst q (Spec.map (φ j))))) :
    HasSections π := by
  let c (j : J) : pullback q (Spec.map (φ j)) ⟶ U := pullback.fst q (Spec.map (φ j))
  have hc (j : J) : UniversallyClosed (c j) := by
    have : IsIntegralHom (Spec.map (φ j)) := (IsIntegralHom.SpecMap_iff).mpr (hφ j)
    infer_instance
  have hsurj : ∀ x : U, ∃ j, x ∈ Set.range (c j) := by
    intro x
    obtain ⟨j, y, hy⟩ := hcov (q x)
    obtain ⟨z, hz, -⟩ := Scheme.Pullback.exists_preimage_pullback x y hy.symm
    exact ⟨j, z, hz⟩
  have := universallySubmersive_desc c hsurj
  obtain ⟨u₀, hu₀⟩ := q.surjective x₀
  refine hasSections_of_universallySubmersive_desc c π (fun i j ↦ ?_) u₀ (fun j ↦ ?_) h
  · have := hconn i j
    have : ConnectedSpace ↥(pullback (c i) (c j)) := connectedSpace_pullback_fst_fst q φ i j
    infer_instance
  · obtain ⟨y, hy⟩ := hx₀ j
    obtain ⟨z, hz, -⟩ := Scheme.Pullback.exists_preimage_pullback u₀ y (hu₀.trans hy.symm)
    exact ⟨z, hz⟩

end Integral

section SpreadingOut

variable {R : Type u} [CommRing R] (p : Ideal R)

/-- The finitely generated ideals contained in `p`, ordered by inclusion. -/
abbrev FGSubideal : Type u := {I : Ideal R // I.FG ∧ I ≤ p}

instance : IsDirectedOrder (FGSubideal p) where
  directed I J := ⟨⟨I.1 ⊔ J.1, Submodule.FG.sup I.2.1 J.2.1, sup_le I.2.2 J.2.2⟩, (le_sup_left : I.1 ≤ I.1 ⊔ J.1),
    (le_sup_right : J.1 ≤ I.1 ⊔ J.1)⟩

instance : Nonempty (FGSubideal p) := ⟨⟨⊥, Submodule.fg_bot, bot_le⟩⟩

/-- The diagram `I ↦ R/I` of the finitely generated ideals contained in `p`. -/
@[simps]
noncomputable abbrev fgSubidealDiagram : FGSubideal p ⥤ CommRingCat.{u} where
  obj I := CommRingCat.of (R ⧸ I.1)
  map {I J} f := CommRingCat.ofHom (Ideal.Quotient.factor (leOfHom f : I.1 ≤ J.1))
  map_id I := by
    ext x
    rfl
  map_comp f g := by
    ext x
    rfl

/-- The cocone of the projections `R/I ⟶ R/p`. -/
@[simps]
noncomputable abbrev fgSubidealCocone : Cocone (fgSubidealDiagram p) where
  pt := CommRingCat.of (R ⧸ p)
  ι :=
    { app I := CommRingCat.ofHom (Ideal.Quotient.factor I.2.2)
      naturality I J f := by
        ext x
        rfl }

/-- `R/p` is the filtered colimit of the `R/I`, `I ⊆ p` finitely generated. -/
noncomputable def isColimitFGSubidealCocone : IsColimit (fgSubidealCocone p) := by
  have : ReflectsColimit (fgSubidealDiagram p) (forget CommRingCat.{u}) :=
    reflectsColimit_of_reflectsIsomorphisms _ _
  refine isColimitOfReflects (forget CommRingCat.{u})
    (Types.FilteredColimit.isColimitOf _ _ (fun (x : R ⧸ p) ↦ ?_)
    fun (I J : FGSubideal p) (xi : R ⧸ I.1) (xj : R ⧸ J.1) hij ↦ ?_)
  · obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
    exact ⟨⟨⊥, Submodule.fg_bot, bot_le⟩, Ideal.Quotient.mk _ x, rfl⟩
  · obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective xi
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective xj
    have hxy : x - y ∈ p := Ideal.Quotient.eq.mp hij
    let K : FGSubideal p := ⟨I.1 ⊔ J.1 ⊔ Ideal.span {x - y},
      Submodule.FG.sup (Submodule.FG.sup I.2.1 J.2.1) (Submodule.fg_span_singleton _), sup_le (sup_le I.2.2 J.2.2)
      ((Ideal.span_singleton_le_iff_mem _).mpr hxy)⟩
    refine ⟨K, homOfLE ((le_sup_left : I.1 ≤ I.1 ⊔ J.1).trans le_sup_left),
      homOfLE ((le_sup_right : J.1 ≤ I.1 ⊔ J.1).trans le_sup_left), ?_⟩
    exact Ideal.Quotient.eq.mpr ((le_sup_right : _ ≤ K.1) (Ideal.mem_span_singleton_self _))

/-- The diagram `I ↦ Spec R/I`. -/
noncomputable abbrev fgSubidealSchemeDiagram : (FGSubideal p)ᵒᵖ ⥤ Scheme.{u} :=
  (fgSubidealDiagram p).op ⋙ Scheme.Spec

/-- The cone of the closed immersions `Spec R/p ⟶ Spec R/I`. -/
noncomputable abbrev fgSubidealCone : Cone (fgSubidealSchemeDiagram p) :=
  Scheme.Spec.mapCone (fgSubidealCocone p).op

/-- `Spec R/p` is the limit of the `Spec R/I`, `I ⊆ p` finitely generated. -/
noncomputable def isLimitFGSubidealCone : IsLimit (fgSubidealCone p) :=
  isLimitOfPreserves Scheme.Spec (isColimitFGSubidealCocone p).op

instance (I : (FGSubideal p)ᵒᵖ) : IsAffine ((fgSubidealSchemeDiagram p).obj I) :=
  inferInstanceAs (IsAffine (Spec _))

instance {I J : (FGSubideal p)ᵒᵖ} (f : I ⟶ J) : IsAffineHom ((fgSubidealSchemeDiagram p).map f) :=
  isAffineHom_of_isAffine _

/-- The closed immersion `Spec O/I ⟶ Spec O`. -/
noncomputable abbrev quotientSpec (I : Ideal O) : Spec (.of (O ⧸ I)) ⟶ Spec O :=
  Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I))

/-- Sections `b z` over a connected `Ul` of a finite étale `π`, whose restrictions to a nonempty
`Up ⟶ Ul` pass through every point of `V_{Up}`, pass through every point of `V_{Ul}`. -/
lemma hasSections_of_finite_family {Up Ul : Scheme.{u}} (g : Up ⟶ Ul) (cl : Ul ⟶ U)
    [ConnectedSpace Ul] [Nonempty Up] [Etale π] [IsFinite π] {T : Type*} [Finite T]
    (b : T → (Ul ⟶ V)) (hb : ∀ z, b z ≫ π = cl) {cp : Up ⟶ U} (hg : g ≫ cl = cp)
    (hT : ∀ y : ↥(pullback π cp), ∃ z, y ∈ Set.range
      (pullback.lift (g ≫ b z) (𝟙 _) (by rw [Category.assoc, hb, hg, Category.id_comp]) :
        Up ⟶ pullback π cp)) : HasSections (pullback.snd π cl) := by
  subst hg
  let s (z : T) : Ul ⟶ pullback π cl := pullback.lift (b z) (𝟙 _) (by rw [hb, Category.id_comp])
  have hs (z : T) : s z ≫ pullback.snd π cl = 𝟙 _ := pullback.lift_snd _ _ _
  let R : Set ↥(pullback π cl) := ⋃ z : T, Set.range (s z)
  have hR : IsClopen R := isClopen_iUnion_of_finite fun z ↦ isClopen_range_of_section _ (hs z)
  suffices hRu : R = Set.univ by
    intro y
    obtain ⟨z, hz⟩ := Set.mem_iUnion.mp (hRu ▸ Set.mem_univ y : y ∈ R)
    exact ⟨s z, hs z, hz⟩
  by_contra hne
  obtain ⟨y, hy⟩ : ∃ y, y ∉ R := by
    simpa [Set.eq_univ_iff_forall] using hne
  have hclo : IsClopen (pullback.snd π cl '' Rᶜ) :=
    ⟨(pullback.snd π cl).isClosedMap _ hR.compl.isClosed,
      (pullback.snd π cl).isOpenMap _ hR.compl.isOpen⟩
  have huniv := hclo.eq_univ ⟨_, y, hy, rfl⟩
  obtain ⟨x⟩ := ‹Nonempty Up›
  obtain ⟨y', hy', hy'x⟩ : g x ∈ pullback.snd π cl '' Rᶜ := huniv ▸ Set.mem_univ _
  obtain ⟨z', hz₁, hz₂⟩ := Scheme.Pullback.exists_preimage_pullback (f := pullback.snd π cl)
    (g := g) y' x hy'x
  let m : pullback (pullback.snd π cl) g ⟶ pullback π (g ≫ cl) :=
    pullback.lift (pullback.fst _ _ ≫ pullback.fst _ _) (pullback.snd _ _) (by
      rw [Category.assoc, pullback.condition, reassoc_of% pullback.condition (f := pullback.snd π cl)
        (g := g)])
  let m' : pullback π (g ≫ cl) ⟶ pullback π cl :=
    pullback.lift (pullback.fst _ _) (pullback.snd _ _ ≫ g) (by
      rw [Category.assoc, pullback.condition])
  have hmm' : m ≫ m' = pullback.fst _ _ := by
    apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst, pullback.lift_fst]
    · rw [Category.assoc, pullback.lift_snd, pullback.lift_snd_assoc, pullback.condition]
  obtain ⟨z, w, hw⟩ := hT (m z')
  refine hy' (Set.mem_iUnion.mpr ⟨z, g w, ?_⟩)
  rw [← hz₁, ← hmm', Scheme.Hom.comp_apply, ← hw, ← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply]
  refine congrArg (fun f : _ ⟶ pullback π cl ↦ f w) ?_
  have e₁ : s z ≫ pullback.fst π cl = b z := pullback.lift_fst _ _ _
  have e₂ : m' ≫ pullback.fst π cl = pullback.fst _ _ := pullback.lift_fst _ _ _
  have e₃ : m' ≫ pullback.snd π cl = pullback.snd _ _ ≫ g := pullback.lift_snd _ _ _
  apply pullback.hom_ext
  · rw [Category.assoc, Category.assoc, e₁, e₂, pullback.lift_fst]
  · rw [Category.assoc, Category.assoc, hs z, e₃, pullback.lift_snd_assoc, Category.comp_id,
      Category.id_comp]

/-- If the finite étale `π` is trivial over `O/𝔭` (`O` local), it is trivial over `O/I` for some
finitely generated `I ⊆ 𝔭`. -/
theorem exists_fg_hasSections [IsLocalRing O] [GeometricallyConnected q] [UniversallySubmersive q]
    [QuasiCompact q] [QuasiSeparated q] [Etale π] [IsFinite π] (𝔭 : Ideal O) [𝔭.IsPrime]
    (h : HasSections (pullback.snd π (pullback.fst q (quotientSpec 𝔭)))) :
    ∃ I : Ideal O, I.FG ∧ I ≤ 𝔭 ∧
      HasSections (pullback.snd π (pullback.fst q (quotientSpec I))) := by
  let E := fgSubidealSchemeDiagram 𝔭
  let C := fgSubidealCone 𝔭
  have hC : IsLimit C := isLimitFGSubidealCone 𝔭
  let j : (FGSubideal 𝔭)ᵒᵖ := op ⟨⊥, Submodule.fg_bot, bot_le⟩
  let β : E.obj j ⟶ Spec O := quotientSpec ⊥
  have hβ : IsIso β := by
    have : Function.Bijective (Ideal.Quotient.mk (⊥ : Ideal O)) :=
      ⟨(injective_iff_map_eq_zero _).mpr fun x hx ↦ by
        simpa using Ideal.Quotient.eq_zero_iff_mem.mp hx, Ideal.Quotient.mk_surjective⟩
    have : IsIso (CommRingCat.ofHom (Ideal.Quotient.mk (⊥ : Ideal O))) :=
      (ConcreteCategory.isIso_iff_bijective _).mpr this
    exact inferInstanceAs (IsIso (Spec.map _))
  let p₁ : U ⟶ E.obj j := q ≫ inv β
  have hp₁ : p₁ ≫ β = q := by simp [p₁]
  let Up := pullback q (quotientSpec 𝔭)
  have hEβ (k : (FGSubideal 𝔭)ᵒᵖ) (f : k ⟶ j) : E.map f ≫ β = quotientSpec k.unop.1 := by
    exact (Spec.map_comp _ _).symm
  have hCβ : C.π.app j ≫ β = quotientSpec 𝔭 := by
    exact (Spec.map_comp _ _).symm
  have hUp : IsPullback (pullback.fst q (quotientSpec 𝔭)) (pullback.snd _ _) p₁ (C.π.app j) := by
    refine (IsPullback.of_hasPullback q (quotientSpec 𝔭)).of_iso (Iso.refl _) (Iso.refl _)
      (Iso.refl _) (asIso β).symm (by simp) (by simp) (by simp [p₁]) ?_
    simp [← hCβ]
  let cone := Scheme.baseChangeConeOver (E := E) (c := C) (j := j) (p := p₁) hUp
  have hcone : IsLimit cone := Scheme.isLimitBaseChangeConeOver (E := E) (c := C) (j := j) (p := p₁) hC hUp
  let t : Scheme.baseChangeDiagramOver E p₁ ⟶ (Functor.const _).obj U :=
    { app k := pullback.fst p₁ (E.map k.hom)
      naturality k k' g := by
        refine (pullback.lift_fst _ _ _).trans ?_
        rfl }
  have := Scheme.compactSpace_baseChangeDiagram (E := E) p₁
  have := Scheme.quasiSeparatedSpace_baseChangeDiagram (E := E) p₁
  -- sections over `Up` through all points, finitely many
  choose a ha ha' using fun z ↦ exists_lift_of_hasSections
    (fun _ : PUnit.{u + 1} ↦ pullback.fst q (quotientSpec 𝔭)) π (j := PUnit.unit) h z
  have hlift (z : ↥(pullback π (pullback.fst q (quotientSpec 𝔭)))) :
      ∃ (k : Over j) (b : (Scheme.baseChangeDiagramOver E p₁).obj k ⟶ V),
        cone.π.app k ≫ b = a z ∧ b ≫ π = t.app k :=
    Scheme.exists_π_app_comp_eq_of_locallyOfFinitePresentation
      (Scheme.baseChangeDiagramOver E p₁) t π cone hcone (a z) (by
        ext k
        change pullback.lift _ _ _ ≫ pullback.fst _ _ = a z ≫ π
        rw [pullback.lift_fst]
        exact (ha z).symm)
  choose k b hb hbπ using hlift
  let ρ (z : ↥(pullback π (pullback.fst q (quotientSpec 𝔭)))) :
      pullback q (quotientSpec 𝔭) ⟶ pullback π (pullback.fst q (quotientSpec 𝔭)) :=
    pullback.lift (a z) (𝟙 _) ((ha z).trans (Category.id_comp _).symm)
  have hρopen (z) : IsOpen (Set.range (ρ z)) :=
    (isClopen_range_of_section _ (pullback.lift_snd _ _ _ : ρ z ≫ pullback.snd _ _ = 𝟙 _)).isOpen
  have : CompactSpace ↥(Spec (CommRingCat.of (O ⧸ 𝔭))) := inferInstance
  have : CompactSpace ↥(pullback q (quotientSpec 𝔭)) :=
    QuasiCompact.compactSpace_of_compactSpace (pullback.snd q (quotientSpec 𝔭))
  have : CompactSpace ↥(pullback π (pullback.fst q (quotientSpec 𝔭))) :=
    QuasiCompact.compactSpace_of_compactSpace (pullback.snd π (pullback.fst q (quotientSpec 𝔭)))
  obtain ⟨T, hT⟩ := isCompact_univ.elim_finite_subcover (fun z ↦ Set.range (ρ z)) hρopen
    fun z _ ↦ Set.mem_iUnion.mpr ⟨z, ha' z⟩
  -- a common level `l`
  obtain ⟨l, hl⟩ : ∃ l : Over j, ∀ z ∈ T, Nonempty (l ⟶ k z) := by
    classical
    obtain ⟨l, hl⟩ := IsCofiltered.inf_objs_exists (T.image k)
    exact ⟨l, fun z hz ↦ hl (Finset.mem_image_of_mem k hz)⟩
  let I : Ideal O := l.left.unop.1
  refine ⟨I, l.left.unop.2.1, l.left.unop.2.2, ?_⟩
  let Ul := pullback p₁ (E.map l.hom)
  let cl : Ul ⟶ U := pullback.fst p₁ (E.map l.hom)
  suffices hsec : HasSections (pullback.snd π cl) by
    let e : pullback q (quotientSpec I) ⟶ Ul :=
      pullback.lift (pullback.fst _ _) (pullback.snd _ _) (by
        rw [← cancel_mono β]
        simp only [p₁, Category.assoc, IsIso.inv_hom_id, Category.comp_id]
        rw [pullback.condition]
        exact congrArg (pullback.snd q (quotientSpec I) ≫ ·) (hEβ l.left l.hom).symm)
    exact hsec.pullback_snd_of_comp e (pullback.lift_fst _ _ _)
  -- `Ul` is connected and contains points of `Up`
  have hcoer : IsPullback cl (pullback.snd p₁ (E.map l.hom)) q (quotientSpec I) := by
    refine (IsPullback.of_hasPullback p₁ (E.map l.hom)).of_iso (Iso.refl _) (Iso.refl _)
      (Iso.refl _) (asIso β) (by simp [cl]) (by simp) (by simp [p₁]) ?_
    rw [Iso.refl_hom, Category.id_comp]
    exact hEβ l.left l.hom
  have : IsLocalRing (O ⧸ I) := by
    have : Nontrivial (O ⧸ I) := Ideal.Quotient.nontrivial_iff.mpr fun h ↦
      Ideal.IsPrime.ne_top ‹𝔭.IsPrime› (top_le_iff.mp (h ▸ l.left.unop.2.2))
    exact .of_surjective' (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective
  have : ConnectedSpace ↥(Spec (CommRingCat.of (O ⧸ I))) :=
    inferInstanceAs (ConnectedSpace (PrimeSpectrum (O ⧸ I)))
  have : ConnectedSpace ↥(E.obj l.left) := this
  have : GeometricallyConnected (pullback.snd p₁ (E.map l.hom)) :=
    MorphismProperty.of_isPullback (P := @GeometricallyConnected) hcoer ‹_›
  have : UniversallySubmersive (pullback.snd p₁ (E.map l.hom)) :=
    MorphismProperty.of_isPullback (P := @UniversallySubmersive) hcoer ‹_›
  have hUl : ConnectedSpace Ul :=
    connectedSpace_of_universallySubmersive (pullback.snd p₁ (E.map l.hom))
  let g : pullback q (quotientSpec 𝔭) ⟶ Ul := cone.π.app l
  have hg : g ≫ cl = pullback.fst q (quotientSpec 𝔭) := pullback.lift_fst _ _ _
  have : Nonempty ↥(pullback q (quotientSpec 𝔭)) := by
    obtain ⟨x₀, hx₀⟩ := q.surjective (quotientSpec 𝔭 ⟨⊥, Ideal.isPrime_bot⟩)
    obtain ⟨x, -, -⟩ := Scheme.Pullback.exists_preimage_pullback x₀ _ hx₀
    exact ⟨x⟩
  let b' (z : T) : Ul ⟶ V := (Scheme.baseChangeDiagramOver E p₁).map (hl z z.2).some ≫ b z
  have hb' (z : T) : b' z ≫ π = cl := by
    have := t.naturality (hl z z.2).some
    refine (Category.assoc _ _ _).trans ?_
    rw [hbπ]
    exact this.trans (Category.comp_id _)
  have hgb (z : T) : g ≫ b' z = a z := by
    have h₁ : g ≫ (Scheme.baseChangeDiagramOver E p₁).map (hl z z.2).some = cone.π.app (k z) :=
      cone.w (hl z z.2).some
    refine (Category.assoc _ _ _).symm.trans ?_
    exact (congrArg (· ≫ b z) h₁).trans (hb z)
  refine hasSections_of_finite_family π g cl b' hb' hg fun y ↦ ?_
  obtain ⟨z, hz, hy⟩ := Set.mem_iUnion₂.mp (hT (Set.mem_univ y))
  refine ⟨⟨z, hz⟩, ?_⟩
  have e : (pullback.lift (g ≫ b' ⟨z, hz⟩) (𝟙 _) (by
      rw [Category.assoc, hb', hg, Category.id_comp]) :
      pullback q (quotientSpec 𝔭) ⟶ pullback π (pullback.fst q (quotientSpec 𝔭))) = ρ z := by
    apply pullback.hom_ext
    · rw [pullback.lift_fst, pullback.lift_fst, hgb]
    · rw [pullback.lift_snd, pullback.lift_snd]
  rw [e]
  exact hy

end SpreadingOut

section Constructible

/-- If every minimal prime `𝔭` of `R` contains a finitely generated ideal `I 𝔭`, finitely many of
the closed subsets `V(I 𝔭)` cover `Spec R`. -/
theorem exists_finset_forall_exists_le {R : Type u} [CommRing R]
    (I : {p : Ideal R // p ∈ minimalPrimes R} → Ideal R) (hI : ∀ p, (I p).FG)
    (hIp : ∀ p, I p ≤ p.1) :
    ∃ t : Finset {p : Ideal R // p ∈ minimalPrimes R}, ∀ x : PrimeSpectrum R, ∃ p ∈ t,
      I p ≤ x.asIdeal := by
  have hopen (p) : IsOpen[constructibleTopology (PrimeSpectrum R)]
      (PrimeSpectrum.zeroLocus (I p : Set R)) := by
    refine IsCompact.isOpen_constructibleTopology_of_isClosed ?_ (PrimeSpectrum.isClosed_zeroLocus _)
    obtain ⟨s, hs⟩ := hI p
    rw [← hs, PrimeSpectrum.zeroLocus_span]
    exact (PrimeSpectrum.isCompact_isOpen_iff.mpr ⟨s, rfl⟩).1
  let Z (p : {p : Ideal R // p ∈ minimalPrimes R}) :
      Set (WithConstructibleTopology (PrimeSpectrum R)) :=
    WithTopology.ofTopology ⁻¹' PrimeSpectrum.zeroLocus (I p : Set R)
  obtain ⟨t, ht⟩ := (isCompact_univ (X := WithConstructibleTopology (PrimeSpectrum R))).elim_finite_subcover
    Z (fun p ↦ hopen p) (by
      rintro x -
      obtain ⟨p, hp, hpx⟩ := Ideal.exists_minimalPrimes_le
        (bot_le : ⊥ ≤ (WithTopology.ofTopology x : PrimeSpectrum R).asIdeal)
      exact Set.mem_iUnion.mpr ⟨⟨p, hp⟩, (hIp ⟨p, hp⟩).trans hpx⟩)
  refine ⟨t, fun x ↦ ?_⟩
  obtain ⟨p, hp, hx⟩ := Set.mem_iUnion₂.mp (ht (Set.mem_univ (WithTopology.toTopology _ x)))
  exact ⟨p, hp, hx⟩

end Constructible

end SGA.SGA1.ExposeXIII
