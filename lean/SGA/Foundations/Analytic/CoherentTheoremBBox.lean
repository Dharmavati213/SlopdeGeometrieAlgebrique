/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.Analytic.CoherentAcyclicNear
import SGA.Foundations.Analytic.TheoremB
import SGA.Foundations.Analytic.Syzygy

/-!
# Theorem B for coherent analytic sheaves on small open boxes

Let `Ω ⊆ ℂ^σ` be open (`σ` a finite type) and `M` a coherent analytic sheaf on `Ω`, i.e. a module
of finite presentation over the structure sheaf of the open subspace `Ω` of the model space
`ℂ^σ` (`AnalyticGeometry.modelSpace`). Every point `x ∈ Ω` has an open neighbourhood `N ⊆ Ω`
such that `Hᵠ(P, M) = 0` for every open box `P ⊆ N` (`AnalyticGeometry.openBox`, a product of
open rectangles) and every `q > 0`
(`AnalyticGeometry.exists_nhds_subsingleton_H'_openBox_restrict`; on `Ω = ℂ^σ`:
`AnalyticGeometry.exists_nhds_subsingleton_H'_openBox`). One neighbourhood serves finitely many
modules at once (`AnalyticGeometry.exists_nhds_forall_subsingleton_H'_openBox_restrict`), and for
an epimorphism `F ⟶ M` of coherent sheaves on `Ω` (e.g. a local presentation `𝒪^r ↠ M`), the
map `F(P) → M(P)` is onto for every open box `P` near `x`
(`AnalyticGeometry.exists_nhds_surjective_app_openBox_restrict`).

The proof is `LocallyRingedSpace.Modules.isAcyclicNear_of_hasProjectiveDimensionLE` (dimension
shifting along a local finite free resolution) with three inputs:

* Oka's coherence theorem: the structure sheaf of `ℂ^σ` has locally finite relations
  (`AnalyticGeometry.hasLocallyFiniteRelations_modelSpace`, from
  `AnalyticGeometry.hasFiniteRelations_structureModule_modelSpace`);
* Hilbert's syzygy theorem for the regular local rings `𝒪_x`, of dimension `#σ`
  (`AnalyticGeometry.hasProjectiveDimensionLE_stalk`);
* Theorem B for `𝒪` on open boxes (`AnalyticGeometry.H'_holomorphicAbSheaf_openBox_subsingleton`),
  the underlying abelian sheaf of the structure module being `holomorphicAbSheaf σ`.

The statements for an open `Ω` are those used on charts of complex analytic spaces: a coherent
sheaf on a local model `Z ⊆ Ω` is a coherent sheaf on `Ω` supported on `Z`.

References: Grauert–Remmert, *Coherent analytic sheaves*, Chapter 2 (finite free resolutions);
Gunning–Rossi, *Analytic functions of several complex variables*, VIII.A; Hörmander,
*An introduction to complex analysis in several variables*, 7.2; H. Cartan, Séminaire 1951/52.
-/

noncomputable section

universe u

open CategoryTheory TopologicalSpace Opposite AlgebraicGeometry

namespace AnalyticGeometry

open LocallyRingedSpace Modules

/-- **Oka's coherence theorem** in the form of `LocallyRingedSpace.HasLocallyFiniteRelations`: the
relations between finitely many sections of the structure sheaf of `𝕜^σ` are locally of finite
type. -/
theorem hasLocallyFiniteRelations_modelSpace {𝕜 : Type u} [NontriviallyNormedField 𝕜]
    [CompleteSpace 𝕜] {σ : Type u} [Fintype σ] :
    (modelSpace 𝕜 (σ → 𝕜)).HasLocallyFiniteRelations := by
  intro W p s x hx
  obtain ⟨W', h, hxW', m, r, -, hrel⟩ :=
    hasFiniteRelations_structureModule_modelSpace (W := W) s x hx
  refine ⟨W', h, hxW', m, r, fun y hy ↦ ?_⟩
  ext a
  rw [mem_relationModule]
  exact (mem_stalkRelations_structureModule (modelSpace 𝕜 (σ → 𝕜)) s y (h hy) a).symm.trans
    (by rw [hrel y hy])

attribute [local instance] RingHomInvPair.of_ringEquiv in
/-- A bound on the projective dimension of all modules over a ring passes to an isomorphic
ring. -/
lemma hasProjectiveDimensionLE_of_ringEquiv {R R' : Type u} [CommRing R] [CommRing R']
    (e : R ≃+* R') {n : ℕ} (h : ∀ N : ModuleCat.{u} R, HasProjectiveDimensionLE N n)
    (N : ModuleCat.{u} R') : HasProjectiveDimensionLE N n := by
  let N₀ := (ModuleCat.restrictScalars e.toRingHom).obj N
  have := h N₀
  let f : N₀ ≃ₛₗ[RingHomClass.toRingHom e] N :=
    { toFun := fun m ↦ m
      invFun := fun m ↦ m
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  exact ModuleCat.hasProjectiveDimensionLE_of_semiLinearEquiv e f n

variable {σ : Type} [Fintype σ]

/-- The open boxes `∏ᵢ (aᵢ, bᵢ)` of `ℂ^σ`, as opens of the model space. -/
def openBoxes (σ : Type) [Fintype σ] : Set (Opens (modelSpace ℂ (σ → ℂ))) :=
  Set.range fun ab : (σ → ℂ) × (σ → ℂ) ↦
    (⟨openBox ab.1 ab.2, isOpen_openBox ab.1 ab.2⟩ : Opens (TopCat.of (σ → ℂ)))

/-- **Theorem B for `𝒪` on open boxes**, for the structure module of the model space. -/
lemma subsingleton_H'_structureModule_openBoxes :
    ∀ P ∈ openBoxes σ, ∀ q : ℕ,
      Subsingleton ((structureModule (modelSpace ℂ (σ → ℂ))).toAbSheaf.H' (q + 1) P) := by
  rintro _ ⟨⟨a, b⟩, rfl⟩ q
  exact H'_holomorphicAbSheaf_openBox_subsingleton a b q

/-- Hilbert's syzygy theorem on an open subspace of `ℂ^σ`: every module over a stalk of the
structure sheaf has projective dimension at most `#σ`. -/
lemma hasProjectiveDimensionLE_stalk_restrict (Ω : Opens (TopCat.of (σ → ℂ))) (x : Ω)
    (N : ModuleCat.{0} (((modelSpace ℂ (σ → ℂ)).restrict Ω.isOpenEmbedding).presheaf.stalk x)) :
    HasProjectiveDimensionLE N (Fintype.card σ) :=
  hasProjectiveDimensionLE_of_ringEquiv
    ((modelSpace ℂ (σ → ℂ)).restrictStalkIso Ω.isOpenEmbedding x).commRingCatIsoToRingEquiv.symm
    (hasProjectiveDimensionLE_stalk (x : σ → ℂ)) N

/-- **Theorem B for coherent sheaves on small open boxes in `ℂ^σ`**: for a module `M` of finite
presentation over the structure sheaf of `ℂ^σ`, every point `x` has an open neighbourhood `N` such
that `Hᵠ(P, M) = 0` for every open box `P ⊆ N` and every `q > 0`. -/
theorem exists_nhds_subsingleton_H'_openBox (M : (modelSpace ℂ (σ → ℂ)).Modules)
    [SheafOfModules.IsFinitePresentation.{0} M] (x : σ → ℂ) :
    ∃ N : Opens (TopCat.of (σ → ℂ)), x ∈ N ∧ ∀ a b : σ → ℂ, openBox a b ⊆ N → ∀ q : ℕ,
      Subsingleton (M.toAbSheaf.H' (q + 1) ⟨openBox a b, isOpen_openBox a b⟩) := by
  obtain ⟨N, hxN, hN⟩ := isAcyclicNear_of_hasProjectiveDimensionLE (Fintype.card σ)
    hasLocallyFiniteRelations_modelSpace subsingleton_H'_structureModule_openBoxes M x
    (hasProjectiveDimensionLE_stalk x _)
  exact ⟨N, hxN, fun a b hab q ↦ hN _ ⟨(a, b), rfl⟩ hab q⟩

/-- An open box contained in the image in `ℂ^σ` of an open `N` of `Ω` is (the image of) a member
of `restrictOpens Ω (openBoxes σ)` contained in `N`. -/
lemma openPreimage_openBox_mem_restrictOpens (Ω : Opens (TopCat.of (σ → ℂ)))
    {N : Opens Ω} {a b : σ → ℂ}
    (hab : openBox a b ⊆ TopCat.Sheaf.openImage N) :
    TopCat.Sheaf.openPreimage Ω (⟨openBox a b, isOpen_openBox a b⟩ : Opens (TopCat.of (σ → ℂ)))
        ∈ restrictOpens (Y := modelSpace ℂ (σ → ℂ)) Ω (openBoxes σ) ∧
      TopCat.Sheaf.openPreimage Ω (⟨openBox a b, isOpen_openBox a b⟩ : Opens (TopCat.of (σ → ℂ)))
        ≤ N := by
  refine ⟨?_, fun z hz ↦ ?_⟩
  · change TopCat.Sheaf.openImage (TopCat.Sheaf.openPreimage Ω _) ∈ openBoxes σ
    rw [TopCat.Sheaf.openImage_openPreimage]
    · exact ⟨(a, b), rfl⟩
    · intro z hz
      obtain ⟨w, -, rfl⟩ := hab hz
      exact w.2
  · obtain ⟨w, hw, hwz⟩ := hab hz
    rwa [show w = z from Subtype.ext hwz] at hw

omit [Fintype σ] in
/-- The image in `ℂ^σ` of an open of `Ω` is contained in `Ω`. -/
lemma openImage_le (Ω : Opens (TopCat.of (σ → ℂ))) (N : Opens Ω) :
    TopCat.Sheaf.openImage N ≤ Ω := by
  rintro _ ⟨z, -, rfl⟩
  exact z.2

/-- **Theorem B for coherent sheaves on small open boxes in an open `Ω ⊆ ℂ^σ`**: for a module `M`
of finite presentation over the structure sheaf of `Ω`, every point `x ∈ Ω` has an open
neighbourhood `N ⊆ Ω` such that `Hᵠ(P, M) = 0` for every open box `P ⊆ N` and every `q > 0`
(`P` seen as an open of `Ω`). -/
theorem exists_nhds_subsingleton_H'_openBox_restrict (Ω : Opens (TopCat.of (σ → ℂ)))
    (M : ((modelSpace ℂ (σ → ℂ)).restrict Ω.isOpenEmbedding).Modules)
    [SheafOfModules.IsFinitePresentation.{0} M] (x : Ω) :
    ∃ N : Opens (TopCat.of (σ → ℂ)), x.1 ∈ N ∧ N ≤ Ω ∧
      ∀ a b : σ → ℂ, openBox a b ⊆ N → ∀ q : ℕ,
      Subsingleton (M.toAbSheaf.H' (q + 1)
        (TopCat.Sheaf.openPreimage Ω
          (⟨openBox a b, isOpen_openBox a b⟩ : Opens (TopCat.of (σ → ℂ))))) := by
  obtain ⟨N, hxN, hN⟩ := isAcyclicNear_of_hasProjectiveDimensionLE (Fintype.card σ)
    (Y := (modelSpace ℂ (σ → ℂ)).restrict Ω.isOpenEmbedding)
    ((hasLocallyFiniteRelations_modelSpace (𝕜 := ℂ) (σ := σ)).restrict Ω)
    (subsingleton_H'_restrictOpens subsingleton_H'_structureModule_openBoxes Ω) M x
    (hasProjectiveDimensionLE_stalk_restrict Ω x _)
  exact ⟨TopCat.Sheaf.openImage N, ⟨x, hxN, rfl⟩, openImage_le Ω N, fun a b hab q ↦
    hN _ (openPreimage_openBox_mem_restrictOpens Ω hab).1
      (openPreimage_openBox_mem_restrictOpens Ω hab).2 q⟩

/-- Theorem B on small open boxes for **finitely many** coherent sheaves on `Ω` at once: one
neighbourhood `N ⊆ Ω` of `x` on whose open boxes all of them have no higher cohomology. -/
theorem exists_nhds_forall_subsingleton_H'_openBox_restrict (Ω : Opens (TopCat.of (σ → ℂ)))
    {ι : Type*} [Finite ι] (M : ι → ((modelSpace ℂ (σ → ℂ)).restrict Ω.isOpenEmbedding).Modules)
    [∀ i, SheafOfModules.IsFinitePresentation.{0} (M i)] (x : Ω) :
    ∃ N : Opens (TopCat.of (σ → ℂ)), x.1 ∈ N ∧ N ≤ Ω ∧
      ∀ i, ∀ a b : σ → ℂ, openBox a b ⊆ N → ∀ q : ℕ,
      Subsingleton ((M i).toAbSheaf.H' (q + 1)
        (TopCat.Sheaf.openPreimage Ω
          (⟨openBox a b, isOpen_openBox a b⟩ : Opens (TopCat.of (σ → ℂ))))) := by
  choose N hxN _ hN using fun i ↦ exists_nhds_subsingleton_H'_openBox_restrict Ω (M i) x
  refine ⟨⟨Ω ∩ ⋂ i, (N i).1, Ω.isOpen.inter (isOpen_iInter_of_finite fun i ↦ (N i).isOpen)⟩,
    ⟨x.2, Set.mem_iInter.mpr hxN⟩, fun _ hz ↦ hz.1, fun i a b hab q ↦ hN i a b ?_ q⟩
  exact hab.trans fun z hz ↦ Set.mem_iInter.mp hz.2 i

/-- **Sections of an epimorphism of coherent sheaves on small open boxes**: for an epimorphism
`φ : F ⟶ M` of modules of finite presentation over the structure sheaf of `Ω` (e.g. a local
presentation `𝒪^r ↠ M`), every `x ∈ Ω` has an open neighbourhood `N ⊆ Ω` such that
`F(P) → M(P)` is onto for every open box `P ⊆ N`. Together with the left exactness of sections,
`M(P) = F(P) / K(P)` for the kernel `K` of `φ`. -/
theorem exists_nhds_surjective_app_openBox_restrict (Ω : Opens (TopCat.of (σ → ℂ)))
    {F M : ((modelSpace ℂ (σ → ℂ)).restrict Ω.isOpenEmbedding).Modules}
    [SheafOfModules.IsFinitePresentation.{0} F] [SheafOfModules.IsFinitePresentation.{0} M]
    (φ : F ⟶ M) [Epi φ] (x : Ω) :
    ∃ N : Opens (TopCat.of (σ → ℂ)), x.1 ∈ N ∧ N ≤ Ω ∧ ∀ a b : σ → ℂ, openBox a b ⊆ N →
      Function.Surjective
        (φ.val.app (op (TopCat.Sheaf.openPreimage Ω
          (⟨openBox a b, isOpen_openBox a b⟩ : Opens (TopCat.of (σ → ℂ)))))) := by
  obtain ⟨N, hxN, hN⟩ := exists_surjective_app_of_epi
    (Y := (modelSpace ℂ (σ → ℂ)).restrict Ω.isOpenEmbedding)
    ((hasLocallyFiniteRelations_modelSpace (𝕜 := ℂ) (σ := σ)).restrict Ω)
    (subsingleton_H'_restrictOpens subsingleton_H'_structureModule_openBoxes Ω) φ x
    (hasProjectiveDimensionLE_stalk_restrict Ω x _)
  exact ⟨TopCat.Sheaf.openImage N, ⟨x, hxN, rfl⟩, openImage_le Ω N, fun a b hab ↦
    hN _ (openPreimage_openBox_mem_restrictOpens Ω hab).1
      (openPreimage_openBox_mem_restrictOpens Ω hab).2⟩

end AnalyticGeometry
