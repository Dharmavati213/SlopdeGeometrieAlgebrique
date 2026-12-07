/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeXII.GAGAProper
import SGA.SGA1.ExposeXII.GAGAEssSurj
import SGA.SGA1.ExposeXII.GAGACoherence

/-!
# SGA 1, Exposé XII, 4.4: algebraic analytic sheaves on a proper scheme

Let `X` be proper over `ℂ`. A module on `X^an` is *algebraic* (`IsAlgebraic`) if it is isomorphic to
`F^an` for a coherent `F`. Maps between algebraic modules come from maps of coherent modules, so
algebraic modules are closed under kernels, cokernels and finite sums. A module `𝓕` with a quotient
`𝓖₁ = 𝓕 / K` and a map to `𝓖₂` which is injective on `K` is algebraic if `K`, `𝓖₁` and `𝓖₂` are
(`IsAlgebraic.of_mono_kernel`): it is the fibre product of `𝓖₁` and `𝓖₂` over `𝓖₂ / K`.
-/

noncomputable section

open CategoryTheory Limits AlgebraicGeometry

namespace CategoryTheory.Abelian

/-- Let `p : F → G₁` be an epimorphism and `q : F → G₂` a map which is injective on `ker p`. Then
`F` is the kernel of `G₁ ⊕ G₂ → G₂ / ker p`. -/
lemma exact_of_mono_kernel {𝒞 : Type*} [Category 𝒞] [Abelian 𝒞] {F G₁ G₂ : 𝒞} (p : F ⟶ G₁)
    (q : F ⟶ G₂) [Epi p] [Mono (kernel.ι p ≫ q)] :
    ∃ (a : G₁ ⟶ cokernel (kernel.ι p ≫ q)) (w : biprod.lift p q ≫
      biprod.desc a (-cokernel.π (kernel.ι p ≫ q)) = 0),
      (ShortComplex.mk (biprod.lift p q) _ w).Exact ∧ Mono (biprod.lift p q) := by
  let π := cokernel.π (kernel.ι p ≫ q)
  have h0 : kernel.ι p ≫ q ≫ π = 0 := by rw [← Category.assoc, cokernel.condition]
  let a : G₁ ⟶ cokernel (kernel.ι p ≫ q) :=
    (epiIsCokernelOfKernel _ (kernelIsKernel p)).desc (CokernelCofork.ofπ (q ≫ π) h0)
  have ha : p ≫ a = q ≫ π :=
    (epiIsCokernelOfKernel _ (kernelIsKernel p)).fac (CokernelCofork.ofπ (q ≫ π) h0) .one
  have w : biprod.lift p q ≫ biprod.desc a (-π) = 0 := by
    rw [biprod.lift_desc, Preadditive.comp_neg, ha, add_neg_cancel]
  refine ⟨a, w, ?_, ?_⟩
  · rw [ShortComplex.exact_iff_exact_up_to_refinements]
    intro T x hx
    change T ⟶ G₁ ⊞ G₂ at x
    obtain ⟨T₁, π₁, hπ₁, y, hy⟩ := surjective_up_to_refinements_of_epi p (x ≫ biprod.fst)
    have hx' : x ≫ biprod.fst ≫ a = x ≫ biprod.snd ≫ π := by
      have h : x ≫ biprod.desc a (-π) = 0 := hx
      rw [biprod.desc_eq, Preadditive.comp_add, Preadditive.comp_neg, Preadditive.comp_neg] at h
      exact eq_of_sub_eq_zero (by rw [sub_eq_add_neg]; exact h)
    have hz : (y ≫ q - π₁ ≫ x ≫ biprod.snd) ≫ π = 0 := by
      rw [Preadditive.sub_comp, Category.assoc, ← ha, ← Category.assoc, ← hy, Category.assoc,
        Category.assoc, Category.assoc, Category.assoc, hx', sub_self]
    obtain ⟨T₂, π₂, hπ₂, k, hk⟩ := ((ShortComplex.mk _ _
      (cokernel.condition (kernel.ι p ≫ q))).exact_iff_exact_up_to_refinements.mp
        (ShortComplex.exact_cokernel _)) _ hz
    refine ⟨T₂, π₂ ≫ π₁, epi_comp _ _, π₂ ≫ y - k ≫ kernel.ι p, ?_⟩
    change (π₂ ≫ π₁) ≫ x = (π₂ ≫ y - k ≫ kernel.ι p) ≫ biprod.lift p q
    change π₂ ≫ (y ≫ q - π₁ ≫ x ≫ biprod.snd) = k ≫ kernel.ι p ≫ q at hk
    apply biprod.hom_ext
    · simp only [Category.assoc, biprod.lift_fst, Preadditive.sub_comp, kernel.condition, comp_zero,
        sub_zero]
      rw [hy]
    · simp only [Category.assoc, biprod.lift_snd, Preadditive.sub_comp]
      rw [← hk, Preadditive.comp_sub]
      abel
  · refine Preadditive.mono_of_cancel_zero _ fun {T} g hg ↦ ?_
    have h₁ : g ≫ p = 0 := by
      have h := congrArg (· ≫ biprod.fst) hg
      simpa using h
    have h₂ : g ≫ q = 0 := by
      have h := congrArg (· ≫ biprod.snd) hg
      simpa using h
    have h₃ : kernel.lift p g h₁ ≫ kernel.ι p ≫ q = 0 := by
      rw [← Category.assoc, kernel.lift_ι, h₂]
    rw [← kernel.lift_ι p g h₁, (cancel_mono (kernel.ι p ≫ q)).mp (h₃.trans zero_comp.symm),
      zero_comp]

end CategoryTheory.Abelian

namespace SGA.SGA1.ExposeXII

namespace AnalyticGluing

open LocallyRingedSpace

section Def

variable {X : Scheme.{0}} [X.Over (Spec (.of ℂ))] [LocallyOfFiniteType (X ↘ Spec (.of ℂ))]
  [IsSeparated (X ↘ Spec (.of ℂ))]

/-- A module on `X^an` is algebraic if it is isomorphic to `F^an` for a coherent `𝒪_X`-module
`F`. -/
def IsAlgebraic (𝓕 : (analyticSpace X).Modules) : Prop :=
  ∃ F : X.Modules, F.IsCoherent ∧ Nonempty ((analytification X).obj F ≅ 𝓕)

lemma isAlgebraic_analytification (F : X.Modules) [F.IsCoherent] :
    IsAlgebraic ((analytification X).obj F) := ⟨F, inferInstance, ⟨Iso.refl _⟩⟩

lemma IsAlgebraic.of_iso {𝓕 𝓖 : (analyticSpace X).Modules} (h : IsAlgebraic 𝓕) (e : 𝓕 ≅ 𝓖) :
    IsAlgebraic 𝓖 := by
  obtain ⟨F, hF, ⟨e'⟩⟩ := h
  exact ⟨F, hF, ⟨e' ≪≫ e⟩⟩

lemma IsAlgebraic.isFinitePresentation {𝓕 : (analyticSpace X).Modules} (h : IsAlgebraic 𝓕) :
    𝓕.IsFinitePresentation := by
  obtain ⟨F, hF, ⟨e⟩⟩ := h
  have : ((analytification X).obj F).IsFinitePresentation := isFinitePresentation_analytification F
  exact Modules.isFinitePresentation_of_iso e

instance preservesFiniteColimits_analytification : PreservesFiniteColimits (analytification X) :=
  inferInstanceAs (PreservesFiniteColimits (Modules.pullback (toScheme X)))

omit [X.Over (Spec (.of ℂ))] [LocallyOfFiniteType (X ↘ Spec (.of ℂ))]
  [IsSeparated (X ↘ Spec (.of ℂ))] in
lemma isCoherent_of_iso {F G : X.Modules} (e : F ≅ G) (h : F.IsCoherent) : G.IsCoherent :=
  have := h.isQuasicoherent
  have := h.isFiniteType
  { isQuasicoherent := Scheme.Modules.isQuasicoherent_of_iso e
    isFiniteType := Scheme.Modules.isFiniteType_of_iso e }

omit [X.Over (Spec (.of ℂ))] [LocallyOfFiniteType (X ↘ Spec (.of ℂ))]
  [IsSeparated (X ↘ Spec (.of ℂ))] in
lemma isCoherent_biprod {F G : X.Modules} (hF : F.IsCoherent) (hG : G.IsCoherent) :
    (F ⊞ G).IsCoherent := by
  let E : WalkingPair → X.Modules := pairFunction F G
  have hE : ∀ b, (E b).IsCoherent := fun b ↦ by
    cases b
    · exact hF
    · exact hG
  exact isCoherent_of_iso (biprod.uniqueUpToIso F G
    ((Bicone.toBinaryBiconeIsBilimit (biproduct.bicone E)).symm (biproduct.isBilimit E)))
    (CohomologyAux.isCoherent_biproduct E)

lemma IsAlgebraic.biprod {𝓕 𝓖 : (analyticSpace X).Modules} (h : IsAlgebraic 𝓕)
    (h' : IsAlgebraic 𝓖) : IsAlgebraic (𝓕 ⊞ 𝓖) := by
  obtain ⟨F, hF, ⟨e⟩⟩ := h
  obtain ⟨G, hG, ⟨e'⟩⟩ := h'
  have := preservesBinaryBiproducts_of_preservesBiproducts (analytification X)
  exact ⟨F ⊞ G, isCoherent_biprod hF hG, ⟨(analytification X).mapBiprod F G ≪≫ biprod.mapIso e e'⟩⟩

end Def

variable {X : Scheme.{0}} [X.Over (Spec (.of ℂ))] [IsProper (X ↘ Spec (.of ℂ))]

/-- A map of algebraic modules comes from a map of coherent modules. -/
lemma IsAlgebraic.exists_map {𝓕 𝓖 : (analyticSpace X).Modules} (h : IsAlgebraic 𝓕)
    (h' : IsAlgebraic 𝓖) (f : 𝓕 ⟶ 𝓖) :
    ∃ (F G : X.Modules) (_ : F.IsCoherent) (_ : G.IsCoherent) (g : F ⟶ G)
      (e : (analytification X).obj F ≅ 𝓕) (e' : (analytification X).obj G ≅ 𝓖),
      (analytification X).map g ≫ e'.hom = e.hom ≫ f := by
  obtain ⟨F, hF, ⟨e⟩⟩ := h
  obtain ⟨G, hG, ⟨e'⟩⟩ := h'
  obtain ⟨g, hg⟩ := (bijective_analytification_map_of_isProper X F G).2 (e.hom ≫ f ≫ e'.inv)
  exact ⟨F, G, hF, hG, g, e, e', by rw [hg]; simp⟩

/-- The kernel of a map of algebraic modules is algebraic. -/
theorem IsAlgebraic.kernel {𝓕 𝓖 : (analyticSpace X).Modules} (h : IsAlgebraic 𝓕)
    (h' : IsAlgebraic 𝓖) (f : 𝓕 ⟶ 𝓖) : IsAlgebraic (kernel f) := by
  have : IsNoetherian X := isNoetherian_of_isProper
  obtain ⟨F, G, hF, hG, g, e, e', he⟩ := h.exists_map h' f
  have : F.IsQuasicoherent := Scheme.Modules.IsCoherent.isQuasicoherent
  have : G.IsQuasicoherent := Scheme.Modules.IsCoherent.isQuasicoherent
  have hk : (Limits.kernel g).IsCoherent := by
    let h := Abelian.factorThruImage g
    have : (Abelian.image g).IsQuasicoherent := CohomologyAux.isQuasicoherent_image g
    have hS := CohomologyAux.shortExact_kernelSequence h
    have : (ShortComplex.kernelSequence h).X₁.IsQuasicoherent :=
      CohomologyAux.isQuasicoherent_kernel h
    have : (ShortComplex.kernelSequence h).X₂.IsCoherent := hF
    exact isCoherent_of_iso ((kernelCompMono _ (Abelian.image.ι g)).symm ≪≫
      kernelIsoOfEq (Abelian.image.fac g)) (CohomologyAux.isCoherent_X₁_of_shortExact hS)
  exact ⟨Limits.kernel g, hk, ⟨PreservesKernel.iso (analytification X) g ≪≫
    kernel.mapIso _ _ e e' he⟩⟩

/-- The cokernel of a map of algebraic modules is algebraic. -/
theorem IsAlgebraic.cokernel {𝓕 𝓖 : (analyticSpace X).Modules} (h : IsAlgebraic 𝓕)
    (h' : IsAlgebraic 𝓖) (f : 𝓕 ⟶ 𝓖) : IsAlgebraic (cokernel f) := by
  obtain ⟨F, G, hF, hG, g, e, e', he⟩ := h.exists_map h' f
  have : F.IsQuasicoherent := Scheme.Modules.IsCoherent.isQuasicoherent
  exact ⟨Limits.cokernel g, CohomologyAux.isCoherent_cokernel' g,
    ⟨PreservesCokernel.iso (analytification X) g ≪≫ cokernel.mapIso _ _ e e' he⟩⟩

/-- In a short exact sequence with algebraic middle and right terms, the left term is algebraic. -/
lemma IsAlgebraic.of_shortExact₁ {S : ShortComplex (analyticSpace X).Modules} (hS : S.ShortExact)
    (h₂ : IsAlgebraic S.X₂) (h₃ : IsAlgebraic S.X₃) : IsAlgebraic S.X₁ :=
  have := hS.mono_f
  (h₂.kernel h₃ S.g).of_iso ((kernelIsKernel S.g).conePointUniqueUpToIso hS.exact.fIsKernel)

/-- In a short exact sequence with algebraic left and middle terms, the right term is algebraic. -/
lemma IsAlgebraic.of_shortExact₃ {S : ShortComplex (analyticSpace X).Modules} (hS : S.ShortExact)
    (h₁ : IsAlgebraic S.X₁) (h₂ : IsAlgebraic S.X₂) : IsAlgebraic S.X₃ :=
  have := hS.epi_g
  (h₁.cokernel h₂ S.f).of_iso
    ((cokernelIsCokernel S.f).coconePointUniqueUpToIso hS.exact.gIsCokernel)

/-- **Gluing.** Let `p : 𝓕 → 𝓖₁` be an epimorphism and `q : 𝓕 → 𝓖₂` a map which is injective on
`ker p`. If `ker p`, `𝓖₁` and `𝓖₂` are algebraic, so is `𝓕`. -/
theorem IsAlgebraic.of_mono_kernel {𝓕 𝓖₁ 𝓖₂ : (analyticSpace X).Modules} (p : 𝓕 ⟶ 𝓖₁)
    (q : 𝓕 ⟶ 𝓖₂) [Epi p] [Mono (kernel.ι p ≫ q)] (hK : IsAlgebraic (Limits.kernel p))
    (h₁ : IsAlgebraic 𝓖₁) (h₂ : IsAlgebraic 𝓖₂) : IsAlgebraic 𝓕 := by
  obtain ⟨a, w, hex, hm⟩ := Abelian.exact_of_mono_kernel p q
  have hC := hK.cokernel h₂ (kernel.ι p ≫ q)
  have hm' : Mono (ShortComplex.mk (biprod.lift p q) _ w).f := hm
  exact ((h₁.biprod h₂).kernel hC _).of_iso
    ((kernelIsKernel _).conePointUniqueUpToIso hex.fIsKernel)

end AnalyticGluing

end SGA.SGA1.ExposeXII
