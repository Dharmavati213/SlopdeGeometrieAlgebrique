/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.Analytic.CartanSerreOne

/-!
# The Cartan–Serre finiteness theorem in degree zero

On a compact Hausdorff complex analytic space `X`, a finitely presented `𝒪_X`-module `M` has a
finite-dimensional space of global sections (`module_finite_sections_top`), for the `ℂ`-structure
induced by the structure morphism `X → Spec ℂ`. The space of sections has a Fréchet topology for
which the identity is a compact operator (Montel), so it is locally compact, hence
finite-dimensional.
-/

noncomputable section

open CategoryTheory TopologicalSpace Opposite Topology Set AlgebraicGeometry

namespace AnalyticGeometry

open LocallyRingedSpace Modules

/-- **The Cartan–Serre finiteness theorem in degree zero**: on a compact Hausdorff complex analytic
space `X`, the global sections of a finitely presented `𝒪_X`-module form a finite-dimensional
complex vector space. -/
theorem module_finite_sections_top {X : LocallyRingedSpace.{0}}
    {s : X ⟶ Spec.locallyRingedSpaceObj (CommRingCat.of ℂ)} (hX : IsAnalyticSpaceOver ℂ X s)
    [CompactSpace X] [T2Space X] (M : X.Modules) [SheafOfModules.IsFinitePresentation.{0} M] :
    letI := sectionsComplexModule s M
    Module.Finite ℂ (M.toAbSheaf.obj.obj (op ⊤)) := by
  let := sectionsComplexModule s M
  set J := jetFunctionals s hX.isAnalyticSpace M
  have : CompactSpace ↑↑X.toPresheafedSpace := ‹CompactSpace X›
  have : SecondCountableTopology ↑↑X.toPresheafedSpace :=
    secondCountableTopology_of_isAnalyticSpace hX.isAnalyticSpace
  have hpair := exists_jet_pair hX M
  have hall : ∀ W, J.HasAdmissible W := J.hasAdmissible_of_basis fun x O hx ↦ by
    obtain ⟨P, P', h, hxP', hPO, -, -, hP', -⟩ := hpair x O hx
    exact ⟨P', hxP', h.trans hPO, hP'⟩
  have hc : IsCompactOperator (J.resSec (le_refl (⊤ : Opens X))) :=
    J.isCompactOperator_resSec_of_closure_subset hall (fun x O hx ↦ by
      obtain ⟨P, P', h, hxP', hPO, -, -, -, hcpt, -⟩ := hpair x O hx
      exact ⟨P, P', h, hxP', hPO, hcpt⟩) (le_refl _) isClosed_closure.isCompact
      (fun _ _ ↦ trivial)
  have hid : (J.resSec (le_refl (⊤ : Opens X)) : J.Sec ⊤ → J.Sec ⊤) = _root_.id := by
    funext x
    exact congrArg (fun f ↦ f x) (congrArg AddCommGrpCat.Hom.hom (M.toAbSheaf.obj.map_id (op ⊤)))
  rw [hid] at hc
  obtain ⟨K, hK, hK0⟩ := hc
  have hT2 : T2Space (J.Sec ⊤) := J.t2Space (hall ⊤)
  have : WeaklyLocallyCompactSpace (J.Sec ⊤) := ⟨fun x ↦
    ⟨(fun y ↦ x + y) '' K, hK.image (by fun_prop), by
      have h := (Homeomorph.addLeft x).isOpenMap.image_mem_nhds hK0
      simpa using h⟩⟩
  exact (FiniteDimensional.of_locallyCompactSpace ℂ : FiniteDimensional ℂ (J.Sec ⊤))

end AnalyticGeometry
