/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.Analytic.ModulesHomLifting
import SGA.Foundations.Analytic.ModulesHomLocal

/-!
# Maps which lift at every point

Let `0 → A → B → C → 0` be an exact sequence of modules on a locally ringed space and `E` a module
of finite presentation. If a map `ψ : E → C` lifts to `B` on every stalk, then it comes from a
global section of the cokernel of `ℋom(E, A) → ℋom(E, B)`
(`exists_homCokerDesc_eq_of_stalk`), so that it has an obstruction class in `H¹(ℋom(E, A))`.
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false

universe u

open CategoryTheory Limits Opposite TopologicalSpace

namespace AlgebraicGeometry.LocallyRingedSpace.Modules

variable {X : LocallyRingedSpace.{u}}

/-- A global section whose germs are in the image of a monomorphism comes from a global section. -/
lemma exists_app_top_eq_of_germ_mem_range {A B : X.Modules} (i : A ⟶ B) [Mono i]
    (s : B.presheaf.obj (op ⊤))
    (h : ∀ x : X, ∃ a : A.presheaf.stalk x, stalkMap i x a = B.presheaf.germ ⊤ x trivial s) :
    ∃ t : A.presheaf.obj (op ⊤), i.val.app (op ⊤) t = s := by
  let S : ShortComplex X.Modules := ShortComplex.mk i (cokernel.π i) (cokernel.condition i)
  have hS : S.ShortExact :=
    ShortComplex.ShortExact.mk' (ShortComplex.exact_cokernel i) inferInstance inferInstance
  refine exists_app_eq_of_shortExact hS s ?_
  refine TopCat.Presheaf.section_ext S.X₃.toAbSheaf ⊤ _ _ fun x hx ↦ ?_
  obtain ⟨a, ha⟩ := h x
  have e : stalkMap (cokernel.π i) x (stalkMap i x a) = 0 := by
    have := congrArg (fun k : A ⟶ cokernel i ↦ stalkMap k x a) (cokernel.condition i)
    have hc : stalkMap (i ≫ cokernel.π i) x a = stalkMap (cokernel.π i) x (stalkMap i x a) :=
      congrArg (fun k ↦ k.hom a) ((stalkFunctor x).map_comp i (cokernel.π i))
    rw [← hc]
    refine this.trans ?_
    exact congrArg (fun k ↦ k.hom a) ((stalkFunctor x).map_zero A (cokernel i))
  rw [ha, stalkMap_germ] at e
  refine Eq.trans e ?_
  exact (map_zero _).symm

variable {A B C E : X.Modules} (i : A ⟶ B) (p : B ⟶ C) (hip : i ≫ p = 0)

/-- If `ψ : E → C` lifts to `B` on every stalk, it comes from a global section of the cokernel of
`ℋom(E, A) → ℋom(E, B)`. -/
theorem exists_homCokerDesc_eq_of_stalk [E.IsFinitePresentation]
    (hS : (ShortComplex.mk i p hip).ShortExact) (ψ : E ⟶ C)
    (h : ∀ x : X, ∃ l : E.presheaf.stalk x →ₗ[X.presheaf.stalk x] B.presheaf.stalk x,
      (stalkMap p x).comp l = stalkMap ψ x) :
    ∃ t : (homCoker i E).presheaf.obj (op ⊤),
      (homCokerDesc p hip).val.app (op ⊤) t = homSection ψ := by
  have := mono_homCokerDesc (E := E) p hip hS
  refine exists_app_top_eq_of_germ_mem_range (homCokerDesc p hip) (homSection ψ) fun x ↦ ?_
  obtain ⟨l, hl⟩ := h x
  obtain ⟨g, hg⟩ := (bijective_homStalkMap E B x).2 l
  refine ⟨stalkMap (cokernel.π (sheafHomMap (𝟙 E) i)) x g, ?_⟩
  have e : stalkMap (homCokerDesc p hip) x (stalkMap (cokernel.π (sheafHomMap (𝟙 E) i)) x g) =
      stalkMap (sheafHomMap (𝟙 E) p) x g := by
    have h₁ := congrArg (fun k ↦ k.hom g) ((stalkFunctor x).map_comp
      (cokernel.π (sheafHomMap (𝟙 E) i)) (homCokerDesc (E := E) p hip))
    rw [π_homCokerDesc] at h₁
    exact h₁.symm
  rw [e]
  apply (bijective_homStalkMap E C x).1
  -- both sides are `p ∘ l`
  have h₂ : homStalkMap E C x (stalkMap (sheafHomMap (𝟙 E) p) x g) =
      (stalkMap p x).comp (homStalkMap E B x g) := by
    obtain ⟨V, hxV, φ, rfl⟩ := (sheafHom E B).presheaf.exists_germ_eq g
    rw [stalkMap_germ, homStalkMap_germ, homStalkMap_germ]
    refine LinearMap.ext fun m ↦ ?_
    obtain ⟨W, hWV, hxW, m, rfl⟩ := E.presheaf.exists_le_germ_eq m hxV
    rw [HomOn.stalkMap_germ _ _ _ hWV, LinearMap.comp_apply, HomOn.stalkMap_germ _ _ _ hWV,
      stalkMap_germ]
    rfl
  rw [h₂, hg, hl]
  refine Eq.trans ?_ (homStalkMap_germ E C x ⊤ trivial _).symm
  refine LinearMap.ext fun m ↦ ?_
  obtain ⟨W, hWV, hxW, m, rfl⟩ := E.presheaf.exists_le_germ_eq m (show x ∈ (⊤ : Opens X) from
      trivial)
  rw [HomOn.stalkMap_germ _ _ _ hWV, stalkMap_germ]
  rfl

end AlgebraicGeometry.LocallyRingedSpace.Modules
