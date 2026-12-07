/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.Etale.Points
import SGA.SGA4.ExposeVIII.SpecializationArrows
import SGA.SGA4.ExposeVIII.StrictLocalizationComparison

/-!
# SGA 4, Exposé VIII, 4.6 and 4.8: stalks and strictly local schemes, on mathlib's site

Sheaves of sets on the small étale site.

* 4.6: on a strictly local scheme `X`, the functor `F ↦ Γ(X, F)` is the stalk at a geometric point over
  the closed point (`globalSectionsIsoStalk`). So it commutes with all colimits
  (`preservesColimits_globalSections`).
* 4.8: the stalk of `F` at a geometric point is `Γ(X̄, F̄)`, where `X̄` is the strict localization of `X`
  at this point and `F̄` is the inverse image of `F` (`stalkIsoSectionsStrictLocalization`).
-/

universe u

open CategoryTheory Limits AlgebraicGeometry IsLocalRing Opposite

namespace SGA.SGA4.ExposeVIII

section StrictlyLocal

variable {A : CommRingCat.{u}} [HenselianLocalRing A] [IsSepClosed (ResidueField A)]
  {Ω : Type u} [Field Ω] [IsSepClosed Ω] (α : A ⟶ .of Ω) [IsLocalHom α.hom]

/-- VIII.4.2 (ii): over a strictly local scheme, every étale scheme with a lift of the closed geometric
point has a section through this lift. -/
theorem exists_section_of_lift (U : (Spec A).Etale)
    (a : Over.mk (Spec.map α) ⟶ (Scheme.Etale.forget (Spec A)).obj U) :
    ∃ σ : Spec A ⟶ U.left, σ ≫ U.hom = 𝟙 _ ∧ Spec.map α ≫ σ = a.left := by
  let t : Spec (.of Ω) ⟶ U.left := a.left
  have ht : t ≫ U.hom = Spec.map α := Over.w a
  have hU : Etale U.hom := U.prop
  have hiso : IsIso (t ≫ U.hom).fromSpecStrictLocalization := by
    rw [ht]
    exact isIso_fromSpecStrictLocalization α
  obtain ⟨φ, ⟨hφ₁, hφ₂⟩, -⟩ := existsUnique_extension U.hom t
  refine ⟨inv (t ≫ U.hom).fromSpecStrictLocalization ≫ φ, ?_, ?_⟩
  · rw [Category.assoc, hφ₁, IsIso.inv_hom_id]
  · have h₁ : (t ≫ U.hom).toSpecStrictLocalization ≫ (t ≫ U.hom).fromSpecStrictLocalization =
        Spec.map α :=
      (Scheme.Hom.toSpecStrictLocalization_fromSpecStrictLocalization _).trans ht
    have h₂ : Spec.map α ≫ inv (t ≫ U.hom).fromSpecStrictLocalization =
        (t ≫ U.hom).toSpecStrictLocalization := by
      rw [← h₁, Category.assoc, IsIso.hom_inv_id, Category.comp_id]
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ φ) h₂).trans hφ₂)

/-- The final object of the étale site. -/
noncomputable abbrev etaleTop (X : Scheme.{u}) : X.Etale := Scheme.Etale.mk (𝟙 X)

/-- The geometric point of the final object of the étale site. -/
noncomputable def etaleTopPoint {X : Scheme.{u}} (ξ : Spec (.of Ω) ⟶ X) :
    (Scheme.pointSmallEtale ξ).fiber.obj (etaleTop X) :=
  (Over.homMk ξ (Category.comp_id ξ) : Over.mk ξ ⟶ (Scheme.Etale.forget X).obj (etaleTop X))

/-- The map from the global sections of a sheaf to its stalk, natural in the sheaf. -/
noncomputable def globalSectionsToStalk {X : Scheme.{u}} (ξ : Spec (.of Ω) ⟶ X) :
    (sheafSections X.smallEtaleTopology (Type u)).obj (op (etaleTop X)) ⟶
      (Scheme.pointSmallEtale ξ).sheafFiber (A := Type u) where
  app F := (Scheme.pointSmallEtale ξ).toPresheafFiber (etaleTop X) (etaleTopPoint ξ) F.obj
  naturality _ _ f := ((Scheme.pointSmallEtale ξ).toPresheafFiber_naturality f.hom _ _).symm

/-- VIII.4.6: over a strictly local scheme, the map from the global sections of a sheaf to its stalk at a
geometric point over the closed point is an isomorphism. -/
theorem isIso_globalSectionsToStalk : IsIso (globalSectionsToStalk (Spec.map α)) := by
  have h : ∀ F, IsIso ((globalSectionsToStalk (Spec.map α)).app F) := fun F => by
    rw [isIso_iff_bijective]
    -- every étale neighbourhood of the closed point contains the neighbourhood `Spec A`
    have key : ∀ (U : (Spec A).Etale) (a : (Scheme.pointSmallEtale (Spec.map α)).fiber.obj U),
        ∃ m : etaleTop (Spec A) ⟶ U, (Scheme.pointSmallEtale (Spec.map α)).fiber.map m
          (etaleTopPoint (Spec.map α)) = a := by
      intro U a
      obtain ⟨σ, hσ, hσ'⟩ := exists_section_of_lift α U a
      let m : etaleTop (Spec A) ⟶ U := MorphismProperty.Over.homMk σ hσ trivial
      exact ⟨m, Over.OverMorphism.ext hσ'⟩
    constructor
    · intro s s' hs
      have hs' : (Scheme.pointSmallEtale (Spec.map α)).toPresheafFiber (etaleTop (Spec A))
          (etaleTopPoint (Spec.map α)) F.obj s =
          (Scheme.pointSmallEtale (Spec.map α)).toPresheafFiber (etaleTop (Spec A))
          (etaleTopPoint (Spec.map α)) F.obj s' := hs
      obtain ⟨U, f, a, ha, he⟩ :=
        ((Scheme.pointSmallEtale (Spec.map α)).toPresheafFiber_eq_iff' (P := F.obj) _ _ s s').1 hs'
      obtain ⟨m, hm⟩ := key U a
      have hmf : m ≫ f = 𝟙 _ := by
        have : Subsingleton (etaleTop (Spec A) ⟶ etaleTop (Spec A)) :=
          ⟨fun p q => MorphismProperty.Over.Hom.ext (by
            have hp : p.left ≫ 𝟙 _ = 𝟙 _ := MorphismProperty.Over.w p
            have hq : q.left ≫ 𝟙 _ = 𝟙 _ := MorphismProperty.Over.w q
            rw [Category.comp_id] at hp hq
            rw [hp, hq])⟩
        exact Subsingleton.elim _ _
      have h₁ := congrArg (F.obj.map m.op) he
      rw [← Functor.map_comp_apply, ← Functor.map_comp_apply, ← op_comp, hmf, op_id,
        Functor.map_id_apply, Functor.map_id_apply] at h₁
      exact h₁
    · intro y
      obtain ⟨U, a, s, rfl⟩ :=
        (Scheme.pointSmallEtale (Spec.map α)).toPresheafFiber_jointly_surjective (P := F.obj) y
      obtain ⟨m, rfl⟩ := key U a
      refine ⟨F.obj.map m.op s, ?_⟩
      exact ConcreteCategory.congr_hom
        ((Scheme.pointSmallEtale (Spec.map α)).toPresheafFiber_w m _ F.obj) s
  exact NatIso.isIso_of_isIso_app _

/-- VIII.4.6: on a strictly local scheme `X = Spec A`, the functor `F ↦ Γ(X, F)` is canonically isomorphic
to the stalk functor at a geometric point over the closed point. (In SGA the point is the closed point
itself.) -/
noncomputable def globalSectionsIsoStalk :
    (sheafSections (Spec A).smallEtaleTopology (Type u)).obj (op (etaleTop (Spec A))) ≅
      (Scheme.pointSmallEtale (Spec.map α)).sheafFiber (A := Type u) :=
  @asIso _ _ _ _ _ (isIso_globalSectionsToStalk α)

include α in
/-- VIII.4.6: on a strictly local scheme `X`, the functor `F ↦ Γ(X, F)` commutes with all small
colimits. -/
theorem preservesColimits_globalSections : PreservesColimitsOfSize.{u, u}
    ((sheafSections (Spec A).smallEtaleTopology (Type u)).obj (op (etaleTop (Spec A)))) := by
  have : PreservesColimitsOfSize.{u, u}
      ((Scheme.pointSmallEtale (Spec.map α)).sheafFiber (A := Type u)) := inferInstance
  exact preservesColimits_of_natIso (globalSectionsIsoStalk α).symm

end StrictlyLocal

section StrictLocalization

variable {X : Scheme.{u}} {Ω : Type u} [Field Ω] [IsSepClosed Ω] (ξ : Spec (.of Ω) ⟶ X)

/-- VIII.4.8: let `ξ` be a geometric point of `X`, and `X̄` the strict localization of `X` at `ξ`. The stalk
of a sheaf `F` at `ξ` is `Γ(X̄, F̄)`, where `F̄` is the inverse image of `F` on `X̄`. The isomorphism is
functorial in `F`. -/
noncomputable def stalkIsoSectionsStrictLocalization :
    (Scheme.pointSmallEtale ξ).sheafFiber (A := Type u) ≅
      Scheme.etalePullback ξ.fromSpecStrictLocalization ⋙
        (sheafSections (Spec ξ.strictLocalization).smallEtaleTopology (Type u)).obj
          (op (etaleTop (Spec ξ.strictLocalization))) :=
  have : IsSepClosed (ResidueField ξ.strictLocalization) :=
    inferInstance
  have : IsLocalHom ξ.strictLocalizationToField.hom := inferInstance
  eqToIso (by
      have h : ξ.toSpecStrictLocalization ≫ ξ.fromSpecStrictLocalization = ξ :=
        ξ.toSpecStrictLocalization_fromSpecStrictLocalization
      rw [h]) ≪≫
    Scheme.sheafFiberEtalePullbackIso ξ.fromSpecStrictLocalization ξ.toSpecStrictLocalization ≪≫
    Functor.isoWhiskerLeft _ (globalSectionsIsoStalk ξ.strictLocalizationToField).symm

end StrictLocalization

end SGA.SGA4.ExposeVIII
