/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.Etale.SectionsStrictlyHenselian
import SGA.Foundations.Etale.StacksComparison
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.ProperBaseChange.ClosedFibreEtaleSectionsProper

/-!
# Sections over a proper scheme over a henselian local ring

Let `A` be a henselian local ring, `X` proper over `A` and `X₀` the closed fibre of `X`.

* `RestrictsBijectively.closedFibre`: a sheaf of sets on `X` has the same sections on `X` and on `X₀`. There is no noetherian
  hypothesis. Stacks proves this (0A3S) for sheaves with values in `Type (u + 1)`, with its own map on sections.
* `RestrictsBijectively.of_globalSectionsComparison`: how to pass from Stacks' map to `Scheme.etaleSectionsRestrict`.
-/

universe w u

open CategoryTheory Limits Opposite

-- See the comment in `SGA.Foundations.Etale.Functoriality`.
set_option backward.isDefEq.respectTransparency false

namespace AlgebraicGeometry.Scheme

/-- A map of presheaves is bijective at `U` iff it is so at an object isomorphic to `U`. -/
lemma bijective_app_op_iff_of_iso {C : Type*} [Category* C] {P Q : Cᵒᵖ ⥤ Type w} (η : P ⟶ Q) {U V : C} (e : U ≅ V) :
    Function.Bijective (η.app (op U)) ↔ Function.Bijective (η.app (op V)) := by
  have h : η.app (op V) = P.map e.hom.op ≫ η.app (op U) ≫ Q.map e.inv.op := by
    rw [NatTrans.naturality_assoc, ← Functor.map_comp, ← op_comp, e.inv_hom_id, op_id, CategoryTheory.Functor.map_id, Category.comp_id]
  rw [← isIso_iff_bijective, ← isIso_iff_bijective, h, isIso_comp_left_iff, isIso_comp_right_iff]

variable {X Z : Scheme.{u}} (i : Z ⟶ X) (G : Sheaf X.smallEtaleTopology (Type u))

/-- Sections restrict bijectively iff the unit `G ⟶ i_* i^* G` is bijective over the final object. -/
lemma restrictsBijectively_iff_unit :
    RestrictsBijectively i G ↔
      Function.Bijective (((etaleAdjunction i).unit.app G).hom.app (op (Etale.top X))) := by
  have h : etaleSectionsRestrict i G = ((etalePullback i).obj G).obj.map (Etale.pullbackTopIso i).inv.op ∘
      ((etaleAdjunction i).unit.app G).hom.app (op (Etale.top X)) := funext fun x ↦ etaleSectionsRestrict_eq i G x
  rw [RestrictsBijectively, h]
  refine Function.Bijective.of_comp_iff' ?_ _
  exact (isIso_iff_bijective _).1 (inferInstanceAs
    (IsIso (((etalePullback i).obj G).obj.map (Etale.pullbackTopIso i).inv.op)))

/-- The unit of a sheaf and the unit of its lift to the next universe are bijective at the same places. -/
lemma bijective_unit_ulift_iff
    {L' : Sheaf X.smallEtaleTopology (Type (u + 1)) ⥤ Sheaf Z.smallEtaleTopology (Type (u + 1))}
    (adj' : L' ⊣ etalePushforwardSucc i) (W : X.Etaleᵒᵖ) :
    Function.Bijective ((adj'.unit.app ((etaleSheafULift X).obj G)).hom.app W) ↔
      Function.Bijective (((etaleAdjunction i).unit.app G).hom.app W) := by
  let τ := (etalePullbackULiftMate i adj').natTrans.app G
  have h := unit_mateEquiv (etaleAdjunction i) adj' (etalePullbackULiftMate i adj') G
  have h₁ : mateEquiv (etaleAdjunction i) adj' (etalePullbackULiftMate i adj') = (etalePushforwardULiftIso i).hom :=
    Equiv.apply_symm_apply _ _
  rw [h₁] at h
  have h₂ := congr($(h).hom.app W)
  have hτ : Function.Bijective (((etalePushforwardSucc i).map τ).hom.app W) :=
    (isIso_iff_bijective _).1 (inferInstanceAs (IsIso (((sheafToPresheaf _ _).map ((etalePushforwardSucc i).map τ)).app W)))
  have h₃ : ((etalePushforwardSucc i).map τ).hom.app W ∘ (adj'.unit.app ((etaleSheafULift X).obj G)).hom.app W =
      ULift.map (((etaleAdjunction i).unit.app G).hom.app W) := by
    funext x
    have h₄ := congrFun (congrArg (fun k ↦ (ConcreteCategory.hom k : _ → _)) h₂) x
    exact h₄.symm
  rw [← Function.Bijective.of_comp_iff' hτ, h₃]
  exact ULift.map_bijective

/-- Stacks' map on global sections is bijective iff the unit is bijective over the final object. -/
lemma bijective_smallEtaleGlobalSectionsMapAt_iff
    (g : terminal Z.Etale ⟶ (Stacks.EtaleCohomology.smallEtaleBaseChange i).obj (terminal X.Etale))
    (F : Sheaf X.smallEtaleTopology (Type (u + 1))) :
    Function.Bijective (Stacks.EtaleCohomology.smallEtaleGlobalSectionsMapAt.{u, 0} i g F) ↔
      Function.Bijective (((Stacks.EtaleCohomology.smallEtaleInverseImageAdjunction.{u, 0} i).unit.app F).hom.app
        (op (terminal X.Etale))) := by
  have hX : Function.Bijective ((Sheaf.ΓNatIsoSheafSections (Scheme.smallEtaleTopology X)
      (Type (u + 1)) terminalIsTerminal).hom.app F) :=
    (isIso_iff_bijective _).mp inferInstance
  have hZ : Function.Bijective ((Sheaf.ΓNatIsoSheafSections (Scheme.smallEtaleTopology Z)
      (Type (u + 1)) terminalIsTerminal).inv.app
        ((Stacks.EtaleCohomology.smallEtaleInverseImage.{u, 0} i).obj F)) :=
    (isIso_iff_bijective _).mp inferInstance
  have hg : IsIso g := (isIso_of_isTerminal terminalIsTerminal
    (Stacks.EtaleCohomology.isTerminalSmallEtaleBaseChangeObj i terminalIsTerminal) g)
  let B := (Stacks.EtaleCohomology.smallEtaleInverseImage.{u, 0} i).obj F
  have hg' : Function.Bijective (B.obj.map g.op) := (isIso_iff_bijective _).1 inferInstance
  have key : (Stacks.EtaleCohomology.smallEtaleGlobalSectionsMapAt.{u, 0} i g F : _ → _) =
      ((Sheaf.ΓNatIsoSheafSections (Scheme.smallEtaleTopology Z)
      (Type (u + 1)) terminalIsTerminal).inv.app B ∘ B.obj.map g.op ∘
        ((Stacks.EtaleCohomology.smallEtaleInverseImageAdjunction.{u, 0} i).unit.app F).hom.app (op (terminal X.Etale)) ∘
        ((Sheaf.ΓNatIsoSheafSections (Scheme.smallEtaleTopology X)
          (Type (u + 1)) terminalIsTerminal).hom.app F)) := by
    funext s
    refine (Stacks.EtaleCohomology.smallEtaleGlobalSectionsMapAt_apply.{u, 0} i g F s).trans ?_
    refine congrArg _ ?_
    let a := ((Sheaf.ΓNatIsoSheafSections (Scheme.smallEtaleTopology X) (Type (u + 1)) terminalIsTerminal).hom.app F) s
    let P := (Stacks.EtaleCohomology.smallEtaleBaseChange i).op.lan.obj F.obj
    exact NatTrans.naturality_apply (toSheafify (Scheme.smallEtaleTopology Z) P) g.op
      (((Stacks.EtaleCohomology.smallEtaleBaseChange i).op.lanUnit.app F.obj).app (op (terminal X.Etale)) a)
  rw [key]
  rw [Function.Bijective.of_comp_iff' hZ, Function.Bijective.of_comp_iff' hg', Function.Bijective.of_comp_iff _ hX]

variable {i} in
/-- If Stacks' comparison of global sections is an isomorphism, every sheaf of sets with values in `Type u` restricts
bijectively. -/
theorem RestrictsBijectively.of_globalSectionsComparison
    (h : IsIso (Stacks.EtaleCohomology.globalSectionsSmallEtaleInverseImageComparison.{u, 0} i).val) :
    RestrictsBijectively i G := by
  rw [restrictsBijectively_iff_unit,
    ← bijective_unit_ulift_iff i G (Stacks.EtaleCohomology.smallEtaleInverseImageAdjunction.{u, 0} i)]
  have h₁ := (bijective_smallEtaleGlobalSectionsMapAt_iff i _ ((etaleSheafULift X).obj G)).1
    ((Stacks.EtaleCohomology.isIso_globalSectionsSmallEtaleInverseImageComparison_iff.{u, 0} i).1 h
      ((etaleSheafULift X).obj G) (Stacks.EtaleCohomology.isTerminalSmallEtaleBaseChangeObj i terminalIsTerminal |>.from _))
  exact (bijective_app_op_iff_of_iso ((Stacks.EtaleCohomology.smallEtaleInverseImageAdjunction.{u, 0} i).unit.app
    ((etaleSheafULift X).obj G)).hom (terminalIsTerminal.uniqueUpToIso (Etale.isTerminalTop X))).1 h₁

/-- Let `A` be a henselian local ring, `X` proper over `A` and `X₀` its closed fibre. A sheaf of sets on `X` has the same
sections on `X` and on `X₀` (Stacks 0A3S). -/
theorem RestrictsBijectively.closedFibre {A : CommRingCat.{u}} [HenselianLocalRing A] {X X₀ : Scheme.{u}} (f : X ⟶ Spec A)
    [IsProper f] {i : X₀ ⟶ X} {f₀ : X₀ ⟶ Spec (.of (IsLocalRing.ResidueField A))}
    (hi : IsPullback i f₀ f (Spec.map (CommRingCat.ofHom (IsLocalRing.residue A)))) (G : Sheaf X.smallEtaleTopology (Type u)) :
    RestrictsBijectively i G := by
  let i' := pullback.fst f (Spec.map (CommRingCat.ofHom (IsLocalRing.residue A)))
  have h : RestrictsBijectively i' G := RestrictsBijectively.of_globalSectionsComparison G
    (Stacks.EtaleCohomology.isIso_globalSectionsComparison_closedFibre_of_isProper.{u, 0} A f)
  have e : i = hi.isoPullback.hom ≫ i' := hi.isoPullback_hom_fst.symm
  exact .of_eq e.symm ((RestrictsBijectively.comp_iff_left h).2 (.of_isIso _ _))

end AlgebraicGeometry.Scheme
