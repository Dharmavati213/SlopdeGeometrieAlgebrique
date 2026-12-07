/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.Cohomology.Basic
import SGA.Foundations.Etale.TorsorAbelianCohomology
import SGA.SGA1.ExposeXI.AdditiveTorsors
import SGA.SGA1.ExposeXI.PicardComparison
import StacksFrontier.Algebra.Homology.DerivedCategory.Ext.Basic
import StacksFrontier.Topology.Sheaves.Cohomology.Extensions.FirstCohomologyAndExtensions
import StacksFrontier.Topology.Sheaves.Cohomology.ModuleComparison.GlobalSheafCohomologyComparison

/-!
# SGA 1, Exposé XI.5.3: torsors under `𝔾_a`, `H¹(S, 𝒪_S)` and extensions of `𝒪_S` by `𝒪_S`

XI.5.3 says that `H¹(S, 𝔾_{a,S})`, the set of classes of principal homogeneous bundles under
`𝔾_a`, is `H¹(S, 𝒪_S)`, the cohomology of the topological space `S`. SGA adds that this is the set
of classes of extensions of the module `𝒪_S` by itself.

* `h1GaMulEquivH`: `H¹(S, 𝔾_{a,S}) ≅ H¹(S, 𝒪_S)`, an isomorphism of groups.
* `h1GaEquivExtensions`: `H¹(S, 𝔾_{a,S})` is in bijection with the classes of extensions
  `0 → 𝒪_S → E → 𝒪_S → 0` of `𝒪_S`-modules.

`H¹(S, 𝒪_S)` is defined by `Ext` groups of abelian sheaves. The comparison of `H¹` with extensions
of modules is Stacks, Tag 03F1.
-/

universe u

open CategoryTheory Limits Opposite AlgebraicGeometry

namespace SGA.SGA1.ExposeXI

variable (S : Scheme.{u})

/-- The module `𝒪_S`. -/
noncomputable abbrev structureModule : S.Modules := SheafOfModules.unit S.ringCatSheaf

/-- The abelian sheaf `𝒪_S` on the topological space `S`. -/
noncomputable abbrev structureAbSheaf : Sheaf (Opens.grothendieckTopology S) AddCommGrpCat.{u} :=
  Scheme.Modules.toAbSheaf (structureModule S)

/-- XI.5.3: the Zariski sheaf of sections of `𝔾_{a,S}` is the sheaf `𝒪_S`. -/
noncomputable def zariskiGaIso : zariskiSheaf (Ga S) ≅ (structureAbSheaf S).toGrpPresheaf :=
  NatIso.ofComponents (fun U ↦ MulEquiv.toGrpIso
      (show Multiplicative Γ(U.unop.toScheme, ⊤) ≃* Multiplicative Γ(S, U.unop) from
        AddEquiv.toMultiplicative U.unop.topIso.commRingCatIsoToRingEquiv.toAddEquiv))
    fun {U V} f ↦ by
      ext x
      change V.unop.topIso.hom ((S.homOfLE (leOfHom f.unop)).appTop (Multiplicative.toAdd x)) =
        S.presheaf.map f (U.unop.topIso.hom (Multiplicative.toAdd x))
      exact ConcreteCategory.congr_hom (homOfLE_appTop_topIso (leOfHom f.unop))
        (show Γ(U.unop.toScheme, ⊤) from Multiplicative.toAdd x)

variable {S} in
lemma isSheaf_zariskiSheaf_Ga :
    Presieve.IsSheaf (Opens.grothendieckTopology S)
      (zariskiSheaf (Ga S) ⋙ CategoryTheory.forget GrpCat) :=
  isSheaf_zariskiSheaf (isSheaf_Ga S)

/-- XI.5.3: Zariski torsors under the sheaf of sections of `𝔾_{a,S}` are Zariski torsors under
`𝒪_S`. -/
noncomputable def zariskiH1GaEquiv :
    H1 (Opens.grothendieckTopology S) (zariskiSheaf (Ga S)) ≃
      H1 (Opens.grothendieckTopology S) (structureAbSheaf S).toGrpPresheaf where
  toFun := H1.map (zariskiGaIso S).hom (structureAbSheaf S).isSheaf_toGrpPresheaf
  invFun := H1.map (zariskiGaIso S).inv isSheaf_zariskiSheaf_Ga
  left_inv c := by
    rw [H1.map_map, Iso.hom_inv_id, H1.map_id]
  right_inv c := by
    rw [H1.map_map, Iso.inv_hom_id, H1.map_id]

lemma zariskiH1GaEquiv_mul
    (a b : H1 (Opens.grothendieckTopology S) (zariskiSheaf (Ga S))) :
    zariskiH1GaEquiv S (H1.mul (zariskiSheaf_isCommutative (Ga_isCommutative S))
        isSheaf_zariskiSheaf_Ga a b) =
      H1.mul (structureAbSheaf S).isCommutative_toGrpPresheaf
        (structureAbSheaf S).isSheaf_toGrpPresheaf (zariskiH1GaEquiv S a)
        (zariskiH1GaEquiv S b) :=
  H1.map_mul _ _ _ _ _ _ _

/-- XI.5.3 for `𝔾_a`: `H¹(S, 𝔾_{a,S}) ≅ H¹(S, 𝒪_S)`, the cohomology of the topological space `S`
with coefficients in the sheaf `𝒪_S`. -/
noncomputable def h1GaEquivH : H1 (fpqc S) (Ga S) ≃ Sheaf.H.{u} (structureAbSheaf S) 1 :=
  h1GaEquivZariski.trans ((zariskiH1GaEquiv S).trans (structureAbSheaf S).h1EquivH)

lemma h1GaEquivZariski_class (Q : Torsor (fpqc S) (Ga S)) :
    h1GaEquivZariski Q.class = (zariskiRestrict Q (isLocallyTrivial_Ga Q)).class :=
  locallyTrivialToZariski_class _ (isLocallyTrivial_Ga Q)

lemma h1GaEquivH_mul (a b : H1 (fpqc S) (Ga S)) :
    h1GaEquivH S (a * b) = h1GaEquivH S a + h1GaEquivH S b := by
  obtain ⟨Q, rfl⟩ := H1.mk_surjective a
  obtain ⟨Q', rfl⟩ := H1.mk_surjective b
  have e : Q.class * Q'.class = (Torsor.mul (Ga_isCommutative S) (isSheaf_Ga S) Q Q').class := rfl
  change (structureAbSheaf S).h1EquivH (zariskiH1GaEquiv S (h1GaEquivZariski _)) =
    (structureAbSheaf S).h1EquivH (zariskiH1GaEquiv S (h1GaEquivZariski _)) +
      (structureAbSheaf S).h1EquivH (zariskiH1GaEquiv S (h1GaEquivZariski _))
  rw [e, h1GaEquivZariski_class, h1GaEquivZariski_class, h1GaEquivZariski_class,
    zariskiRestrict_mul (Ga_isCommutative S) (isSheaf_Ga S) (isLocallyTrivial_Ga Q)
      (isLocallyTrivial_Ga Q'), ← Sheaf.h1EquivH_mul]
  exact congrArg _ (zariskiH1GaEquiv_mul S _ _)

/-- XI.5.3 for `𝔾_a`: `H¹(S, 𝔾_{a,S}) ≅ H¹(S, 𝒪_S)` as groups. The group law of the left side comes
from the contracted product of torsors. -/
noncomputable def h1GaMulEquivH :
    H1 (fpqc S) (Ga S) ≃* Multiplicative (Sheaf.H.{u} (structureAbSheaf S) 1) :=
  MulEquiv.mk' ((h1GaEquivH S).trans Multiplicative.ofAdd) fun a b ↦
    congrArg Multiplicative.ofAdd (h1GaEquivH_mul S a b)

/-- An extension `0 → 𝒪_S → E → 𝒪_S → 0` of `𝒪_S`-modules. -/
structure StructureExtension where
  /-- The module in the middle. -/
  E : S.Modules
  /-- The inclusion. -/
  i : structureModule S ⟶ E
  /-- The projection. -/
  p : E ⟶ structureModule S
  zero : i ≫ p = 0
  shortExact : (ShortComplex.mk i p zero).ShortExact

/-- Two extensions of `𝒪_S` by `𝒪_S` are equivalent if there is an isomorphism of the middle terms
which is compatible with the inclusions and the projections. -/
instance structureExtensionSetoid : Setoid (StructureExtension S) where
  r X Y := ∃ φ : X.E ≅ Y.E, X.i ≫ φ.hom = Y.i ∧ φ.hom ≫ Y.p = X.p
  iseqv :=
    { refl X := ⟨Iso.refl _, Category.comp_id _, Category.id_comp _⟩
      symm := fun ⟨φ, h₁, h₂⟩ ↦
        ⟨φ.symm, (Iso.comp_inv_eq φ).2 h₁.symm, (Iso.inv_comp_eq φ).2 h₂.symm⟩
      trans := fun ⟨φ, h₁, h₂⟩ ⟨ψ, h₃, h₄⟩ ↦ ⟨φ ≪≫ ψ, by
        rw [Iso.trans_hom, ← Category.assoc, h₁, h₃], by
        rw [Iso.trans_hom, Category.assoc, h₄, h₂]⟩ }

/-- The set of classes of extensions of `𝒪_S` by `𝒪_S`. -/
abbrev StructureExtensionClasses : Type (u + 1) := _root_.Quotient (structureExtensionSetoid S)

section Ext

attribute [local instance] HasExt.standard

/-- The classes of extensions of `𝒪_S` by `𝒪_S` are the elements of `Ext¹(𝒪_S, 𝒪_S)`. -/
noncomputable def structureExtensionClassesEquivExt :
    StructureExtensionClasses S ≃
      Abelian.Ext.{u + 1} (structureModule S) (structureModule S) 1 := by
  have key := Abelian.Ext.extClass_surjective_and_eq_iff_iso_and_baerSum.{u + 1} S.Modules
    (structureModule S) (structureModule S)
  exact Equiv.ofBijective
    (Quotient.lift (fun X ↦ X.shortExact.extClass) fun X Y h ↦
      (key.2.1 X.E Y.E X.i X.p X.zero Y.i Y.p Y.zero X.shortExact Y.shortExact).2 h)
    ⟨fun a b h ↦ by
      induction a using Quotient.inductionOn with | h X => ?_
      induction b using Quotient.inductionOn with | h Y => ?_
      exact Quotient.sound
        ((key.2.1 X.E Y.E X.i X.p X.zero Y.i Y.p Y.zero X.shortExact Y.shortExact).1 h),
    fun x ↦ by
      obtain ⟨E, i, p, w, h, hx⟩ := key.1 x
      exact ⟨Quotient.mk _ ⟨E, i, p, w, h⟩, hx⟩⟩

/-- XI.5.3 (last sentence): the classes of extensions of `𝒪_S` by itself are the elements of
`H¹(S, 𝒪_S)`. -/
noncomputable def structureExtensionClassesEquivH :
    StructureExtensionClasses S ≃ Sheaf.H.{u} (structureAbSheaf S) 1 :=
  (structureExtensionClassesEquivExt S).trans
    ((Stacks.Cohomology.SpaceModules.extOneEquivFirstCohomology S.ringCatSheaf
      (structureModule S)).toEquiv.trans
      (Stacks.Cohomology.ModuleComparison.schemeHgroupTopAddEquivSheafH S 1
        (structureModule S)).toEquiv)

end Ext

/-- XI.5.3 (last sentence): `H¹(S, 𝔾_{a,S})` is in bijection with the set of classes of extensions
of the module `𝒪_S` by itself. -/
noncomputable def h1GaEquivExtensions : H1 (fpqc S) (Ga S) ≃ StructureExtensionClasses S :=
  (h1GaEquivH S).trans (structureExtensionClassesEquivH S).symm

end SGA.SGA1.ExposeXI
