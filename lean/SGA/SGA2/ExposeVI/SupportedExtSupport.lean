/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA2.ExposeVI.SupportedExtFirstDegree

/-!
# SGA 2, VI–VII: `ℰxt_Z(F, G)` depends only on `Z ∩ Supp F`

If two closed subsets `Z`, `Z'` of a scheme meet `Supp F` in the same set, then
`ℰxtⁿ_Z(F, G) ≅ ℰxtⁿ_{Z'}(F, G)` (`schemeClosedExtCongrIso`). SGA calls this trivial (proof of
VII.1.1) and uses it in VII.1.2 and VII.1.6. In particular `ℰxtⁿ_Z(F, G) ≅ ℰxtⁿ(F, G)` if
`Supp F ⊆ Z`; here `ℰxtⁿ(F, G)` is the case `Z = X`.
-/

noncomputable section

universe u

open CategoryTheory Limits Opposite TopologicalSpace AlgebraicGeometry
open SGA.SGA2.ExposeVII (schemeModuleSupport)

namespace SGA.SGA2.ExposeVI

set_option backward.isDefEq.respectTransparency false

variable {X : Scheme.{u}}

/-- If `Z ∩ Supp F ⊆ Z'`, a section of `ℋom(F, G)` supported in `Z` is supported in `Z'`. -/
theorem schemeHom_mem_gammaZSections (F G : X.Modules) {Z Z' : Closeds X}
    (h : (Z : Set X) ∩ schemeModuleSupport F ⊆ Z') (U : X.Opens)
    (φ : ExposeI.gammaZSections
      (moduleSheafHomAb (R := X.ringCatSheaf) (Opens.grothendieckTopology X) F G) Z U) :
    φ.val ∈ ExposeI.gammaZSections
      (moduleSheafHomAb (R := X.ringCatSheaf) (Opens.grothendieckTopology X) F G) Z' U := by
  change moduleLocalHomRestrict F.val G.val (homOfLE (inf_le_left : U ⊓ Z'.compl ≤ U)) φ.val = 0
  apply moduleLocalHom_ext
  intro V x
  let V' : Over U := Over.mk (V.hom ≫ homOfLE (inf_le_left : U ⊓ Z'.compl ≤ U))
  change φ.val.val.app (op V') x = 0
  -- near each point of `V`, the section `φ(x)` is zero
  have hloc : ∀ v : V.left, ∃ (W : X.Opens) (i : W ⟶ V.left), v.val ∈ W ∧
      G.val.map i.op (φ.val.val.app (op V') x) = 0 := by
    intro v
    have key : ∀ (W : X.Opens) (i : W ⟶ V.left),
        (G.val.map i.op (φ.val.val.app (op V') x) : G.val.obj (op W)) =
          φ.val.val.app (op (Over.mk (i ≫ V'.hom))) (F.val.map i.op x) := fun W i =>
      (NatTrans.naturality_apply φ.val.val (Over.homMk i : Over.mk (i ≫ V'.hom) ⟶ V').op x).symm
    by_cases hv : v.val ∈ schemeModuleSupport F
    · have hvZ : v.val ∉ (Z : Set X) := fun hz =>
        (leOfHom V.hom v.property).2 (h ⟨hz, hv⟩)
      refine ⟨V.left ⊓ Z.compl, homOfLE inf_le_left, ⟨v.property, hvZ⟩, ?_⟩
      rw [key]
      let b : V.left ⊓ Z.compl ⟶ U ⊓ Z.compl :=
        homOfLE (le_inf (inf_le_left.trans (leOfHom V'.hom)) inf_le_right)
      exact congrArg (fun ψ : moduleLocalHom F.val G.val (U ⊓ Z.compl) ↦
        ψ.val.app (op (Over.mk b)) (F.val.map (homOfLE inf_le_left).op x)) φ.property
    · have hs : Subsingleton (F.presheaf.stalk v.val) := not_nontrivial_iff_subsingleton.mp hv
      obtain ⟨W, hvW, i, j, hij⟩ := TopCat.Presheaf.germ_eq F.presheaf v.val v.property v.property
        x 0 (Subsingleton.elim _ _)
      refine ⟨W, i, hvW, ?_⟩
      have hx : (F.val.map i.op x : F.val.obj (op W)) = 0 := hij.trans (map_zero _)
      rw [key, hx]
      exact map_zero _
  choose W i hW hi using hloc
  refine TopCat.Sheaf.eq_of_locally_eq' ((SheafOfModules.toSheaf X.ringCatSheaf).obj G) W V.left i
    (fun v hv => Opens.mem_iSup.mpr ⟨⟨v, hv⟩, hW ⟨v, hv⟩⟩) _ _ fun v => ?_
  exact (hi v).trans (map_zero _).symm

/-- If `Z ∩ Supp F ⊆ Z'`, the inclusion `Γ_Z ℋom(F, -) ⟶ Γ_{Z'} ℋom(F, -)`. -/
def schemeClosedHomOfSupport (F : X.Modules) {Z Z' : Closeds X}
    (h : (Z : Set X) ∩ schemeModuleSupport F ⊆ Z') :
    schemeClosedHomFunctor F Z ⟶ schemeClosedHomFunctor F Z' where
  app G := ⟨PresheafOfModules.homMk
    { app U := AddCommGrpCat.ofHom
        { toFun φ := ⟨φ.val, schemeHom_mem_gammaZSections F G h U.unop φ⟩
          map_zero' := rfl
          map_add' _ _ := rfl }
      naturality _ _ _ := rfl }
    (fun _ _ _ => rfl)⟩
  naturality _ _ _ := rfl

/-- If `Z` and `Z'` meet `Supp F` in the same set, `Γ_Z ℋom(F, -) ≅ Γ_{Z'} ℋom(F, -)`. -/
def schemeClosedHomCongrIso (F : X.Modules) {Z Z' : Closeds X}
    (h : (Z : Set X) ∩ schemeModuleSupport F = (Z' : Set X) ∩ schemeModuleSupport F) :
    schemeClosedHomFunctor F Z ≅ schemeClosedHomFunctor F Z' where
  hom := schemeClosedHomOfSupport F (h.trans_subset Set.inter_subset_left)
  inv := schemeClosedHomOfSupport F (h.symm.trans_subset Set.inter_subset_left)
  hom_inv_id := rfl
  inv_hom_id := rfl

/-- **SGA 2 VII.1.1 ("trivial") and VII.1.6**: if two closed subsets `Z`, `Z'` meet `Supp F` in the
same set, then `ℰxtⁿ_Z(F, G) ≅ ℰxtⁿ_{Z'}(F, G)`, naturally in `G`. -/
def schemeClosedExtCongrIso (F : X.Modules) {Z Z' : Closeds X}
    (h : (Z : Set X) ∩ schemeModuleSupport F = (Z' : Set X) ∩ schemeModuleSupport F) (n : ℕ) :
    schemeClosedExt F Z n ≅ schemeClosedExt F Z' n :=
  ExposeI.rightDerivedFunctorIso (schemeClosedHomCongrIso F h) n

/-- If `Supp F ⊆ Z`, then `ℰxtⁿ_Z(F, G)` is the ordinary `ℰxtⁿ(F, G)` (support in all of `X`). -/
def schemeClosedExtIsoTop (F : X.Modules) {Z : Closeds X}
    (h : schemeModuleSupport F ⊆ Z) (n : ℕ) : schemeClosedExt F Z n ≅ schemeClosedExt F ⊤ n :=
  schemeClosedExtCongrIso F
    (Set.ext fun _ => ⟨fun hx => ⟨Set.mem_univ _, hx.2⟩, fun hx => ⟨h hx.2, hx.2⟩⟩) n

end SGA.SGA2.ExposeVI
