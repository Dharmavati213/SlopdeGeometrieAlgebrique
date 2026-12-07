/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA2.ExposeVI.SheafExtFirstVariable
import SGA.SGA2.ExposeVI.SupportedExtFirstDegree
import SGA.SGA2.ExposeVI.DerivedSequenceLemmas

/-!
# SGA 2, VI: the functors `ℰxtⁿ` and `ℰxtⁿ_Z` of scheme modules in the first variable

On a scheme, `schemeExt F n` is the ordinary sheaf Ext `G ↦ ℰxtⁿ(F, G)`, the right derived functors
of `ℋom(F, -)`; `schemeClosedExt F Z n` is `ℰxtⁿ_Z(F, -)`. For a short exact sequence
`0 → F' → F → F'' → 0` the complexes of functors `ℋom(F'', -) → ℋom(F, -) → ℋom(F', -)` and
`Γ_Z ℋom(F'', -) → Γ_Z ℋom(F, -) → Γ_Z ℋom(F', -)` are exact on injective modules, so the lemmas of
`DerivedSequenceLemmas` apply to them.
-/

noncomputable section

universe u

open CategoryTheory Limits Opposite TopologicalSpace AlgebraicGeometry

namespace SGA.SGA2.ExposeVI

set_option backward.isDefEq.respectTransparency false

variable {X : Scheme.{u}}

/-- The ordinary sheaf Ext `ℰxtⁿ(F, -)` on the modules of a scheme. -/
def schemeExt (F : X.Modules) (n : ℕ) : X.Modules ⥤ X.Modules :=
  (schemeHomFunctor F).rightDerived n

/-- `ℋom(F, -) ⟶ ℋom(E, -)` for `a : E ⟶ F`. -/
def schemeHomPrecomp {E F : X.Modules} (a : E ⟶ F) : schemeHomFunctor F ⟶ schemeHomFunctor E :=
  moduleSheafHomPrecompNat X.sheaf a

/-- The complex of functors `ℋom(F'', -) → ℋom(F, -) → ℋom(F', -)`. -/
def schemeHomSequence (T : ShortComplex X.Modules) :
    ShortComplex (X.Modules ⥤ X.Modules) :=
  ShortComplex.mk (X₁ := schemeHomFunctor T.X₃) (X₂ := schemeHomFunctor T.X₂)
    (X₃ := schemeHomFunctor T.X₁) (schemeHomPrecomp T.g) (schemeHomPrecomp T.f)
    (moduleSheafHomSequence X.sheaf
      (ShortComplex.mk (C := SheafOfModules.{u} X.ringCatSheaf) T.f T.g T.zero)).zero

instance (T : ShortComplex X.Modules) : (schemeHomSequence T).X₁.Additive :=
  inferInstanceAs (schemeHomFunctor T.X₃).Additive

instance (T : ShortComplex X.Modules) : (schemeHomSequence T).X₂.Additive :=
  inferInstanceAs (schemeHomFunctor T.X₂).Additive

instance (T : ShortComplex X.Modules) : (schemeHomSequence T).X₃.Additive :=
  inferInstanceAs (schemeHomFunctor T.X₁).Additive

/-- For an injective `G`, the sequence `0 → ℋom(F'', G) → ℋom(F, G) → ℋom(F', G) → 0` is exact. -/
theorem schemeHomSequence_shortExact (T : ShortComplex X.Modules) (hT : T.ShortExact)
    (G : X.Modules) [hG : Injective G] :
    ((schemeHomSequence T).map ((evaluation X.Modules X.Modules).obj G)).ShortExact := by
  have hT' : (ShortComplex.mk (C := SheafOfModules.{u} X.ringCatSheaf) T.f T.g T.zero).ShortExact :=
    hT
  have : Injective (C := SheafOfModules.{u} X.ringCatSheaf) G := hG
  exact moduleSheafHomSequence_shortExact X.sheaf _ hT' G

/-- The complex of functors `Γ_Z ℋom(F'', -) → Γ_Z ℋom(F, -) → Γ_Z ℋom(F', -)`. -/
def schemeClosedHomSequence (Z : Closeds X) (T : ShortComplex X.Modules) :
    ShortComplex (X.Modules ⥤ X.Modules) :=
  ShortComplex.mk (X₁ := schemeClosedHomFunctor T.X₃ Z) (X₂ := schemeClosedHomFunctor T.X₂ Z)
    (X₃ := schemeClosedHomFunctor T.X₁ Z)
    (Functor.whiskerRight (schemeHomPrecomp T.g) (schemeGammaZFunctor Z))
    (Functor.whiskerRight (schemeHomPrecomp T.f) (schemeGammaZFunctor Z))
    (moduleClosedSheafHomSequence X.sheaf Z
      (ShortComplex.mk (C := SheafOfModules.{u} X.ringCatSheaf) T.f T.g T.zero)).zero

instance (Z : Closeds X) (T : ShortComplex X.Modules) : (schemeClosedHomSequence Z T).X₁.Additive :=
  inferInstanceAs (schemeClosedHomFunctor T.X₃ Z).Additive

instance (Z : Closeds X) (T : ShortComplex X.Modules) : (schemeClosedHomSequence Z T).X₂.Additive :=
  inferInstanceAs (schemeClosedHomFunctor T.X₂ Z).Additive

instance (Z : Closeds X) (T : ShortComplex X.Modules) : (schemeClosedHomSequence Z T).X₃.Additive :=
  inferInstanceAs (schemeClosedHomFunctor T.X₁ Z).Additive

/-- For an injective `G`, the sequence
`0 → Γ_Z ℋom(F'', G) → Γ_Z ℋom(F, G) → Γ_Z ℋom(F', G) → 0` is exact. -/
theorem schemeClosedHomSequence_shortExact (Z : Closeds X) (T : ShortComplex X.Modules)
    (hT : T.ShortExact) (G : X.Modules) [hG : Injective G] :
    ((schemeClosedHomSequence Z T).map ((evaluation X.Modules X.Modules).obj G)).ShortExact := by
  have hT' : (ShortComplex.mk (C := SheafOfModules.{u} X.ringCatSheaf) T.f T.g T.zero).ShortExact :=
    hT
  have : Injective (C := SheafOfModules.{u} X.ringCatSheaf) G := hG
  exact moduleClosedSheafHomSequence_shortExact X.sheaf Z _ hT' G

/-- A local linear map out of `𝒪` is determined by the image of `1`. -/
theorem schemeHomUnit_app (G : X.Modules) (U : X.Opens)
    (φ : moduleLocalHom (SheafOfModules.unit X.ringCatSheaf).val G.val U) (V : Over U)
    (r : X.ringCatSheaf.obj.obj (op V.left)) :
    φ.val.app (op V) r = (r • G.val.map V.hom.op (φ.val.app (op (Over.mk (𝟙 U)))
      (1 : X.ringCatSheaf.obj.obj (op U))) : G.val.obj (op V.left)) := by
  have hn := NatTrans.naturality_apply φ.val
    (Over.homMk V.hom : V ⟶ Over.mk (𝟙 U)).op (1 : X.ringCatSheaf.obj.obj (op U))
  have h1 : (X.ringCatSheaf.obj.map V.hom.op) (1 : X.ringCatSheaf.obj.obj (op U)) =
      (1 : X.ringCatSheaf.obj.obj (op V.left)) := map_one _
  have hs := φ.property V r (1 : X.ringCatSheaf.obj.obj (op V.left))
  have hr : (r • (1 : X.ringCatSheaf.obj.obj (op V.left)) :
      (SheafOfModules.unit X.ringCatSheaf).val.obj (op V.left)) = r := mul_one r
  rw [hr] at hs
  refine hs.trans (congrArg (fun a : G.val.obj (op V.left) => r • a) ?_)
  exact (congrArg (φ.val.app (op V)) h1).symm.trans hn

/-- The local linear map `r ↦ r • s` out of `𝒪` given by a section `s`. -/
def schemeHomUnitOfSection (G : X.Modules) (U : X.Opens) (s : G.val.obj (op U)) :
    moduleLocalHom (SheafOfModules.unit X.ringCatSheaf).val G.val U :=
  ⟨{ app V := AddCommGrpCat.ofHom
        { toFun r := ((r : X.ringCatSheaf.obj.obj (op V.unop.left)) • G.val.map V.unop.hom.op s :
            G.val.obj (op V.unop.left))
          map_zero' := zero_smul (X.ringCatSheaf.obj.obj (op V.unop.left))
            (G.val.map V.unop.hom.op s : G.val.obj (op V.unop.left))
          map_add' a b := add_smul (R := X.ringCatSheaf.obj.obj (op V.unop.left))
            (M := G.val.obj (op V.unop.left)) a b (G.val.map V.unop.hom.op s) }
     naturality {V W} i := by
        ext r
        have h1 := G.val.map_smul i.unop.left.op (r : X.ringCatSheaf.obj.obj (op V.unop.left))
          (G.val.map V.unop.hom.op s : G.val.obj (op V.unop.left))
        have h2 : G.val.map i.unop.left.op (G.val.map V.unop.hom.op s) =
            (G.val.map W.unop.hom.op s : G.val.obj (op W.unop.left)) :=
          (G.val.map_comp_apply V.unop.hom.op i.unop.left.op s).symm
        exact ((h1.trans (congrArg (fun a : G.val.obj (op W.unop.left) =>
          (X.ringCatSheaf.obj.map i.unop.left.op (r : X.ringCatSheaf.obj.obj (op V.unop.left))) • a)
          h2))).symm },
    fun V r x => mul_smul (α := X.ringCatSheaf.obj.obj (op V.left))
      (β := G.val.obj (op V.left)) r x (G.val.map V.hom.op s)⟩

/-- The map `ℋom(𝒪, G) ⟶ G`, evaluation at `1`. -/
def schemeHomUnitEval (G : X.Modules) :
    (schemeHomFunctor (SheafOfModules.unit X.ringCatSheaf)).obj G ⟶ G :=
  ⟨PresheafOfModules.homMk
    { app U := AddCommGrpCat.ofHom
        { toFun φ := φ.val.app (op (Over.mk (𝟙 U.unop))) (1 : X.ringCatSheaf.obj.obj U)
          map_zero' := rfl
          map_add' _ _ := rfl }
      naturality {U V} i := by
        ext φ
        have h := schemeHomUnit_app G U.unop φ (Over.mk i.unop) (1 : X.ringCatSheaf.obj.obj V)
        exact h.trans (one_smul (X.ringCatSheaf.obj.obj V) (_ : G.val.obj V)) }
    (fun U r φ => by
      let a : G.val.obj U := φ.val.app (op (Over.mk (𝟙 U.unop))) (1 : X.ringCatSheaf.obj.obj U)
      have h : X.ringCatSheaf.obj.map (𝟙 U) r = r := by
        rw [X.ringCatSheaf.obj.map_id]; rfl
      exact congrArg (fun t : X.ringCatSheaf.obj.obj U => t • a) h)⟩

/-- Restriction of a section, with its type fixed. -/
def schemeRestrictSection (G : X.Modules) {U V : X.Opens} (i : V ⟶ U) (s : G.val.obj (op U)) :
    G.val.obj (op V) := G.val.map i.op s

theorem schemeHomUnitOfSection_app (G : X.Modules) (U : X.Opens) (s : G.val.obj (op U))
    (V : Over U) (r : X.ringCatSheaf.obj.obj (op V.left)) :
    (schemeHomUnitOfSection G U s).val.app (op V) r =
      (r • schemeRestrictSection G V.hom s : G.val.obj (op V.left)) := rfl

theorem schemeHomUnitEval_app (G : X.Modules) (U : X.Opens)
    (φ : moduleLocalHom (SheafOfModules.unit X.ringCatSheaf).val G.val U) :
    (schemeHomUnitEval G).val.app (op U) φ =
      φ.val.app (op (Over.mk (𝟙 U))) (1 : X.ringCatSheaf.obj.obj (op U)) := rfl

theorem schemeHomUnitEval_bijective (G : X.Modules) (U : X.Opens) :
    Function.Bijective ((schemeHomUnitEval G).val.app (op U)) := by
  constructor
  · intro φ ψ h
    apply moduleLocalHom_ext
    intro V x
    have h' : φ.val.app (op (Over.mk (𝟙 U))) (1 : X.ringCatSheaf.obj.obj (op U)) =
        ψ.val.app (op (Over.mk (𝟙 U))) (1 : X.ringCatSheaf.obj.obj (op U)) := h
    rw [schemeHomUnit_app G U φ V x, schemeHomUnit_app G U ψ V x, h']
  · intro s
    refine ⟨schemeHomUnitOfSection G U s, ?_⟩
    have h1 := schemeHomUnitOfSection_app G U s (Over.mk (𝟙 U))
      (1 : X.ringCatSheaf.obj.obj (op U))
    have h2 := one_smul (X.ringCatSheaf.obj.obj (op U)) (schemeRestrictSection G (𝟙 U) s)
    have h3 : schemeRestrictSection G (𝟙 U) s = s :=
      ConcreteCategory.congr_hom (G.val.presheaf.map_id (op U)) s
    exact (schemeHomUnitEval_app G U _).trans (h1.trans (h2.trans h3))

theorem isIso_schemeHomUnitEval (G : X.Modules) :
    IsIso (C := SheafOfModules.{u} X.ringCatSheaf) (schemeHomUnitEval G) := by
  have : IsIso ((SheafOfModules.toSheaf X.ringCatSheaf).map (schemeHomUnitEval G)) := by
    have : ∀ U, IsIso (((sheafToPresheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}).map
        ((SheafOfModules.toSheaf X.ringCatSheaf).map (schemeHomUnitEval G))).app U) := fun U =>
      (ConcreteCategory.isIso_iff_bijective _).mpr (schemeHomUnitEval_bijective G U.unop)
    have h2 : IsIso ((sheafToPresheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}).map
        ((SheafOfModules.toSheaf X.ringCatSheaf).map (schemeHomUnitEval G))) :=
      NatIso.isIso_of_isIso_app _
    exact isIso_of_reflects_iso _ (sheafToPresheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u})
  exact isIso_of_reflects_iso (C := SheafOfModules.{u} X.ringCatSheaf) (schemeHomUnitEval G)
    (SheafOfModules.toSheaf X.ringCatSheaf)

/-- Evaluation at `1`, as an isomorphism of modules on the scheme. -/
def schemeHomUnitObjIso (G : X.Modules) :
    (schemeHomFunctor (SheafOfModules.unit X.ringCatSheaf)).obj G ≅ G :=
  have := isIso_schemeHomUnitEval G
  asIso (C := SheafOfModules.{u} X.ringCatSheaf) (schemeHomUnitEval G)

/-- `ℋom(𝒪, -)` is the identity functor. -/
def schemeHomUnitIso : schemeHomFunctor (SheafOfModules.unit X.ringCatSheaf) ≅ 𝟭 X.Modules :=
  NatIso.ofComponents schemeHomUnitObjIso (fun a => by
    ext U φ
    rfl)

end SGA.SGA2.ExposeVI
