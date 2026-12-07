/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import StacksFrontier.AlgebraicGeometry.RelativeSpecEssSurj.Basic
import StacksFrontier.AlgebraicGeometry.CoherentFinite.Basic
import Mathlib.AlgebraicGeometry.Morphisms.Finite

/-!
# The affine `X`-scheme of a quasi-coherent module embedded in a presheaf of algebras

Let `X` be a scheme, `F` a quasi-coherent `𝒪_X`-module, `T` a presheaf of commutative rings under
`𝒪_X`, and `ι : F → T` an injective linear map whose image on sections contains `1` and is closed
under products. Then `F` is the direct image of the structure sheaf of an affine `X`-scheme
`f : X' → X`, with the multiplication read in `T`
(`AlgebraicGeometry.exists_isAffineHom_of_moduleEmbedding`). If `F` is of finite type, `f` is finite
(`AlgebraicGeometry.exists_isFinite_of_moduleEmbedding`).

The algebra is the image of `ι` (`ModuleEmbedding.algebraSheaf`), and `X'` is its relative spectrum
(EGA II 1.3; Stacks 01LX, 01SA: `Stacks.AffineAlgebraEquivalence.pushforwardAlgebraIso`).

In SGA 1 XII.4.6, `T` is the direct image to `X` of the structure sheaf of a finite analytic space
over `X^an`, and `F` is the coherent `𝒪_X`-module given by GAGA.
-/

universe u

noncomputable section

open CategoryTheory Opposite TopologicalSpace

namespace AlgebraicGeometry

/-- A module `F` embedded in a presheaf `T` of rings under `𝒪_X`, the image on sections being a
subring. -/
structure ModuleEmbedding {X : Scheme.{u}} (F : X.Modules) (T : X.Opensᵒᵖ ⥤ CommRingCat.{u})
    (c : X.presheaf ⟶ T) where
  /-- The map on sections. -/
  toFun : ∀ U : X.Opens, Γ(F, U) →+ T.obj (op U)
  injective : ∀ U, Function.Injective (toFun U)
  map_res : ∀ {U V : X.Opens} (j : V ⟶ U) (s : Γ(F, U)),
    toFun V (F.presheaf.map j.op s) = T.map j.op (toFun U s)
  map_smul : ∀ (U : X.Opens) (a : Γ(X, U)) (s : Γ(F, U)),
    toFun U (a • s) = c.app (op U) a * toFun U s
  one_mem : ∀ U, ∃ s, toFun U s = 1
  mul_mem : ∀ U s t, ∃ r, toFun U r = toFun U s * toFun U t

namespace ModuleEmbedding

variable {X : Scheme.{u}} {F : X.Modules} {T : X.Opensᵒᵖ ⥤ CommRingCat.{u}} {c : X.presheaf ⟶ T}
  (ι : ModuleEmbedding F T c)

/-- The image of `ι` on sections over `U`, a subring of `T(U)`. -/
def subring (U : X.Opens) : Subring (T.obj (op U)) where
  carrier := Set.range (ι.toFun U)
  mul_mem' := by
    rintro _ _ ⟨s, rfl⟩ ⟨t, rfl⟩
    exact ι.mul_mem U s t
  one_mem' := ι.one_mem U
  add_mem' := by
    rintro _ _ ⟨s, rfl⟩ ⟨t, rfl⟩
    exact ⟨s + t, map_add _ _ _⟩
  zero_mem' := ⟨0, map_zero _⟩
  neg_mem' := by
    rintro _ ⟨s, rfl⟩
    exact ⟨-s, map_neg _ _⟩

lemma map_mem_subring {U V : X.Opens} (j : V ⟶ U) (t : T.obj (op U)) (ht : t ∈ ι.subring U) :
    T.map j.op t ∈ ι.subring V := by
  obtain ⟨s, rfl⟩ := ht
  exact ⟨F.presheaf.map j.op s, ι.map_res j s⟩

lemma structure_mem_subring (U : X.Opens) (a : Γ(X, U)) : c.app (op U) a ∈ ι.subring U := by
  obtain ⟨s, hs⟩ := ι.one_mem U
  exact ⟨a • s, by rw [ι.map_smul, hs, mul_one]⟩

/-- The presheaf of rings `U ↦ ι(F(U))`. -/
def ringPresheaf : X.Opensᵒᵖ ⥤ CommRingCat.{u} where
  obj U := CommRingCat.of (ι.subring U.unop)
  map {U V} j := CommRingCat.ofHom ((T.map j).hom.restrict (ι.subring U.unop) (ι.subring V.unop)
    fun t ht ↦ ι.map_mem_subring j.unop t ht)
  map_id U := by
    refine CommRingCat.hom_ext (RingHom.ext fun t ↦ Subtype.ext ?_)
    exact congrArg (fun k ↦ k.hom t.1) (T.map_id U)
  map_comp f g := by
    refine CommRingCat.hom_ext (RingHom.ext fun t ↦ Subtype.ext ?_)
    exact congrArg (fun k ↦ k.hom t.1) (T.map_comp f g)

/-- `F(U) ≃ ι(F(U))`. -/
def sectionsEquiv (U : X.Opens) : Γ(F, U) ≃+ ι.subring U where
  toFun s := ⟨ι.toFun U s, s, rfl⟩
  invFun t := t.2.choose
  left_inv s := ι.injective U (Exists.choose_spec (⟨s, rfl⟩ : ∃ r, ι.toFun U r = ι.toFun U s))
  right_inv t := Subtype.ext t.2.choose_spec
  map_add' s t := Subtype.ext (map_add _ s t)

lemma sectionsEquiv_coe (U : X.Opens) (s : Γ(F, U)) : (ι.sectionsEquiv U s).1 = ι.toFun U s :=
  rfl

/-- As a presheaf of abelian groups, the image of `ι` is `F`. -/
def presheafIso :
    F.presheaf ≅ ι.ringPresheaf ⋙ forget₂ CommRingCat RingCat ⋙ forget₂ RingCat AddCommGrpCat :=
  NatIso.ofComponents (fun U ↦ (ι.sectionsEquiv U.unop).toAddCommGrpIso) fun {U V} j ↦ by
    refine AddCommGrpCat.hom_ext (AddMonoidHom.ext fun s ↦ Subtype.ext ?_)
    exact ι.map_res j.unop s

lemma isSheaf_ringPresheaf :
    Presheaf.IsSheaf (Opens.grothendieckTopology X) ι.ringPresheaf := by
  rw [Presheaf.isSheaf_iff_isSheaf_comp (Opens.grothendieckTopology X) ι.ringPresheaf
    (forget₂ CommRingCat RingCat ⋙ forget₂ RingCat AddCommGrpCat)]
  exact Presheaf.isSheaf_of_iso_iff ι.presheafIso |>.mp F.isSheaf

/-- The sheaf of `𝒪_X`-algebras `ι(F) ⊆ T`. -/
def algebraSheaf : Stacks.RelativeSpec.AlgebraSheaf X :=
  Under.mk (Y := ⟨ι.ringPresheaf, ι.isSheaf_ringPresheaf⟩)
    ⟨{ app U := CommRingCat.ofHom ((c.app U).hom.codRestrict (ι.subring U.unop)
          (ι.structure_mem_subring U.unop))
       naturality U V j := by
         refine CommRingCat.hom_ext (RingHom.ext fun a ↦ Subtype.ext ?_)
         exact congrArg (fun k ↦ k.hom a) (c.naturality j) }⟩

/-- The module underlying the algebra `ι(F)` is `F`. -/
def underlyingModuleIso : ι.algebraSheaf.underlyingModule ≅ F :=
  (SheafOfModules.fullyFaithfulForget X.ringCatSheaf).preimageIso (PresheafOfModules.isoMk
    (fun U ↦ LinearEquiv.toModuleIso
      ({ (ι.sectionsEquiv U.unop).symm with
        map_smul' := fun a t ↦ by
          obtain ⟨s, rfl⟩ := (ι.sectionsEquiv U.unop).surjective t
          refine Eq.trans (((ι.sectionsEquiv U.unop).symm_apply_eq).mpr
            (Subtype.ext (ι.map_smul U.unop a s).symm)) ?_
          exact congrArg (fun r : Γ(F, U.unop) ↦ (show Γ(X, U.unop) from a) • r)
            ((ι.sectionsEquiv U.unop).symm_apply_apply s).symm } :
        (ι.algebraSheaf.underlyingModule.val.obj U) ≃ₗ[X.ringCatSheaf.obj.obj U] F.val.obj U))
    (fun {U V} j ↦ by
      ext t
      obtain ⟨s, rfl⟩ := (ι.sectionsEquiv U.unop).surjective t
      have h : (ι.sectionsEquiv V.unop).symm (ι.ringPresheaf.map j (ι.sectionsEquiv U.unop s)) =
          F.presheaf.map j ((ι.sectionsEquiv U.unop).symm (ι.sectionsEquiv U.unop s)) :=
        Eq.trans (((ι.sectionsEquiv V.unop).symm_apply_eq).mpr
            (Subtype.ext (ι.map_res j.unop s).symm))
          (congrArg (F.presheaf.map j) ((ι.sectionsEquiv U.unop).symm_apply_apply s).symm)
      exact h))

lemma underlyingModuleIso_hom_app (U : X.Opens) (s : Γ(F, U)) :
    ι.underlyingModuleIso.hom.val.app (op U) (ι.sectionsEquiv U s) = s :=
  (ι.sectionsEquiv U).symm_apply_apply s

/-- **The affine scheme of a module embedded in a presheaf of algebras** (EGA II 1.3): for
`ι : F → T` with `F` quasi-coherent, there are an affine morphism `f : X' → X` and a linear
isomorphism `E : f_* 𝒪_{X'} ≅ F` such that `ι ∘ E` is a map of rings on sections. -/
theorem exists_isAffineHom [F.IsQuasicoherent] :
    ∃ (X' : Scheme.{u}) (f : X' ⟶ X) (_ : IsAffineHom f)
      (E : (Scheme.Modules.pushforward f).obj (SheafOfModules.unit X'.ringCatSheaf) ≅ F),
      ∀ U : X.Opens, ∃ e : Γ(X', f ⁻¹ᵁ U) →+* T.obj (op U),
        ∀ r : Γ(X', f ⁻¹ᵁ U), ι.toFun U (E.hom.val.app (op U) r) = e r := by
  have : ι.algebraSheaf.IsQuasicoherent :=
    (SheafOfModules.isQuasicoherent X.ringCatSheaf).prop_of_iso ι.underlyingModuleIso.symm ‹_›
  let P := Stacks.AffineAlgebraEquivalence.pushforwardAlgebraIso ι.algebraSheaf
  let X' : Scheme.{u} := Stacks.AffineAlgebraEquivalence.relativeSpec ι.algebraSheaf
  let f : X' ⟶ X := Stacks.AffineAlgebraEquivalence.relativeSpecToBase ι.algebraSheaf
  let e (U : X.Opens) : Γ(X', f ⁻¹ᵁ U) ≃+* ι.subring U :=
    (((sheafToPresheaf _ _).mapIso ((Under.forget _).mapIso P)).app
      (op U)).commRingCatIsoToRingEquiv
  have hres (U V : X.Opens) (j : V ⟶ U) (r : Γ(X', f ⁻¹ᵁ U)) :
      (e V (X'.presheaf.map ((Opens.map f.base).map j).op r)).1 = T.map j.op (e U r).1 := by
    have h := congrArg (fun k ↦ k.hom r) (P.hom.right.hom.naturality j.op)
    exact congrArg Subtype.val h
  have hstr (U : X.Opens) (a : Γ(X, U)) : (e U (f.app U a)).1 = c.app (op U) a := by
    have h := congrArg (fun k ↦ (k.hom.app (op U)).hom a) (Under.w P.hom)
    exact congrArg Subtype.val h
  let E : (Scheme.Modules.pushforward f).obj (SheafOfModules.unit X'.ringCatSheaf) ≅ F :=
    (SheafOfModules.fullyFaithfulForget X.ringCatSheaf).preimageIso (PresheafOfModules.isoMk
      (fun U ↦ LinearEquiv.toModuleIso
        ({ __ := (e U.unop).toAddEquiv.trans (ι.sectionsEquiv U.unop).symm
           map_smul' := fun a r ↦ by
            change (ι.sectionsEquiv U.unop).symm (e U.unop _) =
              (show Γ(X, U.unop) from a) • (ι.sectionsEquiv U.unop).symm (e U.unop r)
            refine ((ι.sectionsEquiv U.unop).symm_apply_eq).mpr (Subtype.ext ?_)
            rw [sectionsEquiv_coe, ι.map_smul, ← sectionsEquiv_coe, AddEquiv.apply_symm_apply,
              ← hstr]
            exact congrArg Subtype.val ((e U.unop).map_mul (f.app U.unop a) r) } :
          (((Scheme.Modules.pushforward f).obj (SheafOfModules.unit X'.ringCatSheaf)).val.obj U)
            ≃ₗ[X.ringCatSheaf.obj.obj U] F.val.obj U))
      (fun {U V} j ↦ by
        ext r
        refine ((ι.sectionsEquiv V.unop).symm_apply_eq).mpr (Subtype.ext ?_)
        refine (hres U.unop V.unop j.unop r).trans ?_
        refine Eq.trans ?_ (ι.map_res j.unop _).symm
        refine congrArg (T.map j) ?_
        exact (congrArg Subtype.val ((ι.sectionsEquiv U.unop).apply_symm_apply (e U.unop r))).symm))
  refine ⟨X', f, Stacks.AffineAlgebraEquivalence.isAffineHom_relativeSpecToBase ι.algebraSheaf, E,
    fun U ↦ ⟨(ι.subring U).subtype.comp (e U).toRingHom,
    fun r ↦ ?_⟩⟩
  exact congrArg Subtype.val ((ι.sectionsEquiv U).apply_symm_apply (e U r))

/-- **The finite scheme of a module of finite type embedded in a presheaf of algebras**: in
`exists_isAffineHom`, if `F` is also of finite type, then `f` is finite. -/
theorem exists_isFinite [F.IsQuasicoherent] [F.IsFiniteType] :
    ∃ (X' : Scheme.{u}) (f : X' ⟶ X) (_ : IsFinite f)
      (E : (Scheme.Modules.pushforward f).obj (SheafOfModules.unit X'.ringCatSheaf) ≅ F),
      ∀ U : X.Opens, ∃ e : Γ(X', f ⁻¹ᵁ U) →+* T.obj (op U),
        ∀ r : Γ(X', f ⁻¹ᵁ U), ι.toFun U (E.hom.val.app (op U) r) = e r := by
  obtain ⟨X', f, hf, E, he⟩ := ι.exists_isAffineHom
  refine ⟨X', f, (isFinite_iff f).mpr ⟨hf, fun U hU ↦ ?_⟩, E, he⟩
  have hfin : Module.Finite Γ(X, U) Γ(F, U) :=
    Stacks.AlgebraicGeometry.CoherentFinite.finite_sections F hU
  let _ : Algebra Γ(X, U) Γ(X', f ⁻¹ᵁ U) := (f.app U).hom.toAlgebra
  let L : Γ(X', f ⁻¹ᵁ U) ≃ₗ[Γ(X, U)] Γ(F, U) :=
    { toFun r := E.hom.val.app (op U) r
      invFun s := E.inv.val.app (op U) s
      map_add' r r' := (E.hom.val.app (op U)).hom.map_add r r'
      map_smul' a r := (E.hom.val.app (op U)).hom.map_smul a r
      left_inv r := congrArg (fun k : (Scheme.Modules.pushforward f).obj
        (SheafOfModules.unit X'.ringCatSheaf) ⟶ _ ↦ k.val.app (op U) r) E.hom_inv_id
      right_inv s := congrArg (fun k : F ⟶ F ↦ k.val.app (op U) s) E.inv_hom_id }
  change Module.Finite Γ(X, U) Γ(X', f ⁻¹ᵁ U)
  exact Module.Finite.equiv L.symm

end ModuleEmbedding

end AlgebraicGeometry
