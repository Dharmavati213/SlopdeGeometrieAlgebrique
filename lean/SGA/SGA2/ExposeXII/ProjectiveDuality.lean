/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import StacksFrontier.AlgebraicGeometry.Duality.ProjectiveSpace.TwistedInverseImageStructureSheafQcqs
import StacksFrontier.AlgebraicGeometry.Duality.ProperOverField.CohenMacaulay
import StacksFrontier.AlgebraicGeometry.InvertibleModuleEndomorphismOverField
import StacksFrontier.AlgebraicGeometry.ProjectiveSpace.GlobalFunctionsConstant

/-!
# SGA 2, Exposé XII, 1.1: the duality theorem on projective space

SGA 2 XII.1.1: let `k` be a field, `X = ℙʳ_k` and `ω = 𝒪_X(-r-1)`. For `F` coherent, the Yoneda
pairing `Hⁱ(X, F) × Ext^{r-i}(X; F, ω) → Hʳ(X, ω) ≅ k` is perfect, so
`Hⁱ(X, F)' ≅ Ext^{r-i}(X; F, ω)`, and these isomorphisms are compatible with the connecting maps.

The Stacks Project in Lean has two facts that give this: duality against the dualizing complex of a
proper scheme over a field ([Stacks, Tag 0FVV]), and the isomorphism of the dualizing complex of
`ℙʳ` with `𝒪(-r-1)[r]` ([Stacks, Tag 0A9W]).

* `ProperDuality.extEquivDual`: `Ext^{d-i}(F, M) ≅ Hom_k(Hⁱ(X, F), k)` for `X` proper over a field
  with `ω_X^• ≅ M[d]`; it is natural in `F` and compatible with composition of classes, so with
  connecting maps.
* `projectiveSpaceExtEquivDual`: the case `X = ℙʳ_k`, which is XII.1.1.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry
open Stacks.Duality
open StacksDraft.DerivedHom.HomModuleBaseChange (postcompLinearEquiv)

attribute [local instance] ModuleCat.hasDerivedCategory
attribute [local instance] AlgebraicGeometry.Scheme.Modules.hasDerivedCategory

namespace SGA.SGA2.ExposeXII

namespace ProperDuality

variable {k : Type u} [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (.of k)) [IsProper f]

/-- The relative dualizing complex `ω_X^•` of `f : X ⟶ Spec k`. -/
noncomputable abbrev omegaComplex : quasiCoherentDerivedCategory X :=
  relativeDualizingComplex f (isQuasicoherent_homology_derivedPushforward_of_qcqs f)
    (DerivedPushforward.derivedStructureSheaf (Spec (CommRingCat.of k)))

/-- `H⁰(X, -)` on `D(𝒪_X)`; its shift sequence is `Hⁿ(X, -)`. -/
noncomputable abbrev hyperZero : DerivedCategory X.Modules ⥤ ModuleCat.{u} k :=
  derivedGlobalSectionsOver f ⋙ DerivedCategory.homologyFunctor (ModuleCat k) 0

/-- `Hⁿ(X, F[0]) ≅ Hⁿ(X, F)`. -/
noncomputable def singleIso (F : X.Modules) (n : ℕ) :
    ((hyperZero f).shift (n : ℤ)).obj ((DerivedCategory.singleFunctor X.Modules 0).obj F) ≅
      cohomologyOverField k f F n :=
  (hypercohomologySingleIsoCohomologyOverField f n).app F

/-- The map `Hⁱ(X, F) → Hⁿ(X, G)` given by a class `α ∈ Extʲ(F, G)`, `i + j = n` (the Yoneda
product with `α`). -/
noncomputable def yonedaMap {F G : X.Modules} {j : ℤ} (α : Abelian.zExt F G j) (i n : ℕ)
    (h : (i : ℤ) + j = n) : cohomologyOverField k f F i ⟶ cohomologyOverField k f G n :=
  (singleIso f F i).inv ≫ (hyperZero f).shiftMap (n := j) α (i : ℤ) (n : ℤ) (by omega) ≫
    (singleIso f G n).hom

omit [IsProper f] in
/-- The Yoneda product is associative. -/
theorem yonedaMap_comp {F G K : X.Modules} {a b c : ℤ} (β : Abelian.zExt F G a)
    (α : Abelian.zExt G K b) (hc : b + a = c) (i n m : ℕ) (h₁ : (i : ℤ) + a = n)
    (h₂ : (n : ℤ) + b = m) :
    yonedaMap f (ShiftedHom.comp β α hc : Abelian.zExt F K c) i m (by omega) =
      yonedaMap f β i n h₁ ≫ yonedaMap f α n m h₂ := by
  simp only [yonedaMap, Category.assoc, Iso.hom_inv_id_assoc]
  rw [Functor.shiftMap_shiftedHomComp (hyperZero f) β α hc (i : ℤ) (n : ℤ) (m : ℤ) (by omega)
    (by omega)]
  simp only [Category.assoc]

omit [IsProper f] in
/-- A class of degree `0` acts by functoriality. -/
theorem yonedaMap_mk₀ {F G : X.Modules} (φ : F ⟶ G) (i : ℕ) :
    yonedaMap f (ShiftedHom.mk₀ (0 : ℤ) rfl ((DerivedCategory.singleFunctor X.Modules 0).map φ) :
      Abelian.zExt F G 0) i i (by omega) = cohomologyOverFieldMap k f φ i := by
  have h : cohomologyOverFieldMap k f φ i = (cohomologyOverFieldFunctor k f i).map φ := by
    unfold cohomologyOverFieldMap
    rfl
  rw [yonedaMap, Functor.shiftMap_mk₀, h]
  exact (Iso.inv_comp_eq _).mpr
    ((hypercohomologySingleIsoCohomologyOverField f i).hom.naturality φ)

omit [IsProper f] in
theorem yonedaMap_add {F G : X.Modules} {j : ℤ} (α β : Abelian.zExt F G j) (i n : ℕ)
    (h : (i : ℤ) + j = n) : yonedaMap f (α + β) i n h = yonedaMap f α i n h + yonedaMap f β i n h := by
  simp only [yonedaMap, Functor.shiftMap, Functor.map_add, Preadditive.add_comp,
    Preadditive.comp_add]

theorem yonedaMap_smul {F G : X.Modules} {j : ℤ} (c : k) (α : Abelian.zExt F G j) (i n : ℕ)
    (h : (i : ℤ) + j = n) :
    letI := Scheme.linearOver f
    yonedaMap f (c • α) i n h = c • yonedaMap f α i n h := by
  let := Scheme.linearOver f
  have := linear_shift_derivedGlobalSectionsOver_comp_homologyFunctor f (i : ℤ)
  simp only [yonedaMap, Functor.shiftMap, Functor.map_smul]
  rw [Linear.smul_comp, Linear.smul_comp, Linear.comp_smul]

variable {f} {M : X.Modules} {d : ℕ}
  (e : (omegaComplex f).obj ≅ ((DerivedCategory.singleFunctor X.Modules 0).obj M)⟦(d : ℤ)⟧)

/-- The isomorphism `M[0] ≅ ω_X^•[-d]`, for `ω_X^• ≅ M[d]`. -/
noncomputable def shiftedIso : (DerivedCategory.singleFunctor X.Modules 0).obj M ≅
    ((omegaComplex f).obj)⟦-(d : ℤ)⟧ :=
  ((shiftFunctorCompIsoId (DerivedCategory X.Modules) (d : ℤ) (-(d : ℤ)) (by omega)).app _).symm ≪≫
    (shiftFunctor (DerivedCategory X.Modules) (-(d : ℤ))).mapIso e.symm

/-- The trace `t : H^d(X, M) → k`, for `ω_X^• ≅ M[d]`. -/
noncomputable def trace : cohomologyOverField k f M d ⟶ ModuleCat.of k k :=
  (singleIso f M d).inv ≫
    (hyperZero f).shiftMap (n := -(d : ℤ)) (shiftedIso e).hom (d : ℤ) 0 (by omega) ≫
    traceOverField f

/-- **Duality.** If `ω_X^• ≅ M[d]`, the pairing `Hⁱ(X, F) × Extʲ(F, M) → H^d(X, M) → k`, `i + j = d`,
identifies `Extʲ(F, M)` with the dual of `Hⁱ(X, F)`, for `F` quasi-coherent. -/
theorem bijective_yonedaMap_comp_trace (F : X.Modules) [F.IsQuasicoherent] (i : ℕ) (j : ℤ)
    (h : (i : ℤ) + j = d) :
    Function.Bijective fun α : Abelian.zExt F M j ↦ yonedaMap f α i d h ≫ trace e := by
  obtain rfl : j = d - i := by omega
  have key (a : ℤ) (ha : a = -(-(i : ℤ))) : Function.Bijective
      fun β : DerivedCategory.Ext ((DerivedCategory.singleFunctor X.Modules 0).obj F)
        (omegaComplex f).obj (-(i : ℤ)) ↦
          (hyperZero f).shiftMap (n := -(i : ℤ)) β a 0 (by omega) ≫ traceOverField f := by
    subst ha
    exact bijective_dualityPairing f (singleQuasiCoherentDegreeZero F) (-(i : ℤ))
  have h₁ := key i (by omega)
  have h₂ : Function.Bijective fun α : Abelian.zExt F M ((d : ℤ) - i) ↦
      (ShiftedHom.comp (a := (d : ℤ) - i) (b := -(d : ℤ)) (c := -(i : ℤ)) α (shiftedIso e).hom
        (by omega) : DerivedCategory.Ext ((DerivedCategory.singleFunctor X.Modules 0).obj F)
        (omegaComplex f).obj (-(i : ℤ))) :=
    (Iso.homToEquiv ((shiftFunctor (DerivedCategory X.Modules) ((d : ℤ) - i)).mapIso
      (shiftedIso e) ≪≫ ((shiftFunctorAdd' (DerivedCategory X.Modules) (-(d : ℤ)) ((d : ℤ) - i)
        (-(i : ℤ)) (by omega)).app (omegaComplex f).obj).symm)).bijective
  have h₃ : Function.Bijective fun g : ((hyperZero f).shift (i : ℤ)).obj
      ((DerivedCategory.singleFunctor X.Modules 0).obj F) ⟶ ModuleCat.of k k ↦
        (singleIso f F i).inv ≫ g := (Iso.homFromEquiv (singleIso f F i)).bijective
  refine (congrArg Function.Bijective (funext fun α ↦ ?_)).mp (h₃.comp (h₁.comp h₂))
  have h₄ := Functor.shiftMap_shiftedHomComp (hyperZero f) (i := -(d : ℤ)) (j := (d : ℤ) - i)
    (c := -(i : ℤ)) α (shiftedIso e).hom (by omega) (i : ℤ) (d : ℤ) 0 (by omega) (by omega)
  refine (congrArg (fun z ↦ (singleIso f F i).inv ≫ z ≫ traceOverField f) h₄).trans ?_
  simp only [yonedaMap, trace, Category.assoc, Iso.hom_inv_id_assoc]
  exact congrArg ((singleIso f F i).inv ≫ ·) (Category.assoc _ _ _)

/-- The duality isomorphism `Extʲ(F, M) ≅ Hom_k(Hⁱ(X, F), k)`, `i + j = d`, given by the pairing. -/
noncomputable def extEquivDual (F : X.Modules) [F.IsQuasicoherent] (i : ℕ) (j : ℤ)
    (h : (i : ℤ) + j = d) :
    letI := Scheme.linearOver f
    Abelian.zExt F M j ≃ₗ[k] (cohomologyOverField k f F i →ₗ[k] k) :=
  letI := Scheme.linearOver f
  LinearEquiv.ofBijective
    { toFun α := (yonedaMap f α i d h ≫ trace e).hom
      map_add' α β := by rw [yonedaMap_add, Preadditive.add_comp, ModuleCat.hom_add]
      map_smul' c α := by rw [yonedaMap_smul, Linear.smul_comp, ModuleCat.hom_smul]; rfl }
    ((ModuleCat.homLinearEquiv (S := k)).bijective.comp (bijective_yonedaMap_comp_trace e F i j h))

theorem extEquivDual_apply (F : X.Modules) [F.IsQuasicoherent] (i : ℕ) (j : ℤ)
    (h : (i : ℤ) + j = d) (α : Abelian.zExt F M j) (x : cohomologyOverField k f F i) :
    letI := Scheme.linearOver f
    extEquivDual e F i j h α x = trace e (yonedaMap f α i d h x) := rfl

/-- The duality isomorphisms are natural in `F` and compatible with connecting maps: for a class
`β ∈ Extᵃ(F, G)`, the linear form of the product `β ⬝ α` is that of `α` after the map
`Hⁱ(X, F) → Hⁱ⁺ᵃ(X, G)` of `β`. For `a = 0` this is naturality; for `a = 1` and the class of an
extension it is the compatibility with the connecting maps. -/
theorem extEquivDual_comp {F G : X.Modules} [F.IsQuasicoherent] [G.IsQuasicoherent] {a b c : ℤ}
    (β : Abelian.zExt F G a) (α : Abelian.zExt G M b) (hc : b + a = c) (i n : ℕ)
    (h₁ : (i : ℤ) + a = n) (h₂ : (n : ℤ) + b = d) (x : cohomologyOverField k f F i) :
    letI := Scheme.linearOver f
    extEquivDual e F i c (by omega) (ShiftedHom.comp β α hc : Abelian.zExt F M c) x =
      extEquivDual e G n b h₂ α (yonedaMap f β i n h₁ x) := by
  rw [extEquivDual_apply, extEquivDual_apply, yonedaMap_comp f β α hc i n d h₁ h₂,
    ModuleCat.comp_apply]

include e in
/-- `Hⁱ(X, F)` vanishes if and only if `Ext^{d-i}(F, M)` vanishes. -/
theorem isZero_cohomologyOverField_iff (F : X.Modules) [F.IsQuasicoherent] (i : ℕ) (j : ℤ)
    (h : (i : ℤ) + j = d) :
    IsZero (cohomologyOverField k f F i) ↔ Subsingleton (Abelian.zExt F M j) := by
  let := Scheme.linearOver f
  rw [(extEquivDual e F i j h).toEquiv.subsingleton_congr, ModuleCat.isZero_iff_subsingleton,
    ← Module.Dual, Module.subsingleton_dual_iff]

end ProperDuality

open Stacks.AlgebraicGeometry.ProjTwistTensorPow (twistOver)

section ProjectiveSpace

variable (k : Type u) [Field k] (r : ℕ)

/-- The structure morphism of `ℙʳ_k`. -/
noncomputable abbrev projectiveSpaceToSpec :
    projectiveSpaceOver r (Spec (CommRingCat.of k)) ⟶ Spec (CommRingCat.of k) :=
  projectiveSpaceOver r (Spec (CommRingCat.of k)) ↘ Spec (CommRingCat.of k)

/-- The module `ω = 𝒪(-r-1)` on `ℙʳ_k`. -/
noncomputable abbrev canonicalTwist : (projectiveSpaceOver r (Spec (CommRingCat.of k))).Modules :=
  twistOver r (Spec (CommRingCat.of k)) (-(r : ℤ) - 1)

instance : IsProper (projectiveSpaceToSpec k r) := inferInstance

/-- The dualizing complex of `ℙʳ_k` is `𝒪(-r-1)[r]` ([Stacks, Tag 0A9W]). -/
noncomputable def omegaComplexProjectiveSpaceIso :
    (ProperDuality.omegaComplex (projectiveSpaceToSpec k r)).obj ≅
      ((DerivedCategory.singleFunctor _ 0).obj (canonicalTwist k r))⟦(r : ℤ)⟧ :=
  (ObjectProperty.ι _).mapIso
    (Stacks.Duality.ProjectiveSpace.nonempty_twistedInverseImage_derivedStructureSheaf_iso_of_qcqs
      r (Spec (CommRingCat.of k))).some

theorem isIso_globalFunctions_projectiveSpace :
    IsIso ((Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫ (projectiveSpaceToSpec k r).appTop) :=
  isIso_ΓSpecIso_inv_comp_appTop_projectiveSpaceOverRing k r

/-- The trace `Hʳ(ℙʳ_k, 𝒪(-r-1)) → k`. -/
noncomputable def projectiveSpaceTrace :
    cohomologyOverField k (projectiveSpaceToSpec k r) (canonicalTwist k r) r ⟶ ModuleCat.of k k :=
  ProperDuality.trace (omegaComplexProjectiveSpaceIso k r)

/-- A nonzero linear form `t` on `V` whose multiples are all the linear forms is bijective. -/
theorem bijective_of_forall_dual_eq_smul {V : Type*} [AddCommGroup V] [Module k V] (t : V →ₗ[k] k)
    (ht : t ≠ 0) (h : ∀ u : V →ₗ[k] k, ∃ c : k, u = c • t) : Function.Bijective t := by
  refine ⟨(injective_iff_map_eq_zero t).mpr fun v hv ↦ ?_, t.surjective ht⟩
  refine (Module.forall_dual_apply_eq_zero_iff k v).mp fun u ↦ ?_
  obtain ⟨c, rfl⟩ := h u
  rw [LinearMap.smul_apply, hv, smul_zero]

/-- XII.1.1 (4): the trace `Hʳ(ℙʳ_k, 𝒪(-r-1)) → k` is an isomorphism. -/
instance isIso_projectiveSpaceTrace : IsIso (projectiveSpaceTrace k r) := by
  let f := projectiveSpaceToSpec k r
  let e := omegaComplexProjectiveSpaceIso k r
  let M := canonicalTwist k r
  have hk := isIso_globalFunctions_projectiveSpace k r
  have hM : AlgebraicGeometry.SheafOfModules.IsInvertible
      (projectiveSpaceOver r (Spec (CommRingCat.of k))).presheaf
      (projectiveSpaceOver r (Spec (CommRingCat.of k))).ringCatSheaf.2 M :=
    Stacks.RelativeVeryAmple.stacksIsInvertible _ M
  have : M.IsQuasicoherent := inferInstance
  have hb := ProperDuality.bijective_yonedaMap_comp_trace e M r 0 (by omega)
  have key (φ : M ⟶ M) : ∃ c : k, cohomologyOverFieldMap k f φ r = c • 𝟙 _ := by
    let := modulesLinearOverField k f
    obtain ⟨c, rfl⟩ := exists_eq_smul_id_of_isInvertible k f M φ
    exact ⟨c, (cohomologyOverFieldMap_smul k f c (𝟙 M) r).trans
      (by rw [cohomologyOverFieldMap_id])⟩
  let t := ProperDuality.trace e
  have hall (u : cohomologyOverField k f M r ⟶ ModuleCat.of k k) : ∃ c : k, u = c • t := by
    obtain ⟨α, hα⟩ := hb.2 u
    obtain ⟨φ', rfl⟩ := (ShiftedHom.homEquiv (0 : ℤ) rfl).surjective α
    obtain ⟨φ, rfl⟩ := (DerivedCategory.singleFunctor _ 0).map_surjective φ'
    obtain ⟨c, hc⟩ := key φ
    refine ⟨c, ?_⟩
    have h := (congrArg (· ≫ t) ((ProperDuality.yonedaMap_mk₀ f φ r).trans hc)).symm.trans hα
    rw [← h]
    simp only [Linear.smul_comp, Category.id_comp]
  have hne : t.hom ≠ 0 := by
    intro h0
    have hid : 𝟙 M ≠ 0 := id_ne_zero_of_isInvertible k f M
    refine hid ((DerivedCategory.singleFunctor _ 0).map_injective ?_)
    refine (ShiftedHom.homEquiv (0 : ℤ) rfl).injective (hb.1 ?_)
    have ht : t = 0 := ModuleCat.hom_ext h0
    show ProperDuality.yonedaMap f _ r r _ ≫ t = ProperDuality.yonedaMap f _ r r _ ≫ t
    rw [ht, comp_zero, comp_zero]
  have hfin : Function.Bijective t.hom :=
    bijective_of_forall_dual_eq_smul k (V := cohomologyOverField k f M r) t.hom hne fun u ↦ by
      obtain ⟨u', rfl⟩ := (ModuleCat.homEquiv (M := cohomologyOverField k f M r)
        (N := ModuleCat.of k k)).surjective u
      obtain ⟨c, hc⟩ := hall u'
      exact ⟨c, congrArg ModuleCat.Hom.hom hc⟩
  exact (ConcreteCategory.isIso_iff_bijective t).mpr hfin

/-- **XII.1.1**: let `k` be a field, `X = ℙʳ_k` and `ω = 𝒪_X(-r-1)`. For `F` coherent, the Yoneda
pairing `Hⁱ(X, F) × Ext^{r-i}(X; F, ω) → Hʳ(X, ω) ≅ k` gives an isomorphism
`Ext^{r-i}(X; F, ω) ≅ Hⁱ(X, F)'` (`projectiveSpaceExtEquivDual_apply`). The isomorphisms are natural
in `F` and compatible with the connecting maps (`projectiveSpaceExtEquivDual_comp`).

Compared with SGA: `F` is any quasi-coherent module; `Ext` is indexed by the integers (it is `0` in
negative degrees, so that `Hⁱ(X, F) = 0` for `i > r`). -/
noncomputable def projectiveSpaceExtEquivDual
    (F : (projectiveSpaceOver r (Spec (CommRingCat.of k))).Modules) [F.IsQuasicoherent] (i : ℕ)
    (j : ℤ) (h : (i : ℤ) + j = r) :
    letI := Scheme.linearOver (projectiveSpaceToSpec k r)
    Abelian.zExt F (canonicalTwist k r) j ≃ₗ[k]
      (cohomologyOverField k (projectiveSpaceToSpec k r) F i →ₗ[k] k) :=
  ProperDuality.extEquivDual (omegaComplexProjectiveSpaceIso k r) F i j h

/-- XII.1.1: the duality isomorphism is given by the Yoneda pairing and the trace. -/
theorem projectiveSpaceExtEquivDual_apply
    (F : (projectiveSpaceOver r (Spec (CommRingCat.of k))).Modules) [F.IsQuasicoherent] (i : ℕ)
    (j : ℤ) (h : (i : ℤ) + j = r) (α : Abelian.zExt F (canonicalTwist k r) j)
    (x : cohomologyOverField k (projectiveSpaceToSpec k r) F i) :
    letI := Scheme.linearOver (projectiveSpaceToSpec k r)
    projectiveSpaceExtEquivDual k r F i j h α x =
      projectiveSpaceTrace k r (ProperDuality.yonedaMap _ α i r h x) := rfl

/-- XII.1.1: the duality isomorphisms are compatible with the product with a class
`β ∈ Extᵃ(F, G)`. For `a = 0` this says that they are natural in `F`; for `a = 1` and the class of
an extension it says that they are compatible with the connecting maps. -/
theorem projectiveSpaceExtEquivDual_comp
    {F G : (projectiveSpaceOver r (Spec (CommRingCat.of k))).Modules} [F.IsQuasicoherent]
    [G.IsQuasicoherent] {a b c : ℤ} (β : Abelian.zExt F G a)
    (α : Abelian.zExt G (canonicalTwist k r) b) (hc : b + a = c) (i n : ℕ) (h₁ : (i : ℤ) + a = n)
    (h₂ : (n : ℤ) + b = r) (x : cohomologyOverField k (projectiveSpaceToSpec k r) F i) :
    letI := Scheme.linearOver (projectiveSpaceToSpec k r)
    projectiveSpaceExtEquivDual k r F i c (by omega)
        (ShiftedHom.comp β α hc : Abelian.zExt F _ c) x =
      projectiveSpaceExtEquivDual k r G n b h₂ α (ProperDuality.yonedaMap _ β i n h₁ x) :=
  ProperDuality.extEquivDual_comp (omegaComplexProjectiveSpaceIso k r) β α hc i n h₁ h₂ x

end ProjectiveSpace

end SGA.SGA2.ExposeXII
