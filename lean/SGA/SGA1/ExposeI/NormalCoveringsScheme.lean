/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import Mathlib.AlgebraicGeometry.FunctionField
import Mathlib.AlgebraicGeometry.Normalization
import StacksFrontier.AlgebraicGeometry.Morphisms.Normalization.EtaleNormalization
import StacksFrontier.AlgebraicGeometry.Morphisms.Normalization.FiniteEtaleCover
import StacksFrontier.AlgebraicGeometry.Morphisms.Unramified.Properties
import SGA.SGA1.ExposeI.NormalCoverings

/-!
# SGA 1, Exposé I, I.10.3 and I.10.4 (i) for schemes

Let `Y` be a normal integral scheme with function field `K`. SGA calls a finite extension `L` of
`K` *unramified over `Y`* if the normalization of `Y` in `L` is unramified over `Y`, and I.10.3
says that `X ↦ R(X)` is an equivalence from the connected étale coverings of `Y` to the extensions
of `K` unramified over `Y`, with inverse the normalization. The file `NormalCoverings` has the
affine noetherian form. Here the statements are for schemes, without noetherian hypotheses,
from Stacks 0BQL and 0BQK (Axiom Math's Stacks library) and mathlib's relative normalization.

* `fromSpecFunctionFieldExtension Y L : Spec L ⟶ Y` is the canonical morphism, for any
  commutative `K`-algebra `L`, and `IsUnramifiedOverScheme Y L` says that the normalization of
  `Y` in it is unramified (the spelling of Stacks 0BTF). For `Y` normal and `L` a field this is
  the same as étale, and as finite étale
  (`isUnramifiedOverScheme_iff_etale`, `isUnramifiedOverScheme_iff_isFinite_and_etale`). It holds
  iff `L` is unramified over `Γ(Y, W)`, in the affine sense of `NormalCoverings`, for every
  nonempty affine open `W` (`isUnramifiedOverScheme_iff_isUnramifiedOver`); the sections of the
  normalization over `W` are the integral closure of `Γ(Y, W)` in `L`
  (`normalizationSectionsEquiv`).
* I.10.4 (i): `isUnramifiedOverScheme_functionField`.
* I.10.3, from coverings to extensions: for a connected étale covering `f : X ⟶ Y` (`X`
  integral, by Stacks 0BQL), `K(X)` is a finite separable extension of `K`
  (`finite_and_isSeparable_functionField`), unramified over `Y`
  (`isUnramifiedOverScheme_functionField_of_isFinite_of_etale`), and `X` is the normalization of
  `Y` in `K(X)` (`exists_normalization_iso_of_isFinite_of_etale`).
* I.10.3, from extensions to coverings: if `L` is finite over `K` and unramified over `Y`, the
  normalization of `Y` in `L` is an integral scheme, finite étale over `Y`, with function field
  `L` (`finite_etale_normalization_of_isUnramifiedOverScheme`), and `L` is separable over `K`
  (`isSeparable_of_isUnramifiedOverScheme`).
* I.10.3, on morphisms: for connected étale coverings `X`, `X'` of `Y`, the `Y`-morphisms
  `X ⟶ X'` correspond bijectively to the `K`-homomorphisms `K(X') ⟶ K(X)`
  (`bijective_functionFieldMapOver`).

The equivalence of categories is in `NormalCoveringsEquivalence`, for extensions which are fields
(connected coverings). I.10.4 (ii), (iii), I.10.5 and I.10.6 for schemes, and finite products of
fields, are in `NormalCoveringsSorites`.
-/

universe u

namespace SGA.SGA1.ExposeI

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

/-- A scheme is normal in the sense of the Stacks library iff all its local rings are integrally
closed domains (`IsNormalScheme`, used in §9). -/
theorem isNormal_iff_isNormalScheme (X : Scheme.{u}) : IsNormal X ↔ IsNormalScheme X :=
  ⟨fun h x ↦ ⟨h.stalk_isDomain x, h.stalk_normal x⟩, fun h ↦ ⟨fun x ↦ (h x).1, fun x ↦ (h x).2⟩⟩

/-- I.10.1, I.10.3: a connected étale covering of a normal integral scheme is integral
(Stacks 0BQL). -/
theorem isIntegral_of_isFinite_of_etale_of_connectedSpace {X Y : Scheme.{u}} (f : X ⟶ Y)
    [IsIntegral Y] [IsNormal Y] [IsFinite f] [Etale f] [ConnectedSpace X] : IsIntegral X :=
  isIntegral_of_finite_etale_connected f

/-- An étale morphism from a nonempty scheme to an irreducible scheme is dominant: it is open. -/
lemma isDominant_of_etale {X Y : Scheme.{u}} [Nonempty X] [IrreducibleSpace Y] (f : X ⟶ Y)
    [Etale f] : IsDominant f :=
  ⟨f.isOpenMap.isOpen_range.dense (Set.range_nonempty f)⟩

/-- A morphism from a scheme with finitely many points is quasi-compact. -/
lemma quasiCompact_of_finite {X Y : Scheme.{u}} (f : X ⟶ Y) [Finite X] : QuasiCompact f :=
  ⟨fun _ _ _ ↦ (Set.toFinite _).isCompact⟩

set_option backward.isDefEq.respectTransparency.types false in
/-- The sections over an open `W ∋ x` of a morphism `Spec R ⟶ Spec 𝒪_{Y,x} ⟶ Y` are the germ at
`x` followed by `𝒪_{Y,x} ⟶ R`. -/
lemma SpecMap_comp_fromSpecStalk_appLE {Y : Scheme.{u}} {x : Y} {R : CommRingCat.{u}}
    (φ : Y.presheaf.stalk x ⟶ R) (W : Y.Opens) (hx : x ∈ W)
    (e : ⊤ ≤ (Spec.map φ ≫ Y.fromSpecStalk x) ⁻¹ᵁ W) :
    (Spec.map φ ≫ Y.fromSpecStalk x).appLE W ⊤ e ≫ (Scheme.ΓSpecIso R).hom =
      Y.presheaf.germ W x hx ≫ φ := by
  rw [Scheme.Hom.comp_appLE, Scheme.fromSpecStalk_app hx]
  simp only [Category.assoc, Scheme.Hom.map_appLE]
  have h : (Spec.map φ).appLE ⊤ ⊤ le_top = (Spec.map φ).appTop := by
    simp [Scheme.Hom.appLE, Scheme.Hom.appTop]
  rw [h, Scheme.ΓSpecIso_naturality, Iso.inv_hom_id_assoc]

section

variable (Y : Scheme.{u}) [IsIntegral Y] (L : Type u) [CommRing L] [Algebra Y.functionField L]

/-- The canonical morphism `Spec L ⟶ Y` for an algebra `L` over the function field of `Y` (in
I.10.3, a finite extension of the function field, or a finite product of such). -/
noncomputable def fromSpecFunctionFieldExtension : Spec (.of L) ⟶ Y :=
  Spec.map (CommRingCat.ofHom (algebraMap Y.functionField L)) ≫ Y.fromSpecStalk (genericPoint Y)

instance (F : Type u) [Field F] : Finite (Spec (.of F)) :=
  inferInstanceAs (Finite (PrimeSpectrum F))

instance : QuasiCompact (Y.fromSpecStalk (genericPoint Y)) :=
  have : Finite (Spec Y.functionField) := inferInstanceAs (Finite (PrimeSpectrum Y.functionField))
  quasiCompact_of_finite _

instance : QuasiCompact (fromSpecFunctionFieldExtension Y L) :=
  inferInstanceAs (QuasiCompact (Spec.map _ ≫ Y.fromSpecStalk (genericPoint Y)))

instance : QuasiSeparated (fromSpecFunctionFieldExtension Y L) := inferInstance

/-- `Spec L ⟶ Y` maps to the generic point. -/
lemma fromSpecFunctionFieldExtension_apply (x : Spec (.of L)) :
    fromSpecFunctionFieldExtension Y L x = genericPoint Y := by
  have : Subsingleton (Spec Y.functionField) :=
    inferInstanceAs (Subsingleton (PrimeSpectrum Y.functionField))
  rw [fromSpecFunctionFieldExtension, Scheme.Hom.comp_apply,
    Subsingleton.elim (Spec.map _ x) (IsLocalRing.closedPoint _), Scheme.fromSpecStalk_closedPoint]

instance [Nontrivial L] : IsDominant (fromSpecFunctionFieldExtension Y L) := by
  refine ⟨Dense.mono ?_ (dense_iff_closure_eq.mpr (genericPoint_spec Y))⟩
  rintro _ rfl
  obtain ⟨x⟩ : Nonempty (Spec (.of L)) := inferInstanceAs (Nonempty (PrimeSpectrum L))
  exact ⟨x, fromSpecFunctionFieldExtension_apply Y L _⟩

/-- The generic point lies in every nonempty open. -/
lemma genericPoint_mem_of_nonempty (W : Y.Opens) [Nonempty W] : genericPoint Y ∈ W :=
  ((genericPoint_spec Y).mem_open_set_iff W.isOpen).mpr (by simpa using ‹Nonempty W›)

/-- The preimage in `Spec L` of a nonempty open of `Y` is everything. -/
lemma fromSpecFunctionFieldExtension_preimage (W : Y.Opens) [Nonempty W] :
    fromSpecFunctionFieldExtension Y L ⁻¹ᵁ W = ⊤ := by
  refine TopologicalSpace.Opens.ext (Set.eq_univ_of_forall fun x ↦ ?_)
  change fromSpecFunctionFieldExtension Y L x ∈ W
  rw [fromSpecFunctionFieldExtension_apply]
  exact genericPoint_mem_of_nonempty Y W

/-- On sections over a nonempty open `W`, `Spec L ⟶ Y` is `Γ(Y, W) ⟶ K ⟶ L`. -/
lemma fromSpecFunctionFieldExtension_appLE (W : Y.Opens) [Nonempty W] :
    (fromSpecFunctionFieldExtension Y L).appLE W ⊤
        (fromSpecFunctionFieldExtension_preimage Y L W).ge ≫ (Scheme.ΓSpecIso (.of L)).hom =
      Y.germToFunctionField W ≫ CommRingCat.ofHom (algebraMap Y.functionField L) :=
  SpecMap_comp_fromSpecStalk_appLE (CommRingCat.ofHom (algebraMap Y.functionField L)) W
    (genericPoint_mem_of_nonempty Y W) _

variable {Y} in
/-- The sections of `Spec L` over the preimage of a nonempty open `W ⊆ Y` are `L`, as an algebra
over `Γ(Y, W)`. -/
noncomputable def sectionsFromSpecFunctionFieldExtensionEquiv (W : Y.Opens) [Nonempty W] :
    letI := ((fromSpecFunctionFieldExtension Y L).app W).hom.toAlgebra
    letI := ((algebraMap Y.functionField L).comp (Y.germToFunctionField W).hom).toAlgebra
    Γ(Spec (.of L), fromSpecFunctionFieldExtension Y L ⁻¹ᵁ W) ≃ₐ[Γ(Y, W)] L :=
  letI := ((fromSpecFunctionFieldExtension Y L).app W).hom.toAlgebra
  letI := ((algebraMap Y.functionField L).comp (Y.germToFunctionField W).hom).toAlgebra
  let φ : Γ(Spec (.of L), fromSpecFunctionFieldExtension Y L ⁻¹ᵁ W) ⟶ .of L :=
    (Spec (.of L)).presheaf.map (homOfLE (fromSpecFunctionFieldExtension_preimage Y L W).ge).op ≫
      (Scheme.ΓSpecIso (.of L)).hom
  have : IsIso φ := by
    have : IsIso ((Spec (.of L)).presheaf.map
        (homOfLE (fromSpecFunctionFieldExtension_preimage Y L W).ge).op) := by
      rw [show homOfLE (fromSpecFunctionFieldExtension_preimage Y L W).ge =
        eqToHom (fromSpecFunctionFieldExtension_preimage Y L W).symm from Subsingleton.elim _ _]
      infer_instance
    infer_instance
  AlgEquiv.ofBijective
    { φ.hom with
      commutes' := fun a ↦ congr($(fromSpecFunctionFieldExtension_appLE Y L W) a) }
    (ConcreteCategory.bijective_of_isIso φ)

variable {Y} in
/-- The sections of the normalization of `Y` in `L` over the preimage of a nonempty affine open
`W ⊆ Y` are the integral closure of `Γ(Y, W)` in `L`. -/
noncomputable def normalizationSectionsEquiv {W : Y.Opens} (hW : IsAffineOpen W) [Nonempty W] :
    letI := ((fromSpecFunctionFieldExtension Y L).fromNormalization.app W).hom.toAlgebra
    letI := ((algebraMap Y.functionField L).comp (Y.germToFunctionField W).hom).toAlgebra
    Γ((fromSpecFunctionFieldExtension Y L).normalization,
      (fromSpecFunctionFieldExtension Y L).fromNormalization ⁻¹ᵁ W) ≃ₐ[Γ(Y, W)]
        integralClosure Γ(Y, W) L :=
  letI := ((fromSpecFunctionFieldExtension Y L).app W).hom.toAlgebra
  letI := ((fromSpecFunctionFieldExtension Y L).fromNormalization.app W).hom.toAlgebra
  letI := ((algebraMap Y.functionField L).comp (Y.germToFunctionField W).hom).toAlgebra
  let e₁ : Γ((fromSpecFunctionFieldExtension Y L).normalization,
      (fromSpecFunctionFieldExtension Y L).fromNormalization ⁻¹ᵁ W) ≃ₐ[Γ(Y, W)]
        integralClosure Γ(Y, W) Γ(Spec (.of L), fromSpecFunctionFieldExtension Y L ⁻¹ᵁ W) :=
    AlgEquiv.ofRingEquiv
      (f := ((fromSpecFunctionFieldExtension Y L).normalizationObjIso hW).commRingCatIsoToRingEquiv)
      fun a ↦ by
        have h := (fromSpecFunctionFieldExtension Y L).fromNormalization_app hW
        exact congr(($h ≫
          ((fromSpecFunctionFieldExtension Y L).normalizationObjIso hW).hom).hom a).trans (by simp)
  e₁.trans (sectionsFromSpecFunctionFieldExtensionEquiv L W).mapIntegralClosure

/-- I.10.3, the affine description: the normalization of the integral scheme `Y` in `L` is étale
over `Y` iff, for every nonempty affine open `W` of `Y`, the integral closure of `Γ(Y, W)` in `L`
is étale over `Γ(Y, W)` (the affine notion `IsUnramifiedOver`). -/
theorem etale_fromNormalization_iff_isUnramifiedOver :
    Etale (fromSpecFunctionFieldExtension Y L).fromNormalization ↔
      ∀ (W : Y.Opens) (_ : IsAffineOpen W) [Nonempty W],
        letI := ((algebraMap Y.functionField L).comp (Y.germToFunctionField W).hom).toAlgebra
        IsUnramifiedOver Γ(Y, W) L := by
  set g := (fromSpecFunctionFieldExtension Y L).fromNormalization
  have key {W : Y.Opens} (hW : IsAffineOpen W) [Nonempty W] :
      (g.app W).hom.Etale ↔
        letI := ((algebraMap Y.functionField L).comp (Y.germToFunctionField W).hom).toAlgebra
        IsUnramifiedOver Γ(Y, W) L := by
    let := (g.app W).hom.toAlgebra
    let := ((algebraMap Y.functionField L).comp (Y.germToFunctionField W).hom).toAlgebra
    change (algebraMap Γ(Y, W) _).Etale ↔ Algebra.Etale _ _
    rw [RingHom.etale_algebraMap]
    exact ⟨fun _ ↦ .of_equiv (normalizationSectionsEquiv L hW),
      fun _ ↦ .of_equiv (normalizationSectionsEquiv L hW).symm⟩
  refine ⟨fun h W hW _ ↦ (key hW).mp ?_, fun h ↦ ?_⟩
  · rw [Scheme.Hom.app_eq_appLE]
    exact HasRingHomProperty.appLE @Etale g h ⟨W, hW⟩ ⟨g ⁻¹ᵁ W, hW.preimage g⟩ le_rfl
  · have hQ : RingHom.StableUnderCompositionWithLocalizationAwaySource RingHom.Etale :=
      fun R S T _ _ _ _ r _ f hf ↦ RingHom.Etale.stableUnderComposition _ _
        (RingHom.etale_algebraMap.mpr (Algebra.Etale.of_isLocalizationAway r)) hf
    refine (HasRingHomProperty.iff_exists_appLE (P := @Etale) hQ).mpr fun x ↦ ?_
    obtain ⟨_, ⟨W, hW, rfl⟩, hxW, -⟩ :=
      Y.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ (g x)) isOpen_univ
    have : Nonempty W := ⟨⟨g x, hxW⟩⟩
    refine ⟨⟨W, hW⟩, ⟨g ⁻¹ᵁ W, hW.preimage g⟩, hxW, le_rfl, ?_⟩
    rw [← Scheme.Hom.app_eq_appLE]
    exact (key hW).mpr (h W hW)


/-- I.10.3, definition: an algebra `L` over the function field `K` of an integral scheme `Y` is
*unramified over `Y`* if the normalization of `Y` in `L` is unramified over `Y`. This is the
spelling of Stacks 0BTF, with the Stacks library's `Unramified` (locally of finite type and
formally unramified, `isUnramifiedOverScheme_iff`). SGA asks that `L` be a finite product of
finite separable extensions of `K`: here `L` is any commutative `K`-algebra, finiteness is a
hypothesis where it is needed, and for a field `L` separability then follows
(`isSeparable_of_isUnramifiedOverScheme`). -/
def IsUnramifiedOverScheme : Prop :=
  Unramified (fromSpecFunctionFieldExtension Y L).fromNormalization

end

section FunctionFieldMap

variable {X Y : Scheme.{u}} [IsIntegral X] [IsIntegral Y] (f : X ⟶ Y) [IsDominant f]

/-- The extension of function fields `K(Y) ⟶ K(X)` induced by a dominant morphism of integral
schemes. -/
noncomputable def functionFieldMap : Y.functionField ⟶ X.functionField :=
  Y.presheaf.stalkSpecializes (specializes_of_eq (map_genericPoint_of_isDominant f)) ≫
    f.stalkMap (genericPoint X)

/-- The function field of `X` as an algebra over the function field of `Y`, for a dominant
morphism `X ⟶ Y` of integral schemes. -/
noncomputable abbrev functionFieldAlgebra : Algebra Y.functionField X.functionField :=
  (functionFieldMap f).hom.toAlgebra

/-- The map on function fields is compatible with the generic points. -/
@[reassoc]
lemma SpecMap_functionFieldMap_fromSpecStalk :
    Spec.map (functionFieldMap f) ≫ Y.fromSpecStalk (genericPoint Y) =
      X.fromSpecStalk (genericPoint X) ≫ f := by
  rw [functionFieldMap, Spec.map_comp, Category.assoc,
    Scheme.SpecMap_stalkSpecializes_fromSpecStalk, Scheme.SpecMap_stalkMap_fromSpecStalk]

/-- The map on function fields is compatible with germs of sections. -/
lemma germ_functionFieldMap (W : Y.Opens) (h : genericPoint Y ∈ W) (h' : f (genericPoint X) ∈ W) :
    Y.presheaf.germ W (genericPoint Y) h ≫ functionFieldMap f =
      f.app W ≫ X.presheaf.germ (f ⁻¹ᵁ W) (genericPoint X) h' := by
  rw [functionFieldMap, TopCat.Presheaf.germ_stalkSpecializes_assoc, Scheme.Hom.germ_stalkMap]

/-- For the extension `K(X)` of `K(Y)`, the canonical morphism `Spec K(X) ⟶ Y` is the generic
point of `X` followed by `f`. -/
lemma fromSpecFunctionFieldExtension_functionField :
    letI := functionFieldAlgebra f
    fromSpecFunctionFieldExtension Y X.functionField = X.fromSpecStalk (genericPoint X) ≫ f :=
  SpecMap_functionFieldMap_fromSpecStalk f

/-- The map on function fields is characterized by its compatibility with the generic points. -/
lemma eq_functionFieldMap_iff (σ : Y.functionField ⟶ X.functionField) :
    σ = functionFieldMap f ↔
      Spec.map σ ≫ Y.fromSpecStalk (genericPoint Y) = X.fromSpecStalk (genericPoint X) ≫ f := by
  refine ⟨fun h ↦ h ▸ SpecMap_functionFieldMap_fromSpecStalk f, fun h ↦ ?_⟩
  rw [← SpecMap_functionFieldMap_fromSpecStalk f, cancel_mono] at h
  exact Spec.map_injective h

/-- The map on function fields is contravariantly functorial. -/
lemma functionFieldMap_comp {Z : Scheme.{u}} [IsIntegral Z] (g : Y ⟶ Z) [IsDominant g] :
    functionFieldMap (f ≫ g) = functionFieldMap g ≫ functionFieldMap f := by
  refine ((eq_functionFieldMap_iff (f ≫ g) _).mpr ?_).symm
  rw [Spec.map_comp, Category.assoc, SpecMap_functionFieldMap_fromSpecStalk,
    SpecMap_functionFieldMap_fromSpecStalk_assoc]

end FunctionFieldMap

section Transport

variable {S X Y : Scheme.{u}}

/-- Transport of an identification of a relative normalization along an equality of
morphisms. -/
lemma exists_normalization_iso_of_eq {i j : S ⟶ Y} (h : i = j) [QuasiCompact i]
    [QuasiSeparated i] [QuasiCompact j] [QuasiSeparated j] {f : X ⟶ Y}
    (d : j.normalization ⟶ X) [IsIso d] (hd : d ≫ f = j.fromNormalization) :
    ∃ e : i.normalization ≅ X, e.hom ≫ f = i.fromNormalization ∧
      i.toNormalization ≫ e.hom = j.toNormalization ≫ d := by
  subst h
  exact ⟨asIso d, hd, rfl⟩

end Transport

section Coverings

variable {X Y : Scheme.{u}} [IsIntegral X] [IsIntegral Y] (f : X ⟶ Y) [IsDominant f]

/-- For a dominant unramified morphism `X ⟶ Y` of integral schemes, locally of finite type, the
function field of `X` is a finite separable extension of that of `Y`. -/
theorem finite_and_isSeparable_functionField [LocallyOfFiniteType f] [FormallyUnramified f] :
    letI := functionFieldAlgebra f
    Module.Finite Y.functionField X.functionField ∧
      Algebra.IsSeparable Y.functionField X.functionField := by
  let := functionFieldAlgebra f
  have hiso : IsIso (Y.presheaf.stalkSpecializes
      (specializes_of_eq (map_genericPoint_of_isDominant f))) :=
    (Y.presheaf.stalkCongr (.of_eq (map_genericPoint_of_isDominant f).symm)).isIso_hom
  have h₁ : (functionFieldMap f).hom.FormallyUnramified :=
    (RingHom.FormallyUnramified.respectsIso.cancel_left_isIso _ _).mpr
      (FormallyUnramified.stalkMap f _)
  have h₂ : (functionFieldMap f).hom.EssFiniteType :=
    (RingHom.EssFiniteType.respectsIso.cancel_left_isIso _ _).mpr
      (LocallyOfFiniteType.stalkMap f _)
  have : Algebra.FormallyUnramified Y.functionField X.functionField :=
    RingHom.formallyUnramified_algebraMap.mp h₁
  have : Algebra.EssFiniteType Y.functionField X.functionField :=
    RingHom.essFiniteType_algebraMap.mp h₂
  exact ⟨Algebra.FormallyUnramified.finite_of_free _ _,
    Algebra.FormallyUnramified.isSeparable _ _⟩

variable [IsNormal Y] [IsFinite f] [Etale f]

/-- I.10.2, I.10.3: a connected étale covering `X` of a normal integral scheme `Y` is the
normalization of `Y` in the function field of `X` (Stacks 0BQL). -/
theorem exists_normalization_iso_of_isFinite_of_etale :
    letI := functionFieldAlgebra f
    ∃ e : (fromSpecFunctionFieldExtension Y X.functionField).normalization ≅ X,
      e.hom ≫ f = (fromSpecFunctionFieldExtension Y X.functionField).fromNormalization ∧
      (fromSpecFunctionFieldExtension Y X.functionField).toNormalization ≫ e.hom =
        X.fromSpecStalk (genericPoint X) := by
  let := functionFieldAlgebra f
  have := normalizationDesc_isIso_of_finite_etale_connected f
  obtain ⟨e, he, he'⟩ := exists_normalization_iso_of_eq
    (fromSpecFunctionFieldExtension_functionField f) (f := f)
    ((X.fromSpecStalk (genericPoint X) ≫ f).normalizationDesc (X.fromSpecStalk (genericPoint X)) f
      rfl) (Scheme.Hom.normalizationDesc_comp ..)
  exact ⟨e, he, he'.trans (Scheme.Hom.toNormalization_normalizationDesc ..)⟩

/-- I.10.3: the function field of a connected étale covering of a normal integral scheme `Y` is
unramified over `Y`. -/
theorem isUnramifiedOverScheme_functionField_of_isFinite_of_etale :
    letI := functionFieldAlgebra f
    IsUnramifiedOverScheme Y X.functionField := by
  let := functionFieldAlgebra f
  obtain ⟨e, he, -⟩ := exists_normalization_iso_of_isFinite_of_etale f
  rw [IsUnramifiedOverScheme, ← he]
  exact (unramified_iff_locallyOfFiniteType_and_formallyUnramified _).mpr
    ⟨inferInstance, inferInstance⟩

end Coverings

/-- I.10.4 (i): the function field `K` of a normal integral scheme `Y` is unramified over `Y`:
the normalization of `Y` in `K` is `Y`. -/
theorem isUnramifiedOverScheme_functionField (Y : Scheme.{u}) [IsIntegral Y] [IsNormal Y] :
    IsUnramifiedOverScheme Y Y.functionField := by
  have h : fromSpecFunctionFieldExtension Y Y.functionField =
      Y.fromSpecStalk (genericPoint Y) ≫ 𝟙 Y := by
    rw [Category.comp_id]
    exact (congrArg (· ≫ Y.fromSpecStalk (genericPoint Y)) (Spec.map_id _)).trans
      (Category.id_comp _)
  have := normalizationDesc_isIso_of_finite_etale_connected (𝟙 Y)
  obtain ⟨e, he, -⟩ := exists_normalization_iso_of_eq h (f := 𝟙 Y)
    ((Y.fromSpecStalk (genericPoint Y) ≫ 𝟙 Y).normalizationDesc (Y.fromSpecStalk (genericPoint Y))
      (𝟙 Y) rfl) (Scheme.Hom.normalizationDesc_comp ..)
  rw [IsUnramifiedOverScheme, ← he]
  exact (unramified_iff_locallyOfFiniteType_and_formallyUnramified _).mpr
    ⟨inferInstance, inferInstance⟩

section FunctionFieldOfNormalization

variable (Y : Scheme.{u}) [IsIntegral Y] (L : Type u) [Field L] [Algebra Y.functionField L]

instance : IsDominant (fromSpecFunctionFieldExtension Y L).fromNormalization :=
  have : IsDominant ((fromSpecFunctionFieldExtension Y L).toNormalization ≫
      (fromSpecFunctionFieldExtension Y L).fromNormalization) := by
    rw [Scheme.Hom.toNormalization_fromNormalization]
    infer_instance
  IsDominant.of_comp (fromSpecFunctionFieldExtension Y L).toNormalization _

/-- I.10.3: for a finite extension `L` of the function field `K` of an integral scheme `Y`, the
function field of the normalization of `Y` in `L` is `L`, as an extension of `K`. -/
theorem nonempty_functionField_normalization_algEquiv [FiniteDimensional Y.functionField L] :
    letI := functionFieldAlgebra (fromSpecFunctionFieldExtension Y L).fromNormalization
    Nonempty ((fromSpecFunctionFieldExtension Y L).normalization.functionField
      ≃ₐ[Y.functionField] L) := by
  set N := (fromSpecFunctionFieldExtension Y L).normalization
  set g : N ⟶ Y := (fromSpecFunctionFieldExtension Y L).fromNormalization
  let := functionFieldAlgebra g
  obtain ⟨_, ⟨W, hW, rfl⟩, hηW, -⟩ := Y.isBasis_affineOpens.exists_subset_of_mem_open
    (Set.mem_univ (genericPoint Y)) isOpen_univ
  have : Nonempty W := ⟨⟨_, hηW⟩⟩
  have hηV : g (genericPoint N) ∈ W := by rwa [map_genericPoint_of_isDominant g]
  have : Nonempty (g ⁻¹ᵁ W) := ⟨⟨_, hηV⟩⟩
  let := (g.app W).hom.toAlgebra
  let := ((algebraMap Y.functionField L).comp (Y.germToFunctionField W).hom).toAlgebra
  have : IsScalarTower Γ(Y, W) Y.functionField L := .of_algebraMap_eq fun _ ↦ rfl
  have := functionField_isFractionRing_of_isAffineOpen _ W hW
  have := functionField_isFractionRing_of_isAffineOpen _ (g ⁻¹ᵁ W) (hW.preimage g)
  have := integralClosure.isFractionRing_of_finite_extension (A := Γ(Y, W)) Y.functionField L
  let σ := normalizationSectionsEquiv L hW
  let ψ : N.functionField ≃+* L :=
    IsFractionRing.ringEquivOfRingEquiv σ.toRingEquiv
  have hψ : ψ.toRingHom.comp (functionFieldMap g).hom = algebraMap Y.functionField L := by
    refine IsLocalization.ringHom_ext (nonZeroDivisors Γ(Y, W)) (RingHom.ext fun a ↦ ?_)
    have h₁ : (functionFieldMap g).hom (algebraMap Γ(Y, W) Y.functionField a) =
        algebraMap Γ(N, g ⁻¹ᵁ W) _ (algebraMap Γ(Y, W) Γ(N, g ⁻¹ᵁ W) a) :=
      congr($(germ_functionFieldMap g W hηW hηV) a)
    have h₂ : ψ (algebraMap Γ(N, g ⁻¹ᵁ W) _ (algebraMap Γ(Y, W) Γ(N, g ⁻¹ᵁ W) a)) =
        algebraMap (integralClosure Γ(Y, W) L) L (σ (algebraMap Γ(Y, W) Γ(N, g ⁻¹ᵁ W) a)) :=
      IsFractionRing.ringEquivOfRingEquiv_algebraMap σ.toRingEquiv _
    simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe]
    rw [h₁, h₂, σ.commutes]
    rfl
  exact ⟨AlgEquiv.ofRingEquiv (f := ψ) fun k ↦ congr($hψ k)⟩

end FunctionFieldOfNormalization

section Morphisms

variable {X X' Y : Scheme.{u}} [IsIntegral X] [IsIntegral X'] [IsIntegral Y]
  (f : X ⟶ Y) (f' : X' ⟶ Y)

omit [IsIntegral Y] in
/-- A morphism over `Y` from a nonempty scheme étale over `Y` to an irreducible scheme unramified
over `Y` is dominant: it is étale (I.4.8), hence open. -/
lemma isDominant_of_comp_eq_of_etale [Etale f] [LocallyOfFiniteType f'] [FormallyUnramified f']
    (h : X ⟶ X') (hh : h ≫ f' = f) : IsDominant h := by
  have : Etale (h ≫ f') := hh ▸ inferInstance
  have : Etale h := etale_of_comp_unramified h f'
  exact isDominant_of_etale h

variable [IsDominant f] [IsDominant f'] [IsNormal Y] [IsFinite f] [Etale f]

/-- I.10.3, full faithfulness: let `X` be a connected étale covering of the normal integral scheme
`Y` and `X'` an integral scheme, integral and dominant over `Y`. Every `K(Y)`-homomorphism
`σ : K(X') ⟶ K(X)` is induced by a unique `Y`-morphism `X ⟶ X'`, where "induced" is expressed
at the generic points. -/
theorem existsUnique_hom_of_functionFieldMap [IsIntegralHom f']
    (σ : X'.functionField ⟶ X.functionField)
    (hσ : functionFieldMap f' ≫ σ = functionFieldMap f) :
    ∃! h : X ⟶ X', h ≫ f' = f ∧
      X.fromSpecStalk (genericPoint X) ≫ h = Spec.map σ ≫ X'.fromSpecStalk (genericPoint X') := by
  let := functionFieldAlgebra f
  set i := fromSpecFunctionFieldExtension Y X.functionField
  obtain ⟨e, he, he'⟩ := exists_normalization_iso_of_isFinite_of_etale f
  have H : i = (Spec.map σ ≫ X'.fromSpecStalk (genericPoint X')) ≫ f' := by
    rw [Category.assoc, ← SpecMap_functionFieldMap_fromSpecStalk f', ← Spec.map_comp_assoc, hσ]
    rfl
  refine ⟨e.inv ≫ i.normalizationDesc _ f' H, ⟨?_, ?_⟩, fun h ⟨h₁, h₂⟩ ↦ ?_⟩
  · rw [Category.assoc, Scheme.Hom.normalizationDesc_comp, ← he, e.inv_hom_id_assoc]
  · rw [← he', Category.assoc, e.hom_inv_id_assoc, Scheme.Hom.toNormalization_normalizationDesc]
  · rw [Iso.eq_inv_comp]
    refine Scheme.Hom.normalization.hom_ext i _ _ f' ?_ ?_ (Scheme.Hom.normalizationDesc_comp ..)
    · rw [Scheme.Hom.toNormalization_normalizationDesc, reassoc_of% he', h₂]
    · rw [Category.assoc, h₁, he]

variable [IsFinite f'] [Etale f']

/-- I.10.3: the map from `Y`-morphisms `X ⟶ X'` between connected étale coverings of `Y` to
`K(Y)`-homomorphisms `K(X') ⟶ K(X)`. -/
noncomputable def functionFieldMapOver (h : {h : X ⟶ X' // h ≫ f' = f}) :
    {σ : X'.functionField ⟶ X.functionField // functionFieldMap f' ≫ σ = functionFieldMap f} :=
  haveI := isDominant_of_comp_eq_of_etale f f' h.1 h.2
  ⟨functionFieldMap h.1, by
    rw [← functionFieldMap_comp]
    congr 1
    exact h.2⟩

/-- I.10.3, full faithfulness: for connected étale coverings `X`, `X'` of a normal integral
scheme `Y`, the `Y`-morphisms `X ⟶ X'` correspond bijectively to the `K(Y)`-homomorphisms
`K(X') ⟶ K(X)`. -/
theorem bijective_functionFieldMapOver : Function.Bijective (functionFieldMapOver f f') := by
  have key (h : {h : X ⟶ X' // h ≫ f' = f}) :
      X.fromSpecStalk (genericPoint X) ≫ h.1 =
        Spec.map (functionFieldMapOver f f' h).1 ≫ X'.fromSpecStalk (genericPoint X') :=
    haveI := isDominant_of_comp_eq_of_etale f f' h.1 h.2
    (SpecMap_functionFieldMap_fromSpecStalk h.1).symm
  refine ⟨fun h₁ h₂ e ↦ ?_, fun σ ↦ ?_⟩
  · obtain ⟨_, -, huniq⟩ :=
      existsUnique_hom_of_functionFieldMap f f' _ (functionFieldMapOver f f' h₁).2
    exact Subtype.ext ((huniq _ ⟨h₁.2, key h₁⟩).trans (huniq _ ⟨h₂.2, e ▸ key h₂⟩).symm)
  · obtain ⟨h, ⟨h₁, h₂⟩, -⟩ := existsUnique_hom_of_functionFieldMap f f' σ.1 σ.2
    refine ⟨⟨h, h₁⟩, Subtype.ext ?_⟩
    have := (key ⟨h, h₁⟩).symm.trans h₂
    rw [cancel_mono] at this
    exact Spec.map_injective this

end Morphisms

section Unramified

variable (Y : Scheme.{u}) [IsIntegral Y] (L : Type u) [Field L] [Algebra Y.functionField L]

/-- `L` is unramified over `Y` iff the normalization of `Y` in `L` is locally of finite type and
formally unramified over `Y` (mathlib's notions). -/
theorem isUnramifiedOverScheme_iff :
    IsUnramifiedOverScheme Y L ↔
      LocallyOfFiniteType (fromSpecFunctionFieldExtension Y L).fromNormalization ∧
        FormallyUnramified (fromSpecFunctionFieldExtension Y L).fromNormalization :=
  unramified_iff_locallyOfFiniteType_and_formallyUnramified _

variable [IsNormal Y]

/-- I.10.3, the remark in the definition ("unramified (= étale by I.9.11)"): over a normal
integral scheme `Y`, `L` is unramified over `Y` iff the normalization of `Y` in `L` is étale over
`Y` (Stacks 0BQK; no noetherian hypothesis). -/
theorem isUnramifiedOverScheme_iff_etale :
    IsUnramifiedOverScheme Y L ↔ Etale (fromSpecFunctionFieldExtension Y L).fromNormalization :=
  unramified_normalization_iff_etale _

/-- I.10.3: over a normal integral scheme `Y`, `L` is unramified over `Y` iff the normalization
of `Y` in `L` is an étale covering of `Y`. -/
theorem isUnramifiedOverScheme_iff_isFinite_and_etale :
    IsUnramifiedOverScheme Y L ↔
      IsFinite (fromSpecFunctionFieldExtension Y L).fromNormalization ∧
        Etale (fromSpecFunctionFieldExtension Y L).fromNormalization :=
  (isUnramifiedOverScheme_iff_etale Y L).trans (etale_normalization_iff_finite_etale _)

/-- I.10.3, the affine description: `L` is unramified over the normal integral scheme `Y` iff,
for every nonempty affine open `W` of `Y`, the integral closure of `Γ(Y, W)` in `L` is étale over
`Γ(Y, W)` (the affine notion `IsUnramifiedOver`). -/
theorem isUnramifiedOverScheme_iff_isUnramifiedOver :
    IsUnramifiedOverScheme Y L ↔
      ∀ (W : Y.Opens) (_ : IsAffineOpen W) [Nonempty W],
        letI := ((algebraMap Y.functionField L).comp (Y.germToFunctionField W).hom).toAlgebra
        IsUnramifiedOver Γ(Y, W) L :=
  (isUnramifiedOverScheme_iff_etale Y L).trans (etale_fromNormalization_iff_isUnramifiedOver Y L)

variable {Y L} [FiniteDimensional Y.functionField L]

/-- I.10.3, from extensions to coverings: if `L` is a finite extension of the function field `K`
of the normal integral scheme `Y`, unramified over `Y`, then the normalization of `Y` in `L` (an
integral scheme) is an étale covering of `Y` and its function field is `L`, as an extension of
`K`. -/
theorem finite_etale_normalization_of_isUnramifiedOverScheme (h : IsUnramifiedOverScheme Y L) :
    letI := functionFieldAlgebra (fromSpecFunctionFieldExtension Y L).fromNormalization
    IsFinite (fromSpecFunctionFieldExtension Y L).fromNormalization ∧
      Etale (fromSpecFunctionFieldExtension Y L).fromNormalization ∧
      Nonempty ((fromSpecFunctionFieldExtension Y L).normalization.functionField
        ≃ₐ[Y.functionField] L) :=
  have h' := (isUnramifiedOverScheme_iff_isFinite_and_etale Y L).mp h
  ⟨h'.1, h'.2, nonempty_functionField_normalization_algEquiv Y L⟩

/-- I.10.3, the definition: a finite extension `L` of the function field `K` of a normal
integral scheme `Y` which is unramified over `Y` is separable over `K`. (SGA puts separability
in the definition.) -/
theorem isSeparable_of_isUnramifiedOverScheme (h : IsUnramifiedOverScheme Y L) :
    Algebra.IsSeparable Y.functionField L := by
  let := functionFieldAlgebra (fromSpecFunctionFieldExtension Y L).fromNormalization
  have := (isUnramifiedOverScheme_iff_etale Y L).mp h
  obtain ⟨e⟩ := nonempty_functionField_normalization_algEquiv Y L
  have := (finite_and_isSeparable_functionField
    (fromSpecFunctionFieldExtension Y L).fromNormalization).2
  exact Algebra.IsSeparable.of_algHom _ _ e.symm.toAlgHom

end Unramified

end SGA.SGA1.ExposeI
