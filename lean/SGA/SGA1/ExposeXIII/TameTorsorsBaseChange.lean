/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.Etale.RepresentableNaturality
import SGA.Foundations.Etale.TorsorFullyFaithful
import SGA.SGA1.ExposeXIII.TameCoveringsBaseChange
import SGA.SGA1.ExposeXIII.TamePrimeToPTorsor

/-!
# SGA 1, Exposé XIII, 2.4 1) for sheaves of groups, case b), on strict localizations

Notation of `SGA.SGA1.ExposeXIII.TameComparison`: `q : Ū' ⟶ Ū` is the map between the complements of the
divisors in the strict localizations. Let `F` be a sheaf of groups on `Ū`, locally constant with finite values
and tamely ramified. SGA (XIII 2.4.3) reduces 2.4 1) for `F` to the statement that the map
`H¹_tame(Ū, F) → H¹_tame(Ū', F')` is bijective. This is `bijOn_h1Tame`.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry Opposite MonoidalCategory CartesianMonoidalCategory
open AlgebraicGeometry.Scheme (etalePullback etaleYoneda)

-- See the comment in `SGA.Foundations.Etale.Functoriality`.
set_option backward.isDefEq.respectTransparency false

namespace SGA.SGA1.ExposeXIII

open SGA.SGA1.ExposeV

section Represented

variable {T : Scheme.{u}}

/-- An étale covering as an object of the étale site. -/
noncomputable abbrev fEtToEtale (V : FEt T) : T.Etale :=
  haveI : Etale V.hom := V.prop.2
  Scheme.Etale.mk V.hom

/-- Morphisms of étale coverings are morphisms of étale schemes. -/
noncomputable def fEtHomEquiv (V W : FEt T) : (V ⟶ W) ≃ (fEtToEtale V ⟶ fEtToEtale W) where
  toFun a := MorphismProperty.Over.homMk a.left (MorphismProperty.Over.w a)
  invFun a := MorphismProperty.Over.homMk a.left (MorphismProperty.Over.w a)

/-- A sheaf represented by an étale covering with a given property. -/
def IsRepresentedBy (P : FEt T → Prop) (A : Sheaf T.smallEtaleTopology (Type u)) : Prop :=
  ∃ V : FEt T, P V ∧ Nonempty ((etaleYoneda T).obj (fEtToEtale V) ≅ A)

/-- The fibre product of two étale coverings. -/
noncomputable def fEtProd (V W : FEt T) : FEt T :=
  MorphismProperty.Over.mk ⊤ (pullback.fst V.hom W.hom ≫ V.hom) ⟨by
    have := V.prop.1
    have := W.prop.1
    infer_instance, by
    have := V.prop.2
    have := W.prop.2
    infer_instance⟩

noncomputable def fEtFst (V W : FEt T) : fEtProd V W ⟶ V :=
  MorphismProperty.Over.homMk (pullback.fst V.hom W.hom) rfl

noncomputable def fEtSnd (V W : FEt T) : fEtProd V W ⟶ W :=
  MorphismProperty.Over.homMk (pullback.snd V.hom W.hom) pullback.condition.symm

/-- A morphism of sheaves is an isomorphism if it is bijective on sections. -/
lemma isIso_of_forall_bijective {A B : Sheaf T.smallEtaleTopology (Type u)} (φ : A ⟶ B)
    (h : ∀ U, Function.Bijective (φ.hom.app U)) : IsIso φ := by
  have h₁ : IsIso φ.hom := by
    rw [NatTrans.isIso_iff_isIso_app]
    exact fun U ↦ (isIso_iff_bijective _).mpr (h U)
  have h₂ : IsIso ((sheafToPresheaf _ _).map φ) := h₁
  exact isIso_of_reflects_iso φ (sheafToPresheaf _ _)

/-- The sheaf represented by a fibre product is the product of the sheaves. -/
lemma nonempty_etaleYoneda_fEtProd_iso (V W : FEt T) :
    Nonempty ((etaleYoneda T).obj (fEtToEtale (fEtProd V W)) ≅
      (etaleYoneda T).obj (fEtToEtale V) ⊗ (etaleYoneda T).obj (fEtToEtale W)) := by
  let φ := lift ((etaleYoneda T).map (fEtHomEquiv _ _ (fEtFst V W)))
    ((etaleYoneda T).map (fEtHomEquiv _ _ (fEtSnd V W)))
  have : IsIso φ := by
    refine isIso_of_forall_bijective φ fun U ↦ ⟨fun a b hab ↦ ?_, fun ⟨a, b⟩ ↦ ?_⟩
    · have h₁ : a ≫ fEtHomEquiv _ _ (fEtFst V W) = b ≫ fEtHomEquiv _ _ (fEtFst V W) :=
        congrArg _root_.Prod.fst hab
      have h₂ : a ≫ fEtHomEquiv _ _ (fEtSnd V W) = b ≫ fEtHomEquiv _ _ (fEtSnd V W) :=
        congrArg _root_.Prod.snd hab
      exact MorphismProperty.Over.Hom.ext (pullback.hom_ext congr(($h₁).left) congr(($h₂).left))
    · have ha : a.left ≫ V.hom = U.unop.hom := MorphismProperty.Over.w a
      have hb : b.left ≫ W.hom = U.unop.hom := MorphismProperty.Over.w b
      let c : U.unop ⟶ fEtToEtale (fEtProd V W) := MorphismProperty.Over.homMk
        (pullback.lift a.left b.left (ha.trans hb.symm)) (by
          change pullback.lift a.left b.left _ ≫ pullback.fst V.hom W.hom ≫ V.hom = _
          rw [pullback.lift_fst_assoc, ha])
      refine ⟨c, _root_.Prod.ext ?_ ?_⟩
      · exact MorphismProperty.Over.Hom.ext (pullback.lift_fst _ _ _)
      · exact MorphismProperty.Over.Hom.ext (pullback.lift_snd _ _ _)
  exact ⟨asIso φ⟩

/-- The final sheaf is represented by the identity covering. -/
lemma nonempty_etaleYoneda_idCovering_iso :
    Nonempty ((etaleYoneda T).obj (fEtToEtale (idCovering T)) ≅ 𝟙_ _) := by
  have : IsIso (toUnit ((etaleYoneda T).obj (fEtToEtale (idCovering T)))) := by
    refine isIso_of_forall_bijective _ fun U ↦ ⟨fun a b _ ↦ ?_, fun b ↦ ?_⟩
    · refine MorphismProperty.Over.Hom.ext ?_
      have ha : a.left ≫ 𝟙 T = U.unop.hom := MorphismProperty.Over.w a
      have hb : b.left ≫ 𝟙 T = U.unop.hom := MorphismProperty.Over.w b
      exact ((Category.comp_id a.left).symm.trans ha).trans ((Category.comp_id b.left).symm.trans hb).symm
    · exact ⟨MorphismProperty.Over.homMk U.unop.hom (Category.comp_id _), rfl⟩
  exact ⟨asIso (toUnit _)⟩

/-- The sheaf represented by a nonempty étale covering of a connected scheme is locally nonempty. -/
lemma epi_toUnit_etaleYoneda [ConnectedSpace T] (V : FEt T) (hV : Nonempty V.left) :
    Epi (toUnit ((etaleYoneda T).obj (fEtToEtale V))) := by
  have : Etale V.hom := V.prop.2
  have : IsFinite V.hom := V.prop.1
  have hsurj : Function.Surjective V.hom := by
    have hc : IsClopen (Set.range V.hom) :=
      ⟨V.hom.isClosedMap.isClosed_range, V.hom.isOpenMap.isOpen_range⟩
    obtain ⟨v⟩ := hV
    have hT : PreconnectedSpace T := inferInstance
    exact Set.range_eq_univ.mp ((isClopen_iff (α := T) |>.mp hc).resolve_left
      (Set.nonempty_iff_ne_empty.mp ⟨V.hom v, v, rfl⟩))
  rw [← Sheaf.isLocallySurjective_iff_epi]
  refine ⟨fun {U} s ↦ (Scheme.mem_smallEtaleTopology_iff _ _).2 fun x ↦ ?_⟩
  have hU : Etale U.hom := U.prop
  obtain ⟨v, hv⟩ := hsurj (U.hom x)
  obtain ⟨z, hz, -⟩ := Scheme.Pullback.exists_preimage_pullback (f := U.hom) (g := V.hom) x v hv.symm
  let W : T.Etale := Scheme.Etale.mk (pullback.fst U.hom V.hom ≫ U.hom)
  let a : W ⟶ U := MorphismProperty.Over.homMk (pullback.fst U.hom V.hom) rfl
  let b : W ⟶ fEtToEtale V := MorphismProperty.Over.homMk (pullback.snd U.hom V.hom)
    pullback.condition.symm
  exact ⟨W, a, z, ⟨b, rfl⟩, hz⟩

end Represented


section Tame

variable {X X' S S' : Scheme.{u}} {Ω : Type u} [Field Ω] [IsSepClosed Ω] (g : X' ⟶ X)
  (ξ' : Spec (.of Ω) ⟶ X') {ι : Type} [Finite ι] {f : ι → Γ(X, ⊤)} {p : X ⟶ S} {p' : X' ⟶ S'}
  (hf : IsStrictNormalCrossings p f) (hf' : IsStrictNormalCrossings p' (pullbackFunctions g f))
  (hξ : (ξ' ≫ g).imagePoint ∈ ⋃ i, X.zeroLocus {f i})

/-- The sheaves on `Ū` represented by tamely ramified coverings. -/
abbrev IsTameSheaf {X S : Scheme.{u}} (ξ : Spec (.of Ω) ⟶ X) (f : ι → Γ(X, ⊤)) (p : X ⟶ S)
    (A : Sheaf (complementOpens ξ f : Scheme.{u}).smallEtaleTopology (Type u)) : Prop :=
  IsRepresentedBy (fun E ↦ IsTameOnComplement ξ p E) A

omit [IsSepClosed Ω] [Finite ι] in
/-- The sheaves represented by tamely ramified coverings are the sheaves which are locally constant with
finite values and tamely ramified. -/
lemma isTameSheaf_iff {X S : Scheme.{u}} (ξ : Spec (.of Ω) ⟶ X) (f : ι → Γ(X, ⊤)) (p : X ⟶ S)
    (A : Sheaf (complementOpens ξ f : Scheme.{u}).smallEtaleTopology (Type u)) :
    IsTameSheaf ξ f p A ↔ IsLocallyConstantConstructible A ∧
      IsTamelyRamifiedSheaf (ξ.fromSpecStrictLocalization ≫ p)
        (ξ.fromSpecStrictLocalization ⁻¹' ⋃ i, X.zeroLocus {f i}) (complementOpens ξ f) A := by
  rw [isLocallyConstantConstructible_and_isTamelyRamifiedSheaf_iff]
  constructor
  · rintro ⟨V, hV, ⟨e⟩⟩
    have : Etale V.hom := V.prop.2
    exact ⟨fEtToEtale V, V.prop.1, hV, ⟨e⟩⟩
  · rintro ⟨V, hfin, hV, ⟨e⟩⟩
    have hVet : Etale V.hom := V.prop
    let V₁ : FEt (complementOpens ξ f : Scheme.{u}) := MorphismProperty.Over.mk ⊤ V.hom ⟨hfin, hVet⟩
    have hV₁ : fEtToEtale V₁ ≅ V := MorphismProperty.Over.isoMk (Iso.refl _) (by simp; rfl)
    refine ⟨V₁, ?_, ⟨(etaleYoneda _).mapIso hV₁ ≪≫ e⟩⟩
    exact (isTamelyRamifiedSheaf_iff_isTamelyRamifiedCovering ((etaleYoneda _).mapIso hV₁)).mp hV

/-- Products of tame sheaves are tame. -/
lemma IsTameSheaf.prod {X S : Scheme.{u}} {ξ : Spec (.of Ω) ⟶ X} {f : ι → Γ(X, ⊤)} {p : X ⟶ S}
    (hf : IsStrictNormalCrossings p f) (hξ : ξ.imagePoint ∈ ⋃ i, X.zeroLocus {f i})
    {A B : Sheaf (complementOpens ξ f : Scheme.{u}).smallEtaleTopology (Type u)}
    (hA : IsTameSheaf ξ f p A) (hB : IsTameSheaf ξ f p B) : IsTameSheaf ξ f p (A ⊗ B) := by
  obtain ⟨V, hV, ⟨eV⟩⟩ := hA
  obtain ⟨W, hW, ⟨eW⟩⟩ := hB
  obtain ⟨e⟩ := nonempty_etaleYoneda_fEtProd_iso V W
  refine ⟨fEtProd V W, ?_, ⟨e ≪≫ (eV ⊗ᵢ eW)⟩⟩
  have hc := connectedSpace_complementOpens ξ hf hξ
  obtain ⟨z⟩ : Nonempty (complementOpens ξ f : Scheme.{u}) := inferInstance
  let η := geometricPointAt _ z
  beta_reduce at hV hW ⊢
  rw [isTamelyRamifiedCovering_iff_tameKernel ξ η hf hξ] at hV hW ⊢
  intro σ hσ x
  refine FEt.fiber_ext_point _ (pullback.hom_ext ?_ ?_)
  · have h₁ : (FEt.fiber _ η).map (fEtFst V W) (σ • x) = (FEt.fiber _ η).map (fEtFst V W) x := by
      rw [← PreGaloisCategory.mulAction_naturality, hV σ hσ]
    have h₂ := congrArg (FEt.fiberPoint _) h₁
    rw [FEt.fiberPoint_map, FEt.fiberPoint_map] at h₂
    exact h₂
  · have h₁ : (FEt.fiber _ η).map (fEtSnd V W) (σ • x) = (FEt.fiber _ η).map (fEtSnd V W) x := by
      rw [← PreGaloisCategory.mulAction_naturality, hW σ hσ]
    have h₂ := congrArg (FEt.fiberPoint _) h₁
    rw [FEt.fiberPoint_map, FEt.fiberPoint_map] at h₂
    exact h₂

/-- The final sheaf is tame. -/
lemma isTameSheaf_unit {X S : Scheme.{u}} {ξ : Spec (.of Ω) ⟶ X} {f : ι → Γ(X, ⊤)} {p : X ⟶ S}
    (hf : IsStrictNormalCrossings p f) (hξ : ξ.imagePoint ∈ ⋃ i, X.zeroLocus {f i}) :
    IsTameSheaf ξ f p (𝟙_ _) := by
  refine ⟨idCovering _, ?_, nonempty_etaleYoneda_idCovering_iso⟩
  have hc := connectedSpace_complementOpens ξ hf hξ
  obtain ⟨z⟩ : Nonempty (complementOpens ξ f : Scheme.{u}) := inferInstance
  beta_reduce
  rw [isTamelyRamifiedCovering_iff_tameKernel ξ (geometricPointAt _ z) hf hξ]
  intro σ _ x
  rw [eq_idPoint _ x, eq_idPoint _ (σ • _)]

include hf hf' hξ in
/-- The inverse image on `Ū'` is bijective on the morphisms between tame sheaves of `Ū`. -/
lemma bijective_etalePullback_map_of_isTameSheaf
    (A B : Sheaf (complementOpens (ξ' ≫ g) f : Scheme.{u}).smallEtaleTopology (Type u))
    (hA : IsTameSheaf (ξ' ≫ g) f p A) (hB : IsTameSheaf (ξ' ≫ g) f p B) :
    Function.Bijective ((etalePullback (complementMap g ξ' f)).map : (A ⟶ B) → _) := by
  obtain ⟨V, hV, ⟨eV⟩⟩ := hA
  obtain ⟨W, hW, ⟨eW⟩⟩ := hB
  refine Scheme.bijective_etalePullback_map _ eV eW ?_
  have h₁ : Function.Bijective ((FEt.pullback (complementMap g ξ' f)).map : (V ⟶ W) → _) := by
    rw [Function.bijective_iff_existsUnique]
    exact fun φ ↦ existsUnique_map_eq_of_isTamelyRamifiedCovering g ξ' hf hf' hξ hV hW φ
  let β := fEtHomEquiv ((FEt.pullback (complementMap g ξ' f)).obj V)
    ((FEt.pullback (complementMap g ξ' f)).obj W)
  have h₂ : ((Scheme.Etale.pullback (complementMap g ξ' f)).map : (fEtToEtale V ⟶ fEtToEtale W) → _) ∘
      fEtHomEquiv V W = β ∘ (FEt.pullback (complementMap g ξ' f)).map := rfl
  have h₃ : Function.Bijective (((Scheme.Etale.pullback (complementMap g ξ' f)).map :
      (fEtToEtale V ⟶ fEtToEtale W) → _) ∘ fEtHomEquiv V W) := h₂ ▸ β.bijective.comp h₁
  exact (Function.Bijective.of_comp_iff _ (fEtHomEquiv V W).bijective).mp h₃

variable {G : (complementOpens (ξ' ≫ g) f : Scheme.{u}).Etaleᵒᵖ ⥤ GrpCat.{u}}
  (hG : Presieve.IsSheaf (complementOpens (ξ' ≫ g) f : Scheme.{u}).smallEtaleTopology
    (G ⋙ forget GrpCat))

omit [IsSepClosed Ω] [Finite ι] in
/-- A tame torsor under a locally constant sheaf of finite groups is represented by a tame covering. -/
lemma isTameSheaf_torsor {X S : Scheme.{u}} {ξ : Spec (.of Ω) ⟶ X} {f : ι → Γ(X, ⊤)} {p : X ⟶ S}
    {G : (complementOpens ξ f : Scheme.{u}).Etaleᵒᵖ ⥤ GrpCat.{u}}
    (hG : Presieve.IsSheaf (complementOpens ξ f : Scheme.{u}).smallEtaleTopology (G ⋙ forget GrpCat))
    (hfin : IsLocallyConstantConstructible (groupSheaf hG))
    (P : Torsor (complementOpens ξ f : Scheme.{u}).smallEtaleTopology G)
    (hP : IsTamelyRamifiedSheaf (ξ.fromSpecStrictLocalization ≫ p)
      (ξ.fromSpecStrictLocalization ⁻¹' ⋃ i, X.zeroLocus {f i}) (complementOpens ξ f) P.toSheaf) :
    IsTameSheaf ξ f p P.toSheaf :=
  (isTameSheaf_iff ξ f p _).mpr ⟨Scheme.isLocallyConstantFiniteSheaf_torsor hG hfin P, hP⟩

include hf hf' hξ in
/-- XIII 2.4 1) for a sheaf of groups satisfying b), on strict localizations (the map `Ψ̄` of XIII 2.4.3): let
`F` be a sheaf of groups on `Ū`, locally constant with finite values and tamely ramified. Then
`H¹_tame(Ū, F) → H¹_tame(Ū', F')` is bijective.

Here `g : X' ⟶ X` is any morphism such that the inverse image of the divisor has strictly normal crossings
relative to some `S'`, for example the projection of `X' = X ×_S S'`. SGA states 2.4 1) as an isomorphism of
sheaves on `X'`, and uses that the stalks of `R¹_tame i_* F` are the sets `H¹_tame(Ū, F)` (XIII 2.1.2); this
computation of stalks is not formalized. The point `x̄` is assumed to lie on the divisor. -/
theorem bijOn_h1Tame (hfin : IsLocallyConstantConstructible (groupSheaf hG))
    (htame : IsTamelyRamifiedSheaf ((ξ' ≫ g).fromSpecStrictLocalization ≫ p)
      ((ξ' ≫ g).fromSpecStrictLocalization ⁻¹' ⋃ i, X.zeroLocus {f i}) (complementOpens (ξ' ≫ g) f)
      (groupSheaf hG)) :
    Set.BijOn (Scheme.H1.etalePullback (complementMap g ξ' f) hG)
      (H1Tame ((ξ' ≫ g).fromSpecStrictLocalization ≫ p)
        ((ξ' ≫ g).fromSpecStrictLocalization ⁻¹' ⋃ i, X.zeroLocus {f i}) (complementOpens (ξ' ≫ g) f) G)
      (H1Tame (ξ'.fromSpecStrictLocalization ≫ p')
        (ξ'.fromSpecStrictLocalization ⁻¹' ⋃ i, X'.zeroLocus {pullbackFunctions g f i})
        (complementOpens ξ' (pullbackFunctions g f))
        (Scheme.etalePullbackGroup (complementMap g ξ' f) hG)) := by
  have hξ' := mem_iUnion_zeroLocus_pullbackFunctions g ξ' f hξ
  have hc' := connectedSpace_complementOpens ξ' hf' hξ'
  have hc := connectedSpace_complementOpens (ξ' ≫ g) hf hξ
  let q := complementMap g ξ' f
  have hbij := bijective_etalePullback_map_of_isTameSheaf g ξ' hf hf' hξ
  have hprod : ∀ A B : Sheaf (complementOpens (ξ' ≫ g) f : Scheme.{u}).smallEtaleTopology (Type u),
      IsTameSheaf (ξ' ≫ g) f p A → IsTameSheaf (ξ' ≫ g) f p B → IsTameSheaf (ξ' ≫ g) f p (A ⊗ B) :=
    fun _ _ hA hB ↦ IsTameSheaf.prod hf hξ hA hB
  have hunit := isTameSheaf_unit (p := p) hf hξ
  have hGt : IsTameSheaf (ξ' ≫ g) f p (groupSheaf hG) :=
    (isTameSheaf_iff (ξ' ≫ g) f p _).mpr ⟨hfin, htame⟩
  have hfin' : IsLocallyConstantConstructible
      (groupSheaf (Scheme.isSheaf_etalePullbackGroup q hG)) :=
    Scheme.IsLocallyConstantFiniteSheaf.etalePullback hfin q
  refine ⟨?_, ?_, ?_⟩
  · -- the inverse image of a tame torsor is tame
    rintro _ ⟨P, rfl, hP⟩
    obtain ⟨V, hV, ⟨e⟩⟩ := isTameSheaf_torsor hG hfin P hP
    refine ⟨Scheme.etalePullbackTorsor q hG P, rfl, ?_⟩
    have hV' := isTameOnComplement_pullback g ξ' hf hf' hξ V hV
    have e' : (etaleYoneda _).obj (fEtToEtale ((FEt.pullback q).obj V)) ≅
        (Scheme.etalePullbackTorsor q hG P).toSheaf :=
      (Scheme.etalePullbackYonedaIso q (fEtToEtale V)).symm ≪≫ (etalePullback q).mapIso e
    exact (isTamelyRamifiedSheaf_iff_isTamelyRamifiedCovering e').mpr hV'
  · -- injectivity
    rintro _ ⟨P, rfl, hP⟩ _ ⟨Q, rfl, hQ⟩ h
    obtain ⟨e⟩ := (Torsor.class_eq_class_iff _ _).mp h
    exact (Torsor.class_eq_class_iff _ _).mpr (Torsor.nonempty_iso_of_map_iso (etalePullback q) hG
      (IsTameSheaf (ξ' ≫ g) f p) hbij hprod hGt P Q (isTameSheaf_torsor hG hfin P hP)
      (isTameSheaf_torsor hG hfin Q hQ) e)
  · -- surjectivity
    rintro _ ⟨P', rfl, hP'⟩
    obtain ⟨V', hV', ⟨e'⟩⟩ := isTameSheaf_torsor (Scheme.isSheaf_etalePullbackGroup q hG) hfin' P' hP'
    obtain ⟨V, hV, ⟨i⟩⟩ := exists_iso_of_isTamelyRamifiedCovering g ξ' hf hf' hξ V' hV'
    -- `V` is not empty
    have hVne : Nonempty V.left := by
      obtain ⟨z⟩ : Nonempty (complementOpens ξ' (pullbackFunctions g f) : Scheme.{u}) := inferInstance
      obtain ⟨W, a, w, hW, -⟩ := (Scheme.mem_smallEtaleTopology_iff _ _).1
        (P'.nonemptySieve_mem (Scheme.Etale.top _)) z
      obtain ⟨b⟩ : Nonempty (W ⟶ fEtToEtale V') := hW.map (e'.inv.hom.app (op W))
      exact ⟨pullback.fst V.hom q (i.inv.left (b.left w))⟩
    let A := (etaleYoneda (complementOpens (ξ' ≫ g) f : Scheme.{u})).obj (fEtToEtale V)
    let j : (etalePullback q).obj A ≅ P'.toSheaf :=
      Scheme.etalePullbackYonedaIso q (fEtToEtale V) ≪≫
        (etaleYoneda _).mapIso (MorphismProperty.Over.isoMk
          ((MorphismProperty.Over.forget _ _ _ ⋙ Over.forget _).mapIso i)
          (MorphismProperty.Over.w i.hom) : (Scheme.Etale.pullback q).obj (fEtToEtale V) ≅
            fEtToEtale V') ≪≫ e'
    obtain ⟨P, hPA, ⟨k⟩⟩ := Torsor.exists_map_iso (etalePullback q) hG (IsTameSheaf (ξ' ≫ g) f p) hbij
      hprod hunit hGt P' A ⟨V, hV, ⟨Iso.refl _⟩⟩ j (epi_toUnit_etaleYoneda V hVne)
    refine ⟨P.class, ⟨P, rfl, ?_⟩, (Torsor.class_eq_class_iff _ _).mpr ⟨k⟩⟩
    have e₀ : A ≅ P.toSheaf := ObjectProperty.isoMk _ (eqToIso hPA.symm)
    exact (isTamelyRamifiedSheaf_iff_isTamelyRamifiedCovering e₀).mpr hV

end Tame

end SGA.SGA1.ExposeXIII
