/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.Etale.TorsorLocallyConstant
import SGA.SGA1.ExposeXIII.TameMaximalPoints
import SGA.SGA1.ExposeXIII.TamePrimeToPAlgebra

/-!
# SGA 1, Exposé XIII, 2.3 b): torsors under a group prime to the residue characteristics

Let `Y` be a closed part of `X`, `U = X - Y`, and `F` a sheaf of groups on `U`, tamely ramified along `Y`
relative to `S`. At a maximal point of a geometric fibre of `Y`, `F` is represented by an étale algebra
over the field of fractions of the local ring. If the ranks of these algebras are prime to the residue
characteristics, every torsor under `F` is tamely ramified (`isTamelyRamifiedSheaf_of_torsor`).
-/

universe u

open CategoryTheory Limits AlgebraicGeometry Opposite IsLocalRing
open AlgebraicGeometry.Scheme (etalePullback)

-- See the comment in `SGA.Foundations.Etale.Functoriality`.
set_option backward.isDefEq.respectTransparency false

namespace SGA.SGA1.ExposeXIII

section Field

/-! ### Torsors over a field -/

variable {K : Type u} [Field K]

/-- The morphism of étale `K`-schemes of a map of étale `K`-algebras. -/
noncomputable def etaleSpecHom {A B : Type u} [CommRing A] [Algebra K A] [Algebra.Etale K A] [CommRing B]
    [Algebra K B] [Algebra.Etale K B] (φ : A →ₐ[K] B) : etaleSpec K B ⟶ etaleSpec K A :=
  MorphismProperty.Over.homMk (Spec.map (CommRingCat.ofHom φ.toRingHom)) (by
    change Spec.map _ ≫ Spec.map _ = Spec.map _
    rw [← Spec.map_comp]
    exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext fun x ↦ φ.commutes x)))

lemma etaleSpecHom_comp {A B C : Type u} [CommRing A] [Algebra K A] [Algebra.Etale K A] [CommRing B]
    [Algebra K B] [Algebra.Etale K B] [CommRing C] [Algebra K C] [Algebra.Etale K C] (φ : A →ₐ[K] B)
    (ψ : B →ₐ[K] C) : etaleSpecHom (ψ.comp φ) = etaleSpecHom ψ ≫ etaleSpecHom φ := by
  refine MorphismProperty.Over.Hom.ext ?_
  exact (Spec.map_comp (CommRingCat.ofHom φ.toRingHom) (CommRingCat.ofHom ψ.toRingHom))

lemma bijective_etaleSpecHom (A B : Type u) [CommRing A] [Algebra K A] [Algebra.Etale K A] [CommRing B]
    [Algebra K B] [Algebra.Etale K B] :
    Function.Bijective (etaleSpecHom (K := K) (A := A) (B := B)) := by
  constructor
  · intro φ ψ h
    have h₁ : Spec.map (CommRingCat.ofHom φ.toRingHom) = Spec.map (CommRingCat.ofHom ψ.toRingHom) :=
      congr(($h).left)
    exact AlgHom.ext fun x ↦ congr($(Spec.map_injective h₁) x)
  · intro g
    obtain ⟨φ, hφ⟩ : ∃ φ : CommRingCat.of A ⟶ CommRingCat.of B, Spec.map φ = g.left :=
      ⟨Spec.preimage g.left, Spec.map_preimage _⟩
    have h₁ : CommRingCat.ofHom (algebraMap K A) ≫ φ = CommRingCat.ofHom (algebraMap K B) := by
      apply Spec.map_injective
      rw [Spec.map_comp, hφ]
      exact MorphismProperty.Over.w g
    let ψ : A →ₐ[K] B := { φ.hom with commutes' := fun x ↦ congr($h₁ x) }
    exact ⟨ψ, MorphismProperty.Over.Hom.ext hφ⟩

variable {R : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [Algebra R K]
  [IsFractionRing R K]

/-- XIII 2.3 b) over a field: let `R` be a discrete valuation ring with fraction field `K`, `G` a sheaf of
groups on `Spec K` represented by a tamely ramified algebra of rank prime to the residue characteristic.
A `G`-torsor represented by an étale algebra is tamely ramified. -/
theorem isTameAlgebra_of_torsor {G : (Spec (.of K)).Etaleᵒᵖ ⥤ GrpCat.{u}}
    (P : Torsor (Spec (.of K)).smallEtaleTopology G) {L M : Type u} [CommRing L] [Algebra K L]
    [Algebra.Etale K L] [Algebra R L] [IsScalarTower R K L] [CommRing M] [Algebra K M]
    [Algebra.Etale K M] [Algebra R M] [IsScalarTower R K M]
    (i : G ⋙ forget GrpCat ≅ yoneda.obj (etaleSpec K L)) (j : P.obj ≅ yoneda.obj (etaleSpec K M))
    (hL : IsTameAlgebra R (K := K) L) (hp : ¬ ringChar (ResidueField R) ∣ Module.finrank K L) :
    IsTameAlgebra R (K := K) M := by
  obtain ⟨E, _, _, _, _, hcL, hcM, hM⟩ := exists_isGalois_splitting (K := K) L M
  let _ : Algebra R E := ((algebraMap K E).comp (algebraMap R K)).toAlgebra
  have : IsScalarTower R K E := .of_algebraMap_eq fun _ ↦ rfl
  have : Algebra.FormallyEtale K E := Algebra.FormallyEtale.of_isSeparable K E
  have : Algebra.FinitePresentation K E :=
    (Algebra.FinitePresentation.of_finiteType (R := K) (A := E)).mp inferInstance
  have : Algebra.Etale K E := { }
  by_cases hne : Nonempty (M →ₐ[K] E)
  swap
  · intro m hm
    obtain ⟨t, -⟩ := hM m hm
    exact (hne ⟨t⟩).elim
  let o : (Spec (.of K)).Etaleᵒᵖ := op (etaleSpec K E)
  let eL : (L →ₐ[K] E) ≃ G.obj o :=
    (Equiv.ofBijective _ (bijective_etaleSpecHom L E)).trans (i.symm.app o).toEquiv
  let eM : (M →ₐ[K] E) ≃ P.obj.obj o :=
    (Equiv.ofBijective _ (bijective_etaleSpecHom M E)).trans (j.symm.app o).toEquiv
  let act (t : L →ₐ[K] E) (x : M →ₐ[K] E) : M →ₐ[K] E := eM.symm (eL t • eM x)
  have heM (x : M →ₐ[K] E) (w : Gal(E/K)) :
      eM ((w : E →ₐ[K] E).comp x) = P.obj.map (etaleSpecHom (w : E →ₐ[K] E)).op (eM x) := by
    change j.inv.app o (etaleSpecHom _) = P.obj.map _ (j.inv.app o (etaleSpecHom x))
    rw [etaleSpecHom_comp]
    exact congr($(j.inv.naturality (etaleSpecHom (w : E →ₐ[K] E)).op) (etaleSpecHom x))
  have heL (t : L →ₐ[K] E) (w : Gal(E/K)) :
      eL ((w : E →ₐ[K] E).comp t) = G.map (etaleSpecHom (w : E →ₐ[K] E)).op (eL t) := by
    change i.inv.app o (etaleSpecHom _) = G.map _ (i.inv.app o (etaleSpecHom t))
    rw [etaleSpecHom_comp]
    exact congr($(i.inv.naturality (etaleSpecHom (w : E →ₐ[K] E)).op) (etaleSpecHom t))
  have htr (x y : M →ₐ[K] E) : ∃ t, act t x = y := by
    obtain ⟨g, hg, -⟩ := P.existsUnique_smul' (eM x) (eM y)
    exact ⟨eL.symm g, eM.symm_apply_eq.mpr (by rw [Equiv.apply_symm_apply, hg])⟩
  refine isTameAlgebra_of_transitive hL hM ?_ act (fun w t x ↦ ?_) htr
  · obtain ⟨x⟩ := hne
    have hbij : Function.Bijective fun t ↦ act t x := by
      refine ⟨fun t t' h ↦ eL.injective ?_, htr x⟩
      exact P.smul_left_injective (eM x) (eM.symm.injective h)
    rw [← Nat.card_congr (Equiv.ofBijective _ hbij), hcL]
    exact hp
  · apply eM.injective
    rw [heM, Equiv.apply_symm_apply, Equiv.apply_symm_apply, heM, heL, Torsor.map_smul']

end Field

section Torsor

variable {X S : Scheme.{u}} {p : X ⟶ S} {Y : Set X} {U : X.Opens}
  {G : (U : Scheme.{u}).Etaleᵒᵖ ⥤ GrpCat.{u}}
  (hG : Presieve.IsSheaf (U : Scheme.{u}).smallEtaleTopology (G ⋙ forget GrpCat))

/-- An étale covering of the spectrum of a field is the spectrum of an étale algebra. -/
lemma exists_etaleSpec_iso {K : Type u} [Field K] (V : (Spec (.of K)).Etale) [IsFinite V.hom] :
    ∃ (M : Type u) (_ : CommRing M) (_ : Algebra K M) (_ : Algebra.Etale K M),
      Nonempty (V ≅ etaleSpec K M) := by
  have hV : Etale V.hom := V.prop
  obtain ⟨M, _, _, _, g, hg⟩ := exists_etale_isPullback_fEt
    (MorphismProperty.Over.mk ⊤ V.hom ⟨‹_›, hV⟩ : ExposeV.FEt (Spec (.of K))) K (𝟙 _)
  have hiso : IsIso g := hg.isIso_fst_of_isIso
  refine ⟨M, inferInstance, inferInstance, inferInstance,
    ⟨(MorphismProperty.Over.isoMk (asIso g) ?_ : etaleSpec K M ≅ V).symm⟩⟩
  exact hg.w.trans (Category.comp_id _)

/-- XIII 2.3 b): let `F` be a sheaf of groups on `U`, tamely ramified along `Y` relative to `S`. Suppose
that, at each maximal point `y` of a geometric fibre `Y_s̄`, the algebra `L` representing `F` over the field
of fractions `K` of `𝒪_{X_s̄,y}` has rank prime to the characteristic of the residue field of `s̄`. Then
every torsor under `F` is tamely ramified along `Y` relative to `S`.

`Y` can be any subset of `X` here such that the local rings `𝒪_{X_s̄,y}` are discrete valuation rings
(`hdvr`), as they are for a divisor with normal crossings relative to `S`
(`normalCrossingsLocalRingStatement`). -/
theorem isTamelyRamifiedSheaf_of_torsor
    (hdvr : ∀ (Ω : Type u) [Field Ω] [IsAlgClosed Ω] (s : Spec (.of Ω) ⟶ S) (y : ↥(pullback p s)),
      IsMaximalPointOf ((pullback.fst p s) ⁻¹' Y) y →
        ∃ _ : IsDomain ((pullback p s).presheaf.stalk y),
          IsDiscreteValuationRing ((pullback p s).presheaf.stalk y))
    (hF : IsTamelyRamifiedSheaf p Y U (groupSheaf hG))
    (hrank : ∀ (Ω : Type u) [Field Ω] [IsAlgClosed Ω] (s : Spec (.of Ω) ⟶ S) (y : ↥(pullback p s)),
      IsMaximalPointOf ((pullback.fst p s) ⁻¹' Y) y →
      ∀ (K : Type u) [Field K] [Algebra ((pullback p s).presheaf.stalk y) K]
        [IsFractionRing ((pullback p s).presheaf.stalk y) K] (κ : Spec (.of K) ⟶ U),
        κ ≫ U.ι = Spec.map (CommRingCat.ofHom (algebraMap ((pullback p s).presheaf.stalk y) K)) ≫
          (pullback p s).fromSpecStalk y ≫ pullback.fst p s →
        ∀ (L : Type u) [CommRing L] [Algebra K L] [Algebra.Etale K L],
          Nonempty (((etalePullback κ).obj (groupSheaf hG)).obj ≅ yoneda.obj (etaleSpec K L)) →
            ¬ ringChar Ω ∣ Module.finrank K L)
    (P : Torsor (U : Scheme.{u}).smallEtaleTopology G) : IsTamelyRamifiedSheaf p Y U P.toSheaf := by
  intro Ω _ _ s y hy K _ _ _ κ hκ
  obtain ⟨_, _⟩ := hdvr Ω s y hy
  obtain ⟨L, _, _, _, _, _, hL, ⟨i⟩⟩ := hF Ω s y hy K κ hκ
  have hr := hrank Ω s y hy K κ hκ L ⟨i⟩
  -- the torsor on `Spec K`
  let P' := Scheme.etalePullbackTorsor κ hG P
  have : Module.Finite K L := Algebra.FormallyUnramified.finite_of_free K L
  have hfinL : IsFinite (etaleSpec K L).hom :=
    (IsFinite.SpecMap_iff _).mpr (RingHom.finite_algebraMap.mpr this)
  have hlc : Scheme.IsLocallyConstantFiniteSheaf
      (⟨Scheme.etalePullbackGroup κ hG ⋙ forget GrpCat, (isSheaf_iff_isSheaf_of_type _ _).2
        (Scheme.isSheaf_etalePullbackGroup κ hG)⟩ : Sheaf (Spec (.of K)).smallEtaleTopology (Type u)) :=
    (Scheme.isLocallyConstantFiniteSheaf_etaleYoneda (etaleSpec K L)).of_iso
      (ObjectProperty.isoMk _ i.symm)
  obtain ⟨V, hV, ⟨e⟩⟩ := exists_etaleYoneda_iso
    (Scheme.isLocallyConstantFiniteSheaf_torsor (Scheme.isSheaf_etalePullbackGroup κ hG) hlc P')
  obtain ⟨M, _, _, _, ⟨j⟩⟩ := exists_etaleSpec_iso V
  let _ : Algebra ((pullback p s).presheaf.stalk y) M :=
    ((algebraMap K M).comp (algebraMap ((pullback p s).presheaf.stalk y) K)).toAlgebra
  have hst : IsScalarTower ((pullback p s).presheaf.stalk y) K M := .of_algebraMap_eq fun _ ↦ rfl
  let j' : P'.obj ≅ yoneda.obj (etaleSpec K M) :=
    (sheafToPresheaf _ _).mapIso e.symm ≪≫ yoneda.mapIso j
  refine ⟨M, inferInstance, inferInstance, inferInstance, inferInstance, hst, ?_, ⟨j'⟩⟩
  refine isTameAlgebra_of_torsor P' i j' hL ?_
  -- the residue field of `y` has the characteristic of `Ω`
  have hchar : ringChar (ResidueField ((pullback p s).presheaf.stalk y)) = ringChar Ω := by
    let φ : CommRingCat.of Ω ⟶ (pullback p s).residueField y :=
      Spec.preimage ((pullback p s).fromSpecResidueField y ≫ pullback.snd p s)
    exact ringChar_eq_of_ringHom φ.hom
  rwa [hchar]

end Torsor

end SGA.SGA1.ExposeXIII
