/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeXIII.TameHomSheaf
import SGA.SGA1.ExposeXIII.TameInverseImage
import SGA.Foundations.Etale.ConstantGroup

/-!
# SGA 1, Exposé XIII, 2.1.4: change of group for tame torsors

* `IsTamelyRamifiedSheaf.of_jointlySurjective`: let `θ_c : A ⟶ B` be maps of sheaves which together are locally surjective. If `A` is
  tame and `B` is locally constant with finite values, then `B` is tame.
* `IsTamelyRamifiedSheaf.of_sectionMap`: let `P` be a torsor on `T`, `Q` a torsor on `U` under a finite constant group, and `P ⟶ Q` a map
  over `U ⟶ T`. If the inverse image of `P` is tame, then so is `Q`.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry Opposite IsLocalRing TopologicalSpace
open AlgebraicGeometry.Scheme (etalePullback etaleYoneda etaleUnitApp SectionMap ConstantGroup isInverseImageMap_unit
  exists_etale_lift_of_left_eq)

-- See the comment in `SGA.Foundations.Etale.Functoriality`.
set_option backward.isDefEq.respectTransparency false

namespace SGA.SGA1.ExposeXIII

open SGA.SGA1.ExposeV

section Family

variable {T T' : Scheme.{u}} {A B : Sheaf T.smallEtaleTopology (Type u)} {C : Type u}

/-- Each section of `B` is locally the image of a section of `A` by one of the maps `θ_c`. -/
def IsJointlySurjective (θ : C → (A ⟶ B)) : Prop :=
  ∀ (V : T.Etale) (x : B.obj.obj (op V)) (v : V.left), ∃ (V' : T.Etale) (a : V' ⟶ V) (c : C) (y : A.obj.obj (op V')),
    v ∈ Set.range a.left ∧ (θ c).hom.app _ y = B.obj.map a.op x

/-- The inverse image of a jointly surjective family is jointly surjective. -/
lemma IsJointlySurjective.etalePullback {θ : C → (A ⟶ B)} (h : IsJointlySurjective θ) (κ : T' ⟶ T) :
    IsJointlySurjective fun c ↦ (Scheme.etalePullback κ).map (θ c) := by
  intro V x v
  obtain ⟨V₁, a, W, k, b, ⟨v₁, rfl⟩, hb⟩ := (isInverseImageMap_unit κ B).exists_local V x v
  obtain ⟨W₂, d, c, y, ⟨w, hw⟩, hy⟩ := h W b (pullback.fst W.hom κ (k.left v₁))
  obtain ⟨V₂, e, l, ⟨v₂, rfl⟩, hl⟩ := exists_etale_lift_of_left_eq k d v₁ w hw
  refine ⟨V₂, e ≫ a, c, ((Scheme.etalePullback κ).obj A).obj.map l.op (etaleUnitApp κ A W₂ y),
    ⟨v₂, Scheme.Hom.comp_apply e.left a.left v₂⟩, ?_⟩
  have h₁ : ((Scheme.etalePullback κ).map (θ c)).hom.app _ (etaleUnitApp κ A W₂ y) = etaleUnitApp κ B W₂ ((θ c).hom.app _ y) :=
    (Sheaf.hom_app_congr _ ((Scheme.etaleAdjunction κ).unit.naturality (θ c)) (op W₂) y).symm
  rw [NatTrans.naturality_apply, h₁, hy, ← (isInverseImageMap_unit κ B).naturality, op_comp, Functor.map_comp_apply, hb,
    ← Functor.map_comp_apply, ← Functor.map_comp_apply, ← op_comp, ← op_comp, hl]

end Family

/-- An étale algebra is tame if each of its points is the image of a point of a tame algebra. -/
lemma isTameAlgebra_of_forall_exists (R : Type u) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] {K : Type u} [Field K] [Algebra R K] {L M : Type u}
    [CommRing L] [Algebra K L] [Algebra.Etale K L] [Algebra R L] [IsScalarTower R K L] [CommRing M] [Algebra K M] [Algebra.Etale K M]
    [Algebra R M] [IsScalarTower R K M] [IsFractionRing R K] (hL : IsTameAlgebra R (K := K) L)
    (h : ∀ m : PrimeSpectrum M, ∃ (ψ : M →ₐ[K] L) (l : PrimeSpectrum L), m.asIdeal = l.asIdeal.comap ψ) :
    IsTameAlgebra R (K := K) M := by
  intro m hm
  obtain ⟨ψ, l, hl⟩ := h ⟨m, hm.isPrime⟩
  have hfL : Module.Finite K L := Algebra.FormallyUnramified.finite_of_free K L
  have hfM : Module.Finite K M := Algebra.FormallyUnramified.finite_of_free K M
  have hart : IsArtinianRing L := IsArtinianRing.of_finite K L
  have hlm : l.asIdeal.IsMaximal := inferInstance
  let := Ideal.Quotient.field m
  let := Ideal.Quotient.field l.asIdeal
  exact IsTameExtension.of_algHom R (Ideal.quotientMapₐ l.asIdeal ψ hl.le) (hL l.asIdeal hlm)

/-- On the spectrum of a field: if maps `θ_c : A ⟶ B` are jointly surjective, `A` is represented by a tame algebra, and `B` is locally
constant with finite values, then `B` is represented by a tame algebra. -/
theorem exists_isTameAlgebra_of_jointlySurjective (R : Type u) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] {K : Type u} [Field K]
    [Algebra R K] [IsFractionRing R K] {A B : Sheaf (Spec (.of K)).smallEtaleTopology (Type u)} {C : Type u} {θ : C → (A ⟶ B)}
    (hθ : IsJointlySurjective θ) {L : Type u} [CommRing L] [Algebra K L] [Algebra.Etale K L] [Algebra R L] [IsScalarTower R K L]
    (hL : IsTameAlgebra R (K := K) L) (i : A.obj ≅ yoneda.obj (etaleSpec K L)) (hB : Scheme.IsLocallyConstantFiniteSheaf B) :
    ∃ (M : Type u) (_ : CommRing M) (_ : Algebra K M) (_ : Algebra.Etale K M) (_ : Algebra R M) (_ : IsScalarTower R K M),
      IsTameAlgebra R (K := K) M ∧ Nonempty (B.obj ≅ yoneda.obj (etaleSpec K M)) := by
  obtain ⟨W, ⟨eW⟩⟩ := exists_fEt_iso_of_isLocallyConstantFiniteSheaf hB
  obtain ⟨M, _, _, _, b, hb⟩ := exists_etale_isPullback_fEt W K (𝟙 _)
  obtain ⟨j₀⟩ := (nonempty_iso_yoneda_etaleSpec_iff (fEtToEtale W) K M (𝟙 _)).2 ⟨b, hb⟩
  let j : B.obj ≅ yoneda.obj (etaleSpec K M) :=
    (sheafToPresheaf _ _).mapIso (eW.symm ≪≫ (etalePullbackIdIso _).symm) ≪≫ j₀
  let _ : Algebra R M := ((algebraMap K M).comp (algebraMap R K)).toAlgebra
  have hst : IsScalarTower R K M := .of_algebraMap_eq fun _ ↦ rfl
  refine ⟨M, inferInstance, inferInstance, inferInstance, inferInstance, hst, ?_, ⟨j⟩⟩
  refine isTameAlgebra_of_forall_exists _ hL fun m ↦ ?_
  -- the point `m` comes from `Spec L`
  let x : B.obj.obj (op (etaleSpec K M)) := j.inv.app _ (𝟙 (etaleSpec K M))
  obtain ⟨V', a, c, z, ⟨v, hv⟩, hz⟩ := hθ (etaleSpec K M) x m
  let τ : etaleSpec K L ⟶ etaleSpec K M := yoneda.preimage (i.inv ≫ (θ c).hom ≫ j.hom)
  let f : V' ⟶ etaleSpec K L := i.hom.app _ z
  have hf : f ≫ τ = a := by
    have h₁ : yoneda.map τ = i.inv ≫ (θ c).hom ≫ j.hom := yoneda.map_preimage _
    have h₂ : f ≫ τ = (yoneda.map τ).app (op V') f := rfl
    have h₃ : i.inv.app (op V') f = z := congr($(congr_app i.hom_inv_id (op V')) z)
    rw [h₂, h₁]
    change j.hom.app _ ((θ c).hom.app _ (i.inv.app _ f)) = a
    rw [h₃, hz, NatTrans.naturality_apply]
    have h₄ : j.hom.app _ x = 𝟙 (etaleSpec K M) := congr($(congr_app j.inv_hom_id (op (etaleSpec K M))) (𝟙 (etaleSpec K M)))
    rw [h₄]
    exact Category.comp_id a
  have hτw : τ.left ≫ Spec.map (CommRingCat.ofHom (algebraMap K M)) = Spec.map (CommRingCat.ofHom (algebraMap K L)) :=
    MorphismProperty.Over.w τ
  obtain ⟨ψ, hψ⟩ : ∃ ψ : CommRingCat.of M ⟶ CommRingCat.of L, Spec.map ψ = τ.left := ⟨Spec.preimage _, Spec.map_preimage _⟩
  have hψ' : CommRingCat.ofHom (algebraMap K M) ≫ ψ = CommRingCat.ofHom (algebraMap K L) := by
    apply Spec.map_injective
    rw [Spec.map_comp, hψ, hτw]
  let l : PrimeSpectrum L := f.left v
  refine ⟨{ ψ.hom with commutes' := fun x ↦ congr($hψ' x) }, l, ?_⟩
  have h₁ : Spec.map ψ l = m := by
    rw [hψ]
    refine (Scheme.Hom.comp_apply f.left τ.left v).symm.trans ?_
    have h₂ : f.left ≫ τ.left = a.left := congrArg (fun r : V' ⟶ etaleSpec K M ↦ r.left) hf
    rw [h₂]
    exact hv
  exact (congrArg PrimeSpectrum.asIdeal h₁).symm

section Tame

variable {X S : Scheme.{u}} {p : X ⟶ S} {Y : Set X} {U : X.Opens}

/-- If maps `θ_c : A ⟶ B` are jointly surjective, `A` is tame and `B` is locally constant with finite values, then `B` is tame. -/
theorem IsTamelyRamifiedSheaf.of_jointlySurjective
    (hdvr : ∀ (Ω : Type u) [Field Ω] [IsAlgClosed Ω] (s : Spec (.of Ω) ⟶ S) (y : ↥(pullback p s)),
      IsMaximalPointOf ((pullback.fst p s) ⁻¹' Y) y →
        ∃ _ : IsDomain ((pullback p s).presheaf.stalk y), IsDiscreteValuationRing ((pullback p s).presheaf.stalk y))
    {A B : Sheaf (U : Scheme.{u}).smallEtaleTopology (Type u)} {C : Type u} {θ : C → (A ⟶ B)} (hθ : IsJointlySurjective θ)
    (hA : IsTamelyRamifiedSheaf p Y U A) (hB : Scheme.IsLocallyConstantFiniteSheaf B) : IsTamelyRamifiedSheaf p Y U B := by
  intro Ω _ _ s y hy K _ _ _ κ hκ
  obtain ⟨_, _⟩ := hdvr Ω s y hy
  obtain ⟨L, _, _, _, _, _, hL, ⟨i⟩⟩ := hA Ω s y hy K κ hκ
  exact exists_isTameAlgebra_of_jointlySurjective _ (hθ.etalePullback κ) hL i (hB.etalePullback κ)

/-- XIII 2.1.4, change of group: let `P` be a torsor on `T` under any sheaf of groups and `Q` a torsor on `U` under a constant sheaf of
finite groups. Suppose that there is a map `P ⟶ Q` over a morphism `m : U ⟶ T`. If the inverse image of `P` is tamely ramified, then `Q`
is. SGA says that the torsor deduced from a tame torsor by a map of groups is tame. -/
theorem IsTamelyRamifiedSheaf.of_sectionMap
    (hdvr : ∀ (Ω : Type u) [Field Ω] [IsAlgClosed Ω] (s : Spec (.of Ω) ⟶ S) (y : ↥(pullback p s)),
      IsMaximalPointOf ((pullback.fst p s) ⁻¹' Y) y →
        ∃ _ : IsDomain ((pullback p s).presheaf.stalk y), IsDiscreteValuationRing ((pullback p s).presheaf.stalk y))
    {T : Scheme.{u}} {m : (U : Scheme.{u}) ⟶ T} {F : T.Etaleᵒᵖ ⥤ GrpCat.{u}} {G : (U : Scheme.{u}).Etaleᵒᵖ ⥤ GrpCat.{u}}
    (hG : Presieve.IsSheaf (U : Scheme.{u}).smallEtaleTopology (G ⋙ forget GrpCat)) {C : Type u} [Group C] [Finite C]
    (γ : ConstantGroup G C) {P : Torsor T.smallEtaleTopology F} {Q : Torsor (U : Scheme.{u}).smallEtaleTopology G}
    (Θ : SectionMap m P.obj Q.obj) (hP : IsTamelyRamifiedSheaf p Y U ((etalePullback m).obj P.toSheaf)) :
    IsTamelyRamifiedSheaf p Y U Q.toSheaf := by
  let θ₀ (c : C) : P.toSheaf ⟶ (Scheme.etalePushforward m).obj Q.toSheaf := ObjectProperty.homMk
    { app W := ↾fun x ↦ γ.γ ((Scheme.Etale.pullback m).obj W.unop) c • Θ.family W.unop x
      naturality W W' f := ConcreteCategory.hom_ext _ _ fun x ↦ by
        change γ.γ ((Scheme.Etale.pullback m).obj W'.unop) c • Θ.family W'.unop (P.obj.map f x) =
          Q.obj.map ((Scheme.Etale.pullback m).map f.unop).op (γ.γ ((Scheme.Etale.pullback m).obj W.unop) c • Θ.family W.unop x)
        rw [Q.map_smul', γ.map_γ, Θ.family_naturality]
        rfl }
  let θ (c : C) : (etalePullback m).obj P.toSheaf ⟶ Q.toSheaf := ((Scheme.etaleAdjunction m).homEquiv _ _).symm (θ₀ c)
  have hθ (c : C) (W : T.Etale) (x : P.obj.obj (op W)) :
      (θ c).hom.app _ (etaleUnitApp m P.toSheaf W x) = γ.γ ((Scheme.Etale.pullback m).obj W) c • Θ.family W x := by
    have h := ((Scheme.etaleAdjunction m).homEquiv P.toSheaf Q.toSheaf).apply_symm_apply (θ₀ c)
    rw [Adjunction.homEquiv_unit] at h
    exact Sheaf.hom_app_congr _ h (op W) x
  refine IsTamelyRamifiedSheaf.of_jointlySurjective hdvr (θ := θ) (fun V x v ↦ ?_) hP
    (Scheme.isLocallyConstantFiniteSheaf_torsor hG (γ.isLocallyConstantFiniteSheaf hG) Q)
  -- a section of `P` near the image of `v`
  let W₀ := Scheme.Etale.top T
  obtain ⟨W, b, w, ⟨y⟩, hw⟩ := (Scheme.mem_smallEtaleTopology_iff _ _).1 (P.nonemptySieve_mem W₀) (m (V.hom v))
  have hVe : Etale V.hom := V.prop
  let k₀ : V ⟶ (Scheme.Etale.pullback m).obj W₀ :=
    MorphismProperty.Over.homMk (pullback.lift (V.hom ≫ m) V.hom (Category.comp_id _)) (pullback.lift_snd _ _ _)
  obtain ⟨V₁, a, l, ⟨v₁, rfl⟩, hl⟩ := exists_etale_lift_of_left_eq k₀ b v w (by
    have h₁ : k₀.left ≫ pullback.fst W₀.hom m = V.hom ≫ m := pullback.lift_fst _ _ _
    refine hw.trans (((Scheme.Hom.comp_apply _ _ _).symm.trans ?_).trans (Scheme.Hom.comp_apply _ _ _))
    exact congr($h₁.symm v))
  let z : Q.obj.obj (op V₁) := Q.obj.map l.op (Θ.family W y)
  obtain ⟨V₂, a₂, c, ⟨v₂, rfl⟩, hc⟩ := γ.exists_local V₁ (Q.diff z (Q.obj.map a.op x)) v₁
  refine ⟨V₂, a₂ ≫ a, c, ((etalePullback m).obj P.toSheaf).obj.map (a₂ ≫ l).op (etaleUnitApp m P.toSheaf W y),
    ⟨v₂, Scheme.Hom.comp_apply a₂.left a.left v₂⟩, ?_⟩
  rw [NatTrans.naturality_apply, hθ]
  change Q.obj.map (a₂ ≫ l).op (γ.γ ((Scheme.Etale.pullback m).obj W) c • Θ.family W y) = Q.obj.map (a₂ ≫ a).op x
  rw [Q.map_smul', γ.map_γ, ← hc, op_comp, op_comp, Functor.map_comp_apply, Functor.map_comp_apply]
  change G.map a₂.op (Q.diff z (Q.obj.map a.op x)) • Q.obj.map a₂.op z = _
  rw [← Q.map_smul', Q.diff_smul]

end Tame

end SGA.SGA1.ExposeXIII
