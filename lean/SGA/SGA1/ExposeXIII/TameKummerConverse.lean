/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeXIII.TorsorSpreadPoint
import SGA.SGA1.ExposeXIII.TameTorsorMap
import StacksFrontier.RingTheory.WeaklyEtale.ResidueField

/-!
# SGA 1, Exposé XIII, 5.7: a torsor with a section over a tame covering is tame

Let `U = X - Y` be open in `X`, `G` a sheaf of groups with finite stalks on the base, and `F` its inverse image on `U`.

* `isTamelyRamifiedSheaf_of_nonempty`: if a torsor under `F` has a section over a tame étale covering `N` of `U`, then it is tame.

SGA says that this is clear. The group is constant on the field of fractions at a maximal point of `Y` in a geometric fibre. So the
torsor is there a quotient of a sum of copies of `N`.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry Opposite IsLocalRing TopologicalSpace
open AlgebraicGeometry.Scheme (etalePullback etaleYoneda etaleUnitApp SectionMap isInverseImageMap_unit exists_etale_lift_of_left_eq
  IsLocallyConstantFiniteSheaf)

-- See the comment in `SGA.Foundations.Etale.Functoriality`.
set_option backward.isDefEq.respectTransparency false

namespace SGA.SGA1.ExposeXIII

open SGA.SGA1.ExposeV

/-- Over a separably closed field, the sections of an inverse image come locally from global sections. -/
lemma exists_map_eq_app_top {T : Scheme.{u}} {Ω : Type u} [Field Ω] [IsSepClosed Ω] {c : T ⟶ Spec (.of Ω)}
    {G₁ : (Spec (.of Ω)).Etaleᵒᵖ ⥤ Type u} {G' : T.Etaleᵒᵖ ⥤ Type u} {Φ : SectionMap c G₁ G'} (H : Φ.IsInverseImage) (V : T.Etale)
    (x : G'.obj (op V)) (v : V.left) : ∃ (V' : T.Etale) (a : V' ⟶ V) (e : G₁.obj (op (Scheme.Etale.top (Spec (.of Ω))))),
      v ∈ Set.range a.left ∧ G'.map a.op x = Φ.app (W := Scheme.Etale.top (Spec (.of Ω))) (V := V') (V'.hom ≫ c) (Category.comp_id _) e := by
  obtain ⟨V₁, a, W, k, hk, x₁, ⟨v₁, rfl⟩, hx⟩ := H.exists_local V x v
  have hWe : Etale W.hom := W.prop
  have hVe : Etale V₁.hom := V₁.prop
  obtain ⟨σ, hσ, hσv⟩ := Scheme.exists_fac_of_etale_of_isSepClosed W.hom (𝟙 (Spec (.of Ω))) (k v₁)
    (Subsingleton.elim (α := ↥(Spec (.of Ω))) _ _)
  have hσe : Etale σ := by
    have h₁ : Etale (σ ≫ W.hom) := by rw [hσ]; infer_instance
    exact Etale.of_comp σ W.hom
  obtain ⟨z, hz, -⟩ := Scheme.Pullback.exists_preimage_pullback (f := k) (g := σ) v₁ default hσv.symm
  let V' : T.Etale := Scheme.Etale.mk (pullback.fst k σ ≫ V₁.hom)
  let b : V' ⟶ V₁ := MorphismProperty.Over.homMk (pullback.fst k σ) rfl
  let s : Scheme.Etale.top (Spec (.of Ω)) ⟶ W := MorphismProperty.Over.homMk σ hσ
  have h₂ : pullback.snd k σ = V'.hom ≫ c := by
    change _ = (pullback.fst k σ ≫ V₁.hom) ≫ c
    rw [Category.assoc, ← hk, pullback.condition_assoc, hσ, Category.comp_id]
  have hb : (pullback.fst k σ ≫ k) ≫ W.hom = V'.hom ≫ c := by
    rw [pullback.condition, Category.assoc, hσ, Category.comp_id, h₂]
  refine ⟨V', b ≫ a, G₁.map s.op x₁, ⟨z, (Scheme.Hom.comp_apply b.left a.left z).trans (congrArg _ hz)⟩, ?_⟩
  rw [op_comp, Functor.map_comp_apply, hx]
  refine (Φ.map_app k hk b _ hb rfl x₁).trans ?_
  refine (Φ.app_map (W := W) (W' := Scheme.Etale.top (Spec (.of Ω))) (V := V') (V'.hom ≫ c) (Category.comp_id _) s _ hb ?_ x₁).symm
  rw [← h₂]
  exact pullback.condition.symm

section WeaklyEtale

/-- A map from a weakly étale algebra over an algebraically closed field to a field has its values in the algebraically closed field. -/
lemma exists_factor_of_weaklyEtale {Ω B K : Type u} [Field Ω] [IsAlgClosed Ω] [CommRing B] [Algebra Ω B] [Field K]
    (h : Algebra.WeaklyEtale Ω B) (φ : B →+* K) : ∃ ψ : B →+* Ω, (φ.comp (algebraMap Ω B)).comp ψ = φ := by
  let q := RingHom.ker φ
  have hq : q.IsPrime := RingHom.ker_isPrime φ
  let p := q.comap (algebraMap Ω B)
  have hp : p.IsPrime := Ideal.comap_isPrime _ _
  have key := isSeparable_and_isAlgebraic_residueField_of_weaklyEtale Ω B h p q rfl
  let r := Ideal.ResidueField.map p q (algebraMap Ω B) rfl
  let _ : Algebra p.ResidueField q.ResidueField := r.toAlgebra
  have halg : Algebra.IsAlgebraic p.ResidueField q.ResidueField := key.2
  have hpm : p.IsMaximal := by
    have : p = ⊥ := by
      rcases Ideal.eq_bot_or_top p with h | h
      · exact h
      · exact (hp.ne_top h).elim
    rw [this]
    exact Ideal.bot_isMaximal
  have hsurj : Function.Surjective (algebraMap Ω p.ResidueField) := Ideal.algebraMap_residueField_surjective p
  have hr (x : Ω) : algebraMap p.ResidueField q.ResidueField (algebraMap Ω p.ResidueField x) = algebraMap B q.ResidueField (algebraMap Ω B x) :=
    Ideal.ResidueField.map_algebraMap p q (algebraMap Ω B) rfl x
  have hst : IsScalarTower Ω p.ResidueField q.ResidueField := .of_algebraMap_eq fun x ↦ by
    rw [hr, ← IsScalarTower.algebraMap_apply]
  have hint : Algebra.IsIntegral Ω q.ResidueField := ⟨fun z ↦ by
    have h₁ : IsIntegral p.ResidueField z := (halg.isAlgebraic z).isIntegral
    obtain ⟨P, hP, hPz⟩ := h₁
    obtain ⟨P', hP', -, hPm⟩ := Polynomial.lifts_and_degree_eq_and_monic (f := algebraMap Ω p.ResidueField) (p := P)
      ((Polynomial.mem_lifts _).2 (Polynomial.map_surjective _ hsurj P)) hP
    refine ⟨P', hPm, ?_⟩
    rw [IsScalarTower.algebraMap_eq Ω p.ResidueField q.ResidueField, ← Polynomial.eval₂_map, hP']
    exact hPz⟩
  have hb : Function.Bijective (algebraMap Ω q.ResidueField) := IsAlgClosed.algebraMap_bijective_of_isIntegral
  let e := RingEquiv.ofBijective _ hb
  let l : q.ResidueField →+* K := Ideal.ResidueField.lift q φ le_rfl fun x hx ↦ by
    have h₁ : φ x ≠ 0 := fun h ↦ hx (by simpa [q, RingHom.mem_ker] using h)
    exact h₁.isUnit
  have hl (b : B) : l (algebraMap B q.ResidueField b) = φ b := Ideal.ResidueField.lift_algebraMap _ _ _ _ b
  refine ⟨e.symm.toRingHom.comp (algebraMap B q.ResidueField), RingHom.ext fun b ↦ ?_⟩
  obtain ⟨x, hx⟩ := hb.2 (algebraMap B q.ResidueField b)
  have h₁ : e.symm (algebraMap B q.ResidueField b) = x := by
    rw [← hx]
    exact e.symm_apply_apply x
  change φ (algebraMap Ω B (e.symm (algebraMap B q.ResidueField b))) = φ b
  rw [h₁, ← hl, ← hl, ← hx, ← IsScalarTower.algebraMap_apply]

/-- Let `S' ⟶ S` be weakly étale. A point of `S'` with values in a field over an algebraically closed field `Ω` over `S` is a point with
values in `Ω`. -/
lemma exists_factor_point_of_weaklyEtale {S' S : Scheme.{u}} (w : S' ⟶ S) [WeaklyEtale w] {K Ω : Type u} [Field K] [Field Ω] [IsAlgClosed Ω]
    (x : Spec (.of K) ⟶ S') (c : Spec (.of K) ⟶ Spec (.of Ω)) (s : Spec (.of Ω) ⟶ S) (h : x ≫ w = c ≫ s) :
    ∃ s' : Spec (.of Ω) ⟶ S', x = c ≫ s' := by
  let P : Scheme.{u} := pullback w s
  let z : Spec (.of K) ⟶ P := pullback.lift x c h
  obtain ⟨U, hU, hzU⟩ : ∃ U : P.Opens, IsAffineOpen U ∧ z (closedPoint K) ∈ U := by
    obtain ⟨_, ⟨U, hU, rfl⟩, hzU, -⟩ := P.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ (z (closedPoint K))) isOpen_univ
    exact ⟨U, hU, hzU⟩
  have : IsAffine U := hU
  let z₀ : Spec (.of K) ⟶ U := IsOpenImmersion.lift U.ι z (by
    rintro _ ⟨y, rfl⟩
    rw [Scheme.Opens.range_ι, Subsingleton.elim y (closedPoint K)]
    exact hzU)
  have hz₀ : z₀ ≫ U.ι = z := IsOpenImmersion.lift_fac _ _ _
  let u : Spec Γ(U, ⊤) ⟶ P := (U : Scheme.{u}).isoSpec.inv ≫ U.ι
  let t : Spec Γ(U, ⊤) ⟶ Spec (.of Ω) := u ≫ pullback.snd w s
  have htw : WeaklyEtale t := inferInstance
  obtain ⟨τ, hτ⟩ := Spec.map_surjective t
  obtain ⟨φ, hφ⟩ := Spec.map_surjective (z₀ ≫ (U : Scheme.{u}).isoSpec.hom)
  let _ : Algebra Ω Γ(U, ⊤) := τ.hom.toAlgebra
  have hB : Algebra.WeaklyEtale Ω Γ(U, ⊤) := (weaklyEtale_specMap_iff τ).1 (by rw [hτ]; exact htw)
  obtain ⟨ψ, hψ⟩ := exists_factor_of_weaklyEtale hB φ.hom
  have hψ' : τ ≫ φ = τ ≫ φ := rfl
  have hφz : Spec.map φ ≫ u = z := by
    rw [hφ, Category.assoc, Iso.hom_inv_id_assoc, hz₀]
  have hτφ : Spec.map (τ ≫ φ) = c := by
    rw [Spec.map_comp, hτ, ← Category.assoc, hφz]
    exact pullback.lift_snd _ _ _
  have hφψ : CommRingCat.ofHom ψ ≫ τ ≫ φ = φ := CommRingCat.hom_ext hψ
  refine ⟨Spec.map (CommRingCat.ofHom ψ) ≫ u ≫ pullback.fst w s, ?_⟩
  rw [← hτφ, ← Category.assoc, ← Spec.map_comp, hφψ, reassoc_of% hφz]
  exact (pullback.lift_fst _ _ _).symm

end WeaklyEtale

section Tame

variable {X S : Scheme.{u}} {p : X ⟶ S} {Y : Set X} {U : X.Opens}

/-- XIII 5.7, the other direction, for any tame covering: let `F` be the inverse image on `U` of a sheaf of groups `G` with finite stalks on
a scheme `S'`, such that the points of `U` with values in a field over an algebraically closed field `Ω` over `S` go to points of `S'`
with values in `Ω`. (For instance `S' = S`.) If a torsor under `F` has a section over a surjective étale `N ⟶ U` which is tame, then the
torsor is tame. -/
theorem isTamelyRamifiedSheaf_of_nonempty
    (hdvr : ∀ (Ω : Type u) [Field Ω] [IsAlgClosed Ω] (s : Spec (.of Ω) ⟶ S) (y : ↥(pullback p s)),
      IsMaximalPointOf ((pullback.fst p s) ⁻¹' Y) y →
        ∃ _ : IsDomain ((pullback p s).presheaf.stalk y), IsDiscreteValuationRing ((pullback p s).presheaf.stalk y))
    {S' : Scheme.{u}} {q : (U : Scheme.{u}) ⟶ S'}
    (hq : ∀ (K : Type u) [Field K] (κ : Spec (.of K) ⟶ U) (Ω : Type u) [Field Ω] [IsAlgClosed Ω] (s : Spec (.of Ω) ⟶ S)
      (c₀ : Spec (.of K) ⟶ Spec (.of Ω)), κ ≫ U.ι ≫ p = c₀ ≫ s → ∃ (c : Spec (.of K) ⟶ Spec (.of Ω)) (s' : Spec (.of Ω) ⟶ S'),
        κ ≫ q = c ≫ s')
    {G : S'.Etaleᵒᵖ ⥤ GrpCat.{u}} (hG : Presieve.IsSheaf S'.smallEtaleTopology (G ⋙ forget GrpCat))
    (hfin : ∀ (Ω : Type u) [Field Ω] [IsAlgClosed Ω] (s' : Spec (.of Ω) ⟶ S'),
      IsLocallyConstantFiniteSheaf ((etalePullback s').obj (groupSheaf hG)))
    {F : (U : Scheme.{u}).Etaleᵒᵖ ⥤ GrpCat.{u}} (hF : Presieve.IsSheaf (U : Scheme.{u}).smallEtaleTopology (F ⋙ forget GrpCat))
    {Φ : SectionMap q (G ⋙ forget GrpCat) (F ⋙ forget GrpCat)} (HΦ : Φ.IsInverseImage) (hΦ : Φ.IsGroupMap)
    {P : Torsor (U : Scheme.{u}).smallEtaleTopology F} {N : (U : Scheme.{u}).Etale} (hN : Surjective N.hom)
    (hNt : IsTamelyRamifiedSheaf p Y U ((etaleYoneda _).obj N)) (x : P.obj.obj (op N)) : IsTamelyRamifiedSheaf p Y U P.toSheaf := by
  intro Ω _ _ s y hy K _ _ _ κ hκ
  obtain ⟨_, _⟩ := hdvr Ω s y hy
  obtain ⟨L, _, _, _, _, _, hL, ⟨i⟩⟩ := hNt Ω s y hy K κ hκ
  obtain ⟨c, s', hc⟩ := hq K κ Ω s (Spec.map (CommRingCat.ofHom (algebraMap ((pullback p s).presheaf.stalk y) K)) ≫
    (pullback p s).fromSpecStalk y ≫ pullback.snd p s) (by
      rw [reassoc_of% hκ, pullback.condition]
      simp only [Category.assoc])
  -- the group is constant on `Spec K`
  have hG₁ := Scheme.isSheaf_etalePullbackGroup s' hG
  have hF₁ := Scheme.isSheaf_etalePullbackGroup κ hF
  have H₁ := SectionMap.isInverseImage_unitGroup (m := s') hG
  have h₁ := SectionMap.isGroupMap_unitGroup (m := s') hG
  have H₂ := SectionMap.isInverseImage_unitGroup (m := κ) hF
  have h₂ := SectionMap.isGroupMap_unitGroup (m := κ) hF
  obtain ⟨Φ', HΦ', hΦ', -⟩ := exists_sectionMap_comp_eq hG hG₁ hF₁ H₁ h₁ (κ ≫ q) hc.symm (HΦ.comp H₂ (κ ≫ q) rfl)
    (hΦ.comp h₂ (κ ≫ q) rfl)
  have hF₁f : IsLocallyConstantFiniteSheaf (groupSheaf hF₁) := by
    have h₃ : IsLocallyConstantFiniteSheaf (groupSheaf hG₁) := hfin Ω s'
    have h₄ := HΦ'.isInverseImageMap
    exact (h₃.etalePullback c).of_iso (asIso (Scheme.IsInverseImageMap.toHom (A := groupSheaf hG₁) (A' := groupSheaf hF₁) h₄))
  let Q := Scheme.etalePullbackTorsor κ hF P
  have hQ := Scheme.isLocallyConstantFiniteSheaf_torsor hF₁ hF₁f Q
  -- the maps
  let ρ : (etaleYoneda _).obj N ⟶ P.toSheaf := ObjectProperty.homMk (yonedaEquiv.symm x)
  let Tp := Scheme.Etale.top (Spec (.of Ω))
  let ε (V : (Spec (.of K)).Etale) (e : (Scheme.etalePullbackGroup s' hG).obj (op Tp)) : (Scheme.etalePullbackGroup κ hF).obj (op V) :=
    Φ'.app (W := Tp) (V := V) (V.hom ≫ c) (Category.comp_id _) e
  have hε {V V' : (Spec (.of K)).Etale} (a : V' ⟶ V) (e) : (Scheme.etalePullbackGroup κ hF).map a.op (ε V e) = ε V' e := by
    refine Φ'.map_app (W := Tp) (V := V) (V.hom ≫ c) (Category.comp_id _) a (V'.hom ≫ c) (Category.comp_id _) ?_ e
    rw [← Category.assoc]
    exact congrArg (· ≫ c) (MorphismProperty.Over.w a)
  let τ (e : (Scheme.etalePullbackGroup s' hG).obj (op Tp)) : Q.toSheaf ⟶ Q.toSheaf := ObjectProperty.homMk
    { app V := ↾fun z ↦ ε V.unop e • (show Q.obj.obj V from z)
      naturality V V' a := ConcreteCategory.hom_ext _ _ fun z ↦ by
        change ε V'.unop e • Q.obj.map a z = Q.obj.map a (ε V.unop e • (show Q.obj.obj V from z))
        rw [Q.map_smul']
        exact congrArg (· • Q.obj.map a z) (hε a.unop e).symm }
  let θ (e : (Scheme.etalePullbackGroup s' hG).obj (op Tp)) : (etalePullback κ).obj ((etaleYoneda _).obj N) ⟶ Q.toSheaf :=
    (etalePullback κ).map ρ ≫ τ e
  refine exists_isTameAlgebra_of_jointlySurjective _ (θ := θ) (fun V z v ↦ ?_) hL i hQ
  -- a section of `N` near `v`
  have hVe : Etale V.hom := V.prop
  obtain ⟨w, hw⟩ := hN.surj (κ (V.hom v))
  let W₀ := Scheme.Etale.top (U : Scheme.{u})
  let k₀ : V ⟶ (Scheme.Etale.pullback κ).obj W₀ :=
    MorphismProperty.Over.homMk (pullback.lift (V.hom ≫ κ) V.hom (Category.comp_id _)) (pullback.lift_snd _ _ _)
  let b : N ⟶ W₀ := (Scheme.Etale.isTerminalTop _).from N
  have hbN : b.left = N.hom := (Category.comp_id _).symm.trans (MorphismProperty.Over.w b)
  obtain ⟨V₁, a, l, ⟨v₁, rfl⟩, hl⟩ := exists_etale_lift_of_left_eq k₀ b v w (by
    have h₃ : k₀.left ≫ pullback.fst W₀.hom κ = V.hom ≫ κ := pullback.lift_fst _ _ _
    refine (congr($hbN w)).trans (hw.trans (((Scheme.Hom.comp_apply _ _ _).symm.trans ?_).trans (Scheme.Hom.comp_apply _ _ _)))
    exact congr($h₃.symm v))
  let n₁ := ((etalePullback κ).obj ((etaleYoneda _).obj N)).obj.map l.op (etaleUnitApp κ ((etaleYoneda _).obj N) N (𝟙 N))
  let y₁ : Q.obj.obj (op V₁) := ((etalePullback κ).map ρ).hom.app _ n₁
  obtain ⟨V₂, a₂, e, ⟨v₂, rfl⟩, he⟩ := exists_map_eq_app_top HΦ' V₁ (Q.diff y₁ (Q.obj.map a.op z)) v₁
  refine ⟨V₂, a₂ ≫ a, e, ((etalePullback κ).obj ((etaleYoneda _).obj N)).obj.map a₂.op n₁,
    ⟨v₂, Scheme.Hom.comp_apply a₂.left a.left v₂⟩, ?_⟩
  have h₃ : ((etalePullback κ).map ρ).hom.app _ (((etalePullback κ).obj ((etaleYoneda _).obj N)).obj.map a₂.op n₁) =
      Q.obj.map a₂.op y₁ := NatTrans.naturality_apply ((etalePullback κ).map ρ).hom a₂.op n₁
  change ε V₂ e • (show Q.obj.obj (op V₂) from ((etalePullback κ).map ρ).hom.app _ _) = Q.obj.map (a₂ ≫ a).op z
  rw [h₃]
  have he' : (Scheme.etalePullbackGroup κ hF).map a₂.op (Q.diff y₁ (Q.obj.map a.op z)) = ε V₂ e := he
  rw [← he', ← Q.map_smul', Q.diff_smul, op_comp, Functor.map_comp_apply]

end Tame

end SGA.SGA1.ExposeXIII
