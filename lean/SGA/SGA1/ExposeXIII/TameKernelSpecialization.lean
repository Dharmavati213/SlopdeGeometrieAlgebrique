/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeXIII.LocalAcyclicitySmooth
import SGA.SGA1.ExposeXIII.SpecializationSections
import SGA.SGA1.ExposeXIII.TameCoveringsLift
import SGA.SGA1.ExposeXIII.TameFibrewise
import SGA.SGA1.ExposeXIII.TameGaloisClosure

/-!
# SGA 1, Exposé XIII, 2.10: the specialization map of tame fundamental groups

Let `A` be a strictly henselian local ring, `f : X ⟶ Spec A` proper, and `U` the complement of a divisor with normal crossings relative to `A`. The tame fundamental group of `U` is
`π₁(U) / tameKernel`.

* `tameKernel_le_comap`: after a change of base, the tame fundamental group of the fibre maps to the tame fundamental group of `U`.
* `exists_inv_mul_mem_tameKernel`: if `f` is smooth, `π₁(U_t) → π₁^tame(U)` is surjective for each connected geometric fibre `U_t`.
* `comap_tameKernel_le`: for the closed fibre, `π₁^tame(U₀) → π₁^tame(U)` is injective.

So `π₁^tame(U₀) ≅ π₁^tame(U)`. Together with the first two items this gives the specialization map of XIII 2.10 for tame fundamental groups, and it is surjective.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry Opposite IsLocalRing PreGaloisCategory
open AlgebraicGeometry.Scheme (etalePullback etaleYoneda RestrictsBijectively)

-- See the comment in `SGA.Foundations.Etale.Functoriality`.
set_option backward.isDefEq.respectTransparency false

namespace SGA.SGA1.ExposeXIII

open SGA.SGA1.ExposeV

section BaseChange

variable {X S X₁ S₁ : Scheme.{u}} {p : X ⟶ S} {U : X.Opens} (hY : IsNormalCrossingsSupport p (U : Set X)ᶜ) {g : X₁ ⟶ X} {p₁ : X₁ ⟶ S₁} {t : S₁ ⟶ S}
  (sq : IsPullback g p₁ p t)

/-- The inverse image of a covering, as an étale scheme. -/
noncomputable def fEtObjPullbackIso {Z Z' : Scheme.{u}} (m : Z' ⟶ Z) (E : FEt Z) : (Scheme.Etale.pullback m).obj (fEtObj E) ≅ fEtObj ((FEt.pullback m).obj E) :=
  MorphismProperty.Over.isoMk (Iso.refl _) (Category.id_comp _)

include hY sq in
/-- The inverse image of a tame covering is tame. -/
theorem isTamelyRamifiedCovering_pullback {E : FEt (U : Scheme.{u})} (hE : IsTamelyRamifiedCovering p (U : Set X)ᶜ U (fEtObj E)) :
    IsTamelyRamifiedCovering p₁ ((g ⁻¹ᵁ U : X₁.Opens) : Set X₁)ᶜ (g ⁻¹ᵁ U) (fEtObj ((FEt.pullback (g ∣_ U)).obj E)) := by
  have h₁ : IsTameOn p (U : Set X)ᶜ U.ι ((etaleYoneda _).obj (fEtObj E)) := (isTameOn_ι_iff hY).2 hE
  have h₂ := IsTameOn.of_isPullback_of_etale hY h₁ sq (𝟙 X₁) (g ∣_ U) (i' := (g ⁻¹ᵁ U).ι) (by rw [Category.id_comp, morphismRestrict_ι])
  have hY₁ : IsNormalCrossingsSupport p₁ ((g ⁻¹ᵁ U : X₁.Opens) : Set X₁)ᶜ := hY.of_isPullback sq
  have h₃ : IsTameOn p₁ ((g ⁻¹ᵁ U : X₁.Opens) : Set X₁)ᶜ (g ⁻¹ᵁ U).ι ((etalePullback (g ∣_ U)).obj ((etaleYoneda _).obj (fEtObj E))) :=
    IsTamelyRamifiedSheaf.congr (Category.id_comp p₁) (by ext; rfl) h₂
  exact ((isTameOn_ι_iff hY₁).1 h₃).of_iso (Scheme.etalePullbackYonedaIso (g ∣_ U) (fEtObj E) ≪≫ (etaleYoneda _).mapIso (fEtObjPullbackIso (g ∣_ U) E))

include hY sq in
/-- XIII 2.1.3, 2.10: after a change of base, the tame fundamental group maps to the tame fundamental group. -/
theorem tameKernel_le_comap {Ω : Type u} [Field Ω] [IsSepClosed Ω] (ξ : Spec (.of Ω) ⟶ (g ⁻¹ᵁ U : Scheme.{u})) :
    tameKernel p₁ (g ⁻¹ᵁ U) ξ ≤ (tameKernel p U (ξ ≫ g ∣_ U)).comap (etaleFundamentalGroup.map Ω (g ∣_ U) ξ) := by
  intro γ hγ
  rw [Subgroup.mem_comap, tameKernel]
  simp only [Subgroup.mem_iInf]
  intro E hE e
  let H := FEt.pullback (g ∣_ U)
  let u := fiberPullbackIso (g ∣_ U) ξ
  obtain ⟨e', rfl⟩ := (fiberEquiv H u E).surjective e
  have h₁ : γ • e' = e' := tameKernel_le_stabilizer p₁ (g ⁻¹ᵁ U) ξ _ (isTamelyRamifiedCovering_pullback hY sq hE) e' hγ
  exact (fiberEquiv_smul H u γ e').symm.trans (congrArg _ h₁)

end BaseChange

section Surjective

variable {X S : Scheme.{u}} {p : X ⟶ S} {U : X.Opens} [ConnectedSpace U] (hY : IsNormalCrossingsSupport p (U : Set X)ᶜ) {Z : Scheme.{u}} [ConnectedSpace Z]
  {m : Z ⟶ U} {Ω : Type u} [Field Ω] [IsSepClosed Ω] (a : Spec (.of Ω) ⟶ Z)

omit [ConnectedSpace U] in
/-- A map of connected coverings is a surjective map of sheaves. -/
lemma isJointlySurjective_of_isConnected {T : Scheme.{u}} {Q E : FEt T} (q : Q ⟶ E) (hq : Function.Surjective q.left) :
    IsJointlySurjective fun _ : PUnit.{u + 1} ↦ (etaleYoneda T).map (show fEtObj Q ⟶ fEtObj E from MorphismProperty.Over.homMk q.left (MorphismProperty.Over.w q)) := by
  intro V x v
  let x' : V ⟶ fEtObj E := x
  let q' : fEtObj Q ⟶ fEtObj E := MorphismProperty.Over.homMk q.left (MorphismProperty.Over.w q)
  obtain ⟨z, hz⟩ := hq (x'.left v)
  obtain ⟨w, hw₁, -⟩ := Scheme.Etale.exists_over_point (a := x') (b := q') v z hz.symm
  refine ⟨Scheme.Etale.fibreProdOver x' q', Scheme.Etale.overFst x' q', PUnit.unit, Scheme.Etale.overSnd x' q', ⟨w, hw₁⟩, ?_⟩
  exact (Scheme.Etale.over_condition x' q').symm

/-- A covering with a point of the fibre which is fixed by the fundamental group has a section. -/
lemma exists_section_of_forall_smul_eq {T : Scheme.{u}} [ConnectedSpace T] {ζ : Spec (.of Ω) ⟶ T} {E : FEt T} (e : (FEt.fiber Ω ζ).obj E)
    (he : ∀ γ : FundamentalGroup ζ, γ • e = e) : ∃ σ : T ⟶ E.left, σ ≫ E.hom = 𝟙 T := by
  let T₀ : FEt T := MorphismProperty.Over.mk ⊤ (𝟙 T) ⟨inferInstance, inferInstance⟩
  have hT₀ : IsConnected T₀ := (FEt.isConnected_iff_connectedSpace T₀).2 ‹ConnectedSpace T›
  obtain ⟨z⟩ := nonempty_fiber_of_isConnected (FEt.fiber Ω ζ) T₀
  obtain ⟨q, -⟩ := exists_hom_of_stabilizer_le (FEt.fiber Ω ζ) z e fun γ _ ↦ he γ
  exact ⟨q.left, MorphismProperty.Over.w q⟩

omit [IsSepClosed Ω] in
/-- A section of a covering gives a point of the fibre which is fixed by the fundamental group. -/
lemma exists_fixed_of_section {T : Scheme.{u}} {ζ : Spec (.of Ω) ⟶ T} {E : FEt T} (σ : T ⟶ E.left) (hσ : σ ≫ E.hom = 𝟙 T) :
    ∃ e : (FEt.fiber Ω ζ).obj E, ∀ γ : FundamentalGroup ζ, γ • e = e := by
  let T₀ : FEt T := MorphismProperty.Over.mk ⊤ (𝟙 T) ⟨inferInstance, inferInstance⟩
  obtain ⟨z, hz⟩ := exists_fiberPoint_eq (E := T₀) (x := ζ) ζ (Category.comp_id ζ)
  have hsub (z' : (FEt.fiber Ω ζ).obj T₀) : z' = z := FEt.fiber_ext_point Ω (by
    have h₁ := FEt.fiberPoint_comp Ω z'
    have h₂ := FEt.fiberPoint_comp Ω z
    have h₃ (w : (FEt.fiber Ω ζ).obj T₀) : FEt.fiberPoint Ω w ≫ T₀.hom = FEt.fiberPoint Ω w := Category.comp_id _
    rw [← h₃ z', ← h₃ z, h₁, h₂])
  let q : T₀ ⟶ E := MorphismProperty.Over.homMk σ hσ trivial
  exact ⟨(FEt.fiber Ω ζ).map q z, fun γ ↦ (mulAction_naturality (FEt.fiber Ω ζ) γ q z).trans (congrArg _ (hsub _))⟩

include hY in
/-- **XIII 2.10, tame**: suppose that each tame covering of `U` which has a section over `Z` has a section over `U`. Then `π₁(Z) → π₁^tame(U)` is surjective. -/
theorem exists_inv_mul_mem_tameKernel (hsec : ∀ E : FEt (U : Scheme.{u}), IsTamelyRamifiedCovering p (U : Set X)ᶜ U (fEtObj E) →
      (∃ σ : Z ⟶ E.left, σ ≫ E.hom = m) → ∃ τ : (U : Scheme.{u}) ⟶ E.left, τ ≫ E.hom = 𝟙 _) (γ : etaleFundamentalGroup Ω (a ≫ m)) :
    ∃ δ : etaleFundamentalGroup Ω a, (etaleFundamentalGroup.map Ω m a δ)⁻¹ * γ ∈ tameKernel p U (a ≫ m) := by
  let F := FEt.fiber Ω (a ≫ m)
  let ψ := etaleFundamentalGroup.map Ω m a
  have hψ : Continuous ψ := etaleFundamentalGroup.continuous_map Ω m a
  have hdvr (Ω : Type u) [Field Ω] [IsAlgClosed Ω] (s : Spec (.of Ω) ⟶ S) (y : ↥(pullback p s)) (hy : IsMaximalPointOf ((pullback.fst p s) ⁻¹' (U : Set X)ᶜ) y) :=
    normalCrossingsLocalRingStatement p (U : Set X)ᶜ hY Ω s y hy.1 hy.2
  -- the tame Galois coverings
  let I := {Q : FEt (U : Scheme.{u}) // IsGalois Q ∧ IsTamelyRamifiedCovering p (U : Set X)ᶜ U (fEtObj Q)}
  let C (Q : I) : Set (etaleFundamentalGroup Ω a) := {δ | ∀ q : F.obj Q.1, ((ψ δ)⁻¹ * γ) • q = q}
  -- each condition can be satisfied
  have hne (Q : I) : (C Q).Nonempty := by
    obtain ⟨Q, hQ, hQt⟩ := Q
    obtain ⟨q₀⟩ := nonempty_fiber_of_isConnected F Q
    have hnormal (σ : Aut F) (hσ : σ • q₀ = q₀) (q : F.obj Q) : σ • q = q := by
      have hpre : MulAction.IsPretransitive (Aut Q) (F.obj Q) := (isGalois_iff_pretransitive F Q).1 hQ
      obtain ⟨g, rfl⟩ := MulAction.exists_smul_eq (Aut Q) q₀ q
      change σ • F.map g.hom q₀ = F.map g.hom q₀
      rw [mulAction_naturality, hσ]
    let D : Subgroup (Aut F) := MulAction.stabilizer (Aut F) q₀
    let H : Subgroup (Aut F) := ψ.range ⊔ D
    have hHo : IsOpen (H : Set (Aut F)) := Subgroup.isOpen_mono le_sup_right (stabilizer_isOpen (Aut F) q₀)
    obtain ⟨E, e, hE, he⟩ := exists_isConnected_stabilizer_eq F ⟨H, hHo⟩
    have he' : MulAction.stabilizer (Aut F) e = H := he
    obtain ⟨q, -⟩ := exists_hom_of_stabilizer_le F q₀ e (le_sup_right.trans he'.ge)
    -- `E` is tame
    have hQc : ConnectedSpace Q.left := (FEt.isConnected_iff_connectedSpace Q).mp inferInstance
    have hEc : ConnectedSpace E.left := (FEt.isConnected_iff_connectedSpace E).mp hE
    have hqs : Function.Surjective q.left := by
      have hQf : finiteEtaleHom Q.hom := Q.prop
      have hEf : finiteEtaleHom E.hom := E.prop
      have hqw : q.left ≫ E.hom = Q.hom := MorphismProperty.Over.w q
      have h₁ : IsFinite (q.left ≫ E.hom) := by rw [hqw]; exact hQf.1
      have h₂ : Etale (q.left ≫ E.hom) := by rw [hqw]; exact hQf.2
      have h₃ : IsFinite E.hom := hEf.1
      have h₄ : Etale E.hom := hEf.2
      have h₅ : IsFinite q.left := IsFinite.of_comp q.left E.hom
      have h₆ : Etale q.left := Etale.of_comp q.left E.hom
      have h₇ : IsClopen (Set.range q.left) := ⟨q.left.isClosedMap.isClosed_range, q.left.isOpenMap.isOpen_range⟩
      rcases isClopen_iff.1 h₇ with h₈ | h₈
      · obtain ⟨z⟩ : Nonempty Q.left := hQc.toNonempty
        exact absurd (h₈ ▸ Set.mem_range_self z) (Set.notMem_empty _)
      · exact Set.range_eq_univ.1 h₈
    have hEfin : Scheme.IsLocallyConstantFiniteSheaf ((etaleYoneda _).obj (fEtObj E)) := by
      have hEf : IsFinite (fEtObj E).hom := E.prop.1
      exact Scheme.isLocallyConstantFiniteSheaf_etaleYoneda (fEtObj E)
    have hEt : IsTamelyRamifiedCovering p (U : Set X)ᶜ U (fEtObj E) :=
      IsTamelyRamifiedSheaf.of_jointlySurjective hdvr (isJointlySurjective_of_isConnected q hqs) hQt hEfin
    -- it has a section over `Z`, so over `U`
    let P := (FEt.pullback m).obj E
    let e₀ : (FEt.fiber Ω a).obj P := (fiberEquiv (FEt.pullback m) (fiberPullbackIso m a) E).symm e
    obtain ⟨σ, hσ⟩ := exists_section_of_forall_smul_eq e₀ fun δ ↦ by
      have h₁ : ψ δ • e = e := (he'.ge (Subgroup.mem_sup_left ⟨δ, rfl⟩) : ψ δ ∈ MulAction.stabilizer (Aut F) e)
      exact (smul_fiberEquiv_symm (FEt.pullback m) (fiberPullbackIso m a) δ e).trans (congrArg (fiberEquiv (FEt.pullback m) (fiberPullbackIso m a) E).symm h₁)
    obtain ⟨τ, hτ⟩ := hsec E hEt ⟨σ ≫ pullback.fst E.hom m, by
      rw [Category.assoc, pullback.condition, ← Category.assoc]
      exact (congrArg (· ≫ m) hσ).trans (Category.id_comp m)⟩
    obtain ⟨e₁, he₁⟩ := exists_fixed_of_section (ζ := a ≫ m) τ hτ
    obtain ⟨ρ, hρ⟩ := MulAction.exists_smul_eq (Aut F) e₁ e
    have h₂ : γ ∈ H := by
      rw [← he', MulAction.mem_stabilizer_iff, ← hρ, smul_smul, he₁, he₁]
    obtain ⟨_, ⟨δ, rfl⟩, d, hd, hδd⟩ : ∃ y ∈ ψ.range, ∃ z ∈ D, y * z = γ := by
      have hDn : D.Normal := ⟨fun σ hσ ρ ↦ by
        change (ρ * σ * ρ⁻¹) • q₀ = q₀
        rw [mul_smul, mul_smul, hnormal σ hσ, smul_inv_smul]⟩
      exact Subgroup.mem_sup_of_normal_right.1 h₂
    refine ⟨δ, fun q ↦ ?_⟩
    rw [← hδd, inv_mul_cancel_left]
    exact hnormal d hd q
  -- the conditions are directed, and closed
  have hdir : Directed (· ⊇ ·) C := by
    rintro ⟨Q₁, hQ₁, hQ₁t⟩ ⟨Q₂, hQ₂, hQ₂t⟩
    obtain ⟨Q, hQ, hQt, h⟩ := exists_isGalois_tame (a ≫ m) hdvr Q₁ Q₂ hQ₁t hQ₂t
    obtain ⟨q₀⟩ := nonempty_fiber_of_isConnected F Q
    exact ⟨⟨Q, hQ, hQt⟩, fun δ hδ ↦ (h q₀ _ (hδ q₀)).1, fun δ hδ ↦ (h q₀ _ (hδ q₀)).2⟩
  have hclosed (Q : I) : IsClosed (C Q) := by
    have h₁ : C Q = ⋂ q : F.obj Q.1, (fun δ ↦ (ψ δ)⁻¹ * γ) ⁻¹' (MulAction.stabilizer (Aut F) q : Set (Aut F)) := by
      ext δ
      rw [Set.mem_iInter]
      rfl
    rw [h₁]
    refine isClosed_iInter fun q ↦ IsClosed.preimage (hψ.inv.mul continuous_const) ?_
    exact Subgroup.isClosed_of_isOpen _ (stabilizer_isOpen (Aut F) q)
  have hI : Nonempty I := by
    let T₀ : FEt (U : Scheme.{u}) := MorphismProperty.Over.mk ⊤ (𝟙 _) ⟨inferInstance, inferInstance⟩
    have hid : IsLocallyConstantConstructible (groupSheaf (Scheme.isSheaf_locConstGroup (U : Scheme.{u}) PUnit)) := isLocallyConstantConstructible_locConstGroup PUnit _
    have hT : IsTamelyRamifiedCovering p (U : Set X)ᶜ U (fEtObj T₀) := by
      refine (isTamelyRamifiedSheaf_locConstGroup hY PUnit).of_iso (ObjectProperty.isoMk _ (NatIso.ofComponents (fun W ↦ ?_) fun {W W'} b ↦ ?_))
      · refine Equiv.toIso
          { toFun := fun _ ↦ MorphismProperty.Over.homMk W.unop.hom (Category.comp_id _)
            invFun := fun _ ↦ (LocallyConstant.const _ PUnit.unit : LocallyConstant W.unop.left PUnit)
            left_inv := fun x ↦ LocallyConstant.ext fun _ ↦ rfl
            right_inv := fun x ↦ MorphismProperty.Over.Hom.ext (by
              have h₁ := MorphismProperty.Over.w (show W.unop ⟶ fEtObj T₀ from x)
              exact h₁.symm.trans (Category.comp_id _)) }
      · refine ConcreteCategory.hom_ext _ _ fun x ↦ MorphismProperty.Over.Hom.ext ?_
        exact (MorphismProperty.Over.w b.unop).symm
    obtain ⟨Q, hQ, hQt, -⟩ := exists_isGalois_tame (a ≫ m) hdvr T₀ T₀ hT hT
    exact ⟨⟨Q, hQ, hQt⟩⟩
  obtain ⟨δ, hδ⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed C hdir hne (fun Q ↦ (hclosed Q).isCompact) hclosed
  refine ⟨δ, ?_⟩
  rw [tameKernel]
  simp only [Subgroup.mem_iInf]
  intro E hE e
  obtain ⟨Q, hQ, hQt, h⟩ := exists_isGalois_tame (a ≫ m) hdvr E E hE hE
  obtain ⟨q₀⟩ := nonempty_fiber_of_isConnected F Q
  exact (h q₀ _ (Set.mem_iInter.1 hδ ⟨Q, hQ, hQt⟩ q₀)).1 e

end Surjective

section Section

variable {A : CommRingCat.{u}} [IsStrictlyHenselian A] {X : Scheme.{u}} {f : X ⟶ Spec A} [IsProper f] [Smooth f] {U : X.Opens}
  (hY : IsNormalCrossingsSupport f (U : Set X)ᶜ)

include hY in
/-- XIII 2.8: let `A` be a strictly henselian local ring, `f : X ⟶ Spec A` proper and smooth, and `U` the complement of a divisor with normal crossings. A tame covering of `U` which
has a section over a geometric fibre has a section. -/
theorem exists_section_of_tame {E : FEt (U : Scheme.{u})} (hE : IsTamelyRamifiedCovering f (U : Set X)ᶜ U (fEtObj E)) {K : Type u} [Field K] [IsSepClosed K]
    {t : Spec (.of K) ⟶ Spec A} {Z : Scheme.{u}} {m : Z ⟶ U} {fZ : Z ⟶ Spec (.of K)} (hZ : IsPullback m fZ (U.ι ≫ f) t) (σ : Z ⟶ E.left) (hσ : σ ≫ E.hom = m) :
    ∃ τ : (U : Scheme.{u}) ⟶ E.left, τ ≫ E.hom = 𝟙 _ := by
  let F := (etaleYoneda (U : Scheme.{u})).obj (fEtObj E)
  have hEf : IsFinite (fEtObj E).hom := E.prop.1
  have hF : Scheme.IsLocallyConstantFiniteSheaf F := Scheme.isLocallyConstantFiniteSheaf_etaleYoneda (fEtObj E)
  have hcp : IsCohomologicallyProperLEZero (𝟙 (Spec A)) (U.ι ≫ f) F := isCohomologicallyProperLEZero_restrict_of_isProper (U : Set X)ᶜ U f hY (compl_compl _).symm F hF hE
  have hid : IsPullback (𝟙 (U : Scheme.{u})) (U.ι ≫ f) (U.ι ≫ f) (𝟙 (Spec A)) := IsPullback.of_horiz_isIso ⟨by rw [Category.id_comp, Category.comp_id]⟩
  have hb : RestrictsBijectively m ((etalePullback (𝟙 (U : Scheme.{u}))).obj F) :=
    restrictsBijectively_specialization hF.isLocallyConstantSheaf hcp (isUniversallyLocallyZeroAcyclic_of_smooth (U.ι ≫ f)) hid hZ
  -- a section over the fibre
  let i₁ : (etalePullback m).obj ((etalePullback (𝟙 (U : Scheme.{u}))).obj F) ≅ (etaleYoneda Z).obj ((Scheme.Etale.pullback m).obj (fEtObj E)) :=
    (etalePullback m).mapIso (etalePullbackIdIso F) ≪≫ Scheme.etalePullbackYonedaIso m (fEtObj E)
  let z : Scheme.Etale.top Z ⟶ (Scheme.Etale.pullback m).obj (fEtObj E) :=
    MorphismProperty.Over.homMk (pullback.lift σ (𝟙 Z) (hσ.trans (Category.id_comp m).symm)) (pullback.lift_snd _ _ _)
  obtain ⟨x, -⟩ := hb.2 (i₁.inv.hom.app (op (Scheme.Etale.top Z)) z)
  -- it comes from a section over `U`
  let y : Scheme.Etale.top (U : Scheme.{u}) ⟶ fEtObj E := (etalePullbackIdIso F).hom.hom.app (op (Scheme.Etale.top (U : Scheme.{u}))) x
  exact ⟨y.left, MorphismProperty.Over.w y⟩

end Section

section Closed

variable {A : CommRingCat.{u}} [IsStrictlyHenselian A] {k : Type u} [Field k] [IsSepClosed k] {α : A ⟶ .of k} [IsLocalHom α.hom] {X : Scheme.{u}} {f : X ⟶ Spec A}
  [IsProper f] {U : X.Opens} [QuasiCompact U.ι] (hY : IsNormalCrossingsSupport f (U : Set X)ᶜ) {X₀ : Scheme.{u}} {e₀ : X₀ ⟶ X} {f₀ : X₀ ⟶ Spec (.of k)}
  (sq₀ : IsPullback e₀ f₀ f (Spec.map α)) [ConnectedSpace (e₀ ⁻¹ᵁ U : Scheme.{u})]

include hY sq₀ in
/-- **XIII 2.10, tame, injectivity for the closed fibre**: let `A` be a strictly henselian local ring, `f : X ⟶ Spec A` proper, `U` the complement of a divisor with normal crossings
relative to `A`, and `U₀` the fibre of `U` at a geometric point over the closed point. Then `π₁^tame(U₀) → π₁^tame(U)` is injective. -/
theorem comap_tameKernel_le {Ω : Type u} [Field Ω] [IsSepClosed Ω] (ξ : Spec (.of Ω) ⟶ (e₀ ⁻¹ᵁ U : Scheme.{u})) :
    (tameKernel f U (ξ ≫ e₀ ∣_ U)).comap (etaleFundamentalGroup.map Ω (e₀ ∣_ U) ξ) ≤ tameKernel f₀ (e₀ ⁻¹ᵁ U) ξ := by
  intro γ hγ
  have hY₀ : IsNormalCrossingsSupport f₀ ((e₀ ⁻¹ᵁ U : X₀.Opens) : Set X₀)ᶜ := hY.of_isPullback sq₀
  have hdvr₀ (Ω : Type u) [Field Ω] [IsAlgClosed Ω] (s : Spec (.of Ω) ⟶ Spec (.of k)) (y : ↥(pullback f₀ s))
      (hy : IsMaximalPointOf ((pullback.fst f₀ s) ⁻¹' ((e₀ ⁻¹ᵁ U : X₀.Opens) : Set X₀)ᶜ) y) :=
    normalCrossingsLocalRingStatement f₀ _ hY₀ Ω s y hy.1 hy.2
  let m₀ := e₀ ∣_ U
  let F := FEt.fiber Ω ξ
  rw [tameKernel]
  simp only [Subgroup.mem_iInf]
  intro E hE e
  obtain ⟨Q, hQ, hQt, hQE⟩ := exists_isGalois_tame ξ hdvr₀ E E hE hE
  obtain ⟨q⟩ := nonempty_fiber_of_isConnected F Q
  refine (hQE q γ ?_).1 e
  -- the covering `Q` lifts to `U`
  obtain ⟨B, hB, hBt, ⟨i⟩⟩ := exists_sheaf_lift_of_isGalois_tame hY sq₀ Q hQt
  obtain ⟨EU, ⟨j⟩⟩ := exists_fEt_iso_of_isLocallyConstantFiniteSheaf hB
  have j' : (etaleYoneda _).obj (fEtObj EU) ≅ B := j
  have hEU : IsTamelyRamifiedCovering f (U : Set X)ᶜ U (fEtObj EU) := hBt.of_iso j'.symm
  -- so `γ` acts trivially on the inverse image of the lift
  let H := FEt.pullback m₀
  let u := fiberPullbackIso m₀ ξ
  have hfix (z : F.obj (H.obj EU)) : γ • z = z := by
    refine (fiberEquiv H u EU).injective ?_
    have h₁ : etaleFundamentalGroup.map Ω m₀ ξ γ • fiberEquiv H u EU z = fiberEquiv H u EU z := tameKernel_le_stabilizer f U (ξ ≫ m₀) EU hEU _ hγ
    exact (fiberEquiv_smul H u γ z).trans h₁
  let i₂ : (etaleYoneda _).obj (fEtObj (H.obj EU)) ≅ (etaleYoneda _).obj (fEtObj Q) :=
    (etaleYoneda _).mapIso (fEtObjPullbackIso m₀ EU).symm ≪≫ (Scheme.etalePullbackYonedaIso m₀ (fEtObj EU)).symm ≪≫ (etalePullback m₀).mapIso j' ≪≫ i
  let θ : fEtObj (H.obj EU) ⟶ fEtObj Q := (Scheme.etaleYonedaFullyFaithful _).preimage i₂.hom
  let θ' : fEtObj Q ⟶ fEtObj (H.obj EU) := (Scheme.etaleYonedaFullyFaithful _).preimage i₂.inv
  have hθ : θ' ≫ θ = 𝟙 _ := (Scheme.etaleYonedaFullyFaithful _).map_injective (by
    rw [Functor.map_comp, Functor.FullyFaithful.map_preimage, Functor.FullyFaithful.map_preimage, Iso.inv_hom_id, CategoryTheory.Functor.map_id])
  let T : H.obj EU ⟶ Q := MorphismProperty.Over.homMk θ.left (MorphismProperty.Over.w θ) trivial
  let T' : Q ⟶ H.obj EU := MorphismProperty.Over.homMk θ'.left (MorphismProperty.Over.w θ') trivial
  have hT : T' ≫ T = 𝟙 _ := MorphismProperty.Over.Hom.ext (congrArg (fun r : fEtObj Q ⟶ fEtObj Q ↦ r.left) hθ)
  have hTq (z : F.obj Q) : F.map T (F.map T' z) = z := by
    have h₁ := congr($(congrArg F.map hT) z)
    rwa [Functor.map_comp, CategoryTheory.Functor.map_id, FintypeCat.comp_apply] at h₁
  rw [← hTq (γ • q), ← mulAction_naturality F γ T' q, hfix, hTq]

include hY sq₀ in
/-- **XIII 2.10, tame**: the kernel of `π₁(U₀) → π₁^tame(U₀)` is the inverse image of the kernel of `π₁(U) → π₁^tame(U)`. So `π₁^tame(U₀) → π₁^tame(U)` is injective, and if `f` is
smooth it is an isomorphism (`exists_inv_mul_mem_tameKernel`, with `exists_section_of_tame`). -/
theorem tameKernel_eq_comap_closedFibre {Ω : Type u} [Field Ω] [IsSepClosed Ω] (ξ : Spec (.of Ω) ⟶ (e₀ ⁻¹ᵁ U : Scheme.{u})) :
    tameKernel f₀ (e₀ ⁻¹ᵁ U) ξ = (tameKernel f U (ξ ≫ e₀ ∣_ U)).comap (etaleFundamentalGroup.map Ω (e₀ ∣_ U) ξ) :=
  le_antisymm (tameKernel_le_comap hY sq₀ ξ) (comap_tameKernel_le hY sq₀ ξ)

end Closed

end SGA.SGA1.ExposeXIII
