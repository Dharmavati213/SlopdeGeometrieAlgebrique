/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import Mathlib.AlgebraicGeometry.Sites.EtalePoint
import SGA.Foundations.Fields.GeometricallyConnected
import SGA.SGA1.ExposeXI.FreeProductFibres
import SGA.SGA1.ExposeXI.KummerAction

/-!
# SGA 1, XI.3 and X.2.5: Zariski's example, where `f` is flat

Let `k` be an algebraically closed field, `n` an integer that is not zero in `k`, and `V` a proper
`k`-scheme with a connected covering `V' ⟶ V` that is a quotient by a free action of `μ_n(k)`. Let `R`
be a `k`-algebra, `t ∈ R`, and let `X` be the quotient of `V' ×_k Spec R[s]/(sⁿ - t)` by `μ_n(k)`, which
acts on both factors. The morphism `f : X ⟶ Spec R` is proper and flat, its fibres are geometrically
connected, and `X' = V' ×_k Spec R[s]/(sⁿ - t)` is a covering of `X`. If `R = k[t]`, then `X` is smooth
over `k` as soon as `V'` is.

* Over a geometric point where `t` is not zero, the fibre of `f` is `V'`, and the covering has a section.
* Over a point where `t = 0`, the fibre contains `V`, and the covering restricts to `V' ⟶ V`.
* So the covering does not come from a covering of `Spec R`, although it is trivial on the geometric
  fibres where `t` is not zero: X.1.3, X.1.4 and X.2.4 fail, if one replaces "separable" by "flat".

SGA takes for `f` a rational function on a surface. Our example is easier: for `V'` one can take an
elliptic curve, or the Fermat surface with the action described in SGA.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry Polynomial

namespace SGA.SGA1.ExposeXI.ZariskiExample

open ExposeV FreeProduct KummerAction

variable {k : Type u} [Field k] {V' V : Scheme.{u}} (v : V ⟶ Spec (.of k)) {q : V' ⟶ V}
  (R : Type u) [CommRing R] [Algebra k R] {n : ℕ} (t : R)
  {T : rootsOfUnity n k → (V' ⟶ V')} (hT : IsRightAction T) (hTq : ∀ ζ, T ζ ≫ q = q)

/-- The structure morphism of `Spec R`. -/
noncomputable abbrev baseToSpec : Spec (.of R) ⟶ Spec (.of k) :=
  Spec.map (CommRingCat.ofHom (algebraMap k R))

variable [NeZero n] [IsFinite q]

instance : IsFinite (cover R n t) :=
  (IsFinite.SpecMap_iff _).mpr (RingHom.finite_algebraMap.mpr inferInstance)

instance : Flat (cover R n t) :=
  Flat.SpecMap_iff.mpr (RingHom.flat_algebraMap_iff.mpr inferInstance)

instance : Surjective (cover R n t) :=
  ⟨PrimeSpectrum.comap_surjective_of_faithfullyFlat (A := R) (B := KummerAlgebra R n t)⟩

/-- The scheme `X`. -/
noncomputable abbrev total : Scheme.{u} :=
  FreeProduct.total v (baseToSpec (k := k) R) hTq (act_cover n t)

variable (q n) in
/-- The covering `X'` of `X`. -/
noncomputable abbrev covering : Scheme.{u} := prod v (baseToSpec (k := k) R) q (cover R n t)

/-- The morphism `X' ⟶ X`. -/
noncomputable abbrev coveringMap : covering v q R n t ⟶ total v R t hTq :=
  proj v (baseToSpec (k := k) R) hTq (act_cover n t)

/-- The morphism `f : X ⟶ Spec R`. -/
noncomputable abbrev toSpec : total v R t hTq ⟶ Spec (.of R) :=
  toBase v (baseToSpec (k := k) R) hTq (act_cover n t)

variable {v R t}

instance finite_rootsOfUnity_of_neZero : Finite (rootsOfUnity n k) := inferInstance

section Properties

variable (hfree : ∀ x ζ, ζ ∈ inertiaGroup T x → ζ = 1)

include hT hfree

/-- XI.3: the morphism `f` is proper. -/
theorem isProper_toSpec [IsProper v] : IsProper (toSpec v R t hTq) :=
  isProper_toBase hT hTq (isRightAction_act n t) (act_cover n t) hfree

/-- XI.3: the morphism `f` is flat. -/
theorem flat_toSpec : Flat (toSpec v R t hTq) :=
  flat_toBase hT hTq (isRightAction_act n t) (act_cover n t) hfree

/-- XI.3: `X' ⟶ X` is étale. -/
theorem etale_coveringMap : Etale (coveringMap v R t hTq) :=
  etale_proj hT hTq (isRightAction_act n t) (act_cover n t) hfree

/-- XI.3: `X` is smooth over `k` if `V'` and `Spec R[s]/(sⁿ - t)` are. -/
theorem smooth_toSpec_comp [Smooth (q ≫ v)] [Smooth (cover R n t ≫ baseToSpec (k := k) R)] :
    Smooth (toSpec v R t hTq ≫ baseToSpec (k := k) R) :=
  smooth_toBase_comp hT hTq (isRightAction_act n t) (act_cover n t) hfree

end Properties

include hT in
/-- XI.3: the fibres of `f` are geometrically connected. -/
theorem geometricallyConnected_toSpec [IsAlgClosed k] [NeZero (n : k)] [ConnectedSpace V'] :
    GeometricallyConnected (toSpec v R t hTq) := by
  have : GeometricallyConnected (q ≫ v) := geometricallyConnected_of_isAlgClosed (q ≫ v)
  exact geometricallyConnected_toBase hT hTq (isRightAction_act n t) (act_cover n t)
    fun Ω _ z z' h ↦ exists_comp_act_eq z z' h

omit [NeZero n] [IsFinite q] in
/-- XI.3: `X'` is connected if `V'` and `Spec R[s]/(sⁿ - t)` are. -/
theorem connectedSpace_covering [IsAlgClosed k] [ConnectedSpace V']
    [ConnectedSpace (Spec (.of (KummerAlgebra R n t)))] : ConnectedSpace (covering v q R n t) := by
  have : GeometricallyConnected (q ≫ v) := geometricallyConnected_of_isAlgClosed (q ≫ v)
  exact GeometricallyConnected.connectedSpace (pullback.snd (q ≫ v) _)
    (pullback.snd (q ≫ v) (cover R n t ≫ baseToSpec (k := k) R)).isOpenMap

include hT in
/-- XI.3: at a geometric point where `t` is not zero, the fibre of `f` is the base change of `V'`, and
the covering `X' ⟶ X` has a section over this fibre. -/
theorem exists_isIso_and_section [IsAlgClosed k] [NeZero (n : k)]
    (hfree : ∀ x ζ, ζ ∈ inertiaGroup T x → ζ = 1) {K : Type u} [Field K] [IsAlgClosed K]
    (τ : R →+* K) (hτ : τ t ≠ 0) :
    Nonempty (pullback (toSpec v R t hTq) (Spec.map (CommRingCat.ofHom τ)) ≅
      pullback (q ≫ v) (Spec.map (CommRingCat.ofHom (τ.comp (algebraMap k R))))) ∧
    ∃ s : pullback (toSpec v R t hTq) (Spec.map (CommRingCat.ofHom τ)) ⟶ covering v q R n t,
      s ≫ coveringMap v R t hTq = pullback.fst _ _ := by
  let b := baseToSpec (k := k) R
  let τ' : Spec (.of K) ⟶ Spec (.of R) := Spec.map (CommRingCat.ofHom τ)
  obtain ⟨s, hs⟩ := exists_lift_of_isFinite (cover R n t) τ'
  have hnK : (n : K) ≠ 0 := by
    have h := (map_ne_zero_iff _ (τ.comp (algebraMap k R)).injective).mpr (NeZero.ne (n : k))
    rwa [map_natCast] at h
  have : Etale (pullback.snd (cover R n t) τ') := etale_pullback_snd n t hnK τ hτ
  have hiso := isIso_fibreMap (v := v) (b := b) hT hTq (isRightAction_act n t) (act_cover n t)
    τ' s hs hfree (fun Ω _ z z' h ↦ exists_comp_act_eq z z' h) fun Ω _ κ ζ h ↦ by
      refine eq_one_of_comp_act_eq (κ ≫ s) ?_ (NeZero.ne n) ζ (by rw [Category.assoc, h])
      have h₁ : baseHom (κ ≫ s) = (Spec.preimage κ).hom.comp τ := by
        obtain ⟨κ, rfl⟩ := Spec.map_surjective κ
        rw [baseHom, Category.assoc, hs, ← Spec.map_comp, Spec.preimage_map, Spec.preimage_map]
        rfl
      rw [h₁, RingHom.comp_apply]
      exact (map_ne_zero_iff _ (Spec.preimage κ).hom.injective).mpr hτ
  let e := asIso (fibreMap v b hTq (act_cover n t) τ' s hs)
  have h₁ : s ≫ cover R n t ≫ b = Spec.map (CommRingCat.ofHom (τ.comp (algebraMap k R))) := by
    rw [← Category.assoc, hs, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
  refine ⟨⟨e.symm ≪≫ pullback.congrHom rfl h₁⟩,
    e.inv ≫ fibreCoverToProd v b q (cover R n t) s, ?_⟩
  · rw [Category.assoc, Iso.inv_comp_eq]
    exact (fibreMap_fst hTq (act_cover n t) τ' s hs).symm

section Special

variable (ε : R →ₐ[k] k) (hε : ε t = 0) (hq : IsQuotient T q)

lemma origin_comp : origin n t ε hε (NeZero.ne n) ≫ cover R n t ≫ baseToSpec (k := k) R = 𝟙 _ := by
  rw [← Category.assoc, origin_cover, ← Spec.map_comp, ← CommRingCat.ofHom_comp, AlgHom.comp_algebraMap]
  exact Spec.map_id _

/-- The morphism `V ⟶ X` into the fibre over a point where `t = 0`. -/
noncomputable def specialFibre : V ⟶ total v R t hTq :=
  special v (baseToSpec (k := k) R) hTq (act_cover n t) (origin n t ε hε (NeZero.ne n))
    (origin_comp ε hε) (origin_act n t ε hε (NeZero.ne n)) hq

/-- XI.3: `V ⟶ X` lies in the fibre of `f` over a point where `t = 0`. -/
theorem specialFibre_toSpec : specialFibre hTq ε hε hq ≫ toSpec v R t hTq =
    v ≫ Spec.map (CommRingCat.ofHom (ε : R →+* k)) := by
  rw [specialFibre, special_toBase, origin_cover]

include hT in
/-- XI.3: the covering `X' ⟶ X` restricts to `V' ⟶ V`. -/
theorem exists_isPullback_specialFibre (hfree : ∀ x ζ, ζ ∈ inertiaGroup T x → ζ = 1)
    (hsec : ∀ U, SectionsAreInvariant T q hTq U) : ∃ i : V' ⟶ covering v q R n t,
      IsPullback i q (coveringMap v R t hTq) (specialFibre hTq ε hε hq) :=
  ⟨_, isPullback_special hT hTq (isRightAction_act n t) (act_cover n t) _ (origin_comp ε hε)
    (origin_act n t ε hε (NeZero.ne n)) hq hfree hsec⟩

include hT in
/-- XI.3: the covering `X' ⟶ X` has no section over the fibre where `t = 0`: it has none over `V`. -/
theorem not_exists_section_specialFibre [ConnectedSpace V'] [Nontrivial (rootsOfUnity n k)]
    (hfree : ∀ x ζ, ζ ∈ inertiaGroup T x → ζ = 1)
    (hsec : ∀ U, SectionsAreInvariant T q hTq U) : ¬ ∃ s : V ⟶ covering v q R n t,
      s ≫ coveringMap v R t hTq = specialFibre hTq ε hε hq := by
  rintro ⟨s, hs⟩
  obtain ⟨i, hi⟩ := exists_isPullback_specialFibre (v := v) hT hTq ε hε hq hfree hsec
  exact not_exists_section hT hTq hfree hsec ⟨hi.lift s (𝟙 V) (by rw [hs, Category.id_comp]),
    hi.lift_snd _ _ _⟩

include hT hε hq in
/-- XI.3: the covering `X' ⟶ X` does not come from a covering of `Spec R`. -/
theorem not_exists_iso_pullback [IsSepClosed k] [ConnectedSpace V'] [Nontrivial (rootsOfUnity n k)]
    (hfree : ∀ x ζ, ζ ∈ inertiaGroup T x → ζ = 1)
    (hsec : ∀ U, SectionsAreInvariant T q hTq U) :
    ¬ ∃ (Y' : Scheme.{u}) (y : Y' ⟶ Spec (.of R)) (_ : IsFinite y) (_ : Etale y)
      (φ : covering v q R n t ≅ pullback y (toSpec v R t hTq)),
      φ.hom ≫ pullback.snd _ _ = coveringMap v R t hTq := by
  rintro ⟨Y', y, _, _, φ, hφ⟩
  let β : Spec (.of k) ⟶ Spec (.of R) := Spec.map (CommRingCat.ofHom (ε : R →+* k))
  let V₀ := specialFibre (v := v) hTq ε hε hq
  obtain ⟨i, hi⟩ := exists_isPullback_specialFibre (v := v) hT hTq ε hε hq hfree hsec
  -- a point of `Y'` over the point where `t = 0`
  obtain ⟨z⟩ : Nonempty ↥(pullback y β) := by
    let x' : V' := Classical.arbitrary V'
    let y' : Y' := pullback.fst y _ (φ.hom (i x'))
    have h₁ : y y' = β ((q ≫ v) x') := by
      have h : i ≫ φ.hom ≫ pullback.fst _ _ ≫ y = q ≫ v ≫ β := by
        rw [pullback.condition, reassoc_of% hφ, reassoc_of% hi.w, specialFibre_toSpec]
      have h₂ := congr($h x')
      simpa only [Scheme.Hom.comp_apply] using h₂
    exact ⟨(Scheme.Pullback.exists_preimage_pullback (f := y) (g := β) y' _ h₁).choose⟩
  obtain ⟨σ, hσ, -⟩ := Scheme.exists_fac_of_etale_of_isSepClosed (pullback.snd y β) (𝟙 _) z
    (Subsingleton.elim (α := PrimeSpectrum k) _ _)
  have hσ' : (σ ≫ pullback.fst y β) ≫ y = β := by
    rw [Category.assoc, pullback.condition, reassoc_of% hσ]
  refine not_exists_section_specialFibre (v := v) hT hTq ε hε hq hfree hsec
    ⟨pullback.lift (v ≫ σ ≫ pullback.fst y β) V₀ ?_ ≫ φ.inv, ?_⟩
  · rw [Category.assoc, hσ', specialFibre_toSpec]
  · rw [← hφ, Category.assoc, Iso.inv_hom_id_assoc, pullback.lift_snd]

end Special

end SGA.SGA1.ExposeXI.ZariskiExample
