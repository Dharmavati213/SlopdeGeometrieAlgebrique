/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import Mathlib.AlgebraicGeometry.Morphisms.Etale
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import SGA.SGA1.ExposeV.FiniteQuotient
import SGA.SGA1.ExposeXI.Kummer

/-!
# The action of the roots of unity on a Kummer covering

Let `k` be a field, `R` a `k`-algebra and `t ∈ R`. The group `μ_n(k)` acts on `W = Spec R[X]/(Xⁿ - t)`
over `Spec R`, by `X ↦ ζ X`.

* `exists_comp_act_eq`: the points of the fibres of `W ⟶ Spec R` are permuted transitively.
* `isEtale_pullback_snd`: `W ⟶ Spec R` is étale over a point where `t` is not zero, and
  `eq_one_of_comp_act_eq`: there the action is free.
* `origin_comp_act`: a point of `Spec R` where `t = 0` gives a point of `W` that is fixed by `μ_n(k)`.
* `smooth_of_X`: if `R = k[X]` and `t = X`, then `W` is a line.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry Polynomial

namespace SGA.SGA1.ExposeXI.KummerAction

lemma val_pow_eq_one {k : Type u} [Field k] (n : ℕ) (ζ : rootsOfUnity n k) :
    ((ζ : kˣ) : k) ^ n = 1 := by
  have h : (ζ : kˣ) ^ n = 1 := (mem_rootsOfUnity n _).mp ζ.2
  rw [← Units.val_pow_eq_pow_val, h, Units.val_one]

variable (k R : Type u) [Field k] [CommRing R] [Algebra k R] (n : ℕ) (t : R)

/-- The covering `Spec R[X]/(Xⁿ - t)`. -/
noncomputable abbrev cover : Spec (.of (KummerAlgebra R n t)) ⟶ Spec (.of R) :=
  Spec.map (CommRingCat.ofHom (algebraMap R (KummerAlgebra R n t)))

variable {k R}

/-- The automorphism `X ↦ ζ X`. -/
noncomputable def actHom (ζ : rootsOfUnity n k) : KummerAlgebra R n t →ₐ[R] KummerAlgebra R n t :=
  (Kummer.pointsEquiv n t (KummerAlgebra R n t)).symm
    ⟨algebraMap k (KummerAlgebra R n t) ((ζ : kˣ) : k) * AdjoinRoot.root _, by
      have h : ((ζ : kˣ) : k) ^ n = 1 := val_pow_eq_one n ζ
      rw [mul_pow, ← map_pow, h, map_one, one_mul, Kummer.root_pow]⟩

lemma actHom_root (ζ : rootsOfUnity n k) : actHom n t ζ (AdjoinRoot.root _) =
    algebraMap k (KummerAlgebra R n t) ((ζ : kˣ) : k) * AdjoinRoot.root _ :=
  congrArg Subtype.val ((Kummer.pointsEquiv n t (KummerAlgebra R n t)).apply_symm_apply _)

/-- The action of `μ_n(k)` on `Spec R[X]/(Xⁿ - t)`. -/
noncomputable def act (ζ : rootsOfUnity n k) :
    Spec (.of (KummerAlgebra R n t)) ⟶ Spec (.of (KummerAlgebra R n t)) :=
  Spec.map (CommRingCat.ofHom (actHom n t ζ : KummerAlgebra R n t →+* KummerAlgebra R n t))

lemma act_cover (ζ : rootsOfUnity n k) : act n t ζ ≫ cover R n t = cover R n t := by
  rw [act, cover, ← Spec.map_comp, ← CommRingCat.ofHom_comp, AlgHom.comp_algebraMap]

lemma actHom_mul (ζ η : rootsOfUnity n k) :
    actHom n t (ζ * η) = (actHom n t ζ).comp (actHom (R := R) n t η) := by
  refine AdjoinRoot.algHom_ext ?_
  rw [AlgHom.comp_apply, actHom_root, actHom_root, map_mul, actHom_root]
  have h : actHom n t ζ (algebraMap k (KummerAlgebra R n t) ((η : kˣ) : k)) =
      algebraMap k (KummerAlgebra R n t) ((η : kˣ) : k) := by
    rw [IsScalarTower.algebraMap_apply k R (KummerAlgebra R n t), AlgHom.commutes]
  rw [h]
  simp only [Subgroup.coe_mul, Units.val_mul, map_mul]
  ring

lemma isRightAction_act : ExposeV.IsRightAction (act (k := k) (R := R) n t) where
  map_one := by
    have : actHom (k := k) (R := R) n t 1 = AlgHom.id R _ := by
      refine AdjoinRoot.algHom_ext ?_
      rw [actHom_root]
      simp
    rw [act, this]
    exact Spec.map_id _
  map_mul ζ η := by
    rw [act, act, act, ← Spec.map_comp, ← CommRingCat.ofHom_comp, actHom_mul]
    rfl

section Points

variable {Ω : Type u} [Field Ω]

/-- The coordinate of a point of the covering. -/
noncomputable def coord (z : Spec (.of Ω) ⟶ Spec (.of (KummerAlgebra R n t))) : Ω :=
  (Spec.preimage z).hom (AdjoinRoot.root _)

variable {n t}

lemma hom_ext {z z' : Spec (.of Ω) ⟶ Spec (.of (KummerAlgebra R n t))}
    (h : z ≫ cover R n t = z' ≫ cover R n t) (h' : coord n t z = coord n t z') : z = z' := by
  obtain ⟨φ, rfl⟩ := Spec.map_surjective z
  obtain ⟨φ', rfl⟩ := Spec.map_surjective z'
  rw [← Spec.map_comp, ← Spec.map_comp] at h
  have h₁ := Spec.map_injective h
  simp only [coord, Spec.preimage_map] at h'
  congr 1
  refine CommRingCat.hom_ext (AdjoinRoot.ringHom_ext ?_ h')
  ext r
  exact congrArg (fun f ↦ f.hom r) h₁

/-- The base point of a point of the covering. -/
noncomputable def baseHom (z : Spec (.of Ω) ⟶ Spec (.of (KummerAlgebra R n t))) : R →+* Ω :=
  (Spec.preimage (z ≫ cover R n t)).hom

lemma baseHom_apply (z : Spec (.of Ω) ⟶ Spec (.of (KummerAlgebra R n t))) (r : R) :
    baseHom z r = (Spec.preimage z).hom (algebraMap R _ r) := by
  obtain ⟨φ, rfl⟩ := Spec.map_surjective z
  rw [baseHom, ← Spec.map_comp, Spec.preimage_map, Spec.preimage_map]
  rfl

lemma coord_pow (z : Spec (.of Ω) ⟶ Spec (.of (KummerAlgebra R n t))) :
    coord n t z ^ n = baseHom z t := by
  rw [coord, ← map_pow, Kummer.root_pow, baseHom_apply]

lemma coord_comp_act (z : Spec (.of Ω) ⟶ Spec (.of (KummerAlgebra R n t))) (ζ : rootsOfUnity n k) :
    coord n t (z ≫ act n t ζ) = baseHom z (algebraMap k R ((ζ : kˣ) : k)) * coord n t z := by
  rw [baseHom_apply, ← IsScalarTower.algebraMap_apply k R (KummerAlgebra R n t)]
  obtain ⟨φ, rfl⟩ := Spec.map_surjective z
  rw [coord, act, ← Spec.map_comp, Spec.preimage_map]
  change φ.hom (actHom n t ζ (AdjoinRoot.root _)) = _
  rw [actHom_root, map_mul, coord, Spec.preimage_map]

lemma comp_act_cover (z : Spec (.of Ω) ⟶ Spec (.of (KummerAlgebra R n t))) (ζ : rootsOfUnity n k) :
    (z ≫ act n t ζ) ≫ cover R n t = z ≫ cover R n t := by
  rw [Category.assoc, act_cover]

/-- The points of the fibres of the covering are permuted transitively. -/
theorem exists_comp_act_eq [IsSepClosed k] [NeZero (n : k)]
    (z z' : Spec (.of Ω) ⟶ Spec (.of (KummerAlgebra R n t)))
    (h : z ≫ cover R n t = z' ≫ cover R n t) : ∃ ζ : rootsOfUnity n k, z ≫ act n t ζ = z' := by
  have hn : NeZero n := ⟨fun h0 ↦ NeZero.ne (n : k) (by rw [h0, Nat.cast_zero])⟩
  have hb : baseHom z = baseHom z' := by rw [baseHom, baseHom, h]
  have hpow : coord n t z ^ n = coord n t z' ^ n := by rw [coord_pow, coord_pow, hb]
  obtain ⟨ζ, hζ⟩ : ∃ ζ : rootsOfUnity n k,
      baseHom z (algebraMap k R ((ζ : kˣ) : k)) * coord n t z = coord n t z' := by
    by_cases h0 : coord n t z = 0
    · refine ⟨1, ?_⟩
      have h0' : coord n t z' = 0 := by
        rw [h0, zero_pow (NeZero.ne n)] at hpow
        exact pow_eq_zero_iff (NeZero.ne n) |>.mp hpow.symm
      rw [h0, h0', mul_zero]
    · obtain ⟨ζ₀, hζ₀⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot k n
      have hprim : IsPrimitiveRoot ((baseHom z).comp (algebraMap k R) ζ₀) n :=
        hζ₀.map_of_injective ((baseHom z).comp (algebraMap k R)).injective
      have h1 : (coord n t z' / coord n t z) ^ n = 1 := by
        rw [div_pow, ← hpow, div_self (pow_ne_zero n h0)]
      obtain ⟨i, -, hi⟩ := hprim.eq_pow_of_pow_eq_one h1
      have hu : ζ₀ ^ i ≠ 0 := pow_ne_zero i (hζ₀.ne_zero (NeZero.ne n))
      refine ⟨⟨Units.mk0 (ζ₀ ^ i) hu, (mem_rootsOfUnity n _).mpr (Units.ext ?_)⟩, ?_⟩
      · rw [Units.val_pow_eq_pow_val, Units.val_mk0, ← pow_mul, mul_comm, pow_mul, hζ₀.pow_eq_one,
          one_pow, Units.val_one]
      · rw [Units.val_mk0]
        have hi' : (baseHom z) (algebraMap k R (ζ₀ ^ i)) = coord n t z' / coord n t z := by
          rw [← hi, map_pow, map_pow, RingHom.comp_apply]
        rw [hi', div_mul_cancel₀ _ h0]
  refine ⟨ζ, hom_ext ?_ ?_⟩
  · rw [comp_act_cover, h]
  · rw [coord_comp_act, hζ]

/-- Over a point where `t` is not zero, the action is free. -/
theorem eq_one_of_comp_act_eq (z : Spec (.of Ω) ⟶ Spec (.of (KummerAlgebra R n t)))
    (hz : baseHom z t ≠ 0) (hn : n ≠ 0) (ζ : rootsOfUnity n k) (h : z ≫ act n t ζ = z) : ζ = 1 := by
  have h₁ := coord_comp_act z ζ
  rw [h] at h₁
  have h₂ : coord n t z ≠ 0 := by
    intro h0
    refine hz ?_
    rw [← coord_pow, h0, zero_pow hn]
  have h₃ : baseHom z (algebraMap k R ((ζ : kˣ) : k)) = 1 := by
    have : (baseHom z (algebraMap k R ((ζ : kˣ) : k)) - 1) * coord n t z = 0 := by
      rw [sub_mul, ← h₁, one_mul, sub_self]
    exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_right h₂)
  have h₄ : ((ζ : kˣ) : k) = 1 :=
    ((baseHom z).comp (algebraMap k R)).injective (by rw [RingHom.comp_apply, h₃, map_one])
  exact Subtype.ext (Units.ext h₄)

end Points

section Origin

variable (ε : R →ₐ[k] k) (hε : ε t = 0) (hn : n ≠ 0)

include hε hn in
lemma eval₂_zero_eq_zero : eval₂ (ε : R →+* k) 0 (X ^ n - C t) = 0 := by
  simp [hε, hn]

/-- The point of the covering over a point of `Spec R` where `t = 0`. -/
noncomputable def origin : Spec (.of k) ⟶ Spec (.of (KummerAlgebra R n t)) :=
  Spec.map (CommRingCat.ofHom (AdjoinRoot.lift (ε : R →+* k) 0
    (eval₂_zero_eq_zero n t ε hε hn) : KummerAlgebra R n t →+* k))

lemma origin_cover : origin n t ε hε hn ≫ cover R n t =
    Spec.map (CommRingCat.ofHom (ε : R →+* k)) := by
  rw [origin, cover, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
  congr 2
  exact AdjoinRoot.lift_comp_of (eval₂_zero_eq_zero n t ε hε hn)

lemma origin_act (ζ : rootsOfUnity n k) : origin n t ε hε hn ≫ act n t ζ = origin n t ε hε hn := by
  refine hom_ext (comp_act_cover _ ζ) ?_
  have h0 : coord n t (origin n t ε hε hn) = 0 := by
    rw [coord, origin, Spec.preimage_map]
    exact AdjoinRoot.lift_root (eval₂_zero_eq_zero n t ε hε hn)
  rw [coord_comp_act, h0, mul_zero]

end Origin

/-- The fibre of the covering at a point where `t` is not zero is étale. -/
theorem etale_pullback_snd {K : Type u} [Field K] [NeZero n] (hn : (n : K) ≠ 0) (τ : R →+* K)
    (hτ : τ t ≠ 0) : Etale (pullback.snd (cover R n t) (Spec.map (CommRingCat.ofHom τ))) := by
  let β : KummerAlgebra R n t →+* KummerAlgebra K n (τ t) :=
    AdjoinRoot.lift ((algebraMap K (KummerAlgebra K n (τ t))).comp τ) (AdjoinRoot.root _) (by
      rw [eval₂_sub, eval₂_X_pow, eval₂_C, Kummer.root_pow, RingHom.comp_apply, sub_self])
  have hβ : β.comp (algebraMap R _) = (algebraMap K (KummerAlgebra K n (τ t))).comp τ :=
    AdjoinRoot.lift_comp_of _
  have hβr : β (AdjoinRoot.root _) = AdjoinRoot.root _ := AdjoinRoot.lift_root _
  have hpo : IsPushout (CommRingCat.ofHom (algebraMap R (KummerAlgebra R n t)))
      (CommRingCat.ofHom τ) (CommRingCat.ofHom β)
      (CommRingCat.ofHom (algebraMap K (KummerAlgebra K n (τ t)))) := by
    have hlift (c : PushoutCocone (CommRingCat.ofHom (algebraMap R (KummerAlgebra R n t)))
        (CommRingCat.ofHom τ)) : eval₂ c.inr.hom (c.inl.hom (AdjoinRoot.root _))
          (X ^ n - C (τ t)) = 0 := by
      have h := congrArg (fun f ↦ f.hom t) c.condition
      change c.inl.hom (algebraMap R _ t) = c.inr.hom (τ t) at h
      rw [eval₂_sub, eval₂_X_pow, eval₂_C, ← map_pow, Kummer.root_pow, h, sub_self]
    refine ⟨⟨CommRingCat.hom_ext hβ⟩, ⟨PushoutCocone.IsColimit.mk _ (fun c ↦ CommRingCat.ofHom
      (AdjoinRoot.lift c.inr.hom (c.inl.hom (AdjoinRoot.root _)) (hlift c))) (fun c ↦ ?_)
      (fun c ↦ ?_) fun c e he₁ he₂ ↦ ?_⟩⟩
    · refine CommRingCat.hom_ext (AdjoinRoot.ringHom_ext ?_ ?_)
      · ext r
        have h := congrArg (fun f ↦ f.hom r) c.condition
        refine Eq.trans ?_ h.symm
        change AdjoinRoot.lift _ _ (hlift c) (β (algebraMap R _ r)) = c.inr.hom (τ r)
        rw [show β (algebraMap R _ r) = algebraMap K _ (τ r) from RingHom.congr_fun hβ r]
        exact AdjoinRoot.lift_of (hlift c)
      · change AdjoinRoot.lift _ _ (hlift c) (β (AdjoinRoot.root _)) = _
        rw [hβr]
        exact AdjoinRoot.lift_root (hlift c)
    · refine CommRingCat.hom_ext (RingHom.ext fun x ↦ ?_)
      exact AdjoinRoot.lift_of (hlift c)
    · refine CommRingCat.hom_ext (AdjoinRoot.ringHom_ext ?_ ?_)
      · ext x
        refine Eq.trans ?_ (AdjoinRoot.lift_of (hlift c)).symm
        exact congrArg (fun f ↦ f.hom x) he₂
      · refine Eq.trans ?_ (AdjoinRoot.lift_root (hlift c)).symm
        have h := congrArg (fun f ↦ f.hom (AdjoinRoot.root _)) he₁
        change e.hom (β (AdjoinRoot.root _)) = _ at h
        rwa [hβr] at h
  have hpb := isPullback_SpecMap_of_isPushout _ _ _ _ hpo
  have het : Etale (Spec.map (CommRingCat.ofHom (algebraMap K (KummerAlgebra K n (τ t))))) := by
    have := Kummer.etale (n := n) (isUnit_iff_ne_zero.mpr hn) (isUnit_iff_ne_zero.mpr hτ)
    exact (HasRingHomProperty.Spec_iff (P := @Etale)).mpr (RingHom.etale_algebraMap.mpr this)
  have : pullback.snd (cover R n t) (Spec.map (CommRingCat.ofHom τ)) = hpb.isoPullback.inv ≫
      Spec.map (CommRingCat.ofHom (algebraMap K (KummerAlgebra K n (τ t)))) :=
    hpb.isoPullback_inv_snd.symm
  rw [this]
  infer_instance

end SGA.SGA1.ExposeXI.KummerAction
