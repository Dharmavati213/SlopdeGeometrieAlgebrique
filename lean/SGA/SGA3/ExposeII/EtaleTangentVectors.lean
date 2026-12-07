/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.GroupScheme.LieScheme
import SGA.SGA1.ExposeI.Fundamental

/-!
# SGA 3, Exposé II, 3.7.1: tangent vectors and étale morphisms

* `isClosedImmersion_zero`, `surjective_zero`: the zero section `T ⟶ I_T(M)` is a closed immersion, and
  it is surjective.
* `push_bijective_of_etale`: if `f : X ⟶ Y` is étale, the tangent vectors of `X` at a point `x` are the
  same as the tangent vectors of `Y` at `f(x)`.
-/

universe u

open CategoryTheory Limits Opposite AlgebraicGeometry SquareZero

namespace SGA.SGA3.ExposeII

variable {S : Scheme.{u}} (T : Over S) (M : Type u) [AddCommGroup M]
  [Module ((structureRing S).obj (op T)) M]

/-- The ring homomorphism `Γ(T) ⊕ M → Γ(T)` of the zero section. -/
noncomputable abbrev zeroRingHom :
    SquareZeroRing ((structureRing S).obj (op T)) M →+* (structureRing S).obj (op T) :=
  SquareZeroRing.lift (res (structureRing S) (𝟙 T)) (0 : M →+ _) (by simp) (by simp)

lemma zeroRingHom_inl (a : (structureRing S).obj (op T)) :
    zeroRingHom T M (SquareZeroRing.inl _ M a) = a := by
  rw [zeroRingHom, SquareZeroRing.lift_inl, res_id]

lemma zeroRingHom_surjective : Function.Surjective (zeroRingHom T M) :=
  fun a ↦ ⟨_, zeroRingHom_inl T M a⟩

lemma mul_self_eq_zero_of_mem_ker {x : SquareZeroRing ((structureRing S).obj (op T)) M}
    (hx : zeroRingHom T M x = 0) : x * x = 0 := by
  have h : SquareZeroRing.fst x = 0 := by
    rw [← SquareZeroRing.eq_add x, map_add, zeroRingHom_inl, zeroRingHom,
      SquareZeroRing.lift_inr] at hx
    simpa using hx
  rw [← SquareZeroRing.eq_add x, h, map_zero, zero_add, SquareZeroRing.inr_mul_inr]

/-- The closed immersion `Spec Γ(T) ⟶ Spec(Γ(T) ⊕ M)`. -/
noncomputable def specZero : Spec Γ(T.left, ⊤) ⟶ Spec (SquareZeroScheme.ring T M) :=
  Spec.map (CommRingCat.ofHom (zeroRingHom T M))

instance : IsClosedImmersion (specZero T M) :=
  IsClosedImmersion.spec_of_surjective (CommRingCat.ofHom (zeroRingHom T M))
    (zeroRingHom_surjective T M)

instance : Surjective (specZero T M) := by
  refine ⟨fun x ↦ ?_⟩
  have hx : x ∈ Set.range (PrimeSpectrum.comap (zeroRingHom T M)) := by
    rw [range_comap_of_surjective _ _ (zeroRingHom_surjective T M)]
    intro a ha
    have h := mul_self_eq_zero_of_mem_ker T M (x := a) ha
    exact (or_self_iff.mp (x.2.mem_or_mem (h ▸ x.asIdeal.zero_mem)))
  exact hx

/-- The zero section `T ⟶ I_T(M)` is the base change of `Spec Γ(T) ⟶ Spec(Γ(T) ⊕ M)`. -/
lemma isPullback_zero : IsPullback (zero (structureRing S) T M).left T.left.toSpecΓ
    (SquareZeroScheme.toSpec T M) (specZero T M) := by
  have hr : IsPullback (SquareZeroScheme.proj T M).left (SquareZeroScheme.toSpec T M)
      T.left.toSpecΓ (SquareZeroScheme.specMap T M) :=
    IsPullback.of_hasPullback T.left.toSpecΓ (SquareZeroScheme.specMap T M)
  have hsq : (zero (structureRing S) T M).left ≫ SquareZeroScheme.toSpec T M =
      T.left.toSpecΓ ≫ specZero T M :=
    pullback.lift_snd _ _ _
  have hz : (zero (structureRing S) T M).left ≫ (SquareZeroScheme.proj T M).left = 𝟙 _ :=
    congrArg (fun f ↦ f.left) (zero_ρ (structureRing S) T M)
  have hs : specZero T M ≫ SquareZeroScheme.specMap T M = 𝟙 _ := by
    rw [specZero, ← Spec.map_comp, ← Spec.map_id]
    refine congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext fun a ↦ ?_))
    exact zeroRingHom_inl T M a
  refine IsPullback.of_right ?_ hsq hr
  rw [hz, hs]
  exact IsPullback.of_horiz_isIso ⟨by rw [Category.id_comp, Category.comp_id]⟩

/-- The zero section `T ⟶ I_T(M)` is a closed immersion. -/
theorem isClosedImmersion_zero : IsClosedImmersion (zero (structureRing S) T M).left := by
  exact MorphismProperty.of_isPullback (P := @IsClosedImmersion) (isPullback_zero T M).flip
    inferInstance

/-- The zero section `T ⟶ I_T(M)` is surjective. -/
theorem surjective_zero : Surjective (zero (structureRing S) T M).left := by
  exact MorphismProperty.of_isPullback (P := @Surjective) (isPullback_zero T M).flip inferInstance

variable {T M}

/-- II.3.7.1: let `f : X ⟶ Y` be an étale morphism of schemes over `S`. The tangent vectors of `X` at a
point `x` with values in `T` are the same as the tangent vectors of `Y` at `f(x)`. SGA says: the square
of tangent bundles is cartesian. SGA assumes that `M` is free of finite type; this is not needed. -/
theorem push_bijective_of_etale {X Y : Over S} (f : X ⟶ Y) [Etale f.left] (x : T ⟶ X) :
    Function.Bijective (TangentAt.push (O := structureRing S) (M := M) (yoneda.map f)
      (x := (x : (yoneda.obj X).obj (op T)))) := by
  have := isClosedImmersion_zero T M
  have := surjective_zero T M
  have key : ∀ v : TangentAt (structureRing S) (yoneda.obj Y) ((yoneda.map f).app (op T) x) M,
      ∃! φ : (I (structureRing S) T M).left ⟶ X.left,
        (zero (structureRing S) T M).left ≫ φ = x.left ∧ φ ≫ f.left =
          (show I (structureRing S) T M ⟶ Y from v.1).left := by
    intro v
    refine SGA1.ExposeI.existsUnique_lift_of_etale f.left
      (zero (structureRing S) T M).left _ x.left ?_
    have hv : zero (structureRing S) T M ≫ (show I (structureRing S) T M ⟶ Y from v.1) = x ≫ f := v.2
    exact (congrArg (fun g ↦ g.left) hv).symm
  refine ⟨fun v w h ↦ ?_, fun v ↦ ?_⟩
  · obtain ⟨φ, _, hφ⟩ := key (TangentAt.push (yoneda.map f) w)
    have hv : (zero (structureRing S) T M) ≫ (show I (structureRing S) T M ⟶ X from v.1) = x := v.2
    have hw : (zero (structureRing S) T M) ≫ (show I (structureRing S) T M ⟶ X from w.1) = x := w.2
    have h' : (show I (structureRing S) T M ⟶ X from v.1) ≫ f =
        (show I (structureRing S) T M ⟶ X from w.1) ≫ f := congrArg Subtype.val h
    refine TangentAt.ext (Over.OverMorphism.ext ?_)
    refine (hφ (show I (structureRing S) T M ⟶ X from v.1).left ⟨?_, ?_⟩).trans
      (hφ (show I (structureRing S) T M ⟶ X from w.1).left ⟨?_, rfl⟩).symm
    · exact congrArg (fun g ↦ g.left) hv
    · exact congrArg (fun g ↦ g.left) h'
    · exact congrArg (fun g ↦ g.left) hw
  · obtain ⟨φ, ⟨h₁, h₂⟩, _⟩ := key v
    have hφ : φ ≫ X.hom = (I (structureRing S) T M).hom := by
      rw [← Over.w f, ← Category.assoc, h₂, Over.w]
    refine ⟨⟨(Over.homMk φ hφ : I (structureRing S) T M ⟶ X), Over.OverMorphism.ext h₁⟩, ?_⟩
    exact TangentAt.ext (Over.OverMorphism.ext h₂)

end SGA.SGA3.ExposeII
