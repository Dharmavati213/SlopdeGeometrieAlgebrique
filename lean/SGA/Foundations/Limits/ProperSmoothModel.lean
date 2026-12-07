/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.Limits.PropertiesLimitEtale
import SGA.Foundations.Limits.PropertiesLimitProper
import SGA.Foundations.Limits.PropertiesLimitSurjective

/-!
# A proper, surjective and smooth cover over a limit comes from a finite stage

Let `S` be the limit of a diagram of schemes `E i`, and `X` a scheme over `S` which comes from a scheme `X_j` over `E j`.

* `Scheme.exists_proper_smooth_model`: let `Y ⟶ X` be proper and surjective, with `Y` smooth over `S`. Then `Y ⟶ X` comes from a proper and
  surjective morphism `Y_k ⟶ X_k`, for some `k`, with `Y_k` smooth over `E k`.

## References

* [EGA IV₃, 8.8.2 and 8.10.5][EGA4]
-/

universe u

open CategoryTheory Limits

set_option backward.isDefEq.respectTransparency false

namespace AlgebraicGeometry

variable {I : Type u} [Category.{u} I] [IsCofiltered I] {E : I ⥤ Scheme.{u}} [∀ {i j} (f : i ⟶ j), IsAffineHom (E.map f)]
  [∀ i, CompactSpace (E.obj i)] [∀ i, QuasiSeparatedSpace (E.obj i)] {c : Cone E}

/-- Let `S` be the limit of the schemes `E i`, and `X` a scheme over `S` which comes from a scheme `X_j` of finite presentation over `E j`. Let `Y ⟶ X` be
proper, surjective and of finite presentation, with `Y` smooth over `S`. For some `k`, there is a proper surjective morphism `Y_k ⟶ X_k` of finite
presentation, with `Y_k` smooth over `E k`. -/
theorem Scheme.exists_proper_smooth_model (hc : IsLimit c) {j : I} {X Xj : Scheme.{u}} (qj : Xj ⟶ E.obj j) [LocallyOfFinitePresentation qj]
    [QuasiCompact qj] [QuasiSeparated qj] {e : X ⟶ Xj} {q : X ⟶ c.pt} (h : IsPullback e q qj (c.π.app j)) {Y : Scheme.{u}} (u : Y ⟶ X) [IsProper u]
    [Surjective u] [LocallyOfFinitePresentation u] (hs : Smooth (u ≫ q)) :
    ∃ (k : I) (g : k ⟶ j) (Yk : Scheme.{u}) (uk : Yk ⟶ pullback qj (E.map g)), IsProper uk ∧ Surjective uk ∧ LocallyOfFinitePresentation uk ∧
      Smooth (uk ≫ pullback.snd qj (E.map g)) := by
  have := Scheme.compactSpace_baseChangeDiagram (E := E) qj
  have := Scheme.quasiSeparatedSpace_baseChangeDiagram (E := E) qj
  let D := Scheme.baseChangeDiagramOver E qj
  let C := Scheme.baseChangeConeOver h
  have hC : IsLimit C := Scheme.isLimitBaseChangeConeOver hc h
  let u' : Y ⟶ C.pt := u
  have hu₁ : IsProper u' := ‹IsProper u›
  have hu₂ : Surjective u' := ‹Surjective u›
  have hu₃ : LocallyOfFinitePresentation u' := ‹LocallyOfFinitePresentation u›
  -- the morphism comes from a finite stage, and is proper and surjective there
  obtain ⟨o, Yo, uo, eo, _, _, _, ho⟩ := Scheme.exists_isPullback_of_isLimit_of_locallyOfFinitePresentation hC u'
  let M₀ : Scheme.LimitModel C u' o := { obj := Yo, hom := uo, proj := eo, isPullback := ho }
  obtain ⟨o₁, g₁, hp⟩ := Scheme.properLimitStatement D C hC M₀.hom M₀.proj u' M₀.isPullback hu₁
  let M₁ := M₀.lower g₁
  have hM₁ : IsProper M₁.hom := hp
  obtain ⟨o₂, g₂, hsu⟩ := Scheme.limitDescends_surjective D C hC M₁.hom M₁.proj u' M₁.isPullback hu₂
  let M₂ := M₁.lower g₂
  have hM₂ : Surjective M₂.hom := hsu
  have hM₂' : IsProper M₂.hom := MorphismProperty.pullback_snd _ _ hM₁
  -- the morphism to the base
  let pX : D.obj o₂ ⟶ E.obj o₂.left := pullback.snd qj (E.map o₂.hom)
  let v : M₂.obj ⟶ E.obj o₂.left := M₂.hom ≫ pX
  have hX : IsPullback (C.π.app o₂) q pX (c.π.app o₂.left) := Scheme.isPullback_baseChangeCone h o₂
  have hY : IsPullback M₂.proj (u ≫ q) v (c.π.app o₂.left) := M₂.isPullback.paste_vert hX
  have hpX₁ : LocallyOfFinitePresentation pX := MorphismProperty.pullback_snd _ _ ‹_›
  have hpX₂ : QuasiCompact pX := MorphismProperty.pullback_snd _ _ ‹_›
  have hpX₃ : QuasiSeparated pX := MorphismProperty.pullback_snd _ _ ‹_›
  have hv₁ : LocallyOfFinitePresentation v := inferInstanceAs (LocallyOfFinitePresentation (M₂.hom ≫ pX))
  have hv₂ : QuasiCompact v := inferInstanceAs (QuasiCompact (M₂.hom ≫ pX))
  have hv₃ : QuasiSeparated v := inferInstanceAs (QuasiSeparated (M₂.hom ≫ pX))
  obtain ⟨k, g, hsm⟩ := Scheme.limitDescends_smooth E c hc v M₂.proj (u ≫ q) hY hs
  -- the last stage
  let x : pullback qj (E.map (g ≫ o₂.hom)) ⟶ D.obj o₂ := pullback.lift (pullback.fst _ _) (pullback.snd _ _ ≫ E.map g) (by
    rw [Category.assoc, ← E.map_comp, pullback.condition])
  have hx₁ : x ≫ pullback.fst qj (E.map o₂.hom) = pullback.fst _ _ := pullback.lift_fst _ _ _
  have hx₂ : x ≫ pX = pullback.snd _ _ ≫ E.map g := pullback.lift_snd _ _ _
  have hx : IsPullback x (pullback.snd qj (E.map (g ≫ o₂.hom))) pX (E.map g) := by
    refine IsPullback.of_right (h₁₂ := pullback.fst qj (E.map o₂.hom)) (h₂₂ := E.map o₂.hom) (v₁₃ := qj) ?_ hx₂ (IsPullback.of_hasPullback _ _)
    rw [hx₁, ← E.map_comp]
    exact IsPullback.of_hasPullback _ _
  let uk : pullback M₂.hom x ⟶ pullback qj (E.map (g ≫ o₂.hom)) := pullback.snd M₂.hom x
  have hk : IsPullback (pullback.fst M₂.hom x) (uk ≫ pullback.snd qj (E.map (g ≫ o₂.hom))) v (E.map g) :=
    (IsPullback.of_hasPullback M₂.hom x).paste_vert hx
  refine ⟨k, g ≫ o₂.hom, _, uk, MorphismProperty.pullback_snd _ _ hM₂', MorphismProperty.pullback_snd _ _ hM₂,
    MorphismProperty.pullback_snd _ _ M₂.locallyOfFinitePresentation, ?_⟩
  have h₁ : hk.isoPullback.hom ≫ pullback.snd v (E.map g) = uk ≫ pullback.snd qj (E.map (g ≫ o₂.hom)) := hk.isoPullback_hom_snd
  rw [← h₁]
  exact (MorphismProperty.cancel_left_of_respectsIso @Smooth _ _).2 hsm

end AlgebraicGeometry
