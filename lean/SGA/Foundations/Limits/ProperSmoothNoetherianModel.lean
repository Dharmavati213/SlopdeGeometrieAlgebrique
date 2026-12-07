/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.Limits.PropertiesLimitEtale
import SGA.Foundations.Limits.PropertiesLimitFinite
import SGA.Foundations.Limits.PropertiesLimitProper
import SGA.Foundations.Limits.SpreadingOutNoetherian

/-!
# A proper smooth morphism comes from a noetherian base

Let `A` be an algebra over a noetherian ring `R`.

* `Scheme.exists_proper_smooth_noetherianModel`: a proper and smooth morphism `X ⟶ Spec A`, with a finite étale covering `E ⟶ X`, comes from a proper and smooth morphism
  `X₀ ⟶ Spec B`, with a finite étale covering `E₀ ⟶ X₀`. Here `B` is a finitely generated `R`-subalgebra of `A`.

## References

* [EGA IV₃, 8.8.2 and 8.10.5][EGA4]
-/

universe u

open CategoryTheory Limits

set_option backward.isDefEq.respectTransparency false

namespace AlgebraicGeometry

/-- A proper and smooth morphism to an affine scheme, with a finite étale covering of its source, comes from a noetherian affine base. -/
theorem Scheme.exists_proper_smooth_noetherianModel (R : Type*) [CommRing R] [IsNoetherianRing R] (A : Type u) [CommRing A] [Algebra R A] {X Y : Scheme.{u}}
    (f : X ⟶ Spec (.of A)) [IsProper f] [Smooth f] (p : Y ⟶ X) [IsFinite p] [Etale p] :
    ∃ (B : Algebra.FGSubalgebra R A) (X₀ Y₀ : Scheme.{u}) (f₀ : X₀ ⟶ Spec (.of B.1)) (p₀ : Y₀ ⟶ X₀) (e : X ⟶ X₀) (d : Y ⟶ Y₀), IsProper f₀ ∧ Smooth f₀ ∧
      IsFinite p₀ ∧ Etale p₀ ∧ IsPullback e f f₀ (Spec.map (CommRingCat.ofHom (algebraMap B.1 A))) ∧ IsPullback d p p₀ e := by
  let E := Algebra.FGSubalgebra.schemeDiagram R A
  let c := Algebra.FGSubalgebra.specCone R A
  have hc : IsLimit c := Algebra.FGSubalgebra.isLimitSpecCone R A
  have hE (B) : IsAffine (E.obj B) := inferInstance
  let f' : X ⟶ c.pt := f
  have hf₁ : IsProper f' := ‹IsProper f›
  have hf₂ : Smooth f' := ‹Smooth f›
  -- the proper and smooth morphism
  obtain ⟨j, Xj, qj, e, _, _, _, h⟩ := Scheme.exists_isPullback_of_isLimit_of_locallyOfFinitePresentation hc f'
  obtain ⟨k₁, g₁, hk₁⟩ := Scheme.properLimitStatement E c hc qj e f' h hf₁
  let M₀ : Scheme.LimitModel c f' j := { obj := Xj, hom := qj, proj := e, isPullback := h }
  let M₁ := M₀.lower g₁
  have hM₁ : IsProper M₁.hom := hk₁
  obtain ⟨k₂, g₂, hk₂⟩ := Scheme.limitDescends_smooth E c hc M₁.hom M₁.proj f' M₁.isPullback hf₂
  let M := M₁.lower g₂
  have hM₂ : Smooth M.hom := hk₂
  have hMp : IsProper M.hom := MorphismProperty.pullback_snd _ _ hM₁
  -- the covering
  have := Scheme.compactSpace_baseChangeDiagram (E := E) M.hom
  have := Scheme.quasiSeparatedSpace_baseChangeDiagram (E := E) M.hom
  let D := Scheme.baseChangeDiagramOver E M.hom
  let C := Scheme.baseChangeConeOver M.isPullback
  have hC : IsLimit C := Scheme.isLimitBaseChangeConeOver hc M.isPullback
  let p' : Y ⟶ C.pt := p
  have hp₁ : IsFinite p' := ‹IsFinite p›
  have hp₂ : Etale p' := ‹Etale p›
  obtain ⟨o, Yo, uo, eo, _, _, _, ho⟩ := Scheme.exists_isPullback_of_isLimit_of_locallyOfFinitePresentation hC p'
  let N₀ : Scheme.LimitModel C p' o := { obj := Yo, hom := uo, proj := eo, isPullback := ho }
  obtain ⟨o₁, l₁, hl₁⟩ := Scheme.limitDescends_isFinite D C hC N₀.hom N₀.proj p' N₀.isPullback hp₁
  let N₁ := N₀.lower l₁
  have hN₁ : IsFinite N₁.hom := hl₁
  obtain ⟨o₂, l₂, hl₂⟩ := Scheme.limitDescends_etale D C hC N₁.hom N₁.proj p' N₁.isPullback hp₂
  let N := N₁.lower l₂
  have hN₂ : Etale N.hom := hl₂
  have hNf : IsFinite N.hom := MorphismProperty.pullback_snd _ _ hN₁
  let q : D.obj o₂ ⟶ E.obj o₂.left := pullback.snd M.hom (E.map o₂.hom)
  have hX : IsPullback (C.π.app o₂) f' q (c.π.app o₂.left) := Scheme.isPullback_baseChangeCone M.isPullback o₂
  have hq₁ : IsProper q := MorphismProperty.pullback_snd _ _ hMp
  have hq₂ : Smooth q := MorphismProperty.pullback_snd _ _ hM₂
  exact ⟨o₂.left.unop, D.obj o₂, N.obj, q, N.hom, C.π.app o₂, N.proj, hq₁, hq₂, hNf, hN₂, hX, N.isPullback⟩

end AlgebraicGeometry
