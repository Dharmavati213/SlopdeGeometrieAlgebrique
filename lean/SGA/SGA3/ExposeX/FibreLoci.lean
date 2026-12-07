/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA3.ExposeVIB.Fibres
import SGA.SGA3.ExposeVIB.Sections

/-!
# SGA 3, Exposé X, 3.5: homomorphisms with flat, smooth, … fibres

Let `u : G ⟶ H` be a homomorphism of group schemes over `S`, and let `U` be the set of the `s` in `S` for which
the map `u_s` of the fibres is flat (or smooth, étale, unramified, quasi-finite). Then `U` is open, and over `U`
the map `u` itself is flat (or smooth, étale, unramified, quasi-finite).

The first part is VI_B 2.5 (`ExposeVIB/Fibres`). The second part is done here. "Over `U`" means: on the inverse
image of `U` in `G`.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
open SGA.SGA3.ExposeVIB

namespace SGA.SGA3.ExposeX

section General

variable {X Y : Scheme.{u}} (f : X ⟶ Y)

/-- If `f` has property `P` near every point of an open set `W`, it has property `P` on `W`. -/
lemma restrict_of_holdsAt (P : MorphismProperty Scheme.{u}) [IsZariskiLocalAtSource P] (W : X.Opens)
    (h : ∀ x ∈ W, HoldsAt P f x) : P (W.ι ≫ f) := by
  refine HoldsAt.forall_iff.mp fun x ↦ ?_
  obtain ⟨V, hxV, hV⟩ := h x.1 x.2
  refine ⟨W.ι ⁻¹ᵁ V, hxV, ?_⟩
  have e : (W.ι ⁻¹ᵁ V).ι ≫ W.ι ≫ f = (W.ι ∣_ V) ≫ V.ι ≫ f := by
    rw [← Category.assoc, ← morphismRestrict_ι, Category.assoc]
  rw [e]
  exact IsZariskiLocalAtSource.comp hV _

/-- If the maps of local rings are flat at all points of an open set `W`, then `f` is flat on `W`. -/
lemma flat_restrict (W : X.Opens) (h : ∀ x ∈ W, (f.stalkMap x).hom.Flat) : Flat (W.ι ≫ f) := by
  rw [Flat.iff_flat_stalkMap]
  intro x
  have hι : (W.ι.stalkMap x).hom.Flat :=
    RingHom.Flat.of_bijective (ConcreteCategory.bijective_of_isIso (W.ι.stalkMap x))
  have hc : ((W.ι.stalkMap x).hom.comp (f.stalkMap (W.ι x)).hom).Flat :=
    RingHom.Flat.comp (h x.1 x.2) hι
  have e : ((W.ι ≫ f).stalkMap x).hom = (W.ι.stalkMap x).hom.comp (f.stalkMap (W.ι x)).hom :=
    congrArg CommRingCat.Hom.hom (Scheme.Hom.stalkMap_comp W.ι f x)
  rw [e]
  exact hc

end General

variable {S : Scheme.{u}} {G H : Over S} [GrpObj G] [GrpObj H] (u : G ⟶ H) [IsMonHom u] (U : S.Opens)

section Flat

variable [Flat G.hom] [LocallyOfFinitePresentation G.hom] [LocallyOfFiniteType H.hom]

/-- X.3.5, "flat": if the maps `u_s` are flat for all `s` in the open set `U`, then `u` is flat over `U`.
(The largest such `U` is open: `isOpen_setOf_flat`. SGA also assumes that `H` is flat and locally of finite
presentation. This is not needed.) -/
theorem flat_over (h : ∀ s ∈ U, Flat (fibreMap u s).left) : Flat ((G.hom ⁻¹ᵁ U).ι ≫ u.left) :=
  flat_restrict u.left _ fun x hx ↦ (flat_stalkMap_iff u x).mpr (h _ hx)

/-- X.3.5, "smooth". -/
theorem smooth_over (h : ∀ s ∈ U, Smooth (fibreMap u s).left) :
    Smooth ((G.hom ⁻¹ᵁ U).ι ≫ u.left) :=
  have : IsZariskiLocalAtSource @Smooth.{u} :=
    HasRingHomProperty.instIsZariskiLocalAtSource (Q := RingHom.Smooth)
  restrict_of_holdsAt u.left @Smooth _ fun x hx ↦ (holdsAt_smooth_iff u x).mpr (h _ hx)

/-- X.3.5, "étale". -/
theorem etale_over (h : ∀ s ∈ U, Etale (fibreMap u s).left) :
    Etale ((G.hom ⁻¹ᵁ U).ι ≫ u.left) :=
  have : IsZariskiLocalAtSource @Etale.{u} :=
    HasRingHomProperty.instIsZariskiLocalAtSource (Q := RingHom.Etale)
  restrict_of_holdsAt u.left @Etale _ fun x hx ↦ (holdsAt_etale_iff u x).mpr (h _ hx)

end Flat

variable [LocallyOfFiniteType u.left]

/-- X.3.5, "quasi-finite" (here: locally quasi-finite). Only `u` must be locally of finite type. -/
theorem locallyQuasiFinite_over (h : ∀ s ∈ U, LocallyQuasiFinite (fibreMap u s).left) :
    LocallyQuasiFinite ((G.hom ⁻¹ᵁ U).ι ≫ u.left) :=
  have : IsZariskiLocalAtSource @LocallyQuasiFinite.{u} :=
    HasRingHomProperty.instIsZariskiLocalAtSource (Q := RingHom.QuasiFinite)
  restrict_of_holdsAt u.left @LocallyQuasiFinite _ fun x hx ↦
    (holdsAt_locallyQuasiFinite_iff u.left x).mpr ((quasiFiniteAt_iff u x).mpr (h _ hx))

/-- X.3.5, "unramified". Only `u` must be locally of finite type. -/
theorem unramified_over (h : ∀ s ∈ U, Unramified (fibreMap u s).left) :
    Unramified ((G.hom ⁻¹ᵁ U).ι ≫ u.left) :=
  restrict_of_holdsAt u.left @Unramified _ fun x hx ↦
    holdsAt_unramified u.left x ((unramifiedAt_iff u x).mpr (h _ hx))

end SGA.SGA3.ExposeX
