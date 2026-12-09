/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA3.ExposeVIB.IdentityComponent
import SGA.SGA3.ExposeVIB.CharacteristicSubgroups

/-!
# SGA 3, Exposé VI_B, 6.8: the identity component is characteristic

* `isCharacteristic_neutralSubgroup`: **6.8**, second sentence, for a group scheme `G`: `G⁰` is
  characteristic (6.6): for every `T`, every automorphism of the group functor `G_T` sends
  `G⁰_T` into itself.
* `mapsTo_locus`: a map of schemes with sections, compatible with the maps and the sections,
  sends the union of the connected components of the sections in the fibres into the
  corresponding union (images of connected sets under continuous maps).

SGA: "this follows from the definitions and 3.3". Here an automorphism is determined by the image
`φ₀` of the universal point of `G_T` (Yoneda, by hand); `φ₀` is not shown to be a homomorphism of
schemes, only to send the unit section to the unit section, which is enough.
-/

set_option backward.isDefEq.respectTransparency.types false

universe u

open CategoryTheory Limits Opposite AlgebraicGeometry AlgebraicGeometry.GroupScheme MonoidalCategory
open CartesianMonoidalCategory MonObj Topology

namespace SGA.SGA3.ExposeVIB

/-- A map of sectioned morphisms (compatible with the morphisms and the sections) sends the union
of the connected components of the sections in the fibres into the corresponding union. -/
lemma mapsTo_locus (D D' : ConnectedAlongSection.{u}) (φ : D.X ⟶ D'.X) (ψ : D.Y ⟶ D'.Y)
    (hf : φ ≫ D'.f = D.f ≫ ψ) (hs : D.s ≫ φ = ψ ≫ D'.s) {x : D.X} (hx : x ∈ D.locus) :
    φ x ∈ D'.locus := by
  rw [ConnectedAlongSection.mem_locus] at hx ⊢
  obtain ⟨y, z, hz, rfl⟩ := hx
  have hmem (w : D.f.fiber y) : φ (D.f.fiberι y w) ∈ D'.f ⁻¹' {ψ y} := by
    change D'.f (φ (D.f.fiberι y w)) = ψ y
    rw [← Scheme.Hom.comp_apply, hf, Scheme.Hom.comp_apply]
    exact congrArg ψ (D.f.fiberHomeo y w).2
  let g : D.f.fiber y → D'.f.fiber (ψ y) :=
    fun w ↦ (D'.f.fiberHomeo (ψ y)).symm ⟨φ (D.f.fiberι y w), hmem w⟩
  have hg : Continuous g := (D'.f.fiberHomeo (ψ y)).symm.continuous.comp
    (Continuous.subtype_mk (φ.continuous.comp (D.f.fiberι y).continuous) _)
  have hι (w : D.f.fiber y) : D'.f.fiberι (ψ y) (g w) = φ (D.f.fiberι y w) :=
    D'.f.fiberι_fiberHomeo_symm (ψ y) _
  have hsp : g (D.sectionPoint y) = D'.sectionPoint (ψ y) := by
    refine (D'.f.fiberι (ψ y)).isEmbedding.injective ?_
    rw [hι, ConnectedAlongSection.fiberι_sectionPoint, ConnectedAlongSection.fiberι_sectionPoint,
      ← Scheme.Hom.comp_apply, hs, Scheme.Hom.comp_apply]
  refine ⟨ψ y, g z, ?_, hι z⟩
  have := hg.image_connectedComponent_subset (D.sectionPoint y) ⟨z, hz, rfl⟩
  rw [hsp] at this
  exact this

variable {S : Scheme.{u}} (G : Over S) [GrpObj G]

/-- **VI_B 6.8**: the identity component `G⁰` of a group scheme is characteristic: every
automorphism of the group functor `G_T` sends `G⁰_T` into itself. Such an automorphism `a` is
determined by the image `φ₀` of the universal point of `G_T`; `φ₀` maps the fibres of `G_T` to
those of `G` and the unit section to the unit section, hence the connected components of the unit
into the components of the unit; and `G⁰_T` is the inverse image of `G⁰` (3.3). -/
theorem isCharacteristic_neutralSubgroup : (neutralSubgroup G).IsCharacteristic := by
  intro T a U x hx
  -- the universal point of `G_T`
  let PS : Over S := Over.mk (pullback.snd G.hom T.hom ≫ T.hom)
  let πP : PS ⟶ T := Over.homMk (pullback.snd G.hom T.hom)
  let P : Over T := Over.mk πP
  let x₀ : PS ⟶ G := Over.homMk (pullback.fst G.hom T.hom) pullback.condition
  let φ₀ : PS ⟶ G := (a.hom.app (op P)).hom x₀
  -- a point `y` of `G` over `V ⟶ T` is the pull-back of `x₀`
  have hpt (V : Over T) (y : V.left ⟶ G) :
      ∃ h : V ⟶ P, h.left ≫ x₀ = y ∧ (a.hom.app (op V)).hom y = h.left ≫ φ₀ := by
    have hV : V.left.hom = V.hom.left ≫ T.hom := (Over.w V.hom).symm
    let hl : V.left.left ⟶ pullback G.hom T.hom :=
      pullback.lift y.left V.hom.left (by rw [Over.w y, hV])
    let h : V ⟶ P := Over.homMk (Over.homMk hl (by
        change hl ≫ pullback.snd G.hom T.hom ≫ T.hom = V.left.hom
        rw [pullback.lift_snd_assoc, hV]))
      (by ext; exact pullback.lift_snd _ _ _)
    have e : h.left ≫ x₀ = y := by ext; exact pullback.lift_fst _ _ _
    refine ⟨h, e, ?_⟩
    have := ConcreteCategory.congr_hom (a.hom.naturality h.op) x₀
    rw [← e]
    exact this
  -- the unit
  let one : Over T := Over.mk (𝟙 T)
  obtain ⟨ε, hε, hεφ⟩ := hpt one (toUnit one.left ≫ η[G])
  have hone : (a.hom.app (op one)).hom (toUnit one.left ≫ η[G]) = toUnit one.left ≫ η[G] :=
    map_one (a.hom.app (op one)).hom
  rw [hone] at hεφ
  -- the sectioned morphism `G_T → T`
  let D : ConnectedAlongSection.{u} :=
    { X := pullback G.hom T.hom
      Y := T.left
      f := pullback.snd G.hom T.hom
      s := ε.left.left
      section_fac := by
        have := congrArg CommaMorphism.left (Over.w ε)
        exact this }
  have hεl : ε.left.left ≫ pullback.fst G.hom T.hom = T.hom ≫ η[G].left := by
    have := congrArg CommaMorphism.left hε
    simpa [x₀, one] using this
  have hD : D.locus = pullback.fst G.hom T.hom ⁻¹' neutralLocus G :=
    ConnectedAlongSection.locus_eq_preimage_of_isPullback (.ofGrpObj G) D
      (pullback.fst G.hom T.hom) T.hom (IsPullback.of_hasPullback G.hom T.hom) hεl
  have hs : ε.left.left ≫ φ₀.left = T.hom ≫ η[G].left := by
    have := congrArg CommaMorphism.left hεφ
    simpa [one] using this.symm
  obtain ⟨h, hh, hhφ⟩ := hpt U.unop x
  rw [hhφ]
  intro t
  change (h.left ≫ φ₀).left t ∈ neutralLocus G
  rw [Over.comp_left, Scheme.Hom.comp_apply]
  have hmem : h.left.left t ∈ D.locus := by
    rw [hD]
    change (h.left.left ≫ pullback.fst G.hom T.hom) t ∈ neutralLocus G
    have e : h.left.left ≫ pullback.fst G.hom T.hom = x.left :=
      congrArg CommaMorphism.left hh
    rw [e]
    exact hx t
  exact mapsTo_locus D (.ofGrpObj G) φ₀.left T.hom (Over.w φ₀) hs hmem

end SGA.SGA3.ExposeVIB
