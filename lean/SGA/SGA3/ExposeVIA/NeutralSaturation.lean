/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA3.ExposeVIA.HomogeneousSpaces

/-!
# SGA 3, Exposé VI_A, 2.6.4 (i) over an algebraically closed field

Let `G` act on `X` over an algebraically closed field, both locally of finite type, with
`G × X → X × X`, `(g, x) ↦ (g x, x)`, surjective (SGA's condition `(⋆)`). For `U ⊂ X`, `C⁰ U` is the
image of `G⁰ × U` under the action (`neutralSaturation`).

* `mem_neutralSaturation_iff`: **2.6.4 (i)**, for `U` open, `C⁰ U` is the union of the connected
  components of `X` meeting `U`; these are the irreducible components (2.5.4), and a component
  meets `U` iff its generic point is in `U`.
* `isOpen_neutralSaturation`: `C⁰ U` is open.

One inclusion uses a rational point `u` of `U` in the orbit (`exists_smul_eq`) and right translation
by a rational point of `G⁰`; the other, that the points of `G⁰ × Z` sent out of the component `Z`
form an open set without rational points.

2.6.4 (i) and (ii) over any field are in `NeutralOrbits` (`exists_neutral_smul_eq_iff`,
`exists_neutral_smul_eq_iff_mem_closure`), by base change to an algebraic closure.
-/

set_option backward.isDefEq.respectTransparency.types false

universe u

open CategoryTheory Limits AlgebraicGeometry AlgebraicGeometry.GroupScheme MonoidalCategory
open CartesianMonoidalCategory MonObj Topology

namespace SGA.SGA3.ExposeVIA

variable {K : Type u} [Field K] [IsAlgClosed K] {G X : Over (Spec (.of K))} [GrpObj G] [ModObj G X]
  [LocallyOfFiniteType G.hom] [LocallyOfFiniteType X.hom] [Surjective (ModObj.leftSMul G X).left]

variable (G) in
/-- `C⁰ U`: the image of `G⁰ × U` under the action. -/
def neutralSaturation (U : Set X.left) : Set X.left :=
  (fst G X • snd G X).left '' ((fst G X).left ⁻¹' neutralSet G ∩ (snd G X).left ⁻¹' U)

/-- **VI_A 2.6.4 (i)**, one inclusion, over an algebraically closed field: if the connected
component of `p` meets the open set `U`, then `p ∈ C⁰ U`. -/
theorem mem_neutralSaturation_of_connectedComponent {U : Set X.left} (hU : IsOpen U) {p : X.left}
    (hp : (connectedComponent p ∩ U).Nonempty) : p ∈ neutralSaturation G U := by
  obtain ⟨x, hpx⟩ := exists_mem_orbit G p
  have hco : orbit G x = connectedComponent p := orbit_eq_connectedComponent G hpx
  -- a rational point of `U` in the orbit
  obtain ⟨u, hu⟩ := exists_pt_mem (G := X) ((isOpen_orbit (G := G) x).inter hU)
    (by rw [hco]; exact hp)
  obtain ⟨g, hg, rfl⟩ := exists_smul_eq hu.1
  -- `p = h x` with `h` in `G⁰`
  obtain ⟨h, hh, rfl⟩ := hpx
  have himg := image_rightTranslation (G := G) hg
  have hh' : (rightTranslation g).inv.left h ∈ neutralSet G := by
    rw [← himg] at hh
    obtain ⟨h₀, hh₀, rfl⟩ := hh
    rw [← Scheme.Hom.comp_apply, ← Over.comp_left, Iso.hom_inv_id]
    exact hh₀
  have horb : orbitMap G x = (rightTranslation g).inv ≫ orbitMap G (g • x) := by
    rw [← rightTranslation_orbitMap, Iso.inv_hom_id_assoc]
  refine ⟨(lift (𝟙 G) (toUnit G ≫ (g • x))).left ((rightTranslation g).inv.left h), ⟨?_, ?_⟩, ?_⟩
  · rw [Set.mem_preimage, ← Scheme.Hom.comp_apply, ← Over.comp_left, lift_fst]
    exact hh'
  · have hsub : Subsingleton (𝟙_ (Over (Spec (.of K)))).left :=
      inferInstanceAs (Subsingleton (PrimeSpectrum K))
    rw [Set.mem_preimage, ← Scheme.Hom.comp_apply, ← Over.comp_left, lift_snd, Over.comp_left,
      Scheme.Hom.comp_apply]
    have : (g • x).left ((toUnit G).left ((rightTranslation g).inv.left h)) = pt (g • x) :=
      congrArg (g • x).left (hsub.elim _ _)
    rw [this]
    exact hu.2
  · have e : lift (𝟙 G) (toUnit G ≫ (g • x)) ≫ (fst G X • snd G X) = orbitMap G (g • x) := by
      rw [ModObj.comp_smul, lift_fst, lift_snd]
      rfl
    rw [← Scheme.Hom.comp_apply, ← Over.comp_left, e, horb, Over.comp_left, Scheme.Hom.comp_apply]

/-- **VI_A 2.6.4 (i)**, the other inclusion, over an algebraically closed field: `G⁰` maps every
point of a connected component of `X` into the same component. Inside the open set
`G⁰ × Z`, the points sent out of the component `Z` form an open set without rational points, since
`g (g' x) = (g g') x` for rational `g`, `g'` of `G⁰`; it is empty because `G × X` is Jacobson. -/
theorem mem_connectedComponent_smul {q : (G ⊗ X).left} (hq : (fst G X).left q ∈ neutralSet G) :
    (fst G X • snd G X).left q ∈ connectedComponent ((snd G X).left q) := by
  obtain ⟨x, hx⟩ := exists_mem_orbit G ((snd G X).left q)
  have hZ : orbit G x = connectedComponent ((snd G X).left q) := orbit_eq_connectedComponent G hx
  rw [← hZ]
  have hGX : LocallyOfFiniteType (G ⊗ X).hom := by
    change LocallyOfFiniteType (pullback.fst G.hom X.hom ≫ G.hom)
    infer_instance
  by_contra hout
  obtain ⟨r, hr₁, hr₂, hr₃⟩ := exists_pt_mem (G := G ⊗ X)
    (((isOpen_connectedComponent G _).preimage (fst G X).left.continuous).inter
      (((isOpen_orbit (G := G) x).preimage (snd G X).left.continuous).inter
        ((isClosed_orbit G x).isOpen_compl.preimage (fst G X • snd G X).left.continuous)))
    ⟨q, hq, hx, hout⟩
  -- the rational point `r = (g, z)`
  let g := r ≫ fst G X
  let z := r ≫ snd G X
  obtain ⟨g', hg', hgz⟩ := exists_smul_eq (G := G) (z := z) hr₂
  have hgg' : pt (g * g') ∈ neutralSet G := by
    rw [← comp_rightTranslation_hom, pt_comp, ← image_rightTranslation (G := G) hg']
    exact ⟨pt g, hr₁, rfl⟩
  have h1 : pt (r ≫ (fst G X • snd G X)) = (orbitMap G x).left (pt (g * g')) := by
    rw [ModObj.comp_smul]
    change pt (g • z) = _
    rw [← hgz, ← mul_smul, ← pt_comp, comp_orbitMap, toUnit_unique (toUnit _) (𝟙 _),
      Category.id_comp]
  apply hr₃
  change pt (r ≫ (fst G X • snd G X)) ∈ orbit G x
  rw [h1]
  exact ⟨_, hgg', rfl⟩

/-- **VI_A 2.6.4 (i)** over an algebraically closed field: for `U` open, `C⁰ U` is the union of the
connected components of `X` which meet `U`. (They are the irreducible components, 2.5.4, and a
component meets `U` iff its generic point is in `U`.) -/
theorem mem_neutralSaturation_iff {U : Set X.left} (hU : IsOpen U) (p : X.left) :
    p ∈ neutralSaturation G U ↔ (connectedComponent p ∩ U).Nonempty := by
  refine ⟨?_, mem_neutralSaturation_of_connectedComponent hU⟩
  rintro ⟨q, ⟨hq₁, hq₂⟩, rfl⟩
  rw [← connectedComponent_eq (mem_connectedComponent_smul hq₁)]
  exact ⟨_, mem_connectedComponent, hq₂⟩

/-- **VI_A 2.6.4 (i)**: `C⁰ U` is open, for `U` open. -/
theorem isOpen_neutralSaturation {U : Set X.left} (hU : IsOpen U) :
    IsOpen (neutralSaturation G U) := by
  have : neutralSaturation G U = ⋃ p ∈ U, connectedComponent p := by
    ext y
    rw [mem_neutralSaturation_iff hU, Set.mem_iUnion₂]
    constructor
    · rintro ⟨p, hp, hpU⟩
      exact ⟨p, hpU, (connectedComponent_eq hp) ▸ mem_connectedComponent⟩
    · rintro ⟨p, hpU, hy⟩
      exact ⟨p, (connectedComponent_eq hy).symm ▸ mem_connectedComponent, hpU⟩
  rw [this]
  refine isOpen_biUnion fun p _ ↦ ?_
  obtain ⟨x, hx⟩ := exists_mem_orbit G p
  rw [← orbit_eq_connectedComponent G hx]
  exact isOpen_orbit x

end SGA.SGA3.ExposeVIA
