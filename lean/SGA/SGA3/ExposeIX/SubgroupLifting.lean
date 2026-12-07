/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA3.ExposeIX.Infinitesimal
import SGA.SGA3.ExposeX.InfinitesimalApplications

/-!
# SGA 3, Exposé IX, 3.2 bis – 3.6 bis: lifting of subgroups of multiplicative type

Let `S = Spec R`, `J` a nilpotent ideal of `R`, `S₀ = Spec (R / J)`, and `G` a group scheme over `S`. As SGA says, the statements follow
from 3.2–3.6, since groups of multiplicative type and their homomorphisms lift (X 2.1). In the statements `h : H ⟶ G` and `h' : H' ⟶ G`
are homomorphisms from groups of multiplicative type (SGA: subgroups; this is not used), and `φ₀ : H_{S₀} ≅ H'_{S₀}` is an isomorphism
(for subgroups: the equality `H₀ = H'₀`).

* 3.2 bis: `exists_conj_subgroup`.
* 3.3 bis: `exists_conj_subgroup_of_smooth`.
* 3.4 bis: `exists_iso_of_isCentralHom`.
* 3.6 bis (a): `exists_lift_subgroup`, for quasi-isotrivial `H₀` (X 4.5 says that this is always so). Missing: the lifting is an immersion
  if `H₀ ⟶ G₀` is one, and (b) (a flat lifting is of multiplicative type), which needs X 2.3.
-/

universe u

open CategoryTheory Limits Opposite AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
open MonObj SGA.SGA3.ExposeVIII GroupScheme SGA.SGA3.ExposeX

namespace SGA.SGA3.ExposeIX

variable {R : Type u} [CommRing R] {J : Ideal R} {H H' G : Grp (Over (Spec (.of R)))}

instance : IsClosedImmersion (specBase R (R ⧸ J)) :=
  IsClosedImmersion.spec_of_surjective _ Ideal.Quotient.mk_surjective

/-- The closed subscheme defined by a nilpotent ideal has the same points. -/
lemma surjective_specBase (hJ : IsNilpotent J) : Surjective (specBase R (R ⧸ J)) := ⟨fun p ↦ by
  have h1 : J ≤ p.asIdeal := by
    obtain ⟨n, hn⟩ := hJ
    exact fun x hx ↦ p.2.mem_of_pow_mem n (by
      have : x ^ n ∈ J ^ n := Ideal.pow_mem_pow hx n
      rw [hn] at this
      rw [show x ^ n = 0 from this]
      exact zero_mem _)
  have h2 : p ∈ Set.range (PrimeSpectrum.comap (Ideal.Quotient.mk J)) := by
    rw [range_comap_of_surjective _ _ Ideal.Quotient.mk_surjective, Ideal.mk_ker]
    exact h1
  exact h2⟩

/-- Isomorphisms of groups of multiplicative type lift (X 2.1). -/
theorem exists_iso_lift (hH : IsMultiplicativeType H) (hH' : IsMultiplicativeType H') (hJ : IsNilpotent J)
    (φ₀ : (GroupScheme.baseChange (specBase R (R ⧸ J))).obj H ≅ (GroupScheme.baseChange (specBase R (R ⧸ J))).obj H') :
    ∃ φ : H ≅ H', (GroupScheme.baseChange (specBase R (R ⧸ J))).map φ.hom = φ₀.hom := by
  have := surjective_specBase hJ
  have hj := isUniversalHomeomorph_of_isClosedImmersion (specBase R (R ⧸ J))
  obtain ⟨u, hu⟩ := (bijective_baseChange_map hj hH hH').2 φ₀.hom
  obtain ⟨v, hv⟩ := (bijective_baseChange_map hj hH' hH).2 φ₀.inv
  dsimp only at hu hv
  refine ⟨⟨u, v, (bijective_baseChange_map hj hH hH).1 ?_, (bijective_baseChange_map hj hH' hH').1 ?_⟩, hu⟩
  · change (GroupScheme.baseChange _).map (u ≫ v) = (GroupScheme.baseChange _).map (𝟙 H)
    rw [Functor.map_comp, hu, hv, φ₀.hom_inv_id, CategoryTheory.Functor.map_id]
  · change (GroupScheme.baseChange _).map (v ≫ u) = (GroupScheme.baseChange _).map (𝟙 H')
    rw [Functor.map_comp, hu, hv, φ₀.inv_hom_id, CategoryTheory.Functor.map_id]

variable (hH : IsMultiplicativeType H) (hH' : IsMultiplicativeType H') (h : H ⟶ G) (h' : H' ⟶ G)

include hH hH'

/-- IX.3.2 bis: if `J ^ 2 = 0` and `H₀ = H'₀`, there is a point `g ∈ G(S)`, trivial over `S₀`, such that `H' = int(g)(H)`. -/
theorem exists_conj_subgroup (hJ : J ^ 2 = ⊥)
    (φ₀ : (GroupScheme.baseChange (specBase R (R ⧸ J))).obj H ≅ (GroupScheme.baseChange (specBase R (R ⧸ J))).obj H')
    (hφ₀ : φ₀.hom ≫ (GroupScheme.baseChange (specBase R (R ⧸ J))).map h' = (GroupScheme.baseChange (specBase R (R ⧸ J))).map h) :
    ∃ (g : 𝟙_ (Over (Spec (.of R))) ⟶ G.X) (φ : H ≅ H'), restrictPt J g = 1 ∧
      (GroupScheme.baseChange (specBase R (R ⧸ J))).map φ.hom = φ₀.hom ∧ φ.hom.hom.hom ≫ h'.hom.hom = conjHom g h := by
  obtain ⟨φ, hφ⟩ := exists_iso_lift hH hH' ⟨2, hJ⟩ φ₀
  obtain ⟨g, hg, hgv⟩ := exists_conj hH hJ h (φ.hom ≫ h') (by rw [Functor.map_comp, hφ, hφ₀])
  exact ⟨g, φ, hg, hφ, hgv⟩

/-- IX.3.3 bis: let `G` be smooth, `J` nilpotent, and let `g₀ ∈ G(S₀)` be such that `H'₀ = int(g₀)(H₀)`. Then `g₀` lifts to a point
`g ∈ G(S)` such that `H' = int(g)(H)`. (The equality over `S₀` is written as an equality of morphisms `H_{S₀} ⟶ G` over `S`, for an
isomorphism `φ : H ≅ H'` which lifts `φ₀`.) -/
theorem exists_conj_subgroup_of_smooth [Smooth G.X.hom] (hJ : IsNilpotent J)
    (φ₀ : (GroupScheme.baseChange (specBase R (R ⧸ J))).obj H ≅ (GroupScheme.baseChange (specBase R (R ⧸ J))).obj H')
    (g₀ : closedOver J ⟶ G.X) (hφ₀ : ∀ φ : H ≅ H', (GroupScheme.baseChange (specBase R (R ⧸ J))).map φ.hom = φ₀.hom →
      closedPartι J H ≫ φ.hom.hom.hom ≫ h'.hom.hom = (closedPartHom J H ≫ g₀) * (closedPartι J H ≫ h.hom.hom) *
        (closedPartHom J H ≫ g₀)⁻¹) :
    ∃ (g : 𝟙_ (Over (Spec (.of R))) ⟶ G.X) (φ : H ≅ H'), restrictPt J g = g₀ ∧
      (GroupScheme.baseChange (specBase R (R ⧸ J))).map φ.hom = φ₀.hom ∧ φ.hom.hom.hom ≫ h'.hom.hom = conjHom g h := by
  obtain ⟨φ, hφ⟩ := exists_iso_lift hH hH' hJ φ₀
  obtain ⟨g, hg, hgv⟩ := exists_conj_of_smooth hH hJ h (φ.hom ≫ h') g₀ (hφ₀ φ hφ)
  exact ⟨g, φ, hg, hφ, hgv⟩

/-- IX.3.4 bis: if `J` is nilpotent, `H` is central and `H₀ = H'₀`, then `H = H'`. -/
theorem exists_iso_of_isCentralHom (hJ : IsNilpotent J) (hc : IsCentralHom h)
    (φ₀ : (GroupScheme.baseChange (specBase R (R ⧸ J))).obj H ≅ (GroupScheme.baseChange (specBase R (R ⧸ J))).obj H')
    (hφ₀ : φ₀.hom ≫ (GroupScheme.baseChange (specBase R (R ⧸ J))).map h' = (GroupScheme.baseChange (specBase R (R ⧸ J))).map h) :
    ∃ φ : H ≅ H', φ.hom ≫ h' = h := by
  obtain ⟨φ, hφ⟩ := exists_iso_lift hH hH' hJ φ₀
  exact ⟨φ, (eq_of_isCentralHom hH hJ hc (by rw [Functor.map_comp, hφ, hφ₀])).symm⟩

omit hH hH' in
/-- IX.3.6 bis (a), for quasi-isotrivial groups: let `G` be smooth, `J` nilpotent, and let `h₀ : H₀ ⟶ G₀` be a homomorphism from a
quasi-isotrivial group of multiplicative type over `S₀`. There is a group of multiplicative type `H` over `S` and a homomorphism
`h : H ⟶ G` which lift `H₀` and `h₀`. (SGA: `h₀` is the inclusion of a subgroup, and then `h` is also one. This is not proved here. By X
4.5 every group of multiplicative type and of finite type is quasi-isotrivial.) -/
theorem exists_lift_subgroup [Smooth G.X.hom] (hJ : IsNilpotent J) {H₀ : Grp (Over (Spec (.of (R ⧸ J))))} (hH₀ : IsQuasiIsotrivial H₀)
    (h₀ : H₀ ⟶ (GroupScheme.baseChange (specBase R (R ⧸ J))).obj G) :
    ∃ (H : Grp (Over (Spec (.of R)))) (h : H ⟶ G) (φ₀ : (GroupScheme.baseChange (specBase R (R ⧸ J))).obj H ≅ H₀),
      IsQuasiIsotrivial H ∧ (GroupScheme.baseChange (specBase R (R ⧸ J))).map h = φ₀.hom ≫ h₀ := by
  have := surjective_specBase hJ
  obtain ⟨H, hH, ⟨φ₀⟩⟩ := exists_isQuasiIsotrivial_lift (isUniversalHomeomorph_of_isClosedImmersion (specBase R (R ⧸ J)))
    (liftsEtale_of_isClosedImmersion _) hH₀
  obtain ⟨h, hh⟩ := exists_hom_of_smooth hH.isMultiplicativeType hJ (φ₀.hom ≫ h₀)
  exact ⟨H, h, φ₀, hH, hh⟩

end SGA.SGA3.ExposeIX
