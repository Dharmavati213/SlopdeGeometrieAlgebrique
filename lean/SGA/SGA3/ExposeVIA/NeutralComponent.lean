/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import Mathlib.AlgebraicGeometry.Morphisms.FlatMono
import Mathlib.CategoryTheory.Monoidal.Cartesian.Grp
import SGA.SGA3.ExposeVIA.OverField

/-!
# SGA 3, Exposé VI_A, 2.3.1 and 2.6.5: the neutral component is open and characteristic

Let `G` be a group scheme locally of finite type over a field `k`, and `G⁰` its neutral component.

* `isOpenImmersion_neutralComponent`: 2.3.1, `G⁰` is open in `G`.
* `exists_fac_neutralComponent`: a family of maps `G⁰ ⟶ H`, parametrized by a `k`-scheme `T`, which
  sends the unit to the unit, has values in `H⁰`.
* `exists_fac_neutralComponent_conj`: 2.3.1, `G⁰` is an invariant subgroup.
* `exists_fac_neutralComponent_hom`: 2.6.5 (ii), "characteristic": for every `k`-scheme `T`, a
  homomorphism of `T`-groups `G_T ⟶ H_T` sends `G⁰_T` to `H⁰_T`. (SGA states this for automorphisms
  of `G_T`, without finiteness hypothesis on `G`.)
-/

set_option backward.isDefEq.respectTransparency.types false

universe u

open CategoryTheory Limits AlgebraicGeometry AlgebraicGeometry.GroupScheme MonoidalCategory
open CartesianMonoidalCategory MonObj

namespace SGA.SGA3.ExposeVIA

variable {k : Type u} [Field k] (G H : Grp (Over (Spec (.of k))))

/-- VI_A 2.3.1, over a field: if `G` is locally of finite type, the neutral component is an open
subgroup scheme. -/
theorem isOpenImmersion_neutralComponent [LocallyOfFiniteType G.X.hom] :
    IsOpenImmersion (neutralComponent G).ι.hom.hom.left := by
  have := (neutralComponent G).isClosedImmersion
  have := flat_neutralComponent G
  have : IsLocallyNoetherian G.X.left := LocallyOfFiniteType.isLocallyNoetherian G.X.hom
  have : LocallyOfFinitePresentation (neutralComponent G).ι.hom.hom.left := inferInstance
  exact IsOpenImmersion.of_flat_of_mono _

/-- The neutral element of `G` is the image of the unit section. -/
lemma toUnit_comp_one_apply {T : Over (Spec (.of k))} (t : T.left) :
    (toUnit T ≫ η[G.X]).left t = identityPoint k G := by
  have : Subsingleton (𝟙_ (Over (Spec (.of k)))).left :=
    inferInstanceAs (Subsingleton (PrimeSpectrum k))
  exact congrArg (η[G.X]).left (Subsingleton.elim ((toUnit T).left t) _)

variable {G H} in
/-- Let `T` be a `k`-scheme and `f : T × G⁰ ⟶ H` a morphism with `f(t, 1) = 1` for all `t`. If `H`
is locally of finite type, `f` has values in the neutral component of `H`. -/
theorem exists_fac_neutralComponent [LocallyOfFiniteType H.X.hom] {T : Over (Spec (.of k))}
    (f : T ⊗ (neutralComponent G).carrier.X ⟶ H.X)
    (hf : lift (𝟙 T) (toUnit T ≫ η[(neutralComponent G).carrier.X]) ≫ f = toUnit T ≫ η[H.X]) :
    ∃ l : T ⊗ (neutralComponent G).carrier.X ⟶ (neutralComponent H).carrier.X,
      l ≫ (neutralComponent H).ι.hom.hom = f := by
  let G₀ := (neutralComponent G).carrier.X
  let i : (neutralComponent H).carrier.X ⟶ H.X := (neutralComponent H).ι.hom.hom
  have hi : IsOpenImmersion i.left := isOpenImmersion_neutralComponent H
  have hgi := geometricallyIrreducible_neutralComponent G
  have hrange : Set.range f.left ⊆ Set.range i.left := by
    rw [show Set.range i.left = connectedComponent (identityPoint k H) from
      range_neutralComponent H]
    rintro _ ⟨p, rfl⟩
    let t : T.left := (fst T G₀).left p
    let T' : Over (Spec (.of k)) := Over.mk (T.left.fromSpecResidueField t ≫ T.hom)
    let ψ : T' ⟶ T := Over.homMk (T.left.fromSpecResidueField t)
    have hsq : IsPullback (ψ ▷ G₀).left (fst T' G₀).left (fst T G₀).left ψ.left := by
      have : IsPullback (ψ ▷ G₀) (fst T' G₀) (fst T G₀) ψ := by
        refine IsPullback.of_isLimit' ⟨whiskerRight_fst _ _⟩ (PullbackCone.IsLimit.mk _
          (fun s ↦ lift s.snd (s.fst ≫ snd T G₀)) (fun s ↦ ?_) (fun s ↦ lift_fst _ _)
          (fun s m h₁ h₂ ↦ ?_))
        · refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
          · rw [Category.assoc, whiskerRight_fst, lift_fst_assoc, s.condition]
          · rw [Category.assoc, whiskerRight_snd, lift_snd]
        · refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
          · rw [h₂, lift_fst]
          · rw [lift_snd, ← h₁, Category.assoc, whiskerRight_snd]
      exact this.map (Over.forget _)
    let t' : T'.left := (⊥ : PrimeSpectrum (T.left.residueField t))
    have ht' : ψ.left t' = t := AlgebraicGeometry.Scheme.fromSpecResidueField_apply _ t'
    obtain ⟨q, hq, -⟩ := AlgebraicGeometry.Scheme.exists_preimage_of_isPullback hsq p t' ht'.symm
    have hirr : IrreducibleSpace (T' ⊗ G₀).left :=
      hgi.geometrically_irreducibleSpace T'.hom (pullback.snd T'.hom G₀.hom)
        (pullback.fst T'.hom G₀.hom) (IsPullback.of_hasPullback T'.hom G₀.hom).flip
    let g : T' ⊗ G₀ ⟶ H.X := ψ ▷ G₀ ≫ f
    have hpre : _root_.IsPreconnected (Set.range g.left) :=
      isPreconnected_range g.left.continuous
    -- the neutral element is in the image
    let e : T' ⟶ T' ⊗ G₀ := lift (𝟙 T') (toUnit T' ≫ η[G₀])
    have he : e ≫ g = toUnit T' ≫ η[H.X] := by
      have h1 : e ≫ ψ ▷ G₀ = ψ ≫ lift (𝟙 T) (toUnit T ≫ η[G₀]) := by
        refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
        · rw [Category.assoc, whiskerRight_fst, lift_fst_assoc, Category.id_comp, Category.assoc,
            lift_fst, Category.comp_id]
        · rw [Category.assoc, whiskerRight_snd, lift_snd, Category.assoc, lift_snd,
            ← Category.assoc, toUnit_unique (ψ ≫ toUnit T) (toUnit T')]
      rw [← Category.assoc, h1, Category.assoc, hf, ← Category.assoc,
        toUnit_unique (ψ ≫ toUnit T) (toUnit T')]
    have hmem : identityPoint k H ∈ Set.range g.left := by
      refine ⟨e.left t', ?_⟩
      rw [← Scheme.Hom.comp_apply, ← Over.comp_left, he]
      exact toUnit_comp_one_apply H t'
    refine hpre.subset_connectedComponent hmem ⟨q, ?_⟩
    change f.left ((ψ ▷ G₀).left q) = f.left p
    rw [hq]
  refine ⟨Over.homMk (IsOpenImmersion.lift i.left f.left hrange) ?_, ?_⟩
  · rw [← Over.w i, IsOpenImmersion.lift_fac_assoc, Over.w]
  · exact Over.OverMorphism.ext (IsOpenImmersion.lift_fac _ _ _)

/-- VI_A 2.3.1, over a field: if `G` is locally of finite type, the neutral component is an
invariant subgroup: for points `g` of `G` and `h` of `G⁰` with values in any `k`-scheme `T`, `g h
g⁻¹` is a point of `G⁰`. -/
theorem exists_fac_neutralComponent_conj [LocallyOfFiniteType G.X.hom] {T : Over (Spec (.of k))}
    (g : T ⟶ G.X) (h : T ⟶ (neutralComponent G).carrier.X) :
    ∃ l : T ⟶ (neutralComponent G).carrier.X, l ≫ (neutralComponent G).ι.hom.hom =
      g * (h ≫ (neutralComponent G).ι.hom.hom) * g⁻¹ := by
  let G₀ := (neutralComponent G).carrier.X
  let i : G₀ ⟶ G.X := (neutralComponent G).ι.hom.hom
  have hmon : IsMonHom i := inferInstanceAs (IsMonHom (neutralComponent G).ι.hom.hom)
  obtain ⟨l, hl⟩ := exists_fac_neutralComponent (G := G) (H := G) (T := G.X)
    (fst G.X G₀ * (snd G.X G₀ ≫ i) * (fst G.X G₀)⁻¹) (by
      rw [MonObj.comp_mul, MonObj.comp_mul, GrpObj.comp_inv, lift_fst, lift_snd_assoc,
        Category.assoc, IsMonHom.one_hom, ← Hom.one_def, _root_.mul_one, mul_inv_cancel])
  refine ⟨lift g h ≫ l, ?_⟩
  rw [Category.assoc, hl, MonObj.comp_mul, MonObj.comp_mul, GrpObj.comp_inv, lift_fst,
    lift_snd_assoc]

variable {G H} in
/-- VI_A 2.6.5 (ii), "characteristic", for `H` locally of finite type: let `T` be a `k`-scheme and
`φ : T × G ⟶ H` a morphism with `φ(t, 1) = 1` for all `t` (for instance a homomorphism of `T`-groups
`G_T ⟶ H_T`). Then `φ` sends `T × G⁰` to `H⁰`. SGA takes for `φ` an automorphism of the `T`-group
`G_T`. -/
theorem exists_fac_neutralComponent_hom [LocallyOfFiniteType H.X.hom] {T : Over (Spec (.of k))}
    (φ : T ⊗ G.X ⟶ H.X) (hφ : lift (𝟙 T) (toUnit T ≫ η[G.X]) ≫ φ = toUnit T ≫ η[H.X]) :
    ∃ l : T ⊗ (neutralComponent G).carrier.X ⟶ (neutralComponent H).carrier.X,
      l ≫ (neutralComponent H).ι.hom.hom = T ◁ (neutralComponent G).ι.hom.hom ≫ φ := by
  refine exists_fac_neutralComponent (T ◁ (neutralComponent G).ι.hom.hom ≫ φ) ?_
  have hone : η[(neutralComponent G).carrier.X] ≫ (neutralComponent G).ι.hom.hom = η[G.X] :=
    IsMonHom.one_hom (f := (neutralComponent G).ι.hom.hom)
  rw [lift_whiskerLeft_assoc, Category.assoc, hone, hφ]

/-- VI_A 2.6.5 (ii): a homomorphism `G ⟶ H` sends `G⁰` to `H⁰`, for `H` locally of finite type. -/
theorem exists_fac_neutralComponent_of_hom [LocallyOfFiniteType H.X.hom] (u : G ⟶ H) :
    ∃ l : (neutralComponent G).carrier.X ⟶ (neutralComponent H).carrier.X,
      l ≫ (neutralComponent H).ι.hom.hom = (neutralComponent G).ι.hom.hom ≫ u.hom.hom := by
  obtain ⟨l, hl⟩ := exists_fac_neutralComponent_hom (G := G) (H := H) (T := 𝟙_ _)
    (snd _ G.X ≫ u.hom.hom) (by
      rw [lift_snd_assoc, Category.assoc, IsMonHom.one_hom])
  refine ⟨lift (toUnit _) (𝟙 _) ≫ l, ?_⟩
  rw [Category.assoc, hl, lift_whiskerLeft_assoc, lift_snd_assoc, Category.id_comp]

end SGA.SGA3.ExposeVIA
