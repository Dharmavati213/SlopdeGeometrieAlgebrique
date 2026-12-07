/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.GroupScheme.KernelScheme
import SGA.SGA3.ExposeXIX.GeometricFibres
import SGA.SGA3.ExposeXIX.SemisimpleCentre
import SGA.SGA1.ExposeVIII.MorphismDescent

/-!
# SGA 3, Exposé XIX, 1.9: semisimple groups and extensions of the base field

Let `k ⊆ K` be algebraically closed fields, and let `G` be a smooth connected affine group over `k`.

* `exists_centre`: over any field, a group scheme has a centre. It is a closed subgroup, and it contains all
  central closed subgroups.
* `isCentre_baseChange`: the centre of `G_K` is the base change of the centre of `G`.
* `isSemisimpleGroup_baseChange_iff`: 1.9. The group `G` is semisimple iff `G_K` is semisimple.

A group is semisimple iff it is reductive and its centre is finite. Both conditions can be checked over `K`.
-/

universe u

open CategoryTheory Limits Opposite AlgebraicGeometry AlgebraicGeometry.GroupScheme MonoidalCategory
open CartesianMonoidalCategory MonObj SGA.SGA3.ExposeIX SGA.SGA3.ExposeVIII

namespace SGA.SGA3.ExposeXIX

section Centre

variable {S S' : Scheme.{u}} {G : Grp (Over S)}

/-- A subgroup `i : Z ⟶ G` is the centre of `G`: the points of `Z` are the points of `G` that commute with all
points of `G`, after every base change. -/
def IsCentre {Z : Grp (Over S)} (i : Z ⟶ G) : Prop :=
  ∀ ⦃T : Over S⦄ (g : T ⟶ G.X), (∃ l : T ⟶ Z.X, l ≫ i.hom.hom = g) ↔
    ∀ ⦃T' : Over S⦄ (t : T' ⟶ T) (x : T' ⟶ G.X), Commute (t ≫ g) x

lemma IsCentre.isCentralHom {Z : Grp (Over S)} {i : Z ⟶ G} (hi : IsCentre i) : IsCentralHom i := by
  intro T h g
  have h₁ := (hi (h ≫ i.hom.hom)).mp ⟨h, rfl⟩ (𝟙 T) g
  rw [Category.id_comp] at h₁
  exact h₁.symm

/-- Every central homomorphism factors through the centre. -/
lemma IsCentre.exists_fac {Z : Grp (Over S)} {i : Z ⟶ G} (hi : IsCentre i) [Mono i.hom.hom]
    {U : Grp (Over S)} (c : U ⟶ G) (hc : IsCentralHom c) : ∃ v : U ⟶ Z, v ≫ i = c := by
  obtain ⟨l, hl⟩ := (hi c.hom.hom).mpr fun T' t x ↦ (hc t x).symm
  have : IsMonHom l :=
    { one_hom := by
        rw [← cancel_mono i.hom.hom, Category.assoc, hl, IsMonHom.one_hom, IsMonHom.one_hom]
      mul_hom := by
        rw [← cancel_mono i.hom.hom, Category.assoc, Category.assoc, hl, IsMonHom.mul_hom,
          IsMonHom.mul_hom, ← Category.assoc, tensorHom_comp_tensorHom, hl] }
  exact ⟨Grp.homMk l, by
    ext
    exact congrArg (fun f ↦ f.left) hl⟩

/-- The centre commutes with base change. -/
theorem isCentre_baseChange (p : S' ⟶ S) {Z : Grp (Over S)} {i : Z ⟶ G} (hi : IsCentre i) :
    IsCentre ((baseChange p).map i) := by
  intro T g
  let g' := pointsMulEquiv p G.X T g
  have hfac : (∃ l : T ⟶ ((baseChange p).obj Z).X, l ≫ ((baseChange p).map i).hom.hom = g) ↔
      ∃ l : (Over.map p).obj T ⟶ Z.X, l ≫ i.hom.hom = g' := by
    constructor
    · rintro ⟨l, hl⟩
      exact ⟨pointsMulEquiv p Z.X T l, (pointsMulEquiv_comp_map p i l).symm.trans
        (congrArg (pointsMulEquiv p G.X T) hl)⟩
    · rintro ⟨l, hl⟩
      refine ⟨(pointsMulEquiv p Z.X T).symm l, (pointsMulEquiv p G.X T).injective ?_⟩
      refine (pointsMulEquiv_comp_map p i _).trans ?_
      rw [MulEquiv.apply_symm_apply]
      exact hl
  rw [hfac, hi]
  constructor
  · intro h T' t x
    have h₁ := h ((Over.map p).map t) (pointsMulEquiv p G.X T' x)
    have h₂ : (Over.map p).map t ≫ g' = pointsMulEquiv p G.X T' (t ≫ g) :=
      (pointsMulEquiv_comp p G.X t g).symm
    rw [h₂] at h₁
    let a : T' ⟶ (Over.pullback p).obj G.X := t ≫ g
    let b : T' ⟶ (Over.pullback p).obj G.X := x
    have h₃ : a * b = b * a := (pointsMulEquiv p G.X T').injective
      (((pointsMulEquiv p G.X T').map_mul a b).trans
        ((show _ = _ from h₁).trans ((pointsMulEquiv p G.X T').map_mul b a).symm))
    exact h₃
  · intro h T' t x
    -- `T'` is a scheme over `S'`
    let T'' : Over S' := Over.mk (t.left ≫ T.hom)
    have hT : T'.hom = (t.left ≫ T.hom) ≫ p := by
      rw [Category.assoc]
      exact (Over.w t).symm
    let e : (Over.map p).obj T'' ≅ T' := Over.isoMk (Iso.refl _) (by
      change 𝟙 _ ≫ T'.hom = (t.left ≫ T.hom) ≫ p
      rw [Category.id_comp, hT])
    let t' : T'' ⟶ T := Over.homMk t.left
    have ht : e.hom ≫ t = (Over.map p).map t' := Over.OverMorphism.ext (Category.id_comp _)
    have h₁ := h t' ((pointsMulEquiv p G.X T'').symm (e.hom ≫ x))
    let a : T'' ⟶ (Over.pullback p).obj G.X := t' ≫ g
    let b : T'' ⟶ (Over.pullback p).obj G.X := (pointsMulEquiv p G.X T'').symm (e.hom ≫ x)
    have h₂ : pointsMulEquiv p G.X T'' a * pointsMulEquiv p G.X T'' b =
        pointsMulEquiv p G.X T'' b * pointsMulEquiv p G.X T'' a :=
      ((pointsMulEquiv p G.X T'').map_mul a b).symm.trans
        ((congrArg (pointsMulEquiv p G.X T'') (show a * b = b * a from h₁)).trans
          ((pointsMulEquiv p G.X T'').map_mul b a))
    have ha : pointsMulEquiv p G.X T'' a = e.hom ≫ t ≫ g' := by
      rw [← Category.assoc, ht]
      exact pointsMulEquiv_comp p G.X t' g
    have hb : pointsMulEquiv p G.X T'' b = e.hom ≫ x := MulEquiv.apply_symm_apply _ _
    rw [ha, hb] at h₂
    have h₃ : e.hom ≫ ((t ≫ g') * x) = e.hom ≫ (x * (t ≫ g')) := by
      rw [MonObj.comp_mul, MonObj.comp_mul]
      exact h₂
    exact (cancel_epi e.hom).mp h₃

end Centre

variable {k : Type u} [Field k]

/-- VI_B 6.2.6, first assertion: over a field, every group scheme has a centre, which is a closed subgroup. -/
theorem exists_centre (G : Grp (Over (Spec (.of k)))) :
    ∃ (Z : Grp (Over (Spec (.of k)))) (i : Z ⟶ G), IsClosedImmersion i.hom.hom.left ∧ IsCentre i := by
  obtain ⟨C, c, hC, hcm, hc, hcr⟩ := exists_closed_center_of_field G.X
  have key : ∀ (T : Over (Spec (.of k))) (g : T ⟶ G.X), (∃ l : T ⟶ C, l ≫ c = g) ↔
      ∀ ⦃T' : Over (Spec (.of k))⦄ (t : T' ⟶ T) (x : T' ⟶ G.X), Commute (t ≫ g) x := by
    intro T g
    have h₁ : (∃ l : T ⟶ C, l ≫ c = g) ↔
        g ∈ (SubgroupFunctor.center (yonedaGrpObj G.X)).obj (op T) := by
      rw [← hcr]
      exact (mem_rangeFunctor_iff c g).symm
    have h₂ := SubgroupFunctor.mem_center_obj (G := yonedaGrpObj G.X) (U := op T) g
    exact h₁.trans (h₂.trans ⟨fun h T' t x ↦ h t.op x, fun h V f x ↦ h f.unop x⟩)
  let Z : Grp (Over (Spec (.of k))) := { X := C, grp := hC }
  let i : Z ⟶ G := Grp.homMk (A := Z) (B := G) c
  exact ⟨Z, i, hc, key⟩

variable [IsAlgClosed k] {K : Type u} [Field K] [IsAlgClosed K] [Algebra k K]
  {G : Grp (Over (Spec (.of k)))}

/-- XIX 1.9: let `k ⊆ K` be algebraically closed fields, and `G` a smooth connected affine group over `k`. Then
`G` is semisimple iff `G_K` is. -/
theorem isSemisimpleGroup_baseChange_iff [IsAffineHom G.X.hom] [Smooth G.X.hom] [ConnectedSpace G.X.left] :
    IsSemisimpleGroup ((baseChange (specBase k K)).obj G) ↔ IsSemisimpleGroup G := by
  let p := specBase k K
  obtain ⟨Z, i, hcl, hi⟩ := exists_centre G
  have hiK := isCentre_baseChange p hi
  have hclK : IsClosedImmersion ((baseChange p).map i).hom.hom.left :=
    MorphismProperty.of_isPullback (P := @IsClosedImmersion) (isPullback_pullback_map_left p i.hom.hom) hcl
  have hm : Mono i.hom.hom := (Over.forget _).mono_of_mono_map (inferInstanceAs (Mono i.hom.hom.left))
  have hmK : Mono ((baseChange p).map i).hom.hom :=
    (Over.forget _).mono_of_mono_map (inferInstanceAs (Mono ((baseChange p).map i).hom.hom.left))
  have h₁ := isSemisimpleGroup_iff_centre i hi.isCentralHom fun U c _ hc ↦ hi.exists_fac c hc
  have h₂ := isSemisimpleGroup_iff_centre ((baseChange p).map i) hiK.isCentralHom
    fun U c _ hc ↦ hiK.exists_fac c hc
  rw [h₁, h₂, isReductiveGroup_baseChange_iff]
  refine and_congr_right fun _ ↦ ?_
  have hsq : IsPullback (pullback.fst Z.X.hom p) ((baseChange p).obj Z).X.hom Z.X.hom p :=
    IsPullback.of_hasPullback Z.X.hom p
  refine ⟨fun h ↦ ?_, fun h ↦ MorphismProperty.of_isPullback (P := @IsFinite) hsq h⟩
  have hp : (@Surjective ⊓ @Flat ⊓ @QuasiCompact : MorphismProperty Scheme.{u}) p := by
    have hff : Module.FaithfullyFlat k K := inferInstance
    have hfl : Flat p := by
      rw [show p = Spec.map (CommRingCat.ofHom (algebraMap k K)) from rfl, Flat.SpecMap_iff]
      exact RingHom.flat_algebraMap_iff.mpr inferInstance
    have hs : Surjective p := ⟨fun x ↦ by
      have : Subsingleton (Spec (.of k)) := inferInstanceAs (Subsingleton (PrimeSpectrum k))
      exact ⟨(inferInstance : Nonempty (Spec (.of K))).some, Subsingleton.elim _ _⟩⟩
    exact ⟨⟨hs, hfl⟩, inferInstance⟩
  exact MorphismProperty.of_isPullback_of_descendsAlong (P := @IsFinite)
    (Q := @Surjective ⊓ @Flat ⊓ @QuasiCompact) hsq.flip hp h

end SGA.SGA3.ExposeXIX
