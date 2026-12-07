/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA3.ExposeXIX.SemisimpleFieldExtension

/-!
# SGA 3, Exposé XIX, 2.7: semisimple groups over any base

* `IsSemisimple G`: the group scheme `G` is affine and smooth, and its geometric fibres are semisimple.
* `isSemisimple_iff`: it is enough to look at the algebraic closures of the residue fields. This is SGA's
  definition.
* `IsSemisimple.baseChange`: semisimple groups are stable under base change.
* `isReductive_of_fpqc`, `isSemisimple_of_fpqc`: both notions can be checked after a faithfully flat and
  quasi-compact base change.
-/

universe u

open CategoryTheory Limits Opposite AlgebraicGeometry AlgebraicGeometry.GroupScheme MonoidalCategory
open CartesianMonoidalCategory MonObj SGA.SGA3.ExposeIX SGA.SGA3.ExposeVIII
open SGA.SGA3.ExposeVIA (rangeFunctor_isNormal_of_iso)
open SGA.SGA3.ExposeXVII (isIso_left_of_grpIso)
open SGA.SGA3.ExposeXII (geomPointOver)

namespace SGA.SGA3.ExposeXIX

section Iso

variable {k : Type u} [Field k] [IsAlgClosed k]

/-- Semisimple groups are invariant under isomorphism. -/
lemma IsSemisimpleGroup.of_iso {G G' : Grp (Over (Spec (.of k)))} (h : IsSemisimpleGroup G) (e : G' ≅ G) :
    IsSemisimpleGroup G' := by
  have hr := h.isReductiveGroup.of_iso e
  have i1 := isIso_left_of_grpIso e
  refine ⟨hr.isAffineHom, hr.smooth, hr.connectedSpace, fun R i hi ↦ ?_⟩
  have hcl := hi.isClosedImmersion
  have h4 : IsConnectedSolvableNormal (i ≫ e.hom) :=
    ⟨inferInstanceAs (IsClosedImmersion (i.hom.hom.left ≫ e.hom.hom.hom.left)), hi.smooth,
      hi.connectedSpace, hi.isSolvable,
      rangeFunctor_isNormal_of_iso i (i ≫ e.hom) e (Iso.refl R) (Category.id_comp _) hi.isNormal⟩
  have h5 : i.hom.hom ≫ e.hom.hom.hom = 1 := h.eq_one R (i ≫ e.hom) h4
  have he : e.hom.hom.hom ≫ e.inv.hom.hom = 𝟙 _ := congr(($(e.hom_inv_id)).hom.hom)
  rw [← Category.comp_id i.hom.hom, ← he, ← Category.assoc, h5, MonObj.one_comp]

end Iso

variable {S : Scheme.{u}}

/-- Every geometric point of `S` factors through the geometric point of a residue field. -/
lemma exists_factor_geomPoint {Ω : Type u} [Field Ω] [IsAlgClosed Ω] (q : Spec (.of Ω) ⟶ S) :
    ∃ (s : S) (_ : Algebra (AlgebraicClosure (S.residueField s)) Ω),
      specBase (AlgebraicClosure (S.residueField s)) Ω ≫ geomPointOver s = q ∧ s ∈ Set.range q := by
  obtain ⟨⟨s, f⟩, hf⟩ := (Scheme.SpecToEquivOfField Ω S).symm.surjective q
  have hf' : Spec.map f ≫ S.fromSpecResidueField s = q := hf
  let alg : Algebra (S.residueField s) Ω := f.hom.toAlgebra
  let l : AlgebraicClosure (S.residueField s) →ₐ[S.residueField s] Ω := IsAlgClosed.lift
  let alg' : Algebra (AlgebraicClosure (S.residueField s)) Ω := l.toRingHom.toAlgebra
  refine ⟨s, alg', ?_, ?_⟩
  · rw [← hf', ← Category.assoc]
    refine congrArg (· ≫ S.fromSpecResidueField s) ?_
    change Spec.map _ ≫ Spec.map _ = Spec.map _
    rw [← Spec.map_comp]
    refine congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext fun x ↦ ?_))
    exact l.commutes x
  · rw [← hf']
    refine ⟨(inferInstance : Nonempty (Spec (.of Ω))).some, ?_⟩
    rw [Scheme.Hom.comp_apply, S.fromSpecResidueField_apply]

/-- XIX 2.7: a group scheme over any base is semisimple, if it is affine and smooth and its geometric fibres
are semisimple. (SGA takes the geometric fibres over the algebraic closures of the residue fields. Here all
algebraically closed fields are used. The two definitions agree: `isSemisimple_iff`.) -/
structure IsSemisimple (G : Grp (Over S)) : Prop where
  isAffineHom : IsAffineHom G.X.hom
  smooth : Smooth G.X.hom
  geometricFibre : ∀ (Ω : Type u) [Field Ω] [IsAlgClosed Ω] (q : Spec (.of Ω) ⟶ S),
    IsSemisimpleGroup ((GroupScheme.baseChange q).obj G)

variable {G : Grp (Over S)}

lemma isAffineHom_baseChange {S' : Scheme.{u}} (f : S' ⟶ S) (h : IsAffineHom G.X.hom) :
    IsAffineHom ((GroupScheme.baseChange f).obj G).X.hom :=
  MorphismProperty.of_isPullback (P := @IsAffineHom) (IsPullback.of_hasPullback G.X.hom f) h

lemma smooth_baseChange {S' : Scheme.{u}} (f : S' ⟶ S) (h : Smooth G.X.hom) :
    Smooth ((GroupScheme.baseChange f).obj G).X.hom :=
  MorphismProperty.of_isPullback (P := @Smooth) (IsPullback.of_hasPullback G.X.hom f) h

/-- XIX 2.7: semisimple groups are reductive. -/
theorem IsSemisimple.isReductive (h : IsSemisimple G) : IsReductive G :=
  ⟨h.isAffineHom, h.smooth, fun Ω _ _ q ↦ (h.geometricFibre Ω q).isReductiveGroup⟩

/-- XIX 2.7: a group scheme is semisimple iff it is affine and smooth, and its fibres over the algebraic closures
of the residue fields are semisimple. This is SGA's definition. -/
theorem isSemisimple_iff : IsSemisimple G ↔ IsAffineHom G.X.hom ∧ Smooth G.X.hom ∧
    ∀ s : S, IsSemisimpleGroup ((GroupScheme.baseChange (geomPointOver s)).obj G) := by
  refine ⟨fun h ↦ ⟨h.isAffineHom, h.smooth, fun s ↦ h.geometricFibre _ _⟩,
    fun ⟨h1, h2, h⟩ ↦ ⟨h1, h2, fun Ω _ _ q ↦ ?_⟩⟩
  obtain ⟨s, alg, rfl, -⟩ := exists_factor_geomPoint q
  have := (h s).isAffineHom
  have := (h s).smooth
  have := (h s).connectedSpace
  exact (isSemisimpleGroup_baseChange_iff.mpr (h s)).of_iso
    (GroupScheme.baseChangeComp (geomPointOver s) (specBase (AlgebraicClosure (S.residueField s)) Ω) G)

/-- XIX 2.7: semisimple groups are stable under base change. -/
theorem IsSemisimple.baseChange {S' : Scheme.{u}} (hG : IsSemisimple G) (f : S' ⟶ S) :
    IsSemisimple ((GroupScheme.baseChange f).obj G) := by
  refine ⟨isAffineHom_baseChange f hG.isAffineHom, smooth_baseChange f hG.smooth, fun Ω _ _ q ↦ ?_⟩
  exact (hG.geometricFibre Ω (q ≫ f)).of_iso (GroupScheme.baseChangeComp f q G).symm

section Descent

variable {S' : Scheme.{u}} (f : S' ⟶ S) [Flat f] [Surjective f] [QuasiCompact f]

include f in
/-- Affine and smooth groups descend along faithfully flat and quasi-compact morphisms. -/
lemma isAffineHom_smooth_of_fpqc (h1 : IsAffineHom ((GroupScheme.baseChange f).obj G).X.hom)
    (h2 : Smooth ((GroupScheme.baseChange f).obj G).X.hom) :
    IsAffineHom G.X.hom ∧ Smooth G.X.hom := by
  have hsq : IsPullback (pullback.fst G.X.hom f) ((GroupScheme.baseChange f).obj G).X.hom G.X.hom f :=
    IsPullback.of_hasPullback G.X.hom f
  have hf : (@Surjective ⊓ @Flat ⊓ @QuasiCompact : MorphismProperty Scheme.{u}) f :=
    ⟨⟨inferInstance, inferInstance⟩, inferInstance⟩
  exact ⟨MorphismProperty.of_isPullback_of_descendsAlong (P := @IsAffineHom)
      (Q := @Surjective ⊓ @Flat ⊓ @QuasiCompact) hsq.flip hf h1,
    MorphismProperty.of_isPullback_of_descendsAlong (P := @Smooth)
      (Q := @Surjective ⊓ @Flat ⊓ @QuasiCompact) hsq.flip hf h2⟩

omit [Flat f] [QuasiCompact f] in
include f in
/-- Every geometric point over a residue field of `S` becomes a geometric point of `S'` after an extension of
the field. -/
lemma exists_extension_geomPoint (s : S) : ∃ (s' : S')
    (_ : Algebra (AlgebraicClosure (S.residueField s)) (AlgebraicClosure (S'.residueField s'))),
    specBase (AlgebraicClosure (S.residueField s)) (AlgebraicClosure (S'.residueField s')) ≫ geomPointOver s =
      geomPointOver s' ≫ f := by
  obtain ⟨s', hs'⟩ := f.surjective s
  obtain ⟨t, alg, ht, hr⟩ := exists_factor_geomPoint (geomPointOver s' ≫ f)
  have hts : t = s := by
    obtain ⟨x, rfl⟩ := hr
    rw [← hs', Scheme.Hom.comp_apply]
    refine congrArg f ?_
    change (Spec.map _ ≫ S'.fromSpecResidueField s') x = s'
    rw [Scheme.Hom.comp_apply, S'.fromSpecResidueField_apply]
  subst hts
  exact ⟨s', alg, ht⟩

include f in
/-- The fibre of `G` at a geometric point is connected, if the fibres of `G_{S'}` are connected. -/
lemma connectedSpace_of_fpqc (h : ∀ s' : S', ConnectedSpace
    ((GroupScheme.baseChange (geomPointOver s')).obj ((GroupScheme.baseChange f).obj G)).X.left) (s : S) :
    ConnectedSpace ((GroupScheme.baseChange (geomPointOver s)).obj G).X.left := by
  obtain ⟨s', alg, hs⟩ := exists_extension_geomPoint f s
  have h1 := h s'
  let k := AlgebraicClosure (S.residueField s)
  let K := AlgebraicClosure (S'.residueField s')
  let e₁ : (GroupScheme.baseChange (specBase k K)).obj ((GroupScheme.baseChange (geomPointOver s)).obj G) ≅
      (GroupScheme.baseChange (specBase k K ≫ geomPointOver s)).obj G :=
    (GroupScheme.baseChangeComp (geomPointOver s) (specBase k K) G).symm
  let e₂ : (GroupScheme.baseChange (geomPointOver s')).obj ((GroupScheme.baseChange f).obj G) ≅
      (GroupScheme.baseChange (geomPointOver s' ≫ f)).obj G :=
    (GroupScheme.baseChangeComp f (geomPointOver s') G).symm
  have e : (GroupScheme.baseChange (specBase k K)).obj ((GroupScheme.baseChange (geomPointOver s)).obj G) ≅
      (GroupScheme.baseChange (geomPointOver s')).obj ((GroupScheme.baseChange f).obj G) :=
    e₁ ≪≫ eqToIso (by rw [hs]) ≪≫ e₂.symm
  have i2 : IsIso e.inv.hom.hom.left := isIso_left_of_grpIso e.symm
  have h2 : ConnectedSpace ((GroupScheme.baseChange (specBase k K)).obj
      ((GroupScheme.baseChange (geomPointOver s)).obj G)).X.left :=
    (asIso e.inv.hom.hom.left).hom.homeomorph.surjective.connectedSpace (Scheme.Hom.continuous _)
  have hp : Surjective (specBase k K) := ⟨fun x ↦ by
    have : Subsingleton (Spec (.of k)) := inferInstanceAs (Subsingleton (PrimeSpectrum k))
    exact ⟨(inferInstance : Nonempty (Spec (.of K))).some, Subsingleton.elim _ _⟩⟩
  have hq : Surjective (pullback.fst ((GroupScheme.baseChange (geomPointOver s)).obj G).X.hom
    (specBase k K)) := inferInstance
  have h3 : ConnectedSpace ↥(Limits.pullback ((GroupScheme.baseChange (geomPointOver s)).obj G).X.hom
    (specBase k K)) := h2
  exact hq.surj.connectedSpace (Scheme.Hom.continuous _)

include f in
/-- XIX 2.7: "reductive" can be checked after a faithfully flat and quasi-compact base change. -/
theorem isReductive_of_fpqc (h : IsReductive ((GroupScheme.baseChange f).obj G)) : IsReductive G := by
  obtain ⟨h1, h2⟩ := isAffineHom_smooth_of_fpqc f h.isAffineHom h.smooth
  refine isReductive_iff.mpr ⟨h1, h2, fun s ↦ ?_⟩
  have h3 := connectedSpace_of_fpqc f (fun s' ↦ (h.geometricFibre _ (geomPointOver s')).connectedSpace) s
  have h4 : IsAffineHom ((GroupScheme.baseChange (geomPointOver s)).obj G).X.hom :=
    isAffineHom_baseChange (geomPointOver s) h1
  have h5 : Smooth ((GroupScheme.baseChange (geomPointOver s)).obj G).X.hom :=
    smooth_baseChange (geomPointOver s) h2
  obtain ⟨s', alg, hs⟩ := exists_extension_geomPoint f s
  refine (isReductiveGroup_baseChange_iff (K := AlgebraicClosure (S'.residueField s'))).mp ?_
  exact (h.geometricFibre _ (geomPointOver s')).of_iso
    ((GroupScheme.baseChangeComp (geomPointOver s) _ G).symm ≪≫ eqToIso (by rw [hs]) ≪≫
      GroupScheme.baseChangeComp f (geomPointOver s') G)

include f in
/-- XIX 2.7: "semisimple" can be checked after a faithfully flat and quasi-compact base change. -/
theorem isSemisimple_of_fpqc (h : IsSemisimple ((GroupScheme.baseChange f).obj G)) : IsSemisimple G := by
  obtain ⟨h1, h2⟩ := isAffineHom_smooth_of_fpqc f h.isAffineHom h.smooth
  refine isSemisimple_iff.mpr ⟨h1, h2, fun s ↦ ?_⟩
  have h3 := connectedSpace_of_fpqc f (fun s' ↦ (h.geometricFibre _ (geomPointOver s')).connectedSpace) s
  have h4 : IsAffineHom ((GroupScheme.baseChange (geomPointOver s)).obj G).X.hom :=
    isAffineHom_baseChange (geomPointOver s) h1
  have h5 : Smooth ((GroupScheme.baseChange (geomPointOver s)).obj G).X.hom :=
    smooth_baseChange (geomPointOver s) h2
  obtain ⟨s', alg, hs⟩ := exists_extension_geomPoint f s
  refine (isSemisimpleGroup_baseChange_iff (K := AlgebraicClosure (S'.residueField s'))).mp ?_
  exact (h.geometricFibre _ (geomPointOver s')).of_iso
    ((GroupScheme.baseChangeComp (geomPointOver s) _ G).symm ≪≫ eqToIso (by rw [hs]) ≪≫
      GroupScheme.baseChangeComp f (geomPointOver s') G)

end Descent

end SGA.SGA3.ExposeXIX
