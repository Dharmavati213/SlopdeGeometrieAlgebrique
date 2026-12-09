/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import Mathlib.AlgebraicGeometry.Morphisms.SmoothFiber
import SGA.SGA3.ExposeVIB.Fibres
import StacksFrontier.AlgebraicGeometry.Limits.LimitPreservingFunctorOfPoints
import StacksFrontier.AlgebraicGeometry.MoreMorphisms.CohenMacaulaySlice.EtaleSlice
import StacksFrontier.AlgebraicGeometry.Morphisms.Smooth.DifferentialsRank
import StacksFrontier.AlgebraicGeometry.Morphisms.Unramified.Fibers
import StacksFrontier.RingTheory.Henselian.SmoothResidueLift

/-!
# SGA 3, Exposé XI, §1 and 3.2: smooth, unramified and étale morphisms

§1 recalls results of EGA IV and SGA 1. Here they are taken from mathlib and the Stacks Project in Lean.

* 1.2 (i): smooth means flat with smooth fibres (SGA: with regular geometric fibres).
* 1.3 (i): unramified in terms of the diagonal and of the fibres.
* 1.4 (i): étale means flat and unramified; smooth and unramified.
* 1.9: the rank of the differentials of a smooth morphism is the dimension of the fibre.
* 1.10: étale sections of a smooth morphism, after an étale base change.
* 1.11: over a henselian local ring, for affine schemes.
* 3.2: a scheme is locally of finite presentation iff its functor of points commutes with filtered
  inductive limits of rings.

Elsewhere: 1.1, 1.6 (`FormallySmooth`), 1.8 (`OpenImmersions`), 1.3 (i) c), 1.3 (ii), 1.4 (ii)
(`PointwiseCriteria`), 1.11 for schemes (`HenselianSections`). Missing: 1.2 (ii), 1.5, 1.7, 3.4.
-/

set_option backward.isDefEq.respectTransparency.types false

universe u

open CategoryTheory Limits AlgebraicGeometry

namespace SGA.SGA3.ExposeXI

variable {X S : Scheme.{u}} (f : X ⟶ S)

/-- XI 1.2 (i): let `X` be locally of finite presentation over `S`. Then `X` is smooth over `S` iff it is
flat over `S` and its fibres are smooth. (SGA: iff it is flat and its geometric fibres are regular.) -/
theorem smooth_iff_flat_and_fibres [LocallyOfFinitePresentation f] :
    Smooth f ↔ Flat f ∧ ∀ s, Smooth (f.fiberToSpecResidueField s) :=
  ⟨fun _ ↦ ⟨inferInstance, fun s ↦ MorphismProperty.pullback_snd (P := @Smooth) _ _ ‹_›⟩,
    fun ⟨_, h⟩ ↦ Smooth.of_smooth_fiberToSpecResidueField f h⟩

/-- XI 1.3 (i), a) ⇔ b): let `X` be locally of finite type over `S`. Then `X` is unramified over `S` iff its
diagonal is an open immersion. -/
theorem unramified_iff_diagonal [LocallyOfFiniteType f] :
    FormallyUnramified f ↔ IsOpenImmersion (pullback.diagonal f) :=
  ⟨fun _ ↦ inferInstance, fun _ ↦ inferInstance⟩

/-- XI 1.3 (i), a) ⇔ e), first form: let `X` be locally of finite type over `S`. Then `X` is unramified over
`S` iff its fibres are unramified over the residue fields. -/
theorem unramified_iff_fibres [LocallyOfFiniteType f] :
    Unramified f ↔ ∀ s, Unramified (f.fiberToSpecResidueField s) := by
  refine ⟨fun h s ↦ ⟨fun y ↦ (unramifiedAt_iff_of_isPullback
    (IsPullback.of_hasPullback f (S.fromSpecResidueField s)) y).mp (Unramified.unramifiedAt _)⟩,
    fun h ↦ ⟨fun x ↦ ?_⟩⟩
  obtain ⟨y, hy⟩ := ExposeVIB.exists_fibreFst_eq (Over.mk f) x
  have h1 := (unramifiedAt_iff_of_isPullback
    (IsPullback.of_hasPullback f (S.fromSpecResidueField (f x))) y).mpr ((h (f x)).unramifiedAt y)
  rwa [show (pullback.fst f (S.fromSpecResidueField (f x))).base y = x from hy] at h1

/-- XI 1.3 (i), e), second form: a scheme over a field is unramified iff it is a disjoint sum of spectra of
finite separable extensions. -/
theorem unramified_iff_sum_of_separable (k : Type u) [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (.of k)) :
    Unramified f ↔
      ∃ (I : Type u) (K : I → Type u) (_ : ∀ i, Field (K i))
        (_ : ∀ i, Algebra k (K i)) (_ : ∀ i, Module.Finite k (K i))
        (_ : ∀ i, Algebra.IsSeparable k (K i))
        (e : X ≅ ∐ fun i ↦ Spec (.of (K i))),
        e.hom ≫ Sigma.desc (fun i ↦ Spec.map (CommRingCat.ofHom (algebraMap k (K i)))) = f :=
  unramified_iff_iso_coproduct_spectra_finite_separable k f

/-- XI 1.4 (i): let `X` be locally of finite presentation over `S`. Then `X` is étale over `S` iff it is
flat and unramified over `S`. -/
theorem etale_iff_flat_and_unramified [LocallyOfFinitePresentation f] :
    Etale f ↔ Flat f ∧ FormallyUnramified f := by
  rw [Etale.iff_flat_and_formallyUnramified]
  tauto

/-- XI 1.4: `X` is étale over `S` iff it is smooth and unramified over `S`. -/
theorem etale_iff_smooth_and_unramified : Etale f ↔ Smooth f ∧ FormallyUnramified f := by
  refine ⟨fun _ ↦ ⟨inferInstance, inferInstance⟩, fun ⟨_, _⟩ ↦ ?_⟩
  rw [Etale.iff_flat_and_formallyUnramified]
  exact ⟨inferInstance, inferInstance, inferInstance⟩

/-- XI 1.9: let `f : X ⟶ S` be smooth. The rank at `x` of the module of differentials is the dimension at
`x` of the fibre of `f` through `x`. -/
theorem finrank_differentials_eq_fibre_dimension [Smooth f] (x : X) :
    (Module.finrank (ToType (X.sheaf.presheaf.stalk x))
        (ToType (TopCat.Presheaf.stalk (C := AddCommGrpCat.{u})
          (Scheme.Hom.relativeDifferentials f).val.presheaf x)) : WithBot ℕ∞) =
      topologicalKrullDimAt (f.fiber (f x)) (f.asFiber x) :=
  finrank_stalk_relativeDifferentials_eq_fiberDimensionAt f x

/-- XI 1.10: let `f : X ⟶ S` be smooth at `x`, let `x` be closed in its fibre, and let the residue field
extension be separable. There is a subscheme of `X` through `x` which is étale over `S`. (SGA assumes that
the residue field extension is finite and separable; then `x` is closed in its fibre.) -/
theorem exists_etale_subscheme (x : X) (hsmooth : InfinitesimalLifting.SmoothAt f x)
    (hclosed : IsClosed ({f.asFiber x} : Set (f.fiber (f x))))
    (hsep : letI := (f.residueFieldMap x).hom.toAlgebra
      Algebra.IsSeparableExtension (S.residueField (f x)) (X.residueField x)) :
    ∃ (Z : Scheme.{u}) (i : Z ⟶ X) (z : Z),
      IsImmersion i ∧ i z = x ∧ Etale (i ≫ f) ∧ {z' : Z | (i ≫ f) z' = f x} = {z} :=
  Stacks.AlgebraicGeometry.exists_etale_immersion_with_singleton_fiber f x hsmooth hclosed hsep

/-- XI 1.11, for affine schemes: let `B` be a smooth algebra over a henselian local ring `R`. Every point of
the closed fibre with values in the residue field lifts to a point with values in `R`. -/
theorem exists_section_of_henselian {R B : Type u} [CommRing R] [CommRing B] [Algebra R B]
    [HenselianLocalRing R] [Algebra.Smooth R B] (ψ : B →ₐ[R] IsLocalRing.ResidueField R) :
    ∃ σ : B →ₐ[R] R, ∀ b, IsLocalRing.residue R (σ b) = ψ b :=
  HenselianLocalRing.exists_algHom_residue_of_smooth ψ

/-- XI 3.2: `X` is locally of finite presentation over `S` iff its functor of points commutes with filtered
inductive limits of rings. -/
theorem locallyOfFinitePresentation_iff_isLimitPreserving :
    LocallyOfFinitePresentation f ↔ Scheme.IsLimitPreserving S (yoneda.obj (Over.mk f)) :=
  Scheme.locallyOfFinitePresentation_iff_isLimitPreserving_yoneda f

end SGA.SGA3.ExposeXI
