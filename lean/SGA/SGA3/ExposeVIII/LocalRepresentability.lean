/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeVIII.MorphismDescent
import SGA.SGA1.ExposeXI.Representability

/-!
# SGA 3, Exposé VIII, 1.7.3: representability by affine schemes is local for the fpqc topology

Let `F` be a sheaf for the fpqc topology on the category of schemes over `S`. Suppose that every
point of `S` has an open neighbourhood `V` and a faithfully flat quasi-compact morphism `S' ⟶ V`
such that the restriction of `F` to schemes over `S'` is represented by a scheme affine over `S'`.
Then `F` is represented by a scheme affine over `S`.

"The restriction of `F` to schemes over `S'` is represented by `a : X' ⟶ S'`" is the statement
`RepresentsOver F a u` of `SGA.SGA1.ExposeXI.Representability`.
-/

set_option backward.isDefEq.respectTransparency.types false

universe u

open CategoryTheory Limits Opposite MorphismProperty AlgebraicGeometry
open SGA.SGA1.ExposeXI

namespace SGA.SGA3.ExposeVIII

variable {S : Scheme.{u}} {F : (Over S)ᵒᵖ ⥤ Type u}

/-- The faithfully flat quasi-compact morphism `g : S' ⟶ V` to an open subset of `S`, and the scheme
`a : X' ⟶ S'` affine over `S'`, which represent `F` near a point of `S`. -/
structure LocalRepresentation (F : (Over S)ᵒᵖ ⥤ Type u) (V : S.Opens) where
  /-- The faithfully flat quasi-compact `V`-scheme. -/
  base : Over S
  /-- The structure morphism. -/
  toOpen : base ⟶ Over.mk V.ι
  flat : Flat toOpen.left
  surjective : Surjective toOpen.left
  quasiCompact : QuasiCompact toOpen.left
  /-- The representing scheme. -/
  total : Over S
  /-- The structure morphism of the representing scheme. -/
  proj : total ⟶ base
  isAffineHom : IsAffineHom proj.left
  /-- The universal section. -/
  section_ : F.obj (op total)
  representsOver : RepresentsOver F proj section_

/-- VIII.1.7.3, first assertion: let `F` be a sheaf for the fpqc topology on schemes over `S`. If,
locally on `S` and after a faithfully flat quasi-compact base change, `F` is represented by an
affine morphism, then `F` is represented by a scheme affine over `S`. -/
theorem exists_representableBy_of_localRepresentation (hF : Presieve.IsSheaf (fpqc S) F)
    (H : ∀ x : S, ∃ V : S.Opens, x ∈ V ∧ Nonempty (LocalRepresentation F V)) :
    ∃ X : Over S, IsAffineHom X.hom ∧ Nonempty (F.RepresentableBy X) := by
  refine exists_representableBy_of_isAffinelyRepresentedOn hF fun x ↦ ?_
  obtain ⟨V, hx, ⟨L⟩⟩ := H x
  have := L.flat
  have := L.surjective
  have := L.quasiCompact
  have := L.isAffineHom
  obtain ⟨X, f, u, k, hf, h, -, -⟩ := RepresentsOver.descend hF L.toOpen L.representsOver
  exact ⟨V, hx, X, f, u, hf, h⟩

/-- The universal section of a scheme which represents `F` represents `F` over the final object. -/
lemma representsOver_of_representableBy {X : Over S} (r : F.RepresentableBy X) :
    RepresentsOver F (Over.homMk X.hom (by simp) : X ⟶ Over.mk (𝟙 S)) (r.homEquiv (𝟙 X)) := by
  intro Z t
  have key (φ : Z ⟶ X) : F.map φ.op (r.homEquiv (𝟙 X)) = r.homEquiv φ := by
    rw [← r.homEquiv_comp, Category.comp_id]
  constructor
  · rintro ⟨φ, hφ⟩ ⟨ψ, hψ⟩ e
    refine Subtype.ext (r.homEquiv.injective ?_)
    rw [← key, ← key]
    exact e
  · intro s
    refine ⟨⟨r.homEquiv.symm s, ?_⟩, ?_⟩
    · ext
      have h1 := CategoryTheory.Over.w t
      change (r.homEquiv.symm s).left ≫ X.hom = t.left
      rw [CategoryTheory.Over.w]
      exact h1.symm.trans (Category.comp_id _)
    · change F.map (r.homEquiv.symm s).op _ = s
      rw [key, Equiv.apply_symm_apply]

/-- If `X` represents `F` and `a : X' ⟶ S'` represents the restriction of `F` to schemes over `S'`,
then `X' = X ×_S S'`. -/
lemma exists_isPullback_of_representsOver {X S' X' : Over S} (r : F.RepresentableBy X)
    {a : X' ⟶ S'} {u : F.obj (op X')} (h : RepresentsOver F a u) :
    ∃ k : X' ⟶ X, IsPullback k.left a.left X.hom S'.hom := by
  obtain ⟨k, hk, hu⟩ := (representsOver_of_representableBy r).exists_eq
    (a ≫ (Over.homMk S'.hom (by simp) : S' ⟶ Over.mk (𝟙 S))) u
  exact ⟨k, h.isPullback (representsOver_of_representableBy r) _ k hk hu⟩

/-- VIII.1.7.3, second assertion: let `P` be a property of morphisms which is local on the target
and which descends along faithfully flat quasi-compact morphisms. If `F` is represented by `X`, and,
for every point of `S`, the scheme `X' ⟶ S'` which represents `F` after a faithfully flat
quasi-compact base change `S' ⟶ V` of an open neighbourhood has the property `P`, then `X ⟶ S` has
the property `P`. For closed immersions and finite étale morphisms see
`isClosedImmersion_of_localRepresentation` and `finite_etale_of_localRepresentation`. -/
theorem property_of_localRepresentation (P : MorphismProperty Scheme.{u}) [IsZariskiLocalAtTarget P]
    [P.IsStableUnderBaseChange] [P.DescendsAlong (@Surjective ⊓ @Flat ⊓ @QuasiCompact)]
    {X : Over S} (r : F.RepresentableBy X)
    (H : ∀ x : S, ∃ V : S.Opens, x ∈ V ∧ ∃ L : LocalRepresentation F V, P L.proj.left) :
    P X.hom := by
  choose V hV L hL using H
  refine IsZariskiLocalAtTarget.of_iSup_eq_top V (top_le_iff.mp fun x _ ↦
    TopologicalSpace.Opens.mem_iSup.mpr ⟨x, hV x⟩) fun x ↦ ?_
  obtain ⟨k, hk⟩ := exists_isPullback_of_representsOver r (L x).representsOver
  have hb : (L x).toOpen.left ≫ (V x).ι = (L x).base.hom :=
    CategoryTheory.Over.w (L x).toOpen
  rw [← hb] at hk
  have t := (isPullback_morphismRestrict X.hom (V x)).flip
  have w : k.left ≫ X.hom = ((L x).proj.left ≫ (L x).toOpen.left) ≫ (V x).ι := by
    rw [Category.assoc]
    exact hk.w
  have h1 : IsPullback (t.lift k.left ((L x).proj.left ≫ (L x).toOpen.left) w) (L x).proj.left
      (X.hom ∣_ V x) (L x).toOpen.left := by
    refine IsPullback.of_right ?_ (t.lift_snd _ _ _) t
    rw [t.lift_fst]
    exact hk
  exact MorphismProperty.of_isPullback_of_descendsAlong
    (Q := (@Surjective ⊓ @Flat ⊓ @QuasiCompact : MorphismProperty Scheme.{u})) h1.flip
    ⟨⟨(L x).surjective, (L x).flat⟩, (L x).quasiCompact⟩ (hL x)

/-- Monomorphisms of schemes descend along faithfully flat quasi-compact morphisms. -/
instance monomorphisms_descendsAlong_fpqc :
    (monomorphisms Scheme.{u}).DescendsAlong (@Surjective ⊓ @Flat ⊓ @QuasiCompact) := by
  rw [← diagonal_isomorphisms]
  infer_instance

/-- Closed immersions descend along faithfully flat quasi-compact morphisms. -/
instance isClosedImmersion_descendsAlong_fpqc :
    DescendsAlong @IsClosedImmersion (@Surjective ⊓ @Flat ⊓ @QuasiCompact) := by
  rw [IsClosedImmersion.eq_isFinite_inf_mono]
  exact DescendsAlong.inf

/-- VIII.1.7.3: if the schemes `X' ⟶ S'` are closed immersions, so is `X ⟶ S`. -/
theorem isClosedImmersion_of_localRepresentation {X : Over S} (r : F.RepresentableBy X)
    (H : ∀ x : S, ∃ V : S.Opens, x ∈ V ∧ ∃ L : LocalRepresentation F V,
      IsClosedImmersion L.proj.left) : IsClosedImmersion X.hom :=
  property_of_localRepresentation @IsClosedImmersion r H

/-- VIII.1.7.3: if the schemes `X' ⟶ S'` are finite and étale, so is `X ⟶ S`. -/
theorem finite_etale_of_localRepresentation {X : Over S} (r : F.RepresentableBy X)
    (H : ∀ x : S, ∃ V : S.Opens, x ∈ V ∧ ∃ L : LocalRepresentation F V,
      IsFinite L.proj.left ∧ Etale L.proj.left) : IsFinite X.hom ∧ Etale X.hom :=
  ⟨property_of_localRepresentation @IsFinite r fun x ↦
      (H x).imp fun _ ⟨h, L, hL⟩ ↦ ⟨h, L, hL.1⟩,
    property_of_localRepresentation @Etale r fun x ↦
      (H x).imp fun _ ⟨h, L, hL⟩ ↦ ⟨h, L, hL.2⟩⟩

end SGA.SGA3.ExposeVIII
