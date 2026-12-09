/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.GroupScheme.FpqcQuotient
import SGA.SGA3.ExposeVIA.Homomorphisms
import SGA.SGA3.ExposeVIA.OverField
import SGA.SGA3.ExposeVIII.ClosedSubgroups
import StacksFrontier.AlgebraicGeometry.GroupScheme.Subgroups.Separation
import StacksFrontier.RingTheory.Flat.FaithfullyFlat.Projective
import StacksFrontier.RingTheory.HopfAlgebra.FinitelyGeneratedHopfSubalgebra

/-!
# SGA 3, Exposé VI_B: results over a field and wrappers

* 1.4.1, (i) ⇒ (v), and 1.4.2, over a field (SGA: over an artinian local ring).
* 1.6.1 (Cartier).
* 5.1: a group scheme is separated iff its unit section is a closed immersion. 5.2 over a field.
* 6.2.5: centralizers, transporters and normalizers over a field. These are the same results as
  VIII.6.7. The strict transporter of (ii) is the intersection of two transporters
  (`exists_closed_strictTransporter_conj_of_field`, through `exists_closed_inter`).
* 11.8.2: faithfully flat ring maps descend projectivity.
* 11.12: finitely generated sub-Hopf-algebras.

Much of the rest of VI_B is in the other `ExposeVIB` files; what is still open is listed in
`notes/topics/sga3-open-items.md`.
-/

set_option backward.isDefEq.respectTransparency.types false

universe u

open CategoryTheory Limits AlgebraicGeometry AlgebraicGeometry.GroupScheme MonoidalCategory
open CartesianMonoidalCategory MonObj

namespace SGA.SGA3.ExposeVIB

/-- The intersection of two closed subschemes, as subfunctors: a morphism `g` factors through the
pullback of two closed immersions iff it factors through both. -/
theorem exists_closed_inter {S : Scheme.{u}} {G C₁ C₂ : Over S} (c₁ : C₁ ⟶ G) (c₂ : C₂ ⟶ G)
    [IsClosedImmersion c₁.left] [IsClosedImmersion c₂.left] :
    ∃ (C : Over S) (c : C ⟶ G), IsClosedImmersion c.left ∧ ∀ ⦃T : Over S⦄ (g : T ⟶ G),
      ((∃ l : T ⟶ C₁, l ≫ c₁ = g) ∧ ∃ l : T ⟶ C₂, l ≫ c₂ = g) ↔ ∃ l : T ⟶ C, l ≫ c = g := by
  have hpb : IsPullback (pullback.fst c₁ c₂).left (pullback.snd c₁ c₂).left c₁.left c₂.left :=
    (IsPullback.of_hasPullback c₁ c₂).map (Over.forget S)
  have : IsClosedImmersion (pullback.fst c₁ c₂).left :=
    MorphismProperty.of_isPullback (P := @IsClosedImmersion) hpb.flip ‹_›
  refine ⟨pullback c₁ c₂, pullback.fst c₁ c₂ ≫ c₁, ?_, fun T g ↦ ⟨?_, ?_⟩⟩
  · change IsClosedImmersion ((pullback.fst c₁ c₂).left ≫ c₁.left)
    infer_instance
  · rintro ⟨⟨l₁, h₁⟩, ⟨l₂, h₂⟩⟩
    exact ⟨pullback.lift l₁ l₂ (h₁.trans h₂.symm), by rw [pullback.lift_fst_assoc, h₁]⟩
  · rintro ⟨l, rfl⟩
    exact ⟨⟨l ≫ pullback.fst c₁ c₂, by simp⟩, ⟨l ≫ pullback.snd c₁ c₂, by
      simp [pullback.condition]⟩⟩

section Field

variable {k : Type u} [Field k] {G H : Over (Spec (.of k))} [GrpObj G] [GrpObj H]

section Homomorphisms

variable [LocallyOfFiniteType G.hom] [LocallyOfFiniteType H.hom] (u : G ⟶ H) [IsMonHom u]

/-- VI_B 1.4.1, (i) ⇔ (v), over a field, for `u` quasi-compact: `u` is locally quasi-finite iff it
is finite. (SGA: over an artinian local ring. Conditions (ii)–(iv) are not considered.) -/
theorem locallyQuasiFinite_iff_isFinite [QuasiCompact u.left] :
    LocallyQuasiFinite u.left ↔ IsFinite u.left :=
  ⟨fun _ ↦ ExposeVIA.isFinite_of_locallyQuasiFinite u, fun _ ↦ inferInstance⟩

/-- VI_B 1.4.2, over a field: a quasi-compact homomorphism `u` of group schemes locally of finite
type is a closed immersion iff it is a monomorphism. (SGA: over an artinian local ring.) -/
theorem isClosedImmersion_iff_mono [QuasiCompact u.left] :
    IsClosedImmersion u.left ↔ Mono u :=
  ⟨fun _ ↦ (Over.forget _).mono_of_mono_map (inferInstanceAs (Mono u.left)),
    fun _ ↦ ExposeVIA.isClosedImmersion_of_mono u⟩

omit [LocallyOfFiniteType G.hom] [LocallyOfFiniteType H.hom] in
/-- VI_B 1.4.2, (ii) ⇔ (iii): `u` is a monomorphism iff its kernel is trivial, that is, iff a point
of `G` whose image is the unit is the unit. -/
theorem mono_iff_kernel :
    Mono u ↔ ∀ ⦃T : Over (Spec (.of k))⦄ (x : T ⟶ G), x ≫ u = 1 → x = 1 :=
  GrpObj.mono_iff_kernel u

end Homomorphisms

/-- VI_B 1.6.1 (Cartier): in characteristic zero, a group scheme locally of finite type is smooth.
-/
theorem smooth_of_charZero [CharZero k] (G : Over (Spec (.of k))) [GrpObj G]
    [LocallyOfFiniteType G.hom] : Smooth G.hom :=
  ExposeVIA.smooth_of_charZero G

/-- VI_B 5.2, over a field (SGA: over a discrete scheme): every group scheme is separated. -/
theorem isSeparated_hom (G : Over (Spec (.of k))) [GrpObj G] : IsSeparated G.hom :=
  ExposeVIII.isSeparated_hom_of_field G

/-- VI_B 6.2.5 (i): over a field, the centralizer of a morphism `Y ⟶ G` (SGA: of a subscheme `Y`) is
a closed subscheme of `G`. For homomorphisms `H ⟶ G`, it is a closed subgroup scheme:
`ExposeVIII.exists_closed_centralizer_of_field`. -/
theorem exists_closed_centralizer {Y : Over (Spec (.of k))} (y : Y ⟶ G) :
    ∃ (C : Over (Spec (.of k))) (c : C ⟶ G), IsClosedImmersion c.left ∧
      ∀ ⦃T : Over (Spec (.of k))⦄ (g : T ⟶ G),
        (∀ ⦃T' : Over (Spec (.of k))⦄ (t : T' ⟶ T) (x : T' ⟶ Y), Commute (t ≫ g) (x ≫ y)) ↔
          ∃ l : T ⟶ C, l ≫ c = g :=
  ExposeVIII.exists_closed_commute_of_field y

/-- VI_B 6.2.5 (i) and 6.2.6, first assertion: over a field, the centre is a closed subgroup scheme.
No finiteness is assumed. -/
theorem exists_closed_center (G : Over (Spec (.of k))) [GrpObj G] :
    ∃ (C : Over (Spec (.of k))) (c : C ⟶ G) (_ : GrpObj C) (_ : IsMonHom c),
      IsClosedImmersion c.left ∧
        ExposeVIII.rangeFunctor c = SubgroupFunctor.center (yonedaGrpObj G) :=
  ExposeVIII.exists_closed_center_of_field G

/-- VI_B 6.2.5 (i'): let `u, v : X ⟶ G` be two morphisms of schemes over a field. The points `g` of
`G` with `g u(x) g⁻¹ = v(x)` for all `x` are the points of a closed subscheme of `G`. -/
theorem exists_closed_transporter {X : Over (Spec (.of k))} (u v : X ⟶ G) :
    ∃ (C : Over (Spec (.of k))) (c : C ⟶ G), IsClosedImmersion c.left ∧
      ∀ ⦃T : Over (Spec (.of k))⦄ (g : T ⟶ G),
        (∀ ⦃T' : Over (Spec (.of k))⦄ (t : T' ⟶ T) (x : T' ⟶ X),
          (t ≫ g) * (x ≫ u) * (t ≫ g)⁻¹ = x ≫ v) ↔ ∃ l : T ⟶ C, l ≫ c = g := by
  have := ExposeVIII.isSeparated_hom_of_field G
  obtain ⟨C, c, hc, h⟩ := ExposeVIII.exists_closed_equalizer (X := G) (Z := G)
    (ExposeVIII.isEssentiallyProjective_of_field X.hom)
    (fst G X * (snd G X ≫ u) * (fst G X)⁻¹) (snd G X ≫ v)
  refine ⟨C, c, hc, fun T g ↦ ?_⟩
  rw [← h]
  simp only [MonObj.comp_mul, GrpObj.comp_inv, whiskerRight_fst, whiskerRight_snd_assoc]
  constructor
  · intro hg
    exact hg (fst T X) (snd T X)
  · intro hg T' t x
    have := congrArg (lift t x ≫ ·) hg
    simp only [MonObj.comp_mul, GrpObj.comp_inv, lift_fst_assoc, lift_snd_assoc] at this
    exact this

/-- VI_B 6.2.5 (ii), the strict transporter: over a field, for closed subschemes `Y` and `Z` of
`G` (closed immersions `y`, `z`), the points `g` with `g Y g⁻¹ = Z`, that is `int(g)(Y) ⊆ Z` and
`int(g⁻¹)(Z) ⊆ Y`, are the points of a closed subscheme of `G`. -/
theorem exists_closed_strictTransporter_conj_of_field {Y Z : Over (Spec (.of k))} (y : Y ⟶ G)
    (z : Z ⟶ G) [IsClosedImmersion y.left] [IsClosedImmersion z.left] :
    ∃ (C : Over (Spec (.of k))) (c : C ⟶ G), IsClosedImmersion c.left ∧
      ∀ ⦃T : Over (Spec (.of k))⦄ (g : T ⟶ G),
        ((∀ ⦃T' : Over (Spec (.of k))⦄ (t : T' ⟶ T) (x : T' ⟶ Y),
            ∃ l : T' ⟶ Z, l ≫ z = (t ≫ g) * (x ≫ y) * (t ≫ g)⁻¹) ∧
          ∀ ⦃T' : Over (Spec (.of k))⦄ (t : T' ⟶ T) (x : T' ⟶ Z),
            ∃ l : T' ⟶ Y, l ≫ y = (t ≫ g⁻¹) * (x ≫ z) * (t ≫ g⁻¹)⁻¹) ↔
          ∃ l : T ⟶ C, l ≫ c = g := by
  obtain ⟨C₁, c₁, hc₁, h₁⟩ := ExposeVIII.exists_closed_transporter_conj_of_field y z
  obtain ⟨C₂, c₂, hc₂, h₂⟩ := ExposeVIII.exists_closed_transporter_conj_of_field z y
  have hιι : (ι : G ⟶ G) ≫ ι = 𝟙 G := by
    rw [GrpObj.inv_eq_inv, GrpObj.comp_inv, Category.comp_id, inv_inv]
  have hι : IsIso (ι : G ⟶ G) := ⟨ι, hιι, hιι⟩
  have : IsClosedImmersion (c₂ ≫ (ι : G ⟶ G)).left := by
    have : IsIso (ι : G ⟶ G).left := (Over.forget _).map_isIso ι
    change IsClosedImmersion (c₂.left ≫ (ι : G ⟶ G).left)
    infer_instance
  obtain ⟨C, c, hc, h⟩ := exists_closed_inter c₁ (c₂ ≫ (ι : G ⟶ G))
  refine ⟨C, c, hc, fun T g ↦ ?_⟩
  rw [← h, h₁, h₂]
  refine and_congr_right' ⟨fun ⟨l, hl⟩ ↦ ⟨l, ?_⟩, fun ⟨l, hl⟩ ↦ ⟨l, ?_⟩⟩
  · rw [← Category.assoc, ← Hom.inv_def, hl, inv_inv]
  · rw [← inv_inv (l ≫ c₂), Hom.inv_def (l ≫ c₂), Category.assoc, hl]

/-- VI_B 6.2.5 (iii): over a field, the normalizer of a subgroup scheme is a closed subgroup
scheme. -/
theorem exists_closed_normalizer (i : H ⟶ G) [IsMonHom i] [IsImmersion i.left] :
    ∃ (C : Over (Spec (.of k))) (c : C ⟶ G) (_ : GrpObj C) (_ : IsMonHom c),
      IsClosedImmersion c.left ∧
        ExposeVIII.rangeFunctor c = (ExposeVIII.rangeFunctor i).normalizer :=
  ExposeVIII.exists_closed_normalizer_of_field i

/-- VI_B 11.12: an element of a commutative Hopf algebra `A` over a field is in a finitely generated
subalgebra `B` which is stable under the antipode, with `Δ(B) ⊆ B ⊗ B`. -/
theorem exists_fg_hopfSubalgebra_mem {A : Type*} [CommRing A] [HopfAlgebra k A] (x : A) :
    ∃ B : Subalgebra k A, B.FG ∧ x ∈ B ∧
      (∀ b ∈ B, Coalgebra.comul (R := k) b ∈ (Algebra.TensorProduct.map B.val B.val).range) ∧
      ∀ b ∈ B, HopfAlgebra.antipode k b ∈ B :=
  _root_.HopfAlgebra.exists_fg_hopfSubalgebra_mem x

end Field

/-- VI_B 5.1: a group scheme over `S` is separated iff its unit section is a closed immersion. -/
theorem isSeparated_iff {S : Scheme.{u}} (G : Over S) [GrpObj G] :
    IsSeparated G.hom ↔ IsClosedImmersion (η[G]).left :=
  letI := grpObjOverMk G
  isSeparated_iff_isClosedImmersion_one G.hom

/-- VI_B 11.8.2: if `A'` is faithfully flat over `A` and `A' ⊗ M` is projective over `A'`, then `M`
is projective over `A`. -/
theorem projective_of_faithfullyFlat {A M : Type*} [CommRing A] [AddCommGroup M] [Module A M]
    (A' : Type*) [CommRing A'] [Algebra A A'] [Module.FaithfullyFlat A A']
    [Module.Projective A' (TensorProduct A A' M)] : Module.Projective A M :=
  Module.Projective.of_projective_tensorProduct A'

end SGA.SGA3.ExposeVIB
