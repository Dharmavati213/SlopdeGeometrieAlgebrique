/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import Mathlib.CategoryTheory.Monoidal.Cartesian.Grp
import SGA.SGA3.ExposeVIII.EssentiallyFreeExamples
import StacksFrontier.AlgebraicGeometry.GroupScheme.OverField.Separated
import StacksFrontier.AlgebraicGeometry.Groupoids.GroupSchemeProperties.Immersion

/-!
# SGA 3, Exposé VIII, 6.5 e) and 6.7: centralizers and normalizers

Let `G` be a group scheme over `S`.

* `rangeFunctor i`: the subgroup functor of `G` defined by a homomorphism `i : H ⟶ G`.
* `exists_closedSubgroup_of_mem_iff`: if the points of a subgroup functor `K` of `G` are the points
  of a closed subscheme of `G`, then this closed subscheme is a group scheme.
* `exists_closed_centralizer`, `exists_closed_center`, `exists_closed_normalizer`: VIII.6.5 e).
* `exists_closed_centralizer_of_field`, `exists_closed_center_of_field`,
  `exists_closed_normalizer_of_field`: VIII.6.7.

The centralizer, the centre and the normalizer are those of
`SGA.Foundations.GroupScheme.GroupFunctor`. SGA's "essentially free" is weakened to "essentially
projective", as in VIII.6.8.
-/

set_option backward.isDefEq.respectTransparency.types false

universe u

open CategoryTheory Limits Opposite AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
open MonObj

namespace SGA.SGA3.ExposeVIII

variable {S : Scheme.{u}} {G H : Over S} [GrpObj G] [GrpObj H]

/-- The subgroup functor of `G` defined by a homomorphism `i : H ⟶ G`: its points are the points of
`G` which come from a point of `H`. -/
noncomputable def rangeFunctor (i : H ⟶ G) [IsMonHom i] : SubgroupFunctor (yonedaGrpObj G) where
  obj T := ((yonedaGrpObjHom i).app T).hom.range
  map_mem {T T'} f := by
    rintro _ ⟨x, rfl⟩
    exact ⟨f.unop ≫ x, Category.assoc f.unop x i⟩

lemma mem_rangeFunctor_iff (i : H ⟶ G) [IsMonHom i] {T : Over S} (g : T ⟶ G) :
    g ∈ (rangeFunctor i).obj (op T) ↔ ∃ h : T ⟶ H, h ≫ i = g := Iff.rfl

/-- Let `K` be a subgroup functor of `G`, and `c : C ⟶ G` a closed immersion such that a point of
`G` is in `K` iff it comes from a point of `C`. Then `C` is a closed subgroup scheme of `G`, and `K`
is the subgroup functor which it defines. -/
theorem exists_closedSubgroup_of_mem_iff (K : SubgroupFunctor (yonedaGrpObj G)) {C : Over S}
    (c : C ⟶ G) [IsClosedImmersion c.left]
    (h : ∀ ⦃T : Over S⦄ (g : T ⟶ G), g ∈ K.obj (op T) ↔ ∃ l : T ⟶ C, l ≫ c = g) :
    ∃ (_ : GrpObj C) (_ : IsMonHom c), rangeFunctor c = K := by
  have hc : Mono c := (Over.forget S).mono_of_mono_map (inferInstanceAs (Mono c.left))
  let r : (K.toPresheaf ⋙ forget GrpCat).RepresentableBy C :=
    { homEquiv {T} :=
        { toFun l := ⟨l ≫ c, (h _).mpr ⟨l, rfl⟩⟩
          invFun x := ((h x.1).mp x.2).choose
          left_inv l := (cancel_mono c).mp ((h (l ≫ c)).mp ((h _).mpr ⟨l, rfl⟩)).choose_spec
          right_inv x := Subtype.ext ((h x.1).mp x.2).choose_spec }
      homEquiv_comp f g := Subtype.ext (Category.assoc f g c) }
  let grp : GrpObj C := GrpObj.ofRepresentableBy C K.toPresheaf r
  have hr {T : Over S} (l : T ⟶ C) : (r.homEquiv l).1 = l ≫ c := rfl
  have hmul : μ[C] = r.homEquiv.symm (r.homEquiv (fst C C) * r.homEquiv (snd C C)) := rfl
  have hone : η[C] = r.homEquiv.symm 1 := rfl
  have hmon : IsMonHom c :=
    { one_hom := by
        rw [hone, ← hr, Equiv.apply_symm_apply, MonObj.one_eq_one]
        rfl
      mul_hom := by
        rw [hmul, ← hr, Equiv.apply_symm_apply, MonObj.mul_eq_mul, MonObj.comp_mul]
        change (fst C C ≫ c) * (snd C C ≫ c) = _
        rw [tensorHom_fst, tensorHom_snd] }
  exact ⟨grp, hmon, SubgroupFunctor.ext fun T ↦ Subgroup.ext fun g ↦ (h (T := T.unop) g).symm⟩

section Centralizer

/-- VIII.6.5 e): let `z : Z ⟶ G` be a morphism, with `Z` essentially projective over `S` (SGA: a
subscheme of `G`, essentially free over `S`), and suppose that `G` is separated over `S`. The points
of `G` which commute with all points of `Z` are the points of a closed subscheme of `G`. -/
theorem exists_closed_commute {Z : Over S} (z : Z ⟶ G) (hZ : IsEssentiallyProjective Z.hom)
    [IsSeparated G.hom] :
    ∃ (C : Over S) (c : C ⟶ G), IsClosedImmersion c.left ∧ ∀ ⦃T : Over S⦄ (g : T ⟶ G),
      (∀ ⦃T' : Over S⦄ (t : T' ⟶ T) (x : T' ⟶ Z), Commute (t ≫ g) (x ≫ z)) ↔
        ∃ l : T ⟶ C, l ≫ c = g := by
  obtain ⟨C, c, hc, h⟩ := exists_closed_equalizer (X := G) (Z := G) hZ
    (fst G Z * (snd G Z ≫ z)) ((snd G Z ≫ z) * fst G Z)
  refine ⟨C, c, hc, fun T g ↦ ?_⟩
  rw [← h]
  simp only [MonObj.comp_mul, whiskerRight_fst, whiskerRight_snd_assoc]
  constructor
  · intro hg
    exact hg (fst T Z) (snd T Z)
  · intro hg T' t x
    have := congrArg (lift t x ≫ ·) hg
    simp only [MonObj.comp_mul, lift_fst_assoc, lift_snd_assoc] at this
    exact this

/-- VIII.6.5 e): let `i : H ⟶ G` be a homomorphism, with `H` essentially projective (SGA:
essentially free) and `G` separated over `S`. The centralizer of `H` in `G` is a closed subgroup
scheme. -/
theorem exists_closed_centralizer (i : H ⟶ G) [IsMonHom i] (hH : IsEssentiallyProjective H.hom)
    [IsSeparated G.hom] :
    ∃ (C : Over S) (c : C ⟶ G) (_ : GrpObj C) (_ : IsMonHom c), IsClosedImmersion c.left ∧
      rangeFunctor c = (rangeFunctor i).centralizer := by
  obtain ⟨C, c, hc, h⟩ := exists_closed_commute i hH
  obtain ⟨grp, hmon, e⟩ := exists_closedSubgroup_of_mem_iff (rangeFunctor i).centralizer c
    fun T g ↦ by
      refine Iff.trans ?_ (h g)
      refine (SubgroupFunctor.mem_centralizer_obj (rangeFunctor i) (U := op T) g).trans ?_
      constructor
      · intro hg T' t x
        exact hg t.op _ ⟨x, rfl⟩
      · rintro hg T' t _ ⟨x, rfl⟩
        exact hg t.unop x
  exact ⟨C, c, grp, hmon, hc, e⟩

/-- VIII.6.5 e): if `G` is essentially projective (SGA: essentially free) and separated over `S`,
its centre is a closed subgroup scheme. -/
theorem exists_closed_center (hG : IsEssentiallyProjective G.hom) [IsSeparated G.hom] :
    ∃ (C : Over S) (c : C ⟶ G) (_ : GrpObj C) (_ : IsMonHom c), IsClosedImmersion c.left ∧
      rangeFunctor c = SubgroupFunctor.center (yonedaGrpObj G) := by
  obtain ⟨C, c, grp, hmon, hc, e⟩ := exists_closed_centralizer (𝟙 G) hG
  refine ⟨C, c, grp, hmon, hc, e.trans ?_⟩
  have : rangeFunctor (𝟙 G) = ⊤ := SubgroupFunctor.ext fun T ↦ Subgroup.ext fun g ↦
    ⟨fun _ ↦ trivial, fun _ ↦ ⟨g, Category.comp_id (show T.unop ⟶ G from g)⟩⟩
  rw [this]
  rfl

end Centralizer

section Normalizer

/-- VIII.6.5 e): let `Y ⟶ G` be a morphism, with `Y` essentially projective over `S`, and `Z ⟶ G` a
closed immersion. The transporter of `Y` into `Z`, for the action of `G` on itself by inner
automorphisms, is a closed subscheme of `G`. (SGA makes this statement for an action of `G` on any
scheme `X`, and for subschemes `Y` and `Z` of `X`.) -/
theorem exists_closed_transporter_conj {Y Z : Over S} (y : Y ⟶ G) (z : Z ⟶ G)
    [IsClosedImmersion z.left] (hY : IsEssentiallyProjective Y.hom) :
    ∃ (C : Over S) (c : C ⟶ G), IsClosedImmersion c.left ∧ ∀ ⦃T : Over S⦄ (g : T ⟶ G),
      (∀ ⦃T' : Over S⦄ (t : T' ⟶ T) (x : T' ⟶ Y),
        ∃ l : T' ⟶ Z, l ≫ z = (t ≫ g) * (x ≫ y) * (t ≫ g)⁻¹) ↔ ∃ l : T ⟶ C, l ≫ c = g := by
  obtain ⟨C, c, hc, h⟩ := exists_closed_transporter (X := G) (Z := G) hY
    (fst G Y * (snd G Y ≫ y) * (fst G Y)⁻¹) z
  refine ⟨C, c, hc, fun T g ↦ ?_⟩
  rw [← h]
  simp only [MonObj.comp_mul, GrpObj.comp_inv, whiskerRight_fst, whiskerRight_snd_assoc]
  constructor
  · intro hg
    exact hg (fst T Y) (snd T Y)
  · rintro ⟨l, hl⟩ T' t x
    refine ⟨lift t x ≫ l, ?_⟩
    rw [Category.assoc, hl]
    simp only [MonObj.comp_mul, GrpObj.comp_inv, lift_fst_assoc, lift_snd_assoc]

/-- VIII.6.5 e): let `i : H ⟶ G` be a closed subgroup scheme, essentially projective over `S` (SGA:
essentially free). The normalizer of `H` in `G` is a closed subgroup scheme. -/
theorem exists_closed_normalizer (i : H ⟶ G) [IsMonHom i] [IsClosedImmersion i.left]
    (hH : IsEssentiallyProjective H.hom) :
    ∃ (C : Over S) (c : C ⟶ G) (_ : GrpObj C) (_ : IsMonHom c), IsClosedImmersion c.left ∧
      rangeFunctor c = (rangeFunctor i).normalizer := by
  obtain ⟨A, a, ha, h⟩ := exists_closed_transporter_conj i i hH
  -- the points `g` such that `g⁻¹` is in `A`
  let b : A ⟶ G := a ≫ ι[G]
  have hb : IsClosedImmersion b.left := by
    have h1 : IsIso (ι[G] : G ⟶ G) := ⟨ι[G], by simp, by simp⟩
    have h2 : IsIso (ι[G] : G ⟶ G).left := (Over.forget S).map_isIso ι[G]
    exact inferInstanceAs (IsClosedImmersion (a.left ≫ (ι[G] : G ⟶ G).left))
  have hbi {T : Over S} (g : T ⟶ G) : (∃ l, l ≫ b = g) ↔ ∃ l, l ≫ a = g⁻¹ := by
    refine exists_congr fun l ↦ ?_
    rw [show l ≫ b = (l ≫ a)⁻¹ from (Category.assoc _ _ _).symm, inv_eq_iff_eq_inv]
  let c : pullback a b ⟶ G := pullback.fst a b ≫ a
  have hcl : IsClosedImmersion c.left := by
    have h1 : IsClosedImmersion (pullback.fst a b).left :=
      MorphismProperty.of_isPullback (P := @IsClosedImmersion)
        ((IsPullback.of_hasPullback a b).map (Over.forget S)).flip hb
    exact inferInstanceAs (IsClosedImmersion ((pullback.fst a b).left ≫ a.left))
  have hc {T : Over S} (g : T ⟶ G) :
      (∃ l, l ≫ c = g) ↔ (∃ l, l ≫ a = g) ∧ ∃ l, l ≫ a = g⁻¹ := by
    rw [← hbi]
    constructor
    · rintro ⟨l, rfl⟩
      refine ⟨⟨l ≫ pullback.fst a b, Category.assoc _ _ _⟩, l ≫ pullback.snd a b, ?_⟩
      rw [Category.assoc, ← pullback.condition]
    · rintro ⟨⟨l, hl⟩, l', hl'⟩
      refine ⟨pullback.lift l l' (hl.trans hl'.symm), ?_⟩
      exact (pullback.lift_fst_assoc _ _ _ _).trans hl
  obtain ⟨grp, hmon, e⟩ := exists_closedSubgroup_of_mem_iff (rangeFunctor i).normalizer c
    fun T g ↦ by
      refine Iff.trans ?_ ((and_congr (h g) (h g⁻¹)).trans (hc g).symm)
      refine (SubgroupFunctor.mem_normalizer_obj (rangeFunctor i) (U := op T) g).trans ?_
      constructor
      · intro hg
        constructor
        · intro T' t x
          exact (hg t.op (x ≫ i)).mpr ⟨x, rfl⟩
        · intro T' t x
          rw [GrpObj.comp_inv, inv_inv]
          refine (hg t.op ((t ≫ g)⁻¹ * (x ≫ i) * (t ≫ g))).mp ⟨x, ?_⟩
          change x ≫ i = (t ≫ g) * ((t ≫ g)⁻¹ * (x ≫ i) * (t ≫ g)) * (t ≫ g)⁻¹
          group
      · rintro ⟨h₁, h₂⟩ T' t (x : T'.unop ⟶ G)
        constructor
        · rintro ⟨y, hy⟩
          obtain ⟨l, hl⟩ := h₂ t.unop y
          refine ⟨l, hl.trans ?_⟩
          have hy' : y ≫ i = (t.unop ≫ g) * x * (t.unop ≫ g)⁻¹ := hy
          rw [hy', GrpObj.comp_inv, inv_inv]
          group
        · rintro ⟨y, rfl⟩
          exact h₁ t.unop y
  exact ⟨_, c, grp, hmon, hcl, e⟩

end Normalizer

section Field

variable {k : Type u} [Field k] {G H : Over (Spec (.of k))} [GrpObj G] [GrpObj H]

/-- A group scheme over a field is separated over it. -/
lemma isSeparated_hom_of_field (G : Over (Spec (.of k))) [GrpObj G] : IsSeparated G.hom := by
  have : G.left.IsSeparated := isSeparated_of_groupScheme_over_field (Grp.mk G)
  have h : IsSeparated (G.hom ≫ terminal.from (Spec (.of k))) := by
    rw [Subsingleton.elim (G.hom ≫ terminal.from (Spec (.of k))) (terminal.from G.left)]
    exact (Scheme.isSeparated_iff _).mp this
  exact IsSeparated.of_comp G.hom (terminal.from (Spec (.of k)))

/-- VIII.6.7: over a field, the points of `G` which commute with all points of a scheme `Z ⟶ G`
(SGA: a subscheme `Z` of `G`) are the points of a closed subscheme of `G`. -/
theorem exists_closed_commute_of_field {Z : Over (Spec (.of k))} (z : Z ⟶ G) :
    ∃ (C : Over (Spec (.of k))) (c : C ⟶ G), IsClosedImmersion c.left ∧
      ∀ ⦃T : Over (Spec (.of k))⦄ (g : T ⟶ G),
        (∀ ⦃T' : Over (Spec (.of k))⦄ (t : T' ⟶ T) (x : T' ⟶ Z), Commute (t ≫ g) (x ≫ z)) ↔
          ∃ l : T ⟶ C, l ≫ c = g :=
  have := isSeparated_hom_of_field G
  exists_closed_commute z (isEssentiallyProjective_of_field Z.hom)

/-- VIII.6.7: over a field, the centralizer of a homomorphism `i : H ⟶ G` (SGA: of a subscheme of
`G`) is a closed subgroup scheme. -/
theorem exists_closed_centralizer_of_field (i : H ⟶ G) [IsMonHom i] :
    ∃ (C : Over (Spec (.of k))) (c : C ⟶ G) (_ : GrpObj C) (_ : IsMonHom c),
      IsClosedImmersion c.left ∧ rangeFunctor c = (rangeFunctor i).centralizer :=
  have := isSeparated_hom_of_field G
  exists_closed_centralizer i (isEssentiallyProjective_of_field H.hom)

variable (G) in
/-- VIII.6.7: over a field, the centre of a group scheme is a closed subgroup scheme. -/
theorem exists_closed_center_of_field :
    ∃ (C : Over (Spec (.of k))) (c : C ⟶ G) (_ : GrpObj C) (_ : IsMonHom c),
      IsClosedImmersion c.left ∧ rangeFunctor c = SubgroupFunctor.center (yonedaGrpObj G) :=
  have := isSeparated_hom_of_field G
  exists_closed_center (isEssentiallyProjective_of_field G.hom)

/-- VIII.6.7: over a field, the transporter of `Y ⟶ G` (SGA: a subscheme) into a closed subscheme
`Z` of `G`, for inner automorphisms, is a closed subscheme of `G`. -/
theorem exists_closed_transporter_conj_of_field {Y Z : Over (Spec (.of k))} (y : Y ⟶ G)
    (z : Z ⟶ G) [IsClosedImmersion z.left] :
    ∃ (C : Over (Spec (.of k))) (c : C ⟶ G), IsClosedImmersion c.left ∧
      ∀ ⦃T : Over (Spec (.of k))⦄ (g : T ⟶ G),
        (∀ ⦃T' : Over (Spec (.of k))⦄ (t : T' ⟶ T) (x : T' ⟶ Y),
          ∃ l : T' ⟶ Z, l ≫ z = (t ≫ g) * (x ≫ y) * (t ≫ g)⁻¹) ↔ ∃ l : T ⟶ C, l ≫ c = g :=
  exists_closed_transporter_conj y z (isEssentiallyProjective_of_field Y.hom)

/-- VIII.6.7: over a field, the normalizer of a subgroup scheme (a homomorphism which is an
immersion; it is then closed, VI_A 0.5.2) is a closed subgroup scheme. -/
theorem exists_closed_normalizer_of_field (i : H ⟶ G) [IsMonHom i] [IsImmersion i.left] :
    ∃ (C : Over (Spec (.of k))) (c : C ⟶ G) (_ : GrpObj C) (_ : IsMonHom c),
      IsClosedImmersion c.left ∧ rangeFunctor c = (rangeFunctor i).normalizer := by
  have : IsImmersion (Grp.homMk (A := Grp.mk H) (B := Grp.mk G) i).hom.hom.left := ‹_›
  have : IsClosedImmersion i.left :=
    AlgebraicGeometry.isClosedImmersion_of_isImmersion (Grp.homMk (A := Grp.mk H) (B := Grp.mk G) i)
  exact exists_closed_normalizer i (isEssentiallyProjective_of_field H.hom)

end Field

end SGA.SGA3.ExposeVIII
