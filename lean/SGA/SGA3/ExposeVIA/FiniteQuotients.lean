/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.GroupScheme.QuotientGroup
import SGA.SGA3.ExposeV.DescentData
import StacksFrontier.AlgebraicGeometry.Descent.ClosedImmersionEffectiveDescent
import StacksFrontier.AlgebraicGeometry.Descent.SmoothDescent
import StacksFrontier.AlgebraicGeometry.Morphisms.FlatMorphisms.PointwiseBaseChange
import StacksFrontier.AlgebraicGeometry.AmpleAffineAvoidance.AmpleFiniteSet
import StacksFrontier.AlgebraicGeometry.GroupScheme.OverField.QuasiProjective
import StacksFrontier.AlgebraicGeometry.GroupScheme.OverField.Separated

/-!
# SGA 3, Exposé VI_A, 3.2: quotients by finite subgroups

Let `j : F ⟶ G` be a monomorphism of group schemes over `S`, with `F` finite locally free over `S`. The
pair `(g, f) ↦ g f` and `(g, f) ↦ g` is an equivalence relation on `G` (`isEquivalenceRelation_translate`).
Its quotient `G/F` exists in the following cases, by V.4.1:

* `exists_quotient`: the orbits `x F` lie in affine open subsets;
* `exists_quotient_of_isAffineHom`: `G` is affine over `S`;
* `exists_quotient_of_field`: `S` is the spectrum of a field, and `G` is of finite type.

In each case `p : G ⟶ G/F` is finite locally free and surjective, and `G × F ≅ G ×_{G/F} G`. This is 3.2
(iv) a) and a') for these `F`. It gives 3.2 (i) in the category of schemes and for fppf sheaves
(`IsFppfCoequalizer.isColimit`, `existsUnique_map_eq`); SGA's (i) is about ringed spaces.

* `exists_grpObj_quotient`, `exists_quotientGroup_of_field`: 3.2 (iv) d), if `F` is invariant, `G/F` is a group
  scheme and `F` is the kernel of `G ⟶ G/F`.

* `flat_of_isQuotient`, `smooth_of_isQuotient`: 3.2 (iv) b), if `G` is flat (smooth) over `S`, so is `G/F`.
* `isSeparated_quotient`: 3.2 (iv) c), if `F` is closed in `G`, then `G/F` is separated over `S`.

SGA works over an artinian local ring, with any `F` locally of finite type over it, and takes the left
quotient `F\G`. Missing: subgroups which are not finite; homomorphisms `F ⟶ G` with a kernel.
-/

set_option backward.isDefEq.respectTransparency.types false

universe u

open CategoryTheory Limits AlgebraicGeometry AlgebraicGeometry.GroupScheme MonoidalCategory
open CartesianMonoidalCategory MonObj Topology Stacks.Morphisms

namespace SGA.SGA3.ExposeVIA

variable {S : Scheme.{u}} {F G : Over S} [GrpObj F] [GrpObj G] (j : F ⟶ G)

/-- The square of the second projections `Z × T ⟶ T` and `Z × Y ⟶ Y` is cartesian. -/
lemma isPullback_whiskerLeft_snd_left' (Z : Over S) {T Y : Over S} (a : T ⟶ Y) :
    IsPullback (Z ◁ a).left (snd Z T).left (snd Z Y).left a.left := by
  have : IsPullback (Z ◁ a) (snd Z T) (snd Z Y) a := by
    refine IsPullback.of_isLimit' ⟨whiskerLeft_snd _ _⟩ (PullbackCone.IsLimit.mk _
      (fun s ↦ lift (s.fst ≫ fst Z Y) s.snd) (fun s ↦ ?_) (fun s ↦ lift_snd _ _)
      (fun s m h₁ h₂ ↦ ?_))
    · refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
      · rw [Category.assoc, whiskerLeft_fst, lift_fst]
      · rw [Category.assoc, whiskerLeft_snd, lift_snd_assoc, s.condition]
    · refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
      · rw [lift_fst, ← h₁, Category.assoc, whiskerLeft_fst]
      · rw [h₂, lift_snd]
  exact this.map (Over.forget _)

omit [GrpObj F] in
/-- The translation `(g, f) ↦ g f` on points. -/
lemma lift_comp_translate {T : Over S} (a : T ⟶ G) (b : T ⟶ F) :
    lift a b ≫ G ◁ j ≫ μ[G] = a * (b ≫ j) := by
  rw [← Category.assoc, lift_whiskerLeft]
  rfl

omit [GrpObj F] in
lemma comp_translate {T : Over S} (a : T ⟶ G ⊗ F) :
    a ≫ G ◁ j ≫ μ[G] = (a ≫ fst G F) * ((a ≫ snd G F) ≫ j) := by
  rw [← lift_comp_translate, lift_comp_fst_snd]

/-- The equivalence relation of right translations is transitive. -/
lemma lift_mul_comp_translate [IsMonHom j] {T : Over S} (a b : T ⟶ G ⊗ F)
    (hab : a ≫ fst G F = (b ≫ fst G F) * ((b ≫ snd G F) ≫ j)) :
    lift (b ≫ fst G F) ((b ≫ snd G F) * (a ≫ snd G F)) ≫ G ◁ j ≫ μ[G] = a ≫ G ◁ j ≫ μ[G] := by
  rw [lift_comp_translate, MonObj.mul_comp, ← _root_.mul_assoc, comp_translate, hab]

/-- The right translations by a subgroup define an equivalence relation. -/
theorem isEquivalenceRelation_translate [IsMonHom j] [Mono j] :
    IsEquivalenceRelation (G ◁ j ≫ μ[G]) (fst G F) := by
  let c₁ := pullback.fst (fst G F) (G ◁ j ≫ μ[G])
  let c₂ := pullback.snd (fst G F) (G ◁ j ≫ μ[G])
  have hc : c₁ ≫ fst G F = (c₂ ≫ fst G F) * ((c₂ ≫ snd G F) ≫ j) := by
    rw [← comp_translate]
    exact pullback.condition
  have hs₁ : lift (G ◁ j ≫ μ[G]) (snd G F)⁻¹ ≫ G ◁ j ≫ μ[G] = fst G F := by
    rw [lift_comp_translate, GrpObj.inv_comp]
    have := comp_translate j (𝟙 (G ⊗ F))
    rw [Category.id_comp, Category.id_comp, Category.id_comp] at this
    rw [this, mul_inv_cancel_right]
  have hm : ∀ {T : Over S} (a b : T ⟶ G ⊗ F), a ≫ G ◁ j ≫ μ[G] = b ≫ G ◁ j ≫ μ[G] →
      a ≫ fst G F = b ≫ fst G F → a = b := by
    intro T a b h₁ h₂
    rw [comp_translate, comp_translate, h₂] at h₁
    have h3 : a ≫ snd G F = b ≫ snd G F := by
      rw [← cancel_mono j]
      exact mul_left_cancel h₁
    exact CartesianMonoidalCategory.hom_ext _ _ h₂ h3
  exact ⟨⟨{
    right_cancellation := fun _ a b h₁ h₂ ↦ hm a b h₁ h₂
    r := lift (𝟙 G) 1
    reflexivity₁ := by rw [lift_comp_translate, MonObj.one_comp, _root_.mul_one]
    reflexivity₂ := lift_fst _ _
    s := lift (G ◁ j ≫ μ[G]) (snd G F)⁻¹
    symmetry₁ := hs₁
    symmetry₂ := lift_fst _ _
    c := pullback.cone _ _
    isLimit := pullback.isLimit _ _
    t := lift (c₂ ≫ fst G F) ((c₂ ≫ snd G F) * (c₁ ≫ snd G F))
    transitivity₁ := lift_mul_comp_translate j c₁ c₂ hc
    transitivity₂ := lift_fst _ _ }⟩⟩

/-- VI_A 3.2 (iv) a): let `j : F ⟶ G` be a monomorphism of group schemes over `S`, with `F` finite
locally free. If every orbit `x F` lies in an affine open subset of `G`, the quotient `G/F` exists: there
is a finite locally free surjective morphism `p : G ⟶ Q` such that `(g, f) ↦ (g f, g)` is an isomorphism
`G × F ≅ G ×_Q G`. -/
theorem exists_quotient [IsMonHom j] [Mono j] [IsFiniteLocallyFree F.hom]
    (hb : ∀ x : G.left, ∃ W : G.left.Opens, IsAffineOpen W ∧
      (G ◁ j ≫ μ[G]).left '' ((fst G F).left ⁻¹' {x}) ⊆ (W : Set G.left)) :
    ∃ (Q : Over S) (p : G ⟶ Q), IsFiniteLocallyFree p.left ∧
      IsFppfCoequalizer (G ◁ j ≫ μ[G]) (fst G F) p := by
  have := isEquivalenceRelation_translate j
  have hfl : IsFiniteLocallyFree (fst G F).left := by
    obtain ⟨h1, h2, h3⟩ :=
      (isFiniteLocallyFree_iff_isFinite_flat_locallyOfFinitePresentation F.hom).mp ‹_›
    exact (isFiniteLocallyFree_iff_isFinite_flat_locallyOfFinitePresentation _).mpr
      ⟨inferInstanceAs (IsFinite (pullback.fst G.hom F.hom)),
        inferInstanceAs (Flat (pullback.fst G.hom F.hom)),
        inferInstanceAs (LocallyOfFinitePresentation (pullback.fst G.hom F.hom))⟩
  exact ExposeV.exists_quotient_of_pair (G ◁ j ≫ μ[G]) (fst G F) hb

omit [GrpObj F] in
/-- The orbit of a point lies over one point of `S`. -/
lemma hom_orbit {x y : G.left}
    (hy : y ∈ (G ◁ j ≫ μ[G]).left '' ((fst G F).left ⁻¹' {x})) : G.hom y = G.hom x := by
  obtain ⟨r, hr, rfl⟩ := hy
  have hr' : (fst G F).left r = x := hr
  rw [← hr', ← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, Over.w, Over.w]

/-- VI_A 3.2 for `G` affine over any base `S`, and `F` finite locally free: the quotient `G/F` exists. -/
theorem exists_quotient_of_isAffineHom [IsMonHom j] [Mono j] [IsFiniteLocallyFree F.hom]
    [IsAffineHom G.hom] :
    ∃ (Q : Over S) (p : G ⟶ Q), IsFiniteLocallyFree p.left ∧
      IsFppfCoequalizer (G ◁ j ≫ μ[G]) (fst G F) p := by
  refine exists_quotient j fun x ↦ ?_
  obtain ⟨_, ⟨T, hT, rfl⟩, hxT, -⟩ :=
    S.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ (G.hom x)) isOpen_univ
  refine ⟨G.hom ⁻¹ᵁ T, hT.preimage G.hom, fun y hy ↦ ?_⟩
  change G.hom y ∈ T
  rw [hom_orbit j hy]
  exact hxT

/-- VI_A 3.2 for `G` of finite type over a field, and a finite subgroup `F`: the quotient `G/F` exists. -/
theorem exists_quotient_of_field {k : Type u} [Field k] {F G : Over (Spec (.of k))} [GrpObj F] [GrpObj G]
    (j : F ⟶ G) [IsMonHom j] [Mono j] [IsFinite F.hom] [LocallyOfFiniteType G.hom]
    [QuasiCompact G.hom] :
    ∃ (Q : Over (Spec (.of k))) (p : G ⟶ Q), IsFiniteLocallyFree p.left ∧
      IsFppfCoequalizer (G ◁ j ≫ μ[G]) (fst G F) p := by
  have hF : IsFiniteLocallyFree F.hom :=
    (isFiniteLocallyFree_iff_isFinite_flat_locallyOfFinitePresentation F.hom).mpr
      ⟨‹_›, inferInstance, inferInstance⟩
  refine exists_quotient j fun x ↦ ?_
  have hq := isQuasiProjective_of_groupScheme_over_field (Grp.mk G)
  obtain ⟨M, hM, hamp⟩ := (isQuasiProjective_groupScheme_iff_exists_isAmple (Grp.mk G)).mp hq
  have hfst : IsFinite (fst G F).left := inferInstanceAs (IsFinite (pullback.fst G.hom F.hom))
  have hfin : ((fst G F).left ⁻¹' {x}).Finite := (fst G F).left.finite_preimage_singleton x
  exact Stacks.AmpleAffineAvoidance.exists_affineOpen_containing_finite_of_ample M
    ((Stacks.AmpleBridge.isAmple_iff_isAmple _ M).mpr hamp) (hfin.image _)

section Properties

variable {R X Q : Over S} {d₀ d₁ : R ⟶ X} {p : X ⟶ Q}

/-- VI_A 3.2 (iv) b): if `X` is flat over `S`, so is an fppf quotient `Q` of `X`. -/
theorem flat_of_isQuotient (h : IsFppfCoequalizer d₀ d₁ p) [Flat X.hom] : Flat Q.hom := by
  have := h.flat
  have := h.surjective
  refine Flat.of_stalkMap _ fun y ↦ ?_
  obtain ⟨x, rfl⟩ := p.left.surjective y
  have h1 : Flat (p.left ≫ Q.hom) := by
    rw [Over.w]
    infer_instance
  exact isFlatAt_of_comp p.left Q.hom x (Flat.stalkMap p.left x) (Flat.stalkMap (p.left ≫ Q.hom) x)

/-- VI_A 3.2 (iv) b): if `X` is smooth over `S`, so is an fppf quotient `Q` of `X`. -/
theorem smooth_of_isQuotient (h : IsFppfCoequalizer d₀ d₁ p) [Smooth X.hom] : Smooth Q.hom := by
  have := h.flat
  have := h.surjective
  have := h.locallyOfFinitePresentation
  have h1 : Smooth (p.left ≫ Q.hom) := by
    rw [Over.w]
    infer_instance
  exact Stacks.Smooth.smooth_of_comp_of_fppf p.left Q.hom

/-- VI_A 3.2 (iv) c): an fppf quotient `Q` of `X` is separated over `S` if the relation `(d₀, d₁)` is a
closed subscheme of `X × X`. -/
theorem isSeparated_of_isQuotient (h : IsFppfCoequalizer d₀ d₁ p)
    (hR : IsClosedImmersion (lift d₀ d₁).left) : IsSeparated Q.hom := by
  have := h.flat
  have := h.surjective
  have := h.locallyOfFinitePresentation
  -- the diagonal of `Q` becomes the relation on `X`
  have hsq : IsPullback (d₀ ≫ p) (lift d₀ d₁) (lift (𝟙 Q) (𝟙 Q)) (p ⊗ₘ p) := by
    refine IsPullback.of_isLimit' ⟨?_⟩ (PullbackCone.IsLimit.mk _
      (fun s ↦ h.isPullback.lift (s.snd ≫ fst X X) (s.snd ≫ snd X X) ?_) (fun s ↦ ?_) (fun s ↦ ?_)
      (fun s m _ h₂ ↦ ?_))
    · rw [lift_map, comp_lift, Category.comp_id, ← h.w, h.w]
    · have h1 := s.condition =≫ fst Q Q
      have h2 := s.condition =≫ snd Q Q
      rw [Category.assoc, lift_fst, Category.comp_id, Category.assoc, tensorHom_fst] at h1
      rw [Category.assoc, lift_snd, Category.comp_id, Category.assoc, tensorHom_snd] at h2
      rw [Category.assoc, Category.assoc, ← h1, ← h2]
    · have h1 := s.condition =≫ fst Q Q
      rw [Category.assoc, lift_fst, Category.comp_id, Category.assoc, tensorHom_fst] at h1
      rw [← Category.assoc, IsPullback.lift_fst, Category.assoc, h1]
    · rw [comp_lift, IsPullback.lift_fst, IsPullback.lift_snd, lift_comp_fst_snd]
    · refine h.isPullback.hom_ext ?_ ?_
      · rw [IsPullback.lift_fst, ← h₂, Category.assoc, lift_fst]
      · rw [IsPullback.lift_snd, ← h₂, Category.assoc, lift_snd]
  have hsql := hsq.map (Over.forget S)
  have hpp := h.whiskerRight X
  have hpp' := h.whiskerLeft Q
  have h1 : Flat (p ⊗ₘ p).left ∧ Surjective (p ⊗ₘ p).left ∧
      LocallyOfFinitePresentation (p ⊗ₘ p).left := by
    rw [MonoidalCategory.tensorHom_def, Over.comp_left]
    have := hpp.flat
    have := hpp.surjective
    have := hpp.locallyOfFinitePresentation
    have := hpp'.flat
    have := hpp'.surjective
    have := hpp'.locallyOfFinitePresentation
    exact ⟨inferInstance, inferInstance, inferInstance⟩
  have hdesc : MorphismProperty.DescendsAlong (@IsClosedImmersion : MorphismProperty Scheme.{u})
      (@Surjective ⊓ @Flat ⊓ @LocallyOfFinitePresentation) := by
    infer_instance
  have hdiag : IsClosedImmersion (lift (𝟙 Q) (𝟙 Q)).left :=
    MorphismProperty.of_isPullback_of_descendsAlong
      (Q := (@Surjective ⊓ @Flat ⊓ @LocallyOfFinitePresentation : MorphismProperty Scheme.{u}))
      hsql.flip ⟨⟨h1.2.1, h1.1⟩, h1.2.2⟩ hR
  exact ⟨hdiag⟩

end Properties

/-- VI_A 3.2 (iv) c): let `j : F ⟶ G` be a closed immersion of group schemes over `S`. An fppf quotient of
`G` by `F` is separated over `S`. -/
theorem isSeparated_quotient [IsMonHom j] [IsClosedImmersion j.left] {Q : Over S} {p : G ⟶ Q}
    (h : IsFppfCoequalizer (G ◁ j ≫ μ[G]) (fst G F) p) : IsSeparated Q.hom := by
  refine isSeparated_of_isQuotient h ?_
  -- `(g, f) ↦ (g f, g)` is `G × F ⟶ G × G`, followed by an automorphism
  have h1 : IsClosedImmersion (G ◁ j).left :=
    MorphismProperty.of_isPullback (isPullback_whiskerLeft_snd_left' G j).flip ‹_›
  let e : G ⊗ G ≅ G ⊗ G :=
    { hom := lift (fst G G * snd G G) (fst G G)
      inv := lift (snd G G) ((snd G G)⁻¹ * fst G G)
      hom_inv_id := by
        refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
        · rw [Category.assoc, lift_fst, lift_snd, Category.id_comp]
        · rw [Category.assoc, lift_snd, MonObj.comp_mul, GrpObj.comp_inv, lift_fst, lift_snd,
            inv_mul_cancel_left, Category.id_comp]
      inv_hom_id := by
        refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
        · rw [Category.assoc, lift_fst, MonObj.comp_mul, lift_fst, lift_snd, mul_inv_cancel_left,
            Category.id_comp]
        · rw [Category.assoc, lift_snd, lift_fst, Category.id_comp] }
  have h2 : lift (G ◁ j ≫ μ[G]) (fst G F) = G ◁ j ≫ e.hom := by
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · rw [lift_fst, Category.assoc, lift_fst, MonObj.comp_mul, whiskerLeft_fst, whiskerLeft_snd]
      have := comp_translate j (𝟙 (G ⊗ F))
      rwa [Category.id_comp, Category.id_comp, Category.id_comp] at this
    · rw [lift_snd, Category.assoc, lift_snd, whiskerLeft_fst]
  have h3 : IsIso e.hom.left := inferInstanceAs (IsIso ((Over.forget S).mapIso e).hom)
  rw [h2, Over.comp_left]
  infer_instance

/-- VI_A 3.2 (iv) d), over any base: let `j : F ⟶ G` be an invariant subgroup with an fppf quotient
`p : G ⟶ Q`. Then `Q` is a group scheme, `p` is a homomorphism, and `F` is its kernel. So
`1 ⟶ F ⟶ G ⟶ Q ⟶ 1` is exact. -/
theorem exists_grpObj_quotient [IsMonHom j] [Mono j] (hj : IsInvariant j) {Q : Over S} {p : G ⟶ Q}
    (h : IsFppfCoequalizer (G ◁ j ≫ μ[G]) (fst G F) p) :
    ∃ (_ : GrpObj Q) (_ : IsMonHom p), IsPullback j (toUnit F) p η[Q] := by
  let _ := quotientGrpObj h hj
  have hp : IsMonHom p := isMonHom_quotient h hj
  exact ⟨inferInstance, hp, isPullback_kernel_quotient h⟩

/-- VI_A 3.2 for a finite invariant subgroup `F` of a group scheme `G` of finite type over a field: there
is an exact sequence `1 ⟶ F ⟶ G ⟶ Q ⟶ 1` of group schemes, with `G ⟶ Q` finite locally free and `Q`
separated. -/
theorem exists_quotientGroup_of_field {k : Type u} [Field k] {F G : Over (Spec (.of k))} [GrpObj F]
    [GrpObj G] (j : F ⟶ G) [IsMonHom j] [Mono j] [IsFinite F.hom] [LocallyOfFiniteType G.hom]
    [QuasiCompact G.hom] (hj : IsInvariant j) :
    ∃ (Q : Over (Spec (.of k))) (_ : GrpObj Q) (p : G ⟶ Q) (_ : IsMonHom p),
      IsFiniteLocallyFree p.left ∧ IsFppfCoequalizer (G ◁ j ≫ μ[G]) (fst G F) p ∧
        IsPullback j (toUnit F) p η[Q] ∧ IsSeparated Q.hom := by
  obtain ⟨Q, p, hp, h⟩ := exists_quotient_of_field j
  obtain ⟨hQ, hpm, hker⟩ := exists_grpObj_quotient j hj h
  have hjc : IsClosedImmersion j.left := by
    have hsep : G.left.IsSeparated := isSeparated_of_groupScheme_over_field (Grp.mk G)
    have hG : IsSeparated G.hom := by
      have h1 : IsSeparated (G.hom ≫ terminal.from (Spec (.of k))) := by
        rw [Subsingleton.elim (G.hom ≫ terminal.from (Spec (.of k))) (terminal.from G.left)]
        exact (Scheme.isSeparated_iff _).mp hsep
      exact IsSeparated.of_comp G.hom (terminal.from (Spec (.of k)))
    have hfin : IsFinite (j.left ≫ G.hom) := by
      rw [Over.w]
      infer_instance
    have hjf : IsFinite j.left := IsFinite.of_comp j.left G.hom
    exact (IsClosedImmersion.iff_isFinite_and_mono _).mpr ⟨hjf, inferInstance⟩
  exact ⟨Q, hQ, p, hpm, hp, h, hker, isSeparated_quotient j h⟩

end SGA.SGA3.ExposeVIA
