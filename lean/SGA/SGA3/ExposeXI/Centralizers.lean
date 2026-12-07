/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA3.ExposeIX.RigiditySeparated
import SGA.SGA3.ExposeVIII.ClosedSubgroups
import SGA.SGA3.ExposeXI.HomLifting
import StacksFrontier.AlgebraicGeometry.Limits.LimitPreservingFunctorOfPoints
import StacksFrontier.AlgebraicGeometry.Morphisms.Smooth.EtaleLocalSection

/-!
# SGA 3, Exposé XI, 5.2–5.4: transporters and centralizers

Let `G` be a smooth and separated group scheme over `S`, and `H` a group of multiplicative type (SGA: `G` is smooth and affine, `H` is of finite
type). SGA deduces 5.2 and 5.3 from 4.2 (`Hom(H, G)` is a scheme). Here they are proved without 4.2: the transporter is closed by VIII 6.5 b), it
is locally of finite presentation because it commutes with limits, and it is formally smooth by 2.4.

* `locallyOfFinitePresentation_of_equalizer`: the closed subscheme of VIII 6.5 b) is locally of finite presentation.
* `exists_transporter`: 5.2. The transporter `Transp(u₁, u₂)` is a closed subscheme of `G`, smooth over `S`.
* `exists_centralizer`: 5.3, first part. The centralizer of `u : H ⟶ G` is a closed subgroup scheme of `G`, smooth over `S`.
* `conjugate_tfae`: 5.4, without (iii). Two homomorphisms are conjugate locally for the étale topology iff they are conjugate locally for the
  topology fpqc, iff they are conjugate over an algebraically closed field over each point of `S`.

Missing: the representability of `G / Centr(u)` by an open subscheme of `Hom(H, G)` (5.3, second part), which needs 4.2.
-/

set_option backward.isDefEq.respectTransparency.types false

universe u

open CategoryTheory Limits Opposite AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
open MonObj SGA.SGA3.ExposeVIII SGA.SGA3.ExposeIX SGA.SGA3.ExposeX GroupScheme

namespace SGA.SGA3.ExposeXI

variable {S : Scheme.{u}}

section FinitePresentation

variable {X Y Z X' : Over S}

/-- Let `Y` be affine over `S` and `Z` locally of finite presentation. Two maps `T_i × Y ⟶ Z` that agree on `T × Y`, for a cofiltered limit `T` of
affine schemes `T_i`, agree on `T_j × Y` for some `j`. -/
lemma exists_whiskerRight_eq [IsAffineHom Y.hom] [LocallyOfFinitePresentation Z.hom] {I : Type u} [Category.{u} I] [IsCofiltered I]
    (D : I ⥤ Over S) (c : Cone D) (hc : IsLimit c) (hD : ∀ i, IsAffine (D.obj i).left) (i : I) (a b : D.obj i ⊗ Y ⟶ Z)
    (hab : c.π.app i ▷ Y ≫ a = c.π.app i ▷ Y ≫ b) : ∃ (j : I) (f : j ⟶ i), D.map f ▷ Y ≫ a = D.map f ▷ Y ≫ b := by
  let P : Over S ⥤ Over Y.left := Over.pullback Y.hom
  let Z' : Over Y.left := P.obj Z
  have hZ' : LocallyOfFinitePresentation Z'.hom := inferInstanceAs (LocallyOfFinitePresentation (pullback.snd Z.hom Y.hom))
  have hlim : IsLimit (P.mapCone c) := isLimitOfPreserves P hc
  have hD' (i : I) : IsAffine ((D ⋙ P).obj i).left := by
    have := hD i
    have : IsAffineHom (pullback.fst (D.obj i).hom Y.hom) := inferInstance
    exact isAffine_of_isAffineHom (pullback.fst (D.obj i).hom Y.hom)
  obtain ⟨hcol⟩ := (Scheme.isLimitPreserving_yoneda_of_locallyOfFinitePresentation Z' I (D ⋙ P) hD').preserves hlim.op
  -- maps `T × Y ⟶ Z` over `S` are maps `T_Y ⟶ Z_Y` over `Y`
  let e (T : Over S) : (Over.map Y.hom).obj (P.obj T) ≅ T ⊗ Y := Over.isoMk (Iso.refl _) (by
    change 𝟙 _ ≫ _ = pullback.snd T.hom Y.hom ≫ Y.hom
    rw [Category.id_comp, ← pullback.condition]
    rfl)
  have he {T T' : Over S} (f : T' ⟶ T) : (Over.map Y.hom).map (P.map f) ≫ (e T).hom = (e T').hom ≫ (f ▷ Y) := by
    refine Over.OverMorphism.ext ?_
    change (P.map f).left ≫ 𝟙 _ = 𝟙 _ ≫ (f ▷ Y).left
    rw [Category.comp_id, Category.id_comp]
    refine pullback.hom_ext ?_ ?_
    · refine (pullback.lift_fst _ _ _).trans ?_
      exact (congrArg CommaMorphism.left (whiskerRight_fst f Y)).symm
    · refine (pullback.lift_snd _ _ _).trans ?_
      exact (congrArg CommaMorphism.left (whiskerRight_snd f Y)).symm
  let Φ (T : Over S) : (T ⊗ Y ⟶ Z) ≃ (P.obj T ⟶ Z') := ((e T).homFromEquiv (Z := Z)).symm.trans
    ((Over.mapPullbackAdj Y.hom).homEquiv (P.obj T) Z)
  have hΦ {T T' : Over S} (f : T' ⟶ T) (x : T ⊗ Y ⟶ Z) : Φ T' (f ▷ Y ≫ x) = P.map f ≫ Φ T x := by
    change (Over.mapPullbackAdj Y.hom).homEquiv _ _ ((e T').hom ≫ f ▷ Y ≫ x) = P.map f ≫ (Over.mapPullbackAdj Y.hom).homEquiv _ _ ((e T).hom ≫ x)
    rw [← Adjunction.homEquiv_naturality_left, ← Category.assoc, ← Category.assoc, he]
  have hab' : P.map (c.π.app i) ≫ Φ _ a = P.map (c.π.app i) ≫ Φ _ b := by
    rw [← hΦ, ← hΦ, hab]
  obtain ⟨j, f, g, hfg⟩ := (Types.FilteredColimit.isColimit_eq_iff _ hcol (i := op i) (j := op i) (xi := Φ _ a) (xj := Φ _ b)).mp hab'
  -- the two maps `f`, `g` are equalized
  obtain ⟨k, h, hh⟩ : ∃ (k : I) (h : k ⟶ j.unop), h ≫ f.unop = h ≫ g.unop := ⟨_, IsCofiltered.eqHom f.unop g.unop, IsCofiltered.eq_condition _ _⟩
  refine ⟨k, h ≫ f.unop, (Φ _).injective ?_⟩
  have hfg' : P.map (D.map f.unop) ≫ Φ _ a = P.map (D.map g.unop) ≫ Φ _ b := hfg
  have e1 : P.map (D.map (h ≫ f.unop)) = P.map (D.map h) ≫ P.map (D.map f.unop) := by rw [D.map_comp, P.map_comp]
  have e2 : P.map (D.map (h ≫ f.unop)) = P.map (D.map h) ≫ P.map (D.map g.unop) := by rw [hh, D.map_comp, P.map_comp]
  rw [hΦ, hΦ]
  refine (congrArg (· ≫ Φ _ a) e1).trans (Eq.trans ?_ (congrArg (· ≫ Φ _ b) e2).symm)
  exact (Category.assoc _ _ _).trans ((congrArg (P.map (D.map h) ≫ ·) hfg').trans (Category.assoc _ _ _).symm)

/-- The closed subscheme of VIII 6.5 b): the points `x` of `X` with `r₁(x, y) = r₂(x, y)` for all `y` are the points of a scheme which is locally
of finite presentation, if `X` and `Z` are locally of finite presentation and `Y` is affine over `S`. -/
theorem locallyOfFinitePresentation_of_equalizer [IsAffineHom Y.hom] [LocallyOfFinitePresentation Z.hom] [LocallyOfFinitePresentation X.hom]
    (r₁ r₂ : X ⊗ Y ⟶ Z) (t : X' ⟶ X) [Mono t] (H : ∀ ⦃W : Over S⦄ (x : W ⟶ X), x ▷ Y ≫ r₁ = x ▷ Y ≫ r₂ ↔ ∃ x' : W ⟶ X', x' ≫ t = x) :
    LocallyOfFinitePresentation X'.hom := by
  refine locallyOfFinitePresentation_of_affineLimit_surjective X'.hom fun I _ _ D c hc hD (g : c.pt ⟶ X') ↦ ?_
  obtain ⟨i, x, hx⟩ := Scheme.exists_comp_eq_of_isLimitPreserving
    (Scheme.isLimitPreserving_yoneda_of_locallyOfFinitePresentation X) D c hc hD (g ≫ t)
  have h1 : c.π.app i ▷ Y ≫ (x ▷ Y ≫ r₁) = c.π.app i ▷ Y ≫ (x ▷ Y ≫ r₂) := by
    rw [← Category.assoc, ← Category.assoc, ← comp_whiskerRight, hx]
    exact (H (g ≫ t)).mpr ⟨g, rfl⟩
  obtain ⟨j, f, hf⟩ := exists_whiskerRight_eq D c hc hD i _ _ h1
  rw [← Category.assoc, ← Category.assoc, ← comp_whiskerRight] at hf
  obtain ⟨y, hy⟩ := (H (D.map f ≫ x)).mp hf
  refine ⟨j, y, ?_⟩
  change c.π.app j ≫ y = g
  rw [← cancel_mono t, Category.assoc, hy, ← Category.assoc, c.w, hx]

end FinitePresentation

section Transporter

variable {H G : Grp (Over S)}

/-- The map `(g, h) ↦ g u(h) g⁻¹`. -/
noncomputable def conjMap (u : H ⟶ G) : G.X ⊗ H.X ⟶ G.X :=
  fst G.X H.X * (snd G.X H.X ≫ u.hom.hom) * (fst G.X H.X)⁻¹

lemma whiskerRight_conjMap (u : H ⟶ G) {W : Over S} (x : W ⟶ G.X) :
    x ▷ H.X ≫ conjMap u = (fst W H.X ≫ x) * (snd W H.X ≫ u.hom.hom) * (fst W H.X ≫ x)⁻¹ := by
  rw [conjMap, MonObj.comp_mul, MonObj.comp_mul, GrpObj.comp_inv, whiskerRight_fst, whiskerRight_snd_assoc]

/-- The points of the transporter, as an equalizer. -/
lemma mem_transporter_iff_whiskerRight (u₁ u₂ : H ⟶ G) {W : Over S} (x : W ⟶ G.X) :
    x ∈ (transporter u₁ u₂).obj (op W) ↔ x ▷ H.X ≫ conjMap u₁ = x ▷ H.X ≫ snd G.X H.X ≫ u₂.hom.hom := by
  rw [mem_transporter_iff, whiskerRight_conjMap, whiskerRight_snd_assoc]
  refine ⟨fun h ↦ h (fst W H.X) (snd W H.X), fun h Z f y ↦ ?_⟩
  have h1 := congrArg (lift f y ≫ ·) h
  simpa only [MonObj.comp_mul, GrpObj.comp_inv, lift_fst_assoc, lift_snd_assoc] using h1

/-- XI 5.2: let `H` be of multiplicative type, `G` smooth and separated over `S` (SGA: `H` is of finite type, `G` is affine). The transporter
`Transp(u₁, u₂)` of two homomorphisms `u₁, u₂ : H ⟶ G` is represented by a closed subscheme of `G`, smooth over `S`. -/
theorem exists_transporter (hH : IsMultiplicativeType H) [Smooth G.X.hom] [IsSeparated G.X.hom] (u₁ u₂ : H ⟶ G) :
    ∃ (X : Over S) (t : X ⟶ G.X), IsClosedImmersion t.left ∧ Smooth X.hom ∧
      ∀ ⦃W : Over S⦄ (g : W ⟶ G.X), g ∈ (transporter u₁ u₂).obj (op W) ↔ ∃ x : W ⟶ X, x ≫ t = g := by
  have := hH.isAffineHom
  obtain ⟨X, t, ht, h⟩ := exists_closed_equalizer (X := G.X) hH.isEssentiallyFree.isEssentiallyProjective (Z := G.X)
    (conjMap u₁) (snd _ _ ≫ u₂.hom.hom)
  have h' ⦃W : Over S⦄ (g : W ⟶ G.X) : g ∈ (transporter u₁ u₂).obj (op W) ↔ ∃ x : W ⟶ X, x ≫ t = g :=
    (mem_transporter_iff_whiskerRight u₁ u₂ g).trans (h g)
  have hm : Mono t := (Over.forget S).mono_of_mono_map (inferInstanceAs (Mono t.left))
  have hfp : LocallyOfFinitePresentation X.hom := locallyOfFinitePresentation_of_equalizer _ _ t h
  refine ⟨X, t, ht, (smooth_iff_isFormallySmooth X.hom).mpr ?_, h'⟩
  intro A _ J hJ s (x₀ : nilOver s J ⟶ X)
  obtain ⟨⟨g, hg⟩, hg₀⟩ := isFormallySmooth_transporter hH u₁ u₂ J hJ s ⟨x₀ ≫ t, (h' _).mpr ⟨x₀, rfl⟩⟩
  obtain ⟨x, hx⟩ := (h' g).mp hg
  refine ⟨x, ?_⟩
  change nilIncl s J ≫ x = x₀
  rw [← cancel_mono t, Category.assoc, hx]
  exact congrArg Subtype.val hg₀

/-- XI 5.3, first part: let `H` be of multiplicative type, `G` smooth and separated over `S` (SGA: `H` is of finite type, `G` is affine). The
centralizer of a homomorphism `u : H ⟶ G` is represented by a closed subgroup scheme of `G`, smooth over `S`. -/
theorem exists_centralizer (hH : IsMultiplicativeType H) [Smooth G.X.hom] [IsSeparated G.X.hom] (u : H ⟶ G) :
    ∃ (C : Over S) (c : C ⟶ G.X) (_ : GrpObj C) (_ : IsMonHom c), IsClosedImmersion c.left ∧ Smooth C.hom ∧
      rangeFunctor c = (rangeFunctor u.hom.hom).centralizer := by
  obtain ⟨C, c, hc, hs, h⟩ := exists_transporter hH u u
  obtain ⟨grp, hmon, e⟩ := exists_closedSubgroup_of_mem_iff (rangeFunctor u.hom.hom).centralizer c fun T g ↦ by
    refine Iff.trans ?_ (h g)
    refine (SubgroupFunctor.mem_centralizer_obj (rangeFunctor u.hom.hom) (U := op T) g).trans ?_
    refine Iff.trans ?_ (mem_transporter_iff u u g).symm
    constructor
    · intro hg Z f x
      exact mul_inv_eq_iff_eq_mul.mpr (hg f.op _ ⟨x, rfl⟩)
    · rintro hg Z f _ ⟨x, rfl⟩
      exact mul_inv_eq_iff_eq_mul.mp (hg f.unop x)
  exact ⟨C, c, grp, hmon, hc, hs, e⟩

/-- XI 5.4 (iii): the points of the transporter `Transp(u₁, u₂)` form a principal homogeneous set under the points of the centralizer of `u₁`,
if there are any. -/
lemma mem_transporter_iff_of_mem {u₁ u₂ : H ⟶ G} {T : Over S} {g : T ⟶ G.X} (hg : g ∈ (transporter u₁ u₂).obj (op T)) (g' : T ⟶ G.X) :
    g' ∈ (transporter u₁ u₂).obj (op T) ↔ g⁻¹ * g' ∈ (centralizerFunctor u₁).obj (op T) := by
  have h : conjSections g (constSections u₁ T) = constSections u₂ T := hg
  change conjSections g' (constSections u₁ T) = constSections u₂ T ↔ conjSections (g⁻¹ * g') (constSections u₁ T) = constSections u₁ T
  rw [conjSections_mul, ← h]
  constructor
  · intro h'
    rw [h', ← conjSections_mul, inv_mul_cancel, conjSections_one]
  · intro h'
    conv_rhs => rw [← h']
    rw [← conjSections_mul, mul_inv_cancel, conjSections_one]

/-- The homomorphisms `u₁` and `u₂` are conjugate over the `S`-scheme `T`. -/
def ConjugateOver (u₁ u₂ : H ⟶ G) (T : Over S) : Prop := ∃ g : T ⟶ G.X, g ∈ (transporter u₁ u₂).obj (op T)

lemma ConjugateOver.of_hom {u₁ u₂ : H ⟶ G} {T T' : Over S} (h : ConjugateOver u₁ u₂ T) (f : T' ⟶ T) : ConjugateOver u₁ u₂ T' := by
  obtain ⟨g, hg⟩ := h
  exact ⟨f ≫ g, (transporter u₁ u₂).map f.op hg⟩

/-- XI 5.4: let `u₁, u₂ : H ⟶ G` be two homomorphisms whose transporter is represented by a smooth scheme `X` over `S`. (By 5.2 this is so if `H`
is of multiplicative type and `G` is smooth and separated. SGA: `H` is of finite type, `G` is smooth and affine.) The following conditions are
equivalent:
(i) `u₁` and `u₂` are conjugate locally for the étale topology: every point `s` of `S` is in the image of an étale morphism `U ⟶ S` such that they
are conjugate over `U`;
(i bis) every point `s` of `S` is in the image of a morphism `T ⟶ S` such that they are conjugate over `T` (SGA: they are conjugate locally for the
topology fpqc; this is between (i) and our condition);
(ii) for every `s`, they are conjugate over an algebraic closure of the residue field of `s`;
(ii bis) the structure morphism of `Transp(u₁, u₂)` is surjective.
(For (iii), see `mem_transporter_iff_of_mem`.) -/
theorem conjugate_tfae (u₁ u₂ : H ⟶ G) {X : Over S} (t : X ⟶ G.X)
    (ht : ∀ ⦃W : Over S⦄ (g : W ⟶ G.X), g ∈ (transporter u₁ u₂).obj (op W) ↔ ∃ x : W ⟶ X, x ≫ t = g) [Smooth X.hom] :
    List.TFAE [∀ s : S, ∃ (U : Scheme.{u}) (f : U ⟶ S), Etale f ∧ s ∈ Set.range f ∧ ConjugateOver u₁ u₂ (Over.mk f),
      ∀ s : S, ∃ (T : Scheme.{u}) (f : T ⟶ S), s ∈ Set.range f ∧ ConjugateOver u₁ u₂ (Over.mk f),
      ∀ s : S, ConjugateOver u₁ u₂ (Over.mk (Spec.map (CommRingCat.ofHom
        (algebraMap (S.residueField s) (AlgebraicClosure (S.residueField s)))) ≫ S.fromSpecResidueField s)),
      Surjective X.hom] := by
  tfae_have 1 → 2 := fun h s ↦ by
    obtain ⟨U, f, -, hs, hU⟩ := h s
    exact ⟨U, f, hs, hU⟩
  tfae_have 2 → 4 := fun h ↦ ⟨fun s ↦ by
    obtain ⟨T, f, ⟨y, rfl⟩, g, hg⟩ := h s
    obtain ⟨x, -⟩ := (ht g).mp hg
    refine ⟨x.left y, ?_⟩
    rw [← Scheme.Hom.comp_apply, Over.w x]
    rfl⟩
  tfae_have 4 → 1 := fun h s ↦ by
    obtain ⟨W, g, hg⟩ := exists_etaleNeighborhood_lift_of_smooth X.hom s (h.surj s)
    have := W.etale_toBase
    exact ⟨W.scheme, W.toBase, this, ⟨W.point, W.map_point⟩, (Over.homMk g hg : Over.mk W.toBase ⟶ X) ≫ t, (ht _).mpr ⟨_, rfl⟩⟩
  tfae_have 3 → 2 := fun h s ↦ by
    refine ⟨_, _, ?_, h s⟩
    refine ⟨IsLocalRing.closedPoint _, ?_⟩
    rw [Scheme.Hom.comp_apply]
    exact S.fromSpecResidueField_apply s _
  tfae_have 1 → 3 := fun h s ↦ by
    obtain ⟨U, f, hf, ⟨y, rfl⟩, hU⟩ := h s
    let := (f.residueFieldMap y).hom.toAlgebra
    have hsep : Algebra.IsSeparable (S.residueField (f y)) (U.residueField y) := inferInstance
    have halg : Algebra.IsAlgebraic (S.residueField (f y)) (U.residueField y) := inferInstance
    let ψ : U.residueField y →ₐ[S.residueField (f y)] AlgebraicClosure (S.residueField (f y)) := IsAlgClosed.lift
    refine hU.of_hom (Over.homMk (Spec.map (CommRingCat.ofHom ψ.toRingHom) ≫ U.fromSpecResidueField y) ?_)
    change (Spec.map _ ≫ _) ≫ f = Spec.map _ ≫ _
    rw [Category.assoc, ← f.SpecMap_residueFieldMap_fromSpecResidueField y, ← Category.assoc, ← Spec.map_comp]
    congr 2
    ext x
    exact ψ.commutes x
  tfae_finish

end Transporter

end SGA.SGA3.ExposeXI
