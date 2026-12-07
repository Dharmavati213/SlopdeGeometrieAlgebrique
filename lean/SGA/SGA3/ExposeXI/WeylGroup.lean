/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA3.ExposeXI.HomSchemeCorollaries
import SGA.SGA3.ExposeXI.SubgroupNormalizer

/-!
# SGA 3, Exposé XI, 5.9: the quotient of the normalizer by the centralizer

Let `G` be a smooth affine group over `S`, and `H` a subgroup of multiplicative type of `G`.

* `exists_isClopen_centralizer`: 5.9, first part. The centralizer of `H` is open and closed in the normalizer of `H`.
* `exists_weylScheme`: 5.9, second part. The quotient of the normalizer by the centralizer is a scheme, étale, separated and quasi-compact over `S`.
  It is a locally closed subscheme of the scheme of homomorphisms `H ⟶ G`: the homomorphisms with image `H` that are conjugate to the inclusion.
-/

set_option backward.isDefEq.respectTransparency.types false

universe u

open CategoryTheory Limits Opposite AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory IsLocalRing
open MonObj SGA.SGA3.ExposeVIII SGA.SGA3.ExposeIX SGA.SGA3.ExposeX GroupScheme

namespace SGA.SGA3.ExposeXI

variable {S : Scheme.{u}} {H G : Grp (Over S)} (hH : IsMultiplicativeType H) [LocallyOfFiniteType H.X.hom] (h : H ⟶ G) [Mono h.hom.hom]
  [Smooth G.X.hom] [IsAffineHom G.X.hom]

/-- The subgroup `H` of `G`, as a subgroup functor over the base. -/
noncomputable abbrev subgroupOf (h : H ⟶ G) : SubgroupSections G (𝟙_ (Over S)) := imageSections (constSections h (𝟙_ (Over S)))

omit [LocallyOfFiniteType H.X.hom] [Smooth G.X.hom] [IsAffineHom G.X.hom] in
lemma isMonoSections_constSections (T : Over S) : IsMonoSections (constSections h T) := fun _ _ _ _ hxy ↦ (cancel_mono h.hom.hom).mp hxy

omit [Mono h.hom.hom] [LocallyOfFiniteType H.X.hom] [Smooth G.X.hom] [IsAffineHom G.X.hom] in
lemma res_subgroupOf (T : Over S) : (subgroupOf h).res (toUnit T) = imageSections (constSections h T) := rfl

include hH in
omit [Smooth G.X.hom] [IsAffineHom G.X.hom] in
lemma isMultSubgroup_subgroupOf : IsMultSubgroup (subgroupOf h) := isMultSubgroup_imageSections hH (isMonoSections_constSections h _)

omit [Mono h.hom.hom] [LocallyOfFiniteType H.X.hom] [Smooth G.X.hom] [IsAffineHom G.X.hom] in
/-- A point of the centralizer normalizes the subgroup. -/
lemma isInSubgroupTransporter_of_mem_centralizer {T : Over S} {g : T ⟶ G.X} (hg : g ∈ (centralizerFunctor h).obj (op T)) :
    IsInSubgroupTransporter (subgroupOf h) (subgroupOf h) g := by
  have hg' : conjSections g (constSections h T) = constSections h T := hg
  change conjSubgroup g (imageSections (constSections h T)) = imageSections (constSections h T)
  rw [conjSubgroup_imageSections, hg']

include hH in
omit [Smooth G.X.hom] [IsAffineHom G.X.hom] in
/-- XI 5.9, first part: the centralizer of a subgroup `H` of multiplicative type is open and closed in its normalizer `N`: there is an open and closed
subset `Z` of `N` such that a point of `N` commutes with `H` if and only if it lies in `Z`. -/
theorem exists_isClopen_centralizer {N : Over S} (c : N ⟶ G.X) (hN : IsInSubgroupTransporter (subgroupOf h) (subgroupOf h) c) :
    ∃ Z : Set N.left, IsClopen Z ∧ ∀ ⦃T : Over S⦄ (g : T ⟶ N), g ≫ c ∈ (centralizerFunctor h).obj (op T) ↔ Set.range g.left ⊆ Z := by
  -- the action of `N` on `H`
  have hN' : imageSections (conjSections c (constSections h N)) = imageSections (constSections h N) := by
    rw [← conjSubgroup_imageSections]
    exact hN
  obtain ⟨θ, hθ⟩ := exists_factor_sections (isMonoSections_constSections h N) (conjSections c (constSections h N)) fun X f y ↦ by
    rw [← hN']
    exact ⟨y, rfl⟩
  have hθres {T : Over S} (g : T ⟶ N) : compSections (constSections h T) (θ.res g) = conjSections (g ≫ c) (constSections h T) := by
    have h1 : (compSections (constSections h N) θ).res g = (conjSections c (constSections h N)).res g := by rw [hθ]
    rwa [res_conjSections] at h1
  have hmem {T : Over S} (g : T ⟶ N) : g ≫ c ∈ (centralizerFunctor h).obj (op T) ↔ θ.res g = (constSections (𝟙 H) N).res g := by
    change conjSections (g ≫ c) (constSections h T) = constSections h T ↔ _
    rw [← hθres]
    have h1 : compSections (constSections h T) (constSections (𝟙 H) T) = constSections h T := HomSections.ext_app fun X f x ↦ by
      change (x ≫ 𝟙 H.X) ≫ h.hom.hom = x ≫ h.hom.hom
      rw [Category.comp_id]
    conv_lhs => rw [← h1]
    exact ⟨fun e ↦ compSections_injective (isMonoSections_constSections h T) e, fun e ↦ by rw [e]; rfl⟩
  -- the locus where the action is trivial
  have hm := hH.baseChange N.hom
  have i1 : LocallyOfFiniteType ((GroupScheme.baseChange N.hom).obj H).X.hom := inferInstanceAs (LocallyOfFiniteType (pullback.snd H.X.hom N.hom))
  have i2 := hm.locallyOfFinitePresentation
  have i3 := hm.isAffineHom
  have i4 := hm.isCommMonObj
  have hc (s : N.left) (_ : AgreeOver (homOfSectionsOver θ) (homOfSectionsOver (constSections (𝟙 H) N)) (fibreOver s)) :
      CentralOver (homOfSectionsOver θ) (fibreOver s) := fun Z _ x g ↦ mul_comm _ _
  refine ⟨_, isClopen_agree_of_finitePresentation (u := homOfSectionsOver θ) (v := homOfSectionsOver (constSections (𝟙 H) N)) hm hc, fun T g ↦ ?_⟩
  rw [hmem]
  let P : Over N.left := Over.mk g.left
  let i : (Over.map N.hom).obj P ≅ T := Over.isoMk (Iso.refl _) ((Category.id_comp _).trans (Over.w g).symm)
  have hi : i.hom ≫ g = mapHom P := Over.OverMorphism.ext (Category.id_comp _)
  have hP : θ.res g = (constSections (𝟙 H) N).res g ↔ AgreeOver (homOfSectionsOver θ) (homOfSectionsOver (constSections (𝟙 H) N)) P := by
    rw [agreeOver_homOfSectionsOver, ← hi, res_comp, res_comp]
    refine ⟨fun e ↦ by rw [e], fun e ↦ ?_⟩
    have h1 := congrArg (HomSections.res i.inv) e
    have h2 (χ : HomSections H H T) : (χ.res i.hom).res i.inv = χ := by rw [← res_comp, Iso.inv_hom_id, res_id]
    rwa [h2, h2] at h1
  rw [hP]
  constructor
  · rintro e _ ⟨t, rfl⟩
    have h1 : AgreeOver (homOfSectionsOver θ) (homOfSectionsOver (constSections (𝟙 H) N)) (Over.mk (P.left.fromSpecResidueField t ≫ P.hom)) :=
      e.of_hom (Over.homMk (P.left.fromSpecResidueField t) rfl)
    exact (agreeOver_fibre_iff P t).mp h1
  · intro e
    exact agreeOver_of_forall_of_finitePresentation hm hc P fun t ↦ e ⟨t, rfl⟩

include hH in
/-- XI 5.9, second part: let `H` be a subgroup of multiplicative type of a smooth affine group `G`, and `N` its normalizer. There is a scheme `W`,
étale, separated and quasi-compact over `S` (so quasi-finite), with a smooth surjective map `N ⟶ W`, such that two points of `N` have the same image
if and only if they differ by a point of the centralizer. So `W` is the quotient of the normalizer by the centralizer. (SGA also says that `W` is an
open subgroup of the group of automorphisms of `H`.) -/
theorem exists_weylScheme : ∃ (N : Over S) (c : N ⟶ G.X) (_ : GrpObj N) (_ : IsMonHom c) (W : Over S) (ρ : N ⟶ W), IsClosedImmersion c.left ∧
    Smooth N.hom ∧ rangeFunctor c = subgroupNormalizer (subgroupOf h) ∧ Etale W.hom ∧ IsSeparated W.hom ∧ QuasiCompact W.hom ∧ Smooth ρ.left ∧
      Surjective ρ.left ∧ ∀ ⦃T : Over S⦄ (g g' : T ⟶ N), g ≫ ρ = g' ≫ ρ ↔ (g⁻¹ * g') ≫ c ∈ (centralizerFunctor h).obj (op T) := by
  have hK := isMultSubgroup_subgroupOf hH h
  obtain ⟨N, c, grp, hmon, hc, hNs, hrange⟩ := exists_subgroupNormalizer hK
  have hmem ⦃T : Over S⦄ (g : T ⟶ G.X) : IsInSubgroupTransporter (subgroupOf h) (subgroupOf h) g ↔ ∃ l : T ⟶ N, l ≫ c = g := by
    have h1 : g ∈ (rangeFunctor c).obj (op T) ↔ g ∈ (subgroupNormalizer (subgroupOf h)).obj (op T) := by rw [hrange]
    exact h1.symm
  -- the scheme of homomorphisms, and the open part of the conjugates of the inclusion
  obtain ⟨Y, y, hy, U, π, hYs, hYsep, hπ, hπs, hπsurj, hπeq⟩ := exists_centralizer_quotient_of_isMultiplicativeType hH h
  let U' : Over S := Over.mk (U.ι ≫ Y.hom)
  have hUs : Smooth U'.hom := inferInstanceAs (Smooth (U.ι ≫ Y.hom))
  have hUsep : IsSeparated U'.hom := inferInstanceAs (IsSeparated (U.ι ≫ Y.hom))
  let z : HomSections H G U' := y.res (openIncl U)
  have hzπ {T : Over S} (g : T ⟶ G.X) : z.res (g ≫ π) = conjSections g (constSections h T) := by
    have h1 : z.res π = conjSections (𝟙 G.X) (constSections h G.X) := by
      rw [← hπ, res_comp]
    rw [res_comp, h1, res_conjSections, Category.comp_id]
    rfl
  have hzinj {T : Over S} {f f' : T ⟶ U'} (e : z.res f = z.res f') : f = f' := by
    have hm : Mono (openIncl U) := (Over.forget S).mono_of_mono_map (inferInstanceAs (Mono U.ι))
    rw [← cancel_mono (openIncl U)]
    refine (hy _ _).unique (y₁ := f ≫ openIncl U) (y₂ := f' ≫ openIncl U) rfl ?_
    rw [res_comp, res_comp]
    exact e.symm
  -- the universal homomorphism over `U` is a monomorphism, since it is so over the covering `G ⟶ U`
  have hπfl : Flat π.left := inferInstance
  have hzmono : IsMonoSections z := fun X f a b hab ↦ by
    let V : Over S := Over.mk (pullback.fst f.left π.left ≫ X.hom)
    let p : V ⟶ X := Over.homMk (pullback.fst f.left π.left) rfl
    let g : V ⟶ G.X := Over.homMk (pullback.snd f.left π.left) (by
      change pullback.snd f.left π.left ≫ G.X.hom = pullback.fst f.left π.left ≫ X.hom
      rw [← Over.w π, ← Over.w f, pullback.condition_assoc])
    have hpg : p ≫ f = g ≫ π := Over.OverMorphism.ext pullback.condition
    refine hom_eq_of_flat fun x ↦ ?_
    obtain ⟨v, hv⟩ := (pullback.fst f.left π.left).surjective x
    refine ⟨V, p, v, hv, inferInstanceAs (Flat (pullback.fst f.left π.left)),
      inferInstanceAs (LocallyOfFinitePresentation (pullback.fst f.left π.left)), ?_⟩
    have h1 : z.app (p ≫ f) (p ≫ a) = z.app (p ≫ f) (p ≫ b) := by rw [z.app_comp, z.app_comp, hab]
    have h2 : IsMonoSections (z.res (p ≫ f)) := by
      rw [hpg, hzπ]
      exact (isMonoSections_constSections h V).conj g
    refine h2 (𝟙 V) ?_
    rw [HomSections.res_app, HomSections.res_app, Category.id_comp]
    exact h1
  -- the closed part where the image is `H`
  have hzm : IsMultSubgroup (imageSections z) := isMultSubgroup_imageSections hH hzmono
  obtain ⟨Y', y', hY's, hY'sep, hy'⟩ := exists_subgroupScheme G
  obtain ⟨a, ha, -⟩ := existsUnique_toSubgroupScheme y' hy' hzm
  obtain ⟨s, hs, -⟩ := existsUnique_toSubgroupScheme y' hy' hK
  have ha : y'.1.res a = imageSections z := ha
  have hs : y'.1.res s = subgroupOf h := hs
  have hsc : IsClosedImmersion s.left := by
    have : IsClosedImmersion (s.left ≫ Y'.hom) := by
      rw [Over.w]
      exact inferInstanceAs (IsClosedImmersion (𝟙 S))
    exact IsClosedImmersion.of_comp s.left Y'.hom
  have hsfp : LocallyOfFinitePresentation s.left := by
    have : LocallyOfFinitePresentation (s.left ≫ Y'.hom) := by
      rw [Over.w]
      exact inferInstanceAs (LocallyOfFinitePresentation (𝟙 S))
    exact LocallyOfFinitePresentation.of_comp s.left Y'.hom
  let W : Over S := Over.mk (pullback.fst a.left s.left ≫ U'.hom)
  let j : W ⟶ U' := Over.homMk (pullback.fst a.left s.left) rfl
  let d : W ⟶ 𝟙_ (Over S) := Over.homMk (pullback.snd a.left s.left) (by
    change pullback.snd a.left s.left ≫ (𝟙_ (Over S)).hom = pullback.fst a.left s.left ≫ U'.hom
    rw [← Over.w s, ← Over.w a, pullback.condition_assoc])
  have hjd : j ≫ a = d ≫ s := Over.OverMorphism.ext pullback.condition
  have hjc : IsClosedImmersion j.left := inferInstanceAs (IsClosedImmersion (pullback.fst a.left s.left))
  have hjm : Mono j := (Over.forget S).mono_of_mono_map (inferInstanceAs (Mono j.left))
  have hW ⦃T : Over S⦄ (f : T ⟶ U') : (∃ l : T ⟶ W, l ≫ j = f) ↔ imageSections (z.res f) = imageSections (constSections h T) := by
    have h1 : imageSections (z.res f) = y'.1.res (f ≫ a) := by rw [SubgroupSections.res_comp, ha, res_imageSections]
    have h2 : imageSections (constSections h T) = y'.1.res (toUnit T ≫ s) := by rw [SubgroupSections.res_comp, hs]; rfl
    rw [h1, h2]
    constructor
    · rintro ⟨l, rfl⟩
      rw [Category.assoc, hjd, ← Category.assoc, toUnit_unique (l ≫ d) (toUnit T)]
    · intro e
      have e1 : f ≫ a = toUnit T ≫ s := (hy' T).1 (Subtype.ext e)
      refine ⟨Over.homMk (pullback.lift f.left (toUnit T).left (congrArg CommaMorphism.left e1)) ?_, Over.OverMorphism.ext (pullback.lift_fst _ _ _)⟩
      change pullback.lift _ _ _ ≫ pullback.fst _ _ ≫ U'.hom = T.hom
      rw [pullback.lift_fst_assoc, Over.w]
  -- the map from the normalizer
  have hcN : IsInSubgroupTransporter (subgroupOf h) (subgroupOf h) c := (hmem c).mpr ⟨𝟙 N, Category.id_comp _⟩
  have hnorm ⦃T : Over S⦄ (g : T ⟶ G.X) : (∃ l : T ⟶ W, l ≫ j = g ≫ π) ↔ ∃ l : T ⟶ N, l ≫ c = g := by
    rw [hW, hzπ, ← conjSubgroup_imageSections, ← hmem]
    rfl
  obtain ⟨ρ, hρ⟩ := (hnorm c).mpr ⟨𝟙 N, Category.id_comp _⟩
  have hcm : Mono c := (Over.forget S).mono_of_mono_map (inferInstanceAs (Mono c.left))
  have hsq : IsPullback c ρ π j := by
    refine ⟨⟨hρ.symm⟩, ⟨PullbackCone.IsLimit.mk _ (fun t ↦ ((hnorm t.fst).mp ⟨t.snd, t.condition.symm⟩).choose)
      (fun t ↦ ((hnorm t.fst).mp ⟨t.snd, t.condition.symm⟩).choose_spec) (fun t ↦ ?_) (fun t m h₁ _ ↦ ?_)⟩⟩
    · rw [← cancel_mono j, Category.assoc, hρ, ← Category.assoc, ((hnorm t.fst).mp ⟨t.snd, t.condition.symm⟩).choose_spec]
      exact t.condition
    · rw [← cancel_mono c, h₁]
      exact ((hnorm t.fst).mp ⟨t.snd, t.condition.symm⟩).choose_spec.symm
  have hsql := hsq.map (Over.forget S)
  have hρs : Smooth ρ.left := MorphismProperty.of_isPullback (P := @Smooth) hsql hπs
  have hρsurj : Surjective ρ.left := MorphismProperty.of_isPullback (P := @Surjective) hsql hπsurj
  have hWfp : LocallyOfFinitePresentation W.hom := by
    have i1 : LocallyOfFinitePresentation (pullback.fst a.left s.left) := inferInstance
    exact inferInstanceAs (LocallyOfFinitePresentation (pullback.fst a.left s.left ≫ U'.hom))
  refine ⟨N, c, grp, hmon, W, ρ, hc, hNs, hrange, ?_, ?_, ?_, hρs, hρsurj, fun T g g' ↦ ?_⟩
  · -- `W` is étale: homomorphisms between groups of multiplicative type lift uniquely
    refine (etale_iff_isFormallyEtale W.hom).mpr fun A _ J hJ t ↦ ?_
    let T : Over S := Over.mk t
    have hsb := surjective_specBase hJ
    have hhom : IsUniversalHomeomorph (nilIncl t J).left := isUniversalHomeomorph_of_isClosedImmersion (specBase A (A ⧸ J))
    -- a point of `W` is an automorphism of `H`
    have haut {T : Over S} (f : T ⟶ W) : ∃ κ : HomSections H H T, compSections (constSections h T) κ = z.res (f ≫ j) :=
      exists_factor_sections (isMonoSections_constSections h T) _ fun X k x ↦ by
        rw [← (hW (f ≫ j)).mp ⟨f, rfl⟩]
        exact ⟨x, rfl⟩
    constructor
    · intro f f' hff
      have hff' : nilIncl t J ≫ f = nilIncl t J ≫ f' := hff
      obtain ⟨κ, hκ⟩ := haut (T := T) f
      obtain ⟨κ', hκ'⟩ := haut (T := T) f'
      have h1 : κ = κ' := by
        refine (bijective_res_of_isUniversalHomeomorph (nilIncl t J) hhom hH hH).1 ?_
        refine compSections_injective (isMonoSections_constSections h (nilOver t J)) ?_
        have e1 : (compSections (constSections h T) κ).res (nilIncl t J) = (compSections (constSections h T) κ').res (nilIncl t J) := by
          rw [hκ, hκ', ← res_comp (f ≫ j) (nilIncl t J) z, ← res_comp (f' ≫ j) (nilIncl t J) z]
          have e2 : nilIncl t J ≫ (f ≫ j) = nilIncl t J ≫ (f' ≫ j) := by
            have e3 := congrArg (· ≫ j) hff'
            simpa only [Category.assoc] using e3
          exact congrArg (fun m ↦ z.res m) e2
        exact e1
      have h2 : z.res (f ≫ j) = z.res (f' ≫ j) := by rw [← hκ, ← hκ', h1]
      exact (cancel_mono j).mp (hzinj h2)
    · intro f₀
      let f₀' : nilOver t J ⟶ W := f₀
      -- lift the point of `U`, as `U` is smooth, and correct it
      obtain ⟨κ₀, hκ₀⟩ := haut f₀'
      obtain ⟨κ, hκ⟩ := exists_homSections_lift_of_isMultiplicativeType t hH hH hJ κ₀
      obtain ⟨κ₀', hκ₀'⟩ : ∃ κ₀' : HomSections H H (nilOver t J), compSections (z.res (f₀' ≫ j)) κ₀' = constSections h (nilOver t J) :=
        exists_factor_sections (hzmono.res _) _ fun X k x ↦ by
          rw [(hW (f₀' ≫ j)).mp ⟨f₀', rfl⟩]
          exact ⟨x, rfl⟩
      obtain ⟨κ', hκ'⟩ := exists_homSections_lift_of_isMultiplicativeType t hH hH hJ κ₀'
      have hone : compSections κ κ' = constSections (𝟙 H) T := by
        refine (bijective_res_of_isUniversalHomeomorph (nilIncl t J) hhom hH hH).1 ?_
        refine compSections_injective (isMonoSections_constSections h (nilOver t J)) ?_
        rw [res_compSections, hκ, hκ']
        refine HomSections.ext_app fun X k x ↦ ?_
        have e1 := congrArg (fun χ : HomSections H G (nilOver t J) ↦ χ.app k (κ₀'.app k x)) hκ₀
        have e2 := congrArg (fun χ : HomSections H G (nilOver t J) ↦ χ.app k x) hκ₀'
        refine e1.trans (e2.trans ?_)
        change x ≫ h.hom.hom = (x ≫ 𝟙 H.X) ≫ h.hom.hom
        rw [Category.comp_id]
      let χ : HomSections H G T := compSections (constSections h T) κ
      have hχ₀ : χ.res (nilIncl t J) = z.res (f₀' ≫ j) := by
        rw [← hκ₀, res_compSections, hκ]
        rfl
      obtain ⟨b, hb, -⟩ := hy T χ
      have hb : y.res b = χ := hb
      have hb₀ : nilIncl t J ≫ b = (f₀' ≫ j) ≫ openIncl U := by
        refine (hy _ _).unique (y₁ := nilIncl t J ≫ b) (y₂ := (f₀' ≫ j) ≫ openIncl U) rfl ?_
        refine (res_comp (openIncl U) (f₀' ≫ j) y).trans (hχ₀.symm.trans ?_)
        rw [← hb, ← res_comp]
      -- the point lies in `U`, since it does so modulo the ideal
      obtain ⟨b', hb'⟩ := exists_lift_openIncl b U fun x ↦ by
        obtain ⟨x₀, hx₀⟩ := hsb.surj x
        have e1 : b.left x = ((f₀' ≫ j) ≫ openIncl U).left x₀ := by
          rw [← hb₀, ← hx₀]
          rfl
        rw [e1]
        exact ((f₀' ≫ j).left x₀).2
      have hzb : z.res b' = χ := by
        rw [← hb, ← hb', res_comp]
      obtain ⟨f, hf⟩ := (hW b').mpr (by
        rw [hzb]
        refine SubgroupSections.ext_mem fun X k x ↦ ?_
        rw [mem_imageSections, mem_imageSections]
        constructor
        · rintro ⟨w, rfl⟩
          exact ⟨κ.app k w, rfl⟩
        · rintro ⟨w, rfl⟩
          refine ⟨κ'.app k w, ?_⟩
          have e1 := congrArg (fun ω : HomSections H H T ↦ ω.app k w) hone
          have e2 : κ.app k (κ'.app k w) = w := e1.trans (Category.comp_id w)
          change κ.app k (κ'.app k w) ≫ h.hom.hom = w ≫ h.hom.hom
          rw [e2])
      refine ⟨f, ?_⟩
      change nilIncl t J ≫ f = f₀'
      refine (cancel_mono j).mp (hzinj ?_)
      rw [Category.assoc, hf, res_comp, hzb, hχ₀]
  · exact inferInstanceAs (IsSeparated (pullback.fst a.left s.left ≫ U'.hom))
  · have hNq : QuasiCompact (ρ.left ≫ W.hom) := by
      rw [Over.w ρ, ← Over.w c]
      infer_instance
    exact SGA.SGA1.ExposeV.quasiCompact_of_surjective_comp ρ.left W.hom
  · rw [← cancel_mono j, Category.assoc, Category.assoc, hρ, ← Category.assoc, ← Category.assoc, hπeq, MonObj.mul_comp, GrpObj.inv_comp]

end SGA.SGA3.ExposeXI
