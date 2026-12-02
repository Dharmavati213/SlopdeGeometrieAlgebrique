/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeXII.EtaleLocalIsomorphism
import SGA.SGA1.ExposeXII.RiemannProjective
import SGA.SGA1.ExposeXII.AnalyticFaithful

/-!
# SGA 1, Exposé XII, 4.6 in the étale case, for projective `X`

For `X` proper over `ℂ`, XII.4.6 says that `X' ↦ X'^an` is an equivalence between finite (resp.
finite étale) `X`-schemes and finite (resp. finite étale) analytic spaces over `X^an`
(`FiniteAnalyticEquivalenceStatement`). `FiniteAnalyticEquivalenceAt X etale` is the statement
for one `X` and one of the two cases. Here:

* `finiteAnalyticEquivalenceAt_true_of_isHProjective`: the finite étale case for `X`
  H-projective over `ℂ`; more generally `finiteAnalyticEquivalenceAt_true_of_essSurj` for every
  proper `X` satisfying XII.5.1. The three parts are:
  - `f'` finite étale ⇒ `f'^an` finite and a local isomorphism (XII.3.2 (vi) and XII.3.1 (iii),
    `isLocalIsomorphism_analyticMap_of_etale`), for every proper `X`;
  - `g ↦ g^an` is bijective on `X`-morphisms `X' → X''` with `X''` finite étale, for every
    separated `X` (`bijective_analyticMapOver_of_etale`): a morphism of spaces étale over `X^an` is
    determined by its underlying map (`AnalyticGeometry.hom_ext_of_isIso_stalkMap`), and on
    underlying maps this is step 1) of XII.5.1 (`SchemePoints.exists_hom_map_eq`);
  - every Hausdorff analytic space `Y` finite and étale over `X^an` is some `X'^an`: `Y → X^an` is
    a finite covering, hence `X'(ℂ)` for a finite étale `X'` (XII.5.1), and two spaces étale over
    `X^an` with homeomorphic underlying spaces over `X^an` are isomorphic
    (`AnalyticGeometry.exists_iso_of_homeomorph`).
* `finiteAnalyticEquivalenceAt_false_iff`: the finite case is equivalent to its two open parts
  (surjectivity of `g ↦ g^an` for finite `X''`, essential surjectivity); the finiteness of `f'^an`
  and the injectivity of `g ↦ g^an` (`injective_analyticMapOver`) hold.

This is SGA's route backwards: SGA deduces XII.5.1 from XII.4.6; here XII.5.1 (proved through GAGA
without analytic spectra, `RiemannProjective.lean`) and XII.3.1 (iii) give the étale case of
XII.4.6.

Not proved: the open parts of the finite (ramified) case. They need the
coherence of `p_* 𝒪_Y` for `p : Y → X^an` finite (Grauert's direct image theorem in the finite
case, from the Weierstrass preparation theorem for quasi-finite morphisms of analytic algebras)
and the analytic spectrum of a finite coherent `𝒪_{X^an}`-algebra (or another way of comparing
`Y` with `X'^an`).
-/

noncomputable section

open CategoryTheory Opposite AlgebraicGeometry AnalyticGeometry TopologicalSpace Topology

namespace SGA.SGA1.ExposeXII

open AnalyticGluing

/-- XII.4.6 for one proper `ℂ`-scheme `X` and one of the two cases (`etale = false`: finite
`X`-schemes, `etale = true`: finite étale `X`-schemes): the statement of
`FiniteAnalyticEquivalenceStatement` for this `X` and this case
(`finiteAnalyticEquivalenceStatement_iff`). -/
def FiniteAnalyticEquivalenceAt (X : Scheme.{0}) [X.Over (Spec (.of ℂ))]
    [IsProper (X ↘ Spec (.of ℂ))] (etale : Bool) : Prop :=
  let P : ∀ {X' : Scheme.{0}}, (X' ⟶ X) → Prop := fun f ↦
    IsFinite f ∧ (etale → Etale f)
  let Q : ∀ {Y : LocallyRingedSpace.{0}}, (Y ⟶ analyticSpace X) → Prop := fun p ↦
    IsFiniteMap p ∧ (etale → IsLocalIsomorphism p)
  (∀ (X' : Scheme.{0}) [X'.Over (Spec (.of ℂ))] [LocallyOfFiniteType (X' ↘ Spec (.of ℂ))]
    [IsSeparated (X' ↘ Spec (.of ℂ))] (f' : X' ⟶ X) [f'.IsOver (Spec (.of ℂ))],
    P f' → Q (analyticMap f')) ∧
  (∀ (X' X'' : Scheme.{0}) [X'.Over (Spec (.of ℂ))] [LocallyOfFiniteType (X' ↘ Spec (.of ℂ))]
    [IsSeparated (X' ↘ Spec (.of ℂ))] [X''.Over (Spec (.of ℂ))]
    [LocallyOfFiniteType (X'' ↘ Spec (.of ℂ))] [IsSeparated (X'' ↘ Spec (.of ℂ))]
    (f' : X' ⟶ X) [f'.IsOver (Spec (.of ℂ))] (f'' : X'' ⟶ X) [f''.IsOver (Spec (.of ℂ))],
    P f' → P f'' → Function.Bijective (analyticMapOver f' f'')) ∧
  ∀ (Y : LocallyRingedSpace.{0}) (p : Y ⟶ analyticSpace X),
    IsAnalyticSpaceOver ℂ Y (p ≫ structureMorphism X) → T2Space Y → Q p →
      ∃ (X' : Scheme.{0}) (_ : X'.Over (Spec (.of ℂ)))
        (_ : LocallyOfFiniteType (X' ↘ Spec (.of ℂ))) (_ : IsSeparated (X' ↘ Spec (.of ℂ)))
        (f' : X' ⟶ X) (_ : f'.IsOver (Spec (.of ℂ))) (e : Y ≅ analyticSpace X'),
        P f' ∧ e.hom ≫ analyticMap f' = p

/-! ### Morphisms of finite étale `X`-schemes -/

section Morphisms

variable {X : Scheme.{0}} [X.Over (Spec (.of ℂ))] [LocallyOfFiniteType (X ↘ Spec (.of ℂ))]
  [IsSeparated (X ↘ Spec (.of ℂ))]
  {X' X'' : Scheme.{0}} [X'.Over (Spec (.of ℂ))] [LocallyOfFiniteType (X' ↘ Spec (.of ℂ))]
  [IsSeparated (X' ↘ Spec (.of ℂ))] [X''.Over (Spec (.of ℂ))]
  [LocallyOfFiniteType (X'' ↘ Spec (.of ℂ))] [IsSeparated (X'' ↘ Spec (.of ℂ))]
  (f' : X' ⟶ X) [f'.IsOver (Spec (.of ℂ))] (f'' : X'' ⟶ X) [f''.IsOver (Spec (.of ℂ))]

omit [LocallyOfFiniteType (X ↘ Spec (.of ℂ))] [IsSeparated (X ↘ Spec (.of ℂ))]
  [LocallyOfFiniteType (X' ↘ Spec (.of ℂ))] [IsSeparated (X' ↘ Spec (.of ℂ))]
  [LocallyOfFiniteType (X'' ↘ Spec (.of ℂ))] [IsSeparated (X'' ↘ Spec (.of ℂ))] in
lemma isOver_of_comp_eq {g : X' ⟶ X''} (hg : g ≫ f'' = f') : g.IsOver (Spec (.of ℂ)) :=
  ⟨by rw [← CategoryTheory.comp_over f'' (Spec (.of ℂ)), ← Category.assoc, hg,
    CategoryTheory.comp_over]⟩

lemma coe_analyticMapOver (g : {g : X' ⟶ X'' // g ≫ f'' = f'}) :
    haveI := isOver_of_comp_eq f' f'' g.2
    (analyticMapOver f' f'' g).1 = analyticMap g.1 :=
  rfl

/-- XII.4.6, étale case, full faithfulness: for `f''` finite étale, `g ↦ g^an` is a bijection
from `X`-morphisms `X' → X''` to `X^an`-morphisms `X'^an → X''^an`. Injectivity: `g` is
determined by its values on `ℂ`-points (`SchemePoints.eq_of_forall_comp_eq`); surjectivity: the
underlying map of `h : X'^an → X''^an` is a continuous map `X'(ℂ) → X''(ℂ)` over `X(ℂ)`, hence
comes from some `g` (`SchemePoints.exists_hom_map_eq`, XII.5.1 step 1)), and `g^an = h` because
morphisms between spaces étale over `X^an` are determined by their underlying maps. -/
theorem bijective_analyticMapOver_of_etale [IsFinite f''] [Etale f''] :
    Function.Bijective (analyticMapOver f' f'') := by
  have hstalk := isIso_stalkMap_analyticMap_of_etale f''
  have hmap (g : X' ⟶ X'') [g.IsOver (Spec (.of ℂ))] (z : analyticSpace X') :
      pointsHomeomorph X'' ((analyticMap g).base z) =
        SchemePoints.map g (pointsHomeomorph X' z) :=
    pointsHomeomorph_analyticMap g z
  refine ⟨fun g₁ g₂ h ↦ ?_, fun h ↦ ?_⟩
  · have := isOver_of_comp_eq f' f'' g₁.2
    have := isOver_of_comp_eq f' f'' g₂.2
    have h' : analyticMap g₁.1 = analyticMap g₂.1 :=
      (coe_analyticMapOver f' f'' g₁).symm.trans ((congrArg Subtype.val h).trans
        (coe_analyticMapOver f' f'' g₂))
    refine Subtype.ext (SchemePoints.eq_of_forall_comp_eq (K := ℂ) f'' g₁.1 g₂.1
      (g₁.2.trans g₂.2.symm) fun q ↦ ?_)
    obtain ⟨z, rfl⟩ := (pointsHomeomorph X').surjective q
    have e₁ : (analyticMap g₁.1).base z = (analyticMap g₂.1).base z := by rw [h']
    have e₂ : SchemePoints.map g₁.1 (pointsHomeomorph X' z) =
        SchemePoints.map g₂.1 (pointsHomeomorph X' z) := by
      rw [← hmap, ← hmap, e₁]
    exact congrArg Subtype.val e₂
  · let u : SchemePoints ℂ X' → SchemePoints ℂ X'' :=
      pointsHomeomorph X'' ∘ h.1.base ∘ (pointsHomeomorph X').symm
    have hu : Continuous u := (pointsHomeomorph X'').continuous.comp
      (h.1.base.hom.continuous.comp (pointsHomeomorph X').symm.continuous)
    have hpu (q : SchemePoints ℂ X') : SchemePoints.map f'' (u q) = SchemePoints.map f' q := by
      obtain ⟨z, rfl⟩ := (pointsHomeomorph X').surjective q
      simp only [u, Function.comp_apply, Homeomorph.symm_apply_apply]
      rw [← pointsHomeomorph_analyticMap f'', ← pointsHomeomorph_analyticMap f']
      exact congrArg (pointsHomeomorph X) (base_apply_eq_of_eq h.2 z)
    obtain ⟨g, hg, hgo, hgu⟩ := SchemePoints.exists_hom_map_eq f' f'' u hu hpu
    refine ⟨⟨g, hg⟩, Subtype.ext ?_⟩
    refine (coe_analyticMapOver f' f'' ⟨g, hg⟩).trans
      (hom_ext_of_isIso_stalkMap (p := analyticMap f') (p' := analyticMap f'') ?_ h.2 ?_)
    · exact (coe_analyticMapOver f' f'' ⟨g, hg⟩).symm ▸ (analyticMapOver f' f'' ⟨g, hg⟩).2
    · refine ConcreteCategory.hom_ext _ _ fun z ↦ (pointsHomeomorph X'').injective ?_
      rw [hmap g, hgu]
      simp only [u, Function.comp_apply, Homeomorph.symm_apply_apply]

end Morphisms

/-! ### Spaces finite and étale over `X^an` -/

section EssSurj

variable {X : Scheme.{0}} [X.Over (Spec (.of ℂ))] [LocallyOfFiniteType (X ↘ Spec (.of ℂ))]
  [IsSeparated (X ↘ Spec (.of ℂ))]

/-- A morphism `p : Y → X^an`, `Y` Hausdorff, which is finite and a local isomorphism gives a
finite covering `Y → X^an ≃ X(ℂ)` (a proper local homeomorphism with finite fibres). -/
def finiteCoveringOfIsLocalIsomorphism {Y : LocallyRingedSpace.{0}} [T2Space Y]
    (p : Y ⟶ analyticSpace X) (hp : IsFiniteMap p) (hl : IsLocalIsomorphism p) :
    TopCat.FiniteCovering (TopCat.of (SchemePoints ℂ X)) :=
  have hloc : IsLocalHomeomorph (pointsHomeomorph X ∘ p.base) :=
    (pointsHomeomorph X).isLocalHomeomorph.comp
      (LocallyRingedSpace.isLocalHomeomorph_of_isLocalIsomorphism hl)
  have : T2Space Y.carrier := ‹T2Space Y›
  have hprop : IsProperMap (pointsHomeomorph X ∘ p.base) :=
    (pointsHomeomorph X).isProperMap.comp hp.1
  have hfin (x : SchemePoints ℂ X) : ((pointsHomeomorph X ∘ p.base) ⁻¹' {x}).Finite := by
    have : (pointsHomeomorph X ∘ p.base) ⁻¹' {x} = p.base ⁻¹' {(pointsHomeomorph X).symm x} := by
      ext y
      simp only [Set.mem_preimage, Function.comp_apply, Set.mem_singleton_iff,
        Homeomorph.eq_symm_apply]
    rw [this]
    exact hp.2 _
  ⟨Over.mk (TopCat.ofHom ⟨pointsHomeomorph X ∘ p.base, hloc.continuous⟩),
    isCoveringMap_iff_isCoveringMapOn_univ.mpr
      (hprop.isClosedMap.isCoveringMapOn_of_isLocalHomeomorphOn (fun x _ ↦ hfin x)
        hloc.isLocalHomeomorphOn), hfin⟩

variable [(schemePointsFunctor ℂ X).EssSurj]

/-- XII.4.6, étale case, essential surjectivity, for `X` satisfying XII.5.1 (`Y ↦ Y(ℂ)` is
essentially surjective, e.g. `X` H-projective): every Hausdorff space `Y` with a finite local
isomorphism `p : Y → X^an` is isomorphic over `X^an` to `X'^an` for a finite étale `X'` over `X`.
By XII.5.1 the finite covering `Y → X(ℂ)` is `X'(ℂ)`; then `X'^an → X^an` (a local isomorphism,
XII.3.1 (iii)) and `Y → X^an` are spaces étale over `X^an` with homeomorphic underlying spaces
(`AnalyticGeometry.exists_iso_of_homeomorph`). -/
theorem exists_iso_analyticSpace_of_isLocalIsomorphism {Y : LocallyRingedSpace.{0}} [T2Space Y]
    (p : Y ⟶ analyticSpace X) (hp : IsFiniteMap p) (hl : IsLocalIsomorphism p) :
    ∃ (X' : Scheme.{0}) (_ : X'.Over (Spec (.of ℂ)))
      (_ : LocallyOfFiniteType (X' ↘ Spec (.of ℂ))) (_ : IsSeparated (X' ↘ Spec (.of ℂ)))
      (f' : X' ⟶ X) (_ : f'.IsOver (Spec (.of ℂ))) (e : Y ≅ analyticSpace X'),
      (IsFinite f' ∧ Etale f') ∧ e.hom ≫ analyticMap f' = p := by
  let E := finiteCoveringOfIsLocalIsomorphism p hp hl
  obtain ⟨Y', ⟨α⟩⟩ := Functor.EssSurj.mem_essImage (F := schemePointsFunctor ℂ X) E
  let _ : Y'.left.Over (Spec (.of ℂ)) := overOfCovering ℂ X Y'
  have : Y'.hom'.IsOver (Spec (.of ℂ)) := isOver_hom ℂ X Y'
  have : IsFinite Y'.hom' := Y'.prop.1
  have : Etale Y'.hom' := Y'.prop.2
  have : LocallyOfFiniteType (Y'.left ↘ Spec (.of ℂ)) := by
    change LocallyOfFiniteType (Y'.hom' ≫ X ↘ Spec (.of ℂ))
    infer_instance
  have : IsSeparated (Y'.left ↘ Spec (.of ℂ)) := by
    change IsSeparated (Y'.hom' ≫ X ↘ Spec (.of ℂ))
    infer_instance
  let Ψ := TopCat.homeoOfIso
    ((ObjectProperty.ι _ ⋙ CategoryTheory.Over.forget _).mapIso α)
  let Φ : analyticSpace Y'.left ≃ₜ Y := (pointsHomeomorph Y'.left).trans Ψ
  have hΦ (z : analyticSpace Y'.left) : p.base (Φ z) = (analyticMap Y'.hom').base z := by
    apply (pointsHomeomorph X).injective
    rw [pointsHomeomorph_analyticMap]
    exact TopCat.FiniteCovering.hom_left_apply α.hom (pointsHomeomorph Y'.left z)
  have := isIso_stalkMap_analyticMap_of_etale Y'.hom'
  have := LocallyRingedSpace.isIso_stalkMap_of_isLocalIsomorphism hl
  obtain ⟨e, he⟩ := exists_iso_of_homeomorph (analyticMap Y'.hom') p Φ hΦ
  refine ⟨Y'.left, _, ‹_›, ‹_›, Y'.hom', ‹_›, e.symm, ⟨‹_›, ‹_›⟩, ?_⟩
  rw [Iso.symm_hom, ← he, Iso.inv_hom_id_assoc]

end EssSurj

/-- XII.4.6, étale case, from XII.5.1: for a proper `ℂ`-scheme `X` for which `Y ↦ Y(ℂ)` is
essentially surjective on finite étale `X`-schemes (XII.5.1 for `X`), `X' ↦ X'^an` is an
equivalence between finite étale `X`-schemes and Hausdorff analytic spaces finite and étale (local
isomorphisms) over `X^an`. SGA deduces XII.5.1 from XII.4.6; here the converse direction. Only
essential surjectivity uses XII.5.1. -/
theorem finiteAnalyticEquivalenceAt_true_of_essSurj (X : Scheme.{0}) [X.Over (Spec (.of ℂ))]
    [IsProper (X ↘ Spec (.of ℂ))] [(schemePointsFunctor ℂ X).EssSurj] :
    FiniteAnalyticEquivalenceAt X true := by
  dsimp only [FiniteAnalyticEquivalenceAt]
  refine ⟨fun X' _ _ _ f' _ ⟨hf, he⟩ ↦ ?_, fun X' X'' _ _ _ _ _ _ f' _ f'' _ _ ⟨hf'', he''⟩ ↦ ?_,
    fun Y p _ hY ⟨hp, hl⟩ ↦ ?_⟩
  · have : IsFinite f' := hf
    have : Etale f' := he rfl
    exact ⟨isFiniteMap_analyticMap f', fun _ ↦ isLocalIsomorphism_analyticMap_of_etale f'⟩
  · have : IsFinite f'' := hf''
    have : Etale f'' := he'' rfl
    exact bijective_analyticMapOver_of_etale f' f''
  · obtain ⟨X', i₁, i₂, i₃, f', i₄, e, ⟨hf, he⟩, h⟩ :=
      exists_iso_analyticSpace_of_isLocalIsomorphism p hp (hl rfl)
    exact ⟨X', i₁, i₂, i₃, f', i₄, e, ⟨hf, fun _ ↦ he⟩, h⟩

/-- **XII.4.6, étale case, for `X` H-projective over `ℂ`** (SGA states it for every proper `X`):
`X' ↦ X'^an` is an equivalence between finite étale `X`-schemes and Hausdorff analytic spaces
finite and étale (local isomorphisms) over `X^an`, by XII.5.1 for H-projective `X`
(`isEquivalence_schemePointsFunctor_of_isHProjective`). -/
theorem finiteAnalyticEquivalenceAt_true_of_isHProjective (X : Scheme.{0})
    [X.Over (Spec (.of ℂ))] [IsProper (X ↘ Spec (.of ℂ))] [IsHProjective (X ↘ Spec (.of ℂ))] :
    FiniteAnalyticEquivalenceAt X true :=
  have := isEquivalence_schemePointsFunctor_of_isHProjective X
  finiteAnalyticEquivalenceAt_true_of_essSurj X

/-- XII.5.1 ⇒ XII.4.6, étale case: the Riemann existence theorem for all `X` would give the étale
case of XII.4.6 for all proper `X`. -/
theorem finiteAnalyticEquivalenceAt_true_of_schemeRiemannExistence
    (h : SchemeRiemannExistenceStatement) (X : Scheme.{0}) [X.Over (Spec (.of ℂ))]
    [IsProper (X ↘ Spec (.of ℂ))] : FiniteAnalyticEquivalenceAt X true :=
  have := h X
  finiteAnalyticEquivalenceAt_true_of_essSurj X

/-- XII.4.6, finite case, reduced to its open part: for proper `X`, the finite case holds iff
`g ↦ g^an` is surjective on `X`-morphisms between finite `X`-schemes and every Hausdorff
`ℂ`-analytic space finite over `X^an` is `X'^an` for a finite `X'`. The other parts hold: `f'^an`
is finite (XII.3.2 (vi), `isFiniteMap_analyticMap`) and `g ↦ g^an` is injective
(`injective_analyticMapOver`). -/
theorem finiteAnalyticEquivalenceAt_false_iff (X : Scheme.{0}) [X.Over (Spec (.of ℂ))]
    [IsProper (X ↘ Spec (.of ℂ))] :
    FiniteAnalyticEquivalenceAt X false ↔
      (∀ (X' X'' : Scheme.{0}) [X'.Over (Spec (.of ℂ))] [LocallyOfFiniteType (X' ↘ Spec (.of ℂ))]
        [IsSeparated (X' ↘ Spec (.of ℂ))] [X''.Over (Spec (.of ℂ))]
        [LocallyOfFiniteType (X'' ↘ Spec (.of ℂ))] [IsSeparated (X'' ↘ Spec (.of ℂ))]
        (f' : X' ⟶ X) [f'.IsOver (Spec (.of ℂ))] (f'' : X'' ⟶ X) [f''.IsOver (Spec (.of ℂ))],
        IsFinite f' → IsFinite f'' → Function.Surjective (analyticMapOver f' f'')) ∧
      ∀ (Y : LocallyRingedSpace.{0}) (p : Y ⟶ analyticSpace X),
        IsAnalyticSpaceOver ℂ Y (p ≫ structureMorphism X) → T2Space Y → IsFiniteMap p →
          ∃ (X' : Scheme.{0}) (_ : X'.Over (Spec (.of ℂ)))
            (_ : LocallyOfFiniteType (X' ↘ Spec (.of ℂ))) (_ : IsSeparated (X' ↘ Spec (.of ℂ)))
            (f' : X' ⟶ X) (_ : f'.IsOver (Spec (.of ℂ))) (e : Y ≅ analyticSpace X'),
            IsFinite f' ∧ e.hom ≫ analyticMap f' = p := by
  dsimp only [FiniteAnalyticEquivalenceAt]
  have hff (P : Prop) : false = true → P := fun h ↦ (Bool.false_ne_true h).elim
  constructor
  · rintro ⟨-, h₂, h₃⟩
    refine ⟨fun X' X'' _ _ _ _ _ _ f' _ f'' _ hf' hf'' ↦
      (h₂ X' X'' f' f'' ⟨hf', hff _⟩ ⟨hf'', hff _⟩).2, fun Y p hY hT hp ↦ ?_⟩
    obtain ⟨X', i₁, i₂, i₃, f', i₄, e, ⟨h, -⟩, he⟩ := h₃ Y p hY hT ⟨hp, hff _⟩
    exact ⟨X', i₁, i₂, i₃, f', i₄, e, h, he⟩
  · rintro ⟨h₂, h₃⟩
    refine ⟨fun X' _ _ _ f' _ ⟨hf', _⟩ ↦ ?_,
      fun X' X'' _ _ _ _ _ _ f' _ f'' _ ⟨hf', _⟩ ⟨hf'', _⟩ ↦ ?_, fun Y p hY hT ⟨hp, _⟩ ↦ ?_⟩
    · have : IsFinite f' := hf'
      exact ⟨isFiniteMap_analyticMap f', hff _⟩
    · exact ⟨injective_analyticMapOver f' f'', h₂ X' X'' f' f'' hf' hf''⟩
    · obtain ⟨X', i₁, i₂, i₃, f', i₄, e, h, he⟩ := h₃ Y p hY hT hp
      exact ⟨X', i₁, i₂, i₃, f', i₄, e, ⟨h, hff _⟩, he⟩

lemma finiteAnalyticEquivalenceStatement_iff :
    FiniteAnalyticEquivalenceStatement ↔
      ∀ (X : Scheme.{0}) [X.Over (Spec (.of ℂ))] [IsProper (X ↘ Spec (.of ℂ))] (etale : Bool),
        FiniteAnalyticEquivalenceAt X etale :=
  Iff.rfl

end SGA.SGA1.ExposeXII
