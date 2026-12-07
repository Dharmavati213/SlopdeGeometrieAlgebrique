/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.Fields.GeometricallyConnected
import SGA.Foundations.GroupScheme.SemidirectProduct
import SGA.SGA3.ExposeXI.Centralizers
import SGA.SGA3.ExposeXII.CartanSubgroups
import SGA.SGA3.ExposeXII.ConnectedCentralizers

/-!
# SGA 3, Exposé XIX, 1.4: the invariants of a torus acting on a smooth group

Let `Q` be a group of multiplicative type over `S`, smooth over `S` (for example a torus). Let `Q` act on a group `H` by group
automorphisms (an action of group functors, `PresheafGroupAction`).

* `exists_invariants`: 1.4 (i). If `H` is smooth and separated over `S`, the invariants `H^Q` form a closed subgroup scheme of `H`,
  smooth over `S`.
* `connectedSpace_invariants`: 1.4 (ii) over an algebraically closed field. If `Q` is a torus and `H` is affine, smooth and
  connected, then `H^Q` is connected.

As in SGA, both go through the semidirect product `G = H ⋊ Q` (`PresheafGroupAction.semidirectGrp`): a point `h` of `H` is invariant
iff `(h, 1)` commutes with `Q`. For (i): the invariants are closed (VIII 6.5) and locally of finite presentation, because they are an
equalizer; they are formally smooth because the centralizer of `Q` in `G` is (XI 2.4), and `H^Q` is a retract of that centralizer.
For (ii): the centralizer of the torus `Q` in `G` is connected (XII), and it maps onto `H^Q`.
-/

set_option backward.isDefEq.respectTransparency.types false

universe u

open CategoryTheory Limits Opposite AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
open MonObj SGA.SGA3.ExposeVIII SGA.SGA3.ExposeIX SGA.SGA3.ExposeXI SGA.SGA3.ExposeXII
open CategoryTheory.PresheafGroupAction

namespace SGA.SGA3.ExposeXIX

section Base

variable {S : Scheme.{u}} {H Q : Grp (Over S)} (a : PresheafGroupAction (yonedaGrpObj H.X) (yonedaGrpObj Q.X))

/-- The action map `H × Q ⟶ H`, `(h, q) ↦ q(h)`. -/
noncomputable def actionMap : H.X ⊗ Q.X ⟶ H.X := a.act (snd H.X Q.X) (fst H.X Q.X)

lemma whiskerRight_actionMap {W : Over S} (x : W ⟶ H.X) : x ▷ Q.X ≫ actionMap a = a.act (snd W Q.X) (fst W Q.X ≫ x) := by
  rw [actionMap, comp_act, whiskerRight_snd, whiskerRight_fst]

/-- A point `x` of `H` is invariant iff `q(x) = x` for the universal point `q` of `Q`. -/
lemma isInvariant_iff_whiskerRight {W : Over S} (x : W ⟶ H.X) :
    a.IsInvariant x ↔ x ▷ Q.X ≫ actionMap a = x ▷ Q.X ≫ fst H.X Q.X := by
  rw [whiskerRight_actionMap, whiskerRight_fst]
  refine ⟨fun h ↦ h (fst W Q.X) (snd W Q.X), fun h Z f q ↦ ?_⟩
  have h1 := congrArg (lift f q ≫ ·) h
  simpa only [comp_act, lift_fst_assoc, lift_snd] using h1

instance smooth_semidirectGrp [Smooth H.X.hom] [Smooth Q.X.hom] : Smooth a.semidirectGrp.X.hom := by
  change Smooth (pullback.fst H.X.hom Q.X.hom ≫ H.X.hom)
  infer_instance

/-- XIX 1.4 (i): let `Q` be a group of multiplicative type over `S`, smooth over `S`, acting on a group `H` which is smooth and separated
over `S`. The functor of invariants `H^Q` is represented by a closed subgroup scheme of `H`, smooth over `S`. (SGA: `Q` is a torus; a
torus is of multiplicative type and smooth.) -/
theorem exists_invariants (hQ : IsMultiplicativeType Q) [Smooth Q.X.hom] [Smooth H.X.hom] [IsSeparated H.X.hom] :
    ∃ (I : Grp (Over S)) (t : I ⟶ H), IsClosedImmersion t.hom.hom.left ∧ Smooth I.X.hom ∧ rangeFunctor t.hom.hom = a.invariants := by
  have := hQ.isAffineHom
  obtain ⟨X, t, ht, hX⟩ := exists_closed_equalizer (X := H.X) hQ.isEssentiallyFree.isEssentiallyProjective (actionMap a) (fst H.X Q.X)
  have h' ⦃W : Over S⦄ (x : W ⟶ H.X) : x ∈ a.invariants.obj (op W) ↔ ∃ x' : W ⟶ X, x' ≫ t = x :=
    (isInvariant_iff_whiskerRight a x).trans (hX x)
  obtain ⟨grp, hmon, e⟩ := exists_closedSubgroup_of_mem_iff a.invariants t h'
  have hm : Mono t := (Over.forget S).mono_of_mono_map (inferInstanceAs (Mono t.left))
  have hfp : LocallyOfFinitePresentation X.hom := locallyOfFinitePresentation_of_equalizer _ _ t hX
  have hsm : Smooth X.hom := by
    refine (smooth_iff_isFormallySmooth X.hom).mpr ?_
    intro A _ J hJ s (x₀ : nilOver s J ⟶ X)
    have hx₀ : a.IsInvariant (x₀ ≫ t) := (h' _).mpr ⟨x₀, rfl⟩
    have hmem : x₀ ≫ t ≫ a.inlMap ∈ (transporter a.semidirectInr a.semidirectInr).obj (op (nilOver s J)) := by
      rw [mem_transporter_iff]
      intro Z f q
      rw [mul_inv_eq_iff_eq_mul]
      have h1 := (hx₀.commute_inrMap f q).eq
      rwa [Category.assoc] at h1
    obtain ⟨⟨g, hg⟩, hg₀⟩ := isFormallySmooth_transporter hQ a.semidirectInr a.semidirectInr J hJ s ⟨_, hmem⟩
    have hcomm ⦃Z : Over S⦄ (f : Z ⟶ Over.mk s) (q : Z ⟶ Q.X) : Commute (f ≫ g) (q ≫ a.inrMap) :=
      mul_inv_eq_iff_eq_mul.mp ((mem_transporter_iff _ _ g).mp hg f q)
    obtain ⟨x, hx⟩ := (h' (g ≫ a.fstMap)).mp (isInvariant_fstMap hcomm)
    refine ⟨x, ?_⟩
    change nilIncl s J ≫ x = x₀
    have h2 : nilIncl s J ≫ g = x₀ ≫ t ≫ a.inlMap := congrArg Subtype.val hg₀
    rw [← cancel_mono t, Category.assoc, hx, ← Category.assoc, h2, Category.assoc, Category.assoc, inlMap_fstMap,
      Category.comp_id]
  exact ⟨Grp.mk X, Grp.homMk (A := Grp.mk X) (B := H) t, ht, hsm, e⟩

end Base

section Field

variable {k : Type u} [Field k] [IsAlgClosed k] {H Q : Grp (Over (Spec (.of k)))}
  (a : PresheafGroupAction (yonedaGrpObj H.X) (yonedaGrpObj Q.X))

omit [IsAlgClosed k] in
/-- The torus `Q`, as a subgroup of `H ⋊ Q`. -/
lemma isTorusSubgroup_rangeSections_semidirectInr (hQ : IsTorus Q) [Smooth Q.X.hom] :
    IsTorusSubgroup (rangeSections a.semidirectInr (Over.mk (𝟙 (Spec (.of k))))) := by
  let G := a.semidirectGrp
  let h₀ : Q ⟶ (GroupScheme.baseChange (𝟙 (Spec (.of k)))).obj G := a.semidirectInr ≫ (GroupScheme.baseChangeId G).inv
  have hsplit : IsSplitMono a.inrMap := IsSplitMono.mk' ⟨a.sndMap, inrMap_sndMap⟩
  have hiso : IsIso (GroupScheme.baseChangeId G).inv.hom.hom :=
    inferInstanceAs (IsIso ((Grp.forget _).mapIso (GroupScheme.baseChangeId G)).inv)
  have hmono : Mono h₀.hom.hom := by
    change Mono (a.inrMap ≫ (GroupScheme.baseChangeId G).inv.hom.hom)
    infer_instance
  have h1 : SubgroupSections.image (T := Over.mk (𝟙 (Spec (.of k)))) h₀ = rangeSections a.semidirectInr (Over.mk (𝟙 (Spec (.of k)))) := by
    rw [image_eq_rangeSections, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  rw [← h1]
  exact (isTorusSubgroup_image_iff (T := Over.mk (𝟙 (Spec (.of k)))) h₀ hQ.isMultiplicativeType).mpr hQ

/-- XIX 1.4 (ii) over an algebraically closed field: let `Q` be a torus acting on a smooth connected affine group `H`, and `t : I ⟶ H` a
closed subgroup whose points are the invariants `H^Q` (it exists by `exists_invariants`). Then `I` is connected. (SGA: over any base `S`,
for `H` affine over `S` with connected fibres: then `H^Q` has connected fibres. Here `S` is the spectrum of an algebraically closed
field, and the torus `Q` is asked to be smooth and connected, which every torus is.) -/
theorem connectedSpace_invariants (hQ : IsTorus Q) [Smooth Q.X.hom] [ConnectedSpace Q.X.left] [IsAffineHom H.X.hom] [Smooth H.X.hom]
    [ConnectedSpace H.X.left] {I : Grp (Over (Spec (.of k)))} (t : I ⟶ H) [IsClosedImmersion t.hom.hom.left]
    (ht : rangeFunctor t.hom.hom = a.invariants) : ConnectedSpace I.X.left := by
  let G := a.semidirectGrp
  let T : Over (Spec (.of k)) := Over.mk (𝟙 (Spec (.of k)))
  have := hQ.isMultiplicativeType.isAffineHom
  have iG1 : IsAffineHom G.X.hom := by
    have : IsAffineHom (pullback.fst H.X.hom Q.X.hom) := MorphismProperty.pullback_fst _ _ inferInstance
    change IsAffineHom (pullback.fst H.X.hom Q.X.hom ≫ H.X.hom)
    infer_instance
  have iG3 : ConnectedSpace G.X.left := connectedSpace_pullback_of_isAlgClosed_of_connectedSpace H.X.hom Q.X.hom
  have hK := isTorusSubgroup_rangeSections_semidirectInr a hQ
  -- the centralizer of `Q` in `G`
  obtain ⟨C, c, hc, hs, e⟩ := exists_centralizerScheme hK.1
  let C' : Grp (Over (Spec (.of k))) := C
  let c₁ : C' ⟶ G := c ≫ (GroupScheme.baseChangeId G).hom
  have e₁ : rangeSections c₁ T = centralizerSections (rangeSections a.semidirectInr T) := (image_eq_rangeSections c).symm.trans e
  have hc₁ : IsClosedImmersion c₁.hom.hom.left := by
    have : IsIso (GroupScheme.baseChangeId G).hom.hom.hom.left :=
      inferInstanceAs (IsIso ((Over.forget _).map ((Grp.forget _).mapIso (GroupScheme.baseChangeId G)).hom))
    have hc' : IsClosedImmersion c.hom.hom.left := hc
    exact inferInstanceAs (IsClosedImmersion (c.hom.hom.left ≫ (GroupScheme.baseChangeId G).hom.hom.hom.left))
  have hCcon : ConnectedSpace C'.X.left := connectedSpace_centralizer hK c₁ e₁
  -- a point of `G` centralizes `Q` iff it commutes with the points of `Q`
  have hcent {Z : Over (Spec (.of k))} (f : Z ⟶ T) (g : Z ⟶ G.X) :
      (∀ ⦃Z' : Over (Spec (.of k))⦄ (k' : Z' ⟶ Z) (q : Z' ⟶ Q.X), Commute (k' ≫ g) (q ≫ a.inrMap)) ↔
        ∃ y : Z ⟶ C'.X, y ≫ c₁.hom.hom = g := by
    rw [← mem_rangeSections c₁ f g, e₁, mem_centralizerSections]
    constructor
    · rintro h Z' k' _ ⟨q, rfl⟩
      exact h k' q
    · intro h Z' k' q
      exact h k' (q ≫ a.inrMap) ⟨q, rfl⟩
  let toT (Z : Over (Spec (.of k))) : Z ⟶ T := Over.homMk Z.hom (Category.comp_id _)
  -- the map `C ⟶ I`, `(h, q) ↦ h`
  have hC : a.IsInvariant (c₁.hom.hom ≫ a.fstMap) := isInvariant_fstMap ((hcent (toT C'.X) c₁.hom.hom).mpr ⟨𝟙 _, Category.id_comp _⟩)
  obtain ⟨r, hr⟩ := (mem_rangeFunctor_iff t.hom.hom _).mp (ht ▸ hC : c₁.hom.hom ≫ a.fstMap ∈ (rangeFunctor t.hom.hom).obj (op C'.X))
  -- its section `I ⟶ C`, `h ↦ (h, 1)`
  have hI : a.IsInvariant t.hom.hom := by
    have h1 : t.hom.hom ∈ (rangeFunctor t.hom.hom).obj (op I.X) := (mem_rangeFunctor_iff _ _).mpr ⟨𝟙 _, Category.id_comp _⟩
    rw [ht] at h1
    exact h1
  obtain ⟨s, hs'⟩ := (hcent (toT I.X) (t.hom.hom ≫ a.inlMap)).mp fun Z' k' q ↦ by
    simpa only [Category.assoc] using hI.commute_inrMap k' q
  have hm : Mono t.hom.hom := (Over.forget _).mono_of_mono_map (inferInstanceAs (Mono t.hom.hom.left))
  have hsr : s ≫ r = 𝟙 _ := by
    rw [← cancel_mono t.hom.hom, Category.assoc, hr, ← Category.assoc, hs', Category.assoc, inlMap_fstMap, Category.comp_id,
      Category.id_comp]
  have hsurj : Function.Surjective r.left := fun x ↦ ⟨s.left x, by
    change (s.left ≫ r.left) x = x
    rw [← Over.comp_left, hsr, Over.id_left]
    rfl⟩
  exact hsurj.connectedSpace r.left.continuous

end Field

end SGA.SGA3.ExposeXIX
