/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA3.ExposeXI.SubgroupNormalizer

/-!
# SGA 3, Exposé XI, 5.5 bis: the subgroups which are locally conjugate to a given one

Let `G` be a smooth affine group over `S`, and `K` a subgroup of multiplicative type of `G`.

* `exists_etale_lift_of_mem_range`: a point in the image of a smooth map lifts over an étale neighbourhood.
* `mem_subgroupOrbit_iff`: a subgroup of multiplicative type over `T` is conjugate to `K` locally for the étale topology iff the map from `T` to the
  scheme of these subgroups has its values in the orbit of `K`.
* `exists_subgroupConjugates_representable`: 5.5 bis. The functor of the subgroups which are conjugate to `K` locally for the étale topology is
  represented by the quotient of `G` by the normalizer of `K`.
-/

set_option backward.isDefEq.respectTransparency.types false

universe u

open CategoryTheory Limits Opposite AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
open MonObj SGA.SGA3.ExposeVIII SGA.SGA3.ExposeIX SGA.SGA3.ExposeX GroupScheme

namespace SGA.SGA3.ExposeXI

variable {S : Scheme.{u}}

/-- Let `o : X ⟶ Y` be smooth, and `f : T ⟶ Y`. If `f t` is in the image of `o`, the map `f` factors through `o` over an étale neighbourhood of `t`. -/
theorem exists_etale_lift_of_mem_range {X Y T : Over S} (o : X ⟶ Y) [Smooth o.left] (f : T ⟶ Y) (t : T.left) (ht : f.left t ∈ Set.range o.left) :
    ∃ (V : Over S) (k : V ⟶ T) (x : V ⟶ X), Etale k.left ∧ t ∈ Set.range k.left ∧ k ≫ f = x ≫ o := by
  let p : pullback f o ⟶ T := pullback.fst _ _
  have hsq := IsPullback.of_hasPullback f o
  have hsql : IsPullback (pullback.fst f o).left (pullback.snd f o).left f.left o.left := hsq.map (Over.forget S)
  have hps : Smooth p.left := MorphismProperty.of_isPullback (P := @Smooth) hsql.flip inferInstance
  obtain ⟨x, hx⟩ := ht
  obtain ⟨z, hz, -⟩ := Scheme.Pullback.exists_preimage_pullback (f := f.left) (g := o.left) t x hx.symm
  have ht : t ∈ Set.range p.left := by
    refine ⟨hsql.isoPullback.inv z, ?_⟩
    rw [← Scheme.Hom.comp_apply]
    have e : hsql.isoPullback.inv ≫ p.left = pullback.fst _ _ := hsql.isoPullback_inv_fst
    rw [e]
    exact hz
  obtain ⟨W, g, hg⟩ := exists_etaleNeighborhood_lift_of_smooth p.left t ht
  have := W.etale_toBase
  let V : Over S := Over.mk (W.toBase ≫ T.hom)
  let k : V ⟶ T := Over.homMk W.toBase rfl
  let l : V ⟶ pullback f o := Over.homMk g (by
    rw [← Over.w p, ← Category.assoc, hg]
    rfl)
  have hl : l ≫ p = k := Over.OverMorphism.ext hg
  exact ⟨V, k, l ≫ pullback.snd _ _, this, ⟨W.point, W.map_point⟩, by rw [Category.assoc, ← pullback.condition, ← hl, Category.assoc]⟩

section Orbit

variable {G : Grp (Over S)} [IsAffineHom G.X.hom] [Smooth G.X.hom] {Y : Over S} (y : (multSubgroupFunctor G).obj (op Y))
  (hy : ∀ T : Over S, Function.Bijective fun f : T ⟶ Y ↦ (multSubgroupFunctor G).map f.op y)
  {K : SubgroupSections G (𝟙_ (Over S))} (hK : IsMultSubgroup K)

/-- The subgroup `L` of `G_T` is conjugate to `K` locally for the étale topology: every point of `T` is in the image of an étale morphism `V ⟶ T` over
which `L` is a conjugate of `K`. -/
def IsEtaleLocallyConjugate (K : SubgroupSections G (𝟙_ (Over S))) {T : Over S} (L : SubgroupSections G T) : Prop :=
  ∀ t : T.left, ∃ (V : Over S) (k : V ⟶ T) (g : V ⟶ G.X), Etale k.left ∧ t ∈ Set.range k.left ∧ L.res k = conjSubgroup g (K.res (toUnit V))

/-- The image of `f : T ⟶ Y` is contained in the orbit of `K` iff the corresponding subgroup is conjugate to `K` locally for the étale topology. -/
theorem mem_subgroupOrbit_iff [LocallyOfFinitePresentation Y.hom] {T : Over S} (f : T ⟶ Y) :
    Set.range f.left ⊆ Set.range (subgroupOrbitMap y hy hK).left ↔ IsEtaleLocallyConjugate K (y.1.res f) := by
  have hs := smooth_subgroupOrbitMap y hy hK
  constructor
  · intro h t
    obtain ⟨V, k, g, hk, ht, e⟩ := exists_etale_lift_of_mem_range (subgroupOrbitMap y hy hK) f t (h ⟨t, rfl⟩)
    exact ⟨V, k, g, hk, ht, by rw [← SubgroupSections.res_comp, e, res_comp_subgroupOrbitMap]⟩
  · rintro h _ ⟨t, rfl⟩
    obtain ⟨V, k, g, -, ⟨v, rfl⟩, hg⟩ := h t
    have e : k ≫ f = g ≫ subgroupOrbitMap y hy hK := (hy V).1 (Subtype.ext (by
      change y.1.res (k ≫ f) = y.1.res (g ≫ subgroupOrbitMap y hy hK)
      rw [SubgroupSections.res_comp, hg, res_comp_subgroupOrbitMap]))
    refine ⟨g.left v, ?_⟩
    rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply]
    exact congrArg (fun q : V ⟶ Y ↦ q.left v) e.symm

include hK in
/-- XI 5.5 bis: let `K` be a subgroup of multiplicative type of a smooth affine group `G`. There is a smooth separated scheme `U` with the following
property. A subgroup `L` of multiplicative type over `T` is conjugate to `K` locally for the étale topology iff it comes from a map `T ⟶ U`, and this map
is then unique. Moreover `U` is the quotient of `G` by the normalizer of `K`: the map `π : G ⟶ U`, with value `int(g)(K)` at `g`, is smooth and
surjective, and two points have the same image iff they differ by a point of the normalizer. -/
theorem exists_subgroupConjugates_representable : ∃ (U : Over S) (w : SubgroupSections G U) (π : G.X ⟶ U), IsMultSubgroup w ∧ Smooth U.hom ∧
    IsSeparated U.hom ∧ Smooth π.left ∧ Surjective π.left ∧ w.res π = conjSubgroup (𝟙 G.X) (K.res (toUnit G.X)) ∧
    (∀ ⦃T : Over S⦄ (g g' : T ⟶ G.X), g ≫ π = g' ≫ π ↔ g⁻¹ * g' ∈ (subgroupNormalizer K).obj (op T)) ∧
    ∀ (T : Over S) (L : SubgroupSections G T), IsMultSubgroup L → ((∃! f : T ⟶ U, w.res f = L) ↔ IsEtaleLocallyConjugate K L) := by
  obtain ⟨Y, y, hy, U, π, hs, hsep, hπ, hπs, hπsurj, hπeq⟩ := exists_subgroupNormalizer_quotient hK
  have hm : Mono (openIncl U) := (Over.forget S).mono_of_mono_map (inferInstanceAs (Mono U.ι))
  have hinj {T : Over S} {f f' : T ⟶ Over.mk (U.ι ≫ Y.hom)} (e : (y.1.res (openIncl U)).res f = (y.1.res (openIncl U)).res f') : f = f' := by
    rw [← cancel_mono (openIncl U)]
    refine (hy _).1 (Subtype.ext ?_)
    change y.1.res (f ≫ openIncl U) = y.1.res (f' ≫ openIncl U)
    rw [SubgroupSections.res_comp, e, SubgroupSections.res_comp]
  have ho : π ≫ openIncl U = subgroupOrbitMap y hy hK := (hy _).1 (Subtype.ext (by
    change y.1.res (π ≫ openIncl U) = y.1.res (subgroupOrbitMap y hy hK)
    have h1 := res_comp_subgroupOrbitMap y hy hK (𝟙 G.X)
    rw [Category.id_comp] at h1
    rw [hπ, h1]))
  have hrange : Set.range (subgroupOrbitMap y hy hK).left = U := by
    have h1 : (subgroupOrbitMap y hy hK).left = π.left ≫ U.ι := (congrArg CommaMorphism.left ho).symm
    rw [h1]
    have h2 : Set.range (π.left ≫ U.ι) = U.ι '' Set.range π.left := by
      ext z
      constructor
      · rintro ⟨x, rfl⟩
        exact ⟨π.left x, ⟨x, rfl⟩, (Scheme.Hom.comp_apply _ _ _).symm⟩
      · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
        exact ⟨x, Scheme.Hom.comp_apply _ _ _⟩
    rw [h2, hπsurj.surj.range_eq, Set.image_univ]
    exact Scheme.Opens.range_ι U
  refine ⟨Over.mk (U.ι ≫ Y.hom), y.1.res (openIncl U), π, y.2.res _, inferInstanceAs (Smooth (U.ι ≫ Y.hom)), inferInstanceAs (IsSeparated (U.ι ≫ Y.hom)),
    hπs, hπsurj, ?_, hπeq, fun T L hL ↦ ?_⟩
  · rw [← SubgroupSections.res_comp, hπ]
  obtain ⟨f, hf, -⟩ := existsUnique_toSubgroupScheme y hy hL
  have hf : y.1.res f = L := hf
  rw [← hf, ← mem_subgroupOrbit_iff y hy hK f, hrange]
  constructor
  · rintro ⟨g, hg, -⟩
    have hg : (y.1.res (openIncl U)).res g = y.1.res f := hg
    have hgf : g ≫ openIncl U = f := (hy _).1 (Subtype.ext (by
      change y.1.res (g ≫ openIncl U) = y.1.res f
      rw [SubgroupSections.res_comp, hg]))
    rintro _ ⟨t, rfl⟩
    rw [← hgf]
    exact (g.left t).2
  · intro h
    obtain ⟨g, hg⟩ := exists_lift_openIncl f U fun x ↦ h ⟨x, rfl⟩
    exact ⟨g, by dsimp only; rw [← SubgroupSections.res_comp, hg], fun g' hg' ↦ hinj (hg'.trans (by rw [← SubgroupSections.res_comp, hg]))⟩

end Orbit

end SGA.SGA3.ExposeXI
