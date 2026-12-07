/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeVIII.FiniteDescent
import SGA.SGA3.ExposeXI.SubgroupPairs
import StacksFrontier.AlgebraicGeometry.Descent.MorphismProperty.LocalFiniteness

/-!
# SGA 3, Exposé XI, 4.1: charts of the functor of subgroups of multiplicative type

The situation is that of `isOpenChart_chartPair`, over an affine base `S`. A finite group `Δ` acts on `H'`. The charts `chartPair w β`, for the
automorphisms `β` of `H'` in `Δ`, cover an open part `E` of the functor of pairs.

* `IsOpenChart.existsUnique_lift`: a section which comes from an open chart near every point comes from the chart.
* `exists_subgroup_chart`: the quotient of `E` by `Δ` is an open chart of the functor of subgroups of multiplicative type.
-/

set_option backward.isDefEq.respectTransparency.types false

universe w u

open CategoryTheory Limits Opposite AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory IsLocalRing
open MonObj SGA.SGA3.ExposeVIII SGA.SGA3.ExposeIX SGA.SGA3.ExposeX GroupScheme
open SGA.SGA1.ExposeXI (fpqc)

namespace SGA.SGA3.ExposeXI

section Lift

variable {S : Scheme.{u}} {F : (Over S)ᵒᵖ ⥤ Type w}

/-- A section which comes from an open chart near every point comes from exactly one map to the chart. -/
lemma IsOpenChart.existsUnique_lift {X : Over S} {v : F.obj (op X)} (hv : IsOpenChart v) {T : Over S} (φ : F.obj (op T))
    (h : ∀ t : T.left, ∃ (T' : Over S) (f : T' ⟶ T) (g : T' ⟶ X) (t' : T'.left), f.left t' = t ∧ F.map g.op v = F.map f.op φ) :
    ∃! g : T ⟶ X, F.map g.op v = φ := by
  obtain ⟨O, g, hg, hO⟩ := hv φ
  have htop : O = ⊤ := top_unique fun t _ ↦ by
    obtain ⟨T', f, g', t', rfl, hf⟩ := h t
    obtain ⟨f', hf', -⟩ := hO f g' hf
    have h1 : f'.left ≫ O.ι = f.left := congrArg CommaMorphism.left hf'
    rw [← h1, Scheme.Hom.comp_apply]
    exact (f'.left t').2
  obtain ⟨s, hs⟩ := exists_lift_openIncl (𝟙 T) O fun t ↦ by
    rw [htop]
    trivial
  refine ⟨s ≫ g, ?_, fun g' hg' ↦ hv.hom_ext ?_⟩
  · dsimp only
    rw [← map_map_op, hg, map_map_op, hs, op_id, F.map_id]
    rfl
  · dsimp only at hg' ⊢
    rw [hg', ← map_map_op, hg, map_map_op, hs, op_id, F.map_id]
    rfl

end Lift

section Auxiliary

/-- The point `t` of an open subset, as a map from the spectrum of the residue field. -/
lemma exists_lift_residuePoint {S : Scheme.{u}} {T : Over S} {W : T.left.Opens} {t : T.left} (ht : t ∈ W) :
    ∃ c : Over.mk (T.left.fromSpecResidueField t ≫ T.hom) ⟶ Over.mk (W.ι ≫ T.hom), c ≫ openIncl W = residuePoint t :=
  exists_lift_openIncl _ W fun x ↦ by
    change T.left.fromSpecResidueField t x ∈ W
    rwa [T.left.fromSpecResidueField_apply]

variable {S : Scheme.{u}} {H' H G : Grp (Over S)}

/-- A map to a scheme which is covered by the images of open immersions factors through one of them, near every point. -/
lemma exists_opens_factor_chart {J : Type*} {X : J → Over S} {E T : Over S} (g : ∀ j, X j ⟶ E) (hg : ∀ j, IsOpenImmersion (g j).left)
    (hcov : ∀ x : E.left, ∃ j, x ∈ Set.range (g j).left) (a : T ⟶ E) (t : T.left) :
    ∃ (j : J) (W : T.left.Opens) (b : Over.mk (W.ι ≫ T.hom) ⟶ X j), t ∈ W ∧ b ≫ g j = openIncl W ≫ a := by
  obtain ⟨j, x, hx⟩ := hcov (a.left t)
  have := hg j
  let W : T.left.Opens := a.left ⁻¹ᵁ (g j).left.opensRange
  have hr : Set.range (W.ι ≫ a.left) ⊆ Set.range (g j).left := by
    rintro _ ⟨y, rfl⟩
    exact y.2
  refine ⟨j, W, Over.homMk (IsOpenImmersion.lift (g j).left (W.ι ≫ a.left) hr) ?_, ⟨x, hx⟩, Over.OverMorphism.ext (IsOpenImmersion.lift_fac _ _ _)⟩
  rw [← Over.w (g j), IsOpenImmersion.lift_fac_assoc, Category.assoc, Over.w a]
  rfl

lemma precompSections_comp {H₁ H₂ : Grp (Over S)} (a : H₁ ⟶ H₂) (b : H₂ ⟶ H) {T : Over S} (φ : HomSections H G T) :
    precompSections a (precompSections b φ) = precompSections (a ≫ b) φ := HomSections.ext_app fun Z f y ↦ by
  simp only [precompSections_app]
  exact congrArg (φ.app f) (Category.assoc _ _ _)

lemma precompSections_id {T : Over S} (φ : HomSections H G T) : precompSections (𝟙 H) φ = φ :=
  HomSections.ext_app fun _ f y ↦ congrArg (φ.app f) (Category.comp_id y)

/-- The change of the homomorphism of a pair by an automorphism of `H'`. -/
noncomputable def twistPair (e : H' ≅ H') {T : Over S} (p : (pairFunctor H' G).obj (op T)) : (pairFunctor H' G).obj (op T) :=
  mkPair (pairSubgroup p) (isMultSubgroup_pairSubgroup p) (precompSections e.hom (pairHom p)) fun _ f y ↦ pairHom_mem p f (y ≫ e.hom.hom.hom)

lemma twistPair_map (e : H' ≅ H') {T T' : Over S} (g : T' ⟶ T) (p : (pairFunctor H' G).obj (op T)) :
    (pairFunctor H' G).map g.op (twistPair e p) = twistPair e ((pairFunctor H' G).map g.op p) := rfl

lemma pairSubgroup_twistPair (e : H' ≅ H') {T : Over S} (p : (pairFunctor H' G).obj (op T)) : pairSubgroup (twistPair e p) = pairSubgroup p := rfl

lemma pairHom_twistPair (e : H' ≅ H') {T : Over S} (p : (pairFunctor H' G).obj (op T)) :
    pairHom (twistPair e p) = precompSections e.hom (pairHom p) := rfl

/-- Two homomorphisms from a group of multiplicative type, with values in the image of a monomorphism from a group of multiplicative type, are equal
near a point if they are equal at the point. -/
lemma exists_opens_res_eq_of_mem {T : Over S} (hH' : IsMultiplicativeType H') [LocallyOfFiniteType H'.X.hom] (hH : IsMultiplicativeType H)
    [LocallyOfFiniteType H.X.hom] {φ : HomSections H G T} (hφ : IsMonoSections φ) (ψ ψ' : HomSections H' G T)
    (hψ : ∀ ⦃Z : Over S⦄ (f : Z ⟶ T) (y : Z ⟶ H'.X), ψ.app f y ∈ (imageSections φ).carrier f)
    (hψ' : ∀ ⦃Z : Over S⦄ (f : Z ⟶ T) (y : Z ⟶ H'.X), ψ'.app f y ∈ (imageSections φ).carrier f) {k : Type u} [Field k]
    (q : Spec (.of k) ⟶ S) (c : Over.mk q ⟶ T) (t : T.left) (ht : c.left (closedPoint k) = t) (h : ψ.res c = ψ'.res c) :
    ∃ W : T.left.Opens, t ∈ W ∧ ψ.res (openIncl W) = ψ'.res (openIncl W) := by
  obtain ⟨κ, rfl⟩ := exists_factor_sections hφ ψ hψ
  obtain ⟨κ', rfl⟩ := exists_factor_sections hφ ψ' hψ'
  obtain ⟨W, hW, hκ⟩ := exists_opens_res_eq_of_isMultiplicativeType hH' hH κ κ' q c t ht (compSections_injective (hφ.res c) h)
  exact ⟨W, hW, by rw [res_compSections, res_compSections, hκ]⟩

end Auxiliary

section Atlas

variable {S : Scheme.{u}} {H' H G : Grp (Over S)} {M : Type u} [CommGroup M] [Group.FG M] (w : H' ⟶ H)
  {Δ : Type u} [Group Δ] (β : Δ → (H' ≅ H')) {U : Over S} (v : HomSections H G U) {E : Over S}

/-- A scheme `E` with a pair `e`, which is an open chart of the functor of pairs, and is covered by copies of `U`: the maps `m g : U ⟶ E` are open
immersions, and the pair over the copy with index `g` is the one of `chartPair w (β g)`. -/
structure PairAtlas (e : (pairFunctor H' G).obj (op E)) (m : Δ → (U ⟶ E)) : Prop where
  isOpenChart : IsOpenChart (F := pairFunctor H' G) e
  isOpenImmersion (g : Δ) : IsOpenImmersion (m g).left
  cover (x : E.left) : ∃ g, x ∈ Set.range (m g).left
  subgroup (g : Δ) : (pairSubgroup e).res (m g) = imageSections v
  hom (g : Δ) : (pairHom e).res (m g) = precompSections (β g).hom (precompSections w v)

namespace PairAtlas

variable {w β v} {e : (pairFunctor H' G).obj (op E)} {m : Δ → (U ⟶ E)} (A : PairAtlas w β v e m)
include A

omit [Group Δ] in
/-- Near every point, a map to `E` factors through one of the copies of `U`. -/
lemma factor {T : Over S} (b : T ⟶ E) (t : T.left) : ∃ (g : Δ) (W : T.left.Opens) (b' : Over.mk (W.ι ≫ T.hom) ⟶ U), t ∈ W ∧
    b' ≫ m g = openIncl W ≫ b := exists_opens_factor_chart m A.isOpenImmersion A.cover b t

omit [Group Δ] in
lemma subgroup_of_eq {T : Over S} {b : T ⟶ E} {g : Δ} {b' : T ⟶ U} (h : b' ≫ m g = b) : (pairSubgroup e).res b = imageSections (v.res b') := by
  rw [← h, SubgroupSections.res_comp, A.subgroup, res_imageSections]

omit [Group Δ] in
lemma hom_of_eq {T : Over S} {b : T ⟶ E} {g : Δ} {b' : T ⟶ U} (h : b' ≫ m g = b) :
    (pairHom e).res b = precompSections (β g).hom (precompSections w (v.res b')) := by
  rw [← h, res_comp, A.hom]
  rfl

omit [Group Δ] in
/-- The pair over a copy of `U`. -/
lemma map_eq (g : Δ) : (pairFunctor H' G).map (m g).op e = mkPair (imageSections v) (A.subgroup g ▸ (isMultSubgroup_pairSubgroup e).res (m g))
    (precompSections (β g).hom (precompSections w v)) fun _ _ y ↦ ⟨(y ≫ (β g).hom.hom.hom) ≫ w.hom.hom, rfl⟩ :=
  pair_ext (A.subgroup g) (A.hom g)

/-- The group `Δ` acts on `E`. -/
lemma exists_action (hβ1 : (β 1).hom = 𝟙 H') (hβm : ∀ g h, (β (g * h)).hom = (β h).hom ≫ (β g).hom) : ∃ ρ : Δ → (E ⟶ E), ρ 1 = 𝟙 E ∧
    (∀ g h, ρ (g * h) = ρ g ≫ ρ h) ∧ ∀ (g : Δ) {T : Over S} (a : T ⟶ E),
      (pairFunctor H' G).map (a ≫ ρ g).op e = twistPair (β g) ((pairFunctor H' G).map a.op e) := by
  have hρ (g : Δ) : ∃! r : E ⟶ E, (pairFunctor H' G).map r.op e = twistPair (β g) e := A.isOpenChart.existsUnique_lift _ fun x ↦ by
    obtain ⟨h, y, rfl⟩ := A.cover x
    refine ⟨U, m h, m (h * g), y, rfl, pair_ext ?_ ?_⟩
    · rw [twistPair_map, pairSubgroup_twistPair, pairSubgroup_map, pairSubgroup_map, A.subgroup, A.subgroup]
    · rw [twistPair_map, pairHom_twistPair, pairHom_map, pairHom_map, A.hom, A.hom, hβm, precompSections_comp, precompSections_comp,
        precompSections_comp, Category.assoc]
  choose ρ hρe hρu using hρ
  dsimp only at hρe
  have hρres (g : Δ) {T : Over S} (a : T ⟶ E) : (pairFunctor H' G).map (a ≫ ρ g).op e = twistPair (β g) ((pairFunctor H' G).map a.op e) := by
    rw [← map_map_op, hρe, twistPair_map]
  have hρ1 : ρ 1 = 𝟙 E := A.isOpenChart.hom_ext (by
    rw [hρe, map_id_op (pairFunctor H' G) (𝟙 E) rfl]
    refine pair_ext (pairSubgroup_twistPair _ _) ?_
    rw [pairHom_twistPair, hβ1, precompSections_id])
  have hρm (g h : Δ) : ρ (g * h) = ρ g ≫ ρ h := A.isOpenChart.hom_ext (by
    rw [hρe, hρres, hρe]
    refine pair_ext ?_ ?_
    · rw [pairSubgroup_twistPair, pairSubgroup_twistPair, pairSubgroup_twistPair]
    · rw [pairHom_twistPair, pairHom_twistPair, pairHom_twistPair, hβm, precompSections_comp])
  exact ⟨ρ, hρ1, hρm, hρres⟩

/-- The action is free. -/
lemma eq_one_of_comp_eq [Mono w.hom.hom] (hv : IsMonoSections v)
    (hfree : ∀ ⦃T : Over S⦄ (_ : T.left) (g : Δ), constSections (β g).hom T = constSections (𝟙 H') T → g = 1) {ρ : Δ → (E ⟶ E)}
    (hρres : ∀ (g : Δ) {T : Over S} (a : T ⟶ E), (pairFunctor H' G).map (a ≫ ρ g).op e = twistPair (β g) ((pairFunctor H' G).map a.op e))
    ⦃T : Over S⦄ (b : T ⟶ E) (t : T.left) (g : Δ) (hb : b ≫ ρ g = b) : g = 1 := by
  obtain ⟨h, W, b', ht, hb'⟩ := A.factor b t
  have h1 : precompSections (β g).hom ((pairHom e).res (openIncl W ≫ b)) = (pairHom e).res (openIncl W ≫ b) := by
    have h2 := congrArg pairHom (hρres g (openIncl W ≫ b))
    rw [Category.assoc, hb] at h2
    exact h2.symm
  have hmono : IsMonoSections ((pairHom e).res (openIncl W ≫ b)) := by
    rw [A.hom_of_eq hb']
    have : Mono (β h).hom.hom.hom := inferInstanceAs (Mono ((Grp.forget _).mapIso (β h)).hom)
    exact (((hv.res b').precomp w).precomp (β h).hom)
  refine hfree (T := Over.mk (W.ι ≫ T.hom)) ⟨t, ht⟩ g (compSections_injective hmono ?_)
  rw [compSections_constSections, compSections_constSections, h1, precompSections_id]

/-- Two points of `E` with the same subgroup are conjugate near every point. -/
lemma exists_conj (hH : IsSplitBy H M) (hβm : ∀ g h, (β (g * h)).hom = (β h).hom ≫ (β g).hom)
    (hconj : ∀ (k : Type u) [Field k] (q : Spec (.of k) ⟶ S) (φ φ' : HomSections H G (Over.mk q)), IsMonoSections φ → IsMonoSections φ' →
      imageSections φ = imageSections φ' → ∃ g : Δ, precompSections w φ = precompSections (β g).hom (precompSections w φ'))
    (hv : IsMonoSections v) (hH' : IsMultiplicativeType H') [LocallyOfFiniteType H'.X.hom] {ρ : Δ → (E ⟶ E)}
    (hρres : ∀ (g : Δ) {T : Over S} (a : T ⟶ E), (pairFunctor H' G).map (a ≫ ρ g).op e = twistPair (β g) ((pairFunctor H' G).map a.op e))
    ⦃T : Over S⦄ (b₁ b₂ : T ⟶ E) (hb : (multSubgroupFunctor G).map b₁.op e.1.1 = (multSubgroupFunctor G).map b₂.op e.1.1) (t : T.left) :
    ∃ (O : T.left.Opens) (g : Δ), t ∈ O ∧ openIncl O ≫ b₁ = openIncl O ≫ b₂ ≫ ρ g := by
  have hmH := isMultiplicativeType_of_isSplitBy hH
  have hfH : LocallyOfFiniteType H.X.hom := locallyOfFiniteType_of_isSplitBy hH
  have hb' : (pairSubgroup e).res b₁ = (pairSubgroup e).res b₂ := congrArg Subtype.val hb
  obtain ⟨g₁, W₁, a₁, ht₁, ha₁⟩ := A.factor b₁ t
  obtain ⟨g₂, W₂, a₂, ht₂, ha₂⟩ := A.factor b₂ t
  let W : T.left.Opens := W₁ ⊓ W₂
  have hW₁ : W ≤ W₁ := inf_le_left
  have hW₂ : W ≤ W₂ := inf_le_right
  let r₁ : Over.mk (W.ι ≫ T.hom) ⟶ Over.mk (W₁.ι ≫ T.hom) := Over.homMk (T.left.homOfLE hW₁) (by
    change T.left.homOfLE hW₁ ≫ W₁.ι ≫ T.hom = W.ι ≫ T.hom
    rw [Scheme.homOfLE_ι_assoc])
  let r₂ : Over.mk (W.ι ≫ T.hom) ⟶ Over.mk (W₂.ι ≫ T.hom) := Over.homMk (T.left.homOfLE hW₂) (by
    change T.left.homOfLE hW₂ ≫ W₂.ι ≫ T.hom = W.ι ≫ T.hom
    rw [Scheme.homOfLE_ι_assoc])
  have hr₁ : r₁ ≫ openIncl W₁ = openIncl W := Over.OverMorphism.ext (Scheme.homOfLE_ι _ hW₁)
  have hr₂ : r₂ ≫ openIncl W₂ = openIncl W := Over.OverMorphism.ext (Scheme.homOfLE_ι _ hW₂)
  have h₁ : (r₁ ≫ a₁) ≫ m g₁ = openIncl W ≫ b₁ := by rw [Category.assoc, ha₁, ← Category.assoc, hr₁]
  have h₂ : (r₂ ≫ a₂) ≫ m g₂ = openIncl W ≫ b₂ := by rw [Category.assoc, ha₂, ← Category.assoc, hr₂]
  have hK : imageSections (v.res (r₁ ≫ a₁)) = imageSections (v.res (r₂ ≫ a₂)) := by
    rw [← A.subgroup_of_eq h₁, ← A.subgroup_of_eq h₂, SubgroupSections.res_comp, SubgroupSections.res_comp, hb']
  let ψ₁ := (pairHom e).res (openIncl W ≫ b₁)
  let ψ₂ := (pairHom e).res (openIncl W ≫ b₂)
  have hψ₁ : ψ₁ = precompSections (β g₁).hom (precompSections w (v.res (r₁ ≫ a₁))) := A.hom_of_eq h₁
  have hψ₂ : ψ₂ = precompSections (β g₂).hom (precompSections w (v.res (r₂ ≫ a₂))) := A.hom_of_eq h₂
  -- over the residue field
  obtain ⟨c₀, hc₀⟩ := exists_lift_residuePoint (T := T) (W := W) ⟨ht₁, ht₂⟩
  obtain ⟨g₀, hg₀⟩ := hconj (T.left.residueField t) (T.left.fromSpecResidueField t ≫ T.hom) ((v.res (r₁ ≫ a₁)).res c₀) ((v.res (r₂ ≫ a₂)).res c₀)
    ((hv.res _).res _) ((hv.res _).res _) (by rw [← res_imageSections, hK, res_imageSections])
  let g : Δ := g₂⁻¹ * (g₀ * g₁)
  have hβg : (β g).hom ≫ (β g₂).hom = (β g₁).hom ≫ (β g₀).hom := by
    rw [← hβm, ← hβm, mul_inv_cancel_left]
  have hagree : ψ₁.res c₀ = (precompSections (β g).hom ψ₂).res c₀ := by
    have e1 : ψ₁.res c₀ = precompSections (β g₁).hom (precompSections w ((v.res (r₁ ≫ a₁)).res c₀)) := by
      rw [hψ₁]
      rfl
    have e2 : (precompSections (β g).hom ψ₂).res c₀ =
        precompSections (β g).hom (precompSections (β g₂).hom (precompSections w ((v.res (r₂ ≫ a₂)).res c₀))) := by
      rw [hψ₂]
      rfl
    rw [e1, e2, hg₀, precompSections_comp (β g).hom, hβg, ← precompSections_comp]
  obtain ⟨O, hO, hO'⟩ := exists_opens_res_eq_of_mem hH' hmH (hv.res (r₁ ≫ a₁)) ψ₁ (precompSections (β g).hom ψ₂)
    (fun Y f y ↦ by
      rw [hψ₁]
      exact ⟨(y ≫ (β g₁).hom.hom.hom) ≫ w.hom.hom, rfl⟩)
    (fun Y f y ↦ by
      rw [hψ₂, hK]
      exact ⟨((y ≫ (β g).hom.hom.hom) ≫ (β g₂).hom.hom.hom) ≫ w.hom.hom, rfl⟩)
    (T.left.fromSpecResidueField t ≫ T.hom) c₀ ⟨t, ht₁, ht₂⟩ (W.ι.isOpenEmbedding.injective
      ((openIncl_lift_apply hc₀ _).trans (T.left.fromSpecResidueField_apply _ _))) hagree
  -- the open subset of `T`
  let O' : T.left.Opens := W.ι ''ᵁ O
  have hOr : Set.range O'.ι ⊆ Set.range (O.ι ≫ W.ι) := by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨⟨x, hx⟩, rfl⟩
  let s : Over.mk (O'.ι ≫ T.hom) ⟶ Over.mk (O.ι ≫ W.ι ≫ T.hom) := Over.homMk (IsOpenImmersion.lift (O.ι ≫ W.ι) O'.ι hOr) (by
    have h1 := IsOpenImmersion.lift_fac (O.ι ≫ W.ι) O'.ι hOr
    change IsOpenImmersion.lift (O.ι ≫ W.ι) O'.ι hOr ≫ O.ι ≫ W.ι ≫ T.hom = _
    rw [← Category.assoc O.ι, ← Category.assoc, h1]
    rfl)
  have hs : s ≫ openIncl (T := Over.mk (W.ι ≫ T.hom)) O ≫ openIncl W = openIncl O' := Over.OverMorphism.ext (IsOpenImmersion.lift_fac _ _ _)
  refine ⟨O', g, ⟨⟨t, ht₁, ht₂⟩, hO, rfl⟩, ?_⟩
  have key : openIncl (T := Over.mk (W.ι ≫ T.hom)) O ≫ openIncl W ≫ b₁ = (openIncl (T := Over.mk (W.ι ≫ T.hom)) O ≫ openIncl W ≫ b₂) ≫ ρ g := by
    refine A.isOpenChart.hom_ext ?_
    rw [hρres]
    refine pair_ext ?_ ?_
    · rw [pairSubgroup_twistPair, pairSubgroup_map, pairSubgroup_map, ← Category.assoc, ← Category.assoc, SubgroupSections.res_comp b₁, hb',
        ← SubgroupSections.res_comp]
    · rw [pairHom_twistPair, pairHom_map, pairHom_map, res_comp, res_comp (openIncl W ≫ b₂)]
      exact hO'
  rw [← hs]
  simp only [Category.assoc] at key ⊢
  rw [key]

/-- Maps to `E` can be lifted locally, from maps to the functor of subgroups. -/
lemma exists_lift (hH : IsSplitBy H M) (hv : IsMonoSections v) (hc : ∀ g, IsOpenChart (F := pairFunctor H' G) (chartPair hH w (β g) hv))
    ⦃T T' : Over S⦄ (K : (multSubgroupFunctor G).obj (op T)) (f : T' ⟶ T) (g' : T' ⟶ E)
    (hfg : (multSubgroupFunctor G).map g'.op e.1.1 = (multSubgroupFunctor G).map f.op K) (t' : T'.left) :
    ∃ (V : Over S) (h : V ⟶ T) (x : V.left) (g : V ⟶ E), h.left x = f.left t' ∧ Flat h.left ∧ LocallyOfFinitePresentation h.left ∧
      (multSubgroupFunctor G).map g.op e.1.1 = (multSubgroupFunctor G).map h.op K := by
  let c (g : Δ) : (pairFunctor H' G).obj (op U) := chartPair hH w (β g) hv
  have hfg' : (pairSubgroup e).res g' = K.1.res f := congrArg Subtype.val hfg
  obtain ⟨g, W, b, ht, hb⟩ := A.factor g' t'
  obtain ⟨c₀, hc₀⟩ := exists_lift_residuePoint ht
  obtain ⟨V, l, φ, k', _, q', c', j, hl, hlj, hφ, hKφ, hφc⟩ := K.2.exists_etale_of_field hH (k := T'.left.residueField t')
    (T'.left.fromSpecResidueField t' ≫ T'.hom) (residuePoint t' ≫ f) (φ₀ := v.res (c₀ ≫ b)) (hv.res _) (by
      rw [SubgroupSections.res_comp, ← hfg', ← SubgroupSections.res_comp, ← hc₀, Category.assoc, ← hb, ← Category.assoc, A.subgroup_of_eq rfl])
  -- the pair over `V`
  let p : (pairFunctor H' G).obj (op V) := mkPair (K.1.res l) (K.2.res l) (precompSections (β g).hom (precompSections w φ)) fun Y f y ↦ by
    rw [hKφ]
    exact ⟨(y ≫ (β g).hom.hom.hom) ≫ w.hom.hom, rfl⟩
  have hp : (pairFunctor H' G).map (j ≫ c₀ ≫ b).op (c g) = (pairFunctor H' G).map c'.op p := by
    refine pair_ext ?_ ?_
    · change imageSections (v.res (j ≫ c₀ ≫ b)) = (K.1.res l).res c'
      rw [hKφ, res_imageSections, hφc, ← res_comp]
    · change precompSections (β g).hom (precompSections w (v.res (j ≫ c₀ ≫ b))) = precompSections (β g).hom (precompSections w (φ.res c'))
      rw [hφc, ← res_comp]
  obtain ⟨O, u, hO, hu⟩ := (hc g).exists_opens p c' (j ≫ c₀ ≫ b) hp (closedPoint k')
  refine ⟨Over.mk (O.ι ≫ V.hom), openIncl O ≫ l, ⟨_, hO⟩, u ≫ m g, ?_, ?_, ?_, Subtype.ext ?_⟩
  · change l.left (c'.left (closedPoint k')) = f.left t'
    have h1 := congrArg (fun n : Over.mk q' ⟶ T ↦ n.left (closedPoint k')) hlj
    have h2 : T'.left.fromSpecResidueField t' (j.left (closedPoint k')) = t' := T'.left.fromSpecResidueField_apply _ _
    refine h1.trans ?_
    change f.left (T'.left.fromSpecResidueField t' (j.left (closedPoint k'))) = f.left t'
    rw [h2]
  · exact inferInstanceAs (Flat (O.ι ≫ l.left))
  · exact inferInstanceAs (LocallyOfFinitePresentation (O.ι ≫ l.left))
  · change (pairSubgroup e).res (u ≫ m g) = K.1.res (openIncl O ≫ l)
    rw [SubgroupSections.res_comp, A.subgroup, SubgroupSections.res_comp]
    exact congrArg pairSubgroup hu

end PairAtlas

end Atlas

section Geometry

variable {S : Scheme.{u}} {H' H G : Grp (Over S)} {w : H' ⟶ H}
  {Δ : Type u} [Group Δ] {β : Δ → (H' ≅ H')} (hβ1 : (β 1).hom = 𝟙 H') (hβm : ∀ g h, (β (g * h)).hom = (β h).hom ≫ (β g).hom)
  {U : Over S} {v : HomSections H G U} {E : Over S} {e : (pairFunctor H' G).obj (op E)} {m : Δ → (U ⟶ E)} (A : PairAtlas w β v e m)
  {Z : Over S} (ζ : HomSections H' G Z) (hζ : ∀ (T : Over S) (φ : HomSections H' G T), ∃! f : T ⟶ Z, ζ.res f = φ)
  (i : U ⟶ Z) (hvi : precompSections w v = ζ.res i)

include A in
/-- The map from `E` to the scheme of homomorphisms `H' ⟶ G` is separated. -/
lemma PairAtlas.isSeparated_toHom [IsAffineHom G.X.hom] (a : E ⟶ Z) (ha : ζ.res a = pairHom e) : IsSeparated a.left := by
  let P : Over S := Over.mk (pullback.fst a.left a.left ≫ E.hom)
  let p₁ : P ⟶ E := Over.homMk (pullback.fst a.left a.left) rfl
  let p₂ : P ⟶ E := Over.homMk (pullback.snd a.left a.left) (by
    change pullback.snd a.left a.left ≫ E.hom = pullback.fst a.left a.left ≫ E.hom
    rw [← Over.w a, pullback.condition_assoc])
  have hp : p₁ ≫ a = p₂ ≫ a := Over.OverMorphism.ext pullback.condition
  obtain ⟨C, d, hd, hC⟩ := exists_closed_eq ((isMultSubgroup_pairSubgroup e).res p₁) ((isMultSubgroup_pairSubgroup e).res p₂)
  have hdp : d ≫ p₁ = d ≫ p₂ := A.isOpenChart.hom_ext (pair_ext (by
    rw [pairSubgroup_map, pairSubgroup_map, SubgroupSections.res_comp, SubgroupSections.res_comp]
    exact (hC d).mpr ⟨𝟙 _, Category.id_comp _⟩) (by
    rw [pairHom_map, pairHom_map, ← ha, ← res_comp, ← res_comp, Category.assoc, Category.assoc, hp]))
  let δ : E ⟶ P := Over.homMk (pullback.lift (𝟙 _) (𝟙 _) rfl) (by
    change pullback.lift _ _ _ ≫ pullback.fst _ _ ≫ E.hom = E.hom
    rw [pullback.lift_fst_assoc, Category.id_comp])
  have hδ1 : δ ≫ p₁ = 𝟙 E := Over.OverMorphism.ext (pullback.lift_fst _ _ _)
  have hδ2 : δ ≫ p₂ = 𝟙 E := Over.OverMorphism.ext (pullback.lift_snd _ _ _)
  obtain ⟨l, hl⟩ := (hC δ).mp (by rw [← SubgroupSections.res_comp, ← SubgroupSections.res_comp, hδ1, hδ2])
  have hdm : Mono d := (Over.forget S).mono_of_mono_map (inferInstanceAs (Mono d.left))
  have h1 : l ≫ d ≫ p₁ = 𝟙 E := by rw [reassoc_of% hl, hδ1]
  have h2 : (d ≫ p₁) ≫ l = 𝟙 C := by
    rw [← cancel_mono d, Category.assoc, hl, Category.id_comp]
    refine Over.OverMorphism.ext (pullback.hom_ext ?_ ?_)
    · have e1 : (d ≫ p₁) ≫ δ ≫ p₁ = d ≫ p₁ := by rw [hδ1, Category.comp_id]
      have e2 := congrArg CommaMorphism.left e1
      simpa using! e2
    · have e1 : (d ≫ p₁) ≫ δ ≫ p₂ = d ≫ p₂ := by rw [hδ2, Category.comp_id, hdp]
      have e2 := congrArg CommaMorphism.left e1
      simpa using! e2
  have hli : IsIso l.left := ⟨(d ≫ p₁).left, congrArg CommaMorphism.left h1, congrArg CommaMorphism.left h2⟩
  refine ⟨?_⟩
  have e1 : pullback.diagonal a.left = l.left ≫ d.left := by
    have h4 : δ.left = l.left ≫ d.left := (congrArg CommaMorphism.left hl).symm
    rw [← h4]
    rfl
  rw [e1]
  infer_instance

include hβ1 hβm A hζ hvi in
/-- The map from `E` to the scheme of homomorphisms `H' ⟶ G` is étale. -/
lemma PairAtlas.exists_etale_toHom [IsOpenImmersion i.left] : ∃ a : E ⟶ Z, ζ.res a = pairHom e ∧ Etale a.left := by
  -- the map to `Z` is a local isomorphism
  obtain ⟨a, ha, -⟩ := hζ E (pairHom e)
  choose α hα hαu using fun g : Δ ↦ hζ Z (precompSections (β g).hom ζ)
  dsimp only at ha hα
  have hαα (g : Δ) : α g ≫ α g⁻¹ = 𝟙 Z := (hζ Z ζ).unique (by
    rw [res_comp, hα, res_precompSections, hα, precompSections_comp, ← hβm, mul_inv_cancel, hβ1, precompSections_id]) (res_id ζ)
  have hαi (g : Δ) : IsIso (α g).left := by
    have h1 := hαα g⁻¹
    rw [inv_inv] at h1
    exact ⟨(α g⁻¹).left, congrArg CommaMorphism.left (hαα g), congrArg CommaMorphism.left h1⟩
  have hma (g : Δ) : m g ≫ a = i ≫ α g := (hζ U (precompSections (β g).hom (precompSections w v))).unique (by
    rw [res_comp, ha, A.hom]) (by rw [res_comp, hα, res_precompSections, hvi])
  have hmo := A.isOpenImmersion
  have hcover : ⨆ g, (m g).left.opensRange = ⊤ := top_unique fun x _ ↦ by
    obtain ⟨g, hg⟩ := A.cover x
    exact TopologicalSpace.Opens.mem_iSup.mpr ⟨g, hg⟩
  have het : Etale a.left := by
    refine (IsZariskiLocalAtSource.iff_of_iSup_eq_top (P := @Etale) _ hcover).mpr fun g ↦ ?_
    have h1 : (m g).left.opensRange.ι ≫ a.left = (m g).left.isoOpensRange.inv ≫ i.left ≫ (α g).left := by
      rw [← Scheme.Hom.isoOpensRange_inv_comp, Category.assoc]
      exact congrArg ((m g).left.isoOpensRange.inv ≫ ·) (congrArg CommaMorphism.left (hma g))
    rw [h1]
    infer_instance
  exact ⟨a, ha, het⟩

include hβ1 hβm A hζ hvi in
/-- The scheme `E` is quasi-affine and of finite presentation over `S`. -/
lemma PairAtlas.isQuasiAffine [Finite Δ] [IsOpenImmersion i.left] [IsAffineHom G.X.hom] [IsAffine Z.left] [LocallyOfFinitePresentation Z.hom]
    [CompactSpace U.left] : E.left.IsQuasiAffine ∧ LocallyOfFinitePresentation E.hom := by
  obtain ⟨a, ha, het⟩ := A.exists_etale_toHom hβ1 hβm ζ hζ i hvi
  have hsep := A.isSeparated_toHom ζ a ha
  have hcomp : CompactSpace E.left := by
    refine ⟨?_⟩
    have h1 : (Set.univ : Set E.left) = ⋃ g : Δ, Set.range (m g).left := (Set.eq_univ_of_forall fun x ↦ Set.mem_iUnion.mpr (A.cover x)).symm
    rw [h1]
    exact isCompact_iUnion fun g ↦ isCompact_range (m g).left.continuous
  -- so every orbit lies in an affine open subset
  have hqc : QuasiCompact a.left := (quasiCompact_iff_compactSpace a.left).mpr hcomp
  have hqa : E.left.IsQuasiAffine := SGA.SGA1.ExposeVIII.isQuasiAffine_of_quasiFinite a.left
  have hlfpE : LocallyOfFinitePresentation E.hom := by
    rw [← Over.w a]
    infer_instance
  exact ⟨hqa, hlfpE⟩

end Geometry

section Main

variable {S : Scheme.{u}} {H' H G : Grp (Over S)} {M : Type u} [CommGroup M] [Group.FG M] (hH : IsSplitBy H M) (w : H' ⟶ H) [Mono w.hom.hom]
  {Δ : Type u} [Group Δ] [Finite Δ] (β : Δ → (H' ≅ H')) (hβ1 : (β 1).hom = 𝟙 H') (hβm : ∀ g h, (β (g * h)).hom = (β h).hom ≫ (β g).hom)
  (hfree : ∀ ⦃T : Over S⦄ (_ : T.left) (g : Δ), constSections (β g).hom T = constSections (𝟙 H') T → g = 1)
  (hconj : ∀ (k : Type u) [Field k] (q : Spec (.of k) ⟶ S) (φ φ' : HomSections H G (Over.mk q)), IsMonoSections φ → IsMonoSections φ' →
    imageSections φ = imageSections φ' → ∃ g : Δ, precompSections w φ = precompSections (β g).hom (precompSections w φ'))
  {U : Over S} {v : HomSections H G U} (hv : IsMonoSections v)
  (hH' : IsMultiplicativeType H') [LocallyOfFiniteType H'.X.hom] [Smooth G.X.hom] [IsAffineHom G.X.hom]
  {Z : Over S} (ζ : HomSections H' G Z) (hζ : ∀ (T : Over S) (φ : HomSections H' G T), ∃! f : T ⟶ Z, ζ.res f = φ)
  (i : U ⟶ Z) [IsOpenImmersion i.left] (hvi : precompSections w v = ζ.res i) (hcen : ∀ x, CentralizersAgreeAt w v x)

include hβ1 hβm hfree hconj hH hv hH' hζ hvi hcen in
/-- In the situation of `isOpenChart_chartPair`, over an affine base, there is an open chart `Q` of the functor of subgroups of multiplicative type of
`G` with a map `U ⟶ Q`, such that the image of `v` is the inverse image of the universal subgroup over `Q`. -/
theorem exists_subgroup_chart [IsAffine S] [IsAffine Z.left] [LocallyOfFinitePresentation Z.hom] [CompactSpace U.left] :
    ∃ (Q : Over S) (k : (multSubgroupFunctor G).obj (op Q)) (p : U ⟶ Q), IsOpenChart (F := multSubgroupFunctor G) k ∧
      LocallyOfFinitePresentation Q.hom ∧ k.1.res p = imageSections v := by
  have hmH := isMultiplicativeType_of_isSplitBy hH
  have hfH : LocallyOfFiniteType H.X.hom := locallyOfFiniteType_of_isSplitBy hH
  have hft : LocallyOfFiniteType G.X.hom := inferInstance
  -- the open part `E` of the functor of pairs
  let c (g : Δ) : (pairFunctor H' G).obj (op U) := chartPair hH w (β g) hv
  have hc (g : Δ) : IsOpenChart (F := pairFunctor H' G) (c g) := isOpenChart_chartPair hH w (β g) hv hH' ζ hζ i hvi hcen
  obtain ⟨E, e, he, hgE, hcovE⟩ := exists_union_chart (X := fun _ : Δ ↦ U) (v := c) isSheaf_pairFunctor hc
  choose m hmo hme using hgE
  have A : PairAtlas w β v e m :=
    { isOpenChart := he
      isOpenImmersion := hmo
      cover x := by
        obtain ⟨g, g₀, x₀, hx₀, hg₀⟩ := hcovE x
        obtain rfl : g₀ = m g := he.hom_ext (hg₀.trans (hme g).symm)
        exact ⟨g, x₀, hx₀⟩
      subgroup g := congrArg pairSubgroup (hme g)
      hom g := congrArg pairHom (hme g) }
  obtain ⟨ρ, hρ1, hρm, hρres⟩ := A.exists_action hβ1 hβm
  obtain ⟨hqa, hlfpE⟩ := A.isQuasiAffine hβ1 hβm ζ hζ i hvi
  have hadm : SGA.SGA1.ExposeV.IsAdmissible fun g ↦ (ρ g).left := by
    refine (SGA.SGA1.ExposeV.isAdmissible_iff_forall_exists_isAffineOpen_orbit
      ⟨by rw [hρ1]; rfl, fun g h ↦ by rw [hρm]; rfl⟩).mpr fun x ↦ ?_
    obtain ⟨V, hV, hxV⟩ := SGA.SGA1.ExposeV.exists_isAffineOpen_superset_of_finite (Set.finite_range fun g : Δ ↦ (ρ g).left x)
    exact ⟨V, hV, fun g ↦ hxV ⟨g, rfl⟩⟩
  have hρe (g : Δ) : (pairSubgroup e).res (ρ g) = pairSubgroup e := by
    have h1 := congrArg pairSubgroup (hρres g (𝟙 E))
    rw [Category.id_comp, op_id, CategoryTheory.Functor.map_id] at h1
    exact h1
  obtain ⟨Q, q, k, hfin, hqet, hqs, hqk, hk⟩ := exists_quotient_chart (F := multSubgroupFunctor G) isSheaf_multSubgroupFunctor hρ1 hρm hadm (A.eq_one_of_comp_eq hv hfree hρres) e.1.1
    (fun g ↦ Subtype.ext (hρe g)) (A.exists_conj hH hβm hconj hv hH' hρres) (A.exists_lift hH hv hc)
  refine ⟨Q, k, m 1 ≫ q, hk, ?_, ?_⟩
  · have h1 : LocallyOfFinitePresentation (q.left ≫ Q.hom) := by
      rw [Over.w q]
      exact hlfpE
    exact locallyOfFinitePresentation_of_comp_of_fppf q.left Q.hom
  · rw [SubgroupSections.res_comp]
    have h1 : k.1.res q = pairSubgroup e := congrArg Subtype.val hqk
    rw [h1, A.subgroup]

end Main

end SGA.SGA3.ExposeXI
