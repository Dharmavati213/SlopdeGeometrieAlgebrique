/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA3.ExposeXII.CartanSubgroups

/-!
# SGA 3, Exposé XII, 1.4, 1.5 and 3.3: base change, and the scheme of the Cartan subgroups

Let `G` be a smooth affine group over `S`, and `q : S' ⟶ S` a morphism. A subgroup of the base change `G_{S'}` over an `S'`-scheme `T` is the same as a
subgroup of `G` over `T`, regarded as an `S`-scheme (`pullSubgroup`).

* `hasTypeAt_pullSubgroup_iff`, `maximal_pullSubgroup_iff`, `isMaximalTorus_pullSubgroup_iff`: this does not change types, nor maximal tori.
* `reductiveRank_baseChange`: 1.5. The reductive rank of `G_{S'}` at `s'` is the reductive rank of `G` at `q(s')`.
* `IsCartanSections D`: 3.1 over a scheme `T` over `S`. `existsUnique_maximalTorus_of_isCartanSections`: 3.2 over `T`.
* `exists_cartanScheme`: 3.3. If the reductive rank is locally constant, the functor of the Cartan subgroups is represented by the scheme of the
  maximal tori.
-/

set_option backward.isDefEq.respectTransparency.types false

universe u

open CategoryTheory Limits Opposite AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory IsLocalRing
open MonObj SGA.SGA3.ExposeVIII SGA.SGA3.ExposeIX SGA.SGA3.ExposeX SGA.SGA3.ExposeXI GroupScheme

namespace SGA.SGA3.ExposeXII

variable {S S' : Scheme.{u}} (q : S' ⟶ S) {G : Grp (Over S)} {T : Over S'}

section Dictionary

lemma pullSubgroup_le_iff {K L : SubgroupSections ((GroupScheme.baseChange q).obj G) T} : pullSubgroup q K ≤ pullSubgroup q L ↔ K ≤ L := by
  refine ⟨fun h Z t x hx ↦ ?_, fun h Z f x hx ↦ h (upHom q f) hx⟩
  rw [← mem_pullSubgroup_map] at hx ⊢
  exact h _ hx

lemma pullSubgroup_push (N : SubgroupSections G ((Over.map q).obj T)) : pullSubgroup q (pushSubgroup q (𝟙 _) N) = N := by
  rw [pullSubgroup_pushSubgroup, SubgroupSections.res_id]

lemma HasTypeAt.pullSubgroup {M : Type u} [CommGroup M] {K : SubgroupSections ((GroupScheme.baseChange q).obj G) T} {t : T.left} (h : HasTypeAt K t M) :
    HasTypeAt (T := (Over.map q).obj T) (pullSubgroup q K) t M := by
  obtain ⟨k, _, p, c, φ, hc, hφ, e⟩ := h
  let i : (GroupScheme.baseChange q).obj (Grp.mk (diagonalizableGroup S M)) ≅ Grp.mk (diagonalizableGroup S' M) := baseChangeDiagonalizableGroupIso q
  have hmi : Mono i.hom.hom.hom := inferInstanceAs (Mono ((Grp.forget _).mapIso i).hom)
  refine ⟨k, inferInstance, p ≫ q, (Over.map q).map c, pullSections q (precompSections i.hom φ), hc, (hφ.precomp i.hom).pull q, ?_⟩
  rw [← pullSubgroup_imageSections, imageSections_precomp_iso, ← e]
  exact res_pullSubgroup q K c

/-- The type of a subgroup of the base change. -/
lemma hasTypeAt_pullSubgroup_iff {M : Type u} [CommGroup M] [Group.FG M] {K : SubgroupSections ((GroupScheme.baseChange q).obj G) T}
    (hK : IsMultSubgroup K) (t : T.left) : HasTypeAt (T := (Over.map q).obj T) (pullSubgroup q K) t M ↔ HasTypeAt K t M := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.pullSubgroup q⟩
  obtain ⟨N, _, _, hN⟩ := hK.exists_hasTypeAt t
  obtain ⟨e⟩ := (hN.pullSubgroup q).unique h
  exact hN.of_mulEquiv e

variable [IsAffineHom G.X.hom] [Smooth G.X.hom]

lemma isMultSubgroup_pullSubgroup_iff {K : SubgroupSections ((GroupScheme.baseChange q).obj G) T} :
    IsMultSubgroup (pullSubgroup q K) ↔ IsMultSubgroup K := by
  refine ⟨fun h ↦ ?_, fun h ↦ IsMultSubgroup.pull q h⟩
  have h1 := IsMultSubgroup.push q (𝟙 _) h
  rwa [pushSubgroup_pullSubgroup] at h1

lemma isTorusSubgroup_pullSubgroup_iff {K : SubgroupSections ((GroupScheme.baseChange q).obj G) T} :
    IsTorusSubgroup (pullSubgroup q K) ↔ IsTorusSubgroup K := by
  constructor
  · intro h
    have hK := (isMultSubgroup_pullSubgroup_iff q).mp h.1
    exact ⟨hK, fun t ↦ (h.2 t).imp fun _ hr ↦ (hasTypeAt_pullSubgroup_iff q hK t).mp hr⟩
  · intro h
    exact ⟨IsMultSubgroup.pull q h.1, fun t ↦ (h.2 t).imp fun _ hr ↦ hr.pullSubgroup q⟩

/-- Maximal subtori of the base change. -/
lemma maximal_pullSubgroup_iff {K : SubgroupSections ((GroupScheme.baseChange q).obj G) T} :
    Maximal IsTorusSubgroup (pullSubgroup q K) ↔ Maximal IsTorusSubgroup K := by
  constructor
  · refine fun h ↦ ⟨(isTorusSubgroup_pullSubgroup_iff q).mp h.1, fun L hL hle ↦ ?_⟩
    exact (pullSubgroup_le_iff q).mp (h.2 ((isTorusSubgroup_pullSubgroup_iff q).mpr hL) ((pullSubgroup_le_iff q).mpr hle))
  · refine fun h ↦ ⟨(isTorusSubgroup_pullSubgroup_iff q).mpr h.1, fun N hN hle ↦ ?_⟩
    rw [← pullSubgroup_push q N] at hN hle ⊢
    exact (pullSubgroup_le_iff q).mpr (h.2 ((isTorusSubgroup_pullSubgroup_iff q).mp hN) ((pullSubgroup_le_iff q).mp hle))

instance isAffineHom_baseChange : IsAffineHom ((GroupScheme.baseChange q).obj G).X.hom :=
  MorphismProperty.pullback_snd (P := @IsAffineHom) G.X.hom q inferInstance

instance smooth_baseChange : Smooth ((GroupScheme.baseChange q).obj G).X.hom := inferInstanceAs (Smooth (pullback.snd G.X.hom q))

/-- XII 1.4: maximal tori of the base change. -/
theorem isMaximalTorus_pullSubgroup_iff {K : SubgroupSections ((GroupScheme.baseChange q).obj G) T} :
    IsMaximalTorus (pullSubgroup q K) ↔ IsMaximalTorus K := by
  -- it is enough to look at one geometric point over each point
  have key (t : T.left) : Maximal IsTorusSubgroup ((pullSubgroup q K).res ((Over.map q).map
      (Over.homMk (geomPointOver t) rfl : Over.mk (geomPointOver t ≫ T.hom) ⟶ T))) ↔
        Maximal IsTorusSubgroup (K.res (Over.homMk (geomPointOver t) rfl : Over.mk (geomPointOver t ≫ T.hom) ⟶ T)) := by
    rw [res_pullSubgroup]
    exact maximal_pullSubgroup_iff q
  constructor
  · intro h
    refine isMaximalTorus_iff.mpr ⟨(isTorusSubgroup_pullSubgroup_iff q).mp h.1, fun t ↦ ⟨_, inferInstance, inferInstance, _,
      Over.homMk (geomPointOver t) rfl, geomPointOver_apply t, (key t).mp ?_⟩⟩
    exact h.2 _ ((geomPointOver t ≫ T.hom) ≫ q) ((Over.map q).map (Over.homMk (geomPointOver t) rfl : Over.mk (geomPointOver t ≫ T.hom) ⟶ T))
  · intro h
    refine isMaximalTorus_iff.mpr ⟨(isTorusSubgroup_pullSubgroup_iff q).mpr h.1, fun (t : T.left) ↦ ⟨_, inferInstance, inferInstance,
      (geomPointOver t ≫ T.hom) ≫ q, (Over.map q).map (Over.homMk (geomPointOver t) rfl : Over.mk (geomPointOver t ≫ T.hom) ⟶ T),
      geomPointOver_apply t, (key t).mpr ?_⟩⟩
    exact h.2 _ _ _

/-- The subtori of the fibres of the base change. -/
lemma hasTorusOfRank_baseChange_iff (s' : S') (r : ℕ) : HasTorusOfRank ((GroupScheme.baseChange q).obj G) s' r ↔ HasTorusOfRank G (q s') r := by
  constructor
  · rintro ⟨k, _, p, L, rfl, hL, hr⟩
    refine ⟨k, inferInstance, p ≫ q, pullSubgroup q L, Scheme.Hom.comp_apply _ _ _, IsMultSubgroup.pull q hL, ?_⟩
    exact HasTypeAt.pullSubgroup q hr
  · intro h
    have h1 : (geomPointOver s' ≫ q) (closedPoint _) = q s' := by
      rw [Scheme.Hom.comp_apply, geomPointOver_apply]
    obtain ⟨L, hL, hr⟩ := h.exists_subtorus (geomPointOver s' ≫ q) h1
    let L₀ : SubgroupSections G ((Over.map q).obj (Over.mk (geomPointOver s'))) := L
    have hm : IsMultSubgroup (pushSubgroup q (𝟙 _) L₀) := IsMultSubgroup.push q (𝟙 _) hL.1
    refine ⟨_, inferInstance, geomPointOver s', pushSubgroup q (𝟙 _) L₀, geomPointOver_apply s', hm, ?_⟩
    refine (hasTypeAt_pullSubgroup_iff q hm _).mp ?_
    rw [pullSubgroup_push]
    exact hr

/-- XII 1.5: the reductive rank is invariant under base change. -/
theorem reductiveRank_baseChange (s' : S') : reductiveRank ((GroupScheme.baseChange q).obj G) s' = reductiveRank G (q s') := by
  have h : {r | HasTorusOfRank ((GroupScheme.baseChange q).obj G) s' r} = {r | HasTorusOfRank G (q s') r} :=
    Set.ext fun r ↦ hasTorusOfRank_baseChange_iff q s' r
  rw [reductiveRank, h]
  rfl

omit [IsAffineHom G.X.hom] [Smooth G.X.hom] in
/-- The centralizer of a subgroup of the base change. -/
lemma pullSubgroup_centralizerSections (K : SubgroupSections ((GroupScheme.baseChange q).obj G) T) :
    pullSubgroup q (centralizerSections K) = centralizerSections (pullSubgroup q K) := by
  -- compare the points with values in `S'`-schemes
  have key (L : SubgroupSections G ((Over.map q).obj T)) : pushSubgroup q (𝟙 _) (centralizerSections L) = centralizerSections (pushSubgroup q (𝟙 _) L) := by
    refine SubgroupSections.ext_mem fun Z t x ↦ ?_
    rw [mem_pushSubgroup, mem_centralizerSections, mem_centralizerSections, Category.comp_id]
    constructor
    · intro h Z' k y hy
      rw [mem_pushSubgroup, Category.comp_id, Functor.map_comp] at hy
      have h1 := h ((Over.map q).map k) _ hy
      rw [← GroupScheme.pointsMulEquiv_comp] at h1
      refine (GroupScheme.pointsMulEquiv q G.X Z').injective ?_
      exact (map_mul (GroupScheme.pointsMulEquiv q G.X Z') (k ≫ x) y).trans (h1.eq.trans (map_mul (GroupScheme.pointsMulEquiv q G.X Z') y (k ≫ x)).symm)
    · intro h W k y hy
      let W' : Over S' := Over.mk (k.left ≫ Z.hom)
      let k' : W' ⟶ Z := Over.homMk k.left rfl
      let e : (Over.map q).obj W' ≅ W := Over.isoMk (Iso.refl _) ((Category.id_comp _).trans (by
        rw [← Over.w k]
        exact (Category.assoc _ _ _).symm))
      have he : (Over.map q).map k' = e.hom ≫ k := Over.OverMorphism.ext (Category.id_comp _).symm
      let y' : W' ⟶ ((GroupScheme.baseChange q).obj G).X := (GroupScheme.pointsMulEquiv q G.X W').symm (e.hom ≫ y)
      have hy' : GroupScheme.pointsMulEquiv q G.X W' y' = e.hom ≫ y := MulEquiv.apply_symm_apply _ _
      have h1 := h k' y' (by
        rw [mem_pushSubgroup, hy', Category.comp_id, Functor.map_comp, he, Category.assoc]
        exact (mem_carrier_iso L e _ _).mpr hy)
      have h2 : (GroupScheme.pointsMulEquiv q G.X W') (k' ≫ x) = e.hom ≫ k ≫ GroupScheme.pointsMulEquiv q G.X Z x := by
        refine (GroupScheme.pointsMulEquiv_comp q G.X k' x).trans ?_
        rw [he, Category.assoc]
      have h3 := congrArg (GroupScheme.pointsMulEquiv q G.X W') h1.eq
      have h4 := (map_mul (GroupScheme.pointsMulEquiv q G.X W') (k' ≫ x) y').symm.trans (h3.trans (map_mul (GroupScheme.pointsMulEquiv q G.X W') y' (k' ≫ x)))
      have h5 := (congrArg₂ (· * ·) h2 hy').symm.trans (h4.trans (congrArg₂ (· * ·) hy' h2))
      refine (cancel_epi e.hom).mp ?_
      exact (MonObj.comp_mul _ _ _).trans (h5.trans (MonObj.comp_mul _ _ _).symm)
  have h1 := key (pullSubgroup q K)
  rw [pushSubgroup_pullSubgroup] at h1
  rw [← h1, pullSubgroup_push]

end Dictionary

section Cartan

variable {T : Over S}

/-- A subgroup of the base change `G_T`, as a subgroup of `G`. -/
lemma pullSubgroup_rangeSections {C : Grp (Over T.left)} (c : C ⟶ (GroupScheme.baseChange T.hom).obj G) (X : Over T.left) :
    pullSubgroup T.hom (rangeSections c X) = (SubgroupSections.image c).res (mapHom X) := SubgroupSections.ext_mem fun Z f x ↦ by
  rw [mem_pullSubgroup, SubgroupSections.mem_res, SubgroupSections.mem_image, mem_rangeSections]
  have hf : (f ≫ mapHom X).left = f.left ≫ X.hom := rfl
  have h1 : (upPoints T.hom f x : upOver T.hom f ⟶ ((GroupScheme.baseChange T.hom).obj G).X) = leftPoints G (f ≫ mapHom X) x := by
    refine (GroupScheme.pointsMulEquiv T.hom G.X _).injective ?_
    refine (pointsMulEquiv_upPoints T.hom f x).trans (Eq.trans ?_ (pointsMulEquiv_leftPoints (f ≫ mapHom X) x).symm)
    exact congrArg (· ≫ x) (Over.OverMorphism.ext rfl)
  rw [h1]
  rfl

variable [IsAffineHom G.X.hom] [Smooth G.X.hom]

/-- XII 3.1, over a scheme `T` over `S`: the subgroup functor `D` of `G_T` is a Cartan subgroup: it is a closed smooth subgroup scheme whose geometric fibres
are the centralizers of maximal subtori. (SGA does not ask that it is closed, see `IsCartanSubgroup`.) -/
def IsCartanSections (D : SubgroupSections G T) : Prop :=
  (∃ (C : Grp (Over T.left)) (c : C ⟶ (GroupScheme.baseChange T.hom).obj G), IsClosedImmersion c.hom.hom.left ∧ Smooth C.X.hom ∧
    SubgroupSections.image c = D) ∧ ∀ (Ω : Type u) [Field Ω] [IsAlgClosed Ω] (q : Spec (.of Ω) ⟶ S) (a : Over.mk q ⟶ T),
      ∃ L : SubgroupSections G (Over.mk q), Maximal IsTorusSubgroup L ∧ D.res a = centralizerSections L

/-- XII 3.2: the centralizer of a maximal torus is a Cartan subgroup. -/
theorem IsMaximalTorus.isCartanSections {K : SubgroupSections G T} (hK : IsMaximalTorus K) : IsCartanSections (centralizerSections K) := by
  obtain ⟨C, c, hc, hs, e⟩ := exists_centralizerScheme hK.1.1
  exact ⟨⟨C, c, hc, hs, e⟩, fun Ω _ _ q a ↦ ⟨K.res a, hK.2 Ω q a, res_centralizerSections a⟩⟩

/-- XII 3.2 over a scheme `T` over `S`: let `G` be a smooth affine group over `S` whose reductive rank is locally constant. Every Cartan subgroup of `G_T` is
the centralizer of exactly one maximal torus of `G_T`. (This uses Borel's theorem.) -/
theorem existsUnique_maximalTorus_of_isCartanSections (hB : MaximalToriConjugateStatement.{u}) (hr : IsLocallyConstant (reductiveRank G))
    {D : SubgroupSections G T} (hD : IsCartanSections D) : ∃! K : SubgroupSections G T, IsMaximalTorus K ∧ D = centralizerSections K := by
  obtain ⟨⟨C, c, hc, hs, rfl⟩, hgeom⟩ := hD
  -- `C` is a Cartan subgroup of the base change
  have hcartan : IsCartanSubgroup c := ⟨hc, hs, fun Ω _ _ p ↦ by
    obtain ⟨L, hL, e⟩ := hgeom Ω (p ≫ T.hom) (Over.homMk p rfl)
    let L₀ : SubgroupSections G ((Over.map T.hom).obj (Over.mk p)) := L
    have hL₀ : pullSubgroup T.hom (pushSubgroup T.hom (𝟙 _) L₀) = L₀ := pullSubgroup_push T.hom L₀
    refine ⟨pushSubgroup T.hom (𝟙 _) L₀, (maximal_pullSubgroup_iff T.hom).mp (by rwa [hL₀]), pullSubgroup_injective T.hom ?_⟩
    rw [pullSubgroup_rangeSections, pullSubgroup_centralizerSections, hL₀]
    exact e⟩
  have hr' : IsLocallyConstant (reductiveRank ((GroupScheme.baseChange T.hom).obj G)) := by
    have h1 : reductiveRank ((GroupScheme.baseChange T.hom).obj G) = reductiveRank G ∘ T.hom := funext fun t ↦ reductiveRank_baseChange T.hom t
    rw [h1]
    exact hr.comp_continuous T.hom.continuous
  obtain ⟨K', ⟨hK', e'⟩, -⟩ := hcartan.existsUnique_maximalTorus hB hr'
  let d := unitToOver T
  have hK : IsMaximalTorus ((pullSubgroup T.hom K').res d.inv) := ((isMaximalTorus_pullSubgroup_iff T.hom).mpr hK').res d.inv
  have hDK : SubgroupSections.image c = centralizerSections ((pullSubgroup T.hom K').res d.inv) := by
    rw [← res_centralizerSections, ← pullSubgroup_centralizerSections, ← e', pullSubgroup_rangeSections, ← SubgroupSections.res_comp]
    have h1 : d.inv ≫ mapHom (Over.mk (𝟙 T.left)) = 𝟙 T := Over.OverMorphism.ext (Category.id_comp _)
    rw [h1, SubgroupSections.res_id]
  exact ⟨_, ⟨hK, hDK⟩, fun K hK₁ ↦ centralizerSections_injective hK₁.1 hK (hK₁.2.symm.trans hDK)⟩

variable (G) in
/-- XII 3.3: let `G` be a smooth affine group over `S` whose reductive rank is locally constant. The functor of the Cartan subgroups of `G` is represented by
a scheme `Z` which is smooth, separated and of finite type over `S`: the scheme of the maximal tori (1.10). There is a maximal torus `z` over `Z` such that
every Cartan subgroup over `T` is the restriction of the centralizer of `z` along exactly one map `T ⟶ Z`. (This uses Borel's theorem. Cartan subgroups are
closed here, see `IsCartanSubgroup`.) -/
theorem exists_cartanScheme (hB : MaximalToriConjugateStatement.{u}) (hr : IsLocallyConstant (reductiveRank G)) :
    ∃ (Z : Over S) (z : SubgroupSections G Z), Smooth Z.hom ∧ IsSeparated Z.hom ∧ QuasiCompact Z.hom ∧ IsMaximalTorus z ∧
      IsCartanSections (centralizerSections z) ∧
      (∀ ⦃T : Over S⦄ (K : SubgroupSections G T), IsMaximalTorus K → ∃! f : T ⟶ Z, z.res f = K) ∧
      ∀ ⦃T : Over S⦄ (D : SubgroupSections G T), IsCartanSections D → ∃! f : T ⟶ Z, (centralizerSections z).res f = D := by
  obtain ⟨Z, z, hs, hsep, hqc, hz, hrep⟩ := exists_maximalTorusScheme G hB hr
  refine ⟨Z, z, hs, hsep, hqc, hz, hz.isCartanSections, hrep, fun T D hD ↦ ?_⟩
  obtain ⟨K, ⟨hK, rfl⟩, -⟩ := existsUnique_maximalTorus_of_isCartanSections hB hr hD
  obtain ⟨f, hf, hf'⟩ := hrep K hK
  have hf : z.res f = K := hf
  refine ⟨f, by dsimp only; rw [res_centralizerSections, hf], fun g hg ↦ hf' g ?_⟩
  have hg : (centralizerSections z).res g = centralizerSections K := hg
  rw [res_centralizerSections] at hg
  exact centralizerSections_injective (hz.res g) hK hg

end Cartan

end SGA.SGA3.ExposeXII
