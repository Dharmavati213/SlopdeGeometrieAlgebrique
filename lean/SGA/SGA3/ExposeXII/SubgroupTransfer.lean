/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA3.ExposeXII.LargestTori
import SGA.SGA3.ExposeXII.NilpotentRank

/-!
# SGA 3, Exposé XII, preliminaries and 1.17: subgroups of a subgroup

Let `c : C ⟶ G` be a monomorphism of group schemes over `S`.

* `rangeSections c T`: the subgroup `C` of `G`, over `T`.
* `mapSections c K`, `comapSections c K'`: the subgroups of `C` are the subgroups of `G` that are contained in `C`. This does not change the type.
* `maximal_comapSections`: a maximal subtorus of `G` contained in `C` is a maximal subtorus of `C`.
* `isMaximalTorus_iff_of_le`: 1.17. Let `K` be a torus of `C`. Then `K` is a maximal torus of `G` iff it is a maximal torus of `C` and the reductive ranks of
  `C` and `G` agree (by Borel's theorem).
-/

set_option backward.isDefEq.respectTransparency.types false

universe u

open CategoryTheory Limits Opposite AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory IsLocalRing
open MonObj SGA.SGA3.ExposeVIII SGA.SGA3.ExposeIX SGA.SGA3.ExposeX SGA.SGA3.ExposeXI GroupScheme

namespace SGA.SGA3.ExposeXII

variable {S : Scheme.{u}} {C G : Grp (Over S)} (c : C ⟶ G) {T T' : Over S}

section Functor

/-- The map on points defined by a homomorphism of group schemes. -/
noncomputable def postcompPoints (Z : Over S) : (Z ⟶ C.X) →* (Z ⟶ G.X) := MonoidHom.mk' (fun y ↦ y ≫ c.hom.hom) fun _ _ ↦ MonObj.mul_comp _ _ _

/-- The image in `G` of a subgroup functor of `C_T`. -/
noncomputable def mapSections (K : SubgroupSections C T) : SubgroupSections G T where
  carrier Z f := (K.carrier f).map (postcompPoints c Z)
  comp_mem := by
    rintro Z Z' f h _ ⟨y, hy, rfl⟩
    exact ⟨h ≫ y, K.comp_mem f h y hy, Category.assoc h y c.hom.hom⟩

lemma mem_mapSections {K : SubgroupSections C T} {Z : Over S} (f : Z ⟶ T) (x : Z ⟶ G.X) :
    x ∈ (mapSections c K).carrier f ↔ ∃ y ∈ K.carrier f, y ≫ c.hom.hom = x := Iff.rfl

/-- The inverse image in `C` of a subgroup functor of `G_T`. -/
noncomputable def comapSections (K : SubgroupSections G T) : SubgroupSections C T where
  carrier Z f := (K.carrier f).comap (postcompPoints c Z)
  comp_mem Z Z' f h x hx := by
    have h1 : h ≫ x ≫ c.hom.hom ∈ K.carrier (h ≫ f) := K.comp_mem f h _ hx
    rw [← Category.assoc] at h1
    exact h1

lemma mem_comapSections {K : SubgroupSections G T} {Z : Over S} (f : Z ⟶ T) (y : Z ⟶ C.X) :
    y ∈ (comapSections c K).carrier f ↔ y ≫ c.hom.hom ∈ K.carrier f := Iff.rfl

/-- The subgroup `C` of `G`, as a subgroup functor of `G_T`. -/
noncomputable def rangeSections (T : Over S) : SubgroupSections G T := imageSections (constSections c T)

lemma mem_rangeSections {Z : Over S} (f : Z ⟶ T) (x : Z ⟶ G.X) : x ∈ (rangeSections c T).carrier f ↔ ∃ y : Z ⟶ C.X, y ≫ c.hom.hom = x := Iff.rfl

lemma res_mapSections (K : SubgroupSections C T) (g : T' ⟶ T) : (mapSections c K).res g = mapSections c (K.res g) := rfl

lemma res_comapSections (K : SubgroupSections G T) (g : T' ⟶ T) : (comapSections c K).res g = comapSections c (K.res g) := rfl

lemma res_rangeSections (g : T' ⟶ T) : (rangeSections c T).res g = rangeSections c T' := rfl

lemma mapSections_le_range (K : SubgroupSections C T) : mapSections c K ≤ rangeSections c T := fun _ _ _ ⟨y, _, hy⟩ ↦ ⟨y, hy⟩

lemma mapSections_mono {K K' : SubgroupSections C T} (h : K ≤ K') : mapSections c K ≤ mapSections c K' := fun _ f ↦ Subgroup.map_mono (h f)

lemma comapSections_mono {K K' : SubgroupSections G T} (h : K ≤ K') : comapSections c K ≤ comapSections c K' := fun _ f ↦ Subgroup.comap_mono (h f)

variable {c} in
lemma mapSections_comap {K : SubgroupSections G T} (h : K ≤ rangeSections c T) : mapSections c (comapSections c K) = K :=
  le_antisymm (fun Z f x ⟨y, hy, hyx⟩ ↦ hyx ▸ hy) fun Z f x hx ↦ by
    obtain ⟨y, rfl⟩ := h f hx
    exact ⟨y, hx, rfl⟩

variable [Mono c.hom.hom]

lemma comapSections_map (K : SubgroupSections C T) : comapSections c (mapSections c K) = K := SubgroupSections.ext_mem fun Z f y ↦ by
  rw [mem_comapSections, mem_mapSections]
  constructor
  · rintro ⟨z, hz, e⟩
    rwa [← (cancel_mono c.hom.hom).mp e]
  · exact fun hy ↦ ⟨y, hy, rfl⟩

lemma mono_baseChange_map (T : Over S) : Mono ((GroupScheme.baseChange T.hom).map c).hom.hom :=
  inferInstanceAs (Mono ((Over.pullback T.hom).map c.hom.hom))

omit [Mono c.hom.hom] in
/-- The image in `G` of a subgroup of multiplicative type of `C`. -/
lemma image_comp_baseChange_map {H : Grp (Over T.left)} (h : H ⟶ (GroupScheme.baseChange T.hom).obj C) :
    SubgroupSections.image (h ≫ (GroupScheme.baseChange T.hom).map c) = mapSections c (SubgroupSections.image h) :=
  SubgroupSections.ext_mem fun Z f x ↦ by
    rw [SubgroupSections.mem_image, mem_mapSections]
    constructor
    · rintro ⟨y, hy⟩
      refine ⟨(leftPoints C f).symm (y ≫ h.hom.hom), ⟨y, (MulEquiv.apply_symm_apply _ _).symm⟩, (leftPoints G f).injective ?_⟩
      refine (leftPoints_comp_map c f _).symm.trans ?_
      refine (congrArg (· ≫ ((GroupScheme.baseChange T.hom).map c).hom.hom) (MulEquiv.apply_symm_apply (leftPoints C f) (y ≫ h.hom.hom))).trans ?_
      exact (Category.assoc _ _ _).trans hy
    · rintro ⟨z, ⟨y, hy⟩, rfl⟩
      refine ⟨y, ?_⟩
      refine (Category.assoc _ _ _).symm.trans ?_
      refine (congrArg (· ≫ ((GroupScheme.baseChange T.hom).map c).hom.hom) hy).trans ?_
      exact leftPoints_comp_map c f z

lemma IsMultSubgroup.mapSections {K : SubgroupSections C T} (hK : IsMultSubgroup K) : IsMultSubgroup (mapSections c K) := by
  obtain ⟨H, h, hH, hft, hm, rfl⟩ := hK
  have := mono_baseChange_map c T
  exact ⟨H, h ≫ (GroupScheme.baseChange T.hom).map c, hH, hft, inferInstanceAs (Mono (h.hom.hom ≫ ((GroupScheme.baseChange T.hom).map c).hom.hom)),
    image_comp_baseChange_map c h⟩

/-- A subgroup of multiplicative type of `G` which is contained in `C` is one of `C`. -/
lemma IsMultSubgroup.comapSections {K : SubgroupSections G T} (hK : IsMultSubgroup K) (hle : K ≤ rangeSections c T) :
    IsMultSubgroup (comapSections c K) := by
  obtain ⟨H, h, hH, hft, hm, rfl⟩ := hK
  have hcm := mono_baseChange_map c T
  obtain ⟨k, hk⟩ := exists_hom_of_image_le h ((GroupScheme.baseChange T.hom).map c) fun Z f x hx ↦ by
    obtain ⟨y, rfl⟩ := hle f hx
    exact ⟨leftPoints C f y, leftPoints_comp_map c f y⟩
  have hkm : Mono k.hom.hom := by
    have h1 : k.hom.hom ≫ ((GroupScheme.baseChange T.hom).map c).hom.hom = h.hom.hom := congrArg (fun m ↦ m.hom.hom) hk
    have h2 : Mono (k.hom.hom ≫ ((GroupScheme.baseChange T.hom).map c).hom.hom) := by
      rw [h1]
      exact hm
    exact mono_of_mono _ ((GroupScheme.baseChange T.hom).map c).hom.hom
  refine ⟨H, k, hH, hft, hkm, ?_⟩
  rw [← comapSections_map c (SubgroupSections.image k), ← image_comp_baseChange_map, hk]

lemma HasTypeAt.mapSections {M : Type u} [CommGroup M] {K : SubgroupSections C T} {t : T.left} (h : HasTypeAt K t M) : HasTypeAt (mapSections c K) t M := by
  obtain ⟨k, _, q, a, φ, ha, hφ, e⟩ := h
  refine ⟨k, inferInstance, q, a, postcompSections c φ, ha, fun Z f x y hxy ↦ hφ f ((cancel_mono c.hom.hom).mp hxy), ?_⟩
  rw [res_mapSections, e]
  refine SubgroupSections.ext_mem fun Z f x ↦ ⟨?_, ?_⟩
  · rintro ⟨_, ⟨z, rfl⟩, rfl⟩
    exact ⟨z, rfl⟩
  · rintro ⟨z, rfl⟩
    exact ⟨_, ⟨z, rfl⟩, rfl⟩

lemma hasTypeAt_mapSections_iff {M : Type u} [CommGroup M] [Group.FG M] {K : SubgroupSections C T} (hK : IsMultSubgroup K) {t : T.left} :
    HasTypeAt (mapSections c K) t M ↔ HasTypeAt K t M := by
  refine ⟨fun h ↦ ?_, fun h ↦ HasTypeAt.mapSections c h⟩
  obtain ⟨N, _, _, hN⟩ := hK.exists_hasTypeAt t
  obtain ⟨e⟩ := (HasTypeAt.mapSections c hN).unique h
  exact hN.of_mulEquiv e

/-- The image in `G` of a subgroup of multiplicative type of `C` is a torus iff the subgroup is a torus. -/
lemma isTorusSubgroup_mapSections_iff {K : SubgroupSections C T} (hK : IsMultSubgroup K) : IsTorusSubgroup (mapSections c K) ↔ IsTorusSubgroup K :=
  ⟨fun h ↦ ⟨hK, fun t ↦ (h.2 t).imp fun _ hr ↦ (hasTypeAt_mapSections_iff c hK).mp hr⟩,
    fun h ↦ ⟨IsMultSubgroup.mapSections c hK, fun t ↦ (h.2 t).imp fun _ hr ↦ HasTypeAt.mapSections c hr⟩⟩

lemma isTorusSubgroup_comapSections {K : SubgroupSections G T} (hK : IsTorusSubgroup K) (hle : K ≤ rangeSections c T) :
    IsTorusSubgroup (comapSections c K) := by
  rw [← isTorusSubgroup_mapSections_iff c (IsMultSubgroup.comapSections c hK.1 hle), mapSections_comap hle]
  exact hK

/-- A subtorus of `C` whose image is maximal in `G` is maximal in `C`. -/
lemma maximal_of_mapSections {K : SubgroupSections C T} (hK : IsMultSubgroup K) (h : Maximal IsTorusSubgroup (mapSections c K)) :
    Maximal IsTorusSubgroup K := by
  refine ⟨(isTorusSubgroup_mapSections_iff c hK).mp h.1, fun L hL hle ↦ ?_⟩
  have h1 := h.2 ((isTorusSubgroup_mapSections_iff c hL.1).mpr hL) (mapSections_mono c hle)
  have h2 := comapSections_mono c h1
  rwa [comapSections_map, comapSections_map] at h2

/-- A maximal subtorus of `G` which is contained in `C` is a maximal subtorus of `C`. -/
lemma maximal_comapSections {K : SubgroupSections G T} (h : Maximal IsTorusSubgroup K) (hle : K ≤ rangeSections c T) :
    Maximal IsTorusSubgroup (comapSections c K) := by
  refine maximal_of_mapSections c (IsMultSubgroup.comapSections c h.1.1 hle) ?_
  rw [mapSections_comap hle]
  exact h

/-- A maximal torus of `G_T` which is contained in `C` is a maximal torus of `C_T`. -/
lemma IsMaximalTorus.comapSections {K : SubgroupSections G T} (h : IsMaximalTorus K) (hle : K ≤ rangeSections c T) :
    IsMaximalTorus (comapSections c K) :=
  ⟨isTorusSubgroup_comapSections c h.1 hle, fun Ω _ _ q a ↦ by
    rw [res_comapSections]
    exact maximal_comapSections c (h.2 Ω q a) (res_mono hle a)⟩

include c in
/-- A subtorus of `C` over a field gives a subtorus of `G`. -/
lemma HasTorusOfRank.of_mono {s : S} {r : ℕ} (h : HasTorusOfRank C s r) : HasTorusOfRank G s r := by
  obtain ⟨k, _, q, L, hq, hL, hr⟩ := h
  exact ⟨k, inferInstance, q, mapSections c L, hq, IsMultSubgroup.mapSections c hL, HasTypeAt.mapSections c hr⟩

end Functor

section Rank

variable [Mono c.hom.hom] [IsAffineHom C.X.hom] [Smooth C.X.hom] [IsAffineHom G.X.hom] [Smooth G.X.hom]

include c in
/-- The reductive rank of a subgroup is at most that of the group. -/
lemma reductiveRank_le_of_mono (s : S) : reductiveRank C s ≤ reductiveRank G s :=
  (HasTorusOfRank.of_mono c (hasTorusOfRank_reductiveRank s)).le_reductiveRank

/-- XII 1.17: let `c : C ⟶ G` be a subgroup of `G` (both smooth and affine over `S`), and `K` a torus of `C_T`. The following are equivalent:
(i) `K` is a maximal torus of `G_T`;
(ii) `K` is a maximal torus of `C_T`, and the reductive ranks of `C` and `G` are equal at the points of `S` below `T`.
(SGA: for any groups of finite type. The proof uses Borel's theorem, as in SGA. In (ii) SGA asks for equal ranks at all points of `S`, and has `T = S`.) -/
theorem isMaximalTorus_iff_of_le (hB : MaximalToriConjugateStatement.{u}) {K : SubgroupSections C T} (hK : IsTorusSubgroup K) :
    IsMaximalTorus (mapSections c K) ↔ IsMaximalTorus K ∧ ∀ t : T.left, reductiveRank C (T.hom t) = reductiveRank G (T.hom t) := by
  constructor
  · intro h
    have h1 := IsMaximalTorus.comapSections c h (mapSections_le_range c K)
    rw [comapSections_map] at h1
    refine ⟨h1, fun t ↦ HasRankAt.eq (hasRankAt_of_isMaximalTorus hB h1 t) ?_⟩
    exact (hasTypeAt_mapSections_iff c hK.1).mp (hasRankAt_of_isMaximalTorus hB h t)
  · rintro ⟨h, hr⟩
    refine isMaximalTorus_of_hasRankAt (IsMultSubgroup.mapSections c hK.1) fun t ↦ ?_
    rw [← hr t]
    exact HasTypeAt.mapSections c (hasRankAt_of_isMaximalTorus hB h t)

end Rank

end SGA.SGA3.ExposeXII
