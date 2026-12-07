/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA3.ExposeXII.CartanSubgroups

/-!
# SGA 3, Exposé XII, 2.3: the group `N / C` of a smaller torus

Let `G` be a smooth affine group over an algebraically closed field `Ω`.

* `normalizerPointsOf K`, `centralizerPointsOf K`: the points with values in `Ω` of the normalizer and of the centralizer of a subgroup `K`.
* `WeylPoints K`: the group `W(K)`, the quotient of these two groups.
* `exists_conj_mem_centralizer`: let `R ≤ K` be two subtori, with `K` maximal. Every point `g` that normalizes `R` can be multiplied by a point of the
  centralizer of `R`, so that the product also normalizes `K`.
* `exists_subgroup_weylPoints`: 2.3. The group `W(R)` is isomorphic to a quotient of a subgroup of `W(K)`.

Borel's theorem is used, for the centralizer of `R`.
-/

set_option backward.isDefEq.respectTransparency.types false

universe u

open CategoryTheory Limits Opposite AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory IsLocalRing
open MonObj SGA.SGA3.ExposeVIII SGA.SGA3.ExposeIX SGA.SGA3.ExposeX SGA.SGA3.ExposeXI GroupScheme

namespace SGA.SGA3.ExposeXII

section Points

variable {S : Scheme.{u}} {G : Grp (Over S)} {T : Over S}

/-- The points of `G` with values in `T` which normalize the subgroup `K` of `G_T`. -/
noncomputable def normalizerPointsOf (K : SubgroupSections G T) : Subgroup (T ⟶ G.X) where
  carrier := {g | conjSubgroup g K = K}
  mul_mem' {a b} ha hb := by
    have ha' : conjSubgroup a K = K := ha
    have hb' : conjSubgroup b K = K := hb
    change conjSubgroup (a * b) K = K
    rw [conjSubgroup_mul, hb', ha']
  one_mem' := conjSubgroup_one K
  inv_mem' {a} ha := by
    have ha' : conjSubgroup a K = K := ha
    change conjSubgroup a⁻¹ K = K
    conv_lhs => rw [← ha']
    rw [← conjSubgroup_mul, inv_mul_cancel, conjSubgroup_one]

lemma mem_normalizerPointsOf {K : SubgroupSections G T} (g : T ⟶ G.X) : g ∈ normalizerPointsOf K ↔ conjSubgroup g K = K := Iff.rfl

/-- The points of `G` with values in `T` which centralize the subgroup `K` of `G_T`. -/
noncomputable def centralizerPointsOf (K : SubgroupSections G T) : Subgroup (T ⟶ G.X) := (centralizerSections K).carrier (𝟙 T)

lemma mem_centralizerPointsOf {K : SubgroupSections G T} (g : T ⟶ G.X) : g ∈ centralizerPointsOf K ↔ Centralizes K (𝟙 T) g := Iff.rfl

/-- A point that centralizes a subgroup normalizes it. -/
lemma centralizerPointsOf_le (K : SubgroupSections G T) : centralizerPointsOf K ≤ normalizerPointsOf K := fun g hg ↦ by
  refine SubgroupSections.ext_mem fun Z f x ↦ ?_
  have h (y : Z ⟶ G.X) (hy : y ∈ K.carrier f) : (f ≫ g) * y = y * (f ≫ g) := hg f y (by rwa [Category.comp_id])
  rw [mem_conjSubgroup]
  constructor
  · intro hx
    have h1 := h _ hx
    have h2 : x = (f ≫ g)⁻¹ * x * (f ≫ g) := by
      have h3 : (f ≫ g) * ((f ≫ g)⁻¹ * x * (f ≫ g)) = x * (f ≫ g) := by group
      rw [h3] at h1
      exact mul_right_cancel h1
    rw [h2]
    exact hx
  · intro hx
    rw [_root_.mul_assoc, ← h x hx, inv_mul_cancel_left]
    exact hx

/-- The points that centralize a conjugate. -/
lemma conj_mem_centralizerPointsOf {K : SubgroupSections G T} {n : T ⟶ G.X} (hn : n ∈ normalizerPointsOf K) {g : T ⟶ G.X}
    (hg : g ∈ centralizerPointsOf K) : n * g * n⁻¹ ∈ centralizerPointsOf K := by
  have hn' : conjSubgroup n K = K := hn
  have h1 : g ∈ (centralizerSections K).carrier (𝟙 T) := hg
  change n * g * n⁻¹ ∈ (centralizerSections K).carrier (𝟙 T)
  have h2 : centralizerSections K = conjSubgroup n (centralizerSections K) := by rw [← centralizerSections_conj, hn']
  rw [h2, mem_conjSubgroup, Category.id_comp]
  have h3 : n⁻¹ * (n * g * n⁻¹) * n = g := by group
  rw [h3]
  exact h1

instance (K : SubgroupSections G T) : ((centralizerPointsOf K).subgroupOf (normalizerPointsOf K)).Normal where
  conj_mem g hg n := by
    rw [Subgroup.mem_subgroupOf] at hg ⊢
    exact conj_mem_centralizerPointsOf n.2 hg

/-- The group `W(K)`: the points of the normalizer of `K`, divided by the points of the centralizer. -/
abbrev WeylPoints (K : SubgroupSections G T) : Type u := normalizerPointsOf K ⧸ (centralizerPointsOf K).subgroupOf (normalizerPointsOf K)

/-- The centralizer of a subgroup is contained in the centralizer of a smaller subgroup. -/
lemma centralizerPointsOf_anti {K K' : SubgroupSections G T} (h : K ≤ K') : centralizerPointsOf K' ≤ centralizerPointsOf K :=
  centralizerSections_anti h (𝟙 T)

/-- The conjugate of the image in `G` of a subgroup of `C`. -/
lemma conjSubgroup_mapSections {C : Grp (Over S)} (c : C ⟶ G) (a : T ⟶ C.X) (L : SubgroupSections C T) :
    conjSubgroup (a ≫ c.hom.hom) (mapSections c L) = mapSections c (conjSubgroup a L) := SubgroupSections.ext_mem fun Z f x ↦ by
  rw [mem_conjSubgroup, mem_mapSections, mem_mapSections]
  have h1 : f ≫ a ≫ c.hom.hom = (f ≫ a) ≫ c.hom.hom := (Category.assoc _ _ _).symm
  rw [h1]
  constructor
  · rintro ⟨y, hy, e⟩
    refine ⟨(f ≫ a) * y * (f ≫ a)⁻¹, ?_, ?_⟩
    · rw [mem_conjSubgroup]
      have h2 : (f ≫ a)⁻¹ * ((f ≫ a) * y * (f ≫ a)⁻¹) * (f ≫ a) = y := by group
      rwa [h2]
    · rw [MonObj.mul_comp, MonObj.mul_comp, GrpObj.inv_comp, e]
      group
  · rintro ⟨y, hy, rfl⟩
    rw [mem_conjSubgroup] at hy
    refine ⟨_, hy, ?_⟩
    rw [MonObj.mul_comp, MonObj.mul_comp, GrpObj.inv_comp]

end Points

section Field

variable {Ω : Type u} [Field Ω] [IsAlgClosed Ω] {G : Grp (Over (Spec (.of Ω)))} [IsAffineHom G.X.hom] [Smooth G.X.hom]
  {R K : SubgroupSections G (Over.mk (𝟙 (Spec (.of Ω))))}

/-- Let `R ≤ K` be two subtori of a smooth affine group over an algebraically closed field, with `K` maximal. Let `g` be a point that normalizes `R`. There
is a point `c` that centralizes `R` such that `c g` normalizes `K`. (This uses Borel's theorem, for the centralizer of `R`.) -/
theorem exists_conj_mem_centralizer (hB : MaximalToriConjugateStatement.{u}) (hR : IsTorusSubgroup R) (hK : Maximal IsTorusSubgroup K) (hle : R ≤ K)
    {g : Over.mk (𝟙 (Spec (.of Ω))) ⟶ G.X} (hg : g ∈ normalizerPointsOf R) :
    ∃ c ∈ centralizerPointsOf R, c * g ∈ normalizerPointsOf K := by
  have hg' : conjSubgroup g R = R := hg
  -- the centralizer of `R`, as a group over the field
  obtain ⟨C, c, hc, hs, e⟩ := exists_centralizerScheme hR.1
  let C' : Grp (Over (Spec (.of Ω))) := C
  let c' : C' ⟶ (GroupScheme.baseChange (𝟙 (Spec (.of Ω)))).obj G := c
  let c₁ : C' ⟶ G := c' ≫ (GroupScheme.baseChangeId G).hom
  have e₁ : rangeSections c₁ (Over.mk (𝟙 (Spec (.of Ω)))) = centralizerSections R := (image_eq_rangeSections c').symm.trans e
  have hiso : IsIso (GroupScheme.baseChangeId G).hom.hom.hom.left := by
    have : IsIso (GroupScheme.baseChangeId G).hom.hom.hom := inferInstanceAs (IsIso ((Grp.forget _).mapIso (GroupScheme.baseChangeId G)).hom)
    exact inferInstanceAs (IsIso ((Over.forget _).map (GroupScheme.baseChangeId G).hom.hom.hom))
  have hc' : IsClosedImmersion c'.hom.hom.left := hc
  have hc₁ : IsClosedImmersion c₁.hom.hom.left :=
    inferInstanceAs (IsClosedImmersion (c'.hom.hom.left ≫ (GroupScheme.baseChangeId G).hom.hom.hom.left))
  have i0 := mono_of_isClosedImmersion c₁.hom.hom
  have i1 : IsAffineHom C'.X.hom := by
    rw [← Over.w c₁.hom.hom]
    infer_instance
  have i2 : Smooth C'.X.hom := hs
  -- both `K` and `int(g)(K)` are maximal tori of the centralizer
  have hKC : K ≤ rangeSections c₁ (Over.mk (𝟙 (Spec (.of Ω)))) := by
    rw [e₁]
    exact (le_centralizerSections hK.1.1).trans (centralizerSections_anti hle)
  have hKg : Maximal IsTorusSubgroup (conjSubgroup g K) := by
    have h1 := (isMaximalTorus_of_maximal hK).conj g
    have h2 := h1.2 Ω (𝟙 _) (𝟙 _)
    rwa [SubgroupSections.res_id] at h2
  have hgC : conjSubgroup g K ≤ rangeSections c₁ (Over.mk (𝟙 (Spec (.of Ω)))) := by
    rw [e₁]
    have h1 : R ≤ conjSubgroup g K := by
      have h2 := conjSubgroup_mono hle g
      rwa [hg'] at h2
    exact (le_centralizerSections hKg.1.1).trans (centralizerSections_anti h1)
  obtain ⟨a, ha⟩ := hB Ω C' _ _ (maximal_comapSections c₁ hKg hgC) (maximal_comapSections c₁ hK hKC)
  refine ⟨a ≫ c₁.hom.hom, ?_, ?_⟩
  · have h1 : a ≫ c₁.hom.hom ∈ (rangeSections c₁ (Over.mk (𝟙 (Spec (.of Ω))))).carrier (𝟙 _) := ⟨a, rfl⟩
    rw [e₁] at h1
    exact h1
  · rw [mem_normalizerPointsOf, conjSubgroup_mul]
    have h1 := congrArg (mapSections c₁) ha
    rw [← conjSubgroup_mapSections, mapSections_comap hgC, mapSections_comap hKC] at h1
    exact h1

/-- XII 2.3: let `R ≤ K` be two subtori of a smooth affine group over an algebraically closed field, with `K` maximal. (SGA forgets to say "maximal", but
uses it in the proof.) The group `W(R)` is isomorphic to a quotient of a subgroup of `W(K)`: there is a subgroup `H` of `W(K)` with a surjective
homomorphism to `W(R)`. (This uses Borel's theorem.) -/
theorem exists_subgroup_weylPoints (hB : MaximalToriConjugateStatement.{u}) (hR : IsTorusSubgroup R) (hK : Maximal IsTorusSubgroup K) (hle : R ≤ K) :
    ∃ (H : Subgroup (WeylPoints K)) (π : H →* WeylPoints R), Function.Surjective π := by
  -- the points that normalize both tori
  let N : Subgroup (Over.mk (𝟙 (Spec (.of Ω))) ⟶ G.X) := normalizerPointsOf K ⊓ normalizerPointsOf R
  let α : N →* WeylPoints K := (QuotientGroup.mk' _).comp (Subgroup.inclusion (inf_le_left : N ≤ normalizerPointsOf K))
  let β : N →* WeylPoints R := (QuotientGroup.mk' _).comp (Subgroup.inclusion (inf_le_right : N ≤ normalizerPointsOf R))
  have hker : α.rangeRestrict.ker ≤ β.ker := fun n hn ↦ by
    have h1 : α n = 1 := congrArg Subtype.val hn
    have h2 : (n : Over.mk (𝟙 (Spec (.of Ω))) ⟶ G.X) ∈ centralizerPointsOf K := by
      have h3 := (QuotientGroup.eq_one_iff (N := (centralizerPointsOf K).subgroupOf (normalizerPointsOf K)) _).mp h1
      exact Subgroup.mem_subgroupOf.mp h3
    refine (QuotientGroup.eq_one_iff (N := (centralizerPointsOf R).subgroupOf (normalizerPointsOf R)) _).mpr ?_
    exact Subgroup.mem_subgroupOf.mpr (centralizerPointsOf_anti hle h2)
  refine ⟨α.range, α.rangeRestrict.liftOfSurjective α.rangeRestrict_surjective ⟨β, hker⟩, fun x ↦ ?_⟩
  obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective _ x
  obtain ⟨c, hc, hcg⟩ := exists_conj_mem_centralizer hB hR hK hle g.2
  have hcN : c ∈ normalizerPointsOf R := centralizerPointsOf_le R hc
  let n : N := ⟨c * g, hcg, mul_mem hcN g.2⟩
  refine ⟨α.rangeRestrict n, ?_⟩
  refine (MonoidHom.liftOfRightInverse_comp_apply _ _ (Function.rightInverse_surjInv α.rangeRestrict_surjective) ⟨β, hker⟩ n).trans ?_
  refine (QuotientGroup.eq (s := (centralizerPointsOf R).subgroupOf (normalizerPointsOf R))).mpr ?_
  refine Subgroup.mem_subgroupOf.mpr ?_
  change (c * (g : Over.mk (𝟙 (Spec (.of Ω))) ⟶ G.X))⁻¹ * g ∈ centralizerPointsOf R
  have h1 : (c * (g : Over.mk (𝟙 (Spec (.of Ω))) ⟶ G.X))⁻¹ * g = (g : Over.mk (𝟙 (Spec (.of Ω))) ⟶ G.X)⁻¹ * c⁻¹ * ((g : Over.mk (𝟙 (Spec (.of Ω))) ⟶ G.X)⁻¹)⁻¹ := by
    group
  rw [h1]
  exact conj_mem_centralizerPointsOf (inv_mem g.2) (inv_mem hc)

end Field

end SGA.SGA3.ExposeXII
