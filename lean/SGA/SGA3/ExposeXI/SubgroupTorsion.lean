/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA3.ExposeXI.SubgroupConjugation

/-!
# SGA 3, Exposé XI, 2.2 bis: the part of a subgroup which is killed by `n`

Let `G` be a group scheme over `S`, and `M` the functor of the subgroups of multiplicative type of `G`.

* `torsionPart n K`: the subgroup `ₙK` of a subgroup `K` of multiplicative type: the points `x` of `K` with `x ^ n = 1`.
* `isFormallySmoothHom_torsionMap`: 2.2 bis. If `G` is smooth and affine, the morphism `φₙ : M ⟶ M` with value `ₙK` at `K` is formally smooth.
-/

set_option backward.isDefEq.respectTransparency.types false

universe u

open CategoryTheory Limits Opposite AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
open MonObj SGA.SGA3.ExposeVIII SGA.SGA3.ExposeIX SGA.SGA3.ExposeX GroupScheme

namespace SGA.SGA3.ExposeXI

variable {S : Scheme.{u}} {G : Grp (Over S)} {T T' : Over S}

/-- The points of a subgroup of multiplicative type commute. -/
lemma IsMultSubgroup.commute {K : SubgroupSections G T} (hK : IsMultSubgroup K) {Z : Over S} {f : Z ⟶ T} {x y : Z ⟶ G.X}
    (hx : x ∈ K.carrier f) (hy : y ∈ K.carrier f) : x * y = y * x := by
  obtain ⟨H, h, hH, -, -, rfl⟩ := hK
  obtain ⟨a, ha⟩ := hx
  obtain ⟨b, hb⟩ := hy
  have := hH.isCommMonObj
  refine (leftPoints G f).injective ?_
  rw [map_mul, map_mul, ← ha, ← hb]
  refine (MonObj.mul_comp (M := H.X) (N := ((GroupScheme.baseChange T.hom).obj G).X) a b h.hom.hom).symm.trans ?_
  rw [mul_comm a b]
  exact MonObj.mul_comp (M := H.X) (N := ((GroupScheme.baseChange T.hom).obj G).X) b a h.hom.hom

/-- The subgroup `ₙK` of a subgroup `K` of multiplicative type: its points are the points `x` of `K` with `x ^ n = 1`. -/
noncomputable def torsionPart (n : ℕ) (K : SubgroupSections G T) (hK : IsMultSubgroup K) : SubgroupSections G T where
  carrier Z f :=
    { carrier := {x | x ∈ K.carrier f ∧ x ^ n = 1}
      mul_mem' := fun {a b} ha hb ↦ ⟨mul_mem ha.1 hb.1, by
        have h : Commute a b := hK.commute ha.1 hb.1
        rw [h.mul_pow, ha.2, hb.2, _root_.one_mul]⟩
      one_mem' := ⟨one_mem _, one_pow _⟩
      inv_mem' := fun {a} ha ↦ ⟨inv_mem ha.1, by rw [inv_pow, ha.2, inv_one]⟩ }
  comp_mem Z Z' f h x hx := ⟨K.comp_mem f h x hx.1, by rw [← MonObj.comp_pow, hx.2, MonObj.comp_one]⟩

lemma mem_torsionPart {n : ℕ} {K : SubgroupSections G T} (hK : IsMultSubgroup K) {Z : Over S} (f : Z ⟶ T) (x : Z ⟶ G.X) :
    x ∈ (torsionPart n K hK).carrier f ↔ x ∈ K.carrier f ∧ x ^ n = 1 := Iff.rfl

lemma res_torsionPart {n : ℕ} {K : SubgroupSections G T} (hK : IsMultSubgroup K) (g : T' ⟶ T) :
    (torsionPart n K hK).res g = torsionPart n (K.res g) (hK.res g) := rfl

lemma torsionPart_congr {n : ℕ} {K K' : SubgroupSections G T} (hK : IsMultSubgroup K) (hK' : IsMultSubgroup K') (h : K = K') :
    torsionPart n K hK = torsionPart n K' hK' := by
  subst h
  rfl

lemma conjSubgroup_torsionPart {n : ℕ} {K : SubgroupSections G T} (hK : IsMultSubgroup K) (g : T ⟶ G.X) (hK' : IsMultSubgroup (conjSubgroup g K)) :
    conjSubgroup g (torsionPart n K hK) = torsionPart n (conjSubgroup g K) hK' := SubgroupSections.ext_mem fun Z f x ↦ by
  rw [mem_conjSubgroup, mem_torsionPart, mem_torsionPart, mem_conjSubgroup]
  have h : ((f ≫ g)⁻¹ * x * (f ≫ g)) ^ n = (f ≫ g)⁻¹ * x ^ n * (f ≫ g) := by
    have := conj_pow (i := n) (a := (f ≫ g)⁻¹) (b := x)
    rwa [inv_inv] at this
  rw [h]
  refine and_congr_right fun _ ↦ ⟨fun e ↦ ?_, fun e ↦ ?_⟩
  · have e1 := congrArg (fun z ↦ (f ≫ g) * z * (f ≫ g)⁻¹) e
    simpa [_root_.mul_assoc] using e1
  · rw [e]
    simp

/-- IX 2.2 for subgroups: the part of a subgroup of multiplicative type which is killed by `n` is of multiplicative type. -/
theorem IsMultSubgroup.torsionPart (n : ℕ) {K : SubgroupSections G T} (hK : IsMultSubgroup K) : IsMultSubgroup (torsionPart n K hK) := by
  obtain ⟨H, h, hH, hft, hm, rfl⟩ := id hK
  have := hH.isCommMonObj
  obtain ⟨H', i, hi⟩ := exists_isKernel (powHom H n)
  have hi' : IsPullback i.hom.hom (toUnit H'.X) ((𝟙 H.X) ^ n) η[H.X] := by
    have h1 := hi
    rw [IsKernel, powHom_hom_hom] at h1
    exact h1
  have himono : Mono i.hom.hom := ⟨fun a b hab ↦ hi'.hom_ext hab (toUnit_unique _ _)⟩
  refine ⟨H', i ≫ h, hH.of_isPullback_pow hi', hH.locallyOfFiniteType_of_isKernel hi, ?_, SubgroupSections.ext_mem fun Z f x ↦ ?_⟩
  · exact inferInstanceAs (Mono (i.hom.hom ≫ h.hom.hom))
  · rw [SubgroupSections.mem_image, mem_torsionPart, SubgroupSections.mem_image]
    constructor
    · rintro ⟨y, hy⟩
      have hy' : (y ≫ i.hom.hom) ≫ h.hom.hom = leftPoints G f x := (Category.assoc _ _ _).trans hy
      refine ⟨⟨y ≫ i.hom.hom, hy'⟩, (leftPoints G f).injective ?_⟩
      have h1 : (y ≫ i.hom.hom) ^ n = 1 := by
        have h2 : y ≫ i.hom.hom ≫ ((𝟙 H.X) ^ n) = y ≫ toUnit H'.X ≫ η[H.X] := by rw [hi'.w]
        rw [MonObj.comp_pow, Category.comp_id, MonObj.comp_pow, ← Category.assoc] at h2
        refine h2.trans ?_
        rw [toUnit_unique (y ≫ toUnit H'.X) (toUnit _)]
        rfl
      rw [map_pow, map_one, ← hy']
      refine (MonObj.pow_comp (M := H.X) (N := ((GroupScheme.baseChange T.hom).obj G).X) (y ≫ i.hom.hom) n h.hom.hom).symm.trans ?_
      rw [h1]
      exact MonObj.one_comp (M := H.X) (N := ((GroupScheme.baseChange T.hom).obj G).X) h.hom.hom
    · rintro ⟨⟨z, hz⟩, hx⟩
      have h1 : z ^ n = 1 := by
        rw [← cancel_mono h.hom.hom]
        refine (MonObj.pow_comp (M := H.X) (N := ((GroupScheme.baseChange T.hom).obj G).X) z n h.hom.hom).trans ?_
        have h2 : leftPoints G f x ^ n = 1 := (map_pow (leftPoints G f) x n).symm.trans ((congrArg (leftPoints G f) hx).trans (map_one _))
        refine (congrArg (· ^ n) hz).trans (h2.trans ?_)
        exact (MonObj.one_comp (M := H.X) (N := ((GroupScheme.baseChange T.hom).obj G).X) h.hom.hom).symm
      obtain ⟨y, hy⟩ := IsKernel.exists_fac hi z (by
        rw [powHom_hom_hom, MonObj.comp_pow, Category.comp_id]
        exact h1)
      exact ⟨y, (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ h.hom.hom) hy).trans hz)⟩

/-- XI 2.2 bis: the morphism `φₙ : M ⟶ M` with value `ₙK` at `K`, where `M` is the functor of the subgroups of multiplicative type of `G`. -/
noncomputable def torsionMap (n : ℕ) ⦃T : Over S⦄ (K : (multSubgroupFunctor G).obj (op T)) : (multSubgroupFunctor G).obj (op T) :=
  ⟨torsionPart n K.1 K.2, K.2.torsionPart n⟩

lemma isNatural_torsionMap (n : ℕ) : IsNatural (torsionMap (G := G) n) := fun _ _ _ _ ↦ rfl

/-- XI 2.2 bis, first assertion: if `G` is smooth and affine over `S`, the morphism `φₙ : M ⟶ M` with value `ₙK` at `K` is formally smooth. (SGA does not
assume that `G` is affine. The subgroups here are of finite type, as for every `G` which is locally of finite type.) -/
theorem isFormallySmoothHom_torsionMap [IsAffineHom G.X.hom] [Smooth G.X.hom] (n : ℕ) : IsFormallySmoothHom (torsionMap (G := G) n) := by
  intro A _ J hJ t K₀ L hKL
  have hKL' : torsionPart n K₀.1 K₀.2 = L.1.res (nilIncl t J) := congrArg Subtype.val hKL
  obtain ⟨K', hK'⟩ := isFormallySmooth_multSubgroupFunctor (G := G) J hJ t K₀
  have hK'₀ : K'.1.res (nilIncl t J) = K₀.1 := congrArg Subtype.val hK'
  obtain ⟨g, hg, hgL⟩ := exists_conjSubgroup_lift t hJ L.2 (K'.2.torsionPart n) 1 (by
    rw [conjSubgroup_one, res_torsionPart, ← hKL']
    exact torsionPart_congr _ _ hK'₀.symm)
  refine ⟨⟨conjSubgroup g K'.1, K'.2.conj g⟩, Subtype.ext ?_, Subtype.ext ?_⟩
  · change (conjSubgroup g K'.1).res (nilIncl t J) = K₀.1
    rw [res_conjSubgroup, hg, conjSubgroup_one, hK'₀]
  · change torsionPart n (conjSubgroup g K'.1) (K'.2.conj g) = L.1
    rw [hgL, conjSubgroup_torsionPart]

/-- XI 2.2 bis: the subfunctor `Mₙ` of `M`: the subgroups `K` of multiplicative type with `ₙK = K`. -/
def torsionSubgroupFunctor (G : Grp (Over S)) (n : ℕ) : (Over S)ᵒᵖ ⥤ Type (u + 1) where
  obj T := {K : SubgroupSections G T.unop // ∃ hK : IsMultSubgroup K, torsionPart n K hK = K}
  map {T _} f := TypeCat.ofHom fun K : {K : SubgroupSections G T.unop // ∃ hK : IsMultSubgroup K, torsionPart n K hK = K} ↦
    ⟨K.1.res f.unop, by
      obtain ⟨hK, h⟩ := K.2
      exact ⟨hK.res f.unop, congrArg (SubgroupSections.res f.unop) h⟩⟩
  map_id _ := ConcreteCategory.hom_ext _ _ fun _ ↦ Subtype.ext (SubgroupSections.res_id _)
  map_comp _ _ := ConcreteCategory.hom_ext _ _ fun _ ↦ Subtype.ext (SubgroupSections.res_comp _ _ _)

lemma torsionPart_torsionPart {n p : ℕ} {K : SubgroupSections G T} (hK : IsMultSubgroup K) (hK' : IsMultSubgroup (torsionPart n K hK))
    (h : n ∣ p) : torsionPart p (torsionPart n K hK) hK' = torsionPart n K hK := SubgroupSections.ext_mem fun Z f x ↦ by
  rw [mem_torsionPart]
  refine ⟨fun hx ↦ hx.1, fun hx ↦ ⟨hx, ?_⟩⟩
  obtain ⟨m, rfl⟩ := h
  rw [pow_mul, hx.2, one_pow]

/-- XI 2.2 bis: the morphism `M_{np} ⟶ Mₙ` induced by `φₙ`. -/
noncomputable def torsionSubgroupMap (n p : ℕ) ⦃T : Over S⦄ (K : (torsionSubgroupFunctor G (n * p)).obj (op T)) :
    (torsionSubgroupFunctor G n).obj (op T) :=
  ⟨torsionPart n K.1 K.2.1, K.2.1.torsionPart n, torsionPart_torsionPart K.2.1 _ dvd_rfl⟩

/-- XI 2.2 bis, second assertion: if `G` is smooth and affine over `S`, the morphism `M_{np} ⟶ Mₙ` induced by `φₙ` is formally smooth. (SGA does not
assume that `G` is affine.) -/
theorem isFormallySmoothHom_torsionSubgroupMap [IsAffineHom G.X.hom] [Smooth G.X.hom] (n p : ℕ) :
    IsFormallySmoothHom (torsionSubgroupMap (G := G) n p) := by
  intro A _ J hJ t ⟨K₀, hK₀, hKp⟩ ⟨L, hL, hLn⟩ hKL
  have hKL' : torsionPart n K₀ hK₀ = L.res (nilIncl t J) := congrArg Subtype.val hKL
  -- first lift to a subgroup killed by `np`, then correct it
  obtain ⟨⟨K', hK'⟩, hK'₀⟩ := isFormallySmooth_multSubgroupFunctor (G := G) J hJ t ⟨K₀, hK₀⟩
  have hK'₀ : K'.res (nilIncl t J) = K₀ := congrArg Subtype.val hK'₀
  let K'' : SubgroupSections G (Over.mk t) := torsionPart (n * p) K' hK'
  have hK'' : IsMultSubgroup K'' := hK'.torsionPart _
  have hres : K''.res (nilIncl t J) = K₀ := by
    refine Eq.trans ?_ hKp
    exact (res_torsionPart hK' _).trans (torsionPart_congr _ _ hK'₀)
  obtain ⟨g, hg, hgL⟩ := exists_conjSubgroup_lift t hJ hL (hK''.torsionPart n) 1 (by
    rw [conjSubgroup_one, res_torsionPart, ← hKL']
    exact torsionPart_congr _ _ hres.symm)
  have hc : IsMultSubgroup (conjSubgroup g K'') := hK''.conj g
  refine ⟨⟨conjSubgroup g K'', hc, ?_⟩, Subtype.ext ?_, Subtype.ext ?_⟩
  · rw [← conjSubgroup_torsionPart hK'']
    congr 1
    exact torsionPart_torsionPart hK' _ dvd_rfl
  · change (conjSubgroup g K'').res (nilIncl t J) = K₀
    rw [res_conjSubgroup, hg, conjSubgroup_one, hres]
  · change torsionPart n (conjSubgroup g K'') hc = L
    rw [hgL]
    exact (conjSubgroup_torsionPart hK'' g hc).symm

end SGA.SGA3.ExposeXI
