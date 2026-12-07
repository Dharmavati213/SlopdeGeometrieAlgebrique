/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA3.ExposeXI.WeylCount
import SGA.SGA3.ExposeXII.BaseChange
import SGA.SGA3.ExposeXII.WeylSubquotient

/-!
# SGA 3, Exposé XII, 2.1 a): the order of the Weyl group

Let `G` be a smooth affine group over `S`.

* `exists_card_weylPoints`: let `R` be a subgroup of multiplicative type of `G_V`. The order of the group `W(R)` of the geometric fibres is a function on
  `V`. It is lower semicontinuous, and constant near `v` iff the quotient scheme of XI 5.9 is finite near `v`.
* `weylOrder G s`: the order of the geometric Weyl group of `G` at `s`. `card_weylPoints_of_maximal`: it can be computed with any maximal subtorus of any
  geometric fibre at `s`.
* `isOpen_setOf_le_weylOrder`: 2.1 a) for the orders. The order of the geometric Weyl group is a lower semicontinuous function on `S`.

Borel's theorem is used, as in SGA. SGA proves more: the isomorphism class of the group is lower semicontinuous, for the order relation "is a quotient of a
subgroup of".
-/

set_option backward.isDefEq.respectTransparency.types false

universe u

open CategoryTheory Limits Opposite AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory IsLocalRing
open MonObj SGA.SGA3.ExposeVIII SGA.SGA3.ExposeIX SGA.SGA3.ExposeX SGA.SGA3.ExposeXI GroupScheme

namespace SGA.SGA3.ExposeXII

section Transport

variable {S S' : Scheme.{u}} {G : Grp (Over S)}

lemma card_weylPoints {T : Over S} (K : SubgroupSections G T) : Nat.card (WeylPoints K) = (centralizerPointsOf K).relIndex (normalizerPointsOf K) := rfl

/-- The order of `W(K)`, for the inverse image under an isomorphism. -/
lemma relIndex_comap_mulEquiv {A B : Type*} [Group A] [Group B] (e : A ≃* B) (H K : Subgroup B) :
    (H.comap e.toMonoidHom).relIndex (K.comap e.toMonoidHom) = H.relIndex K := by
  rw [Subgroup.relIndex_comap, Subgroup.map_comap_eq_self_of_surjective e.surjective]

/-- The order of `W(K)` does not change under conjugation. -/
lemma card_weylPoints_conj {T : Over S} (K : SubgroupSections G T) (g : T ⟶ G.X) : Nat.card (WeylPoints (conjSubgroup g K)) = Nat.card (WeylPoints K) := by
  rw [card_weylPoints, card_weylPoints]
  let e : (T ⟶ G.X) ≃* (T ⟶ G.X) := MulAut.conj g
  have h1 : (normalizerPointsOf (conjSubgroup g K)).comap e.toMonoidHom = normalizerPointsOf K := Subgroup.ext fun x ↦ by
    change conjSubgroup (g * x * g⁻¹) (conjSubgroup g K) = conjSubgroup g K ↔ conjSubgroup x K = K
    rw [← conjSubgroup_mul]
    have h2 : g * x * g⁻¹ * g = g * x := by group
    rw [h2, conjSubgroup_mul]
    refine ⟨fun h ↦ ?_, fun h ↦ by rw [h]⟩
    exact le_antisymm ((conjSubgroup_le_iff g).mp h.le) ((conjSubgroup_le_iff g).mp h.ge)
  have h2 : (centralizerPointsOf (conjSubgroup g K)).comap e.toMonoidHom = centralizerPointsOf K := Subgroup.ext fun x ↦ by
    have h3 := centralizes_conj_iff (K := K) g (𝟙 T) x
    rw [Category.id_comp] at h3
    exact h3
  rw [← h1, ← h2, relIndex_comap_mulEquiv]

variable (q : S' ⟶ S) {T : Over S'}

lemma pullSubgroup_conjSubgroup (K : SubgroupSections ((GroupScheme.baseChange q).obj G) T) (g : T ⟶ ((GroupScheme.baseChange q).obj G).X) :
    pullSubgroup q (conjSubgroup g K) = conjSubgroup (GroupScheme.pointsMulEquiv q G.X T g) (pullSubgroup q K) := by
  have h1 := pushSubgroup_conjSubgroup q (T := T) (𝟙 _) (GroupScheme.pointsMulEquiv q G.X T g) (pullSubgroup q K)
  have h2 : (GroupScheme.pointsMulEquiv q G.X T).symm (𝟙 _ ≫ GroupScheme.pointsMulEquiv q G.X T g) = g := by
    rw [Category.id_comp, MulEquiv.symm_apply_apply]
  rw [h2, pushSubgroup_pullSubgroup] at h1
  rw [← h1, pullSubgroup_push]

/-- The order of `W(K)` does not change if a subgroup of the base change is regarded as a subgroup of `G`. -/
lemma card_weylPoints_pullSubgroup (K : SubgroupSections ((GroupScheme.baseChange q).obj G) T) :
    Nat.card (WeylPoints (pullSubgroup q K)) = Nat.card (WeylPoints K) := by
  rw [card_weylPoints, card_weylPoints]
  let e : (T ⟶ ((GroupScheme.baseChange q).obj G).X) ≃* ((Over.map q).obj T ⟶ G.X) := GroupScheme.pointsMulEquiv q G.X T
  have h1 : (normalizerPointsOf (pullSubgroup q K)).comap e.toMonoidHom = normalizerPointsOf K := Subgroup.ext fun x ↦ by
    change conjSubgroup (GroupScheme.pointsMulEquiv q G.X T x) (pullSubgroup q K) = pullSubgroup q K ↔ conjSubgroup x K = K
    rw [← pullSubgroup_conjSubgroup]
    exact ⟨fun h ↦ pullSubgroup_injective q h, fun h ↦ by rw [h]⟩
  have h2 : (centralizerPointsOf (pullSubgroup q K)).comap e.toMonoidHom = centralizerPointsOf K := Subgroup.ext fun x ↦ by
    change GroupScheme.pointsMulEquiv q G.X T x ∈ (centralizerSections (pullSubgroup q K)).carrier (𝟙 _) ↔ x ∈ (centralizerSections K).carrier (𝟙 T)
    rw [← pullSubgroup_centralizerSections, ← (Over.map q).map_id, mem_pullSubgroup_map]
  rw [← h1, ← h2, relIndex_comap_mulEquiv]

/-- The index of XI 5.10 is the order of `W(H)`. -/
lemma weylIndex_eq_card {H : Grp (Over S)} (h : H ⟶ G) (T : Over S) : weylIndex h T = Nat.card (WeylPoints (rangeSections h T)) := by
  rw [card_weylPoints, weylIndex]
  have h1 : centralizerPoints h T = centralizerPointsOf (rangeSections h T) := Subgroup.ext fun g ↦ by
    rw [mem_centralizerPoints, mem_transporter_iff, mem_centralizerPointsOf]
    constructor
    · rintro hg Z k _ ⟨y, rfl⟩
      exact mul_inv_eq_iff_eq_mul.mp (hg k y)
    · intro hg Z f y
      exact mul_inv_eq_iff_eq_mul.mpr (hg f (y ≫ h.hom.hom) ⟨y, rfl⟩)
  rw [h1]
  rfl

end Transport

section Family

variable {S : Scheme.{u}} {G : Grp (Over S)} [IsAffineHom G.X.hom] [Smooth G.X.hom]

/-- XI 5.10 over any scheme `V` over `S`: let `R` be a subgroup of multiplicative type of `G_V`. There is a scheme `W`, étale, separated and quasi-compact over
`V` (the quotient of the normalizer by the centralizer), such that the order of the group `W(R)` over an algebraically closed field is the number of
geometric points of the fibre of `W`. This number is a lower semicontinuous function on `V`. It is constant near `v` iff `W` is finite over a neighbourhood
of `v`. -/
theorem exists_card_weylPoints {V : Over S} {R : SubgroupSections G V} (hR : IsMultSubgroup R) : ∃ W : Over V.left, Etale W.hom ∧ IsSeparated W.hom ∧
    QuasiCompact W.hom ∧ (∀ (Ω : Type u) [Field Ω] [IsAlgClosed Ω] (p : Spec (.of Ω) ⟶ S) (a : Over.mk p ⟶ V),
      Finite (WeylPoints (R.res a)) ∧ Nat.card (WeylPoints (R.res a)) = W.hom.geometricFiberCard (a.left (closedPoint Ω))) ∧
    (∀ v : V.left, ∃ U : V.left.Opens, v ∈ U ∧ ∀ v' ∈ U, W.hom.geometricFiberCard v ≤ W.hom.geometricFiberCard v') ∧
    ∀ v : V.left, (∃ U : V.left.Opens, v ∈ U ∧ ∀ v' ∈ U, W.hom.geometricFiberCard v' = W.hom.geometricFiberCard v) ↔
      ∃ U : V.left.Opens, v ∈ U ∧ IsFinite (W.hom ∣_ U) := by
  obtain ⟨H, h, hH, hft, hm, rfl⟩ := hR
  obtain ⟨N, c, grp, hmon, W, ρ, hc, hrange, het, hsep, hqc, hρs, hρsurj, hρ, hcount, hsc, hfin⟩ := exists_weylScheme_count h hH
  have key (Ω : Type u) [Field Ω] [IsAlgClosed Ω] (b : Spec (.of Ω) ⟶ V.left) (p : Spec (.of Ω) ⟶ S) (hp : b ≫ V.hom = p) :
      Finite (WeylPoints ((SubgroupSections.image h).res (Over.homMk b hp : Over.mk p ⟶ V))) ∧
        Nat.card (WeylPoints ((SubgroupSections.image h).res (Over.homMk b hp : Over.mk p ⟶ V))) = W.hom.geometricFiberCard (b (closedPoint Ω)) := by
    subst hp
    have e1 : (SubgroupSections.image h).res (Over.homMk b rfl : Over.mk (b ≫ V.hom) ⟶ V) = pullSubgroup V.hom (rangeSections h (Over.mk b)) :=
      (pullSubgroup_rangeSections h (Over.mk b)).symm
    have hcard : Nat.card (WeylPoints ((SubgroupSections.image h).res (Over.homMk b rfl : Over.mk (b ≫ V.hom) ⟶ V))) =
        W.hom.geometricFiberCard (b (closedPoint Ω)) := by
      rw [e1]
      refine (card_weylPoints_pullSubgroup V.hom (rangeSections h (Over.mk b))).trans ?_
      rw [← weylIndex_eq_card]
      exact hcount Ω b
    refine ⟨Nat.finite_of_card_ne_zero ?_, hcard⟩
    -- the number is not zero: the unit section
    rw [hcard, ← W.hom.natCard_pointsOver' b (W.hom.finite_preimage_singleton _)]
    have hf : Finite (W.hom.PointsOver b) := W.hom.finite_pointsOver' b (W.hom.finite_preimage_singleton _)
    let o : Over.mk b ⟶ W := (1 : Over.mk b ⟶ N) ≫ ρ
    have hne : Nonempty (W.hom.PointsOver b) := ⟨⟨o.left, Over.w o⟩⟩
    exact Nat.card_pos.ne'
  exact ⟨W, het, hsep, hqc, fun Ω _ _ p a ↦ key Ω a.left p (Over.w a), hsc, hfin⟩

end Family

section Order

variable {S : Scheme.{u}} {G : Grp (Over S)} [IsAffineHom G.X.hom] [Smooth G.X.hom]

/-- The group `W(L)` of a subgroup of multiplicative type over an algebraically closed field is finite. -/
lemma finite_weylPoints {Ω : Type u} [Field Ω] [IsAlgClosed Ω] {q : Spec (.of Ω) ⟶ S} {L : SubgroupSections G (Over.mk q)} (hL : IsMultSubgroup L) :
    Finite (WeylPoints L) := by
  obtain ⟨W, -, -, -, h, -, -⟩ := exists_card_weylPoints hL
  have h1 := (h Ω q (𝟙 _)).1
  rwa [SubgroupSections.res_id] at h1

/-- The order of `W(L)` does not change over a larger algebraically closed field. -/
lemma card_weylPoints_res {Ω Ω' : Type u} [Field Ω] [IsAlgClosed Ω] [Field Ω'] [IsAlgClosed Ω'] {q : Spec (.of Ω) ⟶ S} {q' : Spec (.of Ω') ⟶ S}
    {L : SubgroupSections G (Over.mk q)} (hL : IsMultSubgroup L) (j : Over.mk q' ⟶ Over.mk q) :
    Nat.card (WeylPoints (L.res j)) = Nat.card (WeylPoints L) := by
  obtain ⟨W, -, -, -, h, -, -⟩ := exists_card_weylPoints hL
  have h1 := (h Ω q (𝟙 _)).2
  rw [SubgroupSections.res_id] at h1
  rw [h1, (h Ω' q' j).2]
  exact congrArg W.hom.geometricFiberCard (Subsingleton.elim (α := PrimeSpectrum Ω) _ _)

variable (G) in
/-- XII 2: the order of the geometric Weyl group of `G` at `s`: the order of `W(L)`, for a maximal subtorus `L` of the geometric fibre. It does not depend on
the choice, see `card_weylPoints_of_maximal`. -/
noncomputable def weylOrder (s : S) : ℕ :=
  Nat.card (WeylPoints (exists_subtorus_of_isAlgClosed (G := G) s (geomPointOver s) (geomPointOver_apply s)).choose)

/-- The order of the geometric Weyl group at `s` is the order of `W(L)`, for every maximal subtorus `L` over every algebraically closed field over `s`.
(This uses Borel's theorem.) -/
theorem card_weylPoints_of_maximal (hB : MaximalToriConjugateStatement.{u}) {Ω : Type u} [Field Ω] [IsAlgClosed Ω] {q : Spec (.of Ω) ⟶ S}
    {L : SubgroupSections G (Over.mk q)} (hL : Maximal IsTorusSubgroup L) : Nat.card (WeylPoints L) = weylOrder G (q (closedPoint Ω)) := by
  let s := q (closedPoint Ω)
  let hex := exists_subtorus_of_isAlgClosed (G := G) s (geomPointOver s) (geomPointOver_apply s)
  have hL₀ : Maximal IsTorusSubgroup hex.choose := maximal_of_hasRankAt hex.choose_spec.1.1 (by
    rw [geomPointOver_apply]
    exact hex.choose_spec.2)
  -- an algebraically closed field over both
  have hto (p : Over S) : (toUnit p).left = p.hom := (Category.comp_id _).symm.trans (Over.w (toUnit p))
  obtain ⟨l, _, p, d, d₀, -, -, -⟩ := exists_common_point (toUnit (Over.mk q)) (toUnit (Over.mk (geomPointOver s))) (closedPoint Ω) (closedPoint _) (by
    rw [hto, hto]
    exact (geomPointOver_apply s).symm)
  let b : Over.mk (Spec.map (CommRingCat.ofHom (algebraMap l (AlgebraicClosure l))) ≫ p) ⟶ Over.mk p := Over.homMk (Spec.map _) rfl
  have h1 : Maximal IsTorusSubgroup (L.res (b ≫ d)) := (maximal_res_iff hL.1 (b ≫ d)).mpr hL
  have h2 : Maximal IsTorusSubgroup (hex.choose.res (b ≫ d₀)) := (maximal_res_iff hL₀.1 (b ≫ d₀)).mpr hL₀
  obtain ⟨g, hg⟩ := exists_conj_of_maximal hB h1 h2
  rw [← card_weylPoints_res hL.1.1 (b ≫ d), ← card_weylPoints_conj _ g, hg]
  exact card_weylPoints_res hL₀.1.1 (b ≫ d₀)

/-- XII 2.3 for the geometric fibres: if `R` is a subtorus over an algebraically closed field over `s`, the order of `W(R)` is at most the order of the
geometric Weyl group at `s`. (This uses Borel's theorem.) -/
theorem card_weylPoints_le (hB : MaximalToriConjugateStatement.{u}) {Ω : Type u} [Field Ω] [IsAlgClosed Ω] {q : Spec (.of Ω) ⟶ S}
    {R : SubgroupSections G (Over.mk q)} (hR : IsTorusSubgroup R) : Nat.card (WeylPoints R) ≤ weylOrder G (q (closedPoint Ω)) := by
  obtain ⟨L, hle, hL⟩ := exists_maximal_subtorus_ge hR
  rw [← card_weylPoints_of_maximal hB hL]
  have hfin := finite_weylPoints hL.1.1
  -- pass to the base change to the field
  let R' : SubgroupSections ((GroupScheme.baseChange q).obj G) (Over.mk (𝟙 (Spec (.of Ω)))) := fibreSubgroup R
  let L' : SubgroupSections ((GroupScheme.baseChange q).obj G) (Over.mk (𝟙 (Spec (.of Ω)))) := fibreSubgroup L
  have hcard (N : SubgroupSections G (Over.mk q)) : Nat.card (WeylPoints (fibreSubgroup N)) = Nat.card (WeylPoints N) := by
    let N₀ : SubgroupSections G ((Over.map q).obj (Over.mk (𝟙 (Spec (.of Ω))))) := N.res (unitToOver (Over.mk q)).hom
    have h1 : pullSubgroup q (fibreSubgroup N) = N₀ := pullSubgroup_pushSubgroup q _ N
    rw [← card_weylPoints_pullSubgroup q (fibreSubgroup N), h1]
    -- `N₀` is `N`, up to the isomorphism `𝟙 ≫ q = q`
    let i := unitToOver (Over.mk q)
    let e : (Over.mk q ⟶ G.X) ≃* ((Over.map q).obj (Over.mk (𝟙 (Spec (.of Ω)))) ⟶ G.X) :=
      { toFun x := i.hom ≫ x
        invFun x := i.inv ≫ x
        left_inv x := by simp
        right_inv x := by simp
        map_mul' x y := MonObj.comp_mul _ _ _ }
    rw [card_weylPoints, card_weylPoints]
    have k1 : (normalizerPointsOf N₀).comap e.toMonoidHom = normalizerPointsOf N := Subgroup.ext fun x ↦ by
      change conjSubgroup (i.hom ≫ x) (N.res i.hom) = N.res i.hom ↔ conjSubgroup x N = N
      rw [← res_conjSubgroup]
      refine ⟨fun h ↦ ?_, fun h ↦ by rw [h]⟩
      have h2 := congrArg (SubgroupSections.res i.inv) h
      rwa [← SubgroupSections.res_comp, ← SubgroupSections.res_comp, Iso.inv_hom_id, SubgroupSections.res_id, SubgroupSections.res_id] at h2
    have k2 : (centralizerPointsOf N₀).comap e.toMonoidHom = centralizerPointsOf N := Subgroup.ext fun x ↦ by
      change i.hom ≫ x ∈ (centralizerSections (N.res i.hom)).carrier (𝟙 _) ↔ x ∈ (centralizerSections N).carrier (𝟙 _)
      rw [← res_centralizerSections, SubgroupSections.mem_res, Category.id_comp]
      have h3 := mem_carrier_iso (centralizerSections N) i (𝟙 _) x
      rwa [Category.comp_id] at h3
    rw [← k1, ← k2, relIndex_comap_mulEquiv]
  have hR' : IsTorusSubgroup R' := (isTorusSubgroup_fibreSubgroup_iff hR.1).mpr hR
  obtain ⟨H, π, hπ⟩ := exists_subgroup_weylPoints hB hR' (maximal_fibreSubgroup hL) (fibreSubgroup_mono hle)
  have hfin' : Finite (WeylPoints L') := Nat.finite_of_card_ne_zero (by
    rw [hcard]
    exact Nat.card_pos.ne')
  rw [← hcard R, ← hcard L]
  exact (Nat.card_le_card_of_surjective π hπ).trans (Subgroup.card_le_card_group H)

variable (G) in
/-- XII 2.1 a), for the orders of the groups: let `G` be a smooth affine group over `S`. The points `s` where the order of the geometric Weyl group is at least
`n` form an open set. (SGA: the isomorphism class `w(s)` of the group is lower semicontinuous, where `w ≤ w'` means "is a quotient of a subgroup of".
This uses Borel's theorem.) -/
theorem isOpen_setOf_le_weylOrder (hB : MaximalToriConjugateStatement.{u}) (n : ℕ) : IsOpen {s : S | n ≤ weylOrder G s} := by
  refine isOpen_iff_forall_mem_open.mpr fun s hs ↦ ?_
  obtain ⟨V, f, R, hf, ⟨v, hv⟩, hR, hr⟩ := exists_etale_subtorus (G := G) s
  obtain ⟨W, -, -, -, hcount, hsc, -⟩ := exists_card_weylPoints hR.1
  -- near `v` the number does not get smaller
  obtain ⟨U, hvU, hU⟩ := hsc v
  have hgeom (w : V) : Nat.card (WeylPoints (R.res (Over.homMk (geomPointOver w) rfl : Over.mk (geomPointOver w ≫ f) ⟶ Over.mk f))) =
      W.hom.geometricFiberCard w := by
    rw [(hcount _ _ _).2]
    exact congrArg W.hom.geometricFiberCard (geomPointOver_apply w)
  have hv₁ : W.hom.geometricFiberCard v = weylOrder G s := by
    rw [← hgeom v, card_weylPoints_of_maximal hB (maximal_of_hasRankAt (hR.1.res _) ?_)]
    · rw [Scheme.Hom.comp_apply, geomPointOver_apply, hv]
    · refine (hasTypeAt_res_iff _ _).mpr ?_
      rw [Scheme.Hom.comp_apply, geomPointOver_apply, hv]
      exact hr _
  let U' : V.Opens := U
  refine ⟨f '' U', ?_, f.isOpenMap _ U'.isOpen, ⟨v, hvU, hv⟩⟩
  rintro _ ⟨w, hw, rfl⟩
  have h1 := card_weylPoints_le hB (hR.res (Over.homMk (geomPointOver w) rfl : Over.mk (geomPointOver w ≫ f) ⟶ Over.mk f))
  rw [hgeom w, Scheme.Hom.comp_apply, geomPointOver_apply] at h1
  have h2 : n ≤ weylOrder G s := hs
  rw [← hv₁] at h2
  exact h2.trans ((hU w hw).trans h1)

/-- XII 2.1 b), in part: let `K` be a maximal torus of `G_V`. The order of the group `W(K)` at the geometric points over `v` is the order of the geometric
Weyl group of `G` at the image of `v`. So the order of the geometric Weyl group is constant near `v` iff the quotient scheme of XI 5.9 is finite near `v`.
(SGA: conditions (i bis), (ii) and (ii bis). This uses Borel's theorem.) -/
theorem weylOrder_eq_iff_isFinite (hB : MaximalToriConjugateStatement.{u}) {V : Over S} {K : SubgroupSections G V} (hK : IsMaximalTorus K) :
    ∃ W : Over V.left, Etale W.hom ∧ IsSeparated W.hom ∧ QuasiCompact W.hom ∧
      (∀ (Ω : Type u) [Field Ω] [IsAlgClosed Ω] (p : Spec (.of Ω) ⟶ S) (a : Over.mk p ⟶ V),
        Nat.card (WeylPoints (K.res a)) = W.hom.geometricFiberCard (a.left (closedPoint Ω))) ∧
      (∀ v : V.left, W.hom.geometricFiberCard v = weylOrder G (V.hom v)) ∧
      ∀ v : V.left, (∃ U : V.left.Opens, v ∈ U ∧ ∀ v' ∈ U, weylOrder G (V.hom v') = weylOrder G (V.hom v)) ↔
        ∃ U : V.left.Opens, v ∈ U ∧ IsFinite (W.hom ∣_ U) := by
  obtain ⟨W, het, hsep, hqc, hcount, -, hfin⟩ := exists_card_weylPoints hK.1.1
  have h (v : V.left) : W.hom.geometricFiberCard v = weylOrder G (V.hom v) := by
    let a : Over.mk (geomPointOver v ≫ V.hom) ⟶ V := Over.homMk (geomPointOver v) rfl
    have h1 := (hcount _ _ a).2
    have h2 : a.left (closedPoint _) = v := geomPointOver_apply v
    rw [h2, card_weylPoints_of_maximal hB (hK.2 _ _ a), Scheme.Hom.comp_apply, geomPointOver_apply] at h1
    exact h1.symm
  refine ⟨W, het, hsep, hqc, fun Ω _ _ p a ↦ (hcount Ω p a).2, h, fun v ↦ ?_⟩
  rw [← hfin v]
  simp only [h]

end Order

end SGA.SGA3.ExposeXII
