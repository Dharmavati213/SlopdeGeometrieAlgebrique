/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import Mathlib.Order.Minimal
import SGA.SGA3.ExposeXII.ReductiveRank

/-!
# SGA 3, Exposé XII, 1.0–1.4: maximal tori

Let `G` be a smooth affine group over `S`.

* `exists_maximal_subtorus_ge`: over a field, every subtorus is contained in a maximal one.
* `maximal_res_iff`: 1.2. A subtorus over an algebraically closed field is maximal iff it is so over a larger algebraically closed field.
* `IsMaximalTorus`: 1.3. A subgroup of `G_T` is a maximal torus if it is a torus, and its geometric fibres are maximal subtori.
* `isMaximalTorus_iff`: one geometric point over each point of `T` is enough.
* `IsMaximalTorus.res`: 1.4, stable under base change. `IsMaximalTorus.eq_of_le`: 1.4, a maximal torus is maximal in the set of the subtori.
* `MaximalToriConjugateStatement`: Borel's theorem that two maximal tori of a smooth affine group over an algebraically closed field are conjugate.
  SGA 3 quotes it from the Chevalley seminar ("BIBLE" 6, th. 4 c)). It is not proved here; it is a hypothesis of the theorems that use it.
* `exists_conj_of_maximal`: the same for the geometric fibres of a group over `S`. `hasRankAt_of_isMaximalTorus`: a maximal torus has the rank
  `reductiveRank G s` at all points over `s`.
-/

set_option backward.isDefEq.respectTransparency.types false

universe u

open CategoryTheory Limits Opposite AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory IsLocalRing
open MonObj SGA.SGA3.ExposeVIII SGA.SGA3.ExposeIX SGA.SGA3.ExposeX SGA.SGA3.ExposeXI GroupScheme

namespace SGA.SGA3.ExposeXII

variable {S : Scheme.{u}} {G : Grp (Over S)} {T T' : Over S} [IsAffineHom G.X.hom] [Smooth G.X.hom]

section Field

variable {k : Type u} [Field k] {q : Spec (.of k) ⟶ S}

/-- Over a field, a subtorus whose rank is the reductive rank is maximal. -/
lemma maximal_of_hasRankAt {L : SubgroupSections G (Over.mk q)} (hL : IsMultSubgroup L)
    (hr : HasRankAt L (closedPoint k) (reductiveRank G (q (closedPoint k)))) : Maximal IsTorusSubgroup L := by
  refine ⟨isTorusSubgroup_of_hasRankAt hL hr, fun L' hL' hle ↦ ?_⟩
  obtain ⟨r, hr'⟩ := hL'.2 (closedPoint k)
  have h1 : r ≤ reductiveRank G (q (closedPoint k)) := hr'.le_reductiveRank hL'.1
  have h2 := HasRankAt.le_of_le hle hr hr'
  obtain rfl := le_antisymm h1 h2
  exact (eq_of_le_of_hasRankAt_field hL hL'.1 hle hr hr').ge

/-- Over a field, every subtorus is contained in a maximal one. -/
theorem exists_maximal_subtorus_ge {L : SubgroupSections G (Over.mk q)} (hL : IsTorusSubgroup L) : ∃ L', L ≤ L' ∧ Maximal IsTorusSubgroup L' := by
  let P : Set ℕ := {r | ∃ L', L ≤ L' ∧ IsTorusSubgroup L' ∧ HasRankAt L' (closedPoint k) r}
  have hne : P.Nonempty := by
    obtain ⟨r, hr⟩ := hL.2 (closedPoint k)
    exact ⟨r, L, le_rfl, hL, hr⟩
  have hbdd : BddAbove P := ⟨reductiveRank G (q (closedPoint k)), fun r ⟨L', _, hL', hr⟩ ↦ hr.le_reductiveRank hL'.1⟩
  obtain ⟨L', hle, hL', hr⟩ := Nat.sSup_mem hne hbdd
  refine ⟨L', hle, hL', fun L'' hL'' hle' ↦ ?_⟩
  obtain ⟨r, hr'⟩ := hL''.2 (closedPoint k)
  have h1 : r ≤ sSup P := le_csSup hbdd ⟨L'', hle.trans hle', hL'', hr'⟩
  have h2 := HasRankAt.le_of_le hle' hr hr'
  rw [le_antisymm h1 h2] at hr'
  exact (eq_of_le_of_hasRankAt_field hL'.1 hL''.1 hle' hr hr').ge

variable {k' : Type u} [Field k'] {q' : Spec (.of k') ⟶ S}

omit [IsAffineHom G.X.hom] [Smooth G.X.hom] in
/-- The rank of a subtorus over a larger field. -/
lemma hasRankAt_res_field {L : SubgroupSections G (Over.mk q)} (j : Over.mk q' ⟶ Over.mk q) {r : ℕ} :
    HasRankAt (L.res j) (closedPoint k') r ↔ HasRankAt L (closedPoint k) r := by
  have h1 : j.left (closedPoint k') = closedPoint k := Subsingleton.elim (α := PrimeSpectrum k) _ _
  have h2 := hasTypeAt_res_iff (K := L) (M := TorusChar.{u} r) j (closedPoint k')
  rw [h1] at h2
  exact h2

/-- XII 1.2: let `G` be a smooth affine group, and `L` a subtorus over an algebraically closed field `Ω`. Then `L` is maximal iff it is maximal over a
larger algebraically closed field `Ω'`. (SGA: any algebraic group over `Ω`.) -/
theorem maximal_res_iff [IsAlgClosed k] {L : SubgroupSections G (Over.mk q)} (hL : IsTorusSubgroup L) (j : Over.mk q' ⟶ Over.mk q) :
    Maximal IsTorusSubgroup (L.res j) ↔ Maximal IsTorusSubgroup L := by
  obtain ⟨r, hr⟩ := hL.2 (closedPoint k)
  have hrj : HasRankAt (L.res j) (closedPoint k') r := (hasRankAt_res_field j).mpr hr
  constructor
  · intro h
    refine ⟨hL, fun L' hL' hle ↦ ?_⟩
    obtain ⟨r', hr'⟩ := hL'.2 (closedPoint k)
    have h1 : L.res j = L'.res j := le_antisymm (res_mono hle j) (h.2 (hL'.res j) (res_mono hle j))
    have h2 : HasRankAt (L'.res j) (closedPoint k') r' := (hasRankAt_res_field j).mpr hr'
    rw [← h1] at h2
    obtain rfl := hrj.eq h2
    exact (eq_of_le_of_hasRankAt_field hL.1 hL'.1 hle hr hr').ge
  · intro h
    refine ⟨hL.res j, fun L'' hL'' hle ↦ ?_⟩
    obtain ⟨r'', hr''⟩ := hL''.2 (closedPoint k')
    -- the subgroups that contain `L`, as a closed subscheme of the scheme of all subgroups
    obtain ⟨Y, y, hs, -, hy⟩ := exists_subgroupScheme G
    obtain ⟨z, hz, -⟩ := existsUnique_toSubgroupScheme y hy hL''.1
    have hz : y.1.res z = L'' := hz
    let P : Over S := Over.mk q ⊗ Y
    obtain ⟨C, c, hc, hC⟩ := exists_closed_le (hL.1.res (fst (Over.mk q) Y)) (y.2.res (snd (Over.mk q) Y))
    obtain ⟨l, hl⟩ := (hC (lift j z)).mp fun Z e x hx ↦ by
      rw [SubgroupSections.mem_res, Category.assoc, lift_fst] at hx
      rw [SubgroupSections.mem_res, Category.assoc, lift_snd]
      have h1 : x ∈ L''.carrier e := hle e hx
      rw [← hz] at h1
      exact h1
    let g : C.left ⟶ Spec (.of k) := c.left ≫ (fst (Over.mk q) Y).left
    have hg : LocallyOfFiniteType g := by
      have h1 : LocallyOfFiniteType (fst (Over.mk q) Y).left := inferInstanceAs (LocallyOfFiniteType (pullback.fst q Y.hom))
      infer_instance
    let v : C ⟶ Y := c ≫ snd (Over.mk q) Y
    have hlr : HasRankAt (y.1.res v) (l.left (closedPoint k')) r'' := by
      refine (hasTypeAt_res_iff l (closedPoint k')).mp ?_
      rw [← SubgroupSections.res_comp]
      change HasRankAt (y.1.res (l ≫ c ≫ snd (Over.mk q) Y)) (closedPoint k') r''
      rw [← Category.assoc, hl, lift_snd, hz]
      exact hr''
    obtain ⟨p, hp, hpr⟩ := exists_section_of_isLocallyClosed g (isClopen_hasRankAt (y.2.res v) r'').isOpen.isLocallyClosed ⟨_, hlr⟩
    let p' : Over.mk q ⟶ C := Over.homMk p (by
      rw [← Over.w c, ← Over.w (fst (Over.mk q) Y)]
      change p ≫ c.left ≫ (fst (Over.mk q) Y).left ≫ q = q
      rw [← Category.assoc c.left, ← Category.assoc]
      exact (congrArg (· ≫ q) hp).trans (Category.id_comp q))
    have hp' : p' ≫ c ≫ fst (Over.mk q) Y = 𝟙 _ := Over.OverMorphism.ext hp
    let L' : SubgroupSections G (Over.mk q) := y.1.res (p' ≫ v)
    have hL'r : HasRankAt L' (closedPoint k) r'' := by
      change HasRankAt (y.1.res (p' ≫ v)) (closedPoint k) r''
      rw [SubgroupSections.res_comp]
      exact (hasTypeAt_res_iff p' _).mpr hpr
    have hL' : IsTorusSubgroup L' := isTorusSubgroup_of_hasRankAt (y.2.res _) hL'r
    have hLL' : L ≤ L' := fun Z e x hx ↦ by
      have h1 := (hC (p' ≫ c)).mpr ⟨p', rfl⟩ e x
      rw [SubgroupSections.mem_res, SubgroupSections.mem_res] at h1
      have h2 : (e ≫ p' ≫ c) ≫ fst (Over.mk q) Y = e := by
        rw [Category.assoc, Category.assoc, hp', Category.comp_id]
      have h3 : (e ≫ p' ≫ c) ≫ snd (Over.mk q) Y = e ≫ p' ≫ v := by rw [Category.assoc, Category.assoc]
      rw [h2, h3] at h1
      exact h1 hx
    have h1 : L = L' := le_antisymm hLL' (h.2 hL' hLL')
    rw [← h1] at hL'r
    obtain rfl := hr.eq hL'r
    exact (eq_of_le_of_hasRankAt_field (hL.1.res j) hL''.1 hle hrj hr'').ge

end Field

section Definition

omit [IsAffineHom G.X.hom] [Smooth G.X.hom] in
/-- XII 1.3: a subgroup `K` of `G_T` is a maximal torus of `G_T` if it is a torus, and if for every point of `T` with values in an algebraically closed
field, the fibre of `K` is maximal in the set of the subtori of the fibre of `G`. (SGA uses the algebraic closures of the residue fields only. This is the
same, see `isMaximalTorus_iff`.) -/
def IsMaximalTorus (K : SubgroupSections G T) : Prop :=
  IsTorusSubgroup K ∧ ∀ (Ω : Type u) [Field Ω] [IsAlgClosed Ω] (q : Spec (.of Ω) ⟶ S) (c : Over.mk q ⟶ T), Maximal IsTorusSubgroup (K.res c)

omit [IsAffineHom G.X.hom] [Smooth G.X.hom] in
/-- XII 1.4: maximal tori are stable under base change. -/
lemma IsMaximalTorus.res {K : SubgroupSections G T} (hK : IsMaximalTorus K) (g : T' ⟶ T) : IsMaximalTorus (K.res g) :=
  ⟨hK.1.res g, fun Ω _ _ q c ↦ by
    rw [← SubgroupSections.res_comp]
    exact hK.2 Ω q (c ≫ g)⟩

/-- XII 1.3, 1.4: a torus `K` is a maximal torus of `G_T` if and only if every point of `T` is the image of one point with values in an algebraically
closed field where the fibre of `K` is a maximal subtorus. -/
theorem isMaximalTorus_iff {K : SubgroupSections G T} : IsMaximalTorus K ↔ IsTorusSubgroup K ∧ ∀ t : T.left, ∃ (Ω : Type u) (_ : Field Ω)
    (_ : IsAlgClosed Ω) (q : Spec (.of Ω) ⟶ S) (c : Over.mk q ⟶ T), c.left (closedPoint Ω) = t ∧ Maximal IsTorusSubgroup (K.res c) := by
  refine ⟨fun h ↦ ⟨h.1, fun t ↦ ?_⟩, fun h ↦ ⟨h.1, fun Ω _ _ q c ↦ ?_⟩⟩
  · let c : Over.mk (geomPointOver t ≫ T.hom) ⟶ T := Over.homMk (geomPointOver t) rfl
    exact ⟨_, inferInstance, inferInstance, _, c, geomPointOver_apply t, h.2 _ _ c⟩
  · obtain ⟨Ω₁, _, _, q₁, c₁, hc₁, hm⟩ := h.2 (c.left (closedPoint Ω))
    obtain ⟨l, _, p, d, d₁, hdd, -, -⟩ := exists_common_point c c₁ (closedPoint Ω) (closedPoint Ω₁) hc₁.symm
    -- an algebraically closed field over both
    let a : Over.mk (Spec.map (CommRingCat.ofHom (algebraMap l (AlgebraicClosure l))) ≫ p) ⟶ Over.mk p := Over.homMk (Spec.map _) rfl
    have h1 : Maximal IsTorusSubgroup ((K.res c₁).res (a ≫ d₁)) := (maximal_res_iff (h.1.res c₁) (a ≫ d₁)).mpr hm
    refine (maximal_res_iff (h.1.res c) (a ≫ d)).mp ?_
    rw [← SubgroupSections.res_comp, Category.assoc] at h1 ⊢
    rw [hdd]
    exact h1

/-- A subtorus whose rank is everywhere the reductive rank is a maximal torus. -/
theorem isMaximalTorus_of_hasRankAt {K : SubgroupSections G T} (hK : IsMultSubgroup K)
    (hr : ∀ t : T.left, HasRankAt K t (reductiveRank G (T.hom t))) : IsMaximalTorus K := by
  refine ⟨⟨hK, fun t ↦ ⟨_, hr t⟩⟩, fun Ω _ _ q c ↦ maximal_of_hasRankAt (hK.res c) ?_⟩
  refine (hasTypeAt_res_iff c (closedPoint Ω)).mpr ?_
  have h1 : T.hom (c.left (closedPoint Ω)) = q (closedPoint Ω) := by
    rw [← Scheme.Hom.comp_apply, Over.w c]
    rfl
  have h2 := hr (c.left (closedPoint Ω))
  rwa [h1] at h2

omit [IsAffineHom G.X.hom] [Smooth G.X.hom] in
/-- XII 1.4: a maximal torus is maximal in the set of the subtori. -/
theorem IsMaximalTorus.eq_of_le {K K' : SubgroupSections G T} (hK : IsMaximalTorus K) (hK' : IsTorusSubgroup K') (hle : K ≤ K') : K = K' := by
  refine eq_of_le_of_hasRankAt hK.1.1 hK'.1 hle fun t ↦ ?_
  let c : Over.mk (geomPointOver t ≫ T.hom) ⟶ T := Over.homMk (geomPointOver t) rfl
  have hc : c.left (closedPoint _) = t := geomPointOver_apply t
  have h1 : K.res c = K'.res c := le_antisymm (res_mono hle c) ((hK.2 _ _ c).2 (hK'.res c) (res_mono hle c))
  obtain ⟨r, hr⟩ := hK.1.2 t
  refine ⟨r, hr, ?_⟩
  rw [← hc] at hr ⊢
  refine (hasTypeAt_res_iff c (closedPoint _)).mp ?_
  rw [← h1]
  exact (hasTypeAt_res_iff c (closedPoint _)).mpr hr

omit [IsAffineHom G.X.hom] in
/-- The conjugates of a maximal torus are maximal tori. -/
lemma IsMaximalTorus.conj [IsAffineHom G.X.hom] {K : SubgroupSections G T} (hK : IsMaximalTorus K) (g : T ⟶ G.X) : IsMaximalTorus (conjSubgroup g K) := by
  refine ⟨hK.1.conj g, fun Ω _ _ q c ↦ ⟨(hK.1.conj g).res c, fun L hL hle ↦ ?_⟩⟩
  rw [res_conjSubgroup] at hle ⊢
  have h1 : K.res c ≤ conjSubgroup (c ≫ g)⁻¹ L := by
    rw [← conjSubgroup_le_iff (c ≫ g), ← conjSubgroup_mul, mul_inv_cancel, conjSubgroup_one]
    exact hle
  have h2 := (hK.2 Ω q c).2 (hL.conj _) h1
  rw [← conjSubgroup_le_iff (c ≫ g), ← conjSubgroup_mul, mul_inv_cancel, conjSubgroup_one] at h2
  exact h2

end Definition

section Borel

/-- Borel's theorem: two maximal tori of a smooth affine group over an algebraically closed field are conjugate by a point of the group with values in
this field. (SGA 3 XII 1.0 quotes this from the Chevalley seminar 1956–58, "BIBLE", exposé 6, theorem 4 c).) It is proved in `BorelConjugacy`. -/
def MaximalToriConjugateStatement : Prop :=
  ∀ (Ω : Type u) [Field Ω] [IsAlgClosed Ω] (G : Grp (Over (Spec (.of Ω)))) [IsAffineHom G.X.hom] [Smooth G.X.hom]
    (L L' : SubgroupSections G (Over.mk (𝟙 (Spec (.of Ω))))), Maximal IsTorusSubgroup L → Maximal IsTorusSubgroup L' →
    ∃ g : Over.mk (𝟙 (Spec (.of Ω))) ⟶ G.X, conjSubgroup g L = L'

variable {k : Type u} [Field k] {q : Spec (.of k) ⟶ S}

omit [IsAffineHom G.X.hom] [Smooth G.X.hom] in
/-- A subgroup of the fibre of `G` at `q`, as a subgroup of the base change of `G` along `q`. -/
noncomputable def fibreSubgroup (L : SubgroupSections G (Over.mk q)) :
    SubgroupSections ((GroupScheme.baseChange q).obj G) (Over.mk (𝟙 (Spec (.of k)))) :=
  pushSubgroup q (unitToOver (Over.mk q)).hom L

omit [IsAffineHom G.X.hom] [Smooth G.X.hom] in
lemma mem_fibreSubgroup {L : SubgroupSections G (Over.mk q)} {Z : Over (Spec (.of k))} (t : Z ⟶ Over.mk (𝟙 (Spec (.of k))))
    (x : Z ⟶ ((GroupScheme.baseChange q).obj G).X) : x ∈ (fibreSubgroup L).carrier t ↔
      GroupScheme.pointsMulEquiv q G.X Z x ∈ L.carrier ((Over.map q).map t ≫ (unitToOver (Over.mk q)).hom) := Iff.rfl

omit [IsAffineHom G.X.hom] [Smooth G.X.hom] in
lemma pull_fibreSubgroup (L : SubgroupSections G (Over.mk q)) : (pullSubgroup q (fibreSubgroup L)).res (unitToOver (Over.mk q)).inv = L := by
  rw [fibreSubgroup, pullSubgroup_pushSubgroup, ← SubgroupSections.res_comp, Iso.inv_hom_id, SubgroupSections.res_id]

omit [IsAffineHom G.X.hom] [Smooth G.X.hom] in
lemma fibreSubgroup_injective {L L' : SubgroupSections G (Over.mk q)} (h : fibreSubgroup L = fibreSubgroup L') : L = L' := by
  rw [← pull_fibreSubgroup L, h, pull_fibreSubgroup]

omit [IsAffineHom G.X.hom] [Smooth G.X.hom] in
lemma fibreSubgroup_pull (L : SubgroupSections ((GroupScheme.baseChange q).obj G) (Over.mk (𝟙 (Spec (.of k))))) :
    fibreSubgroup ((pullSubgroup q L).res (unitToOver (Over.mk q)).inv) = L := SubgroupSections.ext_mem fun Z t x ↦ by
  rw [mem_fibreSubgroup, SubgroupSections.mem_res, Category.assoc, Iso.hom_inv_id, Category.comp_id, mem_pullSubgroup_map]

omit [IsAffineHom G.X.hom] [Smooth G.X.hom] in
lemma fibreSubgroup_mono {L L' : SubgroupSections G (Over.mk q)} (h : L ≤ L') : fibreSubgroup L ≤ fibreSubgroup L' := fun _ _ _ hx ↦ h _ hx

omit [IsAffineHom G.X.hom] [Smooth G.X.hom] in
lemma pullSubgroup_mono {L L' : SubgroupSections ((GroupScheme.baseChange q).obj G) (Over.mk (𝟙 (Spec (.of k))))} (h : L ≤ L') :
    (pullSubgroup q L).res (unitToOver (Over.mk q)).inv ≤ (pullSubgroup q L').res (unitToOver (Over.mk q)).inv :=
  fun _ f _ hx ↦ h (upHom q (f ≫ (unitToOver (Over.mk q)).inv)) hx

omit [IsAffineHom G.X.hom] [Smooth G.X.hom] in
/-- A subgroup of the fibre is a torus iff it is one as a subgroup of the base change. -/
lemma isTorusSubgroup_fibreSubgroup_iff {L : SubgroupSections G (Over.mk q)} (hL : IsMultSubgroup L) :
    IsTorusSubgroup (fibreSubgroup L) ↔ IsTorusSubgroup L := by
  obtain ⟨H, h, hH, hft, hm, rfl⟩ := hL
  have h1 : fibreSubgroup (SubgroupSections.image h) =
      SubgroupSections.image (homOfSectionsOver (constSections h (Over.mk (𝟙 (Spec (.of k)))))) :=
    (pushSubgroup_image h).trans (image_homOfSectionsOver _).symm
  have hmono : Mono (homOfSectionsOver (constSections h (Over.mk (𝟙 (Spec (.of k)))))).hom.hom :=
    mono_homOfSectionsOver fun _ _ _ _ hxy ↦ (cancel_mono h.hom.hom).mp hxy
  rw [h1, isTorusSubgroup_image_iff (T := Over.mk q) h hH]
  have hH' : IsMultiplicativeType ((GroupScheme.baseChange (𝟙 (Spec (.of k)))).obj H) := hH.baseChange _
  have hft' : LocallyOfFiniteType ((GroupScheme.baseChange (𝟙 (Spec (.of k)))).obj H).X.hom :=
    inferInstanceAs (LocallyOfFiniteType (pullback.snd H.X.hom (𝟙 (Spec (.of k)))))
  refine (isTorusSubgroup_image_iff (T := Over.mk (𝟙 (Spec (.of k)))) _ hH').trans ?_
  exact ⟨fun h ↦ isTorus_of_baseChange (𝟙 (Spec (.of k))) h, fun h ↦ h.baseChange (𝟙 (Spec (.of k)))⟩

/-- A subtorus of the fibre is maximal iff it is so as a subgroup of the base change. -/
lemma maximal_fibreSubgroup {L : SubgroupSections G (Over.mk q)} (hL : Maximal IsTorusSubgroup L) : Maximal IsTorusSubgroup (fibreSubgroup L) := by
  refine ⟨(isTorusSubgroup_fibreSubgroup_iff hL.1.1).mpr hL.1, fun L' hL' hle ↦ ?_⟩
  let L₁ := (pullSubgroup q L').res (unitToOver (Over.mk q)).inv
  have hL₁ : fibreSubgroup L₁ = L' := fibreSubgroup_pull L'
  have hm₁ : IsMultSubgroup L₁ := (IsMultSubgroup.pull q hL'.1).res _
  have ht₁ : IsTorusSubgroup L₁ := (isTorusSubgroup_fibreSubgroup_iff hm₁).mp (by rwa [hL₁])
  have hle₁ : L ≤ L₁ := by
    have h1 := pullSubgroup_mono hle
    rwa [pull_fibreSubgroup] at h1
  rw [← hL₁]
  exact fibreSubgroup_mono (hL.2 ht₁ hle₁)

/-- Borel's theorem for the fibres of a smooth affine group over `S`: two maximal subtori over an algebraically closed field are conjugate. -/
theorem exists_conj_of_maximal (hB : MaximalToriConjugateStatement.{u}) [IsAlgClosed k] {L L' : SubgroupSections G (Over.mk q)}
    (hL : Maximal IsTorusSubgroup L) (hL' : Maximal IsTorusSubgroup L') : ∃ g : Over.mk q ⟶ G.X, conjSubgroup g L = L' := by
  let G' := (GroupScheme.baseChange q).obj G
  have i1 : IsAffineHom G'.X.hom := MorphismProperty.pullback_snd (P := @IsAffineHom) G.X.hom q inferInstance
  have i2 : Smooth G'.X.hom := inferInstanceAs (Smooth (pullback.snd G.X.hom q))
  obtain ⟨g', hg'⟩ := hB k G' _ _ (maximal_fibreSubgroup hL) (maximal_fibreSubgroup hL')
  let d := unitToOver (Over.mk q)
  let g : Over.mk q ⟶ G.X := d.inv ≫ GroupScheme.pointsMulEquiv q G.X _ g'
  refine ⟨g, fibreSubgroup_injective ?_⟩
  have h1 : (GroupScheme.pointsMulEquiv q G.X (Over.mk (𝟙 (Spec (.of k))))).symm (d.hom ≫ g) = g' := by
    refine (GroupScheme.pointsMulEquiv q G.X _).injective ((MulEquiv.apply_symm_apply _ _).trans ?_)
    rw [Iso.hom_inv_id_assoc]
    rfl
  rw [← hg', fibreSubgroup, pushSubgroup_conjSubgroup, h1]
  rfl

/-- By Borel's theorem, all maximal subtori of a geometric fibre have the same rank: the reductive rank. -/
theorem hasRankAt_of_maximal (hB : MaximalToriConjugateStatement.{u}) [IsAlgClosed k] {L : SubgroupSections G (Over.mk q)}
    (hL : Maximal IsTorusSubgroup L) : HasRankAt L (closedPoint k) (reductiveRank G (q (closedPoint k))) := by
  obtain ⟨L', hL', hr⟩ := exists_subtorus_of_isAlgClosed (G := G) (q (closedPoint k)) q rfl
  obtain ⟨g, rfl⟩ := exists_conj_of_maximal hB (maximal_of_hasRankAt hL'.1 hr) hL
  exact hr.conj g

/-- A maximal torus of `G_T` has the rank `reductiveRank G s` at all points over `s`. (This uses Borel's theorem.) -/
theorem hasRankAt_of_isMaximalTorus (hB : MaximalToriConjugateStatement.{u}) {K : SubgroupSections G T} (hK : IsMaximalTorus K) (t : T.left) :
    HasRankAt K t (reductiveRank G (T.hom t)) := by
  let c : Over.mk (geomPointOver t ≫ T.hom) ⟶ T := Over.homMk (geomPointOver t) rfl
  have hc : c.left (closedPoint _) = t := geomPointOver_apply t
  have h1 := hasRankAt_of_maximal hB (hK.2 _ _ c)
  have h2 : (geomPointOver t ≫ T.hom) (closedPoint _) = T.hom t := by
    rw [Scheme.Hom.comp_apply, geomPointOver_apply]
  rw [h2] at h1
  have h3 := (hasTypeAt_res_iff c (closedPoint _)).mp h1
  rwa [hc] at h3

/-- A subgroup of multiplicative type is a maximal torus iff its rank is everywhere the reductive rank. (This uses Borel's theorem.) -/
theorem isMaximalTorus_iff_hasRankAt (hB : MaximalToriConjugateStatement.{u}) {K : SubgroupSections G T} (hK : IsMultSubgroup K) :
    IsMaximalTorus K ↔ ∀ t : T.left, HasRankAt K t (reductiveRank G (T.hom t)) :=
  ⟨fun h t ↦ hasRankAt_of_isMaximalTorus hB h t, fun h ↦ isMaximalTorus_of_hasRankAt hK h⟩

end Borel

end SGA.SGA3.ExposeXII
