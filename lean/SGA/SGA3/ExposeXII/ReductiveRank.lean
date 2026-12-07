/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import Mathlib.Topology.Semicontinuity.Defs
import SGA.Foundations.Limits.PointsOverAlgClosed
import SGA.SGA3.ExposeXI.SubgroupOrbits
import SGA.SGA3.ExposeXII.Subtori

/-!
# SGA 3, Exposé XII, 1.0, 1.5 and 1.7 a): the reductive rank

Let `G` be a smooth affine group over `S`.

* `HasTorusOfRank G s r`: over some extension of the residue field of `s`, the group `G` has a subtorus of rank `r`.
* `reductiveRank G s`: XII 1.5. The largest rank of a subtorus of the geometric fibre of `G` at `s`.
* `exists_subtorus_of_isAlgClosed`: this rank is reached over every algebraically closed field over `s`.
* `lowerSemicontinuous_reductiveRank`: XII 1.7 a), first part. The reductive rank is a lower semicontinuous function on `S`.
* `exists_etale_subtorus`: every point `s` has an étale neighbourhood over which `G` has a subtorus of rank `reductiveRank G s`.

SGA defines the reductive rank as the common rank of the maximal tori, and uses Borel's theorem to see that they have the same rank. With the definition
above, Borel's theorem is not needed here.
-/

set_option backward.isDefEq.respectTransparency.types false

universe u

open CategoryTheory Limits Opposite AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory IsLocalRing
open MonObj SGA.SGA3.ExposeVIII SGA.SGA3.ExposeIX SGA.SGA3.ExposeX SGA.SGA3.ExposeXI GroupScheme

namespace SGA.SGA3.ExposeXII

variable {S : Scheme.{u}} {G : Grp (Over S)} {T T' : Over S}

section AlgClosed

variable {Ω : Type u} [Field Ω] [IsAlgClosed Ω] {q : Spec (.of Ω) ⟶ S}

/-- Over an algebraically closed field, a subgroup of multiplicative type is the image of a monomorphism from a diagonalizable group. -/
theorem exists_imageSections_of_isAlgClosed {L : SubgroupSections G (Over.mk q)} (hL : IsMultSubgroup L) :
    ∃ (M : Type u) (_ : CommGroup M) (_ : Group.FG M) (φ : HomSections (Grp.mk (diagonalizableGroup S M)) G (Over.mk q)),
      IsMonoSections φ ∧ L = imageSections φ := by
  obtain ⟨V, f, v, M, _, hfg, φ, hf, hv, hφ, e⟩ := hL.exists_etale (closedPoint Ω)
  have hlft : LocallyOfFiniteType f.left := inferInstance
  obtain ⟨p, hp, -⟩ := exists_pointOver_of_isLocallyClosed f.left (𝟙 (Spec (.of Ω))) isOpen_univ.isLocallyClosed (Set.mem_univ v) hv
  let p' : Over.mk q ⟶ V := Over.homMk p (by
    rw [← Over.w f, ← Category.assoc, hp]
    exact Category.id_comp q)
  have hp' : p' ≫ f = 𝟙 _ := Over.OverMorphism.ext hp
  refine ⟨M, inferInstance, hfg, φ.res p', hφ.res p', ?_⟩
  rw [← res_imageSections, ← e, ← SubgroupSections.res_comp, hp', SubgroupSections.res_id]

/-- Over a field, a subgroup of multiplicative type which has a rank is a torus. -/
lemma isTorusSubgroup_of_hasRankAt {k : Type u} [Field k] {q : Spec (.of k) ⟶ S} {L : SubgroupSections G (Over.mk q)} (hL : IsMultSubgroup L) {r : ℕ}
    (hr : HasRankAt L (closedPoint k) r) : IsTorusSubgroup L :=
  ⟨hL, fun t ↦ ⟨r, by rwa [Subsingleton.elim (α := PrimeSpectrum k) t (closedPoint k)]⟩⟩

/-- Over a field, if `L ≤ L'` are subtori of the same rank, they are equal. -/
lemma eq_of_le_of_hasRankAt_field {k : Type u} [Field k] {q : Spec (.of k) ⟶ S} {L L' : SubgroupSections G (Over.mk q)} (hL : IsMultSubgroup L)
    (hL' : IsMultSubgroup L') (hle : L ≤ L') {r : ℕ} (hr : HasRankAt L (closedPoint k) r) (hr' : HasRankAt L' (closedPoint k) r) : L = L' :=
  eq_of_le_of_hasRankAt hL hL' hle fun t ↦ ⟨r, by
    rw [Subsingleton.elim (α := PrimeSpectrum k) t (closedPoint k)]
    exact ⟨hr, hr'⟩⟩

end AlgClosed

section Rank

/-- Over some extension of the residue field of `s`, the group `G` has a subtorus of rank `r`. -/
def HasTorusOfRank (G : Grp (Over S)) (s : S) (r : ℕ) : Prop :=
  ∃ (k : Type u) (_ : Field k) (q : Spec (.of k) ⟶ S) (L : SubgroupSections G (Over.mk q)), q (closedPoint k) = s ∧ IsMultSubgroup L ∧
    HasRankAt L (closedPoint k) r

/-- A torus over `T` gives subtori of the fibres. -/
lemma HasRankAt.hasTorusOfRank {K : SubgroupSections G T} (hK : IsMultSubgroup K) {t : T.left} {r : ℕ} (h : HasRankAt K t r) :
    HasTorusOfRank G (T.hom t) r := by
  have h1 : T.left.fromSpecResidueField t (closedPoint _) = t := T.left.fromSpecResidueField_apply t _
  refine ⟨T.left.residueField t, inferInstance, T.left.fromSpecResidueField t ≫ T.hom, K.res (residuePoint t), ?_, hK.res _, ?_⟩
  · rw [Scheme.Hom.comp_apply, h1]
  · refine (hasTypeAt_res_iff (residuePoint t) (closedPoint _)).mpr ?_
    have h2 : (residuePoint t).left (closedPoint (T.left.residueField t)) = t := h1
    rw [h2]
    exact h

/-- The trivial subgroup is a torus of rank `0`. -/
lemma hasTorusOfRank_zero (G : Grp (Over S)) (s : S) : HasTorusOfRank G s 0 := by
  let D : Grp (Over S) := Grp.mk (diagonalizableGroup S (TorusChar.{u} 0))
  let q : Spec (.of (S.residueField s)) ⟶ S := S.fromSpecResidueField s
  let φ : HomSections D G (Over.mk q) := HomSections.mk' (fun _ _ _ ↦ 1) (fun _ _ _ _ ↦ (_root_.one_mul _).symm) fun _ _ _ h _ ↦ (MonObj.comp_one h).symm
  have hφ : IsMonoSections φ := fun Z f x y _ ↦ (diagonalizableGroupPoints Z).injective (MonoidHom.ext fun m ↦ by
    rw [Subsingleton.elim m 1, map_one, map_one])
  have hD : LocallyOfFiniteType D.X.hom := inferInstanceAs (LocallyOfFiniteType (diagonalizableGroup S (TorusChar.{u} 0)).hom)
  refine ⟨S.residueField s, inferInstance, q, imageSections φ, S.fromSpecResidueField_apply s _,
    isMultSubgroup_imageSections (isMultiplicativeType_diagonalizableGroup S _) hφ, ?_⟩
  exact hasTypeAt_of_imageSections (𝟙 _) hφ (SubgroupSections.res_id _) (closedPoint (S.residueField s))

variable [IsAffineHom G.X.hom] [Smooth G.X.hom]

omit [IsAffineHom G.X.hom] [Smooth G.X.hom] in
/-- The points over which `G` has a subtorus of rank `r`, in terms of the scheme of the subgroups of multiplicative type. -/
lemma hasTorusOfRank_iff {Y : Over S} (y : (multSubgroupFunctor G).obj (op Y))
    (hy : ∀ T : Over S, Function.Bijective fun f : T ⟶ Y ↦ (multSubgroupFunctor G).map f.op y) (s : S) (r : ℕ) :
    HasTorusOfRank G s r ↔ ∃ z : Y.left, Y.hom z = s ∧ HasRankAt y.1 z r := by
  constructor
  · rintro ⟨k, _, q, L, rfl, hL, hr⟩
    obtain ⟨f, hf, -⟩ := existsUnique_toSubgroupScheme y hy hL
    have hf : y.1.res f = L := hf
    refine ⟨f.left (closedPoint k), ?_, ?_⟩
    · rw [← Scheme.Hom.comp_apply, Over.w f]
      rfl
    · rw [← hf] at hr
      exact (hasTypeAt_res_iff f _).mp hr
  · rintro ⟨z, rfl, hz⟩
    exact hz.hasTorusOfRank y.2

variable (G) in
/-- The points over which `G` has a subtorus of rank `r` form an open set. -/
theorem isOpen_hasTorusOfRank (r : ℕ) : IsOpen {s : S | HasTorusOfRank G s r} := by
  obtain ⟨Y, y, hs, -, hy⟩ := exists_subgroupScheme G
  have h1 : {s : S | HasTorusOfRank G s r} = Y.hom '' {z | HasRankAt y.1 z r} := by
    ext s
    change HasTorusOfRank G s r ↔ _
    rw [hasTorusOfRank_iff y hy]
    exact ⟨fun ⟨z, hz, hr⟩ ↦ ⟨z, hr, hz⟩, fun ⟨z, hr, hz⟩ ↦ ⟨z, hz, hr⟩⟩
  rw [h1]
  exact Y.hom.isOpenMap _ (isClopen_hasRankAt y.2 r).isOpen

/-- If `G` has a subtorus of rank `r` over some field over `s`, it has one over every algebraically closed field over `s`. -/
theorem HasTorusOfRank.exists_subtorus {s : S} {r : ℕ} (h : HasTorusOfRank G s r) {Ω : Type u} [Field Ω] [IsAlgClosed Ω] (t : Spec (.of Ω) ⟶ S)
    (ht : t (closedPoint Ω) = s) : ∃ L : SubgroupSections G (Over.mk t), IsTorusSubgroup L ∧ HasRankAt L (closedPoint Ω) r := by
  obtain ⟨Y, y, hs, -, hy⟩ := exists_subgroupScheme G
  obtain ⟨z, hz, hr⟩ := (hasTorusOfRank_iff y hy s r).mp h
  obtain ⟨p, hp, hpr⟩ := exists_pointOver_of_isLocallyClosed Y.hom t (isClopen_hasRankAt y.2 r).isOpen.isLocallyClosed (x := z) hr (hz.trans ht.symm)
  let p' : Over.mk t ⟶ Y := Over.homMk p hp
  have h1 : HasRankAt (y.1.res p') (closedPoint Ω) r := (hasTypeAt_res_iff p' _).mpr hpr
  exact ⟨y.1.res p', isTorusSubgroup_of_hasRankAt (y.2.res p') h1, h1⟩

/-- A geometric point over `s`. -/
noncomputable abbrev geomPointOver (s : S) : Spec (.of (AlgebraicClosure (S.residueField s))) ⟶ S :=
  Spec.map (CommRingCat.ofHom (algebraMap (S.residueField s) (AlgebraicClosure (S.residueField s)))) ≫ S.fromSpecResidueField s

omit [IsAffineHom G.X.hom] [Smooth G.X.hom] in
lemma geomPointOver_apply (s : S) : geomPointOver s (closedPoint _) = s := by
  rw [Scheme.Hom.comp_apply]
  exact S.fromSpecResidueField_apply s _

/-- The ranks of the subtori over a point are bounded. -/
lemma bddAbove_hasTorusOfRank (s : S) : BddAbove {r | HasTorusOfRank G s r} := by
  obtain ⟨d, hd⟩ := exists_rank_bound_of_field (G := G) (geomPointOver s)
  refine ⟨d, fun r hr ↦ ?_⟩
  obtain ⟨L, hL, hLr⟩ := hr.exists_subtorus (geomPointOver s) (geomPointOver_apply s)
  obtain ⟨M, _, _, φ, hφ, e⟩ := exists_imageSections_of_isAlgClosed hL.1
  have h1 : HasTypeAt L (closedPoint (AlgebraicClosure (S.residueField s))) M :=
    hasTypeAt_of_imageSections (𝟙 _) hφ ((SubgroupSections.res_id _).trans e) _
  obtain ⟨ε⟩ := h1.unique hLr
  let i := diagonalizableGroupIsoOfMulEquiv S ε
  have hmi : Mono i.inv.hom.hom := inferInstanceAs (Mono ((Grp.forget _).mapIso i).inv)
  exact hd r (precompSections i.inv φ) (hφ.precomp i.inv)

variable (G) in
/-- XII 1.5: the reductive rank of `G` at `s`: the largest rank of a subtorus of the geometric fibre of `G` at `s`. (SGA: the common rank of the maximal
tori of the geometric fibre. By Borel's theorem this is the same, see `hasRankAt_of_isMaximalTorus`.) -/
noncomputable def reductiveRank (s : S) : ℕ := sSup {r | HasTorusOfRank G s r}

lemma hasTorusOfRank_reductiveRank (s : S) : HasTorusOfRank G s (reductiveRank G s) :=
  Nat.sSup_mem ⟨0, hasTorusOfRank_zero G s⟩ (bddAbove_hasTorusOfRank s)

lemma HasTorusOfRank.le_reductiveRank {s : S} {r : ℕ} (h : HasTorusOfRank G s r) : r ≤ reductiveRank G s := le_csSup (bddAbove_hasTorusOfRank s) h

lemma HasRankAt.le_reductiveRank {K : SubgroupSections G T} (hK : IsMultSubgroup K) {t : T.left} {r : ℕ} (h : HasRankAt K t r) :
    r ≤ reductiveRank G (T.hom t) := (h.hasTorusOfRank hK).le_reductiveRank

/-- XII 1.0: over every algebraically closed field over `s`, there is a subtorus whose rank is the reductive rank. -/
theorem exists_subtorus_of_isAlgClosed (s : S) {Ω : Type u} [Field Ω] [IsAlgClosed Ω] (t : Spec (.of Ω) ⟶ S) (ht : t (closedPoint Ω) = s) :
    ∃ L : SubgroupSections G (Over.mk t), IsTorusSubgroup L ∧ HasRankAt L (closedPoint Ω) (reductiveRank G s) :=
  (hasTorusOfRank_reductiveRank s).exists_subtorus t ht

variable (G) in
/-- XII 1.7 a), first part: let `G` be a smooth affine group over `S`. The set of the points where the reductive rank is at least `r` is open. -/
theorem isOpen_setOf_le_reductiveRank (r : ℕ) : IsOpen {s : S | r ≤ reductiveRank G s} := by
  refine isOpen_iff_forall_mem_open.mpr fun s hs ↦ ⟨{s' | HasTorusOfRank G s' (reductiveRank G s)}, fun s' hs' ↦ ?_,
    isOpen_hasTorusOfRank G _, hasTorusOfRank_reductiveRank s⟩
  exact (show r ≤ reductiveRank G s from hs).trans (HasTorusOfRank.le_reductiveRank hs')

variable (G) in
/-- XII 1.7 a), first part: the reductive rank of a smooth affine group is a lower semicontinuous function on the base. -/
theorem lowerSemicontinuous_reductiveRank : LowerSemicontinuous (reductiveRank G) := fun s r hr ↦ by
  filter_upwards [(isOpen_setOf_le_reductiveRank G (r + 1)).mem_nhds (Nat.succ_le_of_lt hr)] with s' hs'
  exact Nat.lt_of_succ_le hs'

/-- Every point `s` is in the image of an étale morphism `U ⟶ S` over which `G` has a subtorus `K` whose rank is everywhere the reductive rank of `G` at
`s`. -/
theorem exists_etale_subtorus (s : S) : ∃ (U : Scheme.{u}) (f : U ⟶ S) (K : SubgroupSections G (Over.mk f)), Etale f ∧ s ∈ Set.range f ∧
    IsTorusSubgroup K ∧ ∀ u : U, HasRankAt K u (reductiveRank G s) := by
  obtain ⟨Y, y, hs, -, hy⟩ := exists_subgroupScheme G
  obtain ⟨z, hz, hr⟩ := (hasTorusOfRank_iff y hy s _).mp (hasTorusOfRank_reductiveRank s)
  let O : Y.left.Opens := ⟨_, (isClopen_hasRankAt y.2 (reductiveRank G s)).isOpen⟩
  let Z : Over S := Over.mk (O.ι ≫ Y.hom)
  have hZ : Smooth Z.hom := inferInstanceAs (Smooth (O.ι ≫ Y.hom))
  have hsz : s ∈ Set.range Z.hom := ⟨⟨z, hr⟩, hz⟩
  obtain ⟨W, g, hg⟩ := exists_etaleNeighborhood_lift_of_smooth Z.hom s hsz
  have := W.etale_toBase
  let g' : Over.mk W.toBase ⟶ Z := Over.homMk g hg
  have hrank (w : W.scheme) : HasRankAt (y.1.res (g' ≫ openIncl O)) w (reductiveRank G s) :=
    (hasTypeAt_res_iff (T' := Over.mk W.toBase) (g' ≫ openIncl O) w).mpr (g w).2
  exact ⟨W.scheme, W.toBase, y.1.res (g' ≫ openIncl O), this, ⟨W.point, W.map_point⟩, ⟨y.2.res _, fun w ↦ ⟨_, hrank w⟩⟩, hrank⟩

end Rank

end SGA.SGA3.ExposeXII
