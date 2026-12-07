/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import Mathlib.RingTheory.KrullDimension.NonZeroDivisors
import SGA.SGA3.ExposeXII.MaximalToriScheme
import SGA.SGA3.ExposeXII.SubgroupCentralizers

/-!
# SGA 3, Exposé XII, 1.7 a), d), 1.8 and 1.9: the nilpotent rank

Let `G` be a smooth affine group over `S`.

* `nilpotentRank G s`: XII 1.5. The smallest dimension of the centralizer of a subtorus of the geometric fibre of `G` at `s`.
* `nilpotentRank_le`: 1.8. The nilpotent rank is at most the dimension of the centralizer of a subtorus.
* `hasCentralizerDim_of_maximal`: the centralizer of a maximal subtorus has this dimension (by Borel's theorem). So this is SGA's definition.
* `upperSemicontinuous_nilpotentRank`: 1.7 a), second part. The nilpotent rank is an upper semicontinuous function on `S`.
* `isLocallyConstant_nilpotentRank`: 1.7 d). If the reductive rank is locally constant, so is the nilpotent rank (by Borel's theorem).
* `reductiveRank_le_nilpotentRank`: 1.0. The reductive rank is at most the nilpotent rank (by Borel's theorem).
* `exists_opens_rank_eq`: 1.9. If the two ranks are equal at `s`, they are constant near `s` (by Borel's theorem).
-/

set_option backward.isDefEq.respectTransparency.types false

universe u

open CategoryTheory Limits Opposite AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory IsLocalRing
open MonObj SGA.SGA3.ExposeVIII SGA.SGA3.ExposeIX SGA.SGA3.ExposeX SGA.SGA3.ExposeXI GroupScheme
open SGA.SGA3.ExposeVIB (fibre)

namespace SGA.SGA3.ExposeXII

variable {S : Scheme.{u}} {G : Grp (Over S)} {T T' : Over S}

section TorusDimension

/-- The map `ℤ ^ (r + 1) → ℤ ^ r` that forgets the first coordinate. -/
def torusCharTail (r : ℕ) : TorusChar.{u} (r + 1) →* TorusChar.{u} r :=
  AddMonoidHom.toMultiplicative
    { toFun f i := f ⟨Fin.succ i.down⟩
      map_zero' := rfl
      map_add' _ _ := rfl }

lemma torusCharTail_surjective (r : ℕ) : Function.Surjective (torusCharTail.{u} r) := fun m ↦
  ⟨Multiplicative.ofAdd fun i ↦ Fin.cases 0 (fun j ↦ (Multiplicative.toAdd m) ⟨j⟩) i.down, rfl⟩

/-- The ring `k[ℤ ^ r]` has dimension at least `r`. -/
lemma le_ringKrullDim_torus (k : Type u) [Field k] (r : ℕ) : (r : WithBot ℕ∞) ≤ ringKrullDim (MonoidAlgebra k (TorusChar.{u} r)) := by
  induction r with
  | zero => exact ringKrullDim_nonneg_of_nontrivial
  | succ r ih =>
    let A := MonoidAlgebra k (TorusChar.{u} (r + 1))
    let B := MonoidAlgebra k (TorusChar.{u} r)
    have : NoZeroDivisors A := inferInstance
    let π : A →+* B := MonoidAlgebra.mapDomainRingHom k (torusCharTail.{u} r)
    have hπ : Function.Surjective π := MonoidAlgebra.mapDomainRingHom_surjective (torusCharTail_surjective r)
    let e : TorusChar.{u} (r + 1) := Multiplicative.ofAdd (Pi.single ⟨0⟩ 1)
    have he : torusCharTail.{u} r e = 1 := by
      refine Multiplicative.toAdd.injective (funext fun i ↦ ?_)
      change (Pi.single ⟨0⟩ 1 : ULift.{u} (Fin (r + 1)) → ℤ) ⟨Fin.succ i.down⟩ = 0
      exact Pi.single_eq_of_ne (fun h ↦ Fin.succ_ne_zero _ (congrArg ULift.down h)) _
    have he1 : e ≠ 1 := fun h ↦ by
      have h1 : (Pi.single ⟨0⟩ 1 : ULift.{u} (Fin (r + 1)) → ℤ) ⟨0⟩ = 0 := congrFun (congrArg Multiplicative.toAdd h) ⟨0⟩
      rw [Pi.single_eq_same] at h1
      exact one_ne_zero h1
    let x : A := MonoidAlgebra.single e 1 - 1
    have hx0 : x ≠ 0 := fun h ↦ by
      have h1 : MonoidAlgebra.single e (1 : k) = MonoidAlgebra.single 1 1 := sub_eq_zero.mp h
      exact he1 (MonoidAlgebra.of_injective h1)
    have hπx : π x = 0 := by
      have h1 : π (MonoidAlgebra.single e 1) = 1 := by
        refine (MonoidAlgebra.mapDomain_single).trans ?_
        rw [he]
        rfl
      rw [map_sub, h1, map_one, sub_self]
    have h1 := ringKrullDim_quotient_succ_le_of_nonZeroDivisor (mem_nonZeroDivisors_of_ne_zero hx0)
    let π' : A ⧸ Ideal.span {x} →+* B := Ideal.Quotient.lift _ π fun a ha ↦ by
      obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton.mp ha
      rw [map_mul, hπx, zero_mul]
    have hπ' : Function.Surjective π' := fun b ↦ by
      obtain ⟨a, rfl⟩ := hπ b
      exact ⟨Ideal.Quotient.mk _ a, rfl⟩
    have h2 := ringKrullDim_le_of_surjective π' hπ'
    calc ((r + 1 : ℕ) : WithBot ℕ∞) = (r : WithBot ℕ∞) + 1 := by push_cast; rfl
      _ ≤ ringKrullDim (A ⧸ Ideal.span {x}) + 1 := by gcongr; exact ih.trans h2
      _ ≤ ringKrullDim A := h1

/-- The centralizer of a subtorus of rank `r` has dimension at least `r`, because it contains the torus. -/
lemma le_of_hasCentralizerDim {k : Type u} [Field k] {q : Spec (.of k) ⟶ S} {L : SubgroupSections G (Over.mk q)} {r : ℕ}
    {φ : HomSections (Grp.mk (diagonalizableGroup S (TorusChar.{u} r))) G (Over.mk q)} (hφ : IsMonoSections φ) (hL : L = imageSections φ)
    [IsAffineHom G.X.hom] {d : WithBot ℕ∞} (h : HasCentralizerDim L (closedPoint k) d) : (r : WithBot ℕ∞) ≤ d := by
  obtain ⟨C, c, hc, hs, hC, rfl⟩ := h
  have hcm := mono_of_isClosedImmersion c.hom.hom
  let M := TorusChar.{u} r
  let D := (GroupScheme.baseChange q).obj (Grp.mk (diagonalizableGroup S M))
  have hm : Mono (homOfSectionsOver φ).hom.hom := mono_homOfSectionsOver hφ
  have hD : IsMultiplicativeType D := (isMultiplicativeType_diagonalizableGroup S M).baseChange q
  have i1 : IsAffineHom ((GroupScheme.baseChange q).obj G).X.hom := MorphismProperty.pullback_snd (P := @IsAffineHom) G.X.hom q inferInstance
  -- the torus is contained in its centralizer
  obtain ⟨l, hl⟩ := exists_hom_of_image_le (T := Over.mk q) (homOfSectionsOver φ) c fun Z f x hx ↦ by
    rw [image_homOfSectionsOver] at hx
    rw [hC, mem_centralizerSections, hL]
    intro Z' j y hy
    obtain ⟨a, rfl⟩ := hx
    obtain ⟨b, rfl⟩ := hy
    rw [← φ.app_comp]
    refine (φ.app_mul (j ≫ f) (j ≫ a) b).symm.trans (Eq.trans ?_ (φ.app_mul (j ≫ f) b (j ≫ a)))
    exact congrArg (φ.app (j ≫ f)) (mul_comm (G := Z' ⟶ diagonalizableGroup S M) (j ≫ a) b)
  have hlc : IsClosedImmersion l.hom.hom.left := by
    have h1 : IsClosedImmersion (l.hom.hom.left ≫ c.hom.hom.left) := by
      have h2 : l.hom.hom.left ≫ c.hom.hom.left = (homOfSectionsOver φ).hom.hom.left := congrArg (fun m ↦ m.hom.hom.left) hl
      rw [h2]
      have i2 : IsAffineHom ((GroupScheme.baseChange (Over.mk q).hom).obj G).X.hom := i1
      exact (exists_quotient_of_mono_affine hD (homOfSectionsOver φ)).1
    exact IsClosedImmersion.of_comp l.hom.hom.left c.hom.hom.left
  -- the dimension of the torus
  let e : specMonoidAlgebra k M ≅ D.X :=
    (Grp.forget _).mapIso ((diagonalizableGroupSpecIso k).symm ≪≫ (baseChangeDiagonalizableGroupIso q).symm)
  have he : IsIso e.hom.left := inferInstanceAs (IsIso ((Over.forget _).map e.hom))
  let w : Spec (.of (MonoidAlgebra k M)) ⟶ C.X.left := e.hom.left ≫ l.hom.hom.left
  have hw : IsClosedImmersion w := inferInstanceAs (IsClosedImmersion (e.hom.left ≫ l.hom.hom.left))
  have h1 : (r : WithBot ℕ∞) ≤ topologicalKrullDim C.X.left := by
    refine (le_ringKrullDim_torus k r).trans ?_
    rw [← PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim]
    exact w.isClosedEmbedding.isInducing.topologicalKrullDim_le
  -- the fibre over the only point of the base is everything
  refine h1.trans ?_
  let t : Spec (.of k) := closedPoint k
  have hpre (x : C.X.left) : x ∈ C.X.hom ⁻¹' {t} := Subsingleton.elim (α := PrimeSpectrum k) _ _
  let i : C.X.left → C.X.hom.fiber t := fun x ↦ (C.X.hom.fiberHomeo t).symm ⟨x, hpre x⟩
  have hi : Topology.IsInducing i :=
    (C.X.hom.fiberHomeo t).symm.isInducing.comp (Topology.IsInducing.of_comp (continuous_id.subtype_mk hpre) continuous_subtype_val
      Topology.IsInducing.id)
  exact hi.topologicalKrullDim_le

end TorusDimension

section Rank

/-- Over some extension of the residue field of `s`, the group `G` has a subtorus whose centralizer has dimension at most `n`. -/
def HasTorusCentralizerLE (G : Grp (Over S)) (s : S) (n : ℕ) : Prop :=
  ∃ (k : Type u) (_ : Field k) (q : Spec (.of k) ⟶ S) (L : SubgroupSections G (Over.mk q)), q (closedPoint k) = s ∧ IsTorusSubgroup L ∧
    ∃ d, HasCentralizerDim L (closedPoint k) d ∧ d ≤ n

variable [IsAffineHom G.X.hom] [Smooth G.X.hom]

omit [IsAffineHom G.X.hom] [Smooth G.X.hom] in
/-- A torus over `T` gives subtori of the fibres, with the same centralizers. -/
lemma HasCentralizerDim.hasTorusCentralizerLE {K : SubgroupSections G T} (hK : IsMultSubgroup K) {t : T.left} {r : ℕ} (hr : HasRankAt K t r)
    {d : WithBot ℕ∞} (h : HasCentralizerDim K t d) {n : ℕ} (hd : d ≤ n) : HasTorusCentralizerLE G (T.hom t) n := by
  have h1 : T.left.fromSpecResidueField t (closedPoint _) = t := T.left.fromSpecResidueField_apply t _
  have h2 : (residuePoint t).left (closedPoint (T.left.residueField t)) = t := h1
  refine ⟨T.left.residueField t, inferInstance, T.left.fromSpecResidueField t ≫ T.hom, K.res (residuePoint t), ?_, ?_, d, ?_, hd⟩
  · rw [Scheme.Hom.comp_apply, h1]
  · refine isTorusSubgroup_of_hasRankAt (hK.res _) (r := r) ((hasTypeAt_res_iff (residuePoint t) (closedPoint _)).mpr ?_)
    rw [h2]
    exact hr
  · refine HasCentralizerDim.res (g := residuePoint t) ?_
    rw [h2]
    exact h

/-- The points over which `G` has a subtorus with a small centralizer, in terms of the scheme of the subgroups of multiplicative type. -/
lemma hasTorusCentralizerLE_iff {Y : Over S} (y : (multSubgroupFunctor G).obj (op Y))
    (hy : ∀ T : Over S, Function.Bijective fun f : T ⟶ Y ↦ (multSubgroupFunctor G).map f.op y) (s : S) (n : ℕ) :
    HasTorusCentralizerLE G s n ↔ ∃ z : Y.left, Y.hom z = s ∧ (∃ r, HasRankAt y.1 z r) ∧ ∃ d, HasCentralizerDim y.1 z d ∧ d ≤ n := by
  constructor
  · rintro ⟨k, _, q, L, rfl, hL, d, hd, hdn⟩
    obtain ⟨f, hf, -⟩ := existsUnique_toSubgroupScheme y hy hL.1
    have hf : y.1.res f = L := hf
    subst hf
    obtain ⟨r, hr⟩ := hL.2 (closedPoint k)
    refine ⟨f.left (closedPoint k), ?_, ⟨r, (hasTypeAt_res_iff f _).mp hr⟩, d, (hasCentralizerDim_res_iff y.2 f _ d).mp hd, hdn⟩
    rw [← Scheme.Hom.comp_apply, Over.w f]
    rfl
  · rintro ⟨z, rfl, ⟨r, hr⟩, d, hd, hdn⟩
    exact hd.hasTorusCentralizerLE y.2 hr hdn

/-- The tori with a small centralizer form an open set in the scheme of the subgroups of multiplicative type. -/
lemma isOpen_torus_centralizer {K : SubgroupSections G T} (hK : IsMultSubgroup K) (n : ℕ) :
    IsOpen {t : T.left | (∃ r, HasRankAt K t r) ∧ ∃ d, HasCentralizerDim K t d ∧ d ≤ n} := by
  have h1 : IsOpen {t : T.left | ∃ r, HasRankAt K t r} := by
    refine isOpen_iff_forall_mem_open.mpr fun t ⟨r, hr⟩ ↦ ⟨_, fun t' ht' ↦ ⟨r, ht'⟩, (isClopen_hasRankAt hK r).isOpen, hr⟩
  exact h1.inter (isClopen_hasCentralizerDim_le hK n).isOpen

variable (G) in
lemma isOpen_hasTorusCentralizerLE (n : ℕ) : IsOpen {s : S | HasTorusCentralizerLE G s n} := by
  obtain ⟨Y, y, hs, -, hy⟩ := exists_subgroupScheme G
  have h1 : {s : S | HasTorusCentralizerLE G s n} =
      Y.hom '' {z | (∃ r, HasRankAt y.1 z r) ∧ ∃ d, HasCentralizerDim y.1 z d ∧ d ≤ n} := by
    ext s
    change HasTorusCentralizerLE G s n ↔ _
    rw [hasTorusCentralizerLE_iff y hy]
    exact ⟨fun ⟨z, hz, h⟩ ↦ ⟨z, h, hz⟩, fun ⟨z, h, hz⟩ ↦ ⟨z, hz, h⟩⟩
  rw [h1]
  exact Y.hom.isOpenMap _ (isOpen_torus_centralizer y.2 n)

lemma exists_hasTorusCentralizerLE (s : S) : ∃ n, HasTorusCentralizerLE G s n := by
  obtain ⟨k, _, q, L, hq, hL, hr⟩ := hasTorusOfRank_zero G s
  obtain ⟨d, hd⟩ := exists_hasCentralizerDim hL (closedPoint k)
  obtain ⟨n, hn⟩ := hd.exists_le
  exact ⟨n, k, inferInstance, q, L, hq, isTorusSubgroup_of_hasRankAt hL hr, d, hd, hn⟩

variable (G) in
/-- XII 1.5: the nilpotent rank of `G` at `s`: the smallest dimension of the centralizer of a subtorus of the geometric fibre of `G` at `s`. (SGA: the common
dimension of the centralizers of the maximal tori of the geometric fibre. By Borel's theorem this is the same, see `hasCentralizerDim_of_maximal`.) -/
noncomputable def nilpotentRank (s : S) : ℕ := sInf {n | HasTorusCentralizerLE G s n}

lemma hasTorusCentralizerLE_nilpotentRank (s : S) : HasTorusCentralizerLE G s (nilpotentRank G s) := Nat.sInf_mem (exists_hasTorusCentralizerLE s)

omit [IsAffineHom G.X.hom] [Smooth G.X.hom] in
lemma HasTorusCentralizerLE.nilpotentRank_le {s : S} {n : ℕ} (h : HasTorusCentralizerLE G s n) : nilpotentRank G s ≤ n := Nat.sInf_le h

/-- XII 1.8: let `K` be a subgroup of multiplicative type of `G_T` which is a torus at `t`. The nilpotent rank is at most the dimension of the centralizer
of `K` at `t`. -/
theorem nilpotentRank_le {K : SubgroupSections G T} (hK : IsMultSubgroup K) {t : T.left} {r : ℕ} (hr : HasRankAt K t r) {d : WithBot ℕ∞}
    (h : HasCentralizerDim K t d) : (nilpotentRank G (T.hom t) : WithBot ℕ∞) ≤ d := by
  obtain ⟨n, hn⟩ := h.exists_le
  induction d with
  | bot =>
    obtain ⟨C, c, _, _, _, e⟩ := h
    have : Nonempty (fibre C.X t).left := ⟨(η[fibre C.X t]).left (closedPoint _)⟩
    exact absurd e (Order.krullDim_ne_bot_iff.mpr inferInstance)
  | coe d =>
    have h1 : d ≤ (n : ℕ∞) := WithBot.coe_le_coe.mp hn
    obtain ⟨m, rfl⟩ := ENat.ne_top_iff_exists.mp (ne_top_of_le_ne_top (ENat.natCast_ne_top n) h1)
    exact WithBot.coe_le_coe.mpr (Nat.cast_le.mpr (h.hasTorusCentralizerLE hK hr le_rfl).nilpotentRank_le)

variable (G) in
/-- XII 1.7 a), second part: let `G` be a smooth affine group over `S`. The set of the points where the nilpotent rank is at most `n` is open. -/
theorem isOpen_setOf_nilpotentRank_le (n : ℕ) : IsOpen {s : S | nilpotentRank G s ≤ n} := by
  refine isOpen_iff_forall_mem_open.mpr fun s hs ↦ ⟨{s' | HasTorusCentralizerLE G s' (nilpotentRank G s)}, fun s' hs' ↦ ?_,
    isOpen_hasTorusCentralizerLE G _, hasTorusCentralizerLE_nilpotentRank s⟩
  exact (HasTorusCentralizerLE.nilpotentRank_le hs').trans hs

variable (G) in
/-- XII 1.7 a), second part: the nilpotent rank of a smooth affine group is an upper semicontinuous function on the base. -/
theorem upperSemicontinuous_nilpotentRank : UpperSemicontinuous (nilpotentRank G) := fun s n hn ↦ by
  filter_upwards [(isOpen_setOf_nilpotentRank_le G (n - 1)).mem_nhds (Nat.le_sub_one_of_lt hn)] with s' hs'
  have h1 : nilpotentRank G s' ≤ n - 1 := hs'
  have h2 : nilpotentRank G s < n := hn
  omega

/-- XII 1.0: over every algebraically closed field over `s`, there is a subtorus whose centralizer has the dimension `nilpotentRank G s`. -/
theorem exists_subtorus_hasCentralizerDim (s : S) {Ω : Type u} [Field Ω] [IsAlgClosed Ω] (t : Spec (.of Ω) ⟶ S) (ht : t (closedPoint Ω) = s) :
    ∃ L : SubgroupSections G (Over.mk t), IsTorusSubgroup L ∧ HasCentralizerDim L (closedPoint Ω) (nilpotentRank G s) := by
  obtain ⟨Y, y, hs, -, hy⟩ := exists_subgroupScheme G
  obtain ⟨z, hz, h⟩ := (hasTorusCentralizerLE_iff y hy s _).mp (hasTorusCentralizerLE_nilpotentRank s)
  obtain ⟨p, hp, ⟨r, hr⟩, d, hd, hdn⟩ := exists_pointOver_of_isLocallyClosed Y.hom t (isOpen_torus_centralizer y.2 (nilpotentRank G s)).isLocallyClosed
    (x := z) h (hz.trans ht.symm)
  let p' : Over.mk t ⟶ Y := Over.homMk p hp
  have h1 : HasRankAt (y.1.res p') (closedPoint Ω) r := (hasTypeAt_res_iff p' _).mpr hr
  have h2 : HasCentralizerDim (y.1.res p') (closedPoint Ω) d := HasCentralizerDim.res (g := p') hd
  refine ⟨y.1.res p', isTorusSubgroup_of_hasRankAt (y.2.res p') h1, ?_⟩
  have h3 := nilpotentRank_le (T := Over.mk t) (y.2.res p') h1 h2
  have h4 : (Over.mk t).hom (closedPoint Ω) = s := ht
  rw [h4] at h3
  rwa [le_antisymm h3 hdn]

/-- By Borel's theorem, the centralizers of all maximal subtori of a geometric fibre have the same dimension: the nilpotent rank. -/
theorem hasCentralizerDim_of_maximal (hB : MaximalToriConjugateStatement.{u}) {Ω : Type u} [Field Ω] [IsAlgClosed Ω] {q : Spec (.of Ω) ⟶ S}
    {L : SubgroupSections G (Over.mk q)} (hL : Maximal IsTorusSubgroup L) : HasCentralizerDim L (closedPoint Ω) (nilpotentRank G (q (closedPoint Ω))) := by
  obtain ⟨L₀, hL₀, hd₀⟩ := exists_subtorus_hasCentralizerDim (G := G) (q (closedPoint Ω)) q rfl
  obtain ⟨L₁, hle, hL₁⟩ := exists_maximal_subtorus_ge hL₀
  obtain ⟨d₁, hd₁⟩ := exists_hasCentralizerDim hL₁.1.1 (closedPoint Ω)
  obtain ⟨r₁, hr₁⟩ := hL₁.1.2 (closedPoint Ω)
  have h1 := hd₀.le_of_le hle hd₁
  have h2 := nilpotentRank_le hL₁.1.1 hr₁ hd₁
  have h3 : d₁ = (nilpotentRank G (q (closedPoint Ω)) : WithBot ℕ∞) := le_antisymm h1 h2
  rw [h3] at hd₁
  obtain ⟨g, rfl⟩ := exists_conj_of_maximal hB hL₁ hL
  exact hd₁.conj g

/-- The centralizer of a maximal torus of `G_T` has the dimension `nilpotentRank G s` at all points over `s`. (This uses Borel's theorem.) -/
theorem hasCentralizerDim_of_isMaximalTorus (hB : MaximalToriConjugateStatement.{u}) {K : SubgroupSections G T} (hK : IsMaximalTorus K) (t : T.left) :
    HasCentralizerDim K t (nilpotentRank G (T.hom t)) := by
  let c : Over.mk (geomPointOver t ≫ T.hom) ⟶ T := Over.homMk (geomPointOver t) rfl
  have hc : c.left (closedPoint _) = t := geomPointOver_apply t
  have h1 := hasCentralizerDim_of_maximal hB (hK.2 _ _ c)
  have h2 : (geomPointOver t ≫ T.hom) (closedPoint _) = T.hom t := by
    rw [Scheme.Hom.comp_apply, geomPointOver_apply]
  rw [h2] at h1
  have h3 := (hasCentralizerDim_res_iff hK.1.1 c (closedPoint _) _).mp h1
  rwa [hc] at h3

/-- XII 1.0: the reductive rank is at most the nilpotent rank. (This uses Borel's theorem.) -/
theorem reductiveRank_le_nilpotentRank (hB : MaximalToriConjugateStatement.{u}) (s : S) : reductiveRank G s ≤ nilpotentRank G s := by
  obtain ⟨L, hL, hr⟩ := exists_subtorus_of_isAlgClosed (G := G) s (geomPointOver s) (geomPointOver_apply s)
  have hmax : Maximal IsTorusSubgroup L := maximal_of_hasRankAt hL.1 (by rwa [geomPointOver_apply])
  have hd := hasCentralizerDim_of_maximal hB hmax
  rw [geomPointOver_apply] at hd
  obtain ⟨M, _, _, φ, hφ, e⟩ := exists_imageSections_of_isAlgClosed hL.1
  have h1 : HasTypeAt L (closedPoint (AlgebraicClosure (S.residueField s))) M :=
    hasTypeAt_of_imageSections (𝟙 _) hφ ((SubgroupSections.res_id _).trans e) _
  obtain ⟨ε⟩ := h1.unique hr
  let i := diagonalizableGroupIsoOfMulEquiv S ε
  have hmi : Mono i.inv.hom.hom := inferInstanceAs (Mono ((Grp.forget _).mapIso i).inv)
  have h2 := le_of_hasCentralizerDim (hφ.precomp i.inv) (e.trans (imageSections_precomp_iso φ i.symm).symm) hd
  exact Nat.cast_le.mp (WithBot.coe_le_coe.mp h2)

/-- If `G` has a maximal torus over `T`, the nilpotent rank is locally constant on `T`. (This uses Borel's theorem.) -/
theorem isLocallyConstant_nilpotentRank_comp (hB : MaximalToriConjugateStatement.{u}) {K : SubgroupSections G T} (hK : IsMaximalTorus K) :
    IsLocallyConstant fun t : T.left ↦ nilpotentRank G (T.hom t) := by
  have h (n : ℕ) (t : T.left) : (∃ d, HasCentralizerDim K t d ∧ d ≤ n) ↔ nilpotentRank G (T.hom t) ≤ n := by
    have h1 := hasCentralizerDim_of_isMaximalTorus hB hK t
    constructor
    · rintro ⟨d, hd, hdn⟩
      rw [← h1.eq hd] at hdn
      exact Nat.cast_le.mp (WithBot.coe_le_coe.mp hdn)
    · intro hn
      exact ⟨_, h1, WithBot.coe_le_coe.mpr (Nat.cast_le.mpr hn)⟩
  have hcl (n : ℕ) : IsClopen {t : T.left | nilpotentRank G (T.hom t) ≤ n} := by
    convert isClopen_hasCentralizerDim_le hK.1.1 n using 1
    ext t
    exact (h n t).symm
  refine (IsLocallyConstant.iff_exists_open _).mpr fun t ↦ ?_
  refine ⟨{t' | nilpotentRank G (T.hom t') ≤ nilpotentRank G (T.hom t)} ∩ {t' | nilpotentRank G (T.hom t') ≤ nilpotentRank G (T.hom t) - 1}ᶜ ∪
    {t' | nilpotentRank G (T.hom t') ≤ nilpotentRank G (T.hom t)} ∩ {t' | nilpotentRank G (T.hom t) = 0}, ?_, ?_, ?_⟩
  · exact ((hcl _).isOpen.inter (hcl _).compl.isOpen).union ((hcl _).isOpen.inter isOpen_const)
  · by_cases h0 : nilpotentRank G (T.hom t) = 0
    · exact Or.inr ⟨le_refl (nilpotentRank G (T.hom t)), h0⟩
    · refine Or.inl ⟨le_refl (nilpotentRank G (T.hom t)), fun h1 ↦ ?_⟩
      have h2 : nilpotentRank G (T.hom t) ≤ nilpotentRank G (T.hom t) - 1 := h1
      omega
  · rintro t' (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · have h1 : nilpotentRank G (T.hom t') ≤ nilpotentRank G (T.hom t) := h1
      have h2 : ¬ nilpotentRank G (T.hom t') ≤ nilpotentRank G (T.hom t) - 1 := h2
      change nilpotentRank G (T.hom t') = nilpotentRank G (T.hom t)
      omega
    · have h1 : nilpotentRank G (T.hom t') ≤ nilpotentRank G (T.hom t) := h1
      have h2 : nilpotentRank G (T.hom t) = 0 := h2
      change nilpotentRank G (T.hom t') = nilpotentRank G (T.hom t)
      omega

/-- XII 1.7 d): if the reductive rank is locally constant, so is the nilpotent rank. (This uses Borel's theorem.) -/
theorem isLocallyConstant_nilpotentRank (hB : MaximalToriConjugateStatement.{u}) (hr : IsLocallyConstant (reductiveRank G)) :
    IsLocallyConstant (nilpotentRank G) := by
  refine (IsLocallyConstant.iff_exists_open _).mpr fun s ↦ ?_
  obtain ⟨U, hU, hs, hU'⟩ := (IsLocallyConstant.iff_exists_open _).mp hr s
  obtain ⟨V, f, K, hf, -, ⟨v, hv⟩, -, hK⟩ := exists_etale_maximalTorus (G := G) ⟨⟨U, hU⟩, hs, hU'⟩ ⊤ trivial
  have h1 := isLocallyConstant_nilpotentRank_comp hB hK
  refine ⟨f '' {w : V | nilpotentRank G (f w) = nilpotentRank G s}, f.isOpenMap _ (h1.isOpen_fiber (nilpotentRank G s)),
    ⟨v, congrArg (nilpotentRank G) hv, hv⟩, ?_⟩
  rintro _ ⟨w, hw, rfl⟩
  exact hw

/-- XII 1.9: let `s` be a point where the reductive rank and the nilpotent rank are equal (the Cartan subgroups of the geometric fibre are tori). Then both
ranks are constant near `s`. (This uses Borel's theorem.) -/
theorem exists_opens_rank_eq (hB : MaximalToriConjugateStatement.{u}) {s : S} (hs : reductiveRank G s = nilpotentRank G s) :
    ∃ U : S.Opens, s ∈ U ∧ ∀ s' ∈ U, reductiveRank G s' = reductiveRank G s ∧ nilpotentRank G s' = nilpotentRank G s := by
  refine ⟨⟨_, (isOpen_setOf_le_reductiveRank G (reductiveRank G s)).inter (isOpen_setOf_nilpotentRank_le G (nilpotentRank G s))⟩,
    ⟨le_refl (reductiveRank G s), le_refl (nilpotentRank G s)⟩, fun s' ⟨h1, h2⟩ ↦ ?_⟩
  have h1 : reductiveRank G s ≤ reductiveRank G s' := h1
  have h2 : nilpotentRank G s' ≤ nilpotentRank G s := h2
  have h3 := reductiveRank_le_nilpotentRank (G := G) hB s'
  omega

end Rank

end SGA.SGA3.ExposeXII
