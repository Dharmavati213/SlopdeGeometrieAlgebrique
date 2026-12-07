/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA3.ExposeIX.LocalForm

/-!
# SGA 3, Exposé IX, 2.1 c), 2.2, 2.7 (kernels) and 2.9

Let `G` and `H` be groups of multiplicative type over `S`.

* `IsMultiplicativeType.isCommMonObj`: they are commutative.
* 2.1 c), second part: if `S` is quasi-compact, `G` is finite iff it is of finite type and killed by some `n > 0`.
* 2.2: the kernel of `x ↦ x ^ n` is a group of multiplicative type, integral over `S`, and finite if `G` is of finite
  type.
* 2.7 (i), first assertion: the kernel of a homomorphism `G ⟶ H`, with `H` of finite type, is of multiplicative type.
* 2.9: the points `s` such that `u_s` is a monomorphism (resp. faithfully flat, resp. an isomorphism) form an open and
  closed subset, and `u` has the property over this subset.
-/

universe u

open CategoryTheory Limits Opposite AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
open MonObj SGA.SGA3.ExposeVIII GroupScheme

namespace SGA.SGA3.ExposeIX

variable {S : Scheme.{u}} {G H K : Grp (Over S)}

section Commutative

lemma isCommMonObj_iff (G : Grp (Over S)) : IsCommMonObj G.X ↔
    fst G.X G.X * snd G.X G.X = snd G.X G.X * fst G.X G.X := by
  have e : μ[G.X] = fst G.X G.X * snd G.X G.X := by
    rw [Hom.mul_def, lift_fst_snd, Category.id_comp]
  have e' : (β_ G.X G.X).hom ≫ μ[G.X] = snd G.X G.X * fst G.X G.X := by
    rw [Hom.mul_def]
    congr 1
  rw [← e, ← e']
  exact ⟨fun h ↦ h.mul_comm.symm, fun h ↦ ⟨h.symm⟩⟩

lemma isCommMonObj_of_iso (e : G ≅ H) [IsCommMonObj H.X] : IsCommMonObj G.X := by
  rw [isCommMonObj_iff]
  have : IsIso e.hom.hom.hom := inferInstanceAs (IsIso ((Grp.forget _).mapIso e).hom)
  rw [← cancel_mono e.hom.hom.hom, MonObj.mul_comp, MonObj.mul_comp]
  exact mul_comm _ _

/-- A group of multiplicative type is commutative. -/
theorem IsMultiplicativeType.isCommMonObj (h : IsMultiplicativeType G) : IsCommMonObj G.X := by
  rw [isCommMonObj_iff]
  refine hom_ext_of_fpqc_local fun s ↦ ?_
  obtain ⟨U, S', f, hs, h1, h2, h3, M, _, ⟨e⟩⟩ := h s
  have : IsCommMonObj (Grp.mk (diagonalizableGroup S' M)).X :=
    inferInstanceAs (IsCommMonObj (diagonalizableGroup S' M))
  have := isCommMonObj_of_iso e
  refine ⟨U, S', f, hs, h1, h2, h3, ?_⟩
  refine (Functor.map_mul (F := Over.pullback (f ≫ U.ι)) (fst G.X G.X) (snd G.X G.X)).trans ?_
  refine Eq.trans ?_ (Functor.map_mul (F := Over.pullback (f ≫ U.ι)) (snd G.X G.X) (fst G.X G.X)).symm
  exact mul_comm (G := (Over.pullback (f ≫ U.ι)).obj (G.X ⊗ G.X) ⟶
    ((GroupScheme.baseChange (f ≫ U.ι)).obj G).X) _ _

end Commutative

section Power

variable (G) in
/-- The homomorphism `x ↦ x ^ n` of a commutative group scheme. -/
noncomputable def powHom [IsCommMonObj G.X] (n : ℕ) : G ⟶ G := (𝟙 G) ^ n

lemma powHom_hom_hom [IsCommMonObj G.X] (n : ℕ) : (powHom G n).hom.hom = (𝟙 G.X) ^ n := by
  rw [powHom, Grp.Hom.hom_pow, Mon.Hom.hom_pow]
  rfl

lemma baseChange_powHom [IsCommMonObj G.X] {T : Scheme.{u}} (f : T ⟶ S) (n : ℕ) :
    ((GroupScheme.baseChange f).map (powHom G n)).hom.hom = (𝟙 ((GroupScheme.baseChange f).obj G).X) ^ n := by
  rw [← pullback_map_pow, ← powHom_hom_hom]
  rfl

/-- The map `x ↦ x ^ n` is compatible with isomorphisms. -/
lemma pow_eq_of_iso (e : G ≅ H) (n : ℕ) :
    (𝟙 G.X) ^ n = e.hom.hom.hom ≫ ((𝟙 H.X) ^ n) ≫ e.inv.hom.hom := by
  have h : e.hom.hom.hom ≫ e.inv.hom.hom = 𝟙 _ := congr(($(e.hom_inv_id)).hom.hom)
  rw [MonObj.pow_comp, Category.id_comp, MonObj.comp_pow, h]

/-- The kernel of `x ↦ x ^ n` on a group isomorphic to `D_S(M)` is isomorphic to `D_S(M / M ^ n)`. -/
lemma isSplitBy_of_isPullback_pow {M : Type u} [CommGroup M] (hG : IsSplitBy G M) {n : ℕ} {i : K ⟶ G}
    (hK : IsPullback i.hom.hom (toUnit K.X) ((𝟙 G.X) ^ n) η[G.X]) :
    IsSplitBy K (M ⧸ (powMonoidHom n : M →* M).range) := by
  obtain ⟨e⟩ := hG
  have : IsCommMonObj (Grp.mk (diagonalizableGroup S M)).X :=
    inferInstanceAs (IsCommMonObj (diagonalizableGroup S M))
  have := isCommMonObj_of_iso e
  have h1 : IsKernel i (powHom G n) := by
    rw [IsKernel, powHom_hom_hom]
    exact hK
  have h2 : IsKernel (Grp.ofHom (diagonalizableMap S (QuotientGroup.mk' (powMonoidHom n : M →* M).range)))
      (powHom (Grp.mk (diagonalizableGroup S M)) n) := by
    rw [IsKernel, powHom_hom_hom]
    exact isPullback_unit_diagonalizablePow S M n
  have h3 := h1.of_iso e e (Grp.hom_ext _ _ (by
    change (powHom G n).hom.hom = e.hom.hom.hom ≫ (powHom _ n).hom.hom ≫ e.inv.hom.hom
    rw [powHom_hom_hom, powHom_hom_hom]
    exact pow_eq_of_iso e n))
  obtain ⟨j, -⟩ := h3.exists_iso h2
  exact ⟨j⟩

lemma IsPullback.baseChange_pow {n : ℕ} {i : K ⟶ G}
    (hG : IsCommMonObj G.X) (hK : IsPullback i.hom.hom (toUnit K.X) ((𝟙 G.X) ^ n) η[G.X]) {T : Scheme.{u}}
    (f : T ⟶ S) : IsPullback ((GroupScheme.baseChange f).map i).hom.hom (toUnit _)
      ((𝟙 ((GroupScheme.baseChange f).obj G).X) ^ n) η[((GroupScheme.baseChange f).obj G).X] := by
  have h1 : IsKernel i (powHom G n) := by
    rw [IsKernel, powHom_hom_hom]
    exact hK
  have h2 := h1.baseChange f
  rw [IsKernel, baseChange_powHom] at h2
  exact h2

/-- IX.2.2: the kernel of `x ↦ x ^ n` on a group of multiplicative type is a group of multiplicative type. (SGA
assumes that `G` is of finite type.) -/
theorem IsMultiplicativeType.of_isPullback_pow (hG : IsMultiplicativeType G) {n : ℕ} {i : K ⟶ G}
    (hK : IsPullback i.hom.hom (toUnit K.X) ((𝟙 G.X) ^ n) η[G.X]) : IsMultiplicativeType K := fun s ↦ by
  obtain ⟨U, S', f, hs, h1, h2, h3, M, _, hM⟩ := hG s
  exact ⟨U, S', f, hs, h1, h2, h3, (isSplitBy_of_isPullback_pow hM
    (IsPullback.baseChange_pow hG.isCommMonObj hK _)).isDiagonalizable⟩

/-- If `G` is of type `M` at `s`, the kernel of `x ↦ x ^ n` is of type `M / M ^ n` at `s`. -/
lemma HasType.of_isPullback_pow (hG : IsMultiplicativeType G) {n : ℕ} {i : K ⟶ G}
    (hK : IsPullback i.hom.hom (toUnit K.X) ((𝟙 G.X) ^ n) η[G.X]) {s : S} {M : Type u} [CommGroup M]
    (hM : HasType G s M) : HasType K s (M ⧸ (powMonoidHom n : M →* M).range) := by
  obtain ⟨k, _, x, hx, hM⟩ := hM
  exact ⟨k, _, x, hx, isSplitBy_of_isPullback_pow hM (IsPullback.baseChange_pow hG.isCommMonObj hK _)⟩

/-- IX.2.2: the kernel of `x ↦ x ^ n`, for `n > 0`, on a group of multiplicative type is integral over `S`. -/
theorem IsMultiplicativeType.isIntegralHom_of_isPullback_pow (hG : IsMultiplicativeType G) {n : ℕ} (hn : 0 < n)
    {i : K ⟶ G} (hK : IsPullback i.hom.hom (toUnit K.X) ((𝟙 G.X) ^ n) η[G.X]) : IsIntegralHom K.X.hom := by
  refine (hG.of_isPullback_pow hK).isIntegralHom_iff.mpr fun s N _ hN ↦ ?_
  obtain ⟨M, _, hM⟩ := hG.exists_hasType s
  obtain ⟨e⟩ := (hM.of_isPullback_pow hG hK).unique hN
  exact fun x ↦ (Function.Injective.isOfFinOrder_iff (f := e.symm.toMonoidHom) e.symm.injective).mp
    (isMulTorsion_quotient_pow M hn (e.symm x))

/-- IX.2.2: if `G` is of multiplicative type and of finite type over `S`, the kernel of `x ↦ x ^ n`, for `n > 0`, is
finite over `S`. -/
theorem IsMultiplicativeType.isFinite_of_isPullback_pow (hG : IsMultiplicativeType G)
    [LocallyOfFiniteType G.X.hom] {n : ℕ} (hn : 0 < n)
    {i : K ⟶ G} (hK : IsPullback i.hom.hom (toUnit K.X) ((𝟙 G.X) ^ n) η[G.X]) : IsFinite K.X.hom := by
  refine (hG.of_isPullback_pow hK).isFinite_iff.mpr fun s N _ hN ↦ ?_
  obtain ⟨M, _, hM⟩ := hG.exists_hasType s
  have := hG.locallyOfFiniteType_iff.mp inferInstance s M hM
  obtain ⟨e⟩ := (hM.of_isPullback_pow hG hK).unique hN
  have := CommGroup.finite_of_fg_isMulTorsion _ (isMulTorsion_quotient_pow M hn)
  exact Finite.of_equiv _ e.toEquiv

/-- A group of multiplicative type is killed by `n` iff its types are. -/
theorem IsMultiplicativeType.pow_eq_one_iff (hG : IsMultiplicativeType G) (n : ℕ) : (𝟙 G.X) ^ n = 1 ↔
    ∀ (s : S) (M : Type u) [CommGroup M], HasType G s M → ∀ m : M, m ^ n = 1 := by
  have key {T : Scheme.{u}} [Nonempty T] {A : Grp (Over T)} {M : Type u} [CommGroup M] (hA : IsSplitBy A M) :
      (𝟙 A.X) ^ n = 1 ↔ ∀ m : M, m ^ n = 1 := by
    obtain ⟨e⟩ := hA
    rw [← diagonalizableGroup_pow_eq_one_iff T M n]
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · have := pow_eq_of_iso e.symm n
      rw [h, MonObj.one_comp] at this
      exact this.trans (MonObj.comp_one _)
    · have := pow_eq_of_iso e n
      refine this.trans ?_
      change e.hom.hom.hom ≫ ((𝟙 (diagonalizableGroup T M)) ^ n) ≫ e.inv.hom.hom = 1
      rw [h]
      exact (congrArg (e.hom.hom.hom ≫ ·) (MonObj.one_comp (M := (Grp.mk (diagonalizableGroup T M)).X)
        e.inv.hom.hom)).trans (MonObj.comp_one _)
  have hb {T : Scheme.{u}} (f : T ⟶ S) (h : (𝟙 G.X) ^ n = 1) :
      (𝟙 ((GroupScheme.baseChange f).obj G).X) ^ n = 1 := by
    rw [← pullback_map_pow, h]
    exact Functor.map_one (F := Over.pullback f)
  refine ⟨fun h s M _ hM ↦ ?_, fun h ↦ hom_ext_of_fpqc_local fun s ↦ ?_⟩
  · obtain ⟨k, _, x, ⟨a, -⟩, hM⟩ := hM
    have : Nonempty (Spec (.of k)) := ⟨a⟩
    exact (key hM).mp (hb x h)
  · obtain ⟨U, S', f, hs, h1, h2, h3, M, _, hM⟩ := hG s
    have : Nonempty S' := by
      obtain ⟨y, -⟩ := f.surjective ⟨s, hs⟩
      exact ⟨y⟩
    refine ⟨U, S', f, hs, h1, h2, h3, ?_⟩
    rw [pullback_map_pow]
    exact ((key hM).mpr (h _ M (IsSplitBy.hasType hM (Classical.arbitrary S')))).trans
      (Functor.map_one (F := Over.pullback (f ≫ U.ι)) (X := G.X) (M := G.X)).symm

/-- IX.2.1 c): if `S` is quasi-compact, a group of multiplicative type is finite over `S` iff it is of finite type and
killed by an integer `n > 0`. -/
theorem IsMultiplicativeType.isFinite_iff_pow_eq_one [CompactSpace S] (hG : IsMultiplicativeType G) :
    IsFinite G.X.hom ↔ LocallyOfFiniteType G.X.hom ∧ ∃ n : ℕ, 0 < n ∧ (𝟙 G.X) ^ n = 1 := by
  rw [hG.isFinite_iff, hG.locallyOfFiniteType_iff]
  refine ⟨fun h ↦ ⟨fun s M _ hM ↦ have := h s M hM; inferInstance, ?_⟩, fun ⟨h1, n, hn, h2⟩ s M _ hM ↦ ?_⟩
  · have h' (s : S) : ∃ (U : S.Opens) (n : ℕ), s ∈ U ∧ 0 < n ∧
        ∀ t ∈ U, ∀ (M : Type u) [CommGroup M], HasType G t M → ∀ m : M, m ^ n = 1 := by
      obtain ⟨M, _, hM⟩ := hG.exists_hasType s
      have := h s M hM
      obtain ⟨U, hs, hU⟩ := hG.exists_open_hasType hM
      refine ⟨U, Nat.card M, hs, Nat.card_pos, fun t ht N _ hN m ↦ ?_⟩
      obtain ⟨e⟩ := (hU t ht).unique hN
      rw [Nat.card_congr e.toEquiv, pow_card_eq_one']
    choose U n hs hn hU using h'
    obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover (fun s ↦ (U s : Set S)) (fun s ↦ (U s).isOpen)
      fun s _ ↦ Set.mem_iUnion.mpr ⟨s, hs s⟩
    refine ⟨∏ s ∈ t, n s, Finset.prod_pos fun s _ ↦ hn s, (hG.pow_eq_one_iff _).mpr fun s M _ hM m ↦ ?_⟩
    obtain ⟨x, hx, hxs⟩ := Set.mem_iUnion₂.mp (ht (Set.mem_univ s))
    obtain ⟨c, hc⟩ := Finset.dvd_prod_of_mem n hx
    rw [hc, pow_mul, hU x s hxs M hM, one_pow]
  · have := h1 s M hM
    exact CommGroup.finite_of_fg_isMulTorsion _ fun m ↦
      isOfFinOrder_iff_pow_eq_one.mpr ⟨n, hn, (hG.pow_eq_one_iff n).mp h2 s M hM m⟩

end Power

section Kernel

/-- The kernel of `D(v) : D_S(M) ⟶ D_S(N)` is `D_S(M / v(N))`. -/
lemma isKernel_diagonalizableMap {M N : Type u} [CommGroup M] [CommGroup N] (v : N →* M) :
    IsKernel (Grp.ofHom (diagonalizableMap S (QuotientGroup.mk' v.range))) (Grp.ofHom (diagonalizableMap S v)) :=
  isPullback_unit_diagonalizableMap (QuotientGroup.mk'_surjective _) (QuotientGroup.ker_mk' _)

/-- IX.2.7 (i), first assertion: the kernel of a homomorphism `u : G ⟶ H` of groups of multiplicative type, with `H` of
finite type, is of multiplicative type. -/
theorem IsMultiplicativeType.of_isKernel (hG : IsMultiplicativeType G) (hH : IsMultiplicativeType H)
    [LocallyOfFiniteType H.X.hom] {u : G ⟶ H} {i : K ⟶ G} (h : IsKernel i u) : IsMultiplicativeType K := by
  refine isMultiplicativeType_iff_locallyDiagonalizable.mpr fun s ↦ ?_
  obtain ⟨U, S', f, M, N, _, _, hs, h1, h2, h3, hM, hN⟩ := hG.exists_common_splitting hH s
  have : Nonempty S' := by
    obtain ⟨y, -⟩ := f.surjective ⟨s, hs⟩
    exact ⟨y⟩
  have := hN.fg
  refine ⟨U, S', f, hs, h1, h2, h3, fun x ↦ ?_⟩
  obtain ⟨V, hx, v, hv⟩ := exists_local_form_of_isSplitBy hM hN ((GroupScheme.baseChange (f ≫ U.ι)).map u) x
  obtain ⟨e, e', he⟩ := hv V V.ι (by rw [Scheme.Opens.range_ι])
  obtain ⟨j, -⟩ := (((h.baseChange (f ≫ U.ι)).baseChange V.ι).of_iso e e' he).exists_iso
    (isKernel_diagonalizableMap v)
  exact ⟨V, hx, IsSplitBy.isDiagonalizable ⟨j⟩⟩

/-- The kernel of a homomorphism to a separated group is a closed subgroup. -/
lemma isClosedImmersion_of_isKernel [IsSeparated H.X.hom] {u : G ⟶ H} {i : K ⟶ G} (h : IsKernel i u) :
    IsClosedImmersion i.hom.hom.left := by
  have h1 : IsPullback i.hom.hom.left (toUnit K.X).left u.hom.hom.left η[H.X].left :=
    IsPullback.map (Over.forget S) h
  have h2 : IsClosedImmersion η[H.X].left := by
    have : η[H.X].left ≫ H.X.hom = 𝟙 _ := Over.w η[H.X]
    have : IsClosedImmersion (η[H.X].left ≫ H.X.hom) := by rw [this]; infer_instance
    exact IsClosedImmersion.of_comp _ H.X.hom
  exact MorphismProperty.of_isPullback (P := @IsClosedImmersion) h1.flip h2

/-- IX.2.7 (ii): the kernel of `u : G ⟶ H` is of finite type if `G` is. -/
theorem IsMultiplicativeType.locallyOfFiniteType_of_isKernel (hH : IsMultiplicativeType H)
    [LocallyOfFiniteType G.X.hom] {u : G ⟶ H} {i : K ⟶ G} (h : IsKernel i u) :
    LocallyOfFiniteType K.X.hom := by
  have := hH.isAffineHom
  have := isClosedImmersion_of_isKernel h
  rw [← Over.w i.hom.hom]
  infer_instance

end Kernel

end SGA.SGA3.ExposeIX
