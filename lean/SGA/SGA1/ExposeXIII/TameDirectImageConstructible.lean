/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeXIII.LocallyConstantAlong
import SGA.SGA1.ExposeXIII.StrataCharts

/-!
# SGA 1, Exposé XIII, 2.4 2): the direct image of a tame sheaf is constructible

* `nonempty_etalePullback_pushforward_iso`: `i^* i_* A ≅ A`, for an open immersion `i`.
* `isConstructibleSheaf_pushforward_of_isTameOn`: on an affine scheme `X` with a divisor with strictly normal crossings, the direct image of a tame, locally
  constant sheaf of finite sets is constructible.
* `isEtaleLocallyConstructible_pushforward_of_isTamelyRamifiedSheaf`: XIII 2.4 2) for sheaves of sets, case b), over any base.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry Opposite TopologicalSpace IsLocalRing
open AlgebraicGeometry.Scheme (SectionMap etalePullback etalePushforward IsLocallyConstantFiniteSheaf IsConstructibleSheaf)

-- See the comment in `SGA.Foundations.Etale.Functoriality`.
set_option backward.isDefEq.respectTransparency false

namespace SGA.SGA1.ExposeXIII

open SGA.SGA1.ExposeV (geometricPointAt)

section Open

variable {X U : Scheme.{u}} (i : U ⟶ X) [IsOpenImmersion i]

/-- `V ⟶ U ×_X V`, for `V` étale over the open subscheme `U`. -/
noncomputable def toOpenPullback (V : U.Etale) : V ⟶ (Scheme.Etale.pullback i).obj ((Scheme.Etale.map i).obj V) :=
  Scheme.Etale.toPullback (m := i) (W := (Scheme.Etale.map i).obj V) (𝟙 V.left) (Category.id_comp _)

/-- `U ×_X V ⟶ V`, for `V` étale over the open subscheme `U`. -/
noncomputable def fromOpenPullback (V : U.Etale) : (Scheme.Etale.pullback i).obj ((Scheme.Etale.map i).obj V) ⟶ V :=
  MorphismProperty.Over.homMk (pullback.fst (V.hom ≫ i) i) (by
    rw [← cancel_mono i]
    exact (Category.assoc _ _ _).trans pullback.condition)

lemma toOpenPullback_from (V : U.Etale) : toOpenPullback i V ≫ fromOpenPullback i V = 𝟙 V :=
  MorphismProperty.Over.Hom.ext (Scheme.Etale.toPullback_left_fst (m := i) (W := (Scheme.Etale.map i).obj V) (𝟙 V.left) (Category.id_comp _))

lemma fromOpenPullback_to (V : U.Etale) : fromOpenPullback i V ≫ toOpenPullback i V = 𝟙 _ := by
  refine MorphismProperty.Over.Hom.ext (pullback.hom_ext ?_ ?_)
  · have h : (toOpenPullback i V).left ≫ pullback.fst (V.hom ≫ i) i = 𝟙 _ :=
      Scheme.Etale.toPullback_left_fst (m := i) (W := (Scheme.Etale.map i).obj V) (𝟙 V.left) (Category.id_comp _)
    change ((fromOpenPullback i V).left ≫ (toOpenPullback i V).left) ≫ pullback.fst (V.hom ≫ i) i = 𝟙 _ ≫ pullback.fst (V.hom ≫ i) i
    rw [Category.assoc, h, Category.id_comp]
    exact Category.comp_id _
  · exact (MorphismProperty.Over.w (fromOpenPullback i V ≫ toOpenPullback i V)).trans (MorphismProperty.Over.w (𝟙 _)).symm

/-- `i^* i_* A ≅ A`, for an open immersion `i`. -/
theorem nonempty_etalePullback_pushforward_iso (A : Sheaf U.smallEtaleTopology (Type u)) :
    Nonempty ((etalePullback i).obj ((etalePushforward i).obj A) ≅ A) := by
  let Φ : SectionMap i ((etalePushforward i).obj A).obj A.obj := SectionMap.ofFamily (fun W x ↦ x) (by
    intro W W' φ x
    rfl)
  have happ {W : X.Etale} {V : U.Etale} (k : V.left ⟶ W.left) (hk : k ≫ W.hom = V.hom ≫ i) (x : A.obj.obj (op ((Scheme.Etale.pullback i).obj W))) :
      Φ.app k hk x = A.obj.map (Scheme.Etale.toPullback k hk).op x := rfl
  have HΦ : Φ.IsInverseImage := by
    refine ⟨fun V x' v ↦ ?_, fun W x y V k hk h v ↦ ?_⟩
    · refine ⟨V, 𝟙 V, (Scheme.Etale.map i).obj V, 𝟙 _, Category.id_comp _, A.obj.map (fromOpenPullback i V).op x', ⟨v, rfl⟩, ?_⟩
      rw [happ]
      change _ = A.obj.map (toOpenPullback i V).op (A.obj.map (fromOpenPullback i V).op x')
      rw [← Functor.map_comp_apply, ← op_comp, toOpenPullback_from]
    · let b : (Scheme.Etale.map i).obj V ⟶ W := MorphismProperty.Over.homMk k hk
      refine ⟨(Scheme.Etale.map i).obj V, b, v, rfl, ?_⟩
      have hb : fromOpenPullback i V ≫ Scheme.Etale.toPullback k hk = (Scheme.Etale.pullback i).map b := by
        have h₁ : toOpenPullback i V ≫ (Scheme.Etale.pullback i).map b = Scheme.Etale.toPullback k hk := by
          refine Scheme.Etale.toPullback_hom_ext ?_
          have h₂ : ((Scheme.Etale.pullback i).map b).left ≫ pullback.fst W.hom i = pullback.fst (V.hom ≫ i) i ≫ k := pullback.lift_fst _ _ _
          have h₃ : (toOpenPullback i V).left ≫ pullback.fst (V.hom ≫ i) i = 𝟙 _ :=
            Scheme.Etale.toPullback_left_fst (m := i) (W := (Scheme.Etale.map i).obj V) (𝟙 V.left) (Category.id_comp _)
          refine (Category.assoc _ _ _).trans ((congrArg ((toOpenPullback i V).left ≫ ·) h₂).trans ?_)
          rw [reassoc_of% h₃]
          exact (Scheme.Etale.toPullback_left_fst k hk).symm
        rw [← h₁, ← Category.assoc, fromOpenPullback_to, Category.id_comp]
      change A.obj.map ((Scheme.Etale.pullback i).map b).op x = A.obj.map ((Scheme.Etale.pullback i).map b).op y
      rw [happ, happ] at h
      rw [← hb, op_comp, Functor.map_comp_apply, h, Functor.map_comp_apply]
  exact ⟨asIso HΦ.isInverseImageMap.toHom⟩

end Open

section Chart

variable {X S U : Scheme.{u}} {p : X ⟶ S} {ι : Type} [Finite ι] {f : ι → Γ(X, ⊤)} (hf : IsStrictNormalCrossings p f)
  {i : U ⟶ X} [IsOpenImmersion i] (hi : Set.range i = (⨅ j, X.basicOpen (f j) : X.Opens))

omit [Finite ι] in
/-- The inverse image of the divisor is given by the inverse images of the functions. -/
lemma preimage_iUnion_zeroLocus {W : Scheme.{u}} (v : W ⟶ X) :
    v ⁻¹' ⋃ j, X.zeroLocus {f j} = ⋃ j, W.zeroLocus {pullbackFunctions v f j} := by
  ext z
  simp only [Set.mem_preimage, Set.mem_iUnion]
  exact exists_congr fun j ↦ (mem_zeroLocus_appTop_iff (f j) z).symm

include hf hi in
/-- The direct image of a tame sheaf is locally constant along a part of a stratum: the case where `e` is invertible. -/
theorem isLocallyConstantFiniteSheaf_pushforward_of_isUnit {A : Sheaf U.smallEtaleTopology (Type u)} (hA : IsLocallyConstantConstructible A)
    (hAt : IsTameOn p (⋃ j, X.zeroLocus {f j}) i A) {N : ℕ} (hN : HasFibresLE A N) {I : Set ι} (hI : I.Nonempty) {e : ℕ} (he : IsUnit (e : Γ(X, ⊤)))
    (he0 : 0 < e) {T : Scheme.{u}} (t : T ⟶ X) (hTI : Set.range t ⊆ stratum f I)
    (hTe : ∀ x ∈ Set.range t, ∀ d : ℕ, d ≠ 0 → d ≤ N → x ∈ X.basicOpen (d : Γ(X, ⊤)) → d ∣ e) :
    IsLocallyConstantFiniteSheaf ((etalePullback t).obj ((etalePushforward i).obj A)) := by
  have hVs := surjective_kummerCover I hi he he0
  have hV₁ := quasiCompact_kummerCover I hi he he0
  have hV₂ := quasiSeparated_kummerCover I hi he he0
  refine isLocallyConstantFiniteSheaf_of_isGoodAt t fun z ↦ ?_
  obtain ⟨W₀, w₀, hw₀, ⟨C⟩⟩ := exists_stratumChart_kummer hf hI hi he he0 hTI hTe hA hAt hN (x := t z) ⟨z, rfl⟩
  exact ⟨W₀, w₀, C.Invariants, inferInstance, C.invariantSection, hw₀, fun w hw ↦
    C.isGoodAt ((isConnectedAlong_kummerCover hf hI hi he he0).mono hTI) hw⟩

include hf hi in
/-- The direct image of a tame sheaf is locally constant along a part of a stratum on which the same integers `d ≤ N` are invertible. -/
theorem isLocallyConstantFiniteSheaf_pushforward_of_stratum {A : Sheaf U.smallEtaleTopology (Type u)} (hA : IsLocallyConstantConstructible A)
    (hAt : IsTameOn p (⋃ j, X.zeroLocus {f j}) i A) {N : ℕ} (hN : HasFibresLE A N) {I : Set ι} {e : ℕ} (he0 : 0 < e) {T : Scheme.{u}} (t : T ⟶ X)
    (he : Set.range t ⊆ X.basicOpen (e : Γ(X, ⊤))) (hTI : Set.range t ⊆ stratum f I)
    (hTe : ∀ x ∈ Set.range t, ∀ d : ℕ, d ≠ 0 → d ≤ N → x ∈ X.basicOpen (d : Γ(X, ⊤)) → d ∣ e) :
    IsLocallyConstantFiniteSheaf ((etalePullback t).obj ((etalePushforward i).obj A)) := by
  rcases I.eq_empty_or_nonempty with rfl | hI
  · -- the part lies in `U`
    have hr : Set.range t ⊆ Set.range i := fun x hx ↦ by
      rw [hi, Opens.coe_iInf, Set.mem_iInter]
      intro j
      by_contra hj
      refine (hTI hx j).1 ?_
      rw [Scheme.zeroLocus_singleton]
      exact hj
    let t₀ : T ⟶ U := IsOpenImmersion.lift i t hr
    have ht₀ : t₀ ≫ i = t := IsOpenImmersion.lift_fac i t hr
    obtain ⟨φ⟩ := nonempty_etalePullback_pushforward_iso i A
    refine (hA.etalePullback t₀).of_iso ((etalePullback t₀).mapIso φ.symm ≪≫ (Scheme.etalePullbackComp t₀ i).app _ ≪≫ eqToIso (by rw [ht₀]))
  · let O : X.Opens := X.basicOpen (e : Γ(X, ⊤))
    let v : (O : Scheme.{u}) ⟶ X := O.ι
    let i' : pullback v i ⟶ O := pullback.fst v i
    let h : pullback v i ⟶ U := pullback.snd v i
    have hi' := range_nbhd hi v
    have hf' : IsStrictNormalCrossings (v ≫ p) (pullbackFunctions v f) := hf.comp_etale v
    have hAt' := hAt.of_weaklyEtale (isNormalCrossingsSupport_iUnion_zeroLocus hf) hA v i' h pullback.condition.symm
    rw [preimage_iUnion_zeroLocus] at hAt'
    have heu : IsUnit (e : Γ((O : Scheme.{u}), ⊤)) := by
      have h₁ := isUnit_appTop_of_range_subset (i := v) (f := (e : Γ(X, ⊤))) (by rw [Scheme.Opens.range_ι])
      rwa [map_natCast] at h₁
    let t' : T ⟶ O := IsOpenImmersion.lift v t (by rw [Scheme.Opens.range_ι]; exact he)
    have ht' : t' ≫ v = t := IsOpenImmersion.lift_fac _ _ _
    have hv (z : T) : v (t' z) = t z := by rw [← Scheme.Hom.comp_apply, ht']
    have hTI' : Set.range t' ⊆ stratum (pullbackFunctions v f) I := by
      rintro _ ⟨z, rfl⟩ j
      exact mem_zeroLocus_iff_of_mem_stratum v (by rw [hv]; exact hTI ⟨z, rfl⟩) j
    have hTe' : ∀ x ∈ Set.range t', ∀ d : ℕ, d ≠ 0 → d ≤ N → x ∈ (O : Scheme.{u}).basicOpen (d : Γ((O : Scheme.{u}), ⊤)) → d ∣ e := by
      rintro _ ⟨z, rfl⟩ d hd hdN hx
      refine hTe (t z) ⟨z, rfl⟩ d hd hdN ?_
      have h₁ : t' z ∈ v ⁻¹ᵁ X.basicOpen (d : Γ(X, ⊤)) := by
        rw [Scheme.preimage_basicOpen_top, map_natCast]
        exact hx
      rw [← hv]
      exact h₁
    have hlc := isLocallyConstantFiniteSheaf_pushforward_of_isUnit hf' hi' (hA.etalePullback h) hAt' (hN.etalePullback h) hI heu he0 t' hTI' hTe'
    have hsq : IsPullback h i' i v := (IsPullback.of_hasPullback v i).flip
    have hiso := Scheme.isIso_etaleBaseChangeMap_of_etale v hsq A
    refine hlc.of_iso ((etalePullback t').mapIso (asIso ((Scheme.etaleBaseChangeMap hsq.w).app A)).symm ≪≫
      (Scheme.etalePullbackComp t' v).app _ ≪≫ eqToIso (by rw [ht']))

/-- The functions `f_j` and the integers `d ≤ N`. -/
noncomputable def strataFunctions (f : ι → Γ(X, ⊤)) (N : ℕ) : ι ⊕ Fin (N + 1) → Γ(X, ⊤) := Sum.elim f fun d ↦ (d.1 : Γ(X, ⊤))

/-- The indices of the functions that vanish on a stratum. -/
def strataIndices {N : ℕ} (M : Set (ι ⊕ Fin (N + 1))) : Set ι := {j | Sum.inl j ∉ M}

open Classical in
/-- The product of the integers `d ≤ N`, `d ≠ 0`, that are invertible on a stratum. -/
noncomputable def strataLevel {N : ℕ} (M : Set (ι ⊕ Fin (N + 1))) : ℕ := ∏ d : Fin (N + 1), if Sum.inr d ∈ M ∧ d.1 ≠ 0 then d.1 else 1

omit [Finite ι] in
lemma strataLevel_pos {N : ℕ} (M : Set (ι ⊕ Fin (N + 1))) : 0 < strataLevel M := Finset.prod_pos fun d _ ↦ by
  split_ifs with h
  · exact Nat.pos_of_ne_zero h.2
  · exact one_pos

omit [Finite ι] in
lemma unitStratum_subset_stratum {N : ℕ} (M : Set (ι ⊕ Fin (N + 1))) : unitStratum (strataFunctions f N) M ⊆ stratum f (strataIndices M) :=
  fun x hx j ↦ by
    rw [Scheme.zeroLocus_singleton]
    exact not_congr (hx (Sum.inl j))

omit [Finite ι] in
lemma dvd_strataLevel {N : ℕ} {M : Set (ι ⊕ Fin (N + 1))} {x : X} (hx : x ∈ unitStratum (strataFunctions f N) M) {d : ℕ} (hd : d ≠ 0) (hdN : d ≤ N)
    (h : x ∈ X.basicOpen (d : Γ(X, ⊤))) : d ∣ strataLevel M := by
  let d' : Fin (N + 1) := ⟨d, Nat.lt_succ_of_le hdN⟩
  have h₁ : Sum.inr d' ∈ M := (hx (Sum.inr d')).1 h
  unfold strataLevel
  refine dvd_trans (dvd_of_eq ?_) (Finset.dvd_prod_of_mem _ (Finset.mem_univ d'))
  exact (ite_eq_left (show Sum.inr d' ∈ M ∧ d'.1 ≠ 0 from ⟨h₁, hd⟩)).symm

omit [Finite ι] in
lemma unitStratum_subset_basicOpen_strataLevel {N : ℕ} (M : Set (ι ⊕ Fin (N + 1))) :
    unitStratum (strataFunctions f N) M ⊆ X.basicOpen ((strataLevel M : ℕ) : Γ(X, ⊤)) := fun x hx ↦ by
  have h (s : Finset (Fin (N + 1))) (a : Fin (N + 1) → ℕ) (ha : ∀ d ∈ s, x ∈ X.basicOpen (a d : Γ(X, ⊤))) :
      x ∈ X.basicOpen ((∏ d ∈ s, a d : ℕ) : Γ(X, ⊤)) := by
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | insert d s hd ih =>
      rw [Finset.prod_insert hd, Nat.cast_mul, Scheme.basicOpen_mul]
      exact ⟨ha d (Finset.mem_insert_self d s), ih fun d' hd' ↦ ha d' (Finset.mem_insert_of_mem hd')⟩
  refine h Finset.univ _ fun d _ ↦ ?_
  split_ifs with hdM
  · exact (hx (Sum.inr d)).2 hdM.1
  · simp

include hf hi in
/-- **XIII 2.4 2) for sheaves of sets, on a chart**: on an affine scheme with a divisor with strictly normal crossings, the direct image of a tame, locally
constant sheaf of finite sets is constructible. -/
theorem isConstructibleSheaf_pushforward_of_isTameOn [IsAffine X] {A : Sheaf U.smallEtaleTopology (Type u)} (hA : IsLocallyConstantConstructible A)
    (hAt : IsTameOn p (⋃ j, X.zeroLocus {f j}) i A) : IsConstructibleSheaf ((etalePushforward i).obj A) := by
  have hiq := quasiCompact_of_range_eq hi
  have hU : CompactSpace U := QuasiCompact.compactSpace_of_compactSpace i
  obtain ⟨N, hN⟩ := exists_hasFibresLE hA
  refine isConstructibleSheaf_of_strata (strataFunctions f N) fun M T t ht hr ↦ ?_
  refine isLocallyConstantFiniteSheaf_pushforward_of_stratum hf hi hA hAt hN (I := strataIndices M) (strataLevel_pos M) t ?_ ?_ ?_
  · rw [hr]
    exact unitStratum_subset_basicOpen_strataLevel M
  · rw [hr]
    exact unitStratum_subset_stratum M
  · intro x hx d hd hdN h
    rw [hr] at hx
    exact dvd_strataLevel hx hd hdN h

end Chart

section Main

variable {X S : Scheme.{u}} {p : X ⟶ S} {Y : Set X} {U : X.Opens}

/-- A divisor with normal crossings has affine charts. -/
lemma IsNormalCrossingsSupport.exists_affine_chart (hY : IsNormalCrossingsSupport p Y) (x : X) : ∃ (W : Scheme.{u}) (e : W ⟶ X) (_ : Etale e) (_ : IsAffine W)
    (ι : Type) (_ : Finite ι) (f : ι → Γ(W, ⊤)), x ∈ Set.range e ∧ IsStrictNormalCrossings (e ≫ p) f ∧ e ⁻¹' Y = ⋃ j, W.zeroLocus {f j} := by
  obtain ⟨α, W, e, he, hcov, hloc⟩ := hY
  obtain ⟨a, w, hw⟩ := Set.mem_iUnion.1 (hcov ▸ Set.mem_univ x : x ∈ ⋃ a, Set.range (e a))
  have := he a
  obtain ⟨ι, hι, f, hf, hYa⟩ := hloc a
  obtain ⟨O, hO, hwO, -⟩ := exists_isAffineOpen_mem_and_subset (U := (⊤ : (W a).Opens)) (x := w) trivial
  refine ⟨O, O.ι ≫ e a, inferInstance, hO, ι, hι, pullbackFunctions O.ι f, ⟨⟨w, hwO⟩, (Scheme.Hom.comp_apply O.ι (e a) _).trans hw⟩, ?_, ?_⟩
  · have h₁ := hf.comp_etale O.ι
    rwa [← Category.assoc] at h₁
  · rw [← preimage_iUnion_zeroLocus, ← hYa]
    rfl

/-- The complement of the divisor in a chart. -/
lemma range_pullback_fst_of_chart (hU : (U : Set X) = Yᶜ) {W : Scheme.{u}} (e : W ⟶ X) {ι : Type} [Finite ι] {f : ι → Γ(W, ⊤)}
    (hYe : e ⁻¹' Y = ⋃ j, W.zeroLocus {f j}) : Set.range (pullback.fst e U.ι) = (⨅ j, W.basicOpen (f j) : W.Opens) := by
  ext z
  rw [Scheme.Pullback.range_fst, Set.mem_preimage, Scheme.Opens.range_ι, hU, Opens.coe_iInf, Set.mem_iInter]
  have h₁ : e z ∈ Yᶜ ↔ z ∉ e ⁻¹' Y := Iff.rfl
  rw [h₁, hYe, Set.mem_iUnion, not_exists]
  refine forall_congr' fun j ↦ ?_
  rw [Scheme.zeroLocus_singleton]
  exact not_not

/-- **XIII 2.4 2), for sheaves of sets, case b)**: let `Y` be the support of a divisor of `X` with normal crossings relative to `S`, `U = X - Y`, and `F` a
locally constant sheaf of finite sets on `U`, tamely ramified along `Y` relative to `S`. Then `i_* F` is constructible. `S` is any scheme. (Constructible
means here: constructible locally for the étale topology of `X`, for a finite partition into constructible parts. For `X` quasi-compact and quasi-separated
this is the definition of SGA 4 IX 2.3, by descent; the descent is not used here.) -/
theorem isEtaleLocallyConstructible_pushforward_of_isTamelyRamifiedSheaf (hU : (U : Set X) = Yᶜ) (hY : IsNormalCrossingsSupport p Y)
    {F : Sheaf (U : Scheme.{u}).smallEtaleTopology (Type u)} (hF : IsLocallyConstantConstructible F) (hFt : IsTamelyRamifiedSheaf p Y U F) :
    IsEtaleLocallyConstructible ((etalePushforward U.ι).obj F) := fun x ↦ by
  obtain ⟨W, e, he, hW, ι, hι, f, hx, hf, hYe⟩ := hY.exists_affine_chart x
  let i : pullback e U.ι ⟶ W := pullback.fst e U.ι
  let h : pullback e U.ι ⟶ U := pullback.snd e U.ι
  have hi := range_pullback_fst_of_chart hU e hYe
  have hAt := (isTameOn_ι hY hF hFt).of_weaklyEtale hY hF e i h pullback.condition.symm
  rw [hYe] at hAt
  have hsq : IsPullback h i U.ι e := (IsPullback.of_hasPullback e U.ι).flip
  have hiso := Scheme.isIso_etaleBaseChangeMap_of_etale e hsq F
  exact ⟨W, e, he, hx, (isConstructibleSheaf_pushforward_of_isTameOn hf hi (hF.etalePullback h) hAt).of_iso
    (asIso ((Scheme.etaleBaseChangeMap hsq.w).app F)).symm⟩

end Main

end SGA.SGA1.ExposeXIII
