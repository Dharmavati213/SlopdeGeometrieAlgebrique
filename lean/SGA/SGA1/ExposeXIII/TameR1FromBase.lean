/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeXIII.ConstructibleGroupEmbedding
import SGA.SGA1.ExposeXIII.TameBaseChangeGroupsIso
import SGA.SGA1.ExposeXIII.TameFromBase
import SGA.SGA1.ExposeXIII.TameR1Constructible
import SGA.SGA1.ExposeXIII.TameR1EtaleAny

/-!
# SGA 1, Exposé XIII, 2.4 2), for sheaves of groups, case a)

Let `Y` be the support of a divisor of `X` with normal crossings relative to `S`, `U = X - Y`, `i : U ⟶ X`, and `F` a sheaf of groups on `U` which is, locally
for the étale topology on `X` and on `S`, the inverse image of a constructible sheaf of groups on `S`.

* `exists_sectionMap_of_ulift`: from large sets to small sets.
* `nonempty_etalePullback_tameR1Sheaf_iso_fromBase`: `R¹_tame i_* F` commutes with every change of base.
* `isLocallyConstantFiniteSheaf_tameR1Sheaf_fromBase`: over a part `Z` of the base where `F` comes from a locally constant sheaf, `R¹_tame i_* F` is locally
  constant on the strata.
* `isEtaleLocallyConstructible_tameR1Sheaf_fromBase`: XIII 2.4 2) for sheaves of groups, case a).
-/

universe u

open CategoryTheory Limits AlgebraicGeometry Opposite TopologicalSpace
open AlgebraicGeometry.Scheme (SectionMap etalePullback IsLocallyConstantFiniteSheaf IsConstructibleSheaf)

-- See the comment in `SGA.Foundations.Etale.Functoriality`.
set_option backward.isDefEq.respectTransparency false

namespace SGA.SGA1.ExposeXIII

section Universe

variable {X X' : Scheme.{u}} {g : X' ⟶ X} {A : X.Etaleᵒᵖ ⥤ Type u} {A' : X'.Etaleᵒᵖ ⥤ Type u} {B : X.Etaleᵒᵖ ⥤ Type (u + 1)} {B' : X'.Etaleᵒᵖ ⥤ Type (u + 1)}

/-- A map of sections between presheaves of large sets, which are isomorphic to presheaves of small sets, gives a map of sections of the small ones. -/
theorem exists_sectionMap_of_ulift (e : B ≅ A ⋙ uliftFunctor.{u + 1}) (e' : B' ≅ A' ⋙ uliftFunctor.{u + 1}) {Φ : SectionMap g B B'} (hΦ : Φ.IsInverseImage) :
    ∃ Ψ : SectionMap g A A', Ψ.IsInverseImage := by
  let up (W : X.Etale) (x : A.obj (op W)) : (A ⋙ uliftFunctor.{u + 1}).obj (op W) := ULift.up x
  let up' (V : X'.Etale) (x : A'.obj (op V)) : (A' ⋙ uliftFunctor.{u + 1}).obj (op V) := ULift.up x
  let α (W : X.Etale) (x : A.obj (op W)) : B.obj (op W) := e.inv.app (op W) (up W x)
  let β (V : X'.Etale) (y : B'.obj (op V)) : A'.obj (op V) := (e'.hom.app (op V) y).down
  have hα {W W' : X.Etale} (b : W' ⟶ W) (x : A.obj (op W)) : α W' (A.map b.op x) = B.map b.op (α W x) :=
    NatTrans.naturality_apply e.inv b.op (up W x)
  have hβ {V V' : X'.Etale} (a : V' ⟶ V) (y : B'.obj (op V)) : β V' (B'.map a.op y) = A'.map a.op (β V y) :=
    congrArg ULift.down (NatTrans.naturality_apply e'.hom a.op y)
  have hβinj (V : X'.Etale) : Function.Injective (β V) := fun y y' h ↦ by
    have h₁ : e'.hom.app (op V) y = e'.hom.app (op V) y' := ULift.ext _ _ h
    have h₂ (z : B'.obj (op V)) : e'.inv.app (op V) (e'.hom.app (op V) z) = z := congr($(e'.hom_inv_id_app (op V)) z)
    rw [← h₂ y, h₁, h₂]
  have hβsurj (V : X'.Etale) (x : A'.obj (op V)) : ∃ y, β V y = x := 
    ⟨e'.inv.app (op V) (up' V x), congrArg ULift.down congr($(e'.inv_hom_id_app (op V)) (up' V x))⟩
  have hαsurj (W : X.Etale) (y : B.obj (op W)) : ∃ x, α W x = y := ⟨(e.hom.app (op W) y).down, congr($(e.hom_inv_id_app (op W)) y)⟩
  have hαinj (W : X.Etale) : Function.Injective (α W) := fun x x' h ↦ by
    have h₁ := congrArg (e.hom.app (op W)) h
    have h₂ (z : A.obj (op W)) : e.hom.app (op W) (α W z) = up W z := congr($(e.inv_hom_id_app (op W)) (up W z))
    rw [h₂, h₂] at h₁
    exact congrArg ULift.down h₁
  refine ⟨{ app := fun k hk x ↦ β _ (Φ.app k hk (α _ x)), map_app := fun k hk a k' hk' h x ↦ ?_, app_map := fun k hk b k' hk' h x ↦ ?_ },
    ⟨fun V x' v ↦ ?_, fun W x y V k hk h v ↦ ?_⟩⟩
  · rw [← hβ, Φ.map_app k hk a k' hk' h]
  · rw [hα, Φ.app_map k hk b k' hk' h]
  · obtain ⟨y', rfl⟩ := hβsurj V x'
    obtain ⟨V', a, W, k, hk, y, hv, hy⟩ := hΦ.exists_local V y' v
    obtain ⟨x, rfl⟩ := hαsurj W y
    exact ⟨V', a, W, k, hk, x, hv, (hβ a y').symm.trans (congrArg (β V') hy)⟩
  · obtain ⟨W', b, w, hw, hb⟩ := hΦ.eq_local W (α W x) (α W y) V k hk (hβinj V h) v
    exact ⟨W', b, w, hw, hαinj W' ((hα b x).trans (hb.trans (hα b y).symm))⟩

end Universe

section BaseChange

variable {X S : Scheme.{u}} {p : X ⟶ S} {Y : Set X} {U : X.Opens} {F : (U : Scheme.{u}).Etaleᵒᵖ ⥤ GrpCat.{u}}
  (hF : Presieve.IsSheaf (U : Scheme.{u}).smallEtaleTopology (F ⋙ forget GrpCat)) (hU : (U : Set X) = Yᶜ) (hY : IsNormalCrossingsSupport p Y)
  (hloc : IsLocallyInverseImageOfConstructibleGroup p U F)

include hU hloc in
/-- XIII 2.4 1), case a), as an isomorphism of sheaves of small sets: `R¹_tame i_* F` commutes with every change of base. -/
theorem nonempty_etalePullback_tameR1Sheaf_iso_fromBase {S' X' U' : Scheme.{u}} {t : S' ⟶ S} {p' : X' ⟶ S'} {g : X' ⟶ X} {h : U' ⟶ U} {i' : U' ⟶ X'}
    [IsOpenImmersion i'] (hX : IsPullback g p' p t) (hU' : IsPullback h i' U.ι g) :
    Nonempty ((etalePullback g).obj (tameR1Sheaf hY hF (i := U.ι)) ≅
      tameR1Sheaf (hY.of_isPullback hX) (Scheme.isSheaf_etalePullbackGroup h hF) (i := i')) := by
  obtain ⟨e⟩ := nonempty_tameR1_iso hY hF (i := U.ι)
  obtain ⟨e'⟩ := nonempty_tameR1_iso (hY.of_isPullback hX) (Scheme.isSheaf_etalePullbackGroup h hF) (i := i')
  obtain ⟨Ψ, hΨ⟩ := exists_sectionMap_of_ulift e e' (isInverseImage_tameR1BaseChange_fromBase hF hU hY hloc hX hU')
  exact ⟨asIso (Scheme.IsInverseImageMap.toHom (A := tameR1Sheaf hY hF (i := U.ι))
    (A' := tameR1Sheaf (hY.of_isPullback hX) (Scheme.isSheaf_etalePullbackGroup h hF) (i := i')) hΨ.isInverseImageMap)⟩

include hU hloc in
/-- Let `m : Z ⟶ S`, let `a : W₁ ⟶ X ×_S Z` be étale, with a chart for the divisor on `W₁`, and suppose that the inverse image of `F` on `W₁` comes from a locally
constant sheaf on `Z`. Then `R¹_tame i_* F` is locally constant on the parts of the strata of `W₁`. -/
theorem isLocallyConstantFiniteSheaf_tameR1Sheaf_fromBase {Z W₁ : Scheme.{u}} {m : Z ⟶ S} (a : W₁ ⟶ pullback p m) [Etale a] {ι : Type} [Finite ι]
    {f : ι → Γ(W₁, ⊤)} (hf : IsStrictNormalCrossings (a ≫ pullback.snd p m) f) (hYf : (a ≫ pullback.fst p m) ⁻¹' Y = ⋃ j, W₁.zeroLocus {f j})
    {B : Sheaf Z.smallEtaleTopology (Type u)} (hB : IsLocallyConstantFiniteSheaf B) {N : ℕ} (hN : HasFibresLE B N)
    (hFB : ∀ {V : Scheme.{u}} (v : V ⟶ U) (i₁ : V ⟶ W₁), v ≫ U.ι = i₁ ≫ a ≫ pullback.fst p m →
      Nonempty ((etalePullback (i₁ ≫ a ≫ pullback.snd p m)).obj B ≅ (etalePullback v).obj (groupSheaf hF)))
    {I : Set ι} {e : ℕ} (he0 : 0 < e) {T : Scheme.{u}} (t : T ⟶ W₁) (he : Set.range t ⊆ W₁.basicOpen (e : Γ(W₁, ⊤))) (hTI : Set.range t ⊆ stratum f I)
    (hTe : ∀ x ∈ Set.range t, ∀ d : ℕ, d ≠ 0 → d ≤ N → x ∈ W₁.basicOpen (d : Γ(W₁, ⊤)) → d ∣ e) :
    IsLocallyConstantFiniteSheaf ((etalePullback (t ≫ a ≫ pullback.fst p m)).obj (tameR1Sheaf hY hF (i := U.ι))) := by
  let g : pullback p m ⟶ X := pullback.fst p m
  let p' : pullback p m ⟶ Z := pullback.snd p m
  have hX : IsPullback g p' p m := IsPullback.of_hasPullback p m
  -- the change of base
  let i' : pullback g U.ι ⟶ pullback p m := pullback.fst g U.ι
  let h : pullback g U.ι ⟶ U := pullback.snd g U.ι
  have hU' : IsPullback h i' U.ι g := (IsPullback.of_hasPullback g U.ι).flip
  obtain ⟨φ₁⟩ := nonempty_etalePullback_tameR1Sheaf_iso_fromBase hF hU hY hloc hX hU'
  have hF' := Scheme.isSheaf_etalePullbackGroup h hF
  -- the étale map
  let i₁ : pullback a i' ⟶ W₁ := pullback.fst a i'
  let h₁ : pullback a i' ⟶ pullback g U.ι := pullback.snd a i'
  have hX₂ : IsPullback h₁ i₁ i' a := (IsPullback.of_hasPullback a i').flip
  obtain ⟨φ₂⟩ := nonempty_etalePullback_tameR1Sheaf_iso_of_etale hX₂ hF' (hY.of_isPullback hX)
  have hF₁ := isSheaf_restrictGroup hF' h₁
  -- the group on `W₁`
  have hv : (h₁ ≫ h) ≫ U.ι = i₁ ≫ a ≫ pullback.fst p m := by
    rw [Category.assoc, hU'.w, ← Category.assoc, hX₂.w, Category.assoc]
  obtain ⟨ψ⟩ := hFB (h₁ ≫ h) i₁ hv
  obtain ⟨ψ₁⟩ := nonempty_groupSheaf_iso hF hF' (SectionMap.isInverseImage_unitGroup (m := h) hF)
  let ψ₂ : (etalePullback (i₁ ≫ a ≫ p')).obj B ≅ groupSheaf hF₁ :=
    ψ ≪≫ ((Scheme.etalePullbackComp h₁ h).app (groupSheaf hF)).symm ≪≫ (etalePullback h₁).mapIso ψ₁ ≪≫
      (Scheme.etalePullbackIsoRestrict h₁).app (groupSheaf hF')
  have hA : IsLocallyConstantFiniteSheaf (groupSheaf hF₁) := (hB.etalePullback _).of_iso ψ₂
  have hAN : HasFibresLE (groupSheaf hF₁) N := (hN.etalePullback _).of_iso ψ₂
  have hAt : IsTameOn (a ≫ p') (a ⁻¹' (g ⁻¹' Y)) i₁ (groupSheaf hF₁) :=
    isTameOn_etalePullback_of_base (p := a ≫ p') (fun Ω _ _ s ↦ hB.etalePullback s) ψ₂
  have hYf' : a ⁻¹' (g ⁻¹' Y) = ⋃ j, W₁.zeroLocus {f j} := by
    rw [← hYf]
    ext x
    change g (a x) ∈ Y ↔ (a ≫ g) x ∈ Y
    rw [Scheme.Hom.comp_apply]
  -- the range of the open immersion
  have hi : Set.range i₁ = (⨅ j, W₁.basicOpen (f j) : W₁.Opens) := by
    have hr : Set.range i₁ = (a ≫ g) ⁻¹' (U : Set X) := by
      have h₂ : IsPullback (h₁ ≫ h) i₁ U.ι (a ≫ g) := hX₂.paste_horiz hU' |> fun q ↦ q
      ext x
      constructor
      · rintro ⟨y, rfl⟩
        have h₃ : (a ≫ g) (i₁ y) = U.ι ((h₁ ≫ h) y) := by
          rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, h₂.w]
        change (a ≫ g) (i₁ y) ∈ (U : Set X)
        rw [h₃]
        exact ((h₁ ≫ h) y).2
      · intro hx
        obtain ⟨y, -, hy⟩ := Scheme.exists_preimage_of_isPullback h₂ ⟨(a ≫ g) x, hx⟩ x rfl
        exact ⟨y, hy⟩
    rw [hr, hU]
    ext x
    have h₃ : x ∈ (a ≫ g) ⁻¹' Yᶜ ↔ x ∉ ⋃ j, W₁.zeroLocus {f j} := by
      rw [← hYf]
      rfl
    rw [h₃, Set.mem_iUnion, Opens.coe_iInf, Set.mem_iInter, not_exists]
    refine forall_congr' fun j ↦ ?_
    rw [Scheme.zeroLocus_singleton]
    exact not_not
  have hlc := isLocallyConstantFiniteSheaf_tameR1Sheaf_of_stratum hf hi hF₁ hA hYf' ((hY.of_isPullback hX).comp_etale a) hAt hAN he0 t he hTI hTe
  refine hlc.of_iso ((etalePullback t).mapIso (φ₂.symm ≪≫ (etalePullback a).mapIso φ₁.symm) ≪≫ ?_)
  exact (etalePullback t).mapIso ((Scheme.etalePullbackComp a g).app _) ≪≫ (Scheme.etalePullbackComp t (a ≫ g)).app _

end BaseChange

section Partition

/-- A sheaf on an affine scheme `X` is constructible, if it is locally constant with finite values on the intersections of the strata given by finitely many
functions with the inverse images of the parts of a constructible partition of an affine scheme. -/
theorem isConstructibleSheaf_of_strata_of_partition {X V : Scheme.{u}} [IsAffine X] [IsAffine V] {κ : Type} [Finite κ] (g : κ → Γ(X, ⊤)) (q : X ⟶ V) {n : ℕ}
    {Z : Fin n → Scheme.{u}} {z : ∀ j, Z j ⟶ V} (hz : ∀ j, IsImmersion (z j)) (hzc : ∀ j, Topology.IsConstructible (Set.range (z j)))
    (hzd : Pairwise fun j k ↦ Disjoint (Set.range (z j)) (Set.range (z k))) (hzu : (⋃ j, Set.range (z j)) = Set.univ)
    {B : Sheaf X.smallEtaleTopology (Type u)} (h : ∀ (M : Set κ) (j : Fin n) (T : Scheme.{u}) (t : T ⟶ pullback q (z j)),
      (∀ x, pullback.fst q (z j) (t x) ∈ unitStratum g M) → IsLocallyConstantFiniteSheaf ((etalePullback (t ≫ pullback.fst q (z j))).obj B)) :
    IsConstructibleSheaf B := by
  obtain ⟨N, ⟨e⟩⟩ := Finite.exists_equiv_fin (Set κ × Fin n)
  choose T t ht hr using fun M ↦ exists_isImmersion_range_eq_unitStratum g M
  let P (a : Set κ × Fin n) : Scheme.{u} := pullback (pullback.fst q (z a.2)) (t a.1)
  let w (a : Set κ × Fin n) : P a ⟶ X := pullback.snd (pullback.fst q (z a.2)) (t a.1) ≫ t a.1
  have hw (a : Set κ × Fin n) : w a = pullback.fst (pullback.fst q (z a.2)) (t a.1) ≫ pullback.fst q (z a.2) := pullback.condition.symm
  have hwi (a : Set κ × Fin n) : IsImmersion (w a) := by
    have := hz a.2
    have := ht a.1
    infer_instance
  have hwr (a : Set κ × Fin n) : Set.range (w a) = unitStratum g a.1 ∩ q ⁻¹' Set.range (z a.2) := by
    have h₁ : Set.range (w a) = t a.1 '' Set.range (pullback.snd (pullback.fst q (z a.2)) (t a.1)) := by
      simp only [w, Scheme.Hom.comp_base, TopCat.coe_comp, Set.range_comp]
      rfl
    rw [h₁, Scheme.Pullback.range_snd, Scheme.Pullback.range_fst, Set.image_preimage_eq_range_inter, hr]
  refine ⟨N, fun k ↦ P (e.symm k), fun k ↦ w (e.symm k), fun k ↦ hwi _, fun k ↦ ?_, fun k l hkl ↦ ?_, ?_, fun k ↦ ?_⟩
  · rw [hwr]
    exact (isConstructible_unitStratum g _).inter (q.isConstructible_preimage (hzc _))
  · change Disjoint (Set.range (w (e.symm k))) (Set.range (w (e.symm l)))
    rw [hwr, hwr, Set.disjoint_left]
    rintro x ⟨hx₁, hx₂⟩ ⟨hy₁, hy₂⟩
    refine hkl (e.symm.injective (Prod.ext (Set.ext fun i ↦ (hx₁ i).symm.trans (hy₁ i)) ?_))
    by_contra hne
    exact Set.disjoint_left.1 (hzd hne) hx₂ hy₂
  · refine Set.eq_univ_of_forall fun x ↦ ?_
    obtain ⟨j, hj⟩ := Set.mem_iUnion.1 (hzu ▸ Set.mem_univ (q x) :)
    refine Set.mem_iUnion.2 ⟨e ⟨{k | x ∈ X.basicOpen (g k)}, j⟩, ?_⟩
    rw [hwr, Equiv.symm_apply_apply]
    exact ⟨fun k ↦ Iff.rfl, hj⟩
  · have h₁ := h (e.symm k).1 (e.symm k).2 _ (pullback.fst (pullback.fst q (z (e.symm k).2)) (t (e.symm k).1)) fun x ↦ by
      have h₂ : pullback.fst q (z (e.symm k).2) (pullback.fst (pullback.fst q (z (e.symm k).2)) (t (e.symm k).1) x) = w (e.symm k) x := by
        rw [hw, Scheme.Hom.comp_apply]
      rw [h₂]
      have h₃ : w (e.symm k) x ∈ Set.range (w (e.symm k)) := ⟨x, rfl⟩
      rw [hwr] at h₃
      exact h₃.1
    rw [← hw] at h₁
    exact h₁

end Partition

section Main

variable {X S : Scheme.{u}} {p : X ⟶ S} {Y : Set X} {U : X.Opens}

/-- **XIII 2.4 2), for sheaves of groups, case a)**: let `Y` be the support of a divisor of `X` with normal crossings relative to `S`, `U = X - Y`, and `F` a
sheaf of groups on `U` which is, locally for the étale topology on `X` and on `S`, the inverse image of a constructible sheaf of groups on `S`. Then the sheaf
`R¹_tame i_* F` is constructible. `S` is any scheme. (Constructible means: constructible locally for the étale topology of `X`, for a finite partition into
constructible parts.) -/
theorem isEtaleLocallyConstructible_tameR1Sheaf_fromBase (hU : (U : Set X) = Yᶜ) (hY : IsNormalCrossingsSupport p Y)
    {F : (U : Scheme.{u}).Etaleᵒᵖ ⥤ GrpCat.{u}} (hF : Presieve.IsSheaf (U : Scheme.{u}).smallEtaleTopology (F ⋙ forget GrpCat))
    (hloc : IsLocallyInverseImageOfConstructibleGroup p U F) : IsEtaleLocallyConstructible (tameR1Sheaf hY hF (i := U.ι)) := fun x ↦ by
  obtain ⟨W₀, S₁, e₀, he₀, t, ht, q₀, w₀, ι, hι, f₀, G, hG, Φ, hw₀, hqt, hf₀, hYW, hGc, HΦ, -⟩ := exists_chart_fromBase hY hloc x
  -- the affine charts
  obtain ⟨V, hV, hxV⟩ : ∃ V : S₁.Opens, IsAffineOpen V ∧ q₀ w₀ ∈ V := by
    obtain ⟨_, ⟨V, hV, rfl⟩, hxV, -⟩ := S₁.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ (q₀ w₀)) isOpen_univ
    exact ⟨V, hV, hxV⟩
  obtain ⟨O, hO, hxO, hOV⟩ : ∃ O : W₀.Opens, IsAffineOpen O ∧ w₀ ∈ O ∧ O ≤ q₀ ⁻¹ᵁ V := by
    obtain ⟨_, ⟨O, hO, rfl⟩, hxO, hOV⟩ := W₀.isBasis_affineOpens.exists_subset_of_mem_open (show w₀ ∈ q₀ ⁻¹ᵁ V from hxV) (q₀ ⁻¹ᵁ V).2
    exact ⟨O, hO, hxO, hOV⟩
  have hVa : IsAffine (V : Scheme.{u}) := hV
  have hOa : IsAffine (O : Scheme.{u}) := hO
  let o : (O : Scheme.{u}) ⟶ W₀ := O.ι
  let q : (O : Scheme.{u}) ⟶ V := IsOpenImmersion.lift V.ι (o ≫ q₀) (by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨y, rfl⟩
    rw [Scheme.Hom.comp_apply]
    exact hOV y.2)
  have hq : q ≫ V.ι = o ≫ q₀ := IsOpenImmersion.lift_fac _ _ _
  let r : (O : Scheme.{u}) ⟶ X := o ≫ e₀
  have hr : Etale r := inferInstance
  let v : (V : Scheme.{u}) ⟶ S := V.ι ≫ t
  have hv : Etale v := inferInstance
  have hqv : q ≫ v = r ≫ p := by
    simp only [v, r, reassoc_of% hq, hqt, Category.assoc]
  let f : ι → Γ((O : Scheme.{u}), ⊤) := pullbackFunctions o f₀
  have hf : IsStrictNormalCrossings q f := by
    refine IsStrictNormalCrossings.of_comp_etale v ?_
    rw [hqv]
    have h₁ := hf₀.comp_etale o
    rwa [← Category.assoc] at h₁
  have hYf : r ⁻¹' Y = ⋃ j, (O : Scheme.{u}).zeroLocus {f j} := by
    have h₁ : r ⁻¹' Y = o ⁻¹' (e₀ ⁻¹' Y) := by
      ext y
      change (o ≫ e₀) y ∈ Y ↔ e₀ (o y) ∈ Y
      rw [Scheme.Hom.comp_apply]
    rw [h₁, hYW, preimage_iUnion_zeroLocus]
  -- the parts of the base
  obtain ⟨n, Z, z, hz, hzc, hzd, hzu, hZl⟩ := isConstructibleSheaf_etalePullback V.ι hGc
  let B (j : Fin n) : Sheaf (Z j).smallEtaleTopology (Type u) := (etalePullback (z j)).obj ((etalePullback V.ι).obj (groupSheaf hG))
  have hZc (j : Fin n) : CompactSpace (Z j) := by
    have h₁ : IsCompact (Set.range (z j)) := isCompact_of_isConstructible (hzc j)
    have := hz j
    exact ⟨((z j).isEmbedding.isCompact_iff).2 (by rwa [Set.image_univ])⟩
  choose N₀ hN₀ using fun j ↦ exists_hasFibresLE (hZl j)
  let N : ℕ := ∑ j, N₀ j
  have hN (j : Fin n) : HasFibresLE (B j) N := (hN₀ j).mono (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j))
  -- the group on the chart
  obtain ⟨γ⟩ := nonempty_groupSheaf_iso hG (isSheaf_restrictGroup hF (pullback.fst U.ι e₀)) HΦ
  refine ⟨O, r, hr, ⟨⟨w₀, hxO⟩, hw₀⟩, ?_⟩
  refine isConstructibleSheaf_of_strata_of_partition (strataFunctions f N) q hz hzc hzd hzu fun M j T τ hτ ↦ ?_
  let m : Z j ⟶ S := z j ≫ v
  let W₁ := pullback q (z j)
  let b : W₁ ⟶ O := pullback.fst q (z j)
  let c : W₁ ⟶ Z j := pullback.snd q (z j)
  let a : W₁ ⟶ pullback p m := pullback.lift (b ≫ r) c (by
    rw [Category.assoc, ← hqv, ← Category.assoc, pullback.condition, Category.assoc])
  have ha₁ : a ≫ pullback.fst p m = b ≫ r := pullback.lift_fst _ _ _
  have ha₂ : a ≫ pullback.snd p m = c := pullback.lift_snd _ _ _
  have hae : Etale a := by
    let l : (O : Scheme.{u}) ⟶ pullback p v := pullback.lift r q hqv.symm
    have hl₁ : l ≫ pullback.fst p v = r := pullback.lift_fst _ _ _
    have hl₂ : l ≫ pullback.snd p v = q := pullback.lift_snd _ _ _
    have hle : Etale l := by
      have h₁ : Etale (l ≫ pullback.fst p v) := by rwa [hl₁]
      exact Etale.of_comp l (pullback.fst p v)
    let k : pullback p m ⟶ pullback p v := pullback.lift (pullback.fst p m) (pullback.snd p m ≫ z j) (by
      rw [pullback.condition, Category.assoc])
    have hk₁ : k ≫ pullback.fst p v = pullback.fst p m := pullback.lift_fst _ _ _
    have hk₂ : k ≫ pullback.snd p v = pullback.snd p m ≫ z j := pullback.lift_snd _ _ _
    have hksq : IsPullback k (pullback.snd p m) (pullback.snd p v) (z j) := by
      refine IsPullback.of_right ?_ hk₂ (IsPullback.of_hasPullback p v)
      rw [hk₁]
      exact IsPullback.of_hasPullback p m
    have hbl : b ≫ l = a ≫ k := by
      refine pullback.hom_ext ?_ ?_
      · rw [Category.assoc, Category.assoc, hl₁, hk₁, ha₁]
      · rw [Category.assoc, Category.assoc, hl₂, hk₂, reassoc_of% ha₂]
        exact pullback.condition
    have hbsq : IsPullback b a l k := by
      refine IsPullback.of_bot ?_ hbl hksq
      rw [ha₂, hl₂]
      exact IsPullback.of_hasPullback q (z j)
    exact MorphismProperty.of_isPullback hbsq hle
  let f₁ : ι → Γ(W₁, ⊤) := pullbackFunctions b f
  have hf₁ : IsStrictNormalCrossings (a ≫ pullback.snd p m) f₁ := by
    rw [ha₂]
    exact hf.of_isPullback (IsPullback.of_hasPullback q (z j))
  have hYf₁ : (a ≫ pullback.fst p m) ⁻¹' Y = ⋃ j, W₁.zeroLocus {f₁ j} := by
    have h₁ : (a ≫ pullback.fst p m) ⁻¹' Y = b ⁻¹' (r ⁻¹' Y) := by
      rw [ha₁]
      ext y
      change (b ≫ r) y ∈ Y ↔ r (b y) ∈ Y
      rw [Scheme.Hom.comp_apply]
    rw [h₁, hYf, preimage_iUnion_zeroLocus]
  have hlc := isLocallyConstantFiniteSheaf_tameR1Sheaf_fromBase hF hU hY hloc a hf₁ hYf₁ (hZl j) (hN j) (fun {V'} v' i₁ hvi ↦ by
    -- the group comes from `Z j`
    let d : V' ⟶ pullback U.ι e₀ := pullback.lift v' (i₁ ≫ b ≫ o) (by
      rw [hvi, ha₁]
      simp only [r, Category.assoc])
    have hd₁ : d ≫ pullback.fst U.ι e₀ = v' := pullback.lift_fst _ _ _
    have hd₂ : d ≫ pullback.snd U.ι e₀ = i₁ ≫ b ≫ o := pullback.lift_snd _ _ _
    have hcomp : i₁ ≫ a ≫ pullback.snd p m ≫ z j ≫ V.ι = d ≫ pullback.snd U.ι e₀ ≫ q₀ := by
      rw [reassoc_of% ha₂, reassoc_of% hd₂, ← hq]
      have h₁ : c ≫ z j = b ≫ q := pullback.condition.symm
      rw [reassoc_of% h₁]
    let θ : (etalePullback (i₁ ≫ a ≫ pullback.snd p m)).obj (B j) ≅ (etalePullback (d ≫ pullback.snd U.ι e₀ ≫ q₀)).obj (groupSheaf hG) :=
      (etalePullback (i₁ ≫ a ≫ pullback.snd p m)).mapIso ((Scheme.etalePullbackComp (z j) V.ι).app (groupSheaf hG)) ≪≫
        (Scheme.etalePullbackComp (i₁ ≫ a ≫ pullback.snd p m) (z j ≫ V.ι)).app (groupSheaf hG) ≪≫
        eqToIso (by rw [← hcomp]; simp only [Category.assoc])
    exact ⟨θ ≪≫ ((Scheme.etalePullbackComp d (pullback.snd U.ι e₀ ≫ q₀)).app (groupSheaf hG)).symm ≪≫ (etalePullback d).mapIso γ ≪≫
      (etalePullback d).mapIso ((Scheme.etalePullbackIsoRestrict (pullback.fst U.ι e₀)).app (groupSheaf hF)).symm ≪≫
      (Scheme.etalePullbackComp d (pullback.fst U.ι e₀)).app (groupSheaf hF) ≪≫ eqToIso (by rw [hd₁])⟩)
    (I := strataIndices M) (strataLevel_pos M) τ ?_ ?_ ?_
  · refine hlc.of_iso ?_
    have h₁ : τ ≫ a ≫ pullback.fst p m = (τ ≫ b) ≫ r := by rw [ha₁, Category.assoc]
    exact eqToIso (by rw [h₁]) ≪≫ ((Scheme.etalePullbackComp (τ ≫ b) r).app _).symm
  · rintro _ ⟨y, rfl⟩
    have h₁ : τ y ∈ b ⁻¹ᵁ (O : Scheme.{u}).basicOpen ((strataLevel M : ℕ) : Γ((O : Scheme.{u}), ⊤)) := unitStratum_subset_basicOpen_strataLevel M (hτ y)
    rw [Scheme.preimage_basicOpen_top, map_natCast] at h₁
    exact h₁
  · rintro _ ⟨y, rfl⟩ j'
    exact mem_zeroLocus_iff_of_mem_stratum b (unitStratum_subset_stratum M (hτ y)) j'
  · rintro _ ⟨y, rfl⟩ d hd hdN h
    refine dvd_strataLevel (hτ y) hd hdN ?_
    have h₁ : τ y ∈ b ⁻¹ᵁ (O : Scheme.{u}).basicOpen (d : Γ((O : Scheme.{u}), ⊤)) := by
      rw [Scheme.preimage_basicOpen_top, map_natCast]
      exact h
    exact h₁

end Main

end SGA.SGA1.ExposeXIII
