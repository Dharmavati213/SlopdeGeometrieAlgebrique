/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeXIII.GroupSheafModel
import SGA.SGA1.ExposeXIII.GroupSheafLocallyConstant
import SGA.SGA1.ExposeXIII.TameDirectImageAnyBase
import SGA.SGA1.ExposeXIII.TameR1Finite
import SGA.SGA1.ExposeXIII.ProperSmoothAnyBase

/-!
# XIII 2.9 from a noetherian model

Tools for XIII 2.9 over a base which is not noetherian.

* `isLocallyConstantFiniteSheaf_directImageR1_of_tameModel`: let `f₀ : X₀ ⟶ S₀` be proper and smooth over a locally noetherian `S₀`, `U₀`
  the complement of a divisor with normal crossings, and `G` a locally constant sheaf of finite `L`-groups on `U₀`. Let `F` be the inverse
  image of `G` on `U₁ = U₀ ×_{S₀} S₁`. If every maximal point of `S₀` comes from `S₁` and `F` is tame relative to `S₁`, then `R¹f₁_* F` is
  locally constant with finite values.
* `isLocallyConstantLGroup_of_sectionMap`: the `L`-condition for a model `G` of `F`. If `F` is the inverse image of `G` along `m : T' ⟶ T`,
  every maximal point of `T` comes from `T'`, the sheaf of sets of `G` is locally constant with finite values, and the local values of `F`
  have orders dividing `N`, then the local values of `G` have their prime factors among those of `N`.
-/

universe u

open CategoryTheory Limits Opposite AlgebraicGeometry
open AlgebraicGeometry.Scheme (ConstantGroup SectionMap etalePullback IsLocallyConstantFiniteSheaf)

-- See the comment in `SGA.Foundations.Etale.Functoriality`.
set_option backward.isDefEq.respectTransparency false

namespace SGA.SGA1.ExposeXIII

section Primes

/-- If `N ≠ 0` and every prime factor of `N` is invertible on `Spec A`, then `N` is a unit of `A`. -/
lemma isUnit_natCast_of_forall_prime_dvd {A : Type u} [CommRing A] {N : ℕ} (hN : N ≠ 0)
    (h : ∀ p : ℕ, p.Prime → p ∣ N → p ∈ primesInvertibleOn (Spec (.of A))) : IsUnit (N : A) := by
  by_contra hcon
  obtain ⟨m, hm, hmem⟩ := exists_max_ideal_of_mem_nonunits hcon
  let x : Spec (.of A) := ⟨m, hm.isPrime⟩
  obtain ⟨φ, hφ⟩ := exists_toResidueField x
  have h₁ : ((N : ℕ) : (Spec (.of A)).residueField x) = 0 := by
    rw [← map_natCast φ]
    exact hφ _ hmem
  have hdvd : ringChar ((Spec (.of A)).residueField x) ∣ N := (ringChar.spec _ _).1 h₁
  rcases CharP.char_is_prime_or_zero ((Spec (.of A)).residueField x) (ringChar ((Spec (.of A)).residueField x)) with hp | h0
  · exact (h _ hp hdvd).2 x rfl
  · rw [h0, zero_dvd_iff] at hdvd
    exact hN hdvd

/-- If `N` is a unit of `A`, its prime factors are invertible on `Spec A`. -/
lemma mem_primesInvertibleOn_of_dvd {A : Type u} [CommRing A] {N : ℕ} (hN : IsUnit (N : A)) {p : ℕ} (hp : p.Prime) (hpN : p ∣ N) :
    p ∈ primesInvertibleOn (Spec (.of A)) := by
  refine ⟨hp, fun x hx ↦ ?_⟩
  obtain ⟨φ, -⟩ := exists_toResidueField x
  have h₁ := hN.map φ
  rw [map_natCast] at h₁
  exact h₁.ne_zero ((ringChar.spec _ _).2 (hx ▸ hpN))

end Primes

section Orders

variable {T' : Scheme.{u}} {F : T'.Etaleᵒᵖ ⥤ GrpCat.{u}}

/-- A locally constant sheaf of finite `L`-groups on a quasi-compact scheme: the orders of finitely many local values suffice, so they
all divide one number `N`, whose prime factors lie in `L`. -/
lemma exists_dvd_of_isLocallyConstantLGroup [CompactSpace T'] {L : Set ℕ} (hL : IsLocallyConstantLGroup L F) :
    ∃ N : ℕ, N ≠ 0 ∧ (∀ p : ℕ, p.Prime → p ∣ N → p ∈ L) ∧ ∀ x : T', ∃ (V : Scheme.{u}) (e : V ⟶ T') (_ : Etale e) (C : Type u)
      (_ : Group C), x ∈ Set.range e ∧ Finite C ∧ Nat.card C ∣ N ∧ Nonempty (ConstantGroup (restrictGroup F e) C) := by
  classical
  choose V e he C hCg hx hLC hγ using hL
  have hopen (x : T') : IsOpen (Set.range (e x)) :=
    (isOpenMap_of_generalizingMap (e x) (Flat.generalizingMap (e x))).isOpen_range
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover (fun x ↦ Set.range (e x)) hopen
    (fun y _ ↦ Set.mem_iUnion.2 ⟨y, hx y⟩)
  have hfin (x : T') : Finite (C x) := (hLC x).1
  refine ⟨∏ x ∈ s, Nat.card (C x), Finset.prod_ne_zero_iff.2 fun x _ ↦ Nat.card_pos.ne', fun p hp hpN ↦ ?_, fun x ↦ ?_⟩
  · obtain ⟨y, -, hy⟩ := (Prime.dvd_finset_prod_iff hp.prime _).1 hpN
    exact (hLC y).2 p hp hy
  · obtain ⟨y, hy, hxy⟩ := Set.mem_iUnion₂.1 (hs (Set.mem_univ x))
    exact ⟨V y, e y, he y, C y, hCg y, hxy, hfin y, Finset.dvd_prod_of_mem _ hy, hγ y⟩

/-- Let `g` be a section of `F` over a nonempty `P`, with `g ^ p = 1` for a prime `p`, which is nowhere locally `1`. If the local values of
`F` have orders dividing `N`, then `p` divides `N`. -/
lemma dvd_of_pow_eq_one {N : ℕ} (hL : ∀ x : T', ∃ (V : Scheme.{u}) (e : V ⟶ T') (_ : Etale e) (C : Type u) (_ : Group C),
      x ∈ Set.range e ∧ Finite C ∧ Nat.card C ∣ N ∧ Nonempty (ConstantGroup (restrictGroup F e) C))
    {P : T'.Etale} (z : P.left) {p : ℕ} (hp : p.Prime) (g : F.obj (op P)) (hg : g ^ p = 1)
    (hne : ∀ (P' : T'.Etale) (b : P' ⟶ P), Nonempty P'.left → F.map b.op g ≠ 1) : p ∣ N := by
  haveI := Fact.mk hp
  obtain ⟨V, e, he, C, hCg, ⟨v, hv⟩, hC, hCN, ⟨γ⟩⟩ := hL (P.hom z)
  let V' : T'.Etale := Scheme.Etale.mk e
  let τ (Y : T'.Etale) : Y ⟶ Scheme.Etale.top T' := (Scheme.Etale.isTerminalTop T').from Y
  have hτ (Y : T'.Etale) : (τ Y).left = Y.hom := (Category.comp_id _).symm.trans (MorphismProperty.Over.w (τ Y))
  obtain ⟨Q, a, b, q, -, -, hb⟩ := Scheme.Etale.exists_fibreProd_of_left_eq (τ P) (τ V') z v (by
    rw [hτ, hτ]
    exact hv.symm)
  -- `Q` as an étale `V`-scheme
  let Q' : V.Etale := Scheme.Etale.mk b.left
  let j : (Scheme.Etale.map e).obj Q' ⟶ Q := MorphismProperty.Over.homMk (𝟙 Q.left) (by
    refine (Category.id_comp _).trans ((MorphismProperty.Over.w b).symm)) trivial
  obtain ⟨K, c, c₀, ⟨k, hk⟩, hc⟩ := γ.exists_local Q' (F.map j.op (F.map a.op g)) q
  let r : (Scheme.Etale.map e).obj K ⟶ P := (Scheme.Etale.map e).map c ≫ j ≫ a
  have hr : F.map r.op g = γ.γ K c₀ := by
    change F.map ((Scheme.Etale.map e).map c ≫ j ≫ a).op g = _
    rw [op_comp, op_comp, Functor.map_comp_apply, Functor.map_comp_apply]
    exact hc
  have hinj := γ.γ_injective K k
  have hc₀ : c₀ ^ p = 1 := by
    apply hinj
    rw [map_pow, ← hr, ← map_pow, hg, map_one, map_one]
  have hc₁ : c₀ ≠ 1 := by
    rintro rfl
    exact hne _ r ⟨k⟩ (hr.trans (map_one _))
  rw [← orderOf_eq_prime hc₀ hc₁]
  exact (orderOf_dvd_natCard c₀).trans hCN

end Orders

section Stage

variable {T T' : Scheme.{u}} {m : T' ⟶ T} (hm : ∀ t : T, IsMaximalPointOf Set.univ t → t ∈ Set.range m)
  {G : T.Etaleᵒᵖ ⥤ GrpCat.{u}} (hG : Presieve.IsSheaf T.smallEtaleTopology (G ⋙ forget GrpCat))
  {F : T'.Etaleᵒᵖ ⥤ GrpCat.{u}} {Φ : SectionMap m (G ⋙ forget GrpCat) (F ⋙ forget GrpCat)}

include hm hG in
/-- The `L`-condition for a model: let `F` be the inverse image of `G` along `m : T' ⟶ T`, where every maximal point of `T` comes from `T'`.
Suppose that the sheaf of sets of `G` is locally constant with finite values, and that the local values of `F` have orders dividing `N`.
If the prime factors of `N` lie in `L`, then `G` is a locally constant sheaf of finite `L`-groups. -/
theorem isLocallyConstantLGroup_of_sectionMap (hfin : IsLocallyConstantFiniteSheaf (groupSheaf hG)) (HΦ : Φ.IsInverseImage)
    (hΦ : Φ.IsGroupMap) {N : ℕ} (hL : ∀ x : T', ∃ (V : Scheme.{u}) (e : V ⟶ T') (_ : Etale e) (C : Type u) (_ : Group C),
      x ∈ Set.range e ∧ Finite C ∧ Nat.card C ∣ N ∧ Nonempty (ConstantGroup (restrictGroup F e) C))
    {L : Set ℕ} (hNL : ∀ p : ℕ, p.Prime → p ∣ N → p ∈ L) : IsLocallyConstantLGroup L G := by
  intro y
  obtain ⟨V, e, he, C, hCg, hy, hC, ⟨γ⟩⟩ := exists_constantGroup_of_isLocallyConstantFiniteSheaf hG hfin y
  refine ⟨V, e, he, C, hCg, hy, ⟨hC, fun p hp hpC ↦ hNL p hp ?_⟩, ⟨γ⟩⟩
  haveI := Fact.mk hp
  obtain ⟨c, hc⟩ := exists_prime_orderOf_dvd_card' p hpC
  -- a point of `T'` above `V`
  have hopen : IsOpen (Set.range e) := (isOpenMap_of_generalizingMap e (Flat.generalizingMap e)).isOpen_range
  have hdense : Dense (genericPoints T) := dense_iff_closure_eq.2 genericPoints.closure
  obtain ⟨g₀, ⟨v₀, hv₀⟩, hg₀⟩ := hdense.inter_open_nonempty _ hopen ⟨y, hy⟩
  obtain ⟨t', ht'⟩ := hm g₀ (isMaximalPointOf_of_mem_genericPoints hg₀)
  obtain ⟨z, -, -⟩ := Scheme.Pullback.exists_preimage_pullback (f := m) (g := e) t' v₀ (ht'.trans hv₀.symm)
  -- the section of `F` given by `c`
  let W : T.Etale := (Scheme.Etale.map e).obj (Scheme.Etale.top V)
  let x : G.obj (op W) := γ.γ (Scheme.Etale.top V) c
  let P : T'.Etale := Scheme.Etale.mk (pullback.fst m e)
  let k : P.left ⟶ W.left := pullback.snd m e
  have hk : k ≫ W.hom = P.hom ≫ m := by
    change pullback.snd m e ≫ 𝟙 V ≫ e = pullback.fst m e ≫ m
    rw [Category.id_comp, pullback.condition]
  let φ : G.obj (op W) →* F.obj (op P) := MonoidHom.mk' (Φ.gapp _ hk) (hΦ _ hk)
  have hx : x ^ p = 1 := by
    change γ.γ _ c ^ p = 1
    rw [← map_pow, ← hc, pow_orderOf_eq_one, map_one]
  refine dvd_of_pow_eq_one hL z hp (φ x) (by rw [← map_pow, hx, map_one]) fun P' b hP' h1 ↦ ?_
  -- if `c` were `1` somewhere, it would be `1`
  obtain ⟨w'⟩ := hP'
  have h₁ : Φ.app (b.left ≫ k) (by rw [Category.assoc, hk, ← Category.assoc, MorphismProperty.Over.w b]) x =
      Φ.app (b.left ≫ k) (by rw [Category.assoc, hk, ← Category.assoc, MorphismProperty.Over.w b]) 1 := by
    rw [← Φ.map_app _ hk b _ _ rfl, ← Φ.map_app _ hk b _ _ rfl]
    change F.map b.op (φ x) = F.map b.op (φ 1)
    rw [h1, map_one, map_one]
  obtain ⟨W', a, w, -, ha⟩ := HΦ.eq_local W x 1 P' _ _ h₁ w'
  let W'' : V.Etale := Scheme.Etale.mk a.left
  let j : (Scheme.Etale.map e).obj W'' ⟶ W' := MorphismProperty.Over.homMk (𝟙 W'.left) (by
    refine (Category.id_comp _).trans ((MorphismProperty.Over.w a).symm.trans ?_)
    exact congrArg (a.left ≫ ·) (Category.id_comp e)) trivial
  let τ : W'' ⟶ Scheme.Etale.top V := (Scheme.Etale.isTerminalTop V).from W''
  have hτ : (Scheme.Etale.map e).map τ = j ≫ a := MorphismProperty.Over.Hom.ext (by
    have h₃ : τ.left = a.left := (Category.comp_id _).symm.trans (MorphismProperty.Over.w τ)
    exact h₃.trans (Category.id_comp a.left).symm)
  have hc1 : c = 1 := by
    refine γ.eq_one W'' w c ?_
    rw [← γ.map_γ τ c]
    change G.map ((Scheme.Etale.map e).map τ).op x = 1
    rw [hτ, op_comp, Functor.map_comp_apply]
    change G.map j.op (G.map a.op x) = 1
    have h₂ : G.map a.op (1 : G.obj (op W)) = 1 := map_one _
    have h₃ : G.map a.op x = 1 := ha.trans h₂
    rw [h₃, map_one]
  rw [hc1, orderOf_one] at hc
  exact hp.one_lt.ne hc

end Stage

section Model

variable {S₀ S₁ X₀ X₁ : Scheme.{u}} {f₀ : X₀ ⟶ S₀} [IsProper f₀] [Smooth f₀] [IsLocallyNoetherian S₀] {U₀ : X₀.Opens}
  (hY₀ : IsNormalCrossingsSupport f₀ (U₀ : Set X₀)ᶜ) {t : S₁ ⟶ S₀} {g : X₁ ⟶ X₀} {f₁ : X₁ ⟶ S₁} (sq : IsPullback g f₁ f₀ t)

include hY₀ sq in
/-- **2.9 from a noetherian model.** Let `S₀` be locally noetherian, `f₀ : X₀ ⟶ S₀` proper and smooth, `U₀` the complement of a divisor with
normal crossings, `X₁ = X₀ ×_{S₀} S₁` and `U₁` the inverse image of `U₀`. Suppose that every maximal point of `S₀` comes from `S₁`. Let `G` be
a locally constant sheaf of finite groups on `U₀`, whose orders are invertible on `S₀`, and `F` its inverse image on `U₁` (given by a map of
sections). If `F` is tame relative to `S₁`, then `R¹f₁_* F` is locally constant with finite values. -/
theorem isLocallyConstantFiniteSheaf_directImageR1_of_tameModel (ht : ∀ s : S₀, IsMaximalPointOf Set.univ s → s ∈ Set.range t)
    {U₁ : X₁.Opens} (hU₁ : g ⁻¹ᵁ U₀ = U₁) {G : (U₀ : Scheme.{u}).Etaleᵒᵖ ⥤ GrpCat.{u}}
    (hG : Presieve.IsSheaf (U₀ : Scheme.{u}).smallEtaleTopology (G ⋙ forget GrpCat)) (hfinG : IsLocallyConstantConstructible (groupSheaf hG))
    (hLG : IsLocallyConstantLGroup (primesInvertibleOn S₀) G) {c : (U₁ : Scheme.{u}) ⟶ U₀} (hc : c ≫ U₀.ι = U₁.ι ≫ g)
    {F : (U₁ : Scheme.{u}).Etaleᵒᵖ ⥤ GrpCat.{u}} (hF : Presieve.IsSheaf (U₁ : Scheme.{u}).smallEtaleTopology (F ⋙ forget GrpCat))
    {Φ : SectionMap c (G ⋙ forget GrpCat) (F ⋙ forget GrpCat)} (HΦ : Φ.IsInverseImage) (hΦ : Φ.IsGroupMap)
    (htame : IsTamelyRamifiedSheaf f₁ (U₁ : Set X₁)ᶜ U₁ (groupSheaf hF)) :
    IsLocallyConstantFiniteSheaf (directImageR1 (U₁.ι ≫ f₁) hF) := by
  subst hU₁
  have hcg : c = g ∣_ U₀ := by
    rw [← cancel_mono U₀.ι, hc, morphismRestrict_ι]
  subst hcg
  have hXn : IsLocallyNoetherian X₀ := LocallyOfFiniteType.isLocallyNoetherian f₀
  have hq : QuasiCompact U₀.ι := quasiCompact_ι_of_isNormalCrossingsSupport hY₀
  -- `G` is tame
  let eF : groupSheaf hF ≅ (etalePullback (g ∣_ U₀)).obj (groupSheaf hG) :=
    (asIso (Scheme.IsInverseImageMap.toHom (A := groupSheaf hG) (A' := groupSheaf hF) HΦ.isInverseImageMap)).symm
  have hA : IsTamelyRamifiedSheaf f₁ (g ⁻¹' (U₀ : Set X₀)ᶜ) (g ⁻¹ᵁ U₀) ((etalePullback (g ∣_ U₀)).obj (groupSheaf hG)) :=
    (htame.of_iso eF).congr rfl rfl
  have hGt : IsTamelyRamifiedSheaf f₀ (U₀ : Set X₀)ᶜ U₀ (groupSheaf hG) :=
    isTamelyRamifiedSheaf_of_isTameAboveMaximalPoints hY₀ (compl_compl _).symm hfinG (isTameAboveMaximalPoints_of_isPullback sq hY₀ ht hA)
  -- 2.9 over the noetherian base, and the change of base
  obtain ⟨h₀, hcp⟩ := isLocallyConstantFiniteSheaf_directImageR1_of_isLGroup f₀ hY₀ hG hfinG hLG hGt
  have he : IsPullback (g ∣_ U₀) ((g ⁻¹ᵁ U₀).ι ≫ f₁) (U₀.ι ≫ f₀) t := (isPullback_morphismRestrict g U₀).paste_vert sq
  obtain ⟨i⟩ := nonempty_etalePullback_directImageR1_iso he hG hF HΦ hΦ hcp
  exact (h₀.etalePullback t).of_iso i

end Model

end SGA.SGA1.ExposeXIII
