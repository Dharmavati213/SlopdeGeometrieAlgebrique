/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeXIII.HomotopySequenceOverBase
import SGA.SGA1.ExposeXIII.RigidTorsorFibre

/-!
# SGA 1, Exposé XIII, 4.3

Let `S` be connected, and `f : X ⟶ S` a `0`-acyclic morphism which is locally `1`-aspherical for a set `L` of primes, with a section.

* `isProLShortExact_of_section`: under the finiteness conditions of SGA, the sequence `1 → π₁^L(X_s) → π'₁(X) → π₁(S) → 1` is exact (XIII 4.3).
-/

universe u

open CategoryTheory Limits AlgebraicGeometry Opposite PreGaloisCategory IsLocalRing
open AlgebraicGeometry.Scheme (SectionMap locConstGroup isSheaf_locConstGroup etalePushforward etaleYoneda locConstConstantGroup)
open AlgebraicGeometry.Scheme.ConstantGroup (IsTorsorAction)

-- See the comment in `SGA.Foundations.Etale.Functoriality`.
set_option backward.isDefEq.respectTransparency false

namespace SGA.SGA1.ExposeXIII

open SGA.SGA1.ExposeV (finiteEtaleHom)

section Points

variable {T : Scheme.{u}} {C : Type u} [Group C] {E : T.Etale} {ρ : C → (E ⟶ E)} {Ω : Type u} [Field Ω] [IsSepClosed Ω]

/-- The group acts transitively on the geometric points over a point of the base. -/
lemma exists_comp_rho_eq (hρ : IsTorsorAction E ρ) (x y : Spec (.of Ω) ⟶ E.left) (h : x ≫ E.hom = y ≫ E.hom) : ∃ c, x ≫ (ρ c).left = y := by
  let U := Scheme.Etale.fibreProd E E
  let w : Spec (.of Ω) ⟶ U.left := pullback.lift x y h
  have hw₁ : w ≫ (Scheme.Etale.fibreFst E E).left = x := pullback.lift_fst _ _ _
  have hw₂ : w ≫ (Scheme.Etale.fibreSnd E E).left = y := pullback.lift_snd _ _ _
  obtain ⟨V, a, c, ⟨v, hv⟩, hc⟩ := hρ.exists_local (Scheme.Etale.fibreFst E E) (Scheme.Etale.fibreSnd E E) (w (closedPoint Ω))
  obtain ⟨w', hw', -⟩ := exists_lift_geometric a w v hv
  refine ⟨c, ?_⟩
  have h₁ : a.left ≫ (Scheme.Etale.fibreSnd E E).left = a.left ≫ (Scheme.Etale.fibreFst E E).left ≫ (ρ c).left := congrArg (fun r ↦ r.left) hc
  have h₂ : (w' ≫ a.left) ≫ (Scheme.Etale.fibreSnd E E).left = ((w' ≫ a.left) ≫ (Scheme.Etale.fibreFst E E).left) ≫ (ρ c).left := by
    rw [Category.assoc, h₁, Category.assoc, Category.assoc]
  rw [hw', hw₂, hw₁] at h₂
  exact h₂.symm

omit [IsSepClosed Ω] in
/-- The group acts freely on the geometric points. -/
lemma eq_one_of_comp_rho_eq (hρ : IsTorsorAction E ρ) (x : Spec (.of Ω) ⟶ E.left) {c : C} (h : x ≫ (ρ c).left = x) : c = 1 := by
  obtain ⟨V, a, ⟨v, hv⟩, ha⟩ := exists_comp_eq_of_agree (ρ c) (𝟙 E) x (h.trans (Category.comp_id x).symm) (closedPoint Ω)
  exact hρ.eq_one v a c (ha.trans (Category.comp_id a))

end Points

section Kernel

variable {X S : Scheme.{u}} {f : X ⟶ S} {C : Type u} [Group C] {L : Set ℕ} {S₁ : S.Etale} [IsFinite S₁.hom]
  {E : (overEtale f S₁).Etale} [IsFinite E.hom] {ρ : C → (E ⟶ E)} {Ω : Type u} [Field Ω] [IsSepClosed Ω]

/-- A finite étale scheme over `S`, as a covering of `S`. -/
noncomputable abbrev coveringBase (S₁ : S.Etale) [IsFinite S₁.hom] : FEt S := MorphismProperty.Over.mk ⊤ S₁.hom ⟨inferInstance, S₁.prop⟩

variable (E) in
/-- A covering of `X ×_S S₁`, as a covering of `X`. -/
noncomputable abbrev coveringTotal : FEt X := MorphismProperty.Over.mk ⊤ (E.hom ≫ overProj f S₁) (by
  have h₁ : finiteEtaleHom (overProj f S₁) := ((ExposeV.FEt.pullback f).obj (coveringBase S₁)).prop
  have h₂ : finiteEtaleHom E.hom := ⟨inferInstance, E.prop⟩
  exact MorphismProperty.comp_mem _ _ _ h₂ h₁)

variable (E) in
/-- The projection to `X ×_S S₁`. -/
noncomputable def coveringTotalHom : coveringTotal E ⟶ (ExposeV.FEt.pullback f).obj (coveringBase S₁) := MorphismProperty.Over.homMk E.hom rfl trivial

/-- A map of coverings of `X ×_S S₁`, as a map of coverings of `X`. -/
noncomputable def coveringTotalAct (a : E ⟶ E) : coveringTotal E ⟶ coveringTotal E := MorphismProperty.Over.homMk a.left (by
  have h₁ : a.left ≫ E.hom = E.hom := MorphismProperty.Over.w a
  change a.left ≫ E.hom ≫ overProj f S₁ = E.hom ≫ overProj f S₁
  rw [reassoc_of% h₁]) trivial

/-- Let `E` be a torsor under an `L`-group on `X ×_S S₁`, for an étale covering `S₁` of `S`. The kernel of `π₁(X) → π₁(S)` acts on the geometric
points of `E` through an `L`-group. -/
theorem primeKernel_le_stabilizer (hL : IsLGroup L C) (hρ : IsTorsorAction E ρ) (y : Spec (.of Ω) ⟶ X)
    (z₀ : (ExposeV.FEt.fiber Ω y).obj (coveringTotal E)) :
    primeKernel L (FundamentalGroup.map f y) ≤ MulAction.stabilizer (FundamentalGroup y) z₀ := by
  let F := ExposeV.FEt.fiber Ω y
  let K := (FundamentalGroup.map f y).ker
  let Z := coveringTotal E
  let act (c : C) : F.obj Z → F.obj Z := F.map (coveringTotalAct (ρ c))
  have hact (c : C) (z : F.obj Z) : ExposeV.FEt.fiberPoint Ω (act c z) = ExposeV.FEt.fiberPoint Ω z ≫ (ρ c).left :=
    ExposeV.FEt.fiberPoint_map Ω (coveringTotalAct (ρ c)) z
  have hone (z : F.obj Z) : act 1 z = z := by
    refine ExposeV.FEt.fiber_ext_point Ω ?_
    rw [hact, hρ.one]
    exact Category.comp_id _
  have hmul (c d : C) (z : F.obj Z) : act (c * d) z = act c (act d z) := by
    refine ExposeV.FEt.fiber_ext_point Ω ?_
    rw [hact, hact, hact, hρ.mul, Category.assoc]
    rfl
  have hfree {c d : C} {z : F.obj Z} (h : act c z = act d z) : c = d := by
    have h₁ : act (d⁻¹ * c) z = z := by rw [hmul, h, ← hmul, inv_mul_cancel, hone]
    have h₂ := congrArg (ExposeV.FEt.fiberPoint Ω) h₁
    rw [hact] at h₂
    exact (inv_mul_eq_one.1 (eq_one_of_comp_rho_eq hρ _ h₂)).symm
  have hσ (σ : FundamentalGroup y) (c : C) (z : F.obj Z) : σ • act c z = act c (σ • z) := mulAction_naturality F σ (coveringTotalAct (ρ c)) z
  -- the kernel fixes the points of `X ×_S S₁`
  have hK (κ : K) : ∃ c, act c z₀ = κ.1 • z₀ := by
    have h₁ : κ.1 • F.map (coveringTotalHom E) z₀ = F.map (coveringTotalHom E) z₀ :=
      smul_eq_of_mem_ker (ExposeV.FEt.pullback f) (fiberPullbackIso f y) κ.2 _
    have h₂ : F.map (coveringTotalHom E) (κ.1 • z₀) = F.map (coveringTotalHom E) z₀ := (mulAction_naturality F κ.1 (coveringTotalHom E) z₀).symm.trans h₁
    have h₃ : ExposeV.FEt.fiberPoint Ω z₀ ≫ E.hom = ExposeV.FEt.fiberPoint Ω (κ.1 • z₀) ≫ E.hom := by
      have h₄ := congrArg (ExposeV.FEt.fiberPoint Ω) h₂
      rw [ExposeV.FEt.fiberPoint_map, ExposeV.FEt.fiberPoint_map] at h₄
      exact h₄.symm
    obtain ⟨c, hc⟩ := exists_comp_rho_eq hρ _ _ h₃
    exact ⟨c, ExposeV.FEt.fiber_ext_point Ω ((hact c z₀).trans hc)⟩
  choose c hc using hK
  let φ : K →* C :=
    { toFun κ := (c κ)⁻¹
      map_one' := by
        have h₁ : c 1 = 1 := hfree (z := z₀) (by rw [hc, hone]; exact one_smul _ z₀)
        rw [h₁, inv_one]
      map_mul' κ κ' := by
        have h₁ : c (κ * κ') = c κ' * c κ := hfree (z := z₀) (by
          rw [hc, hmul, hc, ← hσ, hc, smul_smul]
          rfl)
        rw [h₁, mul_inv_rev] }
  have hφ (κ : K) : κ ∈ φ.ker ↔ κ.1 • z₀ = z₀ := by
    rw [MonoidHom.mem_ker]
    change (c κ)⁻¹ = 1 ↔ _
    rw [inv_eq_one, ← hc]
    exact ⟨fun h ↦ by rw [h, hone], fun h ↦ hfree (h.trans (hone z₀).symm)⟩
  have hopen : IsOpen (φ.ker : Set K) := by
    have h₁ : (φ.ker : Set K) = Subtype.val ⁻¹' (MulAction.stabilizer (FundamentalGroup y) z₀ : Set (FundamentalGroup y)) := by
      ext κ
      exact hφ κ
    rw [h₁]
    exact (stabilizer_isOpen (Aut F) z₀).preimage continuous_subtype_val
  have hC := hL.1
  have hLidx : IsLIndex L φ.ker := by
    refine ⟨?_, fun p hp hdvd ↦ hL.2 p hp ?_⟩
    · rw [Subgroup.index_ker]
      exact Nat.card_pos.ne'
    · rw [Subgroup.index_ker] at hdvd
      exact hdvd.trans (Subgroup.card_subgroup_dvd_card _)
  rintro _ ⟨κ, hκ, rfl⟩
  exact (hφ κ).1 (proLKernel_le (MonoidHom.normal_ker φ) hopen hLidx hκ)

end Kernel

section Galois

variable {X : Scheme.{u}} [ConnectedSpace X] {Ω : Type u} [Field Ω] [IsSepClosed Ω] {L : Set ℕ}

/-- The Galois covering given by an open normal subgroup of the fundamental group. -/
theorem exists_isGalois_stabilizer_eq (a : Spec (.of Ω) ⟶ X) (N : Subgroup (FundamentalGroup a)) (hN : N.Normal)
    (hNo : IsOpen (N : Set (FundamentalGroup a))) (hNL : IsLIndex L N) :
    ∃ (Q : FEt X) (_ : IsGalois Q), IsLGroup L (Aut Q) ∧ ∀ q : (ExposeV.FEt.fiber Ω a).obj Q, MulAction.stabilizer (FundamentalGroup a) q = N := by
  let F := ExposeV.FEt.fiber Ω a
  obtain ⟨Q, q₀, hQ, hq₀⟩ := exists_isConnected_stabilizer_eq F ⟨N, hNo⟩
  have hq₀' : MulAction.stabilizer (Aut F) q₀ = N := hq₀
  have hstab (y : F.obj Q) : MulAction.stabilizer (Aut F) y = N := by
    obtain ⟨σ, rfl⟩ := MulAction.exists_smul_eq (Aut F) q₀ y
    rw [MulAction.stabilizer_smul_eq_stabilizer_map_conj, hq₀']
    exact Subgroup.normal_iff_map_conj_eq.1 hN σ
  have hgal : IsGalois Q := by
    rw [isGalois_iff_pretransitive F Q]
    refine ⟨fun y z ↦ ?_⟩
    obtain ⟨f, hf⟩ := exists_hom_of_stabilizer_le F y z (by rw [hstab, hstab])
    have : Nonempty (F.obj Q) := ⟨q₀⟩
    have hsurj := surjective_of_nonempty_fiber_of_isConnected F f
    have : IsIso (F.map f) := (ConcreteCategory.isIso_iff_bijective _).mpr ⟨Finite.injective_iff_surjective.mpr hsurj, hsurj⟩
    have : IsIso f := isIso_of_reflects_iso f F
    exact ⟨asIso f, hf⟩
  refine ⟨Q, hgal, ⟨inferInstance, fun p hp hd ↦ hNL.2 p hp ?_⟩, hstab⟩
  have hcard : Nat.card (Aut Q) = N.index := by
    rw [Nat.card_congr (evaluationEquivOfIsGalois F Q q₀), ← MulAction.index_stabilizer_of_transitive (Aut F) q₀, hq₀']
  rwa [← hcard]

end Galois

section Injective

variable {X S : Scheme.{u}} {f : X ⟶ S} {L : Set ℕ} {Ω₀ : Type u} [Field Ω₀] [IsSepClosed Ω₀] {s : Spec (.of Ω₀) ⟶ S} {Xs : Scheme.{u}}
  [ConnectedSpace Xs] {m : Xs ⟶ X} {fs : Xs ⟶ Spec (.of Ω₀)} (w : m ≫ f = fs ≫ s) {Ω : Type u} [Field Ω] [IsSepClosed Ω]

omit [IsSepClosed Ω₀] in
/-- **XIII 4.3**, the last step: suppose that every torsor under an `L`-group on the geometric fibre `X_s` is the inverse image of a torsor on
`X ×_S S₁`, for an étale covering `S₁` of `S` and a point of `S₁` over `s`. Then `π₁^L(X_s) → π'₁(X)` is injective. -/
theorem comap_primeKernel_le_proLKernel_of_exists_covering
    (H : ∀ (C : Type u) [Group C], IsLGroup L C → ∀ Q : Torsor Xs.smallEtaleTopology (locConstGroup Xs C),
      ∃ (S₁ : S.Etale) (_ : IsFinite S₁.hom) (k : Spec (.of Ω₀) ⟶ S₁.left) (hk : k ≫ S₁.hom = s)
        (P : Torsor (overEtale f S₁).smallEtaleTopology (locConstGroup (overEtale f S₁) C)),
          IsInverseTorsor (F := locConstGroup X C) (lcMap C m) (fibreToOver w k hk) (fibreToOver_proj w k hk) P Q) (a : Spec (.of Ω) ⟶ Xs) :
    (primeKernel L (FundamentalGroup.map f (a ≫ m))).comap (FundamentalGroup.map m a) ≤ proLKernel L (FundamentalGroup a) := by
  intro x hx
  rw [mem_proLKernel]
  intro N hN hNo hNL
  obtain ⟨Q, hQ, hQL, hstab⟩ := exists_isGalois_stabilizer_eq a N hN hNo hNL
  obtain ⟨S₁, hS₁, k, hk, P, Θ, -⟩ := H (Aut Q) hQL (galoisTorsor Q)
  have hfin : Finite (Aut Q) := hQL.1
  obtain ⟨E, hE, ρ, hρ, ε, -, -⟩ := exists_isTorsorAction (locConstConstantGroup (overEtale f S₁) (Aut Q)) (isSheaf_locConstGroup _ _) P
  let n : Xs ⟶ overEtale f S₁ := fibreToOver w k hk
  have hn : n ≫ overProj f S₁ = m := fibreToOver_proj w k hk
  -- the inverse image of the torsor, and its map to `Q`
  let E' : Xs.Etale := (Scheme.Etale.pullback n).obj E
  have hE' : finiteEtaleHom E'.hom := ⟨inferInstanceAs (IsFinite (pullback.snd E.hom n)), E'.prop⟩
  let E'f : FEt Xs := MorphismProperty.Over.mk ⊤ E'.hom hE'
  let θ : E' ⟶ fEtObj Q := Θ.app (W := E) (V := E') (pullback.fst E.hom n) pullback.condition (ε E (𝟙 E))
  let θ' : E'f ⟶ Q := MorphismProperty.Over.homMk θ.left (MorphismProperty.Over.w θ) trivial
  let j : E'f ⟶ (ExposeV.FEt.pullback m).obj (coveringTotal E) := MorphismProperty.Over.homMk
    (pullback.lift (pullback.fst E.hom n) (pullback.snd E.hom n) (by
      change pullback.fst E.hom n ≫ E.hom ≫ overProj f S₁ = _
      rw [pullback.condition_assoc, hn])) (pullback.lift_snd _ _ _) trivial
  -- a point of the inverse image
  have hsurj : Surjective E.hom := hρ.surjective
  have hsurj' : Surjective (pullback.snd E.hom n) := inferInstance
  obtain ⟨p, hp⟩ := hsurj'.surj (a (closedPoint Ω))
  have hE'e : Etale E'.hom := E'.prop
  obtain ⟨t, ht, -⟩ := Scheme.exists_fac_of_etale_of_isSepClosed E'.hom a p
    (Eq.trans hp (congrArg a (Subsingleton.elim (α := ↥(Spec (.of Ω))) _ _)))
  obtain ⟨e₀, he₀⟩ := exists_fiberPoint_mk_eq hE' t ht
  let Fs := ExposeV.FEt.fiber Ω a
  let H' := ExposeV.FEt.pullback m
  let u' := fiberPullbackIso m a
  -- the point is fixed
  have h₁ : FundamentalGroup.map m a x • fiberEquiv H' u' (coveringTotal E) (Fs.map j e₀) = fiberEquiv H' u' (coveringTotal E) (Fs.map j e₀) :=
    primeKernel_le_stabilizer hQL hρ (a ≫ m) (fiberEquiv H' u' (coveringTotal E) (Fs.map j e₀)) hx
  have h₂ : x • Fs.map j e₀ = Fs.map j e₀ := by
    refine (fiberEquiv H' u' (coveringTotal E)).injective ?_
    exact (fiberEquiv_smul H' u' x (Fs.map j e₀)).trans h₁
  have h₃ : x • e₀ = e₀ := by
    refine ExposeV.FEt.fiber_ext_point Ω ?_
    have h₄ : Fs.map j (x • e₀) = Fs.map j e₀ := (mulAction_naturality Fs x j e₀).symm.trans h₂
    have h₅ := congrArg (ExposeV.FEt.fiberPoint Ω) h₄
    rw [ExposeV.FEt.fiberPoint_map, ExposeV.FEt.fiberPoint_map] at h₅
    refine pullback.hom_ext ?_ ?_
    · have h₆ := congrArg (· ≫ pullback.fst (coveringTotal E).hom m) h₅
      have h₇ : j.left ≫ pullback.fst (coveringTotal E).hom m = pullback.fst E.hom n := pullback.lift_fst _ _ _
      refine Eq.trans ?_ (h₆.trans ?_)
      · exact ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) h₇)).symm
      · exact (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) h₇)
    · exact (ExposeV.FEt.fiberPoint_comp Ω (x • e₀)).trans (ExposeV.FEt.fiberPoint_comp Ω e₀).symm
  have h₄ : x • Fs.map θ' e₀ = Fs.map θ' e₀ := (mulAction_naturality Fs x θ' e₀).trans (congrArg (Fs.map θ') h₃)
  have h₅ : x ∈ MulAction.stabilizer (FundamentalGroup a) (Fs.map θ' e₀) := h₄
  rwa [hstab] at h₅

end Injective

section Main

variable {X S : Scheme.{u}} {f : X ⟶ S} {L : Set ℕ}

/-- A constant sheaf of `L`-groups is a locally constant sheaf of ind-`L`-groups. -/
lemma isLocallyConstantIndLGroup_locConstGroup {C : Type u} [Group C] (hC : IsLGroup L C) : IsLocallyConstantIndLGroup L (locConstGroup X C) := fun x ↦
  ⟨X, 𝟙 X, inferInstance, C, inferInstance, ⟨x, rfl⟩, hC.isIndLGroup, ⟨locConstConstantGroup X C⟩⟩

/-- The sheaf of automorphisms of a torsor under an `L`-group is locally constant, if it is constructible. -/
theorem isLocallyConstantFiniteSheaf_autSheaf {C : Type u} [Group C] (hC : IsLGroup L C) (hf : f.IsLocallyZeroAcyclic)
    (hcp : IsCohomologicallyProperLEOneGroup (𝟙 S) f (isSheaf_locConstGroup X C)) {U : S.Etale} (P : R1Torsor f (locConstGroup X C) U)
    (hcons : IsEtaleLocallyConstructible ((etalePushforward (overBase f U)).obj (Torsor.homSheaf P P))) :
    Scheme.IsLocallyConstantFiniteSheaf ((etalePushforward (overBase f U)).obj (Torsor.homSheaf P P)) := by
  have hU : Etale U.hom := U.prop
  have hF := isSheaf_locConstGroup X C
  have hlc : Scheme.IsLocallyConstantSheaf (groupSheaf hF) := (isLocallyConstantIndLGroup_locConstGroup hC).isLocallyConstantSheaf hF
  have hF₁ := isSheaf_restrictGroup hF (overProj f U)
  have hlc₁ : Scheme.IsLocallyConstantSheaf (groupSheaf hF₁) :=
    (hlc.etalePullback (overProj f U)).of_iso ((Scheme.etalePullbackIsoRestrict (overProj f U)).app (groupSheaf hF))
  have hH : Scheme.IsLocallyConstantSheaf (Torsor.homSheaf P P) := isLocallyConstantSheaf_homSheaf P P (isLocallyConstantSheaf_torsor hF₁ hlc₁ P)
  have hcpe : IsCohomologicallyProperLEZero U.hom (overBase f U) (Torsor.homSheaf P P) := by
    have h₁ := (isCohomologicallyProperLEZeroGroup_iff_homSheaf hF).1 hcp.1 U.hom (overProj f U) (overBase f U) (isPullback_over f U) P P
    rwa [Category.comp_id] at h₁
  have hcpH : IsCohomologicallyProperLEZero (𝟙 U.left) (overBase f U) (Torsor.homSheaf P P) := hcpe.of_etale_base
  exact isLocallyConstantFiniteSheaf_pushforward_of_isLocallyZeroAcyclic hH hcpH
    (isLocallyAcyclicFor_of_isPullback hf (isPullback_over f U) (Scheme.Hom.isLocallyIntegral_of_weaklyEtale U.hom)) hcons

/-- **XIII 4.3**: let `S` be a connected scheme, `L` a set of primes, `f : X ⟶ S` a morphism which is `0`-acyclic and locally `1`-aspherical for `L`, and
`o` a section of `f`. Suppose that the constant sheaves of `L`-groups on `X` are cohomologically proper relative to `S` in dimension `≤ 1`. Suppose that the
direct image of the stack of torsors under a constant `L`-group `C` is `1`-constructible: the sheaf `R¹f_* C` is constructible, and for `U` étale over `S`
and a torsor `P` under `C` on `X ×_S U`, the direct image on `U` of the sheaf of automorphisms of `P` is constructible. Suppose that, for every étale
covering `S'` of `S` such that `X' = X ×_S S'` is connected, and every étale covering `E` of `X'` which is a quotient of a Galois covering whose group is an
`L`-group, `f'_* E` is constructible. Then for every geometric point `s` of `S`, with `X_s` connected, and every geometric point `a` of `X_s`, the sequence
`1 → π₁^L(X_s, a) → π'₁(X, a) → π₁(S, a) → 1` is exact (see `isProLShortExact_iff`).

Differences from SGA: as for 4.2 (`isProLExact_of_locConstGroup_of_isLocallyZeroAcyclic`). An `L`-group is finite. Constructible is asked locally for the
étale topology, which is weaker than in SGA. The base point `a` is any geometric point of `X_s`. -/
theorem isProLShortExact_of_section [ConnectedSpace S] (hf₀ : IsZeroAcyclic f) (hf : IsLocallyOneAspherical L f) {o : S ⟶ X} (ho : o ≫ f = 𝟙 S)
    (hF : ∀ (C : Type u) [Group C], IsLGroup L C → IsCohomologicallyProperLEOneGroup (𝟙 S) f (isSheaf_locConstGroup X C))
    (hR : ∀ (C : Type u) [Group C], IsLGroup L C → IsEtaleLocallyConstructible (directImageR1 f (isSheaf_locConstGroup X C)))
    (hAut : ∀ (C : Type u) [Group C], IsLGroup L C → ∀ (U : S.Etale) (P : R1Torsor f (locConstGroup X C) U),
      IsEtaleLocallyConstructible ((etalePushforward (overBase f U)).obj (Torsor.homSheaf P P)))
    (hE : ∀ (S' : FEt S) (E : FEt (pullback S'.hom f)), ConnectedSpace ↥(pullback S'.hom f) → IsLGaloisQuotient L E →
      IsEtaleLocallyConstructible ((etalePushforward (pullback.fst S'.hom f)).obj ((etaleYoneda _).obj (fEtObj E))))
    {Ω₀ : Type u} [Field Ω₀] [IsSepClosed Ω₀] (s : Spec (.of Ω₀) ⟶ S) [ConnectedSpace ↥(pullback f s)] {Ω : Type u} [Field Ω]
    [IsSepClosed Ω] (a : Spec (.of Ω) ⟶ pullback f s) :
    IsProLShortExact L (FundamentalGroup.map (pullback.fst f s) a) (FundamentalGroup.map f (a ≫ pullback.fst f s)) := by
  refine ⟨isProLExact_of_locConstGroup_of_isLocallyZeroAcyclic hf.isLocallyZeroAcyclic hf₀ hF hE s a, ?_⟩
  refine comap_primeKernel_le_proLKernel_of_exists_covering (f := f) (s := s) (fs := pullback.snd f s) pullback.condition (fun C _ hC Q ↦ ?_) a
  have hfin : Finite C := hC.1
  exact exists_covering_torsor_of_fibre (IsPullback.of_hasPullback f s) hf₀ ho (hF C hC)
    (isLocallyConstantFiniteSheaf_directImageR1 (isLocallyConstantIndLGroup_locConstGroup hC) (hF C hC) hf (hR C hC))
    (fun U A ↦ isLocallyConstantFiniteSheaf_autSheaf hC hf.isLocallyZeroAcyclic (hF C hC) A.toR1 (hAut C hC U A.toR1)) Q

end Main

end SGA.SGA1.ExposeXIII
