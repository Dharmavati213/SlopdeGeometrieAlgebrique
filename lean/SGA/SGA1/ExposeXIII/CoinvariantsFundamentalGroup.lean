/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeXIII.CoinvariantsKernel
import SGA.SGA1.ExposeXIII.CoveringExtensionPurity
import SGA.SGA1.ExposeXIII.FundamentalGroupFibres
import SGA.SGA1.ExposeXIII.HomotopySequenceChangeOfBase
import SGA.SGA1.ExposeXIII.HomotopySequenceNoetherian
import SGA.SGA1.ExposeXIII.RigidPrincipalCoverings

/-!
# SGA 1, Exposé XIII, 4.7.4 and 4.8

Let `f : X ⟶ S` be a morphism with a section `g`, and `U` an open part of `S`, with the conditions a)–e) of XIII 4.7.

* `surjective_map_of_bijective_constantRestrict`: the map `π₁(X_U) → π₁(X)` is surjective.
* `exists_coinvariants_semidirectProduct`: XIII 4.7.4. The group `π'₁(X)` is the semidirect product of `π₁(S)` and of the coinvariants of `π₁^L(X_s)` under the kernel `K` of
  `π₁(U) → π₁(S)`.
* `nonempty_proLQuotient_equiv_coinvariants`: XIII 4.8. If `π₁(S) = 1`, then `π₁^L(X)` is the group of coinvariants of `π₁^L(X_s)`.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry Opposite PreGaloisCategory IsLocalRing

-- See the comment in `SGA.Foundations.Etale.Functoriality`.
set_option backward.isDefEq.respectTransparency false

namespace SGA.SGA1.ExposeXIII

section Surjective

variable {X V : Scheme.{u}} {j : V ⟶ X}

/-- If the locally constant functions on the part over `V` extend uniquely, the part over `V` of a connected scheme étale over `X` is connected. -/
theorem connectedSpace_of_bijective_constantRestrict {C : Type u} [Nontrivial C] {W : X.Etale} [ConnectedSpace W.left]
    (h : Function.Bijective (constantRestrict j C W)) : ConnectedSpace ((Scheme.Etale.pullback j).obj W).left := by
  classical
  obtain ⟨w⟩ : Nonempty W.left := inferInstance
  have hne : Nonempty ((Scheme.Etale.pullback j).obj W).left := nonempty_of_injective_constantRestrict h.1 w
  obtain ⟨c, c', hcc⟩ := exists_pair_ne C
  have hpre : PreconnectedSpace ((Scheme.Etale.pullback j).obj W).left := by
    rw [preconnectedSpace_iff_clopen]
    intro T hT
    obtain ⟨d, hd⟩ := h.2 ((LocallyConstant.ofIsClopen hT).map ![c, c'])
    have hdc (y y' : W.left) : d y = d y' := d.isLocallyConstant.apply_eq_of_preconnectedSpace y y'
    have hval (z : ((Scheme.Etale.pullback j).obj W).left) : d w = ((LocallyConstant.ofIsClopen hT).map ![c, c']) z := by
      rw [← hd, constantRestrict_apply]
      exact hdc _ _
    by_cases hw : d w = c
    · right
      refine Set.eq_univ_of_forall fun z ↦ ?_
      by_contra hz
      have h₁ : ((LocallyConstant.ofIsClopen hT).map ![c, c']) z = c' := by
        change (![c, c']) (if z ∈ T then 0 else 1) = c'
        simp [hz]
      exact hcc (hw.symm.trans ((hval z).trans h₁))
    · left
      refine Set.eq_empty_of_forall_notMem fun z hz ↦ hw ?_
      have h₁ : ((LocallyConstant.ofIsClopen hT).map ![c, c']) z = c := by
        change (![c, c']) (if z ∈ T then 0 else 1) = c
        simp [hz]
      exact (hval z).trans h₁
  exact { toPreconnectedSpace := hpre, toNonempty := hne }

/-- **XIII 4.7**: if the locally constant functions on the parts over `V` extend uniquely, then `π₁(V) → π₁(X)` is surjective. -/
theorem surjective_map_of_bijective_constantRestrict [ConnectedSpace X] [ConnectedSpace V] {C : Type u} [Nontrivial C]
    (h : ∀ W : X.Etale, Function.Bijective (constantRestrict j C W)) {Ω : Type u} [Field Ω] [IsSepClosed Ω] (x : Spec (.of Ω) ⟶ V) :
    Function.Surjective (FundamentalGroup.map j x) := by
  refine ExposeV.autMap_surjective _ _ fun E hE ↦ ?_
  have : ConnectedSpace (fEtObj E).left := ExposeV.FEt.connectedSpace_of_isConnected E
  rw [ExposeV.FEt.isConnected_iff_connectedSpace]
  exact connectedSpace_of_bijective_constantRestrict (h (fEtObj E))

end Surjective

section Main

variable {X S U XU : Scheme.{u}} {f : X ⟶ S} {i : U ⟶ S} {j : XU ⟶ X} {fU : XU ⟶ U} (hsq : IsPullback fU j i f) {g : S ⟶ X} (hg : g ≫ f = 𝟙 S)
  {gU : U ⟶ XU} (hgU : gU ≫ fU = 𝟙 U) (hgj : gU ≫ j = i ≫ g) {L : Set ℕ} {Ω : Type u} [Field Ω] [IsSepClosed Ω]

omit [IsSepClosed Ω] in
/-- An element acts trivially on the fibre of an inverse image if and only if its image acts trivially on the fibre. -/
lemma smul_pullback_eq_iff {Y T : Scheme.{u}} (m : T ⟶ Y) (t : Spec (.of Ω) ⟶ T) (E : FEt Y) (σ : FundamentalGroup t) :
    (∀ z : (ExposeV.FEt.fiber Ω t).obj ((ExposeV.FEt.pullback m).obj E), σ • z = z) ↔
      ∀ z : (ExposeV.FEt.fiber Ω (t ≫ m)).obj E, FundamentalGroup.map m t σ • z = z := by
  rw [FundamentalGroup.map_eq_autHom]
  let φ := fiberEquiv (ExposeV.FEt.pullback m) (fiberPullbackIso m t) E
  constructor
  · intro h z
    obtain ⟨y, rfl⟩ := φ.surjective z
    exact (fiberEquiv_smul (ExposeV.FEt.pullback m) (fiberPullbackIso m t) σ y).symm.trans (congrArg φ (h y))
  · intro h y
    exact φ.injective ((fiberEquiv_smul (ExposeV.FEt.pullback m) (fiberPullbackIso m t) σ y).trans (h (φ y)))

omit [IsSepClosed Ω] in
/-- A path changes the action on the fibres by conjugation. -/
lemma smul_conjAut_eq_iff {Y : Scheme.{u}} {Ω' : Type u} [Field Ω'] {t : Spec (.of Ω) ⟶ Y} {t' : Spec (.of Ω') ⟶ Y}
    (γ : ExposeV.FEt.fiber Ω t ≅ ExposeV.FEt.fiber Ω' t') (E : FEt Y) (σ : FundamentalGroup t) :
    (∀ z : (ExposeV.FEt.fiber Ω t).obj E, σ.hom.app E z = z) ↔ ∀ z : (ExposeV.FEt.fiber Ω' t').obj E, (γ.conjAut σ).hom.app E z = z := by
  have h₁ (z : (ExposeV.FEt.fiber Ω t).obj E) : γ.inv.app E (γ.hom.app E z) = z := by
    rw [← ConcreteCategory.comp_apply, ← NatTrans.comp_app, Iso.hom_inv_id]
    rfl
  have h₂ (z : (ExposeV.FEt.fiber Ω' t').obj E) : γ.hom.app E (γ.inv.app E z) = z := by
    rw [← ConcreteCategory.comp_apply, ← NatTrans.comp_app, Iso.inv_hom_id]
    rfl
  have h₃ (z : (ExposeV.FEt.fiber Ω' t').obj E) : (γ.conjAut σ).hom.app E z = γ.hom.app E (σ.hom.app E (γ.inv.app E z)) := rfl
  constructor
  · intro h z
    rw [h₃, h, h₂]
  · intro h z
    have h₄ := h (γ.hom.app E z)
    rw [h₃, h₁] at h₄
    rw [← h₁ (σ.hom.app E z), h₄, h₁]

include hsq hg hgU hgj in
/-- The key step of XIII 4.7.4, for the fundamental groups: an open normal subgroup of `π₁(X_U)` which contains the kernel of `π₁(X_U) → π'₁(X_U)` and the image by the section of
the kernel of `π₁(U) → π₁(S)` contains the kernel of `π₁(X_U) → π₁(X)`. -/
theorem ker_map_le_of_section [ConnectedSpace S] [ConnectedSpace X] [ConnectedSpace U] [ConnectedSpace XU] [IsOpenImmersion i] [QuasiCompact i] [Flat f]
    (hf : f.IsLocallyZeroAcyclic) (hc : ExtendsConstantSections i) (hd : ∀ t ∉ Set.range i, IsLocallyOneAsphericalAt L f (g t))
    (he₁ : ∀ x : X, f x ∉ Set.range i → (∀ y, f y = f x → y ⤳ x → y = x) → x ⤳ g (f x))
    (he₂ : ∀ x : X, f x ∉ Set.range i → x ≠ g (f x) → ¬ (∀ y, f y = f x → y ⤳ x → y = x) → IsPureAt x)
    (x : Spec (.of Ω) ⟶ XU) (hx : (x ≫ fU) ≫ gU = x) {w : FundamentalGroup (x ≫ fU) →* FundamentalGroup x}
    (hw : (FundamentalGroup.map fU x).comp w = MonoidHom.id _) (hwr : w.range = ((nameChange hx).toMonoidHom.comp (FundamentalGroup.map gU (x ≫ fU))).range)
    (H : Subgroup (FundamentalGroup x)) (hHn : H.Normal) (hHo : IsOpen (H : Set (FundamentalGroup x))) (hHp : primeKernel L (FundamentalGroup.map fU x) ≤ H)
    (hHw : ∀ c ∈ (baseMap hsq.w.symm x).ker, w c ∈ H) : (FundamentalGroup.map j x).ker ≤ H := by
  have hHi : IsLIndex Set.univ H := by
    have : Finite (FundamentalGroup x ⧸ H) := Subgroup.quotient_finite_of_isOpen H hHo
    exact ⟨Subgroup.index_ne_zero_of_finite, fun _ _ _ ↦ Set.mem_univ _⟩
  obtain ⟨Q, hQ, -, hstab⟩ := exists_isGalois_stabilizer_eq x H hHn hHo hHi
  have hact (σ : FundamentalGroup x) (hσ : σ ∈ H) (z : (ExposeV.FEt.fiber Ω x).obj Q) : σ • z = z := by
    rw [← hstab z] at hσ
    exact hσ
  -- the kernel of `π₁(U) → π₁(S)` acts trivially on the fibre of the inverse image by the section
  have hcomm (σ : FundamentalGroup x) : FundamentalGroup.map f (x ≫ j) (FundamentalGroup.map j x σ) = baseMap hsq.w.symm x (FundamentalGroup.map fU x σ) :=
    FundamentalGroup.map_comp_map_of_square hsq.w.symm x σ
  have hker (κ : FundamentalGroup (x ≫ fU)) (hκ : κ ∈ (FundamentalGroup.map i (x ≫ fU)).ker) (z : (ExposeV.FEt.fiber Ω (x ≫ fU)).obj ((ExposeV.FEt.pullback gU).obj Q)) :
      κ • z = z := by
    revert z
    rw [smul_pullback_eq_iff]
    let d := nameChange hx (FundamentalGroup.map gU (x ≫ fU) κ)
    have hdr : d ∈ w.range := by
      rw [hwr]
      exact ⟨κ, rfl⟩
    obtain ⟨κ', hκ'⟩ := hdr
    have h₁ : FundamentalGroup.map fU x d = κ' := by
      rw [← hκ']
      exact DFunLike.congr_fun hw κ'
    have h₂ : FundamentalGroup.map j x d = 1 := by
      change FundamentalGroup.map j x (nameChange hx _) = 1
      rw [map_nameChange, FundamentalGroup.map_comp_map_of_square hgj, (MonoidHom.mem_ker).1 hκ, map_one, map_one, map_one]
    have h₃ : κ' ∈ (baseMap hsq.w.symm x).ker := by rw [MonoidHom.mem_ker, ← h₁, ← hcomm, h₂, map_one]
    have h₄ : d ∈ H := hκ' ▸ hHw κ' h₃
    exact (smul_conjAut_eq_iff (ExposeV.FEt.fiberCongr Ω hx) Q (FundamentalGroup.map gU (x ≫ fU) κ)).2 fun z ↦ hact d h₄ z
  -- the extension of the inverse image by the section
  have hi : Function.Surjective (FundamentalGroup.map i (x ≫ fU)) :=
    surjective_map_of_bijective_constantRestrict (C := Multiplicative (ULift.{u} (ZMod 2))) (fun W ↦ hc _ W) (x ≫ fU)
  obtain ⟨Z, hZ, e⟩ : ∃ (Z : FEt S) (_ : Nonempty Z.left), Nonempty ((ExposeV.FEt.pullback i).obj Z ⟶ (ExposeV.FEt.pullback gU).obj Q) := by
    have hconn : ConnectedSpace Q.left := ExposeV.FEt.connectedSpace_of_isConnected Q
    let FU := ExposeV.FEt.fiber Ω (x ≫ fU)
    let FS := ExposeV.FEt.fiber Ω ((x ≫ fU) ≫ i)
    obtain ⟨y⟩ : Nonempty (FU.obj ((ExposeV.FEt.pullback gU).obj Q)) := by
      obtain ⟨z⟩ := nonempty_fiber_of_isConnected (ExposeV.FEt.fiber Ω x) Q
      exact ⟨(fiberEquiv (ExposeV.FEt.pullback gU) (fiberPullbackIso gU (x ≫ fU)) Q).symm ((ExposeV.FEt.fiberCongr Ω hx).inv.app Q z)⟩
    let V := MulAction.stabilizer (Aut FU) y
    have hVo : IsOpen (V : Set (Aut FU)) := stabilizer_isOpen _ y
    let V' : Subgroup (Aut FS) := V.map (FundamentalGroup.map i (x ≫ fU))
    have hkV : (FundamentalGroup.map i (x ≫ fU)).ker ≤ V := fun κ hκ ↦ hker κ hκ y
    have hVV' : V'.comap (FundamentalGroup.map i (x ≫ fU)) = V := Subgroup.comap_map_eq_self hkV
    have hV'o : IsOpen (V' : Set (Aut FS)) := by
      have hVc : IsCompact (V : Set (Aut FU)) := (Subgroup.isClosed_of_isOpen V hVo).isCompact
      have hV'c : IsClosed (V' : Set (Aut FS)) := by
        have h₁ := hVc.image (FundamentalGroup.continuous_map i (x ≫ fU))
        exact h₁.isClosed
      have h₂ : Finite (Aut FU ⧸ V) := Subgroup.quotient_finite_of_isOpen V hVo
      have h₃ : V'.index ≠ 0 := fun h₀ ↦ (Subgroup.index_ne_zero_of_finite (H := V)) (by rw [← hVV', Subgroup.index_comap_of_surjective _ hi, h₀])
      have : V'.FiniteIndex := ⟨h₃⟩
      exact Subgroup.isOpen_of_isClosed_of_finiteIndex _ hV'c
    obtain ⟨Z, z, hZc, hz⟩ := exists_isConnected_stabilizer_eq FS ⟨V', hV'o⟩
    have hz' : MulAction.stabilizer (Aut FS) z = V' := hz
    have hZl : ConnectedSpace Z.left := ExposeV.FEt.connectedSpace_of_isConnected Z
    let z' := (fiberEquiv (ExposeV.FEt.pullback i) (fiberPullbackIso i (x ≫ fU)) Z).symm z
    have hst : MulAction.stabilizer (Aut FU) z' = V := by
      have h₁ := stabilizer_fiberEquiv_symm (ExposeV.FEt.pullback i) (fiberPullbackIso i (x ≫ fU)) z
      rw [hz'] at h₁
      exact h₁.trans hVV'
    have hc' : IsConnected ((ExposeV.FEt.pullback i).obj Z) := by
      have : ConnectedSpace (fEtObj Z).left := hZl
      rw [ExposeV.FEt.isConnected_iff_connectedSpace]
      exact connectedSpace_of_bijective_constantRestrict (hc (Multiplicative (ULift.{u} (ZMod 2))) (fEtObj Z))
    obtain ⟨φ, -⟩ := exists_hom_of_stabilizer_le FU z' y (le_of_eq hst)
    exact ⟨Z, inferInstance, ⟨φ⟩⟩
  obtain ⟨e⟩ := e
  -- the fibres
  have hQ' (K : Type u) [Field K] [IsSepClosed K] (s : Spec (.of K) ⟶ U) (Ω' : Type u) [Field Ω'] [IsSepClosed Ω'] (a : Spec (.of Ω') ⟶ pullback fU s)
      (σ : FundamentalGroup a) (hσ : σ ∈ proLKernel L (FundamentalGroup a)) :
      ∀ z : (ExposeV.FEt.fiber Ω' a).obj ((ExposeV.FEt.pullback (pullback.fst fU s)).obj Q), σ • z = z := by
    rw [smul_pullback_eq_iff]
    let x' := a ≫ pullback.fst fU s
    let τ : FundamentalGroup x' := FundamentalGroup.map (pullback.fst fU s) a σ
    have hτ : τ ∈ primeKernel L (FundamentalGroup.map fU x') :=
      proLKernel_le_comap_primeKernel L _ _ (FundamentalGroup.continuous_map _ a) (FundamentalGroup.map_comp_map_fst_eq_one fU s Ω' a) hσ
    obtain ⟨γ⟩ := nonempty_path x' x
    have hγ : γ.conjAut τ ∈ H := hHp (primeKernel_le_comap_of_square (L := L) (u := γ.conjAut.toMonoidHom) (v := (FundamentalGroup.mapPath fU γ).conjAut.toMonoidHom)
      (hU := FundamentalGroup.map fU x') (h := FundamentalGroup.map fU x) (fun ρ ↦ FundamentalGroup.map_conjAut fU γ ρ) (ExposeV.continuous_conjAut γ) hτ)
    exact (smul_conjAut_eq_iff γ Q τ).2 fun z ↦ hact _ hγ z
  obtain ⟨E, ⟨ε⟩⟩ := exists_fEt_of_section hsq hg hgU hgj hf hc hd he₁ he₂ Q Z e fun K _ _ s Ω' _ _ a σ hσ z ↦ hQ' K s Ω' a σ hσ z
  -- the covering extends, so the kernel acts trivially on its fibre
  intro τ hτ
  obtain ⟨z⟩ := nonempty_fiber_of_isConnected (ExposeV.FEt.fiber Ω x) Q
  rw [← hstab z, MulAction.mem_stabilizer_iff]
  have h₁ : τ • (ExposeV.FEt.fiber Ω x).map ε.inv z = (ExposeV.FEt.fiber Ω x).map ε.inv z :=
    smul_eq_of_mem_ker (ExposeV.FEt.pullback j) (fiberPullbackIso j x) hτ _
  have h₂ : (ExposeV.FEt.fiber Ω x).map ε.hom (τ • (ExposeV.FEt.fiber Ω x).map ε.inv z) = (ExposeV.FEt.fiber Ω x).map ε.hom ((ExposeV.FEt.fiber Ω x).map ε.inv z) :=
    congrArg ((ExposeV.FEt.fiber Ω x).map ε.hom) h₁
  have h₃ (y : (ExposeV.FEt.fiber Ω x).obj Q) : (ExposeV.FEt.fiber Ω x).map ε.hom ((ExposeV.FEt.fiber Ω x).map ε.inv y) = y :=
    FintypeCat.inv_hom_id_apply ((ExposeV.FEt.fiber Ω x).mapIso ε) y
  rw [mulAction_naturality, h₃, h₃] at h₂
  exact h₂

include hsq hg hgU hgj in
/-- **XIII 4.7.4**: let `f : X ⟶ S` be flat and locally `0`-acyclic, with a section `g`, and `U` a retrocompact open part of `S`, with complement `T`; suppose that `S`, `U`, `X`
and `X_U` are connected. Let `X_s` be a geometric fibre over a point of `U`, with a geometric point `a` on the section. Suppose that:

* the sequence `1 → π₁^L(X_s) → π'₁(X_U) → π₁(U) → 1` is exact (this is 4.3; it is the first row of (4.7.0), which SGA deduces from the conditions a) and b));
* c) `prof ét_T(S) ≥ 2` (`ExtendsConstantSections`);
* d) `f` is locally `1`-aspherical for `L` at the points `g(t)`, for `t ∈ T`;
* e) for `t ∈ T`, the maximal points of the fibre `X_t` specialize to `g(t)`, and at the points of `X_t - {g(t)}` which are not maximal one has `prof hop_x(X) ≥ 3`
  (`IsPureAt`).

Let `K` be the kernel of `π₁(U) → π₁(S)`, which is surjective. Then `π'₁(X)` is the semidirect product of `π₁(U)/K = π₁(S)` and of the group of coinvariants
`π₁^L(X_s)_K` (the quotient of `π₁^L(X_s)` by the closed normal subgroup generated by the elements `σ(y) y⁻¹`, for `σ ∈ K`). Here `K` acts on `π₁^L(X_s)` by the section.
The two factors are the images of `π₁(X_s)` and of `π₁(U)`, by the section.

(SGA does not suppose that `f` is flat. SGA supposes in e) that the local rings of `X` are noetherian, which is not needed. The base points of `π₁(S)` and of the target of
`π₁(U) → π₁(S)` have two names; `baseMap` contains the change of name.) -/
theorem exists_coinvariants_semidirectProduct [ConnectedSpace S] [ConnectedSpace X] [ConnectedSpace U] [ConnectedSpace XU] [IsOpenImmersion i] [QuasiCompact i] [Flat f]
    (hf : f.IsLocallyZeroAcyclic) (hc : ExtendsConstantSections i) (hd : ∀ t ∉ Set.range i, IsLocallyOneAsphericalAt L f (g t))
    (he₁ : ∀ x : X, f x ∉ Set.range i → (∀ y, f y = f x → y ⤳ x → y = x) → x ⤳ g (f x))
    (he₂ : ∀ x : X, f x ∉ Set.range i → x ≠ g (f x) → ¬ (∀ y, f y = f x → y ⤳ x → y = x) → IsPureAt x)
    {Ω₀ : Type u} [Field Ω₀] [IsSepClosed Ω₀] (s : Spec (.of Ω₀) ⟶ U) [ConnectedSpace ↥(pullback fU s)] (a : Spec (.of Ω) ⟶ pullback fU s)
    (ha : ((a ≫ pullback.fst fU s) ≫ fU) ≫ gU = a ≫ pullback.fst fU s)
    (hex : IsProLShortExact L (FundamentalGroup.map (pullback.fst fU s) a) (FundamentalGroup.map fU (a ≫ pullback.fst fU s))) :
    Function.Surjective (baseMap hsq.w.symm (a ≫ pullback.fst fU s)) ∧
    ∃ w : FundamentalGroup ((a ≫ pullback.fst fU s) ≫ fU) →* FundamentalGroup (a ≫ pullback.fst fU s),
      (FundamentalGroup.map fU (a ≫ pullback.fst fU s)).comp w = MonoidHom.id _ ∧
      w.range = ((nameChange ha).toMonoidHom.comp (FundamentalGroup.map gU ((a ≫ pullback.fst fU s) ≫ fU))).range ∧
      ∃ φ : FundamentalGroup ((a ≫ pullback.fst fU s) ≫ fU) →* MulAut (ProLQuotient L (FundamentalGroup a)),
        (∀ c y, proLToPrimeQuotient L (FundamentalGroup.map (pullback.fst fU s) a) (FundamentalGroup.map fU _) (FundamentalGroup.continuous_map _ _) hex.1.1 (φ c y) =
          (w c : PrimeQuotient L (FundamentalGroup.map fU (a ≫ pullback.fst fU s))) *
            proLToPrimeQuotient L (FundamentalGroup.map (pullback.fst fU s) a) (FundamentalGroup.map fU _) (FundamentalGroup.continuous_map _ _) hex.1.1 y *
              (w c : PrimeQuotient L (FundamentalGroup.map fU (a ≫ pullback.fst fU s)))⁻¹) ∧
        ∃ (ψ : FundamentalGroup ((a ≫ pullback.fst fU s) ≫ fU) ⧸ (baseMap hsq.w.symm (a ≫ pullback.fst fU s)).ker →*
            MulAut (ClosedCoinvariants (actingGroup φ (baseMap hsq.w.symm (a ≫ pullback.fst fU s)).ker)))
          (E : ClosedCoinvariants (actingGroup φ (baseMap hsq.w.symm (a ≫ pullback.fst fU s)).ker) ⋊[ψ]
            (FundamentalGroup ((a ≫ pullback.fst fU s) ≫ fU) ⧸ (baseMap hsq.w.symm (a ≫ pullback.fst fU s)).ker) ≃*
              PrimeQuotient L (FundamentalGroup.map f ((a ≫ pullback.fst fU s) ≫ j))),
          (∀ y : FundamentalGroup a, E (SemidirectProduct.inl (QuotientGroup.mk (QuotientGroup.mk y))) =
            QuotientGroup.mk (FundamentalGroup.map j _ (FundamentalGroup.map (pullback.fst fU s) a y))) ∧
          ∀ c, E (SemidirectProduct.inr (QuotientGroup.mk c)) = QuotientGroup.mk (FundamentalGroup.map j _ (w c)) := by
  let x := a ≫ pullback.fst fU s
  let hU := FundamentalGroup.map fU x
  let h := FundamentalGroup.map f (x ≫ j)
  let u := FundamentalGroup.map j x
  let v := baseMap hsq.w.symm x
  have hcomm (σ : FundamentalGroup x) : h (u σ) = v (hU σ) := FundamentalGroup.map_comp_map_of_square hsq.w.symm x σ
  have hhU : Continuous hU := FundamentalGroup.continuous_map fU x
  have hhc : Continuous h := FundamentalGroup.continuous_map f (x ≫ j)
  have huc : Continuous u := FundamentalGroup.continuous_map j x
  have hvc : Continuous v := (ExposeV.continuous_conjAut _).comp (FundamentalGroup.continuous_map i (x ≫ fU))
  have husurj : Function.Surjective u := surjective_map_of_bijective_constantRestrict (C := Multiplicative (ULift.{u} (ZMod 2)))
    (bijective_constantRestrict_of_isPullback hsq _ hf fun W ↦ hc _ W) x
  -- the two sections
  obtain ⟨w₀, w', hw₀, hw', hwr₀, -, hcompat⟩ := exists_compatible_sections hsq.w.symm hg hgU hgj x ha
  obtain ⟨w, hwc, hw, hwr⟩ := exists_continuous_section_fundamentalGroup hgU x ha
  have hww : w₀ = w := by
    refine MonoidHom.ext fun c ↦ ?_
    have h₁ : w₀ c ∈ w.range := by
      rw [hwr]
      exact hwr₀ ▸ ⟨c, rfl⟩
    obtain ⟨c', hc'⟩ := h₁
    have h₂ : hU (w c') = c' := DFunLike.congr_fun hw c'
    have h₃ : hU (w₀ c) = c := DFunLike.congr_fun hw₀ c
    rw [← hc', h₂] at h₃
    rw [← hc', h₃]
  have hwid (c) : hU (w c) = c := DFunLike.congr_fun hw c
  have hwv (c) (hcv : c ∈ v.ker) : u (w c) = 1 := by
    rw [← hww]
    refine (hcompat c).trans ?_
    have h₁ : baseMap hsq.w.symm x c = 1 := hcv
    rw [h₁, map_one]
  have hvs : Function.Surjective v := fun y ↦ by
    obtain ⟨σ, hσ⟩ := husurj (w' y)
    refine ⟨hU σ, ?_⟩
    rw [← hcomm, hσ]
    exact DFunLike.congr_fun hw' y
  obtain ⟨φ, e, he, he'⟩ := exists_semidirectProduct_of_isProLShortExact _ _ (FundamentalGroup.continuous_map _ _) hex w hw
  refine ⟨hvs, w, hw, hwr, φ, fun c y ↦ ?_, ?_⟩
  · rw [← he, ← he, ← he', SemidirectProduct.inl_aut, map_mul, map_mul, map_inv, map_inv]
  -- the closed normal subgroup
  have hpU : IsClosed (primeKernel L hU : Set (FundamentalGroup x)) := isClosed_primeKernel L hU hhU
  have hp : IsClosed (primeKernel L h : Set (FundamentalGroup (x ≫ j))) := isClosed_primeKernel L h hhc
  have hker : (primeQuotientMap L hcomm huc).ker =
      (Subgroup.normalClosure ((fun c ↦ (w c : PrimeQuotient L hU)) '' (v.ker : Set (FundamentalGroup (x ≫ fU))))).topologicalClosure := by
    refine ker_primeQuotientMap_eq hcomm hwid hwv hhU husurj huc (fun I hI y hy ↦ ?_) fun H hHn hHo hHp hHw ↦ ?_
    · obtain ⟨V, hIV, hyV⟩ := exists_openSubgroup_le_notMem (ExposeV.FEt.fiber Ω x) I hI hy
      exact ⟨V, V.isOpen', hIV, hyV⟩
    · exact ker_map_le_of_section hsq hg hgU hgj hf hc hd he₁ he₂ x ha hw hwr H hHn hHo hHp hHw
  have hA : Continuous fun y ↦ e (SemidirectProduct.inl y) := by
    have h₁ : (fun y ↦ e (SemidirectProduct.inl y)) = proLToPrimeQuotient L (FundamentalGroup.map (pullback.fst fU s) a) hU
        (FundamentalGroup.continuous_map _ _) hex.1.1 := funext he
    rw [h₁]
    refine continuous_quot_lift _ ?_
    exact (continuous_quot_mk (r := _)).comp (FundamentalGroup.continuous_map (pullback.fst fU s) a)
  have hC : Continuous fun c ↦ e (SemidirectProduct.inr c) := by
    have h₁ : (fun c ↦ e (SemidirectProduct.inr c)) = fun c ↦ (w c : PrimeQuotient L hU) := funext he'
    rw [h₁]
    exact (continuous_quot_mk (r := _)).comp hwc
  have hK : IsClosed (v.ker : Set (FundamentalGroup (x ≫ fU))) := isClosed_singleton.preimage hvc
  obtain ⟨ψ, E, hE, hE'⟩ := exists_closedCoinvariants_semidirectProduct e hA hC v.ker hK
  have hN : closedNormalClosure e v.ker = (primeQuotientMap L hcomm huc).ker := by
    rw [hker, closedNormalClosure]
    congr 3
    exact funext he'
  have hθ : Function.Surjective (primeQuotientMap L hcomm huc) := fun q ↦ by
    induction q using QuotientGroup.induction_on with
    | H y =>
      obtain ⟨σ, rfl⟩ := husurj y
      exact ⟨QuotientGroup.mk σ, rfl⟩
  have hNn : (closedNormalClosure e v.ker).Normal := Subgroup.is_normal_topologicalClosure _
  let Θ := (QuotientGroup.quotientMulEquivOfEq hN).trans (QuotientGroup.quotientKerEquivOfSurjective (primeQuotientMap L hcomm huc) hθ)
  have hΘ (q : PrimeQuotient L hU) : Θ (q : PrimeQuotient L hU ⧸ closedNormalClosure e v.ker) = primeQuotientMap L hcomm huc q := rfl
  refine ⟨ψ, E.trans Θ, fun y ↦ ?_, fun c ↦ ?_⟩
  · change Θ (E (SemidirectProduct.inl _)) = _
    rw [hE, hΘ, he]
    rfl
  · change Θ (E (SemidirectProduct.inr _)) = _
    rw [hE', hΘ, he']
    rfl

end Main

section SimplyConnectedBase

/-- If `G → Γ` is trivial, then `G'` is the maximal pro-`L` quotient of `G`. -/
lemma primeKernel_eq_proLKernel (L : Set ℕ) {G Γ : Type*} [Group G] [TopologicalSpace G] [Group Γ] [Subsingleton Γ] (h : G →* Γ) :
    primeKernel L h = proLKernel L G := by
  have hmem (x : G) : x ∈ h.ker := (MonoidHom.mem_ker).2 (Subsingleton.elim _ _)
  refine le_antisymm ?_ fun x hx ↦ ?_
  · rintro _ ⟨x, hx, rfl⟩
    exact proLKernel_le_comap L h.ker.subtype continuous_subtype_val hx
  · let k : G →* h.ker := (MonoidHom.id G).codRestrict h.ker hmem
    have hk : Continuous k := continuous_id.subtype_mk _
    exact ⟨k x, proLKernel_le_comap L k hk hx, rfl⟩

variable {X S U XU : Scheme.{u}} {f : X ⟶ S} {i : U ⟶ S} {j : XU ⟶ X} {fU : XU ⟶ U} (hsq : IsPullback fU j i f) {g : S ⟶ X} (hg : g ≫ f = 𝟙 S)
  {gU : U ⟶ XU} (hgU : gU ≫ fU = 𝟙 U) (hgj : gU ≫ j = i ≫ g) {L : Set ℕ} {Ω : Type u} [Field Ω] [IsSepClosed Ω]

include hsq hg hgU hgj in
/-- **XIII 4.8**: in the situation of 4.7.4 (`exists_coinvariants_semidirectProduct`), suppose that `π₁(S) = 1`. Then `π₁^L(X)` is the group of coinvariants of `π₁^L(X_s)`, under
the action of `π₁(U)`, which is the kernel `K` of `π₁(U) → π₁(S)`. -/
theorem exists_proLQuotient_equiv_coinvariants [ConnectedSpace S] [ConnectedSpace X] [ConnectedSpace U] [ConnectedSpace XU] [IsOpenImmersion i] [QuasiCompact i] [Flat f]
    (hf : f.IsLocallyZeroAcyclic) (hc : ExtendsConstantSections i) (hd : ∀ t ∉ Set.range i, IsLocallyOneAsphericalAt L f (g t))
    (he₁ : ∀ x : X, f x ∉ Set.range i → (∀ y, f y = f x → y ⤳ x → y = x) → x ⤳ g (f x))
    (he₂ : ∀ x : X, f x ∉ Set.range i → x ≠ g (f x) → ¬ (∀ y, f y = f x → y ⤳ x → y = x) → IsPureAt x)
    {Ω₀ : Type u} [Field Ω₀] [IsSepClosed Ω₀] (s : Spec (.of Ω₀) ⟶ U) [ConnectedSpace ↥(pullback fU s)] (a : Spec (.of Ω) ⟶ pullback fU s)
    (ha : ((a ≫ pullback.fst fU s) ≫ fU) ≫ gU = a ≫ pullback.fst fU s)
    (hex : IsProLShortExact L (FundamentalGroup.map (pullback.fst fU s) a) (FundamentalGroup.map fU (a ≫ pullback.fst fU s)))
    [Subsingleton (FundamentalGroup (((a ≫ pullback.fst fU s) ≫ j) ≫ f))] :
    ∃ w : FundamentalGroup ((a ≫ pullback.fst fU s) ≫ fU) →* FundamentalGroup (a ≫ pullback.fst fU s),
      (FundamentalGroup.map fU (a ≫ pullback.fst fU s)).comp w = MonoidHom.id _ ∧
      w.range = ((nameChange ha).toMonoidHom.comp (FundamentalGroup.map gU ((a ≫ pullback.fst fU s) ≫ fU))).range ∧
      ∃ φ : FundamentalGroup ((a ≫ pullback.fst fU s) ≫ fU) →* MulAut (ProLQuotient L (FundamentalGroup a)),
        (∀ c y, proLToPrimeQuotient L (FundamentalGroup.map (pullback.fst fU s) a) (FundamentalGroup.map fU _) (FundamentalGroup.continuous_map _ _) hex.1.1 (φ c y) =
          (w c : PrimeQuotient L (FundamentalGroup.map fU (a ≫ pullback.fst fU s))) *
            proLToPrimeQuotient L (FundamentalGroup.map (pullback.fst fU s) a) (FundamentalGroup.map fU _) (FundamentalGroup.continuous_map _ _) hex.1.1 y *
              (w c : PrimeQuotient L (FundamentalGroup.map fU (a ≫ pullback.fst fU s)))⁻¹) ∧
        ∃ Ψ : ClosedCoinvariants (φ.range : Set (MulAut (ProLQuotient L (FundamentalGroup a)))) ≃* ProLQuotient L (FundamentalGroup ((a ≫ pullback.fst fU s) ≫ j)),
          ∀ y : FundamentalGroup a, Ψ (QuotientGroup.mk (QuotientGroup.mk y)) =
            QuotientGroup.mk (FundamentalGroup.map j _ (FundamentalGroup.map (pullback.fst fU s) a y)) := by
  obtain ⟨-, w, hw, hwr, φ, hφ, ψ, E, hE, -⟩ := exists_coinvariants_semidirectProduct hsq hg hgU hgj hf hc hd he₁ he₂ s a ha hex
  refine ⟨w, hw, hwr, φ, hφ, ?_⟩
  let v := baseMap hsq.w.symm (a ≫ pullback.fst fU s)
  have hv (c) : c ∈ v.ker := (MonoidHom.mem_ker).2 (Subsingleton.elim _ _)
  have hact : (φ.range : Set (MulAut (ProLQuotient L (FundamentalGroup a)))) = actingGroup φ v.ker := by
    ext σ
    constructor
    · rintro ⟨c, rfl⟩
      exact ⟨c, hv c, rfl⟩
    · rintro ⟨c, -, rfl⟩
      exact ⟨c, rfl⟩
  have hsub : Subsingleton (FundamentalGroup ((a ≫ pullback.fst fU s) ≫ fU) ⧸ v.ker) := by
    refine ⟨fun p q ↦ ?_⟩
    induction p using QuotientGroup.induction_on with
    | H c =>
      induction q using QuotientGroup.induction_on with
      | H d => exact QuotientGroup.eq.2 (hv _)
  have hinl : Function.Bijective (SemidirectProduct.inl (φ := ψ)) := by
    refine ⟨SemidirectProduct.inl_injective, fun q ↦ ⟨q.left, SemidirectProduct.ext rfl (Subsingleton.elim _ _)⟩⟩
  have hp := primeKernel_eq_proLKernel L (FundamentalGroup.map f ((a ≫ pullback.fst fU s) ≫ j))
  rw [hact]
  refine ⟨((MulEquiv.ofBijective _ hinl).trans E).trans (QuotientGroup.quotientMulEquivOfEq hp), fun y ↦ ?_⟩
  change QuotientGroup.quotientMulEquivOfEq hp (E (SemidirectProduct.inl _)) = _
  rw [hE]
  rfl

end SimplyConnectedBase

end SGA.SGA1.ExposeXIII
