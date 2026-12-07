/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.Etale.IndFiniteGroupInverseImage
import SGA.SGA1.ExposeXIII.IndLGroups
import SGA.SGA1.ExposeXIII.TorsorFromBase
import SGA.SGA4.ExposeXVI.FieldExtensionLocal
import SGA.SGA4.ExposeXVI.FieldProductAspherical

/-!
# Torsors on `X_K`, if the fibres of `X_K → X` are `1`-aspherical

Let `L` be a set of primes.

* `IsIndLGroupSheaf`: sheaves of ind-`L`-groups (SGA 4 IX 1.5).
* `exists_torsor_of_isOneAspherical_fibres`: SGA 4 XV 1.16 for sheaves of groups, for flat morphisms.
* `exists_torsor_of_isOneAspherical_fieldProduct`: let `K` be an extension of an algebraically closed field `k`, such that the schemes `Spec Ω ×_k Spec K` are
  `1`-aspherical for `L`. Then every torsor on `X_K` under the inverse image of a sheaf `F` of ind-`L`-groups on `X` comes from a torsor under `F`.

The proof: a geometric fibre of `X_K → X` is one of the schemes `Spec Ω ×_k Spec K`. There `F` is constant, so the torsor is trivial. Then XV 1.16 applies.
-/

universe u

open CategoryTheory Limits Opposite AlgebraicGeometry
open AlgebraicGeometry.Scheme (SectionMap ConstantGroup etalePullback etalePullbackGroup isSheaf_etalePullbackGroup)
open SGA.SGA1
open SGA.SGA1.ExposeXIII hiding FundamentalGroup

-- See the comment in `SGA.Foundations.Etale.Functoriality`.
set_option backward.isDefEq.respectTransparency false

namespace SGA.SGA4.ExposeXVI

section Def

variable {X : Scheme.{u}} (L : Set ℕ) (F : X.Etaleᵒᵖ ⥤ GrpCat.{u})

/-- IX.1.5, for a set `L` of primes instead of one prime: a sheaf of groups `F` is a sheaf of ind-`L`-groups if `F(U)` is an ind-`L`-group for every quasi-compact étale
`U ⟶ X`. (We do not ask that `F` is a sheaf.) -/
def IsIndLGroupSheaf : Prop :=
  ∀ U : X.Etale, CompactSpace U.left → IsIndLGroup L (F.obj (op U))

variable {L F}

/-- Finitely many sections of a sheaf of ind-`L`-groups generate, locally, a finite `L`-group. -/
lemma IsIndLGroupSheaf.exists_local (h : IsIndLGroupSheaf L F) (U : X.Etale) (s : Set (F.obj (op U))) (hs : s.Finite) (u : U.left) :
    ∃ (V : X.Etale) (a : V ⟶ U), u ∈ Set.range a.left ∧ IsLGroup L (Subgroup.closure (F.map a.op '' s)) := by
  obtain ⟨V₀, hV₀, hu, -⟩ := exists_isAffineOpen_mem_and_subset (x := u) (U := ⊤) trivial
  have hUe : Etale U.hom := U.prop
  let V : X.Etale := Scheme.Etale.mk (V₀.ι ≫ U.hom)
  let a : V ⟶ U := MorphismProperty.Over.homMk V₀.ι rfl
  have hV : CompactSpace V.left := isCompact_iff_compactSpace.1 hV₀.isCompact
  exact ⟨V, a, ⟨⟨u, hu⟩, rfl⟩, h V hV _ (hs.image _)⟩

/-- A sheaf of groups is a sheaf of ind-`L`-groups, if finitely many sections generate, locally, a finite `L`-group. -/
theorem isIndLGroupSheaf_of_local (hF : Presieve.IsSheaf X.smallEtaleTopology (F ⋙ forget GrpCat))
    (h : ∀ (U : X.Etale) (s : Set (F.obj (op U))), s.Finite → ∀ u : U.left, ∃ (V : X.Etale) (a : V ⟶ U), u ∈ Set.range a.left ∧
      IsLGroup L (Subgroup.closure (F.map a.op '' s))) : IsIndLGroupSheaf L F := by
  intro U hU s hs
  choose V a hu hV using h U s hs
  have hopen (u : U.left) : IsOpen (Set.range (a u).left) := by
    have hUe : Etale U.hom := U.prop
    have hVe : Etale ((a u).left ≫ U.hom) := by
      have e : (a u).left ≫ U.hom = (V u).hom := MorphismProperty.Over.w (a u)
      rw [e]; exact (V u).prop
    have : Etale (a u).left := Etale.of_comp (a u).left U.hom
    exact (a u).left.isOpenMap.isOpen_range
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover (fun u ↦ Set.range (a u).left) hopen fun u _ ↦ Set.mem_iUnion.2 ⟨u, hu u⟩
  -- the group embeds in a finite product
  let ψ (u : U.left) : Subgroup.closure s →* Subgroup.closure (F.map (a u).op '' s) :=
    ((F.map (a u).op).hom.comp (Subgroup.closure s).subtype).codRestrict _ fun x ↦ by
      have hx := Subgroup.mem_map_of_mem (F.map (a u).op).hom x.2
      rw [MonoidHom.map_closure] at hx
      exact hx
  have hprod : ∀ t' : Finset U.left, ∃ (P : Type u) (_ : Group P) (φ : Subgroup.closure s →* P), IsLGroup L P ∧
      ∀ x, φ x = 1 → ∀ u ∈ t', ψ u x = 1 := by
    classical
    intro t'
    induction t' using Finset.induction_on with
    | empty =>
      refine ⟨PUnit, inferInstance, 1, ⟨inferInstance, fun p hp hd ↦ ?_⟩, fun x _ u hu ↦ by simp at hu⟩
      rw [Nat.card_unique] at hd
      exact absurd (Nat.dvd_one.1 hd) hp.ne_one
    | insert u t' _ ih =>
      obtain ⟨P, _, φ, hP, hφ⟩ := ih
      refine ⟨P × Subgroup.closure (F.map (a u).op '' s), inferInstance, φ.prod (ψ u), hP.prod (hV u), fun x hx v hv ↦ ?_⟩
      rw [MonoidHom.prod_apply, Prod.mk_eq_one] at hx
      rcases Finset.mem_insert.1 hv with rfl | hv
      · exact hx.2
      · exact hφ x hx.1 v hv
  obtain ⟨P, _, φ, hP, hφ⟩ := hprod t
  refine hP.of_injective φ ((injective_iff_map_eq_one φ).2 fun x hx ↦ Subtype.ext ?_)
  -- a section which is locally `1` is `1`
  let R : Presieve U := fun W b ↦ ∃ u ∈ t, ∃ c : W ⟶ V u, b = c ≫ a u
  have hR : Sieve.generate R ∈ X.smallEtaleTopology U := (Scheme.mem_smallEtaleTopology_iff _ _).2 fun u ↦ by
    obtain ⟨v, hv⟩ := Set.mem_iUnion.1 (ht (Set.mem_univ u))
    obtain ⟨hvt, w, hw⟩ := Set.mem_iUnion.1 hv
    exact ⟨V v, a v, w, ⟨V v, 𝟙 _, a v, ⟨v, hvt, 𝟙 _, (Category.id_comp _).symm⟩, Category.id_comp _⟩, hw⟩
  refine (hF _ hR).isSeparatedFor.ext fun W b hb ↦ ?_
  obtain ⟨W', c, d, ⟨u, hut, e, rfl⟩, rfl⟩ := hb
  have h₁ : F.map (a u).op x.1 = 1 := congrArg Subtype.val (hφ x hx u hut)
  have h₂ : F.map ((c ≫ e) ≫ a u).op x.1 = 1 := by
    rw [op_comp, Functor.map_comp_apply, h₁, map_one]
  have h₃ : F.map ((c ≫ e) ≫ a u).op (1 : F.obj (op U)) = 1 := map_one _
  change F.map (c ≫ e ≫ a u).op x.1 = F.map (c ≫ e ≫ a u).op (1 : F.obj (op U))
  rw [← Category.assoc, h₂, h₃]

/-- The inverse image of a sheaf of ind-`L`-groups is a sheaf of ind-`L`-groups. -/
theorem IsIndLGroupSheaf.inverseImage {X' : Scheme.{u}} {m : X' ⟶ X} {F' : X'.Etaleᵒᵖ ⥤ GrpCat.{u}} {Φ : SectionMap m (F ⋙ forget GrpCat) (F' ⋙ forget GrpCat)}
    (h : IsIndLGroupSheaf L F) (hF' : Presieve.IsSheaf X'.smallEtaleTopology (F' ⋙ forget GrpCat)) (H : Φ.IsInverseImage) (hΦ : Φ.IsGroupMap) :
    IsIndLGroupSheaf L F' := by
  refine isIndLGroupSheaf_of_local hF' fun U s hs z ↦ ?_
  obtain ⟨V, a, z₁, W, k, hk, t, hz, ht, hst⟩ := H.exists_finite_set hs z
  obtain ⟨W₁, b, ⟨y, hy⟩, hfin⟩ := h.exists_local W t ht (k z₁)
  obtain ⟨V₁, a₁, k₁, z₂, hk₁, hkb, hz₂, -⟩ := Scheme.Etale.exists_lift_of_apply_eq k hk b z₁ y hy
  refine ⟨V₁, a₁ ≫ a, ⟨z₂, ?_⟩, ?_⟩
  · change (a₁.left ≫ a.left) z₂ = z
    rw [Scheme.Hom.comp_apply, hz₂, hz]
  let ψ : F.obj (op W₁) →* F'.obj (op V₁) := MonoidHom.mk' (fun g ↦ Φ.gapp k₁ hk₁ g) fun g g' ↦ hΦ k₁ hk₁ g g'
  have hle : Subgroup.closure (F'.map (a₁ ≫ a).op '' s) ≤ (Subgroup.closure (F.map b.op '' t)).map ψ := by
    rw [MonoidHom.map_closure]
    refine Subgroup.closure_mono ?_
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨y', hy', e⟩ := hst x hx
    refine ⟨F.map b.op y', ⟨y', hy', rfl⟩, ?_⟩
    have e₁ : F'.map a₁.op (Φ.gapp k hk y') = Φ.gapp k₁ hk₁ (F.map b.op y') := Φ.map_app_eq k hk a₁ b k₁ hk₁ hkb y'
    have e₂ : F'.map (a₁ ≫ a).op x = F'.map a₁.op (F'.map a.op x) := by rw [op_comp, Functor.map_comp_apply]
    exact e₁.symm.trans ((congrArg (F'.map a₁.op) e).symm.trans e₂.symm)
  have hL : IsLGroup L ((Subgroup.closure (F.map b.op '' t)).map ψ) :=
    hfin.of_surjective (ψ.subgroupMap _) (ψ.subgroupMap_surjective _)
  exact hL.of_injective (Subgroup.inclusion hle) (Subgroup.inclusion_injective hle)

end Def

section SepClosed

variable {K : Type u} [Field K] [IsSepClosed K]

/-- A sheaf of groups on the spectrum of a separably closed field is constant. -/
theorem nonempty_constantGroup_of_isSepClosed {G : (Spec (.of K)).Etaleᵒᵖ ⥤ GrpCat.{u}} :
    Nonempty (ConstantGroup G (G.obj (op (Scheme.Etale.top (Spec (.of K)))))) := by
  let T := Scheme.Etale.top (Spec (.of K))
  let t (W : (Spec (.of K)).Etale) : W ⟶ T := (Scheme.Etale.isTerminalTop (Spec (.of K))).from W
  -- sections through a point
  have hsec (W : (Spec (.of K)).Etale) (w : W.left) : ∃ a : T ⟶ W, w ∈ Set.range a.left := by
    have hW : Etale W.hom := W.prop
    obtain ⟨l, hl, hlw⟩ := Scheme.exists_fac_of_etale_of_isSepClosed W.hom (𝟙 (Spec (.of K))) w
      (Subsingleton.elim (α := ↥(Spec (.of K))) _ _)
    exact ⟨MorphismProperty.Over.homMk l hl, ⟨_, hlw⟩⟩
  refine ⟨⟨fun W ↦ (G.map (t W).op).hom, fun {W W'} a c ↦ ?_, fun W g w ↦ ?_, fun W w c h ↦ ?_⟩⟩
  · change G.map a.op (G.map (t W).op c) = G.map (t W').op c
    rw [← Functor.map_comp_apply, ← op_comp]
    exact congrArg (fun r : W' ⟶ T ↦ G.map r.op c) ((Scheme.Etale.isTerminalTop _).hom_ext _ _)
  · obtain ⟨a, ha⟩ := hsec W w
    refine ⟨T, a, G.map a.op g, ha, ?_⟩
    have h₁ : t T = 𝟙 T := (Scheme.Etale.isTerminalTop _).hom_ext _ _
    change G.map a.op g = G.map (t T).op (G.map a.op g)
    rw [h₁, op_id, Functor.map_id_apply]
  · obtain ⟨a, -⟩ := hsec W w
    have h₁ : a ≫ t W = 𝟙 T := (Scheme.Etale.isTerminalTop _).hom_ext _ _
    have h₂ : G.map a.op (G.map (t W).op c) = c := by
      rw [← Functor.map_comp_apply, ← op_comp, h₁, op_id, Functor.map_id_apply]
    rw [← h₂]
    change G.map a.op ((G.map (t W).op).hom c) = 1
    rw [h, map_one]

end SepClosed

/-- A sheaf of groups which is isomorphic to a constant one is constant. -/
lemma nonempty_constantGroup_of_isIso {X : Scheme.{u}} {G G' : X.Etaleᵒᵖ ⥤ GrpCat.{u}} {C : Type u} [Group C] (γ : ConstantGroup G C) (ι : G ⟶ G') [IsIso ι] :
    Nonempty (ConstantGroup G' C) := by
  have hinv (W : X.Etaleᵒᵖ) (g : G'.obj W) : ι.app W ((inv ι).app W g) = g := by
    have h : (inv ι).app W ≫ ι.app W = 𝟙 _ := by rw [← NatTrans.comp_app, IsIso.inv_hom_id, NatTrans.id_app]
    exact congr($h g)
  have hinv' (W : X.Etaleᵒᵖ) (g : G.obj W) : (inv ι).app W (ι.app W g) = g := by
    have h : ι.app W ≫ (inv ι).app W = 𝟙 _ := by rw [← NatTrans.comp_app, IsIso.hom_inv_id, NatTrans.id_app]
    exact congr($h g)
  refine ⟨⟨fun W ↦ (ι.app (op W)).hom.comp (γ.γ W), fun {W W'} a c ↦ ?_, fun W g w ↦ ?_, fun W w c h ↦ ?_⟩⟩
  · have h₁ : ι.app (op W') (G.map a.op (γ.γ W c)) = G'.map a.op (ι.app (op W) (γ.γ W c)) := congr($(ι.naturality a.op) (γ.γ W c))
    change G'.map a.op (ι.app (op W) (γ.γ W c)) = ι.app (op W') (γ.γ W' c)
    rw [← h₁, γ.map_γ]
  · obtain ⟨V, a, c, ha, hc⟩ := γ.exists_local W ((inv ι).app (op W) g) w
    refine ⟨V, a, c, ha, ?_⟩
    have h₁ : ι.app (op V) (G.map a.op ((inv ι).app (op W) g)) = G'.map a.op (ι.app (op W) ((inv ι).app (op W) g)) :=
      congr($(ι.naturality a.op) ((inv ι).app (op W) g))
    change G'.map a.op g = ι.app (op V) (γ.γ V c)
    rw [← hc, h₁, hinv]
  · refine γ.eq_one W w c ?_
    have h₁ : ι.app (op W) (γ.γ W c) = 1 := h
    rw [← hinv' (op W) (γ.γ W c), h₁, map_one]

/-- **XV.1.16 for sheaves of groups** (the step from the fibres to the morphism): let `h : X' ⟶ X` be flat, quasi-compact and quasi-separated, locally `0`-acyclic, with `X`
quasi-compact and quasi-separated, and suppose that the geometric fibres of `h` are `1`-aspherical for `L`. Let `F` be a sheaf of ind-`L`-groups on `X`. Every torsor under
the inverse image of `F` is the inverse image of a torsor under `F`. (SGA does not suppose that `h` is flat, and only looks at algebraic geometric points. Our geometric
points have values in any separably closed field.) -/
theorem exists_torsor_of_isOneAspherical_fibres {X X' : Scheme.{u}} {h : X' ⟶ X} [Flat h] [QuasiCompact h] [QuasiSeparated h] [CompactSpace X]
    [QuasiSeparatedSpace X] {L : Set ℕ} {F : X.Etaleᵒᵖ ⥤ GrpCat.{u}} (hF : Presieve.IsSheaf X.smallEtaleTopology (F ⋙ forget GrpCat))
    {F' : X'.Etaleᵒᵖ ⥤ GrpCat.{u}} (hF' : Presieve.IsSheaf X'.smallEtaleTopology (F' ⋙ forget GrpCat))
    {Φ : SectionMap h (F ⋙ forget GrpCat) (F' ⋙ forget GrpCat)} (HΦ : Φ.IsInverseImage) (hΦ : Φ.IsGroupMap) (hh : h.IsLocallyZeroAcyclic)
    (hZ : ∀ (Ω : Type u) [Field Ω] [IsSepClosed Ω] (s : Spec (.of Ω) ⟶ X), IsOneAspherical L (pullback h s)) (hL : IsIndLGroupSheaf L F)
    (P' : Torsor X'.smallEtaleTopology F') : ∃ (P : Torsor X.smallEtaleTopology F) (Θ : SectionMap h P.obj P'.obj), Φ.IsEquivariant Θ := by
  refine exists_torsor_of_trivial_fibres hF hF' HΦ hΦ hh (fun Ω _ _ s ↦ (hZ Ω s).connectedSpace) P' fun Ω _ _ s ↦ ?_
  let c := pullback.fst h s
  let q := pullback.snd h s
  -- the group is constant on the fibre
  let G₁ := etalePullbackGroup s hF
  have hG₁ := isSheaf_etalePullbackGroup s hF
  obtain ⟨γ₁⟩ := nonempty_constantGroup_of_isSepClosed (G := G₁)
  have hC : IsIndLGroup L (G₁.obj (op (Scheme.Etale.top (Spec (.of Ω))))) :=
    (hL.inverseImage hG₁ (SectionMap.isInverseImage_unitGroup hF) (SectionMap.isGroupMap_unitGroup hF)) _ (inferInstanceAs (CompactSpace ↥(Spec (.of Ω))))
  have hG₂ := isSheaf_etalePullbackGroup q hG₁
  obtain ⟨γ₂⟩ := nonempty_constantGroup_of_sectionMap (SectionMap.isInverseImage_unitGroup (m := q) hG₁) (SectionMap.isGroupMap_unitGroup (m := q) hG₁) γ₁
  have hG₃ := isSheaf_etalePullbackGroup c hF'
  have hcq : c ≫ h = q ≫ s := pullback.condition
  obtain ⟨ι, hι, -⟩ := SectionMap.exists_groupIso hF hG₂ hG₃
    ((SectionMap.isInverseImage_unitGroup (m := s) hF).comp (SectionMap.isInverseImage_unitGroup (m := q) hG₁) (q ≫ s) rfl)
    ((SectionMap.isGroupMap_unitGroup (m := s) hF).comp (SectionMap.isGroupMap_unitGroup (m := q) hG₁) (q ≫ s) rfl)
    (HΦ.comp (SectionMap.isInverseImage_unitGroup (m := c) hF') (q ≫ s) hcq) (hΦ.comp (SectionMap.isGroupMap_unitGroup (m := c) hF') (q ≫ s) hcq)
  obtain ⟨γ₃⟩ := nonempty_constantGroup_of_isIso γ₂ ι
  -- the torsor on the fibre
  obtain ⟨Q, -, -, hQ⟩ := SectionMap.exists_torsor_toSheaf (m := c) hF' hG₃ (SectionMap.isInverseImage_unitGroup hF') (SectionMap.isGroupMap_unitGroup hF') P'
  have hcomp : CompactSpace ↥(pullback h s) := QuasiCompact.compactSpace_of_compactSpace q
  have hqsp : QuasiSeparatedSpace ↥(pullback h s) := quasiSeparatedSpace_of_quasiSeparated q
  obtain ⟨x⟩ := nonempty_section_of_isOneAspherical_of_isIndLGroup hG₃ γ₃ hC (hZ Ω s) Q
  have hx : Q.toSheaf.obj.obj (op (Scheme.Etale.top (pullback h s))) := x
  rw [hQ] at hx
  exact ⟨hx⟩

section Main

variable {k K : Type u} [Field k] [IsAlgClosed k] [Field K] [Algebra k K] {X X' : Scheme.{u}} {f : X ⟶ Spec (.of k)} {h : X' ⟶ X} {f' : X' ⟶ Spec (.of K)}
  (hsq : IsPullback h f' f (Spec.map (CommRingCat.ofHom (algebraMap k K)))) {L : Set ℕ} {F : X.Etaleᵒᵖ ⥤ GrpCat.{u}}
  (hF : Presieve.IsSheaf X.smallEtaleTopology (F ⋙ forget GrpCat)) {F' : X'.Etaleᵒᵖ ⥤ GrpCat.{u}}
  (hF' : Presieve.IsSheaf X'.smallEtaleTopology (F' ⋙ forget GrpCat)) {Φ : SectionMap h (F ⋙ forget GrpCat) (F' ⋙ forget GrpCat)} (HΦ : Φ.IsInverseImage)
  (hΦ : Φ.IsGroupMap)

include hsq in
omit [IsAlgClosed k] in
/-- The geometric fibres of `X_K ⟶ X` are the schemes `Spec Ω ×_k Spec K`. -/
lemma isOneAspherical_fibre (hP : ∀ (Ω : Type u) [Field Ω] [IsSepClosed Ω] [Algebra k Ω],
    IsOneAspherical L (pullback (Spec.map (CommRingCat.ofHom (algebraMap k Ω))) (Spec.map (CommRingCat.ofHom (algebraMap k K))))) (Ω : Type u) [Field Ω]
    [IsSepClosed Ω] (s : Spec (.of Ω) ⟶ X) : IsOneAspherical L (pullback h s) := by
  let a : CommRingCat.of k ⟶ CommRingCat.of Ω := Spec.preimage (s ≫ f)
  have ha : Spec.map a = s ≫ f := Spec.map_preimage _
  let _ : Algebra k Ω := a.hom.toAlgebra
  have h₁ : IsPullback (pullback.snd h s) (pullback.fst h s ≫ f') (Spec.map (CommRingCat.ofHom (algebraMap k Ω)))
      (Spec.map (CommRingCat.ofHom (algebraMap k K))) := by
    have h₂ : Spec.map (CommRingCat.ofHom (algebraMap k Ω)) = s ≫ f := ha
    rw [h₂]
    exact (IsPullback.of_hasPullback h s).flip.paste_vert hsq
  exact ObjectProperty.prop_of_iso (IsOneAspherical L) h₁.isoPullback.symm (hP Ω)

include hsq hF hF' HΦ hΦ in
/-- Let `K` be an extension of an algebraically closed field `k`, such that the schemes `Spec Ω ×_k Spec K` are `1`-aspherical for `L` (`Ω` runs through the separably
closed fields over `k`). Let `X` be a quasi-compact and quasi-separated scheme over `k`, and `F` a sheaf of ind-`L`-groups on `X`. Every torsor on `X_K` under the inverse
image of `F` is the inverse image of a torsor under `F`. -/
theorem exists_torsor_of_isOneAspherical_fieldProduct [CompactSpace X] [QuasiSeparatedSpace X] (hL : IsIndLGroupSheaf L F)
    (hP : ∀ (Ω : Type u) [Field Ω] [IsSepClosed Ω] [Algebra k Ω],
      IsOneAspherical L (pullback (Spec.map (CommRingCat.ofHom (algebraMap k Ω))) (Spec.map (CommRingCat.ofHom (algebraMap k K)))))
    (P' : Torsor X'.smallEtaleTopology F') : ∃ (P : Torsor X.smallEtaleTopology F) (Θ : SectionMap h P.obj P'.obj), Φ.IsEquivariant Θ := by
  have hfl : Flat h := MorphismProperty.of_isPullback hsq.flip inferInstance
  have hqc : QuasiCompact h := MorphismProperty.of_isPullback hsq.flip inferInstance
  have hqs : QuasiSeparated h := MorphismProperty.of_isPullback hsq.flip inferInstance
  exact exists_torsor_of_isOneAspherical_fibres hF hF' HΦ hΦ (isLocallyZeroAcyclic_fieldExtension hsq) (isOneAspherical_fibre hsq hP) hL P'

end Main

end SGA.SGA4.ExposeXVI
