/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA4.ExposeVIII.TopologicalInvariance
import SGA.SGA4.ExposeXVI.FieldExtensionSections
import SGA.SGA4.ExposeXVI.FieldProductGeneral

/-!
# SGA 4 XVI 1.6 for sheaves of groups

Let `k ⊂ K` be separably closed fields, `X` any scheme over `k`, and `F` a sheaf of ind-`L`-groups on `X`, where `L` is the set of the primes which are invertible in `k`.
Then `H¹(X, F) → H¹(X_K, F_K)` is bijective (`bijective_H1_of_isSepClosed`). The injectivity was known (`injective_H1_of_isSepClosed`).

Proof: first let `k` and `K` be algebraically closed and `X` quasi-compact and quasi-separated. The geometric fibres of `X_K → X` are `1`-aspherical
(`isOneAsphericalProducts_of_isAlgClosed`), so every torsor comes from `X`. In general, pass to the algebraic closures: this does not change the étale site. Then glue.
-/

universe u

open CategoryTheory Limits Opposite AlgebraicGeometry
open AlgebraicGeometry.Scheme (SectionMap etalePullback etalePullbackGroup isSheaf_etalePullbackGroup etaleRestrictTorsor)
open SGA.SGA1
open SGA.SGA1.ExposeXIII hiding FundamentalGroup

-- See the comment in `SGA.Foundations.Etale.Functoriality`.
set_option backward.isDefEq.respectTransparency false

namespace SGA.SGA4.ExposeXVI

variable {k K : Type u} [Field k] [IsSepClosed k] [Field K] [IsSepClosed K] [Algebra k K] {X X' : Scheme.{u}} {f : X ⟶ Spec (.of k)} {h : X' ⟶ X}
  {f' : X' ⟶ Spec (.of K)} (hsq : IsPullback h f' f (Spec.map (CommRingCat.ofHom (algebraMap k K)))) {F : X.Etaleᵒᵖ ⥤ GrpCat.{u}}
  (hF : Presieve.IsSheaf X.smallEtaleTopology (F ⋙ forget GrpCat)) {F' : X'.Etaleᵒᵖ ⥤ GrpCat.{u}}
  (hF' : Presieve.IsSheaf X'.smallEtaleTopology (F' ⋙ forget GrpCat)) {Φ : SectionMap h (F ⋙ forget GrpCat) (F' ⋙ forget GrpCat)} (HΦ : Φ.IsInverseImage)
  (hΦ : Φ.IsGroupMap)

include hsq hF hF' HΦ hΦ in
/-- A torsor on `X_K` under a sheaf of ind-`L`-groups has sections locally on `X`. The case where `X` is quasi-compact and quasi-separated. -/
theorem exists_section_fieldExtension_of_compactSpace [CompactSpace X] [QuasiSeparatedSpace X] (hL : IsIndLGroupSheaf (primesInvertibleOn (Spec (.of k))) F)
    (P' : Torsor X'.smallEtaleTopology F') (x : X) :
    ∃ (W : X.Etale) (w : W.left), W.hom w = x ∧ Nonempty (P'.obj.obj (op ((Scheme.Etale.pullback h).obj W))) := by
  -- the algebraic closures
  let k₁ := AlgebraicClosure k
  let K₁ := AlgebraicClosure K
  let φ : k₁ →ₐ[k] K₁ := IsAlgClosed.lift
  let _ : Algebra k₁ K₁ := φ.toRingHom.toAlgebra
  let a : Spec (.of k₁) ⟶ Spec (.of k) := Spec.map (CommRingCat.ofHom (algebraMap k k₁))
  let b : Spec (.of K₁) ⟶ Spec (.of K) := Spec.map (CommRingCat.ofHom (algebraMap K K₁))
  let ρ : Spec (.of K) ⟶ Spec (.of k) := Spec.map (CommRingCat.ofHom (algebraMap k K))
  let ρ₁ : Spec (.of K₁) ⟶ Spec (.of k₁) := Spec.map (CommRingCat.ofHom (algebraMap k₁ K₁))
  have hcomm : b ≫ ρ = ρ₁ ≫ a := by
    rw [← Spec.map_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp]
    have h₁ : (algebraMap K K₁).comp (algebraMap k K) = algebraMap k K₁ := (IsScalarTower.algebraMap_eq k K K₁).symm
    have h₂ : (algebraMap k₁ K₁).comp (algebraMap k k₁) = algebraMap k K₁ := φ.comp_algebraMap
    rw [h₁, h₂]
  -- the base changes
  let X₁ := pullback f a
  let g₁ : X₁ ⟶ X := pullback.fst f a
  let f₁ : X₁ ⟶ Spec (.of k₁) := pullback.snd f a
  let X₂ := pullback f₁ ρ₁
  let h₁ : X₂ ⟶ X₁ := pullback.fst f₁ ρ₁
  let f₂ : X₂ ⟶ Spec (.of K₁) := pullback.snd f₁ ρ₁
  have hsq₁ : IsPullback h₁ f₂ f₁ ρ₁ := .of_hasPullback f₁ ρ₁
  have hsq₂ : IsPullback g₁ f₁ f a := .of_hasPullback f a
  have hbig : IsPullback (h₁ ≫ g₁) f₂ f (ρ₁ ≫ a) := hsq₁.paste_horiz hsq₂
  let n : X₂ ⟶ X' := hsq.lift (h₁ ≫ g₁) (f₂ ≫ b) (by rw [hbig.w, Category.assoc, hcomm])
  have hn : n ≫ h = h₁ ≫ g₁ := hsq.lift_fst _ _ _
  have hn' : n ≫ f' = f₂ ≫ b := hsq.lift_snd _ _ _
  have hnsq : IsPullback n f₂ f' b := by
    refine IsPullback.of_right (h₁₂ := h) (v₁₃ := f) (h₂₂ := ρ) ?_ hn' hsq
    rw [hn, hcomm]
    exact hbig
  have hgc : GeometricallyConnected n := MorphismProperty.of_isPullback hnsq.flip (geometricallyConnected_specMap_of_isSepClosed K K₁)
  have hfl : Flat n := MorphismProperty.of_isPullback hnsq.flip (inferInstanceAs (Flat b))
  have hqc : QuasiCompact n := MorphismProperty.of_isPullback hnsq.flip (inferInstanceAs (QuasiCompact b))
  have hnz : IsZeroAcyclic n := isZeroAcyclic_of_geometricallyConnected
  have hpi : IsPurelyInseparable k k₁ := inferInstance
  have ha : UniversalHomeomorphism a := Stacks.EtaleCohomology.specMap_universalHomeomorphism_of_isPurelyInseparable k k₁
  have hg₁ : UniversalHomeomorphism g₁ := MorphismProperty.of_isPullback hsq₂.flip ha
  -- the groups
  have hF₁ := isSheaf_etalePullbackGroup g₁ hF
  have hF₂ := isSheaf_etalePullbackGroup h₁ hF₁
  have hF₃ := isSheaf_etalePullbackGroup n hF'
  have hL₁ : IsIndLGroupSheaf (primesInvertibleOn (Spec (.of k))) (etalePullbackGroup g₁ hF) :=
    hL.inverseImage hF₁ (SectionMap.isInverseImage_unitGroup hF) (SectionMap.isGroupMap_unitGroup hF)
  obtain ⟨ι, hι, -⟩ := SectionMap.exists_groupIso hF hF₂ hF₃
    ((SectionMap.isInverseImage_unitGroup (m := g₁) hF).comp (SectionMap.isInverseImage_unitGroup (m := h₁) hF₁) (h₁ ≫ g₁) rfl)
    ((SectionMap.isGroupMap_unitGroup (m := g₁) hF).comp (SectionMap.isGroupMap_unitGroup (m := h₁) hF₁) (h₁ ≫ g₁) rfl)
    (HΦ.comp (SectionMap.isInverseImage_unitGroup (m := n) hF') (h₁ ≫ g₁) hn) (hΦ.comp (SectionMap.isGroupMap_unitGroup (m := n) hF') (h₁ ≫ g₁) hn)
  -- the torsor over the algebraic closure comes from a torsor `P₁`
  obtain ⟨Q, -, -, hQ⟩ := SectionMap.exists_torsor_toSheaf (m := n) hF' hF₃ (SectionMap.isInverseImage_unitGroup hF') (SectionMap.isGroupMap_unitGroup hF') P'
  have hP : ∀ (Ω : Type u) [Field Ω] [IsSepClosed Ω] [Algebra k₁ Ω], IsOneAspherical (primesInvertibleOn (Spec (.of k)))
      (pullback (Spec.map (CommRingCat.ofHom (algebraMap k₁ Ω))) (Spec.map (CommRingCat.ofHom (algebraMap k₁ K₁)))) := fun Ω _ _ _ ↦ by
    have := isOneAsphericalProducts_of_isAlgClosed k₁ K₁ Ω
    rwa [primesInvertibleOn_spec_extension k k₁] at this
  have hcs : CompactSpace X₁ := QuasiCompact.compactSpace_of_compactSpace g₁
  have hqs : QuasiSeparatedSpace X₁ := quasiSeparatedSpace_of_quasiSeparated g₁
  obtain ⟨P₁, Θ, -⟩ := exists_torsor_of_isOneAspherical_fieldProduct hsq₁ hF₁ hF₂ (SectionMap.isInverseImage_unitGroup hF₁) (SectionMap.isGroupMap_unitGroup hF₁)
    hL₁ hP (Q.ofGroupHom ι)
  -- a section near a point over `x`, on an étale scheme which comes from `X`
  obtain ⟨x₁, hx₁⟩ := g₁.surjective x
  obtain ⟨R, hR, hne⟩ := P₁.locallyNonempty (Scheme.Etale.top X₁)
  obtain ⟨V₁, c, v, hc, hv⟩ := (Scheme.mem_smallEtaleTopology_iff _ _).1 hR x₁
  obtain ⟨y⟩ := hne c hc
  have hequiv := (ExposeVIII.isEquivalence_smallEtaleBaseChange_of_universalHomeomorphism g₁).1
  let W : X.Etale := (Stacks.EtaleCohomology.smallEtaleBaseChange g₁).objPreimage V₁
  let ε : (Scheme.Etale.pullback g₁).obj W ≅ V₁ := (Stacks.EtaleCohomology.smallEtaleBaseChange g₁).objObjPreimageIso V₁
  have hε : ε.inv.left ≫ pullback.snd W.hom g₁ = V₁.hom := MorphismProperty.Over.w ε.inv
  have hε' : ε.hom.left ≫ V₁.hom = pullback.snd W.hom g₁ := MorphismProperty.Over.w ε.hom
  have hcv : V₁.hom v = x₁ := by
    have h₂ : c.left ≫ (Scheme.Etale.top X₁).hom = V₁.hom := MorphismProperty.Over.w c
    rw [← h₂]
    exact (Scheme.Hom.comp_apply _ _ _).trans hv
  refine ⟨W, (ε.inv.left ≫ pullback.fst W.hom g₁) v, ?_, ?_⟩
  · rw [← Scheme.Hom.comp_apply, Category.assoc, pullback.condition, reassoc_of% hε, Scheme.Hom.comp_apply]
    exact (congrArg g₁ hcv).trans hx₁
  let V' := (Scheme.Etale.pullback h).obj W
  let M := (Scheme.Etale.pullback n).obj V'
  let κ₀ : M.left ⟶ pullback W.hom g₁ := pullback.lift (pullback.fst V'.hom n ≫ pullback.fst W.hom h) (pullback.snd V'.hom n ≫ h₁) (by
    rw [Category.assoc, Category.assoc, pullback.condition, ← hn, ← pullback.condition_assoc]
    rfl)
  have hκ : (κ₀ ≫ ε.hom.left) ≫ V₁.hom = M.hom ≫ h₁ := by
    rw [Category.assoc, hε', pullback.lift_snd]
    rfl
  let s : (Q.ofGroupHom ι).obj.obj (op M) := Θ.app (W := V₁) (V := M) (κ₀ ≫ ε.hom.left) hκ y
  have hs : Q.toSheaf.obj.obj (op M) := s
  rw [hQ] at hs
  -- the section comes from a section of `P'`
  have hiso : IsIso ((Scheme.etaleAdjunction n).unit.app P'.toSheaf) := hnz P'.toSheaf
  obtain ⟨p, -⟩ := (Scheme.RestrictsBijectively.bijective_hom_app (asIso ((Scheme.etaleAdjunction n).unit.app P'.toSheaf)) (op V')).2 hs
  exact ⟨p⟩

include hsq hF hF' HΦ hΦ in
/-- A torsor on `X_K` under a sheaf of ind-`L`-groups has sections locally on `X`. -/
theorem exists_section_fieldExtension (hL : IsIndLGroupSheaf (primesInvertibleOn (Spec (.of k))) F) (P' : Torsor X'.smallEtaleTopology F') (x : X) :
    ∃ (W : X.Etale) (w : W.left), W.hom w = x ∧ Nonempty (P'.obj.obj (op ((Scheme.Etale.pullback h).obj W))) := by
  obtain ⟨U, hU, hxU⟩ : ∃ U : X.Opens, IsAffineOpen U ∧ x ∈ U := by
    obtain ⟨_, ⟨U, hU, rfl⟩, hxU, -⟩ := X.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ x) isOpen_univ
    exact ⟨U, hU, hxU⟩
  have hUa : IsAffine (U : Scheme.{u}) := hU
  let e' : pullback h U.ι ⟶ X' := pullback.fst h U.ι
  let hU' : pullback h U.ι ⟶ U := pullback.snd h U.ι
  have hpb : IsPullback e' hU' h U.ι := .of_hasPullback h U.ι
  have hsqU : IsPullback hU' (e' ≫ f') (U.ι ≫ f) (Spec.map (CommRingCat.ofHom (algebraMap k K))) := hpb.flip.paste_vert hsq
  have hLU : IsIndLGroupSheaf (primesInvertibleOn (Spec (.of k))) (restrictGroup F U.ι) := fun V hV ↦ hL ((Scheme.Etale.map U.ι).obj V) hV
  obtain ⟨W, w, hw, ⟨p⟩⟩ := exists_section_fieldExtension_of_compactSpace hsqU (F := restrictGroup F U.ι) (isSheaf_restrictGroup hF U.ι)
    (F' := restrictGroup F' e') (isSheaf_restrictGroup hF' e') (HΦ.restrict U.ι e' hU' hpb.w.symm) (hΦ.restrict U.ι e' hU' hpb.w.symm) hLU
    (etaleRestrictTorsor e' P') ⟨x, hxU⟩
  refine ⟨(Scheme.Etale.map U.ι).obj W, w, ?_, ?_⟩
  · change (W.hom ≫ U.ι) w = x
    rw [Scheme.Hom.comp_apply, hw]
    rfl
  let M := (Scheme.Etale.pullback h).obj ((Scheme.Etale.map U.ι).obj W)
  let N := (Scheme.Etale.map e').obj ((Scheme.Etale.pullback hU').obj W)
  let j : pullback (W.hom ≫ U.ι) h ⟶ pullback h U.ι := pullback.lift (pullback.snd _ _) (pullback.fst _ _ ≫ W.hom) (by
    rw [← pullback.condition, Category.assoc])
  let l : pullback (W.hom ≫ U.ι) h ⟶ pullback W.hom hU' := pullback.lift (pullback.fst _ _) j (pullback.lift_snd _ _ _).symm
  have hl : l ≫ pullback.snd W.hom hU' ≫ e' = pullback.snd (W.hom ≫ U.ι) h := by
    rw [pullback.lift_snd_assoc, pullback.lift_fst]
  let q : M ⟶ N := MorphismProperty.Over.homMk l hl
  exact ⟨P'.obj.map q.op p⟩

include hsq hF hF' HΦ hΦ in
/-- Let `k ⊂ K` be separably closed fields, `X` a scheme over `k`, and `F` a sheaf of ind-`L`-groups on `X`, where `L` is the set of the primes which are invertible in `k`.
Every torsor on `X_K` under the inverse image of `F` is the inverse image of a torsor under `F`. -/
theorem exists_torsor_fieldExtension (hL : IsIndLGroupSheaf (primesInvertibleOn (Spec (.of k))) F) (P' : Torsor X'.smallEtaleTopology F') :
    ∃ (P : Torsor X.smallEtaleTopology F) (Θ : SectionMap h P.obj P'.obj), Φ.IsEquivariant Θ := by
  have hz : IsZeroAcyclic h := by
    have hgc : GeometricallyConnected h := MorphismProperty.of_isPullback hsq.flip (geometricallyConnected_specMap_algebraMap (k := k) K)
    have hfl : Flat h := MorphismProperty.of_isPullback hsq.flip inferInstance
    have hqc : QuasiCompact h := MorphismProperty.of_isPullback hsq.flip inferInstance
    exact isZeroAcyclic_of_geometricallyConnected
  have hb := bijective_family_of_isZeroAcyclic hF hF' HΦ hz
  let ι : F ≅ (Scheme.Etale.pullback h).op ⋙ F' := NatIso.ofComponents (fun W =>
      (MulEquiv.ofBijective (hΦ.hom W.unop) (hb W.unop)).toGrpIso) fun {W W'} a => by
    ext g
    exact (Φ.family_naturality a.unop g).symm
  have hP : P'.IsLocallyTrivialAlong X.smallEtaleTopology (Scheme.Etale.pullback h) := fun T =>
    (Scheme.mem_smallEtaleTopology_iff _ _).2 fun t => by
      obtain ⟨W, w, hw, ⟨p⟩⟩ := exists_section_fieldExtension hsq hF hF' HΦ hΦ hL P' (T.hom t)
      obtain ⟨q, hq, -⟩ := Scheme.Pullback.exists_preimage_pullback (f := T.hom) (g := W.hom) t w hw.symm
      exact ⟨Scheme.Etale.fibreProd T W, Scheme.Etale.fibreFst T W, q, ⟨P'.obj.map ((Scheme.Etale.pullback h).map (Scheme.Etale.fibreSnd T W)).op p⟩, hq⟩
  let P := P'.pushforward (Scheme.Etale.pullback h) ι hP
  let Θ : SectionMap h P.obj P'.obj := SectionMap.ofFamily (A := P.obj) (A' := P'.obj) (fun W x => x) fun W W' a x => rfl
  refine ⟨P, Θ, fun W V k hk g x => ?_⟩
  refine (P'.map_smul' (Scheme.Etale.toPullback k hk).op (hΦ.hom W g) _).trans ?_
  exact congrArg (· • Θ.app k hk x) (Φ.map_family (Scheme.Etale.toPullback k hk) k hk (Scheme.Etale.toPullback_left_fst k hk) g)

include hsq in
/-- **XVI.1.6 for sheaves of groups, `q = 1`**: let `k ⊂ K` be separably closed fields, `X` any scheme over `k`, and `F` a sheaf of ind-`L`-groups on `X`, where `L` is the
set of the primes which are invertible in `k`. Then `H¹(X, F) → H¹(X_K, F_K)` is bijective. (The elements of `H¹` are the classes of torsors. The case `q = 0` is
`restrictsBijectively_of_isSepClosed`.) -/
theorem bijective_H1_of_isSepClosed (hL : IsIndLGroupSheaf (primesInvertibleOn (Spec (.of k))) F) : Function.Bijective (Scheme.H1.etalePullback h hF) := by
  refine ⟨injective_H1_of_isSepClosed hsq hF, fun c ↦ ?_⟩
  obtain ⟨P', rfl⟩ := H1.mk_surjective c
  obtain ⟨P, Θ, hΘ⟩ := exists_torsor_fieldExtension hsq hF (isSheaf_etalePullbackGroup h hF) (SectionMap.isInverseImage_unitGroup hF)
    (SectionMap.isGroupMap_unitGroup hF) hL P'
  refine ⟨P.class, ?_⟩
  change (Scheme.etalePullbackTorsor h hF P).class = _
  exact (Torsor.class_eq_class_iff _ _).2 (SectionMap.nonempty_torsorIso (SectionMap.isInverseImage_unitGroup hF) (SectionMap.isGroupMap_unitGroup hF)
    (SectionMap.isEquivariant_unitTorsor hF P) hΘ)

end SGA.SGA4.ExposeXVI
