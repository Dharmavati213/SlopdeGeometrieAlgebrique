/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeI.DominantUnramified
import SGA.SGA1.ExposeXIII.ConstantAlongSpecializations
import SGA.SGA1.ExposeXIII.SpecializationR1

/-!
# SGA 1, Exposé XIII, 1.16 and 4.7: sheaves with finite fibres and bijective specialization maps

* `isLocallyConstantFiniteSheaf_of_finite_fibres`: let `S` be locally noetherian, and `A` a sheaf of sets on `S` with finite fibres, whose specialization
  maps are bijective. Then `A` is locally constant (with finite values). It is not asked that `A` is constructible.

The sections of `A` over the strict localization at a point `s` come from sections over a neighbourhood. After a restriction, each irreducible component of
the neighbourhood goes through the point over `s`. So each point is a specialization of a generization of this point, and the sections represent the fibre
there, each element once.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry Opposite TopologicalSpace IsLocalRing
open AlgebraicGeometry.Scheme (SectionMap etalePullback RestrictsBijectively IsLocallyConstantFiniteSheaf)

-- See the comment in `SGA.Foundations.Etale.Functoriality`.
set_option backward.isDefEq.respectTransparency false

namespace SGA.SGA1.ExposeXIII

open SGA.SGA1.ExposeV (geometricPointAt)

variable {S : Scheme.{u}} {A : Sheaf S.smallEtaleTopology (Type u)} {V : S.Etale} {E : Type u} {x : E → A.obj.obj (op V)}

section Good

/-- At a geometric point over a good point, the sections `x e` represent the elements of the fibre, each one once. -/
theorem bijective_of_isGoodAt {K : Type u} [Field K] [IsSepClosed K] {m : Spec (.of K) ⟶ S} {A' : Sheaf (Spec (.of K)).smallEtaleTopology (Type u)}
    {Θ : SectionMap m A.obj A'.obj} (H : Θ.IsInverseImage) (τ : Spec (.of K) ⟶ V.left) (hτ : τ ≫ V.hom = (Scheme.Etale.top (Spec (.of K))).hom ≫ m)
    (h : IsGoodAt x (τ (closedPoint K))) :
    Function.Bijective fun e ↦ Θ.app (W := V) (V := Scheme.Etale.top (Spec (.of K))) τ hτ (x e) := by
  have hsub (z z' : Spec (.of K)) : z = z' := Subsingleton.elim (α := ↥(Spec (.of K))) _ _
  refine ⟨fun e e' hee ↦ ?_, fun y ↦ ?_⟩
  · obtain ⟨W, b, w, hw, hb⟩ := H.eq_local V (x e) (x e') (Scheme.Etale.top (Spec (.of K))) τ hτ hee (closedPoint K)
    exact h.1 e e' W b w hw hb
  · -- the element comes from a section over an étale scheme over `V`
    obtain ⟨V', a, W, k, hk, z, ⟨v', hv'⟩, hz⟩ := H.exists_local (Scheme.Etale.top (Spec (.of K))) y (closedPoint K)
    have hV' : Etale V'.hom := V'.prop
    obtain ⟨σ, hσ, -⟩ := Scheme.exists_fac_of_etale_of_isSepClosed V'.hom (𝟙 (Spec (.of K))) v' (hsub _ _)
    let r : Scheme.Etale.top (Spec (.of K)) ⟶ V' := MorphismProperty.Over.homMk σ hσ
    have hr : r ≫ a = 𝟙 _ := (Scheme.Etale.isTerminalTop _).hom_ext _ _
    have hσk : (σ ≫ k) ≫ W.hom = (Scheme.Etale.top (Spec (.of K))).hom ≫ m := by
      rw [Category.assoc, hk, reassoc_of% hσ]
      exact (Category.id_comp m).symm
    have hy : Θ.app (W := W) (V := Scheme.Etale.top (Spec (.of K))) (σ ≫ k) hσk z = y := by
      refine (Θ.map_app k hk r (σ ≫ k) hσk rfl z).symm.trans ?_
      rw [← hz, ← Functor.map_comp_apply, ← op_comp, hr, op_id, Functor.map_id_apply]
    let N := Scheme.Etale.fibreProd W V
    let τN : Spec (.of K) ⟶ N.left := pullback.lift (σ ≫ k) τ (hσk.trans hτ.symm)
    have h₁ : τN ≫ (Scheme.Etale.fibreFst W V).left = σ ≫ k := pullback.lift_fst _ _ _
    have h₂ : τN ≫ (Scheme.Etale.fibreSnd W V).left = τ := pullback.lift_snd _ _ _
    have hτN : τN ≫ N.hom = (Scheme.Etale.top (Spec (.of K))).hom ≫ m := by
      rw [← MorphismProperty.Over.w (Scheme.Etale.fibreSnd W V), reassoc_of% h₂, hτ]
    obtain ⟨e, W', c, ⟨w', hw'⟩, hc⟩ := h.2 N (Scheme.Etale.fibreSnd W V) (τN (closedPoint K)) (A.obj.map (Scheme.Etale.fibreFst W V).op z)
      ((Scheme.Hom.comp_apply _ _ _).symm.trans congr($h₂ (closedPoint K)))
    have hce := etale_left c
    obtain ⟨l, hl, -⟩ := Scheme.exists_fac_of_etale_of_isSepClosed c.left τN w' (hw'.trans (congrArg τN (hsub _ _)))
    have hlh : l ≫ W'.hom = (Scheme.Etale.top (Spec (.of K))).hom ≫ m := by rw [← MorphismProperty.Over.w c, reassoc_of% hl, hτN]
    refine ⟨e, ?_⟩
    have e₁ := Θ.app_map (V := Scheme.Etale.top (Spec (.of K))) l hlh (c ≫ Scheme.Etale.fibreSnd W V) τ hτ
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hl).trans h₂)) (x e)
    have e₂ := Θ.app_map (V := Scheme.Etale.top (Spec (.of K))) l hlh c τN hτN hl (A.obj.map (Scheme.Etale.fibreFst W V).op z)
    have e₃ := Θ.app_map (V := Scheme.Etale.top (Spec (.of K))) τN hτN (Scheme.Etale.fibreFst W V) (σ ≫ k) hσk h₁ z
    exact e₁.symm.trans ((congrArg _ hc).symm.trans (e₂.trans (e₃.trans hy)))

/-- Let `T ⟶ S` be a map through `V`, and `t` a geometric point of `T` with the same sections of `A` as `T`. The sections `x e` represent the sections over
`T`, each one once, if and only if they do so over `t`. -/
lemma bijective_iff_of_restrictsBijectively {T : Scheme.{u}} {Λ : T ⟶ S} {k : T ⟶ V.left} (hk : k ≫ V.hom = (Scheme.Etale.top T).hom ≫ Λ) {K : Type u}
    [Field K] (t : Spec (.of K) ⟶ T) (ht : RestrictsBijectively t ((etalePullback Λ).obj A))
    (hτ : (t ≫ k) ≫ V.hom = (Scheme.Etale.top (Spec (.of K))).hom ≫ t ≫ Λ) :
    (Function.Bijective fun e ↦ ((sheafUnitMap Λ A).comp (sheafUnitMap t ((etalePullback Λ).obj A)) (t ≫ Λ) rfl).app (W := V)
      (V := Scheme.Etale.top (Spec (.of K))) (t ≫ k) hτ (x e)) ↔
      Function.Bijective fun e ↦ (sheafUnitMap Λ A).app (W := V) (V := Scheme.Etale.top T) k hk (x e) := by
  let B := (etalePullback Λ).obj A
  have htt : t ≫ (Scheme.Etale.top T).hom = (Scheme.Etale.top (Spec (.of K))).hom ≫ t := (Category.comp_id t).trans (Category.id_comp t).symm
  have hb := (SectionMap.bijective_app_top_iff (isInverseImage_sheafUnitMap t B) htt).2 ht
  have h₁ (e) : ((sheafUnitMap Λ A).comp (sheafUnitMap t B) (t ≫ Λ) rfl).app (W := V) (V := Scheme.Etale.top (Spec (.of K))) (t ≫ k) hτ (x e) =
      (sheafUnitMap t B).app (W := Scheme.Etale.top T) (V := Scheme.Etale.top (Spec (.of K))) t htt
        ((sheafUnitMap Λ A).app (W := V) (V := Scheme.Etale.top T) k hk (x e)) :=
    (sheafUnitMap Λ A).comp_app (V := Scheme.Etale.top T) (N := Scheme.Etale.top (Spec (.of K))) (sheafUnitMap t B) (t ≫ Λ) rfl k hk t htt (t ≫ k) hτ
      rfl (x e)
  rw [funext h₁]
  exact hb.of_comp_iff' _

/-- A map from a strict localization of `S` to a scheme étale over `S` is flat. -/
lemma flat_of_comp_eq_fromSpecStrictLocalization {Ω : Type u} [Field Ω] [IsSepClosed Ω] {ξ : Spec (.of Ω) ⟶ S} {k : Spec ξ.strictLocalization ⟶ V.left}
    (hk : k ≫ V.hom = ξ.fromSpecStrictLocalization) : Flat k := by
  have hVe : Etale V.hom := V.prop
  let a : Spec ξ.strictLocalization ⟶ pullback ξ.fromSpecStrictLocalization V.hom := pullback.lift (𝟙 _) k (by rw [hk, Category.id_comp])
  have ha₁ : a ≫ pullback.fst ξ.fromSpecStrictLocalization V.hom = 𝟙 _ := pullback.lift_fst _ _ _
  have ha₂ : a ≫ pullback.snd ξ.fromSpecStrictLocalization V.hom = k := pullback.lift_snd _ _ _
  have hae : Etale a := by
    have h₁ : Etale (a ≫ pullback.fst ξ.fromSpecStrictLocalization V.hom) := by rw [ha₁]; infer_instance
    exact Etale.of_comp a (pullback.fst ξ.fromSpecStrictLocalization V.hom)
  have hkw : WeaklyEtale k := by
    rw [← ha₂]
    infer_instance
  infer_instance

/-- A specialization of a good point is good, if the specialization maps of `A` are bijective. -/
theorem IsGoodAt.of_specializes (hsp : IsConstantAlongSpecializations A) {η p : V.left} (h : η ⤳ p) (hη : IsGoodAt x η) : IsGoodAt x p := by
  have hVe : Etale V.hom := V.prop
  let ζ := geometricPointAt V.left p
  have hζ : ζ (closedPoint _) = p := (ζ.apply_eq_imagePoint _).trans (imagePoint_geometricPointAt p)
  let ξ := ζ ≫ V.hom
  let Λ := ξ.fromSpecStrictLocalization
  let c := ξ.toSpecStrictLocalization
  let pt : (Scheme.pointSmallEtale ξ).fiber.obj V := Over.homMk ζ rfl
  let k : Spec ξ.strictLocalization ⟶ V.left := ξ.etaleNbhdHom V pt
  have hkΛ : k ≫ V.hom = Λ := ξ.etaleNbhdHom_comp_hom V pt
  have hck : c ≫ k = ζ := ξ.toSpecStrictLocalization_etaleNbhdHom V pt
  have hk : k ≫ V.hom = (Scheme.Etale.top (Spec ξ.strictLocalization)).hom ≫ Λ := hkΛ.trans (Category.id_comp _).symm
  have hkf := flat_of_comp_eq_fromSpecStrictLocalization hkΛ
  have hcl : k (closedPoint ξ.strictLocalization) = p := by
    have h₁ : c (closedPoint _) = closedPoint ξ.strictLocalization := ξ.toSpecStrictLocalization_apply _
    rw [← h₁, ← Scheme.Hom.comp_apply, hck, hζ]
  obtain ⟨t', -, ht'⟩ := ExposeI.exists_specializes_of_flat_stalkMap k (x := closedPoint ξ.strictLocalization) (Flat.stalkMap k _) (y := η)
    (hcl.symm ▸ h)
  let t := geometricPointAt (Spec ξ.strictLocalization) t'
  have ht : (t ≫ k) (closedPoint _) = η := by
    rw [Scheme.Hom.comp_apply, ← ht']
    exact congrArg k ((t.apply_eq_imagePoint _).trans (imagePoint_geometricPointAt t'))
  let B := (etalePullback Λ).obj A
  have hcomp {K : Type u} [Field K] (t : Spec (.of K) ⟶ Spec ξ.strictLocalization) :
      (t ≫ k) ≫ V.hom = (Scheme.Etale.top (Spec (.of K))).hom ≫ t ≫ Λ := by
    rw [Category.assoc, hkΛ]
    exact (Category.id_comp _).symm
  have H {K : Type u} [Field K] (t : Spec (.of K) ⟶ Spec ξ.strictLocalization) :
      ((sheafUnitMap Λ A).comp (sheafUnitMap t B) (t ≫ Λ) rfl).IsInverseImage :=
    (isInverseImage_sheafUnitMap Λ A).comp (isInverseImage_sheafUnitMap t B) (t ≫ Λ) rfl
  have h₁ := (bijective_iff_of_restrictsBijectively (x := x) hk t (hsp _ ξ _ t) (hcomp t)).1
    (bijective_of_isGoodAt (H t) (t ≫ k) (hcomp t) (ht.symm ▸ hη))
  have h₂ := (bijective_iff_of_restrictsBijectively (x := x) hk c (hsp _ ξ _ c) (hcomp c)).2 h₁
  exact isGoodAt_of_bijective (H c) (c ≫ k) (hcomp c) h₂ (by rw [hck, hζ])

end Good

section Main

/-- **SGA 4 IX 2.13, in the form used in XIII 4.7**: let `S` be locally noetherian, and `A` a sheaf of sets on `S` whose fibres are finite and whose
specialization maps are bijective. Then `A` is locally constant, with finite values. (It is not asked that `A` is constructible.) -/
theorem isLocallyConstantFiniteSheaf_of_finite_fibres [IsLocallyNoetherian S] (hsp : IsConstantAlongSpecializations A)
    (hfin : ∀ (Ω : Type u) [Field Ω] [IsAlgClosed Ω] (ξ : Spec (.of Ω) ⟶ S),
      Finite (((etalePullback ξ).obj A).obj.obj (op (Scheme.Etale.top (Spec (.of Ω)))))) : IsLocallyConstantFiniteSheaf A := by
  intro s₀
  let ξ := geometricPointAt S s₀
  have hξ : ξ.imagePoint = s₀ := imagePoint_geometricPointAt s₀
  let Λ := ξ.fromSpecStrictLocalization
  let B := (etalePullback Λ).obj A
  let E := B.obj.obj (op (Scheme.Etale.top (Spec ξ.strictLocalization)))
  let c := ξ.toSpecStrictLocalization
  have hcΛ : c ≫ Λ = ξ := ξ.toSpecStrictLocalization_fromSpecStrictLocalization
  -- the stalk is finite
  have hE : Finite E := by
    have h₁ := hfin _ ξ
    let i : (etalePullback c).obj B ≅ (etalePullback ξ).obj A := (Scheme.etalePullbackComp c Λ).app A ≪≫ eqToIso (by rw [hcΛ])
    have h₂ : Finite (((etalePullback c).obj B).obj.obj (op (Scheme.Etale.top (Spec (.of _))))) :=
      Finite.of_injective _ (RestrictsBijectively.bijective_hom_app i (op (Scheme.Etale.top (Spec (.of _))))).1
    exact Finite.of_injective _ (hsp _ ξ _ c).1
  -- the sections come from a neighbourhood
  obtain ⟨l, -, x, hx⟩ := exists_nbhd_family_app_eq (A := A) ξ (Scheme.Etale.top S) (Over.homMk ξ (Category.comp_id ξ))
  let V : S.Etale := l.nbhd
  have hVe : Etale V.hom := V.prop
  have hVa : IsAffine V.left := inferInstanceAs (IsAffine l.nbhd.left)
  let k : Spec ξ.strictLocalization ⟶ V.left := ξ.etaleNbhdHom l.nbhd l.point
  have hkΛ : k ≫ V.hom = Λ := ξ.etaleNbhdHom_comp_hom _ _
  have hk : k ≫ V.hom = (Scheme.Etale.top (Spec ξ.strictLocalization)).hom ≫ Λ := hkΛ.trans (Category.id_comp _).symm
  let v₀ : V.left := l.point.left (closedPoint _)
  have hv₀ : k (closedPoint ξ.strictLocalization) = v₀ := by
    have h₁ : c (closedPoint _) = closedPoint ξ.strictLocalization := ξ.toSpecStrictLocalization_apply _
    have h₂ : c ≫ k = l.point.left := ξ.toSpecStrictLocalization_etaleNbhdHom _ _
    rw [← h₁, ← Scheme.Hom.comp_apply, h₂]
    rfl
  -- the generizations of the base point are good
  have hkf := flat_of_comp_eq_fromSpecStrictLocalization hkΛ
  have hgen {η : V.left} (h : η ⤳ v₀) : IsGoodAt x η := by
    obtain ⟨t', -, ht'⟩ := ExposeI.exists_specializes_of_flat_stalkMap k (x := closedPoint ξ.strictLocalization) (Flat.stalkMap k _) (y := η)
      (hv₀.symm ▸ h)
    let t := geometricPointAt (Spec ξ.strictLocalization) t'
    refine isGoodAt_of_restrictsBijectively hk hx t (hsp _ ξ _ t) ?_
    rw [Scheme.Hom.comp_apply, ← ht']
    exact congrArg k ((t.apply_eq_imagePoint _).trans (imagePoint_geometricPointAt t'))
  -- the irreducible components through the base point
  have hVn : IsLocallyNoetherian V.left := LocallyOfFiniteType.isLocallyNoetherian (show V.left ⟶ S from V.hom)
  have hVN : IsNoetherian V.left := { toIsLocallyNoetherian := hVn, toCompactSpace := inferInstance }
  have hfinc : (irreducibleComponents V.left).Finite := NoetherianSpace.finite_irreducibleComponents
  let Z : Set V.left := ⋃₀ {Y ∈ irreducibleComponents V.left | v₀ ∉ Y}
  have hZ : IsClosed Z := (hfinc.subset fun _ h ↦ h.1).isClosed_sUnion fun Y h ↦ isClosed_of_mem_irreducibleComponents Y h.1
  let O : V.left.Opens := ⟨Zᶜ, hZ.isOpen_compl⟩
  have hvO : v₀ ∈ O := fun h ↦ by
    obtain ⟨Y, hY, hv⟩ := h
    exact hY.2 hv
  have hall (p : V.left) (hp : p ∈ O) : IsGoodAt x p := by
    let Y := irreducibleComponent p
    have hY : Y ∈ irreducibleComponents V.left := irreducibleComponent_mem_irreducibleComponents p
    have hv : v₀ ∈ Y := by
      by_contra h
      exact hp ⟨Y, ⟨hY, h⟩, mem_irreducibleComponent⟩
    have hirr : IsIrreducible Y := isIrreducible_irreducibleComponent
    obtain ⟨η, hη⟩ := QuasiSober.sober hirr isClosed_irreducibleComponent
    have h₁ (y : V.left) (hy : y ∈ Y) : η ⤳ y := hη.specializes hy
    exact IsGoodAt.of_specializes hsp (h₁ p mem_irreducibleComponent) (hgen (h₁ v₀ hv))
  obtain ⟨iso⟩ := nonempty_iso_constantSheaf_of_forall_isGoodAt (x := x) (v := O.ι ≫ V.hom)
    (MorphismProperty.Over.homMk O.ι rfl : Scheme.Etale.mk (O.ι ≫ V.hom) ⟶ V) fun p ↦ hall _ p.2
  refine ⟨O, O.ι ≫ V.hom, inferInstance, ⟨v₀, hvO⟩, ?_, E, hE, ⟨iso⟩⟩
  have h₁ : l.point.left ≫ V.hom = ξ := Over.w l.point
  refine (Scheme.Hom.comp_apply O.ι V.hom _).trans ((Scheme.Hom.comp_apply l.point.left V.hom (closedPoint _)).symm.trans ?_)
  rw [h₁]
  exact (ξ.apply_eq_imagePoint _).trans hξ

end Main

end SGA.SGA1.ExposeXIII
