/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.Etale.SectionMapRestrict
import SGA.Foundations.Etale.TorsorPushforward
import SGA.SGA1.ExposeXIII.TameHomSheafFromBase
import SGA.SGA1.ExposeXIII.ZeroAcyclicFlat

/-!
# Torsors which come from the base

Let `f : X ⟶ S` be flat, quasi-compact and quasi-separated, locally `0`-acyclic, with connected geometric fibres, and `S` quasi-compact and quasi-separated. Let `F` be a sheaf
of groups on `S`, and `F'` its inverse image on `X`. A torsor under `F'` which is trivial on the geometric fibres of `f` is the inverse image of a torsor under `F`
(`exists_torsor_of_trivial_fibres`). This is the step "from the fibres to the morphism" in SGA 4 XV 1.16, for sheaves of groups.

The proof is XV 1.15 for the sheaf of sets given by the torsor.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry Opposite
open AlgebraicGeometry.Scheme (SectionMap ConstantValue etalePullback etalePushforward etalePullbackTorsor)

-- See the comment in `SGA.Foundations.Etale.Functoriality`.
set_option backward.isDefEq.respectTransparency false

namespace SGA.SGA1.ExposeXIII

variable {X S : Scheme.{u}} {f : X ⟶ S} {F : S.Etaleᵒᵖ ⥤ GrpCat.{u}} (hF : Presieve.IsSheaf S.smallEtaleTopology (F ⋙ forget GrpCat))
  {F' : X.Etaleᵒᵖ ⥤ GrpCat.{u}} (hF' : Presieve.IsSheaf X.smallEtaleTopology (F' ⋙ forget GrpCat))
  {Φ : SectionMap f (F ⋙ forget GrpCat) (F' ⋙ forget GrpCat)} (HΦ : Φ.IsInverseImage) (hΦ : Φ.IsGroupMap)

include hF hF' HΦ in
/-- If `f` is `0`-acyclic, a sheaf of groups on `S` and its inverse image on `X` have the same sections over `W` and `X ×_S W`. -/
lemma bijective_family_of_isZeroAcyclic (hf : IsZeroAcyclic f) (W : S.Etale) : Function.Bijective (Φ.family W) := by
  have hW : Etale W.hom := W.prop
  have hW' : Etale ((Scheme.Etale.pullback f).obj W).hom := ((Scheme.Etale.pullback f).obj W).prop
  have hu : IsIso ((Scheme.etaleAdjunction f).unit.app (groupSheaf hF)) := hf (groupSheaf hF)
  have h₁ : Function.Bijective (Scheme.etaleUnitApp f (groupSheaf hF) W) :=
    Scheme.RestrictsBijectively.bijective_hom_app (asIso ((Scheme.etaleAdjunction f).unit.app (groupSheaf hF))) (op W)
  have he : (SectionMap.unitSheaf f (groupSheaf hF)).app (W := W) (V := (Scheme.Etale.pullback f).obj W) (pullback.fst W.hom f) pullback.condition =
      Scheme.etaleUnitApp f (groupSheaf hF) W :=
    funext fun t => SectionMap.ofFamily_app_fst (Scheme.etaleUnitApp f (groupSheaf hF)) (Scheme.isInverseImageMap_unit f (groupSheaf hF)).naturality W t
  rw [← he] at h₁
  have h₂ := (SectionMap.bijective_app_iff (SectionMap.isInverseImage_unitSheaf f (groupSheaf hF)) (W := W) (V := (Scheme.Etale.pullback f).obj W)
    (pullback.fst W.hom f) pullback.condition).1 h₁
  exact (SectionMap.bijective_app_iff (A := groupSheaf hF) (A' := groupSheaf hF') HΦ (W := W) (V := (Scheme.Etale.pullback f).obj W)
    (pullback.fst W.hom f) pullback.condition).2 h₂

include hF hF' HΦ in
/-- A torsor which is trivial on the geometric fibres is constant on the geometric fibres, as a sheaf of sets. -/
lemma isFibrewiseConstant_of_trivial_fibres (P' : Torsor X.smallEtaleTopology F')
    (htriv : ∀ (K : Type u) [Field K] [IsSepClosed K] (s : Spec (.of K) ⟶ S),
      Nonempty (((etalePullback (pullback.fst f s)).obj P'.toSheaf).obj.obj (op (Scheme.Etale.top (pullback f s))))) : IsFibrewiseConstant f P'.toSheaf := by
  intro K _ _ s
  obtain ⟨σ⟩ := htriv K s
  let c := pullback.fst f s
  let B := (etalePullback c).obj P'.toSheaf
  let t (U : (pullback f s).Etale) : U ⟶ Scheme.Etale.top (pullback f s) := (Scheme.Etale.isTerminalTop (pullback f s)).from U
  obtain ⟨i⟩ := nonempty_etalePullback_torsor_iso (c := c) (Q := P') hF' (fun U => B.obj.map (t U.unop).op σ) fun U V a => by
    rw [← Functor.map_comp_apply]
    exact congrArg (fun q : V.unop ⟶ Scheme.Etale.top (pullback f s) => B.obj.map q.op σ)
      ((Scheme.Etale.isTerminalTop (pullback f s)).hom_ext (a.unop ≫ t U.unop) (t V.unop))
  obtain ⟨E, ⟨κ⟩⟩ := isFibrewiseConstant_etalePullback (f := f) (groupSheaf hF) K s
  have hiso : IsIso (SectionMap.IsInverseImage.isInverseImageMap (A := (groupSheaf hF).obj) (A' := (groupSheaf hF').obj) HΦ).toHom := inferInstance
  let e : (etalePullback f).obj (groupSheaf hF) ≅ groupSheaf hF' :=
    asIso (SectionMap.IsInverseImage.isInverseImageMap (A := (groupSheaf hF).obj) (A' := (groupSheaf hF').obj) HΦ).toHom
  exact ⟨E, ⟨constantValueOfIso ((etalePullback c).mapIso e ≪≫ i.symm) κ⟩⟩

include hF hF' HΦ hΦ in
/-- **From the fibres to the morphism** (SGA 4 XV 1.16, for sheaves of groups): let `f : X ⟶ S` be flat, quasi-compact and quasi-separated, locally `0`-acyclic, with connected
geometric fibres, and `S` quasi-compact and quasi-separated. Let `F` be a sheaf of groups on `S` and `F'` its inverse image on `X`. Every torsor under `F'` which has a section
on each geometric fibre is the inverse image of a torsor under `F`. (SGA does not suppose that `f` is flat. The geometric points have values in any separably closed field.) -/
theorem exists_torsor_of_trivial_fibres [Flat f] [QuasiCompact f] [QuasiSeparated f] [CompactSpace S] [QuasiSeparatedSpace S] (hf : f.IsLocallyZeroAcyclic)
    (hconn : ∀ (K : Type u) [Field K] [IsSepClosed K] (s : Spec (.of K) ⟶ S), ConnectedSpace ↥(pullback f s)) (P' : Torsor X.smallEtaleTopology F')
    (htriv : ∀ (K : Type u) [Field K] [IsSepClosed K] (s : Spec (.of K) ⟶ S),
      Nonempty (((etalePullback (pullback.fst f s)).obj P'.toSheaf).obj.obj (op (Scheme.Etale.top (pullback f s))))) :
    ∃ (P : Torsor S.smallEtaleTopology F) (Θ : SectionMap f P.obj P'.obj), Φ.IsEquivariant Θ := by
  have hb := bijective_family_of_isZeroAcyclic hF hF' HΦ (isZeroAcyclic_of_connected_fibres hconn)
  have hsurj := surjective_of_connected_fibres hconn
  have hpush := isInverseImage_pushMap_of_isLocallyZeroAcyclic hf hconn (isFibrewiseConstant_of_trivial_fibres hF hF' HΦ P' htriv)
  -- the group is the direct image
  let ι : F ≅ (Scheme.Etale.pullback f).op ⋙ F' := NatIso.ofComponents (fun W =>
      (MulEquiv.ofBijective (hΦ.hom W.unop) (hb W.unop)).toGrpIso) fun {W W'} a => by
    ext g
    exact (Φ.family_naturality a.unop g).symm
  -- the torsor has sections locally on `S`
  have hP : P'.IsLocallyTrivialAlong S.smallEtaleTopology (Scheme.Etale.pullback f) := fun T =>
    (Scheme.mem_smallEtaleTopology_iff _ _).2 fun t => by
      obtain ⟨x, hx⟩ := hsurj.surj (T.hom t)
      obtain ⟨R, hR, hne⟩ := P'.locallyNonempty (Scheme.Etale.top X)
      obtain ⟨V, a, v, ha, hv⟩ := (Scheme.mem_smallEtaleTopology_iff _ _).1 hR x
      obtain ⟨y⟩ := hne a ha
      obtain ⟨V', b, W, k, hk, z, ⟨v', hv'⟩, -⟩ := hpush.exists_local V y v
      have hVx : V.hom v = x := by
        have h₁ : a.left ≫ (Scheme.Etale.top X).hom = V.hom := MorphismProperty.Over.w a
        rw [← h₁]
        exact (Scheme.Hom.comp_apply _ _ _).trans hv
      have hW : W.hom (k v') = T.hom t := by
        have h₁ : b.left ≫ V.hom = V'.hom := MorphismProperty.Over.w b
        have h₂ : W.hom (k v') = f (V'.hom v') :=
          (Scheme.Hom.comp_apply k W.hom v').symm.trans (congr($hk v').trans (Scheme.Hom.comp_apply V'.hom f v'))
        have h₃ : V'.hom v' = V.hom (b.left v') := congr($h₁ v').symm.trans (Scheme.Hom.comp_apply b.left V.hom v')
        exact h₂.trans ((congrArg f (h₃.trans ((congrArg V.hom hv').trans hVx))).trans hx)
      obtain ⟨q, hq, -⟩ := Scheme.Pullback.exists_preimage_pullback (f := T.hom) (g := W.hom) t (k v') hW.symm
      let z' : P'.obj.obj (op ((Scheme.Etale.pullback f).obj W)) := z
      exact ⟨Scheme.Etale.fibreProd T W, Scheme.Etale.fibreFst T W, q, ⟨P'.obj.map ((Scheme.Etale.pullback f).map (Scheme.Etale.fibreSnd T W)).op z'⟩, hq⟩
  let P := P'.pushforward (Scheme.Etale.pullback f) ι hP
  let Θ : SectionMap f P.obj P'.obj := SectionMap.ofFamily (A := P.obj) (A' := P'.obj) (fun W x => x) fun W W' a x => rfl
  refine ⟨P, Θ, fun W V k hk g x => ?_⟩
  refine (P'.map_smul' (Scheme.Etale.toPullback k hk).op (hΦ.hom W g) _).trans ?_
  exact congrArg (· • Θ.app k hk x) (Φ.map_family (Scheme.Etale.toPullback k hk) k hk (Scheme.Etale.toPullback_left_fst k hk) g)

end SGA.SGA1.ExposeXIII
