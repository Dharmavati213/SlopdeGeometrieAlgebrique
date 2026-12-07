/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.NormalizationFiniteEtale
import SGA.SGA1.ExposeXIII.TamePushforwardLocallyConstant
import SGA.SGA1.ExposeXIII.TameR1Constructible
import SGA.SGA1.ExposeXIII.TameR1LocallyConstant
import SGA.SGA1.ExposeXIII.TorsorClassesFinite

/-!
# SGA 1, Exposé XIII, 2.9: finitely many torsors on the complement of a divisor

Let `X` be proper and smooth over an algebraically closed field, and `U` the complement of a divisor with normal crossings. Let `F` be a locally constant
sheaf of finite groups on `U`, tame and prime to the characteristic. Then there are finitely many torsors under `F`, up to isomorphism
(`finite_H1_of_isNormalCrossingsSupport`). SGA gets this from the finiteness of direct images by proper maps (appendix II).

The proof:

* Two torsors have the same local type (`SameLocalType`) if they are isomorphic locally on `X`. There are finitely many local types, because `R¹_tame` is constructible
  (2.4 2)), so that it has finitely many sections (`finite_sections_of_isEtaleLocallyConstructible`).
* Let `V ⟶ U` be étale, and suppose that `F` is constant and a torsor `P₀` is trivial on `V`. On `V`, a torsor of the same local type as `P₀` is trivial locally on the
  normalization of `X` in `V`. This scheme is proper, so there are finitely many such torsors on `V` (`SameLocalType.finite_restrict`).
* So the torsors of the same local type as `P₀` are in finitely many sets, where each set becomes trivial on one étale covering of `U`. Each set is finite.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry Opposite TopologicalSpace
open AlgebraicGeometry.Scheme (ConstantGroup locConstGroup locConstConstantGroup isSheaf_locConstGroup etalePullback etalePullbackComp etalePullbackIsoRestrict
  etaleRestrictTorsor IsLocallyConstantFiniteSheaf IsConstructibleSheaf section_eq_of_local)

-- See the comment in `SGA.Foundations.Etale.Functoriality`.
set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace SGA.SGA1.ExposeXIII

section Sections

/-- A set is finite, if it has a map with finite image and finite fibres. -/
lemma finite_of_finite_fibres {α β : Type*} (f : α → β) (hf : (Set.range f).Finite) (h : ∀ a, {a' | f a' = f a}.Finite) : Finite α := by
  have : Finite (Set.range f) := hf
  have hb (b : Set.range f) : Finite {a // Set.rangeFactorization f a = b} := by
    obtain ⟨_, a, rfl⟩ := b
    exact (h a).subset fun a' ha' ↦ congrArg Subtype.val ha'
  exact Finite.of_equiv _ (Equiv.sigmaFiberEquiv (Set.rangeFactorization f))

/-- A constructible sheaf has finitely many sections on a noetherian scheme. -/
theorem finite_sections_of_isConstructibleSheaf {X : Scheme.{u}} [IsNoetherian X] {B : Sheaf X.smallEtaleTopology (Type u)}
    (hB : IsConstructibleSheaf B) : Finite (B.obj.obj (op (Scheme.Etale.top X))) := by
  obtain ⟨n, Z, i, hi, -, -, hcov, hlc⟩ := hB
  have hZn (j : Fin n) : NoetherianSpace (Z j) := (i j).isEmbedding.isInducing.noetherianSpace
  let top (j : Fin n) := Scheme.Etale.top (Z j)
  have hg (j) : i j ≫ (Scheme.Etale.top X).hom = (top j).hom ≫ i j := (Category.comp_id _).trans (Category.id_comp _).symm
  have hfin (j) : Finite (((etalePullback (i j)).obj B).obj.obj (op (top j))) := finite_sections_of_noetherianSpace (hlc j)
  let Φ (a : B.obj.obj (op (Scheme.Etale.top X))) (j : Fin n) : ((etalePullback (i j)).obj B).obj.obj (op (top j)) :=
    (sheafUnitMap (i j) B).app (W := Scheme.Etale.top X) (V := top j) (i j) (hg j) a
  refine Finite.of_injective Φ fun a b hab ↦ section_eq_of_local B fun y ↦ ?_
  have h₁ : y ∈ ⋃ j, Set.range (i j) := hcov ▸ Set.mem_univ y
  obtain ⟨j, z, hz⟩ := Set.mem_iUnion.1 h₁
  obtain ⟨W', c, y', hy', hc'⟩ := (isInverseImage_sheafUnitMap (i j) B).eq_local _ a b (top j) (i j) (hg j) (congrFun hab j) z
  exact ⟨W', c, y', hy'.trans hz, hc'⟩

/-- A sheaf which is constructible locally for the étale topology has finitely many sections on a noetherian scheme. -/
theorem finite_sections_of_isEtaleLocallyConstructible {X : Scheme.{u}} [IsNoetherian X] {B : Sheaf X.smallEtaleTopology (Type u)}
    (hB : IsEtaleLocallyConstructible B) : Finite (B.obj.obj (op (Scheme.Etale.top X))) := by
  -- affine étale neighbourhoods
  have hloc (x : X) : ∃ (W : Scheme.{u}) (e : W ⟶ X) (_ : Etale e) (_ : IsAffine W), x ∈ Set.range e ∧ IsConstructibleSheaf ((etalePullback e).obj B) := by
    obtain ⟨S₁, e, he, ⟨s, hs⟩, hc⟩ := hB x
    obtain ⟨O, hO, hsO, -⟩ := exists_isAffineOpen_mem_and_subset (x := s) (U := ⊤) trivial
    refine ⟨O, O.ι ≫ e, inferInstance, hO, ⟨⟨s, hsO⟩, (Scheme.Hom.comp_apply _ _ _).trans hs⟩, ?_⟩
    exact (isConstructibleSheaf_etalePullback O.ι hc).of_iso ((etalePullbackComp O.ι e).app B)
  choose W e he hW hx hc using hloc
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover (fun x : X ↦ Set.range (e x)) (fun x ↦ (e x).isOpenMap.isOpen_range)
    fun x _ ↦ Set.mem_iUnion.2 ⟨x, hx x⟩
  let top (x : X) := Scheme.Etale.top (W x)
  have he' (x : X) : e x ≫ (Scheme.Etale.top X).hom = (top x).hom ≫ e x := (Category.comp_id _).trans (Category.id_comp _).symm
  have hfin (x : X) : Finite (((etalePullback (e x)).obj B).obj.obj (op (top x))) := by
    have h₁ : Etale (e x) := he x
    have h₀ : LocallyOfFiniteType (e x) := (locallyQuasiFinite_of_etale (e x)).1
    have hXn : IsLocallyNoetherian X := AlgebraicGeometry.IsNoetherian.toIsLocallyNoetherian
    have h₂ : IsLocallyNoetherian (W x) := @LocallyOfFiniteType.isLocallyNoetherian _ _ (e x) h₀ hXn
    have h₃ : IsNoetherian (W x) := { }
    exact finite_sections_of_isConstructibleSheaf (hc x)
  let Φ (a : B.obj.obj (op (Scheme.Etale.top X))) (x : s) : ((etalePullback (e x)).obj B).obj.obj (op (top x)) :=
    (sheafUnitMap (e x) B).app (W := Scheme.Etale.top X) (V := top x) (e x) (he' x) a
  refine Finite.of_injective Φ fun a b hab ↦ section_eq_of_local B fun y ↦ ?_
  obtain ⟨x, hxs⟩ := Set.mem_iUnion.1 (hs (Set.mem_univ y))
  obtain ⟨hxs, w, hw⟩ := Set.mem_iUnion.1 hxs
  obtain ⟨W', c, y', hy', hc'⟩ := (isInverseImage_sheafUnitMap (e x) B).eq_local _ a b (top x) (e x) (he' x) (congrFun hab ⟨x, hxs⟩) w
  exact ⟨W', c, y', hy'.trans hw, hc'⟩

end Sections

section LocalType

variable {X : Scheme.{u}} {U : X.Opens} {F : (U : Scheme.{u}).Etaleᵒᵖ ⥤ GrpCat.{u}}

/-- Two torsors on `U` have the same local type: locally on `X`, the first one has a section where the second one has a section. -/
def SameLocalType (P Q : Torsor (U : Scheme.{u}).smallEtaleTopology F) : Prop :=
  ∀ x : X, ∃ (W : Scheme.{u}) (v : W ⟶ X) (_ : Etale v), x ∈ Set.range v ∧ ∀ (E : (U : Scheme.{u}).Etale) (m : E.left ⟶ W), m ≫ v = E.hom ≫ U.ι →
    Nonempty (Q.obj.obj (op E)) → Nonempty (P.obj.obj (op E))

/-- The torsor on `U`, as a torsor over the final object of the étale site of `X`. -/
def toR1Torsor (P : Torsor (U : Scheme.{u}).smallEtaleTopology F) : R1Torsor U.ι F (Scheme.Etale.top X) :=
  etaleRestrictTorsor (overProj U.ι (Scheme.Etale.top X)) P

/-- Torsors which have the same class in `R¹` have the same local type. -/
lemma sameLocalType_of_class_eq (hF : Presieve.IsSheaf (U : Scheme.{u}).smallEtaleTopology (F ⋙ forget GrpCat))
    {P Q : Torsor (U : Scheme.{u}).smallEtaleTopology F}
    (h : directImageR1Class U.ι hF (Scheme.Etale.top X) (toR1Torsor P) = directImageR1Class U.ι hF (Scheme.Etale.top X) (toR1Torsor Q)) : SameLocalType P Q := by
  intro x
  obtain ⟨W, v, hv, hx, ⟨φ⟩⟩ := (isDirectImageR1_directImageR1 U.ι hF).eq_local (Scheme.Etale.top X) _ _ h x
  refine ⟨W, v, hv, hx, fun E m hm ⟨q⟩ ↦ ?_⟩
  -- `E` as an étale scheme over `U ×_X W`
  let O := overEtale U.ι (Scheme.Etale.top X)
  let π := overBase U.ι (Scheme.Etale.top X)
  let ρ := overProj U.ι (Scheme.Etale.top X)
  let k : E.left ⟶ O := pullback.lift (E.hom ≫ U.ι) E.hom (Category.comp_id _)
  have hk₁ : k ≫ π = E.hom ≫ U.ι := pullback.lift_fst _ _ _
  have hk₂ : k ≫ ρ = E.hom := pullback.lift_snd _ _ _
  let T := pullback π v
  let l : E.left ⟶ T := pullback.lift k m (hk₁.trans hm.symm)
  have hl : l ≫ pullback.fst π v = k := pullback.lift_fst _ _ _
  have hρ : Etale ρ := etale_overProj U.ι (Scheme.Etale.top X)
  have hfst : Etale (pullback.fst π v) := inferInstance
  have hle : Etale l := by
    have h₁ : Etale (l ≫ pullback.fst π v ≫ ρ) := by
      rw [reassoc_of% hl, hk₂]
      exact E.prop
    exact Etale.of_comp _ (pullback.fst π v ≫ ρ)
  let E' : T.Etale := Scheme.Etale.mk l
  let E₀ : (U : Scheme.{u}).Etale := (Scheme.Etale.map ρ).obj ((Scheme.Etale.map (pullback.fst π v)).obj E')
  have hE : E₀.hom = E.hom := by
    change (l ≫ pullback.fst π v) ≫ ρ = E.hom
    rw [hl, hk₂]
  let a : E₀ ⟶ E := MorphismProperty.Over.homMk (𝟙 E.left) ((Category.id_comp _).trans hE.symm)
  let b : E ⟶ E₀ := MorphismProperty.Over.homMk (𝟙 E.left) ((Category.id_comp _).trans hE)
  let q' : (etaleRestrictTorsor (pullback.fst π v) (toR1Torsor Q)).obj.obj (op E') := Q.obj.map a.op q
  let r : P.obj.obj (op E₀) := φ.inv.hom.app (op E') q'
  exact ⟨P.obj.map b.op r⟩

/-- Let `V ⟶ N ⟶ X` be a factorization of `V ⟶ U ⟶ X`. A torsor of the same local type as a torsor which is trivial on `V`, is trivial on `V` locally on `N`. -/
lemma SameLocalType.isTrivialAlong {P Q : Torsor (U : Scheme.{u}).smallEtaleTopology F} (h : SameLocalType P Q) {V N : Scheme.{u}} (a : V ⟶ (U : Scheme.{u})) [Etale a]
    (t : V ⟶ N) (n : N ⟶ X) (htn : t ≫ n = a ≫ U.ι) (hQ : Nonempty (Q.obj.obj (op (Scheme.Etale.mk a)))) :
    IsTrivialAlong t (etaleRestrictTorsor a P) := by
  intro y
  obtain ⟨W, v, hv, ⟨w, hw⟩, hW⟩ := h (n y)
  obtain ⟨z, hz, -⟩ := Scheme.Pullback.exists_preimage_pullback (f := n) (g := v) y w hw.symm
  let W' : N.Etale := Scheme.Etale.mk (pullback.fst n v)
  refine ⟨W', z, hz, ?_⟩
  -- the part of `V` over `W'`
  let V' := (Scheme.Etale.pullback t).obj W'
  let E : (U : Scheme.{u}).Etale := (Scheme.Etale.map a).obj V'
  let m : E.left ⟶ W := pullback.fst W'.hom t ≫ pullback.snd n v
  have hm : m ≫ v = E.hom ≫ U.ι := by
    change (pullback.fst (pullback.fst n v) t ≫ pullback.snd n v) ≫ v = (pullback.snd (pullback.fst n v) t ≫ a) ≫ U.ι
    rw [Category.assoc, Category.assoc, ← pullback.condition, pullback.condition_assoc, htn]
  obtain ⟨q⟩ := hQ
  let b : E ⟶ Scheme.Etale.mk a := MorphismProperty.Over.homMk V'.hom rfl
  exact hW E m hm ⟨Q.obj.map b.op q⟩

end LocalType

section Restrict

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Scheme.{u}} [IsIntegral X] (p : X ⟶ Spec (.of k)) [IsProper p]

include p in
/-- The torsors under the direct image of a constant group on the normalization are finitely many. -/
theorem finite_H1_normalization {V : Scheme.{u}} [IsIntegral V] (τ : V ⟶ X) [Etale τ] [QuasiCompact τ] [QuasiSeparated τ] {G : V.Etaleᵒᵖ ⥤ GrpCat.{u}}
    (hG : Presieve.IsSheaf V.smallEtaleTopology (G ⋙ forget GrpCat)) {C : Type u} [Group C] [Finite C] (γ : ConstantGroup G C) :
    Finite (H1 τ.normalization.smallEtaleTopology (pushforwardGroup τ.toNormalization G)) := by
  have hfin : IsFinite τ.fromNormalization := isFinite_fromNormalization_of_etale τ p
  have hprop : IsProper (τ.fromNormalization ≫ p) := inferInstance
  have hd : IsDominant τ.toNormalization := inferInstance
  have hpre : PreconnectedSpace τ.normalization := hd.denseRange.preconnectedSpace τ.toNormalization.continuous
  have hconn : ConnectedSpace τ.normalization := { toNonempty := ⟨τ.toNormalization (genericPoint V)⟩ }
  let L := locConstGroup V C
  have hL : Presieve.IsSheaf τ.normalization.smallEtaleTopology (pushforwardGroup τ.toNormalization L ⋙ forget GrpCat) :=
    isSheaf_pushforwardGroup (isSheaf_locConstGroup V C) τ.toNormalization
  obtain ⟨γ'⟩ := Scheme.nonempty_constantGroup_of_isIso_fromNormalization τ.toNormalization C
  have h₁ : Finite (H1 τ.normalization.smallEtaleTopology (pushforwardGroup τ.toNormalization L)) :=
    finite_H1_of_constantGroup γ' hL (τ.fromNormalization ≫ p)
  exact finite_H1_of_iso (Functor.isoWhiskerLeft (Scheme.Etale.pullback τ.toNormalization).op
    (constantGroupIso (locConstConstantGroup V C) γ (isSheaf_locConstGroup V C) hG)) h₁

include p in
/-- Let `V` be étale over `U`, and étale over an integral proper scheme `X` with a map `j` to `X₀`. Suppose that the group is constant and `P₀` is trivial on `V`. Then the
torsors of the same local type as `P₀` have finitely many restrictions to `V`. -/
theorem SameLocalType.finite_restrict {X₀ : Scheme.{u}} {U : X₀.Opens} {F : (U : Scheme.{u}).Etaleᵒᵖ ⥤ GrpCat.{u}}
    (hF : Presieve.IsSheaf (U : Scheme.{u}).smallEtaleTopology (F ⋙ forget GrpCat))
    (P₀ : Torsor (U : Scheme.{u}).smallEtaleTopology F) {V : Scheme.{u}} [IsIntegral V] (a : V ⟶ (U : Scheme.{u})) [Etale a] (j : X ⟶ X₀) (τ : V ⟶ X) [Etale τ]
    (hτ : τ ≫ j = a ≫ U.ι) [QuasiCompact τ] [QuasiSeparated τ] (hP₀ : Nonempty (P₀.obj.obj (op (Scheme.Etale.mk a)))) {C : Type u} [Group C] [Finite C]
    (γ : ConstantGroup (restrictGroup F a) C) :
    {c : H1 V.smallEtaleTopology (restrictGroup F a) | ∃ P : Torsor (U : Scheme.{u}).smallEtaleTopology F, SameLocalType P P₀ ∧
      (show Torsor V.smallEtaleTopology (restrictGroup F a) from etaleRestrictTorsor a P).class = c}.Finite := by
  refine (finite_class_of_pushforward (t := τ.toNormalization) (finite_H1_normalization p τ (isSheaf_restrictGroup hF a) γ)).subset ?_
  rintro c ⟨P, hP, rfl⟩
  exact ⟨_, rfl, hP.isTrivialAlong a τ.toNormalization (τ.fromNormalization ≫ j) (by rw [Scheme.Hom.toNormalization_fromNormalization_assoc, hτ]) hP₀⟩

end Restrict

section Neighbourhood

/-- Near each point, a scheme which is smooth over a field has a quasi-compact open part which is integral. -/
lemma exists_isIntegral_opens {k : Type u} [Field k] {V : Scheme.{u}} (f : V ⟶ Spec (.of k)) [Smooth f] (v : V) :
    ∃ O : V.Opens, v ∈ O ∧ IsIntegral O ∧ IsNoetherian O := by
  obtain ⟨A, hA, hvA, -⟩ := exists_isAffineOpen_mem_and_subset (x := v) (U := ⊤) trivial
  have hAa : IsAffine (A : Scheme.{u}) := hA
  have hVn : IsLocallyNoetherian V := LocallyOfFiniteType.isLocallyNoetherian f
  have hAn : IsNoetherian (A : Scheme.{u}) := { }
  have hlc : LocallyConnectedSpace (A : Scheme.{u}) := ExposeX.locallyConnectedSpace_of_isLocallyNoetherian _
  let v' : (A : Scheme.{u}) := ⟨v, hvA⟩
  let O₁ : (A : Scheme.{u}).Opens := ⟨connectedComponent v', isOpen_connectedComponent⟩
  let O : V.Opens := A.ι ''ᵁ O₁
  let e : (O₁ : Scheme.{u}) ≅ (O : Scheme.{u}) := A.ι.isoImage O₁
  have hc₁ : ConnectedSpace (O₁ : Scheme.{u}) := isConnected_iff_connectedSpace.1 isConnected_connectedComponent
  have hc : ConnectedSpace (O : Scheme.{u}) := e.hom.homeomorph.surjective.connectedSpace e.hom.continuous
  have hOs : Smooth (O.ι ≫ f) := inferInstance
  have hOl : IsLocallyNoetherian (O : Scheme.{u}) := LocallyOfFiniteType.isLocallyNoetherian (O.ι ≫ f)
  have hO₁ : CompactSpace (O₁ : Scheme.{u}) := isCompact_iff_compactSpace.1 (NoetherianSpace.isCompact _)
  have hOc : CompactSpace (O : Scheme.{u}) := e.hom.homeomorph.surjective.compactSpace e.hom.continuous
  refine ⟨O, ⟨v', mem_connectedComponent, rfl⟩, ExposeX.isIntegral_of_isRegularScheme (ExposeX.isRegularScheme_of_smooth k (O.ι ≫ f)), { }⟩

/-- The sections of a locally constant sheaf of finite groups over a quasi-compact étale scheme are finitely many. -/
lemma finite_obj_of_isLocallyConstantFiniteSheaf {X : Scheme.{u}} [IsLocallyNoetherian X] {F : X.Etaleᵒᵖ ⥤ GrpCat.{u}}
    (hF : Presieve.IsSheaf X.smallEtaleTopology (F ⋙ forget GrpCat)) (hFl : IsLocallyConstantFiniteSheaf (groupSheaf hF)) (E : X.Etale)
    (hE : CompactSpace E.left) : Finite (F.obj (op E)) := by
  let e : E.left ⟶ X := E.hom
  have he : Etale e := E.prop
  have h₀ : LocallyOfFiniteType e := (locallyQuasiFinite_of_etale e).1
  have h₁ : IsLocallyNoetherian E.left := @LocallyOfFiniteType.isLocallyNoetherian _ _ e h₀ ‹_›
  have h₂ : IsNoetherian E.left := { }
  have h₃ := finite_sections_of_noetherianSpace ((hFl.etalePullback e).of_iso ((etalePullbackIsoRestrict e).app (groupSheaf hF)))
  let i : (Scheme.Etale.map e).obj (Scheme.Etale.top E.left) ⟶ E := MorphismProperty.Over.homMk (𝟙 E.left) rfl
  let j : E ⟶ (Scheme.Etale.map e).obj (Scheme.Etale.top E.left) := MorphismProperty.Over.homMk (𝟙 E.left) (by
    change 𝟙 E.left ≫ 𝟙 E.left ≫ e = e
    rw [Category.id_comp, Category.id_comp])
  have hji : j ≫ i = 𝟙 E := MorphismProperty.Over.Hom.ext (Category.id_comp _)
  refine @Finite.of_injective _ (F.obj (op ((Scheme.Etale.map e).obj (Scheme.Etale.top E.left)))) h₃ (fun x ↦ F.map i.op x) fun x y h ↦ ?_
  have h₄ (z : F.obj (op E)) : F.map j.op (F.map i.op z) = z := by
    rw [← Functor.map_comp_apply, ← op_comp, hji]
    exact congr($(F.map_id (op E)) z)
  rw [← h₄ x, ← h₄ y]
  exact congrArg (F.map j.op) h

end Neighbourhood

section Charts

variable {X : Scheme.{u}} {F : X.Etaleᵒᵖ ⥤ GrpCat.{u}}

/-- Near each point there is an integral étale scheme on which the group is constant and the torsor is trivial. -/
lemma exists_integral_chart {k : Type u} [Field k] (f : X ⟶ Spec (.of k)) [Smooth f] {x : X} {V₁ : Scheme.{u}} (e₁ : V₁ ⟶ X) [Etale e₁] (hx : x ∈ Set.range e₁)
    {C : Type u} [Group C] (γ : ConstantGroup (restrictGroup F e₁) C) (P : Torsor X.smallEtaleTopology F) :
    ∃ (V : Scheme.{u}) (a : V ⟶ X) (_ : Etale a), IsIntegral V ∧ IsNoetherian V ∧ x ∈ Set.range a ∧ Nonempty (P.obj.obj (op (Scheme.Etale.mk a))) ∧
      Nonempty (ConstantGroup (restrictGroup F a) C) := by
  obtain ⟨v₁, hv₁⟩ := hx
  obtain ⟨W, b, w, ⟨s⟩, hw⟩ := (Scheme.mem_smallEtaleTopology_iff _ _).1 (P.nonemptySieve_mem (Scheme.Etale.top X)) x
  have hb : b.left = W.hom := (Category.comp_id _).symm.trans (MorphismProperty.Over.w b)
  have hW : Etale W.hom := W.prop
  obtain ⟨z, hz, -⟩ := Scheme.Pullback.exists_preimage_pullback (f := e₁) (g := W.hom) v₁ w (hv₁.trans (hw.symm.trans congr($hb w)))
  let T := pullback e₁ W.hom
  let q : T ⟶ V₁ := pullback.fst e₁ W.hom
  have hq : Etale q := inferInstance
  have hsm : Smooth ((q ≫ e₁) ≫ f) := inferInstance
  obtain ⟨O, hzO, hOi, hOn⟩ := exists_isIntegral_opens ((q ≫ e₁) ≫ f) z
  let c : (O : Scheme.{u}) ⟶ V₁ := O.ι ≫ q
  let a : (O : Scheme.{u}) ⟶ X := c ≫ e₁
  let i : Scheme.Etale.mk a ⟶ W := MorphismProperty.Over.homMk (O.ι ≫ pullback.snd e₁ W.hom) (by
    change (O.ι ≫ pullback.snd e₁ W.hom) ≫ W.hom = (O.ι ≫ pullback.fst e₁ W.hom) ≫ e₁
    rw [Category.assoc, Category.assoc, pullback.condition])
  refine ⟨O, a, inferInstance, hOi, hOn, ⟨⟨z, hzO⟩, ?_⟩, ⟨P.obj.map i.op s⟩, ?_⟩
  · exact (congrArg e₁ hz).trans hv₁
  · exact nonempty_constantGroup_of_sectionMap (G := restrictGroup F e₁) (G' := restrictGroup F a)
      ((isInverseImage_idOn a).restrictSource e₁ c rfl) ((isGroupMap_idOn a).restrictSource e₁ c rfl) γ

/-- A torsor which is isomorphic to `P` on `V` has sections where `P` has sections, over étale schemes which go to `V`. -/
lemma nonempty_obj_of_restrict_iso {V : Scheme.{u}} (a : V ⟶ X) [Etale a] {P Q : Torsor X.smallEtaleTopology F}
    (φ : etaleRestrictTorsor a P ≅ etaleRestrictTorsor a Q) (E : X.Etale) (b : E ⟶ Scheme.Etale.mk a) (h : Nonempty (P.obj.obj (op E))) :
    Nonempty (Q.obj.obj (op E)) := by
  obtain ⟨s⟩ := h
  let β : E.left ⟶ V := b.left
  have hβ : β ≫ a = E.hom := MorphismProperty.Over.w b
  have hE : Etale (β ≫ a) := by
    rw [hβ]
    exact E.prop
  have hβe : Etale β := Etale.of_comp β a
  let E' : V.Etale := Scheme.Etale.mk β
  let i : (Scheme.Etale.map a).obj E' ⟶ E := MorphismProperty.Over.homMk (𝟙 E.left) ((Category.id_comp _).trans hβ.symm)
  let j : E ⟶ (Scheme.Etale.map a).obj E' := MorphismProperty.Over.homMk (𝟙 E.left) ((Category.id_comp _).trans hβ)
  let s' : (etaleRestrictTorsor a P).obj.obj (op E') := P.obj.map i.op s
  exact ⟨Q.obj.map j.op (show Q.obj.obj (op ((Scheme.Etale.map a).obj E')) from φ.hom.hom.app (op E') s')⟩

end Charts

section Main

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Scheme.{u}} (p : X ⟶ Spec (.of k)) [IsProper p] [Smooth p] {U : X.Opens}
  (hY : IsNormalCrossingsSupport p (U : Set X)ᶜ) {F : (U : Scheme.{u}).Etaleᵒᵖ ⥤ GrpCat.{u}}
  (hF : Presieve.IsSheaf (U : Scheme.{u}).smallEtaleTopology (F ⋙ forget GrpCat)) (hFl : IsLocallyConstantConstructible (groupSheaf hF))
  (hFt : IsTamelyRamifiedSheaf p (U : Set X)ᶜ U (groupSheaf hF)) (hprime : IsPrimeToResidueChars p (U : Set X)ᶜ U (groupSheaf hF))

include hY hFl hFt hprime in
omit [IsAlgClosed k] [IsProper p] [Smooth p] in
/-- If the group is tame and prime to the characteristic, every torsor is tame. -/
lemma isTameTorsor_toR1Torsor (P : Torsor (U : Scheme.{u}).smallEtaleTopology F) : IsTameTorsor p (U : Set X)ᶜ (toR1Torsor P) := by
  let o := Scheme.Etale.top X
  have hdvr := fun (Ω : Type u) [Field Ω] [IsAlgClosed Ω] (s : Spec (.of Ω) ⟶ Spec (.of k)) (y : ↥(pullback p s))
    (hy : IsMaximalPointOf ((pullback.fst p s) ⁻¹' (U : Set X)ᶜ) y) ↦ normalCrossingsLocalRingStatement p (U : Set X)ᶜ hY Ω s y hy.1 hy.2
  have h₁ := (isTameOn_ι_iff hY).2 (isTamelyRamifiedSheaf_of_torsor hF hdvr hFt hprime P)
  have hi : IsOpenImmersion (overBase U.ι o) := inferInstanceAs (IsOpenImmersion (pullback.fst o.hom U.ι))
  have ho : Etale o.hom := o.prop
  have h₂ := h₁.of_weaklyEtale hY (Scheme.isLocallyConstantFiniteSheaf_torsor hF hFl P) o.hom (overBase U.ι o) (overProj U.ι o) pullback.condition.symm
  exact h₂.of_iso ((etalePullbackIsoRestrict (overProj U.ι o)).app P.toSheaf)

variable (hc : ∀ x : (U : Scheme.{u}), ∃ (V : Scheme.{u}) (e : V ⟶ (U : Scheme.{u})) (_ : Etale e) (C : Type u) (_ : Group C), x ∈ Set.range e ∧ Finite C ∧
  Nonempty (ConstantGroup (restrictGroup F e) C))

include p hF hFl hc in
/-- The torsors of the same local type as a given torsor are finitely many. -/
theorem finite_sameLocalType (P₀ : Torsor (U : Scheme.{u}).smallEtaleTopology F) :
    {c : H1 (U : Scheme.{u}).smallEtaleTopology F | ∃ P : Torsor (U : Scheme.{u}).smallEtaleTopology F, P.class = c ∧ SameLocalType P P₀}.Finite := by
  have hXn : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian p
  have hXc : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace p
  have hXN : IsNoetherian X := { }
  have hUn : IsLocallyNoetherian (U : Scheme.{u}) := inferInstance
  have hUc : CompactSpace (U : Scheme.{u}) := isCompact_iff_compactSpace.1 (NoetherianSpace.isCompact _)
  have hUN : IsNoetherian (U : Scheme.{u}) := { }
  have hUq : QuasiSeparatedSpace (U : Scheme.{u}) := inferInstance
  let A := {c : H1 (U : Scheme.{u}).smallEtaleTopology F | ∃ P : Torsor (U : Scheme.{u}).smallEtaleTopology F, P.class = c ∧ SameLocalType P P₀}
  -- integral étale schemes on which the group is constant and `P₀` is trivial
  have hchart (x : (U : Scheme.{u})) : ∃ (V : Scheme.{u}) (a : V ⟶ (U : Scheme.{u})) (_ : Etale a) (C : Type u) (_ : Group C), IsIntegral V ∧ IsNoetherian V ∧
      x ∈ Set.range a ∧ Nonempty (P₀.obj.obj (op (Scheme.Etale.mk a))) ∧ Finite C ∧ Nonempty (ConstantGroup (restrictGroup F a) C) := by
    obtain ⟨V₁, e₁, _, C, _, hx, hC, ⟨γ⟩⟩ := hc x
    obtain ⟨V, a, ha, hVi, hVn, hxa, hP, hγ⟩ := exists_integral_chart (U.ι ≫ p) e₁ hx γ P₀
    exact ⟨V, a, ha, C, inferInstance, hVi, hVn, hxa, hP, hC, hγ⟩
  choose V a ha C hCg hVi hVn hxa hP₀ hCf hγ using hchart
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover (fun x : (U : Scheme.{u}) ↦ Set.range (a x)) (fun x ↦ (a x).isOpenMap.isOpen_range)
    fun x _ ↦ Set.mem_iUnion.2 ⟨x, hxa x⟩
  choose P hP hPt using fun c : A ↦ c.2
  let R (x : s) (c : A) : H1 (V x).smallEtaleTopology (restrictGroup F (a x)) :=
    (show Torsor (V x).smallEtaleTopology (restrictGroup F (a x)) from etaleRestrictTorsor (a x) (P c)).class
  let Φ (c : A) (x : s) : H1 (V x).smallEtaleTopology (restrictGroup F (a x)) := R x c
  have hR (x : s) : (Set.range (R x)).Finite := by
    have hVx : IsNoetherian (V x) := hVn x
    have hVx' : CompactSpace (V x) := hVx.toCompactSpace
    have hVx'' : IsIntegral (V x) := hVi x
    have hCx : Finite (C x) := hCf x
    -- the connected component of `X` which contains the image of `V x`
    have hlc : LocallyConnectedSpace X := ExposeX.locallyConnectedSpace_of_isLocallyNoetherian X
    let d : V x ⟶ X := a x ≫ U.ι
    let O := ExposeX.componentOpens X (ConnectedComponents.mk (d (genericPoint (V x))))
    have hd : Set.range d ⊆ Set.range O.ι := by
      rw [Scheme.Opens.range_ι]
      rintro _ ⟨v, rfl⟩
      refine ConnectedComponents.coe_eq_coe'.2 ?_
      have h₁ : _root_.IsPreconnected (Set.range d) := isPreconnected_range d.continuous
      exact h₁.subset_connectedComponent ⟨_, rfl⟩ ⟨v, rfl⟩
    let τ : V x ⟶ (O : Scheme.{u}) := IsOpenImmersion.lift O.ι d hd
    have hτ : τ ≫ O.ι = a x ≫ U.ι := IsOpenImmersion.lift_fac _ _ _
    have hτe : Etale τ := by
      have h₁ : Etale (τ ≫ O.ι) := by
        rw [hτ]
        infer_instance
      exact Etale.of_comp τ O.ι
    have hOn : IsLocallyNoetherian (O : Scheme.{u}) := inferInstance
    have hqc : QuasiCompact τ := inferInstance
    have hqs : QuasiSeparated τ := inferInstance
    have hOs : Smooth (O.ι ≫ p) := inferInstance
    have hOc : ConnectedSpace (O : Scheme.{u}) := inferInstanceAs (ConnectedSpace (ExposeX.componentOpens X _))
    have hOi : IsIntegral (O : Scheme.{u}) := ExposeX.isIntegral_of_isRegularScheme (ExposeX.isRegularScheme_of_smooth k (O.ι ≫ p))
    have hOcl : IsClosedImmersion O.ι := inferInstanceAs (IsClosedImmersion (ExposeX.componentOpens X _).ι)
    have hOp : IsProper (O.ι ≫ p) := inferInstance
    refine (SameLocalType.finite_restrict (O.ι ≫ p) hF P₀ (a x) O.ι τ hτ (hP₀ x) (hγ x).some).subset ?_
    rintro _ ⟨c, rfl⟩
    exact ⟨P c, hPt c, rfl⟩
  have hΦ : (Set.range Φ).Finite := by
    refine (Set.Finite.pi' hR).subset ?_
    rintro _ ⟨c, rfl⟩ x
    exact ⟨c, rfl⟩
  refine finite_of_finite_fibres Φ hΦ fun c₁ ↦ ?_
  -- affine étale schemes on which `P c₁` is trivial
  have htriv (y : (U : Scheme.{u})) : ∃ (E : (U : Scheme.{u}).Etale) (x : s) (_ : E ⟶ Scheme.Etale.mk (a x)), IsAffine E.left ∧ y ∈ Set.range E.hom ∧
      Nonempty ((P c₁).obj.obj (op E)) := by
    obtain ⟨x, hx⟩ := Set.mem_iUnion.1 (hs (Set.mem_univ y))
    obtain ⟨hxs, v, hv⟩ := Set.mem_iUnion.1 hx
    obtain ⟨W, b, w, ⟨r⟩, hw⟩ := (Scheme.mem_smallEtaleTopology_iff _ _).1 ((P c₁).nonemptySieve_mem (Scheme.Etale.top _)) y
    have hb : b.left = W.hom := (Category.comp_id _).symm.trans (MorphismProperty.Over.w b)
    let Vx : (U : Scheme.{u}).Etale := Scheme.Etale.mk (a x)
    let T := Scheme.Etale.fibreProd Vx W
    obtain ⟨z, hz, -⟩ := Scheme.Pullback.exists_preimage_pullback (f := Vx.hom) (g := W.hom) v w (hv.trans (hw.symm.trans congr($hb w)))
    obtain ⟨O, hO, hzO, -⟩ := exists_isAffineOpen_mem_and_subset (x := z) (U := ⊤) trivial
    have hT : Etale T.hom := T.prop
    let E : (U : Scheme.{u}).Etale := Scheme.Etale.mk (O.ι ≫ T.hom)
    let i : E ⟶ T := MorphismProperty.Over.homMk O.ι rfl
    refine ⟨E, ⟨x, hxs⟩, i ≫ Scheme.Etale.fibreFst Vx W, hO, ⟨⟨z, hzO⟩, ?_⟩, ⟨(P c₁).obj.map (i ≫ Scheme.Etale.fibreSnd Vx W).op r⟩⟩
    have h₁ : (Scheme.Etale.fibreFst Vx W).left ≫ Vx.hom = T.hom := MorphismProperty.Over.w _
    change (O.ι ≫ T.hom) ⟨z, hzO⟩ = y
    rw [← h₁, Scheme.Hom.comp_apply, Scheme.Hom.comp_apply]
    exact (congrArg (a x) hz).trans hv
  choose E x b hEa hyE hPE using htriv
  let εE (y : (U : Scheme.{u})) : (E y).left ⟶ (U : Scheme.{u}) := (E y).hom
  have hEe (y : (U : Scheme.{u})) : Etale (εE y) := (E y).prop
  obtain ⟨s', hs'⟩ := isCompact_univ.elim_finite_subcover (fun y : (U : Scheme.{u}) ↦ Set.range (εE y)) (fun y ↦ (εE y).isOpenMap.isOpen_range)
    fun y _ ↦ Set.mem_iUnion.2 ⟨y, hyE y⟩
  have hcov : (U : Scheme.{u}).smallEtaleTopology.CoversTop fun y : s' ↦ E y := by
    refine (GrothendieckTopology.coversTop_iff_of_isTerminal _ _ (Scheme.Etale.isTerminalTop _) _).2 ((Scheme.mem_smallEtaleTopology_iff _ _).2 fun z ↦ ?_)
    obtain ⟨y, hy⟩ := Set.mem_iUnion.1 (hs' (Set.mem_univ z))
    obtain ⟨hys, w, hw⟩ := Set.mem_iUnion.1 hy
    have h₁ : ((Scheme.Etale.isTerminalTop (U : Scheme.{u})).from (E y)).left = (E y).hom :=
      (Category.comp_id _).symm.trans (MorphismProperty.Over.w ((Scheme.Etale.isTerminalTop (U : Scheme.{u})).from (E y)))
    exact ⟨E y, (Scheme.Etale.isTerminalTop (U : Scheme.{u})).from (E y), w, ⟨⟨y, hys⟩, ⟨𝟙 _⟩⟩, (congr($h₁ w)).trans hw⟩
  have hB := finite_class_of_cover (F := F) hcov fun y z ↦ by
    have hEy : IsAffine (E y).left := hEa y
    have hEz : IsAffine (E z).left := hEa z
    let ey : (E y).left ⟶ (U : Scheme.{u}) := (E y).hom
    let ez : (E z).left ⟶ (U : Scheme.{u}) := (E z).hom
    have hqz : QuasiCompact ez := inferInstance
    have hq : QuasiCompact (pullback.fst ey ez) := inferInstance
    exact finite_obj_of_isLocallyConstantFiniteSheaf hF hFl (Scheme.Etale.fibreProd (E y) (E z)) (QuasiCompact.compactSpace_of_compactSpace (pullback.fst ey ez))
  refine (hB.preimage (f := fun c : A ↦ c.1) Subtype.val_injective.injOn).subset fun c hc' ↦ ⟨P c, hP c, fun y ↦ ?_⟩
  obtain ⟨φ⟩ := (Torsor.class_eq_class_iff _ _).1 (congrFun hc' (x y))
  exact nonempty_obj_of_restrict_iso (a (x y)) (P := P c₁) (Q := P c) φ.symm (E y) (b y) (hPE y)

include hY hF hFl hFt hprime hc in
/-- **XIII 2.9**, the finiteness: let `X` be proper and smooth over an algebraically closed field, and `U` the complement of a divisor with normal crossings. Let `F` be a
locally constant sheaf of finite groups on `U`, tame and prime to the characteristic. There are finitely many torsors under `F`, up to isomorphism. -/
theorem finite_H1_of_isNormalCrossingsSupport : Finite (H1 (U : Scheme.{u}).smallEtaleTopology F) := by
  have hXn : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian p
  have hXc : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace p
  have hXN : IsNoetherian X := { }
  have hfin := finite_sections_of_isEtaleLocallyConstructible (isEtaleLocallyConstructible_tameR1Sheaf (compl_compl _).symm hY hF hFl hFt)
  choose P hP using fun c : H1 (U : Scheme.{u}).smallEtaleTopology F ↦ H1.mk_surjective c
  have ht (c) := isTameTorsor_toR1Torsor p hY hF hFl hFt hprime (P c)
  let Φ (c : H1 (U : Scheme.{u}).smallEtaleTopology F) := tameR1SheafClass hY hF (toR1Torsor (P c)) (ht c)
  refine finite_of_finite_fibres Φ (Set.toFinite _) fun c₀ ↦ (finite_sameLocalType p hF hFl hc (P c₀)).subset fun c h ↦ ⟨P c, hP c, ?_⟩
  exact sameLocalType_of_class_eq hF (congrArg Subtype.val h)

end Main

end SGA.SGA1.ExposeXIII
