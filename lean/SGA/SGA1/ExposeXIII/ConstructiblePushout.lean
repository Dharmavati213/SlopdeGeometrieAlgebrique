/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.Etale.ConstantSheafSections
import SGA.SGA1.ExposeXIII.ConstructibleSubsheaf

/-!
# Pushouts and products of constructible sheaves of sets

Let `Y` be a noetherian scheme.

* `isConstructibleSheaf_pushout`: a pushout of constructible sheaves of sets is constructible.
* `isConstructibleSheaf_pi`: a finite product of constructible sheaves of sets is constructible.

These are parts of SGA 4 IX 2.6. The proof for pushouts: on a connected scheme, a map between two constant sheaves comes from a map of sets
(`exists_eq_map_of_connectedSpace`), and the constant sheaf functor keeps pushouts.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry Opposite TopologicalSpace
open AlgebraicGeometry.Scheme (ConstantValue etalePullback etaleAgreementLocus IsLocallyConstantFiniteSheaf IsConstructibleSheaf)

-- See the comment in `SGA.Foundations.Etale.Functoriality`.
set_option backward.isDefEq.respectTransparency false

namespace SGA.SGA1.ExposeXIII

section ConstantSheaf

variable {X : Scheme.{u}}

/-- Two maps from a sheaf with constant value agree if they agree on the sections `γ e`. -/
lemma sheafHom_ext_of_constantValue {A B : Sheaf X.smallEtaleTopology (Type u)} {E : Type u} (κ : ConstantValue A E) {φ ψ : A ⟶ B}
    (h : ∀ (W : X.Etale) (e : E), φ.hom.app (op W) (κ.γ W e) = ψ.hom.app (op W) (κ.γ W e)) : φ = ψ := by
  refine Sheaf.hom_ext (NatTrans.ext (funext fun W ↦ ?_))
  obtain ⟨W, rfl⟩ : ∃ W' : X.Etale, W = op W' := ⟨W.unop, rfl⟩
  refine ConcreteCategory.hom_ext _ _ fun x ↦ ?_
  refine Scheme.eq_of_etaleAgreementLocus_eq_univ fun w ↦ ?_
  obtain ⟨V, a, e, ⟨v, hv⟩, hx⟩ := κ.exists_local W x w
  refine ⟨V, a, v, ?_, hv⟩
  rw [← NatTrans.naturality_apply φ.hom a.op x, ← NatTrans.naturality_apply ψ.hom a.op x, hx, h]

/-- On a connected scheme, a map between two constant sheaves comes from a map of sets. -/
theorem exists_eq_map_of_connectedSpace [ConnectedSpace X] {E E' : Type u}
    (φ : (constantSheaf X.smallEtaleTopology (Type u)).obj E ⟶ (constantSheaf X.smallEtaleTopology (Type u)).obj E') :
    ∃ α : E ⟶ E', φ = (constantSheaf X.smallEtaleTopology (Type u)).map α := by
  let κ := Scheme.constSheafValue X E
  let κ' := Scheme.constSheafValue X E'
  obtain ⟨x₀⟩ := ConnectedSpace.toNonempty (α := ↥X)
  let T := Scheme.Etale.top X
  have hT : ConnectedSpace T.left := ‹ConnectedSpace X›
  let y (e : E) : ((constantSheaf X.smallEtaleTopology (Type u)).obj E').obj.obj (op T) := φ.hom.app (op T) (κ.γ T e)
  let α (e : E) : E' := κ'.val (y e) x₀
  have hy (e : E) : y e = κ'.γ T (α e) :=
    κ'.ext fun w ↦ ((κ'.isLocallyConstant_val (y e)).apply_eq_of_preconnectedSpace w x₀).trans (κ'.val_γ _ w).symm
  refine ⟨↾α, sheafHom_ext_of_constantValue κ fun W e ↦ ?_⟩
  have h₁ : κ.γ W e = ((constantSheaf X.smallEtaleTopology (Type u)).obj E).obj.map ((Scheme.Etale.isTerminalTop X).from W).op (κ.γ T e) :=
    (κ.map_γ _ e).symm
  change _ = ((constantSheaf X.smallEtaleTopology (Type u)).map (↾α)).hom.app (op W) (Scheme.constSheafSection E W e)
  rw [Scheme.constantSheaf_map_constSheafSection, h₁, NatTrans.naturality_apply]
  change ((constantSheaf X.smallEtaleTopology (Type u)).obj E').obj.map _ (y e) = _
  rw [hy]
  exact κ'.map_γ _ _

end ConstantSheaf

section Generic

variable {W : Scheme.{u}}

/-- Let `o : O ⟶ W` be étale, with `O` nonempty. If the inverse image of `A` on `O` is constant with a finite value, `A` is locally constant with finite values over a
nonempty open subset. -/
lemma exists_opens_of_etale_iso {A : Sheaf W.smallEtaleTopology (Type u)} {O : Scheme.{u}} (o : O ⟶ W) [Etale o] (p : O) {E : Type u} [Finite E]
    (i : (etalePullback o).obj A ≅ (constantSheaf O.smallEtaleTopology (Type u)).obj E) :
    ∃ W' : W.Opens, (W' : Set W).Nonempty ∧ IsLocallyConstantFiniteSheaf ((etalePullback W'.ι).obj A) := by
  let W' : W.Opens := ⟨Set.range o, o.isOpenMap.isOpen_range⟩
  refine ⟨W', ⟨_, p, rfl⟩, fun w ↦ ?_⟩
  obtain ⟨q, hq⟩ := w.2
  have hoW : Set.range o ⊆ Set.range W'.ι := by
    rw [Scheme.Opens.range_ι]
    exact subset_rfl
  let o' : O ⟶ W' := IsOpenImmersion.lift W'.ι o hoW
  have ho' : o' ≫ W'.ι = o := IsOpenImmersion.lift_fac _ _ _
  have ho'e : Etale o' := by
    have h₁ : Etale (o' ≫ W'.ι) := by rw [ho']; infer_instance
    exact Etale.of_comp o' W'.ι
  refine ⟨O, o', ho'e, q, W'.ι.isOpenEmbedding.injective ?_, E, inferInstance, ⟨(Scheme.etalePullbackComp o' W'.ι).app A ≪≫ eqToIso (by rw [ho']) ≪≫ i⟩⟩
  rw [← Scheme.Hom.comp_apply, ho']
  exact hq

/-- The inverse image of a constant sheaf is constant. -/
noncomputable def etalePullbackConstIso {O V : Scheme.{u}} (q : O ⟶ V) {A : Sheaf V.smallEtaleTopology (Type u)} {E : Type u}
    (i : A ≅ (constantSheaf V.smallEtaleTopology (Type u)).obj E) : (etalePullback q).obj A ≅ (constantSheaf O.smallEtaleTopology (Type u)).obj E :=
  (etalePullback q).mapIso i ≪≫ (Scheme.etalePullbackConstantSheafIso q).app E

/-- Near a point of a locally noetherian scheme, two locally constant sheaves with finite values become constant on a connected étale scheme. -/
lemma exists_connected_etale_of_isLocallyConstantFiniteSheaf [IsLocallyNoetherian W] (w₀ : W) {F G : Sheaf W.smallEtaleTopology (Type u)}
    (hF : IsLocallyConstantFiniteSheaf F) (hG : IsLocallyConstantFiniteSheaf G) :
    ∃ (O : Scheme.{u}) (o : O ⟶ W) (_ : Etale o), w₀ ∈ Set.range o ∧ ConnectedSpace O ∧
      (∃ (E : Type u) (_ : Finite E), Nonempty ((etalePullback o).obj F ≅ (constantSheaf O.smallEtaleTopology (Type u)).obj E)) ∧
      (∃ (E : Type u) (_ : Finite E), Nonempty ((etalePullback o).obj G ≅ (constantSheaf O.smallEtaleTopology (Type u)).obj E)) := by
  obtain ⟨V₁, e₁, _, v₁, hv₁, E₁, _, ⟨i₁⟩⟩ := hF w₀
  obtain ⟨V₂, e₂, _, v₂, hv₂, E₂, _, ⟨i₂⟩⟩ := hG w₀
  obtain ⟨p, hp₁, -⟩ := Scheme.Pullback.exists_preimage_pullback (f := e₁) (g := e₂) v₁ v₂ (hv₁.trans hv₂.symm)
  let P := pullback e₁ e₂
  have hPn : IsLocallyNoetherian P := LocallyOfFiniteType.isLocallyNoetherian (pullback.fst e₁ e₂ ≫ e₁)
  obtain ⟨A, hA, hpA, -⟩ := exists_isAffineOpen_mem_and_subset (x := p) (U := ⊤) (Set.mem_univ p)
  have hAa : IsAffine (A : Scheme.{u}) := hA
  have hAn : IsLocallyNoetherian (A : Scheme.{u}) := LocallyOfFiniteType.isLocallyNoetherian A.ι
  have hAN : IsNoetherian (A : Scheme.{u}) := { toIsLocallyNoetherian := hAn, toCompactSpace := inferInstance }
  let a₀ : (A : Scheme.{u}) := ⟨p, hpA⟩
  -- remove the irreducible components which do not go through the point
  have hfinc : (irreducibleComponents (A : Scheme.{u})).Finite := NoetherianSpace.finite_irreducibleComponents
  let Z : Set (A : Scheme.{u}) := ⋃₀ {Y ∈ irreducibleComponents (A : Scheme.{u}) | a₀ ∉ Y}
  have hZ : IsClosed Z := (hfinc.subset fun _ h ↦ h.1).isClosed_sUnion fun Y h ↦ isClosed_of_mem_irreducibleComponents Y h.1
  let O : (A : Scheme.{u}).Opens := ⟨Zᶜ, hZ.isOpen_compl⟩
  have haO : a₀ ∈ O := fun h ↦ by
    obtain ⟨Y, hY, hv⟩ := h
    exact hY.2 hv
  have hconn : ConnectedSpace (O : Scheme.{u}) := by
    have h₁ : _root_.IsPreconnected (O : Set (A : Scheme.{u})) := isPreconnected_of_forall a₀ fun q hq ↦ by
      let C := irreducibleComponent q
      have hC : IsIrreducible C := isIrreducible_irreducibleComponent
      have haC : a₀ ∈ C := by
        by_contra h
        exact hq ⟨C, ⟨irreducibleComponent_mem_irreducibleComponents q, h⟩, mem_irreducibleComponent⟩
      have hCO : IsPreirreducible (C ∩ (O : Set (A : Scheme.{u}))) := by
        intro u v hu hv hCu hCv
        obtain ⟨x, ⟨hxC, hxO⟩, hxu⟩ := hCu
        obtain ⟨y, ⟨hyC, hyO⟩, hyv⟩ := hCv
        obtain ⟨z, hzC, hzu, hzv⟩ := hC.isPreirreducible (u ∩ O) (v ∩ O) (hu.inter O.isOpen) (hv.inter O.isOpen) ⟨x, hxC, hxu, hxO⟩ ⟨y, hyC, hyv, hyO⟩
        exact ⟨z, ⟨hzC, hzu.2⟩, hzu.1, hzv.1⟩
      exact ⟨C ∩ O, Set.inter_subset_right, ⟨haC, haO⟩, ⟨mem_irreducibleComponent, hq⟩, hCO.isPreconnected⟩
    have h₂ : _root_.IsConnected (O : Set (A : Scheme.{u})) := ⟨⟨a₀, haO⟩, h₁⟩
    exact isConnected_iff_connectedSpace.1 h₂
  let q₁ : (O : Scheme.{u}) ⟶ V₁ := O.ι ≫ A.ι ≫ pullback.fst e₁ e₂
  let q₂ : (O : Scheme.{u}) ⟶ V₂ := O.ι ≫ A.ι ≫ pullback.snd e₁ e₂
  have hq : q₁ ≫ e₁ = q₂ ≫ e₂ := by simp only [q₁, q₂, Category.assoc, pullback.condition]
  refine ⟨O, q₁ ≫ e₁, inferInstance, ⟨⟨a₀, haO⟩, ?_⟩, hconn, ⟨E₁, inferInstance, ⟨((Scheme.etalePullbackComp q₁ e₁).app F).symm ≪≫ etalePullbackConstIso q₁ i₁⟩⟩,
    ⟨E₂, inferInstance, ⟨eqToIso (by rw [hq]) ≪≫ ((Scheme.etalePullbackComp q₂ e₂).app G).symm ≪≫ etalePullbackConstIso q₂ i₂⟩⟩⟩
  change e₁ (pullback.fst e₁ e₂ p) = w₀
  rw [hp₁, hv₁]

/-- A pushout of finite sets is finite. -/
lemma finite_pushout {E F G : Type u} [Finite F] [Finite G] (a : E ⟶ F) (b : E ⟶ G) : Finite (pushout a b) := by
  have hs : Function.Surjective (Sum.elim (pushout.inl a b) (pushout.inr a b)) := by
    intro x
    obtain ⟨j, y, rfl⟩ := Types.jointly_surjective' x
    rcases j with (_ | (_ | _))
    · refine ⟨Sum.inl (a y), ?_⟩
      change pushout.inl a b (a y) = colimit.ι (span a b) WalkingSpan.zero y
      rw [← colimit.w (span a b) WalkingSpan.Hom.fst]
      rfl
    · exact ⟨Sum.inl y, rfl⟩
    · exact ⟨Sum.inr y, rfl⟩
  exact Finite.of_surjective _ hs

/-- On an irreducible locally noetherian scheme, the pushout of two maps `F ⟶ G` of locally constant sheaves with finite values is locally constant with finite
values over a nonempty open subset. -/
theorem exists_opens_pushout [IsLocallyNoetherian W] [IrreducibleSpace W] {F G : Sheaf W.smallEtaleTopology (Type u)} (hF : IsLocallyConstantFiniteSheaf F)
    (hG : IsLocallyConstantFiniteSheaf G) (a b : F ⟶ G) :
    ∃ W' : W.Opens, (W' : Set W).Nonempty ∧ IsLocallyConstantFiniteSheaf ((etalePullback W'.ι).obj (pushout a b)) := by
  obtain ⟨O, o, _, ⟨p, -⟩, hO, ⟨EF, _, ⟨iF⟩⟩, ⟨EG, _, ⟨iG⟩⟩⟩ := exists_connected_etale_of_isLocallyConstantFiniteSheaf (genericPoint W) hF hG
  obtain ⟨α, hα⟩ := exists_eq_map_of_connectedSpace (iF.inv ≫ (etalePullback o).map a ≫ iG.hom)
  obtain ⟨β, hβ⟩ := exists_eq_map_of_connectedSpace (iF.inv ≫ (etalePullback o).map b ≫ iG.hom)
  have := finite_pushout α β
  have hL : (constantSheaf O.smallEtaleTopology (Type u)).IsLeftAdjoint := (constantSheafΓAdj O.smallEtaleTopology (Type u)).isLeftAdjoint
  have wa : iF.hom ≫ (constantSheaf O.smallEtaleTopology (Type u)).map α = (etalePullback o).map a ≫ iG.hom := by rw [← hα]; simp
  have wb : iF.hom ≫ (constantSheaf O.smallEtaleTopology (Type u)).map β = (etalePullback o).map b ≫ iG.hom := by rw [← hβ]; simp
  let e₁ : (etalePullback o).obj (pushout a b) ≅ pushout ((etalePullback o).map a) ((etalePullback o).map b) :=
    (PreservesPushout.iso (etalePullback o) a b).symm
  let e₂ : pushout ((etalePullback o).map a) ((etalePullback o).map b) ≅
      pushout ((constantSheaf O.smallEtaleTopology (Type u)).map α) ((constantSheaf O.smallEtaleTopology (Type u)).map β) :=
    HasColimit.isoOfNatIso (spanExt iF iG iG wa wb)
  let e₃ := PreservesPushout.iso (constantSheaf O.smallEtaleTopology (Type u)) α β
  exact exists_opens_of_etale_iso o p (e₁ ≪≫ e₂ ≪≫ e₃)

/-- The sections of a product of sheaves are determined by their projections. -/
lemma sections_ext_of_isLimit {X : Scheme.{u}} {κ : Type} {D : Discrete κ ⥤ Sheaf X.smallEtaleTopology (Type u)} {c : Cone D} (hc : IsLimit c)
    {V : X.Etale} {s t : c.pt.obj.obj (op V)} (h : ∀ k : κ, (c.π.app ⟨k⟩).hom.app (op V) s = (c.π.app ⟨k⟩).hom.app (op V) t) : s = t := by
  have h₁ := isLimitOfPreserves (sheafToPresheaf X.smallEtaleTopology (Type u) ⋙ (evaluation _ _).obj (op V)) hc
  exact (Types.isLimitEquivSections h₁).injective (Subtype.ext (funext fun k ↦ h k.as))

/-- On an irreducible locally noetherian scheme, a finite product of locally constant sheaves with finite values is locally constant with finite values over a
nonempty open subset. -/
theorem exists_opens_pi [IsLocallyNoetherian W] [IrreducibleSpace W] {κ : Type} [Finite κ] {D : Discrete κ ⥤ Sheaf W.smallEtaleTopology (Type u)} {c : Cone D}
    (hc : IsLimit c) (hG : ∀ k : κ, IsLocallyConstantFiniteSheaf (D.obj ⟨k⟩)) :
    ∃ W' : W.Opens, (W' : Set W).Nonempty ∧ IsLocallyConstantFiniteSheaf ((etalePullback W'.ι).obj c.pt) := by
  refine exists_opens_of_isClosed_agreement (fun V s t ↦ ?_) ?_
  · have e (k : κ) {V V' : W.Etale} (b : V' ⟶ V) (x : c.pt.obj.obj (op V)) :
        (D.obj ⟨k⟩).obj.map b.op ((c.π.app ⟨k⟩).hom.app (op V) x) = (c.π.app ⟨k⟩).hom.app (op V') (c.pt.obj.map b.op x) :=
      (NatTrans.naturality_apply (c.π.app ⟨k⟩).hom b.op x).symm
    have h₁ : etaleAgreementLocus c.pt s t =
        ⋂ k : κ, etaleAgreementLocus (D.obj ⟨k⟩) ((c.π.app ⟨k⟩).hom.app (op V) s) ((c.π.app ⟨k⟩).hom.app (op V) t) := by
      ext w
      refine ⟨fun hw ↦ Set.mem_iInter.2 fun k ↦ ?_, fun hw ↦ ?_⟩
      · obtain ⟨V', b, v, hb, hv⟩ := hw
        refine ⟨V', b, v, ?_, hv⟩
        rw [e, e, hb]
      · let O : V.left.Opens := ⟨⋂ k : κ, etaleAgreementLocus (D.obj ⟨k⟩) ((c.π.app ⟨k⟩).hom.app (op V) s) ((c.π.app ⟨k⟩).hom.app (op V) t),
          isOpen_iInter_of_finite fun k ↦ Scheme.isOpen_etaleAgreementLocus _ _⟩
        have hVe : Etale V.hom := V.prop
        let V' : W.Etale := Scheme.Etale.mk (O.ι ≫ V.hom)
        let b : V' ⟶ V := MorphismProperty.Over.homMk O.ι rfl
        refine ⟨V', b, ⟨w, hw⟩, sections_ext_of_isLimit hc fun k ↦ ?_, rfl⟩
        rw [← e, ← e]
        refine Scheme.map_eq_of_range_subset_etaleAgreementLocus b ?_
        rintro _ ⟨y, rfl⟩
        exact Set.mem_iInter.1 y.2 k
    rw [h₁]
    exact isClosed_iInter fun k ↦ (isClopen_etaleAgreementLocus (hG k).isLocallyConstantSheaf _ _).1
  · let ξ := SGA.SGA1.ExposeV.geometricPointAt W (genericPoint W)
    have hc' := isLimitOfPreserves (etalePullback ξ) hc
    let T := Scheme.Etale.top (Spec (.of (AlgebraicClosure (W.residueField (genericPoint W)))))
    have hfin (k : κ) : Finite (((etalePullback ξ).obj (D.obj ⟨k⟩)).obj.obj (op T)) :=
      finite_sections_of_isLocallyConstantFiniteSheaf ((hG k).etalePullback ξ)
    let m (s : ((etalePullback ξ).obj c.pt).obj.obj (op T)) (k : κ) : ((etalePullback ξ).obj (D.obj ⟨k⟩)).obj.obj (op T) :=
      ((etalePullback ξ).map (c.π.app ⟨k⟩)).hom.app (op T) s
    exact Finite.of_injective m fun s t h ↦ sections_ext_of_isLimit hc' fun k ↦ congrFun h k

end Generic

section Noetherian

variable {Y : Scheme.{u}} [IsNoetherian Y]

/-- **SGA 4 IX 2.6**, pushouts: on a noetherian scheme, the pushout of two maps of constructible sheaves of sets is constructible. -/
theorem isConstructibleSheaf_pushout {F G : Sheaf Y.smallEtaleTopology (Type u)} (hF : IsConstructibleSheaf F) (hG : IsConstructibleSheaf G) (a b : F ⟶ G) :
    IsConstructibleSheaf (pushout a b) := by
  refine isConstructibleSheaf_of_generic' fun Z i _ _ ↦ ?_
  have hYn := isLocallyNoetherian_of_isNoetherian Y
  have hZn : IsLocallyNoetherian Z := LocallyOfFiniteType.isLocallyNoetherian i
  obtain ⟨W₁, hW₁, h₁⟩ := hF.exists_opens i
  obtain ⟨W₂, hW₂, h₂⟩ := hG.exists_opens i
  let W := W₁ ⊓ W₂
  have hW : (W : Set Z).Nonempty := nonempty_preirreducible_inter W₁.isOpen W₂.isOpen hW₁ hW₂
  have hWn : IsLocallyNoetherian (W : Scheme.{u}) := LocallyOfFiniteType.isLocallyNoetherian W.ι
  have hWne : Nonempty (W : Scheme.{u}) := ⟨⟨hW.some, hW.some_mem⟩⟩
  have hWi : IsIntegral (W : Scheme.{u}) := inferInstance
  let j₁ : (W : Scheme.{u}) ⟶ W₁ := Z.homOfLE inf_le_left
  let j₂ : (W : Scheme.{u}) ⟶ W₂ := Z.homOfLE inf_le_right
  have hF' : IsLocallyConstantFiniteSheaf ((etalePullback (W.ι ≫ i)).obj F) :=
    (h₁.etalePullback j₁).of_iso ((Scheme.etalePullbackComp j₁ (W₁.ι ≫ i)).app F ≪≫ eqToIso (by rw [Scheme.homOfLE_ι_assoc]))
  have hG' : IsLocallyConstantFiniteSheaf ((etalePullback (W.ι ≫ i)).obj G) :=
    (h₂.etalePullback j₂).of_iso ((Scheme.etalePullbackComp j₂ (W₂.ι ≫ i)).app G ≪≫ eqToIso (by rw [Scheme.homOfLE_ι_assoc]))
  obtain ⟨O, ⟨o, ho⟩, hO⟩ := exists_opens_pushout hF' hG' ((etalePullback (W.ι ≫ i)).map a) ((etalePullback (W.ι ≫ i)).map b)
  refine ⟨O, O.ι ≫ W.ι, inferInstance, ⟨⟨o, ho⟩⟩, ?_⟩
  exact hO.of_iso ((etalePullback O.ι).mapIso (PreservesPushout.iso (etalePullback (W.ι ≫ i)) a b) ≪≫
    (Scheme.etalePullbackComp O.ι (W.ι ≫ i)).app _ ≪≫ eqToIso (by rw [Category.assoc]))

/-- **SGA 4 IX 2.6**, products: on a noetherian scheme, a finite product of constructible sheaves of sets is constructible. -/
theorem isConstructibleSheaf_pi {κ : Type} [Finite κ] {D : Discrete κ ⥤ Sheaf Y.smallEtaleTopology (Type u)} {c : Cone D} (hc : IsLimit c)
    (hG : ∀ k : κ, IsConstructibleSheaf (D.obj ⟨k⟩)) : IsConstructibleSheaf c.pt := by
  refine isConstructibleSheaf_of_generic' fun Z i _ _ ↦ ?_
  have hYn := isLocallyNoetherian_of_isNoetherian Y
  have hZn : IsLocallyNoetherian Z := LocallyOfFiniteType.isLocallyNoetherian i
  choose W hW hWG using fun k ↦ (hG k).exists_opens i
  let W₀ : Z.Opens := ⟨⋂ k, (W k : Set Z), isOpen_iInter_of_finite fun k ↦ (W k).isOpen⟩
  have hη : genericPoint Z ∈ W₀ := Set.mem_iInter.2 fun k ↦ ((genericPoint_spec Z).mem_open_set_iff (W k).isOpen).2 (by simpa using hW k)
  have hWn : IsLocallyNoetherian (W₀ : Scheme.{u}) := LocallyOfFiniteType.isLocallyNoetherian W₀.ι
  have hWne : Nonempty (W₀ : Scheme.{u}) := ⟨⟨_, hη⟩⟩
  have hWi : IsIntegral (W₀ : Scheme.{u}) := inferInstance
  have hle (k : κ) : W₀ ≤ W k := fun z hz ↦ Set.mem_iInter.1 hz k
  have hG' (k : κ) : IsLocallyConstantFiniteSheaf ((etalePullback (W₀.ι ≫ i)).obj (D.obj ⟨k⟩)) :=
    ((hWG k).etalePullback (Z.homOfLE (hle k))).of_iso
      ((Scheme.etalePullbackComp _ ((W k).ι ≫ i)).app (D.obj ⟨k⟩) ≪≫ eqToIso (by rw [Scheme.homOfLE_ι_assoc]))
  have hc' := isLimitOfPreserves (etalePullback (W₀.ι ≫ i)) hc
  obtain ⟨O, ⟨o, ho⟩, hO⟩ := exists_opens_pi hc' hG'
  refine ⟨O, O.ι ≫ W₀.ι, inferInstance, ⟨⟨o, ho⟩⟩, ?_⟩
  exact hO.of_iso ((Scheme.etalePullbackComp O.ι (W₀.ι ≫ i)).app _ ≪≫ eqToIso (by rw [Category.assoc]))

end Noetherian

end SGA.SGA1.ExposeXIII
