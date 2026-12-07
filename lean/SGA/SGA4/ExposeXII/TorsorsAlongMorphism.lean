/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.Etale.ProperBaseChangeClosure
import SGA.Foundations.Etale.SectionMapTorsor
import SGA.Foundations.Etale.SectionsStrictlyHenselian
import SGA.SGA1.ExposeXIII.CohomologicalPropernessLEOneQuotient

/-!
# SGA 4, Exposé XII, 6.5 and 6.6: sections and torsors along a morphism

Let `h : X' ⟶ X` be a morphism such that every sheaf of sets on `X` has the same sections on `X` and on `X'`.

* 6.6 (i): `exists_section_of_mono`, where we only ask that the map on sections is injective. If `F ⊂ G` and a section of `h^* F`
  becomes in `h^* G` the restriction of a section of `G`, then it is the restriction of a section of `F`.
* 6.5 (i), the part on `H¹`: `injective_H1_etalePullback`. The map `H¹(X, F) → H¹(X', h^* F)` is injective for every sheaf of
  groups `F`. In terms of torsors: `nonempty_iso_of_etalePullbackTorsor_iso`. (SGA also says that the inverse image functor on
  torsors is fully faithful. We only say that it is injective on isomorphism classes.)
* 6.6 (ii): `exists_H1_of_injective`. If `F ⊂ G` are sheaves of groups and a class in `H¹(X', h^* F)` becomes in `H¹(X', h^* G)` the
  inverse image of a class on `X`, then it is the inverse image of a class in `H¹(X, F)`. The general form, for torsors and maps
  of sections, is `exists_torsor_sectionMap_of_homOver`.

SGA asks that `X` and `X'` are quasi-compact and quasi-separated. This is not needed here.
-/

universe u

open CategoryTheory Limits Opposite AlgebraicGeometry
open AlgebraicGeometry.Scheme (RestrictsBijectively SectionMap IsInverseImageMap etalePullback etalePullbackGroup
  etalePullbackTorsor isSheaf_etalePullbackGroup etaleSectionsRestrict etaleSectionsRestrict_eq etaleUnitApp
  isInverseImageMap_unit)
open SGA.SGA1.ExposeXIII

-- See the comment in `SGA.Foundations.Etale.Functoriality`.
set_option backward.isDefEq.respectTransparency false

namespace SGA.SGA4.ExposeXII

variable {X X' : Scheme.{u}} (h : X' ⟶ X) {G : X.Etaleᵒᵖ ⥤ GrpCat.{u}}
  (hG : Presieve.IsSheaf X.smallEtaleTopology (G ⋙ CategoryTheory.forget GrpCat))

/-- A map between the restrictions of two torsors to the final object gives a map of torsors. -/
noncomputable def homOfOverTop {P Q : Torsor X.smallEtaleTopology G} (φ : P.over (Scheme.Etale.top X) ⟶ Q.over (Scheme.Etale.top X)) :
    P ⟶ Q where
  hom :=
    { app W := φ.hom.app (op (Over.mk ((Scheme.Etale.isTerminalTop X).from W.unop)))
      naturality W W' f := by
        refine ConcreteCategory.hom_ext _ _ fun x ↦ ?_
        exact Torsor.over_hom_app_naturality φ (Over.homMk f.unop ((Scheme.Etale.isTerminalTop X).hom_ext _ _) :
          Over.mk ((Scheme.Etale.isTerminalTop X).from W'.unop) ⟶ Over.mk ((Scheme.Etale.isTerminalTop X).from W.unop)) x }
  map_smul W g x := φ.map_smul (op (Over.mk ((Scheme.Etale.isTerminalTop X).from W.unop))) g x

/-- XII.6.5 (i), on torsors: if every sheaf of sets on `X` has the same sections on `X` and on `X'`, two torsors on `X` whose
inverse images on `X'` are isomorphic are isomorphic. -/
theorem nonempty_iso_of_etalePullbackTorsor_iso (H : ∀ A : Sheaf X.smallEtaleTopology (Type u), RestrictsBijectively h A)
    {P Q : Torsor X.smallEtaleTopology G} (e : etalePullbackTorsor h hG P ≅ etalePullbackTorsor h hG Q) :
    Nonempty (P ≅ Q) := by
  obtain ⟨σ⟩ := Torsor.exists_section_map_homSheaf P Q (etalePullback h) hG (Torsor.overIso e (Scheme.Etale.top X')).hom
  obtain ⟨τ, -⟩ := (H (Torsor.homSheaf P Q)).2 σ
  exact ⟨asIso (homOfOverTop (Torsor.homSheafEquiv P Q (Scheme.Etale.top X) τ))⟩

/-- XII.6.5 (i), on `H¹`: if every sheaf of sets on `X` has the same sections on `X` and on `X'`, then `H¹(X, G) → H¹(X', h^* G)`
is injective for every sheaf of groups `G`. -/
theorem injective_H1_etalePullback (H : ∀ A : Sheaf X.smallEtaleTopology (Type u), RestrictsBijectively h A) :
    Function.Injective (Scheme.H1.etalePullback h hG) := by
  intro c c' hc
  obtain ⟨P, rfl⟩ := H1.mk_surjective c
  obtain ⟨Q, rfl⟩ := H1.mk_surjective c'
  have h₁ : (etalePullbackTorsor h hG P).class = (etalePullbackTorsor h hG Q).class := hc
  obtain ⟨e⟩ := (Torsor.class_eq_class_iff _ _).1 h₁
  exact (Torsor.class_eq_class_iff _ _).2 (nonempty_iso_of_etalePullbackTorsor_iso h hG H e)

variable {X X' : Scheme.{u}} (h : X' ⟶ X) {F K : X.Etaleᵒᵖ ⥤ GrpCat.{u}}
  (hF : Presieve.IsSheaf X.smallEtaleTopology (F ⋙ CategoryTheory.forget GrpCat))
  (hK : Presieve.IsSheaf X.smallEtaleTopology (K ⋙ CategoryTheory.forget GrpCat))
  (φ : F ⟶ K)

include hF in
/-- XII.6.6 (ii), in terms of torsors and maps of sections. Let `F ⊂ K` be sheaves of groups on `X`, with inverse images
`F' ⊂ K'` on `X'`. Let `Q` be a `K`-torsor, `Q'` its inverse image and `P'` an `F'`-torsor with an equivariant map `P' ⟶ Q'`. If
sections of sheaves of sets on `X'` come from `X`, then `P'` is the inverse image of an `F`-torsor. -/
theorem exists_torsor_sectionMap_of_homOver {F' K' : X'.Etaleᵒᵖ ⥤ GrpCat.{u}}
    (hF' : Presieve.IsSheaf X'.smallEtaleTopology (F' ⋙ CategoryTheory.forget GrpCat))
    {Φ : SectionMap h (F ⋙ CategoryTheory.forget GrpCat) (F' ⋙ CategoryTheory.forget GrpCat)}
    (HΦ : Φ.IsInverseImage) (hΦ : Φ.IsGroupMap)
    {Φ₁ : SectionMap h (K ⋙ CategoryTheory.forget GrpCat) (K' ⋙ CategoryTheory.forget GrpCat)}
    (HΦ₁ : Φ₁.IsInverseImage) (hΦ₁ : Φ₁.IsGroupMap)
    {φ : F ⟶ K} {φ' : F' ⟶ K'} (hφ : ∀ U, Function.Injective (φ.app U)) (hφ' : ∀ U, Function.Injective (φ'.app U))
    (hc : ∀ ⦃W : X.Etale⦄ ⦃V : X'.Etale⦄ (k : V.left ⟶ W.left) (hk : k ≫ W.hom = V.hom ≫ h) (g : F.obj (op W)),
      φ'.app _ (Φ.gapp k hk g) = Φ₁.gapp k hk (φ.app _ g))
    {Q : Torsor X.smallEtaleTopology K} {Q' : Torsor X'.smallEtaleTopology K'} {Θ : SectionMap h Q.obj Q'.obj}
    (hΘ : Φ₁.IsEquivariant Θ) {P' : Torsor X'.smallEtaleTopology F'} (ι : Torsor.HomOver φ' P' Q')
    (H : ∀ A : Sheaf X.smallEtaleTopology (Type u), Function.Surjective (etaleSectionsRestrict h A)) :
    ∃ (P : Torsor X.smallEtaleTopology F) (Ψ : SectionMap h P.obj P'.obj), Φ.IsEquivariant Ψ := by
  obtain ⟨A, π, hA⟩ := Torsor.exists_isQuotient (Q := Q) hφ hF
  let π' : Q.toSheaf ⟶ A := ObjectProperty.homMk π
  have Hθ : IsInverseImageMap h Q.toSheaf.obj Q'.toSheaf.obj Θ.family :=
    (HΦ₁.isInverseImageMap_hom hΦ₁).torsor (P := Q) (P' := Q') Θ.family_naturality (fun _ g x ↦ hΘ _ _ g x)
  have hA' : Torsor.IsQuotient φ' Q' ((etalePullback h).obj A) (Hθ.lift π').hom :=
    Torsor.IsQuotient.inverseImage (α := hΦ₁.hom) (β := hΦ.hom) (HΦ.isInverseImageMap_hom hΦ) hφ' hF'
      (fun W f ↦ hc _ _ f) Hθ (fun W g x ↦ hΘ _ _ g x) hA
  obtain ⟨s', hs', hP'⟩ := hA'.exists_section ι
  obtain ⟨t, ht⟩ := H A (s' (op (Scheme.Etale.top X')))
  let s (U : X.Etaleᵒᵖ) : A.obj.obj U := A.obj.map ((Scheme.Etale.isTerminalTop X).from U.unop).op t
  have hs ⦃U V : X.Etaleᵒᵖ⦄ (f : U ⟶ V) : A.obj.map f (s U) = s V := by
    refine (Functor.map_comp_apply _ _ _ _).symm.trans ?_
    exact congrArg (fun r : V.unop ⟶ Scheme.Etale.top X ↦ A.obj.map r.op t) ((Scheme.Etale.isTerminalTop X).hom_ext _ _)
  let P := hA.fiberTorsor hφ s hs
  have key {W : X.Etale} {V : X'.Etale} (k : V.left ⟶ W.left) (hk : k ≫ W.hom = V.hom ≫ h) (q : Q.obj.obj (op W))
      (hq : π.app _ q = s (op W)) : (Hθ.lift π').hom.app _ (Θ.app k hk q) = s' (op V) := by
    let l := Scheme.Etale.toPullback k hk
    have e₁ : (Hθ.lift π').hom.app _ (Θ.app k hk q) =
        ((etalePullback h).obj A).obj.map l.op (etaleUnitApp h A W (π'.hom.app _ q)) := by
      rw [← Θ.map_family l k hk (Scheme.Etale.toPullback_left_fst k hk) q]
      exact (NatTrans.naturality_apply (Hθ.lift π').hom l.op _).trans (congrArg _ (Hθ.lift_app π' W q))
    have e₂ : etaleUnitApp h A W (s (op W)) = ((etalePullback h).obj A).obj.map
        ((Scheme.Etale.pullback h).map ((Scheme.Etale.isTerminalTop X).from W)).op (etaleUnitApp h A (Scheme.Etale.top X) t) :=
      ((isInverseImageMap_unit h A).naturality ((Scheme.Etale.isTerminalTop X).from W) t).symm
    have e₃ : π'.hom.app _ q = s (op W) := hq
    rw [e₁, e₃, e₂, ← hs' ((Scheme.Etale.isTerminalTop X').from V).op, ← ht, etaleSectionsRestrict_eq]
    let B := ((etalePullback h).obj A).obj
    let t' : B.obj (op ((Scheme.Etale.pullback h).obj (Scheme.Etale.top X))) := etaleUnitApp h A (Scheme.Etale.top X) t
    have e₄ : B.map l.op (B.map ((Scheme.Etale.pullback h).map ((Scheme.Etale.isTerminalTop X).from W)).op t') =
        B.map (l ≫ (Scheme.Etale.pullback h).map ((Scheme.Etale.isTerminalTop X).from W)).op t' :=
      (Functor.map_comp_apply B _ _ t').symm
    have e₅ : B.map ((Scheme.Etale.isTerminalTop X').from V).op (B.map (Scheme.Etale.pullbackTopIso h).inv.op t') =
        B.map ((Scheme.Etale.isTerminalTop X').from V ≫ (Scheme.Etale.pullbackTopIso h).inv).op t' :=
      (Functor.map_comp_apply B _ _ t').symm
    refine e₄.trans (Eq.trans ?_ e₅.symm)
    exact congrArg (fun r : V ⟶ (Scheme.Etale.pullback h).obj (Scheme.Etale.top X) ↦ B.map r.op t')
      (((Scheme.Etale.isTerminalTop X').ofIso (Scheme.Etale.pullbackTopIso h).symm).hom_ext _ _)
  have hp (W : X.Etale) (V : X'.Etale) (k : V.left ⟶ W.left) (hk : k ≫ W.hom = V.hom ≫ h) (q : P.obj.obj (op W)) :
      ∃! p : P'.obj.obj (op V), ι.hom.app _ p = Θ.app k hk q.1 :=
    hA'.exists_of_app_eq hφ' ι hs' hP' _ (key k hk q.1 q.2)
  choose p hp hpu using hp
  let Ψ : SectionMap h P.obj P'.obj :=
    { app := fun {W V} k hk q ↦ p W V k hk q
      map_app := fun {W V V'} k hk a k' hk' hkk q ↦ by
        refine hpu _ _ k' hk' q _ ?_
        refine (NatTrans.naturality_apply ι.hom a.op _).trans ?_
        rw [hp _ _ k hk q]
        exact Θ.map_app k hk a k' hk' hkk q.1
      app_map := fun {W W' V} k hk b k' hk' hkk q ↦ by
        refine hpu _ _ k' hk' q _ ?_
        refine (hp _ _ k hk (P.obj.map b.op q)).trans ?_
        exact Θ.app_map k hk b k' hk' hkk q.1 }
  refine ⟨P, Ψ, fun W V k hk g q ↦ ?_⟩
  symm
  refine hpu _ _ k hk (g • q) _ ?_
  refine (ι.map_smul _ _ _).trans ?_
  rw [hp _ _ k hk q, hc]
  exact (hΘ k hk (φ.app _ g) q.1).symm

/-- XII.6.6 (ii), in terms of torsors. -/
theorem exists_etalePullbackTorsor_iso (H : ∀ A : Sheaf X.smallEtaleTopology (Type u), RestrictsBijectively h A)
    (hφ : ∀ U, Function.Injective (φ.app U))
    (P' : Torsor X'.smallEtaleTopology (etalePullbackGroup h hF)) (Q : Torsor X.smallEtaleTopology K)
    (ι : Torsor.HomOver (etalePullbackGroupHom h hF hK φ) P' (etalePullbackTorsor h hK Q)) :
    ∃ P : Torsor X.smallEtaleTopology F, Nonempty (etalePullbackTorsor h hF P ≅ P') := by
  obtain ⟨P, Ψ, hΨ⟩ := exists_torsor_sectionMap_of_homOver h hF (isSheaf_etalePullbackGroup h hF)
    (SectionMap.isInverseImage_unitGroup hF) (SectionMap.isGroupMap_unitGroup hF)
    (SectionMap.isInverseImage_unitGroup hK) (SectionMap.isGroupMap_unitGroup hK) hφ
    (injective_etalePullbackGroupHom h hF hK hφ) (fun W V k hk g ↦ by
      refine (NatTrans.naturality_apply (etalePullbackGroupHom h hF hK φ) (Scheme.Etale.toPullback k hk).op _).trans ?_
      exact congrArg _ (etalePullbackGroupHom_unit h hF hK φ W g))
    (SectionMap.isEquivariant_unitTorsor hK Q) ι fun A ↦ (H A).2
  exact ⟨P, SectionMap.nonempty_torsorIso (SectionMap.isInverseImage_unitGroup hF) (SectionMap.isGroupMap_unitGroup hF)
    (SectionMap.isEquivariant_unitTorsor hF P) hΨ⟩

/-- XII.6.6 (ii): suppose that every sheaf of sets on `X` has the same sections on `X` and on `X'`. Let `φ : F ⟶ K` be an
injective map of sheaves of groups on `X`. If the image in `H¹(X', h^* K)` of a class `ξ` of `H¹(X', h^* F)` comes from
`H¹(X, K)`, then `ξ` comes from `H¹(X, F)`. -/
theorem exists_H1_of_injective (H : ∀ A : Sheaf X.smallEtaleTopology (Type u), RestrictsBijectively h A)
    (hφ : ∀ U, Function.Injective (φ.app U)) (ξ : H1 X'.smallEtaleTopology (etalePullbackGroup h hF))
    (η : H1 X.smallEtaleTopology K) (hξ : H1.map (etalePullbackGroupHom h hF hK φ) (isSheaf_etalePullbackGroup h hK) ξ =
      Scheme.H1.etalePullback h hK η) : ∃ ζ : H1 X.smallEtaleTopology F, Scheme.H1.etalePullback h hF ζ = ξ := by
  obtain ⟨P', rfl⟩ := H1.mk_surjective ξ
  obtain ⟨Q, rfl⟩ := H1.mk_surjective η
  have h₁ : H1.map (etalePullbackGroupHom h hF hK φ) (isSheaf_etalePullbackGroup h hK) P'.class =
    (etalePullbackTorsor h hK Q).class := hξ
  obtain ⟨ι⟩ := (H1.map_class_eq_class_iff _ _ _ _).1 h₁
  obtain ⟨P, ⟨e⟩⟩ := exists_etalePullbackTorsor_iso h hF hK φ H hφ P' Q ι
  refine ⟨P.class, ?_⟩
  change (etalePullbackTorsor h hF P).class = _
  exact (Torsor.class_eq_class_iff _ _).2 ⟨e⟩

/-- Restriction of sections is natural in the sheaf. -/
lemma etaleSectionsRestrict_map {F G : Sheaf X.smallEtaleTopology (Type u)} (φ : F ⟶ G)
    (x : F.obj.obj (op (Scheme.Etale.top X))) :
    etaleSectionsRestrict h G (φ.hom.app _ x) = ((etalePullback h).map φ).hom.app _ (etaleSectionsRestrict h F x) := by
  rw [etaleSectionsRestrict_eq, etaleSectionsRestrict_eq]
  have h₁ := congr_arg (fun m ↦ m.hom.app (op (Scheme.Etale.top X)) x)
    ((Scheme.etaleAdjunction h).unit.naturality φ)
  have h₂ := NatTrans.naturality_apply ((etalePullback h).map φ).hom (Scheme.Etale.pullbackTopIso h).inv.op
    (((Scheme.etaleAdjunction h).unit.app F).hom.app (op (Scheme.Etale.top X)) x)
  exact (congr_arg _ h₁).trans h₂.symm

/-- XII.6.6 (i): suppose that sections of sheaves of sets restrict injectively from `X` to `X'`. Let `φ : F ⟶ G` be a monomorphism
of sheaves of sets on `X` and `ξ` a section of `h^* F` on `X'`. If the image of `ξ` in `h^* G` is the restriction of a section
of `G`, then `ξ` is the restriction of a section of `F`. -/
theorem exists_section_of_mono (H : ∀ A : Sheaf X.smallEtaleTopology (Type u), Function.Injective (etaleSectionsRestrict h A))
    {F G : Sheaf X.smallEtaleTopology (Type u)} (φ : F ⟶ G) [Mono φ]
    (ξ : ((etalePullback h).obj F).obj.obj (op (Scheme.Etale.top X'))) (y : G.obj.obj (op (Scheme.Etale.top X)))
    (hy : ((etalePullback h).map φ).hom.app _ ξ = etaleSectionsRestrict h G y) :
    ∃ x, etaleSectionsRestrict h F x = ξ := by
  obtain ⟨⟨r⟩⟩ := IsRegularMonoCategory.regularMonoOfMono φ
  -- `F` is the equalizer of two maps `a`, `b` from `G`, and `a y = b y`
  have e₁ : (r.left.hom.app _ y) = r.right.hom.app _ y := by
    refine H r.Z ?_
    rw [etaleSectionsRestrict_map, etaleSectionsRestrict_map, ← hy]
    have h₁ : (etalePullback h).map φ ≫ (etalePullback h).map r.left = (etalePullback h).map φ ≫ (etalePullback h).map r.right := by
      rw [← Functor.map_comp, ← Functor.map_comp, r.w]
    exact Sheaf.hom_app_congr _ h₁ _ ξ
  -- the sections of `F` are those of the equalizer
  let Γ := sheafToPresheaf X.smallEtaleTopology (Type u) ⋙ (evaluation _ _).obj (op (Scheme.Etale.top X))
  have hl := isLimitForkMapOfIsLimit Γ r.w r.isLimit
  obtain ⟨x, hx, -⟩ := (Types.type_equalizer_iff_unique _ _).1 ⟨hl⟩ y e₁
  refine ⟨x, ?_⟩
  have hm : Mono ((etalePullback h).map φ) := inferInstance
  have hi : Function.Injective (((etalePullback h).map φ).hom.app (op (Scheme.Etale.top X'))) := by
    have h₂ : Mono ((etalePullback h).map φ).hom := inferInstanceAs (Mono ((sheafToPresheaf _ _).map ((etalePullback h).map φ)))
    exact (mono_iff_injective _).1 inferInstance
  refine hi ?_
  rw [← etaleSectionsRestrict_map, hy]
  exact congrArg _ hx

end SGA.SGA4.ExposeXII
