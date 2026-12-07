/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.GroupScheme.BaseChangeTransitivity
import SGA.Foundations.GroupScheme.KernelScheme
import SGA.SGA3.ExposeIX.Descent

/-!
# Homomorphisms of groups of multiplicative type are locally of the form `D(v)`

* `diagonalizableGroupPoints_baseChange`: the characters of `M` defined by a point of the base change of `D_S(M)`.
* `exists_local_form_of_isSplitBy`: a homomorphism `D_S(M) ⟶ D_S(N)`, with `N` finitely generated, is locally on
  `S` of the form `D(v)` (SGA 3 VIII 3.4, in terms of base change).
* `IsMultiplicativeType.exists_local_form`: a homomorphism `G ⟶ H` of groups of multiplicative type, with `H` of
  finite type, is of this form locally on `S` for the fpqc topology.

## References

* SGA 3, Exposé VIII, 3.4; Exposé IX, 2.7.
-/

universe u

open CategoryTheory Limits Opposite AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
open MonObj SGA.SGA3.ExposeVIII

namespace SGA.SGA3.ExposeIX

variable {S : Scheme.{u}} {G H : Grp (Over S)} {M N : Type u} [CommGroup M] [CommGroup N]

section Points

variable {T : Scheme.{u}} (f : T ⟶ S)

/-- The character of `M` defined by a point of the base change of `D_S(M)`. -/
lemma diagonalizableGroupPoints_baseChange {X : Over T}
    (x : X ⟶ (Over.pullback f).obj (diagonalizableGroup S M)) :
    diagonalizableGroupPoints X (x ≫ (baseChangeDiagonalizableGroupIso (M := M) f).hom.hom.hom) =
      diagonalizableGroupPoints ((Over.map f).obj X)
        (GroupScheme.pointsMulEquiv f (diagonalizableGroup S M) X x) := by
  have h := yonedaGrpFullyFaithful.map_preimage (X := (GroupScheme.baseChange f).obj (Grp.mk (diagonalizableGroup S M)))
    (Y := Grp.mk (diagonalizableGroup T M)) (GroupScheme.yonedaGrpObjPullbackIso f (diagonalizableGroup S M) ≪≫
      Functor.isoWhiskerLeft (Over.map f).op yonedaGrpObjDiagonalizableGroupIso ≪≫
      (yonedaGrpObjDiagonalizableGroupIso (S := T) (M := M)).symm).hom
  have h' := congr(($(h).app (op X)).hom x)
  have h'' := congrArg (diagonalizableGroupPoints X) h'
  refine Eq.trans h'' ?_
  exact MulEquiv.apply_symm_apply (diagonalizableGroupPoints X) _

/-- The homomorphisms `D(v)` commute with base change. -/
lemma baseChange_map_diagonalizableMap (v : N →* M) :
    (GroupScheme.baseChange f).map (Grp.ofHom (diagonalizableMap S v)) =
      (baseChangeDiagonalizableGroupIso f).hom ≫ Grp.ofHom (diagonalizableMap T v) ≫
        (baseChangeDiagonalizableGroupIso f).inv := by
  have key (X : Over T) (x : X ⟶ (Over.pullback f).obj (diagonalizableGroup S M)) :
      diagonalizableGroupPoints X ((x ≫ (Over.pullback f).map (diagonalizableMap S v)) ≫
          (baseChangeDiagonalizableGroupIso (M := N) f).hom.hom.hom) =
        diagonalizableGroupPoints X ((x ≫ (baseChangeDiagonalizableGroupIso (M := M) f).hom.hom.hom) ≫
          diagonalizableMap T v) := by
    refine (diagonalizableGroupPoints_baseChange f _).trans ?_
    refine Eq.trans ?_ (diagonalizableGroupPoints_diagonalizableMap v _).symm
    refine (congrArg (diagonalizableGroupPoints _) (GroupScheme.pointsMulEquiv_comp_map f
      (Grp.ofHom (A := diagonalizableGroup S M) (B := diagonalizableGroup S N) (diagonalizableMap S v)) x)).trans ?_
    refine (diagonalizableGroupPoints_diagonalizableMap v _).trans ?_
    exact (congrArg (fun χ ↦ MonoidHom.comp χ v) (diagonalizableGroupPoints_baseChange f x).symm)
  rw [← Category.assoc, Iso.eq_comp_inv]
  refine Grp.hom_ext _ _ ?_
  refine yoneda.map_injective ?_
  ext X x
  refine (diagonalizableGroupPoints X.unop).injective ?_
  exact key X.unop x

end Points

section LocalForm

/-- A homomorphism `D_S(M) ⟶ D_S(N)`, with `N` finitely generated, is locally on `S` of the form `D(v)`. -/
theorem exists_local_form_diagonalizable [Group.FG N]
    (u : Grp.mk (diagonalizableGroup S M) ⟶ Grp.mk (diagonalizableGroup S N)) (s : S) :
    ∃ U : S.Opens, s ∈ U ∧ ∃ v : N →* M, ∀ (T : Scheme.{u}) (f : T ⟶ S), Set.range f ⊆ U →
      (GroupScheme.baseChange f).map u = (baseChangeDiagonalizableGroupIso f).hom ≫
        Grp.ofHom (diagonalizableMap T v) ≫ (baseChangeDiagonalizableGroupIso f).inv := by
  let φ : characterFunctor S M ⟶ characterFunctor S N := (yonedaGrpDiagonalizableGroupIso S M).inv ≫
    yonedaGrp.map u ≫ (yonedaGrpDiagonalizableGroupIso S N).hom
  have hφ {X : Over S} (x : X ⟶ diagonalizableGroup S M) :
      diagonalizableGroupPoints X (x ≫ u.hom.hom) =
        (show N →* Γ(X.left, ⊤)ˣ from (φ.app (op X)).hom (diagonalizableGroupPoints X x)) := by
    have : (diagonalizableGroupPoints X).symm (diagonalizableGroupPoints X x) = x :=
      MulEquiv.symm_apply_apply _ _
    change _ = diagonalizableGroupPoints X
      ((diagonalizableGroupPoints X).symm (diagonalizableGroupPoints X x) ≫ u.hom.hom)
    rw [this]
  obtain ⟨U, hsU, v, hv⟩ := exists_open_eq_characterFunctorMap _ φ s
  refine ⟨U, hsU, v, fun T f hf ↦ ?_⟩
  have key (X : Over T) (x : X ⟶ (Over.pullback f).obj (diagonalizableGroup S M)) :
      diagonalizableGroupPoints X ((x ≫ (Over.pullback f).map u.hom.hom) ≫
          (baseChangeDiagonalizableGroupIso (M := N) f).hom.hom.hom) =
        diagonalizableGroupPoints X ((x ≫ (baseChangeDiagonalizableGroupIso (M := M) f).hom.hom.hom) ≫
          diagonalizableMap T v) := by
    refine (diagonalizableGroupPoints_baseChange f _).trans ?_
    refine Eq.trans ?_ (diagonalizableGroupPoints_diagonalizableMap v _).symm
    refine (congrArg (diagonalizableGroupPoints _) (GroupScheme.pointsMulEquiv_comp_map f u x)).trans ?_
    refine (hφ (X := (Over.map f).obj X) _).trans ?_
    refine Eq.trans ?_ (congrArg (fun χ ↦ MonoidHom.comp χ v)
      (diagonalizableGroupPoints_baseChange f x).symm)
    rw [hv ((Over.map f).obj X)]
    · rfl
    · rintro _ ⟨y, rfl⟩
      exact hf ⟨X.hom y, rfl⟩
  rw [← Category.assoc, Iso.eq_comp_inv]
  refine Grp.hom_ext _ _ ?_
  refine yoneda.map_injective ?_
  ext X x
  refine (diagonalizableGroupPoints X.unop).injective ?_
  exact key X.unop x

/-- Let `G` and `H` be isomorphic to `D_S(M)` and `D_S(N)`, with `N` finitely generated. A homomorphism `G ⟶ H` is
locally on `S` of the form `D(v)`, in the following sense. -/
theorem exists_local_form_of_isSplitBy [Group.FG N] (hG : IsSplitBy G M) (hH : IsSplitBy H N)
    (u : G ⟶ H) (s : S) : ∃ U : S.Opens, s ∈ U ∧ ∃ v : N →* M, ∀ (T : Scheme.{u}) (f : T ⟶ S),
      Set.range f ⊆ U → ∃ (e : (GroupScheme.baseChange f).obj G ≅ Grp.mk (diagonalizableGroup T M))
        (e' : (GroupScheme.baseChange f).obj H ≅ Grp.mk (diagonalizableGroup T N)),
        (GroupScheme.baseChange f).map u = e.hom ≫ Grp.ofHom (diagonalizableMap T v) ≫ e'.inv := by
  obtain ⟨e⟩ := hG
  obtain ⟨e'⟩ := hH
  obtain ⟨U, hs, v, hv⟩ := exists_local_form_diagonalizable (e.inv ≫ u ≫ e'.hom) s
  refine ⟨U, hs, v, fun T f hf ↦ ⟨(GroupScheme.baseChange f).mapIso e ≪≫ baseChangeDiagonalizableGroupIso f,
    (GroupScheme.baseChange f).mapIso e' ≪≫ baseChangeDiagonalizableGroupIso f, ?_⟩⟩
  have h := hv T f hf
  rw [Functor.map_comp, Functor.map_comp, ← Functor.mapIso_inv, Iso.inv_comp_eq, ← Functor.mapIso_hom,
    ← Iso.eq_comp_inv] at h
  rw [h]
  simp only [Iso.trans_hom, Iso.trans_inv, Category.assoc, Functor.mapIso_hom, Functor.mapIso_inv]

/-- Two groups of multiplicative type are split, near every point of `S`, by the same faithfully flat and quasi-compact
morphism. -/
theorem IsMultiplicativeType.exists_common_splitting (hG : IsMultiplicativeType G)
    (hH : IsMultiplicativeType H) (s : S) :
    ∃ (U : S.Opens) (S' : Scheme.{u}) (f : S' ⟶ U) (M N : Type u) (_ : CommGroup M) (_ : CommGroup N),
      s ∈ U ∧ Flat f ∧ Surjective f ∧ QuasiCompact f ∧
        IsSplitBy ((GroupScheme.baseChange (f ≫ U.ι)).obj G) M ∧
        IsSplitBy ((GroupScheme.baseChange (f ≫ U.ι)).obj H) N := by
  obtain ⟨U₁, S₁, f₁, hs₁, _, _, _, M, _, hM⟩ := hG s
  obtain ⟨U₂, S₂, f₂, hs₂, _, _, _, N, _, hN⟩ := hH s
  let j₁ : (U₁ ⊓ U₂ : S.Opens).toScheme ⟶ U₁ := S.homOfLE inf_le_left
  let j₂ : (U₁ ⊓ U₂ : S.Opens).toScheme ⟶ U₂ := S.homOfLE inf_le_right
  let g₁ : pullback f₁ j₁ ⟶ _ := pullback.snd f₁ j₁
  let g₂ : pullback f₂ j₂ ⟶ _ := pullback.snd f₂ j₂
  refine ⟨U₁ ⊓ U₂, pullback g₁ g₂, pullback.fst g₁ g₂ ≫ g₁, M, N, inferInstance, inferInstance, ⟨hs₁, hs₂⟩,
    inferInstance, inferInstance, inferInstance, ?_, ?_⟩
  · refine IsSplitBy.of_comp (f := f₁ ≫ U₁.ι) hM (pullback.fst g₁ g₂ ≫ pullback.fst f₁ j₁) ?_
    simp only [Category.assoc, g₁]
    rw [pullback.condition_assoc, Scheme.homOfLE_ι]
  · refine IsSplitBy.of_comp (f := f₂ ≫ U₂.ι) hN (pullback.snd g₁ g₂ ≫ pullback.fst f₂ j₂) ?_
    rw [pullback.condition]
    simp only [Category.assoc, g₂]
    rw [pullback.condition_assoc, Scheme.homOfLE_ι]

/-- The types of a group scheme of finite type are finitely generated. -/
lemma IsSplitBy.fg {T : Scheme.{u}} [Nonempty T] (f : T ⟶ S) [LocallyOfFiniteType G.X.hom]
    (h : IsSplitBy ((GroupScheme.baseChange f).obj G) M) : Group.FG M :=
  (locallyOfFiniteType_diagonalizableGroup_iff T M).mp (h.of_hom (P := @LocallyOfFiniteType) inferInstance)

variable {P : MorphismProperty Scheme.{u}}

lemma hom_left_iff_of_iso (P : MorphismProperty Scheme.{u}) [P.RespectsIso] {G' H' : Grp (Over S)}
    {u : G ⟶ H} {u' : G' ⟶ H'} (e : G ≅ G') (e' : H ≅ H') (h : u = e.hom ≫ u' ≫ e'.inv) :
    P u.hom.hom.left ↔ P u'.hom.hom.left := by
  subst h
  let j : G.X.left ≅ G'.X.left := (Over.forget S).mapIso ((Grp.forget _).mapIso e)
  let j' : H.X.left ≅ H'.X.left := (Over.forget S).mapIso ((Grp.forget _).mapIso e')
  change P (j.hom ≫ u'.hom.hom.left ≫ j'.inv) ↔ _
  rw [P.cancel_left_of_respectsIso, P.cancel_right_of_respectsIso]

/-- Let `P` be a property of morphisms which is local on the target for the fpqc topology. If the homomorphisms
`D_T(M) ⟶ D_T(N)` which are isomorphic to base changes of `u` have the property `P`, so does `u`. -/
theorem IsMultiplicativeType.hom_left_of_forall [IsZariskiLocalAtTarget P]
    [P.DescendsAlong (@Surjective ⊓ @Flat ⊓ @QuasiCompact)] (hG : IsMultiplicativeType G)
    (hH : IsMultiplicativeType H) [LocallyOfFiniteType H.X.hom] (u : G ⟶ H)
    (hP : ∀ (T : Scheme.{u}) (f : T ⟶ S) (M N : Type u) [CommGroup M] [CommGroup N] (v : N →* M)
      (e : (GroupScheme.baseChange f).obj G ≅ Grp.mk (diagonalizableGroup T M))
      (e' : (GroupScheme.baseChange f).obj H ≅ Grp.mk (diagonalizableGroup T N)), Nonempty T → Group.FG N →
      (GroupScheme.baseChange f).map u = e.hom ≫ Grp.ofHom (diagonalizableMap T v) ≫ e'.inv →
        P (diagonalizableMap T v).left) : P u.hom.hom.left := by
  refine of_fpqc_local u.hom.hom fun s ↦ ?_
  obtain ⟨U, S', f, M, N, _, _, hs, h1, h2, h3, hM, hN⟩ := hG.exists_common_splitting hH s
  have : Nonempty S' := by
    obtain ⟨y, -⟩ := f.surjective ⟨s, hs⟩
    exact ⟨y⟩
  have := hN.fg
  refine ⟨U, S', f, hs, h1, h2, h3, ?_⟩
  have key : P ((GroupScheme.baseChange (f ≫ U.ι)).map u).hom.hom.left := by
    refine of_fpqc_local _ fun x ↦ ?_
    obtain ⟨V, hx, v, hv⟩ := exists_local_form_of_isSplitBy hM hN ((GroupScheme.baseChange (f ≫ U.ι)).map u) x
    refine ⟨V, V, 𝟙 _, hx, inferInstance, inferInstance, inferInstance, ?_⟩
    obtain ⟨e, e', he⟩ := hv V (𝟙 _ ≫ V.ι) (by rw [Category.id_comp, Scheme.Opens.range_ι])
    have : Nonempty V := ⟨⟨x, hx⟩⟩
    have hc := GroupScheme.baseChangeComp_naturality (f ≫ U.ι) (𝟙 _ ≫ V.ι) u
    rw [← Iso.eq_comp_inv, he] at hc
    have h4 := hP V ((𝟙 _ ≫ V.ι) ≫ f ≫ U.ι) M N v (GroupScheme.baseChangeComp (f ≫ U.ι) (𝟙 _ ≫ V.ι) G ≪≫ e)
      (GroupScheme.baseChangeComp (f ≫ U.ι) (𝟙 _ ≫ V.ι) H ≪≫ e') inferInstance inferInstance (by
        rw [hc]
        simp only [Iso.trans_hom, Iso.trans_inv, Category.assoc])
    refine (hom_left_iff_of_iso P e e' he).mpr h4
  exact key

end LocalForm

end SGA.SGA3.ExposeIX
