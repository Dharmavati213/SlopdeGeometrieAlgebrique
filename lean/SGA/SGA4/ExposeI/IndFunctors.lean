/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.Ind.Adjoint
import SGA.Foundations.Ind.FunctorCategory
import SGA.Foundations.Ind.Generators
import Mathlib.CategoryTheory.Limits.Presheaf

/-!
# SGA 4 I 8.4–8.9, 8.11: functors on categories of ind-objects

`Ind(f)` is `CategoryTheory.Ind.map f`, the canonical extension `f̄` of 8.7.2 is `Ind.extend f` and
the functor `lim_C` of 8.7.1 is `Ind.colimFunctor C` (`SGA/Foundations/Ind/`). "Essentially small"
index categories are replaced by small ones, as in mathlib's `Ind C`.

* I 8.2.5: maps of ind-objects.
* I 8.6.1–8.6.5: `Ind(f)`; when it is faithful, fully faithful, an equivalence.
* I 8.7.1–8.7.7: the universal property of `Ind C`; when `f̄` is fully faithful, an equivalence.
* I 8.8.1, 8.8.2: diagrams of ind-objects with one index category; 8.8.6 b) (small discrete
  categories).
* I 8.9.2–8.9.5, 8.9.7, 8.9.8: finite limits and colimits of ind-objects; exactness of `Ind(f)`.
* I 8.11.1–8.11.4: ind-adjoints.

Not here: 8.8.3 and 8.8.5 (a finite rigid category is admissible). So 8.9.7 is about finite
*admissible* categories; parallel pairs and finite discrete categories are admissible, and this is
enough for 8.9.8.
-/

universe w v u u' v' u'' v''

open CategoryTheory Limits Opposite

namespace SGA.SGA4.ExposeI

variable {C : Type u} [Category.{v} C]

/-! ### 8.2, 8.4: maps of ind-objects -/

/-- I.8.2.5 (second half of 8.2.5.1): `Hom(X, “colim” Y_j) = colim_j Hom(X, Y_j)` for `X ∈ C`. -/
theorem exists_hom_of_ind_colimit {J : Type v} [SmallCategory J] [IsFiltered J] {K : J ⥤ C}
    {c : Cocone (K ⋙ Ind.yoneda)} (hc : IsColimit c) (X : C) :
    (∀ a : Ind.yoneda.obj X ⟶ c.pt, ∃ (j : J) (p : X ⟶ K.obj j), Ind.yoneda.map p ≫ c.ι.app j = a) ∧
      ∀ {i j : J} (p : X ⟶ K.obj i) (q : X ⟶ K.obj j),
        Ind.yoneda.map p ≫ c.ι.app i = Ind.yoneda.map q ≫ c.ι.app j →
          ∃ (k : J) (s : i ⟶ k) (t : j ⟶ k), p ≫ K.map s = q ≫ K.map t := by
  constructor
  · intro a
    obtain ⟨j, p, hp⟩ := IsFinitelyPresentable.exists_hom_of_isColimit hc a
    obtain ⟨p', rfl⟩ := (Ind.yoneda (C := C)).map_surjective (X := X) (Y := K.obj j) p
    exact ⟨j, p', hp⟩
  · intro i j p q h
    obtain ⟨k, s, t, hst⟩ := IsFinitelyPresentable.exists_eq_of_isColimit hc (i := i) (j := j)
      (Ind.yoneda.map p) (Ind.yoneda.map q) h
    exact ⟨k, s, t, Ind.yoneda.map_injective (by
      rw [Functor.map_comp, Functor.map_comp]
      exact hst)⟩

/-- I.8.4.4: `X` is an essentially constant ind-object if it is isomorphic to an object of `C`.
These objects form a category equivalent to `C`. -/
noncomputable def essentiallyConstantEquivalence :
    C ≌ (Ind.yoneda (C := C)).EssImageSubcategory :=
  (Ind.yoneda (C := C)).toEssImage.asEquivalence

/-! ### 8.6: the functor `Ind(f)` -/

section

variable {C' : Type u'} [Category.{v} C'] {C'' : Type u''} [Category.{v} C''] (f : C ⥤ C')

/-- I.8.6.1 (formula 8.6.1.2): `Ind(f)(“colim” X_i) = “colim” f(X_i)`. -/
theorem nonempty_indMap_lim (I : Type v) [SmallCategory I] [IsFiltered I] (X : I ⥤ C) :
    Nonempty ((Ind.map f).obj ((Ind.lim I).obj X) ≅ (Ind.lim I).obj (X ⋙ f)) :=
  ⟨(Ind.limCompMap f I).app X⟩

/-- I.8.6.1 (formulas 8.6.1.6, 8.6.1.7): `Ind(gf) = Ind(g) Ind(f)` and `Ind(id) = id`, as
isomorphisms of functors (SGA has equalities). -/
theorem nonempty_indMap_comp (g : C' ⥤ C'') :
    Nonempty (Ind.map (f ⋙ g) ≅ Ind.map f ⋙ Ind.map g) ∧ Nonempty (Ind.map (𝟭 C) ≅ 𝟭 (Ind C)) :=
  ⟨⟨Ind.mapComp f g⟩, ⟨Ind.mapId⟩⟩

/-- The Yoneda functor with a trivial change of universe is the Yoneda functor. -/
def uliftYonedaIsoYoneda (C : Type u) [Category.{v} C] :
    uliftYoneda.{v} ≅ (yoneda : C ⥤ Cᵒᵖ ⥤ Type v) :=
  Functor.isoWhiskerLeft yoneda
    ((Functor.whiskeringRight _ _ _).mapIso uliftFunctorTrivial) ≪≫
    NatIso.ofComponents fun X ↦ Functor.rightUnitor _

/-- I.8.6.2 (formula 8.6.2.3): `f_! L_C = L_{C'} Ind(f)`, when the left adjoint `f_!` of
`F ↦ F ∘ f` exists on presheaves (for example for `C` small). -/
noncomputable def indMapCompInclusionIso
    [∀ F : Cᵒᵖ ⥤ Type v, f.op.HasLeftKanExtension F] :
    Ind.map f ⋙ Ind.inclusion C' ≅ Ind.inclusion C ⋙ f.op.lan :=
  have : PreservesFilteredColimitsOfSize.{v, v} (Ind.map f ⋙ Ind.inclusion C') :=
    ⟨fun _ _ _ ↦ inferInstance⟩
  have : PreservesColimitsOfSize.{v, v} (f.op.lan : (Cᵒᵖ ⥤ Type v) ⥤ _) :=
    (f.op.lanAdjunction (Type v)).leftAdjoint_preservesColimits
  have : PreservesFilteredColimitsOfSize.{v, v} (Ind.inclusion C ⋙ f.op.lan) :=
    ⟨fun _ _ _ ↦ inferInstance⟩
  Ind.natIsoOfYoneda _ _ ((Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight (Ind.mapIso f) _ ≪≫ Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft f (Ind.yonedaCompInclusion ≪≫ (uliftYonedaIsoYoneda C').symm) ≪≫
    Presheaf.compULiftYonedaIsoULiftYonedaCompLan.{v} f ≪≫
    Functor.isoWhiskerRight (uliftYonedaIsoYoneda C) f.op.lan ≪≫
    Functor.isoWhiskerRight Ind.yonedaCompInclusion.symm f.op.lan ≪≫ Functor.associator _ _ _)

/-- I.8.6.3: `Ind(f)` commutes with small filtered colimits and extends `f`. -/
theorem indMap_preservesFilteredColimits :
    PreservesFilteredColimitsOfSize.{v, v} (Ind.map f) ∧
      Nonempty (Ind.yoneda ⋙ Ind.map f ≅ f ⋙ Ind.yoneda) :=
  ⟨inferInstance, ⟨Ind.mapIso f⟩⟩

/-- I.8.6.3, last remark: these two properties characterize `Ind(f)` up to a unique isomorphism. -/
theorem existsUnique_iso_indMap (F : Ind C ⥤ Ind C') [PreservesFilteredColimitsOfSize.{v, v} F]
    (e : Ind.yoneda ⋙ F ≅ f ⋙ Ind.yoneda) :
    ∃! φ : F ≅ Ind.map f,
      Functor.whiskerLeft Ind.yoneda φ.hom = e.hom ≫ (Ind.mapIso f).inv := by
  refine ⟨Ind.natIsoOfYoneda F (Ind.map f) (e ≪≫ (Ind.mapIso f).symm),
    Ind.whiskerLeft_natTransEquiv_symm _ _ _, fun ψ hψ ↦ Iso.ext ?_⟩
  exact (Ind.natTransEquiv _ _).injective
    (hψ.trans (Ind.whiskerLeft_natTransEquiv_symm _ _ _).symm)

/-- I.8.6.4 a): `Ind(f)` is faithful (fully faithful) if and only if `f` is. -/
theorem indMap_faithful_iff : ((Ind.map f).Faithful ↔ f.Faithful) ∧
    (((Ind.map f).Full ∧ (Ind.map f).Faithful) ↔ (f.Full ∧ f.Faithful)) :=
  ⟨Ind.map_faithful_iff f, Ind.map_full_and_faithful_iff f⟩

/-- I.8.6.4 b): `Ind(f)` is an equivalence if and only if `f` is fully faithful and every object of
`C'` is a direct factor of an object in the image of `f`. -/
theorem indMap_isEquivalence_iff : (Ind.map f).IsEquivalence ↔
    (f.Full ∧ f.Faithful ∧ ∀ Y : C', ∃ X : C, Nonempty (Retract Y (f.obj X))) :=
  Ind.map_isEquivalence_iff f

/-- I.8.6.5: in `Ind C` projectors have images. (Every functor commutes with them.) -/
theorem ind_isIdempotentComplete : IsIdempotentComplete (Ind C) :=
  inferInstance

end

/-! ### 8.7: the universal property -/

section

variable {E : Type u'} [Category.{v'} E]

/-- I.8.7.1 (formula 8.7.1.2): the colimit in `C` of a filtered system represents the maps from the
ind-object `“colim” X_i` to the objects of `C`. The bijection sends a map of ind-objects to the
cocone of its restrictions. -/
noncomputable def indColimitHomEquiv {J : Type v} [SmallCategory J] [IsFiltered J] {K : J ⥤ C}
    {c : Cocone (K ⋙ Ind.yoneda)} (hc : IsColimit c) {d : Cocone K} (hd : IsColimit d) (Y : C) :
    (d.pt ⟶ Y) ≃ (c.pt ⟶ Ind.yoneda.obj Y) where
  toFun a := hc.desc (Ind.yoneda.mapCocone (d.extend a))
  invFun b := hd.desc
    { pt := Y
      ι :=
        { app := fun j ↦ Ind.yoneda.preimage (c.ι.app j ≫ b)
          naturality := fun i j t ↦ Ind.yoneda.map_injective (by
            have h := c.w t
            simp at h ⊢
            rw [reassoc_of% h]) } }
  left_inv a := hd.hom_ext fun j ↦ Ind.yoneda.map_injective (by simp)
  right_inv b := hc.hom_ext fun j ↦ by simp

/-- I.8.7.1 (8.7.1.5): if `C` has small filtered colimits, the functor `“colim” X_i ↦ colim X_i` is
left adjoint to `C → Ind C`. -/
theorem nonempty_adjunction_colimFunctor [HasFilteredColimitsOfSize.{v, v} C] :
    Nonempty (Ind.colimFunctor C ⊣ Ind.yoneda) :=
  ⟨Ind.adjunction C⟩

/-- I.8.7.1.7: this functor commutes with colimits, and its restriction to `C` is the identity. -/
theorem colimFunctor_preservesColimits [HasFilteredColimitsOfSize.{v, v} C] :
    PreservesColimitsOfSize.{w, w} (Ind.colimFunctor C) ∧
      Nonempty (Ind.yoneda ⋙ Ind.colimFunctor C ≅ 𝟭 C) :=
  ⟨(Ind.adjunction C).leftAdjoint_preservesColimits, ⟨Ind.yonedaCompColimFunctor C⟩⟩

/-- I.8.7.2: `f : C → E` extends to a functor `f̄` on `Ind C` that commutes with small filtered
colimits. It is `Ind(f)` followed by the colimit, and `f̄(“colim” X_i) = colim f(X_i)`. -/
theorem indExtend_spec [HasFilteredColimitsOfSize.{v, v} E] (f : C ⥤ E) :
    PreservesFilteredColimitsOfSize.{v, v} (Ind.extend f) ∧
      Nonempty (Ind.yoneda ⋙ Ind.extend f ≅ f) ∧
      ∀ (I : Type v) [SmallCategory I] [IsFiltered I],
        Nonempty (Ind.lim I ⋙ Ind.extend f ≅ (Functor.whiskeringRight I C E).obj f ⋙ colim) :=
  ⟨inferInstance, ⟨Ind.extendIso f⟩, fun I _ _ ↦ ⟨Ind.limCompExtend f I⟩⟩

/-- I.8.7.2 (8.7.2.2): `f̄` is `Ind(f)` followed by the colimit. -/
theorem nonempty_indExtend_iso {E : Type u'} [Category.{v} E] [HasFilteredColimitsOfSize.{v, v} E]
    (f : C ⥤ E) : Nonempty (Ind.map f ⋙ Ind.colimFunctor E ≅ Ind.extend f) :=
  ⟨Ind.mapCompExtend f (𝟭 E)⟩

/-- I.8.7.3: `Ind C` is universal for small filtered colimits: the functors `Ind C → E` that commute
with small filtered colimits are the same as the functors `C → E`. The equivalence is the
restriction to `C`. -/
theorem restriction_isEquivalence [HasFilteredColimitsOfSize.{v, v} E] :
    (Ind.restriction C E).IsEquivalence :=
  inferInstance

/-- I.8.7.5 a): `f̄` is fully faithful if and only if `f` is, and the objects `f(X)` satisfy the
condition (PF): `Hom(f(X), -)` commutes with the colimits in `E` of the small filtered systems of
objects of `C`. SGA takes for `f` the inclusion of a full subcategory. -/
theorem indExtend_fullyFaithful_iff [HasFilteredColimitsOfSize.{v, v} E] (f : C ⥤ E) :
    ((Ind.extend f).Full ∧ (Ind.extend f).Faithful) ↔
      (f.Full ∧ f.Faithful ∧ ∀ X : C, Ind.IsCompactRelativeTo f (f.obj X)) :=
  Ind.extend_full_and_faithful_iff f

/-- I.8.7.5 b): `f̄` is an equivalence if and only if (i) `f` is fully faithful and the `f(X)`
satisfy (PF), (ii) `C` is dense in `E` (for a full subcategory this is SGA's "generating by strict
epimorphisms") and (iii) the categories `C/Y` are filtered and cofinally small. -/
theorem indExtend_isEquivalence_iff [HasFilteredColimitsOfSize.{v, v} E] [LocallySmall.{v} E]
    (f : C ⥤ E) : (Ind.extend f).IsEquivalence ↔
      (f.Full ∧ f.Faithful ∧ (∀ X : C, Ind.IsCompactRelativeTo f (f.obj X)) ∧ f.IsDense ∧
        ∀ Y : E, IsFiltered (CostructuredArrow f Y) ∧ FinallySmall.{v} (CostructuredArrow f Y)) :=
  Ind.extend_isEquivalence_iff f

/-- I.8.7.5.2: if `f̄` is fully faithful, its essential image consists of the `Y` for which `C/Y` is
filtered and cofinally small and `Y` is the colimit of `C/Y → E`. -/
theorem indExtend_essImage_iff [HasFilteredColimitsOfSize.{v, v} E] [LocallySmall.{v} E] (f : C ⥤ E)
    [(Ind.extend f).Full] [(Ind.extend f).Faithful] [f.Faithful] (Y : E) :
    (Ind.extend f).essImage Y ↔
      (IsFiltered (CostructuredArrow f Y) ∧ FinallySmall.{v} (CostructuredArrow f Y) ∧
        f.isDenseAt Y) :=
  Ind.mem_essImage_extend_iff f Y

end

section

variable {E : Type u'} [Category.{v} E] [HasFilteredColimitsOfSize.{v, v} E]

omit [HasFilteredColimitsOfSize.{v, v} E] in
/-- I.8.7.6, first assertion: a colimit of finitely many objects of `E_PF` is in `E_PF` (mathlib's
`isFinitelyPresentable`). -/
theorem isFinitelyPresentable_of_finite_colimit {J : Type} [SmallCategory J] [FinCategory J]
    {K : J ⥤ E} {c : Cocone K} (hc : IsColimit c) (hK : ∀ j, IsFinitelyPresentable.{v} (K.obj j)) :
    IsFinitelyPresentable.{v} c.pt :=
  (ObjectProperty.isFinitelyPresentable.{v} E).prop_of_isColimit hc hK

/-- I.8.7.6, second assertion: `Ind(E_PF) → E` is fully faithful. -/
theorem indExtend_isFinitelyPresentable_fullyFaithful :
    (Ind.extend (ObjectProperty.isFinitelyPresentable.{v} E).ι).Full ∧
      (Ind.extend (ObjectProperty.isFinitelyPresentable.{v} E).ι).Faithful :=
  Ind.extend_ι_full_and_faithful _ le_rfl

/-- I.8.7.6, last assertion: if `E` has finite colimits, `E_PF` is essentially small and generates
`E` by strict epimorphisms, then `Ind(E_PF) → E` is an equivalence. -/
theorem indExtend_isFinitelyPresentable_isEquivalence [HasFiniteColimits E]
    [EssentiallySmall.{v} (ObjectProperty.isFinitelyPresentable.{v} E).FullSubcategory]
    [(ObjectProperty.isFinitelyPresentable.{v} E).ι.IsDense] :
    (Ind.extend (ObjectProperty.isFinitelyPresentable.{v} E).ι).IsEquivalence :=
  Ind.extend_isEquivalence_of_le _ _ (fun _ _ _ ↦ inferInstance) le_rfl le_rfl

variable [HasFiniteColimits E] (P : ObjectProperty E) [EssentiallySmall.{v} P.FullSubcategory]

/-- I.8.7.7, (i) ⇔ (ii), for a full subcategory given by a property `P` of objects of `E`.
("Generating by strict epimorphisms" is density.) -/
theorem indExtend_isEquivalence_iff_retract : (Ind.extend P.ι).IsEquivalence ↔
    (P.ι.IsDense ∧ P ≤ ObjectProperty.isFinitelyPresentable.{v} E ∧
      ∀ Y : E, IsFinitelyPresentable.{v} Y → ∃ X : E, P X ∧ Nonempty (Retract Y X)) :=
  Ind.extend_isEquivalence_iff_retract P

/-- I.8.7.7, (i) ⇔ (ii bis), for `P` stable under direct factors. -/
theorem indExtend_isEquivalence_iff_eq [P.IsStableUnderRetracts] : (Ind.extend P.ι).IsEquivalence ↔
    (P.ι.IsDense ∧ P = ObjectProperty.isFinitelyPresentable.{v} E) :=
  Ind.extend_isEquivalence_iff_eq P

/-- I.8.7.7, (i) ⇔ (iii bis), for `P` stable under direct factors. SGA's condition (iii) only asks
that finite colimits exist in the subcategory. This is too weak: take for `E` the presheaves on the
category `C` of finite sets. Then `C` is dense in `E`, has finite colimits and consists of finitely
presentable objects, but `Ind C → E` is not an equivalence (the empty presheaf is not
ind-representable). -/
theorem indExtend_isEquivalence_iff_finiteColimits [P.IsStableUnderRetracts] :
    (Ind.extend P.ι).IsEquivalence ↔
      (P.ι.IsDense ∧ P ≤ ObjectProperty.isFinitelyPresentable.{v} E ∧
        ∀ (J : Type) [SmallCategory J] [FinCategory J], P.IsClosedUnderColimitsOfShape J) :=
  Ind.extend_isEquivalence_iff_closedUnderFiniteColimits P

end

/-! ### 8.8: diagrams of ind-objects -/

/-- I.8.8.1: `J` is admissible for `C` if and only if `Ind(Hom(J, C)) → Hom(J, Ind C)` is
essentially surjective. -/
theorem diagramFunctor_essSurj_iff (J : Type v) [SmallCategory J] :
    (Ind.diagramFunctor C J).EssSurj ↔ Ind.IsAdmissible C J :=
  Ind.diagramFunctor_essSurj_iff C J

/-- I.8.8.2: for `J` finite, `Ind(Hom(J, C)) → Hom(J, Ind C)` is fully faithful; so `J` is
admissible if and only if this functor is an equivalence. (SGA: `J` equivalent to a finite
category.) -/
theorem diagramFunctor_fullyFaithful (J : Type v) [SmallCategory J] [FinCategory J] :
    (Ind.diagramFunctor C J).Full ∧ (Ind.diagramFunctor C J).Faithful ∧
      ((Ind.diagramFunctor C J).IsEquivalence ↔ Ind.IsAdmissible C J) := by
  obtain ⟨_, _⟩ := Ind.diagramFunctor_full_and_faithful C J
  refine ⟨inferInstance, inferInstance, ?_⟩
  rw [← Ind.diagramFunctor_essSurj_iff C J]
  exact ⟨fun _ ↦ inferInstance, fun _ ↦ { }⟩

/-- I.8.8.6 b) (exercise) and the case of I.8.8.5 that gives the equalizers: small discrete
categories and the parallel pair are admissible for every category. -/
theorem isAdmissible_discrete_and_parallelPair (α : Type v) :
    Ind.IsAdmissible C (Discrete α) ∧ Ind.IsAdmissible C WalkingParallelPair :=
  ⟨Ind.isAdmissible_discrete α, Ind.isAdmissible_walkingParallelPair⟩

/-! ### 8.9: exactness -/

section

variable {J : Type w} [SmallCategory J] [FinCategory J] {I : Type v} [SmallCategory I]
  [IsFiltered I]
  {φ : J ⥤ Ind C} {Φ : J ⥤ I ⥤ C} (e : Φ ⋙ Ind.lim I ≅ φ)

include e in
/-- I.8.9.2 (8.9.2.1): `lim_j φ(j) = “colim”_i lim_j Φ(j, i)` for `J` finite. -/
theorem ind_limit_of_indexed [∀ i, HasLimit (Φ.flip.obj i)] :
    ∃ _ : HasLimit φ, Nonempty (limit φ ≅ (Ind.lim I).obj (limit Φ)) :=
  have := Ind.hasLimit_of_indexed e
  ⟨this, ⟨Ind.limitIso e⟩⟩

include e in
/-- I.8.9.2 (8.9.2.2): `colim_j φ(j) = “colim”_i colim_j Φ(j, i)` for `J` finite. -/
theorem ind_colimit_of_indexed [∀ i, HasColimit (Φ.flip.obj i)] :
    ∃ _ : HasColimit φ, Nonempty (colimit φ ≅ (Ind.lim I).obj (colimit Φ)) :=
  have := Ind.hasColimit_of_indexed e
  ⟨this, ⟨Ind.colimitIso e⟩⟩

end

section

variable {J : Type w} [SmallCategory J] [FinCategory J]

/-- I.8.9.1 c), 8.9.5 b): if `C` has limits (colimits) of a finite admissible type `J`, so does `Ind
C`. (SGA: `J` finite and rigid, see 8.8.5.) -/
theorem ind_hasLimitsOfShape (hJ : Ind.IsAdmissible C J) :
    (HasLimitsOfShape J C → HasLimitsOfShape J (Ind C)) ∧
      (HasColimitsOfShape J C → HasColimitsOfShape J (Ind C)) :=
  ⟨fun _ ↦ Ind.hasLimitsOfShape_of_isAdmissible hJ,
    fun _ ↦ Ind.hasColimitsOfShape_of_isAdmissible hJ⟩

variable {C' : Type u'} [Category.{v} C'] (f : C ⥤ C')

/-- I.8.9.7: if `f` commutes with limits (colimits) of type `J`, so does `Ind(f)`. Here `J` is
finite and admissible; SGA: finite and rigid, which implies admissible by 8.8.5. -/
theorem indMap_preservesLimitsOfShape (hJ : Ind.IsAdmissible C J) :
    (∀ [HasLimitsOfShape J C] [PreservesLimitsOfShape J f], PreservesLimitsOfShape J (Ind.map f)) ∧
      (∀ [HasColimitsOfShape J C] [PreservesColimitsOfShape J f],
        PreservesColimitsOfShape J (Ind.map f)) :=
  ⟨Ind.preservesLimitsOfShape_map hJ f, Ind.preservesColimitsOfShape_map hJ f⟩

/-- I.8.9.8: if `C` has finite limits and `f` is left exact, then `Ind(f)` is left exact. -/
theorem indMap_preservesFiniteLimits [HasFiniteLimits C] [PreservesFiniteLimits f] :
    PreservesFiniteLimits (Ind.map f) :=
  inferInstance

/-- I.8.9.8: if `C` has finite colimits and `f` is right exact, then `Ind(f)` is right exact and
even commutes with all small colimits. -/
theorem indMap_preservesColimits [HasFiniteColimits C] [PreservesFiniteColimits f] :
    PreservesFiniteColimits (Ind.map f) ∧ PreservesColimitsOfSize.{v, v} (Ind.map f) :=
  ⟨inferInstance, inferInstance⟩

end

/-! ### 8.11: ind-adjoints -/

section

variable {C' : Type u'} [Category.{v} C'] (f : C ⥤ C')

/-- I.8.11.1: if `f` admits an ind-adjoint (`Functor.HasIndAdjoint`, condition 8.11.1.3), then `F ↦
F ∘ f` transforms all ind-representable functors into ind-representable functors. -/
theorem isIndObject_comp (hf : f.HasIndAdjoint) (F : C'ᵒᵖ ⥤ Type v) (hF : IsIndObject F) :
    IsIndObject (f.op ⋙ F) := by
  let Y : Ind C' := (Ind.equivalence C').inverse.obj ⟨F, hF⟩
  let e : (Ind.inclusion C').obj Y ≅ F :=
    (ObjectProperty.ι _).mapIso ((Ind.equivalence C').counitIso.app ⟨F, hF⟩)
  exact IsIndObject.map (Functor.whiskerLeft f.op e.hom)
    (Ind.isIndObject_comp_of_hasIndAdjoint f hf Y)

/-- I.8.11.1 (8.11.1.8): a functor with a right adjoint `f^ad` admits an ind-adjoint, which is
`Ind(f^ad)`. -/
theorem hasIndAdjoint_of_adjunction {g : C' ⥤ C} (adj : f ⊣ g) :
    f.HasIndAdjoint ∧ Nonempty (Ind.map f ⊣ Ind.map g) :=
  have := adj.isLeftAdjoint
  ⟨Ind.hasIndAdjoint_of_isLeftAdjoint f, ⟨Ind.mapAdjunction adj⟩⟩

/-- I.8.11.2: `f` admits an ind-adjoint if and only if `Ind(f)` has a right adjoint. This right
adjoint commutes with filtered colimits, so it is the ind-adjoint. -/
theorem hasIndAdjoint_iff : f.HasIndAdjoint ↔ (Ind.map f).IsLeftAdjoint :=
  (Ind.map_isLeftAdjoint_iff f).symm

/-- I.8.11.1.5, 8.11.2: the ind-adjoint is right adjoint to `Ind(f)` and commutes with small
filtered colimits. -/
theorem indAdjoint_spec (hf : f.HasIndAdjoint) :
    Nonempty (Ind.map f ⊣ Ind.indAdjoint f hf) ∧
      PreservesFilteredColimitsOfSize.{v, v} (Ind.indAdjoint f hf) :=
  ⟨⟨Ind.indAdjunction f hf⟩, inferInstance⟩

/-- I.8.11.3: if `f` admits an ind-adjoint, then `Ind(f)` commutes with colimits and the ind-adjoint
commutes with limits. -/
theorem indMap_preserves_of_hasIndAdjoint (hf : f.HasIndAdjoint) :
    PreservesColimitsOfSize.{v', u''} (Ind.map f) ∧
      PreservesLimitsOfSize.{v', u''} (Ind.indAdjoint f hf) :=
  ⟨(Ind.indAdjunction f hf).leftAdjoint_preservesColimits,
    (Ind.indAdjunction f hf).rightAdjoint_preservesLimits⟩

/-- I.8.11.4, necessity: a functor that admits an ind-adjoint is right exact. -/
theorem preservesFiniteColimits_of_hasIndAdjoint (hf : f.HasIndAdjoint) :
    PreservesFiniteColimits f :=
  Ind.preservesFiniteColimits_of_hasIndAdjoint f hf

/-- I.8.11.4, sufficiency, for `C` small with finite colimits. (SGA writes "right exact", and refers
to 8.3.3, which needs the finite colimits.) -/
theorem hasIndAdjoint_iff_preservesFiniteColimits {C : Type v} [SmallCategory C]
    [HasFiniteColimits C] (f : C ⥤ C') : f.HasIndAdjoint ↔ PreservesFiniteColimits f :=
  ⟨fun hf ↦ Ind.preservesFiniteColimits_of_hasIndAdjoint f hf,
    fun _ ↦ Ind.hasIndAdjoint_of_preservesFiniteColimits f⟩

end

end SGA.SGA4.ExposeI
