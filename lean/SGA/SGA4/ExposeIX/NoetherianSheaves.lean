/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA4.ExposeIX.ConstructibleModules
import SGA.SGA4.ExposeIX.NoetherianSets
import SGA.Foundations.Etale.EtaleModules
import StacksFrontier.CategoryTheory.Sites.QuasiCompact.FiniteCoproducts

/-!
# SGA 4, Exposé IX, 2.9: noetherian sheaves

Let `X` be a noetherian scheme and `Λ` a commutative noetherian ring. For sheaves of sets and for sheaves of `Λ`-modules:

* 2.9 (i): there is a small family of generators which are noetherian objects (`exists_isSeparating_noetherian_sets`,
  `exists_isSeparating_noetherian_modules`).
* 2.9 (ii): constructible means noetherian. For sets this is in `NoetherianSets`; for modules: `isConstructibleEtaleModule_iff_isNoetherianObject`.
* 2.9 (iii): the constructible subsheaves of `F` form a directed set, and `F` is their colimit (`directedOn_constructible_sets`,
  `nonempty_isColimit_constructible_sets`, `directedOn_constructible_modules`, `nonempty_isColimit_constructible_modules`).

Sheaves of sets have values in the next universe, and so have the sheaves of modules. Missing: sheaves of ind-`p`-groups.
-/

universe w u

open CategoryTheory Limits AlgebraicGeometry Stacks.EtaleCohomology Opposite

namespace CategoryTheory

section Generic

variable {C : Type*} [Category.{w} C] {P : C → Prop}

/-- Suppose that every object is a filtered colimit of objects in `P`. If there is a small family of generators, there is one in `P`. -/
theorem exists_isSeparating_of_filteredColimits {κ : Type w} (G : κ → C) (hG : (ObjectProperty.ofObj G).IsSeparating)
    (hcolim : ∀ A, ∃ (I : Type w) (_ : SmallCategory I) (_ : IsFiltered I) (D : I ⥤ C) (c : Cocone D),
      Nonempty (IsColimit c) ∧ Nonempty (c.pt ≅ A) ∧ ∀ i, P (D.obj i)) :
    ∃ (κ' : Type w) (G' : κ' → C), (∀ i, P (G' i)) ∧ (ObjectProperty.ofObj G').IsSeparating := by
  choose I h₁ h₂ D c hc e hD using hcolim
  refine ⟨Σ k : κ, I (G k), fun i ↦ (D (G i.1)).obj i.2, fun i ↦ hD _ _, fun A B f g h ↦ hG f g ?_⟩
  rintro _ ⟨k⟩ a
  rw [← cancel_epi (e (G k)).some.hom]
  refine (hc (G k)).some.hom_ext fun i ↦ ?_
  have := h _ ⟨⟨k, i⟩⟩ ((c (G k)).ι.app i ≫ (e (G k)).some.hom ≫ a)
  simpa only [Category.assoc] using this

/-- Let `p : A ⟶ B` be a map whose base changes are epimorphisms. If `A` is noetherian, so is `B`. -/
theorem isNoetherianObject_of_universally_epi [HasPullbacks C] [StrongEpiCategory C] {A B : C} (p : A ⟶ B)
    (hp : ∀ {T : C} (t : T ⟶ B), Epi (pullback.fst t p)) (hA : IsNoetherianObject A) : IsNoetherianObject B := by
  have key (S T : Subobject B) (h : (Subobject.pullback p).obj S ≤ (Subobject.pullback p).obj T) : S ≤ T := by
    have hS : IsPullback (pullback.snd S.arrow p) (pullback.fst S.arrow p) p S.arrow := (IsPullback.of_hasPullback S.arrow p).flip
    have : Epi (pullback.fst S.arrow p) := hp S.arrow
    have hstrong : StrongEpi (pullback.fst S.arrow p) := strongEpi_of_epi _
    -- the fibre product of `S` and `A` maps to `T`
    have h₁ : (Subobject.mk (pullback.snd S.arrow p)) ≤ (Subobject.pullback p).obj S := by
      refine Subobject.mk_le_of_comm ((Subobject.isPullback p S).lift (pullback.fst S.arrow p) (pullback.snd S.arrow p) pullback.condition) ?_
      exact (Subobject.isPullback p S).lift_snd _ _ _
    let r : pullback S.arrow p ⟶ (T : C) := (Subobject.underlyingIso (pullback.snd S.arrow p)).inv ≫
      Subobject.ofLE _ _ (h₁.trans h) ≫ Subobject.pullbackπ p T
    have hr : r ≫ T.arrow = pullback.fst S.arrow p ≫ S.arrow := by
      have e₁ : Subobject.pullbackπ p T ≫ T.arrow = ((Subobject.pullback p).obj T).arrow ≫ p := (Subobject.isPullback p T).w
      calc r ≫ T.arrow = (Subobject.underlyingIso (pullback.snd S.arrow p)).inv ≫ Subobject.ofLE _ _ (h₁.trans h) ≫
            Subobject.pullbackπ p T ≫ T.arrow := by simp only [r, Category.assoc]
        _ = pullback.snd S.arrow p ≫ p := by rw [e₁, Subobject.ofLE_arrow_assoc, Subobject.underlyingIso_arrow_assoc]
        _ = _ := pullback.condition.symm
    have sq : CommSq r (pullback.fst S.arrow p) T.arrow S.arrow := ⟨hr⟩
    exact Subobject.le_of_comm sq.lift sq.fac_right
  have hmono : StrictMono (Subobject.pullback p).obj := fun S T hST ↦
    lt_of_le_not_ge ((Subobject.pullback p).monotone hST.le) fun h ↦ hST.not_ge (key T S h)
  have : WellFoundedGT (Subobject A) := inferInstance
  exact ⟨hmono.wellFoundedGT⟩

section Subobjects

variable [HasImages C] [HasEqualizers C] (himg : ∀ {A B : C} (f : A ⟶ B), P A → P (imageSubobject f : C))
  (hpres : ∀ A, P A → letI := Cardinal.fact_isRegular_aleph0.{w}; IsFinitelyPresentable.{w} A) {F : C}
  (hcolim : ∃ (I : Type w) (_ : SmallCategory I) (_ : IsFiltered I) (D : I ⥤ C) (c : Cocone D),
    Nonempty (IsColimit c) ∧ Nonempty (c.pt ≅ F) ∧ ∀ i, P (D.obj i))

include hpres in
omit [HasEqualizers C] in
/-- A subobject in `P` of a filtered colimit lies in the image of one of the objects of the diagram. -/
theorem exists_le_imageSubobject {I : Type w} [SmallCategory I] [IsFiltered I] {D : I ⥤ C} {c : Cocone D} (hc : IsColimit c) (e : c.pt ≅ F)
    (S : Subobject F) (hS : P (S : C)) : ∃ i, S ≤ imageSubobject (c.ι.app i ≫ e.hom) := by
  have := Cardinal.fact_isRegular_aleph0.{w}
  have := hpres _ hS
  obtain ⟨i, a, ha⟩ := IsFinitelyPresentable.exists_hom_of_isColimit hc (S.arrow ≫ e.inv)
  refine ⟨i, Subobject.le_of_comm (a ≫ factorThruImageSubobject _) ?_⟩
  rw [Category.assoc, imageSubobject_arrow_comp, reassoc_of% ha, e.inv_hom_id, Category.comp_id]

omit [HasEqualizers C] in
/-- If `f` factors through `g`, the image of `f` lies in the image of `g`. -/
theorem imageSubobject_le_of_fac {A B : C} {f : A ⟶ F} {g : B ⟶ F} (a : A ⟶ B) (h : a ≫ g = f) : imageSubobject f ≤ imageSubobject g := by
  subst h
  exact imageSubobject_comp_le _ _

include himg hpres hcolim in
omit [HasEqualizers C] in
/-- The subobjects in `P` form a directed set. -/
theorem directedOn_subobjects : DirectedOn (· ≤ ·) {S : Subobject F | P (S : C)} := by
  obtain ⟨I, _, _, D, c, ⟨hc⟩, ⟨e⟩, hD⟩ := hcolim
  intro S hS T hT
  obtain ⟨i, hi⟩ := exists_le_imageSubobject hpres hc e S hS
  obtain ⟨j, hj⟩ := exists_le_imageSubobject hpres hc e T hT
  have hle {i k : I} (a : i ⟶ k) : imageSubobject (c.ι.app i ≫ e.hom) ≤ imageSubobject (c.ι.app k ≫ e.hom) :=
    imageSubobject_le_of_fac (D.map a) (by rw [← Category.assoc, c.w a])
  exact ⟨_, himg _ (hD (IsFiltered.max i j)), hi.trans (hle (IsFiltered.leftToMax i j)), hj.trans (hle (IsFiltered.rightToMax i j))⟩

/-- The diagram of the subobjects in `P`. -/
noncomputable def subobjectsDiagram (P : C → Prop) (F : C) : {S : Subobject F // P (S : C)} ⥤ C :=
  (Subtype.mono_coe (fun S : Subobject F ↦ P (S : C))).functor ⋙ Subobject.underlying

/-- The cocone of the subobjects in `P`. -/
noncomputable def subobjectsCocone (P : C → Prop) (F : C) : Cocone (subobjectsDiagram P F) where
  pt := F
  ι := { app S := S.1.arrow
         naturality _ _ _ := (Subobject.underlying_arrow _).trans (Category.comp_id _).symm }

include himg hpres hcolim in
/-- An object is the colimit of its subobjects in `P`. -/
theorem nonempty_isColimit_subobjectsCocone : Nonempty (IsColimit (subobjectsCocone P F)) := by
  obtain ⟨I, _, _, D, c, ⟨hc⟩, ⟨e⟩, hD⟩ := hcolim
  let f (i : I) : D.obj i ⟶ F := c.ι.app i ≫ e.hom
  have hf {i k : I} (a : i ⟶ k) : D.map a ≫ f k = f i := by rw [← Category.assoc, c.w a]
  let S (i : I) : {S : Subobject F // P (S : C)} := ⟨imageSubobject (f i), himg _ (hD i)⟩
  have hle {i k : I} (a : i ⟶ k) : S i ≤ S k := imageSubobject_le_of_fac (D.map a) (hf a)
  let σ (s : Cocone (subobjectsDiagram P F)) (T : {S : Subobject F // P (S : C)}) : (T.1 : C) ⟶ s.pt := s.ι.app T
  have hnat (s : Cocone (subobjectsDiagram P F)) {S T : {S : Subobject F // P (S : C)}} (h : S ≤ T) :
      Subobject.ofLE S.1 T.1 h ≫ σ s T = σ s S := s.w (homOfLE h)
  have hfac {i k : I} (a : i ⟶ k) : D.map a ≫ factorThruImageSubobject (f k) =
      factorThruImageSubobject (f i) ≫ Subobject.ofLE (S i).1 (S k).1 (hle a) := by
    refine (cancel_mono (imageSubobject (f k)).arrow).1 ?_
    rw [Category.assoc, Category.assoc, imageSubobject_arrow_comp, hf a]
    exact ((congrArg (factorThruImageSubobject (f i) ≫ ·) (Subobject.ofLE_arrow (hle a))).trans (imageSubobject_arrow_comp (f i))).symm
  -- the map to another cocone
  let t (s : Cocone (subobjectsDiagram P F)) : Cocone D :=
    { pt := s.pt
      ι := { app i := factorThruImageSubobject (f i) ≫ σ s (S i)
             naturality i k a := by
              have h₁ : D.map a ≫ factorThruImageSubobject (f k) ≫ σ s (S k) = factorThruImageSubobject (f i) ≫ σ s (S i) := by
                rw [← hnat s (hle a), ← Category.assoc, hfac a, Category.assoc]
              exact h₁.trans (Category.comp_id _).symm } }
  have ht (s : Cocone (subobjectsDiagram P F)) (i : I) : f i ≫ e.inv ≫ hc.desc (t s) = factorThruImageSubobject (f i) ≫ σ s (S i) := by
    have h₁ : f i ≫ e.inv = c.ι.app i := (Category.assoc _ _ _).trans ((congrArg (c.ι.app i ≫ ·) e.hom_inv_id).trans (Category.comp_id (c.ι.app i)))
    rw [← Category.assoc, h₁]
    exact hc.fac (t s) i
  refine ⟨{ desc := fun s ↦ e.inv ≫ hc.desc (t s), fac := fun s T ↦ ?_, uniq := fun s m hm ↦ ?_ }⟩
  · obtain ⟨i, hi⟩ := exists_le_imageSubobject hpres hc e T.1 T.2
    have hTi : T ≤ S i := hi
    have h₁ : (imageSubobject (f i)).arrow ≫ e.inv ≫ hc.desc (t s) = σ s (S i) := by
      refine (cancel_epi (factorThruImageSubobject (f i))).1 ?_
      rw [← Category.assoc, imageSubobject_arrow_comp]
      exact ht s i
    change T.1.arrow ≫ e.inv ≫ hc.desc (t s) = σ s T
    rw [← hnat s hTi, ← h₁]
    exact (congrArg (· ≫ e.inv ≫ hc.desc (t s)) (Subobject.ofLE_arrow hi).symm).trans (Category.assoc _ _ _)
  · refine (cancel_epi e.hom).1 ?_
    refine Eq.trans ?_ (e.hom_inv_id_assoc (hc.desc (t s))).symm
    refine hc.hom_ext fun i ↦ ?_
    refine Eq.trans ?_ (hc.fac (t s) i).symm
    let m' : F ⟶ s.pt := m
    have h₂ : (imageSubobject (f i)).arrow ≫ m' = σ s (S i) := hm (S i)
    have h₃ : factorThruImageSubobject (f i) ≫ σ s (S i) = f i ≫ m' := by
      rw [← h₂, ← Category.assoc, imageSubobject_arrow_comp]
    exact (Category.assoc (c.ι.app i) e.hom m').symm.trans h₃.symm

end Subobjects

end Generic

end CategoryTheory

namespace SGA.SGA4.ExposeIX

section Instances

theorem hasEqualizers_of_abelian (A : Type*) [Category* A] [Abelian A] : HasEqualizers A := inferInstance

theorem hasPullbacks_of_abelian (A : Type*) [Category* A] [Abelian A] : HasPullbacks A := inferInstance

theorem hasFiniteLimits_of_abelian (A : Type*) [Category* A] [Abelian A] : HasFiniteLimits A := inferInstance

theorem hasFiniteColimits_of_abelian (A : Type*) [Category* A] [Abelian A] : HasFiniteColimits A := inferInstance

theorem hasImages_of_abelian (A : Type*) [Category* A] [Abelian A] : HasImages A := inferInstance

theorem isRegularEpiCategory_of_abelian (A : Type*) [Category* A] [Abelian A] : IsRegularEpiCategory A := inferInstance

theorem balanced_of_abelian (A : Type*) [Category* A] [Abelian A] : Balanced A := inferInstance

end Instances

section Modules

attribute [local instance 10000] hasEqualizers_of_abelian hasPullbacks_of_abelian hasFiniteLimits_of_abelian hasFiniteColimits_of_abelian
  hasImages_of_abelian isRegularEpiCategory_of_abelian balanced_of_abelian

variable (Λ : Type (u + 1)) [CommRing Λ] [IsNoetherianRing Λ] {X : Scheme.{u}} [IsNoetherian X]

/-- IX.2.9 (ii), for sheaves of modules: on a noetherian scheme, a sheaf of `Λ`-modules is constructible if and only if it is a noetherian object. -/
theorem isConstructibleEtaleModule_iff_isNoetherianObject (F : EtaleModules.{u, u + 1} Λ X) :
    IsConstructibleEtaleModule Λ F ↔ IsNoetherianObject F := by
  refine ⟨isNoetherianObject_of_isConstructibleEtaleModule Λ F, fun hF ↦ ?_⟩
  have hw := isWeakSerreClass_isConstructibleEtaleModule.{u, u + 1} Λ X
  have hc : (IsConstructibleEtaleModule.{u, u + 1} Λ (X := X)).IsClosedUnderIsomorphisms := hw.toIsClosedUnderIsomorphisms
  refine prop_of_isNoetherianObject (fun p hp ↦ IsRegularEpiCategory.regularEpiOfEpi p) (fun A ↦ IsConstructibleEtaleModule Λ A)
    (fun e hA ↦ hc.of_iso e hA) (fun A hA ↦ ?_) (fun f g hA hB ↦ ?_) (fun A hA ↦ isNoetherianObject_of_isConstructibleEtaleModule Λ A hA)
    (fun A ↦ exists_isFilteredColimit_isConstructibleEtaleModule Λ A) F hF
  · exact hc.of_iso (biprod.isoProd A A) (ObjectProperty.prop_biprod (IsConstructibleEtaleModule.{u, u + 1} Λ) hA hA)
  · exact ObjectProperty.prop_of_isColimit_cokernelCofork (IsConstructibleEtaleModule.{u, u + 1} Λ)
      (Preadditive.isColimitCokernelCoforkOfCofork (coequalizerIsCoequalizer f g)) hA hB

/-- The image of a map from a constructible sheaf of modules, on a noetherian scheme, is constructible. -/
theorem isConstructibleEtaleModule_imageSubobject {A B : EtaleModules.{u, u + 1} Λ X} (f : A ⟶ B) (hA : IsConstructibleEtaleModule Λ A) :
    IsConstructibleEtaleModule Λ (imageSubobject f : EtaleModules.{u, u + 1} Λ X) := by
  rw [isConstructibleEtaleModule_iff_isNoetherianObject] at hA ⊢
  exact isNoetherianObject_of_universally_epi (factorThruImageSubobject f)
    (fun t ↦ Abelian.epi_pullback_of_epi_g t (factorThruImageSubobject f)) hA

/-- IX.2.9 (i), for sheaves of modules: on a noetherian scheme, there is a small family of generators which are noetherian objects. -/
theorem exists_isSeparating_noetherian_modules (X : Scheme.{u}) [IsNoetherian X] : ∃ (κ : Type (u + 1)) (G : κ → EtaleModules.{u, u + 1} Λ X),
    (∀ i, IsNoetherianObject (G i)) ∧ (ObjectProperty.ofObj G).IsSeparating := by
  have hsep : HasSeparator (EtaleModules.{u, u + 1} Λ X) := inferInstance
  obtain ⟨κ, G, hG, h⟩ := exists_isSeparating_of_filteredColimits (P := fun A : EtaleModules.{u, u + 1} Λ X ↦ IsConstructibleEtaleModule Λ A)
    (κ := PUnit.{u + 2}) (fun _ ↦ separator (EtaleModules.{u, u + 1} Λ X))
    (fun A B f g h ↦ (isSeparator_separator (EtaleModules.{u, u + 1} Λ X)) f g (by rintro _ ⟨⟩ a; exact h _ ⟨PUnit.unit⟩ a))
    (fun A ↦ exists_isFilteredColimit_isConstructibleEtaleModule Λ A)
  exact ⟨κ, G, fun i ↦ (isConstructibleEtaleModule_iff_isNoetherianObject Λ _).1 (hG i), h⟩

variable (F : EtaleModules.{u, u + 1} Λ X)

/-- IX.2.9 (iii), for sheaves of modules: on a noetherian scheme, the constructible subsheaves of `F` form a directed set. -/
theorem directedOn_constructible_modules :
    DirectedOn (· ≤ ·) {S : Subobject F | IsConstructibleEtaleModule Λ (S : EtaleModules.{u, u + 1} Λ X)} :=
  directedOn_subobjects (isConstructibleEtaleModule_imageSubobject Λ) (isFinitelyPresentable_of_isConstructibleEtaleModule Λ)
    (exists_isFilteredColimit_isConstructibleEtaleModule Λ F)

/-- IX.2.9 (iii), for sheaves of modules: on a noetherian scheme, `F` is the colimit of its constructible subsheaves. -/
theorem nonempty_isColimit_constructible_modules :
    Nonempty (IsColimit (subobjectsCocone (fun A : EtaleModules.{u, u + 1} Λ X ↦ IsConstructibleEtaleModule Λ A) F)) :=
  nonempty_isColimit_subobjectsCocone (isConstructibleEtaleModule_imageSubobject Λ) (isFinitelyPresentable_of_isConstructibleEtaleModule Λ)
    (exists_isFilteredColimit_isConstructibleEtaleModule Λ F)

end Modules

section Sets

variable {X : Scheme.{u}} [IsNoetherian X]

attribute [local instance 10000] hasSheafify_smallEtale_type_succ

theorem hasLimitsOfSize_sheaf_type_succ (X : Scheme.{u}) : HasLimitsOfSize.{0, 0} (Sheaf X.smallEtaleTopology (Type (u + 1))) :=
  ⟨fun J _ ↦ @Sheaf.instHasLimitsOfShape _ _ _ _ _ J _ inferInstance⟩

theorem hasFiniteLimits_sheaf_type_succ (X : Scheme.{u}) : HasFiniteLimits (Sheaf X.smallEtaleTopology (Type (u + 1))) :=
  ⟨fun J _ _ ↦ @Sheaf.instHasLimitsOfShape _ _ _ _ _ J _ inferInstance⟩

theorem hasEqualizers_sheaf_type_succ (X : Scheme.{u}) : HasEqualizers (Sheaf X.smallEtaleTopology (Type (u + 1))) :=
  @Sheaf.instHasLimitsOfShape _ _ _ _ _ WalkingParallelPair _ inferInstance

theorem hasPullbacks_sheaf_type_succ (X : Scheme.{u}) : HasPullbacks (Sheaf X.smallEtaleTopology (Type (u + 1))) :=
  @Sheaf.instHasLimitsOfShape _ _ _ _ _ WalkingCospan _ inferInstance

theorem hasImages_sheaf_type_succ (X : Scheme.{u}) : HasImages (Sheaf X.smallEtaleTopology (Type (u + 1))) :=
  ⟨fun f ↦ ⟨⟨imageFactorization f⟩⟩⟩

theorem isRegularEpiCategory_sheaf_type_succ (X : Scheme.{u}) : IsRegularEpiCategory (Sheaf X.smallEtaleTopology (Type (u + 1))) :=
  isRegularEpiCategory_sheaf X.smallEtaleTopology fun f _ ↦
    ⟨image f.hom, factorThruImage f.hom, image.ι f.hom, inferInstance, inferInstance, by simp⟩

attribute [local instance 10000] hasLimitsOfSize_sheaf_type_succ hasImages_sheaf_type_succ isRegularEpiCategory_sheaf_type_succ
  hasFiniteLimits_sheaf_type_succ hasEqualizers_sheaf_type_succ hasPullbacks_sheaf_type_succ

/-- The image of a map from a constructible sheaf of sets, on a noetherian scheme, is constructible. -/
theorem isConstructibleEtaleSetSheaf_imageSubobject {A B : Sheaf X.smallEtaleTopology (Type (u + 1))} (f : A ⟶ B)
    (hA : IsConstructibleEtaleSetSheaf A) : IsConstructibleEtaleSetSheaf (imageSubobject f : Sheaf X.smallEtaleTopology (Type (u + 1))) := by
  rw [isConstructibleEtaleSetSheaf_iff_isNoetherianObject] at hA ⊢
  have : Epi (factorThruImageSubobject f) := inferInstance
  refine isNoetherianObject_of_universally_epi (factorThruImageSubobject f) (fun t ↦ ?_) hA
  have h₁ : Epi (pullback.snd (factorThruImageSubobject f) t) := _root_.Sheaf.epi_pullback_snd (factorThruImageSubobject f) t this
  rw [← pullbackSymmetry_hom_comp_snd]
  exact epi_comp _ _

variable (F : Sheaf X.smallEtaleTopology (Type (u + 1)))

/-- IX.2.9 (iii), for sheaves of sets: on a noetherian scheme, the constructible subsheaves of `F` form a directed set. -/
theorem directedOn_constructible_sets :
    DirectedOn (· ≤ ·) {S : Subobject F | IsConstructibleEtaleSetSheaf (S : Sheaf X.smallEtaleTopology (Type (u + 1)))} :=
  directedOn_subobjects isConstructibleEtaleSetSheaf_imageSubobject (fun A hA ↦ isFinitelyPresentable_of_isConstructibleEtaleSetSheaf A hA)
    (exists_isFilteredColimit_isConstructibleEtaleSetSheaf F)

/-- IX.2.9 (iii), for sheaves of sets: on a noetherian scheme, `F` is the colimit of its constructible subsheaves. -/
theorem nonempty_isColimit_constructible_sets :
    Nonempty (IsColimit (subobjectsCocone (fun A : Sheaf X.smallEtaleTopology (Type (u + 1)) ↦ IsConstructibleEtaleSetSheaf A) F)) :=
  nonempty_isColimit_subobjectsCocone isConstructibleEtaleSetSheaf_imageSubobject
    (fun A hA ↦ isFinitelyPresentable_of_isConstructibleEtaleSetSheaf A hA) (exists_isFilteredColimit_isConstructibleEtaleSetSheaf F)

/-- The sheaves associated to the representable presheaves are generators. -/
theorem isSeparating_sheafifiedUliftYoneda (X : Scheme.{u}) : (ObjectProperty.ofObj fun U : X.Etale ↦
    (presheafToSheaf X.smallEtaleTopology (Type (u + 1))).obj (uliftYoneda.{u + 1}.obj U)).IsSeparating := by
  intro A B f g h
  refine Sheaf.hom_ext (NatTrans.ext (funext fun U ↦ ?_))
  ext x
  let adj := sheafificationAdjunction X.smallEtaleTopology (Type (u + 1))
  let a : uliftYoneda.{u + 1}.obj U.unop ⟶ A.obj := uliftYonedaEquiv.symm x
  have h₁ := h _ ⟨U.unop⟩ ((adj.homEquiv _ _).symm a)
  have h₂ : a ≫ f.hom = a ≫ g.hom := by
    have e₁ := adj.homEquiv_naturality_right ((adj.homEquiv _ _).symm a) f
    have e₂ := adj.homEquiv_naturality_right ((adj.homEquiv _ _).symm a) g
    rw [Equiv.apply_symm_apply] at e₁ e₂
    exact (e₁.symm.trans (congrArg _ h₁)).trans e₂
  have h₃ := congrArg uliftYonedaEquiv h₂
  rw [uliftYonedaEquiv_comp, uliftYonedaEquiv_comp, Equiv.apply_symm_apply] at h₃
  exact h₃

/-- IX.2.9 (i), for sheaves of sets: on a noetherian scheme, there is a small family of generators which are noetherian objects. -/
theorem exists_isSeparating_noetherian_sets (X : Scheme.{u}) [IsNoetherian X] :
    ∃ (κ : Type (u + 1)) (G : κ → Sheaf X.smallEtaleTopology (Type (u + 1))),
      (∀ i, IsNoetherianObject (G i)) ∧ (ObjectProperty.ofObj G).IsSeparating := by
  obtain ⟨κ, G, hG, h⟩ := exists_isSeparating_of_filteredColimits (P := fun A : Sheaf X.smallEtaleTopology (Type (u + 1)) ↦
    IsConstructibleEtaleSetSheaf A) _ (isSeparating_sheafifiedUliftYoneda X) (fun A ↦ exists_isFilteredColimit_isConstructibleEtaleSetSheaf A)
  exact ⟨κ, G, fun i ↦ (isConstructibleEtaleSetSheaf_iff_isNoetherianObject _).1 (hG i), h⟩

end Sets

end SGA.SGA4.ExposeIX
