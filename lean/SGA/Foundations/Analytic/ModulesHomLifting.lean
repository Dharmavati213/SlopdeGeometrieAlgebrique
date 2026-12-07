/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.Analytic.ModulesHomExact
import SGA.Foundations.Analytic.ModulesHomMap
import SGA.Foundations.Analytic.ModulesLongExact
import SGA.Foundations.Cohomology.LongExactSequence
import SGA.Foundations.Cohomology.Cartan

/-!
# Lifting maps of modules: the obstruction in `H¹`

Let `0 → A → B → C → 0` be an exact sequence of modules on a locally ringed space and `E` a module.
A map `φ : E → C` which lifts to `B` near every point has an obstruction class in `H¹(ℋom(E, A))`;
it is zero if and only if `φ` lifts to `B`.

* `homCoker i E`: the cokernel of `ℋom(E, A) → ℋom(E, B)`, for `i : A → B`. Its global sections are
  the maps `E → C` which lift to `B` near every point (`homCokerSection`).
* `obstruction i E : Γ(homCoker i E) → H¹(ℋom(E, A))`: the connecting map. It is compatible with
  maps `E' → E`, with maps `A → A'`, and with multiplication by constants.
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false

universe u

open CategoryTheory Limits Opposite TopologicalSpace Abelian

namespace AlgebraicGeometry.LocallyRingedSpace.Modules

variable {X : LocallyRingedSpace.{u}}

/-! ### Functoriality of the sheaf Hom -/

lemma sheafHomMap_id (E B : X.Modules) : sheafHomMap (𝟙 E) (𝟙 B) = 𝟙 (sheafHom E B) := by
  ext U φ
  rfl

lemma sheafHomMap_comp {E E' E'' B B' B'' : X.Modules} (a : E' ⟶ E) (a' : E'' ⟶ E') (b : B ⟶ B')
    (b' : B' ⟶ B'') : sheafHomMap (a' ≫ a) (b ≫ b') = sheafHomMap a b ≫ sheafHomMap a' b' := by
  ext U φ
  rfl

lemma sheafHomMap_comm {E E' B B' : X.Modules} (a : E' ⟶ E) (b : B ⟶ B') :
    sheafHomMap a (𝟙 B) ≫ sheafHomMap (𝟙 E') b = sheafHomMap (𝟙 E) b ≫ sheafHomMap a (𝟙 B') := by
  ext U φ
  rfl

/-- The global section of `ℋom(E, B)` attached to a map `E → B`. -/
def homSection {E B : X.Modules} (f : E ⟶ B) : (sheafHom E B).presheaf.obj (op ⊤) :=
  sheafHomTopEquiv.symm f

lemma homSection_injective {E B : X.Modules} :
    Function.Injective (homSection : (E ⟶ B) → _) := sheafHomTopEquiv.symm.injective

lemma homSection_surjective {E B : X.Modules} :
    Function.Surjective (homSection : (E ⟶ B) → _) := sheafHomTopEquiv.symm.surjective

lemma sheafHomMap_homSection {E E' B B' : X.Modules} (a : E' ⟶ E) (b : B ⟶ B') (f : E ⟶ B) :
    (sheafHomMap a b).val.app (op ⊤) (homSection f) = homSection (a ≫ f ≫ b) := rfl

lemma homSection_zero {E B : X.Modules} : homSection (0 : E ⟶ B) = 0 := rfl

/-! ### Exactness in the second variable -/

section Sections

variable {A B C : X.Modules}

/-- A monomorphism of modules is injective on sections. -/
lemma injective_app_of_mono (i : A ⟶ B) [Mono i] (V : Opens X) :
    Function.Injective (i.val.app (op V)) :=
  have : Mono ((toAbFunctor X).map i) := inferInstance
  CategoryTheory.Sheaf.app_injective_of_mono ((toAbFunctor X).map i) V

/-- In a short exact sequence of modules, a section of the middle term which maps to zero comes from
the first term. -/
lemma exists_app_eq_of_shortExact {S : ShortComplex X.Modules} (hS : S.ShortExact) {V : Opens X}
    (y : S.X₂.presheaf.obj (op V)) (hy : S.g.val.app (op V) y = 0) :
    ∃ x : S.X₁.presheaf.obj (op V), S.f.val.app (op V) x = y :=
  have h := shortExact_map_toAbFunctor hS
  have := h.mono_f
  CategoryTheory.Sheaf.exists_app_eq_of_exact h.exact y hy

end Sections

section Exact

variable {A B C : X.Modules}

/-- `ℋom(E, -)` preserves monomorphisms. -/
instance mono_sheafHomMap (E : X.Modules) (i : A ⟶ B) [Mono i] : Mono (sheafHomMap (𝟙 E) i) := by
  have : Mono (sheafHomMap (𝟙 E) i).val := PresheafOfModules.mono_of_injective fun {U} φ ψ h ↦ by
    refine HomOn.ext (M := E) (N := A) (funext fun V ↦ funext fun hV ↦ LinearMap.ext fun x ↦ ?_)
    exact injective_app_of_mono i V (congrArg
      (fun χ : HomOn E B U.unop ↦ χ.app V hV x) h)
  exact (SheafOfModules.forget X.ringCatSheaf).mono_of_mono_map this

/-- A local map `E → B` with values in the image of `A` comes from a local map `E → A`. -/
lemma exists_postcomp_eq {S : ShortComplex X.Modules} (hS : S.ShortExact) {E : X.Modules}
    {U : Opens X} (φ : HomOn E S.X₂ U) (hφ : φ.postcomp S.g = 0) :
    ∃ ψ : HomOn E S.X₁ U, ψ.postcomp S.f = φ := by
  have := hS.mono_f
  have h : ∀ (V : Opens X) (hV : V ≤ U) (x : E.presheaf.obj (op V)),
      ∃ y : S.X₁.presheaf.obj (op V), S.f.val.app (op V) y = φ.app V hV x := fun V hV x ↦
    exists_app_eq_of_shortExact hS _ (congrArg (fun χ : HomOn E S.X₃ U ↦ χ.app V hV x) hφ)
  choose y hy using h
  refine ⟨
    { app := fun V hV ↦
        { toFun := y V hV
          map_add' := fun a b ↦ injective_app_of_mono S.f V (by
            rw [map_add, hy, hy, hy, map_add])
          map_smul' := fun r a ↦ injective_app_of_mono S.f V (by
            refine (hy V hV _).trans (((φ.app V hV).map_smul r a).trans ?_)
            refine Eq.trans ?_ ((S.f.val.app (op V)).hom.map_smul r (y V hV a)).symm
            exact congrArg (fun z ↦ r • z) (hy V hV a).symm) }
      naturality := fun {V W} hWV hV m ↦ injective_app_of_mono S.f W (by
        change S.f.val.app (op W) (y W (hWV.trans hV) (E.presheaf.map (homOfLE hWV).op m)) =
          S.f.val.app (op W) (S.X₁.presheaf.map (homOfLE hWV).op (y V hV m))
        refine (hy W (hWV.trans hV) _).trans ((φ.naturality hWV hV m).trans ?_)
        refine Eq.trans ?_ (PresheafOfModules.naturality_apply S.f.val (homOfLE hWV).op _).symm
        exact congrArg (S.X₂.presheaf.map (homOfLE hWV).op) (hy V hV m).symm) }, ?_⟩
  refine HomOn.ext (funext fun V ↦ funext fun hV ↦ LinearMap.ext fun x ↦ ?_)
  exact hy V hV x

/-- `ℋom(E, -)` is left exact. -/
lemma exact_sheafHomMap (E : X.Modules) {S : ShortComplex X.Modules} (hS : S.ShortExact) :
    (ShortComplex.mk (sheafHomMap (𝟙 E) S.f) (sheafHomMap (𝟙 E) S.g) (by
      rw [← sheafHomMap_comp, S.zero]
      ext U φ
      rfl)).Exact := by
  refine exact_of_sections _ fun U φ ↦ ⟨fun h ↦ ?_, ?_⟩
  · obtain ⟨ψ, hψ⟩ := exists_postcomp_eq hS (E := E) (U := U) φ h
    exact ⟨ψ, hψ⟩
  · rintro ⟨ψ, rfl⟩
    refine HomOn.ext (M := E) (N := S.X₃) (funext fun V ↦ funext fun hV ↦
      LinearMap.ext fun x ↦ ?_)
    exact congrArg (fun k : S.X₁ ⟶ S.X₃ ↦ k.val.app (op V) (HomOn.app (M := E) ψ V hV x)) S.zero

end Exact

/-! ### The connecting map from global sections -/

section Delta

variable {S S' : ShortComplex X.Modules} (hS : S.ShortExact) (hS' : S'.ShortExact)

/-- The connecting map from global sections of `C` to `H¹(A)`. -/
def deltaZero (t : S.X₃.presheaf.obj (op ⊤)) : S.X₁.toAbSheaf.H' 1 ⊤ :=
  H'.δ hS 0 ⊤ ((CategoryTheory.Sheaf.H'.equiv₀ S.X₃.toAbSheaf ⊤).symm t)

/-- The connecting class is zero if and only if the section lifts. -/
lemma deltaZero_eq_zero_iff (t : S.X₃.presheaf.obj (op ⊤)) :
    deltaZero hS t = 0 ↔ ∃ y : S.X₂.presheaf.obj (op ⊤), S.g.val.app (op ⊤) y = t := by
  refine ((H'.exact_map_δ hS 0 ⊤) _).trans ⟨?_, ?_⟩
  · rintro ⟨w, hw⟩
    refine ⟨CategoryTheory.Sheaf.H'.equiv₀ S.X₂.toAbSheaf ⊤ w, ?_⟩
    have h := CategoryTheory.Sheaf.H'.equiv₀_naturality ((toAbFunctor X).map S.g) w
    rw [← H'.map_apply, hw, AddEquiv.apply_symm_apply] at h
    exact h.symm
  · rintro ⟨y, rfl⟩
    refine ⟨(CategoryTheory.Sheaf.H'.equiv₀ S.X₂.toAbSheaf ⊤).symm y, ?_⟩
    apply (CategoryTheory.Sheaf.H'.equiv₀ S.X₃.toAbSheaf ⊤).injective
    rw [AddEquiv.apply_symm_apply, H'.map_apply, CategoryTheory.Sheaf.H'.equiv₀_naturality,
      AddEquiv.apply_symm_apply]
    rfl

/-- A class in `H¹(A)` which dies in `H¹(B)` is the connecting class of a section of `C`. -/
lemma exists_deltaZero_eq (z : S.X₁.toAbSheaf.H' 1 ⊤) (hz : H'.map S.f 1 ⊤ z = 0) :
    ∃ t : S.X₃.presheaf.obj (op ⊤), deltaZero hS t = z := by
  obtain ⟨w, hw⟩ := ((H'.exact_δ_map hS 0 ⊤) z).mp hz
  exact ⟨CategoryTheory.Sheaf.H'.equiv₀ S.X₃.toAbSheaf ⊤ w, by
    rw [deltaZero, AddEquiv.symm_apply_apply, hw]⟩

/-- The connecting map is natural. -/
lemma map_deltaZero (φ : S ⟶ S') (t : S.X₃.presheaf.obj (op ⊤)) :
    H'.map φ.τ₁ 1 ⊤ (deltaZero hS t) = deltaZero hS' (φ.τ₃.val.app (op ⊤) t) := by
  have e : (CategoryTheory.Sheaf.H'.equiv₀ S'.X₃.toAbSheaf ⊤).symm (φ.τ₃.val.app (op ⊤) t) =
      H'.map φ.τ₃ 0 ⊤ ((CategoryTheory.Sheaf.H'.equiv₀ S.X₃.toAbSheaf ⊤).symm t) := by
    apply (CategoryTheory.Sheaf.H'.equiv₀ S'.X₃.toAbSheaf ⊤).injective
    rw [AddEquiv.apply_symm_apply, H'.map_apply, CategoryTheory.Sheaf.H'.equiv₀_naturality,
      AddEquiv.apply_symm_apply]
    rfl
  rw [deltaZero, deltaZero, e]
  exact (Scheme.Modules.comp_extClass_naturality.{u}
    (C := Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u})
    (shortExact_map_toAbFunctor hS) (shortExact_map_toAbFunctor hS')
    ((toAbFunctor X).mapShortComplex.map φ) (H'.toExt _)).symm

/-- The connecting map is compatible with multiplication by global functions. -/
lemma deltaZero_smul (r : X.presheaf.obj (op ⊤)) (t : S.X₃.presheaf.obj (op ⊤)) :
    deltaZero hS (r • t) = CategoryTheory.Sheaf.H'.map (S.X₁.smulHom r) 1 ⊤ (deltaZero hS t) := by
  have e : (CategoryTheory.Sheaf.H'.equiv₀ S.X₃.toAbSheaf ⊤).symm (r • t) =
      CategoryTheory.Sheaf.H'.map (S.X₃.smulHom r) 0 ⊤
        ((CategoryTheory.Sheaf.H'.equiv₀ S.X₃.toAbSheaf ⊤).symm t) := by
    apply (CategoryTheory.Sheaf.H'.equiv₀ S.X₃.toAbSheaf ⊤).injective
    rw [AddEquiv.apply_symm_apply, CategoryTheory.Sheaf.H'.equiv₀_naturality,
      AddEquiv.apply_symm_apply]
    have h1 : X.presheaf.map (homOfLE (le_top : (⊤ : Opens X) ≤ ⊤)).op r = r :=
      congrArg (fun f ↦ f r) (congrArg CommRingCat.Hom.hom (X.presheaf.map_id (op ⊤)))
    refine Eq.trans ?_ (smulHom_app_apply S.X₃ r (V := ⊤) t).symm
    exact (congrArg (fun a : X.presheaf.obj (op ⊤) ↦
      (a • (show moduleSectionsObj S.X₃ ⊤ from t))) h1).symm
  rw [deltaZero, deltaZero, e, H'.δ_smulHom]

end Delta

/-! ### The obstruction -/

section Obstruction

variable {A B : X.Modules} (i : A ⟶ B) (E : X.Modules)

/-- The cokernel of `ℋom(E, A) → ℋom(E, B)`. -/
abbrev homCoker : X.Modules := cokernel (sheafHomMap (𝟙 E) i)

/-- The sequence `0 → ℋom(E, A) → ℋom(E, B) → homCoker i E → 0`. -/
abbrev homSeq : ShortComplex X.Modules :=
  ShortComplex.mk (sheafHomMap (𝟙 E) i) (cokernel.π (sheafHomMap (𝟙 E) i)) (cokernel.condition _)

lemma shortExact_homSeq [Mono i] : (homSeq i E).ShortExact :=
  ShortComplex.ShortExact.mk' (ShortComplex.exact_cokernel _) inferInstance inferInstance

/-- The map of sequences induced by `E' → E`. -/
def homSeqMap {E E' : X.Modules} (u : E' ⟶ E) : homSeq i E ⟶ homSeq i E' where
  τ₁ := sheafHomMap u (𝟙 A)
  τ₂ := sheafHomMap u (𝟙 B)
  τ₃ := cokernel.map _ _ (sheafHomMap u (𝟙 A)) (sheafHomMap u (𝟙 B)) (sheafHomMap_comm u i).symm
  comm₁₂ := sheafHomMap_comm u i
  comm₂₃ := (cokernel.π_desc _ _ _).symm

variable {i E}

section ToHom

variable {C : X.Modules} (p : B ⟶ C) (hip : i ≫ p = 0)

/-- The map `homCoker i E → ℋom(E, C)`. -/
def homCokerDesc : homCoker i E ⟶ sheafHom E C :=
  cokernel.desc _ (sheafHomMap (𝟙 E) p) (by
    rw [← sheafHomMap_comp, hip]
    ext U φ
    rfl)

lemma π_homCokerDesc :
    cokernel.π (sheafHomMap (𝟙 E) i) ≫ homCokerDesc p hip = sheafHomMap (𝟙 E) p :=
  cokernel.π_desc _ _ _

lemma mono_homCokerDesc (hS : (ShortComplex.mk i p hip).ShortExact) :
    Mono (homCokerDesc (E := E) p hip) :=
  (exact_sheafHomMap E hS).mono_cokernelDesc

lemma homCokerDesc_naturality {E E' : X.Modules} (u : E' ⟶ E) :
    (homSeqMap i u).τ₃ ≫ homCokerDesc p hip = homCokerDesc p hip ≫ sheafHomMap u (𝟙 C) := by
  rw [← cancel_epi (cokernel.π (sheafHomMap (𝟙 E) i)), ← Category.assoc, ← Category.assoc,
    π_homCokerDesc]
  have h : cokernel.π (sheafHomMap (𝟙 E) i) ≫ (homSeqMap i u).τ₃ =
      sheafHomMap u (𝟙 B) ≫ cokernel.π (sheafHomMap (𝟙 E') i) := cokernel.π_desc _ _ _
  rw [h, Category.assoc, π_homCokerDesc]
  exact sheafHomMap_comm u p

end ToHom

/-- The obstruction class in `H¹(ℋom(E, A))` of a section of `homCoker i E`. -/
def obstruction [Mono i] (t : (homCoker i E).presheaf.obj (op ⊤)) :
    (sheafHom E A).toAbSheaf.H' 1 ⊤ :=
  deltaZero (S := homSeq i E) (shortExact_homSeq i E) t

/-- The obstruction is compatible with maps `E' → E`. -/
lemma map_obstruction [Mono i] {E E' : X.Modules} (u : E' ⟶ E)
    (t : (homCoker i E).presheaf.obj (op ⊤)) :
    H'.map (sheafHomMap u (𝟙 A)) 1 ⊤ (obstruction t) =
      obstruction ((homSeqMap i u).τ₃.val.app (op ⊤) t) :=
  map_deltaZero (S := homSeq i E) (S' := homSeq i E') (shortExact_homSeq i E)
    (shortExact_homSeq i E') (homSeqMap i u) t

/-- If the obstruction of `φ : E → C` is zero, then `φ` lifts to `B`. -/
lemma exists_lift_of_obstruction_eq_zero {C : X.Modules} (p : B ⟶ C) (hip : i ≫ p = 0) [Mono i]
    (φ : E ⟶ C) (t : (homCoker i E).presheaf.obj (op ⊤))
    (ht : (homCokerDesc p hip).val.app (op ⊤) t = homSection φ) (h : obstruction t = 0) :
    ∃ l : E ⟶ B, l ≫ p = φ := by
  obtain ⟨y, hy⟩ := (deltaZero_eq_zero_iff (S := homSeq i E) (shortExact_homSeq i E) t).mp h
  obtain ⟨l, rfl⟩ := homSection_surjective y
  refine ⟨l, homSection_injective ?_⟩
  rw [← ht, ← hy]
  exact (congrArg (fun k : sheafHom E B ⟶ sheafHom E C ↦ k.val.app (op ⊤) (homSection l))
    (π_homCokerDesc (E := E) p hip)).symm

end Obstruction

end AlgebraicGeometry.LocallyRingedSpace.Modules
