/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import Mathlib.CategoryTheory.Sites.SheafCohomology.Basic
import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Sheaf
import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.FunctorCategory
import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.EnoughInjectives
import StacksFrontier.CategoryTheory.Sites.CechNerveHomology
import StacksFrontier.CategoryTheory.Sites.Cohomology.Acyclicity.TotallyAcyclicSheaves
import SGA.Foundations.Cohomology.ExtAdjunction
import SGA.SGA4.ExposeV.Cohomology

/-!
# SGA 4 V 4.2–4.4: acyclic sheaves and Čech cohomology of sieves

`(C, J)` is a small site. Sheaves are sheaves of abelian groups.

* `cechCohomologySieve`: the groups `H^q(R, G)` of 2.4.3, for a sieve `R` and a presheaf `G`. They
  are `Ext` groups in the category of presheaves.
* `isCAcyclic_tfae`: 4.3, the three descriptions of acyclic sheaves.
* `bijective_extMap_sheafification`: 3.2 for an acyclic sheaf: `H^q(R, F) = H^q(aR, F)`.
-/

universe w w₁ w₂

open CategoryTheory Limits Opposite Abelian

namespace SGA.SGA4.ExposeV

variable {C : Type w} [SmallCategory C] (J : GrothendieckTopology C)

/-! ### Generating classes -/

/-- A left adjoint of a faithful functor sends a generating class to a generating class. -/
theorem isSeparating_map_of_adjunction {D E : Type*} [Category* D] [Category* E] {L : D ⥤ E}
    {R : E ⥤ D} (adj : L ⊣ R) [R.Faithful] {P : ObjectProperty D} (hP : P.IsSeparating) :
    (P.map L).IsSeparating := by
  intro X Y a b hab
  refine R.map_injective (hP _ _ fun G hG g ↦ ?_)
  have h := hab _ (P.prop_map_obj L hG) ((adj.homEquiv G X).symm g)
  have h' := congrArg (adj.homEquiv G Y) h
  simpa only [Adjunction.homEquiv_naturality_right, Equiv.apply_symm_apply] using h'

/-- The representable presheaves of sets. -/
def representables (C : Type w) [SmallCategory C] : ObjectProperty (Cᵒᵖ ⥤ Type w) :=
  ObjectProperty.ofObj (yoneda (C := C)).obj

theorem representables_isSeparating : (representables C).IsSeparating := by
  intro F G a b hab
  ext X x
  have h := hab _ (ObjectProperty.ofObj_apply (yoneda (C := C)).obj X.unop) (yonedaEquiv.symm x)
  have h' := congrArg yonedaEquiv h
  rw [yonedaEquiv_comp, yonedaEquiv_comp, Equiv.apply_symm_apply] at h'
  exact h'

instance : (Presheaf.forgetAbelian (C := C)).Faithful where
  map_injective {F G} a b h := by
    ext X x
    exact ConcreteCategory.congr_hom (NatTrans.congr_app h X) x

/-- The presheaves `ℤ[X]`, `X ∈ C`, generate the abelian presheaves. -/
theorem freeAbelian_representables_isSeparating :
    ((representables C).map (Presheaf.freeAbelian (C := C))).IsSeparating :=
  isSeparating_map_of_adjunction Presheaf.freeAbelianAdj representables_isSeparating

/-! ### Cohomology of sieves -/

/-- For a covering sieve `R` of `X`, the map `ℤ[R] → ℤ[X]` becomes an isomorphism of sheaves. -/
theorem isIso_freeAbelianSheaf_sieve {X : C} {R : Sieve X} (hR : R ∈ J X) :
    IsIso ((Presheaf.freeAbelianSheaf J).map R.functorInclusion) := by
  refine Presheaf.isIso_freeAbelianSheaf_map_of_W J _ fun Z hZ ↦ ?_
  rw [isSheaf_iff_isSheaf_of_type] at hZ
  exact (Function.bijective_iff_existsUnique _).2
    (Presieve.isSheafFor_iff_yonedaSheafCondition.1 (hZ R hR))

variable [HasExt.{w₁} (Cᵒᵖ ⥤ AddCommGrpCat.{w})] [HasExt.{w₂} (Sheaf J AddCommGrpCat.{w})]

/-- V.2.4.3: the cohomology `H^q(R, G)` of a sieve `R` with values in an abelian presheaf `G`. It is
computed in the topos of presheaves. -/
abbrev cechCohomologySieve {X : C} (R : Sieve X) (G : Cᵒᵖ ⥤ AddCommGrpCat.{w}) (q : ℕ) : Type w₁ :=
  Ext.{w₁} (Presheaf.freeAbelian.obj R.functor) G q

/-- V.2.4.5: the restriction `H^q(R, G) → H^q(R', G)` to a smaller sieve `R' ≤ R`. -/
noncomputable def cechCohomologySieveRestrict {X : C} {R R' : Sieve X} (h : R' ≤ R)
    {G : Cᵒᵖ ⥤ AddCommGrpCat.{w}} {q : ℕ} (c : cechCohomologySieve R G q) :
    cechCohomologySieve R' G q :=
  (Ext.mk₀ (Presheaf.freeAbelian.map (Sieve.natTransOfLe h))).comp c (zero_add q)

/-- V.4.2: a sheaf `F` is `C`-acyclic if `H^q(X, F) = 0` for all objects `X` of `C` and all `q ≥ 1`.
-/
def IsCAcyclic (F : Sheaf J AddCommGrpCat.{w}) : Prop :=
  ∀ (X : C) (q : ℕ), 1 ≤ q →
    Subsingleton (Ext.{w₂} ((Presheaf.freeAbelianSheaf J).obj (yoneda.obj X)) F q)

omit [HasExt.{w₁} (Cᵒᵖ ⥤ AddCommGrpCat.{w})] in
theorem isCAcyclic_iff (F : Sheaf J AddCommGrpCat.{w}) : IsCAcyclic.{w, w₂} J F ↔
    Adjunction.IsAcyclicFor.{w₂} (presheafToSheaf J AddCommGrpCat.{w})
      ((representables C).map (Presheaf.freeAbelian (C := C))) F := by
  constructor
  · rintro h G ⟨K, ⟨X⟩, ⟨e⟩⟩ q hq
    have := h X q hq
    refine subsingleton_of_forall_eq 0 fun x ↦ ?_
    have hx : (Ext.mk₀ ((presheafToSheaf J AddCommGrpCat.{w}).map e.hom)).comp x (zero_add q) = 0 :=
      Subsingleton.elim (α := Ext.{w₂} ((Presheaf.freeAbelianSheaf J).obj (yoneda.obj X)) F q) _ _
    have h₁ : x = (Ext.mk₀ ((presheafToSheaf J AddCommGrpCat.{w}).map e.inv)).comp
        ((Ext.mk₀ ((presheafToSheaf J AddCommGrpCat.{w}).map e.hom)).comp x (zero_add q))
        (zero_add q) := by
      rw [← Ext.comp_assoc_of_second_deg_zero, Ext.mk₀_comp_mk₀, ← Functor.map_comp, e.inv_hom_id,
        CategoryTheory.Functor.map_id, Ext.mk₀_id_comp]
    rw [h₁, hx, Ext.comp_zero]
  · intro h X q hq
    exact h (ObjectProperty.prop_map_obj _ _
      (ObjectProperty.ofObj_apply (yoneda (C := C)).obj X)) q hq

/-- V.3.2 for a `C`-acyclic sheaf: for a covering sieve `R` of `X`, `H^q(R, F) = H^q(X, F)`. More
generally `H^q(R, F) = H^q(aR, F)` for every presheaf of sets `R`, with `aR` the associated sheaf.
-/
theorem bijective_extMap_sheafification {F : Sheaf J AddCommGrpCat.{w}}
    (hF : IsCAcyclic.{w, w₂} J F)
    (N : Cᵒᵖ ⥤ AddCommGrpCat.{w}) (q : ℕ) :
    Function.Bijective ((sheafificationAdjunction J AddCommGrpCat.{w}).extMap :
      Ext.{w₁} N F.obj q → Ext.{w₂} ((presheafToSheaf J AddCommGrpCat.{w}).obj N) F q) :=
  (sheafificationAdjunction J AddCommGrpCat.{w}).extMap_bijective
    freeAbelian_representables_isSeparating ((isCAcyclic_iff J F).1 hF) N q

/-- V.4.3, (i) ⇒ (ii): the groups `H^q(R, F)`, `q ≥ 1`, vanish for a `C`-acyclic sheaf `F` and a
covering sieve `R`. -/
theorem IsCAcyclic.subsingleton_cechCohomologySieve {F : Sheaf J AddCommGrpCat.{w}}
    (hF : IsCAcyclic.{w, w₂} J F) {X : C} {R : Sieve X} (hR : R ∈ J X) (q : ℕ) (hq : 1 ≤ q) :
    Subsingleton (cechCohomologySieve.{w, w₁} R F.obj q) := by
  have h := bijective_extMap_sheafification.{w, w₁, w₂} J hF
    (Presheaf.freeAbelian.obj R.functor) q
  have := isIso_freeAbelianSheaf_sieve J hR
  have := hF X q hq
  refine ⟨fun a b ↦ h.1 ?_⟩
  have key (x : Ext.{w₂} ((Presheaf.freeAbelianSheaf J).obj R.functor) F q) : x = 0 := by
    have h₁ : x = (Ext.mk₀ ((Presheaf.freeAbelianSheaf J).map R.functorInclusion)).comp
        ((Ext.mk₀ (inv ((Presheaf.freeAbelianSheaf J).map R.functorInclusion))).comp x (zero_add q))
        (zero_add q) := by
      rw [← Ext.comp_assoc_of_second_deg_zero, Ext.mk₀_comp_mk₀, IsIso.hom_inv_id, Ext.mk₀_id_comp]
    rw [h₁, Subsingleton.elim ((Ext.mk₀ (inv ((Presheaf.freeAbelianSheaf J).map
      R.functorInclusion))).comp x (zero_add q)) 0, Ext.comp_zero]
  exact (key _).trans (key _).symm

/-- V.4.3 (iii), written with elements: every class of degree `q ≥ 1` of a covering sieve dies on a
smaller covering sieve. This says that the colimit `Ȟ^q(X, F)` of the `H^q(R, F)` is zero. -/
def CechVanishes (F : Cᵒᵖ ⥤ AddCommGrpCat.{w}) : Prop :=
  ∀ (X : C) (R : Sieve X), R ∈ J X → ∀ q : ℕ, 1 ≤ q → ∀ c : cechCohomologySieve.{w, w₁} R F q,
    ∃ (R' : Sieve X) (h : R' ≤ R), R' ∈ J X ∧ cechCohomologySieveRestrict h c = 0

omit [HasExt.{w₁} (Cᵒᵖ ⥤ AddCommGrpCat.{w})] [HasExt.{w₂} (Sheaf J AddCommGrpCat.{w})] in
/-- A section over a covering sieve with values in a sheaf extends uniquely. -/
theorem bijective_restrict_sieve (F : Sheaf J AddCommGrpCat.{w}) {X : C} {R : Sieve X}
    (hR : R ∈ J X) : Function.Bijective
      (fun t : Presheaf.freeAbelian.obj (yoneda.obj X) ⟶ F.obj ↦
        Presheaf.freeAbelian.map R.functorInclusion ≫ t) := by
  have := isIso_freeAbelianSheaf_sieve J hR
  let adj := sheafificationAdjunction J AddCommGrpCat.{w}
  have key : (fun t : Presheaf.freeAbelian.obj (yoneda.obj X) ⟶ F.obj ↦
      Presheaf.freeAbelian.map R.functorInclusion ≫ t) =
      adj.homEquiv _ F ∘ (fun a ↦ (Presheaf.freeAbelianSheaf J).map R.functorInclusion ≫ a) ∘
        (adj.homEquiv _ F).symm := by
    funext t
    apply (adj.homEquiv _ F).symm.injective
    simp only [Function.comp_apply, Equiv.symm_apply_apply]
    exact adj.homEquiv_naturality_left_symm _ _
  rw [key]
  refine (adj.homEquiv _ F).bijective.comp (Function.Bijective.comp ?_
    (adj.homEquiv _ F).symm.bijective)
  exact ((asIso ((Presheaf.freeAbelianSheaf J).map R.functorInclusion)).homFromEquiv
    (Z := F)).symm.bijective

section Converse

variable {J} {S : ShortComplex (Sheaf J AddCommGrpCat.{w})} (hS : S.ShortExact)

omit [HasExt.{w₂} (Sheaf J AddCommGrpCat.{w})] in
include hS in
/-- If `0 → F → I → Q → 0` is exact and the Čech classes of `F` vanish locally, then every section
of `Q` over an object lifts to `I`. -/
theorem CechVanishes.exists_lift (hF : CechVanishes.{w, w₁} J S.X₁.obj) {X : C}
    (s : Presheaf.freeAbelian.obj (yoneda.obj X) ⟶ S.X₃.obj) :
    ∃ t : Presheaf.freeAbelian.obj (yoneda.obj X) ⟶ S.X₂.obj, t ≫ S.g.hom = s := by
  let p : S.X₂.obj ⟶ S.X₃.obj := S.g.hom
  -- the sieve of the arrows along which `s` lifts
  let x : (S.X₃.obj ⋙ forget _).obj (op X) :=
    yonedaEquiv ((Presheaf.freeAbelianAdj (C := C)).homEquiv _ _ s)
  have := hS.epi_g
  have hloc : Presheaf.IsLocallySurjective J p := by
    have := (Sheaf.isLocallySurjective_iff_epi' AddCommGrpCat.{w} S.g).2 hS.epi_g
    exact this
  let R : Sieve X := Presheaf.imageSieve p x
  have hR : R ∈ J X := Presheaf.imageSieve_mem J p x
  -- on this sieve, `s` is a section of the image of `p`
  have hcoker : (Presheaf.freeAbelian.map R.functorInclusion ≫ s) ≫ cokernel.π p = 0 := by
    apply ((Presheaf.freeAbelianAdj (C := C)).homEquiv _ _).injective
    rw [Adjunction.homEquiv_naturality_right, Adjunction.homEquiv_naturality_left]
    ext Y f
    obtain ⟨t, ht⟩ := f.2
    have h₁ : ((Presheaf.freeAbelianAdj (C := C)).homEquiv _ _ s).app Y f.1 =
        S.X₃.obj.map f.1.op x := by
      have h := ConcreteCategory.congr_hom
        (((Presheaf.freeAbelianAdj (C := C)).homEquiv _ _ s).naturality f.1.op) (𝟙 X)
      refine Eq.trans ?_ h
      refine congrArg (((Presheaf.freeAbelianAdj (C := C)).homEquiv _ _ s).app Y) ?_
      exact (Category.comp_id f.1).symm
    have h₂ : (cokernel.π p).app Y (p.app Y t) = 0 :=
      ConcreteCategory.congr_hom (NatTrans.congr_app (cokernel.condition p) Y) t
    have h₃ : (cokernel.π p).app Y (((Presheaf.freeAbelianAdj (C := C)).homEquiv _ _ s).app Y f.1) =
        0 := by
      rw [h₁]
      exact (congrArg ((cokernel.π p).app Y) ht).symm.trans h₂
    refine h₃.trans ?_
    rw [Adjunction.homEquiv_unit]
    rfl
  let u : Presheaf.freeAbelian.obj R.functor ⟶ Abelian.image p := kernel.lift _ _ hcoker
  have hu : u ≫ Abelian.image.ι p = Presheaf.freeAbelian.map R.functorInclusion ≫ s :=
    kernel.lift_ι _ _ _
  -- the exact sequence `0 → F → I → im(p) → 0` of presheaves
  have hSp : (S.map (sheafToPresheaf J AddCommGrpCat.{w})).Exact :=
    have := hS.mono_f
    hS.exact.map_of_mono_of_preservesKernel (sheafToPresheaf J AddCommGrpCat.{w}) inferInstance
      inferInstance
  have hzero : S.f.hom ≫ Abelian.factorThruImage p = 0 := by
    rw [← cancel_mono (Abelian.image.ι p), Category.assoc, Abelian.image.fac, zero_comp]
    exact (S.map (sheafToPresheaf J AddCommGrpCat.{w})).zero
  let T : ShortComplex (Cᵒᵖ ⥤ AddCommGrpCat.{w}) :=
    ShortComplex.mk S.f.hom (Abelian.factorThruImage p) hzero
  have hT : T.ShortExact :=
    { exact := by
        let φ : T ⟶ S.map (sheafToPresheaf J AddCommGrpCat.{w}) :=
          { τ₁ := 𝟙 _
            τ₂ := 𝟙 _
            τ₃ := Abelian.image.ι p
            comm₁₂ := (Category.id_comp _).trans (Category.comp_id _).symm
            comm₂₃ := (Category.id_comp _).trans (Abelian.image.fac p).symm }
        have h₁ : Epi φ.τ₁ := inferInstanceAs (Epi (𝟙 _))
        have h₂ : IsIso φ.τ₂ := inferInstanceAs (IsIso (𝟙 _))
        have h₃ : Mono φ.τ₃ := inferInstanceAs (Mono (Abelian.image.ι p))
        exact (ShortComplex.exact_iff_of_epi_of_isIso_of_mono φ).2 hSp
      mono_f := by
        have := hS.mono_f
        exact inferInstanceAs (Mono ((sheafToPresheaf J AddCommGrpCat.{w}).map S.f))
      epi_g := inferInstanceAs (Epi (Abelian.factorThruImage p)) }
  -- the obstruction dies on a smaller covering sieve
  obtain ⟨R', hle, hR', hc⟩ := hF X R hR 1 le_rfl ((Ext.mk₀ u).comp hT.extClass (zero_add 1))
  rw [cechCohomologySieveRestrict, ← Ext.comp_assoc_of_second_deg_zero, Ext.mk₀_comp_mk₀] at hc
  obtain ⟨v, hv⟩ := Ext.covariant_sequence_exact₃ _ hT _ _ hc
  obtain ⟨v, rfl⟩ := (Ext.mk₀_bijective _ _).2 v
  rw [Ext.mk₀_comp_mk₀] at hv
  have hv' : v ≫ Abelian.factorThruImage p =
      Presheaf.freeAbelian.map (Sieve.natTransOfLe hle) ≫ u :=
    (Ext.mk₀_bijective _ _).1 hv
  -- extend the lift to `X`
  obtain ⟨t, ht⟩ := (bijective_restrict_sieve J S.X₂ hR').2 v
  refine ⟨t, (bijective_restrict_sieve J S.X₃ hR').1 ?_⟩
  change Presheaf.freeAbelian.map R'.functorInclusion ≫ t = v at ht
  change Presheaf.freeAbelian.map R'.functorInclusion ≫ t ≫ p =
    Presheaf.freeAbelian.map R'.functorInclusion ≫ s
  have hincl : Sieve.natTransOfLe hle ≫ R.functorInclusion = R'.functorInclusion := rfl
  rw [← Category.assoc, ht, ← Abelian.image.fac p, reassoc_of% hv', hu, ← Category.assoc,
    ← Functor.map_comp, hincl]

omit [HasExt.{w₂} (Sheaf J AddCommGrpCat.{w})] in
include hS in
/-- If `0 → F → I → Q → 0` is exact and the Čech classes of `F` vanish locally, then
`0 → F → I → Q → 0` is exact in the category of presheaves. -/
theorem CechVanishes.shortExact (hF : CechVanishes.{w, w₁} J S.X₁.obj) :
    (S.map (sheafToPresheaf J AddCommGrpCat.{w})).ShortExact := by
  have := hS.mono_f
  have : Epi ((sheafToPresheaf J AddCommGrpCat.{w}).map S.g) := by
    refine Preadditive.epi_of_cancel_zero _ fun {Z} t ht ↦
      freeAbelian_representables_isSeparating _ _ fun G hG g ↦ ?_
    obtain ⟨K, ⟨X⟩, ⟨e⟩⟩ := hG
    rw [comp_zero, ← cancel_epi e.hom, comp_zero, ← Category.assoc]
    obtain ⟨a, ha⟩ := hF.exists_lift hS (e.hom ≫ g)
    rw [← ha, Category.assoc]
    exact (congrArg (a ≫ ·) ht).trans comp_zero
  exact
    { exact := hS.exact.map_of_mono_of_preservesKernel (sheafToPresheaf J AddCommGrpCat.{w})
        inferInstance inferInstance
      mono_f := inferInstanceAs (Mono ((sheafToPresheaf J AddCommGrpCat.{w}).map S.f))
      epi_g := this }

omit [HasExt.{w₂} (Sheaf J AddCommGrpCat.{w})] in
include hS in
/-- If `0 → F → I → Q → 0` is exact with `I` injective and the Čech classes of `F` vanish locally,
then so do those of `Q`. -/
theorem CechVanishes.quotient [Injective S.X₂] (hF : CechVanishes.{w, w₁} J S.X₁.obj) :
    CechVanishes.{w, w₁} J S.X₃.obj := by
  have hS' := hF.shortExact hS
  have hI : Injective S.X₂.obj :=
    (sheafificationAdjunction J AddCommGrpCat.{w}).map_injective S.X₂ inferInstance
  intro X R hR q hq c
  obtain ⟨R', h, hR', hc⟩ := hF X R hR (q + 1) (by lia) (c.comp hS'.extClass rfl)
  refine ⟨R', h, hR', ?_⟩
  have hc' : (cechCohomologySieveRestrict h c).comp hS'.extClass rfl = 0 :=
    (Ext.comp_assoc (a₁ := 0) (a₂ := q) (a₃ := 1) _ _ _ (zero_add q) rfl (by lia)).trans hc
  obtain ⟨y, hy⟩ := Ext.covariant_sequence_exact₃ _ hS' _ _ hc'
  obtain ⟨q, rfl⟩ : ∃ q', q = q' + 1 := ⟨q - 1, by lia⟩
  refine hy.symm.trans ?_
  have hy0 : y = 0 := (Ext.subsingleton_of_injective _ S.X₂.obj q).elim _ _
  rw [hy0, Ext.zero_comp]

end Converse

/-- V.4.3, (iii) ⇒ (i): if the Čech classes of `F` vanish locally, then `F` is `C`-acyclic. -/
theorem CechVanishes.isCAcyclic {F : Sheaf J AddCommGrpCat.{w}}
    (hF : CechVanishes.{w, w₁} J F.obj) : IsCAcyclic.{w, w₂} J F := by
  intro X q hq
  let J' := (EnoughInjectives.presentation F).some
  let S : ShortComplex (Sheaf J AddCommGrpCat.{w}) :=
    ShortComplex.mk J'.f (cokernel.π J'.f) (cokernel.condition _)
  have hS : S.ShortExact :=
    { exact := ShortComplex.exact_cokernel J'.f
      mono_f := J'.mono
      epi_g := inferInstanceAs (Epi (cokernel.π J'.f)) }
  have hI : Injective S.X₂ := J'.injective
  induction q, hq using Nat.le_induction generalizing F with
  | base =>
      refine subsingleton_of_forall_eq 0 fun x ↦ ?_
      obtain ⟨y, rfl⟩ := Ext.covariant_sequence_exact₁ _ hS x
        ((Ext.subsingleton_of_injective _ S.X₂ 0).elim _ _) rfl
      obtain ⟨y, rfl⟩ := (Ext.mk₀_bijective _ _).2 y
      let adj := sheafificationAdjunction J AddCommGrpCat.{w}
      obtain ⟨t, ht⟩ := hF.exists_lift hS (adj.homEquiv _ _ y)
      obtain ⟨t', ht'⟩ : ∃ t' : (Presheaf.freeAbelianSheaf J).obj (yoneda.obj X) ⟶ S.X₂,
          y = t' ≫ S.g := by
        refine ⟨(adj.homEquiv _ _).symm t, ?_⟩
        refine Eq.trans ?_ (adj.homEquiv_naturality_right_symm t S.g)
        apply (adj.homEquiv _ _).injective
        exact ht.symm.trans ((adj.homEquiv _ _).apply_symm_apply _).symm
      rw [ht', ← Ext.mk₀_comp_mk₀, Ext.comp_assoc_of_second_deg_zero, hS.comp_extClass,
        Ext.comp_zero]
  | succ q hq ih =>
      refine subsingleton_of_forall_eq 0 fun x ↦ ?_
      obtain ⟨y, rfl⟩ := Ext.covariant_sequence_exact₁ _ hS x
        ((Ext.subsingleton_of_injective _ S.X₂ q).elim _ _) rfl
      have hsub : Subsingleton
          (Ext.{w₂} ((Presheaf.freeAbelianSheaf J).obj (yoneda.obj X)) S.X₃ q) :=
        ih (F := S.X₃) (hF.quotient hS)
          { exact := ShortComplex.exact_cokernel (EnoughInjectives.presentation S.X₃).some.f
            mono_f := (EnoughInjectives.presentation S.X₃).some.mono
            epi_g := inferInstanceAs
              (Epi (cokernel.π (EnoughInjectives.presentation S.X₃).some.f)) }
          (EnoughInjectives.presentation S.X₃).some.injective
      rw [hsub.elim y 0, Ext.zero_comp]

/-- V.4.3: for a sheaf `F` on a small site the following are equivalent: (i) `H^q(X, F) = 0` for all
objects `X` and all `q ≥ 1`; (ii) `H^q(R, F) = 0` for all covering sieves `R` and all `q ≥ 1`; (iii)
`Ȟ^q(X, F) = 0` for all objects `X` and all `q ≥ 1` (in the form: every class of a covering sieve
dies on a smaller one). Sheaves of abelian groups; SGA has sheaves of modules, see 4.4. -/
theorem isCAcyclic_tfae (F : Sheaf J AddCommGrpCat.{w}) :
    List.TFAE [IsCAcyclic.{w, w₂} J F,
      ∀ (X : C) (R : Sieve X), R ∈ J X → ∀ q : ℕ, 1 ≤ q →
        Subsingleton (cechCohomologySieve.{w, w₁} R F.obj q),
      CechVanishes.{w, w₁} J F.obj] := by
  tfae_have 1 → 2 := fun h X R hR q hq ↦ h.subsingleton_cechCohomologySieve J hR q hq
  tfae_have 2 → 3 := fun h X R hR q hq c ↦ by
    have := h X R hR q hq
    exact ⟨R, le_rfl, hR, Subsingleton.elim _ _⟩
  tfae_have 3 → 1 := fun h ↦ h.isCAcyclic J
  tfae_finish

end SGA.SGA4.ExposeV
