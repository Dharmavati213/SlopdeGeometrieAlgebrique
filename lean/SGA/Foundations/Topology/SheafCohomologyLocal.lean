/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import Weil.Topology.Sheaves.Cohomology.HomotopyInvariance
import StacksFrontier.Topology.Sheaves.Functors.Pullback.UnitOnSections
import SGA.Foundations.Topology.SheafLocalHomeomorph

/-!
# Cohomology along local homeomorphisms

Let `p : E → B` be a local homeomorphism, `T` an abelian sheaf on `B` and `σ` a global section of `p⁻¹ T`.
For a sheaf `G` on `B` this gives maps `Extⁿ(T, G) → Hⁿ(E, p⁻¹ G)` (`TopCat.SheafH.extToH`).

* `TopCat.SheafH.subsingleton_H_pullback`: inverse images of injective sheaves have no higher cohomology.
* `TopCat.SheafH.extToH_bijective`: if the maps are bijective in degree `0`, they are bijective in all
  degrees.
* `TopCat.SheafH.equiv₀_cohomologyPullback`: on `H⁰`, the inverse image of classes is the inverse image of
  sections.
-/

open CategoryTheory CategoryTheory.Limits TopologicalSpace Abelian Opposite
open Stacks.Cohomology.AbelianColimit (sheafPullback)
open TopCat.SheafCohomology

universe w u

/-- Let `F` be an exact functor and `σ : A → F T`. If the maps `Hom(T, G) → Hom(A, F G)` given by `σ` are
bijective and `Extⁿ(A, F J) = 0` for `J` injective and `n > 0`, then the maps `Extⁿ(T, G) → Extⁿ(A, F G)`
given by `σ` are bijective for all `n`. -/
theorem CategoryTheory.Abelian.Ext.bijective_comp_mapExactFunctor
    {C D : Type*} [Category C] [Abelian C] [HasExt.{w} C] [EnoughInjectives C]
    [Category D] [Abelian D] [HasExt.{w} D] (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F]
    [PreservesFiniteColimits F] (T : C) (A : D) (σ : Ext.{w} A (F.obj T) 0)
    (h0 : ∀ G : C, Function.Bijective fun φ : T ⟶ G => σ.comp (Ext.mk₀ (F.map φ)) (add_zero 0))
    (hJ : ∀ (J : C) [Injective J] (n : ℕ), Subsingleton (Ext.{w} A (F.obj J) (n + 1)))
    (n : ℕ) (G : C) :
    Function.Bijective fun x : Ext.{w} T G n =>
      σ.comp (x.mapExactFunctor F : Ext.{w} (F.obj T) (F.obj G) n) (zero_add n) := by
  induction n generalizing G with
  | zero =>
    have h : (fun φ : T ⟶ G => σ.comp (Ext.mk₀ (F.map φ)) (add_zero 0)) =
        (fun x : Ext.{w} T G 0 =>
          σ.comp (x.mapExactFunctor F : Ext.{w} (F.obj T) (F.obj G) 0) (zero_add 0)) ∘ Ext.mk₀ :=
      funext fun φ => by rw [Function.comp_apply, Ext.mapExactFunctor_mk₀]
    have h1 := h0 G
    rw [h] at h1
    exact (Function.Bijective.of_comp_iff _ (Ext.mk₀_bijective _ _)).1 h1
  | succ n ih =>
    let I : InjectivePresentation G := Classical.arbitrary _
    have : Mono I.f := I.mono
    let S := ShortComplex.mk _ _ (cokernel.condition I.f)
    have hS : S.ShortExact := { exact := ShortComplex.exact_cokernel I.f }
    have : Injective S.X₂ := I.injective
    have hS' := hS.map_of_exact F
    have hnat : ∀ x : Ext.{w} T S.X₃ n,
        σ.comp ((x.comp hS.extClass rfl).mapExactFunctor F) (zero_add (n + 1)) =
          (σ.comp (x.mapExactFunctor F : Ext.{w} (F.obj T) (F.obj S.X₃) n) (zero_add n)).comp
            hS'.extClass rfl := fun x => by
      rw [Ext.mapExactFunctor_comp, Ext.mapExactFunctor_extClass, Ext.comp_assoc]
      omega
    constructor
    · refine (injective_iff_map_eq_zero ((σ.precomp (F.obj G) (zero_add (n + 1))).comp
        (F.mapExtAddHom T G (n + 1)))).2 ?_
      intro x hx
      replace hx : σ.comp (x.mapExactFunctor F : Ext.{w} (F.obj T) (F.obj G) (n + 1))
        (zero_add (n + 1)) = 0 := hx
      obtain ⟨y, rfl⟩ := Ext.covariant_sequence_exact₁ _ hS x (Ext.eq_zero_of_injective _) rfl
      rw [hnat] at hx
      obtain ⟨z, hz⟩ := Ext.covariant_sequence_exact₃ _ hS' _ rfl hx
      obtain ⟨z', rfl⟩ := (ih S.X₂).2 z
      have hy : y = z'.comp (Ext.mk₀ S.g) (add_zero n) := by
        apply (ih S.X₃).1
        refine Eq.trans hz.symm ?_
        simp only [Ext.mapExactFunctor_comp, Ext.mapExactFunctor_mk₀]
        exact Ext.comp_assoc_of_third_deg_zero _ _ _ _
      rw [hy, Ext.comp_assoc_of_second_deg_zero, hS.comp_extClass, Ext.comp_zero]
    · intro y
      obtain ⟨z, hz⟩ := Ext.covariant_sequence_exact₁ _ hS' y ((hJ S.X₂ n).elim _ _) rfl
      obtain ⟨z', rfl⟩ := (ih S.X₃).2 z
      exact ⟨z'.comp hS.extClass rfl, (hnat z').trans hz⟩

theorem CategoryTheory.Abelian.Ext.comp_iso_comp_comp {D : Type*} [Category D] [Abelian D]
    [HasExt.{w} D] {A B B' G G' : D} (s : Ext.{w} A B 0) (e : B ≅ B') {n : ℕ} (y : Ext.{w} B G n)
    (r : G ⟶ G') :
    (s.comp (Ext.mk₀ e.hom) (add_zero 0)).comp
        ((Ext.mk₀ e.inv).comp (y.comp (Ext.mk₀ r) (add_zero n)) (zero_add n)) (zero_add n) =
      (s.comp y (zero_add n)).comp (Ext.mk₀ r) (add_zero n) := by
  rw [Ext.comp_assoc_of_second_deg_zero, Ext.mk₀_comp_mk₀_assoc, Iso.hom_inv_id, Ext.mk₀_id_comp,
    Ext.comp_assoc_of_third_deg_zero]

namespace TopCat.SheafH

variable {X Y Z : TopCat.{u}}

/-- Abelian sheaves on a topological space. -/
abbrev AbSh (X : TopCat.{u}) :=
  CategoryTheory.Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}

/-- The constant sheaf functor. -/
noncomputable abbrev cst (X : TopCat.{u}) : AddCommGrpCat.{u} ⥤ AbSh X :=
  constantSheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}

/-- An isomorphism of coefficients gives a bijection on cohomology. -/
theorem constant_map_bijective {X : TopCat.{u}} {A B : AddCommGrpCat.{u}} (e : A ≅ B) (n : ℕ) :
    Function.Bijective (CategoryTheory.Sheaf.H.map.{u} ((cst X).map e.hom) n) :=
  sheafH_map_bijective _ n

/-- The inverse image of a section, as a section over the inverse image. -/
noncomputable abbrev unitSec (p : X ⟶ Y) (F : AbSh Y) (W : Opens Y) :
    F.obj.obj (op W) ⟶ ((sheafPullback p).obj F).obj.obj (op ((Opens.map p).obj W)) :=
  ((pullbackAdjunction p).unit.app F).hom.app (op W)

/-- The global section `1` of the constant sheaf `ℤ`. -/
noncomputable abbrev oneSec (X : TopCat.{u}) :
    ((cst X).obj (AddCommGrpCat.of (ULift.{u} ℤ))).obj.obj (op (⊤ : Opens X)) :=
  (constantSheafAdjunction X).unit.app (AddCommGrpCat.of (ULift.{u} ℤ)) (ULift.up 1)

theorem equiv₀_mk₀ (F : AbSh X) (φ : (cst X).obj (AddCommGrpCat.of (ULift.{u} ℤ)) ⟶ F) :
    CategoryTheory.Sheaf.H.equiv₀ F isTerminalTop (Ext.mk₀ φ) = φ.hom.app (op ⊤) (oneSec X) := by
  have h := ConcreteCategory.congr_hom
    ((constantSheafAdjunction X).homEquiv_unit (X := AddCommGrpCat.of (ULift.{u} ℤ)) (Y := F) (f := φ))
    (ULift.up 1)
  refine Eq.trans ?_ h
  simp only [CategoryTheory.Sheaf.H.equiv₀, AddEquiv.trans_apply]
  have h' : Ext.addEquiv₀ (Ext.mk₀ φ) = φ :=
    (Ext.addEquiv₀ (X := (cst X).obj (AddCommGrpCat.of (ULift.{u} ℤ))) (Y := F)).apply_symm_apply φ
  rw [h']
  rfl

/-- On `H⁰`, the inverse image of classes is the inverse image of sections. -/
theorem equiv₀_cohomologyPullback (p : X ⟶ Y) (F : AbSh Y) (x : CategoryTheory.Sheaf.H.{u} F 0) :
    CategoryTheory.Sheaf.H.equiv₀ _ isTerminalTop (cohomologyPullback p F 0 x) =
      unitSec p F ⊤ (CategoryTheory.Sheaf.H.equiv₀ F isTerminalTop x) := by
  obtain ⟨φ, rfl⟩ := (Ext.mk₀_bijective _ _).2 x
  rw [cohomologyPullback_apply, Ext.mapExactFunctor_mk₀, Ext.mk₀_comp_mk₀, equiv₀_mk₀, equiv₀_mk₀]
  have h1 := ConcreteCategory.congr_hom
    (constantSheafIsoPullback_unit p (AddCommGrpCat.of (ULift.{u} ℤ))) (ULift.up 1)
  have h2 := ConcreteCategory.congr_hom (congrArg (fun ψ => ψ.hom.app (op ⊤))
    ((pullbackAdjunction p).unit.naturality φ)) (oneSec Y)
  refine Eq.trans ?_ h2.symm
  exact congrArg (((sheafPullback p).map φ).hom.app (op ⊤)) h1

/-! ### Vanishing -/

/-- Flasque sheaves have no higher cohomology. -/
theorem subsingleton_H_of_isFlasque (n : ℕ) (F : AbSh X) (hF : TopCat.Sheaf.IsFlasque (X := X) F) :
    Subsingleton (CategoryTheory.Sheaf.H.{u} F (n + 1)) := by
  induction n generalizing F with
  | zero =>
    let I : InjectivePresentation F := Classical.arbitrary _
    have : Mono I.f := I.mono
    let S := ShortComplex.mk _ _ (cokernel.condition I.f)
    have hS : S.ShortExact := { exact := ShortComplex.exact_cokernel I.f }
    have : Injective S.X₂ := I.injective
    have : TopCat.Sheaf.IsFlasque (X := X) S.X₁ := hF
    refine subsingleton_of_forall_eq 0 fun x => ?_
    obtain ⟨y, hy⟩ := Ext.covariant_sequence_exact₁ _ hS x (Ext.eq_zero_of_injective _) rfl
    obtain ⟨t, ht⟩ := (AddCommGrpCat.epi_iff_surjective _).1
      (TopCat.Sheaf.IsFlasque.epi_of_shortExact (X := X) (U := ⊤) hS)
      (CategoryTheory.Sheaf.H.equiv₀ _ isTerminalTop y)
    have h1 : y = CategoryTheory.Sheaf.H.map S.g 0
        ((CategoryTheory.Sheaf.H.equiv₀ _ isTerminalTop).symm t) := by
      apply (CategoryTheory.Sheaf.H.equiv₀ _ isTerminalTop).injective
      rw [← CategoryTheory.Sheaf.H.equiv₀_naturality, AddEquiv.apply_symm_apply]
      exact ht.symm
    rw [← hy, h1, CategoryTheory.Sheaf.H.map_apply, Ext.comp_assoc_of_second_deg_zero,
      hS.comp_extClass, Ext.comp_zero]
  | succ n ih =>
    let I : InjectivePresentation F := Classical.arbitrary _
    have : Mono I.f := I.mono
    let S := ShortComplex.mk _ _ (cokernel.condition I.f)
    have hS : S.ShortExact := { exact := ShortComplex.exact_cokernel I.f }
    have : Injective S.X₂ := I.injective
    have : TopCat.Sheaf.IsFlasque (X := X) S.X₁ := hF
    have : TopCat.Sheaf.IsFlasque (X := X) S.X₂ :=
      Stacks.Cohomology.AbelianVanishing.isFlasque_of_injective S.X₂
    have h3 := ih S.X₃ (TopCat.Sheaf.IsFlasque.of_shortExact_of_isFlasque₁₂ (X := X) hS)
    refine subsingleton_of_forall_eq 0 fun x => ?_
    obtain ⟨y, hy⟩ := Ext.covariant_sequence_exact₁ _ hS x (Ext.eq_zero_of_injective _) rfl
    rw [← hy, h3.elim y 0, Ext.zero_comp]

/-- The inverse image of an injective sheaf along a local homeomorphism has no higher cohomology. -/
theorem subsingleton_H_pullback (p : X ⟶ Y) (hp : IsLocalHomeomorph p) (J : AbSh Y) [Injective J]
    (n : ℕ) (hn : 0 < n) :
    Subsingleton (CategoryTheory.Sheaf.H.{u} ((sheafPullback p).obj J) n) := by
  have h1 : TopCat.Sheaf.IsFlasque (X := Y) J :=
    Stacks.Cohomology.AbelianVanishing.isFlasque_of_injective J
  have h2 : TopCat.Sheaf.IsFlasque ((sheafPullback p).obj J) :=
    TopCat.Sheaf.isFlasque_pullback p hp J
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  exact subsingleton_H_of_isFlasque n _ h2

/-! ### From `Ext` on the base to cohomology on the local homeomorphism -/

section ExtToH

variable (p : X ⟶ Y) (T : AbSh Y)
  (σ : ((sheafPullback p).obj T).obj.obj (op (⊤ : Opens X)))

/-- The class of degree `0` given by a global section. -/
noncomputable abbrev secClass (F : AbSh X) (σ : F.obj.obj (op (⊤ : Opens X))) :
    CategoryTheory.Sheaf.H.{u} F 0 :=
  (CategoryTheory.Sheaf.H.equiv₀ F isTerminalTop).symm σ

/-- The map `Extⁿ(T, G) → Hⁿ(X, p⁻¹ G)` given by a global section of `p⁻¹ T`. -/
noncomputable def extToH (G : AbSh Y) (n : ℕ) :
    Ext.{u} T G n →+ CategoryTheory.Sheaf.H.{u} ((sheafPullback p).obj G) n :=
  ((secClass _ σ).precomp _ (zero_add n)).comp ((sheafPullback p).mapExtAddHom T G n)

theorem extToH_apply (G : AbSh Y) (n : ℕ) (x : Ext.{u} T G n) :
    extToH p T σ G n x =
      Ext.comp (secClass _ σ) (x.mapExactFunctor (sheafPullback p)) (zero_add n) := rfl

theorem extToH_comp_mk₀ {G G' : AbSh Y} (φ : G ⟶ G') (n : ℕ) (x : Ext.{u} T G n) :
    extToH p T σ G' n (x.comp (Ext.mk₀ φ) (add_zero n)) =
      CategoryTheory.Sheaf.H.map ((sheafPullback p).map φ) n (extToH p T σ G n x) := by
  rw [extToH_apply, extToH_apply, Ext.mapExactFunctor_comp, Ext.mapExactFunctor_mk₀,
    CategoryTheory.Sheaf.H.map_apply, Ext.comp_assoc_of_third_deg_zero]

theorem extToH_comp_extClass {S : ShortComplex (AbSh Y)} (hS : S.ShortExact) (n : ℕ)
    (x : Ext.{u} T S.X₃ n) :
    extToH p T σ S.X₁ (n + 1) (x.comp hS.extClass rfl) =
      (extToH p T σ S.X₃ n x).comp (hS.map_of_exact (sheafPullback p)).extClass rfl := by
  rw [extToH_apply, extToH_apply, Ext.mapExactFunctor_comp, Ext.mapExactFunctor_extClass,
    Ext.comp_assoc]
  omega

theorem equiv₀_extToH_mk₀ {G : AbSh Y} (φ : T ⟶ G) :
    CategoryTheory.Sheaf.H.equiv₀ _ isTerminalTop (extToH p T σ G 0 (Ext.mk₀ φ)) =
      ((sheafPullback p).map φ).hom.app (op ⊤) σ := by
  rw [extToH_apply, Ext.mapExactFunctor_mk₀]
  have h := CategoryTheory.Sheaf.H.equiv₀_naturality isTerminalTop ((sheafPullback p).map φ)
    (secClass _ σ)
  rw [AddEquiv.apply_symm_apply] at h
  exact h.symm

/-- If the maps `Extⁿ(T, G) → Hⁿ(X, p⁻¹ G)` are bijective in degree `0`, they are bijective in every
degree, for `p` a local homeomorphism. -/
theorem extToH_bijective (hp : IsLocalHomeomorph p)
    (h0 : ∀ G : AbSh Y, Function.Bijective
      fun φ : T ⟶ G => ((sheafPullback p).map φ).hom.app (op ⊤) σ) (n : ℕ) (G : AbSh Y) :
    Function.Bijective (extToH p T σ G n) := by
  refine CategoryTheory.Abelian.Ext.bijective_comp_mapExactFunctor (sheafPullback p) T _ (secClass _ σ)
    (fun G => ?_) (fun J _ n => subsingleton_H_pullback p hp J (n + 1) n.succ_pos) n G
  have h : (fun φ : T ⟶ G => ((sheafPullback p).map φ).hom.app (op ⊤) σ) =
      (CategoryTheory.Sheaf.H.equiv₀ _ isTerminalTop) ∘ fun φ : T ⟶ G =>
        (secClass _ σ).comp (Ext.mk₀ ((sheafPullback p).map φ)) (add_zero 0) := by
    funext φ
    rw [Function.comp_apply, ← equiv₀_extToH_mk₀ p T σ φ, extToH_apply, Ext.mapExactFunctor_mk₀]
  have h1 := h0 G
  rw [h] at h1
  exact (Function.Bijective.of_comp_iff' (AddEquiv.bijective _) _).1 h1

end ExtToH

/-- The maps `extToH` are compatible with inverse images. -/
theorem extToH_comp (p : X ⟶ Y) (v : Z ⟶ X) {T T' : AbSh Y} (γ : T' ⟶ T)
    (σ : ((sheafPullback p).obj T).obj.obj (op (⊤ : Opens X)))
    (σ' : ((sheafPullback (v ≫ p)).obj T').obj.obj (op (⊤ : Opens Z)))
    (hσ : ((sheafPullback (v ≫ p)).map γ).hom.app (op ⊤) σ' =
      ((pullbackCompIso p v).inv.app T).hom.app (op ⊤)
        (unitSec v ((sheafPullback p).obj T) ⊤ σ))
    (G : AbSh Y) (n : ℕ) (x : Ext.{u} T G n) :
    extToH (v ≫ p) T' σ' G n ((Ext.mk₀ γ).comp x (zero_add n)) =
      CategoryTheory.Sheaf.H.map ((pullbackCompIso p v).inv.app G) n
        (cohomologyPullback v _ n (extToH p T σ G n x)) := by
  have key : (secClass _ σ').comp (Ext.mk₀ ((sheafPullback (v ≫ p)).map γ)) (add_zero 0) =
      (cohomologyPullback v _ 0 (secClass _ σ)).comp
        (Ext.mk₀ ((pullbackCompIso p v).inv.app T)) (add_zero 0) := by
    apply (CategoryTheory.Sheaf.H.equiv₀ _ isTerminalTop).injective
    have h1 := CategoryTheory.Sheaf.H.equiv₀_naturality isTerminalTop
      ((sheafPullback (v ≫ p)).map γ) (secClass _ σ')
    have h2 := CategoryTheory.Sheaf.H.equiv₀_naturality isTerminalTop
      ((pullbackCompIso p v).inv.app T) (cohomologyPullback v _ 0 (secClass _ σ))
    rw [AddEquiv.apply_symm_apply] at h1
    have h3 := equiv₀_cohomologyPullback v ((sheafPullback p).obj T) (secClass _ σ)
    rw [AddEquiv.apply_symm_apply] at h3
    exact h1.symm.trans (hσ.trans ((congrArg _ h3.symm).trans h2))
  rw [extToH_apply, Ext.mapExactFunctor_comp, Ext.mapExactFunctor_mk₀,
    ← Ext.comp_assoc_of_second_deg_zero, key]
  rw [Stacks.Homology.ext_mapExactFunctor_of_iso (sheafPullback p ⋙ sheafPullback v) _
    (pullbackCompIso p v).symm _ n G x,
    Stacks.Homology.ext_mapExactFunctor_comp_functor _ _ _ n G x]
  refine (CategoryTheory.Abelian.Ext.comp_iso_comp_comp _ ((pullbackCompIso p v).symm.app T) _ _).trans ?_
  rw [CategoryTheory.Sheaf.H.map_apply, cohomologyPullback_apply, cohomologyPullback_apply,
    extToH_apply, Ext.mapExactFunctor_comp]
  congr 1
  exact Ext.comp_assoc_of_second_deg_zero _ _ _ _

end TopCat.SheafH
