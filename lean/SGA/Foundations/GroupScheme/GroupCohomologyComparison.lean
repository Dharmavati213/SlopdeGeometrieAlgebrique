/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.GroupScheme.GroupFunctorDerived
import SGA.Foundations.GroupScheme.LowDegreeCochains

/-!
# Comparing the cohomology of two group functors

Let `β` be a functor, `H` and `H'` group functors on its source and its target, `α : H ⟶ β^* H'` a homomorphism. Let `M` be a
module over `H` and `L` a module over `H'`, and let `θ : L(β U) → M(U)` be additive maps which are compatible with restriction and
with the actions (`GModuleComparison`).

* `GModuleComparison.map`: the map from the cochains of `H'` in `L` to the cochains of `H` in `M`. It commutes with the
  differentials (`globalD_map`).
* `GModuleComparison.map_bijective`: it is bijective if the powers of `H` have versal points, if `β` and `α` send these points to
  universal points of the powers of `H'`, and if `θ` is bijective on the objects over which they are defined.
* `GModuleComparison.cohomologyEquiv`: in this case `Hⁿ⁺¹(H', L) ≃ Hⁿ⁺¹(H, M)`.

Two special cases are lemmas 1.1.1 and 1.1.2 of SGA 3 III: the cohomology depends only on the restriction of the module to the powers
of the group; and it does not change under restriction of scalars.

## References

* SGA 3, Exposé III, 1.1.
-/

universe t t' w w' v v' u u'

open CategoryTheory Opposite Limits CategoryTheory.GModule

namespace GroupCochain

variable {Γ Γ' : Type*} [Monoid Γ] [Monoid Γ'] {A A' : Type*} [AddCommGroup A] [AddCommGroup A'] [DistribMulAction Γ A]
  [DistribMulAction Γ' A']

/-- The differential is compatible with a homomorphism of groups and a compatible map of modules in the other direction. -/
lemma d_comap (α : Γ →* Γ') (θ : A' →+ A) (h : ∀ g a, θ (α g • a) = g • θ a) {n : ℕ} (f : (Fin n → Γ') → A')
    (g : Fin (n + 1) → Γ) : d n (fun x ↦ θ (f fun i ↦ α (x i))) g = θ (d n f fun i ↦ α (g i)) := by
  rw [d_apply, d_apply, map_add, h, map_contractSum]
  refine congrArg₂ (· + ·) rfl ?_
  simp only [contractSum, map_contractNth]

end GroupCochain

namespace CategoryTheory

/-- A point of a presheaf of sets which is universal. -/
def IsUniversalPt {C : Type u} [Category.{v} C] (X : Cᵒᵖ ⥤ Type w) {U : Cᵒᵖ} (x : X.obj U) : Prop :=
  ∀ ⦃V : Cᵒᵖ⦄ (y : X.obj V), ∃! f : U ⟶ V, X.map f x = y

/-- A point of a presheaf of sets from which every other point can be obtained. -/
def IsVersalPt {C : Type u} [Category.{v} C] (X : Cᵒᵖ ⥤ Type w) {U : Cᵒᵖ} (x : X.obj U) : Prop :=
  ∀ ⦃V : Cᵒᵖ⦄ (y : X.obj V), ∃ f : U ⟶ V, X.map f x = y

lemma IsUniversalPt.isVersalPt {C : Type u} [Category.{v} C] {X : Cᵒᵖ ⥤ Type w} {U : Cᵒᵖ} {x : X.obj U} (h : IsUniversalPt X x) :
    IsVersalPt X x := fun _ y ↦ (h y).exists

/-- A universal point over a terminal object is universal. -/
lemma UniversalPoint.isUniversalPt {C : Type u} [Category.{v} C] {X : Cᵒᵖ ⥤ Type w} {e : C} (he : IsTerminal e)
    (z : UniversalPoint X (op e)) : IsUniversalPt X z.point := fun V y ↦
  ⟨z.lift (he.from V.unop).op y, z.map_lift _ y, fun f hf ↦ z.uniq _ y f (Quiver.Hom.unop_inj (he.hom_ext _ _)) hf⟩

variable {C : Type u} [Category.{v} C] {C' : Type u'} [Category.{v'} C'] {O : Cᵒᵖ ⥤ RingCat.{w}} {O' : C'ᵒᵖ ⥤ RingCat.{w'}}
  {H : Cᵒᵖ ⥤ GrpCat.{w}} {H' : C'ᵒᵖ ⥤ GrpCat.{w'}}

/-- Compatible maps from a module over `H'` to a module over `H`, along a functor `β` and a homomorphism `H ⟶ β^* H'`. -/
structure GModuleComparison (M : GModule.{t} O H) (L : GModule.{t'} O' H') where
  /-- The functor on the test objects. -/
  β : Cᵒᵖ ⥤ C'ᵒᵖ
  /-- The homomorphism of groups. -/
  α (U : Cᵒᵖ) : H.obj U →* H'.obj (β.obj U)
  map_α {U V : Cᵒᵖ} (f : U ⟶ V) (h : H.obj U) : (H'.map (β.map f)).hom (α U h) = α V ((H.map f).hom h)
  /-- The map of modules. -/
  θ (U : Cᵒᵖ) : L.module.obj (β.obj U) →+ M.module.obj U
  map_θ {U V : Cᵒᵖ} (f : U ⟶ V) (l : L.module.obj (β.obj U)) :
    M.module.restrictₛₗ f (θ U l) = θ V (L.module.restrictₛₗ (β.map f) l)
  θ_smul (U : Cᵒᵖ) (h : H.obj U) (l : L.module.obj (β.obj U)) : θ U (α U h • l) = h • θ U l

namespace GModuleComparison

variable {M : GModule.{t} O H} {L : GModule.{t'} O' H'} (Φ : GModuleComparison M L)

/-- The map on cochains. -/
def map (n : ℕ) : globalMaps (groupPower H' n) L.module →+ globalMaps (groupPower H n) M.module where
  toFun ψ := ⟨fun U g ↦ Φ.θ U (ψ.1 (Φ.β.obj U) fun i ↦ Φ.α U (g i)), fun U V f g ↦ by
    refine (Φ.map_θ f _).trans (congrArg (Φ.θ V) ((ψ.2 (Φ.β.map f) _).trans (congrArg (ψ.1 _) ?_)))
    exact funext fun i ↦ Φ.map_α f (g i)⟩
  map_zero' := Subtype.ext (funext fun U ↦ funext fun _ ↦ map_zero (Φ.θ U))
  map_add' _ _ := Subtype.ext (funext fun U ↦ funext fun _ ↦ map_add (Φ.θ U) _ _)

lemma map_apply {n : ℕ} (ψ : globalMaps (groupPower H' n) L.module) (U : Cᵒᵖ) (g : Fin n → H.obj U) :
    (Φ.map n ψ).1 U g = Φ.θ U (ψ.1 (Φ.β.obj U) fun i ↦ Φ.α U (g i)) := rfl

/-- The map on cochains commutes with the differentials. -/
lemma globalD_map {n : ℕ} (ψ : globalMaps (groupPower H' n) L.module) :
    M.globalD n (Φ.map n ψ) = Φ.map (n + 1) (L.globalD n ψ) :=
  Subtype.ext (funext fun U ↦ funext fun g ↦
    GroupCochain.d_comap (Φ.α U) (Φ.θ U) (Φ.θ_smul U) (ψ.1 (Φ.β.obj U)) g)

/-- The powers of `H` have versal points, which go to universal points of the powers of `H'`, and the map of modules is bijective on
the objects over which these points are defined. -/
def IsGood : Prop :=
  ∀ n : ℕ, ∃ (U : Cᵒᵖ) (x : (groupPower H n).obj U), IsVersalPt (groupPower H n) x ∧
    IsUniversalPt (groupPower H' n) (U := Φ.β.obj U) (fun i ↦ Φ.α U (x i)) ∧ Function.Bijective (Φ.θ U)

variable {Φ}

/-- The map on cochains is bijective. -/
lemma map_bijective (hΦ : Φ.IsGood) (n : ℕ) : Function.Bijective (Φ.map n) := by
  obtain ⟨U, x, hx, hx', hθ⟩ := hΦ n
  have key (φ φ' : globalMaps (groupPower H n) M.module) (h : φ.1 U x = φ'.1 U x) : φ = φ' := by
    refine Subtype.ext (funext fun V ↦ funext fun y ↦ ?_)
    obtain ⟨f, hf⟩ := hx y
    rw [← hf]
    exact (φ.2 f x).symm.trans ((congrArg _ h).trans (φ'.2 f x))
  constructor
  · intro ψ ψ' h
    refine Subtype.ext (funext fun V ↦ funext fun y ↦ ?_)
    obtain ⟨f, hf, -⟩ := hx' y
    have h' : ψ.1 (Φ.β.obj U) (fun i ↦ Φ.α U (x i)) = ψ'.1 (Φ.β.obj U) (fun i ↦ Φ.α U (x i)) :=
      hθ.1 (congrArg (fun φ : globalMaps (groupPower H n) M.module ↦ φ.1 U x) h)
    rw [← hf]
    exact (ψ.2 f _).symm.trans ((congrArg _ h').trans (ψ'.2 f _))
  · intro φ
    obtain ⟨l, hl⟩ := hθ.2 (φ.1 U x)
    have hu {V : C'ᵒᵖ} (y : (groupPower H' n).obj V) (f : Φ.β.obj U ⟶ V)
        (hf : (groupPower H' n).map f (fun i ↦ Φ.α U (x i)) = y) : f = (hx' y).choose :=
      (hx' y).choose_spec.2 f hf
    let ψ : globalMaps (groupPower H' n) L.module := ⟨fun V y ↦ L.module.restrictₛₗ (hx' y).choose l, fun V W f y ↦ by
      refine (L.module.map_comp_apply (hx' y).choose f l).symm.trans ?_
      refine congrArg (fun k ↦ L.module.restrictₛₗ k l) (hu _ _ ?_)
      rw [Functor.map_comp]
      exact congrArg ((groupPower H' n).map f) (hx' y).choose_spec.1⟩
    refine ⟨ψ, key _ _ ?_⟩
    rw [map_apply, ← hl]
    refine congrArg (Φ.θ U) ?_
    have h₁ : (hx' (V := Φ.β.obj U) fun i ↦ Φ.α U (x i)).choose = 𝟙 _ := by
      refine (hu _ _ ?_).symm
      rw [CategoryTheory.Functor.map_id]
      rfl
    change L.module.restrictₛₗ (hx' (V := Φ.β.obj U) fun i ↦ Φ.α U (x i)).choose l = l
    rw [h₁]
    exact congr(($(L.module.map_id _)).hom l)

/-- The isomorphism on cochains. -/
noncomputable def equiv (hΦ : Φ.IsGood) (n : ℕ) :
    globalMaps (groupPower H' n) L.module ≃+ globalMaps (groupPower H n) M.module :=
  AddEquiv.ofBijective (Φ.map n) (map_bijective hΦ n)

lemma equiv_apply (hΦ : Φ.IsGood) (n : ℕ) (ψ : globalMaps (groupPower H' n) L.module) : equiv hΦ n ψ = Φ.map n ψ := rfl

lemma map_mem_cocycles_iff (hΦ : Φ.IsGood) {n : ℕ} (ψ : globalMaps (groupPower H' n) L.module) :
    Φ.map n ψ ∈ M.cocycles n ↔ ψ ∈ L.cocycles n := by
  rw [mem_cocycles, mem_cocycles, globalD_map, map_eq_zero_iff _ (map_bijective hΦ _).1]

/-- The isomorphism on cocycles, `Zⁿ(H', L) ≃ Zⁿ(H, M)`. -/
noncomputable def cocyclesEquiv (hΦ : Φ.IsGood) (n : ℕ) : L.cocycles n ≃+ M.cocycles n where
  toFun z := ⟨Φ.map n z.1, (map_mem_cocycles_iff hΦ _).mpr z.2⟩
  invFun z := ⟨(equiv hΦ n).symm z.1, (map_mem_cocycles_iff hΦ _).mp (by
    rw [← equiv_apply hΦ, AddEquiv.apply_symm_apply]
    exact z.2)⟩
  left_inv z := Subtype.ext ((equiv hΦ n).symm_apply_apply z.1)
  right_inv z := Subtype.ext ((equiv hΦ n).apply_symm_apply z.1)
  map_add' _ _ := Subtype.ext (map_add (Φ.map n) _ _)

lemma cocyclesEquiv_coe (hΦ : Φ.IsGood) {n : ℕ} (z : L.cocycles n) : (cocyclesEquiv hΦ n z).1 = Φ.map n z.1 := rfl

/-- A cocycle is a coboundary if and only if the corresponding cocycle is. -/
lemma toCohomology_cocyclesEquiv_eq_zero_iff (hΦ : Φ.IsGood) {n : ℕ} (z : L.cocycles (n + 1)) :
    M.toCohomology n (cocyclesEquiv hΦ _ z) = 0 ↔ L.toCohomology n z = 0 := by
  rw [toCohomology_eq_zero_iff, toCohomology_eq_zero_iff, cocyclesEquiv_coe]
  constructor
  · rintro ⟨φ, hφ⟩
    refine ⟨(equiv hΦ n).symm φ, (map_bijective hΦ (n + 1)).1 ?_⟩
    rw [← globalD_map, ← equiv_apply hΦ, AddEquiv.apply_symm_apply, hφ]
  · rintro ⟨ψ, hψ⟩
    exact ⟨Φ.map n ψ, by rw [globalD_map, hψ]⟩

lemma map_cocyclesEquiv_ker (hΦ : Φ.IsGood) (n : ℕ) :
    AddSubgroup.map (cocyclesEquiv hΦ (n + 1) : L.cocycles (n + 1) →+ M.cocycles (n + 1)) (L.toCohomology n).ker =
      (M.toCohomology n).ker := by
  refine le_antisymm ?_ fun z hz ↦ ⟨(cocyclesEquiv hΦ (n + 1)).symm z, ?_, AddEquiv.apply_symm_apply _ _⟩
  · rintro _ ⟨z, hz, rfl⟩
    exact (toCohomology_cocyclesEquiv_eq_zero_iff hΦ z).mpr hz
  · refine (toCohomology_cocyclesEquiv_eq_zero_iff hΦ _).mp ?_
    rw [AddEquiv.apply_symm_apply]
    exact hz

/-- The isomorphism `Hⁿ⁺¹(H', L) ≃ Hⁿ⁺¹(H, M)`. -/
noncomputable def cohomologyEquiv (hΦ : Φ.IsGood) (n : ℕ) :
    (cohomology.{t'} O' H' (n + 1)).obj L ≃+ (cohomology.{t} O H (n + 1)).obj M :=
  (QuotientAddGroup.quotientKerEquivOfSurjective _ (L.toCohomology_surjective n)).symm.trans
    ((QuotientAddGroup.congr _ _ (cocyclesEquiv hΦ (n + 1)) (map_cocyclesEquiv_ker hΦ n)).trans
      (QuotientAddGroup.quotientKerEquivOfSurjective _ (M.toCohomology_surjective n)))

lemma cohomologyEquiv_toCohomology (hΦ : Φ.IsGood) {n : ℕ} (z : L.cocycles (n + 1)) :
    cohomologyEquiv hΦ n (L.toCohomology n z) = M.toCohomology n (cocyclesEquiv hΦ _ z) := by
  have h : (QuotientAddGroup.quotientKerEquivOfSurjective _ (L.toCohomology_surjective n)).symm (L.toCohomology n z) =
      QuotientAddGroup.mk z := by
    rw [AddEquiv.symm_apply_eq]
    rfl
  change QuotientAddGroup.quotientKerEquivOfSurjective _ (M.toCohomology_surjective n)
    (QuotientAddGroup.congr _ _ _ (map_cocyclesEquiv_ker hΦ n)
      ((QuotientAddGroup.quotientKerEquivOfSurjective _ (L.toCohomology_surjective n)).symm (L.toCohomology n z))) = _
  rw [h]
  rfl

end GModuleComparison

end CategoryTheory
