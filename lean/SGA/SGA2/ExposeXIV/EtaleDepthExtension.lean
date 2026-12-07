/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA2.ExposeXIV.EtaleDepthOfScheme

/-!
# SGA 2, Exposé XIV, 1.6 c), for finite constant sheaves

Let `U ⊆ X` be open, with complement `Y`.

* `HasEtaleDepthComplex.of_distTriang`: if `A → B → C` is a distinguished triangle and `A` and `C` have étale `Y`-depth
  `≥ n`, so has `B`.
* `HasSchemeEtaleDepth.constComplex_of_finite`: **XIV.1.6 c)** for constant sheaves with finite values. Suppose that `X`
  has étale `Y`-depth `≥ n` for `L`, and let `A` be a finite commutative group. If all prime numbers that divide the order
  of `A` are in `L`, the constant sheaf `A` has étale `Y`-depth `≥ n`.
-/

noncomputable section

universe u

open CategoryTheory Limits Opposite AlgebraicGeometry AlgebraicGeometry.Scheme Triangulated Pretriangulated

namespace SGA.SGA2.ExposeXIV

section Abstract

variable {D : Type*} [Category* D] [Preadditive D] [HasZeroObject D] [HasShift D ℤ]
  [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D] {t : TStructure D}

/-- If the cone of `f` is in degrees `≥ m`, maps from objects in degrees `≤ m - 1` to the target of `f` lift. -/
theorem IsCoconnected.exists_lift {A B : D} {f : A ⟶ B} {m : ℤ} (h : IsCoconnected t f m) {Z : D} [t.IsLE Z (m - 1)]
    (y : Z ⟶ B) : ∃ x : Z ⟶ A, y = x ≫ f := by
  obtain ⟨C, g, k, hT⟩ := distinguished_cocone_triangle f
  have hC : t.IsGE C m := h g k hT
  exact Triangle.coyoneda_exact₂ _ hT y (t.zero (y ≫ g) (m - 1) m (by lia))

/-- If the cone of `f` is in degrees `≥ m`, maps from objects in degrees `≤ m` to the source of `f` are determined by their
composites with `f`. -/
theorem IsCoconnected.eq_zero_of_comp {A B : D} {f : A ⟶ B} {m : ℤ} (h : IsCoconnected t f m) {Z : D} [t.IsLE Z m]
    (x : Z ⟶ A) (hx : x ≫ f = 0) : x = 0 := by
  obtain ⟨C, g, k, hT⟩ := distinguished_cocone_triangle f
  have hC : t.IsGE C m := h g k hT
  have hT' := inv_rot_of_distTriang _ hT
  obtain ⟨c, hc⟩ := Triangle.coyoneda_exact₂ _ hT' x hx
  have hC' : t.IsGE (C⟦(-1 : ℤ)⟧) (m + 1) := t.isGE_shift C m (-1) (m + 1) (by lia)
  have hc0 : c = 0 := by
    have : t.IsGE (Triangle.mk f g k).invRotate.obj₁ (m + 1) := hC'
    exact t.zero c m (m + 1) (by lia)
  rw [hc, hc0]
  exact zero_comp

/-- The two properties above characterize the morphisms with a cone in degrees `≥ m`. -/
theorem isCoconnected_of_lift {A B : D} {f : A ⟶ B} {m : ℤ}
    (h₁ : ∀ (Z : D) [t.IsLE Z (m - 1)] (y : Z ⟶ B), ∃ x : Z ⟶ A, y = x ≫ f)
    (h₂ : ∀ (Z : D) [t.IsLE Z m] (x : Z ⟶ A), x ≫ f = 0 → x = 0) : IsCoconnected t f m := by
  intro C g k hT
  refine (t.isGE_iff_orthogonal (m - 1) m (by lia) C).2 fun Z c hZ ↦ ?_
  -- the composite `Z → C → A[1]` is zero
  have hk : c ≫ k = 0 := by
    let Z' : D := Z⟦(-1 : ℤ)⟧
    have hZ' : t.IsLE Z' m := t.isLE_shift Z (m - 1) (-1) m (by lia)
    let e : Z'⟦(1 : ℤ)⟧ ≅ Z := (shiftEquiv D (1 : ℤ)).counitIso.app Z
    obtain ⟨x, hx⟩ := (shiftFunctor D (1 : ℤ)).map_surjective (e.hom ≫ c ≫ k)
    have hxf : x ≫ f = 0 := by
      refine (shiftFunctor D (1 : ℤ)).map_injective ?_
      rw [Functor.map_comp, hx, Functor.map_zero, Category.assoc, Category.assoc]
      have h3 : k ≫ f⟦(1 : ℤ)⟧' = 0 := comp_distTriang_mor_zero₃₁ _ hT
      rw [h3, comp_zero, comp_zero]
    rw [h₂ Z' x hxf, Functor.map_zero] at hx
    rw [← cancel_epi e.hom, ← hx, comp_zero]
  obtain ⟨b, rfl⟩ := Triangle.coyoneda_exact₃ _ hT c hk
  obtain ⟨a, rfl⟩ := h₁ Z b
  have h12 : f ≫ g = 0 := comp_distTriang_mor_zero₁₂ _ hT
  change (a ≫ f) ≫ g = 0
  rw [Category.assoc, h12, comp_zero]

/-- Let `η : 1 → T` be a natural map to a triangulated functor, and `A → B → C → A[1]` a distinguished triangle. If `η` has
a cone in degrees `≥ m` at `A` and at `C`, in degrees `≥ m - 1` at `A[1]` and in degrees `≥ m + 1` at `C[-1]`, then it has
a cone in degrees `≥ m` at `B`. -/
theorem isCoconnected_app_of_distTriang (T : D ⥤ D) [T.CommShift ℤ] [T.IsTriangulated] (η : 𝟭 D ⟶ T)
    {A B C : D} {f : A ⟶ B} {g : B ⟶ C} {h : C ⟶ A⟦(1 : ℤ)⟧} (hT : Triangle.mk f g h ∈ distTriang D) {m : ℤ}
    (hA : IsCoconnected t (η.app A) m) (hC : IsCoconnected t (η.app C) m)
    (hA' : IsCoconnected t (η.app (A⟦(1 : ℤ)⟧)) (m - 1)) (hC' : IsCoconnected t (η.app (C⟦(-1 : ℤ)⟧)) (m + 1)) :
    IsCoconnected t (η.app B) m := by
  have hnat {P Q : D} (φ : P ⟶ Q) : η.app P ≫ T.map φ = φ ≫ η.app Q := (η.naturality φ).symm
  have hT₁ := T.map_distinguished _ hT
  refine isCoconnected_of_lift (fun Z _ y ↦ ?_) fun Z _ b hb ↦ ?_
  · obtain ⟨z, hz⟩ := hC.exists_lift (y ≫ T.map g)
    have hzh : z ≫ h = 0 := by
      refine hA'.eq_zero_of_comp (Z := Z) (z ≫ h) ?_
      have h23 : g ≫ h = 0 := comp_distTriang_mor_zero₂₃ _ hT
      have h4 : (z ≫ h) ≫ η.app (A⟦(1 : ℤ)⟧) = (z ≫ η.app C) ≫ T.map h :=
        (Category.assoc _ _ _).trans ((congrArg (z ≫ ·) (hnat h).symm).trans (Category.assoc _ _ _).symm)
      rw [h4, ← hz, Category.assoc, ← T.map_comp, h23, T.map_zero, comp_zero]
    obtain ⟨b, hb'⟩ : ∃ b : Z ⟶ B, z = b ≫ g := Triangle.coyoneda_exact₃ _ hT z hzh
    have hbg : (b ≫ η.app B) ≫ T.map g = (b ≫ g) ≫ η.app C :=
      (Category.assoc _ _ _).trans ((congrArg (b ≫ ·) (hnat g)).trans (Category.assoc _ _ _).symm)
    have hzero : (y - b ≫ η.app B) ≫ T.map g = 0 := by
      rw [Preadditive.sub_comp, hz, hb', hbg, sub_self]
    obtain ⟨a', ha'⟩ := Triangle.coyoneda_exact₂ _ hT₁ (y - b ≫ η.app B) hzero
    have ha'' : y - b ≫ η.app B = a' ≫ T.map f := ha'
    obtain ⟨a, rfl⟩ := hA.exists_lift a'
    have haf : (a ≫ f) ≫ η.app B = (a ≫ η.app A) ≫ T.map f :=
      (Category.assoc _ _ _).trans ((congrArg (a ≫ ·) (hnat f).symm).trans (Category.assoc _ _ _).symm)
    let b' : Z ⟶ B := b + a ≫ f
    refine ⟨b', ?_⟩
    have h5 : b' ≫ η.app B = b ≫ η.app B + (a ≫ f) ≫ η.app B := Preadditive.add_comp _ _ _ _ _ _
    rw [h5, haf]
    exact ((congrArg (b ≫ η.app B + ·) ha''.symm).trans (add_sub_cancel _ _)).symm
  · have hbg : b ≫ g = 0 := by
      refine hC.eq_zero_of_comp (b ≫ g) ?_
      have h4 : (b ≫ g) ≫ η.app C = (b ≫ η.app B) ≫ T.map g :=
        (Category.assoc _ _ _).trans ((congrArg (b ≫ ·) (hnat g).symm).trans (Category.assoc _ _ _).symm)
      rw [h4, hb, zero_comp]
    obtain ⟨a, ha₀⟩ : ∃ a : Z ⟶ A, b = a ≫ f := Triangle.coyoneda_exact₂ _ hT b hbg
    have hT' := inv_rot_of_distTriang _ hT
    have hT₁' := T.map_distinguished _ hT'
    have h1 : (a ≫ η.app A) ≫ T.map f = 0 := by
      have haf : (a ≫ η.app A) ≫ T.map f = (a ≫ f) ≫ η.app B :=
        (Category.assoc _ _ _).trans ((congrArg (a ≫ ·) (hnat f)).trans (Category.assoc _ _ _).symm)
      rw [haf, ← ha₀, hb]
    let v : C⟦(-1 : ℤ)⟧ ⟶ A := (Triangle.mk f g h).invRotate.mor₁
    obtain ⟨c', hc''⟩ : ∃ c' : Z ⟶ T.obj (C⟦(-1 : ℤ)⟧), a ≫ η.app A = c' ≫ T.map v :=
      Triangle.coyoneda_exact₂ _ hT₁' (a ≫ η.app A) h1
    have hZ : t.IsLE Z (m + 1 - 1) := by rwa [add_sub_cancel_right]
    obtain ⟨c, rfl⟩ := hC'.exists_lift (Z := Z) c'
    let c₀ : Z ⟶ C⟦(-1 : ℤ)⟧ := c
    let a₀ : Z ⟶ A := a - c₀ ≫ v
    have hav : a₀ = 0 := by
      refine hA.eq_zero_of_comp a₀ ?_
      have h5 : a₀ ≫ η.app A = a ≫ η.app A - (c₀ ≫ v) ≫ η.app A := Preadditive.sub_comp _ _ _
      have h6 : (c₀ ≫ v) ≫ η.app A = (c₀ ≫ η.app (C⟦(-1 : ℤ)⟧)) ≫ T.map v :=
        (Category.assoc _ _ _).trans ((congrArg (c₀ ≫ ·) (hnat v).symm).trans (Category.assoc _ _ _).symm)
      rw [h5, h6, hc'']
      exact sub_self _
    have hvf : v ≫ f = 0 := comp_distTriang_mor_zero₁₂ _ hT'
    have ha₁ : a = c₀ ≫ v := sub_eq_zero.1 hav
    rw [ha₀, ha₁, Category.assoc, hvf, comp_zero]

end Abstract

section Depth

open Stacks.EtaleCohomology

-- As in `SGA.Foundations.Etale.Functoriality`.
set_option backward.isDefEq.respectTransparency false

attribute [local instance] HasDerivedCategory.standard

variable {X : Scheme.{u}} {U : X.Opens}

/-- The depth of an extension: if `A → B → C` is a distinguished triangle and `A` and `C` have étale `Y`-depth `≥ n`, so
has `B`. -/
theorem HasEtaleDepthComplex.of_distTriang {A B C : EtaleDerived X} {f : A ⟶ B} {g : B ⟶ C} {h : C ⟶ A⟦(1 : ℤ)⟧}
    (hT : Triangle.mk f g h ∈ distTriang (EtaleDerived X)) {n : ℤ} (hA : HasEtaleDepthComplex U A n)
    (hC : HasEtaleDepthComplex U C n) : HasEtaleDepthComplex U B n := by
  refine isCoconnected_app_of_distTriang (openDerived U) (etaleAbelianDerivedAdjunction.{u, 0} U.ι).unit hT hA hC ?_ ?_
  · have h1 := hA.shift 1
    exact h1
  · have h1 := hC.shift (-1)
    rw [show n - 1 + 1 = n - -1 - 1 by lia]
    exact h1

/-- A constant sheaf that is an extension of two others. -/
theorem hasEtaleDepthComplex_constComplex_of_shortExact {T : ShortComplex AddCommGrpCat.{u + 1}} (hT : T.ShortExact)
    {n : ℤ} (h₁ : HasEtaleDepthComplex U (constComplex X T.X₁) n) (h₃ : HasEtaleDepthComplex U (constComplex X T.X₃) n) :
    HasEtaleDepthComplex U (constComplex X T.X₂) n := by
  let Φ : AddCommGrpCat.{u + 1} ⥤ Sheaf X.smallEtaleTopology AddCommGrpCat.{u + 1} :=
    constantSheaf X.smallEtaleTopology AddCommGrpCat.{u + 1}
  have h1 : PreservesFiniteLimits Φ :=
    inferInstanceAs (PreservesFiniteLimits (Functor.const _ ⋙ presheafToSheaf X.smallEtaleTopology AddCommGrpCat.{u + 1}))
  have h2 : PreservesFiniteColimits Φ :=
    inferInstanceAs (PreservesFiniteColimits (Functor.const _ ⋙ presheafToSheaf X.smallEtaleTopology AddCommGrpCat.{u + 1}))
  have hS : (T.map Φ).ShortExact := hT.map_of_exact Φ
  exact HasEtaleDepthComplex.of_distTriang hS.singleTriangle_distinguished h₁ h₃

/-- **XIV.1.6 c)**, for constant sheaves with finite values: suppose that `X` has étale `Y`-depth `≥ n` for `L`, and let `A`
be a finite commutative group. If all prime numbers that divide the order of `A` are in `L`, the constant sheaf `A` has
étale `Y`-depth `≥ n`.

Compared with SGA: SGA takes a locally constant sheaf of `L`-torsion, and supposes that `U` is retrocompact (which is not
needed here). -/
theorem HasSchemeEtaleDepth.constComplex_of_finite {L : Set ℕ} {n : ℤ} (h : HasSchemeEtaleDepth U L n)
    (A : Type (u + 1)) [AddCommGroup A] [Finite A] (hA : ∀ ℓ : ℕ, ℓ.Prime → ℓ ∣ Nat.card A → ℓ ∈ L) :
    HasEtaleDepthComplex U (constComplex X (AddCommGrpCat.of A)) n := by
  induction hk : Nat.card A using Nat.strong_induction_on generalizing A with
  | _ k ih =>
    by_cases hone : Nat.card A = 1
    · have hsub : Subsingleton A := (Nat.card_eq_one_iff_unique.1 hone).1
      have hz : IsZero (AddCommGrpCat.of A) := AddCommGrpCat.isZero_of_subsingleton _
      have hz' : IsZero (constComplex X (AddCommGrpCat.of A)) :=
        Functor.map_isZero _ (Functor.map_isZero _ hz)
      have : IsIso (openUnit U (constComplex X (AddCommGrpCat.of A))) :=
        ⟨0, hz'.eq_of_src _ _, ((openDerived U).map_isZero hz').eq_of_src _ _⟩
      exact isCoconnected_of_isIso _ _
    · obtain ⟨ℓ, hℓ, hdvd⟩ := Nat.exists_prime_and_dvd hone
      have hfact : Fact ℓ.Prime := ⟨hℓ⟩
      obtain ⟨a, ha⟩ := exists_prime_addOrderOf_dvd_card' ℓ hdvd
      let B : AddSubgroup A := AddSubgroup.zmultiples a
      have hB : Nat.card B = ℓ := by rw [Nat.card_zmultiples, ha]
      have hcard : Nat.card A = Nat.card (A ⧸ B) * Nat.card B := AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup B
      have hAB : Nat.card (A ⧸ B) ∣ Nat.card A := ⟨_, hcard⟩
      have hlt : Nat.card (A ⧸ B) < k := by
        rw [← hk, hcard, hB]
        exact lt_mul_of_one_lt_right Nat.card_pos hℓ.one_lt
      -- the subgroup is `ℤ/ℓ`
      have e : AddCommGrpCat.of (ULift.{u + 1} (ZMod ℓ)) ≅ AddCommGrpCat.of B :=
        (AddEquiv.ulift.trans ((ZMod.ringEquivCongr hB.symm).toAddEquiv.trans
          (zmodAddCyclicAddEquiv (G := B) inferInstance))).toAddCommGrpIso
      have hBd : HasEtaleDepthComplex U (constComplex X (AddCommGrpCat.of B)) n :=
        (h ℓ (hA ℓ hℓ hdvd) hℓ).of_iso ((DerivedCategory.singleFunctor _ 0).mapIso
          ((constantSheaf X.smallEtaleTopology AddCommGrpCat.{u + 1}).mapIso e))
      have hQd : HasEtaleDepthComplex U (constComplex X (AddCommGrpCat.of (A ⧸ B))) n :=
        ih _ hlt (A ⧸ B) (fun ℓ' hℓ' hd ↦ hA ℓ' hℓ' (hd.trans hAB)) rfl
      let T : ShortComplex AddCommGrpCat.{u + 1} := ShortComplex.mk (AddCommGrpCat.ofHom B.subtype)
        (AddCommGrpCat.ofHom (QuotientAddGroup.mk' B)) (by
          ext b
          exact (QuotientAddGroup.eq_zero_iff (b : A)).2 b.2)
      have hT : T.ShortExact := by
        refine ShortComplex.ShortExact.mk' ?_ ((AddCommGrpCat.mono_iff_injective _).2 B.subtype_injective)
          ((AddCommGrpCat.epi_iff_surjective _).2 (QuotientAddGroup.mk'_surjective B))
        rw [ShortComplex.ab_exact_iff]
        intro x hx
        exact ⟨⟨x, (QuotientAddGroup.eq_zero_iff x).1 hx⟩, rfl⟩
      exact hasEtaleDepthComplex_constComplex_of_shortExact hT hBd hQd

end Depth

end SGA.SGA2.ExposeXIV
