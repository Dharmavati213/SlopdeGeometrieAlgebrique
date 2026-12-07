/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeXIII.StratumGroupChart
import SGA.SGA1.ExposeXIII.TameKummerSections
import SGA.SGA1.ExposeXIII.TameTorsorsNbhdFromBase

/-!
# SGA 1, Exposé XIII, 2.4 2): the level of a tame covering

Let `ξ` be a geometric point of a divisor with normal crossings, `Ū` the complement of the divisor in the strict localization, and `G ⟶ Ū` a tame
finite étale covering.

* `HasFibresLE A N`: the fibres of the sheaf `A` have at most `N` elements.
* `hasSections_kummer_of_hasFibresLE`: if the fibres of `G` have at most `N` elements, then `G` becomes trivial over the Kummer covering of level `e`,
  for each `e` which is divisible by all the numbers `d ≤ N` that are invertible at `ξ`. So `e` does not depend on `G`.

The group of automorphisms `T_i ↦ ζ_i T_i` of a Kummer covering of level `m` is commutative. It acts on the sections of `G`. An orbit has `d ≤ N` elements,
so the `d`-th powers fix each section. The automorphisms that are trivial at level `e` are `e`-th powers.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry Opposite IsLocalRing TopologicalSpace
open AlgebraicGeometry.Scheme (SectionMap section_eq_of_local existsUnique_section_of_cover etalePullback etaleYoneda RestrictsBijectively)

-- See the comment in `SGA.Foundations.Etale.Functoriality`.
set_option backward.isDefEq.respectTransparency false

namespace SGA.SGA1.ExposeXIII

open SGA.SGA1.ExposeV

section Fibres

/-- The fibres of a sheaf of sets have at most `N` elements. -/
def HasFibresLE {Z : Scheme.{u}} (A : Sheaf Z.smallEtaleTopology (Type u)) (N : ℕ) : Prop :=
  ∀ (Ω : Type u) [Field Ω] [IsAlgClosed Ω] (b : Spec (.of Ω) ⟶ Z),
    Finite (((etalePullback b).obj A).obj.obj (op (Scheme.Etale.top (Spec (.of Ω))))) ∧
      Nat.card (((etalePullback b).obj A).obj.obj (op (Scheme.Etale.top (Spec (.of Ω))))) ≤ N

lemma HasFibresLE.of_iso {Z : Scheme.{u}} {A B : Sheaf Z.smallEtaleTopology (Type u)} {N : ℕ} (h : HasFibresLE A N) (i : A ≅ B) : HasFibresLE B N := by
  intro Ω _ _ b
  obtain ⟨h₁, h₂⟩ := h Ω b
  let j := (etalePullback b).mapIso i
  have hb := RestrictsBijectively.bijective_hom_app j (op (Scheme.Etale.top (Spec (.of Ω))))
  let e := Equiv.ofBijective _ hb
  exact ⟨Finite.of_equiv _ e, (Nat.card_congr e).symm.le.trans h₂⟩

lemma HasFibresLE.etalePullback {Z Z' : Scheme.{u}} {A : Sheaf Z.smallEtaleTopology (Type u)} {N : ℕ} (h : HasFibresLE A N) (f : Z' ⟶ Z) :
    HasFibresLE ((etalePullback f).obj A) N := by
  intro Ω _ _ b
  obtain ⟨h₁, h₂⟩ := h Ω (b ≫ f)
  let j := (Scheme.etalePullbackComp b f).app A
  have hb := RestrictsBijectively.bijective_hom_app j (op (Scheme.Etale.top (Spec (.of Ω))))
  let e := Equiv.ofBijective _ hb
  exact ⟨Finite.of_equiv _ e.symm, (Nat.card_congr e).le.trans h₂⟩

end Fibres

section Arithmetic

/-- A number whose prime factors divide `m` divides a power of `m`. -/
lemma exists_dvd_pow_of_forall_prime {d m : ℕ} (hd : d ≠ 0) (h : ∀ q : ℕ, q.Prime → q ∣ d → q ∣ m) : d ∣ m ^ d := by
  refine (Nat.dvd_iff_prime_pow_dvd_dvd _ _).2 fun q k hq hk ↦ ?_
  rcases Nat.eq_zero_or_pos k with rfl | hk0
  · simp
  · have h₁ : q ∣ m := h q hq ((dvd_pow_self q hk0.ne').trans hk)
    have h₂ : k ≤ d := (Nat.lt_pow_self hq.one_lt).le.trans (Nat.le_of_dvd (Nat.pos_of_ne_zero hd) hk)
    exact (pow_dvd_pow_of_dvd h₁ k).trans (pow_dvd_pow m h₂)

end Arithmetic

section Level

variable {X S : Scheme.{u}} {p : X ⟶ S} {Ω : Type u} [Field Ω] [IsSepClosed Ω] (ξ : Spec (.of Ω) ⟶ X) {ι : Type} {f : ι → Γ(X, ⊤)}

omit [IsSepClosed Ω] in
lemma kummerOpenHom_comp {n m k : {i | ξ.imagePoint ∈ X.zeroLocus {f i}} → ℕ} (φ : relativeAbhyankarRing ξ f _ n →ₐ[ξ.strictLocalization] relativeAbhyankarRing ξ f _ m)
    (ψ : relativeAbhyankarRing ξ f _ k →ₐ[ξ.strictLocalization] relativeAbhyankarRing ξ f _ n) :
    kummerOpenHom ξ φ ≫ kummerOpenHom ξ ψ = kummerOpenHom ξ (φ.comp ψ) := by
  refine (isPullback_morphismRestrict (kummerMap ξ k) (complementOpens ξ f)).hom_ext ?_ ?_
  · rw [Category.assoc, kummerOpenHom_kummerRestrict, kummerOpenHom_kummerRestrict, kummerOpenHom_kummerRestrict]
  · rw [Category.assoc, kummerOpenHom_ι, kummerOpenHom_ι, kummerOpenHom_ι_assoc, ← Spec.map_comp]
    rfl

omit [IsSepClosed Ω] in
lemma kummerOpenHom_id (n : {i | ξ.imagePoint ∈ X.zeroLocus {f i}} → ℕ) : kummerOpenHom ξ (AlgHom.id ξ.strictLocalization (relativeAbhyankarRing ξ f _ n)) = 𝟙 _ := by
  refine (isPullback_morphismRestrict (kummerMap ξ n) (complementOpens ξ f)).hom_ext ?_ ?_
  · rw [kummerOpenHom_kummerRestrict, Category.id_comp]
  · rw [kummerOpenHom_ι, Category.id_comp]
    refine Eq.trans (congrArg (_ ≫ ·) (Spec.map_id _)) (Category.comp_id _)

omit [IsSepClosed Ω] in
lemma kummerOpenHom_scale_mul {n : {i | ξ.imagePoint ∈ X.zeroLocus {f i}} → ℕ} (ζ η : ∀ i, rootsOfUnity (n i) ξ.strictLocalization) :
    kummerOpenHom ξ (kummerScale (f := f) ξ (ζ * η)) = kummerOpenHom ξ (kummerScale ξ ζ) ≫ kummerOpenHom ξ (kummerScale ξ η) := by
  rw [kummerOpenHom_comp]
  exact congrArg (kummerOpenHom ξ) (map_mul (KummerAlgebra.scaleHom n _) ζ η)

omit [IsSepClosed Ω] in
lemma kummerOpenHom_scale_one {n : {i | ξ.imagePoint ∈ X.zeroLocus {f i}} → ℕ} :
    kummerOpenHom ξ (kummerScale (f := f) (n := n) ξ 1) = 𝟙 _ := by
  rw [← kummerOpenHom_id]
  exact congrArg (kummerOpenHom ξ) (map_one (KummerAlgebra.scaleHom n _))

/-- A root of unity `ζ` of order dividing `M` with `ζ ^ (M / e) = 1` is an `e`-th power of such a root of unity. -/
lemma exists_rootsOfUnity_pow_eq {M e : ℕ} (hM : IsUnit (M : ξ.strictLocalization)) (heM : e ∣ M) (ζ : rootsOfUnity M ξ.strictLocalization)
    (hζ : ζ ^ (M / e) = 1) : ∃ ω : rootsOfUnity M ξ.strictLocalization, ω ^ e = ζ := by
  have hM0 : M ≠ 0 := IsStrictlyHenselian.natCast_ne_zero hM
  have hN : NeZero M := ⟨hM0⟩
  let θ := ξ.strictLocalizationToField.hom
  have hb := IsStrictlyHenselian.bijective_restrictRootsOfUnity hM θ
  have hMΩ : (M : Ω) ≠ 0 := by
    have h₁ := hM.map θ
    rw [map_natCast] at h₁
    exact h₁.ne_zero
  have heΩ : NeZero (e : Ω) := ⟨fun h ↦ hMΩ (by
    obtain ⟨k, rfl⟩ := heM
    rw [Nat.cast_mul, h, zero_mul])⟩
  let x : rootsOfUnity M Ω := restrictRootsOfUnity θ M ζ
  obtain ⟨z, hz⟩ := IsSepClosed.exists_pow_nat_eq ((x : Ωˣ) : Ω) e
  have hx : ((x : Ωˣ) : Ω) ^ (M / e) = 1 := by
    have h₁ : x ^ (M / e) = 1 := by rw [← map_pow, hζ, map_one]
    have h₂ := congrArg (fun y : rootsOfUnity M Ω ↦ ((y : Ωˣ) : Ω)) h₁
    simpa using h₂
  have hzM : z ^ M = 1 := by
    conv_lhs => rw [← Nat.mul_div_cancel' heM, pow_mul, hz, hx]
  obtain ⟨ω, hω⟩ := hb.2 (rootsOfUnity.mkOfPowEq z hzM)
  refine ⟨ω, hb.1 (Subtype.ext (Units.ext ?_))⟩
  rw [map_pow, hω]
  change ((rootsOfUnity.mkOfPowEq z hzM ^ e : rootsOfUnity M Ω) : Ωˣ).val = ((x : Ωˣ) : Ω)
  rw [← hz]
  simp

variable [Finite ι] (hf : IsStrictNormalCrossings p f) (hξ : ξ.imagePoint ∈ ⋃ i, X.zeroLocus {f i}) {M e : ℕ}
  (hM : IsUnit (M : ξ.strictLocalization)) (heM : e ∣ M) {G : (complementOpens ξ f : Scheme.{u}).Etale} [IsFinite G.hom]

include hf hξ in
/-- The automorphisms `T_i ↦ ω_i ^ e T_i` fix the sections of a covering whose fibres have at most `N` elements, over the Kummer covering of level `M`. -/
lemma kummerScale_pow_comp {N : ℕ} (hN : HasFibresLE ((etaleYoneda _).obj G) N)
    (he : ∀ d : ℕ, d ≠ 0 → d ≤ N → IsUnit (d : ξ.strictLocalization) → d ∣ e) (σ : kummerEtale ξ f (fun _ ↦ M) (fun _ ↦ hM) ⟶ G)
    (ω : {i | ξ.imagePoint ∈ X.zeroLocus {f i}} → rootsOfUnity M ξ.strictLocalization) : kummerOpenHom ξ (kummerScale ξ (n := fun _ ↦ M) (ω ^ e)) ≫ σ.left = σ.left := by
  have hG : Etale G.hom := G.prop
  have hM0 : M ≠ 0 := IsStrictlyHenselian.natCast_ne_zero hM
  let K := kummerEtale ξ f (fun _ ↦ M) (fun _ ↦ hM)
  have hKc : ConnectedSpace K.left := connectedSpace_kummer_complement ξ _ hf hξ (fun _ ↦ Nat.pos_of_ne_zero hM0) fun _ ↦ hM
  let R₁ := {i | ξ.imagePoint ∈ X.zeroLocus {f i}} → rootsOfUnity M ξ.strictLocalization
  let s (ζ : R₁) : K ⟶ K := kummerEtaleScale ξ (fun _ ↦ hM) ζ
  have hs1 : s 1 = 𝟙 K := MorphismProperty.Over.Hom.ext (kummerOpenHom_scale_one ξ)
  have hsm (ζ η : R₁) : s (ζ * η) = s ζ ≫ s η := MorphismProperty.Over.Hom.ext (kummerOpenHom_scale_mul ξ ζ η)
  let H : Subgroup R₁ :=
    { carrier := {ζ | s ζ ≫ σ = σ}
      one_mem' := by
        change s 1 ≫ σ = σ
        rw [hs1, Category.id_comp]
      mul_mem' := fun {ζ η} (hζ : s ζ ≫ σ = σ) (hη : s η ≫ σ = σ) ↦ by
        change s (ζ * η) ≫ σ = σ
        rw [hsm, Category.assoc, hη, hζ]
      inv_mem' := fun {ζ} (hζ : s ζ ≫ σ = σ) ↦ by
        change s ζ⁻¹ ≫ σ = σ
        conv_lhs => rw [← hζ]
        rw [← Category.assoc, ← hsm, inv_mul_cancel, hs1, Category.id_comp] }
  -- the orbit of the section
  let A := (etaleYoneda _).obj G
  let κ := geometricPointAt K.left hKc.toNonempty.some
  let m := κ ≫ K.hom
  let Θ := sheafUnitMap m A
  have HΘ : Θ.IsInverseImage := isInverseImage_sheafUnitMap m A
  have hm : κ ≫ K.hom = (Scheme.Etale.top (Spec (.of _))).hom ≫ m := (Category.id_comp m).symm
  let φ (ζ : R₁) := Θ.app (W := K) (V := Scheme.Etale.top (Spec (.of _))) κ hm (s ζ ≫ σ)
  have hφ {ζ η : R₁} (h : φ ζ = φ η) : s ζ ≫ σ = s η ≫ σ := by
    obtain ⟨W, b, w, -, hb⟩ := HΘ.eq_local K (s ζ ≫ σ) (s η ≫ σ) (Scheme.Etale.top (Spec (.of _))) κ hm h (closedPoint _)
    have hb' : b ≫ s ζ ≫ σ = b ≫ s η ≫ σ := hb
    have hne : Nonempty W.left := ⟨w⟩
    refine MorphismProperty.Over.Hom.ext (eq_of_etale_of_point_eq G.hom ?_ b.left ?_)
    · exact (MorphismProperty.Over.w (s ζ ≫ σ)).trans (MorphismProperty.Over.w (s η ≫ σ)).symm
    · exact congrArg (fun q : W ⟶ G ↦ q.left) hb'
  obtain ⟨hfin, hcard⟩ := hN _ m
  have hinj : Function.Injective fun q : R₁ ⧸ H ↦ φ q.out := fun q q' h ↦ by
    have h₁ := hφ h
    rw [← QuotientGroup.out_eq' q, ← QuotientGroup.out_eq' q', QuotientGroup.eq]
    change s (q.out⁻¹ * q'.out) ≫ σ = σ
    rw [hsm, Category.assoc, ← h₁, ← Category.assoc, ← hsm, inv_mul_cancel, hs1, Category.id_comp]
  have hfq : Finite (R₁ ⧸ H) := Finite.of_injective _ hinj
  have hd0 : H.index ≠ 0 := by
    change Nat.card (R₁ ⧸ H) ≠ 0
    exact Nat.card_pos.ne'
  have hdN : H.index ≤ N := (Nat.card_le_card_of_injective _ hinj).trans hcard
  have hζM (ζ : R₁) : ζ ^ M = 1 := funext fun i ↦ Subtype.ext ((mem_rootsOfUnity _ _).1 (ζ i).2)
  have hdu : IsUnit (H.index : ξ.strictLocalization) := by
    have h₁ : H.index ∣ M ^ H.index := exists_dvd_pow_of_forall_prime hd0 fun q hq hqd ↦ by
      have : Fact q.Prime := ⟨hq⟩
      obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' (G := R₁ ⧸ H) q hqd
      rw [← hx]
      refine orderOf_dvd_of_pow_eq_one ?_
      rw [← QuotientGroup.out_eq' x, ← QuotientGroup.mk_pow, hζM, QuotientGroup.mk_one]
    obtain ⟨k, hk⟩ := h₁
    have h₂ : IsUnit ((M ^ H.index : ℕ) : ξ.strictLocalization) := by
      rw [Nat.cast_pow]
      exact hM.pow _
    rw [hk, Nat.cast_mul] at h₂
    exact isUnit_of_mul_isUnit_left h₂
  obtain ⟨k, hk⟩ := he H.index hd0 hdN hdu
  have hmem : ω ^ e ∈ H := by
    rw [hk, pow_mul]
    exact H.pow_mem (H.pow_index_mem ω) k
  exact congrArg (fun q : K ⟶ G ↦ q.left) hmem

include hf hξ hM in
omit [IsFinite G.hom] in
/-- The map between Kummer coverings is surjective. -/
lemma surjective_kummerPow (hen : IsUnit (e : ξ.strictLocalization)) :
    Function.Surjective (kummerOpenHom ξ (kummerPow ξ (f := f) (n := fun _ ↦ e) (m := fun _ ↦ M) fun _ ↦ heM)) := by
  have hM0 : M ≠ 0 := IsStrictlyHenselian.natCast_ne_zero hM
  have he0 : e ≠ 0 := IsStrictlyHenselian.natCast_ne_zero hen
  let K := kummerEtale ξ f (fun _ ↦ M) (fun _ ↦ hM)
  let K' := kummerEtale ξ f (fun _ ↦ e) (fun _ ↦ hen)
  let g : K ⟶ K' := MorphismProperty.Over.homMk (kummerOpenHom ξ (kummerPow ξ fun _ ↦ heM)) (kummerOpenHom_kummerRestrict ξ _)
  have hKfin : IsFinite K.hom := by
    have : Algebra.IsIntegral ξ.strictLocalization (relativeAbhyankarRing ξ f {i | ξ.imagePoint ∈ X.zeroLocus {f i}} fun _ ↦ M) :=
      KummerAlgebra.isIntegral _ fun _ ↦ Nat.pos_of_ne_zero hM0
    have : Module.Finite ξ.strictLocalization (relativeAbhyankarRing ξ f {i | ξ.imagePoint ∈ X.zeroLocus {f i}} fun _ ↦ M) :=
      Algebra.IsIntegral.finite
    have h₁ : IsFinite (kummerMap ξ (f := f) (fun _ ↦ M)) := (IsFinite.SpecMap_iff _).mpr (RingHom.finite_algebraMap.mpr this)
    exact MorphismProperty.of_isPullback (P := @IsFinite) (isPullback_morphismRestrict (kummerMap ξ (f := f) (fun _ ↦ M)) (complementOpens ξ f)).flip h₁
  have hK'sep : IsSeparated K'.hom := by
    change IsSeparated (kummerMap ξ (f := f) (fun _ ↦ e) ∣_ complementOpens ξ f)
    infer_instance
  have hK'c : ConnectedSpace K'.left := connectedSpace_kummer_complement ξ _ hf hξ (fun _ ↦ Nat.pos_of_ne_zero he0) fun _ ↦ hen
  have hKc : ConnectedSpace K.left := connectedSpace_kummer_complement ξ _ hf hξ (fun _ ↦ Nat.pos_of_ne_zero hM0) fun _ ↦ hM
  have hge : Etale g.left := etale_left g
  have hgfin : IsFinite g.left := by
    have h₁ : IsFinite (g.left ≫ K'.hom) := by rw [MorphismProperty.Over.w g]; exact hKfin
    exact IsFinite.of_comp g.left K'.hom
  have hPre : PreconnectedSpace K'.left := hK'c.toPreconnectedSpace
  exact Set.range_eq_univ.1 (IsClopen.eq_univ (α := K'.left) ⟨g.left.isClosedMap.isClosed_range, g.left.isOpenMap.isOpen_range⟩ ⟨_, hKc.toNonempty.some, rfl⟩)

include heM hf hξ in
/-- A section over the Kummer covering of level `M` comes from a section over the Kummer covering of level `e`. -/
lemma exists_section_kummer_level {N : ℕ} (hN : HasFibresLE ((etaleYoneda _).obj G) N)
    (he : ∀ d : ℕ, d ≠ 0 → d ≤ N → IsUnit (d : ξ.strictLocalization) → d ∣ e) (hen : IsUnit (e : ξ.strictLocalization))
    (σ : kummerEtale ξ f (fun _ ↦ M) (fun _ ↦ hM) ⟶ G) : ∃ τ : kummerEtale ξ f (fun _ ↦ e) (fun _ ↦ hen) ⟶ G,
      kummerOpenHom ξ (kummerPow ξ (n := fun _ ↦ e) (m := fun _ ↦ M) fun _ ↦ heM) ≫ τ.left = σ.left := by
  have hM0 : M ≠ 0 := IsStrictlyHenselian.natCast_ne_zero hM
  have he0 : e ≠ 0 := IsStrictlyHenselian.natCast_ne_zero hen
  let K := kummerEtale ξ f (fun _ ↦ M) (fun _ ↦ hM)
  let K' := kummerEtale ξ f (fun _ ↦ e) (fun _ ↦ hen)
  let g : K ⟶ K' := MorphismProperty.Over.homMk (kummerOpenHom ξ (kummerPow ξ fun _ ↦ heM)) (kummerOpenHom_kummerRestrict ξ _)
  have hgs : Set.range g.left = Set.univ := (surjective_kummerPow ξ hf hξ hM heM hen).range_eq
  obtain ⟨τ, hτ, -⟩ := existsUnique_section_of_cover ((etaleYoneda _).obj G) K' (fun _ : PUnit.{1} ↦ K) (fun _ ↦ g)
    (fun y ↦ ⟨⟨⟩, by
      have h₁ : y ∈ Set.range g.left := hgs ▸ Set.mem_univ y
      exact h₁⟩) (fun _ ↦ σ) (by
      rintro ⟨⟩ ⟨⟩ Z a b hab
      refine section_eq_of_local ((etaleYoneda _).obj G) fun z ↦ ?_
      let ζ₀ := geometricPointAt Z.left z
      have hz : ζ₀ (closedPoint _) = z := (ζ₀.apply_eq_imagePoint _).trans (imagePoint_geometricPointAt z)
      let c : Spec (.of _) ⟶ kummerOpen ξ (f := f) (fun _ ↦ M) := ζ₀ ≫ a.left
      let d : Spec (.of _) ⟶ kummerOpen ξ (f := f) (fun _ ↦ M) := ζ₀ ≫ b.left
      have hcd : c ≫ kummerRestrict ξ _ = d ≫ kummerRestrict ξ _ := by
        have h₁ : a.left ≫ kummerRestrict ξ _ = Z.hom := MorphismProperty.Over.w a
        have h₂ : b.left ≫ kummerRestrict ξ _ = Z.hom := MorphismProperty.Over.w b
        change (ζ₀ ≫ a.left) ≫ _ = (ζ₀ ≫ b.left) ≫ _
        rw [Category.assoc, Category.assoc, h₁, h₂]
      obtain ⟨ζ, hζ, hζc⟩ := exists_kummerCoord_eq ξ (n := fun _ ↦ M) (fun _ ↦ hM) (b := c) (b' := d) rfl hcd.symm
      have hgcd : c ≫ g.left = d ≫ g.left := by
        have h₁ : a.left ≫ g.left = b.left ≫ g.left := congrArg (fun q : Z ⟶ K' ↦ q.left) hab
        change (ζ₀ ≫ a.left) ≫ _ = (ζ₀ ≫ b.left) ≫ _
        rw [Category.assoc, Category.assoc, h₁]
      have hroot (i) : (ζ i) ^ (M / e) = 1 := by
        refine (IsStrictlyHenselian.bijective_restrictRootsOfUnity hM (complementPointHom ξ (c ≫ kummerRestrict ξ _))).1
          (Subtype.ext (Units.ext ?_))
        have h₁ := congrArg (fun q ↦ kummerCoord ξ q i) hgcd
        change kummerCoord ξ (c ≫ kummerOpenHom ξ (kummerPow ξ fun _ ↦ heM)) i = kummerCoord ξ (d ≫ kummerOpenHom ξ (kummerPow ξ fun _ ↦ heM)) i at h₁
        rw [kummerCoord_comp_kummerPow, kummerCoord_comp_kummerPow, hζc i, mul_pow] at h₁
        have h₂ : kummerCoord ξ c i ^ (M / e) ≠ 0 := pow_ne_zero _ (kummerCoord_ne_zero ξ (fun _ ↦ hM0) c i)
        have h₃ := mul_right_cancel₀ h₂ ((one_mul _).trans h₁)
        rw [map_pow, map_one]
        simpa using h₃.symm
      choose ω hω using fun i ↦ exists_rootsOfUnity_pow_eq ξ hM heM (ζ i) (hroot i)
      have hζω : ζ = ω ^ e := funext fun i ↦ (hω i).symm
      have hσ := kummerScale_pow_comp ξ hf hξ hM hN he σ ω
      rw [← hζω] at hσ
      let s : K ⟶ K := kummerEtaleScale ξ (fun _ ↦ hM) ζ
      have hsσ : s ≫ σ = σ := MorphismProperty.Over.Hom.ext hσ
      -- the maps `b` and `a ≫ s` agree near the point
      let l : Z ⟶ Scheme.Etale.fibreProd K K := Scheme.Etale.prodLift (a ≫ s) b
      let Δ : K ⟶ Scheme.Etale.fibreProd K K := Scheme.Etale.prodLift (𝟙 K) (𝟙 K)
      have hl : ζ₀ ≫ l.left = d ≫ Δ.left := by
        refine pullback.hom_ext ?_ ?_
        · have h₁ : l.left ≫ pullback.fst K.hom K.hom = a.left ≫ s.left :=
            congrArg (fun r : Z ⟶ K ↦ r.left) (Scheme.Etale.prodLift_fst (a ≫ s) b)
          have h₂ : Δ.left ≫ pullback.fst K.hom K.hom = 𝟙 _ := congrArg (fun r : K ⟶ K ↦ r.left) (Scheme.Etale.prodLift_fst (𝟙 K) (𝟙 K))
          rw [Category.assoc, Category.assoc, h₁, h₂]
          exact (Category.assoc ζ₀ a.left s.left).symm.trans (hζ.symm.trans (Category.comp_id d).symm)
        · have h₁ : l.left ≫ pullback.snd K.hom K.hom = b.left := congrArg (fun r : Z ⟶ K ↦ r.left) (Scheme.Etale.prodLift_snd (a ≫ s) b)
          have h₂ : Δ.left ≫ pullback.snd K.hom K.hom = 𝟙 _ := congrArg (fun r : K ⟶ K ↦ r.left) (Scheme.Etale.prodLift_snd (𝟙 K) (𝟙 K))
          rw [Category.assoc, Category.assoc, h₁, h₂]
          exact (Category.comp_id d).symm
      obtain ⟨x, hx, -⟩ := Scheme.Pullback.exists_preimage_pullback (f := l.left) (g := Δ.left) z (d (closedPoint _)) (by
        refine (congrArg l.left hz).symm.trans ((Scheme.Hom.comp_apply ζ₀ l.left _).symm.trans ?_)
        exact congr($hl (closedPoint _)).trans (Scheme.Hom.comp_apply d Δ.left _))
      let k : Scheme.Etale.fibreOver l Δ ⟶ Z := Scheme.Etale.fibreOverFst l Δ
      have hk : k ≫ a ≫ s = k ≫ b := by
        have h₁ := Scheme.Etale.fibreOver_condition l Δ
        have h₂ := congrArg (· ≫ Scheme.Etale.fibreFst K K) h₁
        have h₃ := congrArg (· ≫ Scheme.Etale.fibreSnd K K) h₁
        simp only [Category.assoc, l, Δ, Scheme.Etale.prodLift_fst, Scheme.Etale.prodLift_snd, Category.comp_id] at h₂ h₃
        exact h₂.trans h₃.symm
      refine ⟨_, k, x, hx, ?_⟩
      change k ≫ a ≫ σ = k ≫ b ≫ σ
      rw [← Category.assoc k b σ, ← hk, Category.assoc, Category.assoc, hsσ])
  exact ⟨τ, congrArg (fun q : K ⟶ G ↦ q.left) (hτ ⟨⟩)⟩

include hf hξ in
/-- **The level of a tame covering**: let `G ⟶ Ū` be a finite étale covering, tame relative to `S`, whose fibres have at most `N` elements. Let `e` be
invertible at `ξ`, and divisible by each `d ≤ N` which is invertible at `ξ`. Then `G` has a section through each point over the Kummer covering of level
`e`. -/
theorem hasSections_kummer_of_hasFibresLE (hG : IsTamelyRamifiedSheaf (ξ.fromSpecStrictLocalization ≫ p)
      (ξ.fromSpecStrictLocalization ⁻¹' ⋃ i, X.zeroLocus {f i}) (complementOpens ξ f) ((etaleYoneda _).obj G))
    {N : ℕ} (hN : HasFibresLE ((etaleYoneda _).obj G) N)
    (he : ∀ d : ℕ, d ≠ 0 → d ≤ N → IsUnit (d : ξ.strictLocalization) → d ∣ e) (hen : IsUnit (e : ξ.strictLocalization)) :
    HasSections (pullback.snd G.hom (kummerRestrict ξ (f := f) fun _ ↦ e)) := by
  classical
  have hGe : Etale G.hom := G.prop
  let E : FEt (complementOpens ξ f : Scheme.{u}) := MorphismProperty.Over.mk ⊤ G.hom ⟨‹_›, hGe⟩
  obtain ⟨n, hn0, hn, hsec⟩ := (isTamelyRamifiedCovering_iff_exists_kummer ξ hf hξ E).1 hG
  let _ : Fintype {i | ξ.imagePoint ∈ X.zeroLocus {f i}} := Fintype.ofFinite _
  let M : ℕ := e * ∏ i, n i
  have heM : e ∣ M := dvd_mul_right _ _
  have hM : IsUnit (M : ξ.strictLocalization) := by
    rw [Nat.cast_mul, Nat.cast_prod]
    exact hen.mul (IsUnit.prod_univ_iff.2 hn)
  have hM0 : M ≠ 0 := IsStrictlyHenselian.natCast_ne_zero hM
  have hnM (i) : n i ∣ M := (Finset.dvd_prod_of_mem n (Finset.mem_univ i)).trans (dvd_mul_left _ _)
  have hsec' : HasSections (pullback.snd G.hom (kummerRestrict ξ (f := f) fun _ ↦ M)) :=
    hsec.pullback_snd_of_comp (kummerOpenHom ξ (kummerPow ξ (n := n) (m := fun _ ↦ M) hnM)) (kummerOpenHom_kummerRestrict ξ _)
  let g := kummerOpenHom ξ (kummerPow ξ (n := fun _ ↦ e) (m := fun _ ↦ M) (f := f) fun _ ↦ heM)
  have hg : g ≫ kummerRestrict ξ _ = kummerRestrict ξ _ := kummerOpenHom_kummerRestrict ξ _
  have hgs : Surjective g := ⟨surjective_kummerPow ξ hf hξ hM heM hen⟩
  intro v
  let μ : pullback G.hom (kummerRestrict ξ (f := f) fun _ ↦ M) ⟶ pullback G.hom (kummerRestrict ξ (f := f) fun _ ↦ e) :=
    pullback.lift (pullback.fst _ _) (pullback.snd _ _ ≫ g) (by rw [Category.assoc, hg, pullback.condition])
  have hμ₁ : μ ≫ pullback.fst _ _ = pullback.fst _ _ := pullback.lift_fst _ _ _
  have hμ₂ : μ ≫ pullback.snd _ _ = pullback.snd _ _ ≫ g := pullback.lift_snd _ _ _
  have hμ : IsPullback μ (pullback.snd G.hom (kummerRestrict ξ (f := f) fun _ ↦ M)) (pullback.snd G.hom (kummerRestrict ξ (f := f) fun _ ↦ e)) g := by
    refine IsPullback.of_right (h₁₂ := pullback.fst _ _) (h₂₂ := kummerRestrict ξ (f := f) fun _ ↦ e) (v₁₃ := G.hom) ?_ hμ₂
      (IsPullback.of_hasPullback _ _)
    rw [hμ₁, hg]
    exact IsPullback.of_hasPullback _ _
  obtain ⟨w, hw⟩ : ∃ w, μ w = v := (MorphismProperty.of_isPullback (P := @Surjective) hμ.flip hgs).surj v
  obtain ⟨t, ht, k, hk⟩ := hsec' w
  let σ : kummerEtale ξ f (fun _ ↦ M) (fun _ ↦ hM) ⟶ G := MorphismProperty.Over.homMk (t ≫ pullback.fst _ _) (by
    refine (Category.assoc _ _ _).trans ?_
    rw [pullback.condition, reassoc_of% ht]
    rfl)
  obtain ⟨τ, hτ⟩ := exists_section_kummer_level ξ hf hξ hM heM hN he hen σ
  have hτh : τ.left ≫ G.hom = kummerRestrict ξ (f := f) fun _ ↦ e := MorphismProperty.Over.w τ
  let r : kummerOpen ξ (f := f) (fun _ ↦ e) ⟶ pullback G.hom (kummerRestrict ξ (f := f) fun _ ↦ e) :=
    pullback.lift τ.left (𝟙 _) (by rw [hτh, Category.id_comp])
  have hr : g ≫ r = t ≫ μ := by
    refine pullback.hom_ext ?_ ?_
    · rw [Category.assoc, Category.assoc, hμ₁]
      exact (congrArg (g ≫ ·) (pullback.lift_fst _ _ _)).trans hτ
    · rw [Category.assoc, Category.assoc, hμ₂, reassoc_of% ht]
      exact (congrArg (g ≫ ·) (pullback.lift_snd _ _ _)).trans (Category.comp_id g)
  refine ⟨r, pullback.lift_snd _ _ _, g k, ?_⟩
  rw [← Scheme.Hom.comp_apply, hr, Scheme.Hom.comp_apply, hk, hw]

end Level

end SGA.SGA1.ExposeXIII
