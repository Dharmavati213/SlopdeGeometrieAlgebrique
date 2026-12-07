/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeXII.MorphismComparison

/-!
# When are two morphisms of locally ringed spaces equal?

Let `k₁, k₂ : T → Z` be morphisms of locally ringed spaces. They are equal if

* they agree on points and on germs (`MorphismExt.eq_of_germ`);
* they agree after composition with open immersions which cover `T`
  (`MorphismExt.eq_of_openImmersion`);
* `Z` is a scheme and, near every point, they take values in the same affine open `V` and agree on
  the functions on `V` (`MorphismExt.eq_of_affine`);
* the local rings of `T` are noetherian and `k₁ ≫ φ = k₂ ≫ φ` for a comparison morphism `φ` which is
  injective on points (`MorphismExt.eq_of_isComparison`). This applies to `φ : X^an → X`, so a morphism
  to `X^an` is determined by its composite with `X^an → X`.
-/

universe u

noncomputable section

open CategoryTheory Opposite AlgebraicGeometry TopologicalSpace IsLocalRing

namespace SGA.SGA1.ExposeXII

/-- A comparison homomorphism has dense image: every element is close to an element of the image. -/
lemma IsComparisonHom.exists_sub_mem_pow {A A' : Type u} [CommRing A] [CommRing A'] [IsLocalRing A]
    [IsLocalRing A'] {a : A →+* A'} [IsLocalHom a] (h : IsComparisonHom a) (n : ℕ) (b : A') :
    ∃ c : A, b - a c ∈ maximalIdeal A' ^ n := by
  have hres : ∀ b : A', ∃ c : A, b - a c ∈ maximalIdeal A' := fun b ↦ by
    obtain ⟨c, hc⟩ := h.bijective_residueFieldMap.2 (residue A' b)
    obtain ⟨c, rfl⟩ := residue_surjective c
    refine ⟨c, ?_⟩
    rw [← residue_eq_zero_iff, map_sub, sub_eq_zero]
    exact hc.symm
  induction n with
  | zero => exact ⟨0, by simp⟩
  | succ n ih =>
    obtain ⟨c, hc⟩ := ih
    have key : ∀ z ∈ (maximalIdeal A ^ n).map a, ∃ d ∈ maximalIdeal A ^ n,
        z - a d ∈ maximalIdeal A' ^ (n + 1) := by
      intro z hz
      replace hz : z ∈ Submodule.span A' (a '' (maximalIdeal A ^ n : Ideal A)) := hz
      induction hz using Submodule.span_induction with
      | mem z hz => obtain ⟨d, hd, rfl⟩ := hz; exact ⟨d, hd, by simp⟩
      | zero => exact ⟨0, zero_mem _, by simp⟩
      | add z w hz hw h₁ h₂ =>
        obtain ⟨d, hd, hd'⟩ := h₁
        obtain ⟨e, he, he'⟩ := h₂
        refine ⟨d + e, add_mem hd he, ?_⟩
        have : z + w - a (d + e) = (z - a d) + (w - a e) := by rw [map_add]; ring
        rw [this]
        exact add_mem hd' he'
      | smul r z hz h₁ =>
        obtain ⟨d, hd, hd'⟩ := h₁
        obtain ⟨s, hs⟩ := hres r
        refine ⟨s * d, Ideal.mul_mem_left _ _ hd, ?_⟩
        have : r • z - a (s * d) = r * (z - a d) + (r - a s) * a d := by
          rw [map_mul, smul_eq_mul]; ring
        rw [this]
        refine add_mem (Ideal.mul_mem_left _ _ hd') ?_
        rw [pow_succ']
        refine Ideal.mul_mem_mul hs ?_
        rw [← h.map_maximalIdeal, ← Ideal.map_pow]
        exact Ideal.mem_map_of_mem a hd
    obtain ⟨d, -, hd⟩ := key (b - a c) (by rw [Ideal.map_pow, h.map_maximalIdeal]; exact hc)
    exact ⟨c + d, by rw [map_add, ← sub_sub]; exact hd⟩

/-- Two local homomorphisms to a noetherian local ring which agree on the image of a comparison
homomorphism are equal. -/
lemma IsComparisonHom.eq_of_comp_eq {A A' B : Type u} [CommRing A] [CommRing A'] [CommRing B]
    [IsLocalRing A] [IsLocalRing A'] [IsLocalRing B] [IsNoetherianRing B] {a : A →+* A'}
    [IsLocalHom a] (h : IsComparisonHom a) {u v : A' →+* B} [IsLocalHom u] [IsLocalHom v]
    (huv : u.comp a = v.comp a) : u = v := by
  ext b
  rw [← sub_eq_zero]
  have hmem : u b - v b ∈ ⨅ n : ℕ, maximalIdeal B ^ n := by
    refine Ideal.mem_iInf.mpr fun n ↦ ?_
    obtain ⟨c, hc⟩ := h.exists_sub_mem_pow n b
    have hu : u (b - a c) ∈ maximalIdeal B ^ n :=
      Ideal.pow_right_mono ((IsLocalRing.local_hom_TFAE u).out 1 3 |>.mp ‹_›) n
        (Ideal.map_pow u _ n ▸ Ideal.mem_map_of_mem u hc)
    have hv : v (b - a c) ∈ maximalIdeal B ^ n :=
      Ideal.pow_right_mono ((IsLocalRing.local_hom_TFAE v).out 1 3 |>.mp ‹_›) n
        (Ideal.map_pow v _ n ▸ Ideal.mem_map_of_mem v hc)
    have e : u b - v b = u (b - a c) - v (b - a c) := by
      have : u (a c) = v (a c) := congrArg (fun f : A →+* B ↦ f c) huv
      rw [map_sub, map_sub, this]; ring
    rw [e]
    exact sub_mem hu hv
  rwa [Ideal.iInf_pow_eq_bot_of_isLocalRing _ (Ideal.IsPrime.ne_top inferInstance),
    Submodule.mem_bot] at hmem

namespace MorphismExt

variable {T Z : LocallyRingedSpace.{u}}

/-- Morphisms of locally ringed spaces which agree on points and on germs are equal. -/
theorem eq_of_germ {k₁ k₂ : T ⟶ Z} (hb : ∀ x, k₁.base x = k₂.base x)
    (hg : ∀ (x : T) (V : Opens Z) (h₁ : k₁.base x ∈ V) (h₂ : k₂.base x ∈ V)
      (s : Z.presheaf.obj (op V)),
        T.presheaf.germ ((Opens.map k₁.base).obj V) x h₁ (k₁.c.app (op V) s) =
          T.presheaf.germ ((Opens.map k₂.base).obj V) x h₂ (k₂.c.app (op V) s)) : k₁ = k₂ := by
  have hbase : k₁.base = k₂.base := ConcreteCategory.hom_ext _ _ hb
  apply LocallyRingedSpace.Hom.ext'
  refine congrArg InducedCategory.Hom.hom
    (SheafedSpace.hom_stalk_ext k₁.toShHom k₂.toShHom hbase fun x ↦ ?_)
  refine TopCat.Presheaf.stalk_hom_ext _ fun V hV ↦ ?_
  ext s
  have hV' : k₂.base x ∈ V := hb x ▸ hV
  have h₁ := PresheafedSpace.stalkMap_germ_apply k₁.toHom V x hV s
  have h₂ := PresheafedSpace.stalkMap_germ_apply k₂.toHom V x hV' s
  refine h₁.trans ((hg x V hV hV' s).trans (h₂.symm.trans ?_))
  rw [TopCat.Presheaf.stalkCongr_hom]
  refine congrArg (k₂.stalkMap x).hom ?_
  exact (TopCat.Presheaf.germ_stalkSpecializes_apply Z.presheaf hV _ s).symm

/-- Germs of images of sections, for equal morphisms. -/
lemma germ_congr {k₁ k₂ : T ⟶ Z} (h : k₁ = k₂) {x : T} {V : Opens Z} (h₁ : k₁.base x ∈ V)
    (h₂ : k₂.base x ∈ V) (s : Z.presheaf.obj (op V)) :
    T.presheaf.germ ((Opens.map k₁.base).obj V) x h₁ (k₁.c.app (op V) s) =
      T.presheaf.germ ((Opens.map k₂.base).obj V) x h₂ (k₂.c.app (op V) s) := by
  subst h
  rfl

/-- Morphisms which agree after composition with open immersions covering the source are equal. -/
theorem eq_of_openImmersion {k₁ k₂ : T ⟶ Z} (H : ∀ x : T, ∃ (W : LocallyRingedSpace.{u})
    (j : W ⟶ T) (_ : LocallyRingedSpace.IsOpenImmersion j) (w : W), j.base w = x ∧
      j ≫ k₁ = j ≫ k₂) : k₁ = k₂ := by
  refine eq_of_germ (fun x ↦ ?_) fun x V h₁ h₂ s ↦ ?_
  · obtain ⟨W, j, hj, w, rfl, e⟩ := H x
    exact congrArg (fun k : W ⟶ Z ↦ k.base w) e
  · obtain ⟨W, j, hj, w, rfl, e⟩ := H x
    have hinj := (LocallyRingedSpaceComparison.bijective_stalkMap_of_isOpenImmersion j w).1
    apply hinj
    refine (LocallyRingedSpace.stalkMap_germ_apply j _ w h₁ _).trans (Eq.trans ?_
      (LocallyRingedSpace.stalkMap_germ_apply j _ w h₂ _).symm)
    exact germ_congr e (x := w) (V := V) h₁ h₂ s

/-- A morphism to the target of a comparison morphism `φ`, injective on points, is determined by its
composite with `φ`. -/
theorem eq_of_isComparison {S : LocallyRingedSpace.{u}} {φ : Z ⟶ S}
    (hφ : LocallyRingedSpaceComparison.IsComparison φ) (hinj : Function.Injective φ.base)
    [∀ x : T, IsNoetherianRing (T.presheaf.stalk x)] {k₁ k₂ : T ⟶ Z} (h : k₁ ≫ φ = k₂ ≫ φ) :
    k₁ = k₂ := by
  have hb : ∀ x, k₁.base x = k₂.base x := fun x ↦
    hinj (congrArg (fun k : T ⟶ S ↦ k.base x) h)
  refine eq_of_germ hb fun x V h₁ h₂ s ↦ ?_
  let r : Z.presheaf.stalk (k₁.base x) ⟶ Z.presheaf.stalk (k₂.base x) :=
    Z.presheaf.stalkSpecializes (specializes_of_eq (hb x).symm)
  have hr : Function.Bijective r.hom := by
    have : IsIso r := (Z.presheaf.stalkCongr (.of_eq (hb x))).isIso_hom
    exact ConcreteCategory.bijective_of_isIso r
  have hrl := LocallyRingedSpaceComparison.isLocalHom_of_bijective hr
  let v : Z.presheaf.stalk (k₁.base x) →+* T.presheaf.stalk x := (k₂.stalkMap x).hom.comp r.hom
  have hv : IsLocalHom v := RingHom.isLocalHom_comp _ _
  have huv : (k₁.stalkMap x).hom = v := by
    refine (hφ.isComparisonHom (k₁.base x)).eq_of_comp_eq ?_
    ext b
    obtain ⟨W, hW, b, rfl⟩ := S.presheaf.exists_germ_eq b
    have hW₂ : φ.base (k₂.base x) ∈ W := by rw [← hb x]; exact hW
    have e₁ : (φ.stalkMap (k₁.base x)).hom (S.presheaf.germ W _ hW b) =
        Z.presheaf.germ ((Opens.map φ.base).obj W) _ hW (φ.c.app (op W) b) :=
      LocallyRingedSpace.stalkMap_germ_apply φ W _ hW b
    have e₂ : r.hom (Z.presheaf.germ ((Opens.map φ.base).obj W) _ hW (φ.c.app (op W) b)) =
        Z.presheaf.germ ((Opens.map φ.base).obj W) _ hW₂ (φ.c.app (op W) b) :=
      TopCat.Presheaf.germ_stalkSpecializes_apply Z.presheaf (U := (Opens.map φ.base).obj W) hW _ _
    change (k₁.stalkMap x).hom ((φ.stalkMap (k₁.base x)).hom _) =
      (k₂.stalkMap x).hom (r.hom ((φ.stalkMap (k₁.base x)).hom _))
    rw [e₁, e₂]
    refine (LocallyRingedSpace.stalkMap_germ_apply k₁ _ x hW _).trans (Eq.trans ?_
      (LocallyRingedSpace.stalkMap_germ_apply k₂ _ x hW₂ _).symm)
    exact germ_congr h (x := x) (V := W) hW hW₂ b
  refine (LocallyRingedSpace.stalkMap_germ_apply k₁ V x h₁ s).symm.trans (Eq.trans ?_
    (LocallyRingedSpace.stalkMap_germ_apply k₂ V x h₂ s))
  have e₃ : r.hom (Z.presheaf.germ V _ h₁ s) = Z.presheaf.germ V _ h₂ s :=
    TopCat.Presheaf.germ_stalkSpecializes_apply Z.presheaf h₁ _ _
  rw [← e₃]
  exact congrArg (fun f ↦ f (Z.presheaf.germ V _ h₁ s)) huv

/-- Two morphisms to a scheme are equal if, near every point, they take values in the same affine
open `V` and agree on the functions on `V`. -/
theorem eq_of_affine {Y : Scheme.{u}} {k₁ k₂ : T ⟶ Y.toLocallyRingedSpace}
    (H : ∀ x : T, ∃ (V : Y.Opens) (_ : IsAffineOpen V) (h₁ : k₁.base x ∈ V) (h₂ : k₂.base x ∈ V),
      ∀ a : Γ(Y, V), k₁.stalkMap x (Y.presheaf.germ V _ h₁ a) =
        k₂.stalkMap x (Y.presheaf.germ V _ h₂ a)) : k₁ = k₂ := by
  have hb : ∀ x, k₁.base x = k₂.base x := fun x ↦ by
    obtain ⟨V, hV, h₁, h₂, h⟩ := H x
    have hu : ∀ a : Γ(Y, V), k₁.base x ∈ Y.basicOpen a ↔ k₂.base x ∈ Y.basicOpen a := fun a ↦ by
      rw [Scheme.mem_basicOpen _ _ _ h₁, Scheme.mem_basicOpen _ _ _ h₂]
      have e₁ := isUnit_map_iff (k₁.stalkMap x).hom (Y.presheaf.germ V _ h₁ a)
      have e₂ := isUnit_map_iff (k₂.stalkMap x).hom (Y.presheaf.germ V _ h₂ a)
      exact e₁.symm.trans ((iff_of_eq (congrArg IsUnit (h a))).trans e₂)
    refine Inseparable.eq (inseparable_iff_forall_isOpen.mpr fun O hO ↦ ?_)
    constructor
    · intro hx
      obtain ⟨a, ha, hxa⟩ := hV.exists_basicOpen_le (V := ⟨O, hO⟩) ⟨k₁.base x, hx⟩ h₁
      exact ha ((hu a).mp hxa)
    · intro hx
      obtain ⟨a, ha, hxa⟩ := hV.exists_basicOpen_le (V := ⟨O, hO⟩) ⟨k₂.base x, hx⟩ h₂
      exact ha ((hu a).mpr hxa)
  refine eq_of_germ hb fun x W h₁ h₂ s ↦ ?_
  obtain ⟨V, hV, hV₁, hV₂, h⟩ := H x
  refine (LocallyRingedSpace.stalkMap_germ_apply k₁ W x h₁ s).symm.trans (Eq.trans ?_
    (LocallyRingedSpace.stalkMap_germ_apply k₂ W x h₂ s))
  let r : Y.presheaf.stalk (k₁.base x) ⟶ Y.presheaf.stalk (k₂.base x) :=
    Y.presheaf.stalkSpecializes (specializes_of_eq (hb x).symm)
  have huv : (k₁.stalkMap x).hom = (k₂.stalkMap x).hom.comp r.hom := by
    let := TopCat.Presheaf.algebra_section_stalk Y.presheaf (⟨k₁.base x, hV₁⟩ : V)
    have hloc := hV.isLocalization_stalk ⟨k₁.base x, hV₁⟩
    refine IsLocalization.ringHom_ext (hV.primeIdealOf ⟨k₁.base x, hV₁⟩).asIdeal.primeCompl ?_
    ext a
    refine (h a).trans ?_
    refine congrArg (k₂.stalkMap x).hom ?_
    exact (TopCat.Presheaf.germ_stalkSpecializes_apply Y.presheaf hV₁ _ _).symm
  have e₃ : r.hom (Y.presheaf.germ W _ h₁ s) = Y.presheaf.germ W _ h₂ s :=
    TopCat.Presheaf.germ_stalkSpecializes_apply Y.presheaf h₁ _ _
  rw [← e₃]
  exact congrArg (fun f ↦ f (Y.presheaf.germ W _ h₁ s)) huv

end MorphismExt

end SGA.SGA1.ExposeXII
