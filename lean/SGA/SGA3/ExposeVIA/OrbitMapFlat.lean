/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA3.ExposeVIA.HomogeneousSpaces
import SGA.Foundations.GroupScheme.LocalPropertyOverField

/-!
# SGA 3, Exposé VI_A, 2.5.3: orbit maps flat at one point

Let `G` be a group scheme over a field `k`, acting on a `k`-scheme `X`, and `x` a rational point of
`X`. If the orbit map `φ : g ↦ g x` is flat at one point, it is flat
(`flat_orbitMap_of_isFlatAt`). For homomorphisms of groups this is
`GroupScheme.flat_of_isFlatAt`; the proof is the same, with left translations: `φ(a g) = a φ(g)`,
so for every `a : T ⟶ G` the square of `(g, t) ↦ (a(t) g, t)` on `G × T` and `(y, t) ↦ (a(t) y, t)`
on `X × T` is cartesian over `φ × T` (`isPullback_shearLeft`). Flatness at a point is compatible
with flat base change, so the flat locus of `φ` is stable under these translations, and any two
points of `G` differ by one (`mem_locus_orbitMap_of_hom_eq`). No finiteness is needed.

SGA works over an artinian local ring, and reduces to the residue field by the fibrewise flatness
criterion.
-/

set_option backward.isDefEq.respectTransparency.types false

universe u

open CategoryTheory Limits AlgebraicGeometry AlgebraicGeometry.GroupScheme MonoidalCategory
open CartesianMonoidalCategory MonObj

namespace SGA.SGA3.ExposeVIA

section Translate

variable {S : Scheme.{u}} {G X : Over S} [GrpObj G] [ModObj G X]

/-- The automorphism `(g, t) ↦ (a(t) g, t)` of `G × T`, for `a : T ⟶ G`. -/
noncomputable def shearLeft {T : Over S} (a : T ⟶ G) : G ⊗ T ≅ G ⊗ T where
  hom := lift ((snd G T ≫ a) * fst G T) (snd G T)
  inv := lift ((snd G T ≫ a)⁻¹ * fst G T) (snd G T)
  hom_inv_id := by
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · rw [Category.assoc, lift_fst, MonObj.comp_mul, GrpObj.comp_inv, lift_fst, lift_snd_assoc,
        inv_mul_cancel_left, Category.id_comp]
    · rw [Category.assoc, lift_snd, lift_snd, Category.id_comp]
  inv_hom_id := by
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · rw [Category.assoc, lift_fst, MonObj.comp_mul, lift_fst, lift_snd_assoc,
        mul_inv_cancel_left, Category.id_comp]
    · rw [Category.assoc, lift_snd, lift_snd, Category.id_comp]

/-- The automorphism `(y, t) ↦ (a(t) y, t)` of `X × T`, for `a : T ⟶ G`. -/
noncomputable def shearSMul (X : Over S) [ModObj G X] {T : Over S} (a : T ⟶ G) :
    X ⊗ T ≅ X ⊗ T where
  hom := lift ((snd X T ≫ a) • fst X T) (snd X T)
  inv := lift ((snd X T ≫ a)⁻¹ • fst X T) (snd X T)
  hom_inv_id := by
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · rw [Category.assoc, lift_fst, ModObj.comp_smul, GrpObj.comp_inv, lift_fst, lift_snd_assoc,
        inv_smul_smul, Category.id_comp]
    · rw [Category.assoc, lift_snd, lift_snd, Category.id_comp]
  inv_hom_id := by
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · rw [Category.assoc, lift_fst, ModObj.comp_smul, lift_fst, lift_snd_assoc,
        smul_inv_smul, Category.id_comp]
    · rw [Category.assoc, lift_snd, lift_snd, Category.id_comp]

/-- The square of the left translations by `a` of `G × T` and `X × T`, over the orbit map of `x`,
is cartesian. -/
lemma isPullback_shearLeft (x : 𝟙_ (Over S) ⟶ X) {T : Over S} (a : T ⟶ G) :
    IsPullback ((shearLeft a).hom ≫ fst G T).left (orbitMap G x ▷ T).left (orbitMap G x).left
      ((shearSMul X a).hom ≫ fst X T).left := by
  have hcomm : (shearLeft a).hom ≫ orbitMap G x ▷ T = orbitMap G x ▷ T ≫ (shearSMul X a).hom := by
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · rw [Category.assoc, whiskerRight_fst, ← Category.assoc, shearLeft, lift_fst, comp_orbitMap,
        Category.assoc, shearSMul, lift_fst, ModObj.comp_smul, whiskerRight_fst,
        whiskerRight_snd_assoc, comp_orbitMap, mul_smul]
    · rw [Category.assoc, whiskerRight_snd, shearLeft, lift_snd, Category.assoc, shearSMul,
        lift_snd, whiskerRight_snd]
  have h1 : IsPullback (shearLeft a).hom.left (orbitMap G x ▷ T).left (orbitMap G x ▷ T).left
      (shearSMul X a).hom.left :=
    (IsPullback.of_horiz_isIso ⟨hcomm⟩).map (Over.forget _)
  have h2 := h1.paste_horiz (isPullback_fst_left (orbitMap G x) T)
  rwa [← Over.comp_left, ← Over.comp_left] at h2

end Translate


section Locus

variable {S : Scheme.{u}} {G X : Over S} [GrpObj G] [ModObj G X] (x : 𝟙_ (Over S) ⟶ X)

/-- Let `Φ` be a condition on the points of the sources of morphisms, compatible with the base
changes of the orbit map `g ↦ g x` along morphisms with property `Q`. If `T ⟶ S` has property `Q`,
then for every `a : T ⟶ G` and every point `(g, t)` of `G × T`, `g` satisfies the condition iff
`a(t) g` does. -/
theorem mem_locus_shearLeft_iff (Q : MorphismProperty Scheme.{u}) [Q.IsStableUnderBaseChange]
    (Φ : ∀ {X Y : Scheme.{u}}, (X ⟶ Y) → Set X)
    (hΦ : ∀ {X' Y' : Scheme.{u}} {p : X' ⟶ G.left} {f' : X' ⟶ Y'} {q : Y' ⟶ X.left},
      IsPullback p f' (orbitMap G x).left q → Q q →
        ∀ x' : X', x' ∈ Φ f' ↔ p x' ∈ Φ (orbitMap G x).left)
    {T : Over S} (hT : Q T.hom) (a : T ⟶ G) (p : (G ⊗ T).left) :
    (fst G T).left p ∈ Φ (orbitMap G x).left ↔
      ((shearLeft a).hom ≫ fst G T).left p ∈ Φ (orbitMap G x).left := by
  have hfst : Q (fst X T).left := Q.pullback_fst X.hom T.hom hT
  have htr : Q ((shearSMul X a).hom ≫ fst X T).left := by
    rw [Over.comp_left]
    exact (Q.cancel_left_of_respectsIso _ _).mpr hfst
  rw [← hΦ (isPullback_fst_left (orbitMap G x) T) hfst, ← hΦ (isPullback_shearLeft x a) htr]

omit [ModObj G X] in
/-- Two points of `G` over the same point of `S` differ by a left translation. -/
lemma exists_fst_eq_shearLeft_eq (y z : G.left) (h : G.hom y = G.hom z) :
    ∃ p : (G ⊗ G).left, (fst G G).left p = y ∧ ((shearLeft (𝟙 G)).hom ≫ fst G G).left p = z := by
  let m : G ⊗ G ⟶ G ⊗ G := lift (fst G G) (snd G G * (fst G G)⁻¹)
  obtain ⟨q, hq₁, hq₂⟩ := AlgebraicGeometry.Scheme.Pullback.exists_preimage_pullback y z h
  let q' : (G ⊗ G).left := q
  refine ⟨m.left q', ?_, ?_⟩
  · rw [← Scheme.Hom.comp_apply, ← Over.comp_left, lift_fst]
    exact hq₁
  · have : m ≫ (shearLeft (𝟙 G)).hom ≫ fst G G = snd G G := by
      rw [shearLeft, lift_fst, Category.comp_id, MonObj.comp_mul, lift_fst, lift_snd,
        inv_mul_cancel_right]
    rw [← Scheme.Hom.comp_apply, ← Over.comp_left, this]
    exact hq₂

/-- If the condition `Φ` is compatible with base changes along `G ⟶ S`, then whether a point `g`
of `G` satisfies it for the orbit map `g ↦ g x` depends only on the image of `g` in `S`. -/
theorem mem_locus_orbitMap_of_hom_eq (Q : MorphismProperty Scheme.{u}) [Q.IsStableUnderBaseChange]
    (Φ : ∀ {X Y : Scheme.{u}}, (X ⟶ Y) → Set X)
    (hΦ : ∀ {X' Y' : Scheme.{u}} {p : X' ⟶ G.left} {f' : X' ⟶ Y'} {q : Y' ⟶ X.left},
      IsPullback p f' (orbitMap G x).left q → Q q →
        ∀ x' : X', x' ∈ Φ f' ↔ p x' ∈ Φ (orbitMap G x).left)
    (hG : Q G.hom) {y z : G.left} (h : G.hom y = G.hom z) (hy : y ∈ Φ (orbitMap G x).left) :
    z ∈ Φ (orbitMap G x).left := by
  obtain ⟨p, rfl, rfl⟩ := exists_fst_eq_shearLeft_eq y z h
  exact (mem_locus_shearLeft_iff x Q Φ hΦ hG (𝟙 G) p).mp hy

end Locus

/-- **VI_A 2.5.3**, over a field: let `G` be a group scheme over `k` acting on `X`, and `x` a
rational point of `X`. If the orbit map `g ↦ g x` is flat at one point, it is flat. No finiteness
is needed. -/
theorem flat_orbitMap_of_isFlatAt {k : Type u} [Field k] {G X : Over (Spec (.of k))} [GrpObj G]
    [ModObj G X] (x : 𝟙_ (Over (Spec (.of k))) ⟶ X) {g : G.left}
    (hg : ((orbitMap G x).left.stalkMap g).hom.Flat) : Flat (orbitMap G x).left := by
  refine Flat.of_stalkMap _ fun y ↦ ?_
  refine mem_locus_orbitMap_of_hom_eq x @Flat (fun {X Y} f ↦ {x | (f.stalkMap x).hom.Flat})
    (fun {X' Y' p f' q} h hq x' ↦ ?_) inferInstance ?_ hg
  · have : Flat q := hq
    exact isFlatAt_iff_of_isPullback h x'
  · have : Subsingleton (Spec (.of k)) := inferInstanceAs (Subsingleton (PrimeSpectrum k))
    exact Subsingleton.elim _ _

end SGA.SGA3.ExposeVIA
