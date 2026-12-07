/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeIII.Schemes
import SGA.SGA1.ExposeIII.TorsorOfAction
import StacksFrontier.AlgebraicGeometry.Smooth.FormallySmoothTFAE

/-!
# The obstruction class to extending a morphism (III.5.2, III.5.4)

SGA 1 III.5.2 and III.5.4: let `X` be smooth over `S`, `Y₀ ⊆ Y` a closed subscheme of the
`S`-scheme `Y` defined by an ideal of square zero, and `g₀ : Y₀ → X` an `S`-morphism. The sheaf
`𝒫(g₀)` of extensions of `g₀` is a principal homogeneous sheaf under
`𝒢 = ℋom_{𝒪_{Y₀}}(g₀^* Ω¹_{X/S}, 𝒥)`; it defines an obstruction class in `H¹(Y₀, 𝒢)` whose vanishing
is necessary and sufficient for the existence of a global extension of `g₀`.

`ExtensionPseudoTorsor.lean` has the action. Here the torsor (`extensionSheafTorsor`), its class
(`extensionObstruction`), the criterion (`extensionObstruction_eq_zero_iff`) and the successive
extensions when the `H¹` vanish (`exists_compatible_extensions_of_isZero_sheafCohomologyOne`) are
constructed,
for arbitrary schemes, from the Stacks Project in Lean: Tag 04FJ
(`Stacks.Smooth.liftAct` and its properties) and the classification of torsors, Tag 02FQ.

Conventions. The sheaf `𝒢` is the sheaf of homomorphisms of the Stacks Project,
`Stacks.SheafOfModules.internalHomSheafHom`, from `g₀^* Ω_{X/S}` to the conormal sheaf
`𝒞_{Y₀/Y} = 𝒥`. The sheaf `𝒫(g₀)` lives on `Y`, so the class is taken in `H¹(Y, i_* 𝒢)`, where
`i : Y₀ ⟶ Y` is a homeomorphism; the identification with `H¹(Y₀, 𝒢)` is not made. `H¹` is
`Stacks.Cohomology.SheafTorsor.sheafCohomologyOne`, the first right derived functor of global
sections of abelian sheaves.
-/

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TopologicalSpace
open Stacks.Smooth Stacks.Cohomology.SheafTorsor

namespace SGA.SGA1.ExposeIII

variable {S X Y Y₀ : Scheme.{u}} (f : X ⟶ S) (p : Y ⟶ S) (i : Y₀ ⟶ Y) [IsClosedImmersion i]
  (g₀ : Y₀ ⟶ X)

/-- The sheaf `𝒢 = ℋom_{𝒪_{Y₀}}(g₀^* Ω_{X/S}, 𝒞_{Y₀/Y})` of III.5.1, with its sections. -/
noncomputable def extensionSheafHom :
    SheafHom Y₀.sheaf ((Scheme.Modules.pullback g₀).obj (Scheme.Hom.relativeDifferentials f))
      (Stacks.Conormal.conormalSheaf i) :=
  Stacks.SheafOfModules.internalHomSheafHom Y₀.sheaf _ _

/-- The abelian sheaf `i_* 𝒢` on `Y`. -/
noncomputable abbrev extensionGroupSheaf : TopCat.Sheaf AddCommGrpCat.{u} Y.carrier :=
  (TopCat.Sheaf.pushforward AddCommGrpCat.{u} i.base).obj
    ((SheafOfModules.toSheaf Y₀.ringCatSheaf).obj (extensionSheafHom f i g₀).obj)

section Action

variable (hsq : i.ker ^ 2 = ⊥)

/-- The action of `𝒢` on the extensions of `g₀` over an open of `Y` (III.5.1; Stacks Project,
Tag 04FJ). -/
noncomputable def extensionAct (V : Opens Y.carrier)
    (σ : (extensionGroupSheaf f i g₀).presheaf.obj (op V)) (b : LiftSet f i g₀ p V) :
    LiftSet f i g₀ p V :=
  liftAct (extensionSheafHom f i g₀) 0 hsq V σ b

lemma extensionAct_zero (V : Opens Y.carrier) (b : LiftSet f i g₀ p V) :
    extensionAct f p i g₀ hsq V 0 b = b :=
  liftAct_zero (extensionSheafHom f i g₀) 0 hsq V b

lemma extensionAct_add (V : Opens Y.carrier)
    (σ τ : (extensionGroupSheaf f i g₀).presheaf.obj (op V)) (b : LiftSet f i g₀ p V) :
    extensionAct f p i g₀ hsq V (σ + τ) b =
      extensionAct f p i g₀ hsq V σ (extensionAct f p i g₀ hsq V τ b) :=
  liftAct_add (extensionSheafHom f i g₀) 0 hsq V σ τ b

lemma map_extensionAct (V V' : Opens Y.carrier) (hle : V' ≤ V)
    (σ : (extensionGroupSheaf f i g₀).presheaf.obj (op V)) (b : LiftSet f i g₀ p V) :
    (liftPresheaf f i g₀ p).map (homOfLE hle).op (extensionAct f p i g₀ hsq V σ b) =
      extensionAct f p i g₀ hsq V'
        ((extensionGroupSheaf f i g₀).presheaf.map (homOfLE hle).op σ)
        ((liftPresheaf f i g₀ p).map (homOfLE hle).op b) :=
  liftSetRes_liftAct (extensionSheafHom f i g₀) 0 hsq hle σ b

lemma existsUnique_extensionAct_eq (V : Opens Y.carrier) (b c : LiftSet f i g₀ p V) :
    ∃! σ : (extensionGroupSheaf f i g₀).presheaf.obj (op V),
      extensionAct f p i g₀ hsq V σ b = c :=
  existsUnique_liftAct_eq (extensionSheafHom f i g₀) 0 hsq V b c

end Action

variable [Smooth f] (hsq : i.ker ^ 2 = ⊥) (hg₀ : g₀ ≫ f = i ≫ p)

/-- III.5.2: for `X` smooth over `S`, the sheaf `𝒫(g₀)` of extensions of `g₀` is a principal
homogeneous sheaf under `𝒢` (here: a torsor on `Y` under `i_* 𝒢`).

SGA asks smoothness only at the points of `g₀(Y₀)`; the formula `𝒢 = g₀^* 𝔤_{X/S} ⊗ 𝒥` is not
proved. -/
noncomputable def extensionSheafTorsor : Torsor Y.carrier (extensionGroupSheaf f i g₀) :=
  torsorOfAction (extensionGroupSheaf f i g₀)
    ⟨liftPresheaf f i g₀ p, isSheaf_liftPresheaf f i g₀ p⟩
    (extensionAct f p i g₀ hsq) (extensionAct_zero f p i g₀ hsq) (extensionAct_add f p i g₀ hsq)
    (map_extensionAct f p i g₀ hsq) (existsUnique_extensionAct_eq f p i g₀ hsq)
    (fun y ↦ by
      have hi : Function.Surjective i :=
        (Stacks.Thickenings.IsFirstOrderThickening.isThickening ⟨inferInstance, hsq⟩).2
      obtain ⟨z, rfl⟩ := hi y
      obtain ⟨U, hzU, g, hg₁, hg₂⟩ := exists_extension_of_smooth f p i hi g₀ hg₀ z
      exact ⟨U, hzU, ⟨⟨g, hg₁, hg₂⟩⟩⟩)

/-- III.5.4: the obstruction class of `g₀`, the class of the torsor `𝒫(g₀)` in `H¹(Y, i_* 𝒢)`. -/
noncomputable def extensionObstruction :
    sheafCohomologyOne.{u, u} Y.carrier (extensionGroupSheaf f i g₀) :=
  torsorClassEquivSheafCohomologyOne.{u, u} Y.carrier (extensionGroupSheaf f i g₀)
    (Quotient.mk _ (extensionSheafTorsor f p i g₀ hsq hg₀))

/-- III.5.4 (and III.5.2), for arbitrary schemes: let `f : X ⟶ S` be smooth, `i : Y₀ ⟶ Y` a closed
subscheme of the `S`-scheme `Y` with ideal of square zero, and `g₀ : Y₀ ⟶ X` an `S`-morphism. The
obstruction class of `g₀` vanishes if and only if `g₀` extends to an `S`-morphism `Y ⟶ X`.

Differences from SGA: the class lies in `H¹(Y, i_* 𝒢)` rather than `H¹(Y₀, 𝒢)` (`i` is a
homeomorphism; the identification is not made); `f` is smooth everywhere; SGA's III.5.4 is stated
for `Yₙ ⊆ Yₙ₊₁`, `Xₙ₊₁` over `Sₙ₊₁`, which is this statement for `S = Sₙ₊₁`, `X = Xₙ₊₁`,
`Y = Yₙ₊₁`, with `𝒢 = ℋom(gₙ^* Ω_{Xₙ₊₁/Sₙ₊₁}, 𝒞_{Yₙ/Yₙ₊₁})` not rewritten as
`g₀^* 𝔤_{X₀/S₀} ⊗ gr^{n+1}`. -/
theorem extensionObstruction_eq_zero_iff :
    extensionObstruction f p i g₀ hsq hg₀ = 0 ↔ ∃ g : Y ⟶ X, g ≫ f = p ∧ i ≫ g = g₀ := by
  refine (torsorClass_eq_zero_iff (extensionSheafTorsor f p i g₀ hsq hg₀)).trans ?_
  constructor
  · rintro ⟨b⟩
    obtain ⟨b, hb₁, hb₂⟩ : LiftSet f i g₀ p ⊤ := b
    have : IsIso (i ⁻¹ᵁ (⊤ : Y.Opens)).ι := inferInstanceAs (IsIso (⊤ : Y₀.Opens).ι)
    refine ⟨inv (⊤ : Y.Opens).ι ≫ b, ?_, ?_⟩
    · rw [Category.assoc, hb₁, IsIso.inv_hom_id_assoc]
    · rw [← cancel_epi (i ⁻¹ᵁ (⊤ : Y.Opens)).ι, ← Category.assoc, ← morphismRestrict_ι,
        Category.assoc, IsIso.hom_inv_id_assoc, hb₂]
  · rintro ⟨g, hg₁, hg₂⟩
    exact ⟨(⟨(⊤ : Y.Opens).ι ≫ g, by rw [Category.assoc, hg₁], by
      rw [← Category.assoc, morphismRestrict_ι, Category.assoc, hg₂]⟩ : LiftSet f i g₀ p ⊤)⟩

include hsq hg₀ in
/-- III.5.4, corollary: if `H¹(Y, i_* 𝒢) = 0`, every `S`-morphism `g₀ : Y₀ ⟶ X` into a smooth
`S`-scheme extends to `Y`. -/
theorem exists_extension_of_isZero_sheafCohomologyOne
    (h : IsZero (sheafCohomologyOne.{u, u} Y.carrier (extensionGroupSheaf f i g₀))) :
    ∃ g : Y ⟶ X, g ≫ f = p ∧ i ≫ g = g₀ :=
  (extensionObstruction_eq_zero_iff f p i g₀ hsq hg₀).mp
    ((AddCommGrpCat.isZero_iff_subsingleton.mp h).elim _ _)

/-- III.5.4, step by step (the remark before III.5.5; the conclusion of III.5.6 without the
identification of the groups): let `f : X ⟶ S` be smooth and `Y₀ ⟶ Y₁ ⟶ ⋯` a sequence of closed
immersions of `S`-schemes with ideals of square zero. If the groups `H¹(Yₙ₊₁, iₙ_* 𝒢(g))` vanish
for every `n` and every `S`-morphism `g : Yₙ ⟶ X`, every `S`-morphism `g₀ : Y₀ ⟶ X` extends to a
compatible sequence of `S`-morphisms `gₙ : Yₙ ⟶ X`.

In III.5.6 SGA assumes `Y` flat over an affine `S` with `𝓘ⁿ/𝓘ⁿ⁺¹` locally free and
`H¹(Y₀, g₀^* 𝔤_{X₀/S₀}) = 0`, from which the vanishing of these groups follows by
`𝒢ₙ = 𝒢₀ ⊗ grⁿ` and III.6.9. That deduction is in `FlatThickeningExtension.lean`
(`exists_extension_of_flat`) and `FormalIsomorphismFlat.lean` (`exists_homSeq_of_flat`) for
`𝓘 = 𝔪` maximal, and `ObstructionGroupFree.lean` computes the groups. For affine `Yₙ` see
`exists_compatible_extensions` in `FormalExtension.lean`. -/
theorem exists_compatible_extensions_of_isZero_sheafCohomologyOne {S X : Scheme.{u}}
    (f : X ⟶ S) [Smooth f] (Y : ℕ → Scheme.{u}) (i : ∀ n, Y n ⟶ Y (n + 1))
    [∀ n, IsClosedImmersion (i n)] (hsq : ∀ n, (i n).ker ^ 2 = ⊥) (p : ∀ n, Y n ⟶ S)
    (hp : ∀ n, i n ≫ p (n + 1) = p n)
    (hH : ∀ (n : ℕ) (g : Y n ⟶ X), g ≫ f = p n →
      IsZero (sheafCohomologyOne.{u, u} (Y (n + 1)).carrier (extensionGroupSheaf f (i n) g)))
    (g₀ : Y 0 ⟶ X) (hg₀ : g₀ ≫ f = p 0) :
    ∃ g : ∀ n, Y n ⟶ X, g 0 = g₀ ∧ (∀ n, g n ≫ f = p n) ∧ ∀ n, i n ≫ g (n + 1) = g n := by
  have step (n : ℕ) (g : Y n ⟶ X) (hg : g ≫ f = p n) :
      ∃ g' : Y (n + 1) ⟶ X, g' ≫ f = p (n + 1) ∧ i n ≫ g' = g :=
    exists_extension_of_isZero_sheafCohomologyOne f (p (n + 1)) (i n) g (hsq n)
      (by rw [hg, hp]) (hH n g hg)
  choose G hG₁ hG₂ using step
  let seq : ∀ n, {g : Y n ⟶ X // g ≫ f = p n} := fun n ↦
    Nat.rec ⟨g₀, hg₀⟩ (fun n g ↦ ⟨G n g.1 g.2, hG₁ n g.1 g.2⟩) n
  exact ⟨fun n ↦ (seq n).1, rfl, fun n ↦ (seq n).2, fun n ↦ hG₂ n (seq n).1 (seq n).2⟩

end SGA.SGA1.ExposeIII
