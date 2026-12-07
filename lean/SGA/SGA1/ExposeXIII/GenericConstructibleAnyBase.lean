/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeXIII.ConstructibleQcqs

/-!
# SGA 1, Exposé XIII, 3.1 1) b) over any irreducible base

Let `S` be an irreducible scheme, `X` and `Y` of finite presentation over `S`, `f : X ⟶ Y` an `S`-morphism, and `F` a
constructible sheaf of sets on `X`.

* `exists_isCohomologicallyProperLEZero_of_isConstructibleEtaleSetSheaf`: XIII 3.1 1) b), as SGA states it. Over a nonempty open
  subset `S'` of `S`, the direct image `f'_* F'` is constructible, and `(F', f')` is cohomologically proper relative to `S'` in
  dimension `≤ 0`.

The proof is the one of SGA, without the passage to a noetherian base. Restrict `S` to an affine open subset; then `X` is
quasi-compact and quasi-separated. `F` embeds in a finite product `G` of direct images of finite constant sheaves along finite
morphisms of finite presentation (SGA 4 IX 2.14 (ii), Stacks 09Z7). The pushout `G ⊔_F G` is constructible too, so it embeds in
such a product `H`, and `F` is the equalizer of two maps `G ⇉ H`. By XIII 3.1 1) a), over an open subset of `S`, `G` and `H`
are cohomologically proper, and their direct images are constructible; by XIII 1.13 1), so is `F`. The direct image of `F` is
the equalizer of those of `G` and `H`, so it is constructible (SGA 4 IX 2.6).
-/

universe v₁ u₁ v₂ u₂ u

open CategoryTheory Limits AlgebraicGeometry Opposite
open AlgebraicGeometry.Scheme (ConstantValue etalePullback etalePushforward etaleAdjunction etalePushforwardComp
  etalePullbackComp etaleSheafULift IsConstructibleSheaf isLocallyConstantFiniteSheaf_constantSheaf etalePullbackULiftMate)
open Stacks.EtaleCohomology (IsConstructibleEtaleSetSheaf)

-- See the comment in `SGA.Foundations.Etale.Functoriality`.
set_option backward.isDefEq.respectTransparency false

namespace SGA.SGA1.ExposeXIII

/-- Sheaf categories have equalizers. (Stated with free universes.) -/
theorem hasEqualizers_sheaf_free {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D] (J : GrothendieckTopology C)
    [HasEqualizers D] : HasEqualizers (Sheaf J D) := inferInstance

/-- Equalizers of étale sheaves of sets. (A high priority, so that Lean finds it before instances in which the universes get
stuck.) -/
noncomputable instance (priority := 10000) hasEqualizers_etaleSheaf (X : Scheme.{u}) :
    HasLimitsOfShape WalkingParallelPair (Sheaf X.smallEtaleTopology (Type u)) :=
  hasEqualizers_sheaf_free.{u, u + 1, u, u + 1} X.smallEtaleTopology (D := Type u)

/-- Finite products of étale sheaves of sets, as limits of a shape. (A high priority, for the same reason.) -/
noncomputable instance (priority := 10000) hasLimitsOfShape_discrete_etaleSheaf (X : Scheme.{u}) (κ : Type) [Finite κ] :
    HasLimitsOfShape (Discrete κ) (Sheaf X.smallEtaleTopology (Type u)) :=
  @hasLimitsOfShape_discrete _ _ (hasFiniteProducts_sheaf_free.{u, u + 1, u, u + 1} X.smallEtaleTopology (D := Type u)) κ _

section Over

variable {S X Y : Scheme.{u}}

/-- For every change of base `S' ⟶ S` with image in `W`, such that `Y' = Y ×_S S'` is quasi-compact and quasi-separated,
the direct image `f'_* A'` of the inverse image `A'` of `A` on `X' = X ×_S S'` is constructible. -/
def IsConstructibleOver (W : Set S) (s : Y ⟶ S) (f : X ⟶ Y) (A : Sheaf X.smallEtaleTopology (Type u)) : Prop :=
  ∀ ⦃S' Y' X' : Scheme.{u}⦄ (t : S' ⟶ S) (s' : Y' ⟶ S') (g : Y' ⟶ Y) (h : X' ⟶ X) (f' : X' ⟶ Y'), Set.range t ⊆ W →
    IsPullback g s' s t → IsPullback h f' f g → CompactSpace Y' → QuasiSeparatedSpace Y' →
      IsConstructibleSheaf ((etalePushforward f').obj ((etalePullback h).obj A))

variable {W W' : Set S} {s : Y ⟶ S} {f : X ⟶ Y} {A : Sheaf X.smallEtaleTopology (Type u)}

lemma IsConstructibleOver.mono (H : IsConstructibleOver W s f A) (hW : W' ⊆ W) : IsConstructibleOver W' s f A :=
  fun _ _ _ t s' g h f' ht hY hX ↦ H t s' g h f' (ht.trans hW) hY hX

/-- A change of base with image in an open subscheme `j(S₀)` factors through `S₀`, and so do the two cartesian squares. -/
lemma exists_factor_of_isOpenImmersion {S₀ X₀ Y₀ : Scheme.{u}} {s₀ : Y₀ ⟶ S₀} {f₀ : X₀ ⟶ Y₀} (j : S₀ ⟶ S) [IsOpenImmersion j]
    {gY : Y₀ ⟶ Y} {gX : X₀ ⟶ X} (hY₀ : IsPullback gY s₀ s j) (hX₀ : IsPullback gX f₀ f gY) {W₀ : Set S₀}
    {S' Y' X' : Scheme.{u}} {t : S' ⟶ S} {s' : Y' ⟶ S'} {g : Y' ⟶ Y} {h : X' ⟶ X} {f' : X' ⟶ Y'}
    (ht : Set.range t ⊆ j '' W₀) (hY : IsPullback g s' s t) (hX : IsPullback h f' f g) :
    ∃ (t₀ : S' ⟶ S₀) (g₀ : Y' ⟶ Y₀) (h₀ : X' ⟶ X₀), Set.range t₀ ⊆ W₀ ∧ g₀ ≫ gY = g ∧ h₀ ≫ gX = h ∧
      IsPullback g₀ s' s₀ t₀ ∧ IsPullback h₀ f' f₀ g₀ := by
  let t₀ : S' ⟶ S₀ := IsOpenImmersion.lift j t (ht.trans (by rintro _ ⟨w, -, rfl⟩; exact ⟨w, rfl⟩))
  have ht₀ : t₀ ≫ j = t := IsOpenImmersion.lift_fac _ _ _
  have ht₀W : Set.range t₀ ⊆ W₀ := by
    rintro _ ⟨y, rfl⟩
    obtain ⟨w, hw, hwy⟩ := ht ⟨y, rfl⟩
    have h₂ : j (t₀ y) = j w := by
      rw [← Scheme.Hom.comp_apply, ht₀]
      exact hwy.symm
    rw [j.isOpenEmbedding.injective h₂]
    exact hw
  let g₀ : Y' ⟶ Y₀ := hY₀.lift g (s' ≫ t₀) (by rw [hY.w, Category.assoc, ht₀])
  have hg₀ : g₀ ≫ gY = g := hY₀.lift_fst _ _ _
  have hY₁ : IsPullback g₀ s' s₀ t₀ := by
    refine IsPullback.of_right (h₁₂ := gY) (h₂₂ := j) (v₁₃ := s) ?_ (hY₀.lift_snd _ _ _) hY₀
    rw [hg₀, ht₀]
    exact hY
  let h₀ : X' ⟶ X₀ := hX₀.lift h (f' ≫ g₀) (by rw [hX.w, Category.assoc, hg₀])
  have hX₁ : IsPullback h₀ f' f₀ g₀ := by
    refine IsPullback.of_right (h₁₂ := gX) (h₂₂ := gY) (v₁₃ := f) ?_ (hX₀.lift_snd _ _ _) hX₀
    rw [hX₀.lift_fst, hg₀]
    exact hX
  exact ⟨t₀, g₀, h₀, ht₀W, hg₀, hX₀.lift_fst _ _ _, hY₁, hX₁⟩

variable {S₀ X₀ Y₀ : Scheme.{u}} {s₀ : Y₀ ⟶ S₀} {f₀ : X₀ ⟶ Y₀} (j : S₀ ⟶ S) [IsOpenImmersion j] {gY : Y₀ ⟶ Y} {gX : X₀ ⟶ X}
  (hY₀ : IsPullback gY s₀ s j) (hX₀ : IsPullback gX f₀ f gY) {W₀ : Set S₀}

include hY₀ hX₀

/-- Properness over an open part `W₀` of an open subscheme `S₀` of the base gives properness over `j(W₀)`. -/
theorem IsProperOver.of_isOpenImmersion (H : IsProperOver W₀ s₀ f₀ ((etalePullback gX).obj A)) : IsProperOver (j '' W₀) s f A := by
  intro S' Y' X' t s' g h f' ht hY hX
  obtain ⟨t₀, g₀, h₀, ht₀, rfl, rfl, hY₁, hX₁⟩ := exists_factor_of_isOpenImmersion j hY₀ hX₀ ht hY hX
  have : Etale gY := MorphismProperty.of_isPullback hY₀.flip inferInstance
  exact (isIso_baseChangeMap_etale_comp_iff hX₀ hX₁.w hX.w A).2 (H t₀ s' g₀ h₀ f' ht₀ hY₁ hX₁)

/-- The same for constructibility of direct images. -/
theorem IsConstructibleOver.of_isOpenImmersion (H : IsConstructibleOver W₀ s₀ f₀ ((etalePullback gX).obj A)) :
    IsConstructibleOver (j '' W₀) s f A := by
  intro S' Y' X' t s' g h f' ht hY hX hc hq
  obtain ⟨t₀, g₀, h₀, ht₀, rfl, rfl, hY₁, hX₁⟩ := exists_factor_of_isOpenImmersion j hY₀ hX₀ ht hY hX
  exact (H t₀ s' g₀ h₀ f' ht₀ hY₁ hX₁ hc hq).of_iso ((etalePushforward f').mapIso ((etalePullbackComp h₀ gX).app A))

omit hY₀ hX₀

/-- The direct images of a product `∏ τ_k* A_k` of direct images of constant sheaves are constructible over `W`, if the
`(A_k, τ_k ≫ f)` are proper over `W` with constructible direct images (XIII 3.1 1) a)), and the product is proper over `W`. -/
theorem isConstructibleOver_pi {n : ℕ} {T : Fin n → Scheme.{u}} (τ : ∀ k, T k ⟶ X) {E : Fin n → Type u} [∀ k, Finite (E k)]
    {A : ∀ k, Sheaf (T k).smallEtaleTopology (Type u)} (κ : ∀ k, ConstantValue (A k) (E k))
    (hB : IsProperOver W s f (∏ᶜ fun k ↦ (etalePushforward (τ k)).obj (A k)))
    (hP : ∀ k, IsProperOver W s (τ k ≫ f) (A k))
    (hC : ∀ k, ∀ ⦃S' Y' X' : Scheme.{u}⦄ (t : S' ⟶ S) (s' : Y' ⟶ S') (g : Y' ⟶ Y) (h : X' ⟶ T k) (f' : X' ⟶ Y'), Set.range t ⊆ W →
      IsPullback g s' s t → IsPullback h f' (τ k ≫ f) g → ConstConstructible s' f') :
    IsConstructibleOver W s f (∏ᶜ fun k ↦ (etalePushforward (τ k)).obj (A k)) := by
  intro S' Y' X' t s' g h f' ht hY hX hc hq
  let B : Fin n → Sheaf Y'.smallEtaleTopology (Type u) := fun k ↦
    (etalePushforward (pullback.snd (τ k ≫ f) g)).obj ((etalePullback (pullback.fst (τ k ≫ f) g)).obj (A k))
  have hBk (k : Fin n) : IsConstructibleSheaf (B k) :=
    ((hC k t s' g _ _ ht hY (IsPullback.of_hasPullback _ _)) (E k)).2 _ (constantValuePullback (κ k) _)
  have hprod : IsConstructibleSheaf (∏ᶜ B) := isConstructibleSheaf_limit_of_qcqs (Discrete.functor B) fun k ↦ hBk k.as
  have := hB t s' g h f' ht hY hX
  have hpk (k : Fin n) := hP k t s' g _ _ ht hY (IsPullback.of_hasPullback (τ k ≫ f) g)
  have hra := (etaleAdjunction f).rightAdjoint_preservesLimits.{0, 0}
  refine hprod.of_iso ?_
  exact Pi.mapIso (fun k ↦ (asIso ((Scheme.etaleBaseChangeMap (IsPullback.of_hasPullback (τ k ≫ f) g).w).app (A k))).symm ≪≫
      (etalePullback g).mapIso ((etalePushforwardComp (τ k) f).app (A k))) ≪≫
    (PreservesProduct.iso (etalePullback g) _).symm ≪≫
    (etalePullback g).mapIso (PreservesProduct.iso (etalePushforward f) _).symm ≪≫ asIso ((Scheme.etaleBaseChangeMap hX.w).app _)

/-- An equalizer of two sheaves whose direct images are constructible over `W` has the same property (SGA 4 IX 2.6). -/
theorem IsConstructibleOver.of_isLimit_fork {G H : Sheaf X.smallEtaleTopology (Type u)} {a b : G ⟶ H} {c : Fork a b} (hc : IsLimit c)
    (hG : IsConstructibleOver W s f G) (hH : IsConstructibleOver W s f H) : IsConstructibleOver W s f c.pt := by
  intro S' Y' X' t s' g h f' ht hY hX hc' hq
  have := (etaleAdjunction f').rightAdjoint_preservesLimits.{0, 0}
  let P := etalePullback h ⋙ etalePushforward f'
  have hl : IsLimit (P.mapCone c) := isLimitOfPreserves P hc
  have hD : ∀ i, IsConstructibleSheaf ((parallelPair a b ⋙ P).obj i) := by
    rintro (_ | _)
    · exact hG t s' g h f' ht hY hX hc' hq
    · exact hH t s' g h f' ht hY hX hc' hq
  exact (isConstructibleSheaf_limit_of_qcqs _ hD).of_iso (hl.conePointUniqueUpToIso (limit.isLimit _)).symm

end Over

section Main

/-- Finitely many nonempty open subsets of an irreducible scheme contain a common nonempty open subset. -/
lemma exists_opens_le_of_finite {S : Scheme.{u}} [IrreducibleSpace S] {ι : Type*} [Finite ι] (V : ι → S.Opens)
    (hV : ∀ i, (V i : Set S).Nonempty) : ∃ W : S.Opens, (W : Set S).Nonempty ∧ ∀ i, (W : Set S) ⊆ V i :=
  ⟨⟨⋂ i, (V i : Set S), isOpen_iInter_of_finite fun i ↦ (V i).isOpen⟩,
    ⟨genericPoint S, Set.mem_iInter.2 fun i ↦ genericPoint_mem_opens _ (hV i)⟩, fun i _ hx ↦ Set.mem_iInter.1 hx i⟩

/-- **XIII 3.1 1) b)** when `X` is quasi-compact and quasi-separated, in the form "over `W`": there is a nonempty open subset
`W` of `S` such that `F` is proper over `W` for `f`, and its direct images are constructible over `W`. -/
theorem exists_isProperOver_isConstructibleOver_of_qcqs {S X Y : Scheme.{u}} [IrreducibleSpace S] (pY : Y ⟶ S)
    [LocallyOfFinitePresentation pY] [QuasiCompact pY] [QuasiSeparated pY] (f : X ⟶ Y) [LocallyOfFinitePresentation f]
    [QuasiCompact f] [QuasiSeparated f] [CompactSpace X] [QuasiSeparatedSpace X] {F : Sheaf X.smallEtaleTopology (Type u)}
    (hF : IsConstructibleSheaf F) :
    ∃ W : S.Opens, (W : Set S).Nonempty ∧ IsProperOver W pY f F ∧ IsConstructibleOver W pY f F := by
  -- the two embeddings: `F ⊆ G` and `G ⊔_F G ⊆ H`
  obtain ⟨n, T, τ, hτf, hτp, E, hE, φ, hφ⟩ := exists_mono_pi_pushforward_constant_of_isFinite hF
  have hG : IsConstructibleSheaf (∏ᶜ fun k ↦ (etalePushforward (τ k)).obj ((constantSheaf (T k).smallEtaleTopology (Type u)).obj (E k))) :=
    isConstructibleSheaf_limit_of_qcqs (Discrete.functor _) fun k ↦
      isConstructibleSheaf_pushforward_of_isFinite (τ k.as) (hτp k.as) (isLocallyConstantFiniteSheaf_constantSheaf (T k.as) (E k.as)).isConstructibleSheaf
  have hK : IsConstructibleSheaf (pushout φ φ) := isConstructibleSheaf_colimit_of_qcqs (span φ φ) (by rintro (_ | _ | _) <;> assumption)
  obtain ⟨n', T', σ, hσf, hσp, E', hE', ψ, hψ⟩ := exists_mono_pi_pushforward_constant_of_isFinite hK
  have w : φ ≫ pushout.inl φ φ ≫ ψ = φ ≫ pushout.inr φ φ ≫ ψ := by rw [pushout.condition_assoc]
  have hl := isLimit_fork_pushout φ ψ w
  -- the morphisms `τ k` and `σ l` are of finite presentation
  have hτ₁ (k : Fin n) : LocallyOfFinitePresentation (τ k) := (hτp k).1
  have hτ₂ (k : Fin n) : QuasiCompact (τ k) := (hτp k).2.1
  have hτ₃ (k : Fin n) : QuasiSeparated (τ k) := (hτp k).2.2
  have hσ₁ (l : Fin n') : LocallyOfFinitePresentation (σ l) := (hσp l).1
  have hσ₂ (l : Fin n') : QuasiCompact (σ l) := (hσp l).2.1
  have hσ₃ (l : Fin n') : QuasiSeparated (σ l) := (hσp l).2.2
  -- XIII 3.1 1) a) for the morphisms of the embeddings
  choose W₁ hW₁ H₁ using fun k ↦ (genericallyHolds_constConstructible (f ≫ pY) (τ k)).exists_isProperOver
  choose W₂ hW₂ H₂ using fun k ↦ (genericallyHolds_constConstructible pY (τ k ≫ f)).exists_isProperOver
  choose W₃ hW₃ H₃ using fun k ↦ (show ∃ W : S.Opens, _ from genericallyHolds_constConstructible pY (τ k ≫ f))
  choose W₄ hW₄ H₄ using fun l ↦ (genericallyHolds_constConstructible (f ≫ pY) (σ l)).exists_isProperOver
  choose W₅ hW₅ H₅ using fun l ↦ (genericallyHolds_constConstructible pY (σ l ≫ f)).exists_isProperOver
  choose W₆ hW₆ H₆ using fun l ↦ (show ∃ W : S.Opens, _ from genericallyHolds_constConstructible pY (σ l ≫ f))
  obtain ⟨W, hW, hWle⟩ := exists_opens_le_of_finite
    (Sum.elim (Sum.elim (Sum.elim W₁ W₂) W₃) (Sum.elim (Sum.elim W₄ W₅) W₆))
    (by rintro (((k | k) | k) | ((l | l) | l)); exacts [hW₁ k, hW₂ k, hW₃ k, hW₄ l, hW₅ l, hW₆ l])
  have h₁ (k : Fin n) : (W : Set S) ⊆ W₁ k := hWle (Sum.inl (Sum.inl (Sum.inl k)))
  have h₂ (k : Fin n) : (W : Set S) ⊆ W₂ k := hWle (Sum.inl (Sum.inl (Sum.inr k)))
  have h₃ (k : Fin n) : (W : Set S) ⊆ W₃ k := hWle (Sum.inl (Sum.inr k))
  have h₄ (l : Fin n') : (W : Set S) ⊆ W₄ l := hWle (Sum.inr (Sum.inl (Sum.inl l)))
  have h₅ (l : Fin n') : (W : Set S) ⊆ W₅ l := hWle (Sum.inr (Sum.inl (Sum.inr l)))
  have h₆ (l : Fin n') : (W : Set S) ⊆ W₆ l := hWle (Sum.inr (Sum.inr l))
  -- `G`, `H` and `F` are proper over `W`
  have hPG : IsProperOver W pY f (∏ᶜ fun k ↦ (etalePushforward (τ k)).obj ((constantSheaf (T k).smallEtaleTopology (Type u)).obj (E k))) :=
    IsProperOver.of_isLimit (limit.isLimit _) fun k ↦
      IsProperOver.pushforward ((H₂ k (E k) _ (Scheme.constSheafValue _ _)).mono (h₂ k))
        ((H₁ k (E k) _ (Scheme.constSheafValue _ _)).mono (h₁ k)).isInjectiveOver
  have hPH : IsProperOver W pY f (∏ᶜ fun l ↦ (etalePushforward (σ l)).obj ((constantSheaf (T' l).smallEtaleTopology (Type u)).obj (E' l))) :=
    IsProperOver.of_isLimit (limit.isLimit _) fun l ↦
      IsProperOver.pushforward ((H₅ l (E' l) _ (Scheme.constSheafValue _ _)).mono (h₅ l))
        ((H₄ l (E' l) _ (Scheme.constSheafValue _ _)).mono (h₄ l)).isInjectiveOver
  have hPF := IsProperOver.of_isLimit_fork (W := (W : Set S)) (s := pY) (f := f)
    (G := ∏ᶜ fun k ↦ (etalePushforward (τ k)).obj ((constantSheaf (T k).smallEtaleTopology (Type u)).obj (E k)))
    (H := ∏ᶜ fun l ↦ (etalePushforward (σ l)).obj ((constantSheaf (T' l).smallEtaleTopology (Type u)).obj (E' l)))
    (a := pushout.inl φ φ ≫ ψ) (b := pushout.inr φ φ ≫ ψ) (c := Fork.ofι φ w) hl hPG hPH.isInjectiveOver
  -- the direct images of `G`, `H` and `F` are constructible over `W`
  have hCG := isConstructibleOver_pi τ (fun k ↦ Scheme.constSheafValue (T k) (E k)) hPG
    (fun k ↦ (H₂ k (E k) _ (Scheme.constSheafValue _ _)).mono (h₂ k))
    (fun k _ _ _ t s' g h f' ht ↦ H₃ k t s' g h f' (ht.trans (h₃ k)))
  have hCH := isConstructibleOver_pi σ (fun l ↦ Scheme.constSheafValue (T' l) (E' l)) hPH
    (fun l ↦ (H₅ l (E' l) _ (Scheme.constSheafValue _ _)).mono (h₅ l))
    (fun l _ _ _ t s' g h f' ht ↦ H₆ l t s' g h f' (ht.trans (h₆ l)))
  exact ⟨W, hW, hPF, IsConstructibleOver.of_isLimit_fork (c := Fork.ofι φ w) hl hCG hCH⟩

/-- **XIII 3.1 1) b)**, as SGA states it: let `S` be irreducible, `X` and `Y` of finite presentation over `S`, `f : X ⟶ Y` an
`S`-morphism, and `F` a constructible sheaf of sets on `X`. There is a nonempty open subset `S'` of `S` such that, with
`X' = X ×_S S'`, `Y' = Y ×_S S'` and `F'` the inverse image of `F` on `X'`, the direct image `f'_* F'` is constructible and
`(F', f')` is cohomologically proper relative to `S'` in dimension `≤ 0`.

"Constructible" on `X` is the notion of SGA 4 IX 2.3 on each affine open subset (`IsConstructibleEtaleSetSheaf` of the lift of
`F` to `Type (u + 1)`); when `X` is quasi-compact and quasi-separated, it is `IsConstructibleSheaf F`
(`isConstructibleSheaf_iff_isConstructibleEtaleSetSheaf`). The open subset `S'` is affine, so `Y'` is quasi-compact and
quasi-separated, and there the two notions agree. -/
theorem exists_isCohomologicallyProperLEZero_of_isConstructibleEtaleSetSheaf {S X Y : Scheme.{u}} [IrreducibleSpace S]
    (pX : X ⟶ S) (pY : Y ⟶ S) [LocallyOfFinitePresentation pX] [QuasiCompact pX] [QuasiSeparated pX]
    [LocallyOfFinitePresentation pY] [QuasiCompact pY] [QuasiSeparated pY] (f : X ⟶ Y) (hf : f ≫ pY = pX)
    (F : Sheaf X.smallEtaleTopology (Type u)) (hF : IsConstructibleEtaleSetSheaf ((etaleSheafULift X).obj F)) :
    ∃ S' : S.Opens, (S' : Set S).Nonempty ∧ IsAffineOpen S' ∧
      IsConstructibleSheaf ((etalePushforward (pullback.map pX S'.ι pY S'.ι f (𝟙 _) (𝟙 _) (by simp [hf]) (by simp))).obj
        ((etalePullback (pullback.fst pX S'.ι)).obj F)) ∧
      IsCohomologicallyProperLEZero (pullback.snd pY S'.ι) (pullback.map pX S'.ι pY S'.ι f (𝟙 _) (𝟙 _) (by simp [hf]) (by simp))
        ((etalePullback (pullback.fst pX S'.ι)).obj F) := by
  subst hf
  have hfp : LocallyOfFinitePresentation f := LocallyOfFinitePresentation.of_comp f pY
  have hfs : QuasiSeparated f := QuasiSeparated.of_comp f pY
  have hfq : QuasiCompact f := QuasiCompact.of_comp f pY
  -- an affine open subset `U` of `S` which contains the generic point
  obtain ⟨_, ⟨U, hU, rfl⟩, hηU, -⟩ := S.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ (genericPoint S)) isOpen_univ
  let j : Spec Γ(S, U) ⟶ S := hU.fromSpec
  have hj : IsOpenImmersion j := inferInstanceAs (IsOpenImmersion hU.fromSpec)
  have hirr : IrreducibleSpace (Spec Γ(S, U)) := by
    have hne : Nonempty (Spec Γ(S, U)) := by
      have h₁ : genericPoint S ∈ Set.range j := by
        have h₂ : Set.range j = (U : Set S) := hU.range_fromSpec
        rw [h₂]
        exact hηU
      exact ⟨h₁.choose⟩
    exact j.isOpenEmbedding.irreducibleSpace
  -- the family over `U`
  have hY₀ := IsPullback.of_hasPullback pY j
  have hX₀ := IsPullback.of_hasPullback f (pullback.fst pY j)
  have hX₀c : CompactSpace ↥(pullback f (pullback.fst pY j)) :=
    QuasiCompact.compactSpace_of_compactSpace (pullback.snd f (pullback.fst pY j) ≫ pullback.snd pY j)
  have hX₀s : QuasiSeparatedSpace ↥(pullback f (pullback.fst pY j)) :=
    quasiSeparatedSpace_of_quasiSeparated (pullback.snd f (pullback.fst pY j) ≫ pullback.snd pY j)
  -- the inverse image of `F` over `U` is constructible
  have hF₀ : IsConstructibleSheaf ((etalePullback (pullback.fst f (pullback.fst pY j))).obj F) := by
    rw [isConstructibleSheaf_iff_isConstructibleEtaleSetSheaf]
    have h₁ := Stacks.EtaleCohomology.isConstructibleEtaleSetSheaf_inverseImage (pullback.fst f (pullback.fst pY j)) _ hF
    let e := asIso ((etalePullbackULiftMate (pullback.fst f (pullback.fst pY j))
      (Stacks.EtaleCohomology.smallEtaleInverseImageAdjunction.{u, 0} (pullback.fst f (pullback.fst pY j)))).natTrans.app F)
    exact isConstructibleSetSheaf_congr _ _ ((SmallEtale.sheafEquiv _ _ _ (Type (u + 1))).inverse.mapIso e) h₁
  obtain ⟨W₀, ⟨w, hw⟩, hP₀, hC₀⟩ := exists_isProperOver_isConstructibleOver_of_qcqs (pullback.snd pY j) (pullback.snd f (pullback.fst pY j)) hF₀
  have hP := IsProperOver.of_isOpenImmersion j hY₀ hX₀ hP₀
  have hC := IsConstructibleOver.of_isOpenImmersion j hY₀ hX₀ hC₀
  -- an affine open subset `S'` of `j(W₀)` which contains the generic point
  have hη : genericPoint S ∈ j '' (W₀ : Set (Spec Γ(S, U))) :=
    genericPoint_mem_opens (j ''ᵁ W₀) ⟨j w, w, hw, rfl⟩
  obtain ⟨_, ⟨V, hV, rfl⟩, hηV, hVW⟩ := S.isBasis_affineOpens.exists_subset_of_mem_open hη (j ''ᵁ W₀).isOpen
  change S.Opens at V
  -- the family over `S'`
  have hYV : IsPullback (pullback.fst pY V.ι) (pullback.snd pY V.ι) pY V.ι := IsPullback.of_hasPullback pY V.ι
  have hXV : IsPullback (pullback.fst (f ≫ pY) V.ι) (pullback.map (f ≫ pY) V.ι pY V.ι f (𝟙 _) (𝟙 _) (by simp) (by simp)) f
      (pullback.fst pY V.ι) := by
    refine IsPullback.of_bot (v₂₁ := pullback.snd pY V.ι) (v₂₂ := pY) (h₃₁ := V.ι) ?_ (by simp) hYV
    have h₁ : pullback.map (f ≫ pY) V.ι pY V.ι f (𝟙 _) (𝟙 _) (by simp) (by simp) ≫ pullback.snd pY V.ι = pullback.snd (f ≫ pY) V.ι := by simp
    rw [h₁]
    exact IsPullback.of_hasPullback (f ≫ pY) V.ι
  have hVa : IsAffine (V : Scheme.{u}) := hV
  have hYVc : CompactSpace ↥(pullback pY V.ι) := QuasiCompact.compactSpace_of_compactSpace (pullback.snd pY V.ι)
  have hYVs : QuasiSeparatedSpace ↥(pullback pY V.ι) := quasiSeparatedSpace_of_quasiSeparated (pullback.snd pY V.ι)
  have hrV : Set.range V.ι ⊆ j '' (W₀ : Set (Spec Γ(S, U))) := by
    rw [Scheme.Opens.range_ι]
    exact hVW
  refine ⟨V, ⟨genericPoint S, hηV⟩, hV, hC V.ι _ _ _ _ hrV hYV hXV hYVc hYVs, ?_⟩
  exact (hP.mono hVW).isCohomologicallyProperLEZero hYV hXV

end Main

end SGA.SGA1.ExposeXIII
