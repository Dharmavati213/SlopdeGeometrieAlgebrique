/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeXIII.GenericConstructibleSheaf

/-!
# SGA 1, Exposé XIII, 3.1 1) b): constructible sheaves of sets

Let `S` be an irreducible scheme, `X` and `Y` of finite type over `S`, `f : X ⟶ Y` an `S`-morphism, and `F` a constructible sheaf of sets on `X`.

* `exists_isCohomologicallyProperLEZero_of_isConstructibleSheaf`: XIII 3.1 1) b), when `S` is noetherian and Nagata. Over a nonempty open subset `S'` of `S`,
  the direct image `f'_* F'` is constructible, and `(F', f')` is cohomologically proper relative to `S'` in dimension `≤ 0`.

The proof is the one of SGA. `F` embeds in a finite product `G` of direct images of finite constant sheaves. The pushout `G ⊔_F G` is constructible too, so it
embeds in such a product `H`. Then `F` is the equalizer of two maps `G ⇉ H`. By XIII 3.1 1) a), over an open subset of `S`, `G` and `H` are cohomologically
proper; by XIII 1.13 1), so is `F`. And `f_* F` embeds in `f_* G`, which is constructible.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry Opposite
open AlgebraicGeometry.Scheme (etalePullback etalePushforward etaleAdjunction etaleBaseChangeMap etalePushforwardComp IsConstructibleSheaf)

-- See the comment in `SGA.Foundations.Etale.Functoriality`.
set_option backward.isDefEq.respectTransparency false

namespace SGA.SGA1.ExposeXIII

/-- **XIII 3.1 1) b)**, when `S` is noetherian and Nagata: let `S` be irreducible, `X` and `Y` of finite type over `S`, `f : X ⟶ Y` an `S`-morphism, and `F` a
constructible sheaf of sets on `X`. There is a nonempty open subset `S'` of `S` such that, with `X' = X ×_S S'`, `Y' = Y ×_S S'` and `F'` the inverse image of `F`
on `X'`, the direct image `f'_* F'` is constructible and `(F', f')` is cohomologically proper relative to `S'` in dimension `≤ 0`.

How this differs from SGA. SGA allows any irreducible `S`, with `X` and `Y` of finite presentation. SGA reduces to a noetherian base by bringing `F` down to a
noetherian model; this step is not done here. The base is Nagata (for example of finite type over a field, over `ℤ`, or over an excellent ring) because here `F` is
embedded with morphisms of finite type instead of finite morphisms (`exists_mono_pi_pushforward_constant`), and their direct images must be constructible. -/
theorem exists_isCohomologicallyProperLEZero_of_isConstructibleSheaf {S X Y : Scheme.{u}} [IsNoetherian S] [IrreducibleSpace S] (hN : IsNagataScheme S)
    (pX : X ⟶ S) (pY : Y ⟶ S) [LocallyOfFiniteType pX] [QuasiCompact pX] [LocallyOfFiniteType pY] [QuasiCompact pY] (f : X ⟶ Y) (hf : f ≫ pY = pX)
    (F : Sheaf X.smallEtaleTopology (Type u)) (hF : IsConstructibleSheaf F) :
    ∃ S' : S.Opens, (S' : Set S).Nonempty ∧
      IsConstructibleSheaf ((etalePushforward (pullback.map pX S'.ι pY S'.ι f (𝟙 _) (𝟙 _) (by simp [hf]) (by simp))).obj
        ((etalePullback (pullback.fst pX S'.ι)).obj F)) ∧
      IsCohomologicallyProperLEZero (pullback.snd pY S'.ι) (pullback.map pX S'.ι pY S'.ι f (𝟙 _) (𝟙 _) (by simp [hf]) (by simp))
        ((etalePullback (pullback.fst pX S'.ι)).obj F) := by
  -- finiteness properties
  have hSn := isLocallyNoetherian_of_isNoetherian S
  have hXn : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian pX
  have hYn : IsLocallyNoetherian Y := LocallyOfFiniteType.isLocallyNoetherian pY
  have hXc : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace pX
  have hYc : CompactSpace Y := QuasiCompact.compactSpace_of_compactSpace pY
  have hXN : IsNoetherian X := { toIsLocallyNoetherian := hXn, toCompactSpace := hXc }
  have hYN : IsNoetherian Y := { toIsLocallyNoetherian := hYn, toCompactSpace := hYc }
  have hXN' : IsNagataScheme X := isNagataScheme_of_locallyOfFiniteType pX hN
  have hYN' : IsNagataScheme Y := isNagataScheme_of_locallyOfFiniteType pY hN
  have hXq : QuasiSeparatedSpace X := IsLocallyNoetherian.quasiSeparatedSpace
  have hYq : QuasiSeparatedSpace Y := IsLocallyNoetherian.quasiSeparatedSpace
  have hpXs : QuasiSeparated pX := QuasiSeparated.of_quasiSeparatedSpace pX
  have hpYs : QuasiSeparated pY := QuasiSeparated.of_quasiSeparatedSpace pY
  have hpXp : LocallyOfFinitePresentation pX := LocallyOfFinitePresentation.iff_locallyOfFiniteType.2 ‹_›
  have hpYp : LocallyOfFinitePresentation pY := LocallyOfFinitePresentation.iff_locallyOfFiniteType.2 ‹_›
  -- the two embeddings: `F ⊆ G` and `G ⊔_F G ⊆ H`
  obtain ⟨n, T, τ, hτf, hTa, E, hE, φ, hφ⟩ := exists_mono_pi_pushforward_constant hF
  let G := ∏ᶜ fun k ↦ (etalePushforward (τ k)).obj ((constantSheaf (T k).smallEtaleTopology (Type u)).obj (E k))
  have hτq (k : Fin n) : QuasiCompact (τ k) := quasiCompact_of_compactSpace (τ k)
  have hG : IsConstructibleSheaf G :=
    isConstructibleSheaf_pi (limit.isLimit _) fun k ↦ isConstructibleSheaf_pushforward_of_constantValue (τ k) hXN' (Scheme.constSheafValue (T k) (E k))
  have hK : IsConstructibleSheaf (pushout φ φ) := isConstructibleSheaf_pushout hF hG φ φ
  obtain ⟨n', T', σ, hσf, hT'a, E', hE', ψ, hψ⟩ := exists_mono_pi_pushforward_constant hK
  let H := ∏ᶜ fun l ↦ (etalePushforward (σ l)).obj ((constantSheaf (T' l).smallEtaleTopology (Type u)).obj (E' l))
  have hσq (l : Fin n') : QuasiCompact (σ l) := quasiCompact_of_compactSpace (σ l)
  have w : φ ≫ pushout.inl φ φ ≫ ψ = φ ≫ pushout.inr φ φ ≫ ψ := by rw [pushout.condition_assoc]
  have hl := isLimit_fork_pushout φ ψ w
  -- XIII 3.1 1) a) for the morphisms of the embeddings
  have hτp (k : Fin n) : LocallyOfFinitePresentation (τ k) := LocallyOfFinitePresentation.iff_locallyOfFiniteType.2 (hτf k)
  have hτs (k : Fin n) : QuasiSeparated (τ k) := QuasiSeparated.of_quasiSeparatedSpace (τ k)
  have hf₁ : LocallyOfFiniteType (f ≫ pY) := hf ▸ ‹LocallyOfFiniteType pX›
  have hf₂ : LocallyOfFiniteType f := locallyOfFiniteType_of_comp f pY
  have hτfp (k : Fin n) : LocallyOfFinitePresentation (τ k ≫ f) := LocallyOfFinitePresentation.iff_locallyOfFiniteType.2 (by
    have := hτf k
    infer_instance)
  have hτfq (k : Fin n) : QuasiCompact (τ k ≫ f) := quasiCompact_of_compactSpace (τ k ≫ f)
  have hτfs (k : Fin n) : QuasiSeparated (τ k ≫ f) := QuasiSeparated.of_quasiSeparatedSpace (τ k ≫ f)
  have hσp (l : Fin n') : LocallyOfFinitePresentation (σ l) := LocallyOfFinitePresentation.iff_locallyOfFiniteType.2 (hσf l)
  have hσs (l : Fin n') : QuasiSeparated (σ l) := QuasiSeparated.of_quasiSeparatedSpace (σ l)
  have hσfp (l : Fin n') : LocallyOfFinitePresentation (σ l ≫ f) := LocallyOfFinitePresentation.iff_locallyOfFiniteType.2 (by
    have := hσf l
    infer_instance)
  have hσfq (l : Fin n') : QuasiCompact (σ l ≫ f) := quasiCompact_of_compactSpace (σ l ≫ f)
  have hσfs (l : Fin n') : QuasiSeparated (σ l ≫ f) := QuasiSeparated.of_quasiSeparatedSpace (σ l ≫ f)
  choose W₁ hW₁ H₁ using fun k ↦ (genericallyHolds_constConstructible pX (τ k)).exists_isProperOver
  choose W₂ hW₂ H₂ using fun k ↦ (genericallyHolds_constConstructible pY (τ k ≫ f)).exists_isProperOver
  choose W₃ hW₃ H₃ using fun l ↦ (genericallyHolds_constConstructible pX (σ l)).exists_isProperOver
  choose W₄ hW₄ H₄ using fun l ↦ (genericallyHolds_constConstructible pY (σ l ≫ f)).exists_isProperOver
  let W : S.Opens := ⟨(⋂ k, (W₁ k : Set S)) ∩ (⋂ k, (W₂ k : Set S)) ∩ (⋂ l, (W₃ l : Set S)) ∩ ⋂ l, (W₄ l : Set S),
    (((isOpen_iInter_of_finite fun k ↦ (W₁ k).isOpen).inter (isOpen_iInter_of_finite fun k ↦ (W₂ k).isOpen)).inter
      (isOpen_iInter_of_finite fun l ↦ (W₃ l).isOpen)).inter (isOpen_iInter_of_finite fun l ↦ (W₄ l).isOpen)⟩
  have hW : (W : Set S).Nonempty := ⟨genericPoint S, ⟨⟨Set.mem_iInter.2 fun k ↦ genericPoint_mem_opens _ (hW₁ k),
    Set.mem_iInter.2 fun k ↦ genericPoint_mem_opens _ (hW₂ k)⟩, Set.mem_iInter.2 fun l ↦ genericPoint_mem_opens _ (hW₃ l)⟩,
    Set.mem_iInter.2 fun l ↦ genericPoint_mem_opens _ (hW₄ l)⟩
  have h₁W (k : Fin n) : (W : Set S) ⊆ W₁ k := fun x hx ↦ Set.mem_iInter.1 hx.1.1.1 k
  have h₂W (k : Fin n) : (W : Set S) ⊆ W₂ k := fun x hx ↦ Set.mem_iInter.1 hx.1.1.2 k
  have h₃W (l : Fin n') : (W : Set S) ⊆ W₃ l := fun x hx ↦ Set.mem_iInter.1 hx.1.2 l
  have h₄W (l : Fin n') : (W : Set S) ⊆ W₄ l := fun x hx ↦ Set.mem_iInter.1 hx.2 l
  -- `G`, `H` and `F` are cohomologically proper over `W`
  have hPG : IsProperOver W pY f G := IsProperOver.of_isLimit (limit.isLimit _) fun k ↦
    IsProperOver.pushforward ((H₂ k (E k) _ (Scheme.constSheafValue _ _)).mono (h₂W k))
      (by rw [hf]; exact ((H₁ k (E k) _ (Scheme.constSheafValue _ _)).mono (h₁W k)).isInjectiveOver)
  have hPH : IsProperOver W pY f H := IsProperOver.of_isLimit (limit.isLimit _) fun l ↦
    IsProperOver.pushforward ((H₄ l (E' l) _ (Scheme.constSheafValue _ _)).mono (h₄W l))
      (by rw [hf]; exact ((H₃ l (E' l) _ (Scheme.constSheafValue _ _)).mono (h₃W l)).isInjectiveOver)
  -- (Giving all the arguments makes Lean much faster here.)
  have hPF := IsProperOver.of_isLimit_fork (W := (W : Set S)) (s := pY) (f := f) (G := G) (H := H) (a := pushout.inl φ φ ≫ ψ)
    (b := pushout.inr φ φ ≫ ψ) (c := Fork.ofι φ w) hl hPG hPH.isInjectiveOver
  -- `f_* G` is constructible
  have hWn : IsLocallyNoetherian (W : Scheme.{u}) := LocallyOfFiniteType.isLocallyNoetherian W.ι
  have hWc : CompactSpace (W : Scheme.{u}) := isCompact_iff_compactSpace.1 (TopologicalSpace.NoetherianSpace.isCompact _)
  have hfG : IsConstructibleSheaf ((etalePushforward f).obj G) := by
    have hra := (etaleAdjunction f).rightAdjoint_preservesLimits
    exact isConstructibleSheaf_pi (isLimitOfPreserves (etalePushforward f) (limit.isLimit _)) fun k ↦
      (isConstructibleSheaf_pushforward_of_constantValue (τ k ≫ f) hYN' (Scheme.constSheafValue _ _)).of_iso ((etalePushforwardComp (τ k) f).app _)
  -- the family over `W`
  clear_value W
  have hYW : IsPullback (pullback.fst pY W.ι) (pullback.snd pY W.ι) pY W.ι := IsPullback.of_hasPullback pY W.ι
  have hXW : IsPullback (pullback.fst pX W.ι) (pullback.map pX W.ι pY W.ι f (𝟙 _) (𝟙 _) (by simp [hf]) (by simp)) f (pullback.fst pY W.ι) := by
    refine IsPullback.of_bot (v₂₁ := pullback.snd pY W.ι) (v₂₂ := pY) (h₃₁ := W.ι) ?_ (by simp) hYW
    have h₁ : pullback.map pX W.ι pY W.ι f (𝟙 _) (𝟙 _) (by simp [hf]) (by simp) ≫ pullback.snd pY W.ι = pullback.snd pX W.ι := by simp
    rw [h₁, hf]
    exact IsPullback.of_hasPullback pX W.ι
  have hP : IsCohomologicallyProperLEZero (pullback.snd pY W.ι) (pullback.map pX W.ι pY W.ι f (𝟙 _) (𝟙 _) (by simp [hf]) (by simp))
      ((etalePullback (pullback.fst pX W.ι)).obj F) := hPF.isCohomologicallyProperLEZero hYW hXW
  have hY'n : IsLocallyNoetherian (pullback pY W.ι) := LocallyOfFiniteType.isLocallyNoetherian (pullback.snd pY W.ι)
  have hY'c : CompactSpace ↥(pullback pY W.ι) := QuasiCompact.compactSpace_of_compactSpace (pullback.snd pY W.ι)
  have hY'N : IsNoetherian (pullback pY W.ι) := { toIsLocallyNoetherian := hY'n, toCompactSpace := hY'c }
  have hiso : IsIso ((etaleBaseChangeMap hXW.w).app G) := hPG W.ι _ _ _ _ (by rw [Scheme.Opens.range_ι]) hYW hXW
  have hc₁ : IsConstructibleSheaf ((etalePushforward (pullback.map pX W.ι pY W.ι f (𝟙 _) (𝟙 _) (by simp [hf]) (by simp))).obj
      ((etalePullback (pullback.fst pX W.ι)).obj G)) := (hfG.etalePullback _).of_iso (asIso ((etaleBaseChangeMap hXW.w).app G))
  have hm : Mono ((etalePullback (pullback.fst pX W.ι)).map φ) := inferInstance
  have hC : IsConstructibleSheaf ((etalePushforward (pullback.map pX W.ι pY W.ι f (𝟙 _) (𝟙 _) (by simp [hf]) (by simp))).obj
      ((etalePullback (pullback.fst pX W.ι)).obj F)) :=
    isConstructibleSheaf_of_mono ((etalePushforward _).map ((etalePullback (pullback.fst pX W.ι)).map φ)) hc₁
  exact ⟨W, hW, hC, hP⟩

end SGA.SGA1.ExposeXIII
