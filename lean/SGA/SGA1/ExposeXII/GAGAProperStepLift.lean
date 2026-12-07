/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeXII.GAGAProperStep

/-!
# SGA 1, Exposé XII, 4.4: sections of `𝓕 / (f - c)` lift to `𝓕` for most constants `c`

Keep the notation of `SGA.SGA1.ExposeXII.GAGAProperStep`, and let `c` be outside the countable set
of
eigenvalues of `f`. The cokernel `𝓠` of the map `(m, m') ↦ m' - c m` is algebraic, so it has many
maps
from powers of `I`. Such a map lifts to `𝓕` after restriction to a smaller power of `I`
(`exists_lift_pairsMap`). The obstruction to lifting is an eigenvector of `f` with the eigenvalue
`c`
in the limit of the spaces `H¹(ℋom((I^n)^an, 𝓕))`, so it is zero.
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false

open CategoryTheory Limits Opposite TopologicalSpace AlgebraicGeometry CohomologyAux
open Stacks.AlgebraicGeometry.IdealPowerColimit

namespace AlgebraicGeometry.LocallyRingedSpace.Modules

variable {Y : LocallyRingedSpace.{0}} {A B C : Y.Modules} (i : A ⟶ B)

/-- The restriction of a section of `homCoker i E` along `E' → E`. -/
def cokerRes {E E' : Y.Modules} (u : E' ⟶ E) (t : (homCoker i E).presheaf.obj (op ⊤)) :
    (homCoker i E').presheaf.obj (op ⊤) := (homSeqMap i u).τ₃.val.app (op ⊤) t

lemma map_obstruction' [Mono i] {E E' : Y.Modules} (u : E' ⟶ E)
    (t : (homCoker i E).presheaf.obj (op ⊤)) :
    H'.map (sheafHomMap u (𝟙 A)) 1 ⊤ (obstruction t) = obstruction (cokerRes i u t) :=
  map_obstruction u t

variable {i} (p : B ⟶ C) (hip : i ≫ p = 0)

/-- The map `Γ(homCoker i E) → Γ(ℋom(E, C))`. -/
abbrev cokerDesc {E : Y.Modules} (t : (homCoker i E).presheaf.obj (op ⊤)) :
    (sheafHom E C).presheaf.obj (op ⊤) := (homCokerDesc (E := E) p hip).val.app (op ⊤) t

lemma cokerDesc_injective {E : Y.Modules} (hS : (ShortComplex.mk i p hip).ShortExact) :
    Function.Injective (cokerDesc (E := E) p hip) :=
  have := mono_homCokerDesc (E := E) p hip hS
  injective_app_of_mono (homCokerDesc (E := E) p hip) ⊤

lemma cokerDesc_cokerRes {E E' : Y.Modules} (u : E' ⟶ E) (φ : E ⟶ C)
    (t : (homCoker i E).presheaf.obj (op ⊤)) (ht : cokerDesc p hip t = homSection φ) :
    cokerDesc p hip (cokerRes i u t) = homSection (u ≫ φ) := by
  have h := congrArg (fun k : homCoker i E ⟶ sheafHom E' C ↦ k.val.app (op ⊤) t)
    (homCokerDesc_naturality p hip u)
  refine h.trans ?_
  refine (congrArg ((sheafHomMap u (𝟙 C)).val.app (op ⊤)) ht).trans ?_
  refine (sheafHomMap_homSection u (𝟙 C) φ).trans ?_
  rw [Category.comp_id]

lemma cokerDesc_smul {E : Y.Modules} (φ : E ⟶ C) (r : Y.presheaf.obj (op ⊤))
    (t : (homCoker i E).presheaf.obj (op ⊤)) (ht : cokerDesc p hip t = homSection φ) :
    cokerDesc p hip (r • t) = homSection (φ ≫ smulEnd C r) := by
  have h : cokerDesc p hip (r • t) = r • cokerDesc p hip t :=
    ((homCokerDesc (E := E) p hip).val.app (op ⊤)).hom.map_smul r t
  rw [h, ht, smul_homSection]

lemma obstruction_smul [Mono i] {E : Y.Modules} (r : Y.presheaf.obj (op ⊤))
    (t : (homCoker i E).presheaf.obj (op ⊤)) : obstruction (r • t) =
      CategoryTheory.Sheaf.H'.map ((sheafHom E A).smulHom r) 1 ⊤ (obstruction t) :=
  deltaZero_smul (S := homSeq i E) (shortExact_homSeq i E) r t

lemma obstruction_zero [Mono i] (E : Y.Modules) :
    obstruction (0 : (homCoker i E).presheaf.obj (op ⊤)) = 0 :=
  (deltaZero_eq_zero_iff (S := homSeq i E) (shortExact_homSeq i E) _).mpr ⟨0, map_zero _⟩

/-- A class in `H¹(ℋom(E, A))` which dies in `H¹(ℋom(E, B))` is an obstruction. -/
lemma exists_obstruction_eq [Mono i] {E : Y.Modules} (z : (sheafHom E A).toAbSheaf.H' 1 ⊤)
    (hz : H'.map (sheafHomMap (𝟙 E) i) 1 ⊤ z = 0) :
    ∃ t : (homCoker i E).presheaf.obj (op ⊤), obstruction t = z :=
  exists_deltaZero_eq (S := homSeq i E) (shortExact_homSeq i E) z hz

/-- Restriction along `E' → E` commutes with the map induced by `A → B`. -/
lemma map_map_comm {E E' : Y.Modules} (u : E' ⟶ E) (q : ℕ) (z : (sheafHom E A).toAbSheaf.H' q ⊤) :
    H'.map (sheafHomMap u (𝟙 B)) q ⊤ (H'.map (sheafHomMap (𝟙 E) i) q ⊤ z) =
      H'.map (sheafHomMap (𝟙 E') i) q ⊤ (H'.map (sheafHomMap u (𝟙 A)) q ⊤ z) := by
  rw [← H'.map_comp_apply, ← H'.map_comp_apply, sheafHomMap_comm]

section Push

variable [Mono i] {B' : Y.Modules} (s : A ⟶ B')

/-- The image in `H¹(ℋom(E, B'))` of an obstruction in `H¹(ℋom(E, A))`, under `s : A → B'`. -/
def pushObs {E : Y.Modules} (t : (homCoker i E).presheaf.obj (op ⊤)) :
    (sheafHom E B').toAbSheaf.H' 1 ⊤ := H'.map (sheafHomMap (𝟙 E) s) 1 ⊤ (obstruction t)

lemma map_pushObs {E E' : Y.Modules} (u : E' ⟶ E) (t : (homCoker i E).presheaf.obj (op ⊤)) :
    H'.map (sheafHomMap u (𝟙 B')) 1 ⊤ (pushObs s t) = pushObs s (cokerRes i u t) :=
  (map_map_comm u 1 _).trans
    (congrArg (H'.map (sheafHomMap (𝟙 E') s) 1 ⊤) (map_obstruction' i u t))

/-- If `φ u = r (φ v)` then the image of the obstruction is an eigenvector. -/
lemma map_pushObs_eq (hS : (ShortComplex.mk i p hip).ShortExact) {E E' : Y.Modules} (u v : E' ⟶ E)
    (φ : E ⟶ C) (t : (homCoker i E).presheaf.obj (op ⊤)) (ht : cokerDesc p hip t = homSection φ)
    (r : Y.presheaf.obj (op ⊤)) (h : u ≫ φ = (v ≫ φ) ≫ smulEnd C r) :
    H'.map (sheafHomMap u (𝟙 B')) 1 ⊤ (pushObs s t) =
      CategoryTheory.Sheaf.H'.map ((sheafHom E' B').smulHom r) 1 ⊤
        (H'.map (sheafHomMap v (𝟙 B')) 1 ⊤ (pushObs s t)) := by
  have hcok : cokerRes i u t = r • cokerRes i v t := by
    apply cokerDesc_injective p hip hS
    rw [cokerDesc_cokerRes p hip u φ t ht,
      cokerDesc_smul p hip (v ≫ φ) r _ (cokerDesc_cokerRes p hip v φ t ht), h]
  rw [map_pushObs, map_pushObs, hcok, pushObs, pushObs, obstruction_smul, H'.map_smulHom]

/-- If the image of the obstruction of `φ` is zero on `E'`, there is a map from `E'` to the cokernel
of `s` such that `φ` lifts to `B` wherever this map is zero. -/
lemma exists_lift_of_pushObs_eq_zero [Mono s] {E E' : Y.Modules} (v : E' ⟶ E) (φ : E ⟶ C) (t :
    (homCoker i E).presheaf.obj (op ⊤))
    (ht : cokerDesc p hip t = homSection φ)
    (h : H'.map (sheafHomMap v (𝟙 B')) 1 ⊤ (pushObs s t) = 0) :
    ∃ χ : E' ⟶ cokernel s, ∀ (E'' : Y.Modules) (w : E'' ⟶ E'), w ≫ χ = 0 →
      ∃ l : E'' ⟶ B, l ≫ p = w ≫ v ≫ φ := by
  rw [map_pushObs] at h
  obtain ⟨θ, hθ⟩ := exists_obstruction_eq (i := s) _ h
  have hs0 : s ≫ cokernel.π s = 0 := cokernel.condition s
  have hSs : (ShortComplex.mk s (cokernel.π s) hs0).ShortExact :=
    ShortComplex.ShortExact.mk' (ShortComplex.exact_cokernel s) inferInstance inferInstance
  obtain ⟨χ, hχ⟩ := homSection_surjective (cokerDesc (cokernel.π s) hs0 θ)
  refine ⟨χ, fun E'' w hw ↦ ?_⟩
  have h₁ : cokerRes s w θ = 0 := by
    apply cokerDesc_injective (cokernel.π s) hs0 hSs
    rw [cokerDesc_cokerRes (cokernel.π s) hs0 w χ θ hχ.symm, hw, homSection_zero]
    exact (map_zero _).symm
  have h₂ : obstruction (cokerRes i w (cokerRes i v t)) = 0 := by
    rw [← map_obstruction', ← hθ, map_obstruction', h₁, obstruction_zero]
  exact exists_lift_of_obstruction_eq_zero p hip (w ≫ v ≫ φ) _
    (cokerDesc_cokerRes p hip w (v ≫ φ) _ (cokerDesc_cokerRes p hip v φ t ht)) h₂

end Push

end AlgebraicGeometry.LocallyRingedSpace.Modules

namespace SGA.SGA1.ExposeXII

namespace AnalyticGluing

open LocallyRingedSpace Modules

variable {X : Scheme.{0}} [X.Over (Spec (.of ℂ))] [IsProper (X ↘ Spec (.of ℂ))]
  {I : X.IdealSheafData} {k : ℕ} (g : idealPow I k ⟶ structureModule X)

/-- **Lifting.** Let `𝓕` be a coherent analytic sheaf without torsion, `𝓠` the cokernel of
`(m, m') ↦ m' - c m`, `𝓠 ≅ Q^an` with `Q` coherent, and suppose that `f` does not have the
eigenvalue
`c` on the classes in `H¹(ℋom((I^n)^an, 𝓕))`. Then every map `I^n → Q` lifts to `𝓕` on a smaller
power
of `I`. -/
theorem exists_lift_pairsMap (hX : AllAlgebraicOnClosed X)
    (hU : IsAffineOpen (I.support.compl : X.Opens)) {y : X} (hy : y ∉ I.support)
    (𝓕 : (analyticSpace X).Modules) [𝓕.IsFinitePresentation] (h𝓕 : IsTorsionFree I 𝓕) (c : ℂ)
    [Mono (pairsMap g 𝓕 c)]
    (hD : ∀ (n : ℕ) (z : (sheafHom ((analytification X).obj (idealPow I n)) 𝓕).toAbSheaf.H' 1 ⊤),
      (∃ (m : ℕ) (h : n ≤ m) (σ : idealPow I m ⟶ idealPow I n), IsMulBy (poleValue I g) σ ∧
        resClass 𝓕 σ 1 z = cstClass 𝓕 c 1 (resClass 𝓕 (idealPowMap I h) 1 z)) →
      ∃ (m : ℕ) (h : n ≤ m), resClass 𝓕 (idealPowMap I h) 1 z = 0)
    {Q : X.Modules} [Q.IsCoherent] (e : (analytification X).obj Q ≅ cokernel (pairsMap g 𝓕 c))
    {n : ℕ} (φ : idealPow I n ⟶ Q) :
    ∃ (m : ℕ) (h : n ≤ m) (l : (analytification X).obj (idealPow I m) ⟶ 𝓕),
      l ≫ cokernel.π (pairsMap g 𝓕 c) =
        (analytification X).map (idealPowMap I h ≫ φ) ≫ e.hom := by
  have : IsNoetherian X := isNoetherian_of_isProper
  have hQq : Q.IsQuasicoherent := Scheme.Modules.IsCoherent.isQuasicoherent
  have := isFinitePresentation_pairs g 𝓕
  have hs : Mono (pairsFst g 𝓕) := mono_pairsFst g h𝓕
  have hip : pairsMap g 𝓕 c ≫ cokernel.π (pairsMap g 𝓕 c) = 0 := cokernel.condition _
  have hS : (ShortComplex.mk _ _ hip).ShortExact :=
    ShortComplex.ShortExact.mk' (ShortComplex.exact_cokernel _) inferInstance inferInstance
  -- the map lifts at every point on a smaller power of `I`
  obtain ⟨m₁, h₁, hl⟩ := exists_forall_lift I hU n
  obtain ⟨t, ht⟩ := exists_homCokerDesc_eq_of_stalk _ _ hip hS
    ((analytification X).map (idealPowMap I h₁) ≫ (analytification X).map φ ≫ e.hom) fun x ↦
      hl x (cokernel.π (pairsMap g 𝓕 c)) ((analytification X).map φ ≫ e.hom)
  -- the image in `H¹(ℋom(-, 𝓕))` of the obstruction is an eigenvector
  have hz : ∃ (m : ℕ) (h : m₁ ≤ m) (σ : idealPow I m ⟶ idealPow I m₁), IsMulBy (poleValue I g) σ ∧
      resClass 𝓕 σ 1 (pushObs (pairsFst g 𝓕) t) =
        cstClass 𝓕 c 1 (resClass 𝓕 (idealPowMap I h) 1 (pushObs (pairsFst g 𝓕) t)) := by
    obtain ⟨m₂, h₂, σ, hσ⟩ := exists_isMulBy (I := I) (poleValue I g) m₁ m₁
    have hval : poleValue I (σ ≫ idealPowMap I h₁ ≫ φ) =
        poleValue I (idealPowMap I (h₁.trans h₂) ≫ φ ≫ cst c Q) := by
      rw [poleValue_comp_of_isMulBy hσ, poleValue_idealPowMap_comp, poleValue_idealPowMap_comp,
        poleValue_comp]
      exact smul_eq_cst_of_killedBy g c e (killedBy_cokernel_pairsMap g 𝓕 c) (poleValue I φ)
    obtain ⟨m₃, h₃, e'⟩ := exists_idealPowMap_comp_eq (I := I) (F := Q) _ _ hval
    refine ⟨m₃, h₂.trans h₃, idealPowMap I h₃ ≫ σ, hσ.idealPowMap_comp h₃, ?_⟩
    refine map_pushObs_eq _ hip (pairsFst g 𝓕) hS _ _ _ t ht (anConstHom X c) ?_
    have h₄ : (idealPowMap I h₃ ≫ σ) ≫ idealPowMap I h₁ ≫ φ =
        (idealPowMap I (h₂.trans h₃) ≫ idealPowMap I h₁) ≫ φ ≫ cst c Q := by
      rw [Category.assoc, e', ← Category.assoc, idealPowMap_comp, idealPowMap_comp]
    have h₅ := congrArg (fun a ↦ (analytification X).map a ≫ e.hom) h₄
    simp only [Functor.map_comp, analytification_map_cst, Category.assoc] at h₅
    simp only [Functor.map_comp, Category.assoc]
    rw [h₅, comp_smulEnd]
  -- so it becomes zero on a smaller power of `I`
  obtain ⟨m₄, h₄, hz₄⟩ := hD m₁ _ hz
  obtain ⟨χ, hχ⟩ := exists_lift_of_pushObs_eq_zero _ hip (pairsFst g 𝓕) _ _ t ht hz₄
  -- the cokernel of `(m, m') ↦ m` is algebraic and zero over `U`
  have hone : ∀ N : X.Modules, (∀ s : Γ(N, (I.support.compl : X.Opens)),
      (show Γ(X, (I.support.compl : X.Opens)) from poleValue I (powι I k)) • s = 0) →
        ∀ s : Γ(N, (I.support.compl : X.Opens)), s = 0 := fun N h s ↦ by
    have h' := h s
    have h1 : (show Γ(X, (I.support.compl : X.Opens)) from poleValue I (powι I k)) = 1 := rfl
    rwa [h1, one_smul] at h'
  have hcoh := isCoherent_idealPow I k
  have hne : powι I k ≠ 0 := by
    intro h
    have h0 : (show Γ(X, (I.support.compl : X.Opens)) from poleValue I (powι I k)) = 0 := by
      rw [h]
      rfl
    have h1 : (show Γ(X, (I.support.compl : X.Opens)) from poleValue I (powι I k)) = 1 := rfl
    have : Nonempty (I.support.compl : X.Opens) := ⟨⟨y, hy⟩⟩
    exact one_ne_zero (h1.symm.trans h0)
  have hcf : (cokernel (pairsFst g 𝓕)).IsFinitePresentation := isFinitePresentation_cokernel _
  obtain ⟨C, hC, ⟨eC⟩⟩ := isAlgebraic_of_killedBy hX (powι I k) hne (cokernel (pairsFst g 𝓕))
    (killedBy_cokernel_pairsFst g)
  have hCq : C.IsQuasicoherent := hC.isQuasicoherent
  have hC0 : ∀ s : Γ(C, (I.support.compl : X.Opens)), s = 0 := hone C fun s ↦
    smul_eq_zero_of_kills C _ ((killedBy_cokernel_pairsFst g
      (I.support.compl : X.Opens) (oneSection I k)).of_iso eC) s
  have hcm := isCoherent_idealPow I m₄
  obtain ⟨χ', hχ'⟩ := (bijective_analytification_map_of_isProper X (idealPow I m₄) C).2
    (χ ≫ eC.inv)
  obtain ⟨m₅, h₅, h0⟩ := exists_idealPowMap_comp_eq_zero (I := I) χ' (hC0 _)
  obtain ⟨l, hl⟩ := hχ _ ((analytification X).map (idealPowMap I h₅)) (by
    rw [← cancel_mono eC.inv, Category.assoc, ← hχ', ← Functor.map_comp, h0, zero_comp,
      Functor.map_zero])
  refine ⟨m₅, (h₁.trans h₄).trans h₅, l, hl.trans ?_⟩
  have h₆ : idealPowMap I ((h₁.trans h₄).trans h₅) ≫ φ =
      idealPowMap I h₅ ≫ idealPowMap I h₄ ≫ idealPowMap I h₁ ≫ φ := by
    rw [← Category.assoc (idealPowMap I h₄), idealPowMap_comp, ← Category.assoc, idealPowMap_comp]
  rw [h₆]
  simp only [Functor.map_comp, Category.assoc]

end AnalyticGluing

end SGA.SGA1.ExposeXII
