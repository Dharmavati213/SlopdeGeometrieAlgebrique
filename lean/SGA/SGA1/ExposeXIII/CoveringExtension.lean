/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.Etale.LocalAcyclicityComparison
import SGA.SGA1.ExposeXIII.GaloisQuotientTorsor
import SGA.SGA1.ExposeXIII.LocalValues
import SGA.SGA1.ExposeXIII.LocallyConstantSheaves
import SGA.SGA1.ExposeXIII.RigidTorsor
import SGA.SGA1.ExposeXIII.SectionsSpread
import SGA.SGA1.ExposeXIII.SheafFromBaseGeneral

/-!
# SGA 1, Exposé XIII, 4.7.4: how a Galois covering of an open part extends

Let `j : V ⟶ X` be a morphism, for instance the inclusion of an open part.

* `ExtendsConstantSections j`: for each `W` étale over `X`, the locally constant functions on `W ×_X V` with finitely many values extend uniquely to `W`. If `j` is
  the inclusion of an open part with complement `T`, this is the condition `prof ét_T(X) ≥ 2` of SGA 2 XIV 1.2.
* `bijective_comap_of_isPullback`: this condition passes to the base change along a flat, locally `0`-acyclic morphism.
* `exists_fEt_of_forall_section`: if `j` is an open immersion, and the Galois covering `Q` of `V` has a section over `W ×_X V` for some étale neighbourhood `W` of each
  point of `X`, then `Q` is the restriction of an étale covering of `X`.
* `exists_etale_section_of_hasSections`: such a `W` exists if `Q` is a sum of copies of the base over `V ×_X Spec 𝒪^{sh}`.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry Opposite PreGaloisCategory
open AlgebraicGeometry.Scheme (SectionMap ConstantValue etalePushforward etalePullback etaleRestrict etaleYoneda locConstGroup isSheaf_locConstGroup)

-- See the comment in `SGA.Foundations.Etale.Functoriality`.
set_option backward.isDefEq.respectTransparency false

namespace SGA.SGA1.ExposeXIII

section Definition

variable {X V : Scheme.{u}} (j : V ⟶ X)

/-- The restriction of locally constant functions from `W` to `W ×_X V`, for `W` étale over `X`. -/
noncomputable def constantRestrict (E : Type u) (W : X.Etale) (d : LocallyConstant W.left E) :
    LocallyConstant ((Scheme.Etale.pullback j).obj W).left E :=
  d.comap ⟨pullback.fst W.hom j, (pullback.fst W.hom j).continuous⟩

/-- **SGA 2 XIV 1.2, `prof ét_T(X) ≥ 2`**, if `j` is the inclusion of an open part with complement `T`: for each `W` étale over `X`, the locally constant functions on
`W ×_X V` with values in a finite set extend uniquely to `W`. -/
def ExtendsConstantSections : Prop :=
  ∀ (E : Type u) [Finite E] (W : X.Etale), Function.Bijective (constantRestrict j E W)

variable {j}

lemma constantRestrict_apply {E : Type u} {W : X.Etale} (d : LocallyConstant W.left E) (z : ((Scheme.Etale.pullback j).obj W).left) :
    constantRestrict j E W d z = d (pullback.fst W.hom j z) := rfl

lemma constantRestrict_eq_app (C : Type u) [Group C] (W : X.Etale) (d : LocallyConstant W.left C) :
    constantRestrict j C W d = (lcMap C j).app (W := W) (V := (Scheme.Etale.pullback j).obj W) (pullback.fst W.hom j) pullback.condition d := rfl

/-- Restriction to a scheme étale over `W`, then to the part over `V`. -/
lemma constantRestrict_comap {E : Type u} {W W' : X.Etale} (b : W' ⟶ W) (d : LocallyConstant W.left E) (z : ((Scheme.Etale.pullback j).obj W').left) :
    constantRestrict j E W' (d.comap ⟨b.left, b.left.continuous⟩) z = constantRestrict j E W d (((Scheme.Etale.pullback j).map b).left z) := by
  have h₁ : ((Scheme.Etale.pullback j).map b).left ≫ pullback.fst W.hom j = pullback.fst W'.hom j ≫ b.left := Scheme.Etale.pullback_map_left_fst j b
  change d (b.left (pullback.fst W'.hom j z)) = d (pullback.fst W.hom j (((Scheme.Etale.pullback j).map b).left z))
  congr 1
  exact (Scheme.Hom.comp_apply _ _ z).symm.trans ((congr($h₁ z)).symm.trans (Scheme.Hom.comp_apply _ _ z))

/-- If the locally constant functions with values in a set with two elements are determined by their restriction, then `W ×_X V` is not empty, for `W` not empty. -/
lemma nonempty_of_injective_constantRestrict {E : Type u} [Nontrivial E] {W : X.Etale} (h : Function.Injective (constantRestrict j E W)) (w : W.left) :
    Nonempty ((Scheme.Etale.pullback j).obj W).left := by
  by_contra hne
  obtain ⟨e, e', hee⟩ := exists_pair_ne E
  refine hee ?_
  have h₁ : LocallyConstant.const W.left e = LocallyConstant.const W.left e' := h (LocallyConstant.ext fun z ↦ (hne ⟨z⟩).elim)
  exact congrArg (fun d : LocallyConstant W.left E ↦ d w) h₁

/-- A condition near each point is enough: locally constant functions on `W ×_X V` which extend near each point of `W`, and uniquely, extend to `W`. -/
lemma exists_constantRestrict_eq {E : Type u} (hinj : ∀ W : X.Etale, Function.Injective (constantRestrict j E W)) {W : X.Etale}
    (d : LocallyConstant ((Scheme.Etale.pullback j).obj W).left E)
    (hd : ∀ w : W.left, ∃ (N : X.Etale) (b : N ⟶ W) (e : LocallyConstant N.left E), w ∈ Set.range b.left ∧
      ∀ z, constantRestrict j E N e z = d (((Scheme.Etale.pullback j).map b).left z)) : ∃ e, constantRestrict j E W e = d := by
  choose N b e hb he using hd
  choose n hn using hb
  -- the values do not depend on the choices
  have hval {M : X.Etale} (c : M ⟶ W) (r : LocallyConstant M.left E) (hr : ∀ z, constantRestrict j E M r z = d (((Scheme.Etale.pullback j).map c).left z))
      (m : M.left) (w : W.left) (hm : c.left m = w) : r m = e w (n w) := by
    obtain ⟨Z, p, q, z, hpq, hp, hq⟩ := Scheme.Etale.exists_fibreProd_of_left_eq c (b w) m (n w) (hm.trans (hn w).symm)
    have h₁ : r.comap ⟨p.left, p.left.continuous⟩ = (e w).comap ⟨q.left, q.left.continuous⟩ := by
      refine hinj Z (LocallyConstant.ext fun y ↦ ?_)
      rw [constantRestrict_comap, constantRestrict_comap, hr, he]
      have h₂ : ((Scheme.Etale.pullback j).map p).left ≫ ((Scheme.Etale.pullback j).map c).left =
          ((Scheme.Etale.pullback j).map q).left ≫ ((Scheme.Etale.pullback j).map (b w)).left := by
        have h₃ := congrArg (fun r : Z ⟶ W ↦ ((Scheme.Etale.pullback j).map r).left) hpq
        simp only [Functor.map_comp] at h₃
        exact h₃
      exact congrArg d ((Scheme.Hom.comp_apply _ _ y).symm.trans (congr($h₂ y).trans (Scheme.Hom.comp_apply _ _ y)))
    have h₂ : r (p.left z) = e w (q.left z) := congrArg (fun s : LocallyConstant Z.left E ↦ s z) h₁
    rwa [hp, hq] at h₂
  let F : W.left → E := fun w ↦ e w (n w)
  have hF : IsLocallyConstant F := by
    rw [IsLocallyConstant.iff_exists_open]
    intro w
    obtain ⟨O, hO, hvO, hOc⟩ := (IsLocallyConstant.iff_exists_open _).1 (e w).isLocallyConstant (n w)
    have hbe : Etale (b w).left := etale_left (b w)
    refine ⟨(b w).left '' O, (b w).left.isOpenMap O hO, ⟨n w, hvO, hn w⟩, ?_⟩
    rintro _ ⟨y, hy, rfl⟩
    change e _ _ = e w (n w)
    rw [← hval (b w) (e w) (he w) y _ rfl]
    exact hOc y hy
  refine ⟨⟨F, hF⟩, LocallyConstant.ext fun z ↦ ?_⟩
  let w := pullback.fst W.hom j z
  have hbw : Etale (b w).left := etale_left (b w)
  -- a point of the neighbourhood over `z`
  have hsq : IsPullback ((Scheme.Etale.pullback j).map (b w)).left (pullback.fst (N w).hom j) (pullback.fst W.hom j) (b w).left := by
    refine IsPullback.of_right (h₁₂ := pullback.snd W.hom j) (h₂₂ := W.hom) (v₁₃ := j) ?_ (Scheme.Etale.pullback_map_left_fst j (b w))
      (IsPullback.of_hasPullback W.hom j).flip
    have h₁ : ((Scheme.Etale.pullback j).map (b w)).left ≫ pullback.snd W.hom j = pullback.snd (N w).hom j := MorphismProperty.Over.w _
    rw [h₁, MorphismProperty.Over.w (b w)]
    exact (IsPullback.of_hasPullback (N w).hom j).flip
  obtain ⟨z', hz', hz'n⟩ := Scheme.exists_preimage_of_isPullback hsq z (n w) (hn w).symm
  have h₂ := he w z'
  rw [hz'] at h₂
  rw [← h₂]
  exact congrArg (e w) hz'n.symm

end Definition

section BaseChange

variable {X S U XU : Scheme.{u}} {i : U ⟶ S} {f : X ⟶ S} {j : XU ⟶ X} {fU : XU ⟶ U} (hsq : IsPullback fU j i f) (C : Type u) [Group C]

include hsq in
/-- The unique extension of locally constant functions passes to the base change along a flat, locally `0`-acyclic morphism. Compare SGA 2 XIV 1.13, 1.18. -/
theorem bijective_constantRestrict_of_isPullback [QuasiCompact i] [QuasiSeparated i] [Flat f] (hf : f.IsLocallyZeroAcyclic)
    (h : ∀ W : S.Etale, Function.Bijective (constantRestrict i C W)) (W : X.Etale) : Function.Bijective (constantRestrict j C W) := by
  have hiso : IsIso ((Scheme.etaleBaseChangeMap hsq.w).app (groupSheaf (isSheaf_locConstGroup U C))) :=
    Scheme.isIso_etaleBaseChangeMap_of_flat_of_isLocallyZeroAcyclic hsq hf _
  have HΦ := SectionMap.IsInverseImage.pushSquare (A := groupSheaf (isSheaf_locConstGroup U C)) (A' := groupSheaf (isSheaf_locConstGroup XU C))
    (isInverseImage_lcMap C fU) hsq.w
  -- the maps of sections
  have happ {N : S.Etale} {M : X.Etale} (k : M.left ⟶ N.left) (hk : k ≫ N.hom = M.hom ≫ f) (d : LocallyConstant N.left C) :
      ((lcMap C fU).pushSquare hsq.w).app k hk (constantRestrict i C N d) = constantRestrict j C M (d.comap ⟨k, k.continuous⟩) := by
    refine LocallyConstant.ext fun z ↦ ?_
    have h₁ : SectionMap.directImageMap hsq.w k hk ≫ pullback.fst N.hom i = pullback.fst M.hom j ≫ k := SectionMap.directImageMap_fst hsq.w k hk
    change d (pullback.fst N.hom i (SectionMap.directImageMap hsq.w k hk z)) = d (k (pullback.fst M.hom j z))
    exact congrArg d ((Scheme.Hom.comp_apply _ _ z).symm.trans (congr($h₁ z).trans (Scheme.Hom.comp_apply _ _ z)))
  have hinj (W : X.Etale) : Function.Injective (constantRestrict j C W) := by
    intro d d' hdd
    refine LocallyConstant.ext fun w ↦ ?_
    -- near `w` the two functions are constant
    let O : W.left.Opens := ⟨d ⁻¹' {d w} ∩ d' ⁻¹' {d' w}, (d.isLocallyConstant _).inter (d'.isLocallyConstant _)⟩
    let W₁ := openEtale W O
    let b : W₁ ⟶ W := openEtaleι W O
    obtain ⟨w₁, hw₁⟩ := mem_range_openEtaleι W O (show w ∈ O from ⟨rfl, rfl⟩)
    let k : W₁.left ⟶ (Scheme.Etale.top S).left := W₁.hom ≫ f
    have hk : k ≫ (Scheme.Etale.top S).hom = W₁.hom ≫ f := Category.comp_id _
    have hc (c : C) : ((lcMap C fU).pushSquare hsq.w).app k hk (constantRestrict i C (Scheme.Etale.top S) (LocallyConstant.const _ c)) =
        constantRestrict j C W₁ (LocallyConstant.const _ c) := happ k hk _
    have heq : ((lcMap C fU).pushSquare hsq.w).app k hk (constantRestrict i C (Scheme.Etale.top S) (LocallyConstant.const _ (d w))) =
        ((lcMap C fU).pushSquare hsq.w).app k hk (constantRestrict i C (Scheme.Etale.top S) (LocallyConstant.const _ (d' w))) := by
      rw [hc, hc]
      refine LocallyConstant.ext fun z ↦ ?_
      have h₁ : constantRestrict j C W₁ (d.comap ⟨b.left, b.left.continuous⟩) z = constantRestrict j C W₁ (d'.comap ⟨b.left, b.left.continuous⟩) z := by
        rw [constantRestrict_comap, constantRestrict_comap, hdd]
      have h₂ : d (b.left (pullback.fst W₁.hom j z)) = d w := (openEtaleι_mem W O _).1
      have h₃ : d' (b.left (pullback.fst W₁.hom j z)) = d' w := (openEtaleι_mem W O _).2
      exact h₂.symm.trans (h₁.trans h₃)
    obtain ⟨N, c, m, -, hm⟩ := HΦ.eq_local (Scheme.Etale.top S) _ _ W₁ k hk heq w₁
    have h₁ : constantRestrict i C N (LocallyConstant.const _ (d w)) = constantRestrict i C N (LocallyConstant.const _ (d' w)) := hm
    exact congrArg (fun r : LocallyConstant N.left C ↦ r m) ((h N).1 h₁)
  refine ⟨hinj W, fun d ↦ exists_constantRestrict_eq hinj d fun w ↦ ?_⟩
  obtain ⟨M, b, N, k, hk, x, hw, hx⟩ := HΦ.exists_local W d w
  obtain ⟨y, rfl⟩ := (h N).2 x
  refine ⟨M, b, y.comap ⟨k, k.continuous⟩, hw, fun z ↦ ?_⟩
  rw [← happ k hk y]
  exact (congrArg (fun r : LocallyConstant ((Scheme.Etale.pullback j).obj M).left C ↦ r z) hx).symm

end BaseChange

section Extension

variable {X V : Scheme.{u}} {j : V ⟶ X}

/-- An étale scheme over `W`, as an étale scheme over `X` with a map to `W`. -/
noncomputable def etaleMapProj (W : X.Etale) [Etale W.hom] (N : W.left.Etale) : (Scheme.Etale.map W.hom).obj N ⟶ W :=
  MorphismProperty.Over.homMk N.hom rfl

/-- Suppose that the locally constant functions on the parts over `V` extend uniquely. If a torsor on `V` under a constant group has a section over `W ×_X V`, its direct
image is constant on `W`. -/
theorem nonempty_constantValue_of_section {C : Type u} [Group C] (h : ∀ W : X.Etale, Function.Bijective (constantRestrict j C W))
    (R : Torsor V.smallEtaleTopology (locConstGroup V C)) (W : X.Etale) [Etale W.hom] (s : R.obj.obj (op ((Scheme.Etale.pullback j).obj W))) :
    Nonempty (ConstantValue ((etaleRestrict W.hom).obj ((etalePushforward j).obj R.toSheaf)) C) := by
  let P (N : W.left.Etale) : V.Etale := (Scheme.Etale.pullback j).obj ((Scheme.Etale.map W.hom).obj N)
  let Pm {N N' : W.left.Etale} (a : N' ⟶ N) : P N' ⟶ P N := (Scheme.Etale.pullback j).map ((Scheme.Etale.map W.hom).map a)
  let t (N : W.left.Etale) : R.obj.obj (op (P N)) := R.obj.map ((Scheme.Etale.pullback j).map (etaleMapProj W N)).op s
  have ht {N N' : W.left.Etale} (a : N' ⟶ N) : R.obj.map (Pm a).op (t N) = t N' := by
    have h₁ : (Scheme.Etale.map W.hom).map a ≫ etaleMapProj W N = etaleMapProj W N' := MorphismProperty.Over.Hom.ext (MorphismProperty.Over.w a)
    change R.obj.map _ (R.obj.map _ s) = R.obj.map _ s
    rw [← Functor.map_comp_apply, ← op_comp]
    change R.obj.map ((Scheme.Etale.pullback j).map ((Scheme.Etale.map W.hom).map a) ≫ (Scheme.Etale.pullback j).map (etaleMapProj W N)).op s = _
    rw [← Functor.map_comp, h₁]
  let κ (N : W.left.Etale) (c : C) : (locConstGroup V C).obj (op (P N)) := LocallyConstant.const _ c
  refine ⟨{ γ := fun N c ↦ (κ N c • t N : R.obj.obj (op (P N)))
            map_γ := fun {N N'} a c ↦ ?_
            exists_local := fun N x n ↦ ?_
            γ_injective := fun N n c c' hcc ↦ ?_ }⟩
  · refine (R.map_smul' (Pm a).op (κ N c) (t N)).trans ?_
    rw [ht]
    rfl
  · let x' : R.obj.obj (op (P N)) := x
    let d : LocallyConstant (P N).left C := R.diff (t N) x'
    obtain ⟨e, he⟩ := (h ((Scheme.Etale.map W.hom).obj N)).2 d
    let e' : LocallyConstant N.left C := e
    let O : N.left.Opens := ⟨e' ⁻¹' {e' n}, e'.isLocallyConstant _⟩
    refine ⟨openEtale N O, openEtaleι N O, e' n, mem_range_openEtaleι N O (show n ∈ O from rfl), ?_⟩
    have h₁ : x' = (show (locConstGroup V C).obj (op (P N)) from d) • t N := (R.diff_smul (t N) x').symm
    change R.obj.map (Pm (openEtaleι N O)).op x' = κ _ (e' n) • t _
    rw [h₁, R.map_smul', ht]
    congr 1
    refine LocallyConstant.ext fun z ↦ ?_
    change d ((Pm (openEtaleι N O)).left z) = e' n
    have h₂ : d ((Pm (openEtaleι N O)).left z) = e (pullback.fst _ j ((Pm (openEtaleι N O)).left z)) := by
      rw [← he]
      rfl
    have h₃ : (Pm (openEtaleι N O)).left ≫ pullback.fst ((Scheme.Etale.map W.hom).obj N).hom j = pullback.fst _ j ≫ (openEtaleι N O).left :=
      Scheme.Etale.pullback_map_left_fst j _
    rw [h₂]
    have h₄ : pullback.fst ((Scheme.Etale.map W.hom).obj N).hom j ((Pm (openEtaleι N O)).left z) = (openEtaleι N O).left (pullback.fst _ j z) :=
      (Scheme.Hom.comp_apply _ _ z).symm.trans (congr($h₃ z).trans (Scheme.Hom.comp_apply _ _ z))
    exact (congrArg e' h₄).trans (openEtaleι_mem N O _)
  · by_contra hne
    have : Nontrivial C := ⟨c, c', hne⟩
    obtain ⟨z⟩ := nonempty_of_injective_constantRestrict (h ((Scheme.Etale.map W.hom).obj N)).1 n
    have h₁ : κ N c = κ N c' := R.smul_left_injective (t N) hcc
    exact hne (congrArg (fun r : LocallyConstant (P N).left C ↦ r z) h₁)

/-- The part over `V` of a scheme étale over `V`, for a monomorphism `V ⟶ X`. -/
noncomputable def etalePullbackMap [Mono j] [Etale j] (N : V.Etale) : (Scheme.Etale.pullback j).obj ((Scheme.Etale.map j).obj N) ⟶ N :=
  MorphismProperty.Over.homMk (pullback.fst (N.hom ≫ j) j) (by
    rw [← cancel_mono j, Category.assoc]
    exact pullback.condition)

instance [Mono j] [Etale j] (N : V.Etale) : IsIso (etalePullbackMap (j := j) N) := by
  let σ : N ⟶ (Scheme.Etale.pullback j).obj ((Scheme.Etale.map j).obj N) :=
    MorphismProperty.Over.homMk (pullback.lift (𝟙 _) N.hom (Category.id_comp _)) (pullback.lift_snd _ _ _)
  have h₁ : σ ≫ etalePullbackMap N = 𝟙 N := MorphismProperty.Over.Hom.ext (pullback.lift_fst _ _ _)
  have h₂ : etalePullbackMap N ≫ σ = 𝟙 _ := by
    refine MorphismProperty.Over.Hom.ext (pullback.hom_ext ?_ ?_)
    · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pullback.lift_fst _ _ _)).trans ?_)
      exact (Category.comp_id _).trans (Category.id_comp _).symm
    · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pullback.lift_snd _ _ _)).trans ?_)
      exact (MorphismProperty.Over.w (etalePullbackMap (j := j) N)).trans (Category.id_comp _).symm
  exact ⟨σ, h₂, h₁⟩

/-- **Extension of a Galois covering**: let `j : V ⟶ X` be an open immersion, such that the locally constant functions on the parts over `V` extend uniquely. If the Galois
covering `Q` of `V` has a section over `W ×_X V` for an étale neighbourhood `W` of each point of `X`, then `Q` is the restriction of an étale covering of `X`. -/
theorem exists_fEt_of_forall_section [ConnectedSpace V] [Mono j] [Etale j] (Q : FEt V) [IsGalois Q]
    (h : ∀ W : X.Etale, Function.Bijective (constantRestrict j (Aut Q) W))
    (hs : ∀ x : X, ∃ (W : X.Etale) (w : W.left), W.hom w = x ∧ Nonempty ((Scheme.Etale.pullback j).obj W ⟶ fEtObj Q)) :
    ∃ E : FEt X, Nonempty ((ExposeV.FEt.pullback j).obj E ≅ Q) := by
  let R := galoisTorsor Q
  have hfin : Finite (Aut Q) := inferInstance
  let F := (etalePushforward j).obj R.toSheaf
  have hF : Scheme.IsLocallyConstantFiniteSheaf F := by
    intro x
    obtain ⟨W, w, hw, ⟨s⟩⟩ := hs x
    have hW : Etale W.hom := W.prop
    obtain ⟨κ⟩ := nonempty_constantValue_of_section h R W s
    obtain ⟨i⟩ := nonempty_iso_of_constantValue κ
    exact ⟨W.left, W.hom, hW, w, hw, Aut Q, hfin, ⟨(Scheme.etalePullbackIsoRestrict W.hom).app F ≪≫ i⟩⟩
  obtain ⟨E₀, hE₀, ⟨i⟩⟩ := exists_etaleYoneda_iso hF
  have hE₀e : Etale E₀.hom := E₀.prop
  let g : (Scheme.Etale.pullback j).obj E₀ ⟶ fEtObj Q := i.hom.hom.app (op E₀) (𝟙 E₀)
  have hg {N : X.Etale} (b : N ⟶ E₀) : (Scheme.Etale.pullback j).map b ≫ g = i.hom.hom.app (op N) b := by
    have h₁ := NatTrans.naturality_apply i.hom.hom b.op (𝟙 E₀)
    have h₂ : ((etaleYoneda X).obj E₀).obj.map b.op (𝟙 E₀) = b := Category.comp_id b
    rw [h₂] at h₁
    exact h₁.symm
  have hgi : IsIso g := by
    rw [isIso_iff_yoneda_map_bijective]
    intro N
    -- maps to the base change are maps to `E₀`
    let β (b : N ⟶ (Scheme.Etale.pullback j).obj E₀) : (Scheme.Etale.map j).obj N ⟶ E₀ := MorphismProperty.Over.homMk (b.left ≫ pullback.fst E₀.hom j) (by
      have h₁ : b.left ≫ pullback.snd E₀.hom j = N.hom := MorphismProperty.Over.w b
      rw [Category.assoc, pullback.condition, reassoc_of% h₁]
      rfl)
    have hβ : Function.Bijective β := by
      refine ⟨fun b b' hbb ↦ Scheme.Etale.toPullback_hom_ext (congrArg (fun r ↦ r.left) hbb), fun c ↦ ?_⟩
      have hc : c.left ≫ E₀.hom = N.hom ≫ j := MorphismProperty.Over.w c
      exact ⟨Scheme.Etale.toPullback c.left hc, MorphismProperty.Over.Hom.ext (Scheme.Etale.toPullback_left_fst (m := j) (V := N) c.left hc)⟩
    have hβp (b : N ⟶ (Scheme.Etale.pullback j).obj E₀) : (Scheme.Etale.pullback j).map (β b) = etalePullbackMap N ≫ b := by
      refine Scheme.Etale.toPullback_hom_ext ?_
      refine (Scheme.Etale.pullback_map_left_fst j (β b)).trans ?_
      exact (Category.assoc _ _ _).symm
    have key : (fun b : N ⟶ (Scheme.Etale.pullback j).obj E₀ ↦ etalePullbackMap (j := j) N ≫ b ≫ g) = fun b ↦ i.hom.hom.app (op ((Scheme.Etale.map j).obj N)) (β b) := by
      funext b
      rw [← hg, hβp, Category.assoc]
    have hbi : Function.Bijective fun b : N ⟶ (Scheme.Etale.pullback j).obj E₀ ↦ etalePullbackMap (j := j) N ≫ b ≫ g := by
      rw [key]
      exact (Scheme.RestrictsBijectively.bijective_hom_app i _).comp hβ
    refine ⟨fun b b' hbb ↦ hbi.1 (congrArg (etalePullbackMap N ≫ ·) hbb), fun c ↦ ?_⟩
    obtain ⟨b, hb⟩ := hbi.2 (etalePullbackMap N ≫ c)
    exact ⟨b, (cancel_epi (etalePullbackMap (j := j) N)).1 hb⟩
  let E : FEt X := MorphismProperty.Over.mk ⊤ E₀.hom ⟨hE₀, hE₀e⟩
  let l : pullback E₀.hom j ≅ Q.left := ⟨g.left, (inv g).left, congrArg (fun r ↦ r.left) (IsIso.hom_inv_id g), congrArg (fun r ↦ r.left) (IsIso.inv_hom_id g)⟩
  exact ⟨E, ⟨MorphismProperty.Over.isoMk l (MorphismProperty.Over.w g)⟩⟩

/-- A covering of `V` which is a sum of copies of the base over `V ×_X Spec 𝒪^{sh}` has a section over `W ×_X V`, for an étale neighbourhood `W` of the point. -/
theorem exists_etale_section_of_hasSections [QuasiCompact j] [QuasiSeparated j] [ConnectedSpace V] (Q : FEt V) [IsConnected Q]
    (hne : ∀ W : X.Etale, W.left → Nonempty ((Scheme.Etale.pullback j).obj W).left) {Ω : Type u} [Field Ω] [IsSepClosed Ω] (ξ : Spec (.of Ω) ⟶ X)
    (h : HasSections (pullback.snd Q.hom (pullback.snd ξ.fromSpecStrictLocalization j))) :
    ∃ (W : X.Etale) (w : W.left), W.hom w = ξ.imagePoint ∧ Nonempty ((Scheme.Etale.pullback j).obj W ⟶ fEtObj Q) := by
  have hQ₁ : IsFinite Q.hom := Q.prop.1
  have hQ₂ : Etale Q.hom := Q.prop.2
  obtain ⟨l, hl⟩ := exists_hasSections_of_strictLocalization j Q.hom ξ h
  obtain ⟨w, hw⟩ : ∃ w : l.nbhd.left, l.nbhd.hom w = ξ.imagePoint := by
    have h₁ : l.point.left ≫ l.nbhd.hom = ξ := Over.w l.point
    refine ⟨l.point.left (IsLocalRing.closedPoint Ω), ?_⟩
    rw [← ξ.apply_eq_imagePoint (IsLocalRing.closedPoint Ω)]
    exact (Scheme.Hom.comp_apply _ _ _).symm.trans congr($h₁ _)
  refine ⟨l.nbhd, w, hw, ?_⟩
  obtain ⟨z⟩ := hne l.nbhd w
  -- the section
  have hconn : ConnectedSpace Q.left := ExposeV.FEt.connectedSpace_of_isConnected Q
  have hsurj : Surjective Q.hom := ⟨Set.range_eq_univ.1 (ExposeV.FEt.range_eq_univ Q)⟩
  let z' : ↥(pullback l.nbhd.hom j : Scheme.{u}) := z
  obtain ⟨q, hq⟩ := hsurj.surj (pullback.snd l.nbhd.hom j z')
  obtain ⟨y, -⟩ := Scheme.Pullback.exists_preimage_pullback (f := Q.hom) (g := nbhdSnd j l) q z' hq
  obtain ⟨σ, hσ, -⟩ := hl y
  exact ⟨MorphismProperty.Over.homMk (σ ≫ pullback.fst Q.hom (nbhdSnd j l)) (by
    refine (Category.assoc _ _ _).trans ((congrArg (σ ≫ ·) pullback.condition).trans ?_)
    rw [reassoc_of% hσ]
    rfl)⟩

end Extension

end SGA.SGA1.ExposeXIII
