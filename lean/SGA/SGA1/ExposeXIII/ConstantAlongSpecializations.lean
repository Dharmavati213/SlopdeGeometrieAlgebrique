/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeXIII.LocalValues
import SGA.SGA1.ExposeXIII.ConstructibleGroupEmbedding
import SGA.SGA1.ExposeXIII.SpecializationSections
import SGA.SGA1.ExposeXIII.TameTorsorsNbhdFromBase

/-!
# Constructible sheaves that are constant along specializations (SGA 4 IX 2.11)

* `IsConstantAlongSpecializations`: the specialization maps of a sheaf of sets `A` on `S` are bijective.
* `IsEtaleLocallyConstructible`: `A` is constructible, locally for the étale topology on `S`.
* `isLocallyConstantFiniteSheaf_of_isConstantAlongSpecializations`: if both hold, `A` is locally constant with finite values.

The proof. Let `s̄` be a geometric point of `S`, `Spec 𝒪` the strict localization, and `E` the finite set of sections of `A` over `Spec 𝒪`.
These sections come from sections over an étale neighbourhood `V` of `s̄`. As the specialization maps are bijective, all the points of
`V` in the image of `Spec 𝒪` are good (`IsGoodAt`). On each stratum, the good points form an open and closed subset. The other points are
not in the image of `Spec 𝒪`, so they disappear in a smaller neighbourhood.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry Opposite TopologicalSpace IsLocalRing
open AlgebraicGeometry.Scheme (SectionMap etalePullback RestrictsBijectively ConstantValue IsConstructibleSheaf
  IsLocallyConstantFiniteSheaf)

-- See the comment in `SGA.Foundations.Etale.Functoriality`.
set_option backward.isDefEq.respectTransparency false

namespace SGA.SGA1.ExposeXIII

open SGA.SGA1.ExposeV

section Field

variable {Ω : Type u} [Field Ω] [IsSepClosed Ω]

/-- A locally constant sheaf with finite values on the spectrum of a separably closed field has finitely many sections. -/
lemma finite_sections_of_isLocallyConstantFiniteSheaf {B : Sheaf (Spec (.of Ω)).smallEtaleTopology (Type u)}
    (hB : IsLocallyConstantFiniteSheaf B) : Finite (B.obj.obj (op (Scheme.Etale.top (Spec (.of Ω))))) := by
  obtain ⟨W, e, _, w, hw, E, hE, ⟨i⟩⟩ := hB (closedPoint Ω)
  obtain ⟨σ, hσ, -⟩ := Scheme.exists_fac_of_etale_of_isSepClosed e (𝟙 (Spec (.of Ω))) w
    (Subsingleton.elim (α := ↥(Spec (.of Ω))) _ _)
  let i' : B ≅ (constantSheaf (Spec (.of Ω)).smallEtaleTopology (Type u)).obj E :=
    (etalePullbackIdIso B).symm ≪≫ eqToIso (by rw [← hσ]) ≪≫ ((Scheme.etalePullbackComp σ e).app B).symm ≪≫
      (etalePullback σ).mapIso i ≪≫ (Scheme.etalePullbackConstantSheafIso σ).app E
  obtain ⟨κ⟩ := Scheme.nonempty_constantValue i'.symm
  refine Finite.of_injective (fun x ↦ κ.val (W := Scheme.Etale.top (Spec (.of Ω))) x (closedPoint Ω)) fun x y h ↦ κ.ext fun z ↦ ?_
  rw [Subsingleton.elim (α := ↥(Spec (.of Ω))) z (closedPoint Ω)]
  exact h

end Field

section Def

variable {S : Scheme.{u}} (A : Sheaf S.smallEtaleTopology (Type u))

/-- The specialization maps of `A` are bijective: for every geometric point `s` of `S` and every geometric point `t` of the strict
localization `Spec 𝒪` at `s`, the sections of `A` over `Spec 𝒪` and the sections of its inverse image by `t` are the same. The first set is
the stalk of `A` at `s`, the second one is the stalk at the image of `t`. -/
def IsConstantAlongSpecializations : Prop :=
  ∀ (Ω : Type u) [Field Ω] [IsAlgClosed Ω] (s : Spec (.of Ω) ⟶ S) (K : Type u) [Field K] [IsAlgClosed K]
    (t : Spec (.of K) ⟶ Spec s.strictLocalization), RestrictsBijectively t ((etalePullback s.fromSpecStrictLocalization).obj A)

/-- A sheaf of sets is constructible locally for the étale topology: every point has an étale neighbourhood on which it is constructible. (In
SGA, constructible means: constructible on every affine open subset.) -/
def IsEtaleLocallyConstructible : Prop :=
  ∀ s : S, ∃ (S₁ : Scheme.{u}) (e : S₁ ⟶ S) (_ : Etale e), s ∈ Set.range e ∧ IsConstructibleSheaf ((etalePullback e).obj A)

end Def

section Main

variable {S : Scheme.{u}} {A : Sheaf S.smallEtaleTopology (Type u)} {Ω : Type u} [Field Ω] [IsSepClosed Ω] (ξ : Spec (.of Ω) ⟶ S)

/-- A section over the strict localization comes from an étale neighbourhood. -/
lemma exists_nbhd_app_eq (e₀ : ((etalePullback ξ.fromSpecStrictLocalization).obj A).obj.obj (op (Scheme.Etale.top (Spec ξ.strictLocalization)))) :
    ∃ (l : ξ.AffineEtaleNbhd) (y : A.obj.obj (op l.nbhd)), (sheafUnitMap ξ.fromSpecStrictLocalization A).app (W := l.nbhd)
      (V := Scheme.Etale.top (Spec ξ.strictLocalization)) (ξ.etaleNbhdHom l.nbhd l.point)
      ((ξ.etaleNbhdHom_comp_hom _ _).trans (Category.id_comp _).symm) y = e₀ := by
  let Λ := ξ.fromSpecStrictLocalization
  let top := Scheme.Etale.top (Spec ξ.strictLocalization)
  let c := ξ.toSpecStrictLocalization
  obtain ⟨V', a, W, k, hk, y, ⟨v', hv'⟩, hy⟩ := (isInverseImage_sheafUnitMap Λ A).exists_local top e₀ (closedPoint ξ.strictLocalization)
  have hV : Etale V'.hom := V'.prop
  have haV : a.left = V'.hom := (Category.comp_id _).symm.trans (MorphismProperty.Over.w a)
  have hcl : c (closedPoint Ω) = closedPoint ξ.strictLocalization := ξ.toSpecStrictLocalization_apply _
  obtain ⟨w, hw, -⟩ := Scheme.exists_fac_of_etale_of_isSepClosed V'.hom c v'
    (congr($haV.symm v').trans (hv'.trans (hcl.symm.trans (congrArg c (Subsingleton.elim (α := ↥(Spec (.of Ω))) _ _)))))
  obtain ⟨σ, hσ, hσw⟩ := Scheme.exists_lift_of_isStrictlyHenselian ξ.strictLocalizationToField (𝟙 (Spec ξ.strictLocalization)) V'.hom w
    (by rw [hw, Category.comp_id]; rfl)
  let s : top ⟶ V' := MorphismProperty.Over.homMk σ hσ
  have hs : s ≫ a = 𝟙 _ := (Scheme.Etale.isTerminalTop _).hom_ext _ _
  have hσk : (σ ≫ k) ≫ W.hom = Λ := by rw [Category.assoc, hk, reassoc_of% hσ]
  let pt : (Scheme.pointSmallEtale ξ).fiber.obj W := Over.homMk (c ≫ σ ≫ k) (by
    change (c ≫ σ ≫ k) ≫ W.hom = ξ
    rw [Category.assoc, hσk]
    exact ξ.toSpecStrictLocalization_fromSpecStrictLocalization)
  obtain ⟨l, ⟨φ⟩⟩ := ξ.exists_affineEtaleNbhdFunctor_hom ⟨W, pt⟩
  have h₁ : ξ.etaleNbhdHom l.nbhd l.point ≫ φ.1.left = σ ≫ k :=
    (ξ.etaleNbhdHom_naturality φ.1 l.point).trans ((congrArg (ξ.etaleNbhdHom W) φ.2).trans (ξ.etaleNbhdHom_eq (σ ≫ k) hσk rfl))
  have h₂ : (σ ≫ k) ≫ W.hom = top.hom ≫ Λ := hσk.trans (Category.id_comp _).symm
  refine ⟨l, A.obj.map φ.1.op y, ?_⟩
  refine ((sheafUnitMap Λ A).app_map (V := top) _ _ φ.1 (σ ≫ k) h₂ h₁ y).trans ?_
  refine ((sheafUnitMap Λ A).map_app k hk s (σ ≫ k) h₂ rfl y).symm.trans ?_
  rw [← hy, ← Functor.map_comp_apply, ← op_comp, hs, op_id, Functor.map_id_apply]

/-- Finitely many sections over the strict localization come from one étale neighbourhood, which maps to a given one. -/
lemma exists_nbhd_family_app_eq
    [Finite (((etalePullback ξ.fromSpecStrictLocalization).obj A).obj.obj (op (Scheme.Etale.top (Spec ξ.strictLocalization))))]
    (S₁ : S.Etale) (p₁ : (Scheme.pointSmallEtale ξ).fiber.obj S₁) :
    ∃ (l : ξ.AffineEtaleNbhd) (_ : l.nbhd ⟶ S₁)
      (x : ((etalePullback ξ.fromSpecStrictLocalization).obj A).obj.obj (op (Scheme.Etale.top (Spec ξ.strictLocalization))) →
        A.obj.obj (op l.nbhd)), ∀ e₀, (sheafUnitMap ξ.fromSpecStrictLocalization A).app (W := l.nbhd)
          (V := Scheme.Etale.top (Spec ξ.strictLocalization)) (ξ.etaleNbhdHom l.nbhd l.point)
          ((ξ.etaleNbhdHom_comp_hom _ _).trans (Category.id_comp _).symm) (x e₀) = e₀ := by
  classical
  let E := ((etalePullback ξ.fromSpecStrictLocalization).obj A).obj.obj (op (Scheme.Etale.top (Spec ξ.strictLocalization)))
  let _ : Fintype E := Fintype.ofFinite E
  choose k y hy using exists_nbhd_app_eq (A := A) ξ
  obtain ⟨l₀, ⟨φ₀⟩⟩ := ξ.exists_affineEtaleNbhdFunctor_hom ⟨S₁, p₁⟩
  obtain ⟨l, hl⟩ := IsCofiltered.inf_objs_exists (insert l₀ (Finset.univ.image k))
  obtain ⟨a₀⟩ := hl (Finset.mem_insert_self _ _)
  have ha (e₀ : E) : Nonempty (l ⟶ k e₀) := hl (Finset.mem_insert_of_mem (Finset.mem_image_of_mem k (Finset.mem_univ e₀)))
  let a (e₀ : E) : l ⟶ k e₀ := (ha e₀).some
  refine ⟨l, (ξ.affineEtaleNbhdFunctor.map a₀).1 ≫ φ₀.1, fun e₀ ↦ A.obj.map (ξ.affineEtaleNbhdFunctor.map (a e₀)).1.op (y e₀), fun e₀ ↦ ?_⟩
  refine Eq.trans ?_ (hy e₀)
  refine (sheafUnitMap ξ.fromSpecStrictLocalization A).app_map (V := Scheme.Etale.top (Spec ξ.strictLocalization)) _ _
    (ξ.affineEtaleNbhdFunctor.map (a e₀)).1 _ _ ?_ (y e₀)
  exact (ξ.etaleNbhdHom_naturality (ξ.affineEtaleNbhdFunctor.map (a e₀)).1 l.point).trans
    (congrArg (ξ.etaleNbhdHom (k e₀).nbhd) (ξ.affineEtaleNbhdFunctor.map (a e₀)).2)

/-- Let `T ⟶ S` be a map through `V`, and `x e₀` sections over `V` that represent the sections `e₀` over `T`. If `t` is a geometric point of
`T`, with the same sections as `T`, its image in `V` is good. -/
lemma isGoodAt_of_restrictsBijectively {T : Scheme.{u}} {Λ : T ⟶ S} {V : S.Etale} {k : T ⟶ V.left}
    (hk : k ≫ V.hom = (Scheme.Etale.top T).hom ≫ Λ)
    {x : ((etalePullback Λ).obj A).obj.obj (op (Scheme.Etale.top T)) → A.obj.obj (op V)}
    (hx : ∀ e₀, (sheafUnitMap Λ A).app (W := V) (V := Scheme.Etale.top T) k hk (x e₀) = e₀) {K : Type u} [Field K] [IsAlgClosed K]
    (t : Spec (.of K) ⟶ T) (ht : RestrictsBijectively t ((etalePullback Λ).obj A)) {p : V.left} (hp : (t ≫ k) (closedPoint K) = p) :
    IsGoodAt x p := by
  let B := (etalePullback Λ).obj A
  let Θ := (sheafUnitMap Λ A).comp (sheafUnitMap t B) (t ≫ Λ) rfl
  have H : Θ.IsInverseImage := (isInverseImage_sheafUnitMap Λ A).comp (isInverseImage_sheafUnitMap t B) (t ≫ Λ) rfl
  have htt : t ≫ (Scheme.Etale.top T).hom = (Scheme.Etale.top (Spec (.of K))).hom ≫ t :=
    (Category.comp_id t).trans (Category.id_comp t).symm
  have hτ : (t ≫ k) ≫ V.hom = (Scheme.Etale.top (Spec (.of K))).hom ≫ t ≫ Λ := by
    have h₁ : k ≫ V.hom = Λ := hk.trans (Category.id_comp Λ)
    rw [Category.assoc, h₁]
    exact (Category.id_comp _).symm
  have hb := (SectionMap.bijective_app_top_iff (isInverseImage_sheafUnitMap t B) htt).2 ht
  have h₁ (e₀) : Θ.app (W := V) (V := Scheme.Etale.top (Spec (.of K))) (t ≫ k) hτ (x e₀) =
      (sheafUnitMap t B).app (W := Scheme.Etale.top T) (V := Scheme.Etale.top (Spec (.of K))) t htt e₀ :=
    ((sheafUnitMap Λ A).comp_app (V := Scheme.Etale.top T) (N := Scheme.Etale.top (Spec (.of K))) (sheafUnitMap t B) (t ≫ Λ) rfl
      k hk t htt (t ≫ k) hτ rfl (x e₀)).trans (congrArg _ (hx e₀))
  have h₂ : Function.Bijective fun e₀ ↦ Θ.app (W := V) (V := Scheme.Etale.top (Spec (.of K))) (t ≫ k) hτ (x e₀) := by
    rw [funext h₁]
    exact hb
  exact isGoodAt_of_bijective H (t ≫ k) hτ h₂ hp

end Main

section Theorem

variable {S : Scheme.{u}} {A : Sheaf S.smallEtaleTopology (Type u)}

/-- Let `O ⟶ V` be quasi-compact and quasi-separated, such that no point of `O` goes to the image in `V` of the strict localization at `η`.
Then `O ×_V V'` is empty for some étale neighbourhood `V'` of `η`. -/
lemma exists_isEmpty_nbhd {V O : Scheme.{u}} (b : O ⟶ V) [QuasiCompact b] [QuasiSeparated b] {Ω : Type u} [Field Ω] [IsSepClosed Ω]
    (η : Spec (.of Ω) ⟶ V) (h : IsEmpty ↥(pullback η.fromSpecStrictLocalization b)) :
    ∃ l : η.AffineEtaleNbhd, IsEmpty ((η.affineEtaleNbhdPullbackDiagram b).obj l) := by
  by_contra hcon
  have hne (l : η.AffineEtaleNbhd) : Nonempty ((η.affineEtaleNbhdPullbackDiagram b).obj l) := by
    by_contra h₁
    exact hcon ⟨l, not_nonempty_iff.1 h₁⟩
  have h₂ : Nonempty (η.affineEtaleNbhdPullbackCone b).pt := Scheme.nonempty_of_isLimit _ _ (η.isLimitAffineEtaleNbhdPullbackCone b)
  exact h₂.elim h.elim

/-- **SGA 4 IX 2.11**: a sheaf of sets which is constructible, locally for the étale topology, and whose specialization maps are bijective, is
locally constant with finite values. -/
theorem isLocallyConstantFiniteSheaf_of_isConstantAlongSpecializations (hA : IsEtaleLocallyConstructible A)
    (hsp : IsConstantAlongSpecializations A) : IsLocallyConstantFiniteSheaf A := by
  classical
  intro s₀
  obtain ⟨S₁, e, he, ⟨s₁, hs₁⟩, hc⟩ := hA s₀
  let ξ := geometricPointAt S s₀
  have hξ : ξ.imagePoint = s₀ := imagePoint_geometricPointAt s₀
  obtain ⟨ξ₁, hξ₁, -⟩ := Scheme.exists_fac_of_etale_of_isSepClosed e ξ s₁ (hs₁.trans (hξ.symm.trans (ξ.apply_eq_imagePoint _).symm))
  let Λ := ξ.fromSpecStrictLocalization
  let B := (etalePullback Λ).obj A
  let E := B.obj.obj (op (Scheme.Etale.top (Spec ξ.strictLocalization)))
  let c := ξ.toSpecStrictLocalization
  have hcΛ : c ≫ Λ = ξ := ξ.toSpecStrictLocalization_fromSpecStrictLocalization
  -- the stalk is finite
  have hfin : Finite E := by
    have h₁ : IsLocallyConstantFiniteSheaf ((etalePullback c).obj B) :=
      (isLocallyConstantFiniteSheaf_etalePullback_of_isConstructibleSheaf hc _ ξ₁).of_iso (etalePullbackSquareIso (hξ₁.trans hcΛ.symm) A)
    have := finite_sections_of_isLocallyConstantFiniteSheaf h₁
    exact Finite.of_injective _ (hsp _ ξ _ c).1
  obtain ⟨l, r, x, hx⟩ := exists_nbhd_family_app_eq (A := A) ξ (Scheme.Etale.mk e) (Over.homMk ξ₁ hξ₁)
  let V : S.Etale := l.nbhd
  let q : V.left ⟶ S₁ := r.left
  have hq : q ≫ e = V.hom := MorphismProperty.Over.w r
  have hVe : Etale V.hom := V.prop
  have hqe : Etale q := by
    have h₁ : Etale (q ≫ e) := by rw [hq]; infer_instance
    exact Etale.of_comp q e
  have hVa : IsAffine V.left := inferInstanceAs (IsAffine l.nbhd.left)
  let η : Spec (.of _) ⟶ V.left := l.point.left
  have hη : η ≫ V.hom = ξ := Over.w l.point
  -- the good points
  have hgood {K : Type u} [Field K] [IsAlgClosed K] (t : Spec (.of K) ⟶ Spec η.strictLocalization) :
      IsGoodAt x ((t ≫ η.fromSpecStrictLocalization) (closedPoint K)) := by
    let σ : Spec η.strictLocalization ⟶ Spec ξ.strictLocalization :=
      V.hom.strictLocalizationMap η ≫ (Scheme.Hom.strictLocalizationIsoOfEq hη).hom
    have hσ : σ ≫ Λ = η.fromSpecStrictLocalization ≫ V.hom := by
      rw [Category.assoc, Scheme.Hom.strictLocalizationIsoOfEq_hom_fromSpecStrictLocalization,
        Scheme.Hom.strictLocalizationMap_fromSpecStrictLocalization]
    have hσc : η.toSpecStrictLocalization ≫ σ = c := by
      rw [← Category.assoc, Scheme.Hom.toSpecStrictLocalization_strictLocalizationMap,
        Scheme.Hom.toSpecStrictLocalization_strictLocalizationIsoOfEq_hom]
    have h₁ : σ ≫ ξ.etaleNbhdHom l.nbhd l.point = η.fromSpecStrictLocalization := by
      let V' : V.left.Etale := (Scheme.Etale.pullback V.hom).obj V
      let a : Spec η.strictLocalization ⟶ pullback V.hom V.hom := pullback.lift (σ ≫ ξ.etaleNbhdHom l.nbhd l.point)
        η.fromSpecStrictLocalization (by
          rw [Category.assoc, Scheme.Hom.etaleNbhdHom_comp_hom, hσ])
      let a' : Spec η.strictLocalization ⟶ pullback V.hom V.hom := pullback.lift η.fromSpecStrictLocalization η.fromSpecStrictLocalization rfl
      have haa : a = a' := by
        refine η.eq_of_comp_toSpecStrictLocalization (pullback.snd V.hom V.hom) (pullback.lift_snd _ _ _) (pullback.lift_snd _ _ _) ?_
        apply pullback.hom_ext
        · rw [Category.assoc, Category.assoc, pullback.lift_fst, pullback.lift_fst, reassoc_of% hσc,
            η.toSpecStrictLocalization_fromSpecStrictLocalization]
          exact ξ.toSpecStrictLocalization_etaleNbhdHom l.nbhd l.point
        · rw [Category.assoc, Category.assoc, pullback.lift_snd, pullback.lift_snd]
      have h₂ := congrArg (· ≫ pullback.fst V.hom V.hom) haa
      simpa only [a, a', pullback.lift_fst] using h₂
    refine isGoodAt_of_restrictsBijectively ((ξ.etaleNbhdHom_comp_hom _ _).trans (Category.id_comp _).symm) hx (t ≫ σ)
      (hsp _ ξ K (t ≫ σ)) ?_
    rw [Category.assoc, h₁]
  -- the strata
  obtain ⟨N, Z, i, hi, hic, -, hcov, hlc⟩ := hc
  have hstrat (j : Fin N) : ∃ l' : η.AffineEtaleNbhd, ∀ (p : ↥(pullback (i j) q)) (z : l'.nbhd.left),
      pullback.snd (i j) q p = l'.nbhd.hom z → IsGoodAt x (pullback.snd (i j) q p) := by
    have := hi j
    let P := pullback (i j) q
    let ρ : P ⟶ V.left := pullback.snd (i j) q
    let π : P ⟶ Z j := pullback.fst (i j) q
    have hπ : Etale π := inferInstance
    have hρ : ρ ≫ V.hom = π ≫ i j ≫ e := by
      rw [← hq, ← Category.assoc, ← pullback.condition, Category.assoc]
    have hZ : IsLocallyConstantFiniteSheaf ((etalePullback (i j ≫ e)).obj A) := (hlc j).of_iso ((Scheme.etalePullbackComp (i j) e).app A)
    have hcl : IsClopen {p : P | IsGoodAt x (ρ p)} := isClopen_isGoodAt hZ π ρ hρ
    let O : P.Opens := ⟨{p : P | IsGoodAt x (ρ p)}ᶜ, hcl.compl.2⟩
    let b : (O : Scheme.{u}) ⟶ V.left := O.ι ≫ ρ
    have hρi : IsImmersion ρ := inferInstance
    have hPc : CompactSpace P := by
      have h₁ : Set.range ρ = q ⁻¹' Set.range (i j) := Scheme.Pullback.range_snd (f := i j) (g := q)
      have h₂ : IsCompact (Set.range ρ) := by
        rw [h₁]
        exact isCompact_of_isConstructible (q.isConstructible_preimage (hic j))
      have h₃ : IsCompact (Set.univ : Set P) := by
        rw [ρ.isEmbedding.isCompact_iff, Set.image_univ]
        exact h₂
      exact ⟨h₃⟩
    have hOc : CompactSpace (O : Scheme.{u}) := isCompact_iff_compactSpace.1 (hcl.compl.1.isCompact : IsCompact (O : Set P))
    have hbc : QuasiCompact b := (HasAffineProperty.iff_of_isAffine (P := @QuasiCompact)).2 hOc
    have hbs : QuasiSeparated b := inferInstance
    have hempty : IsEmpty ↥(pullback η.fromSpecStrictLocalization b) := ⟨fun ω ↦ by
      let τ := geometricPointAt (pullback η.fromSpecStrictLocalization b) ω
      have hτ : τ (closedPoint _) = ω := (τ.apply_eq_imagePoint _).trans (imagePoint_geometricPointAt ω)
      have h₁ := hgood (τ ≫ pullback.fst η.fromSpecStrictLocalization b)
      rw [Category.assoc, pullback.condition, Scheme.Hom.comp_apply, hτ, Scheme.Hom.comp_apply] at h₁
      have h₂ := (pullback.snd η.fromSpecStrictLocalization b ω).2
      refine h₂ ?_
      rw [Scheme.Hom.comp_apply] at h₁
      exact h₁⟩
    obtain ⟨l', hl'⟩ := exists_isEmpty_nbhd b η hempty
    refine ⟨l', fun p z hpz ↦ ?_⟩
    by_contra hbad
    let o : (O : Scheme.{u}) := ⟨p, hbad⟩
    obtain ⟨y, -, -⟩ := Scheme.Pullback.exists_preimage_pullback (f := l'.nbhd.hom) (g := b) z o (by
      rw [Scheme.Hom.comp_apply]
      exact hpz.symm)
    exact hl'.elim y
  choose l' hl' using hstrat
  obtain ⟨m, hm⟩ := IsCofiltered.inf_objs_exists (Finset.univ.image l')
  have hmj (j : Fin N) : Nonempty (m ⟶ l' j) := hm (Finset.mem_image_of_mem l' (Finset.mem_univ j))
  let V' : Scheme.{u} := m.nbhd.left
  let v : V' ⟶ V.left := m.nbhd.hom
  have hv : Etale v := m.nbhd.prop
  have hall (p : V') : IsGoodAt x (v p) := by
    have h₁ : q (v p) ∈ ⋃ j, Set.range (i j) := hcov ▸ Set.mem_univ _
    obtain ⟨j, y, hy⟩ := Set.mem_iUnion.1 h₁
    obtain ⟨p', -, hp'⟩ := Scheme.Pullback.exists_preimage_pullback (f := i j) (g := q) y (v p) hy
    let a : m.nbhd ⟶ (l' j).nbhd := (η.affineEtaleNbhdFunctor.map (hmj j).some).1
    have ha : a.left ≫ (l' j).nbhd.hom = v := MorphismProperty.Over.w a
    have h₂ := hl' j p' (a.left p) (by
      rw [hp', ← ha]
      exact Scheme.Hom.comp_apply _ _ _)
    rwa [hp'] at h₂
  obtain ⟨iso⟩ := nonempty_iso_constantSheaf_of_forall_isGoodAt (x := x) (v := v ≫ V.hom)
    (MorphismProperty.Over.homMk v rfl : Scheme.Etale.mk (v ≫ V.hom) ⟶ V) hall
  refine ⟨V', v ≫ V.hom, inferInstance, m.point.left (closedPoint _), ?_, E, hfin, ⟨iso⟩⟩
  have h₁ : m.point.left ≫ v = η := Over.w m.point
  have h₂ : m.point.left ≫ v ≫ V.hom = ξ := by rw [reassoc_of% h₁, hη]
  refine (Scheme.Hom.comp_apply m.point.left (v ≫ V.hom) _).symm.trans ?_
  rw [h₂]
  exact (ξ.apply_eq_imagePoint _).trans hξ

end Theorem

end SGA.SGA1.ExposeXIII
