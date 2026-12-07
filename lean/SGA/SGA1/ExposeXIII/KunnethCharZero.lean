/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeXIII.KunnethFiniteType

/-!
# SGA 1, Exposé XIII, 4.6 in characteristic `0`

Let `k` be an algebraically closed field of characteristic `0`.

* `bijective_map_prod_of_locallyOfFiniteType`: `π₁(X × Y) = π₁(X) × π₁(Y)` for `X` connected and quasi-compact, and `Y` connected and of finite type.
* `invarianceCharZeroStatement`: for `X` connected, quasi-compact and quasi-separated, `π₁(X ⊗ k') = π₁(X)` for every algebraically closed field `k' ⊇ k`.
* `bijective_map_prod_spec`: the formula for `X` connected, quasi-compact and quasi-separated, and `Y` connected and affine.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry PreGaloisCategory TopologicalSpace

-- See the comment in `SGA.Foundations.Etale.Functoriality`.
set_option backward.isDefEq.respectTransparency false

namespace SGA.SGA1.ExposeXIII

open SGA.SGA1.ExposeV (finiteEtaleHom)

section Family

/-- The sum of a finite family of universally closed morphisms which cover `X` is universally submersive. -/
lemma universallySubmersive_sigmaDesc {X : Scheme.{u}} {I : Type u} [Finite I] {Xi : I → Scheme.{u}} (p : ∀ i, Xi i ⟶ X) [∀ i, UniversallyClosed (p i)]
    (hs : ∀ x : X, ∃ i, x ∈ Set.range (p i)) : ExposeIX.UniversallySubmersive (Sigma.desc p) := by
  have hsurj : Surjective (Sigma.desc p) := ⟨fun x ↦ by
    obtain ⟨i, y, hy⟩ := hs x
    refine ⟨Sigma.ι Xi i y, ?_⟩
    rw [← Scheme.Hom.comp_apply, Sigma.ι_desc, hy]⟩
  have hcl : UniversallyClosed (Sigma.desc p) := by
    have hcov : ⨆ i, (Sigma.ι Xi i).opensRange = ⊤ := (sigmaOpenCover Xi).iSup_opensRange
    have (i : I) : UniversallyClosed ((Sigma.ι Xi i).opensRange.ι ≫ Sigma.desc p) := by
      have h₁ : (Sigma.ι Xi i).opensRange.ι ≫ Sigma.desc p = (Sigma.ι Xi i).isoOpensRange.inv ≫ p i := by
        rw [← Scheme.Hom.isoOpensRange_inv_comp, Category.assoc, Sigma.ι_desc]
      rw [h₁]
      infer_instance
    exact ExposeIX.universallyClosed_of_iSup_eq_top _ _ hcov
  infer_instance

/-- The sum of an open covering is universally submersive. -/
lemma universallySubmersive_sigmaDesc_openCover {X : Scheme.{u}} (𝒰 : X.OpenCover) {I : Type u} (f : I → 𝒰.I₀) (hf : Function.Surjective f) :
    ExposeIX.UniversallySubmersive (Sigma.desc fun i ↦ 𝒰.f (f i)) := by
  have hsurj : Surjective (Sigma.desc fun i ↦ 𝒰.f (f i)) := ⟨fun x ↦ by
    obtain ⟨j, y, hy⟩ := 𝒰.exists_eq x
    obtain ⟨i, rfl⟩ := hf j
    refine ⟨Sigma.ι (fun i ↦ 𝒰.X (f i)) i y, ?_⟩
    rw [← Scheme.Hom.comp_apply, Sigma.ι_desc, hy]⟩
  have hopen : UniversallyOpen (Sigma.desc fun i ↦ 𝒰.f (f i)) := IsZariskiLocalAtSource.sigmaDesc fun i ↦ inferInstance
  infer_instance

/-- A scheme of finite type over a perfect field is covered by finitely many normal connected schemes, finite over it. -/
theorem exists_normal_family {k : Type u} [Field k] [PerfectField k] {X : Scheme.{u}} (sX : X ⟶ Spec (.of k)) [LocallyOfFiniteType sX] [QuasiCompact sX] :
    ∃ (I : Type u) (_ : Finite I) (Xi : I → Scheme.{u}) (p : ∀ i, Xi i ⟶ X), ExposeIX.UniversallySubmersive (Sigma.desc p) ∧
      ∀ i, IsFinite (p i) ∧ ConnectedSpace (Xi i) ∧ ExposeI.IsNormalScheme (Xi i) := by
  have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace sX
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian sX
  have : IsNoetherian X := {}
  have hfin : Finite ↥(irreducibleComponents X) := NoetherianSpace.finite_irreducibleComponents
  have key (Z : ↥(irreducibleComponents X)) : ∃ (X' : Scheme.{u}) (p : X' ⟶ X), IsFinite p ∧ ConnectedSpace X' ∧ ExposeI.IsNormalScheme X' ∧ Set.range p = Z.1 := by
    let Zc : Closeds X := ⟨Z.1, isClosed_of_mem_irreducibleComponents _ Z.2⟩
    have hZ : IsIrreducible (Zc : Set X) := Z.2.1
    let j := (Scheme.IdealSheafData.vanishingIdeal Zc).subschemeι
    have hint : IsIntegral (Scheme.IdealSheafData.vanishingIdeal Zc).subscheme := Scheme.IdealSheafData.isIntegral_vanishingIdeal_subscheme Zc hZ
    obtain ⟨X', ν, h₁, h₂, h₃, h₄, -⟩ := exists_isFinite_surjective_isIntegrallyClosed_stalk (j ≫ sX)
    refine ⟨X', ν ≫ j, inferInstance, inferInstance, fun x ↦ ⟨inferInstance, h₄ x⟩, ?_⟩
    rw [Scheme.Hom.comp_base, TopCat.coe_comp, Set.range_comp, h₂.surj.range_eq, Set.image_univ]
    exact Scheme.IdealSheafData.range_vanishingIdeal_subschemeι Zc
  choose X' p h₁ h₂ h₃ h₄ using key
  refine ⟨↥(irreducibleComponents X), hfin, X', p, universallySubmersive_sigmaDesc p fun x ↦ ?_, fun i ↦ ⟨h₁ i, h₂ i, h₃ i⟩⟩
  have hx : x ∈ ⋃₀ irreducibleComponents X := by
    rw [sUnion_irreducibleComponents]
    trivial
  obtain ⟨Z, hZ, hxZ⟩ := hx
  exact ⟨⟨Z, hZ⟩, by rw [h₄]; exact hxZ⟩

end Family

section Swap

variable {k : Type u} [Field k] {X Y : Scheme.{u}} (sX : X ⟶ Spec (.of k)) (sY : Y ⟶ Spec (.of k))

/-- The Künneth map is injective for `X × Y` if it is injective for `Y × X`. -/
lemma injective_map_prod_symm [ConnectedSpace ↥(pullback sX sY)]
    (h : ∀ (Ω : Type u) [Field Ω] [IsSepClosed Ω] (c : Spec (.of Ω) ⟶ pullback sX sY),
      Function.Injective ((FundamentalGroup.map (pullback.fst sX sY) c).prod (FundamentalGroup.map (pullback.snd sX sY) c)))
    (Ω : Type u) [Field Ω] [IsSepClosed Ω] (c : Spec (.of Ω) ⟶ pullback sY sX) :
    Function.Injective ((FundamentalGroup.map (pullback.fst sY sX) c).prod (FundamentalGroup.map (pullback.snd sY sX) c)) := by
  let τ : pullback sY sX ≅ pullback sX sY := pullbackSymmetry sY sX
  have hτ₁ : τ.hom ≫ pullback.fst sX sY = pullback.snd sY sX := pullbackSymmetry_hom_comp_fst _ _
  have hτ₂ : τ.hom ≫ pullback.snd sX sY = pullback.fst sY sX := pullbackSymmetry_hom_comp_snd _ _
  rw [injective_iff_map_eq_one]
  intro σ hσ
  have hσ₁ : FundamentalGroup.map (pullback.fst sY sX) c σ = 1 := (Prod.ext_iff.1 hσ).1
  have hσ₂ : FundamentalGroup.map (pullback.snd sY sX) c σ = 1 := (Prod.ext_iff.1 hσ).2
  have hb : Function.Bijective (FundamentalGroup.map τ.hom c) := ExposeV.autMap_bijective (ExposeV.FEt.pullback τ.hom) _
  refine hb.1 ?_
  rw [map_one]
  refine h Ω (c ≫ τ.hom) ?_
  rw [map_one]
  refine Prod.ext ?_ ?_
  · change FundamentalGroup.map (pullback.fst sX sY) (c ≫ τ.hom) (FundamentalGroup.map τ.hom c σ) = 1
    rw [FundamentalGroup.map_comp_map, map_congr hτ₁.symm, hσ₂, map_one, map_one]
  · change FundamentalGroup.map (pullback.snd sX sY) (c ≫ τ.hom) (FundamentalGroup.map τ.hom c σ) = 1
    rw [FundamentalGroup.map_comp_map, map_congr hτ₂.symm, hσ₁, map_one, map_one]

end Swap

section Pullback

variable {k : Type u} [Field k] {X Y : Scheme.{u}} {sX : X ⟶ Spec (.of k)} {sY : Y ⟶ Spec (.of k)}

/-- The property `IsConstantAfter` is stable by a change of base `p : X' ⟶ X`. -/
lemma IsConstantAfter.baseChange {Y' E : Scheme.{u}} {e : E ⟶ pullback sX sY} {b : Y' ⟶ Y} (h : IsConstantAfter sX sY e b) {X' E₁ : Scheme.{u}} (p : X' ⟶ X)
    {u : E₁ ⟶ E} {e₁ : E₁ ⟶ pullback (p ≫ sX) sY} (hu : IsPullback u e₁ e (prodMapLeft sX sY p)) : IsConstantAfter (p ≫ sX) sY e₁ b := by
  obtain ⟨A, E', ε, e', ρ, h₁, h₂⟩ := h
  let κ : pullback (p ≫ sX) (b ≫ sY) ⟶ pullback sX (b ≫ sY) := prodMapLeft sX (b ≫ sY) p
  have hκ : IsPullback κ (pullback.fst (p ≫ sX) (b ≫ sY)) (pullback.fst sX (b ≫ sY)) p := isPullback_prodMapLeft sX (b ≫ sY) p
  have hκm : prodMap (p ≫ sX) sY b ≫ prodMapLeft sX sY p = κ ≫ prodMap sX sY b := by
    refine pullback.hom_ext ?_ ?_
    · simp only [κ, prodMap, prodMapLeft, Category.assoc, pullback.lift_fst, pullback.lift_fst_assoc]
    · simp only [κ, prodMap, prodMapLeft, Category.assoc, pullback.lift_snd, pullback.lift_snd_assoc]
  let A' : FEt X' := (ExposeV.FEt.pullback p).obj A
  -- the inverse image of `E'`
  let E₁' := pullback e' κ
  have hE₁ : IsPullback (pullback.fst e' κ) (pullback.snd e' κ) e' κ := IsPullback.of_hasPullback _ _
  have hbig : IsPullback (pullback.fst e' κ ≫ ε) (pullback.snd e' κ) e (prodMap (p ≫ sX) sY b ≫ prodMapLeft sX sY p) := by
    rw [hκm]
    exact hE₁.paste_horiz h₁
  let ε₁ : E₁' ⟶ E₁ := hu.lift (pullback.fst e' κ ≫ ε) (pullback.snd e' κ ≫ prodMap (p ≫ sX) sY b) (by rw [hbig.w, Category.assoc])
  have hε₁ : ε₁ ≫ u = pullback.fst e' κ ≫ ε := hu.lift_fst _ _ _
  have hε₁' : ε₁ ≫ e₁ = pullback.snd e' κ ≫ prodMap (p ≫ sX) sY b := hu.lift_snd _ _ _
  have hρ : (pullback.fst e' κ ≫ ρ) ≫ A.hom = (pullback.snd e' κ ≫ pullback.fst (p ≫ sX) (b ≫ sY)) ≫ p := by
    rw [Category.assoc, h₂.w, hE₁.w_assoc, hκ.w, Category.assoc]
  let ρ₁ : E₁' ⟶ pullback A.hom p := pullback.lift (pullback.fst e' κ ≫ ρ) (pullback.snd e' κ ≫ pullback.fst (p ≫ sX) (b ≫ sY)) hρ
  have hρ₁ : ρ₁ ≫ pullback.fst A.hom p = pullback.fst e' κ ≫ ρ := pullback.lift_fst _ _ _
  have hρ₁' : ρ₁ ≫ pullback.snd A.hom p = pullback.snd e' κ ≫ pullback.fst (p ≫ sX) (b ≫ sY) := pullback.lift_snd _ _ _
  refine ⟨A', E₁', ε₁, pullback.snd e' κ, ρ₁, ?_, ?_⟩
  · refine IsPullback.of_right (h₁₂ := u) (v₁₃ := e) (h₂₂ := prodMapLeft sX sY p) ?_ hε₁' hu
    rwa [hε₁]
  · refine IsPullback.of_right (h₁₂ := pullback.fst A.hom p) (v₁₃ := A.hom) (h₂₂ := p) ?_ hρ₁' (IsPullback.of_hasPullback A.hom p)
    rw [hρ₁, ← hκ.w]
    exact hE₁.paste_horiz h₂

end Pullback

section CharZero

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {X Y : Scheme.{u}} (sX : X ⟶ Spec (.of k)) (sY : Y ⟶ Spec (.of k))

omit [CharZero k] in
/-- If the coverings of `X' × Y` become constant along `Y` for every normal `X'`, the same holds for every `X` of finite type. -/
lemma exists_isConstantAfter_of_normal [PerfectField k] [LocallyOfFiniteType sX] [QuasiCompact sX] [ConnectedSpace Y] [LocallyOfFiniteType sY]
    (h : ∀ (X' : Scheme.{u}) (s : X' ⟶ Spec (.of k)) [LocallyOfFiniteType s] [QuasiCompact s] [ConnectedSpace X'], ExposeI.IsNormalScheme X' →
      ∀ E : FEt (pullback s sY), ∃ Y' : FEt Y, ConnectedSpace Y'.left ∧ IsConstantAfter s sY E.hom Y'.hom)
    {E : Scheme.{u}} {e : E ⟶ pullback sX sY} (he : finiteEtaleHom e) : ∃ Y' : FEt Y, ConnectedSpace Y'.left ∧ IsConstantAfter sX sY e Y'.hom := by
  obtain ⟨I, _, Xi, p, hp, hXi⟩ := exists_normal_family sX
  refine exists_isConstantAfter_of_family sX sY p he fun i ↦ ?_
  obtain ⟨h₁, h₂, h₃⟩ := hXi i
  exact h (Xi i) (p i ≫ sX) h₃ (MorphismProperty.Over.mk ⊤ (pullback.snd e (prodMapLeft sX sY (p i))) (MorphismProperty.pullback_snd _ _ he))

/-- The case of two normal schemes of finite type. -/
lemma exists_isConstantAfter_normal_normal [LocallyOfFiniteType sX] [ConnectedSpace X] (hX : ExposeI.IsNormalScheme X) [LocallyOfFiniteType sY] [QuasiCompact sY]
    [ConnectedSpace Y] (hY : ExposeI.IsNormalScheme Y) (E : FEt (pullback sX sY)) :
    ∃ Y' : FEt Y, ConnectedSpace Y'.left ∧ IsConstantAfter sX sY E.hom Y'.hom := by
  have : IsLocallyNoetherian Y := LocallyOfFiniteType.isLocallyNoetherian sY
  exact exists_isConstantAfter_of_injective sX sY (fun Ω _ _ c ↦
    (bijective_map_prod_of_isNormalScheme_of_isNormalScheme affineLineOpenInvarianceStatement sX sY hX hY Ω c).1) E

/-- The case where `X` is of finite type, and `Y` is normal and of finite type. -/
lemma exists_isConstantAfter_normal [LocallyOfFiniteType sX] [QuasiCompact sX] [LocallyOfFiniteType sY] [QuasiCompact sY]
    [ConnectedSpace Y] (hY : ExposeI.IsNormalScheme Y) {E : Scheme.{u}} {e : E ⟶ pullback sX sY} (he : finiteEtaleHom e) :
    ∃ Y' : FEt Y, ConnectedSpace Y'.left ∧ IsConstantAfter sX sY e Y'.hom :=
  exists_isConstantAfter_of_normal sX sY (fun _ s _ _ _ hX' E' ↦ exists_isConstantAfter_normal_normal s sY hX' hY E') he

/-- A covering of `X × Y` becomes constant along `Y`, for `X` and `Y` of finite type and `Y` connected. -/
lemma exists_isConstantAfter_finiteType [LocallyOfFiniteType sX] [QuasiCompact sX] [LocallyOfFiniteType sY] [QuasiCompact sY] [ConnectedSpace Y]
    {E : Scheme.{u}} {e : E ⟶ pullback sX sY} (he : finiteEtaleHom e) : ∃ Y' : FEt Y, ConnectedSpace Y'.left ∧ IsConstantAfter sX sY e Y'.hom := by
  refine exists_isConstantAfter_of_normal sX sY (fun X' s _ _ _ hX' E' ↦ ?_) he
  have hc : ConnectedSpace ↥(pullback sY s) := connectedSpace_pullback_of_isAlgClosed_of_connectedSpace sY s
  refine exists_isConstantAfter_of_injective s sY (injective_map_prod_symm sY s fun Ω _ _ c ↦ ?_) E'
  exact injective_map_prod_of_isConstantAfter sY s (fun E'' ↦ by
    obtain ⟨V, hV, hVc⟩ := exists_isConstantAfter_normal sY s hX' E''.prop
    exact ⟨V, hV.toNonempty, hVc⟩) Ω c

omit [IsAlgClosed k] [CharZero k] in
/-- `IsConstantAfter.baseChange`, if the structure morphism of `X'` has another name. -/
lemma isConstantAfter_of_isPullback {X' Y' E E₁ : Scheme.{u}} {e : E ⟶ pullback sX sY} {b : Y' ⟶ Y} (h : IsConstantAfter sX sY e b) {s' : X' ⟶ Spec (.of k)}
    (p : X' ⟶ X) (hp : p ≫ sX = s') {u : E₁ ⟶ E} {e₁ : E₁ ⟶ pullback s' sY} {m : pullback s' sY ⟶ pullback sX sY}
    (hm₁ : m ≫ pullback.fst sX sY = pullback.fst s' sY ≫ p) (hm₂ : m ≫ pullback.snd sX sY = pullback.snd s' sY) (hu : IsPullback u e₁ e m) :
    IsConstantAfter s' sY e₁ b := by
  subst hp
  have hm : m = prodMapLeft sX sY p := pullback.hom_ext (hm₁.trans (pullback.lift_fst _ _ _).symm) (hm₂.trans (pullback.lift_snd _ _ _).symm)
  subst hm
  exact h.baseChange p hu

/-- A covering of `Spec R × Y` becomes constant along `Y`, for `Y` connected and of finite type. The ring `R` is a limit of algebras of finite type. -/
lemma exists_isConstantAfter_spec {R : CommRingCat.{u}} (s : Spec R ⟶ Spec (.of k)) [LocallyOfFiniteType sY] [QuasiCompact sY] [ConnectedSpace Y]
    {E : Scheme.{u}} {e : E ⟶ pullback s sY} (he : finiteEtaleHom e) : ∃ Y' : FEt Y, ConnectedSpace Y'.left ∧ IsConstantAfter s sY e Y'.hom := by
  obtain ⟨φ, rfl⟩ := Spec.map_surjective s
  let : Algebra k R := φ.hom.toAlgebra
  let s' : Spec (.of R) ⟶ Spec (.of k) := Spec.map (CommRingCat.ofHom (algebraMap k R))
  have : CompactSpace Y := QuasiCompact.compactSpace_of_compactSpace sY
  have : IsLocallyNoetherian Y := LocallyOfFiniteType.isLocallyNoetherian sY
  let τ : pullback s' sY ≅ pullback sY s' := pullbackSymmetry s' sY
  have he₁ : IsFinite e := he.1
  have he₂ : Etale e := he.2
  let e₀ : E ⟶ pullback s' sY := e
  obtain ⟨A, hA, EA, qA, u, hq₁, hq₂, hsq⟩ := ExposeX.exists_fgSubalgebra_isPullback k R sY (e₀ ≫ τ.hom)
  let sA : Spec (.of A) ⟶ Spec (.of k) := Spec.map (CommRingCat.ofHom (algebraMap k A))
  let jA : Spec (.of R) ⟶ Spec (.of A) := Spec.map (CommRingCat.ofHom A.val.toRingHom)
  have hjA : jA ≫ sA = s' := by
    rw [← Spec.map_comp]
    rfl
  let τA : pullback sA sY ≅ pullback sY sA := pullbackSymmetry sA sY
  let M : pullback sY s' ⟶ pullback sY sA := pullback.map sY s' sY sA (𝟙 Y) jA (𝟙 _) (by simp) (by rw [Category.comp_id, hjA])
  have hM₁ : M ≫ pullback.fst sY sA = pullback.fst sY s' := by simp [M]
  have hM₂ : M ≫ pullback.snd sY sA = pullback.snd sY s' ≫ jA := by simp [M]
  let m : pullback s' sY ⟶ pullback sA sY := τ.hom ≫ M ≫ τA.inv
  have hm₁ : m ≫ pullback.fst sA sY = pullback.fst s' sY ≫ jA := by
    simp only [m, τ, τA, Category.assoc, pullbackSymmetry_inv_comp_fst, hM₂, pullbackSymmetry_hom_comp_snd_assoc]
  have hm₂ : m ≫ pullback.snd sA sY = pullback.snd s' sY := by
    simp only [m, τ, τA, Category.assoc, pullbackSymmetry_inv_comp_snd, hM₁, pullbackSymmetry_hom_comp_fst]
  have hsq' : IsPullback u e₀ (qA ≫ τA.inv) m := by
    have h₁ : IsPullback u (e₀ ≫ τ.hom) qA M := hsq
    have h₂ : IsPullback M τ.inv τA.inv m := IsPullback.of_vert_isIso ⟨by simp only [m, Iso.inv_hom_id_assoc]⟩
    have h₃ := h₁.paste_vert h₂
    rwa [Category.assoc, Iso.hom_inv_id, Category.comp_id] at h₃
  have hsA : LocallyOfFiniteType sA := by
    rw [HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)]
    exact RingHom.finiteType_algebraMap.mpr (A.fg_iff_finiteType.1 hA)
  have hqA : finiteEtaleHom (qA ≫ τA.inv) := ⟨inferInstance, inferInstance⟩
  obtain ⟨Y', hY', hc⟩ := exists_isConstantAfter_finiteType sA sY hqA
  exact ⟨Y', hY', isConstantAfter_of_isPullback sA sY hc jA hjA hm₁ hm₂ hsq'⟩

/-- A covering of `X × Y` becomes constant along `Y`, for `X` quasi-compact, and `Y` connected and of finite type. -/
theorem exists_isConstantAfter_of_quasiCompact [QuasiCompact sX] [LocallyOfFiniteType sY] [QuasiCompact sY] [ConnectedSpace Y] {E : Scheme.{u}}
    {e : E ⟶ pullback sX sY} (he : finiteEtaleHom e) : ∃ Y' : FEt Y, ConnectedSpace Y'.left ∧ IsConstantAfter sX sY e Y'.hom := by
  have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace sX
  let 𝒰 := X.affineCover.finiteSubcover
  have : Finite 𝒰.I₀ := Finite.of_fintype _
  have hp : ExposeIX.UniversallySubmersive (Sigma.desc fun i ↦ 𝒰.f i) := universallySubmersive_sigmaDesc_openCover 𝒰 id Function.surjective_id
  exact exists_isConstantAfter_of_family sX sY (fun i ↦ 𝒰.f i) he fun i ↦
    exists_isConstantAfter_spec sY (𝒰.f i ≫ sX) (MorphismProperty.pullback_snd _ _ he)

/-- **XIII 4.6** in characteristic `0`: let `k` be an algebraically closed field of characteristic `0`, `X` a connected and quasi-compact `k`-scheme, and `Y` a
connected `k`-scheme of finite type. Then `π₁(X × Y) → π₁(X) × π₁(Y)` is an isomorphism, at every geometric point.

Differences from SGA: the characteristic is `0`, and `Y` is of finite type. In characteristic `0`, SGA asks that `X` is quasi-compact and quasi-separated, and `Y`
is any connected scheme. Resolution of singularities is not used. -/
theorem bijective_map_prod_of_locallyOfFiniteType [QuasiCompact sX] [ConnectedSpace X] [LocallyOfFiniteType sY] [QuasiCompact sY] [ConnectedSpace Y]
    (Ω : Type u) [Field Ω] [IsSepClosed Ω] (c : Spec (.of Ω) ⟶ pullback sX sY) :
    Function.Bijective ((FundamentalGroup.map (pullback.fst sX sY) c).prod (FundamentalGroup.map (pullback.snd sX sY) c)) := by
  refine ⟨injective_map_prod_of_isConstantAfter sX sY (fun E ↦ ?_) Ω c, surjective_map_prod_of_isAlgClosed sX sY Ω c⟩
  obtain ⟨V, hV, hVc⟩ := exists_isConstantAfter_of_quasiCompact sX sY E.prop
  exact ⟨V, hV.toNonempty, hVc⟩

/-- **The étale coverings do not change if the field is extended**: XIII 4.6 for `Y = Spec k'` (X.1.8 for schemes that need not be proper), in characteristic
`0`. This proves `InvarianceCharZeroStatement`: for `X` connected, quasi-compact and quasi-separated over an algebraically closed field `k` of
characteristic `0`, and `k'` an algebraically closed extension of `k`, the étale coverings of `X` and of `X ⊗ k'` are the same. -/
theorem invarianceCharZeroStatement : InvarianceCharZeroStatement.{u} := by
  intro k _ _ _ X s _ _ _ k' _ _ _
  refine isEquivalence_pullback_fst_of_injective_map_prod s k' (fun _ ↦ True) (fun A hA ↦ ⟨A, le_rfl, hA, trivial⟩) fun B hB _ Ω _ _ c ↦ ?_
  have : ConnectedSpace (Spec (.of B)) := inferInstance
  have hB' : LocallyOfFiniteType (Spec.map (CommRingCat.ofHom (algebraMap k B))) := by
    rw [HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)]
    exact RingHom.finiteType_algebraMap.mpr (B.fg_iff_finiteType.1 hB)
  exact (bijective_map_prod_of_locallyOfFiniteType s _ Ω c).1

/-- **XIII 4.6** in characteristic `0`, for `Y` affine: let `k` be an algebraically closed field of characteristic `0`, `X` a connected, quasi-compact and
quasi-separated `k`-scheme, and `R` a `k`-algebra with connected spectrum. Then `π₁(X × Spec R) → π₁(X) × π₁(Spec R)` is an isomorphism, at every geometric
point. In SGA, `Y` is any connected `k`-scheme. -/
theorem bijective_map_prod_spec [QuasiCompact sX] [QuasiSeparated sX] [ConnectedSpace X] (R : Type u) [CommRing R] [Algebra k R]
    [ConnectedSpace (Spec (.of R))] (Ω : Type u) [Field Ω] [IsSepClosed Ω]
    (c : Spec (.of Ω) ⟶ pullback sX (Spec.map (CommRingCat.ofHom (algebraMap k R)))) :
    Function.Bijective ((FundamentalGroup.map (pullback.fst sX (Spec.map (CommRingCat.ofHom (algebraMap k R)))) c).prod
      (FundamentalGroup.map (pullback.snd sX (Spec.map (CommRingCat.ofHom (algebraMap k R)))) c)) := by
  refine ⟨(injective_iff_map_eq_one _).2 fun σ hσ ↦ ?_, surjective_map_prod_of_isAlgClosed _ _ Ω c⟩
  have hσ₁ : FundamentalGroup.map (pullback.fst sX (Spec.map (CommRingCat.ofHom (algebraMap k R)))) c σ = 1 := (Prod.ext_iff.1 hσ).1
  have hσ₂ : FundamentalGroup.map (pullback.snd sX (Spec.map (CommRingCat.ofHom (algebraMap k R)))) c σ = 1 := (Prod.ext_iff.1 hσ).2
  have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace sX
  have : QuasiSeparatedSpace X := quasiSeparatedSpace_of_quasiSeparated sX
  refine Iso.ext (NatTrans.ext (funext fun E ↦ ?_))
  change σ.hom.app E = 𝟙 _
  have hEf : IsFinite E.hom := E.prop.1
  have hEe : Etale E.hom := E.prop.2
  let s' : Spec (.of R) ⟶ Spec (.of k) := Spec.map (CommRingCat.ofHom (algebraMap k R))
  obtain ⟨A, hA, EA, qA, u, hq₁, hq₂, hsq⟩ := ExposeX.exists_fgSubalgebra_isPullback k R sX E.hom
  let sA : Spec (.of A) ⟶ Spec (.of k) := Spec.map (CommRingCat.ofHom (algebraMap k A))
  let jA : Spec (.of R) ⟶ Spec (.of A) := Spec.map (CommRingCat.ofHom A.val.toRingHom)
  have hjA : jA ≫ sA = s' := by
    rw [← Spec.map_comp]
    rfl
  let M : pullback sX s' ⟶ pullback sX sA := pullback.map sX s' sX sA (𝟙 X) jA (𝟙 _) (by simp) (by rw [Category.comp_id, hjA])
  have hM₁ : M ≫ pullback.fst sX sA = pullback.fst sX s' := by simp [M]
  have hM₂ : M ≫ pullback.snd sX sA = pullback.snd sX s' ≫ jA := by simp [M]
  -- the spectrum of `A` is connected, because its image in the spectrum of `R` is dense
  have hAc : ConnectedSpace (Spec (.of A)) := by
    have hd : DenseRange jA := by
      refine (PrimeSpectrum.denseRange_comap_iff_ker_le_nilRadical A.val.toRingHom).2 ?_
      have hinj : Function.Injective A.val.toRingHom := Subtype.val_injective
      rw [(RingHom.injective_iff_ker_eq_bot A.val.toRingHom).1 hinj]
      exact bot_le
    obtain ⟨r⟩ : Nonempty (Spec (.of R)) := inferInstance
    have hpre : _root_.IsPreconnected (Set.univ : Set (Spec (.of A))) := by
      rw [← hd.closure_eq]
      exact (isPreconnected_range jA.continuous).closure
    exact { isPreconnected_univ := hpre, toNonempty := ⟨jA r⟩ }
  have hsA : LocallyOfFiniteType sA := by
    rw [HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)]
    exact RingHom.finiteType_algebraMap.mpr (A.fg_iff_finiteType.1 hA)
  -- the image of `σ` in `π₁(X × Spec A)` is trivial
  have hτ : FundamentalGroup.map M c σ = 1 := by
    refine (bijective_map_prod_of_locallyOfFiniteType sX sA Ω (c ≫ M)).1 ?_
    rw [map_one]
    refine Prod.ext ?_ ?_
    · change FundamentalGroup.map (pullback.fst sX sA) (c ≫ M) (FundamentalGroup.map M c σ) = 1
      rw [FundamentalGroup.map_comp_map, map_congr hM₁.symm, hσ₁, map_one, map_one]
    · change FundamentalGroup.map (pullback.snd sX sA) (c ≫ M) (FundamentalGroup.map M c σ) = 1
      rw [FundamentalGroup.map_comp_map_of_square hM₂, hσ₂, map_one, map_one]
  let Z : FEt (pullback sX sA) := MorphismProperty.Over.mk ⊤ qA ⟨hq₁, hq₂⟩
  have hsq' : IsPullback u E.hom qA M := hsq
  let φ : E ≅ (ExposeV.FEt.pullback M).obj Z := MorphismProperty.Over.isoMk hsq'.isoPullback hsq'.isoPullback_hom_snd
  refine ExposeV.aut_app_eq_id_of_iso σ φ.symm ?_
  exact ExposeV.etaleFundamentalGroup.hom_app_pullback_eq_id Ω M c σ hτ Z

end CharZero

end SGA.SGA1.ExposeXIII
