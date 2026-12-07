/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeXII.EtaleOffHypersurface
import SGA.SGA1.ExposeXII.GrauertRemmertProof
import SGA.SGA1.ExposeXII.HolomorphicRootSets

/-!
# The branch locus is rigid

Let `r : W ⟶ Ω` be a finite covering of an open subset of `ℂᵈ`, with `W` normal, and let `Z` be its branch locus.

* `forall_notMem_branchLocus`: let `O ⊆ Ω` be open and homeomorphic to a box `A × B`. If `Z ∩ O` lies in a hypersurface that comes from `B`, and `Z` does not
  meet one slice `{a₀} × B`, then `Z` does not meet `O`. Indeed the covering is trivial over `O ∖ Z`, and a trivial covering has only one normal extension.
* `rigidIn_branchLocus`: so `Z` is rigid, in all linear coordinates (`RootSets.RigidIn`).
-/

noncomputable section

open CategoryTheory Opposite TopologicalSpace AlgebraicGeometry Topology Filter AnalyticGeometry AnalyticGeometry.LocalModelData
  LocallyRingedSpace

namespace SGA.SGA1.ExposeXII

variable {d : ℕ} {Ω : Set (Fin d → ℂ)} {hΩ : IsOpen Ω} {W : LocallyRingedSpace.{0}} [T2Space W.toPresheafedSpace]
  {r : W ⟶ (openModel Ω hΩ).toLocallyRingedSpace}

section Box

variable {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [ProperSpace E₁] [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [ProperSpace E₂]

/-- The branch locus does not meet a box if it is small there (see the module docstring). -/
theorem forall_notMem_branchLocus (hW : IsAnalyticSpaceOver ℂ W (r ≫ (openModel Ω hΩ).toSpecField)) (hr : IsFiniteMap r) (hn : IsNormalSpace W)
    (hinj : ∀ w, Function.Injective (r.stalkMap w).hom)
    {A : Set E₁} {B B₀ : Set E₂} (hA : IsOpen A) (hAc : Convex ℝ A) (hB : IsOpen B) (hBc : Convex ℝ B) (hBne : B.Nonempty) (hB₀ : IsOpen B₀)
    (htr : ∀ B₁ : Set E₂, IsOpen B₁ → Convex ℝ B₁ → B₁.Nonempty → B₁ ⊆ B → IsConnected (B₁ ∩ B₀))
    {j : E₁ × E₂ → Fin d → ℂ} (hj : IsOpenEmbedding ((A ×ˢ B).domRestrict j)) (hjΩ : ∀ x ∈ A ×ˢ B, j x ∈ Ω)
    {G : (Fin d → ℂ) → ℂ} (hG : ∀ x ∈ A ×ˢ B, AnalyticAt ℂ G (j x)) (hGne : ∀ x ∈ A ×ˢ B, ∃ᶠ y in 𝓝 (j x), G y ≠ 0)
    (hB₀G : ∀ x ∈ A ×ˢ B, x.2 ∉ B₀ → G (j x) = 0) (hZ : ∀ x ∈ A ×ˢ B, x.2 ∈ B₀ → j x ∉ branchLocus r)
    {a₀ : E₁} (ha₀ : a₀ ∈ A) (hslice : ∀ z ∈ B, j (a₀, z) ∉ branchLocus r) : ∀ x ∈ A ×ˢ B, j x ∉ branchLocus r := by
  classical
  let O : Set (Fin d → ℂ) := j '' (A ×ˢ B)
  have hOr : Set.range ((A ×ˢ B).domRestrict j) = O := Set.range_domRestrict _ _
  have hO : IsOpen O := hOr ▸ hj.isOpen_range
  have hOΩ : O ⊆ Ω := by
    rintro _ ⟨x, hx, rfl⟩
    exact hjΩ x hx
  have hjinj : Set.InjOn j (A ×ˢ B) := Set.injOn_iff_injective.mpr hj.injective
  let X₁ := (openModel O hO).toLocallyRingedSpace
  have hX₁v (x : X₁) : (x : (openModel O hO).zeroSet).1 ∈ O := (x : (openModel O hO).zeroSet).2.1.2
  let ω : X₁ ⟶ (openModel Ω hΩ).toLocallyRingedSpace := (inclusionLE (AffineSpace.model d) hΩ hO hOΩ).toHom
  have hω : LocallyRingedSpace.IsOpenImmersion ω := isOpenImmersion_inclusionLE (AffineSpace.model d) hΩ hO hOΩ
  have hωv (x : X₁) : (ω.base x : (openModel Ω hΩ).zeroSet).1 = (x : (openModel O hO).zeroSet).1 := rfl
  have hωs : ω ≫ (openModel Ω hΩ).toSpecField = (openModel O hO).toSpecField :=
    (isKLinear_iff_comp_toSpecField _).mp (inclusionLE (AffineSpace.model d) hΩ hO hOΩ).isKLinear_toHom
  have hX₁ : IsAnalyticSpaceOver ℂ X₁ (openModel O hO).toSpecField := SinCovering.isAnalyticSpaceOver_localModel _
  have hX₁n : IsNormalSpace X₁ := isNormalSpace_openModel hO
  have hX₁2 : T2Space X₁.toPresheafedSpace := inferInstanceAs (T2Space (openModel O hO).zeroSet)
  -- the part of the covering over `O`
  let WU : Opens W := ⟨r.base ⁻¹' Set.range ω.base, hω.base_open.isOpen_range.preimage r.base.hom.continuous⟩
  let W₁ := W.restrict WU.isOpenEmbedding
  let u : W₁ ⟶ W := W.ofRestrict WU.isOpenEmbedding
  have hu : Set.range u.base = r.base ⁻¹' Set.range ω.base := TopologicalSpace.Opens.set_range_inclusion' WU
  have hur : Set.range (u ≫ r).base ⊆ Set.range ω.base := by
    rintro _ ⟨t, rfl⟩
    exact t.2
  let r₁ : W₁ ⟶ X₁ := LocallyRingedSpace.IsOpenImmersion.lift ω (u ≫ r) hur
  have hr₁ : r₁ ≫ ω = u ≫ r := LocallyRingedSpace.IsOpenImmersion.lift_fac _ _ _
  have hr₁f : IsFiniteMap r₁ := isFiniteMap_of_cartesian hr ω u r₁ hr₁ hu
  have hr₁v (w : W₁) : (r₁.base w : (openModel O hO).zeroSet).1 = (r.base (u.base w) : (openModel Ω hΩ).zeroSet).1 :=
    congrArg Subtype.val (base_congr hr₁ w)
  have hW₁2 : T2Space W₁.toPresheafedSpace := t2Space_restrict WU
  have hW₁ : IsAnalyticSpaceOver ℂ W₁ (r₁ ≫ (openModel O hO).toSpecField) := by
    have h1 : r₁ ≫ (openModel O hO).toSpecField = u ≫ r ≫ (openModel Ω hΩ).toSpecField := by
      rw [← hωs, ← Category.assoc, hr₁, Category.assoc]
    rw [h1]
    exact hW.of_isOpenImmersion u
  have hW₁n : IsNormalSpace W₁ := hn.of_isOpenImmersion u
  have het (w : W₁) (hw : (r₁.base w : (openModel O hO).zeroSet).1 ∉ branchLocus r) : IsEtaleAt r₁ w := by
    have h1 : IsEtaleAt r (u.base w) := by
      by_contra hcon
      exact hw ⟨u.base w, (hr₁v w).symm, hcon⟩
    exact FiniteModel.exists_isOpenImmersion_of_square u ω hr₁ w h1
  -- the part off the branch locus
  let Z₁ : Set X₁ := {x | (x : (openModel O hO).zeroSet).1 ∈ branchLocus r}
  have hZ₁ : IsClosed Z₁ := by
    rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
    intro x hx
    have h1 := eventually_notMem_branchLocus hr (hOΩ (hX₁v x)) hx
    exact (continuous_subtype_val.tendsto (x : (openModel O hO).zeroSet)).eventually h1
  let X₂ := X₁.restrict (partOver (𝟙 X₁) hZ₁).isOpenEmbedding
  let ω₂ : X₂ ⟶ X₁ := partOverι (𝟙 X₁) hZ₁
  have hω₂ : Set.range ω₂.base = Z₁ᶜ := range_partOverι hZ₁ (𝟙 X₁)
  let W₂ := W₁.restrict (partOver r₁ hZ₁).isOpenEmbedding
  let u₂ : W₂ ⟶ W₁ := partOverι r₁ hZ₁
  have hu₂ : Set.range u₂.base = r₁.base ⁻¹' Set.range ω₂.base := by
    rw [hω₂]
    exact range_partOverι hZ₁ r₁
  have hr₂r : Set.range (u₂ ≫ r₁).base ⊆ Set.range ω₂.base := by
    rw [hω₂]
    rintro _ ⟨t, rfl⟩
    exact t.2
  let r₂ : W₂ ⟶ X₂ := LocallyRingedSpace.IsOpenImmersion.lift ω₂ (u₂ ≫ r₁) hr₂r
  have hr₂ : r₂ ≫ ω₂ = u₂ ≫ r₁ := LocallyRingedSpace.IsOpenImmersion.lift_fac _ _ _
  have hr₂f : IsFiniteMap r₂ := isFiniteMap_of_cartesian hr₁f ω₂ u₂ r₂ hr₂ hu₂
  have hr₂l : IsLocalIsomorphism r₂ := fun w ↦ FiniteModel.exists_isOpenImmersion_of_square u₂ ω₂ hr₂ w (het (u₂.base w) w.2)
  have hW₂2 : T2Space W₂.toPresheafedSpace := t2Space_restrict _
  have hcov : IsCoveringMap r₂.base := isCoveringMap_of_isFiniteMap hr₂f hr₂l
  -- the same, in the coordinates of the box
  let T : Set (E₁ × E₂) := {x | x ∈ A ×ˢ B ∧ j x ∉ branchLocus r}
  have hTA : T ⊆ A ×ˢ B := fun x hx ↦ hx.1
  have hjc : ContinuousOn j (A ×ˢ B) := continuousOn_iff_continuous_domRestrict.mpr hj.continuous
  have hTo : IsOpen T := by
    rw [isOpen_iff_mem_nhds]
    intro x hx
    have h1 : ContinuousAt j x := hjc.continuousAt ((hA.prod hB).mem_nhds hx.1)
    filter_upwards [(hA.prod hB).mem_nhds hx.1, h1.eventually (eventually_notMem_branchLocus hr (hjΩ x hx.1) hx.2)] with y hy hy'
      using ⟨hy, hy'⟩
  let θ : T → {x : X₁ // x ∉ Z₁} := fun x ↦ ⟨⟨j x.1, ⟨⟨trivial, ⟨x.1, x.2.1, rfl⟩⟩, fun i ↦ i.elim0⟩⟩, x.2.2⟩
  have hθe : IsEmbedding θ := by
    have h1 : IsEmbedding fun x : T ↦ j x.1 := hj.isEmbedding.comp (IsEmbedding.inclusion hTA)
    have h2 : Continuous θ := (h1.continuous.subtype_mk _).subtype_mk _
    exact IsEmbedding.of_comp (g := fun x : {x : X₁ // x ∉ Z₁} ↦ (x.1 : (openModel O hO).zeroSet).1) h2
      (continuous_subtype_val.comp continuous_subtype_val) h1
  have hθs : Function.Surjective θ := by
    rintro ⟨x, hx⟩
    obtain ⟨y, hy, hyx⟩ := hX₁v x
    refine ⟨⟨y, hy, ?_⟩, Subtype.ext (Subtype.ext hyx)⟩
    rw [hyx]
    exact hx
  let θh : T ≃ₜ {x : X₁ // x ∉ Z₁} := hθe.toHomeomorphOfSurjective hθs
  let θ' : X₂.toTopCat ≃ₜ T := θh.symm
  have hcov' : IsCoveringMap (θ' ∘ r₂.base) := hcov.homeomorph_comp θ'
  have hfin' : ∀ x, ((θ' ∘ r₂.base) ⁻¹' {x}).Finite := fun x ↦ by
    refine (hr₂f.2 (θ'.symm x)).subset ?_
    intro t ht
    have h1 : θ' (r₂.base t) = x := ht
    change r₂.base t = θ'.symm x
    rw [← h1, Homeomorph.symm_apply_apply]
  have hW₂2' : T2Space W₂.toTopCat := hW₂2
  obtain ⟨F, hF, Φ, hΦ, hΦp⟩ := exists_homeomorph_prod_of_slice hA hAc hB hBc hBne hB₀ htr hTo hTA (fun z hz hz₀ ↦ ⟨hz, hZ z hz hz₀⟩) ha₀
    (fun z hz ↦ ⟨⟨ha₀, hz⟩, hslice z hz⟩) hcov' hfin'
  let _ : TopologicalSpace F := ⊥
  have hFd : DiscreteTopology F := ⟨rfl⟩
  -- the covering off the hypersurface
  have hGO : ∀ z ∈ O, AnalyticAt ℂ G z := by
    rintro _ ⟨x, hx, rfl⟩
    exact hG x hx
  let Y₁ : Set X₁ := zeros hO G
  have hY₁ : IsAnalyticSubset Y₁ := isAnalyticSubset_zeros hO hGO
  have hZY : Z₁ ⊆ Y₁ := by
    intro x hx
    obtain ⟨y, hy, hyx⟩ := hX₁v x
    have hx' : j y ∈ branchLocus r := by
      rw [hyx]
      exact hx
    change G (x : (openModel O hO).zeroSet).1 = 0
    rw [← hyx]
    refine hB₀G y hy fun h ↦ hZ y hy h hx'
  have hY₁int : interior Y₁ = ∅ := by
    rw [Set.eq_empty_iff_forall_notMem]
    intro x hx
    have h1 : ∀ᶠ y : (openModel O hO).zeroSet in 𝓝 (x : (openModel O hO).zeroSet), G y.1 = 0 := mem_interior_iff_mem_nhds.mp hx
    obtain ⟨y, hy, hyx⟩ := hX₁v x
    have h2 := hGne y hy
    rw [hyx, ← (isOpenEmbedding_val_openModel (hΩ := hO)).map_nhds_eq (x : (openModel O hO).zeroSet), frequently_map] at h2
    exact h2 (h1.mono fun y hy ↦ not_not.mpr hy)
  let U₃ := W₁.restrict (partOver r₁ hY₁.isClosed).isOpenEmbedding
  let r₃ : U₃ ⟶ X₁ := partOverι r₁ hY₁.isClosed ≫ r₁
  have hU₃ (t : U₃) : r₁.base ((partOverι r₁ hY₁.isClosed).base t) ∉ Y₁ := t.2
  have hr₃l : IsLocalIsomorphism r₃ := fun t ↦ by
    have h1 := het ((partOverι r₁ hY₁.isClosed).base t) fun h ↦ hU₃ t (hZY h)
    exact FiniteModel.exists_isOpenImmersion_of_square (q₂ := r₃) (q := r₁) (partOverι r₁ hY₁.isClosed) (𝟙 X₁) (Category.comp_id _) t h1
  let θ₃ : {x : X₁ // x ∉ Y₁} × F → W₂ := fun x ↦ Φ (θ' ⟨x.1.1, fun h ↦ x.1.2 (hZY h)⟩, x.2)
  have hθ₃r (x) : r₁.base (u₂.base (θ₃ x)) = x.1.1 := by
    have h1 : θ' (r₂.base (θ₃ x)) = θ' ⟨x.1.1, fun h ↦ x.1.2 (hZY h)⟩ := hΦp _ _
    have h2 := θ'.injective h1
    have h3 : ω₂.base (r₂.base (θ₃ x)) = r₁.base (u₂.base (θ₃ x)) := base_congr hr₂ _
    rw [← h3, h2]
    rfl
  let Φ₃ : {x : X₁ // x ∉ Y₁} × F → U₃ := fun x ↦ ⟨u₂.base (θ₃ x), by
    change r₁.base (u₂.base (θ₃ x)) ∉ Y₁
    rw [hθ₃r]
    exact x.1.2⟩
  have hΦ₃ : IsHomeomorph Φ₃ := by
    have he : IsEmbedding θ₃ := by
      have h1 : IsEmbedding fun x : {x : X₁ // x ∉ Y₁} ↦ (⟨x.1, fun h ↦ x.2 (hZY h)⟩ : {x : X₁ // x ∉ Z₁}) :=
        IsEmbedding.inclusion (s := {x | x ∉ Y₁}) (t := {x | x ∉ Z₁}) fun x hx h ↦ hx (hZY h)
      have h2 : IsEmbedding fun x : {x : X₁ // x ∉ Y₁} ↦ θ' ⟨x.1, fun h ↦ x.2 (hZY h)⟩ := θ'.isEmbedding.comp h1
      exact hΦ.isEmbedding.comp (h2.prodMap (IsEmbedding.id (X := F)))
    have he' : IsEmbedding fun x ↦ u₂.base (θ₃ x) :=
      (inferInstance : LocallyRingedSpace.IsOpenImmersion u₂).base_open.isEmbedding.comp he
    have hc : Continuous Φ₃ := he'.continuous.subtype_mk _
    rw [isHomeomorph_iff_isEmbedding_surjective]
    refine ⟨IsEmbedding.of_comp (g := Subtype.val) hc continuous_subtype_val he', fun t ↦ ?_⟩
    have ht : r₁.base (t.1 : W₁) ∉ Z₁ := fun h ↦ hU₃ t (hZY h)
    obtain ⟨⟨x, i⟩, hxi⟩ := hΦ.surjective (⟨t.1, ht⟩ : W₂)
    have h1 : θ' (r₂.base (Φ (x, i))) = x := hΦp x i
    have h2 : r₂.base (Φ (x, i)) = θ'.symm x := by
      have h0 := congrArg θ'.symm h1
      rwa [Homeomorph.symm_apply_apply] at h0
    have h3 : ω₂.base (θ'.symm x) = r₁.base (t.1 : W₁) := by
      rw [← h2, hxi]
      exact base_congr hr₂ _
    have hxY : ω₂.base (θ'.symm x) ∉ Y₁ := by
      rw [h3]
      exact hU₃ t
    refine ⟨(⟨ω₂.base (θ'.symm x), hxY⟩, i), Subtype.ext ?_⟩
    change u₂.base (Φ (θ' (θ'.symm x), i)) = t.1
    rw [Homeomorph.apply_symm_apply, hxi]
    rfl
  -- the two extensions
  obtain ⟨N, hN⟩ := exists_trivial_normalExtension hX₁ hX₁n hY₁.isClosed r₃ hr₃l Φ₃ hΦ₃ fun x i ↦ hθ₃r (x, i)
  have hdense : interior (r₁.base ⁻¹' Y₁) = ∅ := by
    rw [Set.eq_empty_iff_forall_notMem]
    intro w hw
    have hdom := (hn (u.base w)).1
    have hwO := hX₁v (r₁.base w)
    obtain ⟨y, hy, hyx⟩ := hwO
    have hwv := hr₁v w
    have h1 := frequently_ne_zero hW (u.base w) (hinj _) (g := G) (by
      rw [← hwv, ← hyx]
      exact hG y hy) (by
      rw [← hwv, ← hyx]
      exact hGne y hy)
    have hue : IsOpenEmbedding u.base := (inferInstance : LocallyRingedSpace.IsOpenImmersion u).base_open
    rw [← hue.map_nhds_eq w, frequently_map] at h1
    refine h1 ?_
    filter_upwards [mem_interior_iff_mem_nhds.mp hw] with w' hw'
    rw [not_not, ← hr₁v w']
    exact hw'
  let E : NormalExtension (openModel O hO).toSpecField r₃ hY₁.isClosed :=
    { X' := W₁
      p := r₁
      t2 := hW₁2
      isAnalytic := hW₁
      isNormal := hW₁n
      isFiniteCovering := isFiniteCovering_of_part hr₁f hY₁.isClosed hdense (Iso.refl _) (Category.id_comp _)
        fun _ _ h ↦ interior_preimage_of_isLocalIsomorphism hr₃l h
      e := Iso.refl _
      e_comp := Category.id_comp _ }
  obtain ⟨φ, ⟨hφ, -⟩, -⟩ := NormalExtension.existsUnique_iso hX₁ hY₁ (interior_eq_empty_iff_dense_compl.mp hY₁int) E N
  have hr₁l : IsLocalIsomorphism r₁ := by
    have h1 : φ.hom ≫ N.p = r₁ := hφ
    rw [← h1]
    exact (isLocalIsomorphism_of_isOpenImmersion φ.hom).comp hN
  -- conclusion
  rintro x hx ⟨w, hw, hw'⟩
  have hwr : w ∈ Set.range u.base := by
    rw [hu]
    refine ⟨⟨j x, ⟨⟨trivial, ⟨x, hx, rfl⟩⟩, fun i ↦ i.elim0⟩⟩, Subtype.ext ?_⟩
    exact hw.symm
  obtain ⟨t, rfl⟩ := hwr
  refine hw' (IsEtaleAt.of_comp u r t ?_)
  have h1 : IsEtaleAt (r₁ ≫ ω) t := IsEtaleAt.comp_isOpenImmersion (hr₁l t) ω
  rwa [hr₁] at h1

end Box

/-- A convex open subset of `ℂ` without the origin is connected. -/
lemma isConnected_inter_compl_zero {B : Set ℂ} (hB : IsOpen B) (hBc : Convex ℝ B) (hBne : B.Nonempty) : IsConnected (B ∩ {0}ᶜ) := by
  obtain ⟨b, hb⟩ := hBne
  have hne : ∃ c ∈ B, c ≠ 0 := by
    by_contra! hcon
    have h1 : ∀ᶠ c in 𝓝 b, c = 0 := by filter_upwards [hB.mem_nhds hb] with c hc using hcon c hc
    rw [hcon b hb] at h1
    have h2 : ∀ᶠ c in 𝓝[≠] (0 : ℂ), c = 0 ∧ c ≠ 0 := (h1.filter_mono nhdsWithin_le_nhds).and eventually_mem_nhdsWithin
    obtain ⟨c, hc, hc'⟩ := h2.exists
    exact hc' hc
  refine ⟨hne.imp fun c hc ↦ ⟨hc.1, hc.2⟩, ?_⟩
  let B' : Set (Fin 1 → ℂ) := (fun z ↦ z 0) ⁻¹' B
  have hB' : IsOpen B' := hB.preimage (continuous_apply 0)
  have hB'c : Convex ℝ B' := hBc.linear_preimage (LinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℂ) 0)
  obtain ⟨c, hc, hc0⟩ := hne
  have h1 := isPreconnected_ne_zero hB' ⟨⟨fun _ ↦ b, hb⟩, hB'c.isPreconnected⟩ (g := fun z ↦ z 0)
    (fun z _ ↦ MvPowerSeries.analyticAt_apply 0 z) ⟨fun _ ↦ c, hc, hc0⟩
  have h2 := h1.image (fun z : Fin 1 → ℂ ↦ z 0) (continuous_apply 0).continuousOn
  have h3 : (fun z : Fin 1 → ℂ ↦ z 0) '' (B' ∩ {z | z 0 ≠ 0}) = B ∩ {0}ᶜ := by
    ext x
    constructor
    · rintro ⟨z, ⟨hz, hz0⟩, rfl⟩
      exact ⟨hz, hz0⟩
    · rintro ⟨hx, hx0⟩
      exact ⟨fun _ ↦ x, ⟨hx, hx0⟩, rfl⟩
  rwa [h3] at h2

section Rigid

variable {e : ℕ} (v₀ : Fin d → ℂ) (A : (Fin d → ℂ) ≃L[ℂ] (Fin e → ℂ) × ℂ)

lemma analyticAt_chg (v : Fin d → ℂ) : AnalyticAt ℂ (chg v₀ A) v :=
  ((A : (Fin d → ℂ) →L[ℂ] (Fin e → ℂ) × ℂ).analyticAt _).comp (analyticAt_id.sub analyticAt_const)

/-- **The branch locus is rigid** in all linear coordinates. -/
theorem rigidIn_branchLocus (hW : IsAnalyticSpaceOver ℂ W (r ≫ (openModel Ω hΩ).toSpecField)) (hr : IsFiniteMap r) (hn : IsNormalSpace W)
    (hinj : ∀ w, Function.Injective (r.stalkMap w).hom) :
    RootSets.RigidIn ((chg v₀ A).symm ⁻¹' branchLocus r) ((chg v₀ A).symm ⁻¹' Ω) := by
  have hcl {x : (Fin e → ℂ) × ℂ} (hx : (chg v₀ A).symm x ∈ Ω) (hxZ : (chg v₀ A).symm x ∉ branchLocus r) :
      ∀ᶠ y in 𝓝 x, (chg v₀ A).symm y ∉ branchLocus r :=
    (chg v₀ A).symm.continuous.continuousAt.eventually (eventually_notMem_branchLocus hr hx hxZ)
  have hΩo : IsOpen ((chg v₀ A).symm ⁻¹' Ω) := hΩ.preimage (chg v₀ A).symm.continuous
  constructor
  · -- graphs
    intro z₀ φ hφ hO hS hgraph
    by_contra hcon
    have hshear : ContinuousAt (fun x : (Fin e → ℂ) × ℂ ↦ (x.1, x.2 + φ x.1)) (z₀, 0) := by
      refine ContinuousAt.prodMk continuousAt_fst (continuousAt_snd.add ?_)
      exact ContinuousAt.comp (g := φ) (f := fun x : (Fin e → ℂ) × ℂ ↦ x.1) hφ.continuousAt continuousAt_fst
    have h0 : (fun x : (Fin e → ℂ) × ℂ ↦ (x.1, x.2 + φ x.1)) (z₀, 0) = (z₀, φ z₀) := by simp
    have h1 : ∀ᶠ x : (Fin e → ℂ) × ℂ in 𝓝 (z₀, 0), (x.1, x.2 + φ x.1) ∈ (chg v₀ A).symm ⁻¹' Ω ∧
        ((x.1, x.2 + φ x.1) ∈ (chg v₀ A).symm ⁻¹' branchLocus r → x.2 + φ x.1 = φ x.1) := by
      have h2 := hgraph.and (hΩo.mem_nhds hO)
      rw [← h0] at h2
      exact (hshear.eventually h2).mono fun x hx ↦ ⟨hx.2, hx.1⟩
    have h2 : ∀ᶠ x : (Fin e → ℂ) × ℂ in 𝓝 (z₀, 0), AnalyticAt ℂ φ x.1 := (continuousAt_fst (p := (z₀, (0 : ℂ)))).eventually hφ.eventually_analyticAt
    obtain ⟨ρ, hρ, hρs⟩ := Metric.mem_nhds_iff.mp (h1.and h2)
    rw [← ball_prod_same] at hρs
    let AA : Set (Fin e → ℂ) := Metric.ball z₀ ρ
    let BB : Set ℂ := Metric.ball 0 ρ
    obtain ⟨z₁, hz₁S, hz₁⟩ : ∃ z₁, (z₁, φ z₁) ∉ (chg v₀ A).symm ⁻¹' branchLocus r ∧ z₁ ∈ AA := by
      have h3 : ∃ᶠ z in 𝓝 z₀, (z, φ z) ∉ (chg v₀ A).symm ⁻¹' branchLocus r := not_eventually.mp hcon
      exact (h3.and_eventually (Metric.ball_mem_nhds z₀ hρ)).exists
    let j : (Fin e → ℂ) × ℂ → Fin d → ℂ := fun x ↦ (chg v₀ A).symm (x.1, x.2 + φ x.1)
    have hφc : ContinuousOn φ AA := fun z hz ↦ (hρs (Set.mk_mem_prod hz (Metric.mem_ball_self hρ))).2.continuousAt.continuousWithinAt
    let sh : AA × ℂ ≃ₜ AA × ℂ :=
      { toFun := fun x ↦ (x.1, x.2 + φ x.1)
        invFun := fun x ↦ (x.1, x.2 - φ x.1)
        left_inv := fun x ↦ Prod.ext rfl (add_sub_cancel_right _ _)
        right_inv := fun x ↦ Prod.ext rfl (sub_add_cancel _ _)
        continuous_toFun := by
          have := continuousOn_iff_continuous_domRestrict.mp hφc
          exact continuous_fst.prodMk (continuous_snd.add (this.comp continuous_fst))
        continuous_invFun := by
          have := continuousOn_iff_continuous_domRestrict.mp hφc
          exact continuous_fst.prodMk (continuous_snd.sub (this.comp continuous_fst)) }
    have hj : IsOpenEmbedding ((AA ×ˢ BB).domRestrict j) := by
      have h3 : IsOpenEmbedding fun x : AA × ℂ ↦ ((x.1 : Fin e → ℂ), x.2) :=
        Metric.isOpen_ball.isOpenEmbedding_subtypeVal.prodMap IsOpenEmbedding.id
      have h4 : IsOpenEmbedding fun x : ↥(AA ×ˢ BB) ↦ ((⟨x.1.1, x.2.1⟩, x.1.2) : AA × ℂ) := by
        refine IsOpenEmbedding.of_comp _ h3 ?_
        exact (Metric.isOpen_ball.prod Metric.isOpen_ball).isOpenEmbedding_subtypeVal
      exact (chg v₀ A).symm.isOpenEmbedding.comp (h3.comp (sh.isOpenEmbedding.comp h4))
    have hchg (x : (Fin e → ℂ) × ℂ) : chg v₀ A (j x) = (x.1, x.2 + φ x.1) := Homeomorph.apply_symm_apply _ _
    let G : (Fin d → ℂ) → ℂ := fun v ↦ (chg v₀ A v).2 - φ (chg v₀ A v).1
    have hGj (x : (Fin e → ℂ) × ℂ) : G (j x) = x.2 := by
      change (chg v₀ A (j x)).2 - φ (chg v₀ A (j x)).1 = x.2
      rw [hchg]
      exact add_sub_cancel_right _ _
    have hcont (x) (hx : x ∈ AA ×ˢ BB) : ContinuousAt j x :=
      (continuousOn_iff_continuous_domRestrict.mpr hj.continuous).continuousAt ((Metric.isOpen_ball.prod Metric.isOpen_ball).mem_nhds hx)
    have key := forall_notMem_branchLocus hW hr hn hinj (A := AA) (B := BB) (B₀ := {0}ᶜ) Metric.isOpen_ball (convex_ball _ _) Metric.isOpen_ball
      (convex_ball _ _) ⟨0, Metric.mem_ball_self hρ⟩ isOpen_compl_singleton (fun B₁ h1 h2 h3 _ ↦ isConnected_inter_compl_zero h1 h2 h3) hj
      (fun x hx ↦ (hρs hx).1.1) (G := G) (fun x hx ↦ ?_) (fun x hx ↦ ?_) (fun x _ hx0 ↦ ?_) (fun x hx hx0 hxZ ↦ ?_) (a₀ := z₁) hz₁
      (fun w hw hwZ ↦ ?_)
    · refine key (z₀, 0) (Set.mk_mem_prod (Metric.mem_ball_self hρ) (Metric.mem_ball_self hρ)) ?_
      change (chg v₀ A).symm (z₀, 0 + φ z₀) ∈ branchLocus r
      rw [zero_add]
      exact hS
    · have h3 : AnalyticAt ℂ φ (chg v₀ A (j x)).1 := by
        rw [hchg]
        exact (hρs hx).2
      refine (analyticAt_snd.comp (analyticAt_chg v₀ A (j x))).sub ?_
      exact AnalyticAt.comp (g := φ) (f := fun v ↦ (chg v₀ A v).1) h3 (analyticAt_fst.comp (analyticAt_chg v₀ A (j x)))
    · have h3 : ContinuousAt (fun t : ℂ ↦ j (x.1, t)) x.2 :=
        ContinuousAt.comp (g := j) (f := fun t : ℂ ↦ (x.1, t)) (hcont x hx) (continuousAt_const.prodMk continuousAt_id)
      refine h3.tendsto.frequently ?_
      have h4 : ∃ᶠ t in 𝓝 x.2, t ≠ 0 := by
        by_cases hx0 : x.2 = 0
        · rw [hx0]
          have h5 : ∃ᶠ t in 𝓝[≠] (0 : ℂ), t ∈ ({0}ᶜ : Set ℂ) := Eventually.frequently eventually_mem_nhdsWithin
          exact h5.filter_mono nhdsWithin_le_nhds
        · exact (isOpen_ne.eventually_mem hx0).frequently
      refine h4.mono fun t ht ↦ ?_
      rw [hGj]
      exact ht
    · rw [hGj]
      exact not_not.mp hx0
    · have h3 := (hρs hx).1.2 hxZ
      exact hx0 (by simpa using h3)
    · have h3 := (hρs (Set.mk_mem_prod hz₁ hw)).1.2 hwZ
      have h4 : w = 0 := by simpa using h3
      refine hz₁S ?_
      have h5 : j (z₁, w) = (chg v₀ A).symm (z₁, φ z₁) := by
        change (chg v₀ A).symm (z₁, w + φ z₁) = _
        rw [h4, zero_add]
      rw [Set.mem_preimage, ← h5]
      exact hwZ
  · -- vertical lines
    intro z₀ w₀ D hD hDne hO hvert hfreq
    have h1 := (hvert.and (hΩo.mem_nhds hO)).and ((continuousAt_fst (p := (z₀, w₀))).eventually hD.eventually_analyticAt)
    obtain ⟨ρ, hρ, hρs⟩ := Metric.mem_nhds_iff.mp h1
    rw [← ball_prod_same] at hρs
    obtain ⟨w₁, hw₁S, hw₁⟩ := (hfreq.and_eventually (Metric.ball_mem_nhds w₀ hρ)).exists
    have hw₁O : (z₀, w₁) ∈ (chg v₀ A).symm ⁻¹' Ω := (hρs (Set.mk_mem_prod (Metric.mem_ball_self hρ) hw₁)).1.2
    have hslice : ∀ᶠ z in 𝓝 z₀, (chg v₀ A).symm (z, w₁) ∉ branchLocus r :=
      (show Continuous fun z : Fin e → ℂ ↦ (z, w₁) by fun_prop).continuousAt.eventually (hcl hw₁O hw₁S)
    obtain ⟨σ, hσ, hσs⟩ := Metric.mem_nhds_iff.mp (hslice.and (Metric.ball_mem_nhds z₀ hρ))
    let AA : Set ℂ := Metric.ball w₀ ρ
    let BB : Set (Fin e → ℂ) := Metric.ball z₀ σ
    have hBB {z} (hz : z ∈ BB) : z ∈ Metric.ball z₀ ρ := (hσs hz).2
    have hDa : ∀ z ∈ BB, AnalyticAt ℂ D z := fun z hz ↦ (hρs (Set.mk_mem_prod (hBB hz) (Metric.mem_ball_self hρ))).2
    have hBBne : ∃ z ∈ BB, D z ≠ 0 := by
      obtain ⟨z, hz, hz'⟩ := (hDne.and_eventually (Metric.ball_mem_nhds z₀ hσ)).exists
      exact ⟨z, hz', hz⟩
    have hdense {z} (hz : z ∈ BB) : ∃ᶠ z' in 𝓝 z, D z' ≠ 0 := dense_ne_zero (B := BB) (convex_ball _ _).isPreconnected hDa hBBne hz
    let B₀ : Set (Fin e → ℂ) := BB ∩ {z | D z ≠ 0}
    have hB₀ : IsOpen B₀ := by
      have h2 : ContinuousOn D BB := fun z hz ↦ (hDa z hz).continuousAt.continuousWithinAt
      exact h2.isOpen_inter_preimage Metric.isOpen_ball isOpen_compl_singleton
    let j : ℂ × (Fin e → ℂ) → Fin d → ℂ := fun x ↦ (chg v₀ A).symm (x.2, x.1)
    have hjh : IsOpenEmbedding j := (chg v₀ A).symm.isOpenEmbedding.comp (Homeomorph.prodComm ℂ (Fin e → ℂ)).isOpenEmbedding
    have hj : IsOpenEmbedding ((AA ×ˢ BB).domRestrict j) :=
      hjh.comp (Metric.isOpen_ball.prod Metric.isOpen_ball).isOpenEmbedding_subtypeVal
    have hchg (x : ℂ × (Fin e → ℂ)) : chg v₀ A (j x) = (x.2, x.1) := Homeomorph.apply_symm_apply _ _
    let G : (Fin d → ℂ) → ℂ := fun v ↦ D (chg v₀ A v).1
    have hGj (x : ℂ × (Fin e → ℂ)) : G (j x) = D x.2 := by
      change D (chg v₀ A (j x)).1 = _
      rw [hchg]
    have hmem {x : ℂ × (Fin e → ℂ)} (hx : x ∈ AA ×ˢ BB) := hρs (Set.mk_mem_prod (hBB hx.2) hx.1)
    have key := forall_notMem_branchLocus hW hr hn hinj (A := AA) (B := BB) (B₀ := B₀) Metric.isOpen_ball (convex_ball _ _) Metric.isOpen_ball
      (convex_ball _ _) ⟨z₀, Metric.mem_ball_self hσ⟩ hB₀ (fun B₁ h2 h3 h4 h5 ↦ ?_) hj (fun x hx ↦ (hmem hx).1.2) (G := G)
      (fun x hx ↦ ?_) (fun x hx ↦ ?_) (fun x hx hx0 ↦ ?_) (fun x hx hx0 hxZ ↦ ?_) (a₀ := w₁) hw₁ (fun z hz ↦ (hσs hz).1)
    · exact key (w₀, z₀) (Set.mk_mem_prod (Metric.mem_ball_self hρ) (Metric.mem_ball_self hσ))
    · obtain ⟨b, hb⟩ := h4
      obtain ⟨z, hz, hzB⟩ := ((hdense (h5 hb)).and_eventually (h2.mem_nhds hb)).exists
      have h6 : B₁ ∩ B₀ = B₁ ∩ {z | D z ≠ 0} := by
        ext z
        exact ⟨fun h ↦ ⟨h.1, h.2.2⟩, fun h ↦ ⟨h.1, h5 h.1, h.2⟩⟩
      rw [h6]
      exact ⟨⟨z, hzB, hz⟩, isPreconnected_ne_zero h2 ⟨⟨b, hb⟩, h3.isPreconnected⟩ (fun z hz ↦ hDa z (h5 hz)) ⟨z, hzB, hz⟩⟩
    · have h6 : AnalyticAt ℂ D (chg v₀ A (j x)).1 := by
        rw [hchg]
        exact hDa x.2 hx.2
      exact AnalyticAt.comp (g := D) (f := fun v ↦ (chg v₀ A v).1) h6 (analyticAt_fst.comp (analyticAt_chg v₀ A (j x)))
    · have h6 : ContinuousAt (fun z ↦ j (x.1, z)) x.2 := (hjh.continuous.comp (by fun_prop : Continuous fun z : Fin e → ℂ ↦ (x.1, z))).continuousAt
      refine h6.tendsto.frequently ((hdense hx.2).mono fun z hz ↦ ?_)
      rw [hGj]
      exact hz
    · rw [hGj]
      by_contra hne
      exact hx0 ⟨hx.2, hne⟩
    · exact hx0.2 ((hmem hx).1.1 hxZ)

end Rigid

end SGA.SGA1.ExposeXII
