/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.Cohomology.CechProjector
import SGA.SGA1.ExposeXII.HigherDirectImages
import SGA.SGA1.ExposeXII.RelativeCharts

/-!
# SGA 1, XII.4.2: the cohomology of `𝒪(d)` on projective space over a polydisc, for `-r ≤ d < 0`

We use the charts of `ℙʳ × 𝔸^τ` from `RelativeCharts`. Let `M` be a module with the generators and transition functions
of `𝒪(d)` (`RelativeCharts.TwistData`). Let `-r ≤ d < 0`, let `B ⊆ ℂ^τ` be open and let `W_B ⊆ X^an` be the part over `B`.

If the sets `φ⁻¹(⋂_{i ∈ I} U_i) ∩ W_B` are acyclic for `M^an`, then `Hᵖ(W_B, M^an) = 0` for all `p`
(`RelativeCharts.TwistData.subsingleton_H'`). The proof is Serre's: the sections of `M^an` on these sets are homogeneous
holomorphic functions of degree `d`, and the Laurent projectors give a contraction of the Čech complex.
-/

noncomputable section

open CategoryTheory Topology TopologicalSpace Opposite AlgebraicGeometry AnalyticGeometry

namespace SGA.SGA1.ExposeXII.AnalyticGluing.RelativeCharts

open AffineAnalytification LocallyRingedSpace.Modules

attribute [local instance] SchemePoints.sectionsAlgebra AnalyticGluing.finitePresentation_sections

variable {X : Scheme.{0}} [X.Over (Spec (.of ℂ))] [LocallyOfFiniteType (X ↘ Spec (.of ℂ))]
  [IsSeparated (X ↘ Spec (.of ℂ))] {r : ℕ} {τ : Type} [Fintype τ] (C : RelativeCharts X r τ)

/-- A module with the generators and the transition functions of `𝒪(d)`. -/
structure TwistData (M : X.toLocallyRingedSpace.Modules) (d : ℤ) where
  /-- the generators -/
  gen : ∀ i, M.presheaf.obj (op (C.U i : X.Opens))
  bij : ∀ i (V : X.Opens) (hV : V ≤ (C.U i : X.Opens)), Function.Bijective
    fun a : X.toLocallyRingedSpace.presheaf.obj (op V) ↦ a • M.presheaf.map (homOfLE hV).op (gen i)
  /-- the transition functions -/
  trans : ∀ k l, X.toLocallyRingedSpace.presheaf.obj (op ((C.U k : X.Opens) ⊓ (C.U l : X.Opens)))
  gen_res : ∀ k l, M.presheaf.map (homOfLE inf_le_right).op (gen l) =
    trans k l • M.presheaf.map (homOfLE inf_le_left).op (gen k)
  value_trans : ∀ k l z y (h : C.pt z y ∈ (Opens.map (toScheme X).base).obj ((C.U k : X.Opens) ⊓ (C.U l : X.Opens))),
    value ((toScheme X).c.app (op ((C.U k : X.Opens) ⊓ (C.U l : X.Opens))) (trans k l)) (C.pt z y) h =
      (z.1 l / z.1 k) ^ d

namespace TwistData

variable {C} {M : X.toLocallyRingedSpace.Modules} {d : ℤ} (D : C.TwistData M d)

/-- The generator of `M^an` on `φ⁻¹(U_i)`. -/
def genAn (i : Fin (r + 1)) : ((modulesAn X).obj M).presheaf.obj (op (C.UAn i)) :=
  unitSections (toScheme X) M (C.U i : X.Opens) (D.gen i)

lemma bijective_smul_genAn (i : Fin (r + 1)) (W : Opens (analyticSpace X).toPresheafedSpace) (hW : W ≤ C.UAn i) :
    Function.Bijective fun b : (analyticSpace X).presheaf.obj (op W) ↦
      b • ((modulesAn X).obj M).presheaf.map (homOfLE hW).op (D.genAn i) :=
  bijective_smul_unitSections (toScheme X) M (D.gen i) (D.bij i) W hW

/-- The coefficient of a section of `M^an` with respect to the generator. -/
def coeff (i : Fin (r + 1)) (W : Opens (analyticSpace X).toPresheafedSpace) (hW : W ≤ C.UAn i) :
    ((modulesAn X).obj M).presheaf.obj (op W) ≃+ (analyticSpace X).presheaf.obj (op W) :=
  (AddEquiv.ofBijective (smulRes _ hW (D.genAn i)) (D.bijective_smul_genAn i W hW)).symm

lemma coeff_smul (i : Fin (r + 1)) (W : Opens (analyticSpace X).toPresheafedSpace) (hW : W ≤ C.UAn i)
    (b : (analyticSpace X).presheaf.obj (op W)) :
    D.coeff i W hW (b • ((modulesAn X).obj M).presheaf.map (homOfLE hW).op (D.genAn i)) = b :=
  (AddEquiv.ofBijective (smulRes _ hW (D.genAn i)) (D.bijective_smul_genAn i W hW)).symm_apply_apply b

lemma smul_coeff (i : Fin (r + 1)) (W : Opens (analyticSpace X).toPresheafedSpace) (hW : W ≤ C.UAn i)
    (s : ((modulesAn X).obj M).presheaf.obj (op W)) :
    D.coeff i W hW s • ((modulesAn X).obj M).presheaf.map (homOfLE hW).op (D.genAn i) = s :=
  (AddEquiv.ofBijective (smulRes _ hW (D.genAn i)) (D.bijective_smul_genAn i W hW)).apply_symm_apply s

/-- The transition function, as an analytic function. -/
def transAn (k l : Fin (r + 1)) (W : Opens (analyticSpace X).toPresheafedSpace) (hk : W ≤ C.UAn k) (hl : W ≤ C.UAn l) :
    (analyticSpace X).presheaf.obj (op W) :=
  (analyticSpace X).presheaf.map (homOfLE (fun _ hx ↦ ⟨hk hx, hl hx⟩ :
    W ≤ (Opens.map (toScheme X).base).obj ((C.U k : X.Opens) ⊓ (C.U l : X.Opens)))).op
      (sectionsRingHom (toScheme X) ((C.U k : X.Opens) ⊓ (C.U l : X.Opens)) (D.trans k l))

lemma genAn_res (k l : Fin (r + 1)) (W : Opens (analyticSpace X).toPresheafedSpace) (hk : W ≤ C.UAn k) (hl : W ≤ C.UAn l) :
    ((modulesAn X).obj M).presheaf.map (homOfLE hl).op (D.genAn l) =
      D.transAn k l W hk hl • ((modulesAn X).obj M).presheaf.map (homOfLE hk).op (D.genAn k) := by
  have hkl : W ≤ (Opens.map (toScheme X).base).obj ((C.U k : X.Opens) ⊓ (C.U l : X.Opens)) := fun _ hx ↦ ⟨hk hx, hl hx⟩
  rw [← map_map_homOfLE _ ((Opens.map (toScheme X).base).monotone inf_le_right) hkl, genAn,
    ← unitSections_map (h := (inf_le_right : (C.U k : X.Opens) ⊓ (C.U l : X.Opens) ≤ (C.U l : X.Opens))), D.gen_res,
    unitSections_smul, unitSections_map, map_smul_map]
  rfl

lemma coeff_trans (k l : Fin (r + 1)) (W : Opens (analyticSpace X).toPresheafedSpace) (hk : W ≤ C.UAn k) (hl : W ≤ C.UAn l)
    (s : ((modulesAn X).obj M).presheaf.obj (op W)) :
    D.coeff k W hk s = D.coeff l W hl s * D.transAn k l W hk hl := by
  conv_lhs => rw [← D.smul_coeff l W hl s, D.genAn_res k l W hk hl, ← mul_smul, coeff_smul]

lemma coeff_map (k : Fin (r + 1)) {W W' : Opens (analyticSpace X).toPresheafedSpace} (hk : W ≤ C.UAn k) (h : W' ≤ W)
    (s : ((modulesAn X).obj M).presheaf.obj (op W)) :
    D.coeff k W' (h.trans hk) (((modulesAn X).obj M).presheaf.map (homOfLE h).op s) =
      (analyticSpace X).presheaf.map (homOfLE h).op (D.coeff k W hk s) := by
  conv_lhs => rw [← D.smul_coeff k W hk s, map_smul_map, coeff_smul]

variable {B : Set (τ → ℂ)} {WB : Opens (analyticSpace X)}

/-- The function `zₖ^b` on `(ℂ*)^σ × B`. -/
def zPow (B : Set (τ → ℂ)) (k : Fin (r + 1)) (b : ℤ) : coordTorus (Fin (r + 1)) → B → ℂ := fun z _ ↦ z.1 k ^ b

/-- The values of a section of `M^an`, multiplied by `zₖ^d`. -/
def evT (k : Fin (r + 1)) (W : Opens (analyticSpace X).toPresheafedSpace) (hk : W ≤ C.UAn k) (hW : ∀ z (y : B), C.pt z y.1 ∈ W) :
    ((modulesAn X).obj M).presheaf.obj (op W) →+ (coordTorus (Fin (r + 1)) → B → ℂ) :=
  (AddMonoidHom.mulRight (zPow B k d)).comp ((C.ev W hW).toAddMonoidHom.comp (D.coeff k W hk).toAddMonoidHom)

lemma evT_apply (k : Fin (r + 1)) (W : Opens (analyticSpace X).toPresheafedSpace) (hk : W ≤ C.UAn k)
    (hW : ∀ z (y : B), C.pt z y.1 ∈ W) (s : ((modulesAn X).obj M).presheaf.obj (op W)) :
    D.evT k W hk hW s = C.ev W hW (D.coeff k W hk s) * zPow B k d :=
  rfl

lemma evT_indep (k l : Fin (r + 1)) (W : Opens (analyticSpace X).toPresheafedSpace) (hk : W ≤ C.UAn k) (hl : W ≤ C.UAn l)
    (hW : ∀ z (y : B), C.pt z y.1 ∈ W) : D.evT k W hk hW = D.evT l W hl hW := by
  ext s z y
  rw [evT_apply, evT_apply, D.coeff_trans k l W hk hl, map_mul]
  have hv : C.ev W hW (D.transAn k l W hk hl) z y = (z.1 l / z.1 k) ^ d := by
    rw [transAn, ev_apply]
    refine (value_res _ _ (C.pt z y.1) (hW z y)).trans ?_
    exact D.value_trans k l z y.1 _
  change C.ev W hW (D.coeff l W hl s) z y * C.ev W hW (D.transAn k l W hk hl) z y * z.1 k ^ d =
    C.ev W hW (D.coeff l W hl s) z y * z.1 l ^ d
  rw [hv, mul_assoc, ← mul_zpow, div_mul_cancel₀ _ (z.2 k)]

lemma evT_map (k : Fin (r + 1)) {W W' : Opens (analyticSpace X).toPresheafedSpace} (hk : W ≤ C.UAn k) (h : W' ≤ W)
    (hW : ∀ z (y : B), C.pt z y.1 ∈ W) (hW' : ∀ z (y : B), C.pt z y.1 ∈ W')
    (s : ((modulesAn X).obj M).presheaf.obj (op W)) :
    D.evT k W' (h.trans hk) hW' (((modulesAn X).obj M).presheaf.map (homOfLE h).op s) = D.evT k W hk hW s := by
  rw [evT_apply, evT_apply, D.coeff_map k hk h, C.ev_map W W' hW h hW']

omit [Fintype τ] in
lemma zPow_mul_neg (k : Fin (r + 1)) (b : ℤ) : zPow B k b * zPow B k (-b) = 1 := by
  funext z y
  change z.1 k ^ b * z.1 k ^ (-b) = 1
  rw [← zpow_add₀ (z.2 k), add_neg_cancel, zpow_zero]

lemma evT_injective (hWB : C.IsPreimage B WB) (k : Fin (r + 1)) (W : Opens (analyticSpace X).toPresheafedSpace) (hk : W ≤ C.UAn k)
    (hWW : W ≤ WB) (hW : ∀ z (y : B), C.pt z y.1 ∈ W) : Function.Injective (D.evT k W hk hW) := by
  intro s t hst
  rw [evT_apply, evT_apply] at hst
  have h := congrArg (· * zPow B k (-d)) hst
  simp only [mul_assoc, zPow_mul_neg, mul_one] at h
  exact (D.coeff k W hk).injective (C.ev_injective hWB k W hk hWW hW h)

omit [Fintype τ] in
lemma mul_zPow_mem [Fintype τ] {I : Finset (Fin (r + 1))} {k : Fin (r + 1)} (hk : k ∈ I) {a : ℤ} (b : ℤ)
    {g : coordTorus (Fin (r + 1)) → B → ℂ} (hg : g ∈ homogeneousAnalyticParam a B I) :
    g * zPow B k b ∈ homogeneousAnalyticParam (a + b) B I := by
  obtain ⟨F, hF, hFd, hFg⟩ := hg
  refine ⟨fun w ↦ F w * w (Sum.inl k) ^ b, fun w hw ↦ (hF w hw).mul ?_, fun c hc z hz y hy ↦ ?_, fun z y ↦ ?_⟩
  · exact ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin (r + 1) ⊕ τ ↦ ℂ) (Sum.inl k)).analyticAt w).fun_zpow
      (hw.1 k hk)
  · simp only [hFd c hc z hz y hy, Sum.elim_inl, Pi.smul_apply, smul_eq_mul, mul_zpow, zpow_add₀ hc]
    ring
  · change g z y * z.1 k ^ b = _
    rw [hFg]
    rfl

/-- The sections of `M^an` on `φ⁻¹(⋂_{i ∈ I} U_i) ∩ W_B`, as homogeneous functions of degree `d`. -/
lemma range_evT (hWB : C.IsPreimage B WB) {m : ℕ} (x : Fin (m + 1) → Fin (r + 1)) (k : Fin (r + 1))
    (hkI : k ∈ Finset.univ.image x) (hk : TopCat.Presheaf.cechOpen (C.cover WB) x ≤ C.UAn k) :
    Set.range (D.evT k (TopCat.Presheaf.cechOpen (C.cover WB) x) hk (C.pt_mem_cechOpen hWB x)) =
      homogeneousAnalyticParam d B (Finset.univ.image x) := by
  ext h
  constructor
  · rintro ⟨s, rfl⟩
    have h₁ : C.ev _ (C.pt_mem_cechOpen hWB x) (D.coeff k _ hk s) ∈
        homogeneousAnalyticParam 0 B (Finset.univ.image x) := by
      rw [← SetLike.mem_coe, ← C.range_ev hWB x]
      exact ⟨_, rfl⟩
    have h₂ := mul_zPow_mem hkI d h₁
    rw [zero_add] at h₂
    exact h₂
  · intro hh
    have h₁ : h * zPow B k (-d) ∈ homogeneousAnalyticParam 0 B (Finset.univ.image x) := by
      have := mul_zPow_mem hkI (-d) hh
      rwa [add_neg_cancel] at this
    rw [← SetLike.mem_coe, ← C.range_ev hWB x] at h₁
    obtain ⟨a, ha⟩ := h₁
    refine ⟨(D.coeff k _ hk).symm a, ?_⟩
    rw [evT_apply, AddEquiv.apply_symm_apply, ha, mul_assoc, mul_comm (zPow B k (-d)), zPow_mul_neg, mul_one]

section Cech

variable (hB : IsOpen B) (hWB : C.IsPreimage B WB)

/-- The values of a section on `φ⁻¹(⋂_{i ∈ I} U_i) ∩ W_B`. -/
def embed {m : ℕ} (x : Fin (m + 1) → Fin (r + 1)) :
    ((modulesAn X).obj M).toAbSheaf.obj.obj (op (TopCat.Presheaf.cechOpen (C.cover WB) x)) →+
      homogeneousAnalyticParam (σ := Fin (r + 1)) d B Finset.univ :=
  AddMonoidHom.codRestrict (D.evT (x 0) (TopCat.Presheaf.cechOpen (C.cover WB) x)
    ((TopCat.Presheaf.cechOpen_le _ x 0).trans inf_le_left) (C.pt_mem_cechOpen hWB x)) _ fun s ↦ by
      refine homogeneousAnalyticParam_mono (Finset.subset_univ (Finset.univ.image x)) ?_
      rw [← SetLike.mem_coe, ← D.range_evT hWB x (x 0) (Finset.mem_image_of_mem x (Finset.mem_univ 0))
        ((TopCat.Presheaf.cechOpen_le _ x 0).trans inf_le_left)]
      exact ⟨s, rfl⟩

lemma embed_injective {m : ℕ} (x : Fin (m + 1) → Fin (r + 1)) : Function.Injective (D.embed hWB x) := fun _ _ h ↦
  D.evT_injective hWB (x 0) _ _ ((TopCat.Presheaf.cechOpen_le _ x 0).trans inf_le_right) _
    (congrArg Subtype.val h)

lemma embed_map {m m' : ℕ} (x : Fin (m + 1) → Fin (r + 1)) (y : Fin (m' + 1) → Fin (r + 1))
    (h : TopCat.Presheaf.cechOpen (C.cover WB) x ≤ TopCat.Presheaf.cechOpen (C.cover WB) y)
    (s : ((modulesAn X).obj M).toAbSheaf.obj.obj (op (TopCat.Presheaf.cechOpen (C.cover WB) y))) :
    D.embed hWB x (((modulesAn X).obj M).toAbSheaf.obj.map (homOfLE h).op s) = D.embed hWB y s := by
  refine Subtype.ext ?_
  have h₁ := D.evT_indep (x 0) (y 0) (TopCat.Presheaf.cechOpen (C.cover WB) x)
    ((TopCat.Presheaf.cechOpen_le _ x 0).trans inf_le_left)
    (h.trans ((TopCat.Presheaf.cechOpen_le _ y 0).trans inf_le_left)) (C.pt_mem_cechOpen hWB x)
  refine (congrArg (fun f ↦ f (((modulesAn X).obj M).presheaf.map (homOfLE h).op s)) h₁).trans ?_
  exact D.evT_map (y 0) _ h (C.pt_mem_cechOpen hWB y) _ s

lemma range_embed {m : ℕ} (x : Fin (m + 1) → Fin (r + 1))
    (t : homogeneousAnalyticParam (σ := Fin (r + 1)) d B Finset.univ) :
    t ∈ Set.range (D.embed hWB x) ↔
      (t : coordTorus (Fin (r + 1)) → B → ℂ) ∈ homogeneousAnalyticParam d B (Finset.univ.image x) := by
  rw [← SetLike.mem_coe (p := homogeneousAnalyticParam d B (Finset.univ.image x)),
    ← D.range_evT hWB x (x 0) (Finset.mem_image_of_mem x (Finset.mem_univ 0))
      ((TopCat.Presheaf.cechOpen_le _ x 0).trans inf_le_left)]
  constructor
  · rintro ⟨s, rfl⟩
    exact ⟨s, rfl⟩
  · rintro ⟨s, hs⟩
    exact ⟨s, Subtype.ext hs⟩

include hB D hWB in
/-- The Čech complex of `M^an` is exact in positive degrees. -/
theorem cechComplex_exactAt (hd : -((r : ℤ) + 1) < d) (hd₀ : d < 0) (p : ℕ) :
    (TopCat.Presheaf.cechComplex (C.cover WB) ((modulesAn X).obj M).toAbSheaf.obj).ExactAt (p + 1) := by
  have hcard : -(Fintype.card (Fin (r + 1)) : ℤ) < d := by
    rw [Fintype.card_fin]
    push_cast
    exact hd
  let T := homogeneousAnalyticParam (σ := Fin (r + 1)) d B Finset.univ
  refine TopCat.Presheaf.cechComplex_exactAt_of_embedding _ _ (fun x ↦ D.embed hWB x)
    (fun x y h s ↦ D.embed_map hWB x y h s) (fun x ↦ D.embed_injective hWB x) p fun c hc hdc ↦ ?_
  obtain ⟨a, ha, b, hb, hcab⟩ := TopCat.Presheaf.exists_cechDConst_add_of_projectors
    (π := fun j ↦ torusProjParam d hB j) (fun _ ↦ (⊥ : AddSubgroup T))
    (fun I ↦ (homogeneousAnalyticParam d B I).comap T.subtype)
    (fun I J h ↦ AddSubgroup.comap_mono (homogeneousAnalyticParam_mono h))
    (fun j I t ht ↦ torusProjParam_mem hB j ht) (fun j t _ ↦ torusProjParam_torusProjParam hB j t)
    (fun i j t _ ↦ torusProjParam_comm hB i j t) (fun j I hj t ht ↦ torusProjParam_eq_self hB hj ht)
    (fun t _ ht ↦ eq_zero_of_torusProjParam_eq_zero hB hcard hd₀ ht) c
    (fun x ↦ (D.range_embed hWB x (c x)).mp (hc x)) hdc
  refine ⟨b, fun y ↦ (D.range_embed hWB y (b y)).mpr (hb y), ?_⟩
  have ha0 : a = 0 := funext fun x ↦ ha x
  rw [hcab, ha0, zero_add]

include hB D hWB in
/-- `M^an` has no sections on `W_B`. -/
theorem subsingleton_sections (hd : -((r : ℤ) + 1) < d) (hd₀ : d < 0) :
    Subsingleton (((modulesAn X).obj M).toAbSheaf.obj.obj (op (⨆ i, C.cover WB i))) := by
  refine subsingleton_of_forall_eq 0 fun s ↦ ?_
  have hle (i : Fin (r + 1)) : TopCat.Presheaf.cechOpen (C.cover WB) (fun _ : Fin 1 ↦ i) ≤ ⨆ i, C.cover WB i :=
    (TopCat.Presheaf.cechOpen_le _ _ 0).trans (le_iSup (C.cover WB) i)
  let s' (i : Fin (r + 1)) := ((modulesAn X).obj M).toAbSheaf.obj.map (homOfLE (hle i)).op s
  -- the values do not depend on the chart
  have hconst (i j : Fin (r + 1)) : D.embed hWB _ (s' i) = D.embed hWB _ (s' j) := by
    have hij (k : Fin 2) : TopCat.Presheaf.cechOpen (C.cover WB) ![i, j] ≤
        TopCat.Presheaf.cechOpen (C.cover WB) (fun _ : Fin 1 ↦ ![i, j] k) := by
      refine le_iInf fun _ ↦ TopCat.Presheaf.cechOpen_le _ _ k
    have h₁ := D.embed_map hWB ![i, j] (fun _ : Fin 1 ↦ i) (hij 0) (s' i)
    have h₂ := D.embed_map hWB ![i, j] (fun _ : Fin 1 ↦ j) (hij 1) (s' j)
    rw [← h₁, ← h₂]
    congr 1
    exact (map_map_homOfLE ((modulesAn X).obj M) (hle i) (hij 0) s).trans
      (map_map_homOfLE ((modulesAn X).obj M) (hle j) (hij 1) s).symm
  have hr : 1 ≤ r := by omega
  let i₀ : Fin (r + 1) := ⟨0, by omega⟩
  let i₁ : Fin (r + 1) := ⟨1, by omega⟩
  have h01 : i₀ ≠ i₁ := by
    intro h
    exact absurd (congrArg Fin.val h) (by simp [i₀, i₁])
  set t := D.embed hWB _ (s' i₀) with ht
  have hmem (i : Fin (r + 1)) : (t : coordTorus (Fin (r + 1)) → B → ℂ) ∈ homogeneousAnalyticParam d B {i} := by
    have h₁ := (D.range_embed hWB (fun _ : Fin 1 ↦ i) t).mp ⟨s' i, hconst i i₀⟩
    have h₂ : Finset.univ.image (fun _ : Fin 1 ↦ i) = {i} := Finset.image_const Finset.univ_nonempty i
    rwa [h₂] at h₁
  have ht0 : t = 0 := by
    have h₁ : torusProjParam d hB i₀ t = t :=
      torusProjParam_eq_self hB (I := {i₁}) (by simpa using h01) (hmem i₁)
    have h₂ := torusProjParam_mem hB i₀ (hmem i₀)
    rw [Finset.erase_singleton] at h₂
    have h₃ := eq_zero_of_mem_empty hd₀ h₂
    rw [h₁] at h₃
    exact Subtype.ext h₃
  have hs0 (i : Fin (r + 1)) : s' i = 0 := by
    apply D.embed_injective hWB _
    rw [hconst i i₀, ← ht, ht0, map_zero]
  refine TopCat.Sheaf.eq_of_locally_eq' ((modulesAn X).obj M).toAbSheaf
    (fun i ↦ TopCat.Presheaf.cechOpen (C.cover WB) (fun _ : Fin 1 ↦ i)) (⨆ i, C.cover WB i)
    (fun i ↦ homOfLE (hle i)) (iSup_mono fun i ↦ ?_) s 0 fun i ↦ ?_
  · rw [TopCat.Presheaf.cechOpen_const]
  · exact (hs0 i).trans (map_zero _).symm

include hB D hWB in
/-- If the intersections of the cover are acyclic for `M^an`, then `Hᵖ(W_B, M^an) = 0` for all `p`. -/
theorem subsingleton_H' (hd : -((r : ℤ) + 1) < d) (hd₀ : d < 0)
    (hL : ∀ {m : ℕ} (x : Fin (m + 1) → Fin (r + 1)) (q : ℕ),
      Subsingleton (((modulesAn X).obj M).toAbSheaf.H' (q + 1) (TopCat.Presheaf.cechOpen (C.cover WB) x)))
    (hU : ⨆ i, C.UAn i = ⊤) (p : ℕ) : Subsingleton (((modulesAn X).obj M).toAbSheaf.H' p WB) := by
  have hcov : ⨆ i, C.cover WB i = WB := by
    rw [← iSup_inf_eq, hU, top_inf_eq]
  cases p with
  | zero =>
    have := D.subsingleton_sections hB hWB hd hd₀
    rw [hcov] at this
    exact (CategoryTheory.Sheaf.H'.equiv₀ ((modulesAn X).obj M).toAbSheaf WB).injective.subsingleton
  | succ p =>
    have h := (TopCat.Sheaf.cechComplex_exactAt_iff_subsingleton_H' (C.cover WB) p
      ((modulesAn X).obj M).toAbSheaf hL).mp (D.cechComplex_exactAt hB hWB hd hd₀ p)
    rwa [hcov] at h

end Cech

end TwistData

end SGA.SGA1.ExposeXII.AnalyticGluing.RelativeCharts
