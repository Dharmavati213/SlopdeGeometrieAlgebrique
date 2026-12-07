/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA3.ExposeXII.CentralMultSubgroups
import SGA.SGA3.ExposeXII.CentralTorusWeights

/-!
# SGA 3, Exposé XII: a maximal torus contains the central subgroups of multiplicative type

* `le_of_isMultSubgroup_of_le`: let `G` be a smooth connected affine group over an algebraically closed field, with a central maximal torus `K`. A subgroup of
  multiplicative type of `G` that contains `K` is equal to `K`.
* `le_maximalTorus_of_isCentralSubgroup`: 4.5. Let `G` be a smooth affine group over `S` with connected geometric fibres. A maximal torus of `G_T` contains every
  central subgroup of multiplicative type.
* `image_le_maximalTorus`: 4.5 for central homomorphisms.
* `IsReductiveCentre.le_maximalTorus`: 4.6. The reductive centre is contained in every maximal torus.
-/

set_option backward.isDefEq.respectTransparency.types false

universe u

open CategoryTheory Limits Opposite AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory TensorProduct Matrix IsLocalRing
open MonObj SGA.SGA3.ExposeVIII SGA.SGA3.ExposeIX SGA.SGA3.ExposeX SGA.SGA3.ExposeXI GroupScheme

namespace SGA.SGA3.ExposeXII

section Field

variable {Ω : Type u} [Field Ω] {G : Grp (Over (Spec (.of Ω)))} {C : Type u} [CommRing C] [HopfAlgebra Ω C] (eG : G ≅ specGrp Ω C)
  {M M' : Type u} [CommGroup M] [CommGroup M']

/-- A homomorphism `D(M) ⟶ G` as a homomorphism of spectra. -/
noncomputable def diagHomOf (φ : HomSections (Grp.mk (diagonalizableGroup (Spec (.of Ω)) M)) G (Over.mk (𝟙 (Spec (.of Ω))))) :
    DiagHom M C (ExposeXI.specOver Ω Ω) :=
  precompSections (diagonalizableGroupSpecIso Ω).inv (postcompSections eG.hom (φ.res fieldOverIso.hom))

lemma diagHomOf_app (φ : HomSections (Grp.mk (diagonalizableGroup (Spec (.of Ω)) M)) G (Over.mk (𝟙 (Spec (.of Ω))))) {Z : Over (Spec (.of Ω))}
    (f : Z ⟶ ExposeXI.specOver Ω Ω) (x : Z ⟶ (specGrp Ω (MonoidAlgebra Ω M)).X) :
    HomSections.app (diagHomOf eG φ) f x = φ.app (f ≫ fieldOverIso.hom) (x ≫ (diagonalizableGroupSpecIso Ω).inv.hom.hom) ≫ eG.hom.hom.hom := by
  rw [diagHomOf, precompSections_app, postcompSections_app, HomSections.res_app]

lemma diagHomOf_injective {φ φ' : HomSections (Grp.mk (diagonalizableGroup (Spec (.of Ω)) M)) G (Over.mk (𝟙 (Spec (.of Ω))))}
    (h : diagHomOf eG φ = diagHomOf eG φ') : φ = φ' := by
  refine HomSections.ext_app fun Z f x ↦ ?_
  have h1 := congrArg (fun χ : DiagHom M C (ExposeXI.specOver Ω Ω) ↦
    HomSections.app χ (f ≫ fieldOverIso.inv) (x ≫ (diagonalizableGroupSpecIso Ω).hom.hom.hom)) h
  have hi : (diagonalizableGroupSpecIso (M := M) Ω).hom.hom.hom ≫ (diagonalizableGroupSpecIso (M := M) Ω).inv.hom.hom = 𝟙 _ :=
    congr(($((diagonalizableGroupSpecIso (M := M) Ω).hom_inv_id)).hom.hom)
  have he : eG.hom.hom.hom ≫ eG.inv.hom.hom = 𝟙 _ := congr(($(eG.hom_inv_id)).hom.hom)
  simp only [diagHomOf_app, Category.assoc, Iso.inv_hom_id, Category.comp_id, hi] at h1
  have h2 := congrArg (· ≫ eG.inv.hom.hom) h1
  simpa only [Category.assoc, he, Category.comp_id] using h2

/-- The composition of a homomorphism `D(M) ⟶ G` with `D(v) : D(M') ⟶ D(M)`. -/
lemma diagHomOf_comp (φ : HomSections (Grp.mk (diagonalizableGroup (Spec (.of Ω)) M)) G (Over.mk (𝟙 (Spec (.of Ω))))) (v : M →* M') :
    diagHomOf eG (compSections φ (constSections (Grp.ofHom (diagonalizableMap (Spec (.of Ω)) v)) _)) = precompSections (diagMap Ω v) (diagHomOf eG φ) := by
  refine HomSections.ext_app fun Z f x ↦ ?_
  rw [precompSections_app, diagHomOf_app, diagHomOf_app]
  congr 1
  change φ.app _ ((x ≫ (diagonalizableGroupSpecIso Ω).inv.hom.hom) ≫ diagonalizableMap (Spec (.of Ω)) v) = φ.app _ _
  congr 1
  have h1 := diagonalizableMap_comp_specIso (R := Ω) v
  have hi : (diagonalizableGroupSpecIso (M := M') Ω).inv.hom.hom ≫ (diagonalizableGroupSpecIso (M := M') Ω).hom.hom.hom = 𝟙 _ :=
    congr(($((diagonalizableGroupSpecIso (M := M') Ω).inv_hom_id)).hom.hom)
  have hi' : (diagonalizableGroupSpecIso (M := M) Ω).hom.hom.hom ≫ (diagonalizableGroupSpecIso (M := M) Ω).inv.hom.hom = 𝟙 _ :=
    congr(($((diagonalizableGroupSpecIso (M := M) Ω).hom_inv_id)).hom.hom)
  have h2 := congrArg (fun z ↦ x ≫ (diagonalizableGroupSpecIso (M := M') Ω).inv.hom.hom ≫ z ≫ (diagonalizableGroupSpecIso (M := M) Ω).inv.hom.hom) h1
  simp only [Category.assoc, hi', Category.comp_id] at h2
  rw [Category.assoc, h2, ← Category.assoc (diagonalizableGroupSpecIso (M := M') Ω).inv.hom.hom, hi, Category.id_comp, Category.assoc]

/-- The weights of a monomorphism `D(M) ⟶ Spec C` generate `M`. -/
lemma eq_top_of_isMonoSections {φ : HomSections (Grp.mk (diagonalizableGroup (Spec (.of Ω)) M)) G (Over.mk (𝟙 (Spec (.of Ω))))} (hφ : IsMonoSections φ)
    {N : ℕ} {a : Matrix (Fin N) (Fin N) C} (hgen : Algebra.adjoin Ω (Set.range fun p : Fin N × Fin N ↦ a p.1 p.2) = ⊤) (M₁ : Subgroup M)
    (h : ∀ i j m, (coefHom (diagHomOf eG φ) (a i j)).coeff m ≠ 0 → m ∈ M₁) : M₁ = ⊤ := by
  let ψ := coefHom (diagHomOf eG φ)
  let p : M →* M ⧸ M₁ := QuotientGroup.mk' M₁
  have h1 : (mapChar Ω p).comp ψ = (mapChar Ω (1 : M →* M ⧸ M₁)).comp ψ := by
    refine AlgHom.ext_of_adjoin_eq_top hgen ?_
    rintro _ ⟨⟨i, j⟩, rfl⟩
    change mapChar (R := Ω) Ω p (ψ (a i j)) = mapChar (R := Ω) Ω 1 (ψ (a i j))
    rw [← MonoidAlgebra.sum_coeff_single (ψ (a i j)), Finsupp.sum, map_sum, map_sum]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    refine (mapChar_single (R := Ω) p _ _).trans (Eq.trans ?_ (mapChar_single (R := Ω) 1 _ _).symm)
    have h2 : p m = 1 := (QuotientGroup.eq_one_iff m).mpr (h i j m (Finsupp.mem_support_iff.mp hm))
    rw [h2]
    rfl
  rw [← coefHom_precomp, ← coefHom_precomp] at h1
  have h2 := coefHom_injective h1
  rw [← diagHomOf_comp, ← diagHomOf_comp] at h2
  have hne : Nonempty (Over.mk (𝟙 (Spec (.of Ω)))).left := ⟨closedPoint Ω⟩
  have h3 := eq_of_constSections_diagonalizable (compSections_injective hφ (diagHomOf_injective eG h2))
  refine eq_top_iff.mpr fun m _ ↦ ?_
  have h4 : p m = 1 := DFunLike.congr_fun h3 m
  exact (QuotientGroup.eq_one_iff m).mp h4

variable [IsAlgClosed Ω]

/-- A subtorus over an algebraically closed field is the image of a monomorphism from `D(ℤ ^ r)`. -/
lemma exists_torusSections_mono {L : SubgroupSections G (Over.mk (𝟙 (Spec (.of Ω))))} (hL : IsTorusSubgroup L) :
    ∃ (r : ℕ) (φ : HomSections (Grp.mk (diagonalizableGroup (Spec (.of Ω)) (TorusChar.{u} r))) G (Over.mk (𝟙 (Spec (.of Ω))))), IsMonoSections φ ∧
      L = imageSections φ := by
  obtain ⟨r, hr⟩ := hL.2 (closedPoint Ω)
  obtain ⟨M, _, _, φ, hφ, e⟩ := exists_imageSections_of_isAlgClosed hL.1
  have h1 : HasTypeAt L (closedPoint Ω) M := hasTypeAt_of_imageSections (𝟙 _) hφ ((SubgroupSections.res_id _).trans e) _
  obtain ⟨ε⟩ := h1.unique hr
  let i := diagonalizableGroupIsoOfMulEquiv (Spec (.of Ω)) ε
  have hi : i.hom.hom.hom ≫ i.inv.hom.hom = 𝟙 _ := congr(($(i.hom_inv_id)).hom.hom)
  have hi' : i.inv.hom.hom ≫ i.hom.hom.hom = 𝟙 _ := congr(($(i.inv_hom_id)).hom.hom)
  refine ⟨r, precompSections i.inv φ, fun Z f x y hxy ↦ ?_, e.trans (SubgroupSections.ext_mem fun Z f x ↦ ?_)⟩
  · have h2 := hφ f hxy
    have h3 := congrArg (· ≫ i.hom.hom.hom) h2
    simpa only [Category.assoc, hi', Category.comp_id] using h3
  · rw [mem_imageSections, mem_imageSections]
    constructor
    · rintro ⟨y, rfl⟩
      refine ⟨y ≫ i.hom.hom.hom, ?_⟩
      rw [precompSections_app, Category.assoc, hi, Category.comp_id]
    · rintro ⟨y, rfl⟩
      exact ⟨y ≫ i.inv.hom.hom, rfl⟩

variable [IsAffineHom G.X.hom] [Smooth G.X.hom]

/-- Let `G` be a smooth connected affine group over an algebraically closed field, with a central maximal torus `K`. A subgroup of multiplicative type of `G`
that contains `K` is contained in `K`. -/
theorem le_of_isMultSubgroup_of_le [ConnectedSpace G.X.left] {K I : SubgroupSections G (Over.mk (𝟙 (Spec (.of Ω))))} (hK : Maximal IsTorusSubgroup K)
    (hc : IsCentralSubgroup K) (hI : IsMultSubgroup I) (hle : K ≤ I) : I ≤ K := by
  have hn := isNilpotent_fieldPoints_of_isCentralSubgroup hK hc
  obtain ⟨r, φK, hφK, rfl⟩ := exists_torusSections_mono hK.1
  obtain ⟨M, _, _, φ, hφ, rfl⟩ := exists_imageSections_of_isAlgClosed hI
  obtain ⟨v, hvs, hv⟩ := exists_surjective_of_le hφK hφ hle
  obtain ⟨C, _, _, ⟨eG⟩⟩ := exists_specGrp_iso (R := CommRingCat.of Ω) G
  have i1 := finiteType_of_specGrp_iso eG
  have i2 := isDomain_of_specGrp_iso eG
  obtain ⟨N, a, ha, hco, hgen⟩ := Bialgebra.exists_comul_matrix (k := Ω) (C := C)
  obtain ⟨ρ, hρ, hρinj, hρcl⟩ := exists_matrixHom ha hco hgen
  have hirr := isIrreducibleFor_fieldPoints hρ
  have hns : Group.IsNilpotent (FieldPoints Ω C) := Group.nilpotent_of_mulEquiv (MulEquiv.ofBijective _ (fieldPointsHom_bijective eG)).symm
  have hsol : Group.IsSolvable (FieldPoints Ω C) := inferInstance
  obtain ⟨x, hx, htop⟩ := exists_flag_of_isSolvable hirr
  have hcoef : coefHom (toDiagHom eG (torusIso Ω r) φK) = (mapChar Ω v).comp (coefHom (diagHomOf eG φ)) := by
    rw [← coefHom_precomp, ← diagHomOf_comp, hv]
    rfl
  obtain ⟨s, τ, hτ, hτΓ, hdec⟩ := Subgroup.exists_torus_mul_unipotent hρcl (isIrreducibleGroup_range hirr) hx htop
  have hinf := IsAlgClosed.instInfinite (K := Ω)
  -- the torus of matrices is contained in `K`
  have hτK (t : Fin s → Ωˣ) : ∃ t', τ t = ρ (algPoint ((torusEval t').comp ((mapChar Ω v).comp (coefHom (diagHomOf eG φ))))) := by
    obtain ⟨ψ, hψ, hτψ⟩ := exists_groupAlgHom_of_torusHom ha hgen hρ hτ hτΓ
    obtain ⟨χ, hχ⟩ := exists_homSections_of_groupAlgHom eG ψ hψ
    obtain ⟨L, hL, hval, -⟩ := exists_torus_of_homSections χ
    have hLK : L ≤ imageSections φK := le_of_commute (isMaximalTorus_of_maximal hK) hL fun Z f y z _ hz ↦ (hc f y z hz).eq
    obtain ⟨y, hy⟩ := hLK _ (hval (𝟙 _) (torusPoint t))
    obtain ⟨t', ht'⟩ := exists_app_eq eG (torusIso Ω r) φK y
    refine ⟨t', ?_⟩
    rw [hτψ, ← hcoef]
    congr 1
    refine (fieldPointsHom_bijective eG).1 ?_
    rw [← ht', hy, app_torusPoint eG, hχ]
  have hinj : Function.Injective v := injective_of_triangular ha hρ _ (isGroupAlgHom_coefHom (diagHomOf eG φ)) hx (by rwa [Fintype.card_fin] at htop)
    (eq_top_of_isMonoSections eG hφ hgen) v fun g hg ↦ by
      obtain ⟨t, ht⟩ := hdec g hg
      obtain ⟨t', ht'⟩ := hτK t
      exact ⟨t', by rwa [← ht']⟩
  -- so the two subgroups are equal
  let ε := MulEquiv.ofBijective v ⟨hinj, hvs⟩
  rintro Z f _ ⟨y, rfl⟩
  refine ⟨y ≫ diagonalizableMap (Spec (.of Ω)) ε.symm.toMonoidHom, ?_⟩
  rw [← hv]
  change φ.app f ((y ≫ diagonalizableMap (Spec (.of Ω)) ε.symm.toMonoidHom) ≫ diagonalizableMap (Spec (.of Ω)) v) = φ.app f y
  congr 1
  refine (diagonalizableGroupPoints Z).injective ?_
  rw [diagonalizableGroupPoints_diagonalizableMap, diagonalizableGroupPoints_diagonalizableMap, MonoidHom.comp_assoc]
  have h1 : ε.symm.toMonoidHom.comp v = MonoidHom.id M := MonoidHom.ext fun m ↦ ε.symm_apply_apply m
  rw [h1, MonoidHom.comp_id]

/-- Let `G` be a smooth connected affine group over an algebraically closed field, and `K` a maximal torus. A subgroup of multiplicative type `I` that contains
`K`, and which is generated by `K` and by points that commute with the centralizer of `K`, is contained in `K`. -/
lemma le_maximalTorus_of_field [ConnectedSpace G.X.left] {K I : SubgroupSections G (Over.mk (𝟙 (Spec (.of Ω))))} (hK : Maximal IsTorusSubgroup K)
    (hI : IsMultSubgroup I) (hle : K ≤ I) (hcen : I ≤ centralizerSections K) : I ≤ K := by
  obtain ⟨D, c, hc, e⟩ := exists_isCartanSubgroup (isMaximalTorus_of_maximal hK)
  have i0 := hc.1
  have i1 := hc.2.1
  have i2 := hc.mono
  have i3 := hc.isAffineHom
  have hconn := connectedSpace_centralizer hK.1 c e
  have hKc : K ≤ rangeSections c _ := by
    rw [e]
    exact le_centralizerSections hK.1.1
  have hIc : I ≤ rangeSections c _ := by rwa [e]
  have hmax := IsMaximalTorus.comapSections c (isMaximalTorus_of_maximal hK) hKc
  have hm : Maximal IsTorusSubgroup (comapSections c K) := by
    have h1 := hmax.2 Ω (𝟙 _) (𝟙 _)
    rwa [SubgroupSections.res_id] at h1
  have hKcen : IsCentralSubgroup (comapSections c K) := fun Z f x y hy ↦ by
    have h1 : x ≫ c.hom.hom ∈ (rangeSections c (Over.mk (𝟙 (Spec (.of Ω))))).carrier f := ⟨x, rfl⟩
    rw [e] at h1
    have h2 := h1 (𝟙 Z) (y ≫ c.hom.hom) (by
      rw [Category.id_comp]
      exact hy)
    rw [Category.id_comp] at h2
    change x * y = y * x
    rw [← cancel_mono c.hom.hom, MonObj.mul_comp, MonObj.mul_comp]
    exact h2
  have h1 := le_of_isMultSubgroup_of_le hm hKcen (IsMultSubgroup.comapSections c hI hIc) fun Z f x hx ↦ hle f hx
  intro Z f x hx
  obtain ⟨y, rfl⟩ := hIc f hx
  exact h1 f hx

end Field

section Base

variable {S : Scheme.{u}} {G : Grp (Over S)} {T : Over S} [IsAffineHom G.X.hom] [Smooth G.X.hom]

/-- The geometric fibres of `G` are connected. -/
def HasConnectedGeometricFibres (G : Grp (Over S)) : Prop :=
  ∀ (Ω : Type u) [Field Ω] [IsAlgClosed Ω] (q : Spec (.of Ω) ⟶ S), ConnectedSpace ↥(pullback G.X.hom q)

/-- XII 4.5 for subgroups: let `G` be a smooth affine group over `S` with connected geometric fibres. A maximal torus `K` of `G_T` contains every central
subgroup of multiplicative type of `G_T`. (SGA: connected fibres. For groups with connected fibres, the geometric fibres are connected.) -/
theorem le_maximalTorus_of_isCentralSubgroup (hG : HasConnectedGeometricFibres G) {K L : SubgroupSections G T} (hK : IsMaximalTorus K)
    (hL : IsMultSubgroup L) (hLc : IsCentralSubgroup L) : L ≤ K := by
  refine le_of_commute_of_geometric hK.1.1 hL (fun Z f x y _ hy ↦ (hLc f x y hy).eq) fun Ω _ _ q a I hI hle hgen ↦ ?_
  let G' := (GroupScheme.baseChange q).obj G
  have i1 : IsAffineHom G'.X.hom := MorphismProperty.pullback_snd (P := @IsAffineHom) G.X.hom q inferInstance
  have i2 : Smooth G'.X.hom := inferInstanceAs (Smooth (pullback.snd G.X.hom q))
  have i3 : ConnectedSpace G'.X.left := hG Ω q
  have hKa : Maximal IsTorusSubgroup (K.res a) := hK.2 Ω q a
  have hcen : I ≤ centralizerSections (K.res a) := fun Z f x hx Z' k y hy ↦ by
    obtain ⟨Z'', j, y₁, z₁, hj, hy₁, hz₁, e⟩ := hgen (k ≫ f) (k ≫ x) (I.comp_mem f k x hx)
    have h1 : j ≫ ((k ≫ x) * y) = j ≫ (y * (k ≫ x)) := by
      rw [MonObj.comp_mul, MonObj.comp_mul, e]
      have h2 : y₁ * (j ≫ y) = (j ≫ y) * y₁ := (hK.1.1.res a).commute hy₁ ((K.res a).comp_mem (k ≫ f) j y hy)
      have h3 : z₁ * (j ≫ y) = (j ≫ y) * z₁ := (hLc _ (j ≫ y) z₁ hz₁).eq.symm
      rw [_root_.mul_assoc, h3, ← _root_.mul_assoc, h2, _root_.mul_assoc]
    exact (cancel_epi j).mp h1
  have h1 := le_maximalTorus_of_field (maximal_fibreSubgroup hKa) (I := fibreSubgroup I) ?_ (fibreSubgroup_mono hle) ?_
  · have h2 := res_mono (pullSubgroup_mono h1) (unitToOver (Over.mk q)).inv
    rwa [pull_fibreSubgroup, pull_fibreSubgroup] at h2
  · exact hI.push q (unitToOver (Over.mk q)).hom
  · intro Z f x hx Z' k y hy
    have h1 := hcen _ hx ((Over.map q).map k) (GroupScheme.pointsMulEquiv q G.X Z' y) (by
      have h2 := (mem_fibreSubgroup (k ≫ f) y).mp hy
      rw [Functor.map_comp, Category.assoc] at h2
      exact h2)
    refine (GroupScheme.pointsMulEquiv q G.X Z').injective ?_
    have h2 : GroupScheme.pointsMulEquiv q G.X Z' (k ≫ x) = (Over.map q).map k ≫ GroupScheme.pointsMulEquiv q G.X Z x :=
      GroupScheme.pointsMulEquiv_comp q G.X k x
    refine (map_mul (GroupScheme.pointsMulEquiv q G.X Z') (k ≫ x) y).trans (Eq.trans ?_ (map_mul (GroupScheme.pointsMulEquiv q G.X Z') y (k ≫ x)).symm)
    exact (congrArg (· * GroupScheme.pointsMulEquiv q G.X Z' y) h2).trans (h1.eq.trans (congrArg (GroupScheme.pointsMulEquiv q G.X Z' y * ·) h2.symm))

/-- XII 4.5: let `G` be a smooth affine group over `S` with connected geometric fibres, and `K` a maximal torus of `G_T`. The values of a central homomorphism
`u : H ⟶ G_T` are in `K`, if `H` is of multiplicative type and of finite type. (SGA: connected fibres.) -/
theorem image_le_maximalTorus (hG : HasConnectedGeometricFibres G) {K : SubgroupSections G T} (hK : IsMaximalTorus K) {H : Grp (Over T.left)}
    (hH : IsMultiplicativeType H) [LocallyOfFiniteType H.X.hom] (u : H ⟶ (GroupScheme.baseChange T.hom).obj G)
    (hu : IsCentralSubgroup (SubgroupSections.image u)) : SubgroupSections.image u ≤ K := by
  obtain ⟨I, hI, hle, hepi⟩ := exists_multImage hH u
  have hIc : IsCentralSubgroup I := isCentralSubgroup_of_epi fun Z k x hx ↦ by
    obtain ⟨Z', j, hj, hmem⟩ := hepi k x hx
    exact ⟨Z', j, hj, fun z ↦ hu (j ≫ k) z _ hmem⟩
  exact hle.trans (le_maximalTorus_of_isCentralSubgroup hG hK hI hIc)

/-- XII 4.6: let `G` be a smooth affine group over `S` with connected geometric fibres. The reductive centre is contained in every maximal torus. (SGA:
connected fibres.) -/
theorem IsReductiveCentre.le_maximalTorus (hG : HasConnectedGeometricFibres G) {Z K : SubgroupSections G T} (hZ : IsReductiveCentre Z)
    (hK : IsMaximalTorus K) : Z ≤ K := le_maximalTorus_of_isCentralSubgroup hG hK hZ.1 hZ.2.1

end Base

end SGA.SGA3.ExposeXII
