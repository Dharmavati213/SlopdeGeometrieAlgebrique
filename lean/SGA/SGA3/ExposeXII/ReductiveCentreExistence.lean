/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA3.ExposeXII.BaseChange
import SGA.SGA3.ExposeXII.ReductiveCentreLocal
import SGA.SGA3.ExposeXII.WithoutBorelHypothesis

/-!
# SGA 3, Exposé XII: existence of the reductive centre

Let `G` be a smooth affine group over `S` with connected geometric fibres.

* `exists_opens_isReductiveCentre`: if `S = Spec R` and `G` has a maximal torus `D(M)`, there is a reductive centre near every point.
* `exists_isReductiveCentre`: 4.7 c), first part. If the reductive rank of `G` is locally constant, `G` has a reductive centre.
-/

set_option backward.isDefEq.respectTransparency.types false

universe u

open CategoryTheory Limits Opposite AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory TensorProduct IsLocalRing
open MonObj SGA.SGA3.ExposeVIII SGA.SGA3.ExposeIX SGA.SGA3.ExposeX SGA.SGA3.ExposeXI GroupScheme
open SGA.SGA1.ExposeXI (fpqc)

namespace SGA.SGA3.ExposeXII

section Local

variable {R : Type u} [CommRing R] {G : Grp (Over (Spec (.of R)))} [IsAffineHom G.X.hom] [Smooth G.X.hom] {M : Type u} [CommGroup M]

omit [IsAffineHom G.X.hom] [Smooth G.X.hom] in
/-- Let `v : M → M'` be a homomorphism, such that the homomorphism `D(M') ⟶ D(M) ⟶ G` has central values on a geometric fibre. Then `v` is `1` on the weights
`m` whose functions are not zero on this fibre. -/
lemma apply_eq_one_of_central {C : Type u} [CommRing C] [HopfAlgebra R C] (eG : G ≅ specGrp R C)
    (φ : HomSections (Grp.mk (diagonalizableGroup (Spec (.of R)) M)) G (Over.mk (𝟙 (Spec (.of R))))) {M' : Type u} [CommGroup M'] (v : M →* M')
    {Ω : Type u} [Field Ω] [Algebra R Ω] (hc : ∀ ⦃Z : Over (Spec (.of R))⦄ (_ : Z ⟶ Over.mk (Spec.map (CommRingCat.ofHom (algebraMap R Ω))))
      (x : Z ⟶ G.X) (z : Z ⟶ diagonalizableGroup (Spec (.of R)) M'), x * φ.app (ringPoint Z) (z ≫ diagonalizableMap (Spec (.of R)) v) =
        φ.app (ringPoint Z) (z ≫ diagonalizableMap (Spec (.of R)) v) * x) (m₀ : M) (c₀ : C)
    (hm₀ : (conjPart (coefHom (ringDiagHom eG φ)) m₀ c₀ ⊗ₜ[R] (1 : Ω) : C ⊗[R] Ω) ≠ 0) : v m₀ = 1 := by
  classical
  let ψ := coefHom (ringDiagHom eG φ)
  have hψ : IsGroupAlgHom ψ := isGroupAlgHom_coefHom _
  by_contra hne
  let B := C ⊗[R] Ω
  let D := MonoidAlgebra B M'
  let j : C →ₐ[R] B := Algebra.TensorProduct.includeLeft
  let b : C →ₐ[R] D := (constAlg R M' B).comp j
  let χ' : M' →* D := MonoidAlgebra.of B M'
  let incl : Ω →ₐ[R] D := (constAlg R M' B).comp Algebra.TensorProduct.includeRight
  let f : ExposeXI.specOver R D ⟶ Over.mk (Spec.map (CommRingCat.ofHom (algebraMap R Ω))) := Over.homMk (Spec.map (CommRingCat.ofHom incl.toRingHom)) (by
    change Spec.map _ ≫ Spec.map _ = Spec.map _
    rw [← Spec.map_comp]
    congr 1
    exact CommRingCat.hom_ext (RingHom.ext fun x ↦ incl.commutes x))
  obtain ⟨z, hz⟩ := exists_ringChar (R := R) χ'
  let x : ExposeXI.specOver R D ⟶ G.X := (specPt b : ExposeXI.specOver R D ⟶ (specGrp R C).X) ≫ eG.inv.hom.hom
  have hx : x ≫ eG.hom.hom.hom = specPt b := by
    have he : eG.inv.hom.hom ≫ eG.hom.hom.hom = 𝟙 _ := congr(($(eG.inv_hom_id)).hom.hom)
    rw [Category.assoc, he, Category.comp_id]
  have h2 := app_ringChar eG φ _ _ (ringChar_comp v z χ' hz) (ringPoint _)
  have h3 := congrArg (· ≫ eG.hom.hom.hom) (hc f x z)
  have h4 : (x ≫ eG.hom.hom.hom) * (φ.app (ringPoint _) (z ≫ diagonalizableMap (Spec (.of R)) v) ≫ eG.hom.hom.hom) =
      (φ.app (ringPoint _) (z ≫ diagonalizableMap (Spec (.of R)) v) ≫ eG.hom.hom.hom) * (x ≫ eG.hom.hom.hom) :=
    (MonObj.mul_comp _ _ _).symm.trans (h3.trans (MonObj.mul_comp _ _ _))
  rw [h2, hx] at h4
  have h4' : conjPt ψ (χ'.comp v) (specPt b) = specPt b := by
    rw [conjPt, mul_inv_eq_iff_eq_mul]
    exact h4.symm
  rw [← specPt_evalChar_conjAlg] at h4'
  have h5 := congrArg (fun y : C →ₐ[R] D ↦ (y (conjPart ψ m₀ c₀)).coeff (v m₀)) (specPt_injective (A := C) h4')
  have hterm (m : M) : b (conjPart ψ m (conjPart ψ m₀ c₀)) * (χ'.comp v) m =
      if m = m₀ then MonoidAlgebra.single (v m₀) (j (conjPart ψ m₀ c₀)) else 0 := by
    rw [conjPart_conjPart hψ]
    by_cases hm : m = m₀
    · subst hm
      rw [ite_eq_left rfl, ite_eq_left rfl]
      change MonoidAlgebra.single (1 : M') (j _) * MonoidAlgebra.single (v m) 1 = _
      rw [MonoidAlgebra.single_mul_single, _root_.one_mul, _root_.mul_one]
    · rw [ite_eq_right hm, ite_eq_right hm, map_zero, zero_mul]
  have hc₀ : conjPart ψ m₀ c₀ ≠ 0 := fun h0 ↦ hm₀ (by
    change (conjPart ψ m₀ c₀ ⊗ₜ[R] (1 : Ω) : C ⊗[R] Ω) = 0
    rw [h0, TensorProduct.zero_tmul])
  have h6 : (((evalChar b (χ'.comp v)).comp (conjAlg ψ)) (conjPart ψ m₀ c₀)) = MonoidAlgebra.single (v m₀) (j (conjPart ψ m₀ c₀)) := by
    rw [AlgHom.comp_apply, evalChar_conjAlg]
    simp only [hterm]
    rw [Finset.sum_ite_eq', ite_eq_left]
    refine Finsupp.mem_support_iff.mpr ?_
    change conjPart ψ m₀ (conjPart ψ m₀ c₀) ≠ 0
    rwa [conjPart_conjPart hψ, ite_eq_left rfl]
  change (((evalChar b (χ'.comp v)).comp (conjAlg ψ)) (conjPart ψ m₀ c₀)).coeff (v m₀) =
    (MonoidAlgebra.single (1 : M') (j (conjPart ψ m₀ c₀))).coeff (v m₀) at h5
  rw [h6, MonoidAlgebra.coeff_single, MonoidAlgebra.coeff_single, Finsupp.single_eq_same, Finsupp.single_eq_of_ne hne] at h5
  exact hm₀ h5

/-- Let `G` be a smooth affine group over `Spec R` with connected geometric fibres, and with a maximal torus `D(M)`. Near every point there is a reductive
centre. -/
theorem exists_opens_isReductiveCentre (hG : HasConnectedGeometricFibres G) [Group.FG M]
    {φ : HomSections (Grp.mk (diagonalizableGroup (Spec (.of R)) M)) G (Over.mk (𝟙 (Spec (.of R))))} (hφ : IsMonoSections φ)
    (hK : IsMaximalTorus (imageSections φ)) (t : (Over.mk (𝟙 (Spec (.of R)))).left) : ∃ U : (Over.mk (𝟙 (Spec (.of R)))).left.Opens, t ∈ U ∧
      ∃ Z : SubgroupSections G (Over.mk (𝟙 (Spec (.of R)))), IsReductiveCentre (Z.res (openIncl U)) := by
  classical
  obtain ⟨C, _, _, ⟨eG⟩⟩ := exists_specGrp_iso (R := CommRingCat.of R) G
  let ψ := coefHom (ringDiagHom eG φ)
  have hψ : IsGroupAlgHom ψ := isGroupAlgHom_coefHom _
  have hsm : Smooth (Spec.map (CommRingCat.ofHom (algebraMap R C))) := by
    have hiso : IsIso eG.inv.hom.hom.left := by
      have : IsIso eG.inv.hom.hom := inferInstanceAs (IsIso ((Grp.forget _).mapIso eG).inv)
      exact inferInstanceAs (IsIso ((Over.forget _).map eG.inv.hom.hom))
    have h2 : eG.inv.hom.hom.left ≫ G.X.hom = (specGrp R C).X.hom := Over.w _
    have : Smooth (specGrp R C).X.hom := by
      rw [← h2]
      infer_instance
    exact this
  -- the fibre at `t`
  let Ωt := AlgebraicClosure (Scheme.residueField _ t)
  let qt : Spec (.of Ωt) ⟶ Spec (.of R) := geomPointOver t
  let it : CommRingCat.of R ⟶ CommRingCat.of Ωt := Spec.preimage qt
  let := it.hom.toAlgebra
  have hqt : Spec.map (CommRingCat.ofHom (algebraMap R Ωt)) = qt := Spec.map_preimage qt
  -- the weights on the fibre
  let W : Set M := {m | ∃ c, (conjPart ψ m c ⊗ₜ[R] (1 : Ωt) : C ⊗[R] Ωt) ≠ 0}
  obtain ⟨F, hFW, hWF⟩ := exists_finset_closure W
  let N : Subgroup M := Subgroup.closure (F : Set M)
  let π : M →* M ⧸ N := QuotientGroup.mk' N
  let φZ := compSections φ (constSections (Grp.ofHom (diagonalizableMap (Spec (.of R)) π)) (Over.mk (𝟙 (Spec (.of R)))))
  have hmono : IsMonoSections φZ := fun Z f x y hxy ↦ by
    have h2 := congrArg (diagonalizableGroupPoints Z) (hφ f hxy)
    have h3 (w : Z ⟶ diagonalizableGroup (Spec (.of R)) (M ⧸ N)) : diagonalizableGroupPoints Z (w ≫ diagonalizableMap (Spec (.of R)) π) =
        (diagonalizableGroupPoints Z w).comp π := diagonalizableGroupPoints_diagonalizableMap _ _
    refine (diagonalizableGroupPoints Z).injective ?_
    refine (MonoidHom.cancel_right (QuotientGroup.mk'_surjective N)).mp ?_
    exact (h3 x).symm.trans (h2.trans (h3 y))
  have hfg : Group.FG (M ⧸ N) := inferInstance
  have hlft : LocallyOfFiniteType (Grp.mk (diagonalizableGroup (Spec (.of R)) (M ⧸ N))).X.hom := inferInstance
  have hZm : IsMultSubgroup (imageSections φZ) := isMultSubgroup_imageSections (isMultiplicativeType_diagonalizableGroup _ _) hmono
  -- it is central on the fibre at `t`
  have hZt : IsCentralSubgroup ((imageSections φZ).res (Over.homMk (geomPointOver t) rfl : Over.mk (geomPointOver t ≫ (Over.mk (𝟙 (Spec (.of R)))).hom) ⟶
      Over.mk (𝟙 (Spec (.of R))))) := by
    rintro Z f x _ ⟨w, rfl⟩
    change x * φZ.app _ w = φZ.app _ w * x
    refine hom_ext_affine fun D _ _ a ↦ ?_
    rw [MonObj.comp_mul, MonObj.comp_mul, ← φZ.app_comp]
    let a' : ExposeXI.specOver R D ⟶ Z := a
    obtain ⟨b, hb⟩ : ∃ b : C →ₐ[R] D, (specPt b : ExposeXI.specOver R D ⟶ (specGrp R C).X) = (a' ≫ x) ≫ eG.hom.hom.hom := exists_specPt_eq _
    obtain ⟨χ, hχ⟩ := exists_ringChar_eq (a' ≫ w)
    have h1 := app_ringChar eG φ _ _ (ringChar_comp π _ χ hχ) (a' ≫ f ≫ Over.homMk (geomPointOver t) rfl)
    -- the algebra `D` contains the residue field
    let j₀ : CommRingCat.of Ωt ⟶ CommRingCat.of D := Spec.preimage (a' ≫ f).left
    have hj₀ : Spec.map j₀ = (a' ≫ f).left := Spec.map_preimage _
    let jD : Ωt →ₐ[R] D := { j₀.hom with
      commutes' := fun r ↦ by
        have h2 : Spec.map j₀ ≫ Spec.map (CommRingCat.ofHom (algebraMap R Ωt)) = Spec.map (CommRingCat.ofHom (algebraMap R D)) := by
          rw [hj₀, hqt]
          have h3 := Over.w (a' ≫ f)
          change (a' ≫ f).left ≫ geomPointOver t ≫ 𝟙 _ = _ at h3
          rw [Category.comp_id] at h3
          exact h3
        rw [← Spec.map_comp, Spec.map_inj] at h2
        exact congr(($h2).hom r) }
    let b' : C ⊗[R] Ωt →ₐ[R] D := Algebra.TensorProduct.lift b jD fun _ _ ↦ Commute.all _ _
    have hb' (c : C) : b c = b' (c ⊗ₜ 1) := by
      rw [Algebra.TensorProduct.lift_tmul, map_one, _root_.mul_one]
    have h2 : conjPt ψ (χ.comp π) (specPt b) = specPt b := conj_eq_of_forall_apply hψ b _ fun m c hm ↦ by
      have h3 : m ∈ N := hWF ⟨c, fun h0 ↦ hm (by rw [hb', h0, map_zero])⟩
      rw [MonoidHom.comp_apply, show π m = 1 from (QuotientGroup.eq_one_iff m).mpr h3, map_one]
    rw [conjPt, mul_inv_eq_iff_eq_mul, ← h1, hb] at h2
    have he : eG.hom.hom.hom ≫ eG.inv.hom.hom = 𝟙 _ := congr(($(eG.hom_inv_id)).hom.hom)
    have hinj {x y : ExposeXI.specOver R D ⟶ G.X} (h : x ≫ eG.hom.hom.hom = y ≫ eG.hom.hom.hom) : x = y := by
      have h3 := congrArg (· ≫ eG.inv.hom.hom) h
      simpa only [Category.assoc, he, Category.comp_id] using h3
    refine hinj ?_
    refine (MonObj.mul_comp _ _ _).trans (Eq.trans ?_ (MonObj.mul_comp _ _ _).symm)
    exact h2.symm
  obtain ⟨U₁, ht₁, hU₁⟩ := exists_opens_isCentralSubgroup hG hZm t hZt
  -- the weights do not disappear near `t`
  choose c hcW using fun m : F ↦ hFW m.2
  let U₂ : (Over.mk (𝟙 (Spec (.of R)))).left.Opens := ⟨⋂ m : F, weightSet R (conjPart ψ m (c m)), isOpen_iInter_of_finite fun m ↦ isOpen_weight _⟩
  have ht₂ : t ∈ U₂ := by
    change t ∈ ⋂ m : F, weightSet R (conjPart ψ m (c m))
    refine Set.mem_iInter.mpr fun m ↦ ?_
    have h1 := mem_weightSet_of_tmul_ne_zero (hcW m)
    rw [hqt] at h1
    have h2 : qt (closedPoint Ωt) = t := geomPointOver_apply t
    rwa [h2] at h1
  refine ⟨U₁ ⊓ U₂, ⟨ht₁, ht₂⟩, imageSections φZ, ?_⟩
  let r : Over.mk ((U₁ ⊓ U₂).ι ≫ (Over.mk (𝟙 (Spec (.of R)))).hom) ⟶ Over.mk (U₁.ι ≫ (Over.mk (𝟙 (Spec (.of R)))).hom) :=
    Over.homMk (Scheme.homOfLE _ inf_le_left) (by
      change Scheme.homOfLE _ _ ≫ U₁.ι ≫ _ = _ ≫ _
      rw [Scheme.homOfLE_ι_assoc])
  have hr : r ≫ openIncl U₁ = openIncl (U₁ ⊓ U₂) := Over.OverMorphism.ext (Scheme.homOfLE_ι _ inf_le_left)
  have hZc : IsCentralSubgroup ((imageSections φZ).res (openIncl (U₁ ⊓ U₂))) := by
    rw [← hr, SubgroupSections.res_comp]
    exact hU₁.res r
  refine isReductiveCentre_of_geometricPoints (hZm.res _) hZc fun Ω' _ _ q a I hI hIc ↦ ?_
  let a₀ : Over.mk q ⟶ Over.mk (𝟙 (Spec (.of R))) := a ≫ openIncl (U₁ ⊓ U₂)
  have hIK : I ≤ (imageSections φ).res a₀ := le_maximalTorus_of_isCentralSubgroup hG (hK.res a₀) hI hIc
  obtain ⟨M', _, _, φI, hφI, rfl⟩ := exists_imageSections_of_isAlgClosed hI
  rw [res_imageSections] at hIK
  obtain ⟨v, -, hv⟩ := exists_surjective_of_le hφI (hφ.res a₀) hIK
  have hv' {Z : Over (Spec (.of R))} (f : Z ⟶ Over.mk q) (y : Z ⟶ diagonalizableGroup (Spec (.of R)) M') :
      φI.app f y = φ.app (f ≫ a₀) (y ≫ diagonalizableMap (Spec (.of R)) v) := by
    rw [← hv]
    rfl
  have hN : N ≤ v.ker := (Subgroup.closure_le _).mpr fun m hm ↦ by
    let i : CommRingCat.of R ⟶ CommRingCat.of Ω' := Spec.preimage q
    let := i.hom.toAlgebra
    have hq : Spec.map (CommRingCat.ofHom (algebraMap R Ω')) = q := Spec.map_preimage q
    refine apply_eq_one_of_central (Ω := Ω') eG φ v (fun Z f x z ↦ ?_) m (c ⟨m, hm⟩) (tmul_ne_zero_of_mem ?_)
    · let f' : Z ⟶ Over.mk q := f ≫ Over.homMk (𝟙 _) (by
        change 𝟙 _ ≫ q = Spec.map _
        rw [Category.id_comp, hq])
      have h1 := hIc f' x _ ⟨z, rfl⟩
      rw [hv', ringPoint_hom_ext (f' ≫ a₀) (ringPoint Z)] at h1
      exact h1.eq
    · rw [hq]
      have h1 : q = a.left ≫ (U₁ ⊓ U₂).ι := by
        have h2 := Over.w a₀
        change (a.left ≫ (U₁ ⊓ U₂).ι) ≫ 𝟙 _ = q at h2
        rw [Category.comp_id] at h2
        exact h2.symm
      have h2 : q (closedPoint Ω') ∈ U₁ ⊓ U₂ := by
        rw [h1]
        exact (a.left (closedPoint Ω')).2
      exact Set.mem_iInter.mp h2.2 ⟨m, hm⟩
  let v' : M ⧸ N →* M' := QuotientGroup.lift N v fun m hm ↦ hN hm
  have hvv : v'.comp π = v := MonoidHom.ext fun m ↦ rfl
  rw [← SubgroupSections.res_comp, res_imageSections]
  rintro Z f _ ⟨y, rfl⟩
  refine ⟨y ≫ diagonalizableMap (Spec (.of R)) v', ?_⟩
  rw [hv']
  change φ.app (f ≫ a₀) ((y ≫ diagonalizableMap (Spec (.of R)) v') ≫ diagonalizableMap (Spec (.of R)) π) = _
  congr 1
  refine (diagonalizableGroupPoints Z).injective ?_
  rw [diagonalizableGroupPoints_diagonalizableMap, diagonalizableGroupPoints_diagonalizableMap, diagonalizableGroupPoints_diagonalizableMap,
    MonoidHom.comp_assoc, hvv]

end Local

section Transport

variable {S S' : Scheme.{u}} {G : Grp (Over S)} {T : Over S}

/-- The geometric fibres of a base change are geometric fibres of the group. -/
lemma HasConnectedGeometricFibres.baseChange (hG : HasConnectedGeometricFibres G) (q : S' ⟶ S) :
    HasConnectedGeometricFibres ((GroupScheme.baseChange q).obj G) := fun Ω _ _ p ↦ by
  have h1 : ConnectedSpace ↥(pullback G.X.hom (p ≫ q)) := hG Ω (p ≫ q)
  exact (pullbackLeftPullbackSndIso G.X.hom q p).inv.homeomorph.surjective.connectedSpace (Scheme.Hom.continuous _)

/-- A reductive centre of a base change of `G` is one of `G`, over the same scheme. -/
lemma IsReductiveCentre.pullSubgroup [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom] (q : S' ⟶ S) {T' : Over S'}
    {Z : SubgroupSections ((GroupScheme.baseChange q).obj G) T'} (h : IsReductiveCentre Z) :
    IsReductiveCentre (T := (Over.map q).obj T') (ExposeXI.pullSubgroup q Z) := by
  refine ⟨IsMultSubgroup.pull q h.1, fun Z₀ f x y hy ↦ (upPoints q f).injective (by
    rw [map_mul, map_mul]
    exact (h.2.1 (upHom q f) (upPoints q f x) (upPoints q f y) hy).eq), fun T₁ g L hL hLc ↦ ?_⟩
  have hc : IsCentralSubgroup (pushSubgroup q (upIso q g).hom L) := fun Z₀ f x y hy ↦ by
    have h1 := hLc _ (GroupScheme.pointsMulEquiv q G.X Z₀ x) (GroupScheme.pointsMulEquiv q G.X Z₀ y) hy
    refine (GroupScheme.pointsMulEquiv q G.X Z₀).injective ?_
    exact (map_mul (GroupScheme.pointsMulEquiv q G.X Z₀) x y).trans (h1.eq.trans (map_mul (GroupScheme.pointsMulEquiv q G.X Z₀) y x).symm)
  have h1 := h.2.2 (upHom q g) _ (hL.push q (upIso q g).hom) hc
  have h2 := (pullSubgroup_le_iff q).mpr h1
  rw [pullSubgroup_pushSubgroup, ← res_pullSubgroup, map_upHom, SubgroupSections.res_comp] at h2
  have h3 := res_mono h2 (upIso q g).inv
  rwa [← SubgroupSections.res_comp, ← SubgroupSections.res_comp, Iso.inv_hom_id, SubgroupSections.res_id, SubgroupSections.res_id] at h3

/-- If `G_T` has a reductive centre on flat neighbourhoods of the points, it has one over `T`. -/
lemma exists_isReductiveCentre_of_flat [IsAffineHom G.X.hom] [LocallyOfFinitePresentation G.X.hom] (h : ∀ t : T.left, ∃ (V : Over S) (f : V ⟶ T) (v : V.left),
    f.left v = t ∧ Flat f.left ∧ LocallyOfFinitePresentation f.left ∧ ∃ K : SubgroupSections G V, IsReductiveCentre K) :
    ∃ K : SubgroupSections G T, IsReductiveCentre K := by
  let R : Sieve T :=
    { arrows Z g := ∃ K : SubgroupSections G Z, IsReductiveCentre K
      downward_closed {Z Z'} g hg k := by
        obtain ⟨K, hK⟩ := hg
        exact ⟨K.res k, hK.res k⟩ }
  exact exists_isReductiveCentre_of_sieve (R := R) (mem_fpqc_of_flat R h) fun T' m hm ↦ hm

variable [IsAffineHom G.X.hom] [Smooth G.X.hom]

variable (G) in
/-- XII 4.7 c), first part: let `G` be a smooth affine group over `S` with connected geometric fibres, whose reductive rank is locally constant. Then `G` has a
reductive centre. (SGA: connected fibres. This is the same, see `hasConnectedGeometricFibres_of_connectedSpace`.) -/
theorem exists_isReductiveCentre (hG : HasConnectedGeometricFibres G) (hr : IsLocallyConstant (reductiveRank G)) :
    ∃ Z : SubgroupSections G (𝟙_ (Over S)), IsReductiveCentre Z := by
  refine exists_isReductiveCentre_of_flat fun s ↦ ?_
  -- a maximal torus over an étale neighbourhood
  have htorus : ∀ s : S, ∃ (V : Scheme.{u}) (f : V ⟶ S), Etale f ∧ s ∈ Set.range f ∧ ∃ K : SubgroupSections G (Over.mk f), IsMaximalTorus K :=
    ((Unconditional.locallyConstant_reductiveRank_tfae G).out 1 2).mp hr
  obtain ⟨V, f, hf, ⟨v, hv⟩, K, hK⟩ := htorus s
  obtain ⟨V₁, f₁, v₁, M, _, _, φ, hf₁, hv₁, hφ, e⟩ := hK.1.1.exists_etale v
  -- an affine neighbourhood
  obtain ⟨_, ⟨W, hW, rfl⟩, hvW, -⟩ := V₁.left.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ v₁) isOpen_univ
  replace hW : IsAffineOpen W := hW
  let R : Type u := Γ(V₁.left, W)
  let j : Spec (.of R) ⟶ V₁.left := hW.fromSpec
  let q : Spec (.of R) ⟶ S := j ≫ V₁.hom
  obtain ⟨t, ht⟩ : ∃ t, j t = v₁ := by
    have h1 : v₁ ∈ Set.range j := by
      rw [IsAffineOpen.range_fromSpec]
      exact hvW
    exact h1
  let g : Over.mk q ⟶ V₁ := Over.homMk j rfl
  let G' := (GroupScheme.baseChange q).obj G
  have i1 : IsAffineHom G'.X.hom := MorphismProperty.pullback_snd (P := @IsAffineHom) G.X.hom q inferInstance
  have i2 : Smooth G'.X.hom := inferInstanceAs (Smooth (pullback.snd G.X.hom q))
  let d := (unitToOver (Over.mk q)).hom
  let i : (GroupScheme.baseChange q).obj (Grp.mk (diagonalizableGroup S M)) ≅ Grp.mk (diagonalizableGroup (Spec (.of R)) M) := baseChangeDiagonalizableGroupIso q
  have hi : i.hom.hom.hom ≫ i.inv.hom.hom = 𝟙 _ := congr(($(i.hom_inv_id)).hom.hom)
  have hmi : Mono i.inv.hom.hom := inferInstanceAs (Mono ((Grp.forget _).mapIso i).inv)
  let φ' : HomSections (Grp.mk (diagonalizableGroup (Spec (.of R)) M)) G' (Over.mk (𝟙 (Spec (.of R)))) := precompSections i.inv (pushSections q d (φ.res g))
  have hφ' : IsMonoSections φ' := ((hφ.res g).push q d).precomp i.inv
  have himg : imageSections φ' = pushSubgroup q d (K.res (g ≫ f₁)) := by
    rw [SubgroupSections.res_comp, e, res_imageSections, pushSubgroup_imageSections]
    refine SubgroupSections.ext_mem fun Z k x ↦ ?_
    rw [mem_imageSections, mem_imageSections]
    constructor
    · rintro ⟨y, rfl⟩
      exact ⟨y ≫ i.inv.hom.hom, rfl⟩
    · rintro ⟨y, rfl⟩
      refine ⟨y ≫ i.hom.hom.hom, ?_⟩
      rw [precompSections_app, Category.assoc, hi, Category.comp_id]
  have hmax : IsMaximalTorus (imageSections φ') := by
    rw [himg, ← isMaximalTorus_pullSubgroup_iff q, pullSubgroup_pushSubgroup]
    exact (hK.res (g ≫ f₁)).res d
  obtain ⟨U, htU, Z, hZ⟩ := exists_opens_isReductiveCentre (hG.baseChange q) hφ' hmax t
  let V₂ : Over (Spec (.of R)) := Over.mk (U.ι ≫ (Over.mk (𝟙 (Spec (.of R)))).hom)
  let V₃ : Over S := (Over.map q).obj V₂
  have hleft : (toUnit V₃).left = (U.ι ≫ 𝟙 _) ≫ q := (Category.comp_id _).symm.trans (Over.w (toUnit V₃))
  have het : Etale (toUnit V₃).left := by
    have h1 : Etale V₁.hom := by
      have h2 : Etale (f₁.left ≫ f) := inferInstance
      rw [← Over.w f₁]
      exact h2
    have h2 : IsOpenImmersion j := hW.isOpenImmersion_fromSpec
    rw [hleft]
    infer_instance
  refine ⟨V₃, toUnit V₃, ⟨t, htU⟩, ?_, inferInstance, inferInstance, _, IsReductiveCentre.pullSubgroup q hZ⟩
  rw [hleft]
  change V₁.hom (j t) = s
  rw [ht, ← Over.w f₁]
  change f (f₁.left v₁) = s
  rw [hv₁, hv]

end Transport

end SGA.SGA3.ExposeXII
