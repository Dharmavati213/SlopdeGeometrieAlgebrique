/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA2.ExposeXIV.RelativeDepthSum

/-!
# SGA 2, XIV.1.13, for smooth morphisms and complexes of `L`-torsion

Let `L` be a set of prime numbers.

* `isLTorsionSheaf_iff_stalk`: a sheaf is of `L`-torsion if and only if its stalks are.
* `IsLTorsionSheaf.openHomology`: let `U` be a retrocompact open subset of `X`, with inclusion `ι`. If all cohomology sheaves of `N`
  are of `L`-torsion, so are those of `Rι_* N`.
* `hasEtaleDepthComplex_inverseImage_of_isLTorsion` (XIV.1.13): the depths of the base and of the fibres add up, for a smooth
  morphism and a complex whose cohomology sheaves are of `L`-torsion.
-/

noncomputable section

universe u

open CategoryTheory Limits Opposite AlgebraicGeometry Stacks.EtaleCohomology Pretriangulated Triangulated

attribute [local instance] HasDerivedCategory.standard

namespace SGA.SGA2.ExposeXIV

/-! ### Torsion and stalks -/

section Stalks

variable {X : Scheme.{u}} {L : Set ℕ}

private theorem preservesFilteredColimits_forget' :
    PreservesFilteredColimitsOfSize.{u, u} (forget AddCommGrpCat.{u + 1}) :=
  preservesFilteredColimitsOfSize_of_univLE.{u + 1, u + 1, u, u} (forget AddCommGrpCat.{u + 1})

/-- A sheaf is of `L`-torsion if and only if its stalks are groups of `L`-torsion. -/
theorem isLTorsionSheaf_iff_stalk {F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u + 1}} :
    IsLTorsionSheaf L F ↔ ∀ s : GeometricPoint X, IsLTorsionGroup L ((smallEtaleStalkAb s.hom).obj F) := by
  have := preservesFilteredColimits_forget'.{u}
  constructor
  · intro hF s a
    obtain ⟨n, ⟨hn, hL⟩, ha⟩ :=
      (Scheme.pointSmallEtale s.hom).exists_nsmul_eq_zero_sheafFiber_of_locallyAnnihilated hF a
    exact ⟨n, hn, ha, hL⟩
  · intro hF V x
    let P : ℕ → Prop := fun n ↦ 0 < n ∧ ∀ ℓ : ℕ, ℓ.Prime → ℓ ∣ n → ℓ ∈ L
    let R : Sieve V :=
      { arrows := fun W g ↦ ∃ n : ℕ, P n ∧ n • F.obj.map g.op x = 0
        downward_closed := fun {W W'} g hg b ↦ by
          obtain ⟨n, hn, hx⟩ := hg
          refine ⟨n, hn, ?_⟩
          rw [op_comp, Functor.map_comp, ConcreteCategory.comp_apply, ← map_nsmul, hx, map_zero] }
    refine ⟨R, (Scheme.mem_smallEtaleTopology_iff _ _).2 fun v ↦ ?_, fun W g hg ↦ hg⟩
    let τ := GeometricPoint.ofPoint V.left v
    let s : GeometricPoint X := mapGeometricPoint τ V.hom
    let p := Scheme.pointSmallEtale s.hom
    let y : p.fiber.obj V := Over.homMk τ.hom rfl
    obtain ⟨n, hn, ha, hL⟩ := hF s (p.toPresheafFiber V y F.obj x)
    have h₁ : p.toPresheafFiber V y F.obj (n • x) = p.toPresheafFiber V y F.obj 0 := by
      rw [map_nsmul, map_zero]
      exact ha
    obtain ⟨W, g, z, hz, hg⟩ := (p.toPresheafFiber_eq_iff' V y _ _).1 h₁
    refine ⟨W, g, z.left (IsLocalRing.closedPoint τ.residueField), ⟨n, ⟨hn, hL⟩, ?_⟩, ?_⟩
    · rw [map_nsmul, map_zero] at hg
      exact hg
    · have h₂ : z.left ≫ g.left = τ.hom := congrArg (fun a : p.fiber.obj V ↦ a.left) hz
      have h₃ : g.left (z.left (IsLocalRing.closedPoint τ.residueField)) = geomPoint τ :=
        (Scheme.Hom.comp_apply z.left g.left _).symm.trans congr($h₂ (IsLocalRing.closedPoint τ.residueField))
      rw [h₃]
      exact geomPoint_ofPoint v

/-- The middle term of an exact sequence. -/
theorem IsLTorsionSheaf.of_exact {T : ShortComplex (Sheaf X.smallEtaleTopology AddCommGrpCat.{u + 1})} (hT : T.Exact)
    (h₁ : IsLTorsionSheaf L T.X₁) (h₃ : IsLTorsionSheaf L T.X₃) : IsLTorsionSheaf L T.X₂ := by
  rw [isLTorsionSheaf_iff_stalk] at h₁ h₃ ⊢
  intro s a
  let Φ := smallEtaleStalkAb s.hom
  have hΦ : (T.map Φ).Exact := hT.map Φ
  rw [ShortComplex.ab_exact_iff] at hΦ
  obtain ⟨n, hn, hna, hnL⟩ := h₃ s (Φ.map T.g a)
  have h₄ : Φ.map T.g (n • a) = 0 := by rw [map_nsmul, hna]
  obtain ⟨b, hb⟩ := hΦ (n • a) h₄
  obtain ⟨m, hm, hmb, hmL⟩ := h₁ s b
  refine ⟨m * n, Nat.mul_pos hm hn, ?_, fun ℓ hℓ hd ↦ (hℓ.dvd_mul.1 hd).elim (hmL ℓ hℓ) (hnL ℓ hℓ)⟩
  rw [mul_smul, ← hb]
  change m • (Φ.map T.f) b = 0
  rw [← map_nsmul, hmb, map_zero]

theorem IsLTorsionSheaf.of_iso {F G : Sheaf X.smallEtaleTopology AddCommGrpCat.{u + 1}} (e : F ≅ G)
    (h : IsLTorsionSheaf L F) : IsLTorsionSheaf L G :=
  LocallyAnnihilated.of_epi e.hom h

theorem isLTorsionSheaf_of_isZero {F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u + 1}} (h : IsZero F) :
    IsLTorsionSheaf L F := by
  rw [isLTorsionSheaf_iff_stalk]
  intro s a
  have h₁ := AddCommGrpCat.isZero_iff_subsingleton.1 ((smallEtaleStalkAb s.hom).map_isZero h)
  exact ⟨1, one_pos, Subsingleton.elim _ _, fun ℓ hℓ hd ↦ absurd (Nat.dvd_one.1 hd) hℓ.ne_one⟩

/-- A sheaf killed by an integer. -/
theorem isLTorsionSheaf_of_zsmul_id {F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u + 1}} {n : ℕ} (hn : 0 < n)
    (hL : ∀ ℓ : ℕ, ℓ.Prime → ℓ ∣ n → ℓ ∈ L) (hF : (n : ℤ) • 𝟙 F = 0) : IsLTorsionSheaf L F := by
  intro V x
  refine ⟨⊤, X.smallEtaleTopology.top_mem V, fun Z g _ ↦ ⟨n, ⟨hn, hL⟩, ?_⟩⟩
  have h := (Stacks.Cohomology.ZModSheaf.zsmul_id_eq_zero_iff F (n : ℤ)).1 hF (op Z) (F.obj.map g.op x)
  rwa [natCast_zsmul] at h

/-- A filtered limit of sheaves of `L`-torsion. -/
theorem IsLTorsionSheaf.of_isColimit {I : Type (u + 1)} [SmallCategory I] [IsFiltered I]
    {D : I ⥤ Sheaf X.smallEtaleTopology AddCommGrpCat.{u + 1}} {c : Cocone D} (hc : IsColimit c)
    (h : ∀ i, IsLTorsionSheaf L (D.obj i)) : IsLTorsionSheaf L c.pt := by
  rw [isLTorsionSheaf_iff_stalk]
  intro s a
  let Φ := smallEtaleStalkAb s.hom
  have hΦ : PreservesColimitsOfShape I Φ := inferInstance
  obtain ⟨i, b, hb⟩ := Concrete.isColimit_exists_rep (D ⋙ Φ) (isColimitOfPreserves Φ hc) a
  obtain ⟨n, hn, hnb, hnL⟩ := isLTorsionSheaf_iff_stalk.1 (h i) s b
  refine ⟨n, hn, ?_, hnL⟩
  rw [← hb, ← map_nsmul]
  exact (congrArg _ hnb).trans (map_zero _)

end Stalks

/-! ### Direct images -/

section DirectImages

variable {X Y : Scheme.{u}} {L : Set ℕ}

/-- Let `j` be quasi-compact and quasi-separated. If `M` is of `L`-torsion, so are the sheaves `R^q j_* M`. -/
theorem IsLTorsionSheaf.rightDerived (j : Y ⟶ X) [QuasiCompact j] [QuasiSeparated j]
    {M : Sheaf Y.smallEtaleTopology AddCommGrpCat.{u + 1}} (hM : IsLTorsionSheaf L M) (q : ℕ) :
    IsLTorsionSheaf L (((etaleAbelianDirectImage.{u, 0} j).rightDerived q).obj M) := by
  obtain ⟨hc⟩ := hM.nonempty_isColimit
  let Φ := (etaleAbelianDirectImage.{u, 0} j).rightDerived q
  have hΦ : PreservesColimitsOfShape (LNumber.{u + 1} L) Φ :=
    preservesColimitsOfShape_rightDerived_etaleAbelianDirectImage.{0} j q _
  have hadd : Φ.Additive := inferInstance
  exact IsLTorsionSheaf.of_isColimit (isColimitOfPreserves Φ hc) fun a ↦
    isLTorsionSheaf_of_zsmul_id a.pos a.mem (zsmul_id_map_eq_zero Φ (killedPart_zsmul M a.val))

/-- `H^i(Rj_*(M[-a])) = R^{i-a} j_* M`. -/
theorem isLTorsionSheaf_homology_directImage_single (j : Y ⟶ X) [QuasiCompact j] [QuasiSeparated j]
    {M : Sheaf Y.smallEtaleTopology AddCommGrpCat.{u + 1}} (hM : IsLTorsionSheaf L M) (a i : ℤ) :
    IsLTorsionSheaf L ((DerivedCategory.homologyFunctor _ i).obj ((etaleAbelianDerivedDirectImage.{u, 0} j).obj
      ((DerivedCategory.singleFunctor _ a).obj M))) := by
  let R := etaleAbelianDerivedDirectImage.{u, 0} j
  let S₀ := DerivedCategory.singleFunctor (Sheaf Y.smallEtaleTopology AddCommGrpCat.{u + 1}) 0
  -- `M[-a]` is the shift of `M[0]`
  let e₁ : (DerivedCategory.singleFunctor _ a).obj M ≅ (S₀.obj M)⟦-a⟧ :=
    ((DerivedCategory.singleFunctors (Sheaf Y.smallEtaleTopology AddCommGrpCat.{u + 1})).shiftIso (-a) a 0
      (by lia)).symm.app M
  let e₂ : R.obj ((DerivedCategory.singleFunctor _ a).obj M) ≅ (R.obj (S₀.obj M))⟦-a⟧ :=
    R.mapIso e₁ ≪≫ (R.commShiftIso (-a)).app _
  let e₃ : (DerivedCategory.homologyFunctor _ i).obj ((R.obj (S₀.obj M))⟦-a⟧) ≅
      (DerivedCategory.homologyFunctor _ (-a + i)).obj (R.obj (S₀.obj M)) :=
    ((DerivedCategory.homologyFunctor _ 0).shiftIso (-a) i (-a + i) rfl).app _
  refine IsLTorsionSheaf.of_iso ((DerivedCategory.homologyFunctor _ i).mapIso e₂ ≪≫ e₃).symm ?_
  rcases lt_or_ge (-a + i) 0 with h | h
  · have : DerivedCategory.IsGE (R.obj (S₀.obj M)) 0 := isGE_etaleAbelianDerivedDirectImage_obj.{u, 0} j _ 0
      (inferInstanceAs (DerivedCategory.IsGE ((DerivedCategory.singleFunctor _ 0).obj M) 0))
    exact isLTorsionSheaf_of_isZero (DerivedCategory.isZero_of_isGE _ 0 _ h)
  · obtain ⟨q, hq⟩ := Int.eq_ofNat_of_zero_le h
    rw [hq]
    exact (hM.rightDerived j q).of_iso
      ((Stacks.EtaleCohomology.etaleAbelianDerivedDirectImageSingleHomologyIso.{u, 0} j q).symm.app M)

/-- If the cohomology sheaves of a bounded below complex `N` are of `L`-torsion, so are those of `Rj_* N`. -/
theorem isLTorsionSheaf_homology_directImage (j : Y ⟶ X) [QuasiCompact j] [QuasiSeparated j] :
    ∀ (k : ℕ) (a : ℤ) (N : EtaleDerived Y), N.IsGE a →
      (∀ i, IsLTorsionSheaf L ((DerivedCategory.homologyFunctor _ i).obj N)) →
        IsLTorsionSheaf L ((DerivedCategory.homologyFunctor _ (a + k)).obj
          ((etaleAbelianDerivedDirectImage.{u, 0} j).obj N)) := by
  let R := etaleAbelianDerivedDirectImage.{u, 0} j
  intro k
  induction k with
  | zero =>
    intro a N hN hh
    obtain ⟨E, e, Y', p, r, hT, hY⟩ := exists_single_of_isGE N a
    have hT' := R.map_distinguished _ hT
    obtain ⟨⟨eE⟩, -⟩ := exists_iso_homology_of_triangle hT a
      (inferInstanceAs (DerivedCategory.IsLE ((DerivedCategory.singleFunctor _ a).obj E) a)) hY
    have hE : IsLTorsionSheaf L E :=
      (hh a).of_iso (eE.symm ≪≫ (DerivedCategory.singleFunctorCompHomologyFunctorIso _ a).app E)
    have hRY : (R.obj Y').IsGE (a + 1) := isGE_etaleAbelianDerivedDirectImage_obj.{u, 0} j _ _ hY
    have hz : IsZero ((DerivedCategory.homologyFunctor _ a).obj (R.obj Y')) :=
      DerivedCategory.isZero_of_isGE _ (a + 1) a (by lia)
    rw [Nat.cast_zero, add_zero]
    exact IsLTorsionSheaf.of_exact (DerivedCategory.HomologySequence.exact₂ _ hT' a)
      (isLTorsionSheaf_homology_directImage_single j hE a _) (isLTorsionSheaf_of_isZero hz)
  | succ k ih =>
    intro a N hN hh
    obtain ⟨E, e, Y', p, r, hT, hY⟩ := exists_single_of_isGE N a
    have hT' := R.map_distinguished _ hT
    obtain ⟨⟨eE⟩, eY⟩ := exists_iso_homology_of_triangle hT a
      (inferInstanceAs (DerivedCategory.IsLE ((DerivedCategory.singleFunctor _ a).obj E) a)) hY
    have hE : IsLTorsionSheaf L E :=
      (hh a).of_iso (eE.symm ≪≫ (DerivedCategory.singleFunctorCompHomologyFunctorIso _ a).app E)
    have hYh : ∀ i, IsLTorsionSheaf L ((DerivedCategory.homologyFunctor _ i).obj Y') := by
      intro i
      rcases lt_or_ge i (a + 1) with hi | hi
      · exact isLTorsionSheaf_of_isZero (DerivedCategory.isZero_of_isGE _ (a + 1) i hi)
      · obtain ⟨eᵢ⟩ := eY i hi
        exact (hh i).of_iso eᵢ
    have h₁ := ih (a + 1) Y' hY hYh
    rw [show a + 1 + (k : ℤ) = a + ((k + 1 : ℕ) : ℤ) by push_cast; ring] at h₁
    exact IsLTorsionSheaf.of_exact (DerivedCategory.HomologySequence.exact₂ _ hT' (a + ((k + 1 : ℕ) : ℤ)))
      (isLTorsionSheaf_homology_directImage_single j hE a _) h₁

end DirectImages

/-! ### XIV.1.13 -/

section Theorem

variable {S X : Scheme.{u}} {f : X ⟶ S} {U : X.Opens} {L : Set ℕ}

/-- **XIV.1.13**, for `f` smooth and `S` locally noetherian: let `V ⊆ S` and `U ⊆ X` be retrocompact open subsets, with complements
`Z` and `Y`, such that `f(Y) ⊆ Z`. Let `L` be a set of prime numbers that are invertible on `S`, and `K` a complex of abelian sheaves on
`S`, with degrees bounded below, whose cohomology sheaves are of `L`-torsion. Suppose that `K` has étale `Z`-depth `≥ p`, and that for
every point `s` of `Z` the fibre `X_s` has étale depth `≥ q` for `L` along `Y_s`. Then `f^* K` has étale `Y`-depth `≥ p + q`.

SGA takes any `f` that is locally acyclic for `L` in a certain degree, and asks the local rings of `X` at the points of `Y` to be
noetherian, where here `S` is locally noetherian. -/
theorem hasEtaleDepthComplex_inverseImage_of_isLTorsion [IsLocallyNoetherian S] [Smooth f] [QuasiCompact U.ι]
    {V : S.Opens} [QuasiCompact V.ι] (hVU : f ⁻¹ᵁ V ≤ U) (hu : ∀ ℓ ∈ L, ℓ.Prime → IsUnit (ℓ : Γ(S, ⊤)))
    {K : EtaleDerived S} {a : ℤ} (hK : K.IsGE a)
    (hKL : ∀ i, IsLTorsionSheaf L ((DerivedCategory.homologyFunctor _ i).obj K)) {p q : ℤ}
    (hp : HasEtaleDepthComplex V K p) (hq : ∀ s : S, s ∉ V → HasSchemeEtaleDepth (f.fiberι s ⁻¹ᵁ U) L q) :
    HasEtaleDepthComplex U ((etaleAbelianDerivedInverseImage.{u, 0} f).obj K) (p + q) := by
  have hfib : HasGeometricFibreDepth f U L q := hasGeometricFibreDepth_of_fiber hVU hu hq
  have hqs : QuasiSeparated V.ι := quasiSeparated_of_isOpenImmersion V.ι
  -- the torsion is invertible on `S`
  have hinv (F : Sheaf S.smallEtaleTopology AddCommGrpCat.{u + 1}) (hF : IsLTorsionSheaf L F) :
      HasTorsionOrdersInvertibleOn S F := by
    intro W x
    obtain ⟨R, hR, hk⟩ := hF W x
    refine ⟨R, hR, fun Z g hg ↦ ?_⟩
    obtain ⟨n, ⟨hn, hL⟩, hx⟩ := hk Z g hg
    exact ⟨n, ⟨hn, LNumber.isUnit hu (⟨n, hn, hL⟩ : LNumber.{0} L)⟩, hx⟩
  have ht : HasInvertibleTorsion S K := fun r ↦ hinv _ (hKL r)
  obtain ⟨C, v, w, hT⟩ := distinguished_cocone_triangle (openUnit V K)
  -- the cohomology sheaves of the cone are of `L`-torsion
  have hR : ∀ i, IsLTorsionSheaf L ((DerivedCategory.homologyFunctor _ i).obj ((openDerived V).obj K)) := by
    intro i
    have hKV : ((etaleAbelianDerivedInverseImage.{u, 0} V.ι).obj K).IsGE a := isGE_derivedInverseImage V.ι K a hK
    have hKVL : ∀ i, IsLTorsionSheaf L ((DerivedCategory.homologyFunctor _ i).obj
        ((etaleAbelianDerivedInverseImage.{u, 0} V.ι).obj K)) := fun i ↦
      IsLTorsionSheaf.of_iso
        ((Functor.mapDerivedCategoryHomologyFunctorIso (etaleAbelianInverseImage.{u, 0} V.ι) i).app K).symm
        (show IsLTorsionSheaf L _ from locallyAnnihilated_etaleAbelianInverseImage.{u, 0} V.ι
          ⟨1, one_pos, fun _ hℓ hd ↦ absurd (Nat.dvd_one.1 hd) hℓ.ne_one⟩
          (fun m n hm hn ↦ ⟨Nat.mul_pos hm.1 hn.1, fun ℓ hℓ hd ↦ (hℓ.dvd_mul.1 hd).elim (hm.2 ℓ hℓ)
            (hn.2 ℓ hℓ)⟩) _ (hKL i))
    rcases lt_or_ge i a with hi | hi
    · have : DerivedCategory.IsGE ((openDerived V).obj K) a :=
        isGE_etaleAbelianDerivedDirectImage_obj.{u, 0} V.ι _ a hKV
      exact isLTorsionSheaf_of_isZero (DerivedCategory.isZero_of_isGE _ a i hi)
    · have h₁ := isLTorsionSheaf_homology_directImage V.ι (i - a).toNat a _ hKV hKVL
      rwa [show a + ((i - a).toNat : ℤ) = i by lia] at h₁
  have hC : ∀ i, IsLTorsionSheaf L ((DerivedCategory.homologyFunctor _ i).obj C) := fun i ↦
    IsLTorsionSheaf.of_exact (DerivedCategory.HomologySequence.exact₂ _ (rot_of_distTriang _ hT) i) (hR i)
      (((hKL (i + 1)).of_iso (((DerivedCategory.homologyFunctor _ 0).shiftIso 1 i (i + 1) (by lia)).app K).symm))
  refine hasEtaleDepthComplex_inverseImage_add (commutesWithOpenDirectImage_of_smooth f V K hK ht) hVU hp hT
    fun i ↦ ?_
  have hS := hasEtaleDepthComplex_sheafInverseImage (f := f) (U := U) hu (q := q) ?_ (hC i)
  · exact hS
  · intro s ℓ hℓ hp'
    by_cases hs : s ∈ V
    · refine hasEtaleDepthComplex_of_eq_top (top_le_iff.1 fun y _ ↦ ?_) _ _
      refine hVU ?_
      have h₁ : f (f.fiberι s y) = s := by
        have h₂ : f.fiberι s ≫ f = f.fiberToSpecResidueField s ≫ S.fromSpecResidueField s := f.fiber_fac s
        refine (Scheme.Hom.comp_apply _ _ _).symm.trans (congr($h₂ y).trans ?_)
        exact (Scheme.Hom.comp_apply _ _ _).trans (S.fromSpecResidueField_apply s _)
      change f (f.fiberι s y) ∈ V
      rw [h₁]
      exact hs
    · exact hq s hs ℓ hℓ hp'

end Theorem

end SGA.SGA2.ExposeXIV
