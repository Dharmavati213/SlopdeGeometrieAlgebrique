/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA2.ExposeXIV.DepthFieldExtension
import SGA.SGA2.ExposeXIV.RelativeDepth

/-!
# SGA 2, XIV.1.13 and 1.14, for smooth morphisms

Let `f : X ⟶ S` be smooth, `S` locally noetherian, and `U` a retrocompact open subset of `X` with complement `Y`. Let `L` be a set
of prime numbers that are invertible on `S`.

* `hasGeometricFibreDepth_of_fiber`: it is enough to know the étale depths of the fibres over the points of `S`.
* `hasEtaleDepthComplex_sheafInverseImage` (XIV.1.14): if the fibres have étale depth `≥ q` for `L` along their part of `Y`, and `F` is
  a sheaf of `L`-torsion on `S`, then `f^* F` has étale `Y`-depth `≥ q`.
* `hasEtaleDepthComplex_inverseImage_of_smooth` (XIV.1.13): let `V` be a retrocompact open subset of `S` with complement `Z`, and
  suppose that `f(Y) ⊆ Z`. If `K` has étale `Z`-depth `≥ p`, and the fibres over `Z` have étale depth `≥ q` along their part of `Y`, then
  `f^* K` has étale `Y`-depth `≥ p + q`. Here the complex `K` is killed by an integer.
-/

noncomputable section

universe w u

open CategoryTheory Limits Opposite AlgebraicGeometry Stacks.EtaleCohomology Pretriangulated Triangulated

attribute [local instance] HasDerivedCategory.standard

namespace SGA.SGA2.ExposeXIV

/-! ### Fibres over points and over geometric points -/

section Fibres

variable {S X : Scheme.{u}} {f : X ⟶ S} {U : X.Opens} {L : Set ℕ}

/-- The depth along the empty set. -/
theorem hasEtaleDepthComplex_of_eq_top (hU : U = ⊤) (K : EtaleDerived X) (n : ℤ) : HasEtaleDepthComplex U K n := by
  obtain ⟨C, v, w, hT⟩ := distinguished_cocone_triangle (openUnit U K)
  refine isCoconnected_of_distTriang hT ((isGE_iff_forall_derivedStalk C _).2 fun ξ ↦
    (isGE_derivedStalk_iff ξ C _).2 fun i _ ↦ isZero_stalk_cone_of_mem hT i ξ ?_)
  rw [hU]
  trivial

/-- If the fibres over the points outside of the open set `V` have étale depth `≥ q`, and the complement of `U` does not meet
`f⁻¹(V)`, then all geometric fibres have étale depth `≥ q`. -/
theorem hasGeometricFibreDepth_of_fiber [QuasiCompact U.ι] {V : S.Opens} (hVU : f ⁻¹ᵁ V ≤ U)
    (hu : ∀ ℓ ∈ L, ℓ.Prime → IsUnit (ℓ : Γ(S, ⊤))) {q : ℤ}
    (h : ∀ s : S, s ∉ V → HasSchemeEtaleDepth (f.fiberι s ⁻¹ᵁ U) L q) : HasGeometricFibreDepth f U L q := by
  intro s Y v g sq ℓ hℓ hp
  by_cases hs : geomPoint s ∈ V
  · refine hasEtaleDepthComplex_of_eq_top (top_le_iff.1 fun y _ ↦ ?_) _ _
    have h₁ : f (v y) = geomPoint s := by
      have h₂ : f (v y) = s.hom (g y) :=
        (Scheme.Hom.comp_apply v f y).symm.trans (congr($sq.w y).trans (Scheme.Hom.comp_apply g s.hom y))
      rw [h₂]
      exact congrArg s.hom (Subsingleton.elim _ _)
    have h₃ : f (v y) ∈ V := h₁ ▸ hs
    exact hVU h₃
  · let z := geomPoint s
    let p := Scheme.SpecToEquivOfField s.residueField S s.hom
    have hpz : p.1 = z := rfl
    let _ : Algebra (S.residueField z) s.residueField := p.2.hom.toAlgebra
    let b : s.source ⟶ Spec (S.residueField z) :=
      Spec.map (CommRingCat.ofHom (algebraMap (S.residueField z) s.residueField))
    have hb : b ≫ S.fromSpecResidueField z = s.hom :=
      (Scheme.SpecToEquivOfField s.residueField S).symm_apply_apply s.hom
    let l : Y ⟶ f.fiber z := pullback.lift v (g ≫ b) (by rw [Category.assoc, hb]; exact sq.w)
    have hl : l ≫ f.fiberι z = v := pullback.lift_fst _ _ _
    have hl' : l ≫ f.fiberToSpecResidueField z = g ≫ b := pullback.lift_snd _ _ _
    have sq₁ : IsPullback (f.fiberι z) (f.fiberToSpecResidueField z) f (S.fromSpecResidueField z) :=
      IsPullback.of_hasPullback f (S.fromSpecResidueField z)
    have sq₂ : IsPullback l g (f.fiberToSpecResidueField z) b := by
      refine IsPullback.of_right (h₁₁ := l) (h₁₂ := f.fiberι z) (h₂₁ := b) (h₂₂ := S.fromSpecResidueField z) ?_ hl' sq₁
      rw [hl, hb]
      exact sq
    have hqc : QuasiCompact (f.fiberι z ⁻¹ᵁ U).ι :=
      MorphismProperty.of_isPullback (isPullback_morphismRestrict (f.fiberι z) U) ‹QuasiCompact U.ι›
    let A := AddCommGrpCat.of (ULift.{u + 1} (ZMod ℓ))
    have hunit : IsUnit (ℓ : Γ(Spec (S.residueField z), ⊤)) := by
      have h₁ := (hu ℓ hℓ hp).map (S.fromSpecResidueField z).appTop.hom
      rwa [map_natCast] at h₁
    have ht : HasInvertibleTorsion (Spec (.of (S.residueField z))) (constComplex (f.fiber z) A) := fun r ↦
      LocallyAnnihilated.of_epi ((DerivedCategory.homologyFunctor _ r).mapIso
        (constComplexInverseImageIso (f.fiberToSpecResidueField z) A)).hom
        ((hasInvertibleTorsion_constComplex (Spec (.of (S.residueField z))) ℓ hp.pos hunit).inverseImage (𝟙 _)
          (f.fiberToSpecResidueField z) r)
    have hge : (constComplex (f.fiber z) A).IsGE 0 :=
      inferInstanceAs (DerivedCategory.IsGE ((DerivedCategory.singleFunctor _ 0).obj _) 0)
    have h₁ : HasEtaleDepthComplex (l ⁻¹ᵁ (f.fiberι z ⁻¹ᵁ U))
        ((etaleAbelianDerivedInverseImage.{u, 0} l).obj (constComplex (f.fiber z) A)) q :=
      (hasEtaleDepthComplex_inverseImage_iff_of_field (k := S.residueField z) (L := s.residueField) sq₂.flip
        hge ht).2 (h z hs ℓ hℓ hp)
    have h₂ : l ⁻¹ᵁ (f.fiberι z ⁻¹ᵁ U) = v ⁻¹ᵁ U := by
      rw [← hl]
      rfl
    rw [h₂] at h₁
    exact h₁.of_iso (constComplexInverseImageIso l A)

end Fibres

/-! ### Sheaves of `L`-torsion -/

section Torsion

/-- The positive integers whose prime divisors are in `L`, ordered by divisibility. -/
structure LNumber (L : Set ℕ) : Type w where
  /-- The integer. -/
  val : ℕ
  pos : 0 < val
  mem : ∀ ℓ : ℕ, ℓ.Prime → ℓ ∣ val → ℓ ∈ L

namespace LNumber

variable {L : Set ℕ}

instance : Preorder (LNumber.{w} L) where
  le a b := a.val ∣ b.val
  le_refl a := dvd_refl a.val
  le_trans _ _ _ h₁ h₂ := dvd_trans h₁ h₂

instance : Nonempty (LNumber.{w} L) :=
  ⟨⟨1, one_pos, fun _ hℓ h ↦ absurd (Nat.dvd_one.1 h) hℓ.ne_one⟩⟩

/-- The product of two such integers. -/
def mul (a b : LNumber.{w} L) : LNumber.{w} L where
  val := a.val * b.val
  pos := Nat.mul_pos a.pos b.pos
  mem ℓ hℓ h := (hℓ.dvd_mul.1 h).elim (a.mem ℓ hℓ) (b.mem ℓ hℓ)

instance : IsDirectedOrder (LNumber.{w} L) where
  directed a b := ⟨a.mul b, dvd_mul_right a.val b.val, dvd_mul_left b.val a.val⟩

/-- If the primes in `L` are invertible in a ring, so are these integers. -/
theorem isUnit {R : Type*} [CommRing R] (h : ∀ ℓ ∈ L, ℓ.Prime → IsUnit (ℓ : R)) (a : LNumber.{w} L) : IsUnit (a.val : R) := by
  have key : ∀ m : ℕ, 0 < m → (∀ ℓ : ℕ, ℓ.Prime → ℓ ∣ m → ℓ ∈ L) → IsUnit (m : R) := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      intro hm hL
      by_cases h1 : m = 1
      · rw [h1, Nat.cast_one]
        exact isUnit_one
      · obtain ⟨p, hp, r, rfl⟩ := Nat.exists_prime_and_dvd h1
        have hr : 0 < r := Nat.pos_of_mul_pos_left hm
        rw [Nat.cast_mul]
        refine (h p (hL p hp (dvd_mul_right p r)) hp).mul (ih r ?_ hr fun ℓ hℓ hd ↦ hL ℓ hℓ (hd.mul_left p))
        exact lt_mul_of_one_lt_left hr hp.one_lt
  exact key a.val a.pos a.mem

end LNumber

variable {X : Scheme.{u}} (L : Set ℕ) (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u + 1})

/-- The sheaf `F` is of `L`-torsion: every section is killed, locally, by a positive integer whose prime divisors are in `L`. -/
def IsLTorsionSheaf : Prop :=
  LocallyAnnihilated X.smallEtaleTopology (fun n ↦ 0 < n ∧ ∀ ℓ : ℕ, ℓ.Prime → ℓ ∣ n → ℓ ∈ L) F

/-- The part of `F` killed by `n`. -/
abbrev killedPart (n : ℕ) : Sheaf X.smallEtaleTopology AddCommGrpCat.{u + 1} := kernel ((n : ℤ) • 𝟙 F)

theorem killedPart_zsmul (n : ℕ) : (n : ℤ) • 𝟙 (killedPart F n) = 0 := by
  rw [← cancel_mono (kernel.ι ((n : ℤ) • 𝟙 F)), zero_comp, Preadditive.zsmul_comp, Category.id_comp]
  have h := kernel.condition ((n : ℤ) • 𝟙 F)
  rwa [Preadditive.comp_zsmul, Category.comp_id] at h

theorem killedPart_ι_comp {m n : ℕ} (h : m ∣ n) : kernel.ι ((m : ℤ) • 𝟙 F) ≫ ((n : ℤ) • 𝟙 F) = 0 := by
  obtain ⟨r, rfl⟩ := h
  have h₁ : ((m * r : ℕ) : ℤ) • 𝟙 F = ((m : ℤ) • 𝟙 F) ≫ ((r : ℤ) • 𝟙 F) := by
    rw [Preadditive.comp_zsmul, Category.comp_id, smul_smul, Nat.cast_mul, mul_comm]
  rw [h₁, kernel.condition_assoc, zero_comp]

/-- The system of the parts of `F` killed by integers. -/
def killedPartDiagram : LNumber.{u + 1} L ⥤ Sheaf X.smallEtaleTopology AddCommGrpCat.{u + 1} where
  obj a := killedPart F a.val
  map h := kernel.lift _ (kernel.ι _) (killedPart_ι_comp F (leOfHom h))
  map_id a := by
    rw [← cancel_mono (kernel.ι _), kernel.lift_ι, Category.id_comp]
  map_comp h h' := by
    rw [← cancel_mono (kernel.ι _), Category.assoc, kernel.lift_ι, kernel.lift_ι, kernel.lift_ι]

/-- The sheaf `F` as a target of this system. -/
def killedPartCocone : Cocone (killedPartDiagram L F) where
  pt := F
  ι :=
    { app := fun a ↦ kernel.ι ((a.val : ℤ) • 𝟙 F)
      naturality := fun a b h ↦ by
        change kernel.lift _ (kernel.ι _) _ ≫ kernel.ι _ = kernel.ι _ ≫ 𝟙 F
        rw [kernel.lift_ι, Category.comp_id] }

variable {F} in
/-- A section killed by `n` is a section of the part killed by `n`. -/
theorem exists_section_killedPart {W : X.Etale} (n : ℕ) (z : F.obj.obj (op W)) (hz : n • z = 0) :
    ∃ y, (kernel.ι ((n : ℤ) • 𝟙 F)).hom.app (op W) y = z := by
  let Φ : Sheaf X.smallEtaleTopology AddCommGrpCat.{u + 1} ⥤ AddCommGrpCat.{u + 1} :=
    (sheafSections X.smallEtaleTopology AddCommGrpCat.{u + 1}).obj (op W)
  have hΦ : PreservesFiniteLimits Φ :=
    inferInstanceAs (PreservesFiniteLimits (sheafToPresheaf X.smallEtaleTopology AddCommGrpCat.{u + 1} ⋙
      (evaluation _ _).obj (op W)))
  have hΦadd : Φ.Additive := inferInstanceAs ((sheafToPresheaf X.smallEtaleTopology AddCommGrpCat.{u + 1} ⋙
      (evaluation _ _).obj (op W)).Additive)
  let T := ShortComplex.mk (kernel.ι ((n : ℤ) • 𝟙 F)) ((n : ℤ) • 𝟙 F) (kernel.condition _)
  have hT : T.Exact := ShortComplex.exact_kernel _
  have hTf : Mono T.f := inferInstanceAs (Mono (kernel.ι ((n : ℤ) • 𝟙 F)))
  have h₁ : (T.map Φ).Exact := hT.map_of_mono_of_preservesKernel Φ hTf inferInstance
  rw [ShortComplex.ab_exact_iff] at h₁
  refine h₁ z ?_
  have h₂ : Φ.map ((n : ℤ) • 𝟙 F) = (n : ℤ) • 𝟙 (Φ.obj F) := by
    rw [Functor.map_zsmul, CategoryTheory.Functor.map_id]
  change Φ.map ((n : ℤ) • 𝟙 F) z = 0
  rw [h₂]
  change (n : ℤ) • z = 0
  rw [natCast_zsmul, hz]

variable {L F} in
/-- A sheaf of `L`-torsion is the limit of its parts killed by integers. -/
theorem IsLTorsionSheaf.nonempty_isColimit (hF : IsLTorsionSheaf L F) : Nonempty (IsColimit (killedPartCocone L F)) := by
  let D := killedPartDiagram L F
  let d : colimit D ⟶ F := colimit.desc D (killedPartCocone L F)
  have hd (a : LNumber.{u + 1} L) : colimit.ι D a ≫ d = kernel.ι ((a.val : ℤ) • 𝟙 F) := colimit.ι_desc _ _
  have hmono : Mono d := by
    have hconn : CategoryTheory.IsConnected (LNumber.{u + 1} L) := IsFiltered.isConnected _
    have h :=MorphismProperty.IsStableUnderColimitsOfShape.condition
      (W := MorphismProperty.monomorphisms (Sheaf X.smallEtaleTopology AddCommGrpCat.{u + 1}))
      (J := LNumber.{u + 1} L) D ((Functor.const _).obj F) (colimit.cocone D) (constCocone _ F) (colimit.isColimit D)
      (isColimitConstCocone _ F) (killedPartCocone L F).ι
      (fun a ↦ inferInstanceAs (Mono (kernel.ι ((a.val : ℤ) • 𝟙 F)))) d fun a ↦ by
        refine (hd a).trans ?_
        exact (Category.comp_id _).symm
    exact h
  have hepi : Epi d := by
    refine (Sheaf.isLocallySurjective_iff_epi' (J := X.smallEtaleTopology) AddCommGrpCat.{u + 1} d).1 ⟨fun {V} x ↦ ?_⟩
    obtain ⟨R, hR, hk⟩ := hF V x
    refine X.smallEtaleTopology.superset_covering (fun W g hg ↦ ?_) hR
    obtain ⟨n, ⟨hn, hL⟩, hz⟩ := hk W g hg
    obtain ⟨y, hy⟩ := exists_section_killedPart n _ hz
    let a : LNumber.{u + 1} L := ⟨n, hn, hL⟩
    refine ⟨(colimit.ι D a).hom.app (op W) y, ?_⟩
    have h₁ := congrArg (fun φ : killedPart F n ⟶ F ↦ φ.hom.app (op W) y) (hd a)
    exact h₁.trans hy
  have hiso : IsIso ((colimit.isColimit D).desc (killedPartCocone L F)) := isIso_of_mono_of_epi d
  exact ⟨IsColimit.ofPointIso (colimit.isColimit D)⟩

end Torsion

/-! ### XIV.1.14 and XIV.1.13 -/

section Theorems

variable {S X : Scheme.{u}} {f : X ⟶ S} {U : X.Opens} {L : Set ℕ}

/-- **XIV.1.14**, for `f` smooth and `S` locally noetherian: let `U` be a retrocompact open subset of `X`, with complement `Y`, and `L` a
set of prime numbers that are invertible on `S`. Suppose that for every point `s` of `S`, the fibre `X_s` has étale depth `≥ q`
for `L` along `Y_s`. Then `f^* F` has étale `Y`-depth `≥ q` for every sheaf `F` of `L`-torsion on `S`.

SGA takes any `f` that is locally `(q - 2)`-acyclic for `L`. There the local rings of `X` are noetherian, and here `S` is locally
noetherian. -/
theorem hasEtaleDepthComplex_sheafInverseImage [IsLocallyNoetherian S] [Smooth f] [QuasiCompact U.ι]
    (hu : ∀ ℓ ∈ L, ℓ.Prime → IsUnit (ℓ : Γ(S, ⊤))) {q : ℤ}
    (h : ∀ s : S, HasSchemeEtaleDepth (f.fiberι s ⁻¹ᵁ U) L q)
    {F : Sheaf S.smallEtaleTopology AddCommGrpCat.{u + 1}} (hF : IsLTorsionSheaf L F) :
    HasEtaleDepthComplex U (sheafInverseImage f F) q := by
  have hfib : HasGeometricFibreDepth f U L q :=
    hasGeometricFibreDepth_of_fiber (V := ⊥) (fun _ hx ↦ hx.elim) hu fun s _ ↦ h s
  obtain ⟨hc⟩ := hF.nonempty_isColimit
  exact depth_sheafInverseImage_of_isColimit hc fun a ↦
    hfib.sheafInverseImage a.pos (a.isUnit hu) a.mem _ (killedPart_zsmul F a.val)

/-- The cone of a map between two objects killed by `n` is killed by `n²`. -/
theorem zsmul_id_cone_eq_zero {D : Type*} [Category* D] [Preadditive D] [HasZeroObject D] [HasShift D ℤ]
    [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D] {A B C : D} {a : A ⟶ B} {b : B ⟶ C} {c : C ⟶ A⟦(1 : ℤ)⟧}
    (hT : Triangle.mk a b c ∈ distTriang D) {n : ℤ} (hA : n • 𝟙 A = 0) (hB : n • 𝟙 B = 0) : (n * n) • 𝟙 C = 0 := by
  have hA' : n • 𝟙 (A⟦(1 : ℤ)⟧) = 0 := zsmul_id_map_eq_zero (shiftFunctor D (1 : ℤ)) hA
  have h₁ : (n • 𝟙 C) ≫ c = 0 := by
    rw [Preadditive.zsmul_comp, Category.id_comp, ← Category.comp_id c, ← Preadditive.comp_zsmul, hA', comp_zero]
  obtain ⟨y, hy⟩ : ∃ y : C ⟶ B, n • 𝟙 C = y ≫ b := Triangle.coyoneda_exact₃ _ hT _ h₁
  have h₂ : n • y = 0 := by
    rw [← Category.comp_id y, ← Preadditive.comp_zsmul, hB, comp_zero]
  rw [mul_smul, hy, ← Preadditive.zsmul_comp, h₂, zero_comp]

/-- **XIV.1.13**, for `f` smooth and `S` locally noetherian: let `V ⊆ S` and `U ⊆ X` be retrocompact open subsets, with complements
`Z` and `Y`, such that `f(Y) ⊆ Z`. Let `L` be a set of prime numbers that are invertible on `S`. Let `K` be a complex of abelian sheaves on
`S`, with degrees bounded below, killed by a positive integer `n` whose prime divisors are in `L`. Suppose that `K` has étale
`Z`-depth `≥ p`, and that for every point `s` of `Z` the fibre `X_s` has étale depth `≥ q` for `L` along `Y_s`. Then `f^* K` has étale
`Y`-depth `≥ p + q`.

SGA takes any complex with cohomology sheaves of `L`-torsion, and any `f` that is locally acyclic for `L` in a certain degree. -/
theorem hasEtaleDepthComplex_inverseImage_of_smooth [IsLocallyNoetherian S] [Smooth f] [QuasiCompact U.ι] {V : S.Opens}
    [QuasiCompact V.ι] (hVU : f ⁻¹ᵁ V ≤ U) (hu : ∀ ℓ ∈ L, ℓ.Prime → IsUnit (ℓ : Γ(S, ⊤))) {K : EtaleDerived S} {a : ℤ}
    (hK : K.IsGE a) {n : ℕ} (hn : 0 < n) (hL : ∀ ℓ : ℕ, ℓ.Prime → ℓ ∣ n → ℓ ∈ L) (hnK : (n : ℤ) • 𝟙 K = 0) {p q : ℤ}
    (hp : HasEtaleDepthComplex V K p) (hq : ∀ s : S, s ∉ V → HasSchemeEtaleDepth (f.fiberι s ⁻¹ᵁ U) L q) :
    HasEtaleDepthComplex U ((etaleAbelianDerivedInverseImage.{u, 0} f).obj K) (p + q) := by
  let m : LNumber.{0} L := ⟨n, hn, hL⟩
  have hfib : HasGeometricFibreDepth f U L q := hasGeometricFibreDepth_of_fiber hVU hu hq
  have ht : HasInvertibleTorsion S K := fun r ↦ hasTorsionOrdersInvertibleOn_of_zsmul_id hn (m.isUnit hu)
    (zsmul_id_map_eq_zero (DerivedCategory.homologyFunctor _ r) hnK)
  obtain ⟨C, v, w, hT⟩ := distinguished_cocone_triangle (openUnit V K)
  have hadd : (openDerived V).Additive := inferInstance
  have hC : (n * n : ℤ) • 𝟙 C = 0 := zsmul_id_cone_eq_zero hT hnK (zsmul_id_map_eq_zero (openDerived V) hnK)
  refine hasEtaleDepthComplex_inverseImage_add (commutesWithOpenDirectImage_of_smooth f V K hK ht) hVU hp hT fun i ↦ ?_
  let m' := m.mul m
  refine hfib.sheafInverseImage m'.pos (m'.isUnit hu) m'.mem _ ?_
  have h₁ : ((m'.val : ℕ) : ℤ) = (n * n : ℤ) := Nat.cast_mul n n
  rw [h₁]
  exact zsmul_id_map_eq_zero (DerivedCategory.homologyFunctor _ i) hC

end Theorems

end SGA.SGA2.ExposeXIV
