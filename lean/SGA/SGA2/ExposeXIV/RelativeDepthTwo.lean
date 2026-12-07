/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA2.ExposeXIV.DepthTwoSheaf
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.BaseChangeHigher.IntegralSurjectiveCover
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Colimits.CohomologyPullbackMap
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Colimits.SystemPullbackComparison
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Purity.AffineLineConstantUnit
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Purity.GlobalPurity
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.SmallEtaleBaseChangeAbOfSets
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.SmoothBaseChange.SepClosedFieldConstantSheaf
import StacksFrontier.RingTheory.Smooth.GeometricallyReducedFibres

/-!
# SGA 2, XIV.1.14 for depth 2

Let `f : X ⟶ S` be smooth, and `W` an open subset of `X` which is dense in all the geometric fibres of `f`. Let `F` be an
abelian étale sheaf on `S`. Then `f^* F` has étale depth `≥ 2` along the complement of `W`
(`hasEtaleDepthComplex_two_of_smooth`).

This is XIV.1.14 with `q = 2`, for a smooth `f`. The sheaf `F` need not be torsion.

Proof. It is enough to treat the direct images of sheaves on the geometric points of `S`, because `F` is the kernel of a
map between two such direct images. Direct images commute with `f^*`. So we may suppose that `S` is the spectrum of an
algebraically closed field. Then `F` is constant, and `X` is normal.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry Stacks.EtaleCohomology Pretriangulated Triangulated

attribute [local instance] HasDerivedCategory.standard

namespace SGA.SGA2.ExposeXIV

/-- An abelian sheaf, as a complex in degree `0`. -/
abbrev sheafComplex {X : Scheme.{u}} (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u + 1}) : EtaleDerived X :=
  (DerivedCategory.singleFunctor _ 0).obj F

/-- The inverse image of a sheaf, as a complex in degree `0`. -/
def derivedInverseImageSheafIso {X Y : Scheme.{u}} (f : X ⟶ Y) (F : Sheaf Y.smallEtaleTopology AddCommGrpCat.{u + 1}) :
    (etaleAbelianDerivedInverseImage.{u, 0} f).obj (sheafComplex F) ≅ sheafComplex ((smallEtalePullbackAb f).obj F) :=
  ((etaleAbelianInverseImage.{u, 0} f).mapDerivedCategorySingleFunctor 0).app F ≪≫
    (DerivedCategory.singleFunctor _ 0).mapIso ((smallEtalePullbackAbIsoInverseImage f).symm.app F)

/-- The depth of a sheaf can be checked near each point of the closed set. -/
theorem hasEtaleDepthComplex_sheaf_of_openCover {X : Scheme.{u}} {W : X.Opens}
    {F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u + 1}} {n : ℤ} (h : ∀ x : X, x ∉ W → ∃ V : X.Opens, x ∈ V ∧
      HasEtaleDepthComplex (V.ι ⁻¹ᵁ W) (sheafComplex ((smallEtalePullbackAb V.ι).obj F)) n) :
    HasEtaleDepthComplex W (sheafComplex F) n := by
  refine hasEtaleDepthComplex_of_openCover fun x hx ↦ ?_
  obtain ⟨V, hV, hF⟩ := h x hx
  exact ⟨V, hV, hF.of_iso (derivedInverseImageSheafIso V.ι F).symm⟩

/-- Isomorphic sheaves have the same depth. -/
theorem hasEtaleDepthComplex_sheaf_of_iso {X : Scheme.{u}} {W : X.Opens}
    {F F' : Sheaf X.smallEtaleTopology AddCommGrpCat.{u + 1}} (e : F ≅ F') {n : ℤ}
    (h : HasEtaleDepthComplex W (sheafComplex F) n) : HasEtaleDepthComplex W (sheafComplex F') n :=
  h.of_iso ((DerivedCategory.singleFunctor _ 0).mapIso e)

/-! ### Constant sheaves on a smooth scheme over a field -/

section Constant

/-- A constant sheaf on an integral normal scheme has depth `≥ 2` along the complement of every nonempty open subset. -/
theorem hasEtaleDepthComplex_two_constant_of_isIntegral {X : Scheme.{u}} [IsIntegral X] [IsNormal X] {W : X.Opens}
    (hW : (W : Set X).Nonempty) (A : AddCommGrpCat.{u + 1}) :
    HasEtaleDepthComplex W (sheafComplex ((constantSheaf X.smallEtaleTopology AddCommGrpCat.{u + 1}).obj A)) 2 := by
  rw [hasEtaleDepthComplex_two_iff_isIso_unit]
  have := Purity.isIso_constantSheafDirectImageMap_opensι W hW A
  exact Purity.isIso_app_of_iso_of_isIso _
    (asIso (constantSheafDirectImageMap.{u, 0} W.ι A)).symm
    (Purity.isIso_smallEtaleAdjunctionAb_unit_app_pushforward W.ι
      ((constantSheaf (Scheme.smallEtaleTopology W.toScheme) AddCommGrpCat.{u + 1}).obj (AddCommGrpCat.of A)))

/-- A constant sheaf on a smooth scheme over a field has depth `≥ 2` along the complement of every dense open subset. -/
theorem hasEtaleDepthComplex_two_constant_of_smooth {k : Type u} [Field k] {X : Scheme.{u}} (s : X ⟶ Spec (.of k))
    [Smooth s] {W : X.Opens} (hW : Dense (W : Set X)) (A : AddCommGrpCat.{u + 1}) :
    HasEtaleDepthComplex W (sheafComplex ((constantSheaf X.smallEtaleTopology AddCommGrpCat.{u + 1}).obj A)) 2 := by
  refine hasEtaleDepthComplex_sheaf_of_openCover fun x _ ↦ ?_
  obtain ⟨O, hO, hxO, hOi⟩ := exists_isOpen_isIrreducible_of_smooth s x
  let V : X.Opens := ⟨O, hO⟩
  have h₁ : IrreducibleSpace V := Subtype.irreducibleSpace hOi
  have h₂ : IsNormal V.toScheme := isNormal_of_smooth_over_field (V.ι ≫ s)
  have h₃ : ∀ v : V.toScheme, _root_.IsReduced (V.toScheme.presheaf.stalk v) := fun v ↦ by
    have : IsDomain (V.toScheme.presheaf.stalk v) := h₂.stalk_isDomain v
    exact isReduced_of_noZeroDivisors
  have h₄ : IsReduced V.toScheme := isReduced_of_isReduced_stalk V.toScheme
  have h₅ : IsIntegral V.toScheme := isIntegral_of_irreducibleSpace_of_isReduced _
  have h₆ : ((V.ι ⁻¹ᵁ W : V.toScheme.Opens) : Set V.toScheme).Nonempty := by
    obtain ⟨y, hyO, hyW⟩ := hW.inter_open_nonempty O hO ⟨x, hxO⟩
    exact ⟨⟨y, hyO⟩, hyW⟩
  exact ⟨V, hxO, hasEtaleDepthComplex_sheaf_of_iso ((smallEtalePullbackAbConstantIso V.ι).symm.app A)
    (hasEtaleDepthComplex_two_constant_of_isIntegral h₆ A)⟩

end Constant

/-! ### Smooth morphisms -/

section Smooth

/-- The open subset `W` of `X` is dense in all the geometric fibres of `f : X ⟶ S`. -/
def IsGeometricallyFibrewiseDense {X S : Scheme.{u}} (f : X ⟶ S) (W : X.Opens) : Prop :=
  ∀ ⦃Ω : Type u⦄ [Field Ω] [IsAlgClosed Ω] ⦃V : Scheme.{u}⦄ ⦃v : V ⟶ X⦄ ⦃g : V ⟶ Spec (.of Ω)⦄
    ⦃t : Spec (.of Ω) ⟶ S⦄, IsPullback v g f t → Dense (v ⁻¹' (W : Set X))

variable {X S : Scheme.{u}} {f : X ⟶ S} {W : X.Opens}

/-- The disjoint union of geometric points, one over each point of `S`. -/
def geometricPoints (S : Scheme.{u}) : Scheme.{u} :=
  ∐ fun s : S ↦ Spec (.of (AlgebraicClosure (S.residueField s)))

/-- The morphism from the disjoint union of geometric points. -/
def geometricPointsHom (S : Scheme.{u}) : geometricPoints S ⟶ S :=
  Sigma.desc fun s ↦ Spec.map (CommRingCat.ofHom (algebraMap (S.residueField s) _)) ≫ S.fromSpecResidueField s

/-- The inclusion of one of the geometric points. -/
def geometricPointsι (S : Scheme.{u}) (s : S) :
    Spec (.of (AlgebraicClosure (S.residueField s))) ⟶ geometricPoints S :=
  Sigma.ι (fun s : S ↦ Spec (.of (AlgebraicClosure (S.residueField s)))) s

theorem geometricPointsι_hom (S : Scheme.{u}) (s : S) : geometricPointsι S s ≫ geometricPointsHom S =
    Spec.map (CommRingCat.ofHom (algebraMap (S.residueField s) (AlgebraicClosure (S.residueField s)))) ≫
      S.fromSpecResidueField s :=
  Sigma.ι_desc _ _

instance (S : Scheme.{u}) : Surjective (geometricPointsHom S) where
  surj s := by
    let x : Spec (.of (AlgebraicClosure (S.residueField s))) :=
      IsLocalRing.closedPoint (AlgebraicClosure (S.residueField s))
    refine ⟨geometricPointsι S s x, ?_⟩
    have h₁ : (geometricPointsι S s ≫ geometricPointsHom S) x = s := by
      rw [geometricPointsι_hom]
      exact (Scheme.Hom.comp_apply _ _ _).trans (S.fromSpecResidueField_apply s _)
    exact (Scheme.Hom.comp_apply _ _ _).symm.trans h₁

/-- The theorem over a disjoint union of geometric points. -/
theorem hasEtaleDepthComplex_two_of_geometricPoints [Smooth f] (hW : IsGeometricallyFibrewiseDense f W)
    {T XT : Scheme.{u}} (eT : T = geometricPoints S) {h : XT ⟶ X} {e : XT ⟶ T} {a : T ⟶ S} (sq : IsPullback h e f a)
    (M : Sheaf T.smallEtaleTopology AddCommGrpCat.{u + 1}) :
    HasEtaleDepthComplex (h ⁻¹ᵁ W) (sheafComplex ((smallEtalePullbackAb e).obj M)) 2 := by
  subst eT
  refine hasEtaleDepthComplex_sheaf_of_openCover fun x _ ↦ ?_
  let Z : S → Scheme.{u} := fun s ↦ Spec (.of (AlgebraicClosure (S.residueField s)))
  obtain ⟨s, y, hy⟩ := exists_sigmaι_eq Z (e x)
  let ιs : Z s ⟶ geometricPoints S := Sigma.ι Z s
  have hιs : IsOpenImmersion ιs := inferInstanceAs (IsOpenImmersion (Sigma.ι Z s))
  let V : XT.Opens := e ⁻¹ᵁ ιs.opensRange
  have hxV : x ∈ V := ⟨y, hy⟩
  have hr : Set.range (V.ι ≫ e) ⊆ Set.range ιs := by
    rintro _ ⟨v, rfl⟩
    exact (Scheme.Hom.comp_apply V.ι e v).symm ▸ v.2
  let g : V.toScheme ⟶ Z s := IsOpenImmersion.lift ιs (V.ι ≫ e) hr
  have hg : g ≫ ιs = V.ι ≫ e := IsOpenImmersion.lift_fac _ _ _
  have sq₁ : IsPullback V.ι g e ιs :=
    (IsOpenImmersion.isPullback g V.ι ιs e hg.symm (by rw [Scheme.Opens.opensRange_ι])).flip
  have sq₂ : IsPullback (V.ι ≫ h) g f (ιs ≫ a) := sq₁.paste_horiz sq
  have hgs : Smooth g := MorphismProperty.of_isPullback sq₂ ‹_›
  have hd : Dense ((V.ι ⁻¹ᵁ (h ⁻¹ᵁ W) : V.toScheme.Opens) : Set V.toScheme) := hW sq₂
  let N := (smallEtalePullbackAb ιs).obj M
  let A := ((sheafSections (Scheme.smallEtaleTopology (Z s)) AddCommGrpCat.{u + 1}).obj
    (Opposite.op (SepClosedField.terminal (AlgebraicClosure (S.residueField s))))).obj N
  let eN : (constantSheaf (Scheme.smallEtaleTopology (Z s)) AddCommGrpCat.{u + 1}).obj A ≅ N :=
    asIso ((constantSheafAdj (Scheme.smallEtaleTopology (Z s)) AddCommGrpCat.{u + 1}
      (SepClosedField.terminalIsTerminal (AlgebraicClosure (S.residueField s)))).counit.app N)
  let i : (constantSheaf V.toScheme.smallEtaleTopology AddCommGrpCat.{u + 1}).obj A ≅
      (smallEtalePullbackAb V.ι).obj ((smallEtalePullbackAb e).obj M) :=
    (smallEtalePullbackAbConstantIso g).symm.app A ≪≫ (smallEtalePullbackAb g).mapIso eN ≪≫
      (smallEtalePullbackAbComp' g ιs (g ≫ ιs) rfl).app M ≪≫ (smallEtalePullbackAbComp' V.ι e (g ≫ ιs) hg).symm.app M
  exact ⟨V, hxV, hasEtaleDepthComplex_sheaf_of_iso i (hasEtaleDepthComplex_two_constant_of_smooth g hd A)⟩

/-- The direct image of a sheaf of depth `≥ 2` has depth `≥ 2`. -/
theorem hasEtaleDepthComplex_two_pushforward {Y X : Scheme.{u}} (h : Y ⟶ X) {W : X.Opens}
    {N : Sheaf Y.smallEtaleTopology AddCommGrpCat.{u + 1}}
    (hN : HasEtaleDepthComplex (h ⁻¹ᵁ W) (sheafComplex N) 2) :
    HasEtaleDepthComplex W (sheafComplex ((smallEtalePushforwardAb h).obj N)) 2 := by
  rw [hasEtaleDepthComplex_two_iff_isIso_unit] at hN ⊢
  let B := (smallEtalePullbackAb (h ⁻¹ᵁ W).ι).obj N
  have w : (h ⁻¹ᵁ W).ι ≫ h = (h ∣_ W) ≫ W.ι := (isPullback_morphismRestrict h W).w.symm
  let i : (smallEtalePushforwardAb h).obj N ≅ (smallEtalePushforwardAb W.ι).obj
      ((smallEtalePushforwardAb (h ∣_ W)).obj B) :=
    (smallEtalePushforwardAb h).mapIso (asIso ((smallEtaleAdjunctionAb (h ⁻¹ᵁ W).ι).unit.app N)) ≪≫
      (smallEtalePushforwardAbCompIso (h ⁻¹ᵁ W).ι h).app B ≪≫
      (eqToIso (congrArg smallEtalePushforwardAb w)).app B ≪≫
      (smallEtalePushforwardAbCompIso (h ∣_ W) W.ι).symm.app B
  exact Purity.isIso_app_of_iso_of_isIso _ i.symm
    (Purity.isIso_smallEtaleAdjunctionAb_unit_app_pushforward W.ι ((smallEtalePushforwardAb (h ∣_ W)).obj B))

/-- The kernel of a map between sheaves of depth `≥ 2`: if `0 → F → G → Q` is exact, `G` has depth `≥ 2`, and `Q` is a
subsheaf of a sheaf `G'` of depth `≥ 2`, then `F` has depth `≥ 2`. -/
theorem hasEtaleDepthComplex_two_of_exact {X : Scheme.{u}} {W : X.Opens}
    {T : ShortComplex (Sheaf X.smallEtaleTopology AddCommGrpCat.{u + 1})} (hT : T.Exact) [Mono T.f]
    {G' : Sheaf X.smallEtaleTopology AddCommGrpCat.{u + 1}} (j : T.X₃ ⟶ G') [Mono j]
    (h₂ : HasEtaleDepthComplex W (sheafComplex T.X₂) 2) (h₃ : HasEtaleDepthComplex W (sheafComplex G') 2) :
    HasEtaleDepthComplex W (sheafComplex T.X₁) 2 := by
  rw [hasEtaleDepthComplex_two_iff] at h₂ h₃ ⊢
  intro G
  let L := etaleAbelianInverseImage.{u, 0} W.ι
  refine ⟨fun x y hxy ↦ ?_, fun y ↦ ?_⟩
  · have hxy' : L.map x = L.map y := hxy
    rw [← cancel_mono T.f]
    refine (h₂ G).1 ?_
    change L.map (x ≫ T.f) = L.map (y ≫ T.f)
    rw [L.map_comp, L.map_comp, hxy']
  · obtain ⟨z, hz⟩ := (h₂ G).2 (y ≫ L.map T.f)
    have hz' : L.map z = y ≫ L.map T.f := hz
    have hzg₀ : L.map (z ≫ T.g) = 0 := by
      rw [L.map_comp, hz', Category.assoc, ← L.map_comp, T.zero, L.map_zero, comp_zero]
    have hzg : z ≫ T.g = 0 := by
      rw [← cancel_mono j, zero_comp]
      refine (h₃ G).1 ?_
      change L.map ((z ≫ T.g) ≫ j) = L.map 0
      rw [L.map_comp, hzg₀, L.map_zero, zero_comp]
    refine ⟨hT.lift z hzg, ?_⟩
    change L.map (hT.lift z hzg) = y
    rw [← cancel_mono (L.map T.f), ← L.map_comp, hT.lift_f, hz']

/-- **XIV.1.14** with `q = 2`, for `f` smooth: let `W` be an open subset of `X` which is dense in all the geometric fibres
of `f`. For every abelian sheaf `F` on `S`, the sheaf `f^* F` has étale depth `≥ 2` along the complement of `W`.

SGA takes any `f` which is locally `0`-acyclic, and torsion sheaves `F`. It asks that the fibres have étale depth `≥ 2`,
which is true here because they are normal. -/
theorem hasEtaleDepthComplex_two_of_smooth [Smooth f] (hW : IsGeometricallyFibrewiseDense f W)
    (F : Sheaf S.smallEtaleTopology AddCommGrpCat.{u + 1}) :
    HasEtaleDepthComplex W (sheafComplex ((smallEtalePullbackAb f).obj F)) 2 := by
  let a := geometricPointsHom S
  have hred : GeometricallyReduced f := geometricallyReduced_of_smooth f
  -- direct images from the geometric points
  have key (M : Sheaf (geometricPoints S).smallEtaleTopology AddCommGrpCat.{u + 1}) :
      HasEtaleDepthComplex W (sheafComplex ((smallEtalePullbackAb f).obj ((smallEtalePushforwardAb a).obj M))) 2 := by
    have sq := IsPullback.of_hasPullback f a
    have hβ := isIso_smallEtaleBaseChangeAb_of_flat_geometricallyReduced f (pullback.fst f a) (pullback.snd f a) a sq
    refine hasEtaleDepthComplex_sheaf_of_iso (asIso ((smallEtaleBaseChangeAb f a (pullback.fst f a) (pullback.snd f a)
      sq.w).app M)).symm ?_
    exact hasEtaleDepthComplex_two_pushforward (pullback.fst f a)
      (hasEtaleDepthComplex_two_of_geometricPoints hW rfl sq M)
  let i := (smallEtaleAdjunctionAb a).unit.app F
  have hi : Mono i := mono_smallEtaleUnitAb_of_surjective a F
  let Q := cokernel i
  let i' := (smallEtaleAdjunctionAb a).unit.app Q
  have hi' : Mono i' := mono_smallEtaleUnitAb_of_surjective a Q
  let T : ShortComplex (Sheaf S.smallEtaleTopology AddCommGrpCat.{u + 1}) :=
    ShortComplex.mk i (cokernel.π i) (cokernel.condition i)
  have hT : T.Exact := ShortComplex.exact_cokernel i
  have hTf : Mono T.f := hi
  obtain ⟨w, hT', hm⟩ := exact_smallEtalePullbackAb f hT
  have hm' : Mono ((smallEtalePullbackAb f).map i') := mono_smallEtalePullbackAb f i'
  exact @hasEtaleDepthComplex_two_of_exact _ _ (ShortComplex.mk _ _ w) hT' hm _ ((smallEtalePullbackAb f).map i') hm'
    (key _) (key _)

end Smooth

end SGA.SGA2.ExposeXIV
