/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA2.ExposeXIV.EtaleDepthAtStrictLocalization
import SGA.SGA2.ExposeXIV.EtaleDepthPointwise
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.CohomologicalDimension.Gabber.PuncturedStalkBaseChange
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.CohomologicalDimension.Gabber.ZariskiRiemann.GermDeathSpreads
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.LocalAcyclicity.SpecializationMap

/-!
# SGA 2, XIV.1.8: étale depth of complexes at points, on any scheme

Let `U` be a retrocompact open subset of a scheme `X`, with complement `Y`, and `K` a complex of abelian étale
sheaves on `X` with degrees bounded below.

* `HasEtaleDepthComplexAtPoint` (XIV.1.7): étale depth `≥ n` at a point `x`, that is, depth `≥ n` along the closed
  point of the strict localizations at `x`.
* `hasEtaleDepthComplex_iff_forall_atPoint` (XIV.1.8): `K` has étale `Y`-depth `≥ n` if and only if it has étale
  depth `≥ n` at each point of `Y`.
* `hasEtaleDepthComplexAt_iff_atPoint`: on a locally noetherian scheme this is the depth at a point of
  `EtaleDepthComplexesPointwise`.

Proof of XIV.1.8. Let `C` be the cone of `K → Rι_* ι^* K`, in degrees `≥ m`, and let `t` be a section of `H^m(C)`
over `W` étale over `X`. The points of `W` where `t` is not zero form a closed set. Take a maximal point `w` of it.
The strict localization `X̄` at `w` maps to `W`, and only its closed point goes to the closed set. So the image of
`t` on `X̄` is zero outside of the closed point. But the depth at the closed point is at least `m + 2`. So the
image of `t` on `X̄` is zero (`eq_zero_of_openUnit`), and `t` is zero at `w`.
-/

noncomputable section

universe u

open CategoryTheory Limits Opposite AlgebraicGeometry Stacks.EtaleCohomology Pretriangulated Triangulated

attribute [local instance] HasDerivedCategory.standard

namespace SGA.SGA2.ExposeXIV

variable {X : Scheme.{u}}

/-! ### Subsheaves of the lowest cohomology sheaf -/

/-- Let `U ≤ V`, let `C` be the cone of `K → Rι_* ι^* K` for `U`, in degrees `≥ m`, and let `K` have depth `≥ m + 2`
along the complement of `V`. A sheaf that is zero on `V` has no maps to `H^m(C)`, except zero. -/
theorem eq_zero_of_openUnit {U V : X.Opens} (hUV : U ≤ V) {K C : EtaleDerived X}
    {g : (openDerived U).obj K ⟶ C} {h : C ⟶ K⟦(1 : ℤ)⟧} (hT : Triangle.mk (openUnit U K) g h ∈ distTriang _)
    {m : ℤ} (hC : C.IsGE m) (hV : HasEtaleDepthComplex V K (m + 2))
    {J : Sheaf X.smallEtaleTopology AddCommGrpCat.{u + 1}}
    (hJ : IsZero ((etaleAbelianInverseImage.{u, 0} V.ι).obj J))
    (a : J ⟶ (DerivedCategory.homologyFunctor _ m).obj C) : a = 0 := by
  obtain ⟨κ, g', h', hκ, hT'⟩ := exists_openUnit_fac_cone hUV K hT
  obtain ⟨D, v, w, hD⟩ := distinguished_cocone_triangle (openUnit V K)
  have o := someOctahedron hκ hD hT' hT
  have hDge : DerivedCategory.TStructure.t.IsGE D (m + 1) := by
    have := hV v w hD
    rwa [show m + 2 - 1 = m + 1 by lia] at this
  -- the sheaf `J` in degree `m`
  let Z := (DerivedCategory.singleFunctor (Sheaf X.smallEtaleTopology AddCommGrpCat.{u + 1}) 0).obj J
  have hZ : DerivedCategory.TStructure.t.IsLE Z 0 :=
    inferInstanceAs (DerivedCategory.IsLE ((DerivedCategory.singleFunctor _ 0).obj J) 0)
  have hZ' : DerivedCategory.TStructure.t.IsLE (Z⟦(-m : ℤ)⟧) m :=
    DerivedCategory.TStructure.t.isLE_shift Z 0 (-m) m (by lia)
  let L := etaleAbelianDerivedInverseImage.{u, 0} V.ι
  have hLZ : IsZero (L.obj Z) :=
    ((DerivedCategory.singleFunctor _ 0).map_isZero hJ).of_iso
      (((etaleAbelianInverseImage.{u, 0} V.ι).mapDerivedCategorySingleFunctor 0).app J)
  have hLZ' : IsZero (L.obj (Z⟦(-m : ℤ)⟧)) :=
    ((shiftFunctor _ (-m)).map_isZero hLZ).of_iso ((L.commShiftIso (-m)).app Z)
  have hzero : ∀ (M : EtaleDerived V.toScheme)
      (x : Z⟦(-m : ℤ)⟧ ⟶ (etaleAbelianDerivedDirectImage.{u, 0} V.ι).obj M), x = 0 := fun M x ↦
    ((etaleAbelianDerivedAdjunction.{u, 0} V.ι).homEquiv _ _).symm.injective (hLZ'.eq_of_src _ _)
  have key : ∀ x : Z⟦(-m : ℤ)⟧ ⟶ C, x = 0 := by
    intro x
    obtain ⟨y, hy⟩ := Triangle.coyoneda_exact₂ _ o.mem x (hzero _ _)
    have hy₀ : y = 0 := DerivedCategory.TStructure.t.zero_of_isLE_of_isGE y m (m + 1) (by lia) hZ' hDge
    rw [hy, hy₀]
    exact Limits.zero_comp
  obtain ⟨α, hα⟩ := (DerivedCategory.extSingleLinearEquivOfIsGE ℤ J C m).surjective a
  let c : (C⟦m⟧)⟦-m⟧ ≅ C := (shiftFunctorCompIsoId (EtaleDerived X) m (-m) (by lia)).app C
  let β : Z⟦-m⟧ ⟶ (C⟦m⟧)⟦-m⟧ := (shiftFunctor (EtaleDerived X) (-m)).map α
  have hβ : β = 0 := by
    have h₂ := congrArg (· ≫ c.inv) (key (β ≫ c.hom))
    simpa using h₂
  have hα₀ : α = 0 := (shiftFunctor (EtaleDerived X) (-m)).map_injective
    (hβ.trans (Functor.map_zero _ _ _).symm)
  rw [← hα, hα₀, map_zero]

/-! ### The points where a section is not zero -/

section Support

theorem map_eq_zero_iff_of_iso {𝒜 ℬ : Type*} [Category* 𝒜] [Category* ℬ] [HasZeroMorphisms ℬ] {F G : 𝒜 ⥤ ℬ}
    (e : F ≅ G) {A B : 𝒜} (t : A ⟶ B) : F.map t = 0 ↔ G.map t = 0 := by
  constructor
  · intro h
    have h₁ := e.inv.naturality t
    rw [h, comp_zero] at h₁
    rw [← cancel_mono (e.inv.app B), h₁, zero_comp]
  · intro h
    have h₁ := e.hom.naturality t
    rw [h, comp_zero] at h₁
    rw [← cancel_mono (e.hom.app B), h₁, zero_comp]

/-- The stalk of the inverse image of a map of sheaves. -/
theorem stalk_inverseImage_map_eq_zero_iff {W : Scheme.{u}} (f : W ⟶ X) (η : GeometricPoint W)
    {F G : Sheaf X.smallEtaleTopology AddCommGrpCat.{u + 1}} (t : F ⟶ G) :
    (Scheme.etaleStalkAb η).map ((etaleAbelianInverseImage.{u, 0} f).map t) = 0 ↔
      (Scheme.etaleStalkAb (mapGeometricPoint η f)).map t = 0 := by
  let e : etaleAbelianInverseImage.{u, 0} f ⋙ smallEtaleStalkAb η.hom ≅ smallEtaleStalkAb (η.hom ≫ f) :=
    Functor.isoWhiskerRight (smallEtalePullbackAbIsoInverseImage f).symm (smallEtaleStalkAb η.hom) ≪≫
      smallEtaleStalkPullbackAbIso f η.hom
  exact map_eq_zero_iff_of_iso e t

/-- `eq_zero_of_openUnit` for a map that is zero at the geometric points of `V`. -/
theorem eq_zero_of_openUnit_of_stalk {U V : X.Opens} (hUV : U ≤ V) {K C : EtaleDerived X}
    {g : (openDerived U).obj K ⟶ C} {h : C ⟶ K⟦(1 : ℤ)⟧} (hT : Triangle.mk (openUnit U K) g h ∈ distTriang _)
    {m : ℤ} (hC : C.IsGE m) (hV : HasEtaleDepthComplex V K (m + 2))
    {F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u + 1}}
    (a : F ⟶ (DerivedCategory.homologyFunctor _ m).obj C)
    (ha : ∀ η : GeometricPoint X, geomPoint η ∈ V → (Scheme.etaleStalkAb η).map a = 0) : a = 0 := by
  generalize hG : (DerivedCategory.homologyFunctor (Sheaf X.smallEtaleTopology AddCommGrpCat.{u + 1}) m).obj C = G
    at a ha
  have hzero : IsZero ((etaleAbelianInverseImage.{u, 0} V.ι).obj (Abelian.image a)) := by
    refine isZero_of_forall_isZero_smallEtaleStalkAb _ fun η' ↦ ?_
    refine (isZero_stalk_inverseImage_iff V.ι η' _).2 ?_
    let η₁ := mapGeometricPoint η' V.ι
    have hη₁ : geomPoint η₁ ∈ V := by
      rw [geomPoint_mapGeometricPoint]
      exact (geomPoint η').2
    let Φ := smallEtaleStalkAb η₁.hom
    have h₃ : Φ.map (Abelian.factorThruImage a) ≫ Φ.map (Abelian.image.ι a) = 0 := by
      rw [← Functor.map_comp, Abelian.image.fac]
      exact ha η₁ hη₁
    have h₄ : Φ.map (Abelian.image.ι a) = 0 := by
      rw [← cancel_epi (Φ.map (Abelian.factorThruImage a)), h₃, comp_zero]
    change IsZero (Φ.obj (Abelian.image a))
    rw [IsZero.iff_id_eq_zero, ← cancel_mono (Φ.map (Abelian.image.ι a)), h₄, comp_zero, zero_comp]
  have h₁ : Abelian.image.ι a = 0 := by
    subst hG
    exact eq_zero_of_openUnit hUV hT hC hV hzero _
  rw [← Abelian.image.fac a, h₁, comp_zero]

/-- A map of sheaves is zero if it is zero on all stalks. -/
theorem eq_zero_of_forall_stalk {F G : Sheaf X.smallEtaleTopology AddCommGrpCat.{u + 1}} (t : F ⟶ G)
    (h : ∀ η : GeometricPoint X, (Scheme.etaleStalkAb η).map t = 0) : t = 0 := by
  have hz : IsZero (Abelian.image t) := by
    refine isZero_of_forall_isZero_smallEtaleStalkAb _ fun η ↦ ?_
    let Φ := smallEtaleStalkAb η.hom
    have h₁ : Φ.map (Abelian.factorThruImage t) ≫ Φ.map (Abelian.image.ι t) = 0 := by
      rw [← Functor.map_comp, Abelian.image.fac]
      exact h η
    have h₂ : Φ.map (Abelian.image.ι t) = 0 := by
      rw [← cancel_epi (Φ.map (Abelian.factorThruImage t)), h₁, comp_zero]
    rw [IsZero.iff_id_eq_zero, ← cancel_mono (Φ.map (Abelian.image.ι t)), h₂, comp_zero, zero_comp]
  rw [← Abelian.image.fac t, hz.eq_of_tgt (Abelian.factorThruImage t) 0, zero_comp]

private theorem preservesFilteredColimits_forget :
    PreservesFilteredColimitsOfSize.{u, u} (forget AddCommGrpCat.{u + 1}) :=
  preservesFilteredColimitsOfSize_of_univLE.{u + 1, u + 1, u, u} (forget AddCommGrpCat.{u + 1})

variable {F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u + 1}} (t : integerSheaf X ⟶ F)

/-- The global section of `F` given by a map `ℤ → F`. -/
def sectionOfHom : F.obj.obj (op (Scheme.Etale.mk (𝟙 X))) :=
  (toSheafify X.smallEtaleTopology ((Functor.const _).obj (AddCommGrpCat.of (ULift.{u + 1} ℤ))) ≫ t.hom).app
    (op (Scheme.Etale.mk (𝟙 X))) (ULift.up 1)

/-- A map `ℤ → F` is zero at a geometric point if and only if the germ of the section is zero. -/
theorem stalk_map_eq_zero_iff {Ω : Type u} [Field Ω] [IsSepClosed Ω] (x : Spec (.of Ω) ⟶ X)
    (v : (Scheme.pointSmallEtale x).fiber.obj (Scheme.Etale.mk (𝟙 X))) :
    (smallEtaleStalkAb x).map t = 0 ↔
      (Scheme.pointSmallEtale x).toPresheafFiber _ v F.obj (sectionOfHom t) = 0 := by
  have := preservesFilteredColimits_forget.{u}
  let p := Scheme.pointSmallEtale x
  let J := X.smallEtaleTopology
  let P : X.Etaleᵒᵖ ⥤ AddCommGrpCat.{u + 1} := (Functor.const _).obj (AddCommGrpCat.of (ULift.{u + 1} ℤ))
  let T := Scheme.Etale.mk (𝟙 X)
  let θ : P ⟶ (integerSheaf X).obj := toSheafify J P
  let ψ : P ⟶ F.obj := θ ≫ t.hom
  have hmap : (smallEtaleStalkAb x).map t = p.presheafFiber.map t.hom := rfl
  have hψ : p.presheafFiber.map ψ = p.presheafFiber.map θ ≫ p.presheafFiber.map t.hom := Functor.map_comp _ _ _
  have hgerm (W : X.Etale) (w : p.fiber.obj W) (n : P.obj (op W)) :
      p.presheafFiber.map ψ (p.toPresheafFiber W w P n) = p.toPresheafFiber W w F.obj (ψ.app (op W) n) :=
    congrArg (fun a : P.obj (op W) ⟶ _ ↦ a n) (p.toPresheafFiber_naturality ψ W w)
  rw [hmap]
  constructor
  · intro h
    have h₁ : p.presheafFiber.map ψ = 0 := hψ.trans ((congrArg (_ ≫ ·) h).trans comp_zero)
    have h₂ := hgerm T v (ULift.up 1)
    rw [h₁] at h₂
    exact h₂.symm
  · intro h
    have hunit (n : ℤ) (W : X.Etale) : ψ.app (op W) (ULift.up n) =
        n • F.obj.map ((isTerminalEtaleMkId X).from W).op (sectionOfHom t) := by
      have h₁ : ψ.app (op W) (ULift.up 1) = F.obj.map ((isTerminalEtaleMkId X).from W).op (sectionOfHom t) :=
        congrArg (fun a : P.obj (op T) ⟶ _ ↦ a (ULift.up 1)) (ψ.naturality ((isTerminalEtaleMkId X).from W).op)
      have h₂ : (ULift.up n : ULift.{u + 1} ℤ) = n • ULift.up 1 := by
        ext
        simp
      rw [← h₁, ← map_zsmul]
      exact congrArg _ h₂
    have h₁ : p.presheafFiber.map ψ = 0 := by
      ext y
      obtain ⟨W, w, n, rfl⟩ := p.toPresheafFiber_jointly_surjective y
      rw [hgerm]
      have hv : p.fiber.map ((isTerminalEtaleMkId X).from W) w = v :=
        (p.uniqueFiberObj T (isTerminalEtaleMkId X)).instSubsingleton.elim _ _
      have h₂ : p.toPresheafFiber W w F.obj (F.obj.map ((isTerminalEtaleMkId X).from W).op (sectionOfHom t)) = 0 := by
        rw [GrothendieckTopology.Point.toPresheafFiber_w_apply, hv]
        exact h
      have h₃ := hunit n.down W
      have h₄ : p.toPresheafFiber W w F.obj (ψ.app (op W) n) =
          n.down • p.toPresheafFiber W w F.obj (F.obj.map ((isTerminalEtaleMkId X).from W).op (sectionOfHom t)) := by
        rw [← map_zsmul]
        exact congrArg _ h₃
      rw [h₄, h₂, smul_zero]
      rfl
    have hθ : IsIso (p.presheafFiber.map θ) :=
      inferInstanceAs (IsIso (p.presheafFiber.map (toSheafify J P)))
    have h₂ : p.presheafFiber.map θ ≫ p.presheafFiber.map t.hom = p.presheafFiber.map θ ≫ 0 :=
      (hψ.symm.trans h₁).trans comp_zero.symm
    exact (cancel_epi (p.presheafFiber.map θ)).1 h₂

/-- The points where a map `ℤ → F` is not zero form a closed set. -/
theorem isClosed_stalk_map_ne_zero :
    IsClosed {w : X | ∃ η : GeometricPoint X, geomPoint η = w ∧ (Scheme.etaleStalkAb η).map t ≠ 0} := by
  rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
  intro w hw
  let η := GeometricPoint.ofPoint X w
  have hη : geomPoint η = w :=
    (congrArg η.hom (Subsingleton.elim _ _)).trans (GeometricPoint.ofPoint_liesOver X w)
  have h0 : (smallEtaleStalkAb η.hom).map t = 0 := by
    by_contra hne
    exact hw ⟨η, hη, hne⟩
  let v (η : GeometricPoint X) : (Scheme.pointSmallEtale η.hom).fiber.obj (Scheme.Etale.mk (𝟙 X)) :=
    Over.homMk η.hom (Category.comp_id _)
  have hv (η : GeometricPoint X) : (v η).left (default : Spec (.of η.residueField)) = geomPoint η :=
    congrArg η.hom (Subsingleton.elim _ _)
  obtain ⟨O, hO, hmem, hall⟩ := exists_isOpen_forall_toPresheafFiber_eq_zero F (Scheme.Etale.mk (𝟙 X))
    (sectionOfHom t) η.hom (v η) ((stalk_map_eq_zero_iff t η.hom (v η)).1 h0)
  refine ⟨O, ?_, hO, ?_⟩
  · rintro z hz ⟨η', hη', hne⟩
    refine hne ((stalk_map_eq_zero_iff t η'.hom (v η')).2 (hall _ η'.hom (v η') ?_))
    rw [hv, hη']
    exact hz
  · rw [← hη, ← hv]
    exact hmem

end Support

/-! ### Depth at a point -/

section Point

variable (B : BigEtaleSite.{u}) (hX : B.Contains X)

/-- The strict localization at `ξ` without its closed point. -/
abbrev puncturedStrictLocalization (ξ : GeometricPoint X) : (strictHenselization B X hX ξ).Opens :=
  puncturedSpec (.of ↥(etaleLocalRing B X hX ξ))

/-- The closed point is the only point of the strict localization at `ξ` over the image of `ξ`. -/
theorem preimage_complClosure_eq (ξ : GeometricPoint X) :
    strictHenselizationToBase B X hX ξ ⁻¹ᵁ complClosure (geomPoint ξ) = puncturedStrictLocalization B hX ξ := by
  ext z
  constructor
  · intro hz hc
    have hc' : z = IsLocalRing.closedPoint ↥(etaleLocalRing B X hX ξ) := hc
    have h₁ : strictHenselizationToBase B X hX ξ z = geomPoint ξ :=
      (congrArg _ hc').trans (strictHenselizationToBase_closedPoint B X hX ξ)
    have h₂ : strictHenselizationToBase B X hX ξ z ∈ complClosure (geomPoint ξ) := hz
    rw [h₁] at h₂
    exact notMem_complClosure (geomPoint ξ) h₂
  · intro hz
    by_contra hne
    exact hz (eq_closedPoint_of_strictHenselizationToBase_eq B hX ξ z
      (strictHenselizationToBase_eq_of_notMem B hX ξ z hne))

/-- **XIV.1.7**, complexes: étale depth `≥ n` at the point `x`. For every geometric point over `x`, with strict
localization `X̄`, the inverse image of `K` on `X̄` has étale depth `≥ n` along the closed point of `X̄`. (SGA takes
one geometric point over `x`. It prints `> n`; this must be `≥ n`, as in 1.8.1.) -/
def HasEtaleDepthComplexAtPoint (K : EtaleDerived X) (x : X) (n : ℤ) : Prop :=
  ∀ ξ : GeometricPoint X, geomPoint ξ = x → HasEtaleDepthComplex (puncturedStrictLocalization B hX ξ)
    ((etaleAbelianDerivedInverseImage.{u, 0} (strictHenselizationToBase B X hX ξ)).obj K) n

variable {U : X.Opens} {K : EtaleDerived X}

/-- **XIV.1.8.1**, complexes: étale depth along the complement of a retrocompact open set gives étale depth at its
points. -/
theorem HasEtaleDepthComplex.atPoint [QuasiCompact U.ι] {a : ℤ} (hK : K.IsGE a) {n : ℤ}
    (h : HasEtaleDepthComplex U K n) {y : X} (hy : y ∉ U) : HasEtaleDepthComplexAtPoint B hX K y n := by
  rintro ξ rfl
  have h₁ := h.strictLocalization_of_isGE B hX ξ hK
  refine h₁.of_le ?_
  rw [← preimage_complClosure_eq]
  exact fun z hz ↦ le_complClosure hy hz

/-- The step of the induction in XIV.1.8. -/
theorem HasEtaleDepthComplex.succ_of_atPoint [QuasiCompact U.ι] {a : ℤ} (hK : K.IsGE a) {m : ℤ}
    {C : EtaleDerived X} {v : (openDerived U).obj K ⟶ C} {w : C ⟶ K⟦(1 : ℤ)⟧}
    (hT : Triangle.mk (openUnit U K) v w ∈ distTriang (EtaleDerived X)) (hC : C.IsGE m)
    (hat : ∀ y, y ∉ U → HasEtaleDepthComplexAtPoint B hX K y (m + 2)) :
    IsZero ((DerivedCategory.homologyFunctor _ m).obj C) := by
  let G := (DerivedCategory.homologyFunctor _ m).obj C
  refine isZero_of_forall_integerSheaf_hom_eq_zero G fun W g _ t ↦ ?_
  let S : Set W := {w | ∃ η : GeometricPoint W, geomPoint η = w ∧ (Scheme.etaleStalkAb η).map t ≠ 0}
  have hS : IsClosed S := isClosed_stalk_map_ne_zero t
  refine eq_zero_of_forall_stalk t fun η₀ ↦ ?_
  by_contra hne₀
  obtain ⟨y, ⟨η, hη, hne⟩, hmax⟩ := exists_maximal_point hS ⟨_, η₀, rfl, hne₀⟩
  refine hne ?_
  -- the strict localization at `y` maps to `W`
  let ξ := mapGeometricPoint η g
  let W' : X.Etale := Scheme.Etale.mk g
  let f := strictHenselizationToBase B X hX ξ
  let r : strictHenselization B X hX ξ ⟶ W :=
    strictHenselizationNeighborhoodLift B X hX ξ W' (Over.homMk η.hom rfl)
  have hr : r ≫ g = f := strictHenselizationNeighborhoodLift_comp B X hX ξ W' _
  have hrη : geometricPointToStrictHenselization B X hX ξ ≫ r = η.hom :=
    geometricPointToStrictHenselization_comp_neighborhoodLift B X hX ξ W' _
  have hry : r (IsLocalRing.closedPoint ↥(etaleLocalRing B X hX ξ)) = y := by
    have h₁ : (geometricPointToStrictHenselization B X hX ξ ≫ r) (IsLocalRing.closedPoint η.residueField) = y :=
      congr($hrη (IsLocalRing.closedPoint η.residueField)).trans hη
    exact (congrArg r (geometricPointToStrictHenselization_closedPoint B X hX ξ)).symm.trans
      ((Scheme.Hom.comp_apply (geometricPointToStrictHenselization B X hX ξ) r _).symm.trans h₁)
  have hxy : geomPoint ξ = g y := by
    rw [geomPoint_mapGeometricPoint, hη]
  -- the point is not in `U`
  have hxU : geomPoint ξ ∉ U := by
    intro hxU
    refine hne ?_
    have h₁ : IsZero ((Scheme.etaleStalkAb ξ).obj G) := isZero_stalk_cone_of_mem hT m ξ hxU
    exact ((isZero_stalk_inverseImage_iff g η G).2 h₁).eq_of_tgt _ _
  obtain ⟨v', w', hT'⟩ := exists_distTriang_of_commutes
    (commutesWithOpenDirectImage_of_strictHenselization_of_isGE (U := U) B hX ξ hK) hT
  let V := puncturedStrictLocalization B hX ξ
  let Lr := etaleAbelianInverseImage.{u, 0} r
  let Lf := etaleAbelianInverseImage.{u, 0} f
  let C' := (etaleAbelianDerivedInverseImage.{u, 0} f).obj C
  have hC' : C'.IsGE m := isGE_derivedInverseImage f C m hC
  let e : Lr.obj ((etaleAbelianInverseImage.{u, 0} g).obj G) ≅ (DerivedCategory.homologyFunctor _ m).obj C' :=
    ((etaleAbelianInverseImageCompIso'.{u, 0} r g f hr.symm).symm.app G) ≪≫
      ((Functor.mapDerivedCategoryHomologyFunctorIso Lf m).app C).symm
  let a := Lr.map t ≫ e.hom
  have hVeq : f ⁻¹ᵁ complClosure (geomPoint ξ) = V := preimage_complClosure_eq B hX ξ
  have hUV : f ⁻¹ᵁ U ≤ V := by
    rw [← hVeq]
    exact fun z hz ↦ le_complClosure hxU hz
  -- the image of `t` on the strict localization is zero outside of the closed point
  have hzero : ∀ η₁ : GeometricPoint (strictHenselization B X hX ξ), geomPoint η₁ ∈ V →
      (Scheme.etaleStalkAb η₁).map a = 0 := by
    intro η₁ hη₁
    have h₁ : (Scheme.etaleStalkAb (mapGeometricPoint η₁ r)).map t = 0 := by
      by_contra h₂
      have h₃ : geomPoint (mapGeometricPoint η₁ r) = r (geomPoint η₁) := geomPoint_mapGeometricPoint η₁ r
      have h₄ : r (geomPoint η₁) ⤳ y := by
        rw [← hry]
        exact (IsLocalRing.specializes_closedPoint (geomPoint η₁)).map r.continuous
      have h₅ : r (geomPoint η₁) = y := hmax _ ⟨_, h₃, h₂⟩ h₄
      have h₆ : f (geomPoint η₁) = geomPoint ξ := by
        rw [hxy, ← h₅, ← Scheme.Hom.comp_apply, hr]
      have h₇ : geomPoint η₁ ∈ f ⁻¹ᵁ complClosure (geomPoint ξ) := by
        rw [hVeq]
        exact hη₁
      have h₈ : f (geomPoint η₁) ∈ complClosure (geomPoint ξ) := h₇
      rw [h₆] at h₈
      exact notMem_complClosure _ h₈
    have h₂ : (Scheme.etaleStalkAb η₁).map (Lr.map t) = 0 := (stalk_inverseImage_map_eq_zero_iff r η₁ t).2 h₁
    exact ((Scheme.etaleStalkAb η₁).map_comp (Lr.map t) e.hom).trans ((congrArg (· ≫ _) h₂).trans zero_comp)
  have h₁ : a = 0 := eq_zero_of_openUnit_of_stalk hUV hT' hC' (hat _ hxU ξ rfl) a hzero
  have h₂ : Lr.map t = 0 := by
    rw [← cancel_mono e.hom, zero_comp]
    exact h₁
  let s : GeometricPoint (strictHenselization B X hX ξ) :=
    { residueField := η.residueField, hom := geometricPointToStrictHenselization B X hX ξ }
  have h₃ : (smallEtaleStalkAb (geometricPointToStrictHenselization B X hX ξ ≫ r)).map t = 0 :=
    (stalk_inverseImage_map_eq_zero_iff r s t).1
      ((congrArg (fun b ↦ (Scheme.etaleStalkAb s).map b) h₂).trans (Functor.map_zero _ _ _))
  rw [hrη] at h₃
  exact h₃

/-- **XIV.1.8**, complexes with degrees bounded below, on any scheme: if `U` is retrocompact, `K` has étale depth
`≥ n` along the complement of `U` if and only if it has étale depth `≥ n` at each of its points. -/
theorem hasEtaleDepthComplex_iff_forall_atPoint [QuasiCompact U.ι] {a : ℤ} (hK : K.IsGE a) (n : ℤ) :
    HasEtaleDepthComplex U K n ↔ ∀ y, y ∉ U → HasEtaleDepthComplexAtPoint B hX K y n := by
  refine ⟨fun h y hy ↦ h.atPoint B hX hK hy, fun hat ↦ ?_⟩
  obtain ⟨C, v, w, hT⟩ := distinguished_cocone_triangle (openUnit U K)
  refine isCoconnected_of_distTriang hT (isGE_of_forall_lowest (hasEtaleDepthComplex_of_isGE hK v w hT) ?_)
  intro m hmn hC
  exact HasEtaleDepthComplex.succ_of_atPoint B hX hK hT hC
    fun y hy ξ hξ ↦ (hat y hy ξ hξ).of_ge (by lia)

/-- On a locally noetherian scheme, the étale depth at a point is the one of `EtaleDepthComplexesPointwise`, which
uses the stalks of `K → Rv_* v^* K` on `X`. -/
theorem hasEtaleDepthComplexAt_iff_atPoint [IsLocallyNoetherian X] {a : ℤ} (hK : K.IsGE a) (x : X) (n : ℤ) :
    HasEtaleDepthComplexAt K x n ↔ HasEtaleDepthComplexAtPoint B hX K x n := by
  constructor
  · rintro h ξ rfl
    obtain ⟨C, v, w, hT⟩ := distinguished_cocone_triangle (openUnit (complClosure (geomPoint ξ)) K)
    obtain ⟨v', w', hT'⟩ := exists_distTriang_of_commutes
      (commutesWithOpenDirectImage_of_strictHenselization_of_isGE B hX ξ hK) hT
    have hD := isGE_inverseImage_of_stalks B hX ξ hT (n - 1) fun ξ' hξ' ↦
      (isGE_derivedStalk_iff ξ' C (n - 1)).1 (h ξ' hξ' _ _ ((derivedStalk ξ').map_distinguished _ hT))
    have hdep : HasEtaleDepthComplex
        (strictHenselizationToBase B X hX ξ ⁻¹ᵁ complClosure (geomPoint ξ))
        ((etaleAbelianDerivedInverseImage.{u, 0} (strictHenselizationToBase B X hX ξ)).obj K) n :=
      isCoconnected_of_distTriang hT' hD
    rwa [preimage_complClosure_eq] at hdep
  · intro h
    refine (hasEtaleDepthComplexAt_iff_strictLocalization B hX hK x).2 ?_
    rintro ξ rfl p
    have hdep := h ξ rfl
    rw [← preimage_complClosure_eq] at hdep
    exact ⟨(hdep.restriction_top p).1, fun hp ↦ (hdep.restriction_top p).2 hp.le⟩

end Point

end SGA.SGA2.ExposeXIV
