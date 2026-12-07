/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA4.ExposeXVI.ProperSmoothAndPurity
import SGA.SGA4.ExposeXII.ProperBaseChange
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.LocalAcyclicity.ProperLocallyAcyclicSpecialization

/-!
# SGA 4, Exposé XVI, 2.3 and 2.5: cohomology of the fibres of a proper morphism

* 2.3, for complexes: if `f` is proper and locally acyclic for `K`, then the specialization maps
  of `Rf_* K` are isomorphisms;
* 2.5, for `f` smooth: if the base is connected, all geometric fibres have the same cohomology.

For 2.5 we use 2.2 (the sheaves `R^q f_* F` are locally constant) and proper base change. The
general step is `nonempty_stalk_iso`: on a connected scheme, all stalks of a locally constant sheaf
are isomorphic.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry Stacks.EtaleCohomology

namespace SGA.SGA4.ExposeXVI

section Derived

attribute [local instance] HasDerivedCategory.standard

/-- XVI.2.3 for complexes (Stacks 0GJW): let `f : X → S` be proper, and let `K` be a complex of
abelian sheaves on `X`, bounded below, with torsion cohomology, such that `f` is locally acyclic
for `K`. Then each specialization map `(Rf_* K)_s → (Rf_* K)_t` is an isomorphism.

SGA: `K` is one locally constant torsion sheaf, `f` is locally `n`-acyclic, and the claim is for
degrees `≤ n`; also sheaves of sets and groups. `B` is a big étale site that contains `X` and `S`;
it only fixes the model of the strict localizations. -/
theorem isIso_specializationStalk_of_isProper (B : BigEtaleSite.{u}) {X S : Scheme.{u}}
    (hX : B.Contains X) (hS : B.Contains S) (f : X ⟶ S) [IsProper f] (s : GeometricPoint S)
    (t : GeometricPoint (strictHenselization B S hS s)) (K : smallEtaleDerivedCategory X) (m : ℤ)
    (hK : K.IsGE m) (hla : IsLocallyAcyclicRelative B hX hS f K)
    (hKt : Stacks.Torsion.torsionCohomologyProperty.{u + 1} (Scheme.smallEtaleTopology X) K) :
    IsIso ((smallEtaleDerivedSpecializationStalkAbAt B S hS s t).app
      ((smallEtaleDerivedPushforwardAb f).obj K)) :=
  (isIso_specializationStalk_and_cospecializationMap_of_isProper B hX hS f s t K m hK hla hKt).1

end Derived

section Stalks

variable (Λ : Type) [CommRing Λ] {Y : Scheme.{u}}

/-- The stalk of an abelian sheaf at a geometric point, in the model used in XII 5.2. -/
noncomputable abbrev stalkAt {Ω : Type u} [Field Ω] [IsSepClosed Ω] (y : Spec (.of Ω) ⟶ Y)
    (G : Sheaf Y.smallEtaleTopology AddCommGrpCat.{u + 1}) : AddCommGrpCat.{u + 1} :=
  (((Scheme.pointSmallEtale y).ulift.{u + 1}).sheafFiber (A := AddCommGrpCat.{u + 1})).obj G

/-- If `F` is constant with value `E` over an étale `V → Y`, then the stalk of `F` at a geometric
point that lifts to `V` is `E`. -/
theorem nonempty_stalk_iso_of_constant (F : EtaleModules.{u, 0} Λ Y) (V : Y.Etale)
    (E : ModuleCat.{u + 1} Λ)
    (c : (constantSheaf (Y.smallEtaleTopology.over V) (ModuleCat.{u + 1} Λ)).obj E ≅
      (Y.smallEtaleTopology.overPullback (ModuleCat.{u + 1} Λ) V).obj F)
    {Ω : Type u} [Field Ω] [IsSepClosed Ω] (y : Spec (.of Ω) ⟶ Y)
    (v : (Scheme.pointSmallEtale y).fiber.obj V) :
    Nonempty (stalkAt y ((etaleModuleForget Λ Y).obj F) ≅
      (forget₂ (ModuleCat.{u + 1} Λ) AddCommGrpCat.{u + 1}).obj E) := by
  let Φ := (Scheme.pointSmallEtale y).ulift.{u + 1}
  let v' : Φ.fiber.obj V := ⟨v⟩
  let J' := Y.smallEtaleTopology.over V
  have := Stacks.ModuleSheaf.hasSheafCompose_forget₂.{u + 1} Λ J'
  have := Stacks.ModuleSheaf.preservesSheafification_forget₂.{u + 1} Λ J'
  exact ⟨((Φ.sheafFiberOverIso v' AddCommGrpCat.{u + 1}).app _).symm ≪≫
    (Φ.over v').sheafFiber.mapIso
      ((sheafCompose J' (forget₂ (ModuleCat.{u + 1} Λ) AddCommGrpCat.{u + 1})).mapIso c.symm ≪≫
        (constantCommuteCompose J' (forget₂ (ModuleCat.{u + 1} Λ) AddCommGrpCat.{u + 1})).app E) ≪≫
    (Sites.constantSheafFiberNatIso (Φ.over v')).app _⟩

/-- Near each point, the stalks of a locally constant sheaf are isomorphic to one group `E`. -/
theorem exists_opens_stalk_iso (F : EtaleModules.{u, 0} Λ Y)
    (hF : Stacks.ConstantSheaf.IsFiniteTypeLocallyConstantModuleSheaf.{u, u + 1, 0}
      Y.smallEtaleTopology Λ F) (z : Y) :
    ∃ (O : Y.Opens) (E : AddCommGrpCat.{u + 1}), z ∈ O ∧
      ∀ {Ω : Type u} [Field Ω] [IsSepClosed Ω] (y : Spec (.of Ω) ⟶ Y), y default ∈ O →
        Nonempty (stalkAt y ((etaleModuleForget Λ Y).obj F) ≅ E) := by
  let yb := Y.algClosedPoint z
  obtain ⟨I, V, g, hcov, hV⟩ := hF (Scheme.Etale.mk (𝟙 Y))
  let Φ := Scheme.pointSmallEtale yb.hom
  let x0 : Φ.fiber.obj (Scheme.Etale.mk (𝟙 Y)) := Over.homMk yb.hom (by simp)
  obtain ⟨W, k, hk, w, -⟩ := Φ.jointly_surjective _ hcov x0
  obtain ⟨_, k', _, ⟨i⟩, rfl⟩ := hk
  let v := Φ.fiber.map k' w
  obtain ⟨E, -, ⟨c⟩⟩ := hV i
  have : UniversallyOpen (V i).hom := UniversallyOpen.of_flat (V i).hom
  refine ⟨⟨Set.range (V i).hom.base, (V i).hom.isOpenMap.isOpen_range⟩,
    (forget₂ (ModuleCat.{u + 1} Λ) AddCommGrpCat.{u + 1}).obj E, ?_, fun y hy ↦ ?_⟩
  · let l0 : Spec (.of yb.residueField) ⟶ (V i).left := v.left
    have hv : l0 ≫ (V i).hom = yb.hom := Over.w v
    refine ⟨l0 (default : Spec (.of yb.residueField)), ?_⟩
    show (l0 ≫ (V i).hom) (default : Spec (.of yb.residueField)) = z
    rw [hv]
    exact Scheme.algClosedPointHom_apply _ z _
  · obtain ⟨x, hx⟩ := hy
    obtain ⟨l, hl, -⟩ := Scheme.exists_fac_of_etale_of_isSepClosed (V i).hom y x hx
    let v' : (Scheme.pointSmallEtale y).fiber.obj (V i) := Over.homMk l hl
    exact nonempty_stalk_iso_of_constant Λ F (V i) E c y v'

/-- On a connected scheme, all stalks of a locally constant sheaf are isomorphic. -/
theorem nonempty_stalk_iso [PreconnectedSpace Y] (F : EtaleModules.{u, 0} Λ Y)
    (hF : Stacks.ConstantSheaf.IsFiniteTypeLocallyConstantModuleSheaf.{u, u + 1, 0}
      Y.smallEtaleTopology Λ F)
    {Ω Ω' : Type u} [Field Ω] [IsSepClosed Ω] [Field Ω'] [IsSepClosed Ω'] (y : Spec (.of Ω) ⟶ Y)
    (y' : Spec (.of Ω') ⟶ Y) :
    Nonempty (stalkAt y ((etaleModuleForget Λ Y).obj F) ≅
      stalkAt y' ((etaleModuleForget Λ Y).obj F)) := by
  choose O E hO hE using exists_opens_stalk_iso Λ F hF
  let S₀ := stalkAt y' ((etaleModuleForget Λ Y).obj F)
  have key : ∀ z : Y, Nonempty (E z ≅ S₀) := by
    have hcl : IsClopen {z : Y | Nonempty (E z ≅ S₀)} := by
      have aux : ∀ z, ∀ z' ∈ O z, Nonempty (E z ≅ E z') := fun z z' hz' ↦ by
        have h₁ : (Y.algClosedPoint z').hom default = z' := Y.algClosedPointHom_apply z' _
        have h₂ : (Y.algClosedPoint z').hom default ∈ O z := by rw [h₁]; exact hz'
        have h₃ : (Y.algClosedPoint z').hom default ∈ O z' := by rw [h₁]; exact hO z'
        obtain ⟨e₁⟩ := hE z (Y.algClosedPoint z').hom h₂
        obtain ⟨e₂⟩ := hE z' (Y.algClosedPoint z').hom h₃
        exact ⟨e₁.symm ≪≫ e₂⟩
      refine ⟨⟨?_⟩, ?_⟩
      · rw [isOpen_iff_mem_nhds]
        intro z hz
        refine Filter.mem_of_superset ((O z).isOpen.mem_nhds (hO z)) fun z' hz' ⟨e⟩ ↦ hz ?_
        obtain ⟨e'⟩ := aux z z' hz'
        exact ⟨e' ≪≫ e⟩
      · rw [isOpen_iff_mem_nhds]
        intro z ⟨e⟩
        refine Filter.mem_of_superset ((O z).isOpen.mem_nhds (hO z)) fun z' hz' ↦ ?_
        obtain ⟨e'⟩ := aux z z' hz'
        exact ⟨e'.symm ≪≫ e⟩
    have hne : {z : Y | Nonempty (E z ≅ S₀)}.Nonempty := by
      refine ⟨y' default, ?_⟩
      obtain ⟨e⟩ := hE (y' default) y' (hO _)
      exact ⟨e.symm⟩
    intro z
    have := hcl.eq_univ hne ▸ Set.mem_univ z
    exact this
  obtain ⟨e⟩ := hE (y default) y (hO _)
  obtain ⟨e'⟩ := key (y default)
  exact ⟨e ≪≫ e'⟩

end Stalks

/-- XVI.2.5 for smooth `f`: let `f : X → S` be proper and smooth with `S` connected, and let `F` be
a locally constant sheaf of `Λ`-modules of finite type on `X`, with torsion prime to the residue
characteristics. Then the groups `H^q(X_ȳ, F)`, for all geometric points `ȳ` of `S`, are isomorphic.

SGA: `f` proper and locally `n`-acyclic, `q ≤ n`, and an abelian sheaf `F`; also sheaves of sets
and groups. `Λ` is commutative and noetherian. The hypothesis `htorsion` says again that `F` is torsion. -/
theorem nonempty_cohomology_fibre_addEquiv {X S : Scheme.{u}} [PreconnectedSpace S] (f : X ⟶ S)
    [Smooth f] [IsProper f] (Λ : Type) [CommRing Λ] [IsNoetherianRing Λ]
    (F : EtaleModules.{u, 0} Λ X)
    (hF : Stacks.ConstantSheaf.IsFiniteTypeLocallyConstantModuleSheaf.{u, u + 1, 0}
      X.smallEtaleTopology Λ F)
    (htors : ∀ x : GeometricPoint X, ∃ n : ℕ, 0 < n ∧
      (ringChar x.residueField = 0 ∨ n.Coprime (ringChar x.residueField)) ∧
      ∀ a : (smallEtaleStalkAb x.hom).obj ((etaleModuleForget Λ X).obj F), n • a = 0)
    (htorsion : Stacks.Torsion.torsionSheafProperty X.smallEtaleTopology
      ((etaleModuleForget Λ X).obj F))
    {Ω Ω' : Type u} [Field Ω] [IsSepClosed Ω] [Field Ω'] [IsSepClosed Ω'] (y : Spec (.of Ω) ⟶ S)
    (y' : Spec (.of Ω') ⟶ S) (q : ℕ) :
    Nonempty (Sheaf.H.{u + 1} ((Scheme.etalePullbackAb (pullback.fst f y)).obj
        ((etaleModuleForget Λ X).obj F)) q ≃+
      Sheaf.H.{u + 1} ((Scheme.etalePullbackAb (pullback.fst f y')).obj
        ((etaleModuleForget Λ X).obj F)) q) := by
  have hq := isFiniteTypeLocallyConstant_rightDerived_of_smooth_of_isProper f Λ F hF htors q
  obtain ⟨e⟩ := nonempty_stalk_iso Λ _ hq y y'
  let i := (rightDerivedEtaleModuleDirectImageForgetIso f q (Λ := Λ)).app F
  let a := ExposeXII.etaleStalkHigherDirectImageIsoOfIsProper f y _ htorsion q
  let a' := ExposeXII.etaleStalkHigherDirectImageIsoOfIsProper f y' _ htorsion q
  let b := (((Scheme.pointSmallEtale y).ulift.{u + 1}).sheafFiber
    (A := AddCommGrpCat.{u + 1})).mapIso i
  let b' := (((Scheme.pointSmallEtale y').ulift.{u + 1}).sheafFiber
    (A := AddCommGrpCat.{u + 1})).mapIso i
  exact ⟨(a.symm ≪≫ b.symm ≪≫ e ≪≫ b' ≪≫ a').addCommGroupIsoToAddEquiv⟩

end SGA.SGA4.ExposeXVI
