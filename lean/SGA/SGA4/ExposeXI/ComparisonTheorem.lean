/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA4.ExposeXI.Comparison
import SGA.SGA4.ExposeXI.ConstantSections

/-!
# SGA 4, Exposé XI, 4.4: étale and classical cohomology of smooth schemes over `ℂ`

Let `Y` be smooth over `ℂ` and `M` a finite abelian group.

* `isEffaceable_constant`: `R^q ε_* M = 0` for `q > 0` (XI 4.4 (ii) for constant sheaves), in the form that classes on
  étale schemes vanish étale locally.
* `isIso_constantToDirectImage`: `M → ε_* M` is an isomorphism (XI 4.4, degree `0`).
* `constantComparison_bijective`: `H^q(Y_ét, M) → H^q(Y(ℂ), M)` is bijective for all `q` (XI 4.4 (iii) for constant
  sheaves).
-/

open CategoryTheory CategoryTheory.Limits Topology TopologicalSpace Abelian Opposite
open AlgebraicGeometry AlgebraicGeometry.Scheme AlgebraicGeometry.Scheme.ComplexPoints
open TopCat.SheafCohomology TopCat.SheafH

namespace SGA.SGA4.ExposeXI

variable {Y : Scheme.{0}} (y : Y ⟶ Spec (.of ℂ)) [LocallyOfFiniteType y]

/-- XI 4.4 (ii) for constant `F`: `R^q ε_* M = 0` for `q > 0`, `Y` smooth over `ℂ`, `M` finite. The statement is that every
class of degree `q` on an étale scheme vanishes on an étale neighbourhood of every complex point. SGA has a
locally constant `F` with finite fibres. -/
theorem isEffaceable_constant [Smooth y] (M : AddCommGrpCat.{1}) [Finite M] :
    IsEffaceable y ((cst.{1} (analyticSpace y)).obj M) :=
  fun q hq U ξ u => exists_kill_ext y U M q hq ξ u

/-- The unique section of `Y → Y`. -/
noncomputable def topSec : Secs y (etaleTop Y) ⊤ :=
  (default : (sectionsPresheaf y (etaleTop Y)).obj (op (⊤ : TopologicalSpace.Opens (analyticSpace y))))

/-- The generator of the constant sheaf `ℤ` (as a free group on one element). -/
noncomputable def genSec : ((constantSheaf (Opens.grothendieckTopology (analyticSpace y)) AddCommGrpCat.{1}).obj
    (AddCommGrpCat.free.obj PUnit.{2})).obj.obj (op (⊤ : TopologicalSpace.Opens (analyticSpace y))) :=
  (constantSheafAdj (Opens.grothendieckTopology (analyticSpace y)) AddCommGrpCat.{1} isTerminalTop).unit.app
    (AddCommGrpCat.free.obj PUnit.{2}) (FreeAbelianGroup.of PUnit.unit)

theorem globalSectionsIso_apply' (G : AnSheaf y) (φ : (freeSectionsFunctor y).obj (etaleTop Y) ⟶ G) :
    (globalSectionsIso y).hom.app G φ =
      φ.hom.app (op ⊤) ((freeSectionsEtaleTopIso y).inv.hom.app (op ⊤) (genSec y)) := by
  have h1 : (globalSectionsIso y).hom.app G φ =
      ((constantSheafAdj (Opens.grothendieckTopology (analyticSpace y)) AddCommGrpCat.{1} isTerminalTop).homEquiv
        (AddCommGrpCat.free.obj PUnit.{2}) G ((freeSectionsEtaleTopIso y).inv ≫ φ)) (FreeAbelianGroup.of PUnit.unit) :=
    rfl
  rw [h1, Adjunction.homEquiv_unit]
  rfl

/-- The presheaf map `ℤ[Φ (Y → Y)] → ℤ[*]`. -/
noncomputable def topPre : sectionsPresheaf y (etaleTop Y) ⋙ AddCommGrpCat.free.{1} ⟶
    (Functor.const _).obj (AddCommGrpCat.free.obj PUnit.{2}) :=
  (Functor.isoWhiskerRight (sectionsPresheafEtaleTopIso y) AddCommGrpCat.free ≪≫ Functor.constComp _ _ _).hom

omit [LocallyOfFiniteType y] in
theorem br_eq_toSheafify (U : Y.Etale) {W : TopologicalSpace.Opens (analyticSpace y)} (s : Secs y U W) :
    br s = (toSheafify (Opens.grothendieckTopology (analyticSpace y))
      (sectionsPresheaf y U ⋙ AddCommGrpCat.free.{1})).app (op W)
        (FreeAbelianGroup.of s : AddCommGrpCat.free.{1}.obj ((sectionsPresheaf y U).obj (op W))) := by
  have h : (brHom (secSheaf y U)).hom = _ :=
    Sheaf.adjunction_unit_app_hom (J := Opens.grothendieckTopology (analyticSpace y))
      AddCommGrpCat.adj.{1} (secSheaf y U)
  have h1 : (brHom (secSheaf y U)).hom.app (op W) = _ := NatTrans.congr_app h (op W)
  have h2 := ConcreteCategory.congr_hom h1 s
  exact h2

omit [LocallyOfFiniteType y] in
theorem hom_br_topSec : (freeSectionsEtaleTopIso y).hom.hom.app (op ⊤) (br (topSec y)) = genSec y := by
  rw [br_eq_toSheafify]
  have h1 := toSheafify_naturality (Opens.grothendieckTopology (analyticSpace y)) (topPre y)
  have h1' := NatTrans.congr_app h1 (op (⊤ : TopologicalSpace.Opens (analyticSpace y)))
  have h2 := ConcreteCategory.congr_hom h1'
    (FreeAbelianGroup.of (topSec y) : AddCommGrpCat.free.{1}.obj
      ((sectionsPresheaf y (etaleTop Y)).obj (op (⊤ : TopologicalSpace.Opens (analyticSpace y)))))
  exact h2.symm

omit [LocallyOfFiniteType y] in
theorem inv_genSec : (freeSectionsEtaleTopIso y).inv.hom.app (op ⊤) (genSec y) = br (topSec y) := by
  rw [← hom_br_topSec]
  have h := (freeSectionsEtaleTopIso y).hom_inv_id
  exact ConcreteCategory.congr_hom (congrArg (fun ψ => ψ.hom.app (op ⊤)) h) (br (topSec y))

theorem globalSectionsIso_apply (G : AnSheaf y) (φ : (freeSectionsFunctor y).obj (etaleTop Y) ⟶ G) :
    (globalSectionsIso y).hom.app G φ = φ.hom.app (op ⊤) (br (topSec y)) := by
  rw [globalSectionsIso_apply']
  exact congrArg (φ.hom.app (op ⊤)) (inv_genSec y)

/-! ### The direct image of a constant sheaf -/

/-- The étale constant sheaf. -/
noncomputable abbrev etCst (Y : Scheme.{0}) (M : AddCommGrpCat.{1}) : EtSheaf Y :=
  (constantSheaf Y.smallEtaleTopology AddCommGrpCat.{1}).obj M

/-- The map `M → ε_* M`, adjoint to `ε^* M ≅ M`. -/
noncomputable def constantToDirectImage (M : AddCommGrpCat.{1}) :
    etCst Y M ⟶ (analyticDirectImage y).obj ((cst.{1} (analyticSpace y)).obj M) :=
  (analyticAdjunction y).homEquiv _ _ ((constantSheafIso y).hom.app M)

/-- The global section of the étale constant sheaf given by an element. -/
noncomputable def etSec (M : AddCommGrpCat.{1}) (m : M) : (etCst Y M).obj.obj (op (etaleTop Y)) :=
  (constantSheafAdj Y.smallEtaleTopology AddCommGrpCat.{1} (isTerminal_etaleTop Y).some).unit.app M m

/-- The map `M → ε_* M` sends a constant global section to the constant map. -/
theorem constantToDirectImage_top (M : AddCommGrpCat.{1}) (m : M) :
    (constantToDirectImage y M).hom.app (op (etaleTop Y)) (etSec M m) = constMap y (etaleTop Y) M m := by
  let adj₁ := (constantSheafAdj Y.smallEtaleTopology AddCommGrpCat.{1} (isTerminal_etaleTop Y).some).comp
    (analyticAdjunction y)
  let adj₂ := (constantSheafAdj (Opens.grothendieckTopology (analyticSpace y)) AddCommGrpCat.{1}
    isTerminalTop).ofNatIsoRight (globalSectionsIso y).symm
  have h1 := Adjunction.unit_leftAdjointUniq_hom_app adj₁ adj₂ M
  have h2 := ConcreteCategory.congr_hom h1 m
  have h3 : (constantToDirectImage y M).hom.app (op (etaleTop Y)) (etSec M m) =
      (globalSectionsIso y).inv.app ((cst.{1} (analyticSpace y)).obj M)
        (Weil.ConstantSheafSections.constSection (X := analyticSpace y) M ⊤ m) := by
    refine Eq.trans ?_ (h2.trans ?_)
    · rw [constantToDirectImage, Adjunction.homEquiv_unit, Adjunction.comp_unit_app]
      rfl
    · have h4 : adj₂.unit.app M = (constantSheafAdj (Opens.grothendieckTopology (analyticSpace y))
          AddCommGrpCat.{1} isTerminalTop).unit.app M ≫
            (globalSectionsIso y).inv.app ((cst.{1} (analyticSpace y)).obj M) := by
        rw [← Adjunction.homEquiv_id]
        have h6 : adj₂.homEquiv M _ (𝟙 _) = (constantSheafAdj (Opens.grothendieckTopology (analyticSpace y))
            AddCommGrpCat.{1} isTerminalTop).homEquiv M _ (𝟙 _) ≫
              (globalSectionsIso y).inv.app ((cst.{1} (analyticSpace y)).obj M) := by
          simp [adj₂, Adjunction.homEquiv_unit]
        rw [h6, Adjunction.homEquiv_id]
      rw [h4]
      rfl
  -- compare after `globalSectionsIso`
  have h5 : (globalSectionsIso y).hom.app ((cst.{1} (analyticSpace y)).obj M)
      ((constantToDirectImage y M).hom.app (op (etaleTop Y)) (etSec M m)) =
      (globalSectionsIso y).hom.app ((cst.{1} (analyticSpace y)).obj M) (constMap y (etaleTop Y) M m) := by
    rw [h3]
    refine (ConcreteCategory.congr_hom
      ((globalSectionsIso y).inv_hom_id_app ((cst.{1} (analyticSpace y)).obj M)) _).trans ?_
    refine Eq.trans ?_ (globalSectionsIso_apply y _ (constMap y (etaleTop Y) M m)).symm
    exact (constMap_br y (etaleTop Y) M m (topSec y)).symm
  exact (ConcreteCategory.bijective_of_isIso
    ((globalSectionsIso y).hom.app ((cst.{1} (analyticSpace y)).obj M))).1 h5

/-- The section of the étale constant sheaf over `U` given by an element. -/
noncomputable def etSecOn (U : Y.Etale) (M : AddCommGrpCat.{1}) (m : M) : (etCst Y M).obj.obj (op U) :=
  (etCst Y M).obj.map ((isTerminal_etaleTop Y).some.from U).op (etSec M m)

theorem constantToDirectImage_etSecOn (U : Y.Etale) (M : AddCommGrpCat.{1}) (m : M) :
    (constantToDirectImage y M).hom.app (op U) (etSecOn U M m) = constMap y U M m := by
  have h1 := ConcreteCategory.congr_hom ((constantToDirectImage y M).hom.naturality
    ((isTerminal_etaleTop Y).some.from U).op) (etSec M m)
  refine h1.trans ?_
  have h2 := congrArg (((analyticDirectImage y).obj ((cst.{1} (analyticSpace y)).obj M)).obj.map
    ((isTerminal_etaleTop Y).some.from U).op) (constantToDirectImage_top y M m)
  refine h2.trans ?_
  exact freeMap_constMap y ((isTerminal_etaleTop Y).some.from U) M m

/-- `M → ε_* M` is an epimorphism, for `Y` smooth: sections of `M` over `U(ℂ)` are constant étale locally. -/
theorem epi_constantToDirectImage [Smooth y] (M : AddCommGrpCat.{1}) : Epi (constantToDirectImage y M) := by
  refine (Sheaf.isLocallySurjective_iff_epi' AddCommGrpCat.{1} (constantToDirectImage y M)).1 ?_
  refine ⟨fun {U} t => ?_⟩
  refine mem_smallEtaleTopology_of_points y _ fun u => ?_
  let φ : freeAb.{1} (secSheaf y U) ⟶ (cst.{1} (analyticSpace y)).obj M := t
  obtain ⟨m, V, f, v, hv, hf⟩ := exists_constMap y U M φ u
  exact ⟨V, f, v, ⟨etSecOn V M m, (constantToDirectImage_etSecOn y V M m).trans hf.symm⟩, hv⟩

/-- Sections of the étale constant sheaf are given by elements of `M`, étale locally. -/
theorem exists_etSecOn (U : Y.Etale) (M : AddCommGrpCat.{1}) (t : (etCst Y M).obj.obj (op U)) :
    ∃ T ∈ Y.smallEtaleTopology U, ∀ (V : Y.Etale) (f : V ⟶ U), T f →
      ∃ m : M, (etCst Y M).obj.map f.op t = etSecOn V M m := by
  have h : Presheaf.IsLocallySurjective Y.smallEtaleTopology (toSheafify Y.smallEtaleTopology
      ((Functor.const (Y.Etale)ᵒᵖ).obj M)) :=
    (Y.smallEtaleTopology.W_toSheafify ((Functor.const (Y.Etale)ᵒᵖ).obj M)).isLocallySurjective
  refine ⟨_, h.imageSieve_mem t, fun V f hf => ?_⟩
  obtain ⟨m, hm⟩ := hf
  refine ⟨m, hm.symm.trans ?_⟩
  -- constant sections over `V` come from constant global sections
  have h1 := ConcreteCategory.congr_hom ((toSheafify Y.smallEtaleTopology
    ((Functor.const (Y.Etale)ᵒᵖ).obj M)).naturality ((isTerminal_etaleTop Y).some.from V).op) m
  exact h1

/-- `M → ε_* M` is a monomorphism. -/
theorem mono_constantToDirectImage (M : AddCommGrpCat.{1}) : Mono (constantToDirectImage y M) := by
  refine Sheaf.mono_of_injective (constantToDirectImage y M) fun U => ?_
  obtain ⟨U⟩ := U
  refine (injective_iff_map_eq_zero ((constantToDirectImage y M).hom.app (op U)).hom).2 fun t ht => ?_
  obtain ⟨T, hT, hT'⟩ := exists_etSecOn U M t
  -- it is enough to show that `t` vanishes on the members of the sieve `T`
  have hsep := ((isSheaf_iff_isSheaf_of_type _ _).1
    ((Presheaf.isSheaf_iff_isSheaf_forget Y.smallEtaleTopology (etCst Y M).obj
      (s := CategoryTheory.forget AddCommGrpCat.{1})).1 (etCst Y M).property)).isSeparated
  refine (hsep T hT).ext fun V f hf => ?_
  change (etCst Y M).obj.map f.op t = (etCst Y M).obj.map f.op 0
  rw [map_zero]
  obtain ⟨m, hm⟩ := hT' V f hf
  rw [hm]
  -- the corresponding constant map vanishes
  have h1 : constMap y V M m = 0 := by
    rw [← constantToDirectImage_etSecOn, ← hm]
    have h2 := ConcreteCategory.congr_hom ((constantToDirectImage y M).hom.naturality f.op) t
    refine h2.trans ?_
    exact (congrArg (((analyticDirectImage y).obj ((cst.{1} (analyticSpace y)).obj M)).obj.map f.op) ht).trans
      (map_zero _)
  -- so `m = 0` if `V` has a complex point, and otherwise `V` is empty
  by_cases hne : Nonempty (ComplexPoints (V.hom ≫ y))
  · obtain ⟨v⟩ := hne
    obtain ⟨W, hW, s, -⟩ := exists_secs y V ⟨v⟩
    have h3 := constMap_br y V M m s
    rw [h1] at h3
    have h4 : m = 0 := by
      refine Weil.ConstantSheafSections.eq_of_germ_constSection_eq M hW hW (congrArg _ (h3.symm.trans ?_))
      exact (map_zero ((Weil.ConstantSheafSections.toConst (X := analyticSpace y) M).app (op W)).hom).symm
    rw [h4]
    have h5 : etSec M (0 : M) = 0 := map_zero ((constantSheafAdj Y.smallEtaleTopology AddCommGrpCat.{1}
      (isTerminal_etaleTop Y).some).unit.app M).hom
    rw [etSecOn, h5, map_zero]
  · -- the empty sieve covers `V`
    have hbot : (⊥ : Sieve V) ∈ Y.smallEtaleTopology V :=
      mem_smallEtaleTopology_of_points y _ fun v => (hne ⟨v⟩).elim
    exact (hsep ⊥ hbot).ext fun _ _ h => h.elim

/-- XI 4.4 in degree `0`: `M → ε_* M` is an isomorphism, for `Y` smooth over `ℂ`. Here `M` is any abelian group. -/
theorem isIso_constantToDirectImage [Smooth y] (M : AddCommGrpCat.{1}) : IsIso (constantToDirectImage y M) := by
  have := mono_constantToDirectImage y M
  have := epi_constantToDirectImage y M
  exact isIso_of_mono_of_epi _

/-! ### The comparison theorem -/

/-- XI 4.4 (iii) for constant `F`: `H^q(Y_ét, M) → H^q(Y(ℂ), ε^* M)` is bijective for all `q`, for `Y` smooth over `ℂ`
and `M` finite. -/
theorem comparisonMap_bijective [Smooth y] (M : AddCommGrpCat.{1}) [Finite M] (n : ℕ) :
    Function.Bijective (comparisonMap y (etCst Y M) n) := by
  have hiso := isIso_constantToDirectImage y M
  let A : EtSheaf Y := (constantSheaf Y.smallEtaleTopology AddCommGrpCat.{1}).obj
    (AddCommGrpCat.of (ULift.{1} ℤ))
  let G : AnSheaf y := (cst.{1} (analyticSpace y)).obj M
  let κ := (constantSheafIso y).app M
  let τ := (constantSheafIso y).app (AddCommGrpCat.of (ULift.{1} ℤ))
  have h1 : Function.Bijective fun x : Ext.{1} A (etCst Y M) n =>
      edgeMap y A G n (x.comp (Ext.mk₀ (constantToDirectImage y M)) (add_zero n)) :=
    (edgeMap_bijective y A n G (isEffaceable_constant y M)).comp
      (CategoryTheory.Functor.bijective_extComp_mk₀_hom (asIso (constantToDirectImage y M)) n)
  have h2 : ∀ x : Ext.{1} A (etCst Y M) n,
      edgeMap y A G n (x.comp (Ext.mk₀ (constantToDirectImage y M)) (add_zero n)) =
        (x.mapExactFunctor (analyticInverseImage y)).comp (Ext.mk₀ κ.hom) (add_zero n) := by
    intro x
    rw [edgeMap_apply, Ext.mapExactFunctor_comp, Ext.mapExactFunctor_mk₀, Ext.comp_assoc_of_third_deg_zero,
      Ext.mk₀_comp_mk₀]
    congr 2
    have h3 := (analyticAdjunction y).homEquiv_counit (g := constantToDirectImage y M)
    rw [constantToDirectImage, Equiv.symm_apply_apply] at h3
    exact h3.symm
  have h4 : Function.Bijective fun x : Ext.{1} A (etCst Y M) n =>
      (x.mapExactFunctor (analyticInverseImage y) :
        Ext.{1} ((analyticInverseImage y).obj A) ((analyticInverseImage y).obj (etCst Y M)) n) := by
    refine (Function.Bijective.of_comp_iff' (CategoryTheory.Functor.bijective_extComp_mk₀_hom κ n) _).1 ?_
    have h5 : (fun x : Ext.{1} A (etCst Y M) n =>
        edgeMap y A G n (x.comp (Ext.mk₀ (constantToDirectImage y M)) (add_zero n))) = _ := funext h2
    rw [h5] at h1
    exact h1
  exact (CategoryTheory.Functor.bijective_mk₀_hom_extComp τ.symm n).comp h4

/-- XI 4.4 (iii) for constant `F`: for `Y` smooth over `ℂ` and `M` a finite abelian group, the canonical map
`H^q(Y_ét, M) → H^q(Y(ℂ), M)` is bijective for all `q`. The map is the Weil library's `constantComparison`: apply the
exact functor `ε^*` to `Ext`. Differences from SGA: `F` is constant (SGA: locally constant with finite fibres); `X` is in
universe `0`; `X(ℂ)` is the topological space of complex points, not the site `X_cl` of local isomorphisms. -/
theorem constantComparison_bijective [Smooth y] (M : AddCommGrpCat.{0}) [Finite M] (q : ℕ) :
    Function.Bijective (constantComparison y M q) := by
  have : Finite (AddCommGrpCat.uliftFunctor.{1, 0}.obj M) := inferInstanceAs (Finite (ULift.{1} M))
  exact (constantComparison_bijective_iff y M q).2 (comparisonMap_bijective y _ q)

/-- Artin's comparison theorem for `Y` smooth over `ℂ` (not necessarily proper), in the form of the Weil library:
isomorphisms `H^q(Y_ét, M) ≅ H^q(Y(ℂ), M)` for finite `M`, natural in `M`. -/
theorem artinComparisonAt [Smooth y] : ArtinComparisonAt y :=
  artinComparisonAt_of_bijective y fun M _ q => (constantComparison_bijective_iff y M q).1
    (constantComparison_bijective y M q)

end SGA.SGA4.ExposeXI
