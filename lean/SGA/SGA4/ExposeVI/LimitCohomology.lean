/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import StacksFrontier.CategoryTheory.Sites.Cohomology.Cech.FilteredColimitOfPresheaves
import StacksFrontier.CategoryTheory.Sites.Cohomology.Cech.VanishingAlongAFunctorEssentiallySmall
import SGA.SGA4.ExposeVI.LimitAbelianSections

/-!
# SGA 4 VI 8.7: the cohomology of the limit of a fibred site

Let `p : C ⥤ I` be a fibred site over a cofiltered category, with limit site `Q : C ⥤ L`. The fibres have fibre products, the
functors `f^*` keep them, and every covering sieve of a fibre contains a finite covering family. Sheaves are abelian sheaves.

* 8.7.2: if `J` is an injective sheaf on the total site, then `Q^* J` is acyclic for all objects of the limit site
  (`isCAcyclic_inverseImage`).
* 8.7.7: for a sheaf `G` on the total site, the group `H^q(Q(X), Q^* G)` is the colimit of the groups `H^q(X', G)`, over the
  cartesian arrows `X' ⟶ X` (`exists_limitExt`, `exists_restrict_limitExt_eq_zero`). The group `H^q(X', G)` is the cohomology of
  the restriction of `G` to the fibre of `X'` (`bijective_restrictExt`).
-/

universe w w₁ w₂ w₃ w₄ v₁ u₁

open CategoryTheory CategoryTheory.Abelian Limits Functor Opposite SGA.SGA1.ExposeVI

namespace SGA.SGA4.ExposeVI

open ExposeV

/-! ### Čech complexes of a presheaf that is a colimit, locally -/

section Cech

open Stacks.CechSite

variable {D : Type w} [SmallCategory D] {U : D} (E : PreZeroHypercover.{w} U)
  [∀ (n : ℕ) (i : Fin (n + 1) → E.I₀), HasProduct (fun j => Over.mk (E.f (i j)))]
  {K : Type*} {P : Dᵒᵖ ⥤ AddCommGrpCat.{w}} {Pk : K → Dᵒᵖ ⥤ AddCommGrpCat.{w}} (φ : ∀ k, Pk k ⟶ P)

/-- Suppose that finitely many sections of `P` come from one presheaf `P_k`, and that finitely many sections of `P_k` which become
`0` in `P` become `0` in one presheaf `P_l`. Then the Čech complex of `P` is exact where those of all `P_k` are. -/
theorem exactAt_cechComplex_of_finite_families [Finite E.I₀]
    (hsurj : ∀ (ι : Type w) (_ : Finite ι) (V : ι → D) (x : ∀ t, P.obj (op (V t))),
      ∃ (k : K) (y : ∀ t, (Pk k).obj (op (V t))), ∀ t, (φ k).app (op (V t)) (y t) = x t)
    (hinj : ∀ (ι : Type w) (_ : Finite ι) (V : ι → D) (k : K) (y : ∀ t, (Pk k).obj (op (V t))),
      (∀ t, (φ k).app (op (V t)) (y t) = 0) →
        ∃ (l : K) (ψ : Pk k ⟶ Pk l), ψ ≫ φ l = φ k ∧ ∀ t, ψ.app (op (V t)) (y t) = 0)
    (q : ℕ) (hexact : ∀ k, (cechComplex E (Pk k)).ExactAt q) : (cechComplex E P).ExactAt q := by
  refine HomologicalComplex.exactAt_of_forall_exists _ q (fun k => cechComplex E (Pk k))
    (fun k => (Stacks.CechSite.cechComplexFunctor E).map (φ k)) hexact ?_ ?_
  · intro x
    obtain ⟨k, y, hy⟩ := hsurj (Fin (q + 1) → E.I₀) inferInstance
      (fun i => ((∏ᶜ (fun j => Over.mk (E.f (i j))) : Over U).left))
      (fun i => (productAddEquiv (cochainFactor E P q)) x i)
    refine ⟨k, (productAddEquiv (cochainFactor E (Pk k) q)).symm y,
      (productAddEquiv (cochainFactor E P q)).injective (funext fun i => ?_)⟩
    refine (cechComplexFunctor_map_f_π_apply E (φ k) q i _).trans (Eq.trans ?_ (hy i))
    exact congrArg ((φ k).app _) (congrFun ((productAddEquiv (cochainFactor E (Pk k) q)).apply_symm_apply y) i)
  · intro k y hy
    have hcomp : ∀ i, (φ k).app _ (Pi.π (cochainFactor E (Pk k) ((ComplexShape.up ℕ).next q)) i y) = 0 := fun i => by
      have h := congrArg (ConcreteCategory.hom (Pi.π (cochainFactor E P ((ComplexShape.up ℕ).next q)) i)) hy
      exact (cechComplexFunctor_map_f_π_apply E (φ k) _ i y).symm.trans (h.trans (map_zero _))
    obtain ⟨l, ψ, hψ, hl⟩ := hinj (Fin ((ComplexShape.up ℕ).next q + 1) → E.I₀) inferInstance
      (fun i => ((∏ᶜ (fun j => Over.mk (E.f (i j))) : Over U).left)) k _ hcomp
    refine ⟨l, (Stacks.CechSite.cechComplexFunctor E).map ψ, by rw [← Functor.map_comp, hψ], ?_⟩
    refine (productAddEquiv (cochainFactor E (Pk l) _)).injective
      (Eq.trans ?_ (map_zero (productAddEquiv (cochainFactor E (Pk l) _))).symm)
    funext i
    exact (cechComplexFunctor_map_f_π_apply E ψ _ i y).trans (hl i)

end Cech

/-- A finite covering family of a sieve, as a family with index set in a given universe. -/
theorem exists_finite_preZeroHypercover {D : Type w} [SmallCategory D] {J : GrothendieckTopology D} (hJ : HasFiniteCoverings J)
    {U : D} (R : Sieve U) (hR : R ∈ J U) :
    ∃ E : PreZeroHypercover.{w} U, Finite E.I₀ ∧ E.sieve₀ ∈ J U ∧ E.sieve₀ ≤ R := by
  obtain ⟨ι, hι, Y, g, hle, hmem⟩ := hJ R hR
  let E : PreZeroHypercover.{w} U := { I₀ := ULift.{w} ι, X := fun k => Y k.down, f := fun k => g k.down }
  have hE : E.sieve₀ = Sieve.ofArrows Y g := by
    refine Sieve.ext fun Z f => ?_
    refine (Sieve.mem_ofArrows_iff (fun k : ULift.{w} ι => Y k.down) (fun k => g k.down) f).trans
      (Iff.trans ?_ (Sieve.mem_ofArrows_iff Y g f).symm)
    exact ⟨fun ⟨k, a, h⟩ => ⟨k.down, a, h⟩, fun ⟨k, a, h⟩ => ⟨⟨k⟩, a, h⟩⟩
  exact ⟨E, (inferInstance : Finite (ULift.{w} ι)), hE ▸ hmem, hE ▸ hle⟩

/-- If the Čech cohomology of a sheaf vanishes for finite covering families, then the sheaf is acyclic for all objects. (Stacks 03F9.) -/
theorem isCAcyclic_of_finite_coverings {D : Type w} [SmallCategory D] [HasPullbacks D] {J : GrothendieckTopology D}
    (hJ : HasFiniteCoverings J) [HasExt.{w₂} (Sheaf J AddCommGrpCat.{w})] (F : Sheaf J AddCommGrpCat.{w})
    (hF : ∀ {U : D} (E : PreZeroHypercover.{w} U) [Finite E.I₀]
      [∀ (n : ℕ) (i : Fin (n + 1) → E.I₀), HasProduct (fun j => Over.mk (E.f (i j)))], E.sieve₀ ∈ J U →
        ∀ q : ℕ, 0 < q → (Stacks.CechSite.cechComplex E F.obj).ExactAt q) : IsCAcyclic.{w, w₂} J F := by
  intro X q hq
  have hfin : ∀ {U : D} (E : PreZeroHypercover.{w} U) (n : ℕ) (i : Fin (n + 1) → E.I₀),
      HasProduct (fun a => Over.mk (E.f (i a))) := fun {U} E n i => by
    have : HasBinaryProducts (Over U) := Over.ConstructProducts.over_binaryProduct_of_pullback
    have : HasFiniteProducts (Over U) := hasFiniteProducts_of_has_binary_and_terminal
    infer_instance
  have h := Stacks.CechSite.subsingleton_ext_of_cechCohomology_isZero.{w₂, w} J Set.univ
    (fun U => {E | Finite E.1.I₀}) (fun E _ n i => hfin E.1 n i)
    (fun _ _ => ⟨Set.mem_univ _, fun _ => Set.mem_univ _, fun _ _ => Set.mem_univ _⟩)
    (fun U _ R hR => by
      obtain ⟨E, h1, h2, h3⟩ := exists_finite_preZeroHypercover hJ R hR
      exact ⟨⟨E, h2⟩, h1, h3⟩) F
    (fun {U} E hE q hq => by
      have := hfin E.1
      have : Finite E.1.I₀ := hE
      exact (HomologicalComplex.exactAt_iff_isZero_homology _ _).1 (hF E.1 E.2 q hq)) X (Set.mem_univ _) q hq
  let e : uliftYoneda.{w}.obj X ≅ yoneda.obj X := (ExposeI.uliftYonedaIsoYoneda D).app X
  let e' : (presheafToSheaf J AddCommGrpCat.{w}).obj (uliftYoneda.{w}.obj X ⋙ AddCommGrpCat.free) ≅
      (Presheaf.freeAbelianSheaf J).obj (yoneda.obj X) :=
    (presheafToSheaf J AddCommGrpCat.{w}).mapIso (isoWhiskerRight e AddCommGrpCat.free)
  refine subsingleton_of_forall_eq 0 fun x => ?_
  have hx : (Ext.mk₀ e'.hom).comp x (zero_add q) = 0 := h.elim _ _
  have h₁ : x = (Ext.mk₀ e'.inv).comp ((Ext.mk₀ e'.hom).comp x (zero_add q)) (zero_add q) := by
    rw [← Ext.comp_assoc_of_second_deg_zero, Ext.mk₀_comp_mk₀, e'.inv_hom_id, Ext.mk₀_id_comp]
  rw [h₁, hx, Ext.comp_zero]

variable {I : Type u₁} [Category.{v₁} I] {C : Type w} [SmallCategory C] {p : C ⥤ I} {L : Type w} [SmallCategory L]
  [p.IsFibered] [IsCofiltered I] (A : FibredSite p) (Q : C ⥤ L) [Q.IsLocalization (cartesianArrows p)]

namespace FibredSite

/-! ### The stages of the colimit -/

omit [IsCofiltered I] in
/-- The arrow `(m ≫ f)^* X ⟶ f^* X` over `m`. -/
theorem existsUnique_stageMap {i j k : I} (f : j ⟶ i) (m : k ⟶ j) (X : Fiber p i) :
    ∃! l : ((A.cleavage.pullback (m ≫ f)).obj X).val ⟶ ((A.cleavage.pullback f).obj X).val, p.IsHomLift m l ∧
      l ≫ A.cleavage.transport f X = A.cleavage.transport (m ≫ f) X := by
  have h1 : p.IsCartesian f (A.cleavage.transport f X) := inferInstance
  have h2 : p.IsStronglyCartesian f (A.cleavage.transport f X) := inferInstance
  have h3 : p.IsCartesian (m ≫ f) (A.cleavage.transport (m ≫ f) X) := inferInstance
  exact IsStronglyCartesian.universal_property p f (A.cleavage.transport f X) m (m ≫ f) rfl
    (A.cleavage.transport (m ≫ f) X)

/-- The arrow `(m ≫ f)^* X ⟶ f^* X` over `m`. -/
noncomputable def stageMap {i j k : I} (f : j ⟶ i) (m : k ⟶ j) (X : Fiber p i) :
    ((A.cleavage.pullback (m ≫ f)).obj X).val ⟶ ((A.cleavage.pullback f).obj X).val :=
  (A.existsUnique_stageMap f m X).choose

omit [IsCofiltered I] in
theorem stageMap_isHomLift {i j k : I} (f : j ⟶ i) (m : k ⟶ j) (X : Fiber p i) : p.IsHomLift m (A.stageMap f m X) :=
  (A.existsUnique_stageMap f m X).choose_spec.1.1

omit [IsCofiltered I] in
theorem stageMap_transport {i j k : I} (f : j ⟶ i) (m : k ⟶ j) (X : Fiber p i) :
    A.stageMap f m X ≫ A.cleavage.transport f X = A.cleavage.transport (m ≫ f) X :=
  (A.existsUnique_stageMap f m X).choose_spec.1.2

/-- The arrows `(m ≫ f)^* X ⟶ f^* X` are natural in `X`. -/
noncomputable def stageMapNat {i j k : I} (f : j ⟶ i) (m : k ⟶ j) : A.stage (m ≫ f) ⟶ A.stage f where
  app X := A.stageMap f m X
  naturality X Y t := by
    have h1 := A.stageMap_isHomLift f m X
    have h2 := A.stageMap_isHomLift f m Y
    have hs : p.IsStronglyCartesian f (A.cleavage.transport f Y) := inferInstance
    have h3 : p.IsHomLift (𝟙 k) ((A.cleavage.pullback (m ≫ f)).map t).val := inferInstance
    have h4 : p.IsHomLift (𝟙 j) ((A.cleavage.pullback f).map t).val := inferInstance
    have h5 : p.IsHomLift m (((A.cleavage.pullback (m ≫ f)).map t).val ≫ A.stageMap f m Y) := by
      have h : p.IsHomLift (𝟙 k ≫ m) (((A.cleavage.pullback (m ≫ f)).map t).val ≫ A.stageMap f m Y) := inferInstance
      rwa [Category.id_comp] at h
    have h6 : p.IsHomLift m (A.stageMap f m X ≫ ((A.cleavage.pullback f).map t).val) := by
      have h : p.IsHomLift (m ≫ 𝟙 j) (A.stageMap f m X ≫ ((A.cleavage.pullback f).map t).val) := inferInstance
      rwa [Category.comp_id] at h
    change ((A.cleavage.pullback (m ≫ f)).map t).val ≫ A.stageMap f m Y =
      A.stageMap f m X ≫ ((A.cleavage.pullback f).map t).val
    refine IsStronglyCartesian.ext p f (A.cleavage.transport f Y) m ?_
    rw [Category.assoc, Category.assoc, A.stageMap_transport, A.cleavage.transport_natural, A.cleavage.transport_natural,
      ← Category.assoc, A.stageMap_transport]

variable (G : Sheaf A.totalTopology AddCommGrpCat.{w})

/-- The presheaf `X ↦ G(f^* X)` on the fibre of `i`, for `f : j ⟶ i`. -/
abbrev stagePresheaf {i j : I} (f : j ⟶ i) : (Fiber p i)ᵒᵖ ⥤ AddCommGrpCat.{w} := (A.stage f).op ⋙ G.obj

/-- The presheaf `X ↦ (Q^* G)(Q X)` on the fibre of `i`. -/
noncomputable abbrev limitPresheaf (i : I) : (Fiber p i)ᵒᵖ ⥤ AddCommGrpCat.{w} :=
  ((A.restrict i).obj ((A.abelianDirectImage Q).obj ((A.inverseImage Q).obj G))).obj

omit [IsCofiltered I] in
theorem isIso_map_transport {i j : I} (f : j ⟶ i) (X : Fiber p i) : IsIso (Q.map (A.cleavage.transport f X)) :=
  Localization.inverts Q (cartesianArrows p) _ (cartesianArrows_transport A.cleavage f X)

omit [IsCofiltered I] in
theorem inv_map_transport {i j : I} (f : j ⟶ i) {X Y : Fiber p i} (t : Y ⟶ X) :
    have := A.isIso_map_transport Q f X
    have := A.isIso_map_transport Q f Y
    inv (Q.map (A.cleavage.transport f Y)) ≫ Q.map ((A.cleavage.pullback f).map t).val =
      Q.map t.val ≫ inv (Q.map (A.cleavage.transport f X)) := by
  have := A.isIso_map_transport Q f X
  have := A.isIso_map_transport Q f Y
  have e : Q.map ((A.cleavage.pullback f).map t).val ≫ Q.map (A.cleavage.transport f X) =
      Q.map (A.cleavage.transport f Y) ≫ Q.map t.val := by
    rw [← Q.map_comp, ← Q.map_comp, A.cleavage.transport_natural]
  exact (IsIso.inv_comp_eq _).2 (((IsIso.eq_comp_inv _).2 e).trans (Category.assoc _ _ _))

/-- The map from `G(f^* X)` to `(Q^* G)(Q X)`. -/
noncomputable def stageToLimit {i j : I} (f : j ⟶ i) : A.stagePresheaf G f ⟶ A.limitPresheaf Q G i where
  app X := ((A.imageAdjunction Q).unit.app G).hom.app (op ((A.stage f).obj X.unop)) ≫
    (have := A.isIso_map_transport Q f X.unop
     ((A.inverseImage Q).obj G).obj.map (inv (Q.map (A.cleavage.transport f X.unop))).op)
  naturality X Y t := by
    have hX := A.isIso_map_transport Q f X.unop
    have hY := A.isIso_map_transport Q f Y.unop
    have h1 := ((A.imageAdjunction Q).unit.app G).hom.naturality ((A.stage f).map t.unop).op
    have h2 := A.inv_map_transport Q f t.unop
    refine (Category.assoc _ _ _).symm.trans ((congrArg (fun k => k ≫ _) h1).trans ?_)
    refine (Category.assoc _ _ _).trans (Eq.trans ?_ (Category.assoc _ _ _).symm)
    refine congrArg (fun k => ((A.imageAdjunction Q).unit.app G).hom.app (op ((A.stage f).obj X.unop)) ≫ k) ?_
    refine (((A.inverseImage Q).obj G).obj.map_comp _ _).symm.trans (Eq.trans ?_ (((A.inverseImage Q).obj G).obj.map_comp _ _))
    exact congrArg (fun k => ((A.inverseImage Q).obj G).obj.map k) (congrArg Quiver.Hom.op h2)

theorem map_transport_stageToLimit {i j : I} (f : j ⟶ i) (X : Fiber p i) (s : (A.stagePresheaf G f).obj (op X)) :
    ((A.inverseImage Q).obj G).obj.map (Q.map (A.cleavage.transport f X)).op ((A.stageToLimit Q G f).app (op X) s) =
      A.limitUnit Q G (X := (A.stage f).obj X) s := by
  have hX := A.isIso_map_transport Q f X
  have h1 : (inv (Q.map (A.cleavage.transport f X))).op ≫ (Q.map (A.cleavage.transport f X)).op = 𝟙 _ := by
    rw [← op_comp, IsIso.hom_inv_id, op_id]
  have h2 : ((A.inverseImage Q).obj G).obj.map (inv (Q.map (A.cleavage.transport f X))).op ≫
      ((A.inverseImage Q).obj G).obj.map (Q.map (A.cleavage.transport f X)).op = 𝟙 _ := by
    rw [← Functor.map_comp, h1, CategoryTheory.Functor.map_id]
  exact congrArg (fun k => (ConcreteCategory.hom k) (A.limitUnit Q G (X := (A.stage f).obj X) s)) h2

theorem map_transport_injective {i j : I} (f : j ⟶ i) (X : Fiber p i) : Function.Injective
    (((A.inverseImage Q).obj G).obj.map (Q.map (A.cleavage.transport f X)).op) := by
  have hX := A.isIso_map_transport Q f X
  have h : IsIso (((A.inverseImage Q).obj G).obj.map (Q.map (A.cleavage.transport f X)).op) := inferInstance
  exact ((ConcreteCategory.isIso_iff_bijective _).1 h).1

/-- The maps between the stages. -/
noncomputable def stageTransition {i j k : I} (f : j ⟶ i) (m : k ⟶ j) : A.stagePresheaf G f ⟶ A.stagePresheaf G (m ≫ f) :=
  whiskerRight (NatTrans.op (A.stageMapNat f m)) G.obj

theorem stageTransition_stageToLimit {i j k : I} (f : j ⟶ i) (m : k ⟶ j) :
    A.stageTransition G f m ≫ A.stageToLimit Q G (m ≫ f) = A.stageToLimit Q G f := by
  ext X s
  refine A.map_transport_injective Q G (m ≫ f) X.unop ?_
  refine (A.map_transport_stageToLimit Q G (m ≫ f) X.unop _).trans ?_
  have h1 : Q.map (A.cleavage.transport (m ≫ f) X.unop) =
      Q.map (A.stageMap f m X.unop) ≫ Q.map (A.cleavage.transport f X.unop) := by
    rw [← Q.map_comp, A.stageMap_transport]
  have h2 : ((A.inverseImage Q).obj G).obj.map (Q.map (A.cleavage.transport (m ≫ f) X.unop)).op =
      ((A.inverseImage Q).obj G).obj.map (Q.map (A.cleavage.transport f X.unop)).op ≫
        ((A.inverseImage Q).obj G).obj.map (Q.map (A.stageMap f m X.unop)).op := by
    rw [h1, op_comp, Functor.map_comp]
  refine Eq.trans ?_ (congrArg (fun k => (ConcreteCategory.hom k) ((A.stageToLimit Q G f).app X s)) h2).symm
  refine Eq.trans ?_ (congrArg (((A.inverseImage Q).obj G).obj.map (Q.map (A.stageMap f m X.unop)).op)
    (A.map_transport_stageToLimit Q G f X.unop s)).symm
  exact (A.limitUnit_map Q G (A.stageMap f m X.unop) s).symm

variable [∀ i, HasPullbacks (Fiber p i)]
  (hlex : ∀ ⦃i j : I⦄ (f : i ⟶ j), PreservesLimitsOfShape WalkingCospan (A.cleavage.pullback f))
  (hfin : ∀ i, HasFiniteCoverings (A.topology i))

include hlex hfin in
/-- Finitely many sections of `Q^* G` come from one stage. -/
theorem exists_stage_sections {ι : Type w} [Finite ι] {i : I} (V : ι → Fiber p i)
    (x : ∀ t, (A.limitPresheaf Q G i).obj (op (V t))) :
    ∃ (j : I) (f : j ⟶ i) (y : ∀ t, (A.stagePresheaf G f).obj (op (V t))), ∀ t, (A.stageToLimit Q G f).app (op (V t)) (y t) = x t := by
  choose X' t s ht hs using fun k => A.exists_limitSection Q G hlex hfin (X := (V k).val) (x k)
  choose γ hγ using fun k => FibredSite.exists_isHomLift (⟨X' k, rfl⟩ : Fiber p (p.obj (X' k))) (V k) (t k)
  -- A common stage.
  obtain ⟨n, ⟨eqv⟩⟩ := Finite.exists_equiv_fin ι
  obtain ⟨m, α, β, hβ⟩ := exists_common_refinement (fun k : Fin n => p.obj (X' (eqv.symm k))) (fun k => γ (eqv.symm k))
  have hβ' : ∀ k : ι, ∃ b : m ⟶ p.obj (X' k), b ≫ γ k = α := fun k => by
    obtain ⟨l, rfl⟩ := eqv.symm.surjective k
    exact ⟨β l, hβ l⟩
  choose b hb using hβ'
  have h1 : ∀ k, p.IsHomLift (b k ≫ γ k) (A.cleavage.transport α (V k)) := fun k => by
    rw [hb k]
    exact (A.cleavage.transport_isCartesian α (V k)).toIsHomLift
  choose u hu using fun k => exists_factor_over (t k) (ht k) (γ k) (hγ k) (b k) (A.cleavage.transport α (V k)) (h1 k)
  refine ⟨m, α, fun k => G.obj.map (u k).op (s k), fun k => ?_⟩
  refine A.map_transport_injective Q G α (V k) ((A.map_transport_stageToLimit Q G α (V k) _).trans ?_)
  have h2 : Q.map (A.cleavage.transport α (V k)) = Q.map (u k) ≫ Q.map (t k) := by rw [← Q.map_comp, hu]
  have h3 : ((A.inverseImage Q).obj G).obj.map (Q.map (A.cleavage.transport α (V k))).op =
      ((A.inverseImage Q).obj G).obj.map (Q.map (t k)).op ≫ ((A.inverseImage Q).obj G).obj.map (Q.map (u k)).op := by
    rw [h2, op_comp, Functor.map_comp]
  refine Eq.trans ?_ (congrArg (fun r => (ConcreteCategory.hom r) (x k)) h3).symm
  refine Eq.trans ?_ (congrArg (((A.inverseImage Q).obj G).obj.map (Q.map (u k)).op) (hs k)).symm
  exact (A.limitUnit_map Q G (u k) (s k)).symm

include hlex hfin in
/-- Finitely many sections that become `0` in `Q^* G` become `0` at one stage. -/
theorem exists_stage_eq_zero {ι : Type w} [Finite ι] {i j : I} (f : j ⟶ i) (V : ι → Fiber p i)
    (y : ∀ t, (A.stagePresheaf G f).obj (op (V t))) (hy : ∀ t, (A.stageToLimit Q G f).app (op (V t)) (y t) = 0) :
    ∃ (k : I) (m : k ⟶ j), ∀ t, (A.stageTransition G f m).app (op (V t)) (y t) = 0 := by
  have hy' : ∀ t, A.limitUnit Q G (X := (A.stage f).obj (V t)) (y t) = 0 := fun t => by
    rw [← A.map_transport_stageToLimit Q G f (V t) (y t), hy t]
    exact map_zero (ConcreteCategory.hom (((A.inverseImage Q).obj G).obj.map (Q.map (A.cleavage.transport f (V t))).op))
  choose X' t ht hs using fun k => A.exists_restrict_eq_zero Q G hlex hfin (X := (A.stage f).obj (V k)) (y k) (hy' k)
  let W (k : ι) : Fiber p j := (A.cleavage.pullback f).obj (V k)
  choose γ hγ using fun k => FibredSite.exists_isHomLift (⟨X' k, rfl⟩ : Fiber p (p.obj (X' k))) (W k) (t k)
  obtain ⟨n, ⟨eqv⟩⟩ := Finite.exists_equiv_fin ι
  obtain ⟨m, α, β, hβ⟩ := exists_common_refinement (fun k : Fin n => p.obj (X' (eqv.symm k))) (fun k => γ (eqv.symm k))
  have hβ' : ∀ k : ι, ∃ b : m ⟶ p.obj (X' k), b ≫ γ k = α := fun k => by
    obtain ⟨l, rfl⟩ := eqv.symm.surjective k
    exact ⟨β l, hβ l⟩
  choose b hb using hβ'
  refine ⟨m, α, fun k => ?_⟩
  have h1 : p.IsHomLift (b k ≫ γ k) (A.stageMap f α (V k)) := by
    rw [hb k]
    exact A.stageMap_isHomLift f α (V k)
  obtain ⟨u, hu⟩ := exists_factor_over (Z := (A.cleavage.pullback (α ≫ f)).obj (V k)) (Y := W k) (t k) (ht k) (γ k) (hγ k)
    (b k) (A.stageMap f α (V k)) h1
  have h2 : G.obj.map (A.stageMap f α (V k)).op = G.obj.map (t k).op ≫ G.obj.map u.op := by
    rw [← Functor.map_comp, ← op_comp]
    exact congrArg (fun r => G.obj.map (Quiver.Hom.op r)) hu.symm
  refine (congrArg (fun r => (ConcreteCategory.hom r) (y k)) h2).trans ?_
  exact (congrArg (G.obj.map u.op) (hs k)).trans (map_zero _)

omit [p.IsFibered] [IsCofiltered I] in
include hlex in
/-- The Čech complexes of an injective sheaf at a stage are exact. -/
theorem exactAt_cechComplex_stage [Injective G] {i j : I} (f : j ⟶ i) {U : Fiber p i} (E : PreZeroHypercover.{w} U)
    [∀ (n : ℕ) (t : Fin (n + 1) → E.I₀), HasProduct (fun k => Over.mk (E.f (t k)))] (q : ℕ) (hq : 0 < q) :
    (Stacks.CechSite.cechComplex E (A.stagePresheaf G f)).ExactAt q := by
  have := A.preservesPullbacks_stage hlex f
  have hpres := Stacks.Sites.preservesLimit_fibreProducts_overPost (A.stage f) E (fun _ _ _ => inferInstance)
    (fun _ _ _ => inferInstance)
  have hprod : ∀ (n : ℕ) (t : Fin (n + 1) → (E.map (A.stage f)).I₀),
      HasProduct (fun k => Over.mk ((E.map (A.stage f)).f (t k))) := fun n t => by
    let t' : Fin (n + 1) → E.I₀ := t
    have := hpres n t'
    have : HasLimit (Discrete.functor (fun k => Over.mk (E.f (t' k))) ⋙ Over.post (A.stage f)) :=
      HasLimit.mk ⟨_, isLimitOfPreserves (Over.post (A.stage f)) (limit.isLimit _)⟩
    exact hasLimit_of_iso (F := Discrete.functor (fun k => Over.mk (E.f (t' k))) ⋙ Over.post (A.stage f))
      (G := Discrete.functor (fun k => Over.mk ((E.map (A.stage f)).f (t k)))) (Discrete.natIso fun _ => Iso.refl _)
  rw [HomologicalComplex.exactAt_iff_isZero_homology]
  refine Stacks.CechSite.cechCohomology_isZero_of_isZero_of_functor (A.stage f) E G.obj (fun n t => ?_) q
    (Stacks.CechSite.injective_sheaf_cechCohomology_isZero.{w} (E.map (A.stage f)) G q hq)
  have := hpres n t
  exact Stacks.CechSite.isIso_cechProductMapOfFunctor _ _ n t

variable [∀ i, HasExt.{w₂} (Sheaf (A.topology i) AddCommGrpCat.{w})]

omit [∀ i, HasPullbacks (Fiber p i)] in
/-- Property (P) in SGA's proof of VI.8.7.2, in this setting: the direct images of `N` on all fibres are acyclic for all objects. -/
def FibreAcyclic (N : Sheaf (A.limitTopology Q) AddCommGrpCat.{w}) : Prop :=
  ∀ i, IsCAcyclic.{w, w₂} (A.topology i) ((A.restrict i).obj ((A.abelianDirectImage Q).obj N))

include hlex hfin in
/-- VI.8.7.2, first step: the sheaf `Q^* G` has property (P), for an injective sheaf `G` on the total site. -/
theorem fibreAcyclic_inverseImage [Injective G] : A.FibreAcyclic.{w, w₂} Q ((A.inverseImage Q).obj G) := by
  intro i
  refine isCAcyclic_of_finite_coverings (hfin i) _ fun {U} E _ _ _ q hq => ?_
  refine exactAt_cechComplex_of_finite_families E (K := Σ j : I, (j ⟶ i)) (Pk := fun k => A.stagePresheaf G k.2)
    (fun k => A.stageToLimit Q G k.2) ?_ ?_ q fun k => A.exactAt_cechComplex_stage G hlex k.2 E q hq
  · intro ι _ V x
    obtain ⟨j, f, y, hy⟩ := A.exists_stage_sections Q G hlex hfin V x
    exact ⟨⟨j, f⟩, y, hy⟩
  · intro ι _ V k y hy
    obtain ⟨l, m, hl⟩ := A.exists_stage_eq_zero Q G hlex hfin k.2 V y hy
    exact ⟨⟨l, m ≫ k.2⟩, A.stageTransition G k.2 m, A.stageTransition_stageToLimit Q G k.2 m, hl⟩

omit [∀ i, HasPullbacks (Fiber p i)] in
/-- If `N` has property (P), then for an injection of `N` in a sheaf `M` the quotient presheaf `M/N` is a sheaf. -/
theorem isSheaf_presheafCokernel_of_fibreAcyclic {N M : Sheaf (A.limitTopology Q) AddCommGrpCat.{w}} (f : N ⟶ M) [Mono f]
    (hN : A.FibreAcyclic.{w, w₂} Q N) : Presheaf.IsSheaf (A.limitTopology Q) (cokernel f.hom) := by
  have hcont := A.isContinuous_limitTopology Q
  rw [Presheaf.isSheaf_iff_isSheaf_forget _ _ (forget AddCommGrpCat.{w}), isSheaf_iff_isSheaf_of_type]
  refine (A.isSheaf_limitTopology_iff Q (cokernel f.hom ⋙ forget AddCommGrpCat.{w})).2
    ((A.isSheaf_totalTopology_iff _).2 fun i => ?_)
  have hl := A.preservesFiniteLimits_restrict i
  let f' := (A.restrict i).map ((A.abelianDirectImage Q).map f)
  have hf1 : Mono ((A.abelianDirectImage Q).map f) := inferInstance
  have hf' : Mono f' := inferInstance
  have hext : HasExt.{w + 1} ((Fiber p i)ᵒᵖ ⥤ AddCommGrpCat.{w}) := HasExt.standard _
  have h1 := isSheaf_presheafCokernel.{w, w + 1} (A.topology i) f'
    (((isCAcyclic_tfae.{w, w + 1, w₂} (A.topology i) _).out 1 3).1 (hN i))
  let W : (Lᵒᵖ ⥤ AddCommGrpCat.{w}) ⥤ (Fiber p i)ᵒᵖ ⥤ AddCommGrpCat.{w} :=
    (whiskeringLeft (Fiber p i)ᵒᵖ Lᵒᵖ AddCommGrpCat.{w}).obj ((Fiber.fiberInclusion : Fiber p i ⥤ C).op ⋙ Q.op)
  let e : W.obj (cokernel f.hom) ≅ cokernel (W.map f.hom) := PreservesCokernel.iso W f.hom
  have h2 : Presheaf.IsSheaf (A.topology i) (W.obj (cokernel f.hom)) := (Presheaf.isSheaf_of_iso_iff e).2 h1
  rw [Presheaf.isSheaf_iff_isSheaf_forget _ _ (forget AddCommGrpCat.{w}), isSheaf_iff_isSheaf_of_type] at h2
  exact h2

include hlex in
/-- A sheaf with property (P) embeds in an injective sheaf, such that the quotient presheaf is a sheaf with property (P). -/
theorem exists_sequence_of_fibreAcyclic (N : Sheaf (A.limitTopology Q) AddCommGrpCat.{w}) (hN : A.FibreAcyclic.{w, w₂} Q N) :
    ∃ (M K : Sheaf (A.limitTopology Q) AddCommGrpCat.{w}) (f : N ⟶ M) (g : M ⟶ K) (hfg : f ≫ g = 0),
      Injective M ∧ (ShortComplex.mk f g hfg).ShortExact ∧ Epi g.hom ∧ A.FibreAcyclic.{w, w₂} Q K := by
  have hcont := A.isContinuous_limitTopology Q
  let R := (EnoughInjectives.presentation N).some
  have hR : Injective R.J := R.injective
  have hf : Mono R.f := R.mono
  have hf' : Mono R.f.hom := inferInstanceAs (Mono ((sheafToPresheaf _ AddCommGrpCat.{w}).map R.f))
  let K : Sheaf (A.limitTopology Q) AddCommGrpCat.{w} :=
    ⟨cokernel R.f.hom, A.isSheaf_presheafCokernel_of_fibreAcyclic Q R.f hN⟩
  let g : R.J ⟶ K := ⟨cokernel.π R.f.hom⟩
  have hfg : R.f ≫ g = 0 := (sheafToPresheaf _ AddCommGrpCat.{w}).map_injective (cokernel.condition R.f.hom)
  let S : ShortComplex (Sheaf (A.limitTopology Q) AddCommGrpCat.{w}) := ShortComplex.mk R.f g hfg
  have hSp : (S.map (sheafToPresheaf _ AddCommGrpCat.{w})).ShortExact := shortExact_presheafCokernel R.f.hom
  refine ⟨R.J, K, R.f, g, hfg, hR, shortExact_of_presheaf _ hSp, inferInstanceAs (Epi (cokernel.π R.f.hom)), fun i => ?_⟩
  -- The direct image on the fibre of the sequence is exact.
  have hSd : (S.map (A.abelianDirectImage Q ⋙ A.restrict i)).ShortExact := by
    refine shortExact_of_presheaf (A.topology i) ?_
    exact hSp.map_of_exact ((whiskeringLeft (Fiber p i)ᵒᵖ Lᵒᵖ AddCommGrpCat.{w}).obj
      ((Fiber.fiberInclusion : Fiber p i ⥤ C).op ⋙ Q.op))
  have hI : Injective ((A.abelianDirectImage Q).obj R.J) := A.injective_abelianDirectImage Q R.J
  have hM : IsCAcyclic.{w, w₂} (A.topology i) ((A.restrict i).obj ((A.abelianDirectImage Q).obj R.J)) :=
    A.isCAcyclic_restrict hlex i _
  intro X q hq
  refine subsingleton_of_forall_eq 0 fun x => ?_
  have h0 : x.comp hSd.extClass rfl = 0 := (hN i X (q + 1) (by omega)).elim _ _
  obtain ⟨y, hy⟩ := Ext.covariant_sequence_exact₃ _ hSd x rfl h0
  rw [← hy, (hM X q hq).elim y 0, Ext.zero_comp]

variable [HasExt.{w₃} (Sheaf (A.limitTopology Q) AddCommGrpCat.{w})]

include hlex in
/-- VI.8.7.2, second step: a sheaf with property (P) is acyclic for all objects of the limit site. -/
theorem isCAcyclic_of_fibreAcyclic (N : Sheaf (A.limitTopology Q) AddCommGrpCat.{w}) (hN : A.FibreAcyclic.{w, w₂} Q N) :
    IsCAcyclic.{w, w₃} (A.limitTopology Q) N := by
  have key : ∀ (q : ℕ) (N : Sheaf (A.limitTopology Q) AddCommGrpCat.{w}), A.FibreAcyclic.{w, w₂} Q N → ∀ Z : L,
      Subsingleton (Ext.{w₃} ((Presheaf.freeAbelianSheaf (A.limitTopology Q)).obj (yoneda.obj Z)) N (q + 1)) := by
    intro q
    induction q with
    | zero =>
      intro N hN Z
      obtain ⟨M, K, f, g, hfg, hM, hS, hg, -⟩ := A.exists_sequence_of_fibreAcyclic Q hlex N hN
      refine subsingleton_of_forall_eq 0 fun x => ?_
      have h0 : x.comp (Ext.mk₀ f) (add_zero (0 + 1)) = 0 := (Ext.subsingleton_of_injective _ M 0).elim _ _
      obtain ⟨y, hy⟩ := Ext.covariant_sequence_exact₁ _ hS x h0 (n₀ := 0) rfl
      obtain ⟨z, rfl⟩ := (Ext.mk₀_bijective _ _).2 y
      let adj := sheafificationAdjunction (A.limitTopology Q) AddCommGrpCat.{w}
      obtain ⟨t, ht⟩ := exists_lift_freeAbelian g.hom (adj.homEquiv _ K z)
      have hz : (adj.homEquiv _ M).symm t ≫ g = z := by
        refine (adj.homEquiv _ _).injective ?_
        rw [adj.homEquiv_naturality_right, Equiv.apply_symm_apply]
        exact ht
      rw [← hy, ← hz]
      exact mk₀_comp_extClass_eq_zero hS ((adj.homEquiv _ M).symm t)
    | succ q ih =>
      intro N hN Z
      obtain ⟨M, K, f, g, hfg, hM, hS, -, hK⟩ := A.exists_sequence_of_fibreAcyclic Q hlex N hN
      refine subsingleton_of_forall_eq 0 fun x => ?_
      have h0 : x.comp (Ext.mk₀ f) (add_zero (q + 1 + 1)) = 0 := (Ext.subsingleton_of_injective _ M (q + 1)).elim _ _
      obtain ⟨y, hy⟩ := Ext.covariant_sequence_exact₁ _ hS x h0 (n₀ := q + 1) rfl
      rw [← hy, (ih K hK Z).elim y 0, Ext.zero_comp]
  intro Z q hq
  obtain ⟨q, rfl⟩ : ∃ q', q = q' + 1 := ⟨q - 1, by omega⟩
  exact key q N hN Z

omit [∀ i, HasExt.{w₂} (Sheaf (A.topology i) AddCommGrpCat.{w})] in
include hlex hfin in
/-- VI.8.7.2, first part: let `G` be an injective abelian sheaf on the total site. Then `Q^* G` is acyclic for all objects of the limit
site. (SGA says this for the direct image functor of a morphism of fibred topoi, and for modules.) -/
theorem isCAcyclic_inverseImage [Injective G] : IsCAcyclic.{w, w₃} (A.limitTopology Q) ((A.inverseImage Q).obj G) := by
  have hext : ∀ i, HasExt.{w + 1} (Sheaf (A.topology i) AddCommGrpCat.{w}) := fun i => HasExt.standard _
  exact A.isCAcyclic_of_fibreAcyclic.{w, w + 1, w₃} Q hlex _ (A.fibreAcyclic_inverseImage Q G hlex hfin)

/-! ### The cohomology of the limit -/

omit [∀ i, HasPullbacks (Fiber p i)] [∀ i, HasExt.{w₂} (Sheaf (A.topology i) AddCommGrpCat.{w})]
  [HasExt.{w₃} (Sheaf (A.limitTopology Q) AddCommGrpCat.{w})] in
/-- The universal section of `ℤ_X`, as a section of `Q^* ℤ_X`. -/
noncomputable def limitUniversalSection (X : C) :
    ((A.inverseImage Q).obj ((freeSheaf A.totalTopology).obj X)).obj.obj (op (Q.obj X)) :=
  A.limitUnit Q _ (universalSection (J := A.totalTopology) X)

omit [∀ i, HasPullbacks (Fiber p i)] [∀ i, HasExt.{w₂} (Sheaf (A.topology i) AddCommGrpCat.{w})]
  [HasExt.{w₃} (Sheaf (A.limitTopology Q) AddCommGrpCat.{w})] in
theorem map_limitUnit {G G' : Sheaf A.totalTopology AddCommGrpCat.{w}} (y : G ⟶ G') {X : C} (s : G.obj.obj (op X)) :
    ((A.inverseImage Q).map y).hom.app (op (Q.obj X)) (A.limitUnit Q G s) = A.limitUnit Q G' (y.hom.app (op X) s) :=
  (congrArg (fun k => (ConcreteCategory.hom (k.hom.app (op X))) s) ((A.imageAdjunction Q).unit.naturality y)).symm

omit [∀ i, HasPullbacks (Fiber p i)] [∀ i, HasExt.{w₂} (Sheaf (A.topology i) AddCommGrpCat.{w})]
  [HasExt.{w₃} (Sheaf (A.limitTopology Q) AddCommGrpCat.{w})] in
/-- The map from `ℤ_{Q(X)}` to `Q^* ℤ_X`. -/
noncomputable def limitFreeUnit : (Q ⋙ freeSheaf (A.limitTopology Q)) ⟶ freeSheaf A.totalTopology ⋙ A.inverseImage Q where
  app X := sectionEquiv.symm (A.limitUniversalSection Q X)
  naturality X Y t := by
    refine sectionEquiv.injective ((sectionEquiv_precomp _ _).trans (Eq.trans ?_ (sectionEquiv_comp _ _).symm))
    refine (congrArg _ (Equiv.apply_symm_apply _ _)).trans (Eq.trans ?_ (congrArg _ (Equiv.apply_symm_apply _ _)).symm)
    refine (A.limitUnit_map Q _ t _).trans (Eq.trans ?_ (A.map_limitUnit Q _ _).symm)
    exact congrArg (A.limitUnit Q _) (map_universalSection (J := A.totalTopology) t)

omit [∀ i, HasPullbacks (Fiber p i)] [∀ i, HasExt.{w₂} (Sheaf (A.topology i) AddCommGrpCat.{w})]
  [HasExt.{w₃} (Sheaf (A.limitTopology Q) AddCommGrpCat.{w})] in
theorem sectionEquiv_limitFreeUnit {X : C} {G : Sheaf A.totalTopology AddCommGrpCat.{w}}
    (y : (freeSheaf A.totalTopology).obj X ⟶ G) :
    sectionEquiv ((A.limitFreeUnit Q).app X ≫ (A.inverseImage Q).map y) = A.limitUnit Q G (sectionEquiv y) := by
  refine (sectionEquiv_comp _ _).trans ((congrArg _ (Equiv.apply_symm_apply _ _)).trans ?_)
  refine (A.map_limitUnit Q y _).trans (congrArg (A.limitUnit Q G) ?_)
  exact app_universalSection y

variable [HasExt.{w₄} (Sheaf A.totalTopology AddCommGrpCat.{w})]

omit [∀ i, HasPullbacks (Fiber p i)] [∀ i, HasExt.{w₂} (Sheaf (A.topology i) AddCommGrpCat.{w})]
  [HasExt.{w₃} (Sheaf (A.limitTopology Q) AddCommGrpCat.{w})] [HasExt.{w₄} (Sheaf A.totalTopology AddCommGrpCat.{w})] in
/-- The inverse image functor is additive. -/
instance additive_inverseImage : (A.inverseImage Q).Additive := by
  have := A.isContinuous_limitTopology Q
  have : (A.abelianDirectImage Q).Additive := inferInstance
  exact (A.imageAdjunction Q).left_adjoint_additive

omit [∀ i, HasPullbacks (Fiber p i)] [∀ i, HasExt.{w₂} (Sheaf (A.topology i) AddCommGrpCat.{w})] in
/-- The map `H^q(X, G) → H^q(Q(X), Q^* G)`. -/
noncomputable def limitExt {X : C} {G : Sheaf A.totalTopology AddCommGrpCat.{w}} {q : ℕ}
    (x : Ext.{w₄} ((freeSheaf A.totalTopology).obj X) G q) :
    Ext.{w₃} ((freeSheaf (A.limitTopology Q)).obj (Q.obj X)) ((A.inverseImage Q).obj G) q :=
  have := A.preservesFiniteLimits_inverseImage Q
  have := A.preservesFiniteColimits_inverseImage Q
  compareExt (A.limitFreeUnit Q) (P := freeSheaf A.totalTopology) (P' := Q ⋙ freeSheaf (A.limitTopology Q)) x

omit [∀ i, HasPullbacks (Fiber p i)] [∀ i, HasExt.{w₂} (Sheaf (A.topology i) AddCommGrpCat.{w})] in
/-- The map `H^q(X, G) → H^q(Q(X), Q^* G)` is compatible with restriction. -/
theorem limitExt_restrict {X X' : C} (t : X' ⟶ X) {G : Sheaf A.totalTopology AddCommGrpCat.{w}} {q : ℕ}
    (x : Ext.{w₄} ((freeSheaf A.totalTopology).obj X) G q) :
    A.limitExt.{w, w₃, w₄} Q ((Ext.mk₀ ((freeSheaf A.totalTopology).map t)).comp x (zero_add q)) =
      (Ext.mk₀ ((freeSheaf (A.limitTopology Q)).map (Q.map t))).comp (A.limitExt Q x) (zero_add q) :=
  have := A.preservesFiniteLimits_inverseImage Q
  have := A.preservesFiniteColimits_inverseImage Q
  compareExt_restrict (A.limitFreeUnit Q) (P := freeSheaf A.totalTopology) (P' := Q ⋙ freeSheaf (A.limitTopology Q)) t x

omit [∀ i, HasExt.{w₂} (Sheaf (A.topology i) AddCommGrpCat.{w})] in
include hlex hfin in
/-- VI.8.7.7, both halves: the maps `H^q(X, G) → H^q(Q(X), Q^* G)` become bijective after restriction along cartesian arrows. -/
theorem limitExt_spec (q : ℕ) :
    (∀ (G : Sheaf A.totalTopology AddCommGrpCat.{w}) (X : C)
      (x : Ext.{w₃} ((freeSheaf (A.limitTopology Q)).obj (Q.obj X)) ((A.inverseImage Q).obj G) q),
      ∃ (X' : C) (t : X' ⟶ X) (y : Ext.{w₄} ((freeSheaf A.totalTopology).obj X') G q), cartesianArrows p t ∧
        A.limitExt Q y = (Ext.mk₀ ((freeSheaf (A.limitTopology Q)).map (Q.map t))).comp x (zero_add q)) ∧
    (∀ (G : Sheaf A.totalTopology AddCommGrpCat.{w}) (X : C) (y : Ext.{w₄} ((freeSheaf A.totalTopology).obj X) G q),
      A.limitExt Q y = 0 → ∃ (X' : C) (t : X' ⟶ X), cartesianArrows p t ∧
        (Ext.mk₀ ((freeSheaf A.totalTopology).map t)).comp y (zero_add q) = 0) := by
  have := A.preservesFiniteLimits_inverseImage Q
  have := A.preservesFiniteColimits_inverseImage Q
  refine compareExt_spec (A.limitFreeUnit Q) (cartesianArrows p) ?_ ?_ ?_ q
  · intro G X x
    let s₀ : ((A.inverseImage Q).obj G).obj.obj (op (Q.obj X)) := sectionEquiv x
    obtain ⟨X', t, s, ht, hs⟩ := A.exists_limitSection Q G hlex hfin s₀
    refine ⟨X', t, sectionEquiv.symm s, ht, sectionEquiv.injective ?_⟩
    refine (A.sectionEquiv_limitFreeUnit Q _).trans (Eq.trans ?_ (sectionEquiv_precomp (Q.map t) x).symm)
    exact (congrArg (A.limitUnit Q G) (Equiv.apply_symm_apply _ _)).trans hs.symm
  · intro G X y hy
    have h1 : A.limitUnit Q G (sectionEquiv y) = 0 :=
      (A.sectionEquiv_limitFreeUnit Q y).symm.trans ((congrArg sectionEquiv hy).trans sectionEquiv_zero)
    obtain ⟨X', t, ht, hs⟩ := A.exists_restrict_eq_zero Q G hlex hfin _ h1
    exact ⟨X', t, ht, (sectionEquiv_eq_zero_iff _).1 ((sectionEquiv_precomp t y).trans hs)⟩
  · intro N _ X q hq
    exact A.isCAcyclic_inverseImage Q N hlex hfin (Q.obj X) q hq

omit [∀ i, HasExt.{w₂} (Sheaf (A.topology i) AddCommGrpCat.{w})] in
include hlex hfin in
/-- VI.8.7.7, first half: every class in `H^q(Q(X), Q^* G)` comes from `H^q(X', G)`, after restriction along a cartesian arrow
`X' ⟶ X`. Here `G` is an abelian sheaf on the total site. In SGA, `X` is an object of the topos of a fibre with a finiteness property; here it is
an object of the site, and the finiteness is that of the coverings. -/
theorem exists_limitExt {G : Sheaf A.totalTopology AddCommGrpCat.{w}} {X : C} {q : ℕ}
    (x : Ext.{w₃} ((freeSheaf (A.limitTopology Q)).obj (Q.obj X)) ((A.inverseImage Q).obj G) q) :
    ∃ (X' : C) (t : X' ⟶ X) (y : Ext.{w₄} ((freeSheaf A.totalTopology).obj X') G q), cartesianArrows p t ∧
      A.limitExt Q y = (Ext.mk₀ ((freeSheaf (A.limitTopology Q)).map (Q.map t))).comp x (zero_add q) :=
  (A.limitExt_spec Q hlex hfin q).1 G X x

omit [∀ i, HasExt.{w₂} (Sheaf (A.topology i) AddCommGrpCat.{w})] in
include hlex hfin in
/-- VI.8.7.7, second half: a class in `H^q(X, G)` that becomes `0` in `H^q(Q(X), Q^* G)` becomes `0` in `H^q(X', G)`, for some cartesian
arrow `X' ⟶ X`. -/
theorem exists_restrict_limitExt_eq_zero {G : Sheaf A.totalTopology AddCommGrpCat.{w}} {X : C} {q : ℕ}
    (y : Ext.{w₄} ((freeSheaf A.totalTopology).obj X) G q) (hy : A.limitExt.{w, w₃, w₄} Q y = 0) :
    ∃ (X' : C) (t : X' ⟶ X), cartesianArrows p t ∧
      (Ext.mk₀ ((freeSheaf A.totalTopology).map t)).comp y (zero_add q) = 0 :=
  (A.limitExt_spec Q hlex hfin q).2 G X y hy

end FibredSite

end SGA.SGA4.ExposeVI
