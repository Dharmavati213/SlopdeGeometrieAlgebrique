/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA3.ExposeXIX.RootSpaces
import SGA.SGA3.ExposeXII.BorelConjugacy
import SGA.SGA3.ExposeXII.SubgroupCentralizers

/-!
# SGA 3, Exposé XIX, 1.10.1 and 1.10.2 for group schemes

Let `G` be a group scheme over `Spec R` (a group object of `Over (Spec R)`, as everywhere in XIX), `𝔤 = Lie(G)(Spec R)` its Lie
algebra (`GroupLie G`), and `j : D(M) ⟶ G` a homomorphism from the diagonalizable group `D(M) = Spec R[M]`. A point `t` of
`D(M)` with values in `Z` is a map of algebras `R[M] → Γ(Z, 𝒪_Z)`, and the value of the character `α ∈ M` at `t` is `t(α)`.

* `weightSubgroup j α`: SGA's `𝔤^α`, the elements `X ∈ 𝔤` with `Ad(j(t)) X = α(t) X` for every point `t` of `D(M)` with values in
  every `Z` over `Spec R`. This is defined from `G` and `j` only: no Hopf algebra is chosen.
* `groupRoots j`: the roots, the nontrivial characters `α` with `𝔤^α ≠ 0`.
* `isInternal_weightSubgroup_and_finite`: XIX 1.10.1. If `G` is affine and of finite type over a noetherian ring, then
  `𝔤 = ⨁_α 𝔤^α` and there are finitely many roots.
* `mem_weightSubgroup_one_iff`: XIX 1.10.2, `𝔤^0 = Lie(Centr_G(T))`, for any subgroup `K` of `G` whose points are the points of
  `j(D(M))`.
* `exists_rootDecomposition`: XIX 1.10.1 and 1.10.2 in SGA's setting. Let `G` be an affine group of finite type over an
  algebraically closed field `k` and `K` a torus of `G` (a `SubgroupSections` over `Spec k`, as in XII and XIX). Then `K` is the
  image of some `j : D(ℤ ^ r) ⟶ G`, and 1.10.1 and 1.10.2 hold for `K`.

The proofs transport the Hopf-algebra form (`ExposeXIX.RootSpaces`) along `G ≅ Spec C` (`ExposeIX.exists_specGrp_iso`): the map
`𝔤 ≃ Der_R(C, R)` (`lieTransport`) sends `𝔤^α` onto `HopfAdjoint.weightSpace ψ α`, where `ψ : C → R[M]` is the map of Hopf
algebras of `j` (`mem_weightSubgroup_iff`).

## Comparison with SGA

* SGA 1.10 takes a smooth connected group over an algebraically closed field, not necessarily affine, and a torus `T` of `G`.
  Here `G` must be affine of finite type. On the other hand, in the general part the base is any noetherian ring, `G` need not be
  smooth or connected, and `T = D(M)` is any diagonalizable group mapping to `G` (not necessarily a subgroup).
* `𝔤^α` is an additive subgroup of `𝔤` (`AddSubgroup`), and 1.10.1 is the direct sum of additive groups. It is also stable under
  multiplication by scalars, but this is not proved here.
* In 1.10.2 the Lie algebra of the centralizer is the set of `X ∈ 𝔤` whose point `X ∈ G(Spec R[ε])` lies in the centralizer
  (II 3.9.0); the centralizer is the subgroup functor of I 2.3.3 (`centralizerSections`). SGA uses that it is a smooth closed
  subgroup (XI 5.3); this is not needed for the equality.
* SGA cites II 5.2.3 (i) for 1.10.2. The statement used is II 5.2.3 (ii), on centralizers; (i) is about normalizers.
-/

universe u

open CategoryTheory Opposite SquareZero AlgebraicGeometry WithConv HopfAdjoint LieAffineScheme
open SGA.SGA3.ExposeIX (specGrp)
open SGA.SGA3.ExposeXI (SubgroupSections)

namespace SGA.SGA3.ExposeXIX

section Lie

/-- A morphism of group functors commutes with the restriction of Lie algebras along `f : T' ⟶ T`. -/
lemma mapHom_dualRestrict {C : Type*} [Category C] {O : Cᵒᵖ ⥤ CommRingCat.{u}} [SquareZero O]
    {G H : Cᵒᵖ ⥤ GrpCat.{u}} (φ : G ⟶ H) {T T' : C} (f : T' ⟶ T) (x : Lie O G T (O.obj (op T))) :
    Lie.mapHom φ (Lie.dualRestrict f x) = Lie.dualRestrict f (Lie.mapHom φ x) :=
  Lie.ext (NatTrans.naturality_apply φ _ _)

/-- A morphism of group functors commutes with the multiplication by scalars on Lie algebras. -/
lemma mapHom_smul {C : Type*} [Category C] {O : Cᵒᵖ ⥤ CommRingCat.{u}} [SquareZero O]
    {G H : Cᵒᵖ ⥤ GrpCat.{u}} [ConditionE O (G ⋙ forget GrpCat)] [ConditionE O (H ⋙ forget GrpCat)] (φ : G ⟶ H) {T : C}
    (a : O.obj (op T)) (x : Lie O G T (O.obj (op T))) :
    Lie.mapHom φ (a • x) = a • Lie.mapHom φ x :=
  Lie.mapHom_map φ _ x

end Lie

section DirectSum

/-- A direct sum decomposition can be pulled back along an additive bijection. -/
lemma isInternal_comap {ι P Q : Type*} [DecidableEq ι] [AddCommGroup P] [AddCommGroup Q] (e : P ≃+ Q)
    {B : ι → AddSubgroup Q} (h : DirectSum.IsInternal B) :
    DirectSum.IsInternal fun i ↦ (B i).comap (e : P →+ Q) := by
  let f : ∀ i, (B i).comap (e : P →+ Q) ≃+ B i := fun i ↦
    { toFun x := ⟨e x.1, x.2⟩
      invFun y := ⟨e.symm y.1, by simp⟩
      left_inv x := Subtype.ext (e.symm_apply_apply x.1)
      right_inv y := Subtype.ext (e.apply_symm_apply y.1)
      map_add' x y := Subtype.ext (map_add e x.1 y.1) }
  let m : (DirectSum ι fun i ↦ (B i).comap (e : P →+ Q)) ≃+ DirectSum ι fun i ↦ B i := DFinsupp.mapRange.addEquiv f
  have key : DirectSum.coeAddMonoidHom (fun i ↦ (B i).comap (e : P →+ Q)) =
      (e.symm : Q →+ P).comp ((DirectSum.coeAddMonoidHom B).comp (m : _ →+ _)) := by
    refine DirectSum.addHom_ext fun i x ↦ ?_
    simp only [AddMonoidHom.coe_comp, Function.comp_apply, DirectSum.coeAddMonoidHom_of, AddMonoidHom.coe_coe]
    change x.1 = e.symm (DirectSum.coeAddMonoidHom B (DFinsupp.mapRange (fun i ↦ f i) (fun i ↦ map_zero (f i))
      (DFinsupp.single i x)))
    rw [DFinsupp.mapRange_single]
    change x.1 = e.symm (DirectSum.coeAddMonoidHom B (DirectSum.of (fun i ↦ B i) i (f i x)))
    rw [DirectSum.coeAddMonoidHom_of]
    exact (e.symm_apply_apply x.1).symm
  unfold DirectSum.IsInternal
  rw [key]
  exact e.symm.bijective.comp (h.comp m.bijective)

end DirectSum

section Transport

variable {R : Type u} [CommRing R]

/-- The Lie algebra `𝔤 = Lie(G)(Spec R)` of a group scheme `G` over `Spec R` (II 3.1). -/
noncomputable abbrev GroupLie (G : Grp (Over (Spec (.of R)))) : Type u :=
  Lie (structureRing (Spec (.of R))) (yonedaGrpObj G.X) (base R) ((structureRing (Spec (.of R))).obj (op (base R)))

variable {A : Type u} [CommRing A] [HopfAlgebra R A]

/-- For `G = Spec A`, the adjoint action of a point `g` on `Lie(G)(Z)` is the conjugation `D ↦ g * D * g⁻¹` of derivations. -/
lemma lieEquiv_conj {Z : Over (Spec (.of R))} (g : (yonedaGrpObj (group R A)).obj (op Z))
    (Y : Lie (structureRing (Spec (.of R))) (yonedaGrpObj (group R A)) Z ((structureRing (Spec (.of R))).obj (op Z))) :
    (lieEquiv (Lie.conj g Y)).1 = HopfAdjoint.conj (toAlgHom g) (lieEquiv Y).1 := by
  rw [lieEquiv_apply, lieEquiv_apply, Lie.mapHom_conj, AffineLie.pointDerivation_conj]
  rfl

/-- For `G = Spec A`, the restriction of `Lie(G)` along `f : Z ⟶ Spec R` is the composition of derivations with
`Γ(Spec R) → Γ(Z)`. -/
lemma lieEquiv_dualRestrict {Z : Over (Spec (.of R))} (f : Z ⟶ base R)
    (Y : Lie (structureRing (Spec (.of R))) (yonedaGrpObj (group R A)) (base R)
      ((structureRing (Spec (.of R))).obj (op (base R)))) :
    (lieEquiv (Lie.dualRestrict f Y)).1 = (AffineLie.resAlgHom f).toLinearMap ∘ₗ (lieEquiv Y).1 := by
  rw [lieEquiv_apply, lieEquiv_apply, mapHom_dualRestrict, pointDerivation_dualRestrict]

/-- A homomorphism of affine groups `Spec A ⟶ Spec B` comes from a map of Hopf algebras `ψ : B → A`: on the points,
`t ↦ t ∘ ψ`. -/
lemma exists_bialgHom_toAlgHom {B : Type u} [CommRing B] [HopfAlgebra R B] (v : specGrp R A ⟶ specGrp R B) :
    ∃ ψ : B →ₐc[R] A, ∀ (Z : Over (Spec (.of R))) (t : Z ⟶ group R A),
      toAlgHom (t ≫ v.hom.hom) = (toAlgHom t).comp (ψ : B →ₐ[R] A) := by
  let e := (hopfSpec.fullyFaithful (R := .of R)).homEquiv (X := op (CommHopfAlgCat.of R A))
    (Y := op (CommHopfAlgCat.of R B))
  obtain ⟨φ, rfl⟩ := e.surjective v
  refine ⟨φ.unop.hom, fun Z t ↦ AlgHom.ext fun b ↦ ?_⟩
  rw [toAlgHom_apply, AlgHom.comp_apply, toAlgHom_apply]
  change Scheme.Hom.toRingHom (A := .of B) ((show Z.left ⟶ Spec (.of A) from t.left) ≫
    Spec.map (CommRingCat.ofHom (φ.unop.hom : B →+* A))) b = _
  rw [Scheme.Hom.toRingHom_comp_specMap]
  rfl

/-- The functions on an affine group of finite type are a finitely generated algebra. -/
lemma finiteType_of_grpIso {G : Grp (Over (Spec (.of R)))} [LocallyOfFiniteType G.X.hom] (e : G ≅ specGrp R A) :
    Algebra.FiniteType R A := by
  have hiso : IsIso e.inv.hom.hom.left :=
    ⟨e.hom.hom.hom.left, congr(($(e.inv_hom_id)).hom.hom.left), congr(($(e.hom_inv_id)).hom.hom.left)⟩
  have h1 : LocallyOfFiniteType (Spec.map (CommRingCat.ofHom (algebraMap R A))) := by
    have h2 : e.inv.hom.hom.left ≫ G.X.hom = (specGrp R A).X.hom := Over.w _
    have : LocallyOfFiniteType (specGrp R A).X.hom := by
      rw [← h2]
      infer_instance
    exact this
  rw [HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)] at h1
  exact (RingHom.finiteType_algebraMap (A := R) (B := A)).mp h1

variable {G : Grp (Over (Spec (.of R)))} {M : Type u} [CommGroup M]
  (j : specGrp R (MonoidAlgebra R M) ⟶ G)

/-- A map `Z ⟶ G` as an element of the group of points `G(Z)`. -/
def asPoint {Z : Over (Spec (.of R))} (x : Z ⟶ G.X) : (yonedaGrpObj G.X).obj (op Z) := x

/-- XIX 1.10: `𝔤^α`, for a homomorphism `j : D(M) ⟶ G` and a character `α ∈ M`. It is the set of `X ∈ 𝔤` with
`Ad(j(t)) X = α(t) X` for every point `t` of `D(M)` with values in every `Z` over `Spec R`; here `X` is restricted to `Z`, and
`α(t) = t(α) ∈ Γ(Z, 𝒪_Z)`. SGA takes a torus `T` of `G` and its characters. -/
noncomputable def weightSubgroup (α : M) : AddSubgroup (GroupLie G) where
  carrier := {X | ∀ (Z : Over (Spec (.of R))) (f : Z ⟶ base R) (t : Z ⟶ group R (MonoidAlgebra R M)),
    Lie.conj (asPoint (t ≫ j.hom.hom)) (Lie.dualRestrict f X) =
      toAlgHom t (MonoidAlgebra.single α 1) • Lie.dualRestrict f X}
  add_mem' {X Y} hX hY Z f t := by
    rw [map_add, map_add, hX Z f t, hY Z f t, smul_add]
  zero_mem' Z f t := by
    rw [map_zero, map_zero, smul_zero]
  neg_mem' {X} hX Z f t := by
    rw [map_neg, map_neg, hX Z f t, smul_neg]

/-- XIX 1.10: the roots of `G` with respect to `j : D(M) ⟶ G`, the nontrivial characters `α` with `𝔤^α ≠ 0`. -/
def groupRoots : Set M := {α | α ≠ 1 ∧ weightSubgroup j α ≠ ⊥}

variable {C : Type u} [CommRing C] [HopfAlgebra R C]

/-- The isomorphism of functors of points given by an isomorphism `G ≅ Spec C`. -/
noncomputable abbrev yonedaIsoSpec (eG : G ≅ specGrp R C) : yonedaGrpObj G.X ≅ yonedaGrpObj (group R C) :=
  yonedaGrp.mapIso eG

/-- The bijection `𝔤 ≃ Der_R(C, R)` (derivations at the unit) given by an isomorphism `G ≅ Spec C`. -/
noncomputable def lieTransport (eG : G ≅ specGrp R C) : GroupLie G ≃+ pointDerivations R C R :=
  ((Lie.mapEquiv (yonedaIsoSpec eG)).trans lieEquiv).toAddEquiv.trans
    (AffineLie.pointDerivationsBase _ (baseRingEquiv R))

lemma lieTransport_apply (eG : G ≅ specGrp R C) (X : GroupLie G) :
    lieTransport eG X = AffineLie.pointDerivationsBase _ (baseRingEquiv R)
      (lieEquiv (Lie.mapHom (yonedaIsoSpec eG).hom X)) := rfl

/-- XIX 1.10: under `𝔤 ≃ Der_R(C, R)`, SGA's `𝔤^α` is the weight space `HopfAdjoint.weightSpace ψ α` of the comodule `𝔤`, where
`ψ : C → R[M]` is the map of Hopf algebras of `j`. -/
theorem mem_weightSubgroup_iff (eG : G ≅ specGrp R C) (ψ : C →ₐc[R] MonoidAlgebra R M)
    (hψ : ∀ (Z : Over (Spec (.of R))) (t : Z ⟶ group R (MonoidAlgebra R M)),
      toAlgHom (t ≫ j.hom.hom ≫ eG.hom.hom.hom) = (toAlgHom t).comp (ψ : C →ₐ[R] MonoidAlgebra R M))
    (α : M) (X : GroupLie G) :
    X ∈ weightSubgroup j α ↔ lieTransport eG X ∈ weightSpace ψ α := by
  set D₀ := lieTransport eG X with hD₀
  -- the condition at `(Z, f, t)`, on derivations
  have key (Z : Over (Spec (.of R))) (f : Z ⟶ base R) (t : Z ⟶ group R (MonoidAlgebra R M)) :
      Lie.conj (asPoint (t ≫ j.hom.hom)) (Lie.dualRestrict f X) =
          toAlgHom t (MonoidAlgebra.single α 1) • Lie.dualRestrict f X ↔
        HopfAdjoint.conj ((toAlgHom t).comp (ψ : C →ₐ[R] MonoidAlgebra R M)) (Algebra.linearMap R _ ∘ₗ D₀.1) =
          toAlgHom t (MonoidAlgebra.single α 1) • (Algebra.linearMap R _ ∘ₗ D₀.1) := by
    have hinj : Function.Injective fun x : Lie (structureRing (Spec (.of R))) (yonedaGrpObj G.X) Z
        ((structureRing (Spec (.of R))).obj (op Z)) ↦ (lieEquiv (Lie.mapHom (yonedaIsoSpec eG).hom x)).1 :=
      Subtype.val_injective.comp (lieEquiv.injective.comp (Lie.mapEquiv (yonedaIsoSpec eG)).injective)
    have hpt : ((yonedaIsoSpec eG).hom.app (op Z)).hom (asPoint (t ≫ j.hom.hom)) =
        t ≫ j.hom.hom ≫ eG.hom.hom.hom := by
      rw [← Category.assoc]
      rfl
    rw [← hinj.eq_iff]
    rw [Lie.mapHom_conj, mapHom_smul, mapHom_dualRestrict, map_smul, Submodule.coe_smul, lieEquiv_conj, hpt, hψ Z t,
      lieEquiv_dualRestrict, resAlgHom_comp_pointDerivation, ← lieTransport_apply, ← hD₀]
  refine ⟨fun h ↦ ?_, fun h Z f t ↦ (key Z f t).2 ((mem_weightSpace_iff ψ α D₀).1 h _ (toAlgHom t))⟩
  -- test on the universal point of `D(M)`
  have e := (key _ (Over.homMk (group R (MonoidAlgebra R M)).hom (Category.comp_id _)) (𝟙 _)).1
    (h _ (Over.homMk (group R (MonoidAlgebra R M)).hom (Category.comp_id _)) (𝟙 _))
  rw [← comp_linearMap_comp (toAlgHom (𝟙 (group R (MonoidAlgebra R M)))) D₀.1, ← comp_conj] at e
  refine (mem_weightSpace ψ).2 (LinearMap.ext fun a ↦ toAlgHom_id_injective ?_)
  have e' := congr($e a)
  rw [LinearMap.smul_apply, smul_eq_mul, map_mul]
  rw [LinearMap.smul_apply, smul_eq_mul] at e'
  exact e'

/-- XIX 1.10.1, over a noetherian ring: if `G` is affine and of finite type, then `𝔤` is the direct sum of the `𝔤^α`
(`𝔤 = 𝔤^0 ⊕ ⨁_{α ∈ R} 𝔤^α`, since `𝔤^α = 0` for the other `α`), and there are finitely many roots. SGA takes a smooth connected
group over an algebraically closed field (not necessarily affine) and a torus of `G`. -/
theorem isInternal_weightSubgroup_and_finite [IsNoetherianRing R] [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
    [DecidableEq M] : DirectSum.IsInternal (weightSubgroup j) ∧ (groupRoots j).Finite := by
  obtain ⟨C, _, _, ⟨eG⟩⟩ := ExposeIX.exists_specGrp_iso G
  have : Algebra.FiniteType R C := finiteType_of_grpIso eG
  obtain ⟨ψ, hψ⟩ := exists_bialgHom_toAlgHom (j ≫ eG.hom)
  have hψ' (Z : Over (Spec (.of R))) (t : Z ⟶ group R (MonoidAlgebra R M)) :
      toAlgHom (t ≫ j.hom.hom ≫ eG.hom.hom.hom) = (toAlgHom t).comp (ψ : C →ₐ[R] MonoidAlgebra R M) :=
    hψ Z t
  have heq (α : M) : weightSubgroup j α = (weightSpace ψ α).toAddSubgroup.comap (lieTransport eG : GroupLie G →+ _) :=
    AddSubgroup.ext fun X ↦ mem_weightSubgroup_iff j eG ψ hψ' α X
  obtain ⟨hint, hfin⟩ := isInternal_weightSpace_and_finite_roots ψ
  refine ⟨?_, hfin.subset fun α hα ↦ ⟨hα.1, fun hbot ↦ hα.2 ?_⟩⟩
  · rw [show weightSubgroup j = fun α ↦ (weightSpace ψ α).toAddSubgroup.comap (lieTransport eG : GroupLie G →+ _) from
      funext heq]
    exact isInternal_comap (lieTransport eG) hint
  · rw [heq, eq_bot_iff]
    intro X hX
    have h1 : lieTransport eG X ∈ weightSpace ψ α := hX
    rw [hbot] at h1
    have h2 : lieTransport eG X = 0 := (Submodule.mem_bot R).1 h1
    exact (AddSubgroup.mem_bot).2 ((lieTransport eG).map_eq_zero_iff.1 h2)

end Transport

section Centralizer

variable {R : Type u} [CommRing R] {G : Grp (Over (Spec (.of R)))}

/-- The map from a scheme over `Spec R` to the base. -/
noncomputable abbrev toBase (Z : Over (Spec (.of R))) : Z ⟶ base R := Over.homMk Z.hom (Category.comp_id _)

lemma comp_toBase {Z Z' : Over (Spec (.of R))} (k : Z' ⟶ Z) : k ≫ toBase Z = toBase Z' :=
  Over.OverMorphism.ext (Over.w k)

/-- A subgroup of `G` over `Spec R`, as a subgroup functor of the points of `G`. -/
noncomputable def sectionsFunctor (K : SubgroupSections G (base R)) : SubgroupFunctor (yonedaGrpObj G.X) where
  obj U := K.carrier (toBase U.unop)
  map_mem {U V} f x hx := by
    have h := K.comp_mem (toBase U.unop) f.unop x hx
    rwa [comp_toBase] at h

/-- The centralizer of `K` (XII `centralizerSections`) is the centralizer of the subgroup functor `K` (I 2.3.3). -/
lemma mem_centralizerSections_iff (K : SubgroupSections G (base R)) {Z : Over (Spec (.of R))}
    (x : (yonedaGrpObj G.X).obj (op Z)) :
    x ∈ (ExposeXII.centralizerSections K).carrier (toBase Z) ↔ x ∈ (sectionsFunctor K).centralizer.obj (op Z) := by
  rw [SubgroupFunctor.mem_centralizer_obj]
  constructor
  · intro h V f y hy
    have h1 := h f.unop y (by rwa [comp_toBase])
    exact h1
  · intro h Z' k y hy
    rw [comp_toBase] at hy
    exact h k.op y hy

variable {M : Type u} [CommGroup M] (j : specGrp R (MonoidAlgebra R M) ⟶ G)

/-- XIX 1.10.2, `𝔤^0 = Lie(Centr_G(T))`: let `K` be a subgroup of `G` whose points are the points `j(t)` of the image of
`j : D(M) ⟶ G`. Then `X ∈ 𝔤` is in `𝔤^0` (the weight of the trivial character) iff it is in the Lie algebra of the centralizer
of `K`: its point `X ∈ G(Spec R[ε])` lies in `Centr_G(K)`. This is II 5.2.3 (ii) (SGA cites (i)). Over any ring, for any `G` and
any `j`; SGA takes a torus of a smooth connected group over an algebraically closed field. -/
theorem mem_weightSubgroup_one_iff (K : SubgroupSections G (base R))
    (hK : ∀ (Z : Over (Spec (.of R))) (x : Z ⟶ G.X), x ∈ K.carrier (toBase Z) ↔ ∃ t, t ≫ j.hom.hom = x) (X : GroupLie G) :
    X ∈ weightSubgroup j 1 ↔
      X.val ∈ (ExposeXII.centralizerSections K).carrier (toBase (dual (structureRing (Spec (.of R))) (base R))) := by
  refine Iff.trans ?_ (mem_centralizerSections_iff K (Z := dual (structureRing (Spec (.of R))) (base R)) X.val).symm
  refine Iff.trans ?_ (LieCentralizer.mem_centralizer_iff (sectionsFunctor K) X).symm
  change (∀ Z f t, _) ↔ _
  refine forall_congr' fun Z ↦ forall_congr' fun f ↦ ⟨fun h k hk ↦ ?_, fun h t ↦ ?_⟩
  · obtain ⟨t, ht⟩ := (hK Z k).1 hk
    have e : k = asPoint (t ≫ j.hom.hom) := ht.symm
    rw [e, h t, ← MonoidAlgebra.one_def, map_one, one_smul]
  · rw [← MonoidAlgebra.one_def, map_one, one_smul]
    exact h _ ((hK Z _).2 ⟨t, rfl⟩)

end Centralizer

section Torus

variable {k : Type u} [Field k] [IsAlgClosed k] {G : Grp (Over (Spec (.of k)))}

open Classical in
/-- XIX 1.10.1 and 1.10.2 in SGA's setting. Let `G` be an affine group of finite type over an algebraically closed field `k`
and `K` a torus of `G` (as in XII and XIX: a subgroup functor over `Spec k`). Then `K` is the image of a homomorphism
`j : D(ℤ ^ r) ⟶ G`, whose points are those of `K`; the characters of `K` are `ℤ ^ r`, and
* (1.10.1) `𝔤` is the direct sum of the `𝔤^α`, and there are finitely many roots;
* (1.10.2) `𝔤^0 = Lie(Centr_G(K))`.
SGA asks `G` to be smooth and connected, but not necessarily affine; smooth and connected are not needed here. -/
theorem exists_rootDecomposition [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom] (K : SubgroupSections G (base k))
    (hK : ExposeXII.IsTorusSubgroup K) :
    ∃ (r : ℕ) (j : specGrp k (MonoidAlgebra k (ExposeXII.TorusChar.{u} r)) ⟶ G),
      (∀ (Z : Over (Spec (.of k))) (x : Z ⟶ G.X), x ∈ K.carrier (toBase Z) ↔ ∃ t, t ≫ j.hom.hom = x) ∧
      DirectSum.IsInternal (weightSubgroup j) ∧ (groupRoots j).Finite ∧
      ∀ X : GroupLie G, X ∈ weightSubgroup j 1 ↔
        X.val ∈ (ExposeXII.centralizerSections K).carrier (toBase (dual (structureRing (Spec (.of k))) (base k))) := by
  obtain ⟨r, φ, rfl⟩ := ExposeXII.exists_torusSections hK
  let j₀ := ExposeX.homOfSections φ
  let j : specGrp k (MonoidAlgebra k (ExposeXII.TorusChar.{u} r)) ⟶ G := (diagonalizableGroupSpecIso k).inv ≫ j₀
  have hj (Z : Over (Spec (.of k))) (x : Z ⟶ G.X) :
      x ∈ (ExposeXI.imageSections φ).carrier (toBase Z) ↔ ∃ t, t ≫ j.hom.hom = x := by
    rw [ExposeXI.mem_imageSections]
    have e (y : Z ⟶ (diagonalizableGroup (Spec (.of k)) (ExposeXII.TorusChar.{u} r))) :
        φ.app (toBase Z) y = y ≫ j₀.hom.hom := by
      have h1 : toBase Z = CartesianMonoidalCategory.toUnit Z := CartesianMonoidalCategory.toUnit_unique _ _
      rw [h1]
      exact (ExposeX.comp_homOfSections φ y).symm
    constructor
    · rintro ⟨y, rfl⟩
      refine ⟨y ≫ (diagonalizableGroupSpecIso k).hom.hom.hom, ?_⟩
      rw [e]
      change _ ≫ ((diagonalizableGroupSpecIso k).inv.hom.hom ≫ j₀.hom.hom) = _
      rw [← Category.assoc, Category.assoc y, ← Grp.comp_hom_hom, Iso.hom_inv_id]
      rfl
    · rintro ⟨t, rfl⟩
      exact ⟨t ≫ (diagonalizableGroupSpecIso k).inv.hom.hom, by rw [e]; rfl⟩
  exact ⟨r, j, hj, (isInternal_weightSubgroup_and_finite j).1, (isInternal_weightSubgroup_and_finite j).2,
    mem_weightSubgroup_one_iff j _ hj⟩

end Torus

end SGA.SGA3.ExposeXIX
