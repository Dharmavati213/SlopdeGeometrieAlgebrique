/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeV.FundamentalGroupNormal
import SGA.SGA1.ExposeV.FundamentalGroupField
import SGA.SGA1.ExposeI.NormalCoveringsScheme

/-!
# SGA 1, Exposé V, 8.2: the fundamental group of a normal integral scheme

V.8.2: let `S` be a normal connected locally noetherian scheme, `K` its function field, `Ω` an
algebraically closed extension of `K`, defining geometric points `a'` of `Spec K` and `a` of `S`.
Then `π₁(Spec K, a') → π₁(S, a)` is surjective and, identifying `π₁(Spec K, a')` with the Galois
group of the separable closure `K̄` of `K` in `Ω` (V.8.1), its kernel corresponds to the compositum
of the finite subextensions of `K̄/K` unramified over `S`.

The files `NormalBase` and `FundamentalGroupNormal` prove this for `S = Spec R`, with the groups
defined on finite étale algebras, and `R` noetherian for the kernel. Here it is proved for an
arbitrary normal integral scheme `S` (no noetherian hypothesis), with `Ω` separably closed, for the
scheme-level groups `etaleFundamentalGroup`:

* `surjective_map_fromSpecStalk_genericPoint`: `π₁(Spec K, t) → π₁(S, a)` is surjective, for every
  geometric point `t` of `Spec K`. By V.6.9 (`autMap_surjective`) this means that the generic
  fibre of a connected étale covering `X` of `S` is connected
  (`FEt.isConnected_pullback_fromSpecStalk_genericPoint`): `X` is integral (I.10.1, Stacks 0BQL)
  and the generic fibre is a subspace of `X` containing its generic point
  (`connectedSpace_pullback_fromSpecStalk_genericPoint`).
* `maximalUnramifiedExtension S Ω`: the compositum `K^nr` of the finite subextensions `L` of
  `K̄/K` unramified over `S` in the sense of I.10.3 for schemes
  (`SGA.SGA1.ExposeI.IsUnramifiedOverScheme`: the normalization of `S` in `L` is unramified).
* `ker_map_fromSpecStalk_genericPoint_comp_eq`, `ker_galToEtaleFundamentalGroup`: the kernel of
  `Gal(K̄/K) ≃ π₁(Spec K, a') → π₁(S, a)` is the subgroup fixing `K^nr`, where the first map is
  V.8.1 in the form `etaleFundamentalGroupSpecPointEquivGal`.
* `isGalois_maximalUnramifiedExtension`, `etaleFundamentalGroupEquivGalMaximalUnramified`:
  `K^nr` is Galois over `K` and `π₁(S, a) ≃ₜ* Gal(K^nr/K)`, compatibly with the surjections from
  `Gal(K̄/K)` (`etaleFundamentalGroupEquivGalMaximalUnramified_apply`).

The proof of the kernel is the one of SGA: `σ ∈ Gal(K̄/K)` is in the kernel iff it fixes the values
of the `K`-algebra maps `B → Ω`, for `B` the finite étale `K`-algebra of the generic fibre of a
connected étale covering `X` of `S` (`etaleFundamentalGroup.map_eq_one_iff`,
`etaleFundamentalGroupSpecPointEquivGal_symm_hom_app_eq_id_iff`). The generic point of `X` gives a
map `B → K(X)` whose values generate `K(X)` (`FEt.exists_algHom_functionField`), and by I.10.3 for
schemes the fields `K(X)` are, up to isomorphism, the finite extensions of `K` unramified over `S`.
The action of `Gal(K̄/K)` is only used through finite étale algebras, never by evaluating
`FEt.fiberEquiv`.

For `S = Spec R` this is not formally compared with `genericPointMapKernelStatement`: there the
groups are automorphism groups of the fibre functor on finite étale `R`-algebras and `K` is
`FractionRing R`, here `K` is the local ring of `Spec R` at the generic point and "unramified
over `S`" is `IsUnramifiedOverScheme`, which for affine `S` is equivalent to the affine notion on
all nonempty affine opens (`SGA.SGA1.ExposeI.isUnramifiedOverScheme_iff_isUnramifiedOver`). The
statement here needs no noetherian hypothesis.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry PreGaloisCategory Opposite CommAlgCat

namespace SGA.SGA1.ExposeV

open SGA.SGA1.ExposeI

section GenericFibre

variable {X S : Scheme.{u}} [IsIntegral X] [IsIntegral S]

/-- The generic point `Spec K ⟶ S` of an integral scheme maps to the generic point. -/
private lemma fromSpecStalk_genericPoint_apply (x : Spec S.functionField) :
    S.fromSpecStalk (genericPoint S) x = genericPoint S := by
  have : Subsingleton (Spec S.functionField) :=
    inferInstanceAs (Subsingleton (PrimeSpectrum S.functionField))
  rw [Subsingleton.elim x (IsLocalRing.closedPoint _), Scheme.fromSpecStalk_closedPoint]

/-- V.8.2 (proof), I.10.1: the generic fibre `X ×_S Spec K` of a dominant morphism of integral
schemes `X ⟶ S` is connected (it is a subspace of `X` containing the generic point of `X`). -/
theorem connectedSpace_pullback_fromSpecStalk_genericPoint (f : X ⟶ S) [IsDominant f] :
    ConnectedSpace ↥(pullback f (S.fromSpecStalk (genericPoint S))) := by
  set j := S.fromSpecStalk (genericPoint S)
  have hemb : Topology.IsEmbedding (pullback.fst f j) := (pullback.fst f j).isEmbedding
  have hξ : genericPoint X ∈ Set.range (pullback.fst f j) := by
    rw [Scheme.Pullback.range_fst]
    obtain ⟨x⟩ : Nonempty (Spec S.functionField) :=
      inferInstanceAs (Nonempty (PrimeSpectrum S.functionField))
    exact ⟨x, (fromSpecStalk_genericPoint_apply x).trans (map_genericPoint_of_isDominant f).symm⟩
  have hpre : _root_.IsPreconnected (Set.range (pullback.fst f j)) :=
    isPreconnected_singleton.subset_closure (Set.singleton_subset_iff.mpr hξ)
      (by rw [genericPoint_spec X]; exact Set.subset_univ _)
  rw [← Set.image_univ, hemb.isInducing.isPreconnected_image] at hpre
  obtain ⟨y, -⟩ := hξ
  exact { toPreconnectedSpace := ⟨hpre⟩, toNonempty := ⟨y⟩ }

end GenericFibre

section Surjective

variable {S : Scheme.{u}} [IsIntegral S] [IsNormal S]

/-- A connected étale covering of a normal integral scheme is an integral scheme (Stacks 0BQL),
dominant over the base. -/
lemma FEt.isIntegral_and_isDominant_of_isConnected (X : FEt S) [IsConnected X] :
    ∃ (_ : IsIntegral X.left), IsDominant (X.hom : X.left ⟶ S) := by
  let f : X.left ⟶ S := X.hom
  have : ConnectedSpace X.left := FEt.connectedSpace_of_isConnected X
  have : IsFinite f := X.prop.1
  have : Etale f := X.prop.2
  have : IsIntegral X.left := isIntegral_of_isFinite_of_etale_of_connectedSpace f
  exact ⟨this, isDominant_of_etale f⟩

/-- V.8.2 (proof), I.10.1: the generic fibre `X ×_S Spec K` of a connected étale covering `X` of
a normal integral scheme `S` with function field `K` is connected. -/
theorem FEt.isConnected_pullback_fromSpecStalk_genericPoint (X : FEt S) [IsConnected X] :
    IsConnected ((FEt.pullback (S.fromSpecStalk (genericPoint S))).obj X) := by
  obtain ⟨_, _⟩ := FEt.isIntegral_and_isDominant_of_isConnected X
  let f : X.left ⟶ S := X.hom
  have : ConnectedSpace ((FEt.pullback (S.fromSpecStalk (genericPoint S))).obj X).left :=
    connectedSpace_pullback_fromSpecStalk_genericPoint f
  exact FEt.isConnected_of_connectedSpace _

/-- V.8.2 (first assertion): for a normal integral scheme `S` with function field `K` and a
geometric point `t` of `Spec K`, the homomorphism `π₁(Spec K, t) → π₁(S, a)` induced by the
generic point `Spec K ⟶ S` is surjective, where `a` is the image of `t`. SGA assumes `S` locally
noetherian, normal and connected (hence integral) and the geometric points with values in an
algebraically closed field; here `S` is any normal integral scheme and the geometric point has
values in a separably closed field `Ω`. -/
theorem surjective_map_fromSpecStalk_genericPoint (Ω : Type u) [Field Ω] [IsSepClosed Ω]
    (t : Spec (.of Ω) ⟶ Spec S.functionField) :
    Function.Surjective (etaleFundamentalGroup.map Ω (S.fromSpecStalk (genericPoint S)) t) :=
  autMap_surjective _ _ fun X _ ↦ FEt.isConnected_pullback_fromSpecStalk_genericPoint X

end Surjective

section Action

variable (k : Type u) [Field k] (Ω : Type u) [Field Ω] [IsSepClosed Ω] [Algebra k Ω]

/-- V.8.1 (complement): the element of `π₁(Spec k, a)` corresponding to `σ ∈ Gal(k̄/k)` acts
trivially on the fibre of an étale covering `Y` of `Spec k` iff `σ` fixes the values of all the
geometric points `B → Ω` of the finite étale `k`-algebra `B` of `Y`. -/
theorem etaleFundamentalGroupSpecPointEquivGal_symm_hom_app_eq_id_iff
    (σ : Gal(separableClosure k Ω/k)) (Y : FEt (Spec (CommRingCat.of k))) :
    ((etaleFundamentalGroupSpecPointEquivGal Ω k).symm σ).hom.app Y = 𝟙 _ ↔
      ∀ (y : ((specEquivalence (CommRingCat.of k)).inverse.obj Y).unop →ₐ[k] Ω)
        (b : ((specEquivalence (CommRingCat.of k)).inverse.obj Y).unop),
        σ ⟨y b, algHom_apply_mem_separableClosure k Ω y b⟩ =
          ⟨y b, algHom_apply_mem_separableClosure k Ω y b⟩ := by
  set τ' := (fundamentalGroupContinuousMulEquivGal k Ω).symm σ
  set A := (specEquivalence (CommRingCat.of k)).inverse.obj Y
  let c : (FEt.fiber Ω (specPoint (CommRingCat.of k) Ω)).obj Y ≅ (fiberFunctor k Ω).obj A :=
    (FEt.fiberSpecPointIso (CommRingCat.of k) Ω).app Y
  have h1 : ((etaleFundamentalGroupSpecPointEquivGal Ω k).symm σ).hom.app Y =
      c.hom ≫ τ'.hom.app A ≫ c.inv := rfl
  have h2 : c.hom ≫ τ'.hom.app A ≫ c.inv = 𝟙 _ ↔ τ'.hom.app A = 𝟙 _ := by
    constructor
    · intro h
      calc τ'.hom.app A = c.inv ≫ (c.hom ≫ τ'.hom.app A ≫ c.inv) ≫ c.hom := by simp
        _ = 𝟙 _ := by rw [h]; simp
    · intro h
      rw [h]
      simp
  rw [h1, h2]
  constructor
  · intro h y b
    have h3 := fundamentalGroupContinuousMulEquivGal_symm_hom_app k Ω σ A y
    rw [h] at h3
    have h4 := congrArg (fun f : A.unop →ₐ[k] Ω ↦ f b) h3
    exact Subtype.ext h4.symm
  · intro h
    ext y : 1
    refine (fundamentalGroupContinuousMulEquivGal_symm_hom_app k Ω σ _ y).trans ?_
    ext z
    exact congrArg Subtype.val (h y z)

end Action

section Points

variable (R : CommRingCat.{u}) (E : Type u) [Field E] [Algebra R E]

/-- The geometric point of `Spec A` defined by an algebra map `y : A → E` is `Spec y`. -/
lemma specGeometricPointsEquiv_symm_left (A : FiniteEtale.{u} R) (y : A →ₐ[R] E) :
    ((specGeometricPointsEquiv R E A).symm y).left =
      Spec.map (CommRingCat.ofHom (y : A →+* E)) :=
  rfl

/-- The `R`-algebra map `B → E` defined by a point `Spec E ⟶ Y` over `Spec R` of an étale
covering `Y` of `Spec R`, where `B` is the finite étale `R`-algebra of `Y`. -/
noncomputable def FEt.pointAlgHom (Y : FEt (Spec R)) (q : Spec (CommRingCat.of E) ⟶ Y.left)
    (hq : q ≫ Y.hom = specPoint R E) :
    ((specEquivalence R).inverse.obj Y).unop →ₐ[R] E :=
  specGeometricPointsEquiv R E ((specEquivalence R).inverse.obj Y).unop
    ((geometricPoints (specPoint R E)).map ((specEquivalence R).counitIso.inv.app Y)
      (Over.homMk q hq))

/-- `Spec` of the algebra map of a point `q` is `q`, transported to the spectrum of the algebra of
`Y`. -/
lemma FEt.SpecMap_pointAlgHom (Y : FEt (Spec R)) (q : Spec (CommRingCat.of E) ⟶ Y.left)
    (hq : q ≫ Y.hom = specPoint R E) :
    Spec.map (CommRingCat.ofHom (FEt.pointAlgHom R E Y q hq :
      ((specEquivalence R).inverse.obj Y).unop →+* E)) =
      q ≫ ((specEquivalence R).counitIso.inv.app Y).left :=
  (specGeometricPointsEquiv_symm_left R E _ _).symm.trans
    (congrArg (fun a ↦ Over.Hom.left a) ((specGeometricPointsEquiv R E
      ((specEquivalence R).inverse.obj Y).unop).symm_apply_apply _))

/-- The values of the algebra map of a point `q : Spec E ⟶ Y` contain the values at `q` of the
global sections of `Y`. -/
lemma FEt.exists_pointAlgHom_eq (Y : FEt (Spec R)) (q : Spec (CommRingCat.of E) ⟶ Y.left)
    (hq : q ≫ Y.hom = specPoint R E) (s : Γ(Y.left, ⊤)) :
    ∃ b, FEt.pointAlgHom R E Y q hq b = (Scheme.ΓSpecIso (CommRingCat.of E)).hom (q.appTop s) := by
  let B : CommRingCat.{u} := CommRingCat.of ((specEquivalence R).inverse.obj Y).unop
  let ψ := (specEquivalence R).counitIso.app Y
  let ψh : Spec B ⟶ Y.left := ψ.hom.left
  let ψi : Y.left ⟶ Spec B := ψ.inv.left
  have hψ : ψi ≫ ψh = 𝟙 Y.left := congrArg (fun m ↦ m.left) ψ.inv_hom_id
  let y : B ⟶ CommRingCat.of E := CommRingCat.ofHom (FEt.pointAlgHom R E Y q hq :
      ((specEquivalence R).inverse.obj Y).unop →+* E)
  have H : Spec.map y = q ≫ ψi := FEt.SpecMap_pointAlgHom R E Y q hq
  have nat := Scheme.ΓSpecIso_naturality y
  refine ⟨(Scheme.ΓSpecIso B).hom (ψh.appTop s), ?_⟩
  have h1 : ψh.appTop ≫ (Spec.map y).appTop = q.appTop := by
    rw [H, Scheme.Hom.comp_appTop, ← Scheme.Hom.comp_appTop_assoc, hψ]
    simp
  calc FEt.pointAlgHom R E Y q hq ((Scheme.ΓSpecIso B).hom (ψh.appTop s))
      = (ψh.appTop ≫ (Scheme.ΓSpecIso B).hom ≫ y) s := rfl
    _ = (Scheme.ΓSpecIso (CommRingCat.of E)).hom (q.appTop s) := by
      rw [← nat, ← Category.assoc, h1]
      rfl

end Points

section FunctionFieldValues

variable {X S : Scheme.{u}} [IsIntegral X] [IsIntegral S] (f : X ⟶ S) [IsDominant f]
  [IsAffineHom f]

/-- V.8.2 (proof): let `f : X ⟶ S` be an affine dominant morphism of integral schemes, `Y` an
étale covering of `Spec K(S)` with a morphism `p : Y ⟶ X` over `S` (in the application, the
generic fibre of `X`) and `q : Spec K(X) ⟶ Y` a `K(S)`-point lifting the generic point of `X`.
Then every element of `K(X)` is a quotient of two values of the algebra map `B → K(X)` of `q`,
`B` the finite étale `K(S)`-algebra of `Y`: the sections of `X` over the inverse image of an
affine open of `S` restrict to global sections of `Y`. -/
lemma FEt.exists_pointAlgHom_div_eq (Y : FEt (Spec S.functionField)) (p : Y.left ⟶ X)
    (hp : p ≫ f = Y.hom ≫ S.fromSpecStalk (genericPoint S))
    (q : Spec X.functionField ⟶ Y.left) (hqp : q ≫ p = X.fromSpecStalk (genericPoint X))
    (hq : q ≫ Y.hom = Spec.map (functionFieldMap f)) (k : X.functionField) :
    letI := functionFieldAlgebra f
    ∃ b₁ b₂, k = FEt.pointAlgHom S.functionField X.functionField Y q hq b₁ /
      FEt.pointAlgHom S.functionField X.functionField Y q hq b₂ := by
  let := functionFieldAlgebra f
  obtain ⟨_, ⟨W, hW, rfl⟩, hηW, -⟩ := S.isBasis_affineOpens.exists_subset_of_mem_open
    (Set.mem_univ (genericPoint S)) isOpen_univ
  have hξU : genericPoint X ∈ f ⁻¹ᵁ W := by
    change f (genericPoint X) ∈ W
    rwa [map_genericPoint_of_isDominant f]
  have : Nonempty (f ⁻¹ᵁ W) := ⟨⟨_, hξU⟩⟩
  have hU : IsAffineOpen (f ⁻¹ᵁ W) := hW.preimage f
  have := functionField_isFractionRing_of_isAffineOpen X (f ⁻¹ᵁ W) hU
  have hle : ⊤ ≤ p ⁻¹ᵁ (f ⁻¹ᵁ W) := by
    intro y _
    change f (p y) ∈ W
    have h : f (p y) = S.fromSpecStalk (genericPoint S) (Y.hom y) := by
      rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply]
      exact congrArg (fun m : Y.left ⟶ S ↦ m y) hp
    rw [h, fromSpecStalk_genericPoint_apply]
    exact hηW
  have h3 : ∀ (m : Spec X.functionField ⟶ X)
      (_ : m = Spec.map (𝟙 _) ≫ X.fromSpecStalk (genericPoint X)) (e : ⊤ ≤ m ⁻¹ᵁ (f ⁻¹ᵁ W)),
      m.appLE (f ⁻¹ᵁ W) ⊤ e ≫ (Scheme.ΓSpecIso _).hom =
        X.presheaf.germ (f ⁻¹ᵁ W) (genericPoint X) hξU := by
    rintro m rfl e
    rw [SpecMap_comp_fromSpecStalk_appLE (𝟙 _) (f ⁻¹ᵁ W) hξU e, Category.comp_id]
  have hm : q ≫ p = Spec.map (𝟙 _) ≫ X.fromSpecStalk (genericPoint X) := by
    rw [Spec.map_id, Category.id_comp, hqp]
  have hq' : q.appLE ⊤ ⊤ le_top = q.appTop := by
    simp only [Scheme.Hom.appLE, Scheme.Hom.appTop]
    exact Category.comp_id _
  have key (c : Γ(X, f ⁻¹ᵁ W)) :
      ∃ b, FEt.pointAlgHom S.functionField X.functionField Y q hq b =
        algebraMap Γ(X, f ⁻¹ᵁ W) X.functionField c := by
    obtain ⟨b, hb⟩ := FEt.exists_pointAlgHom_eq S.functionField X.functionField Y q hq
      (p.appLE (f ⁻¹ᵁ W) ⊤ hle c)
    refine ⟨b, hb.trans ?_⟩
    have h4 := Scheme.Hom.appLE_comp_appLE q p (f ⁻¹ᵁ W) ⊤ ⊤ hle le_top
    rw [hq'] at h4
    have h5 := h3 (q ≫ p) hm
      (le_top.trans ((TopologicalSpace.Opens.map q.base).map (homOfLE hle)).le)
    rw [← h4, Category.assoc] at h5
    exact congr($h5 c)
  obtain ⟨a, b, -, hab⟩ := IsFractionRing.div_surjective (A := Γ(X, f ⁻¹ᵁ W)) k
  obtain ⟨b₁, h₁⟩ := key a
  obtain ⟨b₂, h₂⟩ := key b
  exact ⟨b₁, b₂, by rw [h₁, h₂, hab]⟩

end FunctionFieldValues

section Kernel

/-- V.6.3: an element of `π₁(T, t)` maps to `1` in `π₁(S, f(t))` iff it acts trivially on the
fibres of the inverse images of the connected étale coverings of `S`. -/
lemma etaleFundamentalGroup.map_eq_one_iff {T S : Scheme.{u}} [ConnectedSpace S] (Ω : Type u)
    [Field Ω] [IsSepClosed Ω] (f : T ⟶ S) (t : Spec (CommRingCat.of Ω) ⟶ T)
    (τ : etaleFundamentalGroup Ω t) :
    etaleFundamentalGroup.map Ω f t τ = 1 ↔
      ∀ X : FEt S, IsConnected X → τ.hom.app ((FEt.pullback f).obj X) = 𝟙 _ := by
  refine ⟨fun h X _ ↦ etaleFundamentalGroup.hom_app_pullback_eq_id Ω f t τ h X, fun h ↦ ?_⟩
  apply Iso.ext
  ext Z z
  obtain ⟨Y, i, y, rfl, hY, -⟩ := fiber_in_connected_component (FEt.fiber Ω (t ≫ f)) Z z
  have hY' : (etaleFundamentalGroup.map Ω f t τ).hom.app Y = 𝟙 _ := by
    simp only [etaleFundamentalGroup.map, autMap_hom_app, h Y hY]
    simp
  exact (mulAction_naturality (FEt.fiber Ω (t ≫ f)) (etaleFundamentalGroup.map Ω f t τ) i y).trans
    (congrArg ((FEt.fiber Ω (t ≫ f)).map i) (ConcreteCategory.congr_hom hY' y))

variable (S : Scheme.{u}) [IsIntegral S]

/-- Being unramified over a normal integral scheme only depends on the extension of the function
field up to isomorphism. -/
private lemma isUnramifiedOverScheme_of_algEquiv [IsNormal S] {L L' : Type u} [Field L] [Field L']
    [Algebra S.functionField L] [Algebra S.functionField L'] (e : L ≃ₐ[S.functionField] L')
    (h : IsUnramifiedOverScheme S L) : IsUnramifiedOverScheme S L' := by
  rw [isUnramifiedOverScheme_iff_isUnramifiedOver] at h ⊢
  intro W hW _
  let := ((algebraMap S.functionField L).comp (S.germToFunctionField W).hom).toAlgebra
  let := ((algebraMap S.functionField L').comp (S.germToFunctionField W).hom).toAlgebra
  have h' : Algebra.Etale Γ(S, W) (integralClosure Γ(S, W) L) := h W hW
  let e' : L ≃ₐ[Γ(S, W)] L' := { e.toRingEquiv with commutes' := fun a ↦ e.commutes _ }
  exact Algebra.Etale.of_equiv e'.mapIntegralClosure

variable (Ω : Type u) [Field Ω] [Algebra S.functionField Ω]

/-- V.8.2: the maximal extension `K^nr` of the function field `K` of the integral scheme `S`
which is unramified over `S`, inside the separable closure `K̄` of `K` in `Ω`: the compositum of
the finite subextensions `L` of `K̄/K` such that the normalization of `S` in `L` is unramified
over `S` (`SGA.SGA1.ExposeI.IsUnramifiedOverScheme`). -/
noncomputable def maximalUnramifiedExtension :
    IntermediateField S.functionField (separableClosure S.functionField Ω) :=
  ⨆ (L : IntermediateField S.functionField (separableClosure S.functionField Ω))
    (_ : FiniteDimensional S.functionField L ∧ IsUnramifiedOverScheme S L), L

variable {S} in
/-- V.8.2 (proof), I.10.3: for a connected étale covering `X` of the normal integral scheme `S`
(an integral scheme), the generic point of `X` defines a `K`-algebra map `ι : B → K(X)`, where
`B` is the finite étale `K`-algebra of the generic fibre of `X`, and every element of `K(X)` is a
quotient of two values of `ι`. (In fact `ι` is an isomorphism; this is not needed.) -/
lemma FEt.exists_algHom_functionField (X : FEt S) (f : X.left ⟶ S) (hf : f = X.hom)
    [IsIntegral X.left] [IsDominant f] [IsAffineHom f] :
    letI := functionFieldAlgebra f
    ∃ ι : ((specEquivalence S.functionField).inverse.obj
        ((FEt.pullback (S.fromSpecStalk (genericPoint S))).obj X)).unop →ₐ[S.functionField]
          X.left.functionField, ∀ k, ∃ b₁ b₂, k = ι b₁ / ι b₂ := by
  let := functionFieldAlgebra f
  let j := S.fromSpecStalk (genericPoint S)
  let Y := (FEt.pullback j).obj X
  let q : Spec X.left.functionField ⟶ Y.left :=
    pullback.lift (X.left.fromSpecStalk (genericPoint X.left)) (Spec.map (functionFieldMap f))
      (by rw [← hf]; exact (SpecMap_functionFieldMap_fromSpecStalk f).symm)
  have hq : q ≫ Y.hom = Spec.map (functionFieldMap f) := pullback.lift_snd _ _ _
  exact ⟨FEt.pointAlgHom S.functionField X.left.functionField Y q hq, fun k ↦
    FEt.exists_pointAlgHom_div_eq f Y (pullback.fst X.hom j)
      (by rw [hf]; exact pullback.condition) q (pullback.lift_fst _ _ _) hq k⟩

variable [IsNormal S] [IsSepClosed Ω]

local notation "K" => CommRingCat.carrier (Scheme.functionField S)
local notation "Ksep" => separableClosure (CommRingCat.carrier (Scheme.functionField S)) Ω

/-- V.8.2 (proof), I.10.3: the values of a geometric point of the generic fibre of a connected
étale covering of `S` lie in a finite extension of `K` in `K̄` unramified over `S`. -/
lemma FEt.exists_isUnramifiedOverScheme_of_algHom (X : FEt S) [IsConnected X]
    (y : ((specEquivalence S.functionField).inverse.obj
      ((FEt.pullback (S.fromSpecStalk (genericPoint S))).obj X)).unop →ₐ[K] Ω)
    (b : ((specEquivalence S.functionField).inverse.obj
      ((FEt.pullback (S.fromSpecStalk (genericPoint S))).obj X)).unop) :
    ∃ L : IntermediateField K Ksep, (FiniteDimensional K L ∧ IsUnramifiedOverScheme S L) ∧
      (⟨y b, algHom_apply_mem_separableClosure K Ω y b⟩ : Ksep) ∈ L := by
  obtain ⟨_, _⟩ := FEt.isIntegral_and_isDominant_of_isConnected X
  let f : X.left ⟶ S := X.hom
  have : IsFinite f := X.prop.1
  have : Etale f := X.prop.2
  let := functionFieldAlgebra f
  obtain ⟨hfin, hsep⟩ := finite_and_isSeparable_functionField f
  obtain ⟨ι, -⟩ := FEt.exists_algHom_functionField X f rfl
  let Y := (FEt.pullback (S.fromSpecStalk (genericPoint S))).obj X
  let z₀ : X.left.functionField →ₐ[K] Ksep := IsSepClosed.lift
  have : IsConnected Y := FEt.isConnected_pullback_fromSpecStalk_genericPoint X
  have : IsConnected ((specEquivalence S.functionField).inverse.obj Y) :=
    isConnected_functor_obj (specEquivalence S.functionField).symm Y
  have := isPretransitive_of_isConnected K Ksep ((specEquivalence S.functionField).inverse.obj Y)
  let y' : ((specEquivalence S.functionField).inverse.obj Y).unop →ₐ[K] Ksep :=
    y.codRestrict (separableClosure K Ω).toSubalgebra (algHom_apply_mem_separableClosure K Ω y)
  obtain ⟨ρ, hρ⟩ := this.exists_smul_eq (z₀.comp ι) y'
  let w : X.left.functionField →ₐ[K] Ksep := ρ.toAlgHom.comp z₀
  let ew : X.left.functionField ≃ₐ[K] w.fieldRange :=
    AlgEquiv.ofBijective (w.codRestrict w.fieldRange.toSubalgebra fun x ↦ ⟨x, rfl⟩)
      ⟨fun a b h ↦ w.injective (congrArg Subtype.val h), fun ⟨_, a, rfl⟩ ↦ ⟨a, rfl⟩⟩
  refine ⟨w.fieldRange, ⟨?_, ?_⟩, ?_⟩
  · exact Module.Finite.equiv ew.toLinearEquiv
  · exact isUnramifiedOverScheme_of_algEquiv S ew
      (isUnramifiedOverScheme_functionField_of_isFinite_of_etale f)
  · have h : w (ι b) = y' b := congrArg (fun g ↦ fiberToAlgHom K Ksep g b) hρ
    exact ⟨ι b, h⟩

omit [IsSepClosed Ω] in
/-- V.8.2 (proof), I.10.3: a finite extension `L` of `K` in `K̄` unramified over `S` is fixed
by the elements of `Gal(K̄/K)` which fix the values of the geometric points of the generic fibre of
the normalization of `S` in `L` (an étale covering of `S` with function field `L`). -/
lemma exists_isConnected_of_isUnramifiedOverScheme (L : IntermediateField K Ksep)
    [FiniteDimensional K L] (hL : IsUnramifiedOverScheme S L) :
    ∃ (X : FEt S) (_ : IsConnected X), ∀ σ : Gal(Ksep/K),
      (∀ (y : ((specEquivalence S.functionField).inverse.obj
          ((FEt.pullback (S.fromSpecStalk (genericPoint S))).obj X)).unop →ₐ[K] Ω) b,
        σ ⟨y b, algHom_apply_mem_separableClosure K Ω y b⟩ =
          ⟨y b, algHom_apply_mem_separableClosure K Ω y b⟩) → σ ∈ L.fixingSubgroup := by
  obtain ⟨hfin, het, ⟨e⟩⟩ := finite_etale_normalization_of_isUnramifiedOverScheme hL
  let g := (fromSpecFunctionFieldExtension S L).fromNormalization
  let X : FEt S := MorphismProperty.Over.mk ⊤ g ⟨hfin, het⟩
  have : ConnectedSpace X.left :=
    inferInstanceAs (ConnectedSpace (fromSpecFunctionFieldExtension S L).normalization)
  have hX : IsConnected X := FEt.isConnected_of_connectedSpace X
  have : IsIntegral X.left :=
    inferInstanceAs (IsIntegral (fromSpecFunctionFieldExtension S L).normalization)
  have : IsFinite g := hfin
  have : @IsDominant X.left S g :=
    inferInstanceAs (IsDominant (fromSpecFunctionFieldExtension S L).fromNormalization)
  have : @IsAffineHom X.left S g := inferInstanceAs (IsAffineHom g)
  let := functionFieldAlgebra g
  obtain ⟨ι, hι⟩ := FEt.exists_algHom_functionField X g rfl
  refine ⟨X, hX, fun σ hσ ↦ ?_⟩
  let z : (fromSpecFunctionFieldExtension S L).normalization.functionField →ₐ[K] Ksep :=
    L.val.comp e.toAlgHom
  have hfix (b) : σ (z (ι b)) = z (ι b) := hσ ((separableClosure K Ω).val.comp (z.comp ι)) b
  rw [IntermediateField.mem_fixingSubgroup_iff]
  intro l hl
  obtain ⟨b₁, b₂, hb⟩ := hι (e.symm ⟨l, hl⟩)
  have h0 : z (e.symm ⟨l, hl⟩) = l := congrArg Subtype.val (e.apply_symm_apply ⟨l, hl⟩)
  have h1 : z (e.symm ⟨l, hl⟩) = z (ι b₁ / ι b₂) := congrArg z hb
  have h2 : z (ι b₁ / ι b₂) = z (ι b₁) / z (ι b₂) := map_div₀ z _ _
  have h : l = z (ι b₁) / z (ι b₂) := h0.symm.trans (h1.trans h2)
  calc σ l = σ (z (ι b₁) / z (ι b₂)) := congrArg σ h
    _ = σ (z (ι b₁)) / σ (z (ι b₂)) := map_div₀ σ _ _
    _ = z (ι b₁) / z (ι b₂) := congrArg₂ (· / ·) (hfix b₁) (hfix b₂)
    _ = l := h.symm

/-- V.8.2: the homomorphism `Gal(K̄/K) → π₁(S, a)` for an integral scheme `S` with function
field `K` and a separably closed extension `Ω` of `K`: the identification of `Gal(K̄/K)` with
`π₁(Spec K, a')` of V.8.1 (`K̄` the separable closure of `K` in `Ω`) followed by the homomorphism
induced by the generic point `Spec K ⟶ S`. -/
noncomputable def galToEtaleFundamentalGroup :
    Gal(Ksep/K) →* etaleFundamentalGroup Ω
      (specPoint S.functionField Ω ≫ S.fromSpecStalk (genericPoint S)) :=
  (etaleFundamentalGroup.map Ω (S.fromSpecStalk (genericPoint S))
    (specPoint S.functionField Ω)).comp
    (etaleFundamentalGroupSpecPointEquivGal Ω K).symm.toMonoidHom

omit [IsNormal S] in
/-- The homomorphism `Gal(K̄/K) → π₁(S, a)` is continuous. -/
lemma continuous_galToEtaleFundamentalGroup : Continuous (galToEtaleFundamentalGroup S Ω) :=
  (etaleFundamentalGroup.continuous_map Ω _ _).comp
    (etaleFundamentalGroupSpecPointEquivGal Ω K).symm.continuous

/-- V.8.2 (first assertion), in terms of the Galois group: for a normal integral scheme `S` with
function field `K`, the homomorphism `Gal(K̄/K) → π₁(S, a)` is surjective. -/
theorem surjective_galToEtaleFundamentalGroup :
    Function.Surjective (galToEtaleFundamentalGroup S Ω) :=
  (surjective_map_fromSpecStalk_genericPoint Ω _).comp
    (etaleFundamentalGroupSpecPointEquivGal Ω K).symm.surjective

/-- V.8.2 (second assertion): let `S` be a normal integral scheme with function field `K` and
`Ω` a separably closed extension of `K`, defining the geometric points `a'` of `Spec K` and `a` of
`S`. Identify `π₁(Spec K, a')` with the Galois group of the separable closure `K̄` of `K` in `Ω`
(V.8.1, `etaleFundamentalGroupSpecPointEquivGal`). Then the kernel of
`π₁(Spec K, a') → π₁(S, a)` is the subgroup fixing the compositum `K^nr` of the finite
subextensions of `K̄/K` unramified over `S` (`maximalUnramifiedExtension`). SGA assumes `S`
locally noetherian and `Ω` algebraically closed; neither is needed. -/
theorem ker_map_fromSpecStalk_genericPoint_comp_eq :
    ((etaleFundamentalGroup.map Ω (S.fromSpecStalk (genericPoint S))
        (specPoint S.functionField Ω)).comp
        (etaleFundamentalGroupSpecPointEquivGal Ω K).symm.toMonoidHom).ker =
      (maximalUnramifiedExtension S Ω).fixingSubgroup := by
  ext σ
  rw [maximalUnramifiedExtension, mem_fixingSubgroup_biSup_iff, MonoidHom.mem_ker]
  change etaleFundamentalGroup.map Ω _ _ ((etaleFundamentalGroupSpecPointEquivGal Ω K).symm σ) = 1
    ↔ _
  rw [etaleFundamentalGroup.map_eq_one_iff]
  constructor
  · rintro h L ⟨hfd, hur⟩
    obtain ⟨X, hX, hσ⟩ := exists_isConnected_of_isUnramifiedOverScheme S Ω L hur
    exact hσ σ ((etaleFundamentalGroupSpecPointEquivGal_symm_hom_app_eq_id_iff K Ω σ _).mp
      (h X hX))
  · intro h X hX
    rw [etaleFundamentalGroupSpecPointEquivGal_symm_hom_app_eq_id_iff]
    intro y b
    obtain ⟨L, hP, hmem⟩ := FEt.exists_isUnramifiedOverScheme_of_algHom S Ω X y b
    exact (IntermediateField.mem_fixingSubgroup_iff _ _).mp (h L hP) _ hmem

/-- V.8.2 (second assertion): the kernel of `Gal(K̄/K) → π₁(S, a)` is the subgroup fixing the
maximal extension `K^nr` of `K` in `K̄` unramified over `S`. -/
theorem ker_galToEtaleFundamentalGroup :
    (galToEtaleFundamentalGroup S Ω).ker = (maximalUnramifiedExtension S Ω).fixingSubgroup :=
  ker_map_fromSpecStalk_genericPoint_comp_eq S Ω

/-- V.8.2: the maximal extension `K^nr` of `K` in `K̄` unramified over the normal integral scheme
`S` is Galois over `K` (it is the fixed field of the kernel of `Gal(K̄/K) → π₁(S, a)`). SGA leaves
this implicit in "corresponds by Galois theory". -/
instance isGalois_maximalUnramifiedExtension : IsGalois K (maximalUnramifiedExtension S Ω) :=
  (InfiniteGalois.normal_iff_isGalois _).mp
    (ker_galToEtaleFundamentalGroup S Ω ▸ MonoidHom.normal_ker _)

/-- The group isomorphism underlying `etaleFundamentalGroupEquivGalMaximalUnramified`. -/
noncomputable def etaleFundamentalGroupMulEquivGalMaximalUnramified :
    etaleFundamentalGroup Ω (specPoint S.functionField Ω ≫ S.fromSpecStalk (genericPoint S)) ≃*
      Gal(maximalUnramifiedExtension S Ω/K) :=
  MulEquiv.ofBijective
    ((galToEtaleFundamentalGroup S Ω).liftOfSurjective
      (surjective_galToEtaleFundamentalGroup S Ω)
      ⟨AlgEquiv.restrictNormalHom (maximalUnramifiedExtension S Ω), by
        rw [ker_galToEtaleFundamentalGroup, IntermediateField.restrictNormalHom_ker]⟩)
    (by
      constructor
      · rw [injective_iff_map_eq_one]
        intro x hx
        obtain ⟨σ, rfl⟩ := surjective_galToEtaleFundamentalGroup S Ω x
        rw [MonoidHom.liftOfRightInverse_comp_apply] at hx
        rw [← MonoidHom.mem_ker, ker_galToEtaleFundamentalGroup,
          ← IntermediateField.restrictNormalHom_ker]
        exact hx
      · intro ρ
        obtain ⟨σ, rfl⟩ := AlgEquiv.restrictNormalHom_surjective Ksep ρ
        exact ⟨galToEtaleFundamentalGroup S Ω σ, MonoidHom.liftOfRightInverse_comp_apply _ _ _ _ _⟩)

/-- The isomorphism `π₁(S, a) ≃ Gal(K^nr/K)` is compatible with the maps from `Gal(K̄/K)`. -/
lemma etaleFundamentalGroupMulEquivGalMaximalUnramified_apply (σ : Gal(Ksep/K)) :
    etaleFundamentalGroupMulEquivGalMaximalUnramified S Ω (galToEtaleFundamentalGroup S Ω σ) =
      AlgEquiv.restrictNormalHom (maximalUnramifiedExtension S Ω) σ :=
  MonoidHom.liftOfRightInverse_comp_apply (galToEtaleFundamentalGroup S Ω) _
    (Function.rightInverse_surjInv (surjective_galToEtaleFundamentalGroup S Ω))
    ⟨AlgEquiv.restrictNormalHom (maximalUnramifiedExtension S Ω), by
      rw [ker_galToEtaleFundamentalGroup, IntermediateField.restrictNormalHom_ker]⟩ σ

/-- The isomorphism `π₁(S, a) ≃ Gal(K^nr/K)` is continuous: `Gal(K̄/K) → π₁(S, a)` is a quotient
map and the restriction `Gal(K̄/K) → Gal(K^nr/K)` is continuous. -/
lemma continuous_etaleFundamentalGroupMulEquivGalMaximalUnramified :
    Continuous (etaleFundamentalGroupMulEquivGalMaximalUnramified S Ω) := by
  have hq : Topology.IsQuotientMap (galToEtaleFundamentalGroup S Ω) :=
    (continuous_galToEtaleFundamentalGroup S Ω).isClosedMap.isQuotientMap
      (continuous_galToEtaleFundamentalGroup S Ω) (surjective_galToEtaleFundamentalGroup S Ω)
  rw [hq.continuous_iff]
  have h : ⇑(etaleFundamentalGroupMulEquivGalMaximalUnramified S Ω) ∘
      ⇑(galToEtaleFundamentalGroup S Ω) =
        ⇑(AlgEquiv.restrictNormalHom (F := K) (K₁ := Ksep) (maximalUnramifiedExtension S Ω)) :=
    funext (etaleFundamentalGroupMulEquivGalMaximalUnramified_apply S Ω)
  rw [h]
  exact InfiniteGalois.restrictNormalHom_continuous (maximalUnramifiedExtension S Ω)

/-- V.8.2 (the conclusion "by Galois theory"): for a normal integral scheme `S` with function
field `K` and a separably closed extension `Ω` of `K`, the fundamental group `π₁(S, a)` at the
geometric point `a : Spec Ω ⟶ Spec K ⟶ S` is isomorphic, as a topological group, to the Galois
group of the maximal extension `K^nr` of `K`, in the separable closure of `K` in `Ω`, which is
unramified over `S`. The isomorphism is characterized by
`etaleFundamentalGroupEquivGalMaximalUnramified_apply`: it is compatible with the surjections
from `Gal(K̄/K)`. SGA states only the surjectivity and the kernel, for `S` locally noetherian and
`Ω` algebraically closed. -/
noncomputable def etaleFundamentalGroupEquivGalMaximalUnramified :
    etaleFundamentalGroup Ω (specPoint S.functionField Ω ≫ S.fromSpecStalk (genericPoint S)) ≃ₜ*
      Gal(maximalUnramifiedExtension S Ω/K) :=
  { etaleFundamentalGroupMulEquivGalMaximalUnramified S Ω with
    continuous_toFun := continuous_etaleFundamentalGroupMulEquivGalMaximalUnramified S Ω
    continuous_invFun := Continuous.continuous_symm_of_equiv_compact_to_t2
      (f := (etaleFundamentalGroupMulEquivGalMaximalUnramified S Ω).toEquiv)
      (continuous_etaleFundamentalGroupMulEquivGalMaximalUnramified S Ω) }

/-- V.8.2: the isomorphism `π₁(S, a) ≃ Gal(K^nr/K)` carries the image of `σ ∈ Gal(K̄/K)` in
`π₁(S, a)` to the restriction of `σ` to `K^nr`. -/
theorem etaleFundamentalGroupEquivGalMaximalUnramified_apply (σ : Gal(Ksep/K)) :
    etaleFundamentalGroupEquivGalMaximalUnramified S Ω (galToEtaleFundamentalGroup S Ω σ) =
      AlgEquiv.restrictNormalHom (maximalUnramifiedExtension S Ω) σ :=
  etaleFundamentalGroupMulEquivGalMaximalUnramified_apply S Ω σ

end Kernel

end SGA.SGA1.ExposeV
