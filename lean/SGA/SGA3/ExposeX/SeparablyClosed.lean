/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA3.ExposeX.HomDescent
import StacksFrontier.AlgebraicGeometry.Spaces.GeometricallyConnected

/-!
# Groups of multiplicative type over a separably closed field

* `isSplitBy_of_connected`: let `T ⟶ S` be faithfully flat and quasi-compact, with `T ×_S T` connected. If `H_T` is isomorphic to
  `D_T(M)`, then `H` is isomorphic to `D_S(M)`.
* `isDiagonalizable_of_isSepClosed`: a group of multiplicative type over a separably closed field is diagonalizable. (It need not
  be of finite type.)

## References

* SGA 3, Exposé X, 1.4. (SGA reduces first to a finite extension of the base field, and then removes the radicial part with
  IX 5.4.)
-/

universe u

open CategoryTheory Limits Opposite AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
open MonObj SGA.SGA3.ExposeVIII SGA.SGA3.ExposeIX GroupScheme

namespace SGA.SGA3.ExposeX

variable {S : Scheme.{u}} {H G : Grp (Over S)}

/-- A homomorphism over `S` whose sections over `T` are those of `u₀ : H_T ⟶ G_T` induces `u₀`. -/
lemma baseChange_map_homOfSections {T : Over S} (φ : HomSections H G (𝟙_ (Over S)))
    (u₀ : (GroupScheme.baseChange T.hom).obj H ⟶ (GroupScheme.baseChange T.hom).obj G)
    (hφ : φ.res (toUnit T) = sectionsOfHom u₀) : (GroupScheme.baseChange T.hom).map (homOfSections φ) = u₀ := by
  have key (u : H ⟶ G) {Z : Over S} (f : Z ⟶ T) (x : Z ⟶ H.X) :
      leftPoints H f x ≫ ((GroupScheme.baseChange T.hom).map u).hom.hom = leftPoints G f (x ≫ u.hom.hom) := by
    refine (GroupScheme.pointsMulEquiv T.hom G.X (overLeft f)).injective ?_
    refine (GroupScheme.pointsMulEquiv_comp_map T.hom u _).trans ?_
    refine (congrArg (· ≫ u.hom.hom) (MulEquiv.apply_symm_apply (GroupScheme.pointsMulEquiv T.hom H.X (overLeft f)) _)).trans ?_
    refine Eq.trans ?_ (MulEquiv.apply_symm_apply (GroupScheme.pointsMulEquiv T.hom G.X (overLeft f)) _).symm
    exact Category.assoc _ _ _
  refine Grp.hom_ext _ _ (yoneda.map_injective ?_)
  ext Z y
  let Z' : Over S := (Over.map T.hom).obj Z.unop
  let f : Z' ⟶ T := Over.homMk Z.unop.hom rfl
  let x : Z' ⟶ H.X := GroupScheme.pointsMulEquiv T.hom H.X Z.unop y
  have hy : leftPoints H f x = y := by
    refine (GroupScheme.pointsMulEquiv T.hom H.X Z.unop).injective ?_
    refine (MulEquiv.apply_symm_apply _ _).trans ?_
    ext1
    exact Category.id_comp (Over.Hom.left x)
  change y ≫ ((GroupScheme.baseChange T.hom).map (homOfSections φ)).hom.hom = y ≫ u₀.hom.hom
  rw [← hy]
  have h1 := congrArg (fun ψ : HomSections H G T ↦ ψ.app f x) hφ
  have h2 : x ≫ (homOfSections φ).hom.hom = (leftPoints G f).symm (leftPoints H f x ≫ u₀.hom.hom) := by
    refine (comp_homOfSections φ x).trans (Eq.trans ?_ h1)
    change φ.app (toUnit Z') x = φ.app (f ≫ toUnit T) x
    rw [toUnit_unique (toUnit Z') (f ≫ toUnit T)]
  refine (key (homOfSections φ) f x).trans ?_
  rw [h2]
  exact MulEquiv.apply_symm_apply _ _

/-- A homomorphism which becomes an isomorphism after a faithfully flat quasi-compact base change is an isomorphism. -/
lemma isIso_of_baseChange {T : Scheme.{u}} (f : T ⟶ S) [Flat f] [Surjective f] [QuasiCompact f] (u : H ⟶ G)
    [h : IsIso ((GroupScheme.baseChange f).map u)] : IsIso u := by
  have h1 : IsIso ((GroupScheme.baseChange f).map u).hom.hom :=
    inferInstanceAs (IsIso ((Grp.forget _).map ((GroupScheme.baseChange f).map u)))
  have h2 : IsIso ((GroupScheme.baseChange f).map u).hom.hom.left :=
    inferInstanceAs (IsIso ((Over.forget _).map ((GroupScheme.baseChange f).map u).hom.hom))
  have h3 : IsIso u.hom.hom.left :=
    (baseChange_left_iff (P := MorphismProperty.isomorphisms Scheme.{u}) u f).mp h2
  have h4 : IsIso ((Over.forget S).map u.hom.hom) := h3
  have h5 : IsIso u.hom.hom := isIso_of_reflects_iso u.hom.hom (Over.forget S)
  exact inferInstanceAs (IsIso (Grp.mkIso' (asIso u.hom.hom)).hom)

/-- Let `T ⟶ S` be faithfully flat and quasi-compact, with `T ×_S T` connected. If `H_T` is isomorphic to `D_T(M)`, then `H` is
isomorphic to `D_S(M)`. -/
theorem isSplitBy_of_connected {T : Over S} [Flat T.hom] [Surjective T.hom] [QuasiCompact T.hom]
    [ConnectedSpace (T ⊗ T).left] {M : Type u} [CommGroup M] (hM : IsSplitBy ((GroupScheme.baseChange T.hom).obj H) M) :
    IsSplitBy H M := by
  obtain ⟨e⟩ := hM
  let D : Grp (Over S) := Grp.mk (diagonalizableGroup S M)
  let e' : (GroupScheme.baseChange T.hom).obj D ≅ Grp.mk (diagonalizableGroup T.left M) :=
    baseChangeDiagonalizableGroupIso T.hom
  let σ : HomSections H D T := sectionsOfHom (e.hom ≫ e'.inv)
  -- the two inverse images of `σ` on `T × T` are equal
  have hres {A B C : Over S} (f : B ⟶ A) (g : C ⟶ B) (φ : HomSections H D A) : (φ.res f).res g = φ.res (g ≫ f) :=
    HomSections.ext_app fun Z k x ↦ by
      rw [HomSections.res_app, HomSections.res_app, HomSections.res_app, Category.assoc]
  have hσ : σ.res (fst T T) = σ.res (snd T T) := by
    obtain ⟨ψ₁, hψ₁⟩ := (bijective_sectionsOfLocallyConstant e e' (fst T T)).2 (σ.res (fst T T))
    obtain ⟨ψ₂, hψ₂⟩ := (bijective_sectionsOfLocallyConstant e e' (fst T T)).2 (σ.res (snd T T))
    obtain ⟨t⟩ : Nonempty T.left := by
      obtain ⟨z⟩ := (inferInstance : Nonempty (T ⊗ T).left)
      exact ⟨(fst T T).left z⟩
    let δ : T ⟶ T ⊗ T := lift (𝟙 T) (𝟙 T)
    have hδ : (sectionsOfLocallyConstant e e' (fst T T) ψ₁).res δ = (sectionsOfLocallyConstant e e' (fst T T) ψ₂).res δ := by
      rw [hψ₁, hψ₂, hres, hres, lift_fst, lift_snd]
    have hcomp (ψ : M →* LocallyConstant (T ⊗ T).left M) : (sectionsOfLocallyConstant e e' (fst T T) ψ).res δ =
        sectionsOfLocallyConstant e e' (𝟙 T) ((LocallyConstant.comapMonoidHom ⟨δ.left, δ.left.continuous⟩).comp ψ) := by
      refine HomSections.ext_app fun Z f x ↦ ?_
      have e₁ : (f ≫ δ) ≫ fst T T = f ≫ 𝟙 T := by rw [Category.assoc, lift_fst]
      change (pointCharEquiv e' ((f ≫ δ) ≫ fst T T)).symm (charApp (characterFunctorHomSectionsEquiv S M M (op (T ⊗ T)) ψ)
        (f ≫ δ) (pointCharEquiv e ((f ≫ δ) ≫ fst T T) x)) = (pointCharEquiv e' (f ≫ 𝟙 T)).symm (charApp
          (characterFunctorHomSectionsEquiv S M M (op T) ((LocallyConstant.comapMonoidHom ⟨δ.left, δ.left.continuous⟩).comp ψ))
            f (pointCharEquiv e (f ≫ 𝟙 T) x))
      rw [e₁]
      refine congrArg _ (MonoidHom.ext fun n ↦ ?_)
      rw [charApp_equiv, charApp_equiv]
      rfl
    rw [hcomp, hcomp] at hδ
    have hψ := (bijective_sectionsOfLocallyConstant e e' (𝟙 T)).1 hδ
    have : ψ₁ = ψ₂ := MonoidHom.ext fun n ↦ LocallyConstant.ext fun z ↦ by
      have h1 : ψ₁ n (δ.left t) = ψ₂ n (δ.left t) := congr($(hψ) n t)
      rw [(ψ₁ n).apply_eq_of_preconnectedSpace z (δ.left t), (ψ₂ n).apply_eq_of_preconnectedSpace z (δ.left t), h1]
    rw [← hψ₁, ← hψ₂, this]
  have hσ' {Z : Over S} (k k' : Z ⟶ T) : σ.res k = σ.res k' := by
    have h1 := congrArg (HomSections.res (lift k k')) hσ
    rwa [hres, hres, lift_fst, lift_snd] at h1
  -- so `σ` comes from a homomorphism over `S`
  let R : Sieve (𝟙_ (Over S)) := Sieve.generate (Presieve.singleton (toUnit T))
  have hR : R ∈ SGA.SGA1.ExposeXI.fpqc S (𝟙_ (Over S)) := by
    have : Flat (toUnit T).left := inferInstanceAs (Flat T.hom)
    have : Surjective (toUnit T).left := inferInstanceAs (Surjective T.hom)
    have : QuasiCompact (toUnit T).left := inferInstanceAs (QuasiCompact T.hom)
    exact SGA.SGA1.ExposeXI.generate_singleton_mem_fpqc (toUnit T)
  have hfac {Z : Over S} {f : Z ⟶ 𝟙_ (Over S)} (hf : R f) : Nonempty (Z ⟶ T) := by
    obtain ⟨W, h, g, hg, -⟩ := hf
    cases hg
    exact ⟨h⟩
  obtain ⟨φ, hφ⟩ := HomSections.exists_glue R hR (fun Z f hf ↦ σ.res (hfac hf).some) fun Z Z' f hf g ↦ by
    rw [hres]
    exact hσ' _ _
  have hT : R (toUnit T) := ⟨T, 𝟙 T, toUnit T, Presieve.singleton.mk, Category.id_comp _⟩
  have hφT : φ.res (toUnit T) = σ := by
    rw [hφ (toUnit T) hT, hσ' _ (𝟙 T)]
    exact HomSections.ext_app fun Z k x ↦ by rw [HomSections.res_app, Category.comp_id]
  have hu := baseChange_map_homOfSections φ (e.hom ≫ e'.inv) hφT
  have : IsIso ((GroupScheme.baseChange T.hom).map (homOfSections φ)) := by
    rw [hu]
    infer_instance
  have := isIso_of_baseChange T.hom (homOfSections φ)
  exact ⟨asIso (homOfSections φ)⟩

/-- Over a separably closed field, a group which is isomorphic to `D(M)` over an extension is isomorphic to `D(M)`. -/
theorem isSplitBy_of_isSepClosed {k : Type u} [Field k] [IsSepClosed k] {H : Grp (Over (Spec (.of k)))} {K : Type u} [Field K]
    (f : Spec (.of K) ⟶ Spec (.of k)) {M : Type u} [CommGroup M] (hM : IsSplitBy ((GroupScheme.baseChange f).obj H) M) :
    IsSplitBy H M := by
  let φ : k →+* K := (Spec.preimage f).hom
  let : Algebra k K := φ.toAlgebra
  have hf : f = Spec.map (CommRingCat.ofHom (algebraMap k K)) := (Spec.map_preimage f).symm
  let T : Over (Spec (.of k)) := Over.mk f
  have h1 : Flat T.hom := by
    change Flat f
    rw [hf]
    exact Flat.SpecMap_iff.mpr (RingHom.Flat.of_isField (Field.toIsField _) _)
  have h2 : Surjective T.hom := ⟨fun x ↦ ⟨IsLocalRing.closedPoint K, Subsingleton.elim (α := PrimeSpectrum k) _ _⟩⟩
  have h3 : QuasiCompact T.hom := by
    change QuasiCompact f
    infer_instance
  have h4 : ConnectedSpace (T ⊗ T).left := by
    change ConnectedSpace (pullback f f : Scheme.{u})
    rw [hf]
    exact AlgebraicGeometry.Space.connectedSpace_pullback_spec_of_isSepClosed k K K
  exact isSplitBy_of_connected (T := T) hM

/-- A group of multiplicative type over a separably closed field is diagonalizable. -/
theorem isDiagonalizable_of_isSepClosed {k : Type u} [Field k] [IsSepClosed k] {H : Grp (Over (Spec (.of k)))}
    (hH : IsMultiplicativeType H) : IsDiagonalizable H := by
  obtain ⟨M, _, K, _, x, -, hM⟩ := hH.exists_hasType (IsLocalRing.closedPoint k)
  exact ⟨M, _, isSplitBy_of_isSepClosed x hM⟩

end SGA.SGA3.ExposeX
