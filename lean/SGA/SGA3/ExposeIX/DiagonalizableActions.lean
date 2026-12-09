/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.CommAlg.DiagonalizableCoaction
import SGA.SGA3.ExposeIX.SubgroupLifting

/-!
# Actions of diagonalizable groups on affine schemes

Let `X = Spec B` be an affine scheme over `S = Spec R`, with an action of `D_S(M)`.

* `exists_coaction`: there is a coaction `φ : B → B[M]` such that the character `χ` of `M` sends the point `x : B → Γ(T)` to the point
  `b ↦ ∑ x(b_m) χ(m)`, where `φ b = ∑ b_m e_m`. So `B` is graded by `M` (I 4.7.3).
* `exists_act_of_isCoaction`: conversely, a coaction defines an action with this formula (I 4.7.3.1:
  actions of `D(M)` on `Spec B` are the gradings of the algebra `B` by `M`).
* `equivariant_iff_coaction`: an algebra map is equivariant iff it respects the coactions (the
  morphisms in I 4.7.3.1).
* `coactionEquivAct`: the bijection between coactions and actions (the objects in I 4.7.3.1).
* `act_eq_snd_of_affine`: if the action is trivial over `Spec (R / J)`, with `J` nilpotent, it is trivial (IX 3.8, the affine case).
* `act_eq_snd_of_affine_of_finiteType`: the same for `B` of finite type and `J` locally nilpotent, as in SGA.
-/

universe u

open CategoryTheory Limits Opposite AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
open MonObj SGA.SGA3.ExposeVIII GroupScheme SGA.SGA3.ExposeX

namespace SGA.SGA3.ExposeIX

/-- An action of the group scheme `G` on the scheme `X` over `S`. -/
structure IsAct {S : Scheme.{u}} {G : Grp (Over S)} {X : Over S} (act : G.X ⊗ X ⟶ X) : Prop where
  one : ∀ ⦃T : Over S⦄ (x : T ⟶ X), lift 1 x ≫ act = x
  mul : ∀ ⦃T : Over S⦄ (g g' : T ⟶ G.X) (x : T ⟶ X), lift g (lift g' x ≫ act) ≫ act = lift (g * g') x ≫ act

section Affine

variable {R B M : Type u} [CommRing R] [CommRing B] [Algebra R B] [CommGroup M]

/-- The spectrum of an `R`-algebra, over `Spec R`. -/
noncomputable abbrev specT (R C : Type u) [CommRing R] [CommRing C] [Algebra R C] : Over (Spec (.of R)) :=
  (Spec (.of C)).asOver (Spec (.of R))

variable (R) in
/-- The global functions on `Spec C`. -/
noncomputable def specΓ (C : Type u) [CommRing C] [Algebra R C] : C →+* Γ((specT R C).left, ⊤) := (Scheme.ΓSpecIso (.of C)).inv.hom

lemma specΓ_injective (C : Type u) [CommRing C] [Algebra R C] : Function.Injective (specΓ R C) := fun x y h ↦ by
  have e (z : C) : (Scheme.ΓSpecIso (.of C)).hom.hom (specΓ R C z) = z := congr(($((Scheme.ΓSpecIso (.of C)).inv_hom_id)).hom z)
  rw [← e x, h, e]

lemma exists_specΓ_eq (C : Type u) [CommRing C] [Algebra R C] (z : Γ((specT R C).left, ⊤)) : ∃ c, specΓ R C c = z :=
  ⟨(Scheme.ΓSpecIso (.of C)).hom.hom z, congr(($((Scheme.ΓSpecIso (.of C)).hom_inv_id)).hom z)⟩

lemma toRingHom_specMap (C : Type u) [CommRing C] [Algebra R C] (r : R) :
    Scheme.Hom.toRingHom (specT R C).hom r = specΓ R C (algebraMap R C r) := by
  have h := Scheme.Hom.toRingHom_comp_specMap (𝟙 (Spec (.of C))) (CommRingCat.ofHom (algebraMap R C))
  rw [Category.id_comp] at h
  refine congr($h r).trans ?_
  change Scheme.Hom.toRingHom (𝟙 (Spec (.of C))) (algebraMap R C r) = _
  simp [Scheme.Hom.toRingHom, specΓ]
  rfl

/-- The function on `T` defined by an element of `B` and a point of `Spec B`. -/
noncomputable def pr {T : Over (Spec (.of R))} (x : T ⟶ specT R B) : B →+* Γ(T.left, ⊤) := Scheme.Hom.toRingHom x.left

lemma pr_injective {T : Over (Spec (.of R))} {x y : T ⟶ specT R B} (h : pr x = pr y) : x = y :=
  Over.OverMorphism.ext (Scheme.Hom.toRingHom_injective h)

lemma pr_comp {T T' : Over (Spec (.of R))} (k : T' ⟶ T) (x : T ⟶ specT R B) : pr (k ≫ x) = k.left.appTop.hom.comp (pr x) :=
  Scheme.Hom.toRingHom_comp k.left x.left

lemma pr_algebraMap {T : Over (Spec (.of R))} (x : T ⟶ specT R B) (r : R) : pr x (algebraMap R B r) = Scheme.Hom.toRingHom T.hom r := by
  have h := Scheme.Hom.toRingHom_comp_specMap (A := .of B) x.left (CommRingCat.ofHom (algebraMap R B))
  have h1 : x.left ≫ Spec.map (CommRingCat.ofHom (algebraMap R B)) = T.hom := Over.w x
  exact (congr($h r)).symm.trans congr(Scheme.Hom.toRingHom $h1 r)

/-- The point of `Spec B` defined by a ring homomorphism. -/
noncomputable def ofRing {T : Over (Spec (.of R))} (θ : B →+* Γ(T.left, ⊤))
    (hθ : ∀ r, θ (algebraMap R B r) = Scheme.Hom.toRingHom T.hom r) : T ⟶ specT R B :=
  Over.homMk (T.left.toSpecΓ ≫ Spec.map (CommRingCat.ofHom θ)) (by
    refine Scheme.Hom.toRingHom_injective ?_
    refine (Scheme.Hom.toRingHom_comp_specMap (A := .of B) (T.left.toSpecΓ ≫ Spec.map (CommRingCat.ofHom θ))
      (CommRingCat.ofHom (algebraMap R B))).trans (RingHom.ext fun r ↦ ?_)
    rw [Scheme.Hom.toRingHom_toSpecΓ_comp]
    exact hθ r)

lemma pr_ofRing {T : Over (Spec (.of R))} (θ : B →+* Γ(T.left, ⊤)) (hθ) : pr (ofRing (R := R) (B := B) θ hθ) = θ :=
  Scheme.Hom.toRingHom_toSpecΓ_comp (CommRingCat.ofHom θ)

/-- The ring homomorphism from `B[M]` defined by a point of `Spec B` and a character. -/
noncomputable def evalHom {T : Over (Spec (.of R))} (g : T ⟶ diagonalizableGroup (Spec (.of R)) M) (x : T ⟶ specT R B) :
    MonoidAlgebra B M →+* Γ(T.left, ⊤) :=
  MonoidAlgebra.liftNCRingHom (pr x) ((Units.coeHom _).comp (diagonalizableGroupPoints T g)) fun _ _ ↦ .all _ _

lemma evalHom_single {T : Over (Spec (.of R))} (g : T ⟶ diagonalizableGroup (Spec (.of R)) M) (x : T ⟶ specT R B) (m : M) (b : B) :
    evalHom g x (MonoidAlgebra.single m b) = pr x b * diagonalizableGroupPoints T g m := by
  simp [evalHom, MonoidAlgebra.liftNCRingHom]

/-- The point of `D(M)` with values in `Spec C` defined by a character with values in `C`. -/
noncomputable def charPt {C : Type u} [CommRing C] [Algebra R C] (χ : M →* Cˣ) : specT R C ⟶ diagonalizableGroup (Spec (.of R)) M :=
  (diagonalizableGroupPoints (specT R C)).symm ((Units.map (specΓ R C : C →* _)).comp χ)

lemma charPt_apply {C : Type u} [CommRing C] [Algebra R C] (χ : M →* Cˣ) (m : M) :
    ((diagonalizableGroupPoints (specT R C) (charPt χ) m : Γ((specT R C).left, ⊤)ˣ) : Γ((specT R C).left, ⊤)) = specΓ R C (χ m) := by
  rw [charPt, MulEquiv.apply_symm_apply]
  rfl

/-- The point of `Spec B` with values in `Spec C` defined by an algebra homomorphism. -/
noncomputable def algPt {C : Type u} [CommRing C] [Algebra R C] (θ : B →ₐ[R] C) : specT R C ⟶ specT R B :=
  ofRing ((specΓ R C).comp (θ : B →+* C)) fun r ↦ by
    rw [toRingHom_specMap, RingHom.comp_apply, RingHom.coe_coe, AlgHom.commutes]

lemma pr_algPt {C : Type u} [CommRing C] [Algebra R C] (θ : B →ₐ[R] C) : pr (algPt θ) = (specΓ R C).comp (θ : B →+* C) := pr_ofRing _ _

variable {act : (Grp.mk (diagonalizableGroup (Spec (.of R)) M)).X ⊗ specT R B ⟶ specT R B}

/-- The universal character. -/
noncomputable def univChar (C : Type u) [CommRing C] (M : Type u) [CommGroup M] : M →* (MonoidAlgebra C M)ˣ :=
  MonoidHom.toHomUnits (MonoidAlgebra.of C M)

lemma univChar_apply (C : Type u) [CommRing C] (m : M) : ((univChar C M m : (MonoidAlgebra C M)ˣ) : MonoidAlgebra C M) =
    MonoidAlgebra.single m 1 := rfl

variable (act) in
/-- The value of an action at the universal point, as a ring homomorphism. -/
lemma exists_coactHom : ∃ φ : B →ₐ[R] MonoidAlgebra B M, ∀ ⦃T : Over (Spec (.of R))⦄ (g : T ⟶ diagonalizableGroup (Spec (.of R)) M)
    (x : T ⟶ specT R B), pr (lift g x ≫ act) = (evalHom g x).comp (φ : B →+* MonoidAlgebra B M) := by
  let C := MonoidAlgebra B M
  let g₀ : specT R C ⟶ diagonalizableGroup (Spec (.of R)) M := charPt (univChar B M)
  let x₀ : specT R C ⟶ specT R B := algPt (MonoidAlgebra.singleOneAlgHom : B →ₐ[R] C)
  let y₀ : specT R C ⟶ specT R B := lift g₀ x₀ ≫ act
  choose f hf using fun b ↦ exists_specΓ_eq C (pr y₀ b)
  let φ : B →ₐ[R] C :=
    { toFun := f
      map_one' := specΓ_injective (R := R) C (by rw [hf, map_one, map_one])
      map_mul' := fun a b ↦ specΓ_injective (R := R) C (by rw [hf, map_mul, map_mul, hf, hf])
      map_zero' := specΓ_injective (R := R) C (by rw [hf, map_zero, map_zero])
      map_add' := fun a b ↦ specΓ_injective (R := R) C (by rw [hf, map_add, map_add, hf, hf])
      commutes' := fun r ↦ specΓ_injective (R := R) C (by
        rw [hf, pr_algebraMap, toRingHom_specMap]) }
  refine ⟨φ, fun T g x ↦ ?_⟩
  -- the point `(g, x)` is the image of the universal point
  let t : T ⟶ specT R C := ofRing (evalHom g x) fun r ↦ by
    have e : algebraMap R C r = MonoidAlgebra.single 1 (algebraMap R B r) := rfl
    rw [e, evalHom_single, map_one, Units.val_one, _root_.mul_one, pr_algebraMap]
  have ht (c : C) : t.left.appTop.hom (specΓ R C c) = evalHom g x c := by
    have h1 := pr_ofRing (R := R) (B := C) (T := T) (evalHom g x) (by
      intro r
      have e : algebraMap R C r = MonoidAlgebra.single 1 (algebraMap R B r) := rfl
      rw [e, evalHom_single, map_one, Units.val_one, _root_.mul_one, pr_algebraMap])
    exact congr($h1 c)
  have hg : t ≫ g₀ = g := by
    refine (diagonalizableGroupPoints T).injective (MonoidHom.ext fun m ↦ Units.ext ?_)
    rw [diagonalizableGroupPoints_comp]
    change t.left.appTop.hom ((diagonalizableGroupPoints (specT R C) g₀ m : _ˣ) : _) = _
    rw [charPt_apply, ht, univChar_apply, evalHom_single, map_one, _root_.one_mul]
  have hx : t ≫ x₀ = x := by
    refine pr_injective (RingHom.ext fun b ↦ ?_)
    rw [pr_comp, pr_algPt]
    change t.left.appTop.hom (specΓ R C (MonoidAlgebra.single 1 b)) = _
    rw [ht, evalHom_single, map_one, Units.val_one, _root_.mul_one]
  have hy : lift g x ≫ act = t ≫ y₀ := by
    rw [← hg, ← hx, ← comp_lift, Category.assoc]
  refine RingHom.ext fun b ↦ ?_
  rw [hy, pr_comp, RingHom.comp_apply, ← hf b, ht]
  rfl

/-- I.4.7.3 for algebras: an action of `D(M)` on `Spec B` is given by a coaction of `R[M]` on `B`. -/
theorem exists_coaction (hact : IsAct act) : ∃ φ : B →ₐ[R] MonoidAlgebra B M, GradedTorsor.IsCoaction φ ∧
    ∀ ⦃T : Over (Spec (.of R))⦄ (g : T ⟶ diagonalizableGroup (Spec (.of R)) M) (x : T ⟶ specT R B),
      pr (lift g x ≫ act) = (evalHom g x).comp (φ : B →+* MonoidAlgebra B M) := by
  obtain ⟨φ, hφ⟩ := exists_coactHom act
  have heval {T : Over (Spec (.of R))} (g : T ⟶ diagonalizableGroup (Spec (.of R)) M) (x : T ⟶ specT R B) (c : MonoidAlgebra B M) :
      evalHom g x c = c.coeff.sum fun m b ↦ pr x b * diagonalizableGroupPoints T g m := by
    conv_lhs => rw [← MonoidAlgebra.sum_coeff_single c]
    rw [Finsupp.sum, map_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [evalHom_single]
  refine ⟨φ, ⟨fun b ↦ ?_, fun b n ↦ ?_⟩, hφ⟩
  · let x : specT R B ⟶ specT R B := algPt (AlgHom.id R B)
    have h1 := hφ (1 : specT R B ⟶ (Grp.mk (diagonalizableGroup (Spec (.of R)) M)).X) x
    rw [hact.one] at h1
    have h2 := congr($h1 b)
    rw [RingHom.comp_apply, heval, pr_algPt] at h2
    refine specΓ_injective (R := R) B (Eq.symm ?_)
    refine h2.trans ?_
    rw [Finsupp.sum, Finsupp.sum, map_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    have h3 : diagonalizableGroupPoints (specT R B) (1 : specT R B ⟶ diagonalizableGroup (Spec (.of R)) M) m = 1 := by
      rw [map_one]
      rfl
    have h4 : ((diagonalizableGroupPoints (specT R B) (1 : specT R B ⟶ diagonalizableGroup (Spec (.of R)) M) m : _ˣ) :
        Γ((specT R B).left, ⊤)) = 1 := by rw [h3]; rfl
    exact (congrArg (_ * ·) h4).trans (_root_.mul_one _)
  · let C := MonoidAlgebra B M
    let C₂ := MonoidAlgebra C M
    let x : specT R C₂ ⟶ specT R B := algPt ((MonoidAlgebra.singleOneAlgHom : C →ₐ[R] C₂).comp (MonoidAlgebra.singleOneAlgHom : B →ₐ[R] C))
    let χ : M →* C₂ˣ := univChar C M
    let χ' : M →* C₂ˣ := (Units.map (MonoidAlgebra.singleOneRingHom : C →+* C₂).toMonoidHom).comp (univChar B M)
    let g : specT R C₂ ⟶ (Grp.mk (diagonalizableGroup (Spec (.of R)) M)).X := charPt χ
    let g' : specT R C₂ ⟶ (Grp.mk (diagonalizableGroup (Spec (.of R)) M)).X := charPt χ'
    have hx (b : B) : pr x b = specΓ R C₂ (MonoidAlgebra.single 1 (MonoidAlgebra.single 1 b)) := congr($(pr_algPt ((MonoidAlgebra.singleOneAlgHom : C →ₐ[R] C₂).comp
      (MonoidAlgebra.singleOneAlgHom : B →ₐ[R] C))) b)
    have hg (m : M) : ((diagonalizableGroupPoints (specT R C₂) g m : _ˣ) : Γ((specT R C₂).left, ⊤)) =
      specΓ R C₂ (MonoidAlgebra.single m 1) := charPt_apply χ m
    have hg' (m : M) : ((diagonalizableGroupPoints (specT R C₂) g' m : _ˣ) : Γ((specT R C₂).left, ⊤)) =
      specΓ R C₂ (MonoidAlgebra.single 1 (MonoidAlgebra.single m 1)) := charPt_apply χ' m
    have hgg' (m : M) : ((diagonalizableGroupPoints (specT R C₂) (g * g') m : _ˣ) : Γ((specT R C₂).left, ⊤)) =
        specΓ R C₂ (MonoidAlgebra.single m (MonoidAlgebra.single m 1)) := by
      have e : diagonalizableGroupPoints (specT R C₂) (g * g') m =
        diagonalizableGroupPoints (specT R C₂) g m * diagonalizableGroupPoints (specT R C₂) g' m := by
        rw [map_mul]
        rfl
      rw [e]
      change ((diagonalizableGroupPoints (specT R C₂) g m : _ˣ) : Γ((specT R C₂).left, ⊤)) *
        ((diagonalizableGroupPoints (specT R C₂) g' m : _ˣ) : Γ((specT R C₂).left, ⊤)) = _
      rw [hg, hg', ← map_mul, MonoidAlgebra.single_mul_single, _root_.mul_one, _root_.one_mul]
    -- the point `g' x`
    have h1 (c : B) : pr (lift g' x ≫ act) c = specΓ R C₂ (MonoidAlgebra.single 1 (φ c)) := by
      rw [hφ g' x, RingHom.comp_apply, heval]
      have e : MonoidAlgebra.single (1 : M) (φ c) = (φ c).coeff.sum fun m b ↦ MonoidAlgebra.single 1 (MonoidAlgebra.single m b) := by
        conv_lhs => rw [← MonoidAlgebra.sum_coeff_single (φ c)]
        exact map_finsuppSum (MonoidAlgebra.singleAddHom (R := C) (1 : M)) _ _
      rw [e, Finsupp.sum, Finsupp.sum, map_sum]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [hx, hg', ← map_mul, MonoidAlgebra.single_mul_single, MonoidAlgebra.single_mul_single, _root_.one_mul, _root_.one_mul,
        _root_.mul_one]
      rfl
    have h2 : pr (lift g (lift g' x ≫ act) ≫ act) b = specΓ R C₂ ((φ b).coeff.sum fun m c ↦ MonoidAlgebra.single m (φ c)) := by
      rw [hφ g, RingHom.comp_apply, heval, Finsupp.sum, Finsupp.sum, map_sum]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [h1, hg, ← map_mul, MonoidAlgebra.single_mul_single, _root_.one_mul, _root_.mul_one]
      rfl
    have h3 : pr (lift (g * g') x ≫ act) b = specΓ R C₂ ((φ b).coeff.sum fun m c ↦ MonoidAlgebra.single m (MonoidAlgebra.single m c)) := by
      rw [hφ (g * g') x, RingHom.comp_apply, heval, Finsupp.sum, Finsupp.sum, map_sum]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [hx, hgg', ← map_mul, MonoidAlgebra.single_mul_single, MonoidAlgebra.single_mul_single, _root_.one_mul, _root_.mul_one]
      rfl
    have h4 := specΓ_injective (R := R) C₂ (h2.symm.trans ((congrArg (fun y ↦ pr y b) (hact.mul g g' x)).trans h3))
    classical
    have key (F : B → C) (hF : F 0 = 0) : ((φ b).coeff.sum fun m c ↦ (MonoidAlgebra.single m (F c) : C₂)).coeff n = F ((φ b).coeff n) := by
      rw [Finsupp.sum, MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
      by_cases hn : n ∈ (φ b).coeff.support
      · rw [Finset.sum_eq_single n]
        · exact Finsupp.single_eq_same
        · intro m _ hm
          exact Finsupp.single_eq_of_ne (Ne.symm hm)
        · exact fun h ↦ (h hn).elim
      · rw [Finset.sum_eq_zero, Finsupp.notMem_support_iff.mp hn, hF]
        intro m hm
        exact Finsupp.single_eq_of_ne fun e ↦ hn (e ▸ hm)
    have h5 := congrArg (fun c : C₂ ↦ c.coeff n) h4
    have h6 := key (fun c ↦ φ c) (map_zero φ)
    rw [h5] at h6
    rw [← h6]
    have h7 : ((φ b).coeff.sum fun m c ↦ (MonoidAlgebra.single m (MonoidAlgebra.single m c) : C₂)).coeff n =
        MonoidAlgebra.single n ((φ b).coeff n) := by
      rw [Finsupp.sum, MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
      by_cases hn : n ∈ (φ b).coeff.support
      · rw [Finset.sum_eq_single n]
        · exact Finsupp.single_eq_same
        · intro m _ hm
          exact Finsupp.single_eq_of_ne (Ne.symm hm)
        · exact fun h ↦ (h hn).elim
      · rw [Finset.sum_eq_zero, Finsupp.notMem_support_iff.mp hn, MonoidAlgebra.single_zero]
        intro m hm
        exact Finsupp.single_eq_of_ne fun e ↦ hn (e ▸ hm)
    exact h7

/-- A scheme over `Spec R` on which `J` vanishes is a scheme over `Spec (R / J)`. -/
noncomputable def toClosed {J : Ideal R} (T : Over (Spec (.of R))) (h : ∀ r ∈ J, Scheme.Hom.toRingHom T.hom r = 0) : T ⟶ closedOver J :=
  Over.homMk (T.left.toSpecΓ ≫ Spec.map (CommRingCat.ofHom (Ideal.Quotient.lift J (Scheme.Hom.toRingHom T.hom) h))) (by
    refine Scheme.Hom.toRingHom_injective ?_
    refine (Scheme.Hom.toRingHom_comp_specMap (A := .of (R ⧸ J)) _ (CommRingCat.ofHom (algebraMap R (R ⧸ J)))).trans
      (RingHom.ext fun r ↦ ?_)
    rw [Scheme.Hom.toRingHom_toSpecΓ_comp]
    rfl)

/-- IX.3.8, the affine case, first step: let `φ : B → B[M]` be the coaction. If the action is trivial over `Spec (R / J)`, then the
coefficients of `φ b` in the degrees `m ≠ 1` are in `J B`. -/
theorem coeff_mem_of_trivial {J : Ideal R}
    (h : ∀ ⦃T : Over (Spec (.of R))⦄ (_ : T ⟶ closedOver J) (g : T ⟶ diagonalizableGroup (Spec (.of R)) M) (x : T ⟶ specT R B),
      lift g x ≫ act = x)
    {φ : B →ₐ[R] MonoidAlgebra B M}
    (hev : ∀ ⦃T : Over (Spec (.of R))⦄ (g : T ⟶ diagonalizableGroup (Spec (.of R)) M) (x : T ⟶ specT R B),
      pr (lift g x ≫ act) = (evalHom g x).comp (φ : B →+* MonoidAlgebra B M))
    (b : B) (m : M) (hm : m ≠ 1) : (φ b).coeff m ∈ J • (⊤ : Submodule R B) := by
  let I : Ideal B := J.map (algebraMap R B)
  let C := MonoidAlgebra (B ⧸ I) M
  have hC (r : R) (hr : r ∈ J) : algebraMap R C r = 0 := by
    have h1 : algebraMap R (B ⧸ I) r = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_map_of_mem (algebraMap R B) hr)
    have h2 : algebraMap R C r = MonoidAlgebra.single 1 (algebraMap R (B ⧸ I) r) := rfl
    rw [h2, h1, MonoidAlgebra.single_zero]
  let θ : B →ₐ[R] C := (MonoidAlgebra.singleOneAlgHom : (B ⧸ I) →ₐ[R] C).comp (Ideal.Quotient.mkₐ R I)
  let x : specT R C ⟶ specT R B := algPt θ
  let g : specT R C ⟶ diagonalizableGroup (Spec (.of R)) M := charPt (univChar (B ⧸ I) M)
  have hx (b : B) : pr x b = specΓ R C (MonoidAlgebra.single 1 (Ideal.Quotient.mk I b)) := congr($(pr_algPt θ) b)
  have hg (m : M) : ((diagonalizableGroupPoints (specT R C) g m : _ˣ) : Γ((specT R C).left, ⊤)) =
    specΓ R C (MonoidAlgebra.single m 1) := charPt_apply (univChar (B ⧸ I) M) m
  have h1 := h (toClosed (specT R C) fun r hr ↦ by rw [toRingHom_specMap, hC r hr, map_zero]) g x
  have h2 : pr x b = evalHom g x (φ b) := by
    have := congr($(hev g x) b)
    rw [h1] at this
    exact this
  have h3 : evalHom g x (φ b) = specΓ R C ((φ b).coeff.sum fun m c ↦ MonoidAlgebra.single m (Ideal.Quotient.mk I c)) := by
    conv_lhs => rw [← MonoidAlgebra.sum_coeff_single (φ b)]
    rw [Finsupp.sum, Finsupp.sum, map_sum, map_sum]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [evalHom_single, hx, hg, ← map_mul, MonoidAlgebra.single_mul_single, _root_.one_mul, _root_.mul_one]
  have h4 : (MonoidAlgebra.single 1 (Ideal.Quotient.mk I b) : C) =
      (φ b).coeff.sum fun m c ↦ MonoidAlgebra.single m (Ideal.Quotient.mk I c) :=
    specΓ_injective (R := R) C ((hx b).symm.trans (h2.trans h3))
  have h5 := congrArg (fun c : C ↦ c.coeff m) h4
  have h6 : (MonoidAlgebra.single 1 (Ideal.Quotient.mk I b) : C).coeff m = 0 := Finsupp.single_eq_of_ne hm
  have h7 : ((φ b).coeff.sum fun m c ↦ (MonoidAlgebra.single m (Ideal.Quotient.mk I c) : C)).coeff m =
      Ideal.Quotient.mk I ((φ b).coeff m) := by
    classical
    rw [Finsupp.sum, MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
    by_cases hn : m ∈ (φ b).coeff.support
    · rw [Finset.sum_eq_single m]
      · exact Finsupp.single_eq_same
      · intro n _ hnm
        exact Finsupp.single_eq_of_ne (Ne.symm hnm)
      · exact fun h ↦ (h hn).elim
    · rw [Finset.sum_eq_zero, Finsupp.notMem_support_iff.mp hn, map_zero]
      intro n hnm
      exact Finsupp.single_eq_of_ne fun e ↦ hn (e ▸ hnm)
  have h8 : Ideal.Quotient.mk I ((φ b).coeff m) = 0 := h7.symm.trans (h5.symm.trans h6)
  rw [Ideal.smul_top_eq_map]
  exact Ideal.Quotient.eq_zero_iff_mem.mp h8

/-- If the coaction is trivial, `φ b = b` for every `b`, then the action is trivial. -/
theorem act_eq_snd_of_eq_single {φ : B →ₐ[R] MonoidAlgebra B M}
    (hev : ∀ ⦃T : Over (Spec (.of R))⦄ (g : T ⟶ diagonalizableGroup (Spec (.of R)) M) (x : T ⟶ specT R B),
      pr (lift g x ≫ act) = (evalHom g x).comp (φ : B →+* MonoidAlgebra B M))
    (hone : ∀ b : B, φ b = MonoidAlgebra.single 1 b) : act = snd _ _ := by
  have h1 : lift (fst _ _) (snd _ _) ≫ act = snd _ _ := by
    refine pr_injective (RingHom.ext fun b ↦ ?_)
    rw [hev, RingHom.comp_apply]
    change evalHom _ _ (φ b) = _
    rw [hone, evalHom_single, map_one, Units.val_one, _root_.mul_one]
  rwa [lift_fst_snd, Category.id_comp] at h1


/-- `evalHom g x` sends `∑ c_m e_m` to `∑ x(c_m) χ_g(m)`. -/
lemma evalHom_apply {T : Over (Spec (.of R))} (g : T ⟶ diagonalizableGroup (Spec (.of R)) M)
    (x : T ⟶ specT R B) (c : MonoidAlgebra B M) :
    evalHom g x c = c.coeff.sum fun m b ↦ pr x b * diagonalizableGroupPoints T g m := by
  conv_lhs => rw [← MonoidAlgebra.sum_coeff_single c]
  rw [Finsupp.sum, map_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [evalHom_single]

/-- `evalHom` is natural in `T`. -/
lemma evalHom_comp {T T' : Over (Spec (.of R))} (k : T' ⟶ T)
    (g : T ⟶ diagonalizableGroup (Spec (.of R)) M) (x : T ⟶ specT R B) :
    evalHom (k ≫ g) (k ≫ x) = k.left.appTop.hom.comp (evalHom g x) := by
  refine RingHom.ext fun c ↦ ?_
  rw [evalHom_apply, RingHom.comp_apply, evalHom_apply, Finsupp.sum, Finsupp.sum, map_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [pr_comp, diagonalizableGroupPoints_comp, map_mul]
  rfl

/-- **I.4.7.3.1**, the converse of `exists_coaction`: a coaction `φ : B → B[M]` of `R[M]` on `B`
(a grading of the algebra `B` by `M`) defines an action of `D(M)` on `Spec B`, by the formula
`(χ, x) ↦ (b ↦ ∑ x(b_m) χ(m))`, where `φ b = ∑ b_m e_m`. -/
theorem exists_act_of_isCoaction {φ : B →ₐ[R] MonoidAlgebra B M} (hφ : GradedTorsor.IsCoaction φ) :
    ∃ act : (Grp.mk (diagonalizableGroup (Spec (.of R)) M)).X ⊗ specT R B ⟶ specT R B,
      IsAct act ∧ ∀ ⦃T : Over (Spec (.of R))⦄ (g : T ⟶ diagonalizableGroup (Spec (.of R)) M)
        (x : T ⟶ specT R B), pr (lift g x ≫ act) = (evalHom g x).comp (φ : B →+* MonoidAlgebra B M) := by
  let D := (Grp.mk (diagonalizableGroup (Spec (.of R)) M)).X
  let θ : B →+* Γ((D ⊗ specT R B).left, ⊤) :=
    (evalHom (fst D (specT R B)) (snd D (specT R B))).comp (φ : B →+* MonoidAlgebra B M)
  have hθ : ∀ r, θ (algebraMap R B r) = Scheme.Hom.toRingHom (D ⊗ specT R B).hom r := by
    intro r
    have h1 : (φ : B →+* MonoidAlgebra B M) (algebraMap R B r) =
        MonoidAlgebra.single 1 (algebraMap R B r) := by
      rw [RingHom.coe_coe, AlgHom.commutes]
      rfl
    rw [RingHom.comp_apply, h1, evalHom_single, map_one, Units.val_one, _root_.mul_one,
      pr_algebraMap]
  let act : D ⊗ specT R B ⟶ specT R B := ofRing θ hθ
  have hform : ∀ ⦃T : Over (Spec (.of R))⦄ (g : T ⟶ diagonalizableGroup (Spec (.of R)) M)
      (x : T ⟶ specT R B), pr (lift g x ≫ act) =
        (evalHom g x).comp (φ : B →+* MonoidAlgebra B M) := by
    intro T g x
    rw [pr_comp, pr_ofRing]
    have := evalHom_comp (lift g x) (fst D (specT R B)) (snd D (specT R B))
    rw [lift_fst, lift_snd] at this
    rw [this]
    rfl
  refine ⟨act, ⟨fun T x ↦ pr_injective ?_, fun T g g' x ↦ pr_injective ?_⟩, hform⟩
  · rw [hform]
    refine RingHom.ext fun b ↦ ?_
    rw [RingHom.comp_apply, evalHom_apply]
    have h1 : diagonalizableGroupPoints T (1 : T ⟶ D) = 1 := map_one _
    simp only [h1, MonoidHom.one_apply, Units.val_one, _root_.mul_one]
    rw [← map_finsuppSum]
    exact congrArg (pr x) (hφ.counit b)
  · rw [hform, hform]
    refine RingHom.ext fun b ↦ ?_
    rw [RingHom.comp_apply, RingHom.comp_apply, evalHom_apply, evalHom_apply]
    refine Finsupp.sum_congr fun m _ ↦ ?_
    rw [hform, RingHom.comp_apply, RingHom.coe_coe, hφ.coassoc b m, evalHom_single, map_mul,
      MonoidHom.mul_apply, Units.val_mul]
    ring

/-- The point `x ≫ Spec u` corresponds to `x ∘ u`. -/
lemma pr_comp_algPt {B' : Type u} [CommRing B'] [Algebra R B'] {T : Over (Spec (.of R))}
    (y : T ⟶ specT R B) (u : B' →ₐ[R] B) :
    pr (y ≫ algPt u) = (pr y).comp (u : B' →+* B) := by
  rw [pr_comp, pr_algPt]
  rfl

/-- `evalHom` after `Spec u`. -/
lemma evalHom_comp_algPt {B' : Type u} [CommRing B'] [Algebra R B'] {T : Over (Spec (.of R))}
    (g : T ⟶ diagonalizableGroup (Spec (.of R)) M) (x : T ⟶ specT R B) (u : B' →ₐ[R] B) :
    evalHom g (x ≫ algPt u) = (evalHom g x).comp (MonoidAlgebra.mapRingHom M (u : B' →+* B)) := by
  refine MonoidAlgebra.ringHom_ext (fun b ↦ ?_) (fun m ↦ ?_)
  · rw [RingHom.comp_apply, MonoidAlgebra.mapRingHom_single, evalHom_single, evalHom_single,
      pr_comp_algPt]
    rfl
  · rw [RingHom.comp_apply, MonoidAlgebra.mapRingHom_single, map_one, evalHom_single,
      evalHom_single, map_one, map_one]

/-- **I.4.7.3.1**, morphisms: let `D(M)` act on `Spec B` and on `Spec B'`, with coactions `φ`,
`φ'`. An algebra map `u : B' → B` gives an equivariant morphism `Spec B ⟶ Spec B'` iff it is
compatible with the coactions, that is, respects the gradings. -/
theorem equivariant_iff_coaction {B' : Type u} [CommRing B'] [Algebra R B']
    {act : (Grp.mk (diagonalizableGroup (Spec (.of R)) M)).X ⊗ specT R B ⟶ specT R B}
    {act' : (Grp.mk (diagonalizableGroup (Spec (.of R)) M)).X ⊗ specT R B' ⟶ specT R B'}
    {φ : B →ₐ[R] MonoidAlgebra B M} {φ' : B' →ₐ[R] MonoidAlgebra B' M}
    (hφ : ∀ ⦃T : Over (Spec (.of R))⦄ (g : T ⟶ diagonalizableGroup (Spec (.of R)) M)
      (x : T ⟶ specT R B), pr (lift g x ≫ act) = (evalHom g x).comp (φ : B →+* MonoidAlgebra B M))
    (hφ' : ∀ ⦃T : Over (Spec (.of R))⦄ (g : T ⟶ diagonalizableGroup (Spec (.of R)) M)
      (x : T ⟶ specT R B'),
        pr (lift g x ≫ act') = (evalHom g x).comp (φ' : B' →+* MonoidAlgebra B' M))
    (u : B' →ₐ[R] B) :
    (∀ ⦃T : Over (Spec (.of R))⦄ (g : T ⟶ diagonalizableGroup (Spec (.of R)) M)
      (x : T ⟶ specT R B), (lift g x ≫ act) ≫ algPt u = lift g (x ≫ algPt u) ≫ act') ↔
      ∀ b : B', φ (u b) = MonoidAlgebra.mapRingHom M (u : B' →+* B) (φ' b) := by
  constructor
  · intro h b
    -- evaluate at the universal point of `D(M) × Spec B`
    let C := MonoidAlgebra B M
    let g₀ : specT R C ⟶ diagonalizableGroup (Spec (.of R)) M := charPt (univChar B M)
    let x₀ : specT R C ⟶ specT R B := algPt (MonoidAlgebra.singleOneAlgHom : B →ₐ[R] C)
    have hev : evalHom g₀ x₀ = specΓ R C := by
      refine MonoidAlgebra.ringHom_ext (fun b ↦ ?_) (fun m ↦ ?_)
      · rw [evalHom_single, map_one, Units.val_one, _root_.mul_one, pr_algPt]
        rfl
      · rw [evalHom_single, pr_algPt, RingHom.comp_apply, charPt_apply, map_one, map_one,
          _root_.one_mul]
        rfl
    have h1 := congrArg pr (h g₀ x₀)
    rw [pr_comp_algPt, hφ, hφ', evalHom_comp_algPt, hev] at h1
    exact specΓ_injective (R := R) C congr($h1 b)
  · intro h T g x
    refine pr_injective (RingHom.ext fun b ↦ ?_)
    rw [pr_comp_algPt, hφ, hφ', evalHom_comp_algPt, RingHom.comp_apply, RingHom.comp_apply,
      RingHom.comp_apply, RingHom.comp_apply]
    exact congrArg (evalHom g x) (h b)

/-- At the universal point of `D(M) × Spec B`, `evalHom` is `specΓ`. -/
lemma evalHom_univ : evalHom (charPt (univChar B M) : specT R (MonoidAlgebra B M) ⟶ _)
    (algPt (MonoidAlgebra.singleOneAlgHom : B →ₐ[R] MonoidAlgebra B M)) =
      specΓ R (MonoidAlgebra B M) := by
  refine MonoidAlgebra.ringHom_ext (fun b ↦ ?_) (fun m ↦ ?_)
  · rw [evalHom_single, map_one, Units.val_one, _root_.mul_one, pr_algPt]
    rfl
  · rw [evalHom_single, pr_algPt, RingHom.comp_apply, charPt_apply, map_one, map_one,
      _root_.one_mul]
    rfl

/-- A coaction is determined by the formula of `exists_coaction`. -/
lemma coaction_ext {φ φ' : B →ₐ[R] MonoidAlgebra B M}
    (h : ∀ ⦃T : Over (Spec (.of R))⦄ (g : T ⟶ diagonalizableGroup (Spec (.of R)) M)
      (x : T ⟶ specT R B), (evalHom g x).comp (φ : B →+* MonoidAlgebra B M) =
        (evalHom g x).comp (φ' : B →+* MonoidAlgebra B M)) : φ = φ' := by
  have h1 := h (charPt (univChar B M) : specT R (MonoidAlgebra B M) ⟶ _)
    (algPt (MonoidAlgebra.singleOneAlgHom : B →ₐ[R] MonoidAlgebra B M))
  rw [evalHom_univ] at h1
  exact AlgHom.ext fun b ↦ specΓ_injective (R := R) _ congr($h1 b)

/-- An action is determined by its values on points. -/
lemma act_ext {act act' : (Grp.mk (diagonalizableGroup (Spec (.of R)) M)).X ⊗ specT R B ⟶ specT R B}
    (h : ∀ ⦃T : Over (Spec (.of R))⦄ (g : T ⟶ diagonalizableGroup (Spec (.of R)) M)
      (x : T ⟶ specT R B), pr (lift g x ≫ act) = pr (lift g x ≫ act')) : act = act' := by
  have h1 := h (fst _ (specT R B)) (snd _ (specT R B))
  rw [lift_fst_snd, Category.id_comp, Category.id_comp] at h1
  exact pr_injective h1

/-- **I.4.7.3.1** over `Spec R`, on objects: the actions of `D(M)` on `Spec B` correspond to the
coactions of `R[M]` on `B` (the gradings of the algebra `B` by `M`), by the formula
`(χ, x) ↦ (b ↦ ∑ x(b_m) χ(m))`. -/
noncomputable def coactionEquivAct :
    {φ : B →ₐ[R] MonoidAlgebra B M // GradedTorsor.IsCoaction φ} ≃
      {act : (Grp.mk (diagonalizableGroup (Spec (.of R)) M)).X ⊗ specT R B ⟶ specT R B //
        IsAct act} where
  toFun φ := ⟨(exists_act_of_isCoaction φ.2).choose, (exists_act_of_isCoaction φ.2).choose_spec.1⟩
  invFun act := ⟨(exists_coaction act.2).choose, (exists_coaction act.2).choose_spec.1⟩
  left_inv φ := by
    refine Subtype.ext (coaction_ext fun T g x ↦ ?_)
    have h1 := (exists_act_of_isCoaction φ.2).choose_spec.2 g x
    have h2 := (exists_coaction (exists_act_of_isCoaction φ.2).choose_spec.1).choose_spec.2 g x
    exact h2.symm.trans h1
  right_inv act := by
    refine Subtype.ext (act_ext fun T g x ↦ ?_)
    have h1 := (exists_coaction act.2).choose_spec.2 g x
    have h2 := (exists_act_of_isCoaction (exists_coaction act.2).choose_spec.1).choose_spec.2 g x
    exact h2.trans h1.symm

/-- IX.3.8, for a diagonalizable group which acts on an affine scheme: if the action is trivial over `Spec (R / J)`, with `J` nilpotent,
it is trivial. -/
theorem act_eq_snd_of_affine (hact : IsAct act) {J : Ideal R} (hJ : IsNilpotent J)
    (h : ∀ ⦃T : Over (Spec (.of R))⦄ (_ : T ⟶ closedOver J) (g : T ⟶ diagonalizableGroup (Spec (.of R)) M) (x : T ⟶ specT R B),
      lift g x ≫ act = x) : act = snd _ _ := by
  obtain ⟨φ, hφ, hev⟩ := exists_coaction hact
  exact act_eq_snd_of_eq_single hev fun b ↦
    hφ.eq_single_one_of_nilpotent hJ (fun b m hm ↦ coeff_mem_of_trivial h hev b m hm) b

/-- **IX.3.8**, for a diagonalizable group which acts on an affine scheme of finite type, and an ideal `J` which is only locally nilpotent
(SGA's hypothesis): if the action is trivial over `Spec (R / J)`, it is trivial. -/
theorem act_eq_snd_of_affine_of_finiteType [Algebra.FiniteType R B] (hact : IsAct act) {J : Ideal R}
    (hJ : ∀ r ∈ J, IsNilpotent r)
    (h : ∀ ⦃T : Over (Spec (.of R))⦄ (_ : T ⟶ closedOver J) (g : T ⟶ diagonalizableGroup (Spec (.of R)) M) (x : T ⟶ specT R B),
      lift g x ≫ act = x) : act = snd _ _ := by
  obtain ⟨φ, hφ, hev⟩ := exists_coaction hact
  exact act_eq_snd_of_eq_single hev fun b ↦
    hφ.eq_single_one_of_forall_isNilpotent hJ (fun b m hm ↦ coeff_mem_of_trivial h hev b m hm) b

end Affine

end SGA.SGA3.ExposeIX
