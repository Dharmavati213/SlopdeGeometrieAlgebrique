/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeXI.AbelianVariety
import SGA.Foundations.GroupScheme.HomomorphismsOverField

/-!
# SGA 1, Exposé XI.2: the rigidity lemma

Let `k` be an algebraically closed field.

* `eq_of_rigid`: let `A` be proper over `k`, and let `f : A × B ⟶ G` be constant on `A × b₀` and on `a₀ × B`.
  If `A` and `A × B` are integral, then `f` is constant.
* `isMonHom_of_one`: let `A` be an abelian variety. "Every morphism from `A` to a group scheme `E` of finite type over
  `k` which takes the unit to the unit is a group homomorphism" (XI.2).
-/

universe u

open CategoryTheory Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj

namespace SGA.SGA1.ExposeXI

/-- A morphism from an integral scheme, universally closed over a field, to an affine scheme takes only one value. -/
lemma apply_eq_apply_of_isAffine {K : Type u} [Field K] {X Y : Scheme.{u}} (p : X ⟶ Spec (.of K)) [IsIntegral X]
    [UniversallyClosed p] [IsAffine Y] (f : X ⟶ Y) (x y : X) : f x = f y := by
  have hf : f = X.toSpecΓ ≫ Spec.map f.appTop ≫ Y.isoSpec.inv := by
    rw [← Category.assoc, Iso.eq_comp_inv, Scheme.isoSpec_hom, Scheme.toSpecΓ_naturality]
  let := (isField_of_universallyClosed K p).toField
  have h : X.toSpecΓ x = X.toSpecΓ y :=
    (inferInstance : Subsingleton (PrimeSpectrum Γ(X, ⊤))).elim _ _
  rw [hf, Scheme.Hom.comp_apply, Scheme.Hom.comp_apply, Scheme.Hom.comp_apply, Scheme.Hom.comp_apply, h]

variable {k : Type u} [Field k] [IsAlgClosed k]

/-- A rational point of a product, over a closed point. -/
lemma exists_lift_apply_eq {A B : Over (Spec (.of k))} [LocallyOfFiniteType A.hom] [LocallyOfFiniteType B.hom]
    (y : (A ⊗ B).left) (hy : IsClosed {y}) : ∃ (a : 𝟙_ (Over (Spec (.of k))) ⟶ A) (b : 𝟙_ (Over (Spec (.of k))) ⟶ B),
      ∀ z : Spec (.of k), (lift a b).left z = y := by
  have : LocallyOfFiniteType (A ⊗ B).hom := by dsimp; infer_instance
  let t : 𝟙_ (Over (Spec (.of k))) ⟶ A ⊗ B := Over.homMk (pointOfClosedPoint (A ⊗ B).hom y hy) (by simp)
  refine ⟨t ≫ fst A B, t ≫ snd A B, fun z ↦ ?_⟩
  rw [← comp_lift, lift_fst_snd, Category.comp_id]
  exact pointOfClosedPoint_apply _ _ _ _

/-- The rigidity lemma: let `A` be proper over an algebraically closed field `k`, with `A` and `A × B` integral. Let
`f : A × B ⟶ G` be a morphism which is constant, with value `g₀`, on `A × b₀` and on `a₀ × B`. Then `f` is constant. -/
theorem eq_of_rigid {A B G : Over (Spec (.of k))} [IsProper A.hom] [IsIntegral A.left] [IsIntegral (A ⊗ B).left]
    [LocallyOfFiniteType B.hom] [IsSeparated G.hom] [LocallyOfFiniteType G.hom] (a₀ : 𝟙_ (Over (Spec (.of k))) ⟶ A)
    (b₀ : 𝟙_ (Over (Spec (.of k))) ⟶ B) (f : A ⊗ B ⟶ G) (g₀ : 𝟙_ (Over (Spec (.of k))) ⟶ G)
    (h₁ : lift (𝟙 A) (toUnit A ≫ b₀) ≫ f = toUnit A ≫ g₀)
    (h₂ : lift (toUnit B ≫ a₀) (𝟙 B) ≫ f = toUnit B ≫ g₀) : f = toUnit _ ≫ g₀ := by
  let pt : Spec (.of k) := IsLocalRing.closedPoint k
  have hprod : LocallyOfFiniteType (A ⊗ B).hom := by dsimp; infer_instance
  have hsnd : IsProper (snd A B).left := by dsimp; infer_instance
  obtain ⟨_, ⟨U, hU, rfl⟩, hgU, -⟩ :=
    G.left.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ (g₀.left pt)) isOpen_univ
  -- the points of `B` over which `f` takes a value outside `U`
  let Z : Set B.left := (snd A B).left '' (f.left ⁻¹' (U : Set G.left)ᶜ)
  have hZ : IsClosed Z :=
    (snd A B).left.isClosedMap _ (U.isOpen.isClosed_compl.preimage f.left.continuous)
  -- the fibre over a rational point of `B`
  have hfib (b : 𝟙_ (Over (Spec (.of k))) ⟶ B) (hb : b.left pt ∉ Z) (a : A.left) :
      f.left ((lift (𝟙 A) (toUnit A ≫ b)).left a) = f.left ((lift a₀ b).left pt) := by
    let U' : G.left.Opens := U
    have : IsAffine U' := hU
    let g : A ⟶ G := lift (𝟙 A) (toUnit A ≫ b) ≫ f
    have hg : Set.range g.left ⊆ Set.range U'.ι := by
      rintro _ ⟨x, rfl⟩
      rw [Scheme.Opens.range_ι]
      by_contra hx
      refine hb ⟨(lift (𝟙 A) (toUnit A ≫ b)).left x, hx, ?_⟩
      rw [← Scheme.Hom.comp_apply, ← Over.comp_left, lift_snd, Over.comp_left, Scheme.Hom.comp_apply]
      exact congrArg b.left (Subsingleton.elim (α := Spec (.of k)) _ _)
    have h : g.left a = g.left (a₀.left pt) := by
      rw [← IsOpenImmersion.lift_fac U'.ι g.left hg, Scheme.Hom.comp_apply, Scheme.Hom.comp_apply,
        apply_eq_apply_of_isAffine A.hom (IsOpenImmersion.lift U'.ι g.left hg) a (a₀.left pt)]
    have h' : a₀ ≫ lift (𝟙 A) (toUnit A ≫ b) = lift a₀ b := by
      rw [comp_lift, Category.comp_id, ← Category.assoc, toUnit_unique (a₀ ≫ toUnit A) (𝟙 _), Category.id_comp]
    rw [← Scheme.Hom.comp_apply, ← Over.comp_left]
    refine h.trans ?_
    rw [← Scheme.Hom.comp_apply, ← Over.comp_left, ← Category.assoc, h', Over.comp_left, Scheme.Hom.comp_apply]
  have hconst (b : 𝟙_ (Over (Spec (.of k))) ⟶ B) : lift a₀ b ≫ f = g₀ := by
    have e : lift a₀ b = b ≫ lift (toUnit B ≫ a₀) (𝟙 B) := by
      rw [comp_lift, Category.comp_id, ← Category.assoc, toUnit_unique (b ≫ toUnit B) (𝟙 _), Category.id_comp]
    rw [e, Category.assoc, h₂, ← Category.assoc, toUnit_unique (b ≫ toUnit B) (𝟙 _), Category.id_comp]
  have hb₀ : b₀.left pt ∉ Z := by
    rintro ⟨z, hz, hzb⟩
    have hsq : IsPullback (lift (𝟙 A) (toUnit A ≫ b₀)) (toUnit A) (snd A B) b₀ := by
      refine IsPullback.of_isLimit' ⟨by simp⟩ (PullbackCone.IsLimit.mk _ (fun s ↦ s.fst ≫ fst A B)
        (fun s ↦ ?_) (fun s ↦ toUnit_unique _ _) (fun s m h₁ h₂ ↦ ?_))
      · rw [comp_lift, Category.comp_id, ← Category.assoc, toUnit_unique ((s.fst ≫ fst A B) ≫ toUnit A) s.snd]
        ext1
        · simp
        · rw [lift_snd, s.condition]
      · rw [← h₁, Category.assoc, lift_fst, Category.comp_id]
    have hsq' := hsq.map (Over.forget _)
    obtain ⟨w, hw, -⟩ := Scheme.exists_preimage_of_isPullback hsq' z pt hzb
    refine hz ?_
    have : f.left z = g₀.left pt := by
      rw [← hw]
      change f.left ((lift (𝟙 A) (toUnit A ≫ b₀)).left w) = _
      rw [← Scheme.Hom.comp_apply, ← Over.comp_left, h₁, Over.comp_left, Scheme.Hom.comp_apply]
      exact congrArg g₀.left (Subsingleton.elim (α := Spec (.of k)) _ _)
    change f.left z ∈ U
    rw [this]
    exact hgU
  have hV : IsOpen ((snd A B).left ⁻¹' Zᶜ) := hZ.isOpen_compl.preimage (snd A B).left.continuous
  have hV' : ((snd A B).left ⁻¹' Zᶜ).Nonempty := by
    refine ⟨(lift a₀ b₀).left pt, ?_⟩
    change (snd A B).left ((lift a₀ b₀).left pt) ∉ Z
    rwa [← Scheme.Hom.comp_apply, ← Over.comp_left, lift_snd]
  ext1
  have : LocallyOfFiniteType (f.left ≫ G.hom) := by rwa [Over.w]
  refine ext_of_apply_eq G.hom _ hV.isLocallyClosed (hV.dense hV') (fun y hyV hy ↦ ?_) ?_
  · obtain ⟨a, b, hab⟩ := exists_lift_apply_eq y hy
    have hb : b.left pt ∉ Z := by
      have : (snd A B).left y = b.left pt := by
        rw [← hab pt, ← Scheme.Hom.comp_apply, ← Over.comp_left, lift_snd]
      rw [← this]
      exact hyV
    have e : lift a b = a ≫ lift (𝟙 A) (toUnit A ≫ b) := by
      rw [comp_lift, Category.comp_id, ← Category.assoc, toUnit_unique (a ≫ toUnit A) (𝟙 _), Category.id_comp]
    have e₁ : f.left y = g₀.left pt := by
      rw [← hab pt, e, Over.comp_left, Scheme.Hom.comp_apply, hfib b hb, ← Scheme.Hom.comp_apply, ← Over.comp_left,
        hconst]
    rw [e₁, Over.comp_left, Scheme.Hom.comp_apply]
    exact congrArg g₀.left (Subsingleton.elim (α := Spec (.of k)) _ _)
  · rw [Over.w, Over.w]

section AbelianVariety

variable {A : Over (Spec (.of k))} [GrpObj A] [IsProper A.hom] [Smooth A.hom] [ConnectedSpace A.left]

omit [IsAlgClosed k] [GrpObj A] [ConnectedSpace A.left] [IsProper A.hom] in
lemma smooth_tensorObj_hom (B : Over (Spec (.of k))) [Smooth B.hom] : Smooth (A ⊗ B).hom := by
  dsimp; infer_instance

omit [GrpObj A] [IsProper A.hom] in
/-- An abelian variety over an algebraically closed field is integral. -/
lemma isIntegral_abelianVariety : IsIntegral A.left :=
  have := geometricallyIntegral_of_smooth_of_isAlgClosed A.hom
  GeometricallyIntegral.isIntegral_of_subsingleton A.hom

omit [GrpObj A] [IsProper A.hom] in
/-- The product of an abelian variety with an integral scheme is integral. -/
lemma isIntegral_tensorObj_abelianVariety (B : Over (Spec (.of k))) [IsIntegral B.left]
    [LocallyOfFiniteType B.hom] : IsIntegral (A ⊗ B).left := by
  have := geometricallyIntegral_of_smooth_of_isAlgClosed A.hom
  have : IsLocallyNoetherian B.left := LocallyOfFiniteType.isLocallyNoetherian B.hom
  dsimp
  infer_instance

variable {E : Over (Spec (.of k))} [GrpObj E] [LocallyOfFiniteType E.hom]

/-- XI.2: a morphism `f` from the product of an abelian variety `A` and of an integral scheme `B` to a group scheme,
which is the unit on `A × b₀` and on `0 × B`, is the unit. -/
theorem eq_one_of_abelianVariety {B : Over (Spec (.of k))} [IsIntegral B.left] [LocallyOfFiniteType B.hom]
    (b₀ : 𝟙_ (Over (Spec (.of k))) ⟶ B) (f : A ⊗ B ⟶ E) (h₁ : lift (𝟙 A) (toUnit A ≫ b₀) ≫ f = 1)
    (h₂ : lift (toUnit B ≫ η[A]) (𝟙 B) ≫ f = 1) : f = 1 := by
  have := isIntegral_abelianVariety (A := A)
  have := isIntegral_tensorObj_abelianVariety (A := A) B
  have : IsSeparated E.hom := GroupScheme.isSeparated_hom E
  exact eq_of_rigid η[A] b₀ f η[E] h₁ h₂

omit [IsProper A.hom] [Smooth A.hom] [ConnectedSpace A.left] [LocallyOfFiniteType E.hom] [IsAlgClosed k] in
lemma comp_mul_one {Z : Over (Spec (.of k))} (f : Z ⟶ A) : lift f (toUnit Z ≫ η[A]) ≫ μ[A] = f := by
  rw [← Hom.mul_def, ← Hom.one_def, _root_.mul_one]

omit [IsProper A.hom] [Smooth A.hom] [ConnectedSpace A.left] [LocallyOfFiniteType E.hom] [IsAlgClosed k] in
lemma comp_one_mul {Z : Over (Spec (.of k))} (f : Z ⟶ A) : lift (toUnit Z ≫ η[A]) f ≫ μ[A] = f := by
  rw [← Hom.mul_def, ← Hom.one_def, _root_.one_mul]

/-- XI.2: "every morphism from `A` to a group scheme `E` of finite type over `k` which takes the unit to the unit is a
group homomorphism". Here `E` is only locally of finite type, and need not be commutative. -/
theorem isMonHom_of_one (f : A ⟶ E) (hf : η[A] ≫ f = η[E]) : IsMonHom f := by
  have := isIntegral_abelianVariety (A := A)
  have hη {Z : Over (Spec (.of k))} : (toUnit Z ≫ η[A]) ≫ f = 1 := by rw [Category.assoc, hf]; rfl
  let d : A ⊗ A ⟶ E := (fst A A ≫ f) * (snd A A ≫ f) * (μ[A] ≫ f)⁻¹
  have hd : d = 1 := by
    refine eq_one_of_abelianVariety η[A] d ?_ ?_
    · simp only [d, MonObj.comp_mul, GrpObj.comp_inv, lift_fst_assoc, lift_snd_assoc, Category.id_comp]
      rw [← Category.assoc _ μ[A], comp_mul_one, hη, Category.id_comp, _root_.mul_one, mul_inv_cancel]
    · simp only [d, MonObj.comp_mul, GrpObj.comp_inv, lift_fst_assoc, lift_snd_assoc, Category.id_comp]
      rw [← Category.assoc _ μ[A], comp_one_mul, hη, Category.id_comp, _root_.one_mul, mul_inv_cancel]
  refine ⟨hf, ?_⟩
  have h := mul_inv_eq_one.1 hd
  rw [← h, Hom.mul_def]
  congr 1

end AbelianVariety

end SGA.SGA1.ExposeXI
