/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.GroupScheme.FiniteExponent
import SGA.Foundations.GroupScheme.FpqcQuotient
import SGA.Foundations.GroupScheme.HomomorphismsOverField
import SGA.SGA1.ExposeXI.MulNIsogeny
import StacksFrontier.AlgebraicGeometry.GroupScheme.Torsion

/-!
# SGA 1, Exposé XI.2: every isogeny divides a multiplication by `n`

XI.2 recalls that every isogeny `A' ⟶ A` of abelian varieties over an algebraically closed field is
a quotient of an isogeny `n_A : A ⟶ A`: there are `n > 0` and `g : A ⟶ A'` with `f ∘ g = n_A`.
`MulNIsogeny` proves this for the étale isogenies. Here it is proved for all of them, étale or not.

* `IsIsogeny f`: the homomorphism `f` is surjective with finite kernel;
* `IsIsogeny.isFinite`, `IsIsogeny.flat`: an isogeny is finite and flat;
* `IsIsogeny.exists_mulN_eq_comp`: there are `n > 0` and a homomorphism `g : A ⟶ A'` with
  `f ≫ g = n_{A'}` and `g ≫ f = n_A`;
* `IsIsogeny.of_comp_eq_mulN`: conversely such an `f` is an isogeny.

Proof: the kernel of `f` is a finite group scheme, so it is killed by some `n > 0`
(`GroupScheme.exists_pow_id_eq_one`). Two points of `A'` with the same image in `A` differ by a
point of the kernel, so they have the same image by `n_{A'}`. Since `f` is faithfully flat,
`n_{A'}` factors through `f`.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
  GroupScheme

namespace SGA.SGA1.ExposeXI

variable {k : Type u} [Field k] {B A : Over (Spec (.of k))} [GrpObj B] [GrpObj A]

/-- XI.2: an isogeny is a surjective homomorphism with finite kernel (SGA's definition). The kernel
is the scheme-theoretic fibre at the origin; it may be infinitesimal. -/
structure IsIsogeny (f : B ⟶ A) : Prop where
  isMonHom : IsMonHom f
  surjective : Surjective f.left
  isFinite_kernel : IsFinite (pullback.snd f.left (η[A] : 𝟙_ (Over (Spec (.of k))) ⟶ A).left)

namespace IsIsogeny

/-- A finite surjective homomorphism is an isogeny. -/
lemma of_isFinite (f : B ⟶ A) [IsMonHom f] [IsFinite f.left] [Surjective f.left] : IsIsogeny f where
  isMonHom := ‹_›
  surjective := ‹_›
  isFinite_kernel := inferInstance

variable [IsAlgClosed k] {f : B ⟶ A}

lemma finite_preimage (hf : IsIsogeny f) [LocallyOfFiniteType B.hom] {x : B.left}
    (hx : IsClosed {x}) : (f.left ⁻¹' {f.left x}).Finite := by
  have := hf.isMonHom
  have := hf.isFinite_kernel
  obtain ⟨g, rfl⟩ := exists_pt_eq (G := B) hx
  -- the fibre at the origin is finite
  let o : A.left := pt (η[A] : 𝟙_ (Over (Spec (.of k))) ⟶ A)
  have h0 : (f.left ⁻¹' {o}).Finite := by
    let q := pullback.snd f.left (η[A] : 𝟙_ (Over (Spec (.of k))) ⟶ A).left
    let s : Spec (.of k) := (⊥ : PrimeSpectrum k)
    have h1 : (q ⁻¹' {s}).Finite := q.finite_preimage_singleton s
    refine (h1.image (pullback.fst f.left (η[A] : 𝟙_ (Over (Spec (.of k))) ⟶ A).left)).subset ?_
    intro y hy
    obtain ⟨z, hz1, hz2⟩ := Scheme.Pullback.exists_preimage_pullback
      (f := f.left) (g := (η[A] : 𝟙_ (Over (Spec (.of k))) ⟶ A).left) y s hy
    exact ⟨z, hz2, hz1⟩
  -- the fibre through `g` is a translate of the fibre at the origin
  let τ := (leftTranslation g).hom.left
  have hτ : τ ≫ f.left = f.left ≫ (leftTranslation (g ≫ f)).hom.left :=
    congrArg CommaMorphism.left (leftTranslation_hom_comp f g)
  refine (h0.image τ).subset fun y hy ↦ ?_
  have : IsIso τ := ((Over.forget _).mapIso (leftTranslation g)).isIso_hom
  have : IsIso (leftTranslation (g ≫ f)).hom.left :=
    ((Over.forget _).mapIso (leftTranslation (g ≫ f))).isIso_hom
  obtain ⟨z, rfl⟩ := τ.surjective y
  refine ⟨z, ?_, rfl⟩
  have h2 : (leftTranslation (g ≫ f)).hom.left (f.left z) = f.left (pt g) := by
    rw [← Scheme.Hom.comp_apply, ← hτ, Scheme.Hom.comp_apply]
    exact hy
  have h3 : (leftTranslation (g ≫ f)).hom.left o = f.left (pt g) := by
    have h4 : (η[A] : 𝟙_ (Over (Spec (.of k))) ⟶ A) ≫ (leftTranslation (g ≫ f)).hom = g ≫ f := by
      rw [comp_leftTranslation_hom, MonObj.one_eq_one, _root_.mul_one]
    exact congrArg pt h4
  exact (leftTranslation (g ≫ f)).hom.left.isOpenEmbedding.injective (h2.trans h3.symm)

variable [IsProper B.hom] [IsProper A.hom]

omit [IsAlgClosed k] [GrpObj B] [GrpObj A] in
lemma isProper_left (f : B ⟶ A) : IsProper f.left := by
  have : IsProper (f.left ≫ A.hom) := by rw [Over.w]; infer_instance
  exact IsProper.of_comp f.left A.hom

/-- An isogeny of proper group schemes over an algebraically closed field is finite. -/
theorem isFinite (hf : IsIsogeny f) : IsFinite f.left := by
  have := isProper_left f
  have : JacobsonSpace B.left := LocallyOfFiniteType.jacobsonSpace B.hom
  have : LocallyQuasiFinite f.left := by
    rw [← Scheme.Hom.quasiFiniteLocus_eq_top_iff]
    by_contra h
    obtain ⟨x, hx, hxc⟩ := nonempty_inter_closedPoints
      (Z := (f.left.quasiFiniteLocus : Set B.left)ᶜ)
      (by rwa [Set.nonempty_compl, ne_eq, TopologicalSpace.Opens.coe_eq_univ])
      f.left.quasiFiniteLocus.isOpen.isClosed_compl.isLocallyClosed
    refine hx ?_
    have hxc : IsClosed {x} := hxc
    have hfin : Finite (f.left ⁻¹' {f.left x}) := (hf.finite_preimage hxc).to_subtype
    have hF : IsClosed (f.left ⁻¹' {f.left x}) := by
      have h1 : IsClosed {f.left x} := by simpa using f.left.isClosedMap _ hxc
      exact h1.preimage f.left.continuous
    have : JacobsonSpace (f.left ⁻¹' {f.left x}) :=
      JacobsonSpace.of_isClosedEmbedding hF.isClosedEmbedding_subtypeVal
    have : f.left.QuasiFiniteAt x := by
      rw [Scheme.Hom.quasiFiniteAt_iff_isOpen_singleton_asFiber,
        ← (f.left.fiberHomeo (f.left x)).isOpen_image, Set.image_singleton, Scheme.Hom.asFiber,
        Homeomorph.apply_symm_apply]
      exact isOpen_discrete _
    exact this
  exact IsFinite.of_isProper_of_locallyQuasiFinite f.left

variable [Smooth B.hom] [Smooth A.hom] [ConnectedSpace B.left] [ConnectedSpace A.left]

/-- An isogeny of abelian varieties is flat: it is finite and surjective, between integral schemes
with regular local rings, so the local rings have the same dimension. -/
theorem flat (hf : IsIsogeny f) : Flat f.left := by
  have := hf.isFinite
  have := hf.surjective
  have := isAbelianVariety_of_smooth A
  have := isAbelianVariety_of_smooth B
  have : IsLocallyNoetherian A.left := LocallyOfFiniteType.isLocallyNoetherian A.hom
  have hS := Scheme.isUniversallyCatenary_of_locallyOfFiniteType_over_field k A.hom
  rw [Flat.iff_flat_stalkMap]
  intro x
  have := isRegularLocalRing_stalk_of_smooth_over_field B.hom x
  have := isRegularLocalRing_stalk_of_smooth_over_field A.hom (f.left x)
  exact flat_stalkMap_of_quasiFiniteAt _ x (Scheme.Hom.quasiFiniteAt _ x)
    (ringKrullDim_stalk_eq_of_locallyQuasiFinite _ hS x)

/-- XI.2: every isogeny `f : B ⟶ A` of abelian varieties over an algebraically closed field, étale
or not, divides a multiplication by `n > 0`: there is a homomorphism `g : A ⟶ B` with
`f ≫ g = n_B` and `g ≫ f = n_A`. In particular `f` is a quotient of the isogeny `n_A`. -/
theorem exists_mulN_eq_comp (hf : IsIsogeny f) :
    ∃ n : ℕ, 0 < n ∧ ∃ g : A ⟶ B, IsMonHom g ∧ f ≫ g = mulN B n ∧ g ≫ f = mulN A n := by
  have := hf.isMonHom
  have := hf.isFinite
  have := hf.flat
  have := hf.surjective
  have := isCommMonObj_of_smooth A
  have := isCommMonObj_of_smooth B
  -- the kernel, as a group scheme
  let N : Grp (Over (Spec (.of k))) := pullback (Grp.ofHom f) (Grp.ofHom (η[A] : 𝟙_ _ ⟶ A))
  let i : N.X ⟶ B := (pullback.fst (Grp.ofHom f) (Grp.ofHom (η[A] : 𝟙_ _ ⟶ A))).hom.hom
  have : IsMonHom i := (pullback.fst (Grp.ofHom f) (Grp.ofHom (η[A] : 𝟙_ _ ⟶ A))).hom.isMonHom_hom
  have hN : IsPullback i (toUnit N.X) f (η[A] : 𝟙_ _ ⟶ A) := by
    have h := (IsPullback.of_hasPullback (Grp.ofHom f) (Grp.ofHom (η[A] : 𝟙_ _ ⟶ A))).map
      (Grp.forget _)
    rwa [show (Grp.forget _).map (pullback.snd (Grp.ofHom f) (Grp.ofHom (η[A] : 𝟙_ _ ⟶ A))) =
      toUnit _ from toUnit_unique _ _] at h
  have : IsFinite N.X.hom := by
    have h := hN.map (Over.forget _)
    have e : (toUnit N.X).left = N.X.hom := Over.toUnit_left
    have h' : IsPullback i.left (toUnit N.X).left f.left (η[A] : 𝟙_ _ ⟶ A).left := h
    rw [← e]
    exact MorphismProperty.of_isPullback (P := @IsFinite) h' inferInstance
  obtain ⟨n, hn, hnN⟩ := exists_pow_id_eq_one N.X
  have hin : i ^ n = 1 := by
    have h1 : ((𝟙 N.X) ^ n) ≫ i = i ^ n := by rw [MonObj.pow_comp, Category.id_comp]
    rw [← h1, hnN, MonObj.one_comp]
  -- `n_B` factors through `f`
  have hq := isFpqcCoequalizer_of_kernel hN inferInstance inferInstance inferInstance
  have hd : (B ◁ i ≫ μ[B]) ≫ mulN B n = fst B N.X ≫ mulN B n := by
    have h1 : B ◁ i ≫ μ[B] = fst B N.X * (snd B N.X ≫ i) := by
      rw [Hom.mul_def]
      congr 1
    rw [mulN, MonObj.comp_pow, MonObj.comp_pow, Category.comp_id, Category.comp_id, h1, mul_pow,
      ← MonObj.comp_pow, hin, MonObj.comp_one, _root_.mul_one]
  obtain ⟨g, hg⟩ := hq.exists_fac (mulN B n) hd
  have hffB : Flat (f ⊗ₘ f).left ∧ QuasiCompact (f ⊗ₘ f).left ∧ Surjective (f ⊗ₘ f).left := by
    rw [Over.tensorHom_left]
    refine ⟨?_, ?_, ?_⟩
    · exact MorphismProperty.pullbackMap (P := @Flat) ‹_› ‹_› (Over.w f).symm (Over.w f).symm
    · exact MorphismProperty.pullbackMap (P := @QuasiCompact) inferInstance inferInstance
        (Over.w f).symm (Over.w f).symm
    · exact MorphismProperty.pullbackMap (P := @Surjective) ‹_› ‹_› (Over.w f).symm (Over.w f).symm
  have hepi : Epi (f ⊗ₘ f) := by
    obtain ⟨h1, h2, h3⟩ := hffB
    have : Epi (f ⊗ₘ f).left := inferInstance
    exact (Over.forget _).epi_of_epi_map this
  have hmulB : IsMonHom (mulN B n) := by
    have h := GrpObj.isMonHom_zpow_id B (n : ℤ)
    rwa [mulN_eq_zpow]
  have hgm : IsMonHom g :=
    { one_hom := by
        have h1 : (η[A] : 𝟙_ _ ⟶ A) = η[B] ≫ f := (IsMonHom.one_hom f).symm
        rw [h1, Category.assoc, hg, IsMonHom.one_hom]
      mul_hom := by
        rw [← cancel_epi (f ⊗ₘ f), ← Category.assoc, ← IsMonHom.mul_hom f, Category.assoc, hg,
          ← Category.assoc, tensorHom_comp_tensorHom, hg, IsMonHom.mul_hom] }
  refine ⟨n, hn, g, hgm, hg, hq.hom_ext ?_⟩
  rw [← Category.assoc, hg, mulN, mulN, MonObj.pow_comp, MonObj.comp_pow, Category.id_comp,
    Category.comp_id]

omit [IsProper B.hom] [Smooth B.hom] [ConnectedSpace B.left] in
/-- XI.2: conversely, a homomorphism `f : B ⟶ A` to an abelian variety for which there is `g` with
`f ≫ g = n_B` and `g ≫ f = n_A`, `n > 0`, is an isogeny if `n_B` is finite (for instance if `B` is
an abelian variety). -/
theorem of_comp_eq_mulN [IsMonHom f] {n : ℕ} (hn : 0 < n) [IsFinite (mulN B n).left] (g : A ⟶ B)
    [IsSeparated g.left] (hfg : f ≫ g = mulN B n) (hgf : g ≫ f = mulN A n) : IsIsogeny f := by
  have : IsFinite (f.left ≫ g.left) := by rw [← Over.comp_left, hfg]; infer_instance
  have : IsFinite f.left := MorphismProperty.of_postcomp (W := @IsFinite) (W' := @IsSeparated)
    f.left g.left ‹_› ‹_›
  have : Surjective (g.left ≫ f.left) := by
    rw [← Over.comp_left, hgf]
    exact (mulNIsogeny_of_pos A hn).2
  have : Surjective f.left := Surjective.of_comp g.left f.left
  exact of_isFinite f

end IsIsogeny

end SGA.SGA1.ExposeXI
