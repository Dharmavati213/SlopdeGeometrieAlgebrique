/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA2.ExposeI.RightDerivedPostcomposition
import SGA.SGA2.ExposeXII.UniversalRees

/-!
# SGA 2, Exposé XII, 5.7: coherence of one direct image after every change of base

Let `f : X → S` be locally of finite type, `g : U → X` a morphism, `F` a quasi-coherent module on `U` and `n` an integer. For
`s : S' → S` let `g' : U' → X'` and `F'` be what one gets from `g` and `F`. Three conditions:

* (i) `Rⁿg'_*F'` is coherent for all `S' = Spec A`, with `A` noetherian;
* (ii) `⨁ Rⁿg'_*(JᵐF')` is of finite type over `⨁ Jᵐ𝒪_{X'}`, for all such `S'` and all ideals `J ⊆ A`;
* (iii) the same for `⨁ Rⁿg'_*(JᵐF'/Jᵐ⁺¹F')`.

`universalCoherence_tfae`: they are equivalent if `F` is flat over `S`. SGA does not ask that `F` is flat in 5.7, but the
statement is false without it (see `notes/topics/sga2-open-items.md`).

The graded module in (ii) is written as the module `Rⁿ` on `X' ×_A Spec(⨁ Jᵐ)`, and the same for (iii).
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry AlgebraicGeometry.CohomologyAux

namespace SGA.SGA2.ExposeXII

section Transport

variable {P Q Q' T : Scheme.{u}}

/-- Coherence of a module does not change under direct image along an isomorphism of schemes. -/
theorem isCoherent_pushforward_iff_of_isIso [IsLocallyNoetherian Q] [IsLocallyNoetherian Q'] (e : Q ⟶ Q') [IsIso e]
    (N : Q.Modules) :
    SheafOfModules.IsCoherent ((Scheme.Modules.pushforward e).obj N) ↔ SheafOfModules.IsCoherent N := by
  have hL := (Scheme.Modules.pullbackPushforwardAdjunction e).isEquivalence_left_of_isEquivalence_right
  let η : (Scheme.Modules.pullback e).obj ((Scheme.Modules.pushforward e).obj N) ≅ N :=
    asIso ((Scheme.Modules.pullbackPushforwardAdjunction e).counit.app N)
  let θ : (Scheme.Modules.pullback (inv e)).obj ((Scheme.Modules.pullback e).obj
      ((Scheme.Modules.pushforward e).obj N)) ≅ (Scheme.Modules.pushforward e).obj N :=
    (Scheme.Modules.pullbackComp (inv e) e).app _ ≪≫
      (Scheme.Modules.pullbackCongr (IsIso.inv_hom_id e)).app _ ≪≫ (Scheme.Modules.pullbackId Q').app _
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have := isCoherent_pullback e ((Scheme.Modules.pushforward e).obj N)
    exact Stacks.AlgebraicGeometry.CoherentDevissage.isCoherent_of_iso (R := Q.ringCatSheaf) η.symm
  · have := isCoherent_pullback (inv e) N
    exact Stacks.AlgebraicGeometry.CoherentDevissage.isCoherent_of_iso (R := Q'.ringCatSheaf)
      (θ.symm ≪≫ (Scheme.Modules.pullback (inv e)).mapIso η)

/-- Higher direct images do not change if the target is replaced by an isomorphic scheme. -/
def rightDerivedPushforwardCompIsIso (k : P ⟶ Q) (e : Q ⟶ Q') [IsIso e] (N : P.Modules) (n : ℕ) :
    ((Scheme.Modules.pushforward (k ≫ e)).rightDerived n).obj N ≅
      (Scheme.Modules.pushforward e).obj (((Scheme.Modules.pushforward k).rightDerived n).obj N) :=
  have : (Scheme.Modules.pushforward e).PreservesHomology := Functor.preservesHomologyOfExact _
  (ExposeI.rightDerivedFunctorIso (Scheme.Modules.pushforwardComp k e).symm n).app _ ≪≫
    (ExposeI.rightDerivedPostcomposeIso (Scheme.Modules.pushforward k) (Scheme.Modules.pushforward e) n).app _

end Transport

section Square

variable {U X S T P Q : Scheme.{u}} (g : U ⟶ X) (f : X ⟶ S) (F : U.Modules)

/-- The map `g' : U' → X'`. -/
abbrev baseChangeMap (s : T ⟶ S) : pullback (g ≫ f) s ⟶ pullback f s :=
  pullback.lift (pullback.fst (g ≫ f) s ≫ g) (pullback.snd (g ≫ f) s) (by
    rw [Category.assoc, pullback.condition])

/-- The module `F'` on `U'`. -/
abbrev baseChangeModule (s : T ⟶ S) : (pullback (g ≫ f) s).Modules :=
  (Scheme.Modules.pullback (pullback.fst (g ≫ f) s)).obj F

variable {a : P ⟶ U} {b : P ⟶ T} {c : Q ⟶ X} {d : Q ⟶ T} {k : P ⟶ Q}

/-- The sheaf `Rⁿg'_*F'` is coherent if and only if it is coherent for other fibre products `P` and `Q` in place of `U'` and
`X'`. -/
theorem isCoherent_rightDerived_iff_of_isPullback [LocallyOfFiniteType f] [IsLocallyNoetherian T] (s : T ⟶ S)
    (sqP : IsPullback a b (g ≫ f) s) (sqQ : IsPullback c d f s) (h₁ : k ≫ c = a ≫ g) (h₂ : k ≫ d = b) (n : ℕ) :
    SheafOfModules.IsCoherent (((Scheme.Modules.pushforward k).rightDerived n).obj ((Scheme.Modules.pullback a).obj F)) ↔
      SheafOfModules.IsCoherent
        (((Scheme.Modules.pushforward (baseChangeMap g f s)).rightDerived n).obj (baseChangeModule g f F s)) := by
  have : LocallyOfFiniteType d := MorphismProperty.of_isPullback sqQ inferInstance
  have : IsLocallyNoetherian Q := LocallyOfFiniteType.isLocallyNoetherian d
  have : IsLocallyNoetherian (pullback f s) := LocallyOfFiniteType.isLocallyNoetherian (pullback.snd f s)
  let eP : P ≅ pullback (g ≫ f) s := sqP.isoPullback
  let eQ : Q ≅ pullback f s := sqQ.isoPullback
  have haP : eP.hom ≫ pullback.fst (g ≫ f) s = a := sqP.isoPullback_hom_fst
  have hk : eP.hom ≫ baseChangeMap g f s = k ≫ eQ.hom := by
    refine pullback.hom_ext ?_ ?_
    · simp only [Category.assoc, pullback.lift_fst]
      rw [sqP.isoPullback_hom_fst_assoc, sqQ.isoPullback_hom_fst, h₁]
    · simp only [Category.assoc, pullback.lift_snd]
      rw [sqP.isoPullback_hom_snd, sqQ.isoPullback_hom_snd, h₂]
  let N := (Scheme.Modules.pullback a).obj F
  let e₁ : N ≅ (Scheme.Modules.pullback eP.hom).obj (baseChangeModule g f F s) :=
    ((Scheme.Modules.pullbackComp eP.hom (pullback.fst (g ≫ f) s)).app F ≪≫
      (Scheme.Modules.pullbackCongr haP).app F).symm
  let e₂ : (Scheme.Modules.pushforward eQ.hom).obj (((Scheme.Modules.pushforward k).rightDerived n).obj N) ≅
      ((Scheme.Modules.pushforward (baseChangeMap g f s)).rightDerived n).obj (baseChangeModule g f F s) :=
    (rightDerivedPushforwardCompIsIso k eQ.hom N n).symm ≪≫
      (ExposeI.rightDerivedFunctorIso (Scheme.Modules.pushforwardCongr hk.symm) n).app N ≪≫
        ((Scheme.Modules.pushforward (eP.hom ≫ baseChangeMap g f s)).rightDerived n).mapIso e₁ ≪≫
          rightDerivedPushforwardIsoOfIsIso eP.hom (baseChangeMap g f s) _ n
  rw [← isCoherent_pushforward_iff_of_isIso eQ.hom]
  exact ⟨fun _ ↦ Stacks.AlgebraicGeometry.CoherentDevissage.isCoherent_of_iso
      (R := (pullback f s).ringCatSheaf) e₂.symm,
    fun _ ↦ Stacks.AlgebraicGeometry.CoherentDevissage.isCoherent_of_iso (R := (pullback f s).ringCatSheaf) e₂⟩

end Square

section Conditions

variable {U X S : Scheme.{u}} (g : U ⟶ X) (f : X ⟶ S) (F : U.Modules) (n : ℕ)

/-- XII.5.7 (i): `Rⁿg'_*F'` is coherent for every `Spec A → S` with `A` noetherian. -/
def UniversallyCoherentImage : Prop :=
  ∀ (A : CommRingCat.{u}) [IsNoetherianRing A] (s : Spec A ⟶ S), SheafOfModules.IsCoherent
    (((Scheme.Modules.pushforward (baseChangeMap g f s)).rightDerived n).obj (baseChangeModule g f F s))

variable {A : CommRingCat.{u}} (J : Ideal A) (s : Spec A ⟶ S)

/-- The map `U' ×_A Spec(⨁ Jᵐ) → X' ×_A Spec(⨁ Jᵐ)`. -/
abbrev reesBaseChangeMap : reesScheme J (pullback.snd (g ≫ f) s) ⟶ reesScheme J (pullback.snd f s) :=
  pullback.lift (reesFst J (pullback.snd (g ≫ f) s) ≫ baseChangeMap g f s) (reesSnd J (pullback.snd (g ≫ f) s)) (by
    rw [Category.assoc, pullback.lift_snd, pullback.condition])

/-- The map `U' ×_A Spec(⨁ Jᵐ/Jᵐ⁺¹) → X' ×_A Spec(⨁ Jᵐ/Jᵐ⁺¹)`. -/
abbrev gradedBaseChangeMap : gradedScheme J (pullback.snd (g ≫ f) s) ⟶ gradedScheme J (pullback.snd f s) :=
  pullback.lift (gradedι J (pullback.snd (g ≫ f) s) ≫ reesBaseChangeMap g f J s)
    (gradedSnd J (pullback.snd (g ≫ f) s)) (by
      rw [Category.assoc, pullback.lift_snd, pullback.condition])

/-- XII.5.7 (ii): `⨁ Rⁿg'_*(JᵐF')` is of finite type over `⨁ Jᵐ𝒪_{X'}`, for every `Spec A → S` with `A` noetherian and
every ideal `J` of `A`. -/
def UniversallyFiniteRees : Prop :=
  ∀ (A : CommRingCat.{u}) [IsNoetherianRing A] (s : Spec A ⟶ S) (J : Ideal A), SheafOfModules.IsCoherent
    (((Scheme.Modules.pushforward (reesBaseChangeMap g f J s)).rightDerived n).obj
      (reesSheaf J (pullback.snd (g ≫ f) s) (baseChangeModule g f F s)))

/-- XII.5.7 (iii): `⨁ Rⁿg'_*(JᵐF'/Jᵐ⁺¹F')` is of finite type over `⨁ Jᵐ𝒪_{X'}/Jᵐ⁺¹𝒪_{X'}`, for every `Spec A → S` with
`A` noetherian and every ideal `J` of `A`. -/
def UniversallyFiniteGradedPieces : Prop :=
  ∀ (A : CommRingCat.{u}) [IsNoetherianRing A] (s : Spec A ⟶ S) (J : Ideal A), SheafOfModules.IsCoherent
    (((Scheme.Modules.pushforward (gradedBaseChangeMap g f J s)).rightDerived n).obj
      (gradedSheaf J (pullback.snd (g ≫ f) s) (baseChangeModule g f F s)))

theorem isPullback_rees_comp (h : U ⟶ S) :
    IsPullback (reesFst J (pullback.snd h s) ≫ pullback.fst h s) (reesSnd J (pullback.snd h s)) h
      (Spec.map (reesMap J) ≫ s) :=
  ((isPullback_rees J (pullback.snd h s)).flip.paste_vert (IsPullback.of_hasPullback h s).flip).flip

theorem isPullback_graded_comp (h : U ⟶ S) :
    IsPullback (gradedι J (pullback.snd h s) ≫ reesFst J (pullback.snd h s) ≫ pullback.fst h s)
      (gradedSnd J (pullback.snd h s)) h (Spec.map (reesToGraded J) ≫ Spec.map (reesMap J) ≫ s) :=
  ((IsPullback.of_hasPullback _ _).flip.paste_vert (isPullback_rees_comp J s h).flip).flip

theorem reesBaseChangeMap_fst :
    reesBaseChangeMap g f J s ≫ reesFst J (pullback.snd f s) ≫ pullback.fst f s =
      (reesFst J (pullback.snd (g ≫ f) s) ≫ pullback.fst (g ≫ f) s) ≫ g := by
  rw [pullback.lift_fst_assoc, Category.assoc, pullback.lift_fst, Category.assoc]

theorem gradedBaseChangeMap_fst :
    gradedBaseChangeMap g f J s ≫ gradedι J (pullback.snd f s) ≫ reesFst J (pullback.snd f s) ≫ pullback.fst f s =
      (gradedι J (pullback.snd (g ≫ f) s) ≫ reesFst J (pullback.snd (g ≫ f) s) ≫ pullback.fst (g ≫ f) s) ≫ g := by
  rw [pullback.lift_fst_assoc, Category.assoc, reesBaseChangeMap_fst, Category.assoc, Category.assoc]
  rfl

/-- If `J = 0`, then `A → ⨁ Jᵐ` is bijective. -/
theorem bijective_algebraMap_reesAlgebra_bot :
    Function.Bijective (algebraMap A (reesAlgebra (⊥ : Ideal A))) := by
  refine ⟨fun a b h ↦ Polynomial.C_injective (congrArg Subtype.val h), fun p ↦ ⟨p.1.coeff 0, Subtype.ext ?_⟩⟩
  change Polynomial.C (p.1.coeff 0) = p.1
  ext i
  rw [Polynomial.coeff_C]
  split_ifs with h
  · rw [h]
  · have := (mem_reesAlgebra_iff _ _).1 p.2 i
    rw [Ideal.bot_pow h, Ideal.mem_bot] at this
    exact this.symm

instance isIso_SpecMap_reesMap_bot : IsIso (Spec.map (reesMap (⊥ : Ideal A))) := by
  have : IsIso (reesMap (⊥ : Ideal A)) :=
    (ConcreteCategory.isIso_iff_bijective _).2 bijective_algebraMap_reesAlgebra_bot
  infer_instance

/-- If `J = 0`, then `⨁ Jᵐ → ⨁ Jᵐ/Jᵐ⁺¹` is bijective. -/
theorem bijective_reesToGraded_bot : Function.Bijective (reesToGraded (⊥ : Ideal A)) := by
  refine ⟨?_, Ideal.Quotient.mk_surjective⟩
  change Function.Injective (Ideal.Quotient.mk ((⊥ : Ideal A).map (algebraMap A (reesAlgebra (⊥ : Ideal A)))))
  rw [RingHom.injective_iff_ker_eq_bot, Ideal.mk_ker, Ideal.map_bot]

instance isIso_SpecMap_reesToGraded_bot : IsIso (Spec.map (reesToGraded (⊥ : Ideal A))) := by
  have : IsIso (reesToGraded (⊥ : Ideal A)) :=
    (ConcreteCategory.isIso_iff_bijective _).2 bijective_reesToGraded_bot
  infer_instance

variable [LocallyOfFiniteType f] [F.IsQuasicoherent] (hF : IsFlatOver (g ≫ f).toLRSHom.toShHom F)

include hF in
omit [LocallyOfFiniteType f] in
/-- If `F` is flat over `S`, the Rees module of `F'` is an inverse image of `F`. -/
def reesSheafBaseChangeIso :
    reesSheaf J (pullback.snd (g ≫ f) s) (baseChangeModule g f F s) ≅
      (Scheme.Modules.pullback (reesFst J (pullback.snd (g ≫ f) s) ≫ pullback.fst (g ≫ f) s)).obj F :=
  (reesFlatIso J _ _ (isFlatOver_pullback_of_isPullback (IsPullback.of_hasPullback (g ≫ f) s) F hF)).symm ≪≫
    (Scheme.Modules.pullbackComp (reesFst J (pullback.snd (g ≫ f) s)) (pullback.fst (g ≫ f) s)).app F

include hF in
omit [LocallyOfFiniteType f] in
/-- If `F` is flat over `S`, the module `⨁ JᵐF'/Jᵐ⁺¹F'` is an inverse image of `F`. -/
def gradedSheafBaseChangeIso :
    gradedSheaf J (pullback.snd (g ≫ f) s) (baseChangeModule g f F s) ≅
      (Scheme.Modules.pullback (gradedι J (pullback.snd (g ≫ f) s) ≫
        reesFst J (pullback.snd (g ≫ f) s) ≫ pullback.fst (g ≫ f) s)).obj F :=
  (Scheme.Modules.pullback (gradedι J (pullback.snd (g ≫ f) s))).mapIso (reesSheafBaseChangeIso g f F J s hF) ≪≫
    (Scheme.Modules.pullbackComp (gradedι J (pullback.snd (g ≫ f) s))
      (reesFst J (pullback.snd (g ≫ f) s) ≫ pullback.fst (g ≫ f) s)).app F

include hF in
/-- **XII.5.7**, for `F` flat over `S`: let `f : X → S` be locally of finite type, `g : U → X` a morphism, `F` a quasi-coherent
module on `U`, flat over `S`, and `n` an integer. The conditions (i), (ii), (iii) of 5.7 are equivalent.

SGA does not ask that `F` is flat, but the statement is false without it. SGA takes any noetherian `S'`, here it is affine;
the conditions are local on `S'`. Here `S` is any scheme, and `g` any morphism. -/
theorem universalCoherence_tfae :
    List.TFAE [UniversallyCoherentImage g f F n, UniversallyFiniteRees g f F n, UniversallyFiniteGradedPieces g f F n] := by
  -- (ii) says that a certain direct image of an inverse image of `F` is coherent; the same for (iii)
  have hrees : ∀ (A : CommRingCat.{u}) [IsNoetherianRing A] (s : Spec A ⟶ S) (J : Ideal A),
      SheafOfModules.IsCoherent (((Scheme.Modules.pushforward (reesBaseChangeMap g f J s)).rightDerived n).obj
        (reesSheaf J (pullback.snd (g ≫ f) s) (baseChangeModule g f F s))) ↔
      SheafOfModules.IsCoherent (((Scheme.Modules.pushforward (reesBaseChangeMap g f J s)).rightDerived n).obj
        ((Scheme.Modules.pullback (reesFst J (pullback.snd (g ≫ f) s) ≫ pullback.fst (g ≫ f) s)).obj F)) := by
    intro A _ s J
    let e := ((Scheme.Modules.pushforward (reesBaseChangeMap g f J s)).rightDerived n).mapIso
      (reesSheafBaseChangeIso g f F J s hF)
    exact ⟨fun _ ↦ Stacks.AlgebraicGeometry.CoherentDevissage.isCoherent_of_iso
        (R := (reesScheme J (pullback.snd f s)).ringCatSheaf) e.symm,
      fun _ ↦ Stacks.AlgebraicGeometry.CoherentDevissage.isCoherent_of_iso
        (R := (reesScheme J (pullback.snd f s)).ringCatSheaf) e⟩
  have hgraded : ∀ (A : CommRingCat.{u}) [IsNoetherianRing A] (s : Spec A ⟶ S) (J : Ideal A),
      SheafOfModules.IsCoherent (((Scheme.Modules.pushforward (gradedBaseChangeMap g f J s)).rightDerived n).obj
        (gradedSheaf J (pullback.snd (g ≫ f) s) (baseChangeModule g f F s))) ↔
      SheafOfModules.IsCoherent (((Scheme.Modules.pushforward (gradedBaseChangeMap g f J s)).rightDerived n).obj
        ((Scheme.Modules.pullback (gradedι J (pullback.snd (g ≫ f) s) ≫
          reesFst J (pullback.snd (g ≫ f) s) ≫ pullback.fst (g ≫ f) s)).obj F)) := by
    intro A _ s J
    let e := ((Scheme.Modules.pushforward (gradedBaseChangeMap g f J s)).rightDerived n).mapIso
      (gradedSheafBaseChangeIso g f F J s hF)
    exact ⟨fun _ ↦ Stacks.AlgebraicGeometry.CoherentDevissage.isCoherent_of_iso
        (R := (gradedScheme J (pullback.snd f s)).ringCatSheaf) e.symm,
      fun _ ↦ Stacks.AlgebraicGeometry.CoherentDevissage.isCoherent_of_iso
        (R := (gradedScheme J (pullback.snd f s)).ringCatSheaf) e⟩
  have h12 : UniversallyCoherentImage g f F n → UniversallyFiniteRees g f F n := fun h A _ s J ↦
    (hrees A s J).2 ((isCoherent_rightDerived_iff_of_isPullback g f F (Spec.map (reesMap J) ≫ s)
      (isPullback_rees_comp J s (g ≫ f)) (isPullback_rees_comp J s f) (reesBaseChangeMap_fst g f J s)
      (pullback.lift_snd _ _ _) n).2 (h (reesRing J) (Spec.map (reesMap J) ≫ s)))
  have h13 : UniversallyCoherentImage g f F n → UniversallyFiniteGradedPieces g f F n := fun h A _ s J ↦
    (hgraded A s J).2 ((isCoherent_rightDerived_iff_of_isPullback g f F
      (Spec.map (reesToGraded J) ≫ Spec.map (reesMap J) ≫ s)
      (isPullback_graded_comp J s (g ≫ f)) (isPullback_graded_comp J s f) (gradedBaseChangeMap_fst g f J s)
      (pullback.lift_snd _ _ _) n).2 (h (gradedRing J) (Spec.map (reesToGraded J) ≫ Spec.map (reesMap J) ≫ s)))
  have h21 : UniversallyFiniteRees g f F n → UniversallyCoherentImage g f F n := fun h A _ s ↦ by
    have e : ∀ {V : Scheme.{u}} (v : V ⟶ S), IsPullback (reesFst (⊥ : Ideal A) (pullback.snd v s) ≫ pullback.fst v s)
        (reesSnd (⊥ : Ideal A) (pullback.snd v s) ≫ Spec.map (reesMap (⊥ : Ideal A))) v s := fun v ↦ by
      have h1 := isPullback_rees_comp (⊥ : Ideal A) s v
      exact h1.of_iso (Iso.refl _) (Iso.refl _) (asIso (Spec.map (reesMap (⊥ : Ideal A)))) (Iso.refl _)
        (by simp) (by simp) (by simp) (by simp)
    refine (isCoherent_rightDerived_iff_of_isPullback g f F s (e (g ≫ f)) (e f) (reesBaseChangeMap_fst g f ⊥ s) ?_ n).1
      ((hrees A s ⊥).1 (h A s ⊥))
    rw [pullback.lift_snd_assoc]
  have h31 : UniversallyFiniteGradedPieces g f F n → UniversallyCoherentImage g f F n := fun h A _ s ↦ by
    have e : ∀ {V : Scheme.{u}} (v : V ⟶ S), IsPullback
        (gradedι (⊥ : Ideal A) (pullback.snd v s) ≫ reesFst (⊥ : Ideal A) (pullback.snd v s) ≫ pullback.fst v s)
        (gradedSnd (⊥ : Ideal A) (pullback.snd v s) ≫ Spec.map (reesToGraded (⊥ : Ideal A)) ≫
          Spec.map (reesMap (⊥ : Ideal A))) v s := fun v ↦ by
      have h1 := isPullback_graded_comp (⊥ : Ideal A) s v
      exact h1.of_iso (Iso.refl _) (Iso.refl _)
        (asIso (Spec.map (reesToGraded (⊥ : Ideal A)) ≫ Spec.map (reesMap (⊥ : Ideal A)))) (Iso.refl _)
        (by simp) (by simp) (by simp) (by simp)
    refine (isCoherent_rightDerived_iff_of_isPullback g f F s (e (g ≫ f)) (e f) (gradedBaseChangeMap_fst g f ⊥ s) ?_ n).1
      ((hgraded A s ⊥).1 (h A s ⊥))
    rw [pullback.lift_snd_assoc]
  tfae_have 1 → 2 := h12
  tfae_have 2 → 1 := h21
  tfae_have 1 → 3 := h13
  tfae_have 3 → 1 := h31
  tfae_finish

end Conditions

end SGA.SGA2.ExposeXII
