/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA2.ExposeXII.FormalLayerSequence
import StacksFrontier.AlgebraicGeometry.AmpleTwistAcyclicity.Basic
import StacksFrontier.AlgebraicGeometry.AmpleSectionConnected.GlobalSectionsBijective
import SGA.Foundations.Cohomology.TruncatedLeray

/-!
# SGA 2, Exposé XII, 3.2 and 3.3: the sections of a formal module

Let `f : X → W` be proper, `W` affine and noetherian, `L` ample on `X`, `t` a section of `L`, `X₀ = V(t)`, and
`F̂ = (F_n)` a coherent module on the formal completion of `X` along `X₀`. Suppose that `t` is `F̂`-regular, that `F₀` is
flat over `W`, and that, on every fibre, `F₀` has depth `≥ 2` at the closed points. Write `F̂(d) = (F_n(d))`, and
`f_*F̂(d)` for the limit of the modules `f_*F_n(d)`.

* `isCoherent_limit_pushforward_of_relativeDepth`: `f_*F̂(d)` is coherent for every `d` (**XII.3.2 (i)**). The maps
  `f_*F_{n+1}(d) → f_*F_n(d)` are isomorphisms for `n` large.
* `exists_epi_pullback_limit_of_relativeDepth`: for `d` large, `f^*f_*F̂(d) → F̂(d)` is surjective (**XII.3.2 (ii)**).
* `exists_range_eq_of_relativeDepth`: the modules `⨁ Γ(X, F_n(d))` (`d` an integer) satisfy the Mittag-Leffler condition
  (**XII.3.3**).

SGA proves 3.3 and 3.2 first, and deduces 3.1. Here 3.1 is proved without them
(`isCompletionOfCoherent_zeroScheme_of_relativeDepth`), and 3.2 (ii) and 3.3 are deduced from it.
-/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open Stacks.Divisors (twistPow)
open Stacks.Algebraization (tensorPowScheme)

namespace SGA.SGA2.ExposeXII

section Vanishing

variable {X : Scheme.{u}} (L : X.Modules) [Stacks.Ample.IsInvertibleModule X L]

/-- `(F ⊗ L^a) ⊗ L^b ≅ F ⊗ L^(a + b)`. -/
def twistPowTwistPowIso (F : X.Modules) (a b : ℤ) : twistPow L (twistPow L F a) b ≅ twistPow L F (a + b) :=
  Stacks.SheafOfModules.Invertible.tensorProductAssociator X.presheaf
      (Stacks.SheafInternalHom.isSheaf_structureRingPresheaf X) F (tensorPowScheme X L a) (tensorPowScheme X L b) ≪≫
    Stacks.SheafOfModules.Invertible.tensorProductIso X.presheaf
      (Stacks.SheafInternalHom.isSheaf_structureRingPresheaf X) (Iso.refl F) (twistPowTensorPowIso L a b)

/-- A twisted short exact sequence. -/
theorem exists_shortExact_twist {G A C : X.Modules} (a d : ℤ) (g : A ⟶ C)
    (h : ∃ (T : ShortComplex X.Modules) (_ : T.ShortExact) (_ : T.X₁ ≅ twistPow L G a) (e₂ : T.X₂ ≅ A) (e₃ : T.X₃ ≅ C),
      T.g ≫ e₃.hom = e₂.hom ≫ g) :
    ∃ (T : ShortComplex X.Modules) (_ : T.ShortExact) (_ : T.X₁ ≅ (twistPowFunctor L (a + d)).obj G)
      (e₂ : T.X₂ ≅ (twistPowFunctor L d).obj A) (e₃ : T.X₃ ≅ (twistPowFunctor L d).obj C),
      T.g ≫ e₃.hom = e₂.hom ≫ (twistPowFunctor L d).map g := by
  obtain ⟨T, hT, e₁, e₂, e₃, h⟩ := h
  have key : ∀ (Φ : X.Modules ⥤ X.Modules) [Φ.PreservesZeroMorphisms], (T.map Φ).ShortExact →
      ((Φ.obj (twistPow L G a)) ≅ (twistPowFunctor L (a + d)).obj G) →
      ∃ (T : ShortComplex X.Modules) (_ : T.ShortExact) (_ : T.X₁ ≅ (twistPowFunctor L (a + d)).obj G)
        (e₂ : T.X₂ ≅ Φ.obj A) (e₃ : T.X₃ ≅ Φ.obj C), T.g ≫ e₃.hom = e₂.hom ≫ Φ.map g := by
    intro Φ _ hΦ e
    have h1 : Φ.map T.g ≫ Φ.map e₃.hom = Φ.map e₂.hom ≫ Φ.map g := by
      rw [← Φ.map_comp, ← Φ.map_comp, h]
    exact ⟨T.map Φ, hΦ, (Φ.mapIso e₁).trans e, Φ.mapIso e₂, Φ.mapIso e₃, h1⟩
  exact key _ (shortExact_map_twistPowFunctor L d hT) (twistPowTwistPowIso L G a d)

variable [IsLocallyNoetherian X] (t : Γ(L, ⊤))
  (F : Stacks.Coherent.CoherentAdicSystems (zeroScheme X L t)) (hF : IsRegularAlong (zeroScheme X L t) F.obj)

include hF in
/-- The exact sequence `0 → F_n(d - (j+1)) → F_{n+j+1}(d) → F_j(d) → 0`. -/
theorem exists_shortExact_transition_twist (n j : ℕ) (d : ℤ) :
    ∃ (T : ShortComplex X.Modules) (_ : T.ShortExact)
      (_ : T.X₁ ≅ (twistPowFunctor L (-((j + 1 : ℕ) : ℤ) + d)).obj (F.obj.obj (op n)))
      (e₂ : T.X₂ ≅ (twistPowFunctor L d).obj (F.obj.obj (op (n + (j + 1)))))
      (e₃ : T.X₃ ≅ (twistPowFunctor L d).obj (F.obj.obj (op j))),
      T.g ≫ e₃.hom = e₂.hom ≫
        (twistPowFunctor L d).map (F.obj.map (homOfLE (by omega : j ≤ n + (j + 1))).op) :=
  exists_shortExact_twist L _ d _ (exists_shortExact_transition L t F hF n j)

include hF in
/-- If `H⁰` and `H¹` of `F₀(m)` vanish for `m ≤ m₀`, the same is true of all `F_n(m)`. -/
theorem isZero_Hgroup_twistPow_formal (m₀ : ℤ)
    (hvan : ∀ m ≤ m₀, ∀ i ≤ 1, IsZero (Hgroup X.ringCatSheaf ⊤ i (twistPow L (F.obj.obj (op 0)) m)))
    (n : ℕ) (m : ℤ) (hm : m ≤ m₀) (i : ℕ) (hi : i ≤ 1) :
    IsZero (Hgroup X.ringCatSheaf ⊤ i (twistPow L (F.obj.obj (op n)) m)) := by
  induction n with
  | zero => exact hvan m hm i hi
  | succ n ih =>
    obtain ⟨T, hT, e₁, e₂, e₃, -⟩ := exists_shortExact_transition_twist L t F hF 0 n m
    rw [Nat.zero_add] at e₂
    let H : X.Modules ⥤ AddCommGrpCat.{u} := Hfunctor X.ringCatSheaf ⊤ i
    have h1 : IsZero (H.obj T.X₁) := (hvan _ (by omega) i hi).of_iso (H.mapIso e₁)
    have h3 : IsZero (H.obj T.X₃) := ih.of_iso (H.mapIso e₃)
    exact (Stacks.SerreAffinenessCriterion.isZero_hgroup_of_shortExact X ⊤ hT i h1 h3).of_iso (H.mapIso e₂).symm

include hF in
/-- If moreover `d ≤ m₀ + j + 1` and `n ≥ j`, the map `Γ(X, F_n(d)) → Γ(X, F_j(d))` is bijective. -/
theorem bijective_app_transition_twist (m₀ : ℤ)
    (hvan : ∀ m ≤ m₀, ∀ i ≤ 1, IsZero (Hgroup X.ringCatSheaf ⊤ i (twistPow L (F.obj.obj (op 0)) m)))
    (j : ℕ) (d : ℤ) (hd : d ≤ m₀ + (j + 1)) {n : ℕ} (hn : j ≤ n) :
    Function.Bijective (((twistPowFunctor L d).map (F.obj.map (homOfLE hn).op)).app ⊤) := by
  rcases hn.eq_or_lt with rfl | hlt
  · have h1 : F.obj.map (homOfLE hn).op = 𝟙 _ := F.obj.map_id _
    rw [h1, CategoryTheory.Functor.map_id]
    exact Function.bijective_id
  · obtain ⟨k, rfl⟩ : ∃ k, n = k + (j + 1) := ⟨n - (j + 1), by omega⟩
    obtain ⟨T, hT, e₁, e₂, e₃, h⟩ := exists_shortExact_transition_twist L t F hF k j d
    have hz := fun i hi ↦ isZero_Hgroup_twistPow_formal L t F hF m₀ hvan k (-((j + 1 : ℕ) : ℤ) + d)
      (by push_cast; omega) i hi
    have hz' : ∀ i ≤ 1, IsZero (Hgroup X.ringCatSheaf ⊤ i T.X₁) := fun i hi ↦
      (hz i hi).of_iso ((Hfunctor X.ringCatSheaf ⊤ i).mapIso e₁)
    have hbij : Function.Bijective (T.g.app ⊤) :=
      Stacks.AmpleSectionConnected.bijective_secF_map_g_of_isZero X ⊤ hT
        (Stacks.AmpleSectionConnected.isZero_secF_of_isZero_hgroup_zero _ _ _ (hz' 0 zero_le_one)) (hz' 1 le_rfl)
    let S : X.Modules ⥤ AddCommGrpCat.{u} := secF X.ringCatSheaf ⊤
    have b₂ : Function.Bijective (S.map e₂.inv) := ConcreteCategory.bijective_of_isIso _
    have b₃ : Function.Bijective (S.map e₃.hom) := ConcreteCategory.bijective_of_isIso _
    have hmap : (twistPowFunctor L d).map (F.obj.map (homOfLE hn).op) = e₂.inv ≫ T.g ≫ e₃.hom :=
      (Iso.eq_inv_comp e₂).2 h.symm
    have hS : ⇑(S.map ((twistPowFunctor L d).map (F.obj.map (homOfLE hn).op))) =
        S.map e₃.hom ∘ S.map T.g ∘ S.map e₂.inv := by
      rw [hmap, S.map_comp, S.map_comp]
      rfl
    have key : Function.Bijective (S.map ((twistPowFunctor L d).map (F.obj.map (homOfLE hn).op))) := by
      rw [hS]
      exact b₃.comp (Function.Bijective.comp hbij b₂)
    exact key

end Vanishing

section Generation

variable {X W : Scheme.{u}} (f : X ⟶ W)

/-- The direct image of a coherent module by a proper morphism is coherent. -/
theorem isCoherent_pushforward_of_proper [IsLocallyNoetherian W] [IsProper f] (M : X.Modules)
    (hM : SheafOfModules.IsCoherent M) : SheafOfModules.IsCoherent ((Scheme.Modules.pushforward f).obj M) :=
  (Stacks.AlgebraicGeometry.ProperMapping.isCoherent_higherDirectImage_zero_iff f M).1
    (ProperCoherenceWitness.higherDirectImageIsCoherent X W f inferInstance inferInstance M hM 0)

/-- Let `l ⊣ r` be adjoint functors, and let `M` be a quotient of a sum of copies of an object `l(V)`. Then
`l(r(M)) → M` is an epimorphism. -/
theorem epi_counit_of_cofan {C D : Type*} [Category* C] [Category* D] {l : C ⥤ D} {r : D ⥤ C} (adj : l ⊣ r) {V : C}
    {U M : D} (e : U ≅ l.obj V) {ι : Type*} {c : Cofan fun _ : ι ↦ U} (hc : IsColimit c) (p : c.pt ⟶ M) (hp : Epi p) :
    Epi (adj.counit.app M) := by
  let g : ∀ _ : ι, U ⟶ l.obj (r.obj M) := fun i ↦ e.hom ≫ l.map (adj.homEquiv _ _ (e.inv ≫ c.inj i ≫ p))
  have hg : ∀ i, g i ≫ adj.counit.app M = c.inj i ≫ p := fun i ↦ by
    have h1 := adj.homEquiv_counit (X := V) (Y := M) (g := adj.homEquiv _ _ (e.inv ≫ c.inj i ≫ p))
    rw [Equiv.symm_apply_apply] at h1
    rw [Category.assoc, ← h1, Iso.hom_inv_id_assoc]
  have hfac : Cofan.IsColimit.desc hc g ≫ adj.counit.app M = p :=
    Cofan.IsColimit.hom_ext hc _ _ fun i ↦ by
      rw [← Category.assoc, Cofan.IsColimit.fac, hg]
  exact epi_of_epi_fac hfac

/-- If `M` is generated by its global sections, the map `f^*f_*M → M` is surjective. -/
theorem epi_counit_of_generatingSections {M : X.Modules} (σ : SheafOfModules.GeneratingSections M) :
    Epi ((Scheme.Modules.pullbackPushforwardAdjunction f).counit.app M) :=
  epi_counit_of_cofan (Scheme.Modules.pullbackPushforwardAdjunction f)
    (Stacks.AlgebraicGeometry.AffineBaseChange.pullbackUnitIso f).symm (SheafOfModules.isColimitFreeCofan σ.I)
    ((M.freeHomEquiv).symm σ.s) σ.epi

theorem epi_counit_of_iso {C D : Type*} [Category* C] [Category* D] {l : C ⥤ D} {r : D ⥤ C} (adj : l ⊣ r) {M N : D}
    (e : M ≅ N) (h : Epi (adj.counit.app M)) : Epi (adj.counit.app N) := by
  have h1 := adj.counit.naturality e.hom
  have h2 : Epi (adj.counit.app M ≫ e.hom) := epi_comp _ _
  have h3 : (r ⋙ l).map e.hom ≫ adj.counit.app N = adj.counit.app M ≫ e.hom := h1
  rw [← h3] at h2
  exact epi_of_epi ((r ⋙ l).map e.hom) _

/-- Let `l ⊣ r`, let `(F_n)` be a sequence with compatible maps `G → F_n`, and let `Φ` be a functor. If `l(r(Φ(G))) → Φ(G)`
and `Φ(G) → Φ(F_n)` are epimorphisms, so is `l(lim r(Φ(F_k))) → Φ(F_n)`. -/
theorem epi_map_limit_π {C D E : Type*} [Category* C] [Category* D] [Category* E] {l : C ⥤ D} {r : D ⥤ C} (adj : l ⊣ r)
    (F : ℕᵒᵖ ⥤ E) (Φ : E ⥤ D) {G : E} (p : ∀ n : ℕ, G ⟶ F.obj (op n))
    (hp : ∀ {a b : ℕ} (hab : a ≤ b), p b ≫ F.map (homOfLE hab).op = p a) (n : ℕ) [HasLimit (F ⋙ Φ ⋙ r)]
    (h1 : Epi (adj.counit.app (Φ.obj G))) (h2 : Epi (Φ.map (p n))) :
    Epi (l.map (limit.π (F ⋙ Φ ⋙ r) (op n)) ≫ adj.counit.app (Φ.obj (F.obj (op n)))) := by
  let c : Cone F :=
    { pt := G
      π := { app := fun n ↦ p n.unop
             naturality := fun a b g ↦ by
              have h := hp (leOfHom g.unop)
              exact (Category.id_comp _).trans h.symm } }
  let s : r.obj (Φ.obj G) ⟶ limit (F ⋙ Φ ⋙ r) := limit.lift (F ⋙ Φ ⋙ r) ((Φ ⋙ r).mapCone c)
  have hs : s ≫ limit.π (F ⋙ Φ ⋙ r) (op n) = r.map (Φ.map (p n)) := limit.lift_π _ _
  have key : l.map s ≫ l.map (limit.π (F ⋙ Φ ⋙ r) (op n)) ≫ adj.counit.app (Φ.obj (F.obj (op n))) =
      adj.counit.app (Φ.obj G) ≫ Φ.map (p n) := by
    rw [← Category.assoc, ← l.map_comp, hs]
    exact adj.counit.naturality (Φ.map (p n))
  have h3 : Epi (adj.counit.app (Φ.obj G) ≫ Φ.map (p n)) := epi_comp _ _
  rw [← key] at h3
  exact epi_of_epi (l.map s) _

/-- Compatible epimorphisms from `G` to a sequence `(K_n)` give compatible epimorphisms to an isomorphic sequence. -/
theorem exists_compatible_epi_of_iso {C : Type*} [Category* C] {K F : ℕᵒᵖ ⥤ C} (e : K ≅ F) {G : C}
    (q : ∀ n : ℕ, G ⟶ K.obj (op n)) (hqepi : ∀ n, Epi (q n))
    (hq : ∀ n, q (n + 1) ≫ K.map (homOfLE (Nat.le_succ n)).op = q n) :
    ∃ p : ∀ n : ℕ, G ⟶ F.obj (op n),
      (∀ n, Epi (p n)) ∧ ∀ {a b : ℕ} (hab : a ≤ b), p b ≫ F.map (homOfLE hab).op = p a := by
  have hp (n : ℕ) : (q (n + 1) ≫ e.hom.app (op (n + 1))) ≫ F.map (homOfLE (Nat.le_succ n)).op =
      q n ≫ e.hom.app (op n) := by
    rw [Category.assoc, ← e.hom.naturality, ← Category.assoc, hq]
  refine ⟨fun n ↦ q n ≫ e.hom.app (op n), fun n ↦ epi_comp _ _, fun {a b} hab ↦ ?_⟩
  induction b, hab using Nat.le_induction with
  | base =>
    have h1 : F.map (homOfLE (le_refl a)).op = 𝟙 _ := F.map_id _
    rw [h1, Category.comp_id]
  | succ b hab ih =>
    have h1 : F.map (homOfLE (hab.trans (Nat.le_succ b))).op =
        F.map (homOfLE (Nat.le_succ b)).op ≫ F.map (homOfLE hab).op := by
      rw [← Functor.map_comp]
      rfl
    refine Eq.trans ?_ ih
    change (q (b + 1) ≫ e.hom.app (op (b + 1))) ≫ _ = (q b ≫ e.hom.app (op b)) ≫ _
    rw [← hp b, h1, Category.assoc, Category.assoc, Category.assoc]

/-- If `F̂ = (F_n)` is the completion of a coherent module `G`, there are compatible surjective maps `G → F_n`. -/
theorem exists_compatible_epi_of_isCompletionOfCoherent [IsLocallyNoetherian X] {I : X.IdealSheafData}
    (F : Stacks.Coherent.CoherentAdicSystems I) (h : Stacks.Algebraization.IsCompletionOfCoherent I F) :
    ∃ (G : X.Modules) (_ : SheafOfModules.IsCoherent G) (p : ∀ n : ℕ, G ⟶ F.obj.obj (op n)),
      (∀ n, Epi (p n)) ∧ ∀ {a b : ℕ} (hab : a ≤ b), p b ≫ F.obj.map (homOfLE hab).op = p a := by
  obtain ⟨G, ⟨e⟩⟩ := h
  let K : ℕᵒᵖ ⥤ X.Modules := ((Stacks.Algebraization.completionFunctor X I).obj G).obj
  let q (n : ℕ) : G.obj ⟶ K.obj (op n) := Stacks.Algebraization.completionProjection X I G n
  have hq (n : ℕ) : q (n + 1) ≫ K.map (homOfLE (Nat.le_succ n)).op = q n :=
    Stacks.Algebraization.completionProjection_transition X I G n
  have hqepi (n : ℕ) : Epi (q n) := by
    have h1 : Epi (C := X.Modules) (cokernel.π (C := X.Modules)
        ((Stacks.Algebraization.idealPowerMultiple I (n + 1) G.obj).ι)) := coequalizer.π_epi
    have h2 : Epi (C := X.Modules) (eqToHom (C := X.Modules)
      (Stacks.Algebraization.completionFunctor_obj X I G n).symm) := IsIso.epi_of_iso _
    exact epi_comp' h1 h2
  obtain ⟨p, h1, h2⟩ := exists_compatible_epi_of_iso (F := F.obj) (K := K) e q hqepi hq
  exact ⟨G.obj, G.property, p, h1, fun {_ _} hab ↦ h2 hab⟩

end Generation

section Main

variable {X W : Scheme.{u}} [IsAffine W] [IsLocallyNoetherian W] (f : X ⟶ W) [IsProper f] (L : X.Modules)
  [Stacks.Ample.IsInvertibleModule X L] (hL : Stacks.Ample.IsAmple X L) (t : Γ(L, ⊤))
  (F : Stacks.Coherent.CoherentAdicSystems (zeroScheme X L t))

/-- The modules `f_*F_n(d)`. Their limit is SGA's `f̂_*(F̂(d))`. -/
def formalPushforward (d : ℤ) : ℕᵒᵖ ⥤ W.Modules :=
  F.obj ⋙ twistPowFunctor L d ⋙ Scheme.Modules.pushforward f

omit [IsAffine W] in
/-- The modules `f_*F_n(d)` are coherent. -/
theorem isCoherent_formalPushforward_obj (d : ℤ) (n : ℕ) :
    SheafOfModules.IsCoherent ((formalPushforward f L t F d).obj (op n)) := by
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  have : SheafOfModules.IsCoherent (F.obj.obj (op n)) := F.property.isCoherent n
  exact isCoherent_pushforward_of_proper f _ (Stacks.Divisors.isCoherent_twistPow L (F.obj.obj (op n)) d)

variable (hF : IsRegularAlong (zeroScheme X L t) F.obj)

include hF in
/-- If `H⁰` and `H¹` of `F₀(m)` vanish for `m ≤ m₀`, the map `f_*F_n(d) → f_*F_j(d)` is an isomorphism for
`d ≤ m₀ + j + 1` and `n ≥ j`. -/
theorem isIso_formalPushforward_map (m₀ : ℤ)
    (hvan : ∀ m ≤ m₀, ∀ i ≤ 1, IsZero (Hgroup X.ringCatSheaf ⊤ i (twistPow L (F.obj.obj (op 0)) m)))
    (j : ℕ) (d : ℤ) (hd : d ≤ m₀ + (j + 1)) {n : ℕ} (hn : j ≤ n) :
    IsIso ((formalPushforward f L t F d).map (homOfLE hn).op) := by
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  have h1 : SheafOfModules.IsCoherent ((formalPushforward f L t F d).obj (op n)) :=
    isCoherent_formalPushforward_obj f L t F d n
  have h2 : SheafOfModules.IsCoherent ((formalPushforward f L t F d).obj (op j)) :=
    isCoherent_formalPushforward_obj f L t F d j
  have : ((formalPushforward f L t F d).obj (op n)).IsQuasicoherent := _root_.isQuasicoherent_of_isCoherent _
  have : ((formalPushforward f L t F d).obj (op j)).IsQuasicoherent := _root_.isQuasicoherent_of_isCoherent _
  refine Stacks.AlgebraicGeometry.AffineBaseChange.isIso_of_isIso_app_top _ ?_
  exact (ConcreteCategory.isIso_iff_bijective _).2 (bijective_app_transition_twist L t F hF m₀ hvan j d hd hn)

include hF in
/-- If `H⁰` and `H¹` of `F₀(m)` vanish for `m` small, the maps `f_*F_n(d) → f_*F_j(d)`, `n ≥ j`, are isomorphisms for
`j` large. -/
theorem exists_isEventuallyConstantTo_formalPushforward
    (hvan : ∃ m₀ : ℤ, ∀ m ≤ m₀, ∀ i ≤ 1, IsZero (Hgroup X.ringCatSheaf ⊤ i (twistPow L (F.obj.obj (op 0)) m)))
    (d : ℤ) : ∃ j : ℕ, (formalPushforward f L t F d).IsEventuallyConstantTo (op j) := by
  obtain ⟨m₀, hm₀⟩ := hvan
  refine ⟨(d - m₀).toNat, fun i g ↦ ?_⟩
  obtain ⟨n, rfl⟩ : ∃ n, i = op n := ⟨i.unop, rfl⟩
  have hn : (d - m₀).toNat ≤ n := leOfHom g.unop
  exact isIso_formalPushforward_map f L t F hF m₀ hm₀ _ d (by have := Int.self_le_toNat (d - m₀); omega) hn

include hL hF in
/-- **XII.3.2 (i)**: let `f : X → W` be proper, `W` affine and noetherian, `L` ample on `X`, `t ∈ Γ(X, L)`, `X₀ = V(t)` and
`F̂ = (F_n)` a coherent module on the formal completion of `X` along `X₀`. Suppose that `t` is `F̂`-regular, that `F₀` is
flat over `W`, and that, on every fibre, `F₀` has depth `≥ 2` at the closed points. Then `f̂_*(F̂(d))` is coherent for
every `d`.

Compared with SGA: as in `isCompletionOfCoherent_zeroScheme_of_relativeDepth`. `f̂_*(F̂(d))` is the limit of the modules
`f_*F_n(d)`. -/
theorem isCoherent_limit_pushforward_of_relativeDepth
    (hflat : IsFlatOver f.toLRSHom.toShHom (F.obj.obj (op 0)))
    (hdepth : HasRelativeDepthGT f (F.obj.obj (op 0)) 1) (d : ℤ) :
    SheafOfModules.IsCoherent (limit (C := W.Modules) (formalPushforward f L t F d)) := by
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  have : SheafOfModules.IsCoherent (F.obj.obj (op 0)) := F.property.isCoherent 0
  obtain ⟨j, hj⟩ := exists_isEventuallyConstantTo_formalPushforward f L t F hF
    (exists_isZero_Hgroup_twistPow_of_relativeDepth f L hL _ hflat 1 hdepth) d
  have h1 : IsIso (limit.π (formalPushforward f L t F d) (op j)) := hj.isIso_π_of_isLimit (limit.isLimit _)
  have h2 := isCoherent_formalPushforward_obj f L t F d j
  let e : limit (formalPushforward f L t F d) ≅ (formalPushforward f L t F d).obj (op j) :=
    @asIso _ _ _ _ _ h1
  exact Stacks.AlgebraicGeometry.CoherentDevissage.isCoherent_of_iso (R := W.ringCatSheaf) e

include hL hF in
/-- **XII.3.2 (ii)**: in the situation of `isCoherent_limit_pushforward_of_relativeDepth`, the map
`f̂^*f̂_*(F̂(d)) → F̂(d)` is surjective for `d` large.

Compared with SGA: as for (i). The map is given by its components `f^*(lim f_*F_k(d)) → F_n(d)`. -/
theorem exists_epi_pullback_limit_of_relativeDepth
    (hflat : IsFlatOver f.toLRSHom.toShHom (F.obj.obj (op 0)))
    (hdepth : HasRelativeDepthGT f (F.obj.obj (op 0)) 1) :
    ∃ d₀ : ℤ, ∀ d ≥ d₀, ∀ n : ℕ, Epi ((Scheme.Modules.pullback f).map (limit.π (formalPushforward f L t F d) (op n)) ≫
      (Scheme.Modules.pullbackPushforwardAdjunction f).counit.app ((twistPowFunctor L d).obj (F.obj.obj (op n)))) := by
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  obtain ⟨G, hG, p, hpepi, hp⟩ := exists_compatible_epi_of_isCompletionOfCoherent F
    (isCompletionOfCoherent_zeroScheme_of_relativeDepth f L hL t F hF hflat hdepth)
  have hq := Stacks.AlgebraicGeometry.CoherentTFAE.isQuasicoherent_isFiniteType_of_isCoherent G
  obtain ⟨d₀, hd₀⟩ := Stacks.AmpleLocalGeneration.isEventuallyGloballyGenerated_of_isAmple L hL G hq.1 hq.2
  refine ⟨d₀, fun d hd n ↦ ?_⟩
  obtain ⟨σ, -⟩ := hd₀ d hd
  let Φ : X.Modules ⥤ X.Modules := twistPowFunctor L d
  let e₁ : Φ.obj G ≅ Scheme.Modules.tensorObj G (Stacks.Ample.tensorPowModule X L d) :=
    ((Stacks.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u} X.sheaf).obj G).mapIso (tensorPowSchemeIso L d)
  have hσ : Epi ((Scheme.Modules.pullbackPushforwardAdjunction f).counit.app (Φ.obj G)) :=
    epi_counit_of_iso _ (SheafOfModules.sheafTensorIso X.sheaf G (Stacks.Ample.tensorPowModule X L d) ≪≫ e₁.symm)
      (epi_counit_of_generatingSections f σ)
  have hΦ : Epi (Φ.map (p n)) := by
    have hS : (ShortComplex.mk (kernel.ι (p n)) (p n) (kernel.condition _)).ShortExact :=
      { exact := ShortComplex.exact_kernel _
        mono_f := inferInstanceAs (Mono (kernel.ι (p n)))
        epi_g := hpepi n }
    exact (shortExact_map_twistPowFunctor L d hS).epi_g
  exact epi_map_limit_π (Scheme.Modules.pullbackPushforwardAdjunction f) F.obj Φ p hp n hσ hΦ

include hL hF in
/-- **XII.3.3**: in the situation of `isCoherent_limit_pushforward_of_relativeDepth`, the modules
`G_n = ⨁ Γ(X, F_n(d))` (`d` an integer) satisfy the Mittag-Leffler condition: for every `k` there is an `m` such that all
`G_n` with `n ≥ m` have the same image in `G_k`.

Compared with SGA: as in `isCoherent_limit_pushforward_of_relativeDepth`. The images are compared degree by degree; `m`
does not depend on the degree `d`. -/
theorem exists_range_eq_of_relativeDepth
    (hflat : IsFlatOver f.toLRSHom.toShHom (F.obj.obj (op 0)))
    (hdepth : HasRelativeDepthGT f (F.obj.obj (op 0)) 1) (k : ℕ) :
    ∃ m : ℕ, ∃ hm : k ≤ m, ∀ (n : ℕ) (hn : m ≤ n) (d : ℤ),
      Set.range (((twistPowFunctor L d).map (F.obj.map (homOfLE (hm.trans hn)).op)).app ⊤) =
        Set.range (((twistPowFunctor L d).map (F.obj.map (homOfLE hm).op)).app ⊤) := by
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  have : SheafOfModules.IsCoherent (F.obj.obj (op 0)) := F.property.isCoherent 0
  obtain ⟨m₀, hm₀⟩ := exists_isZero_Hgroup_twistPow_of_relativeDepth f L hL _ hflat 1 hdepth
  obtain ⟨G, hG, p, hpepi, hp⟩ := exists_compatible_epi_of_isCompletionOfCoherent F
    (isCompletionOfCoherent_zeroScheme_of_relativeDepth f L hL t F hF hflat hdepth)
  -- for `d` large, the sections of `F_k(d)` come from `G(d)`
  have hS : (ShortComplex.mk (kernel.ι (p k)) (p k) (kernel.condition _)).ShortExact :=
    { exact := ShortComplex.exact_kernel _
      mono_f := inferInstanceAs (Mono (kernel.ι (p k)))
      epi_g := hpepi k }
  have hK : SheafOfModules.IsCoherent (kernel (p k)) :=
    Stacks.AlgebraicGeometry.RelativeSerreVanishing.isCoherent_X₁ hS hG (F.property.isCoherent k)
  obtain ⟨n₀, hn₀⟩ := Stacks.AlgebraicGeometry.AmpleTwistAcyclicity.absoluteVanishingOverAffineBase X W f inferInstance
    inferInstance inferInstance L hL (kernel (p k)) hK 1 one_pos
  have hsurj : ∀ d : ℤ, (n₀ : ℤ) ≤ d → Function.Surjective (((twistPowFunctor L d).map (p k)).app ⊤) := by
    intro d hd
    obtain ⟨n, rfl⟩ : ∃ n : ℕ, d = n := ⟨d.toNat, by omega⟩
    refine Stacks.SerreAffinenessCriterion.surjective_app_of_isZero_hgroup_one X ⊤
      (shortExact_map_twistPowFunctor L (n : ℤ) hS) ?_
    let e₁ : (twistPowFunctor L n).obj (kernel (p k)) ≅
        Scheme.Modules.tensorObj (kernel (p k)) (Stacks.Ample.tensorPowModule X L n) :=
      ((Stacks.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u} X.sheaf).obj (kernel (p k))).mapIso
        (tensorPowSchemeIso L n)
    exact (hn₀ n (by omega)).of_iso ((Hfunctor X.ringCatSheaf ⊤ 1).mapIso e₁)
  let j := (n₀ - m₀).toNat
  have hj : (n₀ : ℤ) - m₀ ≤ j := Int.self_le_toNat _
  refine ⟨max k j, le_max_left _ _, fun n hn d ↦ ?_⟩
  set Φ : X.Modules ⥤ X.Modules := twistPowFunctor L d with hΦ
  have hcomp : ∀ {a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c) (x : Γ(Φ.obj (F.obj.obj (op c)), ⊤)),
      (Φ.map (F.obj.map (homOfLE hab).op)).app ⊤ ((Φ.map (F.obj.map (homOfLE hbc).op)).app ⊤ x) =
        (Φ.map (F.obj.map (homOfLE (hab.trans hbc)).op)).app ⊤ x := by
    intro a b c hab hbc x
    have h1 : F.obj.map (homOfLE (hab.trans hbc)).op = F.obj.map (homOfLE hbc).op ≫ F.obj.map (homOfLE hab).op := by
      rw [← Functor.map_comp]
      rfl
    rw [h1, Φ.map_comp]
    rfl
  by_cases hd : (n₀ : ℤ) ≤ d
  · have hall : ∀ {a : ℕ} (ha : k ≤ a), Set.range ((Φ.map (F.obj.map (homOfLE ha).op)).app ⊤) = Set.univ := by
      intro a ha
      refine Set.range_eq_univ.2 fun y ↦ ?_
      obtain ⟨x, hx⟩ := hsurj d hd y
      refine ⟨(Φ.map (p a)).app ⊤ x, ?_⟩
      have h1 : Φ.map (p k) = Φ.map (p a) ≫ Φ.map (F.obj.map (homOfLE ha).op) := by
        rw [← Φ.map_comp, hp ha]
      have h2 : (Φ.map (p k)).app ⊤ x = y := hx
      rw [h1] at h2
      exact h2
    rw [hall, hall]
  · have hbij := bijective_app_transition_twist L t F hF m₀ hm₀ (max k j) d (by
      have := le_max_right k j
      push_cast
      omega) hn
    refine Set.Subset.antisymm ?_ ?_
    · rintro _ ⟨x, rfl⟩
      exact ⟨_, hcomp (le_max_left k j) hn x⟩
    · rintro _ ⟨x, rfl⟩
      obtain ⟨y, hy⟩ := hbij.2 x
      exact ⟨y, (hcomp (le_max_left k j) hn y).symm.trans (congrArg _ hy)⟩

end Main

end SGA.SGA2.ExposeXII
