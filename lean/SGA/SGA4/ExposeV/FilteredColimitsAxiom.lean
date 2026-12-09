/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Basic
import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Colim
import Mathlib.CategoryTheory.Abelian.Refinements
import Mathlib.CategoryTheory.Limits.FunctorCategory.EpiMono
import Mathlib.CategoryTheory.Limits.VanKampen
import Mathlib.CategoryTheory.Subobject.Limits

/-!
# SGA 4 V 0.1: two forms of the axiom AB 5

Let `A` be an abelian category with small sums.

* `UnionsMeet A`: V 0.1 (i), the axiom AB 5 as SGA states it. For a filtered increasing family of subobjects `X_i` of `X` and a subobject `Y` of `X`,
  `(⋃ X_i) ∩ Y = ⋃ (X_i ∩ Y)`. The union is the least upper bound.
* `unionsMeet_iff`: V 0.1, (i) ⇔ (ii). (ii) says that small filtered colimits commute with finite limits.
* `isUniversalColimit_of_isFiltered`: V 0.1, the last sentence. Filtered colimits are universal.

SGA supposes that `A` has a generator, and embeds `A` into a category of modules. The proof here does not need a generator. SGA says "pseudo-filtered" in (ii);
here "filtered". Sums are the other part of "pseudo-filtered", and they are exact under (ii) (mathlib `AB4.of_AB5`); the
form with "pseudo-filtered" is `unionsMeet_iff_pseudofiltered` (`PseudoFilteredColimits`).

Proof of (i) ⇒ (ii). Let `X → Y` be a monomorphism of filtered diagrams. An element of `colim X` comes from some `X_j`, because the union of the images of
the `X_j` is everything. If it dies in `colim Y`, then it dies already in some `Y_k`: the kernel of `Y_j → colim Y` is the union of the kernels of the
`Y_j → Y_k`. Both steps use (i). As `X_k → Y_k` is a monomorphism, the element dies in `X_k`.
-/

universe w v u

open CategoryTheory Limits

namespace SGA.SGA4.ExposeV

variable {A : Type u} [Category.{v} A] [Abelian A]

section Factors

/-- `t` factors through the subobject given by `m` iff it is `s ≫ m` for some `s`. -/
theorem mk_factors_iff_exists {X Y T : A} (m : Y ⟶ X) [Mono m] (t : T ⟶ X) : (Subobject.mk m).Factors t ↔ ∃ s : T ⟶ Y, s ≫ m = t :=
  Iff.rfl

omit [Abelian A] in
/-- A subobject is smaller than another one iff all arrows which factor through the first factor through the second. -/
theorem subobject_le_iff_factors {X : A} (P Q : Subobject X) : P ≤ Q ↔ ∀ (T : A) (t : T ⟶ X), P.Factors t → Q.Factors t :=
  ⟨fun h _ t ht => Subobject.factors_of_le t h ht, fun h =>
    Subobject.le_of_comm (Q.factorThru P.arrow (h _ _ P.factors_self)) (Subobject.factorThru_arrow _ _ _)⟩

/-- The image of `f` is contained in `Q` iff `f` factors through `Q`. -/
theorem imageSubobject_le_iff_factors {X Y : A} (f : Y ⟶ X) (Q : Subobject X) : imageSubobject f ≤ Q ↔ Q.Factors f := by
  refine ⟨fun h => Subobject.factors_of_le f h ?_, fun h => imageSubobject_le f (Q.factorThru f h) (Subobject.factorThru_arrow _ _ _)⟩
  have := Subobject.factors_comp_arrow (P := imageSubobject f) (factorThruImageSubobject f)
  rwa [imageSubobject_arrow_comp] at this

/-- An arrow which factors through the image of `f` comes from an arrow to the source of `f`, after a covering. -/
theorem exists_epi_of_factors_imageSubobject {X Y T : A} (f : Y ⟶ X) (t : T ⟶ X) (ht : (imageSubobject f).Factors t) :
    ∃ (T' : A) (e : T' ⟶ T) (x : T' ⟶ Y), Epi e ∧ x ≫ f = e ≫ t := by
  refine ⟨_, pullback.fst ((imageSubobject f).factorThru t ht) (factorThruImageSubobject f),
    pullback.snd ((imageSubobject f).factorThru t ht) (factorThruImageSubobject f), inferInstance, ?_⟩
  have h := congrArg (· ≫ (imageSubobject f).arrow) (pullback.condition (f := (imageSubobject f).factorThru t ht) (g := factorThruImageSubobject f))
  simp only [Category.assoc, Subobject.factorThru_arrow, imageSubobject_arrow_comp] at h
  exact h.symm

/-- An arrow is a monomorphism iff its kernel is zero. -/
theorem kernelSubobject_eq_bot_iff {X Y : A} (f : X ⟶ Y) : Mono f ↔ kernelSubobject f ≤ ⊥ := by
  rw [subobject_le_iff_factors]
  refine ⟨fun _ T t ht => ?_, fun h => Preadditive.mono_of_cancel_zero _ fun t ht => ?_⟩
  · rw [Subobject.bot_factors_iff_zero, ← cancel_mono f, (kernelSubobject_factors_iff f t).1 ht, zero_comp]
  · exact (Subobject.bot_factors_iff_zero t).1 (h _ t ((kernelSubobject_factors_iff f t).2 ht))

end Factors

variable (A) in
/-- V.0.1 (i), the second part of the axiom AB 5: `(⋃ X_i) ∩ Y = ⋃ (X_i ∩ Y)` for a filtered increasing family of subobjects `X_i` of `X` and a subobject
`Y` of `X`. -/
def UnionsMeet : Prop :=
  ∀ ⦃X : A⦄ ⦃ι : Type w⦄ [Nonempty ι] (S : ι → Subobject X) (_ : Directed (· ≤ ·) S) (T Y : Subobject X),
    IsLUB (Set.range S) T → IsLUB (Set.range fun i => S i ⊓ Y) (T ⊓ Y)

section Kernels

variable {J : Type w} [SmallCategory J] [IsFiltered J] [HasCoproducts.{w} A] [HasColimitsOfShape J A]

/-- The relation `x - f(x)` in the sum of all objects of a diagram. -/
noncomputable def relationMap (Y : J ⥤ A) (f : Σ a b : J, (a ⟶ b)) : Y.obj f.1 ⟶ ∐ Y.obj :=
  Sigma.ι Y.obj f.1 - Y.map f.2.2 ≫ Sigma.ι Y.obj f.2.1

/-- The relations that come from a finite set of arrows. -/
noncomputable def finiteRelations (Y : J ⥤ A) (F : Finset (Σ a b : J, (a ⟶ b))) : Subobject (∐ Y.obj) :=
  imageSubobject (Sigma.desc fun f : F => relationMap Y f.1)

theorem finiteRelations_le_iff (Y : J ⥤ A) (F : Finset (Σ a b : J, (a ⟶ b))) (Q : Subobject (∐ Y.obj)) :
    finiteRelations Y F ≤ Q ↔ ∀ f ∈ F, Q.Factors (relationMap Y f) := by
  rw [finiteRelations, imageSubobject_le_iff_factors]
  refine ⟨fun h f hf => ?_, fun h => ?_⟩
  · have := Subobject.factors_of_factors_right (Sigma.ι (fun f : F => Y.obj f.1.1) ⟨f, hf⟩) h
    rwa [Sigma.ι_desc] at this
  · have hfac : (Sigma.desc fun f : F => Q.factorThru (relationMap Y f.1) (h f.1 f.2)) ≫ Q.arrow =
        Sigma.desc fun f : F => relationMap Y f.1 := Sigma.hom_ext _ _ fun f => by
      rw [← Category.assoc, Sigma.ι_desc, Sigma.ι_desc, Subobject.factorThru_arrow]
    rw [← hfac]
    exact Subobject.factors_comp_arrow _

theorem finiteRelations_mono (Y : J ⥤ A) {F F' : Finset (Σ a b : J, (a ⟶ b))} (h : F ≤ F') :
    finiteRelations Y F ≤ finiteRelations Y F' :=
  (finiteRelations_le_iff Y F _).2 fun f hf => (finiteRelations_le_iff Y F' _).1 le_rfl f (h hf)

/-- The kernel of `∐ Y_j → colim Y` is the union of the subobjects of finite relations. -/
theorem isLUB_finiteRelations (Y : J ⥤ A) :
    IsLUB (Set.range (finiteRelations Y)) (kernelSubobject (Sigma.desc fun j => colimit.ι Y j)) := by
  refine ⟨?_, fun Q hQ => ?_⟩
  · rintro _ ⟨F, rfl⟩
    refine (finiteRelations_le_iff Y F _).2 fun f _ => (kernelSubobject_factors_iff _ _).2 ?_
    rw [relationMap, Preadditive.sub_comp, Category.assoc, Sigma.ι_desc, Sigma.ι_desc, colimit.w, sub_self]
  · have hrel (f : Σ a b : J, (a ⟶ b)) : relationMap Y f ≫ cokernel.π Q.arrow = 0 := by
      have hf : Q.Factors (relationMap Y f) := (finiteRelations_le_iff Y {f} Q).1 (hQ ⟨{f}, rfl⟩) f (Finset.mem_singleton_self f)
      rw [← Subobject.factorThru_arrow _ _ hf, Category.assoc, cokernel.condition, comp_zero]
    let c : Cocone Y := Cocone.mk (cokernel Q.arrow)
      { app := fun j => Sigma.ι Y.obj j ≫ cokernel.π Q.arrow
        naturality := fun a b f => by
          have := hrel ⟨a, b, f⟩
          rw [relationMap, Preadditive.sub_comp, sub_eq_zero, Category.assoc] at this
          exact this.symm.trans (Category.comp_id _).symm }
    have hc : (Sigma.desc fun j => colimit.ι Y j) ≫ colimit.desc Y c = cokernel.π Q.arrow := Sigma.hom_ext _ _ fun j => by
      rw [← Category.assoc, Sigma.ι_desc]
      exact colimit.ι_desc c j
    rw [subobject_le_iff_factors]
    intro T t ht
    have ht' := (kernelSubobject_factors_iff _ _).1 ht
    have h₀ : t ≫ cokernel.π Q.arrow = 0 := by rw [← hc, ← Category.assoc, ht', zero_comp]
    have := Subobject.factors_comp_arrow (P := Q) (Abelian.monoLift Q.arrow t h₀)
    rwa [Abelian.monoLift_comp] at this

/-- Under AB 5, the kernel of `Y_j → colim Y` is the union of the kernels of the `Y_j → Y_k`. -/
theorem isLUB_kernelSubobject_map (hA : UnionsMeet.{w} A) (Y : J ⥤ A) (j : J) :
    IsLUB (Set.range fun f : Σ k : J, (j ⟶ k) => kernelSubobject (Y.map f.2)) (kernelSubobject (colimit.ι Y j)) := by
  classical
  refine ⟨?_, fun U hU => ?_⟩
  · rintro _ ⟨f, rfl⟩
    rw [subobject_le_iff_factors]
    intro T t ht
    rw [kernelSubobject_factors_iff] at ht ⊢
    rw [← colimit.w Y f.2, ← Category.assoc, ht, zero_comp]
  · let N : Subobject (∐ Y.obj) := Subobject.mk ((kernelSubobject (colimit.ι Y j)).arrow ≫ Sigma.ι Y.obj j)
    have hNR : N ≤ kernelSubobject (Sigma.desc fun j => colimit.ι Y j) := by
      rw [subobject_le_iff_factors]
      intro T t ht
      obtain ⟨s, hs⟩ := (mk_factors_iff_exists _ _).1 ht
      rw [kernelSubobject_factors_iff, ← hs, Category.assoc, Category.assoc, Sigma.ι_desc, kernelSubobject_arrow_comp, comp_zero]
    have hlub := hA (finiteRelations Y) (Monotone.directed_le fun _ _ h => finiteRelations_mono Y h) _ N (isLUB_finiteRelations Y)
    rw [inf_eq_right.2 hNR] at hlub
    have hle : N ≤ Subobject.mk (U.arrow ≫ Sigma.ι Y.obj j) := by
      refine hlub.2 ?_
      rintro _ ⟨F, rfl⟩
      rw [subobject_le_iff_factors]
      intro T t ht
      obtain ⟨htR, htN⟩ := (Subobject.inf_factors t).1 ht
      obtain ⟨s, hs⟩ := (mk_factors_iff_exists _ _).1 htN
      let O : Finset J := insert j (F.image (fun f => f.1) ∪ F.image fun f => f.2.1)
      have hO₁ {f : Σ a b : J, (a ⟶ b)} (hf : f ∈ F) : f.1 ∈ O :=
        Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hf))
      have hO₂ {f : Σ a b : J, (a ⟶ b)} (hf : f ∈ F) : f.2.1 ∈ O :=
        Finset.mem_insert_of_mem (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hf))
      let H : Finset (Σ' (X Y : J) (_ : X ∈ O) (_ : Y ∈ O), X ⟶ Y) :=
        F.attach.image fun f => ⟨f.1.1, f.1.2.1, hO₁ f.2, hO₂ f.2, f.1.2.2⟩
      obtain ⟨k, τ, hτ⟩ := IsFiltered.sup_exists O H
      let ψ : ∐ Y.obj ⟶ Y.obj k := Sigma.desc fun a => if ha : a ∈ O then Y.map (τ ha) else 0
      have hψ {a : J} (ha : a ∈ O) : Sigma.ι Y.obj a ≫ ψ = Y.map (τ ha) := by
        rw [Sigma.ι_desc, dite_eq_left ha]
      have hRψ : finiteRelations Y F ≤ kernelSubobject ψ := (finiteRelations_le_iff Y F _).2 fun f hf => by
        rw [kernelSubobject_factors_iff, relationMap, Preadditive.sub_comp, Category.assoc, hψ (hO₁ hf), hψ (hO₂ hf), ← Y.map_comp,
          hτ (hO₁ hf) (hO₂ hf) (f := f.2.2) (Finset.mem_image.2 ⟨⟨f, hf⟩, Finset.mem_attach _ _, rfl⟩), sub_self]
      have htψ : t ≫ ψ = 0 := (kernelSubobject_factors_iff _ _).1 (Subobject.factors_of_le t hRψ htR)
      have hs₀ : (s ≫ (kernelSubobject (colimit.ι Y j)).arrow) ≫ Y.map (τ (Finset.mem_insert_self j _)) = 0 := by
        rw [← hψ, ← Category.assoc, Category.assoc s]
        exact (congrArg (· ≫ ψ) hs).trans htψ
      have hsU : U.Factors (s ≫ (kernelSubobject (colimit.ι Y j)).arrow) :=
        Subobject.factors_of_le _ (hU ⟨⟨k, _⟩, rfl⟩) ((kernelSubobject_factors_iff _ _).2 hs₀)
      refine (mk_factors_iff_exists _ _).2 ⟨U.factorThru _ hsU, ?_⟩
      rw [← Category.assoc, Subobject.factorThru_arrow, Category.assoc, hs]
    rw [subobject_le_iff_factors]
    intro T t ht
    have h₁ : N.Factors (t ≫ Sigma.ι Y.obj j) := by
      refine (mk_factors_iff_exists _ _).2 ⟨(kernelSubobject (colimit.ι Y j)).factorThru t ht, ?_⟩
      rw [← Category.assoc, Subobject.factorThru_arrow]
    obtain ⟨s, hs⟩ := (mk_factors_iff_exists _ _).1 (Subobject.factors_of_le _ hle h₁)
    rw [← Category.assoc, cancel_mono] at hs
    rw [← hs]
    exact Subobject.factors_comp_arrow _

/-- V.0.1, (i) ⇒ (ii), main step: under AB 5, filtered colimits keep monomorphisms. -/
theorem mono_colimMap (hA : UnionsMeet.{w} A) {X Y : J ⥤ A} (α : X ⟶ Y) [Mono α] : Mono (colimMap α) := by
  have hα (j : J) : Mono (α.app j) := (NatTrans.mono_iff_mono_app α).1 inferInstance j
  have : Nonempty J := IsFiltered.nonempty
  rw [kernelSubobject_eq_bot_iff]
  have hdir : Directed (· ≤ ·) fun j => imageSubobject (colimit.ι X j) := by
    have hle {a b : J} (f : a ⟶ b) : imageSubobject (colimit.ι X a) ≤ imageSubobject (colimit.ι X b) := by
      rw [imageSubobject_le_iff_factors, ← colimit.w X f]
      exact Subobject.factors_of_factors_right _ ((imageSubobject_le_iff_factors _ _).1 le_rfl)
    exact fun a b => ⟨IsFiltered.max a b, hle (IsFiltered.leftToMax a b), hle (IsFiltered.rightToMax a b)⟩
  have hlub : IsLUB (Set.range fun j => imageSubobject (colimit.ι X j)) ⊤ := by
    refine ⟨fun _ _ => le_top, fun Q hQ => ?_⟩
    have hQ' (j : J) : Q.Factors (colimit.ι X j) := (imageSubobject_le_iff_factors _ _).1 (hQ ⟨j, rfl⟩)
    let c : Cocone X := Cocone.mk (Q : A)
      { app := fun j => Q.factorThru _ (hQ' j)
        naturality := fun a b f => by
          refine Eq.trans ?_ (Category.comp_id _).symm
          rw [← cancel_mono Q.arrow, Category.assoc, Subobject.factorThru_arrow, Subobject.factorThru_arrow, colimit.w] }
    have hc : colimit.desc X c ≫ Q.arrow = 𝟙 _ := colimit.hom_ext fun j => by
      rw [← Category.assoc, colimit.ι_desc, Category.comp_id]
      exact Subobject.factorThru_arrow _ _ (hQ' j)
    exact Subobject.le_of_comm ((⊤ : Subobject (colimit X)).arrow ≫ colimit.desc X c) (by rw [Category.assoc, hc, Category.comp_id])
  have hmain := hA _ hdir ⊤ (kernelSubobject (colimMap α)) hlub
  rw [top_inf_eq] at hmain
  refine hmain.2 ?_
  rintro _ ⟨j, rfl⟩
  rw [subobject_le_iff_factors]
  intro T t ht
  obtain ⟨ht₁, ht₂⟩ := (Subobject.inf_factors t).1 ht
  rw [kernelSubobject_factors_iff] at ht₂
  obtain ⟨T', e, x, _, hx⟩ := exists_epi_of_factors_imageSubobject _ _ ht₁
  suffices h : x ≫ colimit.ι X j = 0 by
    rw [Subobject.bot_factors_iff_zero, ← cancel_epi e, ← hx, h, comp_zero]
  have hxker : (kernelSubobject (colimit.ι Y j)).Factors (x ≫ α.app j) := by
    rw [kernelSubobject_factors_iff, Category.assoc, ← ι_colimMap, ← Category.assoc, hx, Category.assoc, ht₂, comp_zero]
  have hdir' : Directed (· ≤ ·) fun f : Σ k : J, (j ⟶ k) => kernelSubobject (Y.map f.2) := by
    have hle {f : Σ k : J, (j ⟶ k)} {k : J} (g : f.1 ⟶ k) : kernelSubobject (Y.map f.2) ≤ kernelSubobject (Y.map (f.2 ≫ g)) := by
      rw [subobject_le_iff_factors]
      intro T t ht
      rw [kernelSubobject_factors_iff] at ht ⊢
      rw [Y.map_comp, ← Category.assoc, ht, zero_comp]
    intro f g
    refine ⟨⟨IsFiltered.coeq (f.2 ≫ IsFiltered.leftToMax f.1 g.1) (g.2 ≫ IsFiltered.rightToMax f.1 g.1),
      (f.2 ≫ IsFiltered.leftToMax f.1 g.1) ≫ IsFiltered.coeqHom _ _⟩, ?_, ?_⟩
    · have := hle (f := f) (IsFiltered.leftToMax f.1 g.1 ≫ IsFiltered.coeqHom (f.2 ≫ IsFiltered.leftToMax f.1 g.1)
        (g.2 ≫ IsFiltered.rightToMax f.1 g.1))
      rwa [← Category.assoc] at this
    · have := hle (f := g) (IsFiltered.rightToMax f.1 g.1 ≫ IsFiltered.coeqHom (f.2 ≫ IsFiltered.leftToMax f.1 g.1)
        (g.2 ≫ IsFiltered.rightToMax f.1 g.1))
      rwa [← Category.assoc, ← IsFiltered.coeq_condition] at this
  have : Nonempty (Σ k : J, (j ⟶ k)) := ⟨⟨j, 𝟙 j⟩⟩
  have hker := hA _ hdir' _ (Subobject.mk (α.app j)) (isLUB_kernelSubobject_map hA Y j)
  have hle : kernelSubobject (colimit.ι Y j) ⊓ Subobject.mk (α.app j) ≤
      Subobject.mk ((kernelSubobject (colimit.ι X j)).arrow ≫ α.app j) := by
    refine hker.2 ?_
    rintro _ ⟨f, rfl⟩
    rw [subobject_le_iff_factors]
    intro T t ht
    obtain ⟨ht₁, htα⟩ := (Subobject.inf_factors t).1 ht
    obtain ⟨s, hs⟩ := (mk_factors_iff_exists _ _).1 htα
    rw [kernelSubobject_factors_iff, ← hs, Category.assoc, ← α.naturality, ← Category.assoc] at ht₁
    have hsX : s ≫ X.map f.2 = 0 := by rw [← cancel_mono (α.app f.1), ht₁, zero_comp]
    have hsk : (kernelSubobject (colimit.ι X j)).Factors s := by
      rw [kernelSubobject_factors_iff, ← colimit.w X f.2, ← Category.assoc, hsX, zero_comp]
    refine (mk_factors_iff_exists _ _).2 ⟨(kernelSubobject (colimit.ι X j)).factorThru s hsk, ?_⟩
    rw [← Category.assoc, Subobject.factorThru_arrow, hs]
  obtain ⟨s, hs⟩ := (mk_factors_iff_exists _ _).1 (Subobject.factors_of_le _ hle
    ((Subobject.inf_factors (x ≫ α.app j)).2 ⟨hxker, (mk_factors_iff_exists _ _).2 ⟨x, rfl⟩⟩))
  rw [← Category.assoc, cancel_mono] at hs
  rw [← hs, Category.assoc, kernelSubobject_arrow_comp, comp_zero]

end Kernels

section Converse

/-- V.0.1, (ii) ⇒ (i), for one index set: if colimits over the ordered set `ι` are exact, then unions over `ι` commute with intersections. -/
theorem isLUB_inf_of_exact {X : A} {ι : Type w} [Preorder ι] [IsDirectedOrder ι] [Nonempty ι] [HasColimitsOfShape ι A]
    [HasExactColimitsOfShape ι A] (S : ι → Subobject X) (hS : Monotone S) (T Y : Subobject X) (hT : IsLUB (Set.range S) T) :
    IsLUB (Set.range fun i => S i ⊓ Y) (T ⊓ Y) := by
  refine ⟨?_, fun U hU => ?_⟩
  · rintro _ ⟨i, rfl⟩
    exact inf_le_inf_right _ (hT.1 ⟨i, rfl⟩)
  let D : ι ⥤ A := hS.functor ⋙ Subobject.underlying
  let β : D ⟶ (Functor.const ι).obj (cokernel Y.arrow) :=
    { app := fun i => (S i).arrow ≫ cokernel.π Y.arrow
      naturality := fun i j f => by
        have h : Subobject.underlying.map (hS.functor.map f) ≫ (S j).arrow = (S i).arrow := Subobject.underlying_arrow _
        refine Eq.trans ?_ (Category.comp_id _).symm
        exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ cokernel.π Y.arrow) h) }
  let s : Cocone D := Cocone.mk X
    { app := fun i => (S i).arrow
      naturality := fun i j f => (Subobject.underlying_arrow (hS.functor.map f)).trans (Category.comp_id _).symm }
  have hfac (i : ι) : colimit.ι D i ≫ colimit.desc D s = (S i).arrow := colimit.ι_desc s i
  -- the arrow `colim D → X` has image `T`
  have hTle : T ≤ imageSubobject (colimit.desc D s) := hT.2 (by
    rintro _ ⟨i, rfl⟩
    rw [subobject_le_iff_factors]
    intro W t ht
    rw [← Subobject.factorThru_arrow _ _ ht, ← hfac, ← Category.assoc]
    exact Subobject.factors_of_factors_right _ ((imageSubobject_le_iff_factors _ _).1 le_rfl))
  have hex : (ShortComplex.mk (colim.map (kernel.ι β)) (colim.map β) (by rw [← colim.map_comp, kernel.condition]; exact colim.map_zero _ _)).Exact :=
    ((ShortComplex.mk (kernel.ι β) β (kernel.condition β)).exact_of_f_is_kernel (kernelIsKernel β)).map colim
  rw [subobject_le_iff_factors]
  intro W t ht
  obtain ⟨ht₁, ht₂⟩ := (Subobject.inf_factors t).1 ht
  obtain ⟨W', e, x, _, hx⟩ := exists_epi_of_factors_imageSubobject _ _ (Subobject.factors_of_le t hTle ht₁)
  have : IsConnected ι := IsFiltered.isConnected ι
  let γ : colim.obj ((Functor.const ι).obj (cokernel Y.arrow)) ≅ cokernel Y.arrow :=
    (colimit.isColimit _).coconePointUniqueUpToIso (isColimitConstCocone ι (cokernel Y.arrow))
  have hγ (i : ι) : colimit.ι ((Functor.const ι).obj (cokernel Y.arrow)) i ≫ γ.hom = 𝟙 _ :=
    (colimit.isColimit _).comp_coconePointUniqueUpToIso_hom (isColimitConstCocone ι (cokernel Y.arrow)) i
  let β' : colimit D ⟶ colim.obj ((Functor.const ι).obj (cokernel Y.arrow)) := colim.map β
  have hβ : β' ≫ γ.hom = colimit.desc D s ≫ cokernel.π Y.arrow := colimit.hom_ext fun i => by
    have h₁ : colimit.ι D i ≫ β' = β.app i ≫ colimit.ι _ i := ι_colimMap β i
    rw [← Category.assoc, h₁, Category.assoc, hγ, ← Category.assoc, hfac]
    exact Category.comp_id _
  have hxβ : x ≫ β' = 0 := by
    rw [← cancel_mono γ.hom, Category.assoc, hβ, ← Category.assoc, hx, Category.assoc, ← Subobject.factorThru_arrow _ _ ht₂, Category.assoc,
      cokernel.condition, comp_zero, comp_zero, zero_comp]
  obtain ⟨W'', e', y, hy⟩ : ∃ (W'' : A) (e' : W'' ⟶ W') (y : W'' ⟶ colim.obj (kernel β)), Epi e' ∧ e' ≫ x = y ≫ colim.map (kernel.ι β) := by
    obtain ⟨W'', e', he', y, hy⟩ := hex.exact_up_to_refinements x hxβ
    exact ⟨W'', e', y, he', hy⟩
  obtain ⟨_, hy⟩ := hy
  have hzero : colim.map (kernel.ι β) ≫ colimit.desc D s ≫ cokernel.π U.arrow = 0 := by
    refine colimit.hom_ext fun i => ?_
    have h₁ : colimit.ι (kernel β) i ≫ colim.map (kernel.ι β) = (kernel.ι β).app i ≫ colimit.ι D i := ι_colimMap _ i
    rw [comp_zero, ← Category.assoc, h₁, Category.assoc, ← Category.assoc (colimit.ι D i), hfac, ← Category.assoc]
    have h₂ : ((kernel.ι β).app i ≫ (S i).arrow) ≫ cokernel.π Y.arrow = 0 := by
      have := congrArg (fun γ => γ.app i) (kernel.condition β)
      exact (Category.assoc _ _ _).trans this
    have h₃ : (S i ⊓ Y).Factors ((kernel.ι β).app i ≫ (S i).arrow) := by
      refine (Subobject.inf_factors _).2 ⟨Subobject.factors_comp_arrow _, ?_⟩
      have := Subobject.factors_comp_arrow (P := Y) (Abelian.monoLift Y.arrow _ h₂)
      rwa [Abelian.monoLift_comp] at this
    have h₄ : U.Factors ((kernel.ι β).app i ≫ (S i).arrow) := Subobject.factors_of_le _ (hU ⟨i, rfl⟩) h₃
    rw [← Subobject.factorThru_arrow _ _ h₄, Category.assoc, cokernel.condition, comp_zero]
  have ht₀ : t ≫ cokernel.π U.arrow = 0 := by
    rw [← cancel_epi e, ← cancel_epi e', ← Category.assoc e, ← hx, Category.assoc, ← Category.assoc, hy, Category.assoc, hzero, comp_zero,
      comp_zero, comp_zero]
  have := Subobject.factors_comp_arrow (P := U) (Abelian.monoLift U.arrow t ht₀)
  rwa [Abelian.monoLift_comp] at this

end Converse

section Equivalence

variable [HasCoproducts.{w} A]

/-- Any category with small sums and cokernels has filtered colimits. -/
theorem hasFilteredColimitsOfSize_of_hasCoproducts : HasFilteredColimitsOfSize.{w, w} A :=
  ⟨fun J _ _ => (has_colimits_of_hasCoequalizers_and_coproducts (C := A)).has_colimits_of_shape J⟩

attribute [local instance] hasFilteredColimitsOfSize_of_hasCoproducts

/-- V.0.1, (i) ⇔ (ii): in an abelian category with small sums, AB 5 holds iff small filtered colimits commute with finite limits. -/
theorem unionsMeet_iff : UnionsMeet.{w} A ↔ AB5OfSize.{w, w} A := by
  refine ⟨fun hA => ⟨fun J _ _ => ?_⟩, fun _ X ι _ S hS T Y hT => ?_⟩
  · have : (colim : (J ⥤ A) ⥤ A).PreservesMonomorphisms := ⟨fun α _ => mono_colimMap hA α⟩
    exact hasExactColimitsOfShape_of_preservesMono A J
  · let : Preorder ι := Preorder.lift S
    have : IsDirectedOrder ι := ⟨hS⟩
    exact isLUB_inf_of_exact S (fun _ _ h => h) T Y hT

end Equivalence

/-- V.0.1, the last sentence: if filtered colimits commute with finite limits, then they are universal. The statement is for one filtered category `J`:
let `c` be a colimit of `F`, let `c'` be a cocone on `F'` over `c`, such that all squares `F'(j) → c'`, `F(j) → c` are fibre products. Then `c'` is a
colimit. -/
theorem isUniversalColimit_of_isFiltered {J : Type w} [SmallCategory J] [IsFiltered J] [HasColimitsOfShape J A] [HasExactColimitsOfShape J A]
    {F : J ⥤ A} {c : Cocone F} (hc : IsColimit c) : IsUniversalColimit c := by
  intro F' c' α f hα _ hpb
  have : IsConnected J := IsFiltered.isConnected J
  have hsq : IsPullback (colim.map c'.ι) (colim.map α) (colim.map ((Functor.const J).map f)) (colim.map c.ι) :=
    (IsPullback.of_forall_isPullback_app hpb).map colim
  let γ (X : A) : colim.obj ((Functor.const J).obj X) ≅ X := (colimit.isColimit _).coconePointUniqueUpToIso (isColimitConstCocone J X)
  have hγ (X : A) (j : J) : colimit.ι ((Functor.const J).obj X) j ≫ (γ X).hom = 𝟙 _ :=
    (colimit.isColimit _).comp_coconePointUniqueUpToIso_hom (isColimitConstCocone J X) j
  have hdesc {G : J ⥤ A} (d : Cocone G) : colim.map d.ι ≫ (γ d.pt).hom = colimit.desc G d := colimit.hom_ext fun j => by
    have h₁ : colimit.ι G j ≫ colim.map d.ι = d.ι.app j ≫ colimit.ι _ j := ι_colimMap d.ι j
    rw [← Category.assoc, h₁, Category.assoc, hγ, colimit.ι_desc]
    exact Category.comp_id _
  have hiso : IsIso (colim.map c.ι) := by
    have : IsIso (colimit.desc F c) := inferInstanceAs (IsIso ((colimit.isColimit F).coconePointUniqueUpToIso hc).hom)
    rw [← hdesc] at this
    exact IsIso.of_isIso_comp_right _ (γ c.pt).hom
  have hiso' : IsIso (colim.map c'.ι) := (MorphismProperty.isomorphisms A).of_isPullback hsq.flip hiso
  have : IsIso ((colimit.isColimit F').desc c') := by
    change IsIso (colimit.desc F' c')
    rw [← hdesc]
    infer_instance
  exact ⟨IsColimit.ofPointIso (colimit.isColimit F')⟩

end SGA.SGA4.ExposeV
