/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.Etale.IndFiniteGroupStalks
import SGA.SGA4.ExposeXVI.FieldExtensionGroups
import Mathlib.CategoryTheory.Limits.Types.Filtered
import Mathlib.Algebra.Category.Grp.FilteredColimits
import Mathlib.Algebra.Category.Grp.Limits
import Mathlib.GroupTheory.Perm.Cycle.Type

/-!
# SGA 4, Exposé IX, 1.3–1.6: ind-`L`-groups and sheaves of ind-`L`-groups

Let `L` be a set of primes. An ind-`L`-group is a group in which finitely many elements generate a finite `L`-group
(`IsIndLGroup`, SGA 1 XIII).

* 1.3: the same with a directed set of finite subgroups (`isIndLGroup_iff_directedOn`).
* 1.4 (i): subgroups and quotients (`IsIndLGroup.of_injective`, `IsIndLGroup.of_surjective`).
* 1.4 (ii): filtered colimits (`isIndLGroup_of_isColimit`).
* 1.4 (iii): finite limits (`isIndLGroup_of_isLimit`).
* 1.5 is `IsIndLGroupSheaf`, in exposé XVI.
* 1.6 (i): the test on stalks (`isIndLGroupSheaf_iff_stalks`). 1.6 (ii) is `IsIndLGroupSheaf.inverseImage`, in exposé XVI.
* 1.6 (iii): direct images by quasi-compact morphisms (`IsIndLGroupSheaf.pushforward`).
-/

universe u v w

open CategoryTheory Limits Opposite AlgebraicGeometry
open AlgebraicGeometry.Scheme (IsIndFiniteGroup germGroup stalkGroup exists_germGroup_eq)
open SGA.SGA1.ExposeXIII SGA.SGA4.ExposeXVI

-- See the comment in `SGA.Foundations.Etale.Functoriality`.
set_option backward.isDefEq.respectTransparency false

namespace SGA.SGA4.ExposeIX

section Groups

variable {L : Set ℕ}

/-- A group in which every finite set is contained in the image of an `L`-group is an ind-`L`-group. -/
theorem isIndLGroup_of_exists {C : Type*} [Group C]
    (h : ∀ s : Set C, s.Finite → ∃ (H : Subgroup C), IsLGroup L H ∧ s ⊆ H) : IsIndLGroup L C := fun s hs ↦ by
  obtain ⟨H, hH, hs⟩ := h s hs
  exact hH.of_injective (Subgroup.inclusion ((Subgroup.closure_le _).2 hs)) (Subgroup.inclusion_injective _)

/-- The image of an `L`-group is an `L`-group. -/
theorem isLGroup_map {C D : Type*} [Group C] [Group D] {H : Subgroup C} (hH : IsLGroup L H) (f : C →* D) :
    IsLGroup L (H.map f) :=
  hH.of_surjective (f.subgroupMap H) (f.subgroupMap_surjective H)

/-- IX.1.3: `C` is an ind-`L`-group if and only if its finite `L`-subgroups form a directed set with union `C`. -/
theorem isIndLGroup_iff_directedOn {C : Type*} [Group C] : IsIndLGroup L C ↔
    DirectedOn (· ≤ ·) {H : Subgroup C | IsLGroup L H} ∧ ∀ c : C, ∃ H : Subgroup C, IsLGroup L H ∧ c ∈ H := by
  refine ⟨fun h ↦ ⟨fun H hH K hK ↦ ?_, fun c ↦ ?_⟩, fun ⟨h₁, h₂⟩ ↦ isIndLGroup_of_exists fun s hs ↦ ?_⟩
  · have hHf : (H : Set C).Finite := Set.finite_coe_iff.1 hH.1
    have hKf : (K : Set C).Finite := Set.finite_coe_iff.1 hK.1
    refine ⟨Subgroup.closure (H ∪ K), h _ (hHf.union hKf), ?_, ?_⟩
    · exact fun x hx ↦ Subgroup.subset_closure (Or.inl hx)
    · exact fun x hx ↦ Subgroup.subset_closure (Or.inr hx)
  · exact ⟨_, h {c} (Set.finite_singleton c), Subgroup.subset_closure rfl⟩
  · induction s, hs using Set.Finite.induction_on with
    | empty =>
      obtain ⟨H, hH, -⟩ := h₂ 1
      exact ⟨H, hH, Set.empty_subset _⟩
    | insert _ _ ih =>
      rename_i c s _ _
      obtain ⟨H, hH, hs⟩ := ih
      obtain ⟨K, hK, hc⟩ := h₂ c
      obtain ⟨M, hM, hHM, hKM⟩ := h₁ H hH K hK
      exact ⟨M, hM, Set.insert_subset (hKM hc) (hs.trans hHM)⟩

/-- IX.1.4 (i): a subgroup of an ind-`L`-group is an ind-`L`-group. -/
theorem _root_.SGA.SGA1.ExposeXIII.IsIndLGroup.of_injective {C D : Type*} [Group C] [Group D] (hD : IsIndLGroup L D)
    (f : C →* D) (hf : Function.Injective f) : IsIndLGroup L C := fun s hs ↦ by
  have h := hD (f '' s) (hs.image _)
  rw [← MonoidHom.map_closure] at h
  exact h.of_injective (f.subgroupMap _) fun x y hxy ↦ Subtype.ext (hf (congrArg Subtype.val hxy))

/-- IX.1.4 (i): a quotient of an ind-`L`-group is an ind-`L`-group. -/
theorem _root_.SGA.SGA1.ExposeXIII.IsIndLGroup.of_surjective {C D : Type*} [Group C] [Group D] (hC : IsIndLGroup L C)
    (f : C →* D) (hf : Function.Surjective f) : IsIndLGroup L D := fun s hs ↦ by
  have h := isLGroup_map (hC (Function.surjInv hf '' s) (hs.image _)) f
  rw [MonoidHom.map_closure, ← Set.image_comp] at h
  have e : (f ∘ Function.surjInv hf) '' s = s := by
    rw [(Function.rightInverse_surjInv hf).comp_eq_id, Set.image_id]
  rwa [e] at h

/-- The elements of an ind-`L`-group have finite order, and the prime divisors of the orders lie in `L`. -/
theorem _root_.SGA.SGA1.ExposeXIII.IsIndLGroup.mem_of_orderOf {C : Type*} [Group C] (hC : IsIndLGroup L C) {c : C} {p : ℕ}
    (hp : p.Prime) (hc : orderOf c = p) : p ∈ L := by
  have h := hC {c} (Set.finite_singleton c)
  refine h.2 p hp ?_
  have hc' : c ∈ Subgroup.closure {c} := Subgroup.subset_closure rfl
  have e : orderOf (⟨c, hc'⟩ : Subgroup.closure {c}) = p := (Subgroup.orderOf_mk c hc').trans hc
  exact e ▸ orderOf_dvd_natCard _

/-- A group in which finitely many elements generate a finite group is an ind-`L`-group, if every prime which is the order of an
element lies in `L`. -/
theorem isIndLGroup_of_orderOf {C : Type*} [Group C] (h : ∀ s : Set C, s.Finite → Finite (Subgroup.closure s))
    (hL : ∀ (c : C) (p : ℕ), p.Prime → orderOf c = p → p ∈ L) : IsIndLGroup L C := fun s hs ↦ by
  have := h s hs
  refine ⟨this, fun p hp hd ↦ ?_⟩
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨c, hc⟩ := exists_prime_orderOf_dvd_card' p hd
  exact hL c.1 p hp ((Subgroup.orderOf_coe c).trans hc)

/-- The product of two ind-`L`-groups. -/
theorem _root_.SGA.SGA1.ExposeXIII.IsIndLGroup.prod {C D : Type*} [Group C] [Group D] (hC : IsIndLGroup L C) (hD : IsIndLGroup L D) :
    IsIndLGroup L (C × D) := by
  refine isIndLGroup_of_exists fun s hs ↦ ⟨(Subgroup.closure (Prod.fst '' s)).prod (Subgroup.closure (Prod.snd '' s)), ?_, fun x hx ↦ ?_⟩
  · exact ((hC _ (hs.image _)).prod (hD _ (hs.image _))).of_injective
      (Subgroup.prodEquiv (Subgroup.closure (Prod.fst '' s)) (Subgroup.closure (Prod.snd '' s))).toMonoidHom
      (Subgroup.prodEquiv _ _).injective
  · exact ⟨Subgroup.subset_closure ⟨x, hx, rfl⟩, Subgroup.subset_closure ⟨x, hx, rfl⟩⟩

/-- The product of finitely many ind-`L`-groups. -/
theorem isIndLGroup_pi {ι : Type*} [Finite ι] {C : ι → Type*} [∀ i, Group (C i)] (h : ∀ i, IsIndLGroup L (C i)) :
    IsIndLGroup L (∀ i, C i) := by
  refine isIndLGroup_of_orderOf (fun s hs ↦ ?_) fun c p hp hc ↦ ?_
  · have hfin (i : ι) : Finite (Subgroup.closure (Function.eval i '' s)) := (h i _ (hs.image _)).1
    let f : Subgroup.closure s → ∀ i, Subgroup.closure (Function.eval i '' s) := fun x i ↦ ⟨x.1 i, by
      have hx := Subgroup.mem_map_of_mem (Pi.evalMonoidHom C i) x.2
      rw [MonoidHom.map_closure] at hx
      exact hx⟩
    exact Finite.of_injective f fun x y hxy ↦ Subtype.ext (funext fun i ↦ congrArg Subtype.val (congrFun hxy i))
  · have : Fact p.Prime := ⟨hp⟩
    obtain ⟨h₁, h₂⟩ := orderOf_eq_prime_iff.1 hc
    obtain ⟨i, hi⟩ := Function.ne_iff.1 h₂
    exact (h i).mem_of_orderOf hp (orderOf_eq_prime (congrFun h₁ i) hi)

variable {J : Type v} [Category.{w} J]

/-- IX.1.4 (ii): a filtered colimit of ind-`L`-groups is an ind-`L`-group. -/
theorem isIndLGroup_of_isColimit [IsFiltered J] (D : J ⥤ GrpCat.{u}) [PreservesColimit D (forget GrpCat.{u})] {c : Cocone D}
    (hc : IsColimit c) (h : ∀ j, IsIndLGroup L (D.obj j)) : IsIndLGroup L c.pt := by
  have key (s : Set c.pt) (hs : s.Finite) : ∃ (j : J) (t : Set (D.obj j)), t.Finite ∧ s ⊆ c.ι.app j '' t := by
    induction s, hs using Set.Finite.induction_on with
    | empty => exact ⟨IsFiltered.nonempty.some, ∅, Set.finite_empty, Set.empty_subset _⟩
    | insert _ _ ih =>
      rename_i x s _ _
      obtain ⟨j, t, ht, hst⟩ := ih
      obtain ⟨k, y, rfl⟩ := Concrete.isColimit_exists_rep D hc x
      have e (i : J) (a : i ⟶ IsFiltered.max j k) (z : D.obj i) :
          c.ι.app (IsFiltered.max j k) (D.map a z) = c.ι.app i z := ConcreteCategory.congr_hom (c.w a) z
      refine ⟨IsFiltered.max j k, insert (D.map (IsFiltered.rightToMax j k) y) (D.map (IsFiltered.leftToMax j k) '' t),
        (ht.image _).insert _, ?_⟩
      rintro x (rfl | hx)
      · exact ⟨_, Set.mem_insert _ _, e k _ y⟩
      · obtain ⟨z, hz, rfl⟩ := hst hx
        exact ⟨_, Set.mem_insert_of_mem _ ⟨z, hz, rfl⟩, e j _ z⟩
  refine isIndLGroup_of_exists fun s hs ↦ ?_
  obtain ⟨j, t, ht, hst⟩ := key s hs
  refine ⟨_, isLGroup_map (h j t ht) (c.ι.app j).hom, hst.trans ?_⟩
  rintro _ ⟨y, hy, rfl⟩
  exact ⟨y, Subgroup.subset_closure hy, rfl⟩

/-- IX.1.4 (iii): a limit of ind-`L`-groups over a category with finitely many objects is an ind-`L`-group. -/
theorem isIndLGroup_of_isLimit [Finite J] (D : J ⥤ GrpCat.{u}) [PreservesLimit D (forget GrpCat.{u})] {c : Cone D}
    (hc : IsLimit c) (h : ∀ j, IsIndLGroup L (D.obj j)) : IsIndLGroup L c.pt :=
  (isIndLGroup_pi h).of_injective (MonoidHom.pi fun j ↦ (c.π.app j).hom) fun x y hxy ↦
    Concrete.isLimit_ext D hc x y fun j ↦ congrFun hxy j

end Groups

section Sheaves

variable {X : Scheme.{u}} {L : Set ℕ} {G : X.Etaleᵒᵖ ⥤ GrpCat.{u}}

/-- A sheaf of ind-`L`-groups is ind-finite. -/
theorem _root_.SGA.SGA4.ExposeXVI.IsIndLGroupSheaf.isIndFiniteGroup (h : IsIndLGroupSheaf L G) : IsIndFiniteGroup G := fun U s hs u ↦ by
  obtain ⟨V, a, hu, hV⟩ := h.exists_local U s hs u
  exact ⟨V, a, hu, hV.1⟩

/-- IX.1.6 (i): a sheaf of groups is a sheaf of ind-`L`-groups if and only if its stalks at the geometric points are ind-`L`-groups.
(Geometric points with separably closed fields.) -/
theorem isIndLGroupSheaf_iff_stalks (hG : Presieve.IsSheaf X.smallEtaleTopology (G ⋙ forget GrpCat)) : IsIndLGroupSheaf L G ↔
    ∀ (Ω : Type u) [Field Ω] [IsSepClosed Ω] (x : Spec (.of Ω) ⟶ X), IsIndLGroup L (stalkGroup hG x) := by
  have hfin (h : ∀ (Ω : Type u) [Field Ω] [IsSepClosed Ω] (x : Spec (.of Ω) ⟶ X), IsIndLGroup L (stalkGroup hG x)) :
      IsIndLGroupSheaf Set.univ G := by
    refine isIndLGroupSheaf_of_local hG fun U s hs u ↦ ?_
    obtain ⟨V, a, hu, hV⟩ := (Scheme.isIndFiniteGroup_iff_stalks hG).2 (fun Ω _ _ x S hS ↦ (h Ω x S hS).1) U s hs u
    exact ⟨V, a, hu, hV, fun _ _ _ ↦ trivial⟩
  refine ⟨fun h Ω _ _ x ↦ isIndLGroup_of_orderOf
    (fun s hs ↦ (Scheme.isIndFiniteGroup_iff_stalks hG).1 h.isIndFiniteGroup Ω x s hs) fun y p hp hy ↦ ?_,
    fun h U hU ↦ isIndLGroup_of_orderOf (fun s hs ↦ (hfin h U hU s hs).1) fun g p hp hg ↦ ?_⟩
  · -- an element of prime order of a stalk comes from a section which generates an `L`-group
    have : Fact p.Prime := ⟨hp⟩
    obtain ⟨W, q, hq, g, rfl⟩ := exists_germGroup_eq hG y
    obtain ⟨V, a, hu, hV⟩ := h.exists_local W {g} (Set.finite_singleton g) (q default)
    obtain ⟨q', rfl⟩ := Scheme.exists_lift_of_mem_range a q hu
    have hq' : q' ≫ V.hom = x := by
      rw [← hq, ← MorphismProperty.Over.w a, Category.assoc]
    rw [← Scheme.germGroup_map hG a q' hq' hq] at hy
    have hV' := isLGroup_map hV (germGroup hG q' hq')
    rw [Set.image_singleton, MonoidHom.map_closure, Set.image_singleton] at hV'
    exact (hV'.isIndLGroup).mem_of_orderOf hp
      (c := ⟨_, Subgroup.subset_closure rfl⟩) ((Subgroup.orderOf_mk _ _).trans hy)
  · -- a section of prime order has a value of the same order at some point
    have : Fact p.Prime := ⟨hp⟩
    obtain ⟨h₁, h₂⟩ := orderOf_eq_prime_iff.1 hg
    by_contra hpL
    let R : Sieve U := Sieve.generate fun V a ↦ G.map a.op g = 1
    have hR : R ∈ X.smallEtaleTopology U := (Scheme.mem_smallEtaleTopology_iff _ _).2 fun u ↦ by
      let q : Spec (.of (AlgebraicClosure (U.left.residueField u))) ⟶ U.left := U.left.fromSpecAlgClosure u
      obtain ⟨z, hz⟩ : ∃ z, q z = u := ⟨_, Scheme.fromSpecAlgClosure_apply _ _⟩
      have hq : germGroup hG q rfl g = germGroup hG q rfl 1 := by
        by_contra hne
        rw [map_one] at hne
        exact hpL ((h _ _).mem_of_orderOf hp (orderOf_eq_prime (by rw [← map_pow, h₁, map_one]) hne))
      obtain ⟨V, a, q', hq', hV⟩ := Scheme.exists_map_eq_of_germGroup_eq hG hq
      refine ⟨V, a, q' z, Sieve.le_generate _ _ _ (hV.trans (map_one _)), ?_⟩
      exact (congrArg (fun m ↦ m z) hq').trans hz
    refine h₂ ((hG R hR).isSeparatedFor.ext fun W b hb ↦ ?_)
    obtain ⟨V, d, a, ha, rfl⟩ := hb
    change G.map (d ≫ a).op g = G.map (d ≫ a).op 1
    rw [op_comp, Functor.map_comp_apply, ha, map_one, map_one]

/-- IX.1.6 (iii): the direct image of a sheaf of ind-`L`-groups by a quasi-compact morphism is a sheaf of ind-`L`-groups. -/
theorem _root_.SGA.SGA4.ExposeXVI.IsIndLGroupSheaf.pushforward {Y : Scheme.{u}} (h : IsIndLGroupSheaf L G) (f : X ⟶ Y) [QuasiCompact f] :
    IsIndLGroupSheaf L ((Scheme.Etale.pullback f).op ⋙ G) := fun U hU ↦
  h ((Scheme.Etale.pullback f).obj U) (by
    have : CompactSpace ↥((𝟭 Scheme).obj U.left) := hU
    exact QuasiCompact.compactSpace_of_compactSpace (pullback.fst U.hom f))

end Sheaves

end SGA.SGA4.ExposeIX
