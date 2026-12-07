/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import Mathlib.Order.OrderIsoNat
import SGA.SGA4.ExposeVI.AlgebraicTopoi

/-!
# SGA 4, Exposé VI, 1.30–1.32 and 2.10–2.14: noetherian objects and topoi

* 1.30: prenoetherian objects; the two definitions agree. 1.31, 1.32: rules.
* 2.10, 2.11: locally noetherian and noetherian topoi.
* 2.12, 2.13, 2.14 (without the part on `Ind`): rules.

`E` is a topos, as a category.
-/

universe w u

open CategoryTheory Limits

namespace SGA.SGA4.ExposeVI.Topos

open ExposeIV

variable {E : Type u} [Category.{w} E] [IsTopos E]

section Objects

/-- VI.1.30 (i): an object is prenoetherian if all its subobjects are quasi-compact. -/
def IsPrenoetherian (X : E) : Prop := ∀ ⦃S : E⦄ (f : S ⟶ X) [Mono f], IsQuasiCompact S

variable (E) in
/-- The class of prenoetherian objects. -/
def prenoetherian : ObjectProperty E := fun X => IsPrenoetherian X

omit [IsTopos E] in
theorem IsPrenoetherian.isQuasiCompact {X : E} (hX : IsPrenoetherian X) : IsQuasiCompact X :=
  hX (𝟙 X)

omit [IsTopos E] in
/-- VI.1.30.1: prenoetherian objects are stable under passage to a subobject. -/
theorem IsPrenoetherian.of_mono {X Y : E} (hY : IsPrenoetherian Y) (f : X ⟶ Y) [Mono f] :
    IsPrenoetherian X := fun _ g _ => hY (g ≫ f)

/-- VI.1.30, (i) ⇔ (ii): an object is prenoetherian if and only if all increasing sequences of
subobjects become constant. -/
theorem isPrenoetherian_iff (X : E) : IsPrenoetherian X ↔
    ∀ S : ℕ →o Subobject X, ∃ n, ∀ m, n ≤ m → S n = S m := by
  constructor
  · intro hX S
    -- the union of the sequence
    obtain ⟨Q, π, m, hπ, hm, hfac⟩ := exists_epi_mono
      (Sigma.desc fun n : ULift.{w} ℕ => (S n.down).arrow)
    obtain ⟨a, ha, hc⟩ : ∃ a : ∀ n : ULift.{w} ℕ, (S n.down : E) ⟶ Q,
        (∀ n, a n ≫ m = (S n.down).arrow) ∧ EpimorphicFamily a :=
      ⟨fun n => Sigma.ι (fun n : ULift.{w} ℕ => (S n.down : E)) n ≫ π, fun n => by
        rw [Category.assoc, hfac, Sigma.ι_desc], EpimorphicFamily.sigma_ι.comp_epi π⟩
    obtain ⟨s, hs, hs'⟩ := hX m _ _ a hc
    obtain ⟨N, hN⟩ := (hs.image ULift.down).bddAbove
    have hN' (n : s) : S n.1.down ≤ S N := S.monotone (hN ⟨n.1, n.2, rfl⟩)
    have hepi : Epi (a ⟨N⟩) := ⟨fun x y hxy => hs' _ _ fun n => by
      have e : a n.1 = Subobject.ofLE _ _ (hN' n) ≫ a ⟨N⟩ := by
        rw [← cancel_mono m, Category.assoc, ha, ha, Subobject.ofLE_arrow]
      change a n.1 ≫ x = a n.1 ≫ y
      rw [e, Category.assoc, Category.assoc, hxy]⟩
    have hmono : Mono (a ⟨N⟩) := by
      have : Mono (a ⟨N⟩ ≫ m) := by
        rw [ha]
        infer_instance
      exact mono_of_mono _ m
    have hiso : IsIso (a ⟨N⟩) := (IsTopos.exactness E).isIso _
    refine ⟨N, fun k hk => le_antisymm (S.monotone hk) ?_⟩
    refine Subobject.le_of_comm (a ⟨k⟩ ≫ inv (a ⟨N⟩)) ?_
    rw [← ha ⟨N⟩, Category.assoc, IsIso.inv_hom_id_assoc, ha]
  · intro h S f hf
    rw [isQuasiCompact_iff_directed]
    intro ι _ T hT hc
    -- a largest member of the directed family
    have hwf : WellFoundedGT (Subobject X) := wellFoundedGT_iff_monotone_chain_condition.2 h
    obtain ⟨_, ⟨i, rfl⟩, hi⟩ := hwf.wf.has_min (Set.range fun i => (Subobject.map f).obj (T i))
      (Set.range_nonempty _)
    have hle (j : ι) : T j ≤ T i := by
      obtain ⟨k, hik, hjk⟩ := hT i j
      have h₁ : (Subobject.map f).obj (T i) ≤ (Subobject.map f).obj (T k) :=
        (Subobject.map f).monotone hik
      have h₂ : (Subobject.map f).obj (T i) = (Subobject.map f).obj (T k) :=
        h₁.lt_or_eq.resolve_left fun hlt => hi _ ⟨k, rfl⟩ hlt
      exact hjk.trans (Subobject.map_obj_injective f h₂).ge
    refine ⟨i, ?_⟩
    have hepi : Epi (T i).arrow := ⟨fun a b hab => hc _ _ fun j => by
      change (T j).arrow ≫ a = (T j).arrow ≫ b
      rw [← Subobject.ofLE_arrow (hle j), Category.assoc, Category.assoc, hab]⟩
    have := (IsTopos.exactness E).isIso (T i).arrow
    exact Subobject.eq_top_of_isIso_arrow _

/-- VI.1.31: an object with a finite epimorphic family of arrows from prenoetherian objects is
prenoetherian. -/
theorem isPrenoetherian_of_epimorphicFamily {ι : Type w} [Finite ι] {X : ι → E} {Y : E}
    (f : ∀ i, X i ⟶ Y) (hf : EpimorphicFamily f) (hX : ∀ i, IsPrenoetherian (X i)) :
    IsPrenoetherian Y := fun _ g _ =>
  isQuasiCompact_of_epimorphicFamily _ (hf.pullback_fst g) fun i => hX i (pullback.snd g (f i))

/-- VI.1.31: a quotient of a prenoetherian object is prenoetherian. -/
theorem IsPrenoetherian.of_epi {X Y : E} (p : X ⟶ Y) [Epi p] (hX : IsPrenoetherian X) :
    IsPrenoetherian Y :=
  isPrenoetherian_of_epimorphicFamily (ι := PUnit.{w + 1}) (fun _ => p)
    (fun _ _ _ h => (cancel_epi p).1 (h ⟨⟩)) fun _ => hX

theorem IsPrenoetherian.of_iso {X Y : E} (e : X ≅ Y) (hX : IsPrenoetherian X) :
    IsPrenoetherian Y :=
  hX.of_epi e.hom

/-- VI.1.31: a sum is prenoetherian if and only if all its terms are, and all but finitely many are
initial. -/
theorem isPrenoetherian_sigma_iff {ι : Type w} (X : ι → E) : IsPrenoetherian (∐ X) ↔
    (∀ i, IsPrenoetherian (X i)) ∧ {i | ¬ Nonempty (IsInitial (X i))}.Finite := by
  constructor
  · intro h
    refine ⟨fun i => ?_, ((isQuasiCompact_sigma_iff X).1 h.isQuasiCompact).2⟩
    have hmono : Mono (Sigma.ι X i) := by
      have := (IsTopos.exactness E).disjoint X
      exact Mono.ι_of_coproductDisjoint (X := X) i
    exact h.of_mono (Sigma.ι X i)
  · rintro ⟨hX, hfin⟩
    have : Finite {i | ¬ Nonempty (IsInitial (X i))} := hfin
    refine isPrenoetherian_of_epimorphicFamily
      (fun i : {i | ¬ Nonempty (IsInitial (X i))} => Sigma.ι X i.1) (fun T a b hab => ?_)
      fun i => hX _
    refine Sigma.hom_ext _ _ fun i => ?_
    by_cases hi : Nonempty (IsInitial (X i))
    · exact hi.some.hom_ext _ _
    · exact hab ⟨i, hi⟩

/-- VI.1.32, first part: if a generating class consists of prenoetherian objects, then every
quasi-compact object is prenoetherian. -/
theorem IsQuasiCompact.isPrenoetherian {P : ObjectProperty E} (hP : P.IsSeparating)
    (hn : P ≤ prenoetherian E) {X : E} (hX : IsQuasiCompact X) : IsPrenoetherian X := by
  obtain ⟨ι, _, G, f, hG, hf⟩ := hX.exists_finite_cover hP
  exact isPrenoetherian_of_epimorphicFamily f hf fun i => hn _ (hG i)

/-- VI.1.32: let `P` be a generating class of quasi-compact objects. The conditions are equivalent:
the objects of `P` are prenoetherian; all quasi-compact objects are prenoetherian; all monomorphisms
are quasi-compact arrows. -/
theorem prenoetherian_tfae {P : ObjectProperty E} (hP : P.IsSeparating)
    (hqc : P ≤ quasiCompact E) : List.TFAE [P ≤ prenoetherian E,
      quasiCompact E ≤ prenoetherian E,
      ∀ ⦃X Y : E⦄ (f : X ⟶ Y), Mono f → quasiCompactArrow E f] := by
  tfae_have 1 → 2 := fun h X hX => IsQuasiCompact.isPrenoetherian hP h hX
  tfae_have 2 → 1 := fun h X hX => h X (hqc X hX)
  tfae_have 2 → 3 := fun h X Y f _ T t hT => h T hT (pullback.snd f t)
  tfae_have 3 → 2 := fun h X hX S f _ =>
    QuasiCompactArrow.source (Q := quasiCompact E) (h f inferInstance) hX
  tfae_finish

/-- VI.1.32, last part: if all monomorphisms are quasi-compact, all arrows are quasi-separated. -/
theorem quasiSeparatedArrow_of_mono_quasiCompact
    (h : ∀ ⦃X Y : E⦄ (f : X ⟶ Y), Mono f → quasiCompactArrow E f) {X Y : E} (f : X ⟶ Y) :
    quasiSeparatedArrow E f :=
  h (pullback.diagonal f) inferInstance

/-- VI.1.32, last part: if all monomorphisms are quasi-compact, all objects over a quasi-separated
object are quasi-separated. -/
theorem isQuasiSeparated_of_hom
    (h : ∀ ⦃X Y : E⦄ (f : X ⟶ Y), Mono f → quasiCompactArrow E f) {X Y : E} (f : X ⟶ Y)
    (hY : IsQuasiSeparated Y) : IsQuasiSeparated X :=
  QuasiSeparatedArrow.source (quasiSeparatedArrow_of_mono_quasiCompact h f) hY

/-- VI.1.30.1: "prenoetherian" depends only on the induced topos. -/
theorem isPrenoetherian_over_iff {S : E} (X : Over S) :
    IsPrenoetherian X ↔ IsPrenoetherian X.left := by
  constructor
  · intro h T f _
    let f' : Over.mk (f ≫ X.hom) ⟶ X := Over.homMk f
    have : Mono f' := Over.mono_of_mono_left f'
    exact (isQuasiCompact_over_iff _).1 (h f')
  · intro h T f _
    have : Mono f.left := inferInstance
    exact (isQuasiCompact_over_iff T).2 (h f.left)

end Objects

section Topoi

variable (E) in
/-- VI.2.11, with 2.10 (i): a topos is locally noetherian if it has a generating full subcategory of
prenoetherian objects that is stable under fibre products. -/
def IsLocallyNoetherian : Prop :=
  ∃ P : ObjectProperty E, P.IsSeparating ∧ P ≤ prenoetherian E ∧
    ∀ ⦃X Y Z : E⦄ (f : X ⟶ Z) (g : Y ⟶ Z), P X → P Y → P Z → P (pullback f g)

variable (E) in
/-- VI.2.11: a topos is noetherian if it is locally noetherian and its final object is coherent. -/
def IsNoetherianTopos : Prop := IsLocallyNoetherian E ∧ IsCoherent (⊤_ E)

/-- VI.2.11: an object `X` is noetherian if `E/X` is a noetherian topos. -/
def IsNoetherianObject (X : E) : Prop := IsNoetherianTopos (Over X)

omit [IsTopos E] in
theorem prenoetherian_le : prenoetherian E ≤ quasiCompact E := fun _ h => h.isQuasiCompact

theorem IsLocallyNoetherian.isLocallyAlgebraic (hE : IsLocallyNoetherian E) :
    IsLocallyAlgebraic E := by
  obtain ⟨P, hP, hn, hpb⟩ := hE
  exact ⟨P, hP, hn.trans prenoetherian_le, hpb⟩

theorem IsLocallyNoetherian.isSeparating (hE : IsLocallyNoetherian E) :
    (prenoetherian E).IsSeparating := by
  obtain ⟨P, hP, hn, -⟩ := hE
  exact hP.of_le hn

theorem IsLocallyNoetherian.quasiCompact_le (hE : IsLocallyNoetherian E) :
    quasiCompact E ≤ prenoetherian E :=
  fun _ hX => IsQuasiCompact.isPrenoetherian hE.isSeparating le_rfl hX

/-- VI.2.13: in a locally noetherian topos all monomorphisms are quasi-compact arrows. -/
theorem IsLocallyNoetherian.quasiCompactArrow_of_mono (hE : IsLocallyNoetherian E) ⦃X Y : E⦄
    (f : X ⟶ Y) (hf : Mono f) : quasiCompactArrow E f := by
  have h := ((prenoetherian_tfae hE.isSeparating prenoetherian_le).out 1 3).1 le_rfl
  exact h f hf

/-- VI.2.13: in a locally noetherian topos all arrows are quasi-separated. -/
theorem IsLocallyNoetherian.quasiSeparatedArrow (hE : IsLocallyNoetherian E) {X Y : E}
    (f : X ⟶ Y) : quasiSeparatedArrow E f :=
  quasiSeparatedArrow_of_mono_quasiCompact hE.quasiCompactArrow_of_mono f

/-- VI.2.13: a locally noetherian topos is algebraic. -/
theorem IsLocallyNoetherian.isAlgebraic (hE : IsLocallyNoetherian E) : IsAlgebraic E := by
  obtain ⟨P, hP, hqc, hpb⟩ := hE.isLocallyAlgebraic
  exact ⟨hP.of_le fun X hX => isCoherent_of_generators hP hqc hpb hX,
    fun X _ => hE.quasiSeparatedArrow _⟩

/-- VI.2.10, (ii) ⇒ (i): if the quasi-separated prenoetherian objects generate, then the topos is
locally noetherian. -/
theorem isLocallyNoetherian_of_isSeparating (h : ObjectProperty.IsSeparating
    fun X : E => IsPrenoetherian X ∧ IsQuasiSeparated X) : IsLocallyNoetherian E := by
  have hsep : (prenoetherian E).IsSeparating := h.of_le fun X hX => hX.1
  have hmono := ((prenoetherian_tfae hsep prenoetherian_le).out 1 3).1 le_rfl
  refine ⟨_, h, fun X hX => hX.1, fun X Y Z f g hX hY hZ => ⟨?_, ?_⟩⟩
  · exact IsQuasiCompact.isPrenoetherian hsep le_rfl
      ((isQuasiSeparated_iff Z).1 hZ.2 f g hX.1.isQuasiCompact hY.1.isQuasiCompact)
  · exact isQuasiSeparated_of_hom hmono (pullback.snd f g) hY.2

variable (E) in
/-- VI.2.10: the equivalent conditions for "locally noetherian". -/
theorem isLocallyNoetherian_tfae : List.TFAE [IsLocallyNoetherian E,
    ∃ P : ObjectProperty E, P.IsSeparating ∧ ∀ X, P X → IsPrenoetherian X ∧ IsQuasiSeparated X,
    IsLocallyAlgebraic E ∧ ∀ X : E, IsQuasiCompact X → IsPrenoetherian X,
    IsLocallyAlgebraic E ∧ ∃ P : ObjectProperty E, P.IsSeparating ∧ P ≤ prenoetherian E] := by
  tfae_have 1 → 2 := fun ⟨P, hP, hn, hpb⟩ => ⟨P, hP, fun X hX =>
    ⟨hn X hX, (isCoherent_of_generators hP (hn.trans prenoetherian_le) hpb hX).2⟩⟩
  tfae_have 2 → 1 := fun ⟨P, hP, h⟩ => isLocallyNoetherian_of_isSeparating (hP.of_le h)
  tfae_have 1 → 3 := fun h => ⟨h.isLocallyAlgebraic, fun X hX => h.quasiCompact_le X hX⟩
  tfae_have 3 → 1 := fun ⟨⟨P, hP, hqc, hpb⟩, h⟩ => ⟨P, hP, fun X hX => h X (hqc X hX), hpb⟩
  tfae_have 1 → 4 := fun h => ⟨h.isLocallyAlgebraic, _, h.isSeparating, le_rfl⟩
  tfae_have 4 → 3 := fun ⟨h, P, hP, hn⟩ =>
    ⟨h, fun X hX => IsQuasiCompact.isPrenoetherian hP hn hX⟩
  tfae_finish

/-- VI.2.13: a topos is noetherian if and only if it is locally noetherian and coherent. -/
theorem isNoetherianTopos_iff :
    IsNoetherianTopos E ↔ IsLocallyNoetherian E ∧ IsCoherentTopos E :=
  ⟨fun h => ⟨h.1, h.1.isAlgebraic, h.2⟩, fun h => ⟨h.1, h.2.2⟩⟩

/-- VI.2.11, second form: a topos is noetherian if and only if it is locally noetherian and its
final object is prenoetherian and quasi-separated. -/
theorem isNoetherianTopos_iff_prenoetherian : IsNoetherianTopos E ↔
    IsLocallyNoetherian E ∧ IsPrenoetherian (⊤_ E) ∧ IsQuasiSeparated (⊤_ E) :=
  ⟨fun h => ⟨h.1, h.1.quasiCompact_le _ h.2.1, h.2.2⟩,
    fun h => ⟨h.1, h.2.1.isQuasiCompact, h.2.2⟩⟩

/-- VI.2.12: if `E` is locally noetherian, so is `E/X`. -/
theorem IsLocallyNoetherian.over (hE : IsLocallyNoetherian E) (X : E) :
    IsLocallyNoetherian (Over X) := by
  obtain ⟨P, hP, h⟩ := ((isLocallyNoetherian_tfae E).out 1 2).1 hE
  refine ((isLocallyNoetherian_tfae (Over X)).out 1 2).2 ?_
  exact ⟨P.inverseImage (Over.forget X), isSeparating_over hP X, fun Y hY =>
      ⟨(isPrenoetherian_over_iff Y).2 (h _ hY).1, (isQuasiSeparated_over_iff Y).2 (h _ hY).2⟩⟩

/-- VI.2.12: if the final object is covered by objects `G i` such that the topoi `E/G i` are locally
noetherian, then `E` is locally noetherian. -/
theorem isLocallyNoetherian_of_cover {ι : Type w} (G : ι → E)
    (hG : EpimorphicFamily fun i => terminal.from (G i))
    (h : ∀ i, IsLocallyNoetherian (Over (G i))) : IsLocallyNoetherian E := by
  refine isLocallyNoetherian_of_isSeparating (isSeparating_of_exists fun X => ?_)
  have hc := hG.pullback_fst (terminal.from X)
  choose P hP hPn using fun i => ((isLocallyNoetherian_tfae (Over (G i))).out 1 2).1 (h i)
  choose κ H a hH ha using fun i => exists_epimorphicFamily (hP i)
    (Over.mk (pullback.snd (terminal.from X) (terminal.from (G i))))
  exact ⟨Σ i, κ i, fun s => (H s.1 s.2).left, _, fun s =>
    ⟨(isPrenoetherian_over_iff _).1 (hPn _ _ (hH s.1 s.2)).1,
      (isQuasiSeparated_over_iff _).1 (hPn _ _ (hH s.1 s.2)).2⟩,
    hc.trans fun i => (ha i).over_left⟩

/-- VI.2.12 and 2.13: in a locally noetherian topos, the noetherian objects are the coherent
objects. -/
theorem IsLocallyNoetherian.isNoetherianObject_iff (hE : IsLocallyNoetherian E) (X : E) :
    IsNoetherianObject X ↔ IsCoherent X := by
  rw [IsNoetherianObject, isNoetherianTopos_iff, isCoherentTopos_over_iff]
  exact ⟨fun h => h.2.1, fun h => ⟨hE.over X, h, hE.isAlgebraic.isAlgebraicObject X⟩⟩

/-- VI.2.12: a topos is locally noetherian if and only if noetherian objects cover its final object.
-/
theorem isLocallyNoetherian_iff_exists : IsLocallyNoetherian E ↔
    ∃ (ι : Type w) (G : ι → E), (∀ i, IsNoetherianObject (G i)) ∧
      EpimorphicFamily fun i => terminal.from (G i) := by
  constructor
  · intro hE
    obtain ⟨ι, G, g, hG, hg⟩ := hE.isLocallyAlgebraic.exists_cover (⊤_ E)
    refine ⟨ι, G, fun i => (hE.isNoetherianObject_iff _).2 (hG i).1, ?_⟩
    have : g = fun i => terminal.from (G i) := funext fun i => Subsingleton.elim _ _
    exact this ▸ hg
  · rintro ⟨ι, G, hG, hg⟩
    exact isLocallyNoetherian_of_cover G hg fun i => (hG i).1

/-- VI.2.14: in a locally noetherian topos that is quasi-separated, every object is
quasi-separated. -/
theorem IsLocallyNoetherian.isQuasiSeparated (hE : IsLocallyNoetherian E)
    (hT : IsQuasiSeparated (⊤_ E)) (X : E) : IsQuasiSeparated X :=
  isQuasiSeparated_of_hom hE.quasiCompactArrow_of_mono (terminal.from X) hT

/-- VI.2.14: in a locally noetherian topos that is quasi-separated, the prenoetherian, the coherent
and the noetherian objects are the same. -/
theorem IsLocallyNoetherian.isPrenoetherian_iff (hE : IsLocallyNoetherian E)
    (hT : IsQuasiSeparated (⊤_ E)) (X : E) :
    (IsPrenoetherian X ↔ IsCoherent X) ∧ (IsCoherent X ↔ IsNoetherianObject X) :=
  ⟨⟨fun h => ⟨h.isQuasiCompact, hE.isQuasiSeparated hT X⟩, fun h => hE.quasiCompact_le _ h.1⟩,
    (hE.isNoetherianObject_iff X).symm⟩

/-- VI.2.14: in a locally noetherian topos that is quasi-separated, a quotient of a coherent object
is coherent. In particular this holds for cokernels (1.25 (ii bis)). -/
theorem IsLocallyNoetherian.isCoherent_of_epi (hE : IsLocallyNoetherian E)
    (hT : IsQuasiSeparated (⊤_ E)) {X Y : E} (p : X ⟶ Y) [Epi p] (hX : IsCoherent X) :
    IsCoherent Y :=
  ⟨hX.1.of_epi p, hE.isQuasiSeparated hT Y⟩

end Topoi

end SGA.SGA4.ExposeVI.Topos
