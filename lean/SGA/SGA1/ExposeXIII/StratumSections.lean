/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeXIII.ConnectedAlong

/-!
# SGA 1, Exposé XIII, 2.4 2): sections of a direct image along a stratum

Let `i : U ⟶ X`, `V ⟶ U` an étale covering which is connected along a set `T` of points of `X` (`IsConnectedAlong`), and `A` a sheaf of sets on `U`.

* `StratumChart`: over an étale `W₀ ⟶ X`, a finite set `S` of sections of `A` over `V ×_X W₀` which represent each germ exactly once, and a finite
  set `L` of automorphisms of `V ×_X W₀` which represent each germ of a map to `V` exactly once. The set `S` is stable under `L`.
* `StratumChart.isGoodAt`: the sections of `S` which are invariant under `L` come from sections of `i_* A` over `W₀`. These represent each germ of `i_* A`
  exactly once, at each point over `T`.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry Opposite TopologicalSpace IsLocalRing
open AlgebraicGeometry.Scheme (section_eq_of_local existsUnique_section_of_cover)

-- See the comment in `SGA.Foundations.Etale.Functoriality`.
set_option backward.isDefEq.respectTransparency false

namespace SGA.SGA1.ExposeXIII

variable {X U : Scheme.{u}} (i : U ⟶ X) (V : U.Etale)

section Lift

variable {i V}

/-- `V ×_X W` is the fibre product of `V ×_X W₀` and `U ×_X W` over `U ×_X W₀`. -/
lemma exists_overCover_lift {W W₀ : X.Etale} (b : W ⟶ W₀) {Z : U.Etale} (r : Z ⟶ (Scheme.Etale.pullback i).obj W)
    (d : Z ⟶ (overCover i V).obj W₀) (h : r ≫ (Scheme.Etale.pullback i).map b = d ≫ overCoverSnd i V W₀) :
    ∃ m : Z ⟶ (overCover i V).obj W, m ≫ overCoverSnd i V W = r ∧ m ≫ (overCover i V).map b = d := by
  let v : Z ⟶ V := d ≫ overCoverFst i V W₀
  have hv : v.left ≫ V.hom = Z.hom := MorphismProperty.Over.w v
  have hr : r.left ≫ pullback.snd W.hom i = Z.hom := MorphismProperty.Over.w r
  have hf : (r.left ≫ pullback.fst W.hom i) ≫ W.hom = v.left ≫ V.hom ≫ i := by
    rw [Category.assoc, pullback.condition, reassoc_of% hr, reassoc_of% hv]
  let m : Z ⟶ (overCover i V).obj W := MorphismProperty.Over.homMk (pullback.lift (r.left ≫ pullback.fst W.hom i) v.left hf) (by
    change pullback.lift _ _ _ ≫ pullback.snd W.hom (V.hom ≫ i) ≫ V.hom = Z.hom
    rw [pullback.lift_snd_assoc, hv])
  have hm₁ : m.left ≫ pullback.fst W.hom (V.hom ≫ i) = r.left ≫ pullback.fst W.hom i := pullback.lift_fst _ _ _
  have hm₂ : m.left ≫ pullback.snd W.hom (V.hom ≫ i) = v.left := pullback.lift_snd _ _ _
  refine ⟨m, MorphismProperty.Over.Hom.ext (pullback.hom_ext ?_ ?_), MorphismProperty.Over.Hom.ext (pullback.hom_ext ?_ ?_)⟩
  · change (m.left ≫ (overCoverSnd i V W).left) ≫ pullback.fst W.hom i = _
    rw [Category.assoc]
    exact (congrArg (m.left ≫ ·) (pullback.lift_fst _ _ _)).trans hm₁
  · exact (MorphismProperty.Over.w (m ≫ overCoverSnd i V W)).trans (MorphismProperty.Over.w r).symm
  · change (m.left ≫ ((overCover i V).map b).left) ≫ pullback.fst W₀.hom (V.hom ≫ i) = d.left ≫ pullback.fst W₀.hom (V.hom ≫ i)
    have h₁ : ((overCover i V).map b).left ≫ pullback.fst W₀.hom (V.hom ≫ i) = pullback.fst W.hom (V.hom ≫ i) ≫ b.left := pullback.lift_fst _ _ _
    have h₂ : (overCoverSnd i V W₀).left ≫ pullback.fst W₀.hom i = pullback.fst W₀.hom (V.hom ≫ i) := pullback.lift_fst _ _ _
    have h₃ : ((Scheme.Etale.pullback i).map b).left ≫ pullback.fst W₀.hom i = pullback.fst W.hom i ≫ b.left := pullback.lift_fst _ _ _
    have h₄ : r.left ≫ ((Scheme.Etale.pullback i).map b).left = d.left ≫ (overCoverSnd i V W₀).left :=
      congrArg (fun q : Z ⟶ (Scheme.Etale.pullback i).obj W₀ ↦ q.left) h
    rw [Category.assoc, h₁, reassoc_of% hm₁, ← h₃, reassoc_of% h₄, h₂]
  · change (m.left ≫ ((overCover i V).map b).left) ≫ pullback.snd W₀.hom (V.hom ≫ i) = d.left ≫ pullback.snd W₀.hom (V.hom ≫ i)
    have h₁ : ((overCover i V).map b).left ≫ pullback.snd W₀.hom (V.hom ≫ i) = pullback.snd W.hom (V.hom ≫ i) := pullback.lift_snd _ _ _
    rw [Category.assoc, h₁, hm₂]
    rfl

variable [Surjective V.hom]

/-- `V ×_X W ⟶ U ×_X W` is surjective. -/
lemma exists_overCoverSnd_eq (W : X.Etale) (u : ((Scheme.Etale.pullback i).obj W).left) : ∃ d, (overCoverSnd i V W).left d = u := by
  obtain ⟨v, hv⟩ := V.hom.surjective (pullback.snd W.hom i u)
  obtain ⟨d, hd₁, hd₂⟩ := Scheme.Pullback.exists_preimage_pullback (f := pullback.snd W.hom i) (g := V.hom) u v hv.symm
  let l : pullback (pullback.snd W.hom i) V.hom ⟶ pullback W.hom (V.hom ≫ i) :=
    pullback.lift (pullback.fst _ _ ≫ pullback.fst _ _) (pullback.snd _ _) (by
      rw [Category.assoc, pullback.condition, reassoc_of% (pullback.condition (f := pullback.snd W.hom i) (g := V.hom))])
  refine ⟨l d, ?_⟩
  have h₁ : l ≫ (overCoverSnd i V W).left = pullback.fst _ _ := by
    refine pullback.hom_ext ?_ ?_
    · have h₂ : (overCoverSnd i V W).left ≫ pullback.fst W.hom i = pullback.fst W.hom (V.hom ≫ i) := pullback.lift_fst _ _ _
      rw [Category.assoc, h₂]
      exact pullback.lift_fst _ _ _
    · have h₂ : (overCoverSnd i V W).left ≫ pullback.snd W.hom i = pullback.snd W.hom (V.hom ≫ i) ≫ V.hom := pullback.lift_snd _ _ _
      rw [Category.assoc, h₂, ← Category.assoc, pullback.lift_snd, pullback.condition]
  rw [← hd₁, ← h₁]
  rfl

/-- A section over `U ×_X W` is known by its restriction to `V ×_X W`. -/
lemma injective_map_overCoverSnd (A : Sheaf U.smallEtaleTopology (Type u)) (W : X.Etale) :
    Function.Injective (A.obj.map (overCoverSnd i V W).op) := fun x y h ↦
  section_eq_of_local A fun u ↦ by
    obtain ⟨d, hd⟩ := exists_overCoverSnd_eq (V := V) W u
    exact ⟨_, overCoverSnd i V W, d, hd, h⟩

end Lift

/-- Over an étale `W₀ ⟶ X`: a finite set of sections of `A` over `V ×_X W₀` which represent each germ exactly once, and a finite set of endomorphisms of
`V ×_X W₀` over `U ×_X W₀` which represent each germ of such a map exactly once. -/
structure StratumChart (A : Sheaf U.smallEtaleTopology (Type u)) (W₀ : X.Etale) where
  /-- The sections. -/
  S : Set (A.obj.obj (op ((overCover i V).obj W₀)))
  finS : S.Finite
  goodS : ∀ p, IsGoodAt (fun s : S ↦ s.1) p
  /-- The endomorphisms. -/
  L : Set ((overCover i V).obj W₀ ⟶ (overCover i V).obj W₀)
  finL : L.Finite
  comp_snd : ∀ l ∈ L, l ≫ overCoverSnd i V W₀ = overCoverSnd i V W₀
  cover : ∀ ⦃Z : U.Etale⦄ (a b : Z ⟶ (overCover i V).obj W₀), a ≫ overCoverSnd i V W₀ = b ≫ overCoverSnd i V W₀ → ∀ z : Z.left,
    ∃ l ∈ L, ∃ (Z' : U.Etale) (c : Z' ⟶ Z), z ∈ Set.range c.left ∧ c ≫ b = c ≫ a ≫ l
  uniq : ∀ ⦃Z : U.Etale⦄ (a : Z ⟶ (overCover i V).obj W₀), Nonempty Z.left → ∀ l ∈ L, ∀ l' ∈ L, a ≫ l = a ≫ l' → l = l'
  map_mem : ∀ l ∈ L, ∀ s ∈ S, A.obj.map l.op s ∈ S
  comp_mem : ∀ l ∈ L, ∀ l' ∈ L, l ≫ l' ∈ L

namespace StratumChart

variable {i V} {A : Sheaf U.smallEtaleTopology (Type u)} {W₀ : X.Etale} (C : StratumChart i V A W₀)

/-- The endomorphism of `V ×_X W` given by an element of `L`. -/
lemma exists_lift {l : (overCover i V).obj W₀ ⟶ (overCover i V).obj W₀} (hl : l ∈ C.L) {W : X.Etale} (b : W ⟶ W₀) :
    ∃ m : (overCover i V).obj W ⟶ (overCover i V).obj W, m ≫ overCoverSnd i V W = overCoverSnd i V W ∧
      m ≫ (overCover i V).map b = (overCover i V).map b ≫ l :=
  exists_overCover_lift b (overCoverSnd i V W) ((overCover i V).map b ≫ l) (by
    rw [Category.assoc, C.comp_snd l hl]
    exact (overCover_map_snd i V b).symm)

/-- Two elements of `S` with the same restriction to a nonempty scheme are equal. -/
lemma eq_of_map_eq {s s' : A.obj.obj (op ((overCover i V).obj W₀))} (hs : s ∈ C.S) (hs' : s' ∈ C.S) {Z : U.Etale}
    (a : Z ⟶ (overCover i V).obj W₀) (hZ : Nonempty Z.left) (h : A.obj.map a.op s = A.obj.map a.op s') : s = s' := by
  obtain ⟨z⟩ := hZ
  exact congrArg Subtype.val ((C.goodS (a.left z)).1 ⟨s, hs⟩ ⟨s', hs'⟩ Z a z rfl h)

/-- The invariant elements of `S`. -/
abbrev Invariants : Type u := {s : C.S // ∀ l ∈ C.L, A.obj.map l.op s.1 = s.1}

instance : Finite C.Invariants :=
  have : Finite C.S := C.finS
  Subtype.finite

variable [Surjective V.hom]

include C in
/-- The invariant elements of `S` come from sections over `U ×_X W₀`. -/
lemma existsUnique_invariantSection (s : C.Invariants) :
    ∃! x : A.obj.obj (op ((Scheme.Etale.pullback i).obj W₀)), A.obj.map (overCoverSnd i V W₀).op x = s.1.1 := by
  obtain ⟨x, hx, hu⟩ := existsUnique_section_of_cover A ((Scheme.Etale.pullback i).obj W₀) (fun _ : PUnit.{1} ↦ (overCover i V).obj W₀)
    (fun _ ↦ overCoverSnd i V W₀) (fun u ↦ ⟨⟨⟩, exists_overCoverSnd_eq W₀ u⟩) (fun _ ↦ s.1.1) fun _ _ Z p q hpq ↦
      section_eq_of_local A fun z ↦ by
        obtain ⟨l, hl, Z', c, ⟨z', hz'⟩, h⟩ := C.cover p q hpq z
        refine ⟨Z', c, z', hz', ?_⟩
        rw [← Functor.map_comp_apply, ← Functor.map_comp_apply, ← op_comp, ← op_comp, h]
        have h₁ := congrArg (A.obj.map (c ≫ p).op) (s.2 l hl)
        rw [← Functor.map_comp_apply, ← op_comp, Category.assoc] at h₁
        exact h₁.symm
  exact ⟨x, hx ⟨⟩, fun y hy ↦ hu y fun _ ↦ hy⟩

/-- The section over `U ×_X W₀` given by an invariant element of `S`. -/
noncomputable def invariantSection (s : C.Invariants) : A.obj.obj (op ((Scheme.Etale.pullback i).obj W₀)) :=
  (C.existsUnique_invariantSection s).choose

lemma map_invariantSection (s : C.Invariants) : A.obj.map (overCoverSnd i V W₀).op (C.invariantSection s) = s.1.1 :=
  (C.existsUnique_invariantSection s).choose_spec.1

lemma map_invariantSection' (s : C.Invariants) {W : X.Etale} (b : W ⟶ W₀) :
    A.obj.map (overCoverSnd i V W).op (A.obj.map ((Scheme.Etale.pullback i).map b).op (C.invariantSection s)) =
      A.obj.map ((overCover i V).map b).op s.1.1 := by
  rw [← C.map_invariantSection s, ← Functor.map_comp_apply, ← Functor.map_comp_apply, ← op_comp, ← op_comp]
  exact congrArg (fun k : (overCover i V).obj W ⟶ (Scheme.Etale.pullback i).obj W₀ ↦ A.obj.map k.op (C.invariantSection s))
    (overCover_map_snd i V b).symm

variable [QuasiCompact (V.hom ≫ i)] [QuasiSeparated (V.hom ≫ i)] {T : Set X} (hT : IsConnectedAlong (V.hom ≫ i) T)

include hT in
/-- The sections of `i_* A` given by the invariant elements of `S` represent each germ exactly once, at each point over `T`. -/
theorem isGoodAt {w : W₀.left} (hw : W₀.hom w ∈ T) :
    IsGoodAt (A := (Scheme.etalePushforward i).obj A) (V := W₀) C.invariantSection w := by
  have hw' {W : X.Etale} {b : W ⟶ W₀} {w' : W.left} (h : b.left w' = w) : W.hom w' ∈ T := by
    have h₁ : b.left ≫ W₀.hom = W.hom := MorphismProperty.Over.w b
    rw [← h₁]
    exact (Scheme.Hom.comp_apply _ _ _).trans (congrArg W₀.hom h) ▸ hw
  refine ⟨fun e e' W b w' hwb h ↦ ?_, fun W b w' y hwb ↦ ?_⟩
  · have h₁ := congrArg (A.obj.map (overCoverSnd i V W).op) h
    have h₂ := ((C.map_invariantSection' e b).symm.trans h₁).trans (C.map_invariantSection' e' b)
    exact Subtype.ext (Subtype.ext (C.eq_of_map_eq e.1.2 e'.1.2 _ (hT.nonempty w' (hw' hwb)) h₂))
  · change A.obj.obj (op ((Scheme.Etale.pullback i).obj W)) at y
    obtain ⟨⟨s, hs⟩, W', a, ha, h⟩ := hT.exists_eq_nbhd C.goodS b w' (hw' hwb) (A.obj.map (overCoverSnd i V W).op y)
    obtain ⟨z, hz⟩ := ha
    have hne : Nonempty ((overCover i V).obj W').left := hT.nonempty (W := W') z (hw' (b := a ≫ b) ((Scheme.Hom.comp_apply _ _ _).trans
      ((congrArg b.left hz).trans hwb)))
    have hy : A.obj.map (overCoverSnd i V W').op (A.obj.map ((Scheme.Etale.pullback i).map a).op y) = A.obj.map ((overCover i V).map (a ≫ b)).op s := by
      rw [← h, ← Functor.map_comp_apply, ← Functor.map_comp_apply, ← op_comp, ← op_comp]
      exact congrArg (fun k : (overCover i V).obj W' ⟶ (Scheme.Etale.pullback i).obj W ↦ A.obj.map k.op y) (overCover_map_snd i V a).symm
    have hinv (l) (hl : l ∈ C.L) : A.obj.map l.op s = s := by
      obtain ⟨m, hm₁, hm₂⟩ := C.exists_lift hl (a ≫ b)
      refine C.eq_of_map_eq (C.map_mem l hl s hs) hs ((overCover i V).map (a ≫ b)) hne ?_
      rw [← Functor.map_comp_apply, ← op_comp, ← hm₂, op_comp, Functor.map_comp_apply, ← hy, ← Functor.map_comp_apply, ← op_comp, hm₁]
    let e : C.Invariants := ⟨⟨s, hs⟩, hinv⟩
    refine ⟨e, W', a, ⟨z, hz⟩, injective_map_overCoverSnd (V := V) A W' (hy.trans (C.map_invariantSection' e (a ≫ b)).symm)⟩

end StratumChart

end SGA.SGA1.ExposeXIII
