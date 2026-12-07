/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA4.ExposeIV.MorphismsToSlices
import SGA.SGA4.ExposeIV.PointsOfSlices

/-!
# SGA 4, Exposé IV, 6.7.3 and 6.7.4: conservative sets of points of slices

* 6.7.4, first part: the points of `E/X` over a conservative set of points of `E` are conservative.
* 6.7.4, second part: if the `X i` cover the final object, and each `E/X i` has a conservative set of
  points, then the images of all these points in `E` are conservative.
* 6.7.3, "conversely": if the `X i` cover the final object and each `E/X i` has enough points, then `E`
  has enough points.
-/

universe w u

open CategoryTheory Limits

namespace SGA.SGA4.ExposeIV

variable {E : Type u} [Category.{w} E]

/-- A set of points of a topos is conservative if an arrow is an isomorphism as soon as it is one at all
points of the set. -/
def IsConservativeSet (S : Set (MorphismOfTopoi (Type w) E)) : Prop :=
  ∀ ⦃A B : E⦄ (f : A ⟶ B), (∀ p ∈ S, IsIso (p.inverseImage.map f)) → IsIso f

theorem hasEnoughToposPoints_iff : HasEnoughToposPoints E ↔
    IsConservativeSet (Set.univ : Set (MorphismOfTopoi (Type w) E)) :=
  ⟨fun h _ _ f hf => h f fun p => hf p trivial, fun h _ _ f hf => h f fun p _ => hf p⟩

variable [IsTopos E]

/-- IV.6.7.4, first part: if `S` is a conservative set of points of `E`, then the points of `E/X` that
are given by a point `p` of `S` and an element of the fibre of `X` at `p` form a conservative set. -/
theorem IsConservativeSet.over {S : Set (MorphismOfTopoi (Type w) E)} (hS : IsConservativeSet S)
    (X : E) : IsConservativeSet {p' : MorphismOfTopoi (Type w) (Over X) |
      ∃ p ∈ S, ∃ q : PUnit.{w + 1} ⟶ p.inverseImage.obj X, p' = pointOfSlice p q} := by
  intro A B f hf
  have h : IsIso f.left := by
    refine hS _ fun p hp => ?_
    rw [isIso_iff_bijective, Function.bijective_iff_existsUnique]
    intro b
    exact existsUnique_of_isIso_sliceFibre p (↾fun _ => p.inverseImage.map B.hom b) f
      (hf (pointOfSlice p _) ⟨p, hp, _, rfl⟩) b rfl
  have : IsIso ((Over.forget X).map f) := h
  exact isIso_of_reflects_iso f (Over.forget X)

/-- If the `X i` cover the final object, an arrow `f` is an isomorphism as soon as all `X i × f` are. -/
theorem isIso_of_cover {ι : Type w} {X : ι → E} (hX : EpimorphicFamily fun i => terminal.from (X i))
    {A B : E} (f : A ⟶ B) (h : ∀ i, IsIso ((Over.star (X i)).map f)) : IsIso f := by
  have h' (i : ι) : IsIso (prod.map (𝟙 (X i)) f) := by
    have : IsIso ((Over.star (X i)).map f).left :=
      inferInstanceAs (IsIso ((Over.forget (X i)).map ((Over.star (X i)).map f)))
    rw [← Over.star_map_left]
    exact this
  -- the `X i × T` cover `T`
  have hc (T : E) : EpimorphicFamily fun i => (prod.snd : X i ⨯ T ⟶ T) := by
    refine (hX.pullback_fst (terminal.from T)).of_refine fun i =>
      ⟨i, prod.lift (pullback.snd _ _) (pullback.fst _ _), prod.lift_snd _ _⟩
  have hepi : Epi f := ⟨fun a b hab => hc B _ _ fun i => by
    rw [← cancel_epi (prod.map (𝟙 (X i)) f), ← Category.assoc, ← Category.assoc, prod.map_snd,
      Category.assoc, Category.assoc, hab]⟩
  have hmono : Mono f := ⟨fun {T} a b hab => hc T _ _ fun i => by
    have e : prod.map (𝟙 (X i)) a = prod.map (𝟙 (X i)) b := by
      rw [← cancel_mono (prod.map (𝟙 (X i)) f), prod.map_map, prod.map_map, hab]
    rw [← prod.map_snd (𝟙 (X i)) a, e, prod.map_snd]⟩
  exact isIso_of_mono_of_epi f

/-- IV.6.7.4, second part: let the `X i` cover the final object of `E`, and let `S i` be a conservative
set of points of `E/X i`. Then the images in `E` of the points of all `S i` form a conservative set. -/
theorem isConservativeSet_of_cover {ι : Type w} {X : ι → E}
    (hX : EpimorphicFamily fun i => terminal.from (X i))
    {S : ∀ i, Set (MorphismOfTopoi (Type w) (Over (X i)))} (hS : ∀ i, IsConservativeSet (S i)) :
    IsConservativeSet {p : MorphismOfTopoi (Type w) E |
      ∃ i, ∃ p' ∈ S i, p = sliceComposite p'} :=
  fun _ _ f hf => isIso_of_cover hX f fun i =>
    hS i _ fun p' hp' => hf (sliceComposite p') ⟨i, p', hp', rfl⟩

/-- IV.6.7.3, "conversely", for a topos: if the `X i` cover the final object of `E`, and all topoi `E/X i`
have enough points, then `E` has enough points. -/
theorem hasEnoughToposPoints_of_cover {ι : Type w} {X : ι → E}
    (hX : EpimorphicFamily fun i => terminal.from (X i))
    (h : ∀ i, HasEnoughToposPoints (Over (X i))) : HasEnoughToposPoints E :=
  fun _ _ f hf => isConservativeSet_of_cover hX (fun i => hasEnoughToposPoints_iff.1 (h i)) f
    fun p _ => hf p

/-- IV.9.7.4, first part: let `S` be a conservative set of points of `E`. An open `U` of `E` is contained in
an open `V` if and only if every point of `S` that belongs to `U` belongs to `V`. So `U` is determined by
the points of `S` that belong to it. A point `p` belongs to `U` if `p^* U` is not empty; by 6.7.2 this says
that `p` comes from a point of `E/U`. -/
theorem IsConservativeSet.nonempty_hom_iff {S : Set (MorphismOfTopoi (Type w) E)}
    (hS : IsConservativeSet S) (U V : E) [Mono (terminal.from U)] [Mono (terminal.from V)] :
    Nonempty (U ⟶ V) ↔ ∀ p ∈ S, Nonempty (p.inverseImage.obj U) → Nonempty (p.inverseImage.obj V) := by
  refine ⟨fun ⟨f⟩ p _ ⟨x⟩ => ⟨p.inverseImage.map f x⟩, fun h => ?_⟩
  have hsub (p : MorphismOfTopoi (Type w) E) (W : E) [Mono (terminal.from W)] :
      Subsingleton (p.inverseImage.obj W) := by
    have := p.preservesFiniteLimits
    have hT : IsTerminal (p.inverseImage.obj (⊤_ E)) :=
      terminalIsTerminal.isTerminalObj p.inverseImage _
    have hm : Function.Injective (p.inverseImage.map (terminal.from W)) :=
      (mono_iff_injective _).1 inferInstance
    refine ⟨fun x y => hm ?_⟩
    exact congrFun (congrArg (fun t : p.inverseImage.obj W ⟶ p.inverseImage.obj (⊤_ E) => ⇑t)
      (hT.hom_ext (p.inverseImage.map (terminal.from W)) (↾fun _ =>
        p.inverseImage.map (terminal.from W) y))) x
  have hiso : IsIso (prod.fst : U ⨯ V ⟶ U) := by
    refine hS _ fun p hp => ?_
    have := p.preservesFiniteLimits
    have hmono : Mono (prod.fst : U ⨯ V ⟶ U) := ⟨fun a b hab => Limits.prod.hom_ext hab
      ((cancel_mono (terminal.from V)).1 (Subsingleton.elim _ _))⟩
    have sq := (IsPullback.of_hasBinaryProduct' U V).map p.inverseImage
    rw [isIso_iff_bijective]
    refine ⟨(mono_iff_injective _).1 inferInstance, fun x => ?_⟩
    obtain ⟨y⟩ := h p hp ⟨x⟩
    have := hsub p V
    have hT : IsTerminal (p.inverseImage.obj (⊤_ E)) :=
      terminalIsTerminal.isTerminalObj p.inverseImage _
    obtain ⟨z, hz, -⟩ := Types.exists_of_isPullback sq x y (by
      exact congrFun (congrArg (fun t : PUnit.{w + 1} ⟶ p.inverseImage.obj (⊤_ E) => ⇑t)
        (hT.hom_ext (↾fun _ => p.inverseImage.map (terminal.from U) x)
          (↾fun _ => p.inverseImage.map (terminal.from V) y))) PUnit.unit)
    exact ⟨z, hz⟩
  exact ⟨inv (prod.fst : U ⨯ V ⟶ U) ≫ prod.snd⟩

end SGA.SGA4.ExposeIV
