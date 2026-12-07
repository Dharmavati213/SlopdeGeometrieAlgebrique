/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import Mathlib.AlgebraicGeometry.Morphisms.Flat
import Mathlib.AlgebraicGeometry.Sites.Fpqc
import Mathlib.CategoryTheory.Limits.Constructions.Over.Connected
import Mathlib.CategoryTheory.Monoidal.Cartesian.Mod
import Mathlib.CategoryTheory.Monoidal.Cartesian.Over
import Mathlib.CategoryTheory.Sites.EqualizerSheafCondition
import Mathlib.CategoryTheory.Sites.Over

/-!
# fppf quotients

Let `d₀, d₁ : R ⟶ X` be two morphisms of `S`-schemes. A morphism `q : X ⟶ Q` of `S`-schemes is an
*fppf quotient* of the pair (`IsFppfCoequalizer d₀ d₁ q`) if `q` is flat, surjective and locally of
finite presentation, and the square

```
R --d₀--> X
|d₁       |q
v         v
X --q-->  Q
```

is cartesian: `(d₀, d₁)` identifies `R` with `X ×_Q X`. Then `q` is a coequalizer of `d₀` and `d₁`
in `Sch/S`, and `Q` represents the fppf quotient sheaf: for every fppf sheaf `F` on `Sch/S`, `F(Q)`
is the set of sections `s` of `F` over `X` with `d₀^* s = d₁^* s`
(`IsFppfCoequalizer.existsUnique_map_eq`). This is how SGA 3 IV 4.6.15 reads "the quotient `X/R`
exists". No sheafification is involved, in keeping with the repository's `Type u`-valued fppf
sheaves on mathlib's large site.

For an action of a group scheme `H` on `X`, the pair is the action and the projection
`H ×_S X ⇉ X`, and we write `IsFppfQuotient H q`: then `X` is an fppf `H`-torsor over `Q`
(SGA 3 IV 5.1.7). Existence theorems for quotients (SGA 3 V 4.1, VI_A 3.2) are stated with these
predicates.

* `IsFppfCoequalizer.desc`, `fac`, `hom_ext`, `isColimit`: the universal property in `Sch/S`.
* `IsFppfCoequalizer.existsUnique_map_eq`: the universal property for fppf sheaves.
* `IsFppfCoequalizer.iso`: the quotient is unique up to unique isomorphism.
* `IsFppfCoequalizer.pullbackSnd`: the quotient commutes with base change `Q' ⟶ Q`.
* `IsFppfCoequalizer.baseChange`: the quotient commutes with base change `S' ⟶ S`.

## References

* SGA 3, Exposé IV, 4.6, 5.1.6–5.1.7, 6.3.3; Exposé V, 4.1.
* [Stacks Project, Tag 0497](https://stacks.math.columbia.edu/tag/0497) (torsors).
-/

universe w u

open CategoryTheory Limits Opposite MonoidalCategory CartesianMonoidalCategory MonObj

namespace AlgebraicGeometry

variable {S : Scheme.{u}}

/-- The base change of a morphism of `S`-schemes along `f : S' ⟶ S` is a base change. -/
lemma isPullback_pullback_map_left {S' : Scheme.{u}} (f : S' ⟶ S) {X Q : Over S} (p : X ⟶ Q) :
    IsPullback (pullback.fst X.hom f) ((Over.pullback f).map p).left p.left
      (pullback.fst Q.hom f) := by
  have hfst : ((Over.pullback f).map p).left ≫ pullback.fst Q.hom f =
      pullback.fst X.hom f ≫ p.left := pullback.lift_fst _ _ _
  have hsnd : ((Over.pullback f).map p).left ≫ pullback.snd Q.hom f =
      pullback.snd X.hom f := pullback.lift_snd _ _ _
  have h₁ : IsPullback (pullback.fst X.hom f)
      (((Over.pullback f).map p).left ≫ pullback.snd Q.hom f) (p.left ≫ Q.hom) f := by
    rw [hsnd, Over.w]
    exact IsPullback.of_hasPullback _ _
  exact IsPullback.of_bot h₁ hfst.symm (IsPullback.of_hasPullback _ _)

/-- `q : X ⟶ Q` is an fppf quotient of the pair `d₀, d₁ : R ⟶ X`: `q` is an fppf covering and
`(d₀, d₁)` identifies `R` with `X ×_Q X`. -/
structure IsFppfCoequalizer {R X Q : Over S} (d₀ d₁ : R ⟶ X) (q : X ⟶ Q) : Prop where
  flat : Flat q.left
  locallyOfFinitePresentation : LocallyOfFinitePresentation q.left
  surjective : Surjective q.left
  isPullback : IsPullback d₀ d₁ q q

/-- `q : X ⟶ Q` is an fppf quotient of `X` by the action of the group scheme `H`: `q` is an
fppf covering and `(h, x) ↦ (h • x, x)` is an isomorphism `H ×_S X ≅ X ×_Q X` (SGA 3 IV 5.1.7,
6.3.3). -/
abbrev IsFppfQuotient (H : Over S) [GrpObj H] {X Q : Over S} [ModObj H X] (q : X ⟶ Q) : Prop :=
  IsFppfCoequalizer γ[H,X] (snd H X) q

namespace IsFppfCoequalizer

variable {R X Q : Over S} {d₀ d₁ : R ⟶ X} {q : X ⟶ Q} (h : IsFppfCoequalizer d₀ d₁ q)
include h

/-- The quotient map identifies `d₀` and `d₁`. -/
@[reassoc]
lemma w : d₀ ≫ q = d₁ ≫ q := h.isPullback.w

/-- The underlying morphism of schemes of an fppf quotient map is an effective epimorphism. -/
lemma effectiveEpi : EffectiveEpi q.left := by
  have := h.flat
  have := h.locallyOfFinitePresentation
  have := h.surjective
  infer_instance

/-- The square of underlying schemes is cartesian. -/
lemma isPullback_left : IsPullback d₀.left d₁.left q.left q.left :=
  h.isPullback.map (Over.forget S)

lemma left_comp_eq {Z : Scheme.{u}} {g₁ g₂ : Z ⟶ X.left} (hg : g₁ ≫ q.left = g₂ ≫ q.left)
    {Y : Over S} (f : X ⟶ Y) (hf : d₀ ≫ f = d₁ ≫ f) : g₁ ≫ f.left = g₂ ≫ f.left := by
  obtain ⟨l, rfl, rfl⟩ := h.isPullback_left.exists_lift g₁ g₂ hg
  rw [Category.assoc, Category.assoc, ← Over.comp_left, ← Over.comp_left, hf]

/-- Two morphisms out of an fppf quotient which agree on `X` agree. -/
lemma hom_ext {Y : Over S} {f g : Q ⟶ Y} (hfg : q ≫ f = q ≫ g) : f = g := by
  have := h.effectiveEpi
  ext
  rw [← cancel_epi q.left, ← Over.comp_left, hfg, Over.comp_left]

/-- A morphism `X ⟶ Y` which identifies `d₀` and `d₁` factors through the fppf quotient `X ⟶ Q`. -/
lemma exists_fac {Y : Over S} (f : X ⟶ Y) (hf : d₀ ≫ f = d₁ ≫ f) :
    ∃ g : Q ⟶ Y, q ≫ g = f := by
  have := h.effectiveEpi
  have hd : ∀ {Z : Scheme.{u}} (g₁ g₂ : Z ⟶ X.left), g₁ ≫ q.left = g₂ ≫ q.left →
      g₁ ≫ f.left = g₂ ≫ f.left := fun _ _ hg ↦ h.left_comp_eq hg f hf
  refine ⟨Over.homMk (EffectiveEpi.desc q.left f.left hd) ?_, ?_⟩
  · rw [← cancel_epi q.left, EffectiveEpi.fac_assoc, Over.w f, Over.w q]
  · ext
    exact EffectiveEpi.fac q.left f.left hd

/-- The factorization through the fppf quotient of a morphism which identifies `d₀` and `d₁`. -/
noncomputable def desc {Y : Over S} (f : X ⟶ Y) (hf : d₀ ≫ f = d₁ ≫ f) : Q ⟶ Y :=
  (h.exists_fac f hf).choose

@[reassoc (attr := simp)]
lemma fac {Y : Over S} (f : X ⟶ Y) (hf : d₀ ≫ f = d₁ ≫ f) : q ≫ h.desc f hf = f :=
  (h.exists_fac f hf).choose_spec

/-- An fppf quotient map is a coequalizer of `d₀` and `d₁` in `Sch/S`
(SGA 3 IV 3.3.2: an (M)-effective relation is effective). -/
noncomputable def isColimit : IsColimit (Cofork.ofπ q h.w) :=
  Cofork.IsColimit.mk _ (fun s ↦ h.desc s.π s.condition) (fun _ ↦ h.fac _ _)
    fun _ _ hm ↦ h.hom_ext ((h.fac _ _).symm ▸ hm)

/-- `Q` corepresents the morphisms out of `X` which identify `d₀` and `d₁`. -/
noncomputable def homEquiv (Y : Over S) :
    (Q ⟶ Y) ≃ {f : X ⟶ Y // d₀ ≫ f = d₁ ≫ f} where
  toFun g := ⟨q ≫ g, by rw [h.w_assoc]⟩
  invFun f := h.desc f.1 f.2
  left_inv g := h.hom_ext (h.fac _ _)
  right_inv f := Subtype.ext (h.fac _ _)

/-- The sieve generated by an fppf quotient map is an fppf covering sieve of `Sch/S`. -/
lemma generate_singleton_mem :
    Sieve.generate (Presieve.singleton q) ∈ (Scheme.fppfTopology.over S) Q := by
  have := h.flat
  have := h.locallyOfFinitePresentation
  have := h.surjective
  rw [GrothendieckTopology.mem_over_iff, Sieve.overEquiv_generate,
    ← Sieve.arrows_generate_map_eq_functorPushforward, Sieve.generate_sieve,
    Presieve.map_singleton]
  exact Precoverage.generate_mem_toGrothendieck q.left.singleton_mem_fppfPrecoverage

/-- The universal property of an fppf quotient for fppf sheaves (SGA 3 IV 4.6.5, 5.1.7): a section
`s` of an fppf sheaf `F` over `X` with `d₀^* s = d₁^* s` comes from a unique section over `Q`. So
`Q` represents the fppf quotient sheaf of the pair. -/
theorem existsUnique_map_eq {F : (Over S)ᵒᵖ ⥤ Type w}
    (hF : Presieve.IsSheaf (Scheme.fppfTopology.over S) F) (s : F.obj (op X))
    (hs : F.map d₀.op s = F.map d₁.op s) :
    ∃! t : F.obj (op Q), F.map q.op t = s := by
  refine Presieve.isSheafFor_singleton.mp
    ((Presieve.isSheafFor_iff_generate _).mpr (hF _ h.generate_singleton_mem)) s ?_
  intro Z p₁ p₂ hp
  obtain ⟨l, rfl, rfl⟩ := h.isPullback.exists_lift p₁ p₂ hp
  rw [op_comp, op_comp, Functor.map_comp, Functor.map_comp, types_comp_apply, types_comp_apply, hs]

/-- Two fppf quotients of a pair are isomorphic, compatibly with the quotient maps. -/
noncomputable def iso {Q' : Over S} {q' : X ⟶ Q'} (h' : IsFppfCoequalizer d₀ d₁ q') :
    Q ≅ Q' where
  hom := h.desc q' h'.w
  inv := h'.desc q h.w
  hom_inv_id := h.hom_ext (by simp)
  inv_hom_id := h'.hom_ext (by simp)

@[reassoc (attr := simp)]
lemma comp_iso_hom {Q' : Over S} {q' : X ⟶ Q'} (h' : IsFppfCoequalizer d₀ d₁ q') :
    q ≫ (h.iso h').hom = q' :=
  h.fac _ h'.w

/-- The formation of an fppf quotient commutes with base change `g : Q' ⟶ Q` (SGA 3 V 4.1 (iv)):
`Q'` is the fppf quotient of the pair `R ×_Q Q' ⇉ X ×_Q Q'`. -/
lemma pullbackSnd {Q' : Over S} (g : Q' ⟶ Q) :
    IsFppfCoequalizer (R := Limits.pullback (d₀ ≫ q) g) (X := Limits.pullback q g)
      (pullback.lift (pullback.fst _ _ ≫ d₀) (pullback.snd _ _)
        (by rw [Category.assoc, pullback.condition]))
      (pullback.lift (pullback.fst _ _ ≫ d₁) (pullback.snd _ _)
        (by rw [Category.assoc, ← h.w, pullback.condition]))
      (pullback.snd q g) where
  flat := by
    have := h.flat
    exact MorphismProperty.of_isPullback (P := @Flat)
      ((IsPullback.of_hasPullback q g).map (Over.forget S)) this
  locallyOfFinitePresentation := by
    have := h.locallyOfFinitePresentation
    exact MorphismProperty.of_isPullback (P := @LocallyOfFinitePresentation)
      ((IsPullback.of_hasPullback q g).map (Over.forget S)) this
  surjective := by
    have := h.surjective
    exact MorphismProperty.of_isPullback (P := @Surjective)
      ((IsPullback.of_hasPullback q g).map (Over.forget S)) this
  isPullback := by
    refine IsPullback.of_isLimit' ⟨by rw [pullback.lift_snd, pullback.lift_snd]⟩
      (PullbackCone.IsLimit.mk _ (fun s ↦ pullback.lift
        (h.isPullback.lift (s.fst ≫ pullback.fst _ _) (s.snd ≫ pullback.fst _ _) ?_)
        (s.fst ≫ pullback.snd _ _) ?_) (fun s ↦ ?_) (fun s ↦ ?_) (fun s m h₁ h₂ ↦ ?_))
    · rw [Category.assoc, Category.assoc, pullback.condition, reassoc_of% s.condition]
    · rw [IsPullback.lift_fst_assoc, Category.assoc, Category.assoc, pullback.condition]
    · apply pullback.hom_ext
      · rw [Category.assoc, pullback.lift_fst, pullback.lift_fst_assoc, IsPullback.lift_fst]
      · rw [Category.assoc, pullback.lift_snd, pullback.lift_snd]
    · apply pullback.hom_ext
      · rw [Category.assoc, pullback.lift_fst, pullback.lift_fst_assoc, IsPullback.lift_snd]
      · rw [Category.assoc, pullback.lift_snd, pullback.lift_snd, s.condition]
    · apply pullback.hom_ext
      · apply h.isPullback.hom_ext
        · rw [pullback.lift_fst, IsPullback.lift_fst, ← h₁, Category.assoc, Category.assoc,
            pullback.lift_fst]
        · rw [pullback.lift_fst, IsPullback.lift_snd, ← h₂, Category.assoc, Category.assoc,
            pullback.lift_fst]
      · rw [pullback.lift_snd, ← h₁, Category.assoc, pullback.lift_snd]

/-- The formation of an fppf quotient commutes with base change `f : S' ⟶ S` (SGA 3 V 4.1). -/
lemma baseChange {S' : Scheme.{u}} (f : S' ⟶ S) :
    IsFppfCoequalizer ((Over.pullback f).map d₀) ((Over.pullback f).map d₁)
      ((Over.pullback f).map q) where
  flat := by
    have := h.flat
    exact MorphismProperty.of_isPullback (P := @Flat) (isPullback_pullback_map_left f q) this
  locallyOfFinitePresentation := by
    have := h.locallyOfFinitePresentation
    exact MorphismProperty.of_isPullback (P := @LocallyOfFinitePresentation)
      (isPullback_pullback_map_left f q) this
  surjective := by
    have := h.surjective
    exact MorphismProperty.of_isPullback (P := @Surjective) (isPullback_pullback_map_left f q) this
  isPullback := h.isPullback.map (Over.pullback f)

end IsFppfCoequalizer

end AlgebraicGeometry
