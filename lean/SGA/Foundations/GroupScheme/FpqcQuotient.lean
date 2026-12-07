/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import Mathlib.CategoryTheory.Monoidal.Cartesian.Grp
import SGA.Foundations.GroupScheme.Quotient

/-!
# Quotients by faithfully flat quasi-compact morphisms

* `GrpObj.isPullback_kernel_pair`: if `i : N ⟶ G` is the kernel of a homomorphism `u : G ⟶ Q` of
  group objects, the kernel pair of `u` is `G × N ⇉ G`, `(g, n) ↦ (g n, g)`.
* `GrpObj.mono_iff_kernel`: a homomorphism is a monomorphism iff its kernel is trivial.
* `IsFpqcCoequalizer d₀ d₁ q`: the morphism `q : X ⟶ Q` of `S`-schemes is flat, quasi-compact and
  surjective, and its kernel pair is `d₀, d₁ : R ⇉ X`. In the language of SGA 3 IV 3.4, the pair is
  effective for the family of faithfully flat quasi-compact morphisms, with quotient `Q`. This is
  `IsFppfCoequalizer` of `SGA.Foundations.GroupScheme.Quotient` with "locally of finite
  presentation" replaced by "quasi-compact". It implies that `Q` is the cokernel of the pair in
  `Sch/S` (`IsFpqcCoequalizer.isColimit`) and that `Q` represents the quotient sheaf of the pair for
  the fpqc topology (`IsFpqcCoequalizer.existsUnique_map_eq`).

## References

* SGA 3, Exposé IV, 3.4, 4.6.5.
-/

universe w v u

open CategoryTheory Limits Opposite MonoidalCategory CartesianMonoidalCategory MonObj

namespace CategoryTheory.GrpObj

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C] {N G Q : C} [GrpObj G]
  [GrpObj Q]

/-- If `i : N ⟶ G` is the kernel of a homomorphism `u : G ⟶ Q` of group objects, the kernel pair of
`u` is the pair `G ⊗ N ⇉ G` given by `(g, n) ↦ g n` and `(g, n) ↦ g`. -/
lemma isPullback_kernel_pair {i : N ⟶ G} {u : G ⟶ Q} [IsMonHom u]
    (h : IsPullback i (toUnit N) u η[Q]) :
    IsPullback (G ◁ i ≫ μ[G]) (fst G N) u u := by
  have hm {T : C} (a : T ⟶ G) (n : T ⟶ N) : lift a n ≫ G ◁ i ≫ μ[G] = a * (n ≫ i) := by
    rw [← Category.assoc, lift_whiskerLeft]
    rfl
  have h1 {T : C} (n : T ⟶ N) : (n ≫ i) ≫ u = 1 := by
    rw [Category.assoc, h.w, ← Category.assoc, Hom.one_def]
    congr 1
    exact toUnit_unique _ _
  refine IsPullback.of_isLimit' ⟨?_⟩ (PullbackCone.IsLimit.mk _
    (fun s ↦ lift s.snd (h.lift (s.snd⁻¹ * s.fst) (toUnit _) ?_)) (fun s ↦ ?_) (fun s ↦ ?_)
    (fun s m h₁ h₂ ↦ ?_))
  · have h2 : G ◁ i ≫ μ[G] = fst G N * (snd G N ≫ i) := by
      rw [← hm, lift_fst_snd, Category.id_comp]
    rw [h2, MonObj.mul_comp, h1, _root_.mul_one]
  · rw [MonObj.mul_comp, GrpObj.inv_comp, s.condition, inv_mul_cancel, Hom.one_def]
  · rw [hm, IsPullback.lift_fst, mul_inv_cancel_left]
  · exact lift_fst _ _
  · have hm' : m = lift s.snd (m ≫ snd G N) := by
      rw [← h₂]
      exact (lift_comp_fst_snd m).symm
    rw [hm']
    congr 1
    refine h.hom_ext ?_ (toUnit_unique _ _)
    rw [IsPullback.lift_fst, eq_inv_mul_iff_mul_eq, ← hm, ← hm']
    exact h₁

/-- A homomorphism of group objects is a monomorphism iff its kernel is trivial: every point which
it sends to the unit is the unit. -/
lemma mono_iff_kernel (u : G ⟶ Q) [IsMonHom u] :
    Mono u ↔ ∀ ⦃T : C⦄ (x : T ⟶ G), x ≫ u = 1 → x = 1 := by
  refine ⟨fun _ T x hx ↦ ?_, fun h ↦ ⟨fun x y hxy ↦ ?_⟩⟩
  · rw [← cancel_mono u, hx, MonObj.one_comp]
  · refine mul_inv_eq_one.mp (h _ ?_)
    rw [MonObj.mul_comp, GrpObj.inv_comp, hxy, mul_inv_cancel]

end CategoryTheory.GrpObj

namespace AlgebraicGeometry

variable {S : Scheme.{u}}

/-- The morphism `q : X ⟶ Q` of `S`-schemes is an fpqc quotient map for the pair `d₀, d₁ : R ⇉ X`:
it is flat, quasi-compact and surjective, and its kernel pair is `d₀, d₁`. The pair is then
effective for the family of faithfully flat quasi-compact morphisms (SGA 3 IV 3.4), and `Q`
represents the quotient sheaf for the fpqc topology (SGA 3 IV 4.6.5). -/
structure IsFpqcCoequalizer {R X Q : Over S} (d₀ d₁ : R ⟶ X) (q : X ⟶ Q) : Prop where
  flat : Flat q.left
  quasiCompact : QuasiCompact q.left
  surjective : Surjective q.left
  isPullback : IsPullback d₀ d₁ q q

namespace IsFpqcCoequalizer

variable {R X Q : Over S} {d₀ d₁ : R ⟶ X} {q : X ⟶ Q}

/-- A quasi-compact fppf quotient map is an fpqc quotient map. -/
lemma of_isFppfCoequalizer (h : IsFppfCoequalizer d₀ d₁ q) [QuasiCompact q.left] :
    IsFpqcCoequalizer d₀ d₁ q :=
  ⟨h.flat, inferInstance, h.surjective, h.isPullback⟩

variable (h : IsFpqcCoequalizer d₀ d₁ q)
include h

/-- An fpqc quotient map which is locally of finite presentation is an fppf quotient map. -/
lemma isFppfCoequalizer [LocallyOfFinitePresentation q.left] : IsFppfCoequalizer d₀ d₁ q :=
  ⟨h.flat, inferInstance, h.surjective, h.isPullback⟩

/-- The quotient map identifies `d₀` and `d₁`. -/
@[reassoc]
lemma w : d₀ ≫ q = d₁ ≫ q := h.isPullback.w

/-- The underlying morphism of schemes of an fpqc quotient map is an effective epimorphism. -/
lemma effectiveEpi : EffectiveEpi q.left := by
  have := h.flat
  have := h.quasiCompact
  have := h.surjective
  infer_instance

/-- The square of underlying schemes is cartesian. -/
lemma isPullback_left : IsPullback d₀.left d₁.left q.left q.left :=
  h.isPullback.map (Over.forget S)

lemma left_comp_eq {Z : Scheme.{u}} {g₁ g₂ : Z ⟶ X.left} (hg : g₁ ≫ q.left = g₂ ≫ q.left)
    {Y : Over S} (f : X ⟶ Y) (hf : d₀ ≫ f = d₁ ≫ f) : g₁ ≫ f.left = g₂ ≫ f.left := by
  obtain ⟨l, rfl, rfl⟩ := h.isPullback_left.exists_lift g₁ g₂ hg
  rw [Category.assoc, Category.assoc, ← Over.comp_left, ← Over.comp_left, hf]

/-- Two morphisms out of an fpqc quotient which agree on `X` agree. -/
lemma hom_ext {Y : Over S} {f g : Q ⟶ Y} (hfg : q ≫ f = q ≫ g) : f = g := by
  have := h.effectiveEpi
  ext
  rw [← cancel_epi q.left, ← Over.comp_left, hfg, Over.comp_left]

/-- A morphism `X ⟶ Y` which identifies `d₀` and `d₁` factors through the fpqc quotient `X ⟶ Q`. -/
lemma exists_fac {Y : Over S} (f : X ⟶ Y) (hf : d₀ ≫ f = d₁ ≫ f) :
    ∃ g : Q ⟶ Y, q ≫ g = f := by
  have := h.effectiveEpi
  have hd : ∀ {Z : Scheme.{u}} (g₁ g₂ : Z ⟶ X.left), g₁ ≫ q.left = g₂ ≫ q.left →
      g₁ ≫ f.left = g₂ ≫ f.left := fun _ _ hg ↦ h.left_comp_eq hg f hf
  refine ⟨Over.homMk (EffectiveEpi.desc q.left f.left hd) ?_, ?_⟩
  · rw [← cancel_epi q.left, EffectiveEpi.fac_assoc, Over.w f, Over.w q]
  · ext
    exact EffectiveEpi.fac q.left f.left hd

/-- The factorization through the fpqc quotient of a morphism which identifies `d₀` and `d₁`. -/
noncomputable def desc {Y : Over S} (f : X ⟶ Y) (hf : d₀ ≫ f = d₁ ≫ f) : Q ⟶ Y :=
  (h.exists_fac f hf).choose

@[reassoc (attr := simp)]
lemma fac {Y : Over S} (f : X ⟶ Y) (hf : d₀ ≫ f = d₁ ≫ f) : q ≫ h.desc f hf = f :=
  (h.exists_fac f hf).choose_spec

/-- An fpqc quotient map is a coequalizer of `d₀` and `d₁` in `Sch/S` (SGA 3 IV 3.3.2). -/
noncomputable def isColimit : IsColimit (Cofork.ofπ q h.w) :=
  Cofork.IsColimit.mk _ (fun s ↦ h.desc s.π s.condition) (fun _ ↦ h.fac _ _)
    fun _ _ hm ↦ h.hom_ext ((h.fac _ _).symm ▸ hm)

/-- The sieve generated by an fpqc quotient map is an fpqc covering sieve of `Sch/S`. -/
lemma generate_singleton_mem :
    Sieve.generate (Presieve.singleton q) ∈ (Scheme.fpqcTopology.over S) Q := by
  have := h.flat
  have := h.quasiCompact
  have := h.surjective
  rw [GrothendieckTopology.mem_over_iff, Sieve.overEquiv_generate,
    ← Sieve.arrows_generate_map_eq_functorPushforward, Sieve.generate_sieve,
    Presieve.map_singleton]
  exact Precoverage.generate_mem_toGrothendieck q.left.singleton_mem_fpqcPrecoverage

/-- The universal property of an fpqc quotient for fpqc sheaves (SGA 3 IV 4.6.5): a section `s` of
an fpqc sheaf `F` over `X` with `d₀^* s = d₁^* s` comes from a unique section over `Q`. So `Q`
represents the fpqc quotient sheaf of the pair. -/
theorem existsUnique_map_eq {F : (Over S)ᵒᵖ ⥤ Type w}
    (hF : Presieve.IsSheaf (Scheme.fpqcTopology.over S) F) (s : F.obj (op X))
    (hs : F.map d₀.op s = F.map d₁.op s) :
    ∃! t : F.obj (op Q), F.map q.op t = s := by
  refine Presieve.isSheafFor_singleton.mp
    ((Presieve.isSheafFor_iff_generate _).mpr (hF _ h.generate_singleton_mem)) s ?_
  intro Z p₁ p₂ hp
  obtain ⟨l, rfl, rfl⟩ := h.isPullback.exists_lift p₁ p₂ hp
  rw [op_comp, op_comp, Functor.map_comp, Functor.map_comp, types_comp_apply, types_comp_apply, hs]

/-- Two fpqc quotients of a pair are isomorphic, compatibly with the quotient maps. -/
noncomputable def iso {Q' : Over S} {q' : X ⟶ Q'} (h' : IsFpqcCoequalizer d₀ d₁ q') :
    Q ≅ Q' where
  hom := h.desc q' h'.w
  inv := h'.desc q h.w
  hom_inv_id := h.hom_ext (by simp)
  inv_hom_id := h'.hom_ext (by simp)

@[reassoc (attr := simp)]
lemma comp_iso_hom {Q' : Over S} {q' : X ⟶ Q'} (h' : IsFpqcCoequalizer d₀ d₁ q') :
    q ≫ (h.iso h').hom = q' :=
  h.fac _ h'.w

/-- The formation of an fpqc quotient commutes with base change `f : S' ⟶ S`. -/
lemma baseChange {S' : Scheme.{u}} (f : S' ⟶ S) :
    IsFpqcCoequalizer ((Over.pullback f).map d₀) ((Over.pullback f).map d₁)
      ((Over.pullback f).map q) where
  flat := by
    have := h.flat
    exact MorphismProperty.of_isPullback (P := @Flat) (isPullback_pullback_map_left f q) this
  quasiCompact := by
    have := h.quasiCompact
    exact MorphismProperty.of_isPullback (P := @QuasiCompact) (isPullback_pullback_map_left f q)
      this
  surjective := by
    have := h.surjective
    exact MorphismProperty.of_isPullback (P := @Surjective) (isPullback_pullback_map_left f q) this
  isPullback := h.isPullback.map (Over.pullback f)

end IsFpqcCoequalizer

/-- If `i : N ⟶ G` is the kernel of a faithfully flat quasi-compact homomorphism `u : G ⟶ Q` of
group schemes over `S`, then `u` is the fpqc quotient of `G` by the right translations by `N`
(SGA 3 IV 4.6.5.1, 5.2). -/
lemma isFpqcCoequalizer_of_kernel {N G Q : Over S} [GrpObj G] [GrpObj Q] {i : N ⟶ G} {u : G ⟶ Q}
    [IsMonHom u] (h : IsPullback i (toUnit N) u η[Q]) (hf : Flat u.left)
    (hq : QuasiCompact u.left) (hs : Surjective u.left) :
    IsFpqcCoequalizer (G ◁ i ≫ μ[G]) (fst G N) u :=
  ⟨hf, hq, hs, GrpObj.isPullback_kernel_pair h⟩

end AlgebraicGeometry
