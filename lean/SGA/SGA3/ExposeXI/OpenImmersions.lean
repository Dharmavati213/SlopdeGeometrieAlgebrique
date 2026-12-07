/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import Mathlib.CategoryTheory.Limits.Constructions.Over.Connected
import Mathlib.RingTheory.AdicCompletion.LocalRing
import SGA.Foundations.Formal.CompletionNoetherian
import SGA.SGA1.ExposeXI.GroupSheaves
import SGA.SGA1.ExposeXI.PrincipalBundle
import SGA.SGA3.ExposeXI.FormallySmooth
import StacksFrontier.AlgebraicGeometry.Limits.LimitPreservingFunctorOfPoints
import StacksFrontier.AlgebraicGeometry.StalkAffineNhdsLimit.Basic
import StacksFrontier.RingTheory.AdicCompletion.Flat.LimitExactness

/-!
# SGA 3, Exposé XI, 3.1 and 3.3: functors that are open subschemes of the base

* `CommutesWithAdicLimits`: 3.3.
* `IsInfinitesimallySmooth`: 1.8. The condition of 1.1 for spectra of artinian local rings.
* `isOpenSubfunctor_iff`: 3.1, (i) ⇔ (ii). A functor `F` over `S` is an open subscheme of `S` iff it is a sheaf for the topology fpqc, commutes with
  inductive limits of rings, has at most one point over every `S`-scheme, and points over the closed point of a local scheme extend.
* `isOpenSubfunctor_iff_of_isLocallyNoetherian`: 3.1, (i) ⇔ (iii), for locally noetherian `S`.
-/

set_option backward.isDefEq.respectTransparency.types false

universe w u

open CategoryTheory Limits Opposite AlgebraicGeometry IsLocalRing
open SGA.SGA1.ExposeXI

namespace SGA.SGA3.ExposeXI

variable {S : Scheme.{u}}

section Definitions

/-- The inclusion of `Spec (A / I)` in `Spec (A / J)`, for `J ⊆ I`. -/
noncomputable abbrev nilTrans {A : Type u} [CommRing A] (t : Spec (.of A) ⟶ S) {I J : Ideal A} (h : J ≤ I) : nilOver t I ⟶ nilOver t J :=
  Over.homMk (Spec.map (CommRingCat.ofHom (Ideal.Quotient.factor h))) (by
    change Spec.map _ ≫ Spec.map _ ≫ t = Spec.map _ ≫ t
    rw [← Spec.map_comp_assoc, ← CommRingCat.ofHom_comp]
    rfl)

lemma nilTrans_nilIncl {A : Type u} [CommRing A] (t : Spec (.of A) ⟶ S) {I J : Ideal A} (h : J ≤ I) :
    nilTrans t h ≫ nilIncl t J = nilIncl t I := by
  ext1
  change Spec.map _ ≫ Spec.map _ = Spec.map _
  rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
  rfl

variable (F : (Over S)ᵒᵖ ⥤ Type w)

/-- XI 3.3: the functor `F` commutes with adic projective limits of artinian local rings: if `A` is a complete noetherian local ring with maximal
ideal `𝔪`, and `Spec A` is an `S`-scheme, the map from `F(Spec A)` to the projective limit of the sets `F(Spec (A / 𝔪 ^ (n + 1)))` is bijective. -/
def CommutesWithAdicLimits : Prop :=
  ∀ ⦃A : Type u⦄ [CommRing A] [IsLocalRing A] [IsNoetherianRing A] [IsAdicComplete (maximalIdeal A) A] (t : Spec (.of A) ⟶ S)
    (x : ∀ n : ℕ, F.obj (op (nilOver t (maximalIdeal A ^ (n + 1))))),
    (∀ n, F.map (nilTrans t (Ideal.pow_le_pow_right (n + 1).le_succ)).op (x (n + 1)) = x n) →
    ∃! y : F.obj (op (Over.mk t)), ∀ n, F.map (nilIncl t (maximalIdeal A ^ (n + 1))).op y = x n

/-- XI 1.8: the functor `F` is infinitesimally smooth: `F(Spec A) → F(Spec (A / J))` is surjective, for every artinian local ring `A` with `Spec A`
over `S`, and every ideal `J ≠ A` (it is nilpotent). -/
def IsInfinitesimallySmooth : Prop :=
  ∀ ⦃A : Type u⦄ [CommRing A] [IsLocalRing A] [IsArtinianRing A] (J : Ideal A), IsNilpotent J → ∀ t : Spec (.of A) ⟶ S,
    Function.Surjective (F.map (nilIncl t J).op)

variable {F} in
lemma IsFormallySmooth.isInfinitesimallySmooth (h : IsFormallySmooth F) : IsInfinitesimallySmooth F :=
  fun _ _ _ _ J hJ t ↦ h J hJ t

/-- The functor `F` is the functor of points of an open subscheme of `S`. -/
def IsOpenSubfunctor : Prop := ∃ U : S.Opens, Nonempty (F.RepresentableBy (Over.mk U.ι))

end Definitions

section Nonempty

variable {F : (Over S)ᵒᵖ ⥤ Type w}

lemma nonempty_of_hom {T T' : Over S} (f : T' ⟶ T) (h : Nonempty (F.obj (op T))) : Nonempty (F.obj (op T')) := h.map (F.map f.op)

variable (hF : Presieve.IsSheaf (fpqc S) F) (hm : ∀ T : Over S, Subsingleton (F.obj (op T)))

include hF hm

/-- A sheaf which has at most one point over every scheme has a point over `T`, if it has one locally over `T`. -/
lemma nonempty_of_sieve {T : Over S} {R : Sieve T} (hR : R ∈ fpqc S T) (h : ∀ ⦃T' : Over S⦄ (f : T' ⟶ T), R f → Nonempty (F.obj (op T'))) :
    Nonempty (F.obj (op T)) := by
  obtain ⟨x, -⟩ := hF R hR (fun T' f hf ↦ (h f hf).some) fun _ _ Z _ _ _ _ _ _ _ ↦ (hm Z).elim _ _
  exact ⟨x⟩

lemma nonempty_of_flat_cover {T T' : Over S} (f : T' ⟶ T) [Flat f.left] [Surjective f.left] [QuasiCompact f.left]
    (h : Nonempty (F.obj (op T'))) : Nonempty (F.obj (op T)) := by
  refine nonempty_of_sieve hF hm (R := Sieve.generate (Presieve.singleton f)) ?_ ?_
  · rw [GrothendieckTopology.mem_over_iff]
    refine GrothendieckTopology.superset_covering _ ?_ (Precoverage.generate_mem_toGrothendieck
      (Scheme.Hom.singleton_mem_fpqcPrecoverage f.left))
    rintro W w ⟨_, c, _, ⟨⟩, rfl⟩
    rw [Sieve.overEquiv_iff]
    exact ⟨T', Over.homMk c (by simp), f, Presieve.singleton.mk, rfl⟩
  · rintro Z _ ⟨_, c, _, ⟨⟩, rfl⟩
    exact nonempty_of_hom c h

lemma nonempty_of_openCover {T : Over S} (h : ∀ x : T.left, ∃ W : T.left.Opens, x ∈ W ∧ Nonempty (F.obj (op (Over.mk (W.ι ≫ T.hom))))) :
    Nonempty (F.obj (op T)) := by
  choose W hxW hW using h
  let R : Sieve T.left :=
    { arrows Z g := Nonempty (F.obj (op (Over.mk (g ≫ T.hom))))
      downward_closed {Z Z'} g hg k := nonempty_of_hom (Over.homMk k (by simp) : Over.mk ((k ≫ g) ≫ T.hom) ⟶ Over.mk (g ≫ T.hom)) hg }
  let 𝒰 : T.left.OpenCover := Scheme.openCoverOfIsOpenCover T.left W
    (TopologicalSpace.IsOpenCover.mk (top_unique fun z _ ↦ TopologicalSpace.Opens.mem_iSup.mpr ⟨z, hxW z⟩))
  refine nonempty_of_sieve hF hm (GrothendieckTopology.overEquiv_symm_mem_over _ _ _ (mem_fpqcTopology_of_openCover R 𝒰 (fun i ↦ 𝒰.X i)
    (fun i ↦ 𝟙 _) (fun i ↦ ⟨⟨inferInstance, inferInstance⟩, inferInstance⟩) fun i ↦ ?_)) fun T' f hf ↦ ?_
  · change Nonempty (F.obj (op (Over.mk ((𝟙 _ ≫ (W i).ι) ≫ T.hom))))
    rw [Category.id_comp]
    exact hW i
  · have hf' : Nonempty (F.obj (op (Over.mk (f.left ≫ T.hom)))) := hf
    let e : T' ⟶ Over.mk (f.left ≫ T.hom) := Over.homMk (𝟙 _) (by
      change 𝟙 _ ≫ f.left ≫ T.hom = T'.hom
      rw [Category.id_comp, Over.w])
    exact nonempty_of_hom e hf'

/-- If `F` has a point over a field `κ(x)`, where `x` is a point of an `S`-scheme over `s`, it has a point over `κ(s)`. -/
lemma nonempty_residueField {T : Over S} (x : T.left) (h : Nonempty (F.obj (op (Over.mk (T.left.fromSpecResidueField x ≫ T.hom))))) :
    Nonempty (F.obj (op (Over.mk (S.fromSpecResidueField (T.hom x))))) := by
  let f : Over.mk (T.left.fromSpecResidueField x ≫ T.hom) ⟶ Over.mk (S.fromSpecResidueField (T.hom x)) :=
    Over.homMk (Spec.map (T.hom.residueFieldMap x)) (T.hom.SpecMap_residueFieldMap_fromSpecResidueField x)
  have h1 : Flat f.left := by
    let := (T.hom.residueFieldMap x).hom.toAlgebra
    exact Flat.SpecMap_iff.mpr (RingHom.flat_algebraMap_iff.mpr (inferInstance : Module.Flat (S.residueField (T.hom x))
      (T.left.residueField x)))
  have h2 : Surjective f.left := ⟨fun y ↦ ⟨IsLocalRing.closedPoint (T.left.residueField x), Subsingleton.elim (α := PrimeSpectrum _) _ _⟩⟩
  have h3 : QuasiCompact f.left := inferInstanceAs (QuasiCompact (Spec.map _))
  exact nonempty_of_flat_cover hF hm f h

end Nonempty

section Main

variable {F : (Over S)ᵒᵖ ⥤ Type w}

attribute [local instance] IsCofiltered.isConnected in
/-- If `F` commutes with limits and has a point over `Spec 𝒪_{S, s}`, it has a point over a neighbourhood of `s`. -/
lemma exists_opens_nonempty (hl : Scheme.IsLimitPreserving S F) (s : S) (h : Nonempty (F.obj (op (Over.mk (S.fromSpecStalk s))))) :
    ∃ W : S.Opens, s ∈ W ∧ Nonempty (F.obj (op (Over.mk W.ι))) := by
  let D : AffineOpenNhds S s ⥤ Over S :=
    { obj W := Over.mk (Scheme.Opens.ι (X := S) W.obj.1)
      map f := Over.homMk ((affineOpenNhdsDiagram S s).map f) (by simp)
      map_id W := Over.OverMorphism.ext ((affineOpenNhdsDiagram S s).map_id W)
      map_comp f g := Over.OverMorphism.ext ((affineOpenNhdsDiagram S s).map_comp f g) }
  let c : Cone D :=
    { pt := Over.mk (S.fromSpecStalk s)
      π := { app W := Over.homMk ((specStalkCone S s).π.app W) (Scheme.Opens.fromSpecStalkOfMem_ι _ _ _)
             naturality W W' f := Over.OverMorphism.ext ((specStalkCone S s).π.naturality f) } }
  have hc : IsLimit c := by
    have : IsLimit ((Over.forget S).mapCone c) := isLimitSpecStalkCone S s
    exact isLimitOfReflects (Over.forget S) this
  obtain ⟨hcol⟩ := (hl _ D fun W ↦ W.property).preserves hc.op
  obtain ⟨x⟩ := h
  obtain ⟨W, y, -⟩ := Types.jointly_surjective_of_isColimit hcol x
  exact ⟨W.unop.obj.1, W.unop.obj.2, ⟨y⟩⟩

/-- XI 3.1, (i) ⇒ (ii) and (iii): the functor of points of an open subscheme has at most one point over every scheme. -/
lemma IsOpenSubfunctor.subsingleton (h : IsOpenSubfunctor F) (T : Over S) : Subsingleton (F.obj (op T)) := by
  obtain ⟨U, ⟨r⟩⟩ := h
  refine ⟨fun x y ↦ r.homEquiv.symm.injective (Over.OverMorphism.ext ?_)⟩
  rw [← cancel_mono U.ι]
  exact (Over.w (r.homEquiv.symm x)).trans (Over.w (r.homEquiv.symm y)).symm

/-- A functor with at most one point over every scheme is an open subscheme, if it has a point exactly over the schemes whose image lies in an
open subset. -/
lemma isOpenSubfunctor_of_iff (hm : ∀ T : Over S, Subsingleton (F.obj (op T))) (U : S.Opens)
    (h : ∀ T : Over S, Nonempty (F.obj (op T)) ↔ Set.range T.hom ⊆ U) : IsOpenSubfunctor F := by
  have e (T : Over S) (f : T ⟶ Over.mk U.ι) : Nonempty (F.obj (op T)) := by
    rw [h, ← Over.w f]
    rintro _ ⟨y, rfl⟩
    rw [Scheme.Hom.comp_apply]
    exact (f.left y).2
  refine ⟨U, ⟨{ homEquiv {T} := ⟨fun f ↦ (e T f).some, fun x ↦ Over.homMk (IsOpenImmersion.lift U.ι T.hom (by
      rw [Scheme.Opens.range_ι]
      exact (h T).mp ⟨x⟩)) (IsOpenImmersion.lift_fac _ _ _), fun f ↦ ?_, fun x ↦ (hm T).elim _ _⟩
                homEquiv_comp f g := (hm _).elim _ _ }⟩⟩
  refine Over.OverMorphism.ext ?_
  rw [← cancel_mono U.ι]
  exact (IsOpenImmersion.lift_fac _ _ _).trans (Over.w f).symm

variable (hF : Presieve.IsSheaf (fpqc S) F) (hl : Scheme.IsLimitPreserving S F) (hm : ∀ T : Over S, Subsingleton (F.obj (op T)))

include hF hl hm in
/-- The main step of XI 3.1: if a point of `F` over `κ(s)` gives a point over `Spec 𝒪_{S, s}`, for all `s`, then `F` is an open subscheme of `S`. -/
theorem isOpenSubfunctor_of_stalk (h : ∀ s : S, Nonempty (F.obj (op (Over.mk (S.fromSpecResidueField s)))) →
    Nonempty (F.obj (op (Over.mk (S.fromSpecStalk s))))) : IsOpenSubfunctor F := by
  let U : Set S := {s | Nonempty (F.obj (op (Over.mk (S.fromSpecResidueField s))))}
  have hU (s : S) (hs : s ∈ U) : ∃ W : S.Opens, s ∈ W ∧ Nonempty (F.obj (op (Over.mk W.ι))) := exists_opens_nonempty hl s (h s hs)
  have hT (T : Over S) (hT : Nonempty (F.obj (op T))) : Set.range T.hom ⊆ U := by
    rintro _ ⟨x, rfl⟩
    exact nonempty_residueField hF hm x (nonempty_of_hom (Over.homMk (T.left.fromSpecResidueField x)) hT)
  have hopen : IsOpen U := by
    refine isOpen_iff_forall_mem_open.mpr fun s hs ↦ ?_
    obtain ⟨W, hsW, hW⟩ := hU s hs
    refine ⟨W, ?_, W.isOpen, hsW⟩
    have := hT _ hW
    rwa [show Set.range (Over.mk W.ι).hom = W from W.range_ι] at this
  refine isOpenSubfunctor_of_iff hm ⟨U, hopen⟩ fun T ↦ ⟨hT T, fun hr ↦ ?_⟩
  refine nonempty_of_openCover hF hm fun x ↦ ?_
  obtain ⟨W, hsW, hW⟩ := hU (T.hom x) (hr ⟨x, rfl⟩)
  exact ⟨T.hom ⁻¹ᵁ W, hsW, nonempty_of_hom (Over.homMk (T.hom ∣_ W) (morphismRestrict_ι T.hom W) :
    Over.mk ((T.hom ⁻¹ᵁ W).ι ≫ T.hom) ⟶ Over.mk W.ι) hW⟩

/-- The closed point of a local ring, in terms of the residue field. -/
lemma nonempty_nilOver_of_residue {A : CommRingCat.{u}} [IsLocalRing A] (t : Spec A ⟶ S)
    (h : Nonempty (F.obj (op (Over.mk (Spec.map (CommRingCat.ofHom (residue A)) ≫ t))))) :
    Nonempty (F.obj (op (nilOver (A := A) t (maximalIdeal A)))) := h

lemma nonempty_nilOver_stalk {s : S} (h : Nonempty (F.obj (op (Over.mk (S.fromSpecResidueField s))))) :
    Nonempty (F.obj (op (nilOver (A := S.presheaf.stalk s) (S.fromSpecStalk s) (maximalIdeal (S.presheaf.stalk s))))) := by
  rw [Scheme.fromSpecResidueField] at h
  exact nonempty_nilOver_of_residue (A := S.presheaf.stalk s) (S.fromSpecStalk s) h

include hF hl hm in
/-- XI 3.1, (ii) ⇒ (i): a functor `F` over `S` is the functor of points of an open subscheme of `S`, if it is a sheaf for the topology fpqc, commutes
with inductive limits of rings, has at most one point over every `S`-scheme (SGA: `F ⟶ S` is a monomorphism), and every point over the closed point
of a local scheme over `S` extends to the local scheme. (For the converse, see `isOpenSubfunctor_iff`.) -/
theorem isOpenSubfunctor_of_local (hloc : ∀ ⦃A : Type u⦄ [CommRing A] [IsLocalRing A] (t : Spec (.of A) ⟶ S),
    Function.Surjective (F.map (nilIncl t (maximalIdeal A)).op)) : IsOpenSubfunctor F := by
  have key (A : CommRingCat.{u}) [IsLocalRing A] (t : Spec A ⟶ S) (h : Nonempty (F.obj (op (nilOver (A := A) t (maximalIdeal A))))) :
      Nonempty (F.obj (op (Over.mk t))) := by
    obtain ⟨x₀⟩ := h
    obtain ⟨x, -⟩ := hloc (A := A) t x₀
    exact ⟨x⟩
  exact isOpenSubfunctor_of_stalk hF hl hm fun s hs ↦ key (S.presheaf.stalk s) (S.fromSpecStalk s) (nonempty_nilOver_stalk hs)

/-- A ring map from a ring `A` to `B` which kills the ideal `J` gives a point of `F` over `Spec B`, if `F` has a point over `Spec (A / J)`. -/
lemma nonempty_of_map_eq_zero {A : Type u} [CommRing A] (t : Spec (.of A) ⟶ S) (J : Ideal A) (h : Nonempty (F.obj (op (nilOver t J))))
    {B : Type u} [CommRing B] (φ : A →+* B) (hφ : ∀ x ∈ J, φ x = 0) :
    Nonempty (F.obj (op (Over.mk (Spec.map (CommRingCat.ofHom φ) ≫ t)))) := by
  let e : Over.mk (Spec.map (CommRingCat.ofHom φ) ≫ t) ⟶ nilOver t J :=
    Over.homMk (Spec.map (CommRingCat.ofHom (Ideal.Quotient.lift J φ hφ))) (by
      change Spec.map _ ≫ Spec.map _ ≫ t = Spec.map _ ≫ t
      rw [← Spec.map_comp_assoc]
      rfl)
  exact nonempty_of_hom e h

/-- A ring map `A → C` that sends `I` into `J` gives a point of `F` over `Spec (C / J)`, if `F` has a point over `Spec (A / I)`. -/
lemma nonempty_nilOver_of_le_comap {A C : Type u} [CommRing A] [CommRing C] (t : Spec (.of A) ⟶ S) (φ : A →+* C) (I : Ideal A) (J : Ideal C)
    (hIJ : I ≤ J.comap φ) (h : Nonempty (F.obj (op (nilOver t I)))) :
    Nonempty (F.obj (op (nilOver (Spec.map (CommRingCat.ofHom φ) ≫ t) J))) := by
  let e : nilOver (Spec.map (CommRingCat.ofHom φ) ≫ t) J ⟶ nilOver t I :=
    Over.homMk (Spec.map (CommRingCat.ofHom (Ideal.quotientMap J φ hIJ))) (by
      change Spec.map _ ≫ Spec.map _ ≫ t = Spec.map _ ≫ Spec.map _ ≫ t
      rw [← Spec.map_comp_assoc, ← Spec.map_comp_assoc, ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp, Ideal.quotientMap_comp_mk])
  exact nonempty_of_hom e h

/-- Points over the closed point of a noetherian local ring extend to its infinitesimal neighbourhoods, if `F` is infinitesimally smooth. (For
the neighbourhood defined by an ideal `I` that contains a power of the maximal ideal.) -/
lemma nonempty_nilOver_of_pow_le (hinf : IsInfinitesimallySmooth F) {B : Type u} [CommRing B] [IsLocalRing B] [IsNoetherianRing B]
    (t : Spec (.of B) ⟶ S) (h : Nonempty (F.obj (op (nilOver t (maximalIdeal B))))) {C : Type u} [CommRing C] (φ : B →+* C)
    (hφ : Function.Surjective φ) [Nontrivial C] {n : ℕ} (hn : maximalIdeal B ^ n ≤ RingHom.ker φ) :
    Nonempty (F.obj (op (Over.mk (Spec.map (CommRingCat.ofHom φ) ≫ t)))) := by
  have hlC : IsLocalRing C := IsLocalRing.of_surjective' φ hφ
  have hJn : (maximalIdeal B).map φ ^ n = ⊥ := by
    rw [← Ideal.map_pow, Ideal.map_eq_bot_iff_le_ker]
    exact hn
  have hJmax : (maximalIdeal B).map φ = maximalIdeal C := by
    refine eq_maximalIdeal ?_
    refine (Ideal.map_eq_top_or_isMaximal_of_surjective φ hφ (maximalIdeal.isMaximal B)).resolve_left fun h ↦ ?_
    rw [h, Ideal.top_pow] at hJn
    exact top_ne_bot hJn
  have hnC : IsNoetherianRing C := isNoetherianRing_of_surjective _ _ φ hφ
  have hart : IsArtinianRing C := (isArtinianRing_iff_isNilpotent_maximalIdeal C).mpr ⟨n, hJmax ▸ hJn⟩
  obtain ⟨y⟩ := nonempty_nilOver_of_le_comap t φ (maximalIdeal B) ((maximalIdeal B).map φ) Ideal.le_comap_map h
  obtain ⟨z, -⟩ := hinf ((maximalIdeal B).map φ) ⟨n, hJn⟩ (Spec.map (CommRingCat.ofHom φ) ≫ t) y
  exact ⟨z⟩

include hF hm in
/-- Points over the closed point of a noetherian local ring extend to the local ring, under the conditions of XI 3.1 (iii). -/
lemma nonempty_of_closedPoint (hadic : CommutesWithAdicLimits F) (hinf : IsInfinitesimallySmooth F) {A : Type u} [CommRing A] [IsLocalRing A]
    [IsNoetherianRing A] (t : Spec (.of A) ⟶ S) (h : Nonempty (F.obj (op (nilOver t (maximalIdeal A))))) :
    Nonempty (F.obj (op (Over.mk t))) := by
  let m := maximalIdeal A
  let B := AdicCompletion m A
  let φ : A →+* B := algebraMap A B
  let tB : Spec (.of B) ⟶ S := Spec.map (CommRingCat.ofHom φ) ≫ t
  have hloc : IsLocalHom φ := inferInstanceAs (IsLocalHom (algebraMap A (AdicCompletion m A)))
  have hmem : m ≤ (maximalIdeal B).comap φ := Ideal.map_le_iff_le_comap.mp (((local_hom_TFAE φ).out 1 3).mp hloc)
  have h0 : Nonempty (F.obj (op (nilOver tB (maximalIdeal B)))) := nonempty_nilOver_of_le_comap t φ m (maximalIdeal B) hmem h
  have hn (n : ℕ) : Nonempty (F.obj (op (nilOver tB (maximalIdeal B ^ (n + 1))))) := by
    have : Nontrivial (B ⧸ maximalIdeal B ^ (n + 1)) := Ideal.Quotient.nontrivial_iff.mpr fun h ↦
      (maximalIdeal.isMaximal B).ne_top (top_le_iff.mp (h ▸ Ideal.pow_le_self n.succ_ne_zero))
    exact nonempty_nilOver_of_pow_le hinf tB h0 (Ideal.Quotient.mk (maximalIdeal B ^ (n + 1))) Ideal.Quotient.mk_surjective
      (n := n + 1) Ideal.mk_ker.ge
  obtain ⟨y, -⟩ := hadic tB (fun n ↦ (hn n).some) fun n ↦ (hm _).elim _ _
  have hff : Module.FaithfullyFlat A B := AdicCompletion.faithfullyFlat_of_le_ringJacobson m (by
    rw [ringJacobson_eq_maximalIdeal])
  obtain ⟨_, _⟩ := (flat_and_surjective_SpecMap_iff (CommRingCat.ofHom φ)).2 ((RingHom.faithfullyFlat_algebraMap_iff (R := A) (S := B)).mpr hff)
  let f : Over.mk tB ⟶ Over.mk t := Over.homMk (Spec.map (CommRingCat.ofHom φ)) rfl
  have : Flat f.left := inferInstanceAs (Flat (Spec.map (CommRingCat.ofHom φ)))
  have : Surjective f.left := inferInstanceAs (Surjective (Spec.map (CommRingCat.ofHom φ)))
  have : QuasiCompact f.left := inferInstanceAs (QuasiCompact (Spec.map (CommRingCat.ofHom φ)))
  exact nonempty_of_flat_cover hF hm f ⟨y⟩

include hF hl hm in
/-- XI 3.1, (iii) ⇒ (i): let `S` be locally noetherian. A functor `F` over `S` is the functor of points of an open subscheme of `S`, if it is a sheaf
for the topology fpqc, commutes with inductive limits of rings and with adic projective limits of artinian local rings, has at most one point over
every `S`-scheme, and is infinitesimally smooth. (SGA: infinitesimally étale. The rest of this condition follows, since there is at most one point.) -/
theorem isOpenSubfunctor_of_isInfinitesimallySmooth [IsLocallyNoetherian S] (hadic : CommutesWithAdicLimits F)
    (hinf : IsInfinitesimallySmooth F) : IsOpenSubfunctor F := by
  have key (A : CommRingCat.{u}) [IsLocalRing A] [IsNoetherianRing A] (t : Spec A ⟶ S)
      (h : Nonempty (F.obj (op (nilOver (A := A) t (maximalIdeal A))))) : Nonempty (F.obj (op (Over.mk t))) :=
    nonempty_of_closedPoint hF hm hadic hinf (A := A) t h
  exact isOpenSubfunctor_of_stalk hF hl hm fun s hs ↦ key (S.presheaf.stalk s) (S.fromSpecStalk s) (nonempty_nilOver_stalk hs)

end Main

section Converse

variable {F : (Over S)ᵒᵖ ⥤ Type u}

/-- XI 3.1, (i) ⇒ (ii): points of an open subscheme over the closed point of a local scheme extend. -/
lemma IsOpenSubfunctor.surjective_local {F : (Over S)ᵒᵖ ⥤ Type w} (h : IsOpenSubfunctor F) ⦃A : Type u⦄ [CommRing A] [IsLocalRing A]
    (t : Spec (.of A) ⟶ S) : Function.Surjective (F.map (nilIncl t (maximalIdeal A)).op) := fun x₀ ↦ by
  have hm := h.subsingleton
  obtain ⟨U, ⟨r⟩⟩ := h
  let f : nilOver t (maximalIdeal A) ⟶ Over.mk U.ι := r.homEquiv.symm x₀
  let k : Spec (.of (A ⧸ maximalIdeal A)) ⟶ Spec (.of A) := Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (maximalIdeal A)))
  have hclosed : t (closedPoint A) ∈ U := by
    obtain ⟨y⟩ : Nonempty (PrimeSpectrum (A ⧸ maximalIdeal A)) := inferInstance
    have h1 : k y = closedPoint A := by
      refine PrimeSpectrum.ext ?_
      have hle : maximalIdeal A ≤ (k y).asIdeal := by
        have : RingHom.ker (Ideal.Quotient.mk (maximalIdeal A)) ≤ y.asIdeal.comap (Ideal.Quotient.mk (maximalIdeal A)) :=
          Ideal.comap_mono bot_le
        rwa [Ideal.mk_ker] at this
      exact ((maximalIdeal.isMaximal A).eq_of_le (k y).2.ne_top hle).symm
    have h2 : f.left y ∈ (⊤ : Set U) := trivial
    have h3 : t (k y) = U.ι (f.left y) := by
      rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply]
      exact congrArg (fun q : Spec (.of (A ⧸ maximalIdeal A)) ⟶ S ↦ q y) (Over.w f).symm
    rw [← h1, h3]
    exact (f.left y).2
  have hr : Set.range t ⊆ Set.range U.ι := by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨y, rfl⟩
    exact (specializes_closedPoint (R := A) y |>.map t.continuous).mem_open U.isOpen hclosed
  exact ⟨r.homEquiv (Over.homMk (IsOpenImmersion.lift U.ι t hr) (IsOpenImmersion.lift_fac _ _ _) : Over.mk t ⟶ Over.mk U.ι), (hm _).elim _ _⟩

/-- XI 3.1, (i) ⇒ (iii): an open subscheme commutes with adic limits. -/
lemma IsOpenSubfunctor.commutesWithAdicLimits {F : (Over S)ᵒᵖ ⥤ Type w} (h : IsOpenSubfunctor F) : CommutesWithAdicLimits F := by
  intro A _ _ _ _ t x _
  have hm := h.subsingleton
  let e : nilOver t (maximalIdeal A) ⟶ nilOver t (maximalIdeal A ^ (0 + 1)) := nilTrans t (Ideal.pow_le_self (Nat.succ_ne_zero 0))
  obtain ⟨y, -⟩ := h.surjective_local t (F.map e.op (x 0))
  exact ⟨y, fun n ↦ (hm _).elim _ _, fun z _ ↦ (hm _).elim _ _⟩

/-- XI 3.1, (i) ⇒ (iii): an open subscheme is infinitesimally étale. -/
lemma IsOpenSubfunctor.isInfinitesimallySmooth {F : (Over S)ᵒᵖ ⥤ Type w} (h : IsOpenSubfunctor F) : IsInfinitesimallySmooth F := by
  intro A _ _ _ J hJ t x₀
  have hm := h.subsingleton
  have hle : J ≤ maximalIdeal A := by
    refine le_maximalIdeal fun hJt ↦ ?_
    obtain ⟨n, hn⟩ := hJ
    rw [hJt, Ideal.top_pow] at hn
    exact top_ne_bot hn
  obtain ⟨y, -⟩ := h.surjective_local t (F.map (nilTrans t hle).op x₀)
  exact ⟨y, (hm _).elim _ _⟩

lemma IsOpenSubfunctor.isSheaf (h : IsOpenSubfunctor F) : Presieve.IsSheaf (fpqc S) F := by
  obtain ⟨U, ⟨r⟩⟩ := h
  exact Presieve.isSheaf_iso _ r.toIso (GrothendieckTopology.Subcanonical.isSheaf_of_isRepresentable _)

lemma IsOpenSubfunctor.isLimitPreserving (h : IsOpenSubfunctor F) : Scheme.IsLimitPreserving S F := by
  obtain ⟨U, ⟨r⟩⟩ := h
  intro I _ _ D hD
  have : LocallyOfFinitePresentation (Over.mk U.ι).hom := inferInstanceAs (LocallyOfFinitePresentation U.ι)
  have := Scheme.isLimitPreserving_yoneda_of_locallyOfFinitePresentation (Over.mk U.ι) I D hD
  exact preservesColimit_of_natIso D.op r.toIso

/-- XI 3.1, (i) ⇔ (ii): a functor `F` over `S` is the functor of points of an open subscheme of `S` iff it is a sheaf for the topology fpqc, commutes
with inductive limits of rings, has at most one point over every `S`-scheme (SGA: `F ⟶ S` is a monomorphism), and every point over the closed point
of a local scheme over `S` extends to the local scheme. -/
theorem isOpenSubfunctor_iff : IsOpenSubfunctor F ↔ Presieve.IsSheaf (fpqc S) F ∧ Scheme.IsLimitPreserving S F ∧
    (∀ T : Over S, Subsingleton (F.obj (op T))) ∧ ∀ ⦃A : Type u⦄ [CommRing A] [IsLocalRing A] (t : Spec (.of A) ⟶ S),
      Function.Surjective (F.map (nilIncl t (maximalIdeal A)).op) :=
  ⟨fun h ↦ ⟨h.isSheaf, h.isLimitPreserving, h.subsingleton, h.surjective_local⟩,
    fun ⟨hF, hl, hm, hloc⟩ ↦ isOpenSubfunctor_of_local hF hl hm hloc⟩

/-- XI 3.1, (i) ⇔ (iii): let `S` be locally noetherian. A functor `F` over `S` is the functor of points of an open subscheme of `S` iff it is a sheaf
for the topology fpqc, commutes with inductive limits of rings and with adic projective limits of artinian local rings, has at most one point over
every `S`-scheme, and is infinitesimally smooth. (SGA: infinitesimally étale. The rest of this condition follows, since there is at most one point.) -/
theorem isOpenSubfunctor_iff_of_isLocallyNoetherian [IsLocallyNoetherian S] : IsOpenSubfunctor F ↔ Presieve.IsSheaf (fpqc S) F ∧
    Scheme.IsLimitPreserving S F ∧ (∀ T : Over S, Subsingleton (F.obj (op T))) ∧ CommutesWithAdicLimits F ∧ IsInfinitesimallySmooth F :=
  ⟨fun h ↦ ⟨h.isSheaf, h.isLimitPreserving, h.subsingleton, h.commutesWithAdicLimits, h.isInfinitesimallySmooth⟩,
    fun ⟨hF, hl, hm, hadic, hinf⟩ ↦ isOpenSubfunctor_of_isInfinitesimallySmooth hF hl hm hadic hinf⟩

end Converse

end SGA.SGA3.ExposeXI
