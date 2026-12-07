/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.Projective.QuasiProjective
import SGA.SGA1.ExposeXI.AssociatedBundleBaseChange
import SGA.SGA1.ExposeXI.FiniteCoverNotExact
import SGA.SGA1.ExposeXI.RepresentabilityGeneral

/-!
# SGA 1, Exposé XI.4.6: principal homogeneous bundles under quasi-projective groups

In XI.4.6 a bundle must become trivial over schemes that are finite and locally free over open sets which cover `S`
(`IsFinitelyTrivial`). Then SGA allows quasi-projective groups.

* `exists_representableBy_of_isFinitelyTrivial`: a finitely trivial torsor under a quasi-projective group is a scheme.
* `exists_associatedBundle_of_isQuasiProjective`: the associated bundle `E^(P)` exists if `P` is finitely trivial and `E` is
  quasi-projective.
* `IsFinitelyTrivialSeq`: exact sequences `1 → G' → G → G'' → 1` where `G` is a finitely trivial bundle over `G''`.
* `IsFinitelyTrivialSeq.cohomology_exact`: the exact sequence of XI.4.5 for finitely trivial bundles, up to
  `H¹(S, G')`. The sequence need not be exact at `H¹(S, G)` (`not_exact_finitelyTrivial`).
* `exists_isFinitelyTrivial_of_isFinite`: it is exact at `H¹(S, G)` if `G ⟶ G''` is finite and locally free.
-/

universe u

open CategoryTheory Limits Opposite MonoidalCategory CartesianMonoidalCategory MonObj
  AlgebraicGeometry

namespace SGA.SGA1.ExposeXI

variable {S : Scheme.{u}}

section Descent

variable {F : (Over S)ᵒᵖ ⥤ Type u} (hF : Presieve.IsSheaf (fpqc S) F)
include hF

/-- XI.4.6: let `g : S' ⟶ V` be finite, locally free and surjective. If an fpqc sheaf `F` is represented over `S'` by a
quasi-projective scheme, then it is represented over `V` by a quasi-projective scheme (VIII.7.7). -/
theorem exists_descend_of_isQuasiProjective {V S' X' : Over S} (g : S' ⟶ V) [Surjective g.left]
    [Flat g.left] [IsFinite g.left] [LocallyOfFinitePresentation g.left] {a : X' ⟶ S'} [IsQuasiProjectiveMorphism a.left]
    {u' : F.obj (op X')} (h : RepresentsOver F a u') :
    ∃ (X : Over S) (f : X ⟶ V) (u : F.obj (op X)) (k : X' ⟶ X), IsQuasiProjectiveMorphism f.left ∧
      RepresentsOver F f u ∧ IsPullback k.left a.left f.left g.left ∧ F.map k.op u = u' := by
  obtain ⟨X, f, u, k, hrep, hpb, hu⟩ := exists_descend_of_isEffective hF g (a := a) (fun D e hD ↦ by
    refine D.isEffective_of_isQuasiProjective ?_
    rw [hD]
    exact IsQuasiProjectiveMorphism.of_isPullback (f := a.left) (g := 𝟙 _) (fst := eqToHom e)
      (IsPullback.of_horiz_isIso ⟨(Category.comp_id _).symm⟩)) h
  refine ⟨X, f, u, k, ?_, hrep, hpb, hu⟩
  have : IsFinite k.left := MorphismProperty.of_isPullback hpb.flip ‹IsFinite g.left›
  have : Flat k.left := MorphismProperty.of_isPullback hpb.flip ‹Flat g.left›
  have : LocallyOfFinitePresentation k.left := MorphismProperty.of_isPullback hpb.flip ‹_›
  have : Surjective k.left := MorphismProperty.of_isPullback hpb.flip ‹Surjective g.left›
  have hg : (@Surjective ⊓ @Flat ⊓ @QuasiCompact : MorphismProperty Scheme.{u}) g.left := ⟨⟨‹_›, ‹_›⟩, inferInstance⟩
  have : LocallyOfFiniteType f.left :=
    MorphismProperty.DescendsAlong.of_isPullback (P := @LocallyOfFiniteType) hpb.flip hg inferInstance
  have : QuasiCompact f.left :=
    MorphismProperty.DescendsAlong.of_isPullback (P := @QuasiCompact) hpb.flip hg inferInstance
  have : QuasiSeparated f.left :=
    MorphismProperty.DescendsAlong.of_isPullback (P := @QuasiSeparated) hpb.flip hg inferInstance
  have : IsQuasiProjectiveMorphism (k.left ≫ f.left) := by
    rw [hpb.w]
    exact IsQuasiProjectiveMorphism.comp_isFinite a.left g.left
  exact IsQuasiProjectiveMorphism.of_isFinite_comp k.left f.left

end Descent

section Torsors

variable {G : Over S} [GrpObj G]

/-- A scheme over an open subset, with its map to the open subset. -/
noncomputable abbrev overOpen {U : S.Opens} {T : Scheme.{u}} (π : T ⟶ U.toScheme) : Over.mk (π ≫ U.ι) ⟶ Over.mk U.ι :=
  Over.homMk π rfl

/-- XI.4.6, local form: over the open sets `Sᵢ` of XI.4.6, a finitely trivial torsor under a group quasi-projective over `S`
is represented by a scheme quasi-projective over `Sᵢ`. -/
theorem exists_representsOver_of_isFinitelyTrivial [IsQuasiProjectiveMorphism G.hom]
    (P : Torsor (fpqc S) (yonedaGrpObj G)) (hP : IsFinitelyTrivial P.obj) (s : S) :
    ∃ (U : S.Opens) (X : Over S) (f : X ⟶ Over.mk U.ι) (u : P.obj.obj (op X)), s ∈ U ∧ IsQuasiProjectiveMorphism f.left ∧
      RepresentsOver P.obj f u := by
  obtain ⟨U, T, π, hs, h₁, h₂, h₃, h₄, ⟨p⟩⟩ := hP s
  have : IsFinite (overOpen π).left := h₁
  have : Flat (overOpen π).left := h₂
  have : LocallyOfFinitePresentation (overOpen π).left := h₃
  have : Surjective (overOpen π).left := h₄
  have : IsQuasiProjectiveMorphism (snd G (Over.mk (π ≫ U.ι))).left :=
    IsQuasiProjectiveMorphism.of_isPullback (f := G.hom) (IsPullback.of_hasPullback G.hom (π ≫ U.ι))
  obtain ⟨X, f, u, -, hf, hrep, -, -⟩ :=
    exists_descend_of_isQuasiProjective P.isSheaf (overOpen π) (representsOver_smul P p)
  exact ⟨U, X, f, u, hs, hf, hrep⟩

/-- XI.4.6: a finitely trivial torsor under a group quasi-projective over `S` is represented by an `S`-scheme. (Over the open
sets of XI.4.6 this scheme is quasi-projective, `exists_representsOver_of_isFinitelyTrivial`.) -/
theorem exists_representableBy_of_isFinitelyTrivial [IsQuasiProjectiveMorphism G.hom]
    (P : Torsor (fpqc S) (yonedaGrpObj G)) (hP : IsFinitelyTrivial P.obj) :
    ∃ X : Over S, Nonempty (P.obj.RepresentableBy X) :=
  exists_representableBy_of_isRepresentedOn P.isSheaf fun s ↦ by
    obtain ⟨U, X, f, u, hs, -, h⟩ := exists_representsOver_of_isFinitelyTrivial P hP s
    exact ⟨U, hs, X, f, u, h⟩

/-- XI.4.6: the class of a finitely trivial torsor under a quasi-projective group is the class of a principal homogeneous
bundle. -/
theorem exists_isPrincipalBundle_of_isFinitelyTrivial [IsQuasiProjectiveMorphism G.hom]
    (P : Torsor (fpqc S) (yonedaGrpObj G)) (hP : IsFinitelyTrivial P.obj) :
    ∃ (X : Over S) (_ : ModObj G X) (h : IsPrincipalBundle G X), IsFinitelyTrivial (yoneda.obj X) ∧
      h.class = P.class := by
  obtain ⟨X, ⟨e⟩⟩ := exists_representableBy_of_isFinitelyTrivial P hP
  let _ := modObjOfRepresentableBy e
  exact ⟨X, _, isPrincipalBundle_of_isTorsorObj (isTorsorObj_of_representableBy e), hP.of_hom e.toIso.inv,
    class_isTorsorObj_of_representableBy e⟩

/-- XI.4 and XI.4.6: let `P` be a finitely trivial bundle under `G`, and `E` an `S`-scheme that is quasi-projective over `S`,
with an action of `G`. Then the associated bundle `E^(P)` exists: the sheaf of equivariant maps `P_T ⟶ E_T` is represented by
an `S`-scheme. -/
theorem exists_associatedBundle_of_isQuasiProjective {P : Over S} [ModObj G P] (hP : IsIso (ModObj.leftSMul G P))
    (hP' : IsFinitelyTrivial (yoneda.obj P)) (E : Over S) [ModObj G E] [IsQuasiProjectiveMorphism E.hom] :
    ∃ X : Over S, Nonempty ((contractedPresheaf G P E).RepresentableBy X) := by
  refine exists_representableBy_of_isRepresentedOn (isSheaf_contractedPresheaf G P E) fun s ↦ ?_
  obtain ⟨U, T, π, hs, h₁, h₂, h₃, h₄, ⟨p⟩⟩ := hP' s
  let p' : Over.mk (π ≫ U.ι) ⟶ P := p
  have : IsFinite (overOpen π).left := h₁
  have : Flat (overOpen π).left := h₂
  have : LocallyOfFinitePresentation (overOpen π).left := h₃
  have : Surjective (overOpen π).left := h₄
  have : IsQuasiProjectiveMorphism (snd E P).left :=
    IsQuasiProjectiveMorphism.of_isPullback (f := E.hom) (IsPullback.of_hasPullback E.hom P.hom)
  have : IsQuasiProjectiveMorphism (pullbackOverSnd (f := snd E P) p').left :=
    IsQuasiProjectiveMorphism.of_isPullback (f := (snd E P).left) (IsPullback.of_hasPullback (snd E P).left p'.left)
  obtain ⟨X, f, u, -, -, hrep, -, -⟩ := exists_descend_of_isQuasiProjective (isSheaf_contractedPresheaf G P E) (overOpen π)
    ((representsOver_contracted (E := E) hP).pullback p')
  exact ⟨U, hs, X, f, u, hrep⟩

end Torsors

section Sequence

variable {G' G G'' : Over S} [GrpObj G'] [GrpObj G] [GrpObj G''] (u : G' ⟶ G) (v : G ⟶ G'') [IsMonHom u] [IsMonHom v]

/-- XI.4.6: the sequence `1 → G' →u G →v G'' → 1` is exact in the sense of finitely trivial bundles: `u` is a kernel of `v`,
and `G ⟶ G''` has sections over schemes that are finite, locally free and surjective over open sets which cover `G''`. -/
structure IsFinitelyTrivialSeq : Prop where
  injective (T : Over S) : Function.Injective fun x : T ⟶ G' ↦ x ≫ u
  exact (T : Over S) (g : T ⟶ G) : g ≫ v = 1 ↔ ∃ g' : T ⟶ G', g' ≫ u = g
  exists_section (y : G''.left) : ∃ (W : G''.left.Opens) (T : Scheme.{u}) (π : T ⟶ W.toScheme) (σ : T ⟶ G.left),
    y ∈ W ∧ IsFinite π ∧ Flat π ∧ LocallyOfFinitePresentation π ∧ Surjective π ∧ σ ≫ v.left = π ≫ W.ι

variable {u v}

omit [GrpObj G'] [GrpObj G] [IsMonHom u] [IsMonHom v] in
/-- A point of `G''` with values in `T` lifts to `G` over schemes that are finite, locally free and surjective over open sets
which cover `T`. -/
lemma IsFinitelyTrivialSeq.exists_lift (h : IsFinitelyTrivialSeq u v) {T : Over S} (c : T ⟶ G'') (t : T.left) :
    ∃ (W : T.left.Opens) (T' : Scheme.{u}) (π : T' ⟶ W.toScheme) (g : Over.mk ((π ≫ W.ι) ≫ T.hom) ⟶ G),
      t ∈ W ∧ IsFinite π ∧ Flat π ∧ LocallyOfFinitePresentation π ∧ Surjective π ∧
        g ≫ v = (Over.homMk (π ≫ W.ι) : Over.mk ((π ≫ W.ι) ≫ T.hom) ⟶ T) ≫ c := by
  obtain ⟨W, T₀, π, σ, hW, h₁, h₂, h₃, h₄, hσ⟩ := h.exists_section (c.left t)
  let W' : T.left.Opens := c.left ⁻¹ᵁ W
  let k : W'.toScheme ⟶ W.toScheme := c.left ∣_ W
  have hk : k ≫ W.ι = W'.ι ≫ c.left := morphismRestrict_ι _ _
  have hw : (pullback.fst π k ≫ σ) ≫ v.left = (pullback.snd π k ≫ W'.ι) ≫ c.left := by
    rw [Category.assoc, hσ, ← Category.assoc, pullback.condition, Category.assoc, hk, Category.assoc]
  refine ⟨W', pullback π k, pullback.snd π k, Over.homMk (pullback.fst π k ≫ σ) ?_, hW, inferInstance, inferInstance,
    inferInstance, inferInstance, ?_⟩
  · change (pullback.fst π k ≫ σ) ≫ G.hom = (pullback.snd π k ≫ W'.ι) ≫ T.hom
    rw [← Over.w v, ← Category.assoc, hw, Category.assoc, Over.w c]
  · ext
    exact hw

namespace IsFinitelyTrivialSeq

variable (h : IsFinitelyTrivialSeq u v)
include h

/-- An exact sequence in the sense of finitely trivial bundles is an exact sequence of fpqc sheaves. -/
theorem isShortExact : PresheafOfGroups.IsShortExact (fpqc S) (yonedaGrpObjMap u) (yonedaGrpObjMap v) where
  injective T := h.injective T.unop
  exact T g := h.exact T.unop g
  locallySurjective T c := by
    let R : Sieve T :=
      { arrows V f := ∃ g : V ⟶ G, g ≫ v = f ≫ c
        downward_closed := by
          rintro V W f ⟨g, hg⟩ a
          exact ⟨a ≫ g, (Category.assoc a g v).trans
            ((congrArg (a ≫ ·) hg).trans (Category.assoc a f (show T ⟶ G'' from c)).symm)⟩ }
    refine ⟨R, ?_, fun V f hf ↦ hf⟩
    rw [GrothendieckTopology.mem_over_iff]
    choose W T' π g hW h₁ h₂ h₃ h₄ hg using h.exists_lift c
    let 𝒰 : T.left.OpenCover := T.left.openCoverOfIsOpenCover W (by
      refine top_le_iff.mp fun t _ ↦ ?_
      exact TopologicalSpace.Opens.mem_iSup.mpr ⟨t, hW t⟩)
    refine mem_fpqcTopology_of_openCover _ 𝒰 (fun t ↦ T' t) (fun t ↦ π t)
      (fun t ↦ ⟨⟨h₄ t, h₂ t⟩, by
        have : IsFinite (π t) := h₁ t
        exact (inferInstance : QuasiCompact (π t))⟩) fun t ↦ ?_
    rw [Sieve.overEquiv_iff]
    exact ⟨g t, hg t⟩

/-- XI.4.6: the coboundary of a section of `G''` is the class of a finitely trivial bundle. -/
theorem isFinitelyTrivial_fiberTorsor (c : 𝟙_ (Over S) ⟶ G'') :
    IsFinitelyTrivial (h.isShortExact.fiberTorsor (isSheaf_yonedaGrpObj G) (isSheaf_yonedaGrpObj G'') Over.mkIdTerminal
      c).obj := by
  intro s
  obtain ⟨W, T', π, g, hW, h₁, h₂, h₃, h₄, hg⟩ := h.exists_lift c s
  refine ⟨W, T', π, hW, h₁, h₂, h₃, h₄, ⟨⟨Over.homMk g.left ?_, ?_⟩⟩⟩
  · exact (Over.w g).trans (Category.comp_id _)
  · change (Over.homMk g.left _ : Over.mk (π ≫ W.ι) ⟶ G) ≫ v = Over.mkIdTerminal.from _ ≫ c
    ext
    have e := congrArg CommaMorphism.left hg
    change g.left ≫ v.left = (Over.mkIdTerminal.from (Over.mk (π ≫ W.ι))).left ≫ c.left
    have e' : (Over.mkIdTerminal.from (Over.mk (π ≫ W.ι))).left = π ≫ W.ι :=
      (Category.comp_id _).symm.trans (Over.w (Over.mkIdTerminal.from (Over.mk (π ≫ W.ι))))
    rw [e']
    exact e

/-- XI.4.6: the part of the exact sequence XI.4.5 that holds for finitely trivial bundles:
`1 → H⁰(S, G') → H⁰(S, G) → H⁰(S, G'') →∂ H¹(S, G') → H¹(S, G)`, where `H¹` is the set of classes of finitely trivial
bundles. It is exact at all places except the last one. The next place, `H¹(S, G)`, is not exact in general
(`not_exact_finitelyTrivial`). The groups need not be commutative or quasi-projective. -/
theorem cohomology_exact :
    Function.Injective (fun x : 𝟙_ (Over S) ⟶ G' ↦ x ≫ u) ∧
    (∀ g : 𝟙_ (Over S) ⟶ G, g ≫ v = 1 ↔ ∃ g', g' ≫ u = g) ∧
    (∀ c : 𝟙_ (Over S) ⟶ G'',
      h.isShortExact.connecting (isSheaf_yonedaGrpObj G) (isSheaf_yonedaGrpObj G'')
          Over.mkIdTerminal c = H1.trivialClass _ _ (isSheaf_yonedaGrpObj G') ↔
        ∃ g : 𝟙_ (Over S) ⟶ G, g ≫ v = c) ∧
    (∀ P : Torsor (fpqc S) (yonedaGrpObj G'), H1.map (yonedaGrpObjMap u) (isSheaf_yonedaGrpObj G) P.class =
          H1.trivialClass _ _ (isSheaf_yonedaGrpObj G) ↔
        ∃ c : 𝟙_ (Over S) ⟶ G'', h.isShortExact.connecting (isSheaf_yonedaGrpObj G) (isSheaf_yonedaGrpObj G'')
          Over.mkIdTerminal c = P.class) ∧
    (∀ c : 𝟙_ (Over S) ⟶ G'', ∃ P : Torsor (fpqc S) (yonedaGrpObj G'), IsFinitelyTrivial P.obj ∧
      P.class = h.isShortExact.connecting (isSheaf_yonedaGrpObj G) (isSheaf_yonedaGrpObj G'') Over.mkIdTerminal c) := by
  refine ⟨h.injective _, h.exact _, fun c ↦ ?_, fun P ↦ ?_, fun c ↦ ?_⟩
  · exact h.isShortExact.connecting_eq_trivialClass_iff (isSheaf_yonedaGrpObj G')
      (isSheaf_yonedaGrpObj G) (isSheaf_yonedaGrpObj G'') Over.mkIdTerminal c
  · exact h.isShortExact.map_eq_trivialClass_iff (isSheaf_yonedaGrpObj G)
      (isSheaf_yonedaGrpObj G'') Over.mkIdTerminal P
  · exact ⟨_, h.isFinitelyTrivial_fiberTorsor c, rfl⟩

/-- XI.4.6, at `H¹(S, G)`: suppose that `v : G ⟶ G''` is finite, locally free and surjective. If `P` is a finitely trivial
bundle under `G` whose associated bundle under `G''` is trivial, then `P` comes from a finitely trivial bundle under `G'`. -/
theorem exists_isFinitelyTrivial_of_isFinite [IsFinite v.left] [Flat v.left] [LocallyOfFinitePresentation v.left]
    [Surjective v.left] (P : Torsor (fpqc S) (yonedaGrpObj G)) (hP : IsFinitelyTrivial P.obj)
    (hPv : H1.map (yonedaGrpObjMap v) (isSheaf_yonedaGrpObj G'') P.class =
      H1.trivialClass _ _ (isSheaf_yonedaGrpObj G'')) :
    ∃ Q : Torsor (fpqc S) (yonedaGrpObj G'), IsFinitelyTrivial Q.obj ∧
      H1.map (yonedaGrpObjMap u) (isSheaf_yonedaGrpObj G) Q.class = P.class := by
  obtain ⟨ψ⟩ := (H1.map_class_eq_class_iff (yonedaGrpObjMap v) (isSheaf_yonedaGrpObj G'') _ _).1 hPv
  refine ⟨h.isShortExact.kernelTorsor (isSheaf_yonedaGrpObj G'') P ψ, fun s ↦ ?_,
    (H1.map_class_eq_class_iff _ _ _ _).2 ⟨h.isShortExact.kernelHomOver (isSheaf_yonedaGrpObj G'') P ψ⟩⟩
  obtain ⟨U, T, π, hs, h₁, h₂, h₃, h₄, ⟨x⟩⟩ := hP s
  -- the value of `ψ` at `x`, and the cover on which it lifts to `G`
  let c : Over.mk (π ≫ U.ι) ⟶ G'' := ψ.val x
  let q := pullback.snd v.left c.left
  let a : Over.mk ((q ≫ π) ≫ U.ι) ⟶ Over.mk (π ≫ U.ι) := Over.homMk q (Category.assoc _ _ _).symm
  let g : Over.mk ((q ≫ π) ≫ U.ι) ⟶ G := Over.homMk (pullback.fst v.left c.left) (by
    change pullback.fst v.left c.left ≫ G.hom = (q ≫ π) ≫ U.ι
    rw [← Over.w v, ← Category.assoc, pullback.condition, Category.assoc, Over.w c, Category.assoc]
    rfl)
  have hg : g ≫ v = a ≫ c := by
    ext
    exact pullback.condition
  have hval : ψ.val (P.smul (op (Over.mk ((q ≫ π) ≫ U.ι))) (g⁻¹ : Over.mk ((q ≫ π) ≫ U.ι) ⟶ G) (P.obj.map a.op x)) = 1 := by
    refine (ψ.val_smul _ _).trans ?_
    rw [ψ.val_naturality]
    change ((g⁻¹ : Over.mk ((q ≫ π) ≫ U.ι) ⟶ G) ≫ v) * (a ≫ c) = 1
    rw [GrpObj.inv_comp, hg, inv_mul_cancel]
  exact ⟨U, pullback v.left c.left, q ≫ π, hs, inferInstance, inferInstance, inferInstance, inferInstance, ⟨⟨_, hval⟩⟩⟩

end IsFinitelyTrivialSeq

end Sequence

end SGA.SGA1.ExposeXI
