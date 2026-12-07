/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import Mathlib.AlgebraicGeometry.Sites.Fpqc
import SGA.SGA1.ExposeIX.ExactSequence

/-!
# SGA 1, IX.6.1 and IX.6.2 for a fibre which is only quasi-compact

Let `S` be the spectrum of an artinian local ring, and `f : X ⟶ S` with a quasi-compact and
geometrically connected fibre. The file `ExactSequence` proves exactness of
`π₁(X̄₀) → π₁(X) → π₁(S)` at `π₁(X)`, and IX.6.2, if the fibre is also quasi-separated. Here we
remove this condition.

It was used in one place: a section over `X ⊗ k_s` of an étale covering `Y` of `X` is already defined
over `X ⊗ L` for some finite `L`. For this, cover `X` by finitely many affine open sets. Over each
of them the section is defined over a finite extension. Two such sections are equal on the
intersections, because they become equal after a surjective map, and `Y` is étale
(`eq_of_surjective_comp_eq`). So they glue (`exists_finiteSubext_hom_of_etale`).

Without "quasi-separated", only the injectivity of `π₁(X̄₀) → π₁(X)` in IX.6.1 fails
(`not_exactSequenceStatement`).
-/

universe w u

open CategoryTheory CategoryTheory.Functor CategoryTheory.Limits PreGaloisCategory AlgebraicGeometry

namespace SGA.SGA1.ExposeIX

local notation "FEt" => (SGA.SGA1.ExposeV.finiteEtaleHom : MorphismProperty Scheme)

/-- Two morphisms to an unramified scheme are equal if they become equal after a surjective
morphism. -/
lemma eq_of_surjective_comp_eq {T' T V W : Scheme.{u}} (p : V ⟶ W) [FormallyUnramified p]
    [LocallyOfFiniteType p] (q : T' ⟶ T) [Surjective q] {b b' : T ⟶ V} (h : b ≫ p = b' ≫ p)
    (hq : q ≫ b = q ≫ b') : b = b' := by
  let d := pullback.diagonal p
  let l : T ⟶ pullback p p := pullback.lift b b' h
  have hl₁ : l ≫ pullback.fst p p = b := pullback.lift_fst _ _ _
  have hl₂ : l ≫ pullback.snd p p = b' := pullback.lift_snd _ _ _
  have hd₁ : d ≫ pullback.fst p p = 𝟙 V := pullback.diagonal_fst p
  have hd₂ : d ≫ pullback.snd p p = 𝟙 V := pullback.diagonal_snd p
  have hl : q ≫ l = (q ≫ b) ≫ d := by
    apply pullback.hom_ext
    · rw [Category.assoc, Category.assoc, hl₁, hd₁, Category.comp_id]
    · rw [Category.assoc, Category.assoc, hl₂, hd₂, Category.comp_id, hq]
  have hr : Set.range l ⊆ Set.range d := by
    rintro _ ⟨t, rfl⟩
    obtain ⟨t', rfl⟩ := q.surjective t
    refine ⟨(q ≫ b) t', ?_⟩
    rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, hl]
  let m := IsOpenImmersion.lift d l hr
  have hm : m ≫ d = l := IsOpenImmersion.lift_fac d l hr
  have h₁ : m = b := by rw [← hl₁, ← hm, Category.assoc, hd₁, Category.comp_id]
  have h₂ : m = b' := by rw [← hl₂, ← hm, Category.assoc, hd₂, Category.comp_id]
  exact h₁.symm.trans h₂

section FiniteLevel

open SGA.SGA1.ExposeV

variable {k E : Type u} [Field k] [Field E] [Algebra k E] [Algebra.IsAlgebraic k E]
  {X : Scheme.{u}} (h : X ⟶ Spec (CommRingCat.of k))

/-- EGA IV 8.8.2 for morphisms to an étale scheme, without "quasi-separated": let `X` be a
quasi-compact scheme over a field `k`, `E/k` an algebraic extension, `p : V ⟶ W` étale and
`π : X ⟶ W`. Every `W`-morphism `X ⊗_k E ⟶ V` comes from a `W`-morphism `X ⊗_k L ⟶ V` for some
finite subextension `L` of `E/k`. -/
theorem exists_finiteSubext_hom_of_etale [CompactSpace X] {V W : Scheme.{u}}
    (p : V ⟶ W) [Etale p] (π : X ⟶ W)
    (a : pullback h (Spec.map (CommRingCat.ofHom (algebraMap k E))) ⟶ V)
    (ha : a ≫ p = pullback.fst _ _ ≫ π) :
    ∃ (L : FiniteSubext k E) (b : pullback h (specFiniteSubextι k E L) ⟶ V),
      baseChangeConeπ (k := k) (E := E) h (Opposite.op L) ≫ b = a ∧
        b ≫ p = pullback.fst _ _ ≫ π := by
  -- a finite disjoint union of affine schemes which covers `X`
  let 𝒰 := X.affineCover.finiteSubcover
  let X' : Scheme.{u} := ∐ 𝒰.X
  let g : X' ⟶ X := Sigma.desc 𝒰.f
  have hg : Etale g := IsZariskiLocalAtSource.sigmaDesc fun i ↦ by
    have : IsOpenImmersion (𝒰.f i) := inferInstance
    infer_instance
  have hgs : Surjective g := ⟨fun x ↦ by
    obtain ⟨i, y, rfl⟩ := 𝒰.exists_eq x
    exact ⟨Sigma.ι 𝒰.X i y, by rw [← Scheme.Hom.comp_apply, Sigma.ι_desc]⟩⟩
  have : ∀ i, IsAffine (𝒰.X i) := fun i ↦ inferInstanceAs (IsAffine (Spec _))
  have : IsAffine X' := inferInstance
  let sE := Spec.map (CommRingCat.ofHom (algebraMap k E))
  let h' : X' ⟶ Spec (.of k) := g ≫ h
  obtain ⟨gE, hgEf, hgEs⟩ : ∃ gE : pullback h' sE ⟶ pullback h sE,
      gE ≫ pullback.fst h sE = pullback.fst h' sE ≫ g ∧ gE ≫ pullback.snd h sE = pullback.snd h' sE :=
    ⟨pullback.lift (pullback.fst h' sE ≫ g) (pullback.snd h' sE)
      ((Category.assoc _ _ _).trans pullback.condition), pullback.lift_fst _ _ _,
      pullback.lift_snd _ _ _⟩
  have hgE : IsPullback gE (pullback.fst h' sE) (pullback.fst h sE) g := by
    refine IsPullback.of_right (h₁₂ := pullback.snd h sE) (h₂₂ := h) ?_ hgEf
      (IsPullback.of_hasPullback h sE).flip
    rw [hgEs]
    exact (IsPullback.of_hasPullback h' sE).flip
  have hgE₁ : Etale gE := MorphismProperty.of_isPullback hgE.flip hg
  have hgE₂ : Surjective gE := MorphismProperty.of_isPullback hgE.flip hgs
  obtain ⟨L, b', hb'₁, hb'₂⟩ := exists_finiteSubext_hom (k := k) (E := E) h' p (g ≫ π) (gE ≫ a)
    (by rw [Category.assoc, ha, ← Category.assoc, hgE.w, Category.assoc])
  let ιL := specFiniteSubextι k E L
  obtain ⟨gL, hgLf, hgLs⟩ : ∃ gL : pullback h' ιL ⟶ pullback h ιL,
      gL ≫ pullback.fst h ιL = pullback.fst h' ιL ≫ g ∧ gL ≫ pullback.snd h ιL = pullback.snd h' ιL :=
    ⟨pullback.lift (pullback.fst h' ιL ≫ g) (pullback.snd h' ιL)
      ((Category.assoc _ _ _).trans pullback.condition), pullback.lift_fst _ _ _,
      pullback.lift_snd _ _ _⟩
  have hgL : IsPullback gL (pullback.fst h' ιL) (pullback.fst h ιL) g := by
    refine IsPullback.of_right (h₁₂ := pullback.snd h ιL) (h₂₂ := h) ?_ hgLf
      (IsPullback.of_hasPullback h ιL).flip
    rw [hgLs]
    exact (IsPullback.of_hasPullback h' ιL).flip
  have hgL₁ : Etale gL := MorphismProperty.of_isPullback hgL.flip hg
  have hgL₂ : Surjective gL := MorphismProperty.of_isPullback hgL.flip hgs
  -- the two projections to `Spec E` and `Spec L`
  let ρ := (specFiniteSubextCone k E).π.app (Opposite.op L)
  have hρ : Surjective ρ := ⟨fun x ↦ ⟨Classical.arbitrary (Spec (.of E)),
    @Subsingleton.elim _ (inferInstanceAs (Subsingleton (PrimeSpectrum L.1))) _ _⟩⟩
  have hpb := isPullback_baseChangeConeπ (E := E) h (Opposite.op L)
  have hpb' := isPullback_baseChangeConeπ (E := E) h' (Opposite.op L)
  have hcomm : baseChangeConeπ (k := k) (E := E) h' (Opposite.op L) ≫ gL =
      gE ≫ baseChangeConeπ (k := k) (E := E) h (Opposite.op L) := by
    have e₁ : baseChangeConeπ (k := k) (E := E) h (Opposite.op L) ≫ pullback.fst h ιL =
        pullback.fst h sE := (pullback.lift_fst _ _ _).trans (Category.comp_id _)
    have e₁' : baseChangeConeπ (k := k) (E := E) h' (Opposite.op L) ≫ pullback.fst h' ιL =
        pullback.fst h' sE := (pullback.lift_fst _ _ _).trans (Category.comp_id _)
    have e₂ : baseChangeConeπ (k := k) (E := E) h (Opposite.op L) ≫ pullback.snd h ιL =
        pullback.snd h sE ≫ ρ := pullback.lift_snd _ _ _
    have e₂' : baseChangeConeπ (k := k) (E := E) h' (Opposite.op L) ≫ pullback.snd h' ιL =
        pullback.snd h' sE ≫ ρ := pullback.lift_snd _ _ _
    refine pullback.hom_ext ?_ ?_
    · rw [Category.assoc, Category.assoc, hgLf, e₁, hgEf]
      exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ g) e₁')
    · rw [Category.assoc, Category.assoc, hgLs, e₂]
      exact e₂'.trans ((congrArg (· ≫ ρ) hgEs).symm.trans (Category.assoc _ _ _))
  -- `b'` descends to `X ⊗ L`
  have hdesc : ∀ {Z : Scheme.{u}} (g₁ g₂ : Z ⟶ pullback h' ιL), g₁ ≫ gL = g₂ ≫ gL →
      g₁ ≫ b' = g₂ ≫ b' := by
    intro Z g₁ g₂ h₁₂
    have hs : g₁ ≫ pullback.snd h' ιL = g₂ ≫ pullback.snd h' ιL := by
      rw [← hgLs, ← Category.assoc, h₁₂, Category.assoc]
    let q := pullback.fst (g₁ ≫ pullback.snd h' ιL) ρ
    have hq : Surjective q := inferInstance
    let z₁ := hpb'.lift (q ≫ g₁) (pullback.snd (g₁ ≫ pullback.snd h' ιL) ρ)
      (by rw [Category.assoc]; exact pullback.condition)
    let z₂ := hpb'.lift (q ≫ g₂) (pullback.snd (g₁ ≫ pullback.snd h' ιL) ρ)
      (by rw [Category.assoc]; exact (congrArg (q ≫ ·) hs.symm).trans pullback.condition)
    have hz₁ : z₁ ≫ baseChangeConeπ (k := k) (E := E) h' (Opposite.op L) = q ≫ g₁ :=
      hpb'.lift_fst _ _ _
    have hz₂ : z₂ ≫ baseChangeConeπ (k := k) (E := E) h' (Opposite.op L) = q ≫ g₂ :=
      hpb'.lift_fst _ _ _
    have hz : z₁ ≫ gE = z₂ ≫ gE := by
      refine hpb.hom_ext ?_ ?_
      · rw [Category.assoc, Category.assoc, ← hcomm, ← Category.assoc, ← Category.assoc, hz₁, hz₂,
          Category.assoc, Category.assoc, h₁₂]
      · rw [Category.assoc, Category.assoc, hgEs]
        exact (hpb'.lift_snd _ _ _).trans (hpb'.lift_snd _ _ _).symm
    refine eq_of_surjective_comp_eq p q ?_ ?_
    · have hf : gL ≫ pullback.fst h ιL = pullback.fst h' ιL ≫ g := hgL.w
      rw [Category.assoc, Category.assoc, hb'₂, reassoc_of% hf.symm, reassoc_of% h₁₂]
    · rw [← Category.assoc, ← Category.assoc, ← hz₁, ← hz₂, Category.assoc, Category.assoc]
      refine (congrArg (z₁ ≫ ·) hb'₁).trans (Eq.trans ?_ (congrArg (z₂ ≫ ·) hb'₁).symm)
      rw [← Category.assoc, ← Category.assoc, hz]
  let b := EffectiveEpi.desc gL b' hdesc
  have hb : gL ≫ b = b' := EffectiveEpi.fac gL b' hdesc
  refine ⟨L, b, ?_, ?_⟩
  · rw [← cancel_epi gE, ← reassoc_of% hcomm, hb]
    exact hb'₁
  · rw [← cancel_epi gL, reassoc_of% hb, hb'₂, reassoc_of% hgL.w]

end FiniteLevel

section ExactSequence

variable {X S : Scheme.{u}}

/-- `exists_finiteSubext_sepFiber_hom` without "quasi-separated": an `X`-morphism from `X_s ⊗ k_s` to
an étale covering of `X` comes from some `X_s ⊗ L`, `L/κ(s)` finite separable. -/
lemma exists_finiteSubext_sepFiber_hom_of_compactSpace (f : X ⟶ S) (s : S)
    [CompactSpace (f.fiber s)] (Y : MorphismProperty.Over FEt ⊤ X)
    (b : sepFiber f s ⟶ Y.left) (hb : b ≫ Y.hom = pullback.fst _ _ ≫ f.fiberι s) :
    ∃ (L : SGA.SGA1.ExposeV.FiniteSubext (S.residueField s) (sepClosureResidue S s))
      (c : pullback (f.fiberToSpecResidueField s)
        (SGA.SGA1.ExposeV.specFiniteSubextι (S.residueField s) (sepClosureResidue S s) L) ⟶
          Y.left),
      SGA.SGA1.ExposeV.baseChangeConeπ (k := S.residueField s) (E := sepClosureResidue S s)
        (f.fiberToSpecResidueField s) (Opposite.op L) ≫ c = b ∧
        c ≫ Y.hom = pullback.fst _ _ ≫ f.fiberι s := by
  have : Etale Y.hom := Y.prop.2
  exact exists_finiteSubext_hom_of_etale (k := S.residueField s)
    (E := sepClosureResidue S s) (f.fiberToSpecResidueField s) Y.hom (f.fiberι s) b hb

/-- `ker_le_range_of_extendsEtaleHoms` without "quasi-separated": IX.6.1, exactness at `π₁(X)`, the
inclusion `ker ⊆ im`, when the étale coverings of `S` are determined by their restriction to
`Spec κ(s)` and morphisms to étale coverings extend from the fibres `(X ×_S S') ⊗ κ(s)` to
`X ×_S S'`. The proof is the same. -/
theorem ker_le_range_of_extendsEtaleHoms_of_compactSpace (f : X ⟶ S) (s : S)
    [(MorphismProperty.Over.pullback FEt ⊤ (S.fromSpecResidueField s)).EssSurj]
    (hext : ∀ Z : MorphismProperty.Over FEt ⊤ S,
      ExtendsEtaleHoms (pullback.fst (pullback.snd Z.hom f ≫ f) (S.fromSpecResidueField s)))
    [CompactSpace (f.fiber s)]
    (F'' : MorphismProperty.Over FEt ⊤ (geometricFiber f s) ⥤ FintypeCat.{w}) [FiberFunctor F'']
    [FiberFunctor (MorphismProperty.Over.pullback FEt ⊤ (geometricFiberι f s) ⋙ F'')]
    [FiberFunctor (MorphismProperty.Over.pullback FEt ⊤ f ⋙
      MorphismProperty.Over.pullback FEt ⊤ (geometricFiberι f s) ⋙ F'')] :
    (autMap (MorphismProperty.Over.pullback FEt ⊤ f)
        (MorphismProperty.Over.pullback FEt ⊤ (geometricFiberι f s) ⋙ F'')).ker ≤
      (autMap (MorphismProperty.Over.pullback FEt ⊤ (geometricFiberι f s)) F'').range := by
  have := SGA.SGA1.ExposeV.galoisCategory_of_fiberFunctor F''
  have := SGA.SGA1.ExposeV.galoisCategory_of_fiberFunctor
    (MorphismProperty.Over.pullback FEt ⊤ (geometricFiberι f s) ⋙ F'')
  let T : MorphismProperty.Over FEt ⊤ (geometricFiber f s) :=
    MorphismProperty.Over.mk ⊤ (𝟙 _) (SGA.SGA1.ExposeV.finiteEtaleHom.id_mem _)
  have : IsIso T.hom := inferInstanceAs (IsIso (𝟙 _))
  refine ker_le_range_of_forall_section _ _ F'' (SGA.SGA1.ExposeV.FEt.isTerminalOfIsIso T)
    fun Y t ↦ ?_
  let ι := geometricFiberι f s
  let h := f.fiberToSpecResidueField s
  let j := S.fromSpecResidueField s
  let tl : geometricFiber f s ⟶ pullback Y.hom ι := t.left
  have ht : tl ≫ pullback.snd Y.hom ι = 𝟙 _ := MorphismProperty.Over.w t
  have ha : (tl ≫ pullback.fst Y.hom ι) ≫ Y.hom = ι := by
    rw [Category.assoc, pullback.condition, reassoc_of% ht]
  obtain ⟨b, hb₁, hb₂⟩ := exists_sepFiber_hom f s Y (tl ≫ pullback.fst _ _) ha
  obtain ⟨L, c, hc₁, hc₂⟩ := exists_finiteSubext_sepFiber_hom_of_compactSpace f s Y b hb₂
  let ιL := SGA.SGA1.ExposeV.specFiniteSubextι (S.residueField s) (sepClosureResidue S s) L
  have e1 : pullback.snd h ιL ≫ ιL = pullback.fst h ιL ≫ h := pullback.condition.symm
  have e2 : f.fiberι s ≫ f = h ≫ j := pullback.condition
  -- the étale covering `Z` of `S` lifting `Spec L`
  obtain ⟨Z, ⟨e⟩⟩ := Functor.EssSurj.mem_essImage
    (MorphismProperty.Over.pullback FEt ⊤ j)
    (MorphismProperty.Over.mk ⊤ ιL (finiteEtaleHom_specFiniteSubextι s L))
  have he₁ : e.hom.left ≫ ιL = pullback.snd Z.hom j := MorphismProperty.Over.w e.hom
  have he₂ : e.inv.left ≫ pullback.snd Z.hom j = ιL := MorphismProperty.Over.w e.inv
  have he₃ : e.inv.left ≫ e.hom.left = 𝟙 _ := by
    rw [← MorphismProperty.Comma.comp_left, e.inv_hom_id]
    rfl
  -- `W = X ×_S Z` and its closed fibre `W_κ = W ×_S Spec κ(s)`
  let πW : pullback Z.hom f ⟶ S := pullback.snd Z.hom f ≫ f
  let gκ : pullback πW j ⟶ pullback Z.hom f := pullback.fst πW j
  -- the morphism `W_κ ⟶ X_s ⊗ L`
  obtain ⟨mX, hmX₁, hmX₂⟩ : ∃ mX : pullback πW j ⟶ f.fiber s,
      mX ≫ f.fiberι s = gκ ≫ pullback.snd Z.hom f ∧ mX ≫ h = pullback.snd πW j :=
    ⟨pullback.lift (gκ ≫ pullback.snd Z.hom f) (pullback.snd πW j)
      ((Category.assoc _ _ _).trans pullback.condition),
      pullback.lift_fst _ _ _, pullback.lift_snd _ _ _⟩
  obtain ⟨mZ, hmZ₁, hmZ₂⟩ : ∃ mZ : pullback πW j ⟶ pullback Z.hom j,
      mZ ≫ pullback.fst Z.hom j = gκ ≫ pullback.fst Z.hom f ∧
        mZ ≫ pullback.snd Z.hom j = pullback.snd πW j :=
    ⟨pullback.lift (gκ ≫ pullback.fst Z.hom f) (pullback.snd πW j)
      ((Category.assoc _ _ _).trans ((congrArg (gκ ≫ ·) pullback.condition).trans
        pullback.condition)),
      pullback.lift_fst _ _ _, pullback.lift_snd _ _ _⟩
  obtain ⟨m, hm₁, hm₂⟩ : ∃ m : pullback πW j ⟶ pullback h ιL,
      m ≫ pullback.fst h ιL = mX ∧ m ≫ pullback.snd h ιL = mZ ≫ e.hom.left :=
    ⟨pullback.lift mX (mZ ≫ e.hom.left) (hmX₂.trans ((hmZ₂.symm.trans
      (congrArg (mZ ≫ ·) he₁.symm)).trans (Category.assoc _ _ _).symm)),
      pullback.lift_fst _ _ _, pullback.lift_snd _ _ _⟩
  have hmc : (m ≫ c) ≫ Y.hom = gκ ≫ pullback.snd Z.hom f := by
    rw [Category.assoc, hc₂, ← Category.assoc, hm₁, hmX₁]
  -- extension of `m ≫ c` to `W`
  obtain ⟨v, hv, hgv⟩ := hext Z (pullback.snd Z.hom f) Y (m ≫ c) hmc
  -- the section `X̄₀ ⟶ W`
  obtain ⟨πL, hπ₁, hπc⟩ : ∃ πL : sepFiber f s ⟶ pullback h ιL,
      πL ≫ pullback.fst h ιL = pullback.fst _ _ ∧ πL ≫ c = b :=
    ⟨SGA.SGA1.ExposeV.baseChangeConeπ (k := S.residueField s) (E := sepClosureResidue S s)
      h (Opposite.op L), (pullback.lift_fst _ _ _).trans (Category.comp_id _), hc₁⟩
  have hgf : geometricFiberToSep f s ≫ pullback.fst _ _ = pullback.fst _ _ :=
    (pullback.lift_fst _ _ _).trans (Category.comp_id _)
  have hgL : geometricFiberToSep f s ≫ πL ≫ pullback.fst h ιL = pullback.fst _ _ := by
    rw [hπ₁, hgf]
  let αL : geometricFiber f s ⟶ Spec (.of L.1) := geometricFiberToSep f s ≫ πL ≫ pullback.snd h ιL
  have hαL : αL ≫ ιL = (geometricFiberToSep f s ≫ πL ≫ pullback.fst h ιL) ≫ h := by
    simp only [αL, Category.assoc, e1]
  have hαj : (αL ≫ ιL) ≫ j = ι ≫ f :=
    (congrArg (· ≫ j) (hαL.trans (congrArg (· ≫ h) hgL))).trans
      ((Category.assoc _ _ _).trans ((congrArg (pullback.fst _ _ ≫ ·) e2.symm).trans
        (Category.assoc _ _ _).symm))
  have hinner : e.inv.left ≫ pullback.fst Z.hom j ≫ Z.hom = ιL ≫ j :=
    (congrArg (e.inv.left ≫ ·) pullback.condition).trans
      ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ j) he₂))
  obtain ⟨ψ', hψ'₁, hψ'₂⟩ : ∃ ψ' : geometricFiber f s ⟶ pullback Z.hom f,
      ψ' ≫ pullback.fst Z.hom f = αL ≫ e.inv.left ≫ pullback.fst Z.hom j ∧
        ψ' ≫ pullback.snd Z.hom f = ι :=
    ⟨pullback.lift (αL ≫ e.inv.left ≫ pullback.fst Z.hom j) ι
      ((Category.assoc _ _ _).trans ((congrArg (αL ≫ ·) ((Category.assoc _ _ _).trans hinner)).trans
        ((Category.assoc _ _ _).symm.trans hαj))),
      pullback.lift_fst _ _ _, pullback.lift_snd _ _ _⟩
  obtain ⟨ψκ, hψκ₁, hψκ₂⟩ : ∃ ψκ : geometricFiber f s ⟶ pullback πW j,
      ψκ ≫ gκ = ψ' ∧ ψκ ≫ pullback.snd πW j = αL ≫ ιL :=
    ⟨pullback.lift ψ' (αL ≫ ιL) ((congrArg (ψ' ≫ ·) rfl).trans
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ f) hψ'₂).trans hαj.symm))),
      pullback.lift_fst _ _ _, pullback.lift_snd _ _ _⟩
  have hmZ : ψκ ≫ mZ = αL ≫ e.inv.left := by
    apply pullback.hom_ext
    · exact (Category.assoc _ _ _).trans ((congrArg (ψκ ≫ ·) hmZ₁).trans
        ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ pullback.fst Z.hom f) hψκ₁).trans
          (hψ'₁.trans (Category.assoc _ _ _).symm))))
    · exact (Category.assoc _ _ _).trans ((congrArg (ψκ ≫ ·) hmZ₂).trans (hψκ₂.trans
        ((congrArg (αL ≫ ·) he₂).symm.trans (Category.assoc _ _ _).symm)))
  have hmX : ψκ ≫ mX = geometricFiberToSep f s ≫ πL ≫ pullback.fst h ιL := by
    refine pullback.hom_ext ?_ ?_
    · change ψκ ≫ mX ≫ f.fiberι s = (geometricFiberToSep f s ≫ πL ≫ pullback.fst h ιL) ≫
        f.fiberι s
      exact (congrArg (ψκ ≫ ·) hmX₁).trans ((Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ pullback.snd Z.hom f) hψκ₁).trans
          (hψ'₂.trans (congrArg (· ≫ f.fiberι s) hgL).symm)))
    · change ψκ ≫ mX ≫ h = (geometricFiberToSep f s ≫ πL ≫ pullback.fst h ιL) ≫ h
      exact (congrArg (ψκ ≫ ·) hmX₂).trans (hψκ₂.trans hαL)
  have hψm : ψκ ≫ m = geometricFiberToSep f s ≫ πL := by
    apply pullback.hom_ext
    · exact (Category.assoc _ _ _).trans ((congrArg (ψκ ≫ ·) hm₁).trans
        (hmX.trans (Category.assoc _ _ _).symm))
    · exact (Category.assoc _ _ _).trans ((congrArg (ψκ ≫ ·) hm₂).trans
        ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ e.hom.left) hmZ).trans
          ((Category.assoc _ _ _).trans ((congrArg (αL ≫ ·) he₃).trans
            ((Category.comp_id _).trans (Category.assoc _ _ _).symm))))))
  have hψv : ψ' ≫ v = tl ≫ pullback.fst Y.hom ι :=
    (congrArg (· ≫ v) hψκ₁.symm).trans ((Category.assoc _ _ _).trans
      ((congrArg (ψκ ≫ ·) hgv).trans ((Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ c) hψm).trans ((Category.assoc _ _ _).trans
          ((congrArg (geometricFiberToSep f s ≫ ·) hπc).trans hb₁))))))
  obtain ⟨u, t', htu⟩ := exists_comp_pullback_map_eq f ι t v hv ψ'
    (hψ'₂.trans (Category.id_comp _).symm) hψv
  exact ⟨Z, u, t', htu⟩

/-- **IX.6.1, exactness at `π₁(X)`**, for `S` the spectrum of an artinian local ring with point `s`
and `X_s` quasi-compact and geometrically connected over `κ(s)`, as in SGA: the image of
`π₁(X̄₀) → π₁(X)` is the kernel of `π₁(X) → π₁(S)`. -/
theorem range_eq_ker_of_artinian_of_compactSpace (f : X ⟶ S) (s : S)
    (hA : ∃ A : CommRingCat.{u}, IsArtinianRing A ∧ IsLocalRing A ∧ Nonempty (S ≅ Spec A))
    [CompactSpace (f.fiber s)] (hg : GeometricallyConnected (f.fiberToSpecResidueField s))
    (F'' : MorphismProperty.Over FEt ⊤ (geometricFiber f s) ⥤ FintypeCat.{w}) [FiberFunctor F'']
    [FiberFunctor (MorphismProperty.Over.pullback FEt ⊤ (geometricFiberι f s) ⋙ F'')]
    [FiberFunctor (MorphismProperty.Over.pullback FEt ⊤ f ⋙
      MorphismProperty.Over.pullback FEt ⊤ (geometricFiberι f s) ⋙ F'')] :
    (autMap (MorphismProperty.Over.pullback FEt ⊤ (geometricFiberι f s)) F'').range =
      (autMap (MorphismProperty.Over.pullback FEt ⊤ f)
        (MorphismProperty.Over.pullback FEt ⊤ (geometricFiberι f s) ⋙ F'')).ker := by
  have : Subsingleton S := subsingleton_of_artinian hA
  obtain ⟨A, _, _, ⟨e⟩⟩ := hA
  have := SGA.SGA1.ExposeV.FEt.isEquivalence_pullback_fromSpecResidueField A e s
  refine le_antisymm (range_le_ker_geometricFiber f s hg F'') ?_
  have : IsClosedImmersion (S.fromSpecResidueField s) :=
    isClosed_singleton_iff_isClosedImmersion.mp (by
      rw [Set.subsingleton_univ.eq_singleton_of_mem (Set.mem_univ s) |>.symm]
      exact isClosed_univ)
  have : Surjective (S.fromSpecResidueField s) :=
    ⟨fun x ↦ ⟨Classical.arbitrary _, Subsingleton.elim _ _⟩⟩
  refine ker_le_range_of_extendsEtaleHoms_of_compactSpace f s (fun Z ↦ ?_) F''
  have hpb := IsPullback.of_hasPullback (pullback.snd Z.hom f ≫ f) (S.fromSpecResidueField s)
  have : UniversallyInjective (pullback.fst (pullback.snd Z.hom f ≫ f)
      (S.fromSpecResidueField s)) := MorphismProperty.of_isPullback hpb.flip inferInstance
  have : UniversallySubmersive (pullback.fst (pullback.snd Z.hom f ≫ f)
      (S.fromSpecResidueField s)) := MorphismProperty.of_isPullback hpb.flip inferInstance
  exact extendsEtaleHoms_of_universallyInjective _

/-- **IX.6.2, (i) ⇔ (ii)**, as in SGA: let `S` be the spectrum of an artinian local ring and `X_s`
quasi-compact and geometrically connected. A finite étale covering `Y` of `X` comes from a finite
étale covering of `S` if and only if its inverse image on the geometric fibre `X̄₀` is completely
decomposed. -/
theorem isGeometricallyTrivial_iff_isCompletelyDecomposed_of_compactSpace (f : X ⟶ S) (s : S)
    (hA : ∃ A : CommRingCat.{u}, IsArtinianRing A ∧ IsLocalRing A ∧ Nonempty (S ≅ Spec A))
    [CompactSpace (f.fiber s)] (hg : GeometricallyConnected (f.fiberToSpecResidueField s))
    (F'' : MorphismProperty.Over FEt ⊤ (geometricFiber f s) ⥤ FintypeCat.{w}) [FiberFunctor F'']
    [FiberFunctor (MorphismProperty.Over.pullback FEt ⊤ (geometricFiberι f s) ⋙ F'')]
    [FiberFunctor (MorphismProperty.Over.pullback FEt ⊤ f ⋙
      MorphismProperty.Over.pullback FEt ⊤ (geometricFiberι f s) ⋙ F'')]
    (Y : MorphismProperty.Over FEt ⊤ X) :
    IsGeometricallyTrivial f Y ↔
      IsCompletelyDecomposed
        ((MorphismProperty.Over.pullback FEt ⊤ (geometricFiberι f s)).obj Y) := by
  have := SGA.SGA1.ExposeV.galoisCategory_of_fiberFunctor F''
  have := SGA.SGA1.ExposeV.galoisCategory_of_fiberFunctor
    (MorphismProperty.Over.pullback FEt ⊤ (geometricFiberι f s) ⋙ F'')
  have := SGA.SGA1.ExposeV.galoisCategory_of_fiberFunctor (MorphismProperty.Over.pullback FEt ⊤ f ⋙
    MorphismProperty.Over.pullback FEt ⊤ (geometricFiberι f s) ⋙ F'')
  have : Subsingleton S := subsingleton_of_artinian hA
  have hsurj := surjective_autMap_of_subsingleton f s hg
    (MorphismProperty.Over.pullback FEt ⊤ (geometricFiberι f s) ⋙ F'')
  exact mem_essImage_iff_isCompletelyDecomposed _ _ F'' hsurj
    (range_eq_ker_of_artinian_of_compactSpace f s hA hg F'').symm Y

/-- **IX.6.2, (ii) ⇔ (ii bis)**, as in SGA: for a connected covering `Y`, its inverse image on `X̄₀`
is completely decomposed as soon as it has a section. -/
theorem isCompletelyDecomposed_iff_nonempty_section_of_compactSpace (f : X ⟶ S) (s : S)
    (hA : ∃ A : CommRingCat.{u}, IsArtinianRing A ∧ IsLocalRing A ∧ Nonempty (S ≅ Spec A))
    [CompactSpace (f.fiber s)] (hg : GeometricallyConnected (f.fiberToSpecResidueField s))
    (F'' : MorphismProperty.Over FEt ⊤ (geometricFiber f s) ⥤ FintypeCat.{w}) [FiberFunctor F'']
    [FiberFunctor (MorphismProperty.Over.pullback FEt ⊤ (geometricFiberι f s) ⋙ F'')]
    [FiberFunctor (MorphismProperty.Over.pullback FEt ⊤ f ⋙
      MorphismProperty.Over.pullback FEt ⊤ (geometricFiberι f s) ⋙ F'')]
    (Y : MorphismProperty.Over FEt ⊤ X) [ConnectedSpace Y.left] :
    IsCompletelyDecomposed ((MorphismProperty.Over.pullback FEt ⊤ (geometricFiberι f s)).obj Y) ↔
      Nonempty (⊤_ _ ⟶ (MorphismProperty.Over.pullback FEt ⊤ (geometricFiberι f s)).obj Y) := by
  have := SGA.SGA1.ExposeV.galoisCategory_of_fiberFunctor F''
  have := SGA.SGA1.ExposeV.galoisCategory_of_fiberFunctor
    (MorphismProperty.Over.pullback FEt ⊤ (geometricFiberι f s) ⋙ F'')
  have := isConnected_of_connectedSpace Y
  exact isCompletelyDecomposed_iff_nonempty_hom _ F''
    (range_eq_ker_of_artinian_of_compactSpace f s hA hg F'' ▸ MonoidHom.normal_ker _) Y

end ExactSequence

end SGA.SGA1.ExposeIX
