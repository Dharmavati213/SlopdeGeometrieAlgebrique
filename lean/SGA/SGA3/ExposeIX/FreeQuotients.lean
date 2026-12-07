/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA3.ExposeIX.FreeQuotientsAffine
import SGA.SGA3.ExposeX.DisjointUnion

/-!
# SGA 3, Exposé IX, 2.3–2.5: quotients by free actions of groups of multiplicative type

Let `G` be a group of multiplicative type over `S`, which acts freely on a scheme `X`, affine over `S`.

* 2.3 a): `exists_quotient_of_isFreeAct`: there is a faithfully flat affine morphism `q : X ⟶ Y`, with `Y` affine over `S`, whose kernel
  pair is `G × X ⇉ X`. So `Y = X / G`, for the family of faithfully flat and quasi-compact morphisms. (2.3 b), about finiteness, needs
  VIII 5.8 and is missing.)
* 2.4: `isClosedImmersion_graph`, `isClosedImmersion_orbit`.
* 2.5: `exists_quotient_of_mono_affine`: if `u : G ⟶ H` is a monomorphism to a group scheme which is affine over `S`, then `u` is a closed
  immersion, and the quotient `H / G` exists and is affine over `S`; `H` is a torsor under `G` over `H / G`.
-/

universe u

open CategoryTheory Limits Opposite AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
open MonObj SGA.SGA3.ExposeVIII GroupScheme SGA.SGA3.ExposeX

namespace SGA.SGA3.ExposeIX

section Piece

variable {R : Type u} [CommRing R] {G : Grp (Over (Spec (.of R)))} {X : Over (Spec (.of R))}

/-- IX.2.3 a) over an affine base, for a diagonalizable group. -/
theorem exists_quotient_piece {M : Type u} [CommGroup M] (hM : IsSplitBy G M) [IsAffine X.left] {act : G.X ⊗ X ⟶ X} (hact : IsAct act)
    (hf : IsFreeAct act) : ∃ (Y : Over (Spec (.of R))) (q : X ⟶ Y), IsAffine Y.left ∧ Flat q.left ∧ Surjective q.left ∧
      IsAffineHom q.left ∧ IsPullback act (snd G.X X) q q := by
  obtain ⟨ε⟩ := hM
  let D : Grp (Over (Spec (.of R))) := Grp.mk (diagonalizableGroup (Spec (.of R)) M)
  let i : D.X ⟶ G.X := ε.inv.hom.hom
  let j : G.X ⟶ D.X := ε.hom.hom.hom
  have hji : j ≫ i = 𝟙 _ := congr(($(ε.hom_inv_id)).hom.hom)
  have hij : i ≫ j = 𝟙 _ := congr(($(ε.inv_hom_id)).hom.hom)
  have hi : IsMonHom i := ε.inv.hom.isMonHom_hom
  let B : Type u := Γ(X.left, ⊤)
  let _ : Algebra R B := (Scheme.Hom.toRingHom X.hom).toAlgebra
  let e : X ≅ specT R B := Over.isoMk (Scheme.isoSpec X.left) (Scheme.Hom.toSpecΓ_comp_toRingHom X.hom)
  let actB : D.X ⊗ specT R B ⟶ specT R B := (i ⊗ₘ e.inv) ≫ act ≫ e.hom
  have hpt {T : Over (Spec (.of R))} (g : T ⟶ D.X) (z : T ⟶ specT R B) :
      lift g z ≫ actB = (lift (g ≫ i) (z ≫ e.inv) ≫ act) ≫ e.hom := by
    change lift g z ≫ (i ⊗ₘ e.inv) ≫ act ≫ e.hom = _
    rw [← Category.assoc, lift_map, Category.assoc]
  have haB : IsAct actB := by
    constructor
    · intro T z
      rw [hpt, MonObj.one_comp, hact.one, Category.assoc, e.inv_hom_id, Category.comp_id]
    · intro T g g' z
      have e1 : ((lift (g' ≫ i) (z ≫ e.inv) ≫ act) ≫ e.hom) ≫ e.inv = lift (g' ≫ i) (z ≫ e.inv) ≫ act := by
        rw [Category.assoc, e.hom_inv_id, Category.comp_id]
      rw [hpt g', hpt g, e1, hact.mul, hpt, MonObj.mul_comp]
  have hfB : IsFreeAct actB := by
    intro T g z hz
    rw [hpt] at hz
    have e1 : lift (g ≫ i) (z ≫ e.inv) ≫ act = z ≫ e.inv := by
      have h0 : ((lift (g ≫ i) (z ≫ e.inv) ≫ act) ≫ e.hom) ≫ e.inv = z ≫ e.inv := by rw [hz]
      rwa [Category.assoc, e.hom_inv_id, Category.comp_id] at h0
    have e2 := hf _ _ e1
    have e3 : g = (g ≫ i) ≫ j := by rw [Category.assoc, hij, Category.comp_id]
    have hj : IsMonHom j := ε.hom.hom.isMonHom_hom
    rw [e3, e2, MonObj.one_comp]
  obtain ⟨B₀, _, _, q, q1, q2, q3, q4⟩ := exists_quotient_affine haB hfB
  have he : IsIso e.hom.left := inferInstanceAs (IsIso ((Over.forget _).mapIso e).hom)
  refine ⟨specT R B₀, e.hom ≫ q, inferInstanceAs (IsAffine (Spec (.of B₀))), inferInstanceAs (Flat (e.hom.left ≫ q.left)),
    inferInstanceAs (Surjective (e.hom.left ≫ q.left)), inferInstanceAs (IsAffineHom (e.hom.left ≫ q.left)), ?_⟩
  have hee {T : Over (Spec (.of R))} (x : T ⟶ X) : (x ≫ e.hom) ≫ e.inv = x := by
    rw [Category.assoc, e.hom_inv_id, Category.comp_id]
  -- the kernel pair
  have hw : act ≫ e.hom ≫ q = snd G.X X ≫ e.hom ≫ q := by
    have h1 := hpt (fst G.X X ≫ j) (snd G.X X ≫ e.hom)
    have a1 : (fst G.X X ≫ j) ≫ i = fst G.X X := by rw [Category.assoc, hji, Category.comp_id]
    rw [a1, hee, lift_fst_snd, Category.id_comp] at h1
    rw [← Category.assoc, ← h1, Category.assoc, q4.w, ← Category.assoc, lift_snd, Category.assoc]
  have hlift {T : Over (Spec (.of R))} (x x' : T ⟶ X) (h : x ≫ e.hom ≫ q = x' ≫ e.hom ≫ q) :
      ∃ g : T ⟶ G.X, lift g x' ≫ act = x := by
    have h1 : (x ≫ e.hom) ≫ q = (x' ≫ e.hom) ≫ q := by rw [Category.assoc, Category.assoc, h]
    let w : T ⟶ D.X ⊗ specT R B := q4.lift (x ≫ e.hom) (x' ≫ e.hom) h1
    have w1 : w ≫ actB = x ≫ e.hom := q4.lift_fst _ _ _
    have w2 : w ≫ snd _ _ = x' ≫ e.hom := q4.lift_snd _ _ _
    have w3 : w = lift (w ≫ fst _ _) (x' ≫ e.hom) := by
      rw [← w2]
      exact (lift_comp_fst_snd w).symm
    refine ⟨(w ≫ fst _ _) ≫ i, ?_⟩
    have h2 := hpt (w ≫ fst _ _) (x' ≫ e.hom)
    rw [← w3, w1, hee] at h2
    exact (cancel_mono e.hom).mp h2.symm
  refine IsPullback.of_isLimit' ⟨hw⟩ (PullbackCone.IsLimit.mk _ (fun s ↦ lift (hlift s.fst s.snd s.condition).choose s.snd)
    (fun s ↦ (hlift s.fst s.snd s.condition).choose_spec) (fun s ↦ lift_snd _ _) fun s m h₁ h₂ ↦ ?_)
  have hm : m = lift (m ≫ fst _ _) s.snd := by
    rw [← h₂]
    exact (lift_comp_fst_snd m).symm
  have h3 : lift (m ≫ fst _ _) s.snd ≫ act = s.fst := by rw [← hm, h₁]
  rw [hm]
  congr 1
  exact hf.eq hact (h3.trans (hlift s.fst s.snd s.condition).choose_spec.symm)

end Piece

section Cover

variable {S : Scheme.{u}} {G : Grp (Over S)}

/-- A group of multiplicative type is diagonalizable over a disjoint union of affine schemes which covers the base. -/
theorem exists_affine_split_cover (hG : IsMultiplicativeType G) : ∃ (J : Type u) (R : J → CommRingCat.{u}) (k : ∀ i, Spec (R i) ⟶ S)
    (M : J → Type u) (_ : ∀ i, CommGroup (M i)), HasLocalSections (Over.mk (Sigma.desc k)) ∧
      ∀ i, IsSplitBy ((GroupScheme.baseChange (k i)).obj G) (M i) := by
  choose U S' f hs h1 h2 h3 M hM hsplit using hG
  have h' (s : S) (x : S' s) : ∃ V : (S' s).Opens, IsAffineOpen V ∧ x ∈ V := by
    obtain ⟨_, ⟨(V : (S' s).Opens), hV, rfl⟩, hxV, -⟩ := (S' s).isBasis_affineOpens.exists_subset_of_mem_open
      (Set.mem_univ x) isOpen_univ
    exact ⟨V, hV, hxV⟩
  choose V hV hxV using h'
  let J : Type u := Σ s : S, S' s
  let R (i : J) : CommRingCat.{u} := Γ(S' i.1, V i.1 i.2)
  let W (i : J) : Scheme.{u} := Spec (R i)
  let m (i : J) : W i ⟶ S' i.1 := (hV i.1 i.2).fromSpec
  let k (i : J) : W i ⟶ S := m i ≫ f i.1 ≫ (U i.1).ι
  let P : Over S := Over.mk (Sigma.desc fun s ↦ f s ≫ (U s).ι)
  have hP : HasLocalSections P := fun s ↦ ⟨U s, S' s, f s, Sigma.ι S' s, hs s, h1 s, h2 s, h3 s, Sigma.ι_desc _ _⟩
  let Q : Over P.left := Over.mk (Sigma.desc fun i : J ↦ m i ≫ Sigma.ι S' i.1 : ∐ W ⟶ ∐ S')
  have hQe : Etale Q.hom := IsZariskiLocalAtSource.sigmaDesc (P := @Etale) fun i ↦ inferInstance
  have hQs : Surjective Q.hom := ⟨fun y ↦ by
    obtain ⟨s, x, rfl⟩ : ∃ (s : S) (x : S' s), Sigma.ι S' s x = y := (sigmaOpenCover S').exists_eq y
    obtain ⟨w, hw⟩ : x ∈ Set.range (hV s x).fromSpec := by
      rw [IsAffineOpen.range_fromSpec]
      exact hxV s x
    let w' : W ⟨s, x⟩ := w
    refine ⟨Sigma.ι W ⟨s, x⟩ w', ?_⟩
    have e1 : Sigma.ι W ⟨s, x⟩ ≫ Q.hom = m ⟨s, x⟩ ≫ Sigma.ι S' s := Sigma.ι_desc _ _
    refine (Scheme.Hom.comp_apply _ _ _).symm.trans (congr($e1 w').trans ((Scheme.Hom.comp_apply _ _ _).trans ?_))
    exact congrArg (Sigma.ι S' s) hw⟩
  have hQ : HasLocalSections Q := hasLocalSections_of_flat
  refine ⟨J, R, k, fun i ↦ M i.1, fun i ↦ hM i.1, ?_, fun i ↦ IsSplitBy.of_comp (f := f i.1 ≫ (U i.1).ι) (hsplit i.1) (m i) rfl⟩
  have e : Sigma.desc k = Q.hom ≫ P.hom := by
    refine Sigma.hom_ext _ _ fun i ↦ ?_
    rw [Sigma.ι_desc]
    change _ = Sigma.ι W i ≫ (Sigma.desc fun i : J ↦ m i ≫ Sigma.ι S' i.1) ≫ Sigma.desc fun s ↦ f s ≫ (U s).ι
    rw [Sigma.ι_desc_assoc, Category.assoc, Sigma.ι_desc]
  change HasLocalSections (Over.mk (Sigma.desc k : ∐ W ⟶ S))
  rw [e]
  exact hP.trans hQ

variable {J : Type u} {W : J → Scheme.{u}} (k : ∀ i, W i ⟶ S)

/-- A scheme over a disjoint union is covered by open subschemes over the parts. -/
lemma exists_local_factor {Z : Over S} (a : Z ⟶ Over.mk (Sigma.desc k)) (z : Z.left) : ∃ (i : J) (V : Z.left.Opens)
    (c : Over.mk (V.ι ≫ Z.hom) ⟶ Over.mk (k i)), z ∈ V ∧ c.left ≫ Sigma.ι W i = V.ι ≫ a.left := by
  obtain ⟨i, y, hy⟩ : ∃ (i : J) (y : W i), Sigma.ι W i y = a.left z := (sigmaOpenCover W).exists_eq _
  let V : Z.left.Opens := a.left ⁻¹ᵁ (Sigma.ι W i).opensRange
  have hr : Set.range (V.ι ≫ a.left) ⊆ Set.range (Sigma.ι W i) := by
    rintro _ ⟨w, rfl⟩
    rw [Scheme.Hom.comp_apply]
    exact w.2
  let l : (V : Scheme.{u}) ⟶ W i := IsOpenImmersion.lift (Sigma.ι W i) (V.ι ≫ a.left) hr
  have hl : l ≫ Sigma.ι W i = V.ι ≫ a.left := IsOpenImmersion.lift_fac _ _ _
  refine ⟨i, V, Over.homMk l ?_, ⟨y, hy⟩, hl⟩
  have h1 : a.left ≫ Sigma.desc k = Z.hom := Over.w a
  change l ≫ k i = V.ι ≫ Z.hom
  rw [← h1, ← reassoc_of% hl, Sigma.ι_desc]

end Cover

section General

variable {S : Scheme.{u}} {G : Grp (Over S)} {X : Over S} {act : G.X ⊗ X ⟶ X}

/-- The base change of a free action is free. -/
lemma isFreeAct_actBase (hf : IsFreeAct act) (P : Over S) : IsFreeAct (actBase act P) := by
  intro Y a b hab
  let c : (Over.map P.hom).obj Y ⟶ P := Over.homMk Y.hom rfl
  obtain ⟨x, hx⟩ := (bijective_lpt (X := X) c).2 b
  obtain ⟨g, hg⟩ := (leftPoints G c).surjective a
  have h1 := lift_actBase act c g x
  rw [hg, hx] at h1
  have h2 : lpt c (lift g x ≫ act) = lpt c x := by rw [← h1, hx]; exact hab
  have h3 := hf _ _ ((bijective_lpt (X := X) c).1 h2)
  rw [← hg, h3]
  exact map_one (leftPoints G c)

set_option backward.isDefEq.respectTransparency.types false in
/-- The quotient over a covering. -/
theorem exists_quotient_over_cover (hG : IsMultiplicativeType G) (hact : IsAct act) (hf : IsFreeAct act) [IsAffineHom X.hom] :
    ∃ (P : Over S) (Y' : Over P.left) (q' : (Over.pullback P.hom).obj X ⟶ Y'), HasLocalSections P ∧ IsAffineHom Y'.hom ∧
      Flat q'.left ∧ Surjective q'.left ∧ IsAffineHom q'.left ∧
        (∀ ⦃Z : Over S⦄ (a : Z ⟶ P) (x x' : Z ⟶ X), qPt q' a x = qPt q' a x' → ∀ z : Z.left, ∃ (V : Z.left.Opens)
          (g : Over.mk (V.ι ≫ Z.hom) ⟶ G.X), z ∈ V ∧ lift g (Over.homMk V.ι ≫ x') ≫ act = Over.homMk V.ι ≫ x) ∧
        ∀ ⦃Z : Over S⦄ (a : Z ⟶ P) (g : Z ⟶ G.X) (x : Z ⟶ X), qPt q' a (lift g x ≫ act) = qPt q' a x := by
  obtain ⟨J, R, k, M, _, hP, hsplit⟩ := exists_affine_split_cover hG
  let W (i : J) : Scheme.{u} := Spec (R i)
  let Pi (i : J) : Over S := Over.mk (k i)
  let Xi (i : J) : Over (W i) := (Over.pullback (k i)).obj X
  have hXi (i : J) : IsAffine (Xi i).left := by
    have : IsAffineHom (pullback.snd X.hom (k i)) := inferInstance
    exact isAffine_of_isAffineHom (pullback.snd X.hom (k i))
  have hq (i : J) := exists_quotient_piece (hsplit i) (X := Xi i) (act := actBase act (Pi i)) (isAct_actBase hact (Pi i))
    (isFreeAct_actBase hf (Pi i))
  choose Yi qi hYi q1 q2 q3 q4 using hq
  let P : Over S := Over.mk (Sigma.desc k)
  -- the part of `X_P` over `W i`
  have hrw (i : J) : (pullback.fst ((Over.pullback P.hom).obj X).hom (Sigma.ι W i) ≫ pullback.fst X.hom P.hom) ≫ X.hom =
      pullback.snd ((Over.pullback P.hom).obj X).hom (Sigma.ι W i) ≫ k i := by
    have h1 : Sigma.ι W i ≫ P.hom = k i := Sigma.ι_desc _ _
    have h2 := pullback.condition (f := ((Over.pullback P.hom).obj X).hom) (g := Sigma.ι W i)
    rw [Category.assoc, pullback.condition, ← h1, ← Category.assoc, ← Category.assoc]
    exact congrArg (· ≫ P.hom) h2
  let r (i : J) : (Over.pullback (Sigma.ι W i)).obj ((Over.pullback P.hom).obj X) ⟶ Xi i :=
    Over.homMk (pullback.lift (pullback.fst ((Over.pullback P.hom).obj X).hom (Sigma.ι W i) ≫ pullback.fst X.hom P.hom)
      (pullback.snd ((Over.pullback P.hom).obj X).hom (Sigma.ι W i)) (hrw i)) (pullback.lift_snd _ _ _)
  have hr (i : J) : IsIso (r i).left := by
    have h1 : IsPullback (pullback.fst ((Over.pullback P.hom).obj X).hom (Sigma.ι W i) ≫ pullback.fst X.hom P.hom)
        (pullback.snd ((Over.pullback P.hom).obj X).hom (Sigma.ι W i)) X.hom (Sigma.ι W i ≫ P.hom) :=
      (IsPullback.of_hasPullback ((Over.pullback P.hom).obj X).hom (Sigma.ι W i)).paste_horiz
        (IsPullback.of_hasPullback X.hom P.hom)
    have e : Sigma.ι W i ≫ P.hom = k i := Sigma.ι_desc _ _
    rw [e] at h1
    have h2 : (r i).left = (h1.isoIsPullback _ _ (IsPullback.of_hasPullback X.hom (k i))).hom := by
      refine pullback.hom_ext ?_ ?_
      · rw [IsPullback.isoIsPullback_hom_fst]
        exact pullback.lift_fst _ _ _
      · rw [IsPullback.isoIsPullback_hom_snd]
        exact pullback.lift_snd _ _ _
    rw [h2]
    infer_instance
  let Y' : Over P.left := sigmaOver W Yi
  obtain ⟨q', hq'⟩ := (bijective_sigmaPart W Yi ((Over.pullback P.hom).obj X)).2 fun i ↦ r i ≫ qi i
  have hq'i (i : J) : sigmaPart q' i = r i ≫ qi i := congrFun hq' i
  have hprop (p : MorphismProperty Scheme.{u}) [p.RespectsIso] [IsZariskiLocalAtTarget p]
      [p.DescendsAlong (@Surjective ⊓ @Flat ⊓ @QuasiCompact)] (h : ∀ i, p (qi i).left) : p q'.left := by
    refine of_sigma W q' fun i ↦ ?_
    have e1 : (Over.pullback (Sigma.ι W i)).map q' = (r i ≫ qi i) ≫ (sigmaOverIso W Yi i).inv := by
      rw [← hq'i i, sigmaPart, Category.assoc, Iso.hom_inv_id, Category.comp_id]
    rw [e1]
    have hi : IsIso (sigmaOverIso W Yi i).inv.left := inferInstanceAs (IsIso ((Over.forget _).mapIso (sigmaOverIso W Yi i).symm).hom)
    change p (((r i).left ≫ (qi i).left) ≫ (sigmaOverIso W Yi i).inv.left)
    rw [MorphismProperty.cancel_right_of_respectsIso p, MorphismProperty.cancel_left_of_respectsIso p]
    exact h i
  -- the image in `Y'` of a point over `W i`
  have hval {Z : Over S} (a : Z ⟶ P) (i : J) (c : Z ⟶ Pi i) (hc : c.left ≫ Sigma.ι W i = a.left) (x : Z ⟶ X) :
      (qPt q' a x).left = (lpt c x ≫ qi i).left ≫ Sigma.ι (fun i ↦ (Yi i).left) i := by
    have hx : (lpt a x).left ≫ ((Over.pullback P.hom).obj X).hom = a.left := Over.w (lpt a x)
    let w : Z.left ⟶ pullback ((Over.pullback P.hom).obj X).hom (Sigma.ι W i) := pullback.lift (lpt a x).left c.left (by rw [hx, hc])
    have w1 : w ≫ pullback.fst ((Over.pullback P.hom).obj X).hom (Sigma.ι W i) = (lpt a x).left := pullback.lift_fst _ _ _
    have w2 : w ≫ pullback.snd ((Over.pullback P.hom).obj X).hom (Sigma.ι W i) = c.left := pullback.lift_snd _ _ _
    have w3 : w ≫ (r i).left = (lpt c x).left := by
      refine pullback.hom_ext ?_ ?_
      · have e1 : (r i).left ≫ pullback.fst X.hom (k i) =
          pullback.fst ((Over.pullback P.hom).obj X).hom (Sigma.ι W i) ≫ pullback.fst X.hom P.hom := pullback.lift_fst _ _ _
        refine (Category.assoc _ _ _).trans ((congrArg (w ≫ ·) e1).trans ?_)
        rw [← Category.assoc, w1]
        exact (lpt_left_fst a x).trans (lpt_left_fst c x).symm
      · have e1 : (r i).left ≫ pullback.snd X.hom (k i) = pullback.snd ((Over.pullback P.hom).obj X).hom (Sigma.ι W i) :=
          pullback.lift_snd _ _ _
        refine (Category.assoc _ _ _).trans ((congrArg (w ≫ ·) e1).trans (w2.trans ?_))
        exact (pullback.lift_snd _ _ _).symm
    have h1 := sigmaPart_left_ι q' i
    rw [hq'i i] at h1
    have h2 : (qPt q' a x).left = (lpt a x).left ≫ q'.left := rfl
    rw [h2, ← w1, Category.assoc, ← h1]
    change w ≫ ((r i).left ≫ (qi i).left) ≫ _ = ((lpt c x).left ≫ (qi i).left) ≫ _
    rw [← w3]
    simp only [Category.assoc]
  have hY'aff : IsAffineHom Y'.hom := by
    have : IsAffineHom (Limits.Sigma.map fun i ↦ (Yi i).hom) := IsZariskiLocalAtTarget.of_openCover (sigmaOpenCover W) fun i ↦ by
      have h := Scheme.isPullback_sigmaι_sigmaMap (fun i ↦ (Yi i).hom) i
      change IsAffineHom (pullback.snd (Limits.Sigma.map fun i ↦ (Yi i).hom) (Sigma.ι W i))
      rw [← MorphismProperty.cancel_left_of_respectsIso @IsAffineHom h.isoPullback.hom, h.isoPullback_hom_snd]
      have : IsAffine (W i) := inferInstanceAs (IsAffine (Spec (R i)))
      exact isAffineHom_of_isAffine (Yi i).hom
    exact this
  refine ⟨P, Y', q', hP, hY'aff, hprop @Flat q1, hprop @Surjective q2, hprop @IsAffineHom q3, fun Z a x x' hxx' z ↦ ?_, fun Z a g x ↦ ?_⟩
  · obtain ⟨i, V, c, hz, hc⟩ := exists_local_factor k a z
    let Z' : Over S := Over.mk (V.ι ≫ Z.hom)
    let m : Z' ⟶ Z := Over.homMk V.ι
    have hc' : c.left ≫ Sigma.ι W i = (m ≫ a).left := hc
    have h1 : qPt q' (m ≫ a) (m ≫ x) = qPt q' (m ≫ a) (m ≫ x') := by
      rw [qPt_comp q' a x m rfl, qPt_comp q' a x' m rfl, hxx']
    have h2 : lpt c (m ≫ x) ≫ qi i = lpt c (m ≫ x') ≫ qi i := by
      have h3 := congr(($h1).left)
      rw [hval (m ≫ a) i c hc', hval (m ≫ a) i c hc', cancel_mono] at h3
      exact Over.OverMorphism.ext h3
    let w := (q4 i).lift (lpt c (m ≫ x)) (lpt c (m ≫ x')) h2
    have w1 : w ≫ actBase act (Pi i) = lpt c (m ≫ x) := (q4 i).lift_fst _ _ _
    have w2 : w ≫ snd _ _ = lpt c (m ≫ x') := (q4 i).lift_snd _ _ _
    obtain ⟨g, hg⟩ := (leftPoints G c).surjective (w ≫ fst _ _)
    refine ⟨V, g, hz, (bijective_lpt (X := X) c).1 ?_⟩
    have h4 := lift_actBase act c g (m ≫ x')
    have h5 : lift (leftPoints G c g) (lpt c (m ≫ x')) = w := by
      rw [hg, ← w2]
      exact lift_comp_fst_snd w
    exact h4.symm.trans ((congrArg (· ≫ actBase act (Pi i)) h5).trans w1)
  · refine oPts_ext (Scheme.hom_ext_of_forall _ _ fun z ↦ ?_)
    obtain ⟨i, V, c, hz, hc⟩ := exists_local_factor k a z
    let Z' : Over S := Over.mk (V.ι ≫ Z.hom)
    let m : Z' ⟶ Z := Over.homMk V.ι
    have hc' : c.left ≫ Sigma.ι W i = (m ≫ a).left := hc
    refine ⟨V, hz, ?_⟩
    have e1 (y : Z ⟶ X) : V.ι ≫ (qPt q' a y).left = (qPt q' (m ≫ a) (m ≫ y)).left := by
      rw [qPt_comp q' a y m rfl]
      rfl
    have e2 : m ≫ lift g x ≫ act = lift (m ≫ g) (m ≫ x) ≫ act := by rw [← Category.assoc, comp_lift]
    rw [e1, e1, hval (m ≫ a) i c hc', hval (m ≫ a) i c hc', e2, ← lift_actBase act c (m ≫ g) (m ≫ x)]
    have h3 : (lift (leftPoints G c (m ≫ g)) (lpt c (m ≫ x)) ≫ actBase act (Pi i)) ≫ qi i = lpt c (m ≫ x) ≫ qi i := by
      have h4 := (q4 i).w
      refine (Category.assoc _ _ _).trans ((congrArg (lift (leftPoints G c (m ≫ g)) (lpt c (m ≫ x)) ≫ ·) h4).trans ?_)
      refine (Category.assoc _ _ _).symm.trans (congrArg (· ≫ qi i) ?_)
      exact lift_snd _ _
    exact congrArg (fun y : _ ⟶ Yi i ↦ y.left ≫ Sigma.ι (fun i ↦ (Yi i).left) i) h3

set_option backward.isDefEq.respectTransparency.types false in
/-- IX.2.3 a): let `G` be a group of multiplicative type over `S`, which acts freely on a scheme `X`, affine over `S`. There is a scheme
`Y`, affine over `S`, and an affine faithfully flat morphism `q : X ⟶ Y` whose kernel pair is `G × X ⇉ X`, `(g, x) ↦ g x, x`. So `Y` is
the quotient of `X` by `G`, for the family of faithfully flat and quasi-compact morphisms (`IsFpqcCoequalizer`). -/
theorem exists_quotient_of_isFreeAct (hG : IsMultiplicativeType G) (hact : IsAct act) (hf : IsFreeAct act) [IsAffineHom X.hom] :
    ∃ (Y : Over S) (q : X ⟶ Y), IsAffineHom Y.hom ∧ IsAffineHom q.left ∧ IsFpqcCoequalizer act (snd G.X X) q := by
  obtain ⟨P, Y', q', hP, hY', q1, q2, q3, hrel, hinv⟩ := exists_quotient_over_cover hG hact hf
  have i3 : QuasiCompact q'.left := inferInstance
  have hloc {Z : Over S} (b : Z ⟶ P) {x x' : Z ⟶ X} (h : ∀ z : Z.left, ∃ (V : Z.left.Opens) (g : Over.mk (V.ι ≫ Z.hom) ⟶ G.X),
      z ∈ V ∧ lift g (Over.homMk V.ι ≫ x') ≫ act = Over.homMk V.ι ≫ x) : qPt q' b x = qPt q' b x' := by
    refine oPts_ext (Scheme.hom_ext_of_forall _ _ fun z ↦ ?_)
    obtain ⟨V, g, hz, hg⟩ := h z
    refine ⟨V, hz, ?_⟩
    let m : Over.mk (V.ι ≫ Z.hom) ⟶ Z := Over.homMk V.ι
    have e1 (y : Z ⟶ X) : V.ι ≫ (qPt q' b y).left = (qPt q' (m ≫ b) (m ≫ y)).left := by
      rw [qPt_comp q' b y m rfl]
      rfl
    have hg' : lift g (m ≫ x') ≫ act = m ≫ x := hg
    rw [e1, e1, ← hg', hinv]
  obtain ⟨Y, e, q, hY, hqe⟩ := exists_over_quotient hP q' fun Z a b x x' hxx' ↦ hloc b (hrel a x x' hxx')
  have hqq : (Over.pullback P.hom).map q = q' ≫ e.inv := by rw [Iso.eq_comp_inv, hqe]
  have he : IsIso e.inv.left := inferInstanceAs (IsIso ((Over.forget _).mapIso e.symm).hom)
  have hp (p : MorphismProperty Scheme.{u}) [p.RespectsIso] (h : p q'.left) : p ((Over.pullback P.hom).map q).left := by
    rw [hqq]
    exact (MorphismProperty.cancel_right_of_respectsIso p q'.left e.inv.left).mpr h
  -- equality in `Y`
  have hqx {Z : Over S} (a : Z ⟶ P) (x x' : Z ⟶ X) : x ≫ q = x' ≫ q ↔ qPt q' a x = qPt q' a x' := by
    have h1 (y : Z ⟶ X) : ptsO e a (y ≫ q) = qPt q' a y := by
      rw [ptsO_apply, ← lpt_map, hqq, Category.assoc, Category.assoc, e.inv_hom_id, Category.comp_id]
      rfl
    rw [← h1, ← h1, (ptsO e a).injective.eq_iff]
  have hw : act ≫ q = snd G.X X ≫ q := hom_ext_of_cover hP fun Z m a ↦ by
    rw [← Category.assoc, ← Category.assoc, hqx a]
    have h1 := hinv a (m ≫ fst _ _) (m ≫ snd _ _)
    rw [lift_comp_fst_snd] at h1
    exact h1
  -- the lifting property
  have hlift {T : Over S} (x x' : T ⟶ X) (h : x ≫ q = x' ≫ q) : ∃ g : T ⟶ G.X, lift g x' ≫ act = x := by
    let R : Sieve T :=
      { arrows := fun Z f ↦ ∃ g : Z ⟶ G.X, lift g (f ≫ x') ≫ act = f ≫ x
        downward_closed := fun {Z Z'} f hf m ↦ by
          obtain ⟨g, hg⟩ := hf
          refine ⟨m ≫ g, ?_⟩
          have e1 : lift (m ≫ g) ((m ≫ f) ≫ x') = m ≫ lift g (f ≫ x') := by rw [comp_lift, Category.assoc]
          rw [e1, Category.assoc, hg, Category.assoc] }
    have hR : R ∈ SGA.SGA1.ExposeXI.fpqc S T := by
      let R₀ : Sieve T := (Sieve.generate (Presieve.singleton (toUnit P))).pullback (toUnit T)
      have hR₀ : R₀ ∈ SGA.SGA1.ExposeXI.fpqc S T := GrothendieckTopology.pullback_stable _ _ hP.generate_mem
      refine GrothendieckTopology.transitive _ hR₀ R fun Z f hf ↦ ?_
      obtain ⟨A, a, _, ⟨rfl⟩, -⟩ := hf
      have h1 : qPt q' a (f ≫ x) = qPt q' a (f ≫ x') := (hqx a _ _).mp (by rw [Category.assoc, Category.assoc, h])
      have h2 := hrel a _ _ h1
      choose V g hz hg using h2
      rw [GrothendieckTopology.mem_over_iff]
      let 𝒰 : Z.left.OpenCover := Scheme.openCoverOfIsOpenCover Z.left V (top_unique fun z _ ↦
        TopologicalSpace.Opens.mem_iSup.mpr ⟨z, hz z⟩)
      refine SGA.SGA1.ExposeXI.mem_fpqcTopology_of_openCover _ 𝒰 (fun z ↦ 𝒰.X z) (fun z ↦ 𝟙 _)
        (fun z ↦ ⟨⟨inferInstance, inferInstance⟩, inferInstance⟩) fun (z : Z.left) ↦ ?_
      rw [Sieve.overEquiv_iff]
      have hmem : R ((Over.homMk (V z).ι : Over.mk ((V z).ι ≫ Z.hom) ⟶ Z) ≫ f) := by
        refine ⟨g z, ?_⟩
        rw [Category.assoc, Category.assoc]
        exact hg z
      let j : Over.mk ((𝟙 (𝒰.X z) ≫ 𝒰.f z) ≫ Z.hom) ⟶ Over.mk ((V z).ι ≫ Z.hom) := Over.homMk (𝟙 _) (by
        change 𝟙 _ ≫ (V z).ι ≫ Z.hom = (𝟙 (𝒰.X z) ≫ 𝒰.f z) ≫ Z.hom
        rw [Category.id_comp, Category.id_comp]
        rfl)
      have h3 := R.downward_closed hmem j
      rw [← Category.assoc] at h3
      exact h3
    let fam : Presieve.FamilyOfElements (yoneda.obj G.X) R.arrows := fun Z f hf ↦ hf.choose
    have hfam : fam.Compatible := (Presieve.compatible_iff_sieveCompatible fam).mpr fun Z Z' f m hf ↦ by
      have h1 := hf.choose_spec
      have h2 := (R.downward_closed hf m).choose_spec
      refine IsFreeAct.eq ‹IsFreeAct act› hact (x := (m ≫ f) ≫ x') ?_
      refine h2.trans ?_
      have e1 : lift (m ≫ hf.choose) ((m ≫ f) ≫ x') = m ≫ lift hf.choose (f ≫ x') := by rw [comp_lift, Category.assoc]
      change (m ≫ f) ≫ x = lift (m ≫ hf.choose) ((m ≫ f) ≫ x') ≫ act
      rw [e1, Category.assoc, Category.assoc]
      exact congrArg (m ≫ ·) h1.symm
    obtain ⟨g, hg, -⟩ := SGA.SGA3.ExposeX.isSheaf_yoneda G.X R hR fam hfam
    refine ⟨g, (SGA.SGA3.ExposeX.isSheaf_yoneda X R hR).isSeparatedFor.ext fun Z f hf ↦ ?_⟩
    have h1 : f ≫ g = hf.choose := hg f hf
    change f ≫ lift g x' ≫ act = f ≫ x
    rw [← Category.assoc, comp_lift, h1]
    exact hf.choose_spec
  refine ⟨Y, q, hY, of_hasLocalSections hP q (hp @IsAffineHom q3), of_hasLocalSections hP q (hp @Flat q1), ?_,
    of_hasLocalSections hP q (hp @Surjective q2), ?_⟩
  · have : IsAffineHom q.left := of_hasLocalSections hP q (hp @IsAffineHom q3)
    infer_instance
  · refine IsPullback.of_isLimit' ⟨hw⟩ (PullbackCone.IsLimit.mk _ (fun s ↦ lift (hlift s.fst s.snd s.condition).choose s.snd)
      (fun s ↦ (hlift s.fst s.snd s.condition).choose_spec) (fun s ↦ lift_snd _ _) fun s m h₁ h₂ ↦ ?_)
    have hm : m = lift (m ≫ fst _ _) s.snd := by
      rw [← h₂]
      exact (lift_comp_fst_snd m).symm
    have h3 : lift (m ≫ fst _ _) s.snd ≫ act = s.fst := by rw [← hm, h₁]
    rw [hm]
    congr 1
    exact hf.eq hact (h3.trans (hlift s.fst s.snd s.condition).choose_spec.symm)

end General

section Corollaries

variable {S : Scheme.{u}} {G : Grp (Over S)} {X : Over S} {act : G.X ⊗ X ⟶ X}

/-- The graph of an equivalence relation with a separated quotient is closed. -/
lemma isClosedImmersion_of_isPullback {Q X Y : Over S} {d₀ d₁ : Q ⟶ X} {q : X ⟶ Y} [IsSeparated Y.hom] (h : IsPullback d₀ d₁ q q) :
    IsClosedImmersion (lift d₀ d₁).left := by
  have h1 : IsPullback (lift d₀ d₁) (d₀ ≫ q) (q ⊗ₘ q) (lift (𝟙 Y) (𝟙 Y)) := by
    have hw : lift d₀ d₁ ≫ (q ⊗ₘ q) = (d₀ ≫ q) ≫ lift (𝟙 Y) (𝟙 Y) := by
      rw [lift_map, comp_lift, Category.comp_id, h.w]
    refine IsPullback.of_isLimit' ⟨hw⟩ (PullbackCone.IsLimit.mk _ (fun s ↦ h.lift (s.fst ≫ fst _ _) (s.fst ≫ snd _ _) ?_)
      (fun s ↦ ?_) (fun s ↦ ?_) fun s m h₁ h₂ ↦ ?_)
    · have e1 := congrArg (· ≫ fst Y Y) s.condition
      have e2 := congrArg (· ≫ snd Y Y) s.condition
      simp only [Category.assoc, tensorHom_fst, tensorHom_snd, lift_fst, lift_snd, Category.comp_id] at e1 e2
      rw [Category.assoc, Category.assoc, e1, e2]
    · rw [comp_lift, IsPullback.lift_fst, IsPullback.lift_snd]
      exact lift_comp_fst_snd s.fst
    · have e1 := congrArg (· ≫ fst Y Y) s.condition
      simp only [Category.assoc, tensorHom_fst, lift_fst, Category.comp_id] at e1
      rw [← Category.assoc, IsPullback.lift_fst, Category.assoc, e1]
    · refine h.hom_ext ?_ ?_
      · rw [IsPullback.lift_fst, ← h₁, Category.assoc, lift_fst]
      · rw [IsPullback.lift_snd, ← h₁, Category.assoc, lift_snd]
  have h2 : IsClosedImmersion (lift (𝟙 Y) (𝟙 Y)).left := inferInstanceAs (IsClosedImmersion (pullback.diagonal Y.hom))
  exact MorphismProperty.of_isPullback (P := @IsClosedImmersion) (h1.map (Over.forget S)).flip h2

/-- IX.2.4, first assertion: under the conditions of 2.3, the graph morphism `G × X ⟶ X × X` is a closed immersion. -/
theorem isClosedImmersion_graph (hG : IsMultiplicativeType G) (hact : IsAct act) (hf : IsFreeAct act) [IsAffineHom X.hom] :
    IsClosedImmersion (lift act (snd G.X X)).left := by
  obtain ⟨Y, q, hY, -, hq⟩ := exists_quotient_of_isFreeAct hG hact hf
  exact isClosedImmersion_of_isPullback hq.isPullback

/-- IX.2.4, second assertion: under the conditions of 2.3, for every section `σ` of `X`, the morphism `G ⟶ X`, `g ↦ g σ`, is a closed
immersion. -/
theorem isClosedImmersion_orbit (hG : IsMultiplicativeType G) (hact : IsAct act) (hf : IsFreeAct act) [IsAffineHom X.hom]
    (σ : 𝟙_ (Over S) ⟶ X) : IsClosedImmersion (lift (𝟙 G.X) (toUnit G.X ≫ σ) ≫ act).left := by
  have h1 := isClosedImmersion_graph hG hact hf
  have h2 : IsPullback (lift (𝟙 G.X) (toUnit G.X ≫ σ) ≫ act) (lift (𝟙 G.X) (toUnit G.X ≫ σ)) (lift (𝟙 X) (toUnit X ≫ σ))
      (lift act (snd G.X X)) := by
    have hw : (lift (𝟙 G.X) (toUnit G.X ≫ σ) ≫ act) ≫ lift (𝟙 X) (toUnit X ≫ σ) =
        lift (𝟙 G.X) (toUnit G.X ≫ σ) ≫ lift act (snd G.X X) := by
      rw [comp_lift, comp_lift, Category.comp_id, lift_snd, ← Category.assoc, toUnit_unique (_ ≫ toUnit X) (toUnit G.X)]
    refine IsPullback.of_isLimit' ⟨hw⟩ (PullbackCone.IsLimit.mk _ (fun s ↦ s.snd ≫ fst G.X X) (fun s ↦ ?_) (fun s ↦ ?_)
      fun s m h₁ h₂ ↦ ?_)
    all_goals
      have e1 := congrArg (· ≫ fst X X) s.condition
      have e2 := congrArg (· ≫ snd X X) s.condition
      simp only [Category.assoc, lift_fst, lift_snd, Category.comp_id] at e1 e2
      have e3 : lift (s.snd ≫ fst G.X X) (toUnit _ ≫ σ) = s.snd := by
        have e4 : s.fst ≫ toUnit X ≫ σ = toUnit _ ≫ σ := by
          rw [← Category.assoc, toUnit_unique (s.fst ≫ toUnit X) (toUnit _)]
        rw [← e4, e2]
        exact lift_comp_fst_snd s.snd
      have e5 : (s.snd ≫ fst G.X X) ≫ lift (𝟙 G.X) (toUnit G.X ≫ σ) = s.snd := by
        rw [comp_lift, Category.comp_id, ← Category.assoc _ (toUnit G.X), toUnit_unique (_ ≫ toUnit G.X) (toUnit _), e3]
    · rw [← Category.assoc, e5, e1]
    · exact e5
    · rw [← h₂, Category.assoc, lift_fst, Category.comp_id]
  exact MorphismProperty.of_isPullback (P := @IsClosedImmersion) (h2.map (Over.forget S)).flip h1

/-- The right translations by the points of a subgroup. -/
noncomputable def translationAct {H : Grp (Over S)} (u : G ⟶ H) : G.X ⊗ H.X ⟶ H.X := snd G.X H.X * (fst G.X H.X ≫ u.hom.hom)

lemma lift_translationAct {H : Grp (Over S)} (u : G ⟶ H) {T : Over S} (g : T ⟶ G.X) (x : T ⟶ H.X) :
    lift g x ≫ translationAct u = x * (g ≫ u.hom.hom) := by
  rw [translationAct, MonObj.comp_mul, lift_snd, lift_fst_assoc]

/-- IX.2.5: let `u : G ⟶ H` be a monomorphism of group schemes over `S`, with `G` of multiplicative type and `H` affine over `S`. Then `u`
is a closed immersion, the quotient `Y = H / G` exists (for the family of faithfully flat and quasi-compact morphisms) and is affine over
`S`, and `G × H ⟶ H ×_Y H`, `(g, h) ↦ (h u(g), h)`, is an isomorphism: `H` is a torsor under `G` over `Y`. -/
theorem exists_quotient_of_mono_affine (hG : IsMultiplicativeType G) {H : Grp (Over S)} [IsAffineHom H.X.hom] (u : G ⟶ H)
    [Mono u.hom.hom] : IsClosedImmersion u.hom.hom.left ∧ ∃ (Y : Over S) (q : H.X ⟶ Y), IsAffineHom Y.hom ∧ IsAffineHom q.left ∧
      IsFpqcCoequalizer (translationAct u) (snd G.X H.X) q := by
  have hc := hG.isCommMonObj
  have hact : IsAct (translationAct u) := by
    constructor
    · intro T x
      rw [lift_translationAct, MonObj.one_comp, _root_.mul_one]
    · intro T g g' x
      rw [lift_translationAct, lift_translationAct, lift_translationAct, MonObj.mul_comp, _root_.mul_assoc, ← MonObj.mul_comp,
        ← MonObj.mul_comp, _root_.mul_comm g' g]
  have hf : IsFreeAct (translationAct u) := by
    intro T g x hx
    rw [lift_translationAct, mul_eq_left] at hx
    rw [← cancel_mono u.hom.hom, hx, MonObj.one_comp]
  refine ⟨?_, exists_quotient_of_isFreeAct hG hact hf⟩
  have h1 := isClosedImmersion_orbit hG hact hf η[H.X]
  have h2 : lift (𝟙 G.X) (toUnit G.X ≫ η[H.X]) ≫ translationAct u = u.hom.hom := by
    rw [lift_translationAct, Category.id_comp]
    exact _root_.one_mul _
  rwa [h2] at h1

end Corollaries

end SGA.SGA3.ExposeIX
