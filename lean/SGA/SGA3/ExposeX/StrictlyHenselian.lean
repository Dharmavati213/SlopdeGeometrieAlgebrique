/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA3.ExposeX.Characters
import SGA.SGA3.ExposeX.ClassificationPrincipal
import SGA.SGA3.ExposeX.CompleteLocal
import SGA.SGA3.ExposeX.FiniteStrictlyHenselian
import SGA.SGA3.ExposeIX.RigiditySeparated

/-!
# SGA 3, Exposé X, 4.6 (i): strictly henselian local rings

* `exists_hom_of_independent`: a homomorphism over a covering `P` whose values do not depend on the map to `P` comes from a homomorphism.
* `isDiagonalizable_of_isStrictlyHenselian`: over a strictly henselian local ring, every group of multiplicative type and of finite type
  is diagonalizable.

SGA reduces to complete local rings. Our proof: `H` is isomorphic to `D(M)` over some flat local extension `P`. Over the schemes `Z` with two
maps to `P` we get two isomorphisms of `H_Z` with `D(M)`. They agree on the kernels of `x ↦ x ^ n`, because these kernels are
diagonalizable over the base (`isDiagonalizable_of_isFinite`). So they agree (IX 4.8), and the isomorphism descends.
-/

set_option backward.isDefEq.respectTransparency.types false

universe u

open CategoryTheory Limits Opposite AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
open MonObj SGA.SGA3.ExposeVIII SGA.SGA3.ExposeIX GroupScheme IsLocalRing

namespace SGA.SGA3.ExposeX

section Descent

variable {S : Scheme.{u}} {H G : Grp (Over S)} {P : Over S}

/-- A faithfully flat and quasi-compact morphism has sections locally for the fpqc topology. -/
lemma hasLocalSections_of_fpqc [Flat P.hom] [Surjective P.hom] [QuasiCompact P.hom] : HasLocalSections P := fun s ↦ by
  let j : P.left ⟶ ((⊤ : S.Opens) : Scheme.{u}) := P.hom ≫ (Scheme.topIso S).inv
  refine ⟨⊤, P.left, j, 𝟙 _, trivial, inferInstance, inferInstance, inferInstance, ?_⟩
  simp [j]

/-- A homomorphism over a covering `P` whose values do not depend on the map to `P` comes from a homomorphism over the base. -/
theorem exists_hom_of_independent [Flat P.hom] [Surjective P.hom] [QuasiCompact P.hom] (u' : HomSections H G P)
    (hind : ∀ ⦃Z : Over S⦄ (a b : Z ⟶ P) (x : Z ⟶ H.X), u'.app a x = u'.app b x) :
    ∃ u : H ⟶ G, ∀ ⦃Z : Over S⦄ (a : Z ⟶ P) (x : Z ⟶ H.X), x ≫ u.hom.hom = u'.app a x := by
  have hP : HasLocalSections P := hasLocalSections_of_fpqc
  let 𝓡 := Sieve.generate (Presieve.singleton (toUnit P))
  have hfac {T : Over S} (f : T ⟶ 𝟙_ _) (hf : 𝓡 f) : Nonempty (T ⟶ P) := by
    obtain ⟨_, k, _, ⟨⟩, _⟩ := hf
    exact ⟨k⟩
  obtain ⟨w, hw⟩ := HomSections.exists_glue (H := H) (G := G) 𝓡 hP.generate_mem (fun T f hf ↦ u'.res (hfac f hf).some)
    fun T T' f hf g ↦ HomSections.ext_app fun Z a x ↦ hind _ _ x
  refine ⟨homOfSections w, fun Z a x ↦ ?_⟩
  rw [comp_homOfSections]
  have hR : 𝓡 (toUnit Z) := ⟨P, a, toUnit P, ⟨⟩, toUnit_unique _ _⟩
  have h5 := congrArg (fun z : HomSections H G Z ↦ z.app (𝟙 _) x) (hw _ hR)
  simp only [HomSections.res_app, Category.id_comp] at h5
  exact h5.trans (hind _ _ _)

end Descent

section Independent

variable {S : Scheme.{u}} {H : Grp (Over S)} {P : Over S} {M : Type u} [CommGroup M]
  (e : (GroupScheme.baseChange P.hom).obj H ≅ Grp.mk (diagonalizableGroup P.left M))

/-- The isomorphism `H_P ≅ D(M)`, as a homomorphism from `H` to `D_S(M)` over `P`. -/
noncomputable def splitSection : HomSections H (Grp.mk (diagonalizableGroup S M)) P :=
  HomSections.mk' (fun Z a x ↦ (diagonalizableGroupPoints Z).symm (pointCharEquiv e a x))
    (fun Z a x y ↦ by rw [map_mul, map_mul])
    (fun Z Z' a k x ↦ by
      refine (diagonalizableGroupPoints Z').injective ?_
      rw [MulEquiv.apply_symm_apply, pointCharEquiv_comp, diagonalizableGroupPoints_comp, MulEquiv.apply_symm_apply])

lemma splitSection_app {Z : Over S} (a : Z ⟶ P) (x : Z ⟶ H.X) :
    (splitSection e).app a x = (diagonalizableGroupPoints Z).symm (pointCharEquiv e a x) := rfl

variable [ConnectedSpace S] [ConnectedSpace P.left]

/-- If `N` is diagonalizable, the characters of `N` over a connected scheme `P` do not depend on the map to `P`. -/
lemma chars_app_eq {N : Grp (Over S)} (hN : IsDiagonalizable N) (χ : Chars N P) {Z : Over S} (a b : Z ⟶ P) (x : Z ⟶ N.X) :
    χ.app a x = χ.app b x := by
  have hN' : IsDiagonalizable ((GroupScheme.baseChange (𝟙_ (Over S)).hom).obj N) := hN.baseChange _
  have : ConnectedSpace (𝟙_ (Over S)).left := ‹ConnectedSpace S›
  obtain ⟨θ, rfl⟩ := (bijective_res_chars (H := N) hN' (𝟙 _) (toUnit P)).2 χ
  rw [Chars.res_app, Chars.res_app, toUnit_unique (a ≫ toUnit P) (b ≫ toUnit P)]

/-- If `i : N ⟶ H` is a homomorphism from a diagonalizable group, the value of the isomorphism `H_P ≅ D(M)` at the points of `N` does not
depend on the map to `P`. -/
lemma splitSection_app_eq {N : Grp (Over S)} (hN : IsDiagonalizable N) (i : N ⟶ H) {Z : Over S} (a b : Z ⟶ P) (x : Z ⟶ N.X) :
    (splitSection e).app a (x ≫ i.hom.hom) = (splitSection e).app b (x ≫ i.hom.hom) := by
  rw [splitSection_app, splitSection_app]
  refine congrArg _ (MonoidHom.ext fun m ↦ ?_)
  let χ : Chars N P := Chars.mk' (fun Z a x ↦ pointCharEquiv e a (x ≫ i.hom.hom) m)
    (fun Z a x y ↦ by rw [MonObj.mul_comp, map_mul]; rfl)
    (fun Z Z' a k x ↦ by rw [Category.assoc, pointCharEquiv_comp]; rfl)
  exact chars_app_eq hN χ a b x

omit [ConnectedSpace S] in
/-- Two homomorphisms over `P` which agree at the points of finite order are equal. -/
lemma sections_ext_of_powerTorsion {G : Grp (Over S)} {Z : Over S} (hH : IsMultiplicativeType H) [LocallyOfFiniteType H.X.hom]
    (u v : HomSections H G Z)
    (h : ∀ n : ℕ, 0 < n → ∀ ⦃T : Over S⦄ (t : T ⟶ Z) (x : T ⟶ H.X), x ^ n = 1 → u.app t x = v.app t x) : u = v := by
  have hft : LocallyOfFiniteType ((GroupScheme.baseChange Z.hom).obj H).X.hom := inferInstanceAs (LocallyOfFiniteType (pullback.snd H.X.hom _))
  have h1 : homOfSectionsOver u = homOfSectionsOver v := by
    refine hom_ext_of_powerTorsion (hH.baseChange Z.hom) _ _ fun n hn T x hx ↦ ?_
    refine (GroupScheme.pointsMulEquiv Z.hom G.X T).injective ?_
    refine (comp_homOfSectionsOver u x).trans (Eq.trans ?_ (comp_homOfSectionsOver v x).symm)
    refine h n hn (mapHom T) _ ?_
    exact (map_pow (GroupScheme.pointsMulEquiv Z.hom H.X T) x n).symm.trans
      ((congrArg (GroupScheme.pointsMulEquiv Z.hom H.X T) hx).trans (map_one (GroupScheme.pointsMulEquiv Z.hom H.X T)))
  refine HomSections.ext_app fun T t x ↦ ?_
  have h2 := congrArg (fun w : (GroupScheme.baseChange Z.hom).obj H ⟶ (GroupScheme.baseChange Z.hom).obj G ↦
    GroupScheme.pointsMulEquiv Z.hom G.X (overLeft t) (leftPoints H t x ≫ w.hom.hom)) h1
  have h3 := (comp_homOfSectionsOver u (leftPoints H t x)).symm.trans (h2.trans (comp_homOfSectionsOver v (leftPoints H t x)))
  have h4 : GroupScheme.pointsMulEquiv Z.hom H.X (overLeft t) (leftPoints H t x) = (overLeftIso t).hom ≫ x := MulEquiv.apply_symm_apply _ _
  have h5 : (mapHom (overLeft t) : (Over.map Z.hom).obj (overLeft t) ⟶ Z) = (overLeftIso t).hom ≫ t :=
    Over.OverMorphism.ext (Category.id_comp _).symm
  have h6 : u.app ((overLeftIso t).hom ≫ t) ((overLeftIso t).hom ≫ x) = v.app ((overLeftIso t).hom ≫ t) ((overLeftIso t).hom ≫ x) := by
    rw [← h4, ← h5]
    exact h3
  rw [HomSections.app_comp, HomSections.app_comp] at h6
  exact (cancel_epi _).mp h6

include e in
/-- Let `S` and `P` be connected, `P ⟶ S` faithfully flat and quasi-compact, and `H` a group of multiplicative type and of finite type over `S`
which is isomorphic to `D(M)` over `P`. If the kernels of `x ↦ x ^ n` on `H` are diagonalizable for all `n > 0`, then `H` is isomorphic to
`D(M)`. -/
theorem isSplitBy_of_torsion [Flat P.hom] [Surjective P.hom] [QuasiCompact P.hom] (hH : IsMultiplicativeType H)
    [LocallyOfFiniteType H.X.hom] (hker : ∀ n : ℕ, 0 < n → ∃ (N : Grp (Over S)) (i : N ⟶ H), IsDiagonalizable N ∧
      ∀ ⦃T : Over S⦄ (x : T ⟶ H.X), x ^ n = 1 → ∃ y : T ⟶ N.X, y ≫ i.hom.hom = x) : IsSplitBy H M := by
  let D : Grp (Over S) := Grp.mk (diagonalizableGroup S M)
  have hind ⦃Z : Over S⦄ (a b : Z ⟶ P) (x : Z ⟶ H.X) : (splitSection e).app a x = (splitSection e).app b x := by
    have h1 : (splitSection e).res a = (splitSection e).res b := sections_ext_of_powerTorsion hH _ _ fun n hn T t z hz ↦ by
      obtain ⟨N, i, hN, hi⟩ := hker n hn
      obtain ⟨y, rfl⟩ := hi z hz
      rw [HomSections.res_app, HomSections.res_app]
      exact splitSection_app_eq e hN i _ _ y
    have h2 := congrArg (fun w : HomSections H D Z ↦ w.app (𝟙 Z) x) h1
    simp only [HomSections.res_app, Category.id_comp] at h2
    exact h2
  obtain ⟨u, hu⟩ := exists_hom_of_independent (splitSection e) hind
  -- `u` is an isomorphism over `P`
  let e' : (GroupScheme.baseChange P.hom).obj H ≅ (GroupScheme.baseChange P.hom).obj D := e ≪≫ (baseChangeDiagonalizableGroupIso P.hom).symm
  have hmap : (GroupScheme.baseChange P.hom).map u = e'.hom := by
    refine baseChange_map_eq_of_app u e'.hom fun Z t x ↦ ?_
    rw [hu t x, splitSection_app]
    let z : Z ⟶ D.X := (leftPoints D t).symm (leftPoints H t x ≫ e'.hom.hom.hom)
    change (diagonalizableGroupPoints Z).symm (pointCharEquiv e t x) = z
    refine (diagonalizableGroupPoints Z).injective ?_
    rw [MulEquiv.apply_symm_apply, ← pointCharEquiv_baseChange t z]
    change diagonalizableGroupPoints (overLeft t) (leftPoints H t x ≫ e.hom.hom.hom) =
      diagonalizableGroupPoints (overLeft t) (leftPoints D t z ≫ (baseChangeDiagonalizableGroupIso P.hom).hom.hom.hom)
    refine congrArg _ ?_
    have h1 : leftPoints D t z = leftPoints H t x ≫ e'.hom.hom.hom := MulEquiv.apply_symm_apply _ _
    have h2 : e'.hom ≫ (baseChangeDiagonalizableGroupIso P.hom).hom = e.hom := by simp [e']
    rw [h1, ← h2]
    exact (Category.assoc _ _ _).symm
  have hiso : IsIso ((GroupScheme.baseChange P.hom).map u) := by rw [hmap]; infer_instance
  have := isIso_of_baseChange P.hom u
  exact ⟨asIso u⟩

end Independent

section Theorem

/-- The spectrum of a local ring is connected. -/
lemma connectedSpace_spec_of_isLocalRing (R : CommRingCat.{u}) [IsLocalRing R] : ConnectedSpace (Spec R) := by
  have h1 : PreconnectedSpace (Spec R) := preconnectedSpace_iff_clopen.mpr fun Z hZ ↦ by
    by_cases h : (closedPoint R : Spec R) ∈ Z
    · exact Or.inr (eq_univ_of_isClopen (R := R) hZ h)
    · left
      have h2 : Zᶜ = Set.univ := eq_univ_of_isClopen (R := R) hZ.compl h
      rwa [Set.compl_univ_iff] at h2
  exact { toNonempty := ⟨closedPoint R⟩ }

variable {A : Type u} [CommRing A] [IsStrictlyHenselian A]

/-- X.4.6 (i) for a strictly henselian local ring `A`: every group of multiplicative type and of finite type over `Spec A` is diagonalizable.
(SGA: over any henselian local ring, every such group is isotrivial.) -/
theorem isDiagonalizable_of_isStrictlyHenselian {H : Grp (Over (Spec (.of A)))} (hH : IsMultiplicativeType H)
    [LocallyOfFiniteType H.X.hom] : IsDiagonalizable H := by
  let c : Spec (.of A) := closedPoint A
  obtain ⟨U, S', f, hc, h1, h2, h3, M, _, hM⟩ := hH c
  obtain ⟨s', hs'⟩ := f.surjective ⟨c, hc⟩
  -- the local scheme of a point over the closed point
  let P : Over (Spec (.of A)) := Over.mk (S'.fromSpecStalk s' ≫ f ≫ U.ι)
  have hfl : Flat P.hom := inferInstanceAs (Flat (S'.fromSpecStalk s' ≫ f ≫ U.ι))
  have hqc : QuasiCompact P.hom := inferInstanceAs (QuasiCompact (S'.fromSpecStalk s' ≫ f ≫ U.ι))
  have hcl : P.hom (closedPoint (S'.presheaf.stalk s')) = c := by
    change (S'.fromSpecStalk s' ≫ f ≫ U.ι) (closedPoint (S'.presheaf.stalk s')) = c
    rw [Scheme.Hom.comp_apply, Scheme.Hom.comp_apply, S'.fromSpecStalk_closedPoint, hs']
    rfl
  have hsu : Surjective P.hom := ⟨fun x ↦ by
    have hx : x ⤳ P.hom (closedPoint (S'.presheaf.stalk s')) := by
      rw [hcl]
      exact specializes_closedPoint (R := A) x
    obtain ⟨y, -, hy⟩ := Flat.generalizingMap P.hom hx
    exact ⟨y, hy⟩⟩
  have hM' : IsSplitBy ((GroupScheme.baseChange P.hom).obj H) M := IsSplitBy.of_comp hM (S'.fromSpecStalk s') rfl
  obtain ⟨e⟩ := hM'
  have : ConnectedSpace P.left := connectedSpace_spec_of_isLocalRing (S'.presheaf.stalk s')
  have : ConnectedSpace (Spec (.of A)) := connectedSpace_spec_of_isLocalRing (.of A)
  have := hH.isCommMonObj
  refine (isSplitBy_of_torsion e hH fun n hn ↦ ?_).isDiagonalizable
  obtain ⟨N, i, hN⟩ := exists_isKernel (powHom H n)
  have hN' : IsPullback i.hom.hom (toUnit N.X) ((𝟙 H.X) ^ n) η[H.X] := by
    rw [← powHom_hom_hom]
    exact hN
  have hfin : IsFinite N.X.hom := hH.isFinite_of_isPullback_pow hn hN'
  refine ⟨N, i, isDiagonalizable_of_isFinite (hH.of_isPullback_pow hN'), fun T x hx ↦ hN.exists_fac x ?_⟩
  rw [powHom_hom_hom, MonObj.comp_pow, Category.comp_id]
  exact hx

end Theorem

end SGA.SGA3.ExposeX
