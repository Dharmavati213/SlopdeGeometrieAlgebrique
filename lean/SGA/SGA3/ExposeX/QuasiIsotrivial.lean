/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.EtaleNbhdSpreading
import SGA.SGA3.ExposeX.StrictlyHenselian

/-!
# SGA 3, Exposé X, 4.5: groups of finite type are quasi-isotrivial

* `exists_etale_isDiagonalizable`: let `H` be a group of multiplicative type and of finite type over `S`. Every point of `S` is in the image of
  an étale morphism `V ⟶ S` such that `H_V` is diagonalizable.
* `isQuasiIsotrivial`: 4.5. `H` is quasi-isotrivial.

No hypothesis on `S` is needed. Proof: over the strict henselization at a point, `H` is diagonalizable (4.6). The isomorphism with `D(M)` comes
from a homomorphism over an étale neighbourhood `V`. It is an isomorphism over a point of `V`, so it is one near this point (IX 2.9).
-/

set_option backward.isDefEq.respectTransparency.types false

universe u

open CategoryTheory Limits Opposite AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
open MonObj SGA.SGA3.ExposeVIII SGA.SGA3.ExposeIX GroupScheme IsLocalRing AlgebraicGeometry.Scheme.Hom

namespace SGA.SGA3.ExposeX

section Spread

variable {S : Scheme.{u}} {H G : Grp (Over S)} {Ω : Type u} [Field Ω] [IsSepClosed Ω] {ξ : Spec (.of Ω) ⟶ S}

/-- A homomorphism over the strict localization, between groups which are of finite presentation over `S`, comes from a homomorphism over an
étale neighbourhood. -/
theorem exists_etaleNbhd_hom [QuasiCompact H.X.hom] [QuasiSeparated H.X.hom] [LocallyOfFinitePresentation G.X.hom]
    (φ : HomSections H G ξ.strictOver) : ∃ (k : ξ.AffineEtaleNbhd) (ψ : HomSections H G (ξ.nbhdOver k)), ψ.res (ξ.toNbhd k) = φ := by
  let a : ξ.strictOver ⊗ H.X ⟶ G.X := φ.app (fst _ _) (snd _ _)
  have ha {Z : Over S} (f : Z ⟶ ξ.strictOver) (x : Z ⟶ H.X) : lift f x ≫ a = φ.app f x := by
    rw [← HomSections.app_comp, lift_fst, lift_snd]
  obtain ⟨k, g, hg⟩ := exists_etaleNbhd_map a
  have hval {Z : Over S} (f : Z ⟶ ξ.strictOver) (x : Z ⟶ H.X) : lift (f ≫ ξ.toNbhd k) x ≫ g = φ.app f x := by
    rw [← ha f x, ← hg, ← Category.assoc]
    congr 1
    simp
  -- the two maps `(x, y) ↦ g(x y)` and `(x, y) ↦ g(x) g(y)`
  let Y : Over S := H.X ⊗ H.X
  have hY1 : QuasiCompact Y.hom := by
    have : Y.hom = (fst H.X H.X).left ≫ H.X.hom := (Over.w (fst H.X H.X)).symm
    rw [this]
    have : QuasiCompact (fst H.X H.X).left := inferInstanceAs (QuasiCompact (pullback.fst H.X.hom H.X.hom))
    infer_instance
  have hY2 : QuasiSeparated Y.hom := by
    have : Y.hom = (fst H.X H.X).left ≫ H.X.hom := (Over.w (fst H.X H.X)).symm
    rw [this]
    have : QuasiSeparated (fst H.X H.X).left := inferInstanceAs (QuasiSeparated (pullback.fst H.X.hom H.X.hom))
    infer_instance
  let V := ξ.nbhdOver k
  let x : V ⊗ Y ⟶ H.X := snd V Y ≫ fst H.X H.X
  let y : V ⊗ Y ⟶ H.X := snd V Y ≫ snd H.X H.X
  let g₁ : V ⊗ Y ⟶ G.X := lift (fst V Y) (x * y) ≫ g
  let g₂ : V ⊗ Y ⟶ G.X := (lift (fst V Y) x ≫ g) * (lift (fst V Y) y ≫ g)
  have hx {Z : Over S} (v : Z ⟶ V) (z z' : Z ⟶ H.X) : lift v (lift z z') ≫ x = z := by
    change lift v (lift z z') ≫ snd V Y ≫ fst H.X H.X = z
    rw [lift_snd_assoc, lift_fst]
  have hy {Z : Over S} (v : Z ⟶ V) (z z' : Z ⟶ H.X) : lift v (lift z z') ≫ y = z' := by
    change lift v (lift z z') ≫ snd V Y ≫ snd H.X H.X = z'
    rw [lift_snd_assoc, lift_snd]
  have hg₁ {Z : Over S} (v : Z ⟶ V) (z z' : Z ⟶ H.X) : lift v (lift z z') ≫ g₁ = lift v (z * z') ≫ g := by
    change lift v (lift z z') ≫ lift (fst V Y) (x * y) ≫ g = _
    rw [← Category.assoc, comp_lift, MonObj.comp_mul, hx, hy, lift_fst]
  have hg₂ {Z : Over S} (v : Z ⟶ V) (z z' : Z ⟶ H.X) : lift v (lift z z') ≫ g₂ = (lift v z ≫ g) * (lift v z' ≫ g) := by
    change lift v (lift z z') ≫ ((lift (fst V Y) x ≫ g) * (lift (fst V Y) y ≫ g)) = _
    rw [MonObj.comp_mul, ← Category.assoc, ← Category.assoc, comp_lift, comp_lift, hx, hy, lift_fst]
  have hlift {W W' Z : Over S} (w : Z ⟶ W) (p : W ⟶ W') (z : Z ⟶ Y) : lift w z ≫ (p ▷ Y) = lift (w ≫ p) z := lift_whiskerRight _ _ _
  obtain ⟨k', f, hf⟩ := exists_etaleNbhd_eq (ξ := ξ) (k := k) g₁ g₂ (by
    have e : (ξ.toNbhd k ▷ Y) = lift (fst ξ.strictOver Y ≫ ξ.toNbhd k) (lift (snd ξ.strictOver Y ≫ fst H.X H.X) (snd ξ.strictOver Y ≫ snd H.X H.X)) := by
      refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
      · rw [whiskerRight_fst, lift_fst]
      · rw [whiskerRight_snd, lift_snd]
        refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
        · rw [lift_fst]
        · rw [lift_snd]
    rw [e, hg₁, hg₂, hval, hval, hval, HomSections.app_mul])
  -- the homomorphism over `V_{k'}`
  let V' := ξ.nbhdOver k'
  let q : V' ⟶ V := ξ.nbhdMap f
  let ψ : HomSections H G V' := HomSections.mk' (fun Z v x ↦ lift (v ≫ q) x ≫ g)
    (fun Z v z z' ↦ by
      have e := congrArg (lift v (lift z z') ≫ ·) hf
      simp only [← Category.assoc] at e
      rw [hlift, hg₁, hg₂] at e
      exact e)
    (fun Z Z' v h z ↦ by rw [← Category.assoc, comp_lift, Category.assoc])
  refine ⟨k', ψ, HomSections.ext_app fun Z v z ↦ ?_⟩
  change lift ((v ≫ ξ.toNbhd k') ≫ q) z ≫ g = φ.app v z
  rw [Category.assoc, toNbhd_nbhdMap, hval]

end Spread

section Points

/-- A homomorphism which is bijective on the points over `W` is an isomorphism over `W`. -/
lemma isIso_baseChange_of_bijective {V : Scheme.{u}} {H G : Grp (Over V)} (w : H ⟶ G) {W : Scheme.{u}} (p : W ⟶ V)
    (h : ∀ ⦃T : Over V⦄ (_ : T ⟶ Over.mk p), Function.Bijective fun x : T ⟶ H.X ↦ x ≫ w.hom.hom) :
    IsIso ((GroupScheme.baseChange p).map w).hom.hom.left := by
  have hbij (T : Over W) : Function.Bijective fun x : T ⟶ (Over.pullback p).obj H.X ↦ x ≫ (Over.pullback p).map w.hom.hom := by
    have h1 := h (T := (Over.map p).obj T) (Over.homMk T.hom rfl)
    have h2 : (GroupScheme.pointsMulEquiv p G.X T) ∘ (fun x : T ⟶ (Over.pullback p).obj H.X ↦ x ≫ (Over.pullback p).map w.hom.hom) =
        (fun x ↦ x ≫ w.hom.hom) ∘ (GroupScheme.pointsMulEquiv p H.X T) :=
      funext fun x ↦ GroupScheme.pointsMulEquiv_comp_map p w x
    have h3 : Function.Bijective ((fun x ↦ x ≫ w.hom.hom) ∘ (GroupScheme.pointsMulEquiv p H.X T)) :=
      h1.comp (GroupScheme.pointsMulEquiv p H.X T).bijective
    rw [← h2] at h3
    exact (Function.Bijective.of_comp_iff' (GroupScheme.pointsMulEquiv p G.X T).bijective _).mp h3
  obtain ⟨y, hy⟩ := (hbij ((Over.pullback p).obj G.X)).2 (𝟙 _)
  have hy' : (Over.pullback p).map w.hom.hom ≫ y = 𝟙 _ := (hbij _).1 (by
    change ((Over.pullback p).map w.hom.hom ≫ y) ≫ (Over.pullback p).map w.hom.hom = 𝟙 _ ≫ (Over.pullback p).map w.hom.hom
    have hy0 : y ≫ (Over.pullback p).map w.hom.hom = 𝟙 _ := hy
    rw [Category.assoc, hy0, Category.comp_id, Category.id_comp])
  have : IsIso ((Over.pullback p).map w.hom.hom) := ⟨y, hy', hy⟩
  exact inferInstanceAs (IsIso ((Over.forget W).map ((Over.pullback p).map w.hom.hom)))

/-- A homomorphism between groups of multiplicative type over `V` which is an isomorphism over a scheme `W` is an isomorphism over a
neighbourhood of every point of the image of `W`. -/
lemma exists_opens_isIso {V W : Scheme.{u}} {H G : Grp (Over V)} (hH : IsMultiplicativeType H) (hG : IsMultiplicativeType G)
    [LocallyOfFiniteType G.X.hom] (w : H ⟶ G) (p : W ⟶ V) (y : W) (h : IsIso ((GroupScheme.baseChange p).map w).hom.hom.left) :
    ∃ O : V.Opens, p y ∈ O ∧ IsIso ((GroupScheme.baseChange O.ι).map w) := by
  have h1 : IsIso (fibreMap w (p y)).hom.hom.left := (fibreMap_iff (P := MorphismProperty.isomorphisms Scheme.{u}) w p y).mpr
    (baseChange_left (P := MorphismProperty.isomorphisms Scheme.{u}) _ _ h)
  let O : V.Opens := ⟨_, (isClopen_isIso hH hG w).2⟩
  have hO := isIso_of_forall_isIso hH hG w O.ι fun t ↦ t.2
  refine ⟨O, h1, ?_⟩
  have h6 : IsIso ((Over.forget _).map ((GroupScheme.baseChange O.ι).map w).hom.hom) := hO
  have h7 : IsIso ((GroupScheme.baseChange O.ι).map w).hom.hom := isIso_of_reflects_iso _ (Over.forget _)
  exact inferInstanceAs (IsIso (Grp.mkIso' (asIso ((GroupScheme.baseChange O.ι).map w).hom.hom)).hom)

end Points

section Theorem

variable {S : Scheme.{u}} {H : Grp (Over S)} (hH : IsMultiplicativeType H) [LocallyOfFiniteType H.X.hom]

include hH in
/-- X.4.5 near a geometric point: let `H` be of multiplicative type and of finite type. Every geometric point has an étale neighbourhood
over which `H` is diagonalizable. -/
theorem exists_etaleNbhd_isSplitBy {Ω : Type u} [Field Ω] [IsSepClosed Ω] (ξ : Spec (.of Ω) ⟶ S) :
    ∃ (V : Scheme.{u}) (f : V ⟶ S) (v : V), Etale f ∧ f v = ξ.imagePoint ∧ IsDiagonalizable ((GroupScheme.baseChange f).obj H) := by
  have := hH.isAffineHom
  let q : Spec ξ.strictLocalization ⟶ S := ξ.fromSpecStrictLocalization
  have hft : LocallyOfFiniteType ((GroupScheme.baseChange q).obj H).X.hom := inferInstanceAs (LocallyOfFiniteType (pullback.snd H.X.hom q))
  have hA : IsStrictlyHenselian ξ.strictLocalization := inferInstance
  obtain ⟨M, _, hM⟩ : IsDiagonalizable ((GroupScheme.baseChange q).obj H) :=
    @isDiagonalizable_of_isStrictlyHenselian ξ.strictLocalization _ hA _ (hH.baseChange q) hft
  have hMfg : Group.FG M := IsSplitBy.fg q hM
  obtain ⟨e⟩ := hM
  let D : Grp (Over S) := Grp.mk (diagonalizableGroup S M)
  have hD : IsMultiplicativeType D := isMultiplicativeType_diagonalizableGroup S M
  have hDfp : LocallyOfFinitePresentation D.X.hom := inferInstanceAs (LocallyOfFinitePresentation (diagonalizableGroup S M).hom)
  obtain ⟨k, ψ, hψ⟩ := exists_etaleNbhd_hom (splitSection (P := ξ.strictOver) e)
  let V : Over S := ξ.nbhdOver k
  let u : (GroupScheme.baseChange V.hom).obj H ⟶ (GroupScheme.baseChange V.hom).obj D := homOfSectionsOver ψ
  let p : Spec ξ.strictLocalization ⟶ V.left := (ξ.toNbhd k).left
  -- `u` is an isomorphism over the strict localization
  have hiso : IsIso ((GroupScheme.baseChange p).map u).hom.hom.left := isIso_baseChange_of_bijective u p fun T t ↦ by
    let t' : (Over.map V.hom).obj T ⟶ ξ.strictOver := Over.homMk t.left (by
      have h1 : t.left ≫ p = T.hom := Over.w t
      have h2 : p ≫ V.hom = q := Over.w (ξ.toNbhd k)
      change t.left ≫ q = T.hom ≫ V.hom
      rw [← h1, Category.assoc, h2])
    have ht' : mapHom T = t' ≫ ξ.toNbhd k := Over.OverMorphism.ext (Over.w t).symm
    have h3 : (GroupScheme.pointsMulEquiv V.hom D.X T) ∘ (fun x : T ⟶ ((GroupScheme.baseChange V.hom).obj H).X ↦ x ≫ u.hom.hom) =
        ((diagonalizableGroupPoints ((Over.map V.hom).obj T)).symm ∘ (pointCharEquiv (T := ξ.strictOver) e t')) ∘
          (GroupScheme.pointsMulEquiv V.hom H.X T) := funext fun x ↦ by
      refine (comp_homOfSectionsOver ψ x).trans ?_
      rw [ht', ← HomSections.res_app, hψ]
      rfl
    have h4 : Function.Bijective (((diagonalizableGroupPoints (S := S) (M := M) ((Over.map V.hom).obj T)).symm ∘
        (pointCharEquiv (T := ξ.strictOver) e t')) ∘ (GroupScheme.pointsMulEquiv V.hom H.X T)) :=
      ((MulEquiv.bijective _).comp (MulEquiv.bijective _)).comp (MulEquiv.bijective _)
    rw [← h3] at h4
    exact (Function.Bijective.of_comp_iff' (GroupScheme.pointsMulEquiv V.hom D.X T).bijective _).mp h4
  -- so it is an isomorphism over a neighbourhood of the image of the closed point
  have hDft : LocallyOfFiniteType ((GroupScheme.baseChange V.hom).obj D).X.hom := inferInstanceAs (LocallyOfFiniteType (pullback.snd D.X.hom _))
  obtain ⟨O, hv₀, hO'⟩ := exists_opens_isIso (hH.baseChange V.hom) (hD.baseChange V.hom) u p (closedPoint ξ.strictLocalization) hiso
  have hspl : IsSplitBy ((GroupScheme.baseChange O.ι).obj ((GroupScheme.baseChange V.hom).obj H)) M :=
    IsSplitBy.of_iso (((isSplitBy_diagonalizableGroup S M).baseChange V.hom).baseChange O.ι) (asIso ((GroupScheme.baseChange O.ι).map u))
  have hVet : Etale V.hom := k.nbhd.prop
  have hOet : Etale (O.ι ≫ V.hom) := inferInstance
  refine ⟨O, O.ι ≫ V.hom, ⟨_, hv₀⟩, hOet, ?_, (hspl.of_comp' rfl).isDiagonalizable⟩
  have h2 : p ≫ V.hom = ξ.fromSpecStrictLocalization := Over.w (ξ.toNbhd k)
  have h3 : (O.ι ≫ V.hom) ⟨_, hv₀⟩ = (p ≫ V.hom) (closedPoint ξ.strictLocalization) := rfl
  rw [h3, h2]
  exact ξ.fromSpecStrictLocalization_closedPoint

include hH in
/-- X.4.5 near a point: every point of `S` is in the image of an étale morphism `V ⟶ S` such that `H_V` is diagonalizable. -/
theorem exists_etale_isDiagonalizable (s : S) : ∃ (V : Scheme.{u}) (f : V ⟶ S) (v : V), Etale f ∧ f v = s ∧
    IsDiagonalizable ((GroupScheme.baseChange f).obj H) := by
  let Ω : Type u := AlgebraicClosure (S.residueField s)
  let ξ : Spec (.of Ω) ⟶ S := Spec.map (CommRingCat.ofHom (algebraMap (S.residueField s) Ω)) ≫ S.fromSpecResidueField s
  obtain ⟨V, f, v, hf, hv, hV⟩ := exists_etaleNbhd_isSplitBy hH ξ
  refine ⟨V, f, v, hf, hv.trans ?_, hV⟩
  change (Spec.map _ ≫ S.fromSpecResidueField s) _ = s
  rw [Scheme.Hom.comp_apply]
  exact S.fromSpecResidueField_apply s _

include hH in
/-- X.4.5: a group of multiplicative type and of finite type over any scheme is quasi-isotrivial: it becomes locally diagonalizable after an
étale and surjective base change. -/
theorem isQuasiIsotrivial : IsQuasiIsotrivial H := by
  choose V f v hf hv hV using exists_etale_isDiagonalizable hH
  let S' : Scheme.{u} := ∐ V
  let g : S' ⟶ S := Sigma.desc f
  have hg (s : S) : Sigma.ι V s ≫ g = f s := Sigma.ι_desc _ _
  have hcov : ∀ x : S', ∃ (s : S) (y : V s), Sigma.ι V s y = x := fun x ↦ by
    obtain ⟨y, hy⟩ := (sigmaOpenCover V).covers x
    exact ⟨_, y, hy⟩
  refine ⟨S', g, ?_, ⟨fun s ↦ ⟨Sigma.ι V s (v s), ?_⟩⟩, fun x ↦ ?_⟩
  · exact (IsZariskiLocalAtSource.iff_of_openCover (P := @Etale) (sigmaOpenCover V)).mpr fun s ↦ by
      change Etale (Sigma.ι V s ≫ g)
      rw [hg]
      exact hf s
  · rw [← Scheme.Hom.comp_apply, hg, hv]
  · obtain ⟨s, y, rfl⟩ := hcov x
    let U : S'.Opens := (Sigma.ι V s).opensRange
    let j : U.toScheme ⟶ V s := IsOpenImmersion.lift (Sigma.ι V s) U.ι (by
      rw [Scheme.Opens.range_ι]
      rfl)
    have hj : j ≫ Sigma.ι V s = U.ι := IsOpenImmersion.lift_fac _ _ _
    refine ⟨U, ⟨y, rfl⟩, ?_⟩
    have h1 : j ≫ f s = U.ι ≫ g := by rw [← hg, ← Category.assoc, hj]
    exact IsDiagonalizable.baseChange_of_eq ((hV s).of_comp j h1) rfl

end Theorem

end SGA.SGA3.ExposeX
