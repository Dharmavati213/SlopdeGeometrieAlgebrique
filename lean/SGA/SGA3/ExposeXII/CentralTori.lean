/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.LinearGroup.NilpotentTori
import SGA.SGA3.ExposeXII.BorelConjugacy
import SGA.SGA3.ExposeXII.MaximalToriScheme
import SGA.SGA3.ExposeXII.ReductiveCentre

/-!
# SGA 3, Exposé XII, 1.16: groups with nilpotent fibres

* `isCentralSubgroup_of_isNilpotent_field`: over an algebraically closed field, a torus of a smooth affine group whose group of points is nilpotent is
  central.
* `isCentralSubgroup_of_isNilpotent`: the same for a subtorus of a smooth affine group over `S` with nilpotent geometric fibres.
* `existsUnique_maximalTorus_of_isNilpotent`: 1.16. If also the reductive rank is locally constant, the group has exactly one maximal torus. It is central,
  and it is the largest subtorus.
-/

set_option backward.isDefEq.respectTransparency.types false

universe u

open CategoryTheory Limits Opposite AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory IsLocalRing
open MonObj SGA.SGA3.ExposeVIII SGA.SGA3.ExposeIX SGA.SGA3.ExposeX SGA.SGA3.ExposeXI GroupScheme

namespace SGA.SGA3.ExposeXII

section Field

variable {Ω : Type u} [Field Ω] [IsAlgClosed Ω]

omit [IsAlgClosed Ω] in
/-- The points of `G` with values in the field and the points of `Spec C` are the same. -/
lemma fieldPointsHom_bijective {G : Grp (Over (Spec (.of Ω)))} {C : Type u} [CommRing C] [HopfAlgebra Ω C] (eG : G ≅ specGrp Ω C) :
    Function.Bijective (fieldPointsHom eG) := by
  have he : eG.inv.hom.hom ≫ eG.hom.hom.hom = 𝟙 _ := congr(($(eG.inv_hom_id)).hom.hom)
  have he' : eG.hom.hom.hom ≫ eG.inv.hom.hom = 𝟙 _ := congr(($(eG.hom_inv_id)).hom.hom)
  constructor
  · intro p q hpq
    rw [fieldPointsHom_apply, fieldPointsHom_apply] at hpq
    have h1 := congrArg (fun z ↦ fieldOverIso.hom ≫ z ≫ eG.hom.hom.hom) hpq
    simpa only [Category.assoc, he, Category.comp_id, Iso.hom_inv_id_assoc] using h1
  · intro y
    refine ⟨fieldOverIso.hom ≫ y ≫ eG.hom.hom.hom, ?_⟩
    rw [fieldPointsHom_apply, Category.assoc, Category.assoc, he', Category.comp_id, Iso.inv_hom_id_assoc]

/-- A homomorphism from a torus to a smooth affine group over an algebraically closed field, whose group of points is nilpotent, has central values. -/
theorem commute_of_isNilpotent_fieldPoints {G H : Grp (Over (Spec (.of Ω)))} [IsAffineHom G.X.hom] [Smooth G.X.hom] [Smooth H.X.hom]
    [Group.IsNilpotent (Over.mk (𝟙 (Spec (.of Ω))) ⟶ G.X)] {r : ℕ} (i : specGrp Ω (MonoidAlgebra Ω (TorusChar.{u} r)) ≅ H)
    (φ : HomSections H G (Over.mk (𝟙 (Spec (.of Ω))))) ⦃Z : Over (Spec (.of Ω))⦄ (f : Z ⟶ Over.mk (𝟙 (Spec (.of Ω)))) (x : Z ⟶ G.X) (z : Z ⟶ H.X) :
    x * φ.app f z = φ.app f z * x := by
  obtain ⟨C, _, _, ⟨eG⟩⟩ := exists_specGrp_iso (R := CommRingCat.of Ω) G
  have hft : Algebra.FiniteType Ω C := by
    have hiso : IsIso eG.inv.hom.hom.left := by
      have : IsIso eG.inv.hom.hom := inferInstanceAs (IsIso ((Grp.forget _).mapIso eG).inv)
      exact inferInstanceAs (IsIso ((Over.forget _).map eG.inv.hom.hom))
    have h1 : LocallyOfFiniteType (Spec.map (CommRingCat.ofHom (algebraMap Ω C))) := by
      have h2 : eG.inv.hom.hom.left ≫ G.X.hom = (specGrp Ω C).X.hom := Over.w _
      have : LocallyOfFiniteType (specGrp Ω C).X.hom := by
        rw [← h2]
        infer_instance
      exact this
    rw [HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)] at h1
    exact (RingHom.finiteType_algebraMap (A := Ω) (B := C)).mp h1
  obtain ⟨N, a, ha, hc, hgen⟩ := Bialgebra.exists_comul_matrix (k := Ω) (C := C)
  obtain ⟨ρ, hρ, hρinj, -⟩ := exists_matrixHom ha hc hgen
  obtain ⟨τ, hτ, hτρ⟩ := exists_torusHom ha ρ hρ _ (isGroupAlgHom_coefHom (toDiagHom eG i φ))
  -- the torus as a homomorphism to the group of points
  let x₀ (t : Fin r → Ωˣ) : FieldPoints Ω C := algPoint ((torusEval t).comp (coefHom (toDiagHom eG i φ)))
  let τ₀ : (Fin r → Ωˣ) →* FieldPoints Ω C := MonoidHom.mk' x₀ fun t t' ↦ hρinj (by
    rw [map_mul, ← hτρ, ← hτρ, ← hτρ, map_mul])
  have hτ₀ : ρ.comp τ₀ = τ := MonoidHom.ext fun t ↦ (hτρ t).symm
  let e := MulEquiv.ofBijective (fieldPointsHom eG) (fieldPointsHom_bijective eG)
  have hnil : Group.IsNilpotent (FieldPoints Ω C) := Group.nilpotent_of_mulEquiv e.symm
  have key (p : FieldPoints Ω C) (t : Fin r → Ωˣ) : Commute p (x₀ t) := commute_of_isNilpotent hρinj (τ := τ₀) (by rwa [hτ₀]) p t
  have hid {Z : Over (Spec (.of Ω))} (f : Z ⟶ Over.mk (𝟙 (Spec (.of Ω)))) (x : Z ⟶ G.X) : (constSections (𝟙 G) _).app f x = x := Category.comp_id x
  have h1 := commute_of_fieldPoints (constSections (𝟙 G) _) φ (fun y y' ↦ by
    obtain ⟨p, rfl⟩ := (fieldPointsHom_bijective eG).2 y
    obtain ⟨t, ht⟩ := exists_app_eq eG i φ y'
    rw [hid, ht]
    exact ((key p t).map (fieldPointsHom eG)).eq) f x z
  rwa [hid] at h1

/-- Over an algebraically closed field, a torus of a smooth affine group whose group of points is nilpotent is central. -/
theorem isCentralSubgroup_of_isNilpotent_field {G : Grp (Over (Spec (.of Ω)))} [IsAffineHom G.X.hom] [Smooth G.X.hom]
    [Group.IsNilpotent (Over.mk (𝟙 (Spec (.of Ω))) ⟶ G.X)] {L : SubgroupSections G (Over.mk (𝟙 (Spec (.of Ω))))} (hL : IsTorusSubgroup L) :
    IsCentralSubgroup L := by
  obtain ⟨r, φ, rfl⟩ := exists_torusSections hL
  have i1 : Smooth (Grp.mk (diagonalizableGroup (Spec (.of Ω)) (TorusChar.{u} r))).X.hom := smooth_torusChar _ r
  intro Z f x y hy
  obtain ⟨z, rfl⟩ := hy
  exact commute_of_isNilpotent_fieldPoints (diagonalizableGroupSpecIso Ω).symm φ f x z

end Field

section Base

variable {S : Scheme.{u}} {G : Grp (Over S)} {T : Over S}

/-- A subgroup of a fibre is central if it is so as a subgroup of the base change. -/
lemma isCentralSubgroup_of_fibreSubgroup {k : Type u} [Field k] {q : Spec (.of k) ⟶ S} {L : SubgroupSections G (Over.mk q)}
    (h : IsCentralSubgroup (fibreSubgroup L)) : IsCentralSubgroup L := by
  have h1 : IsCentralSubgroup (pullSubgroup q (fibreSubgroup L)) := fun Z f x y hy ↦
    (upPoints q f).injective (by
      rw [map_mul, map_mul]
      exact (h (upHom q f) (upPoints q f x) (upPoints q f y) hy).eq)
  have h2 := h1.res (unitToOver (Over.mk q)).inv
  rwa [pull_fibreSubgroup] at h2

/-- The points of a fibre and those of the base change. -/
noncomputable def fibrePointsEquiv {k : Type u} [Field k] (q : Spec (.of k) ⟶ S) :
    (Over.mk q ⟶ G.X) ≃* (Over.mk (𝟙 (Spec (.of k))) ⟶ ((GroupScheme.baseChange q).obj G).X) :=
  (precompMulEquiv (unitToOver (Over.mk q)) G.X).trans (GroupScheme.pointsMulEquiv q G.X (Over.mk (𝟙 (Spec (.of k))))).symm

variable [IsAffineHom G.X.hom] [Smooth G.X.hom]

/-- Let `G` be a smooth affine group over `S` whose groups of points with values in algebraically closed fields are nilpotent. The subtori of `G_T` are
central. -/
theorem isCentralSubgroup_of_isNilpotent (hn : ∀ (Ω : Type u) [Field Ω] [IsAlgClosed Ω] (q : Spec (.of Ω) ⟶ S), Group.IsNilpotent (Over.mk q ⟶ G.X))
    {K : SubgroupSections G T} (hK : IsTorusSubgroup K) : IsCentralSubgroup K := by
  refine isCentralSubgroup_of_geometric hK.1 fun t ↦ isCentralSubgroup_of_fibreSubgroup ?_
  let q := geomPointOver t ≫ T.hom
  let G' := (GroupScheme.baseChange q).obj G
  have i1 : IsAffineHom G'.X.hom := MorphismProperty.pullback_snd (P := @IsAffineHom) G.X.hom q inferInstance
  have i2 : Smooth G'.X.hom := inferInstanceAs (Smooth (pullback.snd G.X.hom q))
  have hnq := hn _ q
  have i3 : Group.IsNilpotent (Over.mk (𝟙 _) ⟶ G'.X) := Group.nilpotent_of_mulEquiv (fibrePointsEquiv q)
  refine isCentralSubgroup_of_isNilpotent_field ((isTorusSubgroup_fibreSubgroup_iff (hK.1.res _)).mpr (hK.res _))

/-- XII 1.16: let `G` be a smooth affine group over `S`, whose groups of points with values in algebraically closed fields are nilpotent, and whose reductive
rank is locally constant. Then `G` has exactly one maximal torus. It is central, and it is the largest subtorus. (SGA assumes also that the geometric fibres
are connected. This is not needed.) -/
theorem existsUnique_maximalTorus_of_isNilpotent
    (hn : ∀ (Ω : Type u) [Field Ω] [IsAlgClosed Ω] (q : Spec (.of Ω) ⟶ S), Group.IsNilpotent (Over.mk q ⟶ G.X))
    (hr : IsLocallyConstant (reductiveRank G)) (T : Over S) :
    ∃ K : SubgroupSections G T, IsMaximalTorus K ∧ IsCentralSubgroup K ∧ IsLargestTorus K ∧ ∀ K' : SubgroupSections G T, IsMaximalTorus K' → K' = K := by
  have hT : ∃ K : SubgroupSections G (𝟙_ (Over S)), IsLargestTorus K := by
    refine exists_isLargestTorus_of_flat fun s ↦ ?_
    obtain ⟨U, hU, hs, hU'⟩ := (IsLocallyConstant.iff_exists_open _).mp hr s
    obtain ⟨V, f, K, hf, -, ⟨v, hv⟩, -, hK⟩ := exists_etale_maximalTorus (G := G) ⟨⟨U, hU⟩, hs, hU'⟩ ⊤ trivial
    have h1 : (toUnit (Over.mk f)).left = f := (Category.comp_id _).symm.trans (Over.w (toUnit (Over.mk f)))
    have h2 : Etale (toUnit (Over.mk f)).left := by
      rw [h1]
      exact hf
    refine ⟨Over.mk f, toUnit _, v, ?_, inferInstance, inferInstance, K,
      hK.isLargestTorus fun Z k x y hy ↦ (isCentralSubgroup_of_isNilpotent hn hK.1 k x y hy).eq⟩
    rw [h1]
    exact hv
  obtain ⟨K₀, hK₀⟩ := hT
  have hK := hK₀.res (toUnit T)
  refine ⟨_, hK.isMaximalTorus, isCentralSubgroup_of_isNilpotent hn hK.1, hK, fun K' hK' ↦ ?_⟩
  exact hK'.eq_of_le hK.1 (hK.le hK'.1)

end Base

end SGA.SGA3.ExposeXII
