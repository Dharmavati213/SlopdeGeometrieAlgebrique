/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA3.ExposeIX.ImagesCokernels
import SGA.SGA3.ExposeXI.LimitModels

/-!
# SGA 3, Exposé IX, 5.4: descent of central homomorphisms

Let `H` and `G` be group schemes over `S`, with `H` of multiplicative type and of finite type, and `G` separated and of finite presentation. Let
`P ⟶ S` be an fpqc covering whose fibres are geometrically connected.

* `res_fst_eq_res_snd`: a central homomorphism over `P` has the same pullbacks along the two projections `P × P ⟶ P`.
* `existsUnique_baseChange_map_eq`: a central homomorphism `H_P ⟶ G_P` comes from exactly one homomorphism `H ⟶ G`.
* `map_section_eq`: if `P` has a section, this homomorphism is the pullback along the section.

SGA has "universal effective epimorphism" (in the new edition) and "covering for the fpqc topology" (in the old one). This is the old text.
-/

set_option backward.isDefEq.respectTransparency.types false

universe u

open CategoryTheory Limits Opposite AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
open MonObj SGA.SGA3.ExposeVIII SGA.SGA3.ExposeIX SGA.SGA3.ExposeX GroupScheme

namespace SGA.SGA3.ExposeXI

variable {S : Scheme.{u}} {H G : Grp (Over S)} {P : Over S}

/-- The geometric fibres of a scheme over `S` are connected, in the form: after base change to any field, the scheme is connected. -/
def HasConnectedGeometricFibres (P : Over S) : Prop :=
  ∀ (K : Type u) [Field K] (x : Spec (.of K) ⟶ S), ConnectedSpace ↑(pullback P.hom x)

section Fibres

/-- The fibre of the first projection `P × P ⟶ P` over a point `p`, as a scheme over the second factor. -/
noncomputable def fibreToProd (p : P.left) :
    pullback P.hom (P.left.fromSpecResidueField p ≫ P.hom) ⟶ pullback P.hom P.hom :=
  pullback.lift (pullback.snd _ _ ≫ P.left.fromSpecResidueField p) (pullback.fst _ _) (by rw [Category.assoc, pullback.condition])

/-- The points of `P × P` whose first projection is `p` are in the fibre. -/
lemma exists_fibreToProd (t : ↑(pullback P.hom P.hom)) : ∃ f, fibreToProd (pullback.fst P.hom P.hom t) f = t := by
  let p := pullback.fst P.hom P.hom t
  let a : Spec ((pullback P.hom P.hom).residueField t) ⟶ Spec (P.left.residueField p) :=
    Spec.map ((pullback.fst P.hom P.hom).residueFieldMap t)
  let b := (pullback P.hom P.hom).fromSpecResidueField t
  have hab : a ≫ P.left.fromSpecResidueField p = b ≫ pullback.fst P.hom P.hom := Scheme.Hom.SpecMap_residueFieldMap_fromSpecResidueField _ _
  let l : Spec ((pullback P.hom P.hom).residueField t) ⟶ pullback P.hom (P.left.fromSpecResidueField p ≫ P.hom) :=
    pullback.lift (b ≫ pullback.snd P.hom P.hom) a (by
      rw [Category.assoc, ← pullback.condition, ← Category.assoc, ← hab, Category.assoc])
  have hl : l ≫ fibreToProd p = b := by
    refine pullback.hom_ext ?_ ?_
    · rw [Category.assoc, fibreToProd, pullback.lift_fst, ← Category.assoc, pullback.lift_snd, hab]
    · rw [Category.assoc, fibreToProd, pullback.lift_snd, pullback.lift_fst]
  refine ⟨l (IsLocalRing.closedPoint _), ?_⟩
  have h1 := congrArg (fun g : Spec ((pullback P.hom P.hom).residueField t) ⟶ pullback P.hom P.hom ↦ g (IsLocalRing.closedPoint _)) hl
  exact h1.trans ((pullback P.hom P.hom).fromSpecResidueField_apply t _)

end Fibres

/-- The values of the base change of a homomorphism. -/
lemma sectionsOfHom_map_app (w : H ⟶ G) {T : Over S} (f : T ⟶ P) (x : T ⟶ H.X) :
    (sectionsOfHom (T := P) ((GroupScheme.baseChange P.hom).map w)).app f x = x ≫ w.hom.hom :=
  (congrArg (leftPoints G f).symm (leftPoints_comp_map w f x)).trans ((leftPoints G f).symm_apply_apply _)

section Descent

variable (hP : HasLocalSections P) (hc : HasConnectedGeometricFibres P) (hH : IsMultiplicativeType H) [LocallyOfFiniteType H.X.hom]
  [LocallyOfFinitePresentation G.X.hom] [QuasiCompact G.X.hom] [IsSeparated G.X.hom]

include hc hH in
/-- IX 5.4, main step: a central homomorphism over `P` has the same pullbacks along the two projections `P × P ⟶ P`. -/
theorem res_fst_eq_res_snd {φ : HomSections H G P} (hφ : IsCentralSections φ) : φ.res (fst P P) = φ.res (snd P P) := by
  let T : Over S := P ⊗ P
  let α : HomSections H G T := φ.res (fst P P)
  let β : HomSections H G T := φ.res (snd P P)
  have hHT : IsMultiplicativeType ((GroupScheme.baseChange T.hom).obj H) := hH.baseChange T.hom
  have : LocallyOfFiniteType ((GroupScheme.baseChange T.hom).obj H).X.hom := inferInstanceAs (LocallyOfFiniteType (pullback.snd H.X.hom T.hom))
  have : LocallyOfFinitePresentation ((GroupScheme.baseChange T.hom).obj G).X.hom :=
    inferInstanceAs (LocallyOfFinitePresentation (pullback.snd G.X.hom T.hom))
  have : QuasiCompact ((GroupScheme.baseChange T.hom).obj G).X.hom := inferInstanceAs (QuasiCompact (pullback.snd G.X.hom T.hom))
  have : IsSeparated ((GroupScheme.baseChange T.hom).obj G).X.hom := inferInstanceAs (IsSeparated (pullback.snd G.X.hom T.hom))
  have hcent (s : T.left) : CentralOver (homOfSectionsOver α) (fibreOver s) := (centralOver_homOfSectionsOver α _).mpr ((hφ.res _).res _)
  have hcl : IsClopen {s : T.left | AgreeOver (homOfSectionsOver α) (homOfSectionsOver β) (fibreOver s)} :=
    isClopen_agree_of_finitePresentation hHT fun s _ ↦ hcent s
  -- the two homomorphisms agree on the diagonal
  let d : P ⟶ T := lift (𝟙 P) (𝟙 P)
  have hdiag : AgreeOver (homOfSectionsOver α) (homOfSectionsOver β) (Over.mk d.left) := by
    rw [agreeOver_homOfSectionsOver]
    have e1 : (mapHom (Over.mk d.left) : (Over.map T.hom).obj (Over.mk d.left) ⟶ T) ≫ fst P P =
        (mapHom (Over.mk d.left) : (Over.map T.hom).obj (Over.mk d.left) ⟶ T) ≫ snd P P := by
      refine Over.OverMorphism.ext ?_
      change d.left ≫ (fst P P).left = d.left ≫ (snd P P).left
      rw [← Over.comp_left, ← Over.comp_left, lift_fst, lift_snd]
    refine HomSections.ext_app fun Z f x ↦ ?_
    change φ.app ((f ≫ mapHom (Over.mk d.left)) ≫ fst P P) x = φ.app ((f ≫ mapHom (Over.mk d.left)) ≫ snd P P) x
    rw [Category.assoc, Category.assoc, e1]
  have hdiag' (p : P.left) : AgreeOver (homOfSectionsOver α) (homOfSectionsOver β) (fibreOver (d.left p)) :=
    (agreeOver_fibre_iff (Over.mk d.left) p).mp (hdiag.of_hom (Over.homMk (P.left.fromSpecResidueField p) rfl))
  have hd (p : P.left) : pullback.fst P.hom P.hom (d.left p) = p := by
    have h1 : d.left ≫ (fst P P).left = 𝟙 P.left := by rw [← Over.comp_left, lift_fst, Over.id_left]
    exact congrArg (fun g : P.left ⟶ P.left ↦ g p) h1
  have huniv (t : T.left) : AgreeOver (homOfSectionsOver α) (homOfSectionsOver β) (fibreOver t) := by
    let p := pullback.fst P.hom P.hom t
    have := hc (P.left.residueField p) (P.left.fromSpecResidueField p ≫ P.hom)
    let g : pullback P.hom (P.left.fromSpecResidueField p ≫ P.hom) ⟶ T.left := fibreToProd p
    obtain ⟨f₀, hf₀⟩ := exists_fibreToProd (P := P) t
    obtain ⟨f₁, hf₁⟩ : ∃ f, g f = d.left p := by
      have h1 := exists_fibreToProd (P := P) (d.left p)
      rw [hd p] at h1
      exact h1
    have h2 : IsClopen (g ⁻¹' {s : T.left | AgreeOver (homOfSectionsOver α) (homOfSectionsOver β) (fibreOver s)}) := hcl.preimage g.continuous
    have h3 := h2.eq_univ ⟨f₁, by
      change AgreeOver _ _ (fibreOver (g f₁))
      rw [hf₁]
      exact hdiag' p⟩
    have h4 : AgreeOver (homOfSectionsOver α) (homOfSectionsOver β) (fibreOver (g f₀)) := h3.ge (Set.mem_univ f₀)
    rwa [show g f₀ = t from hf₀] at h4
  have hall : AgreeOver (homOfSectionsOver α) (homOfSectionsOver β) (Over.mk (𝟙 T.left)) :=
    agreeOver_of_forall_of_finitePresentation hHT (fun s _ ↦ hcent s) _ fun p ↦ huniv p
  rw [agreeOver_homOfSectionsOver] at hall
  let i : T ⟶ (Over.map T.hom).obj (Over.mk (𝟙 T.left)) := Over.homMk (𝟙 _) ((Category.id_comp _).trans (Category.id_comp _))
  have hi : i ≫ mapHom (Over.mk (𝟙 T.left)) = 𝟙 T := Over.OverMorphism.ext (Category.id_comp _)
  refine HomSections.ext_app fun Z f x ↦ ?_
  have h1 := congrArg (fun χ : HomSections H G ((Over.map T.hom).obj (Over.mk (𝟙 T.left))) ↦ χ.app (f ≫ i) x) hall
  simp only [HomSections.res_app, Category.assoc, hi] at h1
  exact h1

include hP hc hH in
/-- IX 5.4, for a central homomorphism over `P` given on points: it comes from exactly one homomorphism over `S`. -/
theorem existsUnique_app_eq {φ : HomSections H G P} (hφ : IsCentralSections φ) :
    ∃! w : H ⟶ G, ∀ ⦃T : Over S⦄ (f : T ⟶ P) (x : T ⟶ H.X), φ.app f x = x ≫ w.hom.hom := by
  have hind {T : Over S} (f g : T ⟶ P) : φ.res f = φ.res g := by
    have h1 := congrArg (HomSections.res (lift f g)) (res_fst_eq_res_snd hc hH hφ)
    rwa [HomSections.res_res, HomSections.res_res, lift_fst, lift_snd] at h1
  let R := Sieve.generate (Presieve.singleton (toUnit P))
  have hfac {T : Over S} (f : T ⟶ 𝟙_ _) (hf : R f) : Nonempty (T ⟶ P) := by
    obtain ⟨_, k, _, ⟨⟩, _⟩ := hf
    exact ⟨k⟩
  obtain ⟨w, hw⟩ := HomSections.exists_glue (H := H) (G := G) R hP.generate_mem (fun T f hf ↦ φ.res (hfac f hf).some)
    fun T T' f hf g ↦ by
      rw [HomSections.res_res]
      exact hind _ _
  refine ⟨homOfSections w, fun T f x ↦ ?_, fun w' hw' ↦ Grp.hom_ext _ _ ?_⟩
  · rw [comp_homOfSections]
    have hR : R (toUnit T) := ⟨P, f, toUnit P, ⟨⟩, toUnit_unique _ _⟩
    have h1 := congrArg (fun z : HomSections H G T ↦ z.app (𝟙 _) x) ((hw _ hR).trans (hind _ f))
    simp only [HomSections.res_app, Category.id_comp] at h1
    exact h1.symm
  · refine hom_ext_of_cover hP fun Z k a ↦ ?_
    rw [← hw' a k, comp_homOfSections]
    have hR : R (toUnit Z) := ⟨P, a, toUnit P, ⟨⟩, toUnit_unique _ _⟩
    have h1 := congrArg (fun z : HomSections H G Z ↦ z.app (𝟙 _) k) ((hw _ hR).trans (hind _ a))
    simp only [HomSections.res_app, Category.id_comp] at h1
    exact h1.symm

omit [LocallyOfFiniteType H.X.hom] [LocallyOfFinitePresentation G.X.hom] [QuasiCompact G.X.hom] [IsSeparated G.X.hom] in
/-- A central homomorphism of the base changes is central on points. -/
lemma isCentralSections_sectionsOfHom {u : (GroupScheme.baseChange P.hom).obj H ⟶ (GroupScheme.baseChange P.hom).obj G} (hu : IsCentralHom u) :
    IsCentralSections (sectionsOfHom (T := P) u) := fun Z f x g ↦ by
  have h1 : Commute (leftPoints G f g) (leftPoints H f x ≫ u.hom.hom) := hu (leftPoints H f x) (leftPoints G f g)
  have h2 := h1.map (leftPoints G f).symm
  rwa [MulEquiv.symm_apply_apply] at h2

include hP hc hH in
/-- IX 5.4: let `P ⟶ S` be an fpqc covering with geometrically connected fibres. A central homomorphism `u' : H_P ⟶ G_P` is the base change of exactly one
homomorphism `u : H ⟶ G`. As in the old text of SGA (the new one has "universal effective epimorphism" for "covering"). -/
theorem existsUnique_baseChange_map_eq {u' : (GroupScheme.baseChange P.hom).obj H ⟶ (GroupScheme.baseChange P.hom).obj G}
    (hu : IsCentralHom u') : ∃! w : H ⟶ G, (GroupScheme.baseChange P.hom).map w = u' := by
  have key (w : H ⟶ G) : (∀ ⦃T : Over S⦄ (f : T ⟶ P) (x : T ⟶ H.X), (sectionsOfHom (T := P) u').app f x = x ≫ w.hom.hom) ↔
      (GroupScheme.baseChange P.hom).map w = u' := by
    constructor
    · intro h
      rw [← homOfSectionsOver_sectionsOfHom (T := P) u', ← homOfSectionsOver_sectionsOfHom (T := P) ((GroupScheme.baseChange P.hom).map w)]
      congr 1
      refine HomSections.ext_app fun T f x ↦ ?_
      rw [h, sectionsOfHom_map_app]
    · rintro rfl T f x
      exact sectionsOfHom_map_app w f x
  obtain ⟨w, hw, hw'⟩ := existsUnique_app_eq hP hc hH (isCentralSections_sectionsOfHom hu)
  exact ⟨w, (key w).mp hw, fun w' h ↦ hw' w' ((key w').mpr h)⟩

end Descent

/-- IX 5.4, last sentence: if `P` has a section `g` over `S`, a homomorphism `u` with the base change `u'` is the pullback of `u'` along `g`: its values
are the values of `u'` over `g`. -/
theorem map_section_eq (g : 𝟙_ (Over S) ⟶ P) (w : H ⟶ G) {T : Over S} (x : T ⟶ H.X) :
    x ≫ w.hom.hom = (sectionsOfHom (T := P) ((GroupScheme.baseChange P.hom).map w)).app (toUnit T ≫ g) x :=
  (sectionsOfHom_map_app w (toUnit T ≫ g) x).symm

end SGA.SGA3.ExposeXI
