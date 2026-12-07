/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA4.ExposeIII.Functoriality
import SGA.SGA4.ExposeV.AcyclicSheaves
import SGA.SGA4.ExposeVI.LimitSheaves

/-!
# SGA 4 VI 8.7.2: acyclic sheaves on the limit of a fibred site

Let `p : C ⥤ I` be a fibred site over a cofiltered category, with limit site `Q : C ⥤ L`. Let `N` be an abelian sheaf on `L`, with
direct image `Q_* N` on the total site. If `H^q(X, Q_* N) = 0` for all objects `X` of `C` and all `q ≥ 1`, then
`H^q(Z, N) = 0` for all objects `Z` of `L` and all `q ≥ 1` (`isCAcyclic_of_directImage`).

This is the main step of SGA's proof of 8.7.2: an object with the property (P) is acyclic. No finiteness is needed for it.

The proof: embed `N` in an injective sheaf `J`. Since `H¹(X, Q_* N) = 0`, the quotient presheaf `J/N` becomes a sheaf on the total
site. So it is already a sheaf on `L`, by `isSheaf_limitTopology_iff`. Hence every section of the quotient sheaf lifts to `J`.
-/

universe w w₁ w₂ w₃ v₁ u₁

open CategoryTheory CategoryTheory.Abelian Limits Functor Opposite SGA.SGA1.ExposeVI

namespace SGA.SGA4.ExposeVI

open ExposeV

/-- A map to `S.X₃` that lifts to `S.X₂` gives the zero extension. -/
theorem mk₀_comp_extClass_eq_zero {E : Type*} [Category* E] [Abelian E] [HasExt.{w} E] {S : ShortComplex E} (hS : S.ShortExact)
    {Y : E} (z : Y ⟶ S.X₂) : (Ext.mk₀ (z ≫ S.g)).comp hS.extClass (zero_add 1) = 0 := by
  rw [← Ext.mk₀_comp_mk₀, Ext.comp_assoc_of_second_deg_zero, hS.comp_extClass, Ext.comp_zero]

section General

variable {C : Type w} [SmallCategory C] (J : GrothendieckTopology C)

/-- A sequence of sheaves that is exact as a sequence of presheaves is exact. -/
theorem shortExact_of_presheaf {S : ShortComplex (Sheaf J AddCommGrpCat.{w})}
    (hS : (S.map (sheafToPresheaf J AddCommGrpCat.{w})).ShortExact) : S.ShortExact := by
  have h1 : ((S.map (sheafToPresheaf J AddCommGrpCat.{w})).map (presheafToSheaf J AddCommGrpCat.{w})).ShortExact :=
    hS.map_of_exact (presheafToSheaf J AddCommGrpCat.{w})
  exact ShortComplex.shortExact_of_iso
    (S.mapNatIso (asIso (sheafificationAdjunction J AddCommGrpCat.{w}).counit)) h1

/-- The quotient of an injection of presheaves of abelian groups. -/
theorem shortExact_presheafCokernel {F G : Cᵒᵖ ⥤ AddCommGrpCat.{w}} (f : F ⟶ G) [Mono f] :
    (ShortComplex.mk f (cokernel.π f) (cokernel.condition f)).ShortExact where
  exact := ShortComplex.exact_cokernel f
  mono_f := inferInstance
  epi_g := inferInstanceAs (Epi (cokernel.π f))

/-- A section over an object lifts along an epimorphism of presheaves. -/
theorem exists_lift_freeAbelian {G H : Cᵒᵖ ⥤ AddCommGrpCat.{w}} (π : G ⟶ H) [Epi π] {X : C}
    (s : Presheaf.freeAbelian.obj (yoneda.obj X) ⟶ H) :
    ∃ t : Presheaf.freeAbelian.obj (yoneda.obj X) ⟶ G, t ≫ π = s := by
  let adj := Presheaf.freeAbelianAdj (C := C)
  let x : H.obj (op X) := yonedaEquiv (adj.homEquiv _ _ s)
  have hπ : Epi (π.app (op X)) := inferInstance
  obtain ⟨y, hy⟩ := (AddCommGrpCat.epi_iff_surjective (π.app (op X))).1 hπ x
  let y' : (G ⋙ forget AddCommGrpCat.{w}).obj (op X) := y
  refine ⟨(adj.homEquiv _ _).symm (yonedaEquiv.symm y'), (adj.homEquiv _ _).injective ?_⟩
  rw [adj.homEquiv_naturality_right, Equiv.apply_symm_apply]
  apply yonedaEquiv.injective
  rw [yonedaEquiv_comp, Equiv.apply_symm_apply]
  exact hy

variable [HasExt.{w₁} (Cᵒᵖ ⥤ AddCommGrpCat.{w})]

/-- If the Čech classes of `F` vanish locally, then the quotient presheaf `G/F` is a sheaf, for each sheaf `G` that contains `F`. -/
theorem isSheaf_presheafCokernel {F G : Sheaf J AddCommGrpCat.{w}} (f : F ⟶ G) [Mono f]
    (hF : CechVanishes.{w, w₁} J F.obj) : Presheaf.IsSheaf J (cokernel f.hom) := by
  let S : ShortComplex (Sheaf J AddCommGrpCat.{w}) := ShortComplex.mk f (cokernel.π f) (cokernel.condition f)
  have hS : S.ShortExact :=
    { exact := ShortComplex.exact_cokernel f
      mono_f := inferInstance
      epi_g := inferInstanceAs (Epi (cokernel.π f)) }
  have h1 := hF.shortExact (J := J) hS
  -- The quotient presheaf is the quotient sheaf.
  have : Epi (S.map (sheafToPresheaf J AddCommGrpCat.{w})).g := h1.epi_g
  let e : cokernel f.hom ≅ (cokernel f).obj :=
    (cokernelIsCokernel f.hom).coconePointUniqueUpToIso h1.exact.gIsCokernel
  exact (Presheaf.isSheaf_of_iso_iff e).2 (cokernel f).property

end General

namespace FibredSite

variable {I : Type u₁} [Category.{v₁} I] {C : Type w} [SmallCategory C] {p : C ⥤ I} (A : FibredSite p) [p.IsFibered]
  [IsCofiltered I] {L : Type w} [SmallCategory L] (Q : C ⥤ L) [Q.IsLocalization (cartesianArrows p)]

/-- The direct image of an abelian sheaf on the limit site. -/
noncomputable abbrev abelianDirectImage :
    Sheaf (A.limitTopology Q) AddCommGrpCat.{w} ⥤ Sheaf A.totalTopology AddCommGrpCat.{w} :=
  have := A.isContinuous_limitTopology Q
  Q.sheafPushforwardContinuous AddCommGrpCat.{w} A.totalTopology (A.limitTopology Q)

/-- The direct image of an injective sheaf is injective. -/
theorem injective_abelianDirectImage (N : Sheaf (A.limitTopology Q) AddCommGrpCat.{w}) [Injective N] :
    Injective ((A.abelianDirectImage Q).obj N) := by
  have := A.isContinuous_limitTopology Q
  have : RepresentablyFlat Q := representablyFlat_of_fractions (cartesianArrows p) Q
  have hL : PreservesFiniteLimits (Q.sheafPullback AddCommGrpCat.{w} A.totalTopology (A.limitTopology Q)) :=
    ExposeIII.sheafPullback_preservesFiniteLimits A.totalTopology (A.limitTopology Q) Q
  exact Injective.injective_of_adjoint
    (Q.sheafAdjunctionContinuous AddCommGrpCat.{w} A.totalTopology (A.limitTopology Q)) N

variable [HasExt.{w₁} (Cᵒᵖ ⥤ AddCommGrpCat.{w})]

/-- If the Čech classes of `Q_* N` vanish locally, then for an injection of `N` in a sheaf `G` on the limit the quotient presheaf
`G/N` is a sheaf. -/
theorem isSheaf_limit_presheafCokernel {N G : Sheaf (A.limitTopology Q) AddCommGrpCat.{w}} (f : N ⟶ G) [Mono f]
    (hN : CechVanishes.{w, w₁} A.totalTopology ((A.abelianDirectImage Q).obj N).obj) :
    Presheaf.IsSheaf (A.limitTopology Q) (cokernel f.hom) := by
  have := A.isContinuous_limitTopology Q
  have hmono : Mono ((A.abelianDirectImage Q).map f) := inferInstance
  have h1 := isSheaf_presheafCokernel A.totalTopology ((A.abelianDirectImage Q).map f) hN
  -- The quotient presheaf is compatible with the restriction to `C`.
  let W : (Lᵒᵖ ⥤ AddCommGrpCat.{w}) ⥤ Cᵒᵖ ⥤ AddCommGrpCat.{w} := (whiskeringLeft Cᵒᵖ Lᵒᵖ AddCommGrpCat.{w}).obj Q.op
  let e : W.obj (cokernel f.hom) ≅ cokernel (W.map f.hom) := PreservesCokernel.iso W f.hom
  have h2 : Presheaf.IsSheaf A.totalTopology (Q.op ⋙ cokernel f.hom) := (Presheaf.isSheaf_of_iso_iff e).2 h1
  rw [Presheaf.isSheaf_iff_isSheaf_forget _ _ (forget AddCommGrpCat.{w}), isSheaf_iff_isSheaf_of_type] at h2 ⊢
  exact (A.isSheaf_limitTopology_iff Q (cokernel f.hom ⋙ forget AddCommGrpCat.{w})).2 h2

/-- An injection of `N` in an injective sheaf, such that the quotient presheaf is a sheaf and has the same property as `N`. -/
theorem exists_sequence (N : Sheaf (A.limitTopology Q) AddCommGrpCat.{w})
    (hN : CechVanishes.{w, w₁} A.totalTopology ((A.abelianDirectImage Q).obj N).obj) :
    ∃ (G K : Sheaf (A.limitTopology Q) AddCommGrpCat.{w}) (f : N ⟶ G) (g : G ⟶ K) (hfg : f ≫ g = 0),
      Injective G ∧ (ShortComplex.mk f g hfg).ShortExact ∧ Epi g.hom ∧
        CechVanishes.{w, w₁} A.totalTopology ((A.abelianDirectImage Q).obj K).obj := by
  have hcont := A.isContinuous_limitTopology Q
  let P := (EnoughInjectives.presentation N).some
  have hP : Injective P.J := P.injective
  have hf : Mono P.f := P.mono
  have hf' : Mono P.f.hom := inferInstanceAs (Mono ((sheafToPresheaf _ AddCommGrpCat.{w}).map P.f))
  let K : Sheaf (A.limitTopology Q) AddCommGrpCat.{w} := ⟨cokernel P.f.hom, A.isSheaf_limit_presheafCokernel Q P.f hN⟩
  let g : P.J ⟶ K := ⟨cokernel.π P.f.hom⟩
  have hfg : P.f ≫ g = 0 := (sheafToPresheaf _ AddCommGrpCat.{w}).map_injective (cokernel.condition P.f.hom)
  let S : ShortComplex (Sheaf (A.limitTopology Q) AddCommGrpCat.{w}) := ShortComplex.mk P.f g hfg
  have hSp : (S.map (sheafToPresheaf _ AddCommGrpCat.{w})).ShortExact := shortExact_presheafCokernel P.f.hom
  -- The direct image of the sequence is exact.
  have hSd : (S.map (A.abelianDirectImage Q)).ShortExact := by
    refine shortExact_of_presheaf A.totalTopology ?_
    exact hSp.map_of_exact ((whiskeringLeft Cᵒᵖ Lᵒᵖ AddCommGrpCat.{w}).obj Q.op)
  have hI : Injective (S.map (A.abelianDirectImage Q)).X₂ := A.injective_abelianDirectImage Q P.J
  refine ⟨P.J, K, P.f, g, hfg, hP, shortExact_of_presheaf _ hSp, inferInstanceAs (Epi (cokernel.π P.f.hom)), ?_⟩
  exact CechVanishes.quotient (J := A.totalTopology) hSd hN

variable [HasExt.{w₂} (Sheaf A.totalTopology AddCommGrpCat.{w})] [HasExt.{w₃} (Sheaf (A.limitTopology Q) AddCommGrpCat.{w})]

omit [HasExt.{w₂} (Sheaf A.totalTopology AddCommGrpCat.{w})] in
/-- VI.8.7.2, the main step of the proof, with Čech classes. -/
theorem subsingleton_ext_of_cechVanishes (q : ℕ) : ∀ N : Sheaf (A.limitTopology Q) AddCommGrpCat.{w},
    CechVanishes.{w, w₁} A.totalTopology ((A.abelianDirectImage Q).obj N).obj → ∀ Z : L,
      Subsingleton (Ext.{w₃} ((Presheaf.freeAbelianSheaf (A.limitTopology Q)).obj (yoneda.obj Z)) N (q + 1)) := by
  induction q with
  | zero =>
    intro N hN Z
    obtain ⟨G, K, f, g, hfg, hG, hS, hg, -⟩ := A.exists_sequence Q N hN
    refine subsingleton_of_forall_eq 0 fun x => ?_
    have h0 : x.comp (Ext.mk₀ f) (add_zero (0 + 1)) = 0 := (Ext.subsingleton_of_injective _ G 0).elim _ _
    obtain ⟨y, hy⟩ := Ext.covariant_sequence_exact₁ _ hS x h0 (n₀ := 0) rfl
    obtain ⟨z, rfl⟩ := (Ext.mk₀_bijective _ _).2 y
    -- A section of the quotient lifts.
    let adj := sheafificationAdjunction (A.limitTopology Q) AddCommGrpCat.{w}
    obtain ⟨t, ht⟩ := exists_lift_freeAbelian g.hom (adj.homEquiv _ K z)
    have hz : (adj.homEquiv _ G).symm t ≫ g = z := by
      refine (adj.homEquiv _ _).injective ?_
      rw [adj.homEquiv_naturality_right, Equiv.apply_symm_apply]
      exact ht
    rw [← hy, ← hz]
    exact mk₀_comp_extClass_eq_zero hS ((adj.homEquiv _ G).symm t)
  | succ q ih =>
    intro N hN Z
    obtain ⟨G, K, f, g, hfg, hG, hS, -, hK⟩ := A.exists_sequence Q N hN
    refine subsingleton_of_forall_eq 0 fun x => ?_
    have h0 : x.comp (Ext.mk₀ f) (add_zero (q + 1 + 1)) = 0 := (Ext.subsingleton_of_injective _ G (q + 1)).elim _ _
    obtain ⟨y, hy⟩ := Ext.covariant_sequence_exact₁ _ hS x h0 (n₀ := q + 1) rfl
    have hy0 : y = 0 := (ih K hK Z).elim _ _
    rw [← hy, hy0, Ext.zero_comp]

/-- VI.8.7.2, the main step of the proof: let `N` be an abelian sheaf on the limit site. If its direct image `Q_* N` on the total site is
acyclic for all objects of the total site, then `N` is acyclic for all objects of the limit site. In SGA the hypothesis (P) is about
the direct images of `N` on the fibres, and the conclusion is about a direct image functor. That the cohomology of the total site
at an object is the cohomology of its fibre is not proved here. -/
theorem isCAcyclic_of_directImage (N : Sheaf (A.limitTopology Q) AddCommGrpCat.{w})
    (hN : IsCAcyclic.{w, w₂} A.totalTopology ((A.abelianDirectImage Q).obj N)) :
    IsCAcyclic.{w, w₃} (A.limitTopology Q) N := by
  have h1 : CechVanishes.{w, w₁} A.totalTopology ((A.abelianDirectImage Q).obj N).obj :=
    ((isCAcyclic_tfae.{w, w₁, w₂} A.totalTopology _).out 1 3).1 hN
  intro Z q hq
  obtain ⟨q, rfl⟩ : ∃ q', q = q' + 1 := ⟨q - 1, by omega⟩
  exact A.subsingleton_ext_of_cechVanishes Q q N h1 Z

end FibredSite

end SGA.SGA4.ExposeVI
