/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA3.ExposeXI.FiniteHomScheme
import SGA.SGA3.ExposeXI.SubgroupScheme
import SGA.SGA3.ExposeXI.KernelAnyBase
import SGA.SGA3.ExposeXII.SubgroupTypes

/-!
# SGA 3, Exposé XI, 3.12 a): the scheme of the subgroups of a given finite type

Let `G` be an affine group over `Spec R`, locally of finite presentation, and `M` a finite commutative group.

* `exists_monoLocus`: for a homomorphism `φ : H ⟶ G` over `T`, with `H` of multiplicative type and of finite type, there is an open and closed subset of `T`
  over which `φ` is a monomorphism. (SGA says this in the proof of 3.12 a), with a reference to IX 6.8.)
* `exists_finiteSubgroupScheme`: 3.12 a) in a corrected form. The functor of the subgroups of multiplicative type and of type `M` of `G` is represented by a
  scheme `Q`. It is the quotient of an affine scheme `E` by a finite group: there is a finite étale surjective morphism `E ⟶ Q`.

SGA 3.12 a) takes all finite types `M` at the same time, and says that the scheme is affine. This is false (`FiniteSubgroupsCounterexample`); one has to fix
`M`, as the proof in SGA does.
-/

set_option backward.isDefEq.respectTransparency.types false

universe u

open CategoryTheory Limits Opposite AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory IsLocalRing
open MonObj SGA.SGA3.ExposeVIII SGA.SGA3.ExposeIX SGA.SGA3.ExposeX SGA.SGA3.ExposeXII GroupScheme
open SGA.SGA1.ExposeV (IsAdmissible IsRightAction)
open SGA.SGA1.ExposeXI (fpqc)

namespace SGA.SGA3.ExposeXI

section Locus

variable {S : Scheme.{u}} {H G : Grp (Over S)} {T T' : Over S}

/-- The values of a homomorphism over a scheme, as a homomorphism of groups. -/
noncomputable def sectionsMonoidHom (φ : HomSections H G T) {Z : Over S} (f : Z ⟶ T) : (Z ⟶ H.X) →* (Z ⟶ G.X) :=
  MonoidHom.mk' (φ.app f) (φ.app_mul f)

lemma sectionsMonoidHom_apply (φ : HomSections H G T) {Z : Over S} (f : Z ⟶ T) (x : Z ⟶ H.X) : sectionsMonoidHom φ f x = φ.app f x := rfl

/-- The trivial subgroup functor. -/
noncomputable def trivialSubgroup (H : Grp (Over S)) (T : Over S) : SubgroupSections H T where
  carrier _ _ := ⊥
  comp_mem _ _ _ h x hx := by
    rw [Subgroup.mem_bot] at hx ⊢
    rw [hx, MonObj.comp_one]

/-- The trivial homomorphism from the diagonalizable group of the trivial group. -/
noncomputable def trivialSections (H : Grp (Over S)) (T : Over S) : HomSections (Grp.mk (diagonalizableGroup S PUnit.{u + 1})) H T :=
  HomSections.mk' (fun _ _ _ ↦ 1) (fun _ _ _ _ ↦ (_root_.mul_one 1).symm) fun _ _ _ h _ ↦ (MonObj.comp_one h).symm

lemma isMonoSections_trivialSections : IsMonoSections (trivialSections H T) := fun Z f x y _ ↦ by
  refine (diagonalizableGroupPoints Z).injective (MonoidHom.ext fun m ↦ ?_)
  rw [Subsingleton.elim m 1, map_one, map_one]

lemma imageSections_trivialSections : imageSections (trivialSections H T) = trivialSubgroup H T := SubgroupSections.ext_mem fun Z f x ↦ by
  rw [mem_imageSections]
  constructor
  · rintro ⟨y, rfl⟩
    exact Subgroup.mem_bot.mpr rfl
  · intro hx
    exact ⟨1, (Subgroup.mem_bot.mp hx).symm⟩

lemma isMultSubgroup_trivialSubgroup : IsMultSubgroup (trivialSubgroup H T) := by
  rw [← imageSections_trivialSections]
  have i1 : LocallyOfFiniteType (Grp.mk (diagonalizableGroup S PUnit.{u + 1})).X.hom := by
    have hfg : Group.FG PUnit.{u + 1} := inferInstance
    exact inferInstanceAs (LocallyOfFiniteType (diagonalizableGroup S PUnit.{u + 1}).hom)
  exact isMultSubgroup_imageSections (isMultiplicativeType_diagonalizableGroup S PUnit.{u + 1}) isMonoSections_trivialSections

/-- For a homomorphism `φ : H ⟶ G` over `T`, with `H` of multiplicative type and of finite type, and `G` affine and of finite presentation, there is an open
and closed subset `W` of `T` such that `φ` is a monomorphism over a scheme over `T` iff this scheme maps to `W`. -/
theorem exists_monoLocus (hH : IsMultiplicativeType H) [LocallyOfFiniteType H.X.hom] [IsAffineHom G.X.hom] [LocallyOfFinitePresentation G.X.hom]
    (φ : HomSections H G T) : ∃ W : T.left.Opens, IsClosed (W : Set T.left) ∧
      ∀ ⦃T' : Over S⦄ (f : T' ⟶ T), IsMonoSections (φ.res f) ↔ ∀ t' : T'.left, f.left t' ∈ W := by
  let HT := (GroupScheme.baseChange T.hom).obj H
  let GT := (GroupScheme.baseChange T.hom).obj G
  have i1 : LocallyOfFiniteType HT.X.hom := inferInstanceAs (LocallyOfFiniteType (pullback.snd H.X.hom T.hom))
  have i2 : IsAffineHom GT.X.hom := MorphismProperty.pullback_snd (P := @IsAffineHom) G.X.hom T.hom inferInstance
  have i3 : LocallyOfFinitePresentation GT.X.hom := inferInstanceAs (LocallyOfFinitePresentation (pullback.snd G.X.hom T.hom))
  let u : HT ⟶ GT := homOfSectionsOver φ
  obtain ⟨K, C, i, q, w, -, hi, hK, hKft, -⟩ := exists_factorization_of_finitePresentation (hH.baseChange T.hom) u
  have hmono := hi.mono_hom
  -- the kernel, as a subgroup functor
  let I : SubgroupSections H T := SubgroupSections.image i
  have hI : IsMultSubgroup I := ⟨K, i, hK, hKft, hmono, rfl⟩
  have hmem {Z : Over S} (f : Z ⟶ T) (x : Z ⟶ H.X) : x ∈ I.carrier f ↔ φ.app f x = 1 := by
    have h1 : leftPoints H f x ≫ u.hom.hom = leftPoints G f (φ.app f x) := leftPoints_app φ f x
    rw [SubgroupSections.mem_image]
    constructor
    · rintro ⟨y, hy⟩
      refine (leftPoints G f).injective ?_
      rw [← h1, ← hy, map_one]
      exact hi.comp_eq_one y
    · intro hx
      rw [hx, map_one] at h1
      exact hi.exists_fac _ h1
  have hiff {T' : Over S} (f : T' ⟶ T) : IsMonoSections (φ.res f) ↔ I.res f = trivialSubgroup H T' := by
    constructor
    · intro hφ
      refine SubgroupSections.ext_mem fun Z g x ↦ ?_
      rw [SubgroupSections.mem_res, hmem]
      constructor
      · intro hx
        have h1 : (φ.res f).app g x = (φ.res f).app g 1 := by
          rw [HomSections.res_app, hx, HomSections.res_app, ← sectionsMonoidHom_apply, map_one]
        exact Subgroup.mem_bot.mpr (hφ g h1)
      · intro hx
        rw [Subgroup.mem_bot.mp hx, ← sectionsMonoidHom_apply, map_one]
    · intro hIf Z g x y hxy
      have h1 : x * y⁻¹ ∈ (I.res f).carrier g := by
        rw [SubgroupSections.mem_res, hmem, ← sectionsMonoidHom_apply, map_mul, map_inv]
        exact mul_inv_eq_one.mpr hxy
      rw [hIf] at h1
      exact mul_inv_eq_one.mp (Subgroup.mem_bot.mp h1)
  have hfg : Group.FG PUnit.{u + 1} := inferInstance
  have hclopen := isClopen_hasTypeAt (M := PUnit.{u + 1}) hI
  refine ⟨⟨{t | HasTypeAt I t PUnit.{u + 1}}, hclopen.isOpen⟩, hclopen.isClosed, fun T' f ↦ (hiff f).trans ⟨fun h t' ↦ ?_, fun h ↦ ?_⟩⟩
  · exact hasTypeAt_of_imageSections f isMonoSections_trivialSections (h.trans imageSections_trivialSections.symm) t'
  · refine (eq_of_le_of_hasTypeAt isMultSubgroup_trivialSubgroup (hI.res f) (fun Z g x hx ↦ ?_) fun t' ↦ ?_).symm
    · rw [Subgroup.mem_bot.mp hx]
      exact one_mem _
    · refine ⟨PUnit.{u + 1}, inferInstance, hfg, ?_, (hasTypeAt_res_iff f t').mpr (h t')⟩
      exact hasTypeAt_of_imageSections (𝟙 T') isMonoSections_trivialSections ((SubgroupSections.res_id _).trans imageSections_trivialSections.symm) t'

end Locus

section Scheme

variable {R : Type u} [CommRing R] {G : Grp (Over (Spec (.of R)))} [IsAffineHom G.X.hom] [LocallyOfFinitePresentation G.X.hom]
  (M : Type u) [CommGroup M] [Finite M]

omit [IsAffineHom G.X.hom] [LocallyOfFinitePresentation G.X.hom] in
/-- Restriction and composition with a homomorphism of the source. -/
lemma res_precompSections' {S : Scheme.{u}} {H' H G : Grp (Over S)} {T T' : Over S} (a : T' ⟶ T) (w : H' ⟶ H) (φ : HomSections H G T) :
    (precompSections w φ).res a = precompSections w (φ.res a) := rfl

/-- XI 3.12 a), in a corrected form: let `G` be an affine group over `Spec R`, locally of finite presentation, and `M` a finite commutative group. The functor
of the subgroups of multiplicative type and of type `M` of `G` is represented by a scheme `Q`, with a universal subgroup `k`. There is a finite étale surjective
morphism `q : E ⟶ Q`, where `E` is an affine scheme. (SGA: all finite types at the same time, any base, and the scheme is affine. This is false, because there
can be infinitely many types. For one type, "`Q` is affine" follows from the fact that `Q` is the quotient of `E` by a finite group; this is not done here.) -/
theorem exists_finiteSubgroupScheme : ∃ (Q E : Over (Spec (.of R))) (q : E ⟶ Q) (k : SubgroupSections G Q), IsAffine E.left ∧ IsFinite q.left ∧
    Etale q.left ∧ Surjective q.left ∧ IsMultSubgroup k ∧ (∀ z, HasTypeAt k z M) ∧
    ∀ ⦃T : Over (Spec (.of R))⦄ (K : SubgroupSections G T), IsMultSubgroup K → (∀ t, HasTypeAt K t M) → ∃! g : T ⟶ Q, k.res g = K := by
  have hfg : Group.FG M := inferInstance
  let H := specGrp R (MonoidAlgebra R M)
  have hH : IsMultiplicativeType H := isMultiplicativeType_specGrp R M
  have i1 : IsFinite H.X.hom := by
    have : Module.Finite R (MonoidAlgebra R M) := Module.Finite.of_basis (MonoidAlgebra.basis M R)
    exact (IsFinite.SpecMap_iff _).mpr (RingHom.finite_algebraMap.mpr this)
  have i1' : LocallyOfFiniteType H.X.hom := inferInstance
  -- the scheme of the homomorphisms, and the part where they are monomorphisms
  obtain ⟨X, ξ, hX, hXft, huniv⟩ := exists_finiteHomScheme_of_finiteType (G := G) hH
  obtain ⟨W, hWc, hW⟩ := exists_monoLocus hH ξ
  let E : Over (Spec (.of R)) := Over.mk (W.ι ≫ X.hom)
  let inE : E ⟶ X := openIncl W
  have him : Mono inE := (Over.forget _).mono_of_mono_map (inferInstanceAs (Mono W.ι))
  let ψ : HomSections H G E := ξ.res inE
  have hψ : IsMonoSections ψ := (hW inE).mpr fun e ↦ e.2
  -- the universal property of `E`
  have hEuniq {T : Over (Spec (.of R))} {a b : T ⟶ E} (h : ψ.res a = ψ.res b) : a = b := by
    have h1 : a ≫ inE = b ≫ inE := (huniv T (ψ.res a)).unique (res_comp inE a ξ) ((res_comp inE b ξ).trans h.symm)
    exact (cancel_mono inE).mp h1
  have hEex {T : Over (Spec (.of R))} (φ : HomSections H G T) (hφ : IsMonoSections φ) : ∃ a : T ⟶ E, ψ.res a = φ := by
    obtain ⟨f, hf, -⟩ := huniv T φ
    have hf : ξ.res f = φ := hf
    obtain ⟨a, ha⟩ := exists_lift_openIncl f W ((hW f).mp (by rwa [hf]))
    refine ⟨a, ?_⟩
    rw [← hf, ← ha]
    exact (res_comp inE a ξ).symm
  -- the action of the automorphisms of `M`
  let Δ := M ≃* M
  have hΔ : Finite Δ := Finite.of_injective (fun g : Δ ↦ (g : M → M)) DFunLike.coe_injective
  have hmonoAut (g : Δ) : Mono (diagAut R g).hom.hom.hom := inferInstanceAs (Mono ((Grp.forget _).mapIso (diagAut R g)).hom)
  choose ρ hρ using fun g : Δ ↦ hEex (precompSections (diagAut R g).hom ψ) (hψ.precomp (diagAut R g).hom)
  have hmul (g h : Δ) : (diagAut R h).hom ≫ (diagAut R g).hom = (diagAut R (g * h)).hom := by
    change diagMap R _ ≫ diagMap R _ = diagMap R _
    rw [diagMap_comp]
    congr 1
  have h1 : ρ 1 = 𝟙 E := hEuniq (by
    rw [hρ, res_id]
    have h2 : (diagAut R (1 : Δ)).hom = 𝟙 _ := by
      change diagMap R _ = _
      rw [← diagMap_id]
      congr 1
    rw [h2, precompSections_id])
  have hm (g h : Δ) : ρ (g * h) = ρ g ≫ ρ h := hEuniq (by
    rw [hρ, res_comp, hρ, res_precompSections', hρ, precompSections_comp, hmul])
  -- `E` is affine
  have hXa : IsAffine X.left := isAffine_of_isAffineHom X.hom
  have hWcl : IsClosedImmersion W.ι := IsClosedImmersion.of_isPreimmersion W.ι (by
    rw [Scheme.Opens.range_ι]
    exact hWc)
  have hEa : IsAffine E.left := isAffine_of_isAffineHom W.ι
  have hEft : LocallyOfFiniteType E.hom := inferInstanceAs (LocallyOfFiniteType (W.ι ≫ X.hom))
  have hadm : IsAdmissible fun g : Δ ↦ (ρ g).left := by
    have hEa' : IsAffine E.left := hEa
    refine SGA.SGA1.ExposeV.isAdmissible_of_isAffine ⟨?_, fun g h ↦ ?_⟩
    · rw [h1]
      rfl
    · rw [hm]
      rfl
  have hfree : ∀ ⦃T : Over (Spec (.of R))⦄ (a : T ⟶ E) (_ : T.left) (g : Δ), a ≫ ρ g = a → g = 1 := by
    intro T a t g hg
    have hne : Nonempty T.left := ⟨t⟩
    have h2 : precompSections (diagAut R g).hom (ψ.res a) = ψ.res a := by
      conv_rhs => rw [← hg, res_comp, hρ, res_precompSections']
    have h3 : constSections (diagMap R (g⁻¹ : Δ).toMonoidHom) T = constSections (diagMap R (MonoidHom.id M)) T := HomSections.ext_app fun Z f x ↦ by
      rw [diagMap_id]
      refine (hψ.res a) f ?_
      have h4 := congrArg (fun φ ↦ HomSections.app φ f x) h2
      refine h4.trans (congrArg _ ?_)
      exact (Category.comp_id x).symm
    have h4 := eq_of_constSections_diagMap h3
    have h5 : g⁻¹ = 1 := MulEquiv.ext fun m ↦ DFunLike.congr_fun h4 m
    exact inv_eq_one.mp h5
  let F := multSubgroupFunctor G
  let K₀ : F.obj (op E) := ⟨imageSections ψ, isMultSubgroup_imageSections hH hψ⟩
  have hK₀ (g : Δ) : F.map (ρ g).op K₀ = K₀ := Subtype.ext (by
    change (imageSections ψ).res (ρ g) = imageSections ψ
    rw [res_imageSections, hρ, imageSections_precomp_iso])
  have hcon : ∀ ⦃T : Over (Spec (.of R))⦄ (a b : T ⟶ E), F.map a.op K₀ = F.map b.op K₀ → ∀ t : T.left, ∃ (O : T.left.Opens) (g : Δ), t ∈ O ∧
      openIncl O ≫ a = openIncl O ≫ b ≫ ρ g := by
    intro T a b hab t
    have hab' : imageSections (ψ.res a) = imageSections (ψ.res b) := by
      rw [← res_imageSections, ← res_imageSections]
      exact congrArg Subtype.val hab
    let c := residuePoint t
    have hc : c.left (closedPoint _) = t := T.left.fromSpecResidueField_apply t _
    obtain ⟨v, hv⟩ := exists_aut_of_imageSections_eq _ ((ψ.res a).res c) ((ψ.res b).res c) ((hψ.res a).res c) ((hψ.res b).res c) (by
      have h2 := congrArg (fun K ↦ SubgroupSections.res c K) hab'
      exact (res_imageSections _ _).symm.trans (h2.trans (res_imageSections _ _)))
    let g : Δ := (v : Δ)⁻¹
    have hg : (diagAut R g).hom = diagMap R (v : M →* M) := by
      change diagMap R _ = _
      congr 1
    obtain ⟨O, hO, hOe⟩ := exists_opens_res_eq_of_mem hH hH (hψ.res a) (ψ.res a) (precompSections (diagAut R g).hom (ψ.res b))
      (fun Z f y ↦ ⟨y, rfl⟩) (fun Z f y ↦ by
        rw [hab']
        exact ⟨_, rfl⟩) _ c t hc (by
        rw [hv, res_precompSections', hg])
    refine ⟨O, g, hO, hEuniq ?_⟩
    rw [res_comp, hOe, res_precompSections', res_comp, res_comp, hρ]
    rfl
  -- a subgroup of type `M` comes from `E` near every point
  let eM : H ≅ Grp.mk (diagonalizableGroup (Spec (.of R)) M) := (diagonalizableGroupSpecIso (M := M) R).symm
  have hmi : Mono eM.inv.hom.hom := inferInstanceAs (Mono ((Grp.forget _).mapIso eM).inv)
  have hmh : Mono eM.hom.hom.hom := inferInstanceAs (Mono ((Grp.forget _).mapIso eM).hom)
  have hloc {T : Over (Spec (.of R))} (K : F.obj (op T)) (t : T.left) (hKt : HasTypeAt K.1 t M) : ∃ (V : Over (Spec (.of R))) (f : V ⟶ T) (v : V.left)
      (a : V ⟶ E), f.left v = t ∧ Etale f.left ∧ F.map a.op K₀ = F.map f.op K := by
    obtain ⟨V, f, v, M₀, _, _, φ₀, hf, hv, hφ₀, e⟩ := K.2.exists_etale t
    have h2 : HasTypeAt K.1 t M₀ := hv ▸ hasTypeAt_of_imageSections f hφ₀ e v
    obtain ⟨ε⟩ := h2.unique hKt
    let i := diagonalizableGroupIsoOfMulEquiv (Spec (.of R)) ε
    have hii : Mono i.inv.hom.hom := inferInstanceAs (Mono ((Grp.forget _).mapIso i).inv)
    obtain ⟨a, ha⟩ := hEex (precompSections eM.hom (precompSections i.inv φ₀)) ((hφ₀.precomp i.inv).precomp eM.hom)
    refine ⟨V, f, v, a, hv, hf, Subtype.ext ?_⟩
    change (imageSections ψ).res a = K.1.res f
    rw [res_imageSections, ha, e, imageSections_precomp_iso]
    exact imageSections_precomp_iso φ₀ i.symm
  have htype (T : Over (Spec (.of R))) (a : T ⟶ E) (t : T.left) (K : SubgroupSections G T) (hK : K = imageSections (ψ.res a)) : HasTypeAt K t M :=
    hasTypeAt_of_imageSections (𝟙 T) (φ := precompSections eM.inv (ψ.res a)) ((hψ.res a).precomp eM.inv) (by
      rw [SubgroupSections.res_id, hK]
      exact (imageSections_precomp_iso (ψ.res a) eM.symm).symm) t
  obtain ⟨Q, q, k, hqfin, hqet, hqs, hqk, hchart⟩ := exists_quotient_chart (F := F) isSheaf_multSubgroupFunctor h1 hm hadm hfree K₀ hK₀ hcon
    fun T T' K f g' hg' t' ↦ by
      have h2 : K.1.res f = imageSections (ψ.res g') := by
        rw [← res_imageSections]
        exact (congrArg Subtype.val hg').symm
      obtain ⟨V, h, v, a, hv, hh, hK⟩ := hloc K (f.left t') ((hasTypeAt_res_iff f t').mp (htype T' g' t' _ h2))
      exact ⟨V, h, v, a, hv, inferInstance, inferInstance, hK⟩
  have hqk' : k.1.res q = imageSections ψ := congrArg Subtype.val hqk
  refine ⟨Q, E, q, k.1, hEa, hqfin, hqet, hqs, k.2, fun z ↦ ?_, fun T K hK hKt ↦ ?_⟩
  · obtain ⟨e, rfl⟩ := hqs.surj z
    refine (hasTypeAt_res_iff q e).mp (htype E (𝟙 E) e _ ?_)
    rw [hqk', res_id]
  · obtain ⟨g, hg, hgu⟩ := hchart.existsUnique_lift (⟨K, hK⟩ : F.obj (op T)) fun t ↦ by
      obtain ⟨V, f, v, a, hv, -, hf⟩ := hloc (⟨K, hK⟩ : F.obj (op T)) t (hKt t)
      refine ⟨V, f, a ≫ q, v, hv, ?_⟩
      rw [← hf, ← hqk]
      exact (map_map_op F a q k).symm
    exact ⟨g, congrArg Subtype.val hg, fun g' hg' ↦ hgu g' (Subtype.ext hg')⟩


end Scheme

end SGA.SGA3.ExposeXI
