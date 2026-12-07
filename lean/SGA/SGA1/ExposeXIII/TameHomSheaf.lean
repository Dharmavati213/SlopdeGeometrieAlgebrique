/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.Etale.TorsorHomSheafEtale
import SGA.SGA1.ExposeXIII.TameTorsorsBaseChange

/-!
# SGA 1, Exposé XIII, 2.1.4: tame torsors and their sheaves of morphisms

Let `P` and `Q` be torsors under a sheaf of groups on `U`, locally constant with finite values.

* `isLocallyConstantFiniteSheaf_homSheaf`: `Hom(P, Q)` is locally constant with finite values.
* `isTamelyRamifiedSheaf_homSheaf`: if `P` and `Q` are tamely ramified, so is `Hom(P, Q)`.

SGA states the second point for the contracted product of a right torsor and a left torsor; `Hom(P, Q)` is the contracted product
of the opposite of `P` and of `Q`. The proof is that of SGA: `P × Q ⟶ Hom(P, Q)` is surjective.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry Opposite MonoidalCategory CartesianMonoidalCategory
open AlgebraicGeometry.Scheme (etalePullback etaleYoneda)
open scoped TensorProduct

-- See the comment in `SGA.Foundations.Etale.Functoriality`.
set_option backward.isDefEq.respectTransparency false

namespace SGA.SGA1.ExposeXIII

open SGA.SGA1.ExposeV

/-- The inverse image along the identity is the sheaf itself. -/
noncomputable def etalePullbackIdIso {T : Scheme.{u}} (A : Sheaf T.smallEtaleTopology (Type u)) :
    (etalePullback (𝟙 T)).obj A ≅ A :=
  (Scheme.etalePullbackIsoRestrict (𝟙 T)).app A ≪≫ ObjectProperty.isoMk _ (NatIso.ofComponents (fun W ↦ A.obj.mapIso
    (show W.unop ≅ (Scheme.Etale.map (𝟙 T)).obj W.unop from MorphismProperty.Over.isoMk (Iso.refl _) (by
      refine (Category.id_comp _).trans ?_
      exact Category.comp_id W.unop.hom)).op) fun {V W} f ↦ by
        change A.obj.map _ ≫ A.obj.map _ = A.obj.map _ ≫ A.obj.map _
        rw [← A.obj.map_comp, ← A.obj.map_comp]
        refine congrArg A.obj.map (Quiver.Hom.unop_inj (MorphismProperty.Over.Hom.ext ?_))
        exact (Category.id_comp _).trans (Category.comp_id _).symm)

section LocallyConstant

variable {X : Scheme.{u}} {G : X.Etaleᵒᵖ ⥤ GrpCat.{u}} (P Q : Torsor X.smallEtaleTopology G)

/-- A section of `P` over an étale `V` identifies `Hom(P, Q)` and `Q` on `V`. -/
noncomputable def restrictHomSheafIso {V : Scheme.{u}} (v : V ⟶ X) [Etale v] (p : P.obj.obj (op (Scheme.Etale.mk v))) :
    (Scheme.etaleRestrict v).obj (Torsor.homSheaf P Q) ≅ (Scheme.etaleRestrict v).obj Q.toSheaf :=
  let c (W : V.Etale) : (Scheme.Etale.map v).obj W ⟶ Scheme.Etale.mk v := MorphismProperty.Over.homMk W.hom rfl
  let pW (W : V.Etale) : P.obj.obj (op ((Scheme.Etale.map v).obj W)) := P.obj.map (c W).op p
  Torsor.sheafIsoOfEquiv (fun W ↦ (Torsor.homSheafEquiv P Q ((Scheme.Etale.map v).obj W)).trans
    (Equiv.ofBijective _ (Torsor.homEvalAt_bijective (pW W)))) fun W W' f φ ↦ by
      obtain ⟨φ, rfl⟩ := (Torsor.homShrink P Q ((Scheme.Etale.map v).obj W)).surjective φ
      have hc : (Scheme.Etale.map v).map f ≫ c W = c W' := MorphismProperty.Over.Hom.ext (MorphismProperty.Over.w f)
      have hp : pW W' = P.obj.map ((Scheme.Etale.map v).map f).op (pW W) := by
        change P.obj.map (c W').op p = P.obj.map _ (P.obj.map (c W).op p)
        rw [← hc, op_comp, Functor.map_comp_apply]
      have h₁ := Torsor.homPresheaf_map P Q ((Scheme.Etale.map v).map f) φ
      change Torsor.homEvalAt ((Torsor.homShrink P Q _).symm ((Torsor.homPresheaf P Q).map ((Scheme.Etale.map v).map f).op
        (Torsor.homShrink P Q _ φ))) (pW W') = Q.obj.map ((Scheme.Etale.map v).map f).op
          (Torsor.homEvalAt ((Torsor.homShrink P Q _).symm (Torsor.homShrink P Q _ φ)) (pW W))
      rw [h₁, Equiv.symm_apply_apply, Equiv.symm_apply_apply, hp]
      exact Torsor.homEvalAt_homRestrict _ φ (pW W)

/-- If `Q` is locally constant with finite values, so is `Hom(P, Q)`. -/
theorem isLocallyConstantFiniteSheaf_homSheaf (hQ : Scheme.IsLocallyConstantFiniteSheaf Q.toSheaf) :
    Scheme.IsLocallyConstantFiniteSheaf (Torsor.homSheaf P Q) := by
  intro x
  obtain ⟨Z, f, z, ⟨p⟩, hz⟩ := (Scheme.mem_smallEtaleTopology_iff _ _).1 (P.nonemptySieve_mem (Scheme.Etale.top X)) x
  let v : Z.left ⟶ X := Z.hom
  have hv : Etale v := Z.prop
  have hZ : Scheme.Etale.mk v ≅ Z := MorphismProperty.Over.isoMk (Iso.refl _) (by simp [v])
  let j : (etalePullback v).obj (Torsor.homSheaf P Q) ≅ (etalePullback v).obj Q.toSheaf :=
    (Scheme.etalePullbackIsoRestrict v).app _ ≪≫ restrictHomSheafIso P Q v (P.obj.map hZ.hom.op p) ≪≫
      ((Scheme.etalePullbackIsoRestrict v).app _).symm
  obtain ⟨W, e, _, w, hw, E, hE, ⟨i⟩⟩ := ((hQ.etalePullback v).of_iso j.symm) z
  have hfz : v z = x := by
    have h₁ : f.left = v := (Category.comp_id _).symm.trans (MorphismProperty.Over.w f)
    exact congr($h₁.symm z).trans hz
  refine ⟨W, e ≫ v, inferInstance, w, ?_, E, hE, ⟨((Scheme.etalePullbackComp e v).app _).symm ≪≫ i⟩⟩
  rw [Scheme.Hom.comp_apply, hw, hfz]

/-- The map `P × Q ⟶ Hom(P, Q)` is an epimorphism. -/
lemma epi_toHomSheaf : Epi (Torsor.toHomSheaf P Q) := by
  rw [← Sheaf.isLocallySurjective_iff_epi]
  refine ⟨fun {U} s ↦ ?_⟩
  refine X.smallEtaleTopology.superset_covering ?_ (P.nonemptySieve_mem U)
  rintro V f ⟨p⟩
  obtain ⟨φ, hφ⟩ := (Torsor.homShrink P Q V).surjective ((Torsor.homSheaf P Q).obj.map f.op s)
  refine ⟨show (P.toSheaf ⊗ Q.toSheaf).obj.obj (op V) from (p, Torsor.homEvalAt φ p), ?_⟩
  refine (Torsor.toHomSheaf_hom_app P Q p _).trans ?_
  rw [← hφ]
  exact congrArg _ (Torsor.over_hom_ext p (Torsor.homEvalAt_homOfSections p _))

end LocallyConstant

section Tame

variable {X S : Scheme.{u}} {p : X ⟶ S} {Y : Set X} {U : X.Opens}

/-- An étale covering of `U` which is tamely ramified at a geometric point of `S`. -/
abbrev IsTameFEtAt (p : X ⟶ S) (Y : Set X) {U : X.Opens} (V : FEt (U : Scheme.{u})) (Ω : Type u) [Field Ω] [IsAlgClosed Ω]
    (s : Spec (.of Ω) ⟶ S) : Prop :=
  IsTamelyRamifiedSheafAt p Y U ((etaleYoneda _).obj (fEtToEtale V)) Ω s

/-- Tameness of an étale covering, in terms of its fibres at the generic points concerned. -/
lemma isTameFEtAt_iff {V : FEt (U : Scheme.{u})} {Ω : Type u} [Field Ω] [IsAlgClosed Ω] {s : Spec (.of Ω) ⟶ S} :
    IsTameFEtAt p Y V Ω s ↔ ∀ (y : ↥(pullback p s)), IsMaximalPointOf ((pullback.fst p s) ⁻¹' Y) y →
      ∀ (K : Type u) [Field K] [Algebra ((pullback p s).presheaf.stalk y) K]
        [IsFractionRing ((pullback p s).presheaf.stalk y) K] (κ : Spec (.of K) ⟶ U),
        κ ≫ U.ι = Spec.map (CommRingCat.ofHom (algebraMap ((pullback p s).presheaf.stalk y) K)) ≫
          (pullback p s).fromSpecStalk y ≫ pullback.fst p s →
        ∃ (L : Type u) (_ : CommRing L) (_ : Algebra K L) (_ : Algebra.Etale K L)
          (_ : Algebra ((pullback p s).presheaf.stalk y) L)
          (_ : IsScalarTower ((pullback p s).presheaf.stalk y) K L),
          IsTameAlgebra ((pullback p s).presheaf.stalk y) (K := K) L ∧
          ∃ g : Spec (.of L) ⟶ V.left, IsPullback g (Spec.map (CommRingCat.ofHom (algebraMap K L))) V.hom κ := by
  refine forall_congr' fun y ↦ forall_congr' fun hy ↦ forall_congr' fun K ↦ ?_
  refine forall_congr' fun _ ↦ forall_congr' fun _ ↦ forall_congr' fun _ ↦ forall_congr' fun κ ↦ forall_congr' fun hκ ↦ ?_
  refine exists_congr fun L ↦ exists_congr fun _ ↦ exists_congr fun _ ↦ exists_congr fun _ ↦ exists_congr fun _ ↦
    exists_congr fun _ ↦ and_congr_right fun _ ↦ ?_
  exact nonempty_iso_yoneda_etaleSpec_iff (fEtToEtale V) K L κ

/-- If `V ⟶ W` is a surjective map of étale coverings of `U` and `V` is tame, so is `W`. -/
theorem IsTameFEtAt.of_surjective
    (hdvr : ∀ (Ω : Type u) [Field Ω] [IsAlgClosed Ω] (s : Spec (.of Ω) ⟶ S) (y : ↥(pullback p s)),
      IsMaximalPointOf ((pullback.fst p s) ⁻¹' Y) y →
        ∃ _ : IsDomain ((pullback p s).presheaf.stalk y), IsDiscreteValuationRing ((pullback p s).presheaf.stalk y))
    {V W : FEt (U : Scheme.{u})} (φ : V ⟶ W) (hφ : Surjective φ.left) {Ω : Type u}
    [Field Ω] [IsAlgClosed Ω] {s : Spec (.of Ω) ⟶ S} (hV : IsTameFEtAt p Y V Ω s) : IsTameFEtAt p Y W Ω s := by
  rw [isTameFEtAt_iff] at hV ⊢
  intro y hy K _ _ _ κ hκ
  obtain ⟨_, _⟩ := hdvr Ω s y hy
  obtain ⟨M, _, _, _, _, _, hM, a, ha⟩ := hV y hy K κ hκ
  obtain ⟨L, _, _, _, b, hb⟩ := exists_etale_isPullback_fEt W K κ
  have hφw : φ.left ≫ W.hom = V.hom := MorphismProperty.Over.w φ
  let c : Spec (.of M) ⟶ Spec (.of L) := hb.lift (a ≫ φ.left) (Spec.map (CommRingCat.ofHom (algebraMap K M))) (by
    rw [Category.assoc, hφw, ha.w])
  have hc₁ : c ≫ b = a ≫ φ.left := hb.lift_fst _ _ _
  have hc₂ : c ≫ Spec.map (CommRingCat.ofHom (algebraMap K L)) = Spec.map (CommRingCat.ofHom (algebraMap K M)) := hb.lift_snd _ _ _
  have hcsq : IsPullback a c φ.left b := IsPullback.of_bot (by rw [hc₂, hφw]; exact ha) hc₁.symm hb
  have hcs : Surjective c := MorphismProperty.of_isPullback hcsq hφ
  obtain ⟨ψ, hψ⟩ : ∃ ψ : CommRingCat.of L ⟶ CommRingCat.of M, Spec.map ψ = c := ⟨Spec.preimage c, Spec.map_preimage _⟩
  have hψ' : CommRingCat.ofHom (algebraMap K L) ≫ ψ = CommRingCat.ofHom (algebraMap K M) := by
    apply Spec.map_injective
    rw [Spec.map_comp, hψ, hc₂]
  let θ : L →ₐ[K] M := { ψ.hom with commutes' := fun x ↦ congr($hψ' x) }
  -- `θ` is injective
  have hred : IsReduced L := Algebra.FormallyUnramified.isReduced_of_field K L
  have hθ : Function.Injective θ := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    have h₁ : x ∈ nilradical L := by
      rw [nilradical_eq_sInf, Ideal.mem_sInf]
      intro q hq
      obtain ⟨z, hz⟩ := hcs.surj ⟨q, hq⟩
      have h₂ : q = z.asIdeal.comap ψ.hom := by
        have h₃ : Spec.map ψ z = (⟨q, hq⟩ : PrimeSpectrum L) := by rw [hψ]; exact hz
        exact (congrArg PrimeSpectrum.asIdeal h₃).symm
      rw [h₂, Ideal.mem_comap]
      change θ x ∈ z.asIdeal
      rw [hx]
      exact z.asIdeal.zero_mem
    rwa [nilradical_eq_zero, Ideal.zero_eq_bot, Ideal.mem_bot] at h₁
  let _ : Algebra ((pullback p s).presheaf.stalk y) L :=
    ((algebraMap K L).comp (algebraMap ((pullback p s).presheaf.stalk y) K)).toAlgebra
  have hst : IsScalarTower ((pullback p s).presheaf.stalk y) K L := .of_algebraMap_eq fun _ ↦ rfl
  refine ⟨L, inferInstance, inferInstance, inferInstance, inferInstance, hst, ?_, b, hb⟩
  let e : L ≃ₐ[K] θ.range := AlgEquiv.ofInjective θ hθ
  have h₁ : IsTameAlgebra ((pullback p s).presheaf.stalk y) (K := K) θ.range :=
    IsTameAlgebra.subalgebra ((pullback p s).presheaf.stalk y) hM θ.range
  have : Algebra.Etale K θ.range := Algebra.Etale.of_equiv e
  exact IsTameAlgebra.of_surjective (e.symm : θ.range →ₐ[K] L) e.symm.surjective h₁

/-- A product of tame étale coverings is tame. -/
theorem IsTameFEtAt.prod
    (hdvr : ∀ (Ω : Type u) [Field Ω] [IsAlgClosed Ω] (s : Spec (.of Ω) ⟶ S) (y : ↥(pullback p s)),
      IsMaximalPointOf ((pullback.fst p s) ⁻¹' Y) y →
        ∃ _ : IsDomain ((pullback p s).presheaf.stalk y), IsDiscreteValuationRing ((pullback p s).presheaf.stalk y))
    {V W : FEt (U : Scheme.{u})} {Ω : Type u} [Field Ω] [IsAlgClosed Ω] {s : Spec (.of Ω) ⟶ S}
    (hV : IsTameFEtAt p Y V Ω s) (hW : IsTameFEtAt p Y W Ω s) : IsTameFEtAt p Y (fEtProd V W) Ω s := by
  rw [isTameFEtAt_iff] at hV hW ⊢
  intro y hy K _ _ _ κ hκ
  obtain ⟨_, _⟩ := hdvr Ω s y hy
  obtain ⟨L, _, _, _, _, _, hL, a, ha⟩ := hV y hy K κ hκ
  obtain ⟨M, _, _, _, _, _, hM, b, hb⟩ := hW y hy K κ hκ
  let _ : Algebra.Etale K (L ⊗[K] M) := Algebra.Etale.comp K L _
  have hT := hL.tensorProduct _ hM
  let pL : Spec (.of (L ⊗[K] M)) ⟶ Spec (.of L) := Spec.map (CommRingCat.ofHom (algebraMap L (L ⊗[K] M)))
  let pM : Spec (.of (L ⊗[K] M)) ⟶ Spec (.of M) :=
    Spec.map (CommRingCat.ofHom (S := L ⊗[K] M) Algebra.TensorProduct.includeRight.toRingHom)
  have hLM : IsPullback pM pL (Spec.map (CommRingCat.ofHom (algebraMap K M))) (Spec.map (CommRingCat.ofHom (algebraMap K L))) :=
    (isPullback_SpecMap_of_isPushout _ _ _ _ (CommRingCat.isPushout_tensorProduct K L M)).flip
  have hKT : pL ≫ Spec.map (CommRingCat.ofHom (algebraMap K L)) = Spec.map (CommRingCat.ofHom (algebraMap K (L ⊗[K] M))) := by
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, ← IsScalarTower.algebraMap_eq]
  let g : Spec (.of (L ⊗[K] M)) ⟶ (fEtProd V W).left := pullback.lift (pL ≫ a) (pM ≫ b) (by
    rw [Category.assoc, Category.assoc, ha.w, hb.w, reassoc_of% hLM.w])
  have hg₁ : g ≫ pullback.fst V.hom W.hom = pL ≫ a := pullback.lift_fst _ _ _
  have hg₂ : g ≫ pullback.snd V.hom W.hom = pM ≫ b := pullback.lift_snd _ _ _
  refine ⟨L ⊗[K] M, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, hT, g, ?_⟩
  have h₁ : IsPullback (pM ≫ b) pL W.hom (Spec.map (CommRingCat.ofHom (algebraMap K L)) ≫ κ) := hLM.paste_horiz hb
  have h₂ : IsPullback (g ≫ pullback.snd V.hom W.hom) pL W.hom (a ≫ V.hom) := by
    rw [hg₂, ha.w]
    exact h₁
  have h₃ : IsPullback g pL (pullback.fst V.hom W.hom) a :=
    IsPullback.of_right h₂ hg₁ (IsPullback.of_hasPullback V.hom W.hom).flip
  have h₄ := h₃.paste_vert ha
  rw [hKT] at h₄
  exact h₄

/-- If a surjective map of étale coverings exists at the level of sheaves, it is surjective. -/
lemma surjective_left_of_epi {T : Scheme.{u}} {V W : FEt T} (φ : V ⟶ W) (h : Epi ((etaleYoneda T).map (fEtHomEquiv V W φ))) :
    Surjective φ.left := by
  rw [← Sheaf.isLocallySurjective_iff_epi] at h
  refine ⟨fun w ↦ ?_⟩
  obtain ⟨Z, f, z, ⟨a, ha⟩, hz⟩ := (Scheme.mem_smallEtaleTopology_iff _ _).1
    (h.imageSieve_mem (U := fEtToEtale W) (show ((etaleYoneda T).obj (fEtToEtale W)).obj.obj (op _) from 𝟙 (fEtToEtale W))) w
  have ha' : a ≫ fEtHomEquiv V W φ = f := by
    have h₁ : a ≫ fEtHomEquiv V W φ = f ≫ 𝟙 _ := ha
    rw [h₁, Category.comp_id]
  refine ⟨a.left z, ?_⟩
  have h₁ : a.left ≫ φ.left = f.left := congr(($ha').left)
  exact (Scheme.Hom.comp_apply _ _ _).symm.trans (congr($h₁ z).trans hz)

/-- A locally constant sheaf of finite sets is represented by an étale covering. -/
lemma exists_fEt_iso_of_isLocallyConstantFiniteSheaf {T : Scheme.{u}} {A : Sheaf T.smallEtaleTopology (Type u)}
    (hA : Scheme.IsLocallyConstantFiniteSheaf A) : ∃ V : FEt T, Nonempty ((etaleYoneda _).obj (fEtToEtale V) ≅ A) := by
  obtain ⟨V, hV, ⟨e⟩⟩ := exists_etaleYoneda_iso hA
  have hVet : Etale V.hom := V.prop
  let V₁ : FEt T := MorphismProperty.Over.mk ⊤ V.hom ⟨hV, hVet⟩
  have hV₁ : fEtToEtale V₁ ≅ V := MorphismProperty.Over.isoMk (Iso.refl _) (by simp; rfl)
  exact ⟨V₁, ⟨(etaleYoneda _).mapIso hV₁ ≪≫ e⟩⟩

/-- XIII 2.1.4, after an inverse image: let `P` and `Q` be torsors on a scheme `T` under a locally constant sheaf of finite groups,
and `c : U ⟶ T`. If the inverse images of `P` and `Q` on `U` are tamely ramified, so is that of `Hom(P, Q)`. -/
theorem isTamelyRamifiedSheaf_etalePullback_homSheaf
    (hdvr : ∀ (Ω : Type u) [Field Ω] [IsAlgClosed Ω] (s : Spec (.of Ω) ⟶ S) (y : ↥(pullback p s)),
      IsMaximalPointOf ((pullback.fst p s) ⁻¹' Y) y →
        ∃ _ : IsDomain ((pullback p s).presheaf.stalk y), IsDiscreteValuationRing ((pullback p s).presheaf.stalk y))
    {T : Scheme.{u}} (c : (U : Scheme.{u}) ⟶ T) {G : T.Etaleᵒᵖ ⥤ GrpCat.{u}}
    (hG : Presieve.IsSheaf T.smallEtaleTopology (G ⋙ forget GrpCat)) (hfin : IsLocallyConstantConstructible (groupSheaf hG))
    {P Q : Torsor T.smallEtaleTopology G} (hP : IsTamelyRamifiedSheaf p Y U ((etalePullback c).obj P.toSheaf))
    (hQ : IsTamelyRamifiedSheaf p Y U ((etalePullback c).obj Q.toSheaf)) :
    IsTamelyRamifiedSheaf p Y U ((etalePullback c).obj (Torsor.homSheaf P Q)) := by
  have hP' := (Scheme.isLocallyConstantFiniteSheaf_torsor hG hfin P).etalePullback c
  have hQ' := (Scheme.isLocallyConstantFiniteSheaf_torsor hG hfin Q)
  obtain ⟨V, ⟨eV⟩⟩ := exists_fEt_iso_of_isLocallyConstantFiniteSheaf hP'
  obtain ⟨W, ⟨eW⟩⟩ := exists_fEt_iso_of_isLocallyConstantFiniteSheaf (hQ'.etalePullback c)
  obtain ⟨Z, ⟨eZ⟩⟩ := exists_fEt_iso_of_isLocallyConstantFiniteSheaf ((isLocallyConstantFiniteSheaf_homSheaf P Q hQ').etalePullback c)
  obtain ⟨e⟩ := nonempty_etaleYoneda_fEtProd_iso V W
  let _ := Functor.Monoidal.ofChosenFiniteProducts (etalePullback c)
  let μ := Functor.LaxMonoidal.μ (etalePullback c) P.toSheaf Q.toSheaf
  let ψ : (etaleYoneda _).obj (fEtToEtale (fEtProd V W)) ⟶ (etaleYoneda _).obj (fEtToEtale Z) :=
    (e ≪≫ (eV ⊗ᵢ eW)).hom ≫ μ ≫ (etalePullback c).map (Torsor.toHomSheaf P Q) ≫ eZ.inv
  have hψ : Epi ψ := by
    have h₀ := epi_toHomSheaf P Q
    have h₁ : Epi ((etalePullback c).map (Torsor.toHomSheaf P Q)) := Functor.map_epi _ _
    have h₂ : Epi ((etalePullback c).map (Torsor.toHomSheaf P Q) ≫ eZ.inv) := epi_comp _ _
    have h₃ : Epi (e ≪≫ (eV ⊗ᵢ eW)).hom := IsIso.epi_of_iso _
    have h₄ : Epi μ := IsIso.epi_of_iso _
    have h₅ : Epi (μ ≫ (etalePullback c).map (Torsor.toHomSheaf P Q) ≫ eZ.inv) := epi_comp _ _
    exact epi_comp _ _
  obtain ⟨φ₁, hφ₁⟩ := (etaleYoneda _).map_surjective ψ
  obtain ⟨φ, rfl⟩ := (fEtHomEquiv _ _).surjective φ₁
  rw [← hφ₁] at hψ
  have hs := surjective_left_of_epi φ hψ
  intro Ω _ _ s
  have h₁ : IsTameFEtAt p Y V Ω s := (hP Ω s).of_iso eV.symm
  have h₂ : IsTameFEtAt p Y W Ω s := (hQ Ω s).of_iso eW.symm
  exact ((h₁.prod hdvr h₂).of_surjective hdvr φ hs).of_iso eZ

/-- XIII 2.1.4: if `P` and `Q` are tamely ramified torsors under a locally constant sheaf of finite groups, the sheaf `Hom(P, Q)` is
tamely ramified. SGA: the contracted product of a right and a left torsor, for any sheaf of groups. -/
theorem isTamelyRamifiedSheaf_homSheaf
    (hdvr : ∀ (Ω : Type u) [Field Ω] [IsAlgClosed Ω] (s : Spec (.of Ω) ⟶ S) (y : ↥(pullback p s)),
      IsMaximalPointOf ((pullback.fst p s) ⁻¹' Y) y →
        ∃ _ : IsDomain ((pullback p s).presheaf.stalk y), IsDiscreteValuationRing ((pullback p s).presheaf.stalk y))
    {G : (U : Scheme.{u}).Etaleᵒᵖ ⥤ GrpCat.{u}} (hG : Presieve.IsSheaf (U : Scheme.{u}).smallEtaleTopology (G ⋙ forget GrpCat))
    (hfin : IsLocallyConstantConstructible (groupSheaf hG)) {P Q : Torsor (U : Scheme.{u}).smallEtaleTopology G}
    (hP : IsTamelyRamifiedSheaf p Y U P.toSheaf) (hQ : IsTamelyRamifiedSheaf p Y U Q.toSheaf) :
    IsTamelyRamifiedSheaf p Y U (Torsor.homSheaf P Q) := by
  exact (isTamelyRamifiedSheaf_etalePullback_homSheaf hdvr (𝟙 _) hG hfin (hP.of_iso (etalePullbackIdIso _).symm)
    (hQ.of_iso (etalePullbackIdIso _).symm)).of_iso (etalePullbackIdIso _)

end Tame

end SGA.SGA1.ExposeXIII
