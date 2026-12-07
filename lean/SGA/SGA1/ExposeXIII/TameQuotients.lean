/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeXIII.LocallyConstantAlong
import SGA.SGA1.ExposeXIII.TameHomSheaf

/-!
# SGA 1, Exposé XIII, 2.1.4 for every sheaf of groups

Let `U = X - Y`, where `Y` is the support of a divisor with normal crossings relative to `S`.

* `isLocallyConstantFiniteSheaf_of_epi_of_field`: over a field, a quotient of a locally constant sheaf with finite values is locally constant with finite values.
* `IsTamelyRamifiedSheaf.of_epi`: a quotient of a tamely ramified sheaf of sets is tamely ramified.
* `IsTamelyRamifiedSheaf.tensor`: a product of two tamely ramified sheaves of sets is tamely ramified.

Then 2.1.4 follows, for every sheaf of groups `F` (constructible or not):

* `isTamelyRamifiedSheaf_homSheaf_of_isNormalCrossingsSupport`: if two torsors `P` and `Q` are tame, so is the contracted product `Hom(P, Q)`.
* `isTamelyRamifiedSheaf_groupSheaf_of_torsor`: if `F` has a tame torsor, `F` is tame.
* `isTamelyRamifiedSheaf_of_homOver`, `isTamelyRamifiedSheaf_changeGroup`, `map_mem_H1Tame`: the change of the structure group.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry Opposite MonoidalCategory CartesianMonoidalCategory
open AlgebraicGeometry.Scheme (etalePullback etaleYoneda)
open scoped TensorProduct

-- See the comment in `SGA.Foundations.Etale.Functoriality`.
set_option backward.isDefEq.respectTransparency false

namespace SGA.SGA1.ExposeXIII

open SGA.SGA1.ExposeV

section Field

variable {K : Type u} [Field K]

/-- Finitely many pairs of sections over a nonempty étale scheme: after a restriction, two sections of a pair are equal, or they are nowhere equal. -/
lemma exists_decided {X : Scheme.{u}} (B : Sheaf X.smallEtaleTopology (Type u)) {Z₀ : X.Etale} (z₀ : Z₀.left) {E : Type u} (x : E → B.obj.obj (op Z₀))
    (s : Finset (E × E)) : ∃ (Z : X.Etale) (b : Z ⟶ Z₀) (_ : Z.left), ∀ p ∈ s, B.obj.map b.op (x p.1) = B.obj.map b.op (x p.2) ∨
      ∀ (Z' : X.Etale) (b' : Z' ⟶ Z) (_ : Z'.left), B.obj.map (b' ≫ b).op (x p.1) ≠ B.obj.map (b' ≫ b).op (x p.2) := by
  classical
  induction s using Finset.induction with
  | empty => exact ⟨Z₀, 𝟙 _, z₀, fun p hp ↦ by simp at hp⟩
  | insert q s _ ih =>
    obtain ⟨Z, b, z, h⟩ := ih
    -- the condition stays true after a restriction
    have hres {Z' : X.Etale} (b' : Z' ⟶ Z) (p : E × E) (hp : p ∈ s) : B.obj.map (b' ≫ b).op (x p.1) = B.obj.map (b' ≫ b).op (x p.2) ∨
        ∀ (Z'' : X.Etale) (b'' : Z'' ⟶ Z') (_ : Z''.left), B.obj.map (b'' ≫ b' ≫ b).op (x p.1) ≠ B.obj.map (b'' ≫ b' ≫ b).op (x p.2) := by
      rcases h p hp with h₁ | h₁
      · left
        rw [op_comp, Functor.map_comp_apply, Functor.map_comp_apply, h₁]
      · right
        intro Z'' b'' z''
        rw [← Category.assoc]
        exact h₁ Z'' (b'' ≫ b') z''
    by_cases hq : ∃ (Z' : X.Etale) (b' : Z' ⟶ Z) (_ : Z'.left), B.obj.map (b' ≫ b).op (x q.1) = B.obj.map (b' ≫ b).op (x q.2)
    · obtain ⟨Z', b', z', h'⟩ := hq
      refine ⟨Z', b' ≫ b, z', fun p hp ↦ ?_⟩
      rcases Finset.mem_insert.1 hp with rfl | hp
      · exact Or.inl h'
      · exact hres b' p hp
    · push Not at hq
      refine ⟨Z, b, z, fun p hp ↦ ?_⟩
      rcases Finset.mem_insert.1 hp with rfl | hp
      · exact Or.inr fun Z' b' z' ↦ hq Z' b' z'
      · exact h p hp

/-- Over a field, a quotient of a locally constant sheaf with finite values is locally constant with finite values. -/
theorem isLocallyConstantFiniteSheaf_of_epi_of_field {A B : Sheaf (Spec (.of K)).smallEtaleTopology (Type u)} (hA : Scheme.IsLocallyConstantFiniteSheaf A)
    (φ : A ⟶ B) [hφ : Epi φ] : Scheme.IsLocallyConstantFiniteSheaf B := by
  classical
  rw [← Sheaf.isLocallySurjective_iff_epi] at hφ
  refine Scheme.IsLocallyConstantFiniteSheaf.of_iso (etalePullbackIdIso B) (isLocallyConstantFiniteSheaf_of_isGoodAt (t := 𝟙 (Spec (.of K))) fun z ↦ ?_)
  obtain ⟨W, e, _, w, hw, E, _, ⟨i⟩⟩ := hA z
  obtain ⟨κ⟩ := Scheme.nonempty_constantValue (i.symm ≪≫ (Scheme.etalePullbackIsoRestrict e).app A)
  let top := Scheme.Etale.top W
  let Z₀ : (Spec (.of K)).Etale := (Scheme.Etale.map e).obj top
  let x (c : E) : B.obj.obj (op Z₀) := φ.hom.app (op Z₀) (κ.γ top c)
  -- every section is locally one of the `x c`
  have hsurj (V : (Spec (.of K)).Etale) (b : V ⟶ Z₀) (v : V.left) (y : B.obj.obj (op V)) :
      ∃ (c : E) (V' : (Spec (.of K)).Etale) (r : V' ⟶ V), v ∈ Set.range r.left ∧ B.obj.map r.op y = B.obj.map (r ≫ b).op (x c) := by
    obtain ⟨V₁, r₁, v₁, ⟨a, ha⟩, hv₁⟩ := (Scheme.mem_smallEtaleTopology_iff _ _).1 (hφ.imageSieve_mem (U := V) y) v
    let b₁ : V₁ ⟶ Z₀ := r₁ ≫ b
    have hb₁ : Etale b₁.left := etale_left b₁
    let b₁' : V₁.left ⟶ W := b₁.left
    have hb₁' : Etale b₁' := hb₁
    let V₁W : W.Etale := Scheme.Etale.mk b₁'
    let m : (Scheme.Etale.map e).obj V₁W ⟶ V₁ := MorphismProperty.Over.homMk (𝟙 V₁.left) (by
      have h₁ := MorphismProperty.Over.w b₁
      refine (Category.id_comp _).trans (h₁.symm.trans ?_)
      exact congrArg (fun q : W ⟶ Spec (.of K) ↦ b₁' ≫ q) (Category.id_comp e))
    obtain ⟨V₂, a₂, c, ⟨v₂, hv₂⟩, hc⟩ := κ.exists_local V₁W (A.obj.map m.op a) v₁
    let r : (Scheme.Etale.map e).obj V₂ ⟶ V := (Scheme.Etale.map e).map a₂ ≫ m ≫ r₁
    let t : V₂ ⟶ top := MorphismProperty.Over.homMk V₂.hom (Category.comp_id _)
    have hrb : r ≫ b = (Scheme.Etale.map e).map t := by
      refine MorphismProperty.Over.Hom.ext ?_
      have h₁ : a₂.left ≫ b₁' = V₂.hom := MorphismProperty.Over.w a₂
      change (a₂.left ≫ 𝟙 _ ≫ r₁.left) ≫ b.left = V₂.hom
      rw [← h₁, Category.assoc, Category.id_comp]
      rfl
    refine ⟨c, _, r, ⟨v₂, ?_⟩, ?_⟩
    · have h₁ : r.left v₂ = r₁.left (a₂.left v₂) := by
        change (a₂.left ≫ 𝟙 _ ≫ r₁.left) v₂ = _
        rw [Category.id_comp, Scheme.Hom.comp_apply]
        rfl
      rw [h₁, hv₂, hv₁]
    · have h₁ : B.obj.map r.op y = φ.hom.app _ (A.obj.map ((Scheme.Etale.map e).map a₂).op (A.obj.map m.op a)) := by
        change B.obj.map (((Scheme.Etale.map e).map a₂ ≫ m) ≫ r₁).op y = _
        rw [op_comp, Functor.map_comp_apply, ← ha, ← NatTrans.naturality_apply, op_comp, Functor.map_comp_apply]
      have h₂ : A.obj.map ((Scheme.Etale.map e).map a₂).op (A.obj.map m.op a) = κ.γ V₂ c := hc
      have h₃ : A.obj.map ((Scheme.Etale.map e).map t).op (κ.γ top c) = κ.γ V₂ c := κ.map_γ t c
      rw [h₁, h₂, ← h₃, NatTrans.naturality_apply, hrb]
  -- a nonempty étale scheme over which the equalities are decided
  obtain ⟨Z, b, z₁, hZ⟩ := exists_decided B (Z₀ := Z₀) w x (@Finset.univ _ (Fintype.ofFinite (E × E)))
  let x' : Set.range (fun c ↦ B.obj.map b.op (x c)) → B.obj.obj (op Z) := Subtype.val
  refine ⟨Z, z₁, Set.range (fun c ↦ B.obj.map b.op (x c)), inferInstance, x', Subsingleton.elim (α := ↥(Spec (.of K))) _ _, fun p _ ↦ ⟨?_, ?_⟩⟩
  · rintro ⟨_, c, rfl⟩ ⟨_, c', rfl⟩ V a v - h
    refine Subtype.ext ?_
    change B.obj.map a.op (B.obj.map b.op (x c)) = B.obj.map a.op (B.obj.map b.op (x c')) at h
    rcases hZ (c, c') (@Finset.mem_univ _ (Fintype.ofFinite (E × E)) _) with h₁ | h₁
    · exact h₁
    · refine (h₁ V a v ?_).elim
      rw [op_comp, Functor.map_comp_apply, Functor.map_comp_apply]
      exact h
  · intro V a v y _
    obtain ⟨c, V', r, hr, h⟩ := hsurj V (a ≫ b) v y
    refine ⟨⟨_, c, rfl⟩, V', r, hr, h.trans ?_⟩
    change _ = B.obj.map (r ≫ a).op (B.obj.map b.op (x c))
    rw [← Functor.map_comp_apply, ← op_comp, Category.assoc]

/-- The condition of XIII 2.1.1 at a point: a sheaf on `Spec K` is represented by an étale `K`-algebra which is tamely ramified over `R`. -/
def IsTameAtPoint (R K : Type u) [CommRing R] [IsLocalRing R] [Field K] [Algebra R K] (A : Sheaf (Spec (.of K)).smallEtaleTopology (Type u)) : Prop :=
  ∃ (L : Type u) (_ : CommRing L) (_ : Algebra K L) (_ : Algebra.Etale K L) (_ : Algebra R L) (_ : IsScalarTower R K L),
    IsTameAlgebra R (K := K) L ∧ Nonempty (A.obj ≅ yoneda.obj (etaleSpec K L))

/-- The étale covering of `Spec K` given by an étale algebra. -/
noncomputable def specFEt (K L : Type u) [Field K] [CommRing L] [Algebra K L] [Algebra.Etale K L] : FEt (Spec (.of K)) :=
  MorphismProperty.Over.mk ⊤ (Spec.map (CommRingCat.ofHom (algebraMap K L))) ⟨by
    have : Module.Finite K L := Algebra.FormallyUnramified.finite_of_free K L
    exact (IsFinite.SpecMap_iff _).2 (RingHom.finite_algebraMap.2 this),HasRingHomProperty.Spec_iff.mpr (RingHom.etale_algebraMap.mpr inferInstance)⟩

/-- A sheaf with the same sections as a representable one is representable. -/
noncomputable def sheafIsoOfPresheafIso {A : Sheaf (Spec (.of K)).smallEtaleTopology (Type u)} {V : (Spec (.of K)).Etale} (i : A.obj ≅ yoneda.obj V) :
    A ≅ (etaleYoneda _).obj V :=
  (fullyFaithfulSheafToPresheaf _ _).preimageIso i

variable {R : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [Algebra R K] [IsFractionRing R K]

omit [IsDomain R] [IsDiscreteValuationRing R] [IsFractionRing R K] in
/-- `IsTameAtPoint` for a sheaf represented by an étale covering. -/
lemma isTameAtPoint_iff_of_fEt [IsLocalRing R] {A : Sheaf (Spec (.of K)).smallEtaleTopology (Type u)} (V : FEt (Spec (.of K)))
    (i : (etaleYoneda _).obj (fEtToEtale V) ≅ A) : IsTameAtPoint R K A ↔ ∃ (L : Type u) (_ : CommRing L) (_ : Algebra K L) (_ : Algebra.Etale K L) (_ : Algebra R L)
      (_ : IsScalarTower R K L), IsTameAlgebra R (K := K) L ∧ ∃ g : Spec (.of L) ⟶ V.left,
        IsPullback g (Spec.map (CommRingCat.ofHom (algebraMap K L))) V.hom (𝟙 _) := by
  refine exists_congr fun L ↦ exists_congr fun _ ↦ exists_congr fun _ ↦ exists_congr fun _ ↦ exists_congr fun _ ↦ exists_congr fun _ ↦
    and_congr_right fun _ ↦ ?_
  refine Iff.trans ?_ (nonempty_iso_yoneda_etaleSpec_iff (fEtToEtale V) K L (𝟙 _))
  let j : ((etalePullback (𝟙 _)).obj ((etaleYoneda _).obj (fEtToEtale V))).obj ≅ A.obj := (sheafToPresheaf _ _).mapIso (etalePullbackIdIso _ ≪≫ i)
  exact ⟨fun ⟨k⟩ ↦ ⟨j ≪≫ k⟩, fun ⟨k⟩ ↦ ⟨j.symm ≪≫ k⟩⟩

omit [IsDomain R] [IsDiscreteValuationRing R] [IsFractionRing R K] in
/-- A tame sheaf on `Spec K` is represented by an étale covering. -/
lemma IsTameAtPoint.exists_fEt [IsLocalRing R] {A : Sheaf (Spec (.of K)).smallEtaleTopology (Type u)} (hA : IsTameAtPoint R K A) :
    ∃ V : FEt (Spec (.of K)), Nonempty ((etaleYoneda _).obj (fEtToEtale V) ≅ A) := by
  obtain ⟨L, _, _, _, _, _, -, ⟨i⟩⟩ := hA
  exact ⟨specFEt K L, ⟨(sheafIsoOfPresheafIso i).symm⟩⟩

omit [IsDomain R] [IsDiscreteValuationRing R] [IsFractionRing R K] in
lemma IsTameAtPoint.of_iso [IsLocalRing R] {A B : Sheaf (Spec (.of K)).smallEtaleTopology (Type u)} (i : A ≅ B) (hA : IsTameAtPoint R K A) : IsTameAtPoint R K B := by
  obtain ⟨L, _, _, _, _, _, hL, ⟨j⟩⟩ := hA
  exact ⟨L, _, _, _, _, _, hL, ⟨(sheafToPresheaf _ _).mapIso i.symm ≪≫ j⟩⟩

/-- A quotient of a tame sheaf on `Spec K` is tame. -/
theorem IsTameAtPoint.of_epi {A B : Sheaf (Spec (.of K)).smallEtaleTopology (Type u)} (φ : A ⟶ B) [hφ : Epi φ] (hA : IsTameAtPoint R K A) : IsTameAtPoint R K B := by
  obtain ⟨V, ⟨i⟩⟩ := hA.exists_fEt
  have hVf : IsFinite (fEtToEtale V).hom := V.prop.1
  have hAl : Scheme.IsLocallyConstantFiniteSheaf A := (Scheme.isLocallyConstantFiniteSheaf_etaleYoneda (fEtToEtale V)).of_iso i
  obtain ⟨W, ⟨j⟩⟩ := exists_fEt_iso_of_isLocallyConstantFiniteSheaf (isLocallyConstantFiniteSheaf_of_epi_of_field hAl φ)
  have hψ : Epi (i.hom ≫ φ ≫ j.inv) := by
    have h₁ : Epi (φ ≫ j.inv) := epi_comp _ _
    exact epi_comp _ _
  obtain ⟨φ₁, hφ₁⟩ := (etaleYoneda _).map_surjective (i.hom ≫ φ ≫ j.inv)
  obtain ⟨ψ, rfl⟩ := (fEtHomEquiv _ _).surjective φ₁
  rw [← hφ₁] at hψ
  have hs := surjective_left_of_epi ψ hψ
  -- the algebras
  obtain ⟨M, _, _, _, _, _, hM, a, ha⟩ := (isTameAtPoint_iff_of_fEt V i).1 hA
  obtain ⟨L, _, _, _, b, hb⟩ := exists_etale_isPullback_fEt W K (𝟙 _)
  have hψw : ψ.left ≫ W.hom = V.hom := MorphismProperty.Over.w ψ
  let c : Spec (.of M) ⟶ Spec (.of L) := hb.lift (a ≫ ψ.left) (Spec.map (CommRingCat.ofHom (algebraMap K M))) (by
    rw [Category.assoc, hψw, ha.w])
  have hc₁ : c ≫ b = a ≫ ψ.left := hb.lift_fst _ _ _
  have hc₂ : c ≫ Spec.map (CommRingCat.ofHom (algebraMap K L)) = Spec.map (CommRingCat.ofHom (algebraMap K M)) := hb.lift_snd _ _ _
  have hcsq : IsPullback a c ψ.left b := IsPullback.of_bot (by rw [hc₂, hψw]; exact ha) hc₁.symm hb
  have hcs : Surjective c := MorphismProperty.of_isPullback hcsq hs
  obtain ⟨χ, hχ⟩ : ∃ χ : CommRingCat.of L ⟶ CommRingCat.of M, Spec.map χ = c := ⟨Spec.preimage c, Spec.map_preimage _⟩
  have hχ' : CommRingCat.ofHom (algebraMap K L) ≫ χ = CommRingCat.ofHom (algebraMap K M) := by
    apply Spec.map_injective
    rw [Spec.map_comp, hχ, hc₂]
  let θ : L →ₐ[K] M := { χ.hom with commutes' := fun x ↦ congr($hχ' x) }
  have hred : IsReduced L := Algebra.FormallyUnramified.isReduced_of_field K L
  have hθ : Function.Injective θ := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    have h₁ : x ∈ nilradical L := by
      rw [nilradical_eq_sInf, Ideal.mem_sInf]
      intro q hq
      obtain ⟨z, hz⟩ := hcs.surj ⟨q, hq⟩
      have h₂ : q = z.asIdeal.comap χ.hom := by
        have h₃ : Spec.map χ z = (⟨q, hq⟩ : PrimeSpectrum L) := by rw [hχ]; exact hz
        exact (congrArg PrimeSpectrum.asIdeal h₃).symm
      rw [h₂, Ideal.mem_comap]
      change θ x ∈ z.asIdeal
      rw [hx]
      exact z.asIdeal.zero_mem
    rwa [nilradical_eq_zero, Ideal.zero_eq_bot, Ideal.mem_bot] at h₁
  let _ : Algebra R L := ((algebraMap K L).comp (algebraMap R K)).toAlgebra
  have hst : IsScalarTower R K L := .of_algebraMap_eq fun _ ↦ rfl
  refine (isTameAtPoint_iff_of_fEt W j).2 ⟨L, inferInstance, inferInstance, inferInstance, inferInstance, hst, ?_, b, hb⟩
  let e : L ≃ₐ[K] θ.range := AlgEquiv.ofInjective θ hθ
  have h₁ : IsTameAlgebra R (K := K) θ.range := IsTameAlgebra.subalgebra R hM θ.range
  have : Algebra.Etale K θ.range := Algebra.Etale.of_equiv e
  exact IsTameAlgebra.of_surjective (e.symm : θ.range →ₐ[K] L) e.symm.surjective h₁

/-- A product of two tame sheaves on `Spec K` is tame. -/
theorem IsTameAtPoint.tensor {A B : Sheaf (Spec (.of K)).smallEtaleTopology (Type u)} (hA : IsTameAtPoint R K A) (hB : IsTameAtPoint R K B) :
    IsTameAtPoint R K (A ⊗ B) := by
  obtain ⟨V, ⟨i⟩⟩ := hA.exists_fEt
  obtain ⟨W, ⟨j⟩⟩ := hB.exists_fEt
  obtain ⟨e⟩ := nonempty_etaleYoneda_fEtProd_iso V W
  obtain ⟨L, _, _, _, _, _, hL, a, ha⟩ := (isTameAtPoint_iff_of_fEt V i).1 hA
  obtain ⟨M, _, _, _, _, _, hM, b, hb⟩ := (isTameAtPoint_iff_of_fEt W j).1 hB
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
  refine (isTameAtPoint_iff_of_fEt (fEtProd V W) (e ≪≫ (i ⊗ᵢ j))).2 ⟨L ⊗[K] M, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, hT, g, ?_⟩
  have h₁ : IsPullback (pM ≫ b) pL W.hom (Spec.map (CommRingCat.ofHom (algebraMap K L)) ≫ 𝟙 _) := hLM.paste_horiz hb
  have h₂ : IsPullback (g ≫ pullback.snd V.hom W.hom) pL W.hom (a ≫ V.hom) := by
    rw [hg₂, ha.w]
    exact h₁
  have h₃ : IsPullback g pL (pullback.fst V.hom W.hom) a :=
    IsPullback.of_right h₂ hg₁ (IsPullback.of_hasPullback V.hom W.hom).flip
  have h₄ := h₃.paste_vert ha
  rw [hKT] at h₄
  exact h₄

end Field

section Tame

variable {X S : Scheme.{u}} {p : X ⟶ S} {Y : Set X} {U : X.Opens} (hY : IsNormalCrossingsSupport p Y)

include hY

/-- A quotient of a tamely ramified sheaf of sets is tamely ramified. -/
theorem IsTamelyRamifiedSheaf.of_epi {A B : Sheaf (U : Scheme.{u}).smallEtaleTopology (Type u)} (φ : A ⟶ B) [Epi φ] (hA : IsTamelyRamifiedSheaf p Y U A) :
    IsTamelyRamifiedSheaf p Y U B := by
  intro Ω _ _ s y hy K _ _ _ κ hκ
  obtain ⟨_, _⟩ := normalCrossingsLocalRingStatement p Y hY Ω s y hy.1 hy.2
  have hφ : Epi ((etalePullback κ).map φ) := Functor.map_epi _ _
  exact IsTameAtPoint.of_epi (R := (pullback p s).presheaf.stalk y) ((etalePullback κ).map φ) (hA Ω s y hy K κ hκ)

/-- A product of two tamely ramified sheaves of sets is tamely ramified. -/
theorem IsTamelyRamifiedSheaf.tensor {A B : Sheaf (U : Scheme.{u}).smallEtaleTopology (Type u)} (hA : IsTamelyRamifiedSheaf p Y U A)
    (hB : IsTamelyRamifiedSheaf p Y U B) : IsTamelyRamifiedSheaf p Y U (A ⊗ B) := by
  intro Ω _ _ s y hy K _ _ _ κ hκ
  obtain ⟨_, _⟩ := normalCrossingsLocalRingStatement p Y hY Ω s y hy.1 hy.2
  let _ := Functor.Monoidal.ofChosenFiniteProducts (etalePullback κ)
  exact (IsTameAtPoint.tensor (R := (pullback p s).presheaf.stalk y) (hA Ω s y hy K κ hκ) (hB Ω s y hy K κ hκ)).of_iso (Functor.Monoidal.μIso (etalePullback κ) A B)

variable {F F' : (U : Scheme.{u}).Etaleᵒᵖ ⥤ GrpCat.{u}}

/-- **XIII 2.1.4**: let `P` and `Q` be tamely ramified torsors under a sheaf of groups `F`. Then the contracted product `P° ∧ Q = Hom(P, Q)` is tamely ramified. (In Lean all torsors are left
torsors. A right torsor is the opposite `P°` of a left torsor `P`.) -/
theorem isTamelyRamifiedSheaf_homSheaf_of_isNormalCrossingsSupport {P Q : Torsor (U : Scheme.{u}).smallEtaleTopology F} (hP : IsTamelyRamifiedSheaf p Y U P.toSheaf)
    (hQ : IsTamelyRamifiedSheaf p Y U Q.toSheaf) : IsTamelyRamifiedSheaf p Y U (Torsor.homSheaf P Q) := by
  have := epi_toHomSheaf P Q
  exact (hP.tensor hY hQ).of_epi hY (Torsor.toHomSheaf P Q)

/-- **XIII 2.1.4**: if a sheaf of groups has a tamely ramified torsor, then it is tamely ramified. -/
theorem isTamelyRamifiedSheaf_groupSheaf_of_torsor (hF : Presieve.IsSheaf (U : Scheme.{u}).smallEtaleTopology (F ⋙ forget GrpCat))
    {P : Torsor (U : Scheme.{u}).smallEtaleTopology F} (hP : IsTamelyRamifiedSheaf p Y U P.toSheaf) : IsTamelyRamifiedSheaf p Y U (groupSheaf hF) := by
  -- the map `(x, y) ↦ g`, where `g x = y`
  let δ : P.toSheaf ⊗ P.toSheaf ⟶ groupSheaf hF := ObjectProperty.homMk
    { app V := ↾fun x : P.obj.obj V × P.obj.obj V ↦ P.diff x.1 x.2
      naturality V W f := by
        refine ConcreteCategory.hom_ext _ _ fun ⟨x, y⟩ ↦ ?_
        exact (P.map_diff f x y).symm }
  have : Epi δ := by
    rw [← Sheaf.isLocallySurjective_iff_epi]
    refine ⟨fun {V} g ↦ (U : Scheme.{u}).smallEtaleTopology.superset_covering ?_ (P.nonemptySieve_mem V)⟩
    rintro W f ⟨x⟩
    let g' : F.obj (op W) := F.map f.op g
    exact ⟨show (P.toSheaf ⊗ P.toSheaf).obj.obj (op W) from (x, g' • x), P.diff_smul_self x g'⟩
  exact (hP.tensor hY hP).of_epi hY δ

/-- **XIII 2.1.4**: let `F ⟶ F'` be a map of sheaves of groups, and `P ⟶ P'` a map of torsors over it. If `F'` and the `F`-torsor `P` are tamely ramified, then the `F'`-torsor
`P'` is tamely ramified. (SGA also supposes that `F` is tamely ramified. This follows.) -/
theorem isTamelyRamifiedSheaf_of_homOver {φ : F ⟶ F'} (hF' : Presieve.IsSheaf (U : Scheme.{u}).smallEtaleTopology (F' ⋙ forget GrpCat))
    {P : Torsor (U : Scheme.{u}).smallEtaleTopology F} {P' : Torsor (U : Scheme.{u}).smallEtaleTopology F'} (h : Torsor.HomOver φ P P')
    (hF't : IsTamelyRamifiedSheaf p Y U (groupSheaf hF')) (hP : IsTamelyRamifiedSheaf p Y U P.toSheaf) : IsTamelyRamifiedSheaf p Y U P'.toSheaf := by
  -- the map `(g, x) ↦ g h(x)`
  let α : groupSheaf hF' ⊗ P.toSheaf ⟶ P'.toSheaf := ObjectProperty.homMk
    { app V := ↾fun x : F'.obj V × P.obj.obj V ↦ P'.smul V x.1 (h.hom.app V x.2)
      naturality V W f := by
        refine ConcreteCategory.hom_ext _ _ fun ⟨g, x⟩ ↦ ?_
        change P'.smul W (F'.map f g) (h.hom.app W (P.obj.map f x)) = P'.obj.map f (P'.smul V g (h.hom.app V x))
        rw [P'.map_smul, NatTrans.naturality_apply] }
  have : Epi α := by
    rw [← Sheaf.isLocallySurjective_iff_epi]
    refine ⟨fun {V} y ↦ (U : Scheme.{u}).smallEtaleTopology.superset_covering ?_ (P.nonemptySieve_mem V)⟩
    rintro W f ⟨x⟩
    let y' : P'.obj.obj (op W) := P'.obj.map f.op y
    exact ⟨show (groupSheaf hF' ⊗ P.toSheaf).obj.obj (op W) from (P'.diff (h.hom.app _ x) y', x), P'.diff_smul _ _⟩
  exact (hF't.tensor hY hP).of_epi hY α

/-- **XIII 2.1.4**: the torsor deduced from a tamely ramified torsor by a change of the structure group `F ⟶ F'` is tamely ramified, if `F'` is. -/
theorem isTamelyRamifiedSheaf_changeGroup (φ : F ⟶ F') (hF' : Presieve.IsSheaf (U : Scheme.{u}).smallEtaleTopology (F' ⋙ forget GrpCat))
    {P : Torsor (U : Scheme.{u}).smallEtaleTopology F} (hF't : IsTamelyRamifiedSheaf p Y U (groupSheaf hF')) (hP : IsTamelyRamifiedSheaf p Y U P.toSheaf) :
    IsTamelyRamifiedSheaf p Y U (P.changeGroup φ hF').toSheaf :=
  isTamelyRamifiedSheaf_of_homOver hY hF' (Torsor.toChangeGroup φ hF' P) hF't hP

/-- **XIII 2.1.4**: the canonical map `H¹(U, F) ⟶ H¹(U, F')` sends `H¹_tame(U, F)` to `H¹_tame(U, F')`, if `F'` is tamely ramified. -/
theorem map_mem_H1Tame (φ : F ⟶ F') (hF' : Presieve.IsSheaf (U : Scheme.{u}).smallEtaleTopology (F' ⋙ forget GrpCat))
    (hF't : IsTamelyRamifiedSheaf p Y U (groupSheaf hF')) {c : H1 (U : Scheme.{u}).smallEtaleTopology F} (hc : c ∈ H1Tame p Y U F) :
    H1.map φ hF' c ∈ H1Tame p Y U F' := by
  obtain ⟨P, rfl, hP⟩ := hc
  exact ⟨P.changeGroup φ hF', (H1.map_class φ hF' P).symm, isTamelyRamifiedSheaf_changeGroup hY φ hF' hF't hP⟩

end Tame

end SGA.SGA1.ExposeXIII
