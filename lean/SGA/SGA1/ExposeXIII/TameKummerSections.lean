/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.Etale.SectionMapDescent
import SGA.Foundations.Etale.SectionMapRestrict
import SGA.SGA1.ExposeXIII.TameBaseChangeFromBase
import SGA.SGA1.ExposeXIII.TameComparison
import SGA.SGA1.ExposeXIII.TameKummerStratum
import SGA.SGA1.ExposeXIII.TameTorsorsStrictlyLocal

/-!
# SGA 1, Exposé XIII, 5.7 and 2.4: sections over the Kummer coverings

Notation of `SGA.SGA1.ExposeXIII.TameComparison`: `X' ⟶ X` over `S' ⟶ S`, a point of the divisor, `Ū' ⟶ Ū`, and the Kummer
covering `K` of `Ū` of level `n`.

* `isCoveredBy_kummer_fibreProd`: each point of `K ×_Ū K` is in the image of a map `K ⟶ K ×_Ū K`.
* `isPullback_kummerComparison`: the inverse image of `K` on `Ū'` is the Kummer covering `K'` of `Ū'`.
* `bijective_family_kummer`: let `G` be a sheaf of sets on `S`. The sections over `K` of the inverse image of `G` are the same as the
  sections over `K'`. Both are the stalk of `G`.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry Opposite IsLocalRing TopologicalSpace
open AlgebraicGeometry.Scheme (SectionMap etalePullback RestrictsBijectively)

-- See the comment in `SGA.Foundations.Etale.Functoriality`.
set_option backward.isDefEq.respectTransparency false

namespace SGA.SGA1.ExposeXIII

open SGA.SGA1.ExposeV

/-- Two maps from a connected scheme to a scheme étale and separated over a base are equal, if they agree at a geometric point. -/
lemma eq_of_etale_of_point_eq {Z V B : Scheme.{u}} (π : V ⟶ B) [Etale π] [IsSeparated π] [ConnectedSpace Z] {a b : Z ⟶ V}
    (h : a ≫ π = b ≫ π) {P : Scheme.{u}} [Nonempty P] (ζ : P ⟶ Z) (hζ : ζ ≫ a = ζ ≫ b) : a = b := by
  let l : Z ⟶ pullback π π := pullback.lift a b h
  let e := pullback.fst l (pullback.diagonal π)
  have hcl : IsClosedImmersion e := inferInstance
  have hop : IsOpenImmersion e := inferInstance
  have hne : (Set.range e).Nonempty := by
    obtain ⟨x⟩ := ‹Nonempty P›
    have w : ζ ≫ l = (ζ ≫ a) ≫ pullback.diagonal π := by
      apply pullback.hom_ext
      · simp [l]
      · simp [l, hζ]
    exact ⟨_, pullback.lift ζ (ζ ≫ a) w x, rfl⟩
  have hr : Set.range e = Set.univ :=
    IsClopen.eq_univ ⟨e.isClosedEmbedding.isClosed_range, e.isOpenEmbedding.isOpen_range⟩ hne
  have hs : Surjective e := ⟨Set.range_eq_univ.mp hr⟩
  have hiso : IsIso e := isIso_of_isOpenImmersion_of_opensRange_eq_top e (Opens.ext hr)
  rw [← cancel_epi e]
  have hc : e ≫ l = pullback.snd l (pullback.diagonal π) ≫ pullback.diagonal π := pullback.condition
  have h₁ := congr($hc ≫ pullback.fst π π)
  have h₂ := congr($hc ≫ pullback.snd π π)
  simp only [l, Category.assoc, pullback.lift_fst, pullback.lift_snd, pullback.diagonal_fst, pullback.diagonal_snd] at h₁ h₂
  rw [h₁, h₂]

section Cover

variable {X S : Scheme.{u}} {Ω : Type u} [Field Ω] [IsSepClosed Ω] (ξ : Spec (.of Ω) ⟶ X) {ι : Type} [Finite ι] {f : ι → Γ(X, ⊤)}
  {n : {i | ξ.imagePoint ∈ X.zeroLocus {f i}} → ℕ} (hn : ∀ i, IsUnit (n i : ξ.strictLocalization))

/-- The automorphisms of a Kummer covering, in the étale site. -/
noncomputable def kummerEtaleScale (ζ : ∀ i, rootsOfUnity (n i) ξ.strictLocalization) :
    kummerEtale ξ f n hn ⟶ kummerEtale ξ f n hn :=
  MorphismProperty.Over.homMk (kummerOpenHom ξ (kummerScale ξ ζ)) (kummerOpenHom_kummerRestrict ξ _)

omit [Finite ι] in
/-- Each point of `K ×_Ū K` is in the image of a map `K ⟶ K ×_Ū K`, for a Kummer covering `K`. -/
lemma isCoveredBy_kummer_fibreProd [Finite ι] : Scheme.Etale.IsCoveredBy (kummerEtale ξ f n hn)
    (Scheme.Etale.fibreProd (kummerEtale ξ f n hn) (kummerEtale ξ f n hn)) := fun z ↦ by
  let K := kummerEtale ξ f n hn
  let κ := ((Scheme.Etale.fibreProd K K).left).residueField z
  let ζ₀ : Spec κ ⟶ (Scheme.Etale.fibreProd K K).left := (Scheme.Etale.fibreProd K K).left.fromSpecResidueField z
  let p₁ : (Scheme.Etale.fibreProd K K).left ⟶ kummerOpen ξ n := (Scheme.Etale.fibreFst K K).left
  let p₂ : (Scheme.Etale.fibreProd K K).left ⟶ kummerOpen ξ n := (Scheme.Etale.fibreSnd K K).left
  have hp : p₁ ≫ kummerRestrict ξ n = p₂ ≫ kummerRestrict ξ n := pullback.condition
  obtain ⟨ζ, hζ, -⟩ := exists_kummerCoord_eq ξ hn (K := κ) (b := ζ₀ ≫ p₁) (b' := ζ₀ ≫ p₂) rfl
    (by rw [Category.assoc, Category.assoc, hp])
  let s : K ⟶ Scheme.Etale.fibreProd K K := Scheme.Etale.prodLift (𝟙 K) (kummerEtaleScale ξ hn ζ)
  have hs : (ζ₀ ≫ p₁) ≫ s.left = ζ₀ := by
    apply pullback.hom_ext
    · rw [Category.assoc, Category.assoc]
      have h₁ : s.left ≫ pullback.fst K.hom K.hom = 𝟙 _ :=
        congrArg (fun r : K ⟶ K ↦ r.left) (Scheme.Etale.prodLift_fst (𝟙 K) (kummerEtaleScale ξ hn ζ))
      refine (congrArg (fun r ↦ ζ₀ ≫ p₁ ≫ r) h₁).trans ?_
      exact congrArg (ζ₀ ≫ ·) (Category.comp_id p₁)
    · rw [Category.assoc, Category.assoc]
      have h₁ : s.left ≫ pullback.snd K.hom K.hom = kummerOpenHom ξ (kummerScale ξ ζ) :=
        congrArg (fun r : K ⟶ K ↦ r.left) (Scheme.Etale.prodLift_snd (𝟙 K) (kummerEtaleScale ξ hn ζ))
      refine (congrArg (fun r ↦ ζ₀ ≫ p₁ ≫ r) h₁).trans ?_
      exact (Category.assoc _ _ _).symm.trans hζ.symm
  refine ⟨s, (ζ₀ ≫ p₁) (closedPoint κ), ?_⟩
  refine (Scheme.Hom.comp_apply (ζ₀ ≫ p₁) s.left _).symm.trans (congr($hs (closedPoint κ)).trans ?_)
  exact Scheme.fromSpecResidueField_apply _ _

variable {p : X ⟶ S} (hf : IsStrictNormalCrossings p f) (hξ : ξ.imagePoint ∈ ⋃ i, X.zeroLocus {f i})

include hf hξ in
/-- The fibre product of two maps from a Kummer covering `K` to a separated scheme is covered by `K`. -/
lemma isCoveredBy_kummer_fibreOver {V : (complementOpens ξ f : Scheme.{u}).Etale} [IsSeparated V.hom] (s t : kummerEtale ξ f n hn ⟶ V) :
    Scheme.Etale.IsCoveredBy (kummerEtale ξ f n hn) (Scheme.Etale.fibreOver s t) := fun z ↦ by
  let K := kummerEtale ξ f n hn
  have hKc : ConnectedSpace K.left :=
    connectedSpace_kummer_complement ξ n hf hξ (fun i ↦ Nat.pos_of_ne_zero (IsStrictlyHenselian.natCast_ne_zero (hn i))) hn
  have hV : Etale V.hom := V.prop
  let l : Scheme.Etale.fibreOver s t ⟶ Scheme.Etale.fibreProd K K :=
    Scheme.Etale.prodLift (Scheme.Etale.fibreOverFst s t) (Scheme.Etale.fibreOverSnd s t)
  obtain ⟨r, k, hk⟩ := isCoveredBy_kummer_fibreProd ξ hn (l.left z)
  let a : K ⟶ K := r ≫ Scheme.Etale.fibreFst K K
  let b : K ⟶ K := r ≫ Scheme.Etale.fibreSnd K K
  -- the two maps to `V` agree at the point
  obtain ⟨y, hy₁, hy₂⟩ := Scheme.Pullback.exists_preimage_pullback (f := r.left) (g := l.left) k z hk
  let ζ := pullback.fst r.left l.left
  have hne : Nonempty ↥(pullback r.left l.left) := ⟨y⟩
  have hl₁ : l ≫ Scheme.Etale.fibreFst K K = Scheme.Etale.fibreOverFst s t := Scheme.Etale.prodLift_fst _ _
  have hl₂ : l ≫ Scheme.Etale.fibreSnd K K = Scheme.Etale.fibreOverSnd s t := Scheme.Etale.prodLift_snd _ _
  have hw : (a ≫ s).left ≫ V.hom = (b ≫ t).left ≫ V.hom :=
    (MorphismProperty.Over.w (a ≫ s)).trans (MorphismProperty.Over.w (b ≫ t)).symm
  have hab : (a ≫ s).left = (b ≫ t).left := by
    refine eq_of_etale_of_point_eq V.hom hw ζ ?_
    have e₁ : ζ ≫ r.left = pullback.snd r.left l.left ≫ l.left := pullback.condition
    have e₂ : l.left ≫ (Scheme.Etale.fibreFst K K).left = (Scheme.Etale.fibreOverFst s t).left :=
      congrArg (fun q : Scheme.Etale.fibreOver s t ⟶ K ↦ q.left) hl₁
    have e₃ : l.left ≫ (Scheme.Etale.fibreSnd K K).left = (Scheme.Etale.fibreOverSnd s t).left :=
      congrArg (fun q : Scheme.Etale.fibreOver s t ⟶ K ↦ q.left) hl₂
    have e₄ : (Scheme.Etale.fibreOverFst s t).left ≫ s.left = (Scheme.Etale.fibreOverSnd s t).left ≫ t.left :=
      congrArg (fun q : Scheme.Etale.fibreOver s t ⟶ V ↦ q.left) (Scheme.Etale.fibreOver_condition s t)
    change ζ ≫ (r.left ≫ (Scheme.Etale.fibreFst K K).left) ≫ s.left = ζ ≫ (r.left ≫ (Scheme.Etale.fibreSnd K K).left) ≫ t.left
    simp only [Category.assoc]
    rw [reassoc_of% e₁, reassoc_of% e₂, reassoc_of% e₁, reassoc_of% e₃, e₄]
  have hab' : a ≫ s = b ≫ t := MorphismProperty.Over.Hom.ext hab
  let m : K ⟶ Scheme.Etale.fibreOver s t := Scheme.Etale.fibreOverLift a b hab'
  have hml : m ≫ l = r := by
    refine Scheme.Etale.prod_hom_ext ?_ ?_
    · rw [Category.assoc, hl₁, Scheme.Etale.fibreOverLift_fst]
    · rw [Category.assoc, hl₂, Scheme.Etale.fibreOverLift_snd]
  -- `l` is injective
  have hmono : Mono l.left := by
    refine ⟨fun {Z} u v huv ↦ pullback.hom_ext ?_ ?_⟩
    · have h₁ := congr($huv ≫ (Scheme.Etale.fibreFst K K).left)
      have e₂ : l.left ≫ (Scheme.Etale.fibreFst K K).left = (Scheme.Etale.fibreOverFst s t).left :=
        congrArg (fun q : Scheme.Etale.fibreOver s t ⟶ K ↦ q.left) hl₁
      rw [Category.assoc, Category.assoc, e₂] at h₁
      exact h₁
    · have h₁ := congr($huv ≫ (Scheme.Etale.fibreSnd K K).left)
      have e₂ : l.left ≫ (Scheme.Etale.fibreSnd K K).left = (Scheme.Etale.fibreOverSnd s t).left :=
        congrArg (fun q : Scheme.Etale.fibreOver s t ⟶ K ↦ q.left) hl₂
      rw [Category.assoc, Category.assoc, e₂] at h₁
      exact h₁
  have hle : Etale l.left := Scheme.etale_etaleHom_left l
  have hop : IsOpenImmersion l.left := IsOpenImmersion.of_flat_of_mono l.left
  refine ⟨m, k, hop.base_open.injective ?_⟩
  have h₁ : m.left ≫ l.left = r.left := congrArg (fun q : K ⟶ Scheme.Etale.fibreProd K K ↦ q.left) hml
  exact ((Scheme.Hom.comp_apply m.left l.left k).symm.trans congr($h₁ k)).trans hk

end Cover

section Pushout

/-- A ring map out of a Kummer algebra is known by its values on the base and on the `Tᵢ`. -/
lemma kummerAlgebra_ringHom_ext {A : Type u} [CommRing A] {I : Type} {m : I → ℕ} {a : I → A} {R : Type u} [CommRing R]
    {φ φ' : KummerAlgebra m a →+* R} (h₁ : ∀ x, φ (algebraMap A _ x) = φ' (algebraMap A _ x))
    (h₂ : ∀ i, φ (KummerAlgebra.T m a i) = φ' (KummerAlgebra.T m a i)) : φ = φ' :=
  Ideal.Quotient.ringHom_ext (MvPolynomial.ringHom_ext h₁ h₂)

/-- The base change of a Kummer algebra, with another indexing of the variables. -/
lemma isPushout_kummerAlgebra {A A' : CommRingCat.{u}} (ψ : A ⟶ A') {I J : Type} (e : I ≃ J) (n : ℕ) {a : I → A} {a' : J → A'}
    (h : ∀ i, ψ (a i) = a' (e i)) (θ : KummerAlgebra (fun _ : I ↦ n) a →+* KummerAlgebra (fun _ : J ↦ n) a')
    (hθ : ∀ x, θ (algebraMap A _ x) = algebraMap A' _ (ψ x))
    (hT : ∀ i, θ (KummerAlgebra.T (fun _ : I ↦ n) a i) = KummerAlgebra.T (fun _ : J ↦ n) a' (e i)) :
    IsPushout (CommRingCat.ofHom (algebraMap A (KummerAlgebra (fun _ : I ↦ n) a))) ψ (CommRingCat.ofHom θ)
      (CommRingCat.ofHom (algebraMap A' (KummerAlgebra (fun _ : J ↦ n) a'))) := by
  have w : CommRingCat.ofHom (algebraMap A (KummerAlgebra (fun _ : I ↦ n) a)) ≫ CommRingCat.ofHom θ =
      ψ ≫ CommRingCat.ofHom (algebraMap A' (KummerAlgebra (fun _ : J ↦ n) a')) :=
    CommRingCat.hom_ext (RingHom.ext hθ)
  have hc {R : CommRingCat.{u}} (u : CommRingCat.of (KummerAlgebra (fun _ : I ↦ n) a) ⟶ R) (v : A' ⟶ R)
      (huv : CommRingCat.ofHom (algebraMap A (KummerAlgebra (fun _ : I ↦ n) a)) ≫ u = ψ ≫ v) :
      ∃ z : CommRingCat.of (KummerAlgebra (fun _ : J ↦ n) a') ⟶ R, CommRingCat.ofHom θ ≫ z = u ∧
        CommRingCat.ofHom (algebraMap A' (KummerAlgebra (fun _ : J ↦ n) a')) ≫ z = v := by
    let _ : Algebra A' R := v.hom.toAlgebra
    have hx (j : J) : (u.hom (KummerAlgebra.T (fun _ : I ↦ n) a (e.symm j))) ^ n = algebraMap A' R (a' j) := by
      have h₁ := KummerAlgebra.T_pow (fun _ : I ↦ n) a (e.symm j)
      rw [← map_pow, h₁]
      refine (congr($huv (a (e.symm j)))).trans ?_
      change v.hom (ψ (a (e.symm j))) = v.hom (a' j)
      rw [h, Equiv.apply_symm_apply]
    let z := KummerAlgebra.lift (f := a') (n := fun _ : J ↦ n) _ hx
    refine ⟨CommRingCat.ofHom z.toRingHom, CommRingCat.hom_ext (kummerAlgebra_ringHom_ext (fun x ↦ ?_) fun i ↦ ?_),
      CommRingCat.hom_ext (RingHom.ext fun x ↦ z.commutes x)⟩
    · change z (θ (algebraMap A _ x)) = u.hom (algebraMap A _ x)
      rw [hθ]
      exact (z.commutes (ψ x)).trans congr($huv.symm x)
    · change z (θ (KummerAlgebra.T (fun _ : I ↦ n) a i)) = _
      rw [hT]
      refine (KummerAlgebra.lift_T _ _ _ hx (e i)).trans ?_
      rw [Equiv.symm_apply_apply]
  choose z hz₁ hz₂ using @hc
  refine ⟨⟨w⟩, ⟨PushoutCocone.IsColimit.mk w (fun s ↦ z s.inl s.inr s.condition) (fun s ↦ hz₁ _ _ s.condition)
    (fun s ↦ hz₂ _ _ s.condition) fun s r hr₁ hr₂ ↦ ?_⟩⟩
  refine CommRingCat.hom_ext (kummerAlgebra_ringHom_ext (fun x ↦ ?_) fun j ↦ ?_)
  · exact congr($(hr₂.trans (hz₂ _ _ s.condition).symm) x)
  · have h₁ := congr($(hr₁.trans (hz₁ _ _ s.condition).symm) (KummerAlgebra.T (fun _ : I ↦ n) a (e.symm j)))
    have h₂ : θ (KummerAlgebra.T (fun _ : I ↦ n) a (e.symm j)) = KummerAlgebra.T (fun _ : J ↦ n) a' j := by
      rw [hT, Equiv.apply_symm_apply]
    rw [← h₂]
    exact h₁

end Pushout

section Comparison

variable {X X' : Scheme.{u}} {Ω : Type u} [Field Ω] [IsSepClosed Ω] (g : X' ⟶ X) (ξ' : Spec (.of Ω) ⟶ X') {ι : Type} [Finite ι]
  (f : ι → Γ(X, ⊤)) (n : ℕ)

omit [IsSepClosed Ω] in
/-- The Kummer covering `K'` of `Ū'` is the inverse image of the Kummer covering `K` of `Ū`. -/
lemma isPullback_kummerComparison : IsPullback (kummerComparison g ξ' f n) (kummerRestrict ξ' (f := pullbackFunctions g f) (fun _ ↦ n))
    (kummerRestrict (ξ' ≫ g) (f := f) (fun _ ↦ n)) (complementMap g ξ' f) := by
  have h₁ := isPushout_kummerAlgebra (tameComparisonHom g ξ') (indexMap g ξ' f) n
    (fun i ↦ tameComparisonHom_toStrictLocalizationTop g ξ' f i.1) (kummerComparisonAlg g ξ' f n)
    (kummerComparisonAlg_algebraMap g ξ' f n) (kummerComparisonAlg_T g ξ' f n)
  have h₂ := isPullback_SpecMap_of_isPushout _ _ _ _ h₁
  rw [specMap_tameComparisonHom] at h₂
  have h₃ := isPullback_morphismRestrict (kummerMap (ξ' ≫ g) (f := f) (fun _ ↦ n)) (complementOpens (ξ' ≫ g) f)
  have h₄ := isPullback_morphismRestrict (kummerMap ξ' (f := pullbackFunctions g f) (fun _ ↦ n))
    (complementOpens ξ' (pullbackFunctions g f))
  refine IsPullback.of_right (h₁₂ := (kummerMap (ξ' ≫ g) (f := f) (fun _ ↦ n) ⁻¹ᵁ complementOpens (ξ' ≫ g) f).ι)
    (h₂₂ := (complementOpens (ξ' ≫ g) f).ι) (v₁₃ := kummerMap (ξ' ≫ g) (f := f) (fun _ ↦ n)) ?_
    (kummerComparison_kummerRestrict g ξ' f n) h₃.flip
  rw [kummerComparison_ι, complementMap_ι]
  exact h₄.flip.paste_horiz h₂.flip.flip

end Comparison

section Sections

/-- Two forms of an inverse image along a composite of four maps. -/
lemma nonempty_etalePullback_comp_iso {K U Z X S : Scheme.{u}} {k : K ⟶ U} {j : U ⟶ Z} {x : Z ⟶ X} {p : X ⟶ S} {a : K ⟶ Z}
    (ha : k ≫ j = a) {u : U ⟶ S} (hu : j ≫ x ≫ p = u) (G : Sheaf S.smallEtaleTopology (Type u))
    {A : Sheaf U.smallEtaleTopology (Type u)} (e : (etalePullback u).obj G ≅ A) :
    Nonempty ((etalePullback a).obj ((etalePullback x).obj ((etalePullback p).obj G)) ≅ (etalePullback k).obj A) := by
  subst ha hu
  exact ⟨(etalePullback (k ≫ j)).mapIso ((Scheme.etalePullbackComp x p).app G) ≪≫ (Scheme.etalePullbackComp (k ≫ j) (x ≫ p)).app G ≪≫
    eqToIso (by rw [Category.assoc]) ≪≫ ((Scheme.etalePullbackComp k (j ≫ x ≫ p)).app G).symm ≪≫ (etalePullback k).mapIso e⟩

variable {X X' S S' : Scheme.{u}} {Ω : Type u} [Field Ω] [IsSepClosed Ω] {g : X' ⟶ X} {t : S' ⟶ S} {p : X ⟶ S} {p' : X' ⟶ S'}
  (w : g ≫ p = p' ≫ t) (ξ' : Spec (.of Ω) ⟶ X') {ι : Type} [Finite ι] {f : ι → Γ(X, ⊤)} (hf : IsStrictNormalCrossings p f)
  (hf' : IsStrictNormalCrossings p' (pullbackFunctions g f)) (hξ : (ξ' ≫ g).imagePoint ∈ ⋃ i, X.zeroLocus {f i})

/-- The sections over a Kummer covering of the inverse image of a sheaf `G` on `S` are the sections of `G` over the strict
localization of `S`. -/
lemma restrictsBijectively_kummerToBase {X S : Scheme.{u}} {p : X ⟶ S} (ξ : Spec (.of Ω) ⟶ X) {f : ι → Γ(X, ⊤)}
    (hf : IsStrictNormalCrossings p f) (hξ : ξ.imagePoint ∈ ⋃ i, X.zeroLocus {f i})
    {n : {i | ξ.imagePoint ∈ X.zeroLocus {f i}} → ℕ} (hn : ∀ i, IsUnit (n i : ξ.strictLocalization))
    (G : Sheaf (Spec (ξ ≫ p).strictLocalization).smallEtaleTopology (Type u)) : RestrictsBijectively (kummerToBase ξ p n) G := by
  have hn0 (i) : 0 < n i := Nat.pos_of_ne_zero (IsStrictlyHenselian.natCast_ne_zero (hn i))
  let U₁ := complementOpens ξ f
  have hq : kummerToBase ξ p n = (kummerMap ξ n ∣_ U₁) ≫ U₁.ι ≫ p.strictLocalizationMap ξ := by
    rw [← Category.assoc (kummerMap ξ n ∣_ U₁), morphismRestrict_ι, Category.assoc]
  have hconn : GeometricallyConnected (kummerToBase ξ p n) := geometricallyConnected_kummer ξ p hf hξ n hn0 hn
  obtain ⟨d, -, ⟨W, hW, hs⟩, -⟩ := hf ξ.imagePoint hξ
  have : Smooth (W.ι ≫ p) := SmoothOfRelativeDimension.smooth d _
  have := flat_strictLocalizationMap_of_smooth_opens ξ p hW
  have := etale_kummerMap_restrict ξ n hn
  have hflat : Flat (kummerToBase ξ p n) := by
    rw [hq]
    infer_instance
  have hqc₁ : QuasiCompact U₁.ι := MorphismProperty.of_isPullback (P := @QuasiCompact)
    (isPullback_morphismRestrict ξ.fromSpecStrictLocalization (⨅ i, X.basicOpen (f i))) (quasiCompact_ι_iInf_basicOpen f)
  have hqc₂ : QuasiCompact (kummerMap ξ n ∣_ U₁) :=
    MorphismProperty.of_isPullback (P := @QuasiCompact) (isPullback_morphismRestrict (kummerMap ξ n) U₁).flip inferInstance
  have hqc : QuasiCompact (kummerToBase ξ p n) := by
    rw [hq]
    infer_instance
  exact .of_geometricallyConnected _ _

/-- The same, for the Kummer covering as a scheme over `Spec 𝒪^{sh}_{X,x̄}`. -/
lemma restrictsBijectively_kummer {X S : Scheme.{u}} {p : X ⟶ S} (ξ : Spec (.of Ω) ⟶ X) {f : ι → Γ(X, ⊤)}
    (hf : IsStrictNormalCrossings p f) (hξ : ξ.imagePoint ∈ ⋃ i, X.zeroLocus {f i})
    {n : {i | ξ.imagePoint ∈ X.zeroLocus {f i}} → ℕ} (hn : ∀ i, IsUnit (n i : ξ.strictLocalization))
    (G : Sheaf S.smallEtaleTopology (Type u)) :
    RestrictsBijectively ((kummerMap ξ n ⁻¹ᵁ complementOpens ξ f).ι ≫ kummerMap ξ n)
      ((etalePullback ξ.fromSpecStrictLocalization).obj ((etalePullback p).obj G)) := by
  obtain ⟨d, -, ⟨W, hW, hs⟩, -⟩ := hf ξ.imagePoint hξ
  have : Smooth (W.ι ≫ p) := SmoothOfRelativeDimension.smooth d _
  have hflat := flat_strictLocalizationMap_of_smooth_opens ξ p hW
  have hconn := geometricallyConnected_strictLocalizationMap_of_smooth_opens ξ p hW
  let G₁ := (etalePullback (ξ ≫ p).fromSpecStrictLocalization).obj G
  have h₁ : RestrictsBijectively (p.strictLocalizationMap ξ) G₁ := .of_geometricallyConnected _ _
  have h₂ : RestrictsBijectively (((kummerMap ξ n ⁻¹ᵁ complementOpens ξ f).ι ≫ kummerMap ξ n) ≫ p.strictLocalizationMap ξ) G₁ :=
    (restrictsBijectively_kummerToBase ξ hf hξ hn G₁).of_eq (Category.assoc _ _ _).symm
  have h₃ := h₁.comp_iff_left.1 h₂
  rw [RestrictsBijectively.comp_sheaf_iff] at h₃ ⊢
  rwa [Scheme.Hom.strictLocalizationMap_fromSpecStrictLocalization] at h₃

include w hf hf' hξ in
/-- Let `G` be a sheaf on `S`. The sections over `K` and over `K'` of the inverse images of `G` are the same. -/
lemma restrictsBijectively_kummerComparison {n : ℕ} (hn : IsUnit (n : (ξ' ≫ g).strictLocalization))
    (G : Sheaf S.smallEtaleTopology (Type u)) :
    RestrictsBijectively (kummerComparison g ξ' f n) ((etalePullback ((kummerMap (ξ' ≫ g) (f := f) (fun _ ↦ n) ⁻¹ᵁ
      complementOpens (ξ' ≫ g) f).ι ≫ kummerMap (ξ' ≫ g) (f := f) (fun _ ↦ n))).obj
        ((etalePullback (ξ' ≫ g).fromSpecStrictLocalization).obj ((etalePullback p).obj G))) := by
  let H := (etalePullback p).obj G
  let x := ξ' ≫ g
  let a := (kummerMap (ξ' ≫ g) (f := f) (fun _ ↦ n) ⁻¹ᵁ complementOpens (ξ' ≫ g) f).ι ≫ kummerMap (ξ' ≫ g) (f := f) (fun _ ↦ n)
  let a' := (kummerMap ξ' (f := pullbackFunctions g f) (fun _ ↦ n) ⁻¹ᵁ complementOpens ξ' (pullbackFunctions g f)).ι ≫
    kummerMap ξ' (f := pullbackFunctions g f) (fun _ ↦ n)
  let q := kummerComparison g ξ' f n
  have hq : q ≫ a = a' ≫ g.strictLocalizationMap ξ' := by
    have h := (isPullback_kummerComparison g ξ' f n).w
    have h₁ := congr($h ≫ (complementOpens (ξ' ≫ g) f).ι)
    simp only [Category.assoc, complementMap_ι, morphismRestrict_ι, morphismRestrict_ι_assoc] at h₁
    simpa only [q, a, a', Category.assoc] using h₁
  have ha : RestrictsBijectively a ((etalePullback x.fromSpecStrictLocalization).obj H) :=
    restrictsBijectively_kummer x hf hξ (fun _ ↦ hn) G
  have ha' : RestrictsBijectively a' ((etalePullback ξ'.fromSpecStrictLocalization).obj
      ((etalePullback p').obj ((etalePullback t).obj G))) :=
    restrictsBijectively_kummer ξ' hf' (mem_iUnion_zeroLocus_pullbackFunctions g ξ' f hξ)
      (fun _ ↦ (isUnit_natCast_tameComparisonHom_iff g ξ' n).mpr hn) ((etalePullback t).obj G)
  have hslm : RestrictsBijectively (g.strictLocalizationMap ξ') ((etalePullback x.fromSpecStrictLocalization).obj H) :=
    Scheme.restrictsBijectively_strictLocalizationMap g ξ' H
  have h₁ : RestrictsBijectively a' ((etalePullback (g.strictLocalizationMap ξ')).obj
      ((etalePullback x.fromSpecStrictLocalization).obj H)) := by
    have k₁ := ha'.of_iso ((etalePullback ξ'.fromSpecStrictLocalization).mapIso ((Scheme.etalePullbackComp p' t).app G))
    have k₂ : RestrictsBijectively a' ((etalePullback ξ'.fromSpecStrictLocalization).obj ((etalePullback (g ≫ p)).obj G)) := by
      rw [w]
      exact k₁
    have k₃ := k₂.of_iso ((etalePullback ξ'.fromSpecStrictLocalization).mapIso ((Scheme.etalePullbackComp g p).app G).symm)
    have k₄ : RestrictsBijectively a' ((etalePullback (ξ'.fromSpecStrictLocalization ≫ g)).obj H) :=
      (RestrictsBijectively.comp_sheaf_iff _ _ _ _).1 k₃
    rw [RestrictsBijectively.comp_sheaf_iff, Scheme.Hom.strictLocalizationMap_fromSpecStrictLocalization]
    exact k₄
  have h₂ : RestrictsBijectively (q ≫ a) ((etalePullback x.fromSpecStrictLocalization).obj H) :=
    (hslm.comp_iff_left.2 h₁).of_eq hq.symm
  exact ha.comp_iff_left.1 h₂

include w hf hf' hξ in
/-- Let `G` be a sheaf of sets on `S`, `A` its inverse image on `Ū` and `A'` the one of `A` on `Ū'`. The sections of `A` over the Kummer
covering `K` of `Ū` are the sections of `A'` over the inverse image of `K`. -/
theorem bijective_family_kummer {n : ℕ} (hn : IsUnit (n : (ξ' ≫ g).strictLocalization)) {G : Sheaf S.smallEtaleTopology (Type u)}
    {A : Sheaf (complementOpens (ξ' ≫ g) f : Scheme.{u}).smallEtaleTopology (Type u)}
    {A' : Sheaf (complementOpens ξ' (pullbackFunctions g f) : Scheme.{u}).smallEtaleTopology (Type u)}
    {Φ : SectionMap ((complementOpens (ξ' ≫ g) f).ι ≫ (ξ' ≫ g).fromSpecStrictLocalization ≫ p) G.obj A.obj}
    (HΦ : Φ.IsInverseImage) {Θ : SectionMap (complementMap g ξ' f) A.obj A'.obj} (HΘ : Θ.IsInverseImage) :
    Function.Bijective (Θ.family (kummerEtale (ξ' ≫ g) f (fun _ ↦ n) fun _ ↦ hn)) := by
  let K := kummerEtale (ξ' ≫ g) f (fun _ ↦ n) fun _ ↦ hn
  let x := ξ' ≫ g
  have hKe : Etale K.hom := K.prop
  have hKe' : Etale ((Scheme.Etale.pullback (complementMap g ξ' f)).obj K).hom :=
    ((Scheme.Etale.pullback (complementMap g ξ' f)).obj K).prop
  refine (SectionMap.bijective_app_iff HΘ (W := K) (V := (Scheme.Etale.pullback (complementMap g ξ' f)).obj K)
    (pullback.fst K.hom (complementMap g ξ' f)) pullback.condition).2 ?_
  let sq := isPullback_kummerComparison g ξ' f n
  let c : pullback K.hom (complementMap g ξ' f) ≅ kummerOpen ξ' (f := pullbackFunctions g f) (fun _ ↦ n) := sq.isoPullback.symm
  have hc : c.hom ≫ kummerComparison g ξ' f n = pullback.fst K.hom (complementMap g ξ' f) := sq.isoPullback_inv_fst
  let a := (kummerMap (ξ' ≫ g) (f := f) (fun _ ↦ n) ⁻¹ᵁ complementOpens (ξ' ≫ g) f).ι ≫ kummerMap (ξ' ≫ g) (f := f) (fun _ ↦ n)
  have hKa : K.hom ≫ (complementOpens (ξ' ≫ g) f).ι = a := by
    change kummerRestrict (ξ' ≫ g) (f := f) (fun _ ↦ n) ≫ (complementOpens (ξ' ≫ g) f).ι = a
    rw [morphismRestrict_ι]
  have h₁ := restrictsBijectively_kummerComparison w ξ' hf hf' hξ hn G
  have h₂ : RestrictsBijectively (pullback.fst K.hom (complementMap g ξ' f))
      ((etalePullback a).obj ((etalePullback x.fromSpecStrictLocalization).obj ((etalePullback p).obj G))) :=
    (h₁.comp_iff_left.2 (.of_isIso c.hom _)).of_eq hc
  obtain ⟨e⟩ := nonempty_etalePullback_comp_iso hKa rfl G (asIso HΦ.isInverseImageMap.toHom)
  exact h₂.of_iso e

end Sections

end SGA.SGA1.ExposeXIII
