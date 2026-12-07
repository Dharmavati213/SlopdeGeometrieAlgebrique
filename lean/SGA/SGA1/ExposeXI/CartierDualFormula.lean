/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeXI.AbelianVarietyPrimitive
import SGA.SGA1.ExposeXI.CartierDualPicard
import SGA.SGA1.ExposeXI.CartierDualSurjective
import SGA.SGA1.ExposeXI.FiniteSchemeLineBundle

/-!
# SGA 1, Exposé XI.6.11: `H¹(S, G) ≅ Hom(D(G), Pic_S)`

XI.6.11: let `k` be an algebraically closed field and `S` a proper scheme over `k` such that `H⁰(S, 𝒪_S) = k`. Let `G` be a
finite commutative group scheme over `k` and `D(G)` its Cartier dual. Then `H¹(S, G) ≅ Hom(D(G), Pic_S)`.

* `exists_mulSection`: a multiplicative line bundle on `S × D` has multiplicative sections, locally on `S`.
* `bijective_toPicHom`: the map `H¹(S, G) → Hom(D, Pic_S)` is bijective.
* `h1EquivPicHom`: the isomorphism of groups.

How this compares with SGA:

* `D` is the spectrum of a finite commutative and cocommutative Hopf algebra `A`, and the duality is given as an isomorphism
  `θ` between `G` and the functor of homomorphisms from `D` to `𝔾_m`. So `D` is the Cartier dual of `G`.
* `H¹(S, G)` is the group of classes of torsors for the fpqc topology. The Picard functor is `T ↦ H¹(S × T, 𝔾_m) / H¹(T, 𝔾_m)`
  (`RelPic`), which is `Pic(S × T) / Pic(T)` by Hilbert's theorem 90. It has the same values as the sheaf `Pic_S` of SGA, because
  `S` has a rational point.
* `S` need not be proper: it is enough that `S` is quasi-compact, quasi-separated and has a rational point.
-/

universe u

open CategoryTheory Limits Opposite MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry TopologicalSpace
open scoped TensorProduct

namespace SGA.SGA1.ExposeXI

variable {k : Type u} [Field k]

instance (S : Scheme.{u}) : IsCommSheaf (fpqc S) (Gm S) where
  isSheaf := isSheaf_Gm S
  isCommutative := Gm_isCommutative S

instance {S : Scheme.{u}} (G : Over S) [GrpObj G] [IsCommMonObj G] : IsCommSheaf (fpqc S) (yonedaGrpObj G) where
  isSheaf := isSheaf_yonedaGrpObj G
  isCommutative := isCommutative_yonedaGrpObj

variable [IsAlgClosed k] {A : Type u} [CommRing A] [HopfAlgebra k A] [Coalgebra.IsCocomm k A] [Module.Finite k A]
  {S : Over (Spec (.of k))}

section Affine

variable (L : OverTorsor (fpqc (Spec (.of k))) (Gm (Spec (.of k))) (S ⊗ specOver k A)) (μL : L.MulData)
  (hcomm : ∀ ⦃T : Over (Spec (.of k))⦄ (s : T ⟶ S) {d d' e : T ⟶ specOver k A} (h : d * d' = e) (h' : d' * d = e)
    (x : L.at s d) (y : L.at s d'), μL.mul s h x y = μL.mul s h' y x)
  (hassoc : ∀ ⦃T : Over (Spec (.of k))⦄ (s : T ⟶ S) {a b c ab bc e : T ⟶ specOver k A} (hab : a * b = ab)
    (hbc : b * c = bc) (h : ab * c = e) (h' : a * bc = e) (x : L.at s a) (y : L.at s b) (z : L.at s c),
    μL.mul s h (μL.mul s hab x y) z = μL.mul s h' x (μL.mul s hbc y z))

omit [IsAlgClosed k] in
include hcomm hassoc in
/-- If a multiplicative line bundle has a section over `Spec R × D`, it has a section that respects the product, over a
faithfully flat extension of `R`. -/
lemma exists_mulSection_of_section {R : Type u} [CommRing R] [Algebra k R] (s : specOver k R ⟶ S)
    (e : L.pt (s ▷ specOver k A)) : ∃ (R' : Type u) (_ : CommRing R') (_ : Algebra k R') (φ : R →ₐ[k] R'),
      φ.toRingHom.FaithfullyFlat ∧ ∃ τ : L.pt ((specMap φ ≫ s) ▷ specOver k A), μL.IsMulSection τ := by
  let D : Over (Spec (.of k)) := specOver k A
  let t₀ : specOver k R ⊗ (D ⊗ D) ⟶ specOver k R := fst _ _
  let d₀ : specOver k R ⊗ (D ⊗ D) ⟶ D := snd _ _ ≫ fst _ _
  let d₀' : specOver k R ⊗ (D ⊗ D) ⟶ D := snd _ _ ≫ snd _ _
  obtain ⟨U, hU⟩ := OverTorsor.exists_smul (μL.mul (t₀ ≫ s) (rfl : d₀ * d₀' = d₀ * d₀') (OverTorsor.secVal e t₀ rfl d₀)
    (OverTorsor.secVal e t₀ rfl d₀')) (OverTorsor.secVal e t₀ rfl (d₀ * d₀'))
  have hU' ⦃T : Over (Spec (.of k))⦄ (t : T ⟶ specOver k R) {s' : T ⟶ S} (hs : t ≫ s = s') {d d' c : T ⟶ D}
      (h : d * d' = c) : ev₂ U t d d' • μL.mul s' h (OverTorsor.secVal e t hs d) (OverTorsor.secVal e t hs d') =
        OverTorsor.secVal e t hs c := by
    let q : T ⟶ specOver k R ⊗ (D ⊗ D) := lift t (lift d d')
    have h₁ : q ≫ t₀ = t := lift_fst _ _
    have h₂ : q ≫ d₀ = d := by simp [q, d₀]
    have h₃ : q ≫ d₀' = d' := by simp [q, d₀']
    have h₄ : q ≫ (d₀ * d₀') = c := by rw [MonObj.comp_mul, h₂, h₃, h]
    have h₅ : q ≫ t₀ ≫ s = s' := by rw [← Category.assoc, h₁, hs]
    have key := congrArg (L.resAt q h₅ h₄) hU
    rw [OverTorsor.resAt_smul, μL.mul_res q rfl h₅ h₂ h₃ h₄ h, OverTorsor.resAt_secVal e t₀ rfl d₀ q h₅ h₂,
      OverTorsor.resAt_secVal e t₀ rfl d₀' q h₅ h₃, OverTorsor.resAt_secVal e t₀ rfl (d₀ * d₀') q h₅ h₄] at key
    have hcong (d : T ⟶ D) (h' : (q ≫ t₀) ≫ s = s') : OverTorsor.secVal e (q ≫ t₀) h' d = OverTorsor.secVal e t hs d := by
      have : ∀ t' : T ⟶ specOver k R, t' = t → ∀ h' : t' ≫ s = s',
          OverTorsor.secVal e t' h' d = OverTorsor.secVal e t hs d := by
        rintro _ rfl _
        rfl
      exact this _ h₁ h'
    rw [hcong, hcong, hcong] at key
    exact key
  obtain ⟨R', _, _, φ, hφ, m, hm⟩ := exists_cocycle_splitting U (by
    intro T t a b c
    have h₁ := hU' t rfl (rfl : a * b = a * b)
    have h₂ := hU' t rfl (rfl : (a * b) * c = a * b * c)
    have h₃ := hU' t rfl (rfl : b * c = b * c)
    have h₄ := hU' t rfl (_root_.mul_assoc a b c).symm
    have hl := μL.smul_mul (s := t ≫ s) (rfl : (a * b) * c = a * b * c) (ev₂ U t a b) 1
      (μL.mul (t ≫ s) rfl (OverTorsor.secVal e t rfl a) (OverTorsor.secVal e t rfl b)) (OverTorsor.secVal e t rfl c)
    rw [h₁, one_smul, _root_.mul_one] at hl
    have hr := μL.smul_mul (s := t ≫ s) (_root_.mul_assoc a b c).symm 1 (ev₂ U t b c) (OverTorsor.secVal e t rfl a)
      (μL.mul (t ≫ s) rfl (OverTorsor.secVal e t rfl b) (OverTorsor.secVal e t rfl c))
    rw [h₃, one_smul, _root_.one_mul] at hr
    rw [hl, smul_smul, hassoc (t ≫ s) rfl rfl rfl (_root_.mul_assoc a b c).symm] at h₂
    rw [hr, smul_smul, ← h₂] at h₄
    have h := OverTorsor.smul_left_inj h₄
    rw [Gm_isCommutative _ _ (ev₂ U t a b), ← h, Gm_isCommutative _ _ (ev₂ U t b c)]) (by
    intro T t a b
    have hc : b * a = a * b := by
      let _ := Hom.commGroup (X := T) (G := specOver k A)
      exact mul_comm (G := T ⟶ specOver k A) b a
    have h₁ := hU' t rfl (rfl : a * b = a * b)
    have h₂ := hU' t rfl hc
    rw [hcomm (t ≫ s) hc rfl, ← h₁] at h₂
    exact (OverTorsor.smul_left_inj h₂).symm)
  have hw : specMap φ ▷ D ≫ s ▷ D = (specMap φ ≫ s) ▷ D := (comp_whiskerRight _ _ _).symm
  refine ⟨R', inferInstance, inferInstance, φ, hφ, m • L.res (specMap φ ▷ D) hw e, ?_⟩
  intro T t s' hs d d' c h
  rw [OverTorsor.secVal_smul, OverTorsor.secVal_smul, OverTorsor.secVal_smul, OverTorsor.secVal_res e (specMap φ) rfl,
    OverTorsor.secVal_res e (specMap φ) rfl, OverTorsor.secVal_res e (specMap φ) rfl, μL.smul_mul, hm,
    Gm_isCommutative _ _ (ev₂ U _ d d'), ← smul_smul, hU', h]

end Affine

/-- A line bundle on `S × D` with an associative and commutative product has sections that respect the product, locally on
`S`. -/
theorem exists_mulSection (L : OverTorsor (fpqc (Spec (.of k))) (Gm (Spec (.of k))) (S ⊗ specOver k A)) (μL : L.MulData)
    (hcomm : ∀ ⦃T : Over (Spec (.of k))⦄ (s : T ⟶ S) {d d' e : T ⟶ specOver k A} (h : d * d' = e) (h' : d' * d = e)
      (x : L.at s d) (y : L.at s d'), μL.mul s h x y = μL.mul s h' y x)
    (hassoc : ∀ ⦃T : Over (Spec (.of k))⦄ (s : T ⟶ S) {a b c ab bc e : T ⟶ specOver k A} (hab : a * b = ab)
      (hbc : b * c = bc) (h : ab * c = e) (h' : a * bc = e) (x : L.at s a) (y : L.at s b) (z : L.at s c),
      μL.mul s h (μL.mul s hab x y) z = μL.mul s h' x (μL.mul s hbc y z))
    ⦃T : Over (Spec (.of k))⦄ (s : T ⟶ S) : ∃ R ∈ fpqc (Spec (.of k)) T, ∀ ⦃V : Over (Spec (.of k))⦄ (f : V ⟶ T), R f →
      ∃ τ : L.pt ((f ≫ s) ▷ specOver k A), μL.IsMulSection τ := by
  let D : Over (Spec (.of k)) := specOver k A
  -- the maps over which there is a multiplicative section
  let 𝒮 : Sieve T :=
    { arrows V f := ∃ τ : L.pt ((f ≫ s) ▷ D), μL.IsMulSection τ
      downward_closed {V W f} hf g := by
        obtain ⟨τ, hτ⟩ := hf
        exact ⟨L.res (g ▷ D) (by rw [← comp_whiskerRight, Category.assoc]) τ, hτ.res g (by rw [Category.assoc]) _⟩ }
  refine ⟨𝒮, ?_, fun V f hf ↦ hf⟩
  -- first find sections, locally for the Zariski topology
  choose V hV e using fun t : T.left ↦ exists_open_section (A := A) T (Torsor.overMap (s ▷ D) L) t
  have hopen (t : T.left) : IsOpenImmersion (openPt T (V t)).left := inferInstanceAs (IsOpenImmersion (V t).ι)
  refine GrothendieckTopology.transitive _ (generate_ofArrows_mem_fpqc (fun t ↦ openPt T (V t))
    fun t ↦ ⟨t, ⟨t, hV t⟩, rfl⟩) 𝒮 fun W f hf ↦ ?_
  obtain ⟨Z, h, _, ⟨t⟩, rfl⟩ := hf
  let e₁ : L.pt ((openPt T (V t) ▷ D) ≫ s ▷ D) := (e t).some
  obtain ⟨f, hf⟩ : ∃ f : W ⟶ T, f = h ≫ openPt T (V t) := ⟨_, rfl⟩
  let e₂ : L.pt ((f ≫ s) ▷ D) := L.res (h ▷ D) (by
    rw [← comp_whiskerRight, ← comp_whiskerRight, hf, Category.assoc]) e₁
  rw [← hf]
  -- then split the cocycle
  let Q ⦃W' : Scheme.{u}⦄ (g : W' ⟶ W.left) : Prop := 𝒮 ((Over.homMk g : Over.mk (g ≫ W.hom) ⟶ W) ≫ f)
  obtain ⟨R, hR, hRQ⟩ := exists_fpqc_cover_of_affine (T := W) Q (by
    intro W' W'' g' g hg
    have e : (Over.homMk (g' ≫ g) : Over.mk ((g' ≫ g) ≫ W.hom) ⟶ W) ≫ f =
        (Over.homMk g' : Over.mk ((g' ≫ g) ≫ W.hom) ⟶ Over.mk (g ≫ W.hom)) ≫
          (Over.homMk g : Over.mk (g ≫ W.hom) ⟶ W) ≫ f := by
      rw [← Category.assoc]
      rfl
    change 𝒮 _
    rw [e]
    exact 𝒮.downward_closed hg _) (by
    intro R₀ g
    let _ : Algebra k R₀ := (Spec.preimage (g ≫ W.hom)).hom.toAlgebra
    have hg : g ≫ W.hom = Spec.map (CommRingCat.ofHom (algebraMap k R₀)) := (Spec.map_preimage _).symm
    let g' : specOver k R₀ ⟶ W := Over.homMk g hg
    let e₃ : L.pt ((g' ≫ f ≫ s) ▷ D) := L.res (g' ▷ D) (by rw [← comp_whiskerRight]) e₂
    obtain ⟨R', _, _, φ, hφ, τ, hτ⟩ := exists_mulSection_of_section L μL hcomm hassoc (g' ≫ f ≫ s) e₃
    refine ⟨CommRingCat.of R', CommRingCat.ofHom φ.toRingHom, hφ, ?_⟩
    have h₁ : 𝒮 (specMap φ ≫ g' ≫ f) := by
      refine ⟨L.res (𝟙 _) ?_ τ, ?_⟩
      · rw [Category.id_comp, Category.assoc, Category.assoc]
      · have hid : (specMap φ ≫ g' ≫ f ≫ s) ▷ D = ((specMap φ ≫ g' ≫ f) ≫ s) ▷ D := by
          rw [Category.assoc, Category.assoc]
        have key : ∀ (q : specOver k R' ⟶ S) (hq : specMap φ ≫ g' ≫ f ≫ s = q)
            (hq' : 𝟙 _ ≫ (specMap φ ≫ g' ≫ f ≫ s) ▷ D = q ▷ D), μL.IsMulSection (L.res (𝟙 _) hq' τ) := by
          rintro q rfl hq'
          rw [OverTorsor.res_id]
          exact hτ
        exact key _ (by rw [Category.assoc, Category.assoc]) _
    have hw : Spec.map (CommRingCat.ofHom φ.toRingHom) ≫ g ≫ W.hom = (specOver k R').hom := by
      rw [hg]
      exact Over.w (specMap φ)
    let i : Over.mk ((Spec.map (CommRingCat.ofHom φ.toRingHom) ≫ g) ≫ W.hom) ⟶ specOver k R' :=
      Over.homMk (𝟙 _) ((Category.id_comp _).trans (hw.symm.trans (Category.assoc _ _ _).symm))
    have h₂ : (Over.homMk (Spec.map (CommRingCat.ofHom φ.toRingHom) ≫ g) :
        Over.mk ((Spec.map (CommRingCat.ofHom φ.toRingHom) ≫ g) ≫ W.hom) ⟶ W) ≫ f = i ≫ specMap φ ≫ g' ≫ f := by
      rw [← Category.assoc, ← Category.assoc]
      congr 1
    change 𝒮 _
    rw [h₂]
    exact 𝒮.downward_closed h₁ i)
  refine GrothendieckTopology.superset_covering _ (fun V b hb ↦ ?_) hR
  have h₁ : 𝒮 ((Over.homMk b.left : Over.mk (b.left ≫ W.hom) ⟶ W) ≫ f) := hRQ b hb
  let i : V ⟶ Over.mk (b.left ≫ W.hom) := Over.homMk (𝟙 _) (by simp)
  have h₂ : b ≫ f = i ≫ (Over.homMk b.left : Over.mk (b.left ≫ W.hom) ⟶ W) ≫ f := by
    rw [← Category.assoc]
    refine congrArg (· ≫ f) (Over.OverMorphism.ext ?_)
    exact (Category.id_comp b.left).symm
  change 𝒮 (b ≫ f)
  rw [h₂]
  exact 𝒮.downward_closed h₁ i

section Final

variable {G : Over (Spec (.of k))} [GrpObj G] [IsCommMonObj G] [IsAffineHom G.hom] [LocallyOfFiniteType G.hom]
  (θ : yonedaGrpObj G ≅ dualGroup (fpqc (Spec (.of k))) (Gm (Spec (.of k))) (specOver k A))

omit [IsCommMonObj G] in
/-- Every torsor over an algebraically closed field, under an affine group scheme of finite type, is trivial. -/
lemma nonempty_pt_unit (P : OverTorsor (fpqc (Spec (.of k))) (yonedaGrpObj G) (𝟙_ (Over (Spec (.of k))))) :
    Nonempty (P.pt (𝟙 _)) := by
  obtain ⟨E, _, π, h, haff, hflat, hsurj, hc⟩ := exists_isBundleOver_of_isAffineHom
    (S := Spec (.of k)) (A := 𝟙_ (Over (Spec (.of k)))) (G := G) (show BundleH1 _ G _ from P.cls)
  have := locallyOfFiniteType_of_isBundleOver h
  obtain ⟨x, hx⟩ := exists_point_lift (π := π) (𝟙 (𝟙_ (Over (Spec (.of k)))))
  obtain ⟨φ⟩ := (Torsor.class_eq_class_iff h.torsor P).1 hc
  let x' : Over.mk (𝟙 (𝟙_ (Over (Spec (.of k))))) ⟶ Over.mk π := Over.homMk x hx
  exact ⟨φ.hom.hom.app (op (Over.mk (𝟙 _))) x'⟩

include θ in
/-- XI.6.11: let `S` be a proper scheme over an algebraically closed field `k`, with `H⁰(S, 𝒪_S) = k`, and `G` a finite
commutative group scheme with Cartier dual `D = Spec A`. The map `H¹(S, G) → Hom(D, Pic_S)` is bijective. -/
theorem bijective_toPicHom [QuasiCompact S.hom] [QuasiSeparated S.hom] (hS : IsIso S.hom.appTop)
    (s₀ : 𝟙_ (Over (Spec (.of k))) ⟶ S) : Function.Bijective (toPicHom (S := S) θ) := by
  let D : Over (Spec (.of k)) := specOver k A
  have haffD : IsAffine D.left := inferInstanceAs (IsAffine (Spec (.of A)))
  have haff₂ : IsAffine (D ⊗ D).left := by
    have : IsAffineHom D.hom := inferInstanceAs (IsAffineHom (Spec.map (CommRingCat.ofHom (algebraMap k A))))
    exact inferInstanceAs (IsAffine (pullback D.hom D.hom))
  have haff₃ : IsAffine (D ⊗ (D ⊗ D)).left := inferInstanceAs (IsAffine (pullback D.hom (D ⊗ D).hom))
  have hDD (Q : OverTorsor (fpqc (Spec (.of k))) (Gm (Spec (.of k))) (D ⊗ D)) : Nonempty (Q.pt (𝟙 _)) := by
    obtain ⟨x⟩ := nonempty_pt_of_finite (A := A ⊗[k] A) (Torsor.overMap (specProd (k := k) A A) Q)
    let x' : Q.pt (𝟙 _ ≫ specProd (k := k) A A) := x
    exact ⟨Q.res (inv (specProd (k := k) A A)) (by rw [Category.id_comp, IsIso.inv_hom_id]) x'⟩
  have h₂ := fun f ↦ exists_eq_map_snd (S := S) (N := D ⊗ D) hS f
  have h₃ := fun f ↦ exists_eq_map_snd (S := S) (N := D ⊗ (D ⊗ D)) hS f
  exact ⟨injective_toPicHom θ s₀ nonempty_pt_of_finite nonempty_pt_unit h₂,
    surjective_toPicHom θ s₀ nonempty_pt_of_finite hDD h₂ h₃ fun L μL hcomm hassoc ↦
      exists_mulSection L μL hcomm hassoc⟩

/-- XI.6.11: `H¹(S, G) ≅ Hom(D, Pic_S)`, as groups. -/
noncomputable def h1EquivPicHom [QuasiCompact S.hom] [QuasiSeparated S.hom] (hS : IsIso S.hom.appTop)
    (s₀ : 𝟙_ (Over (Spec (.of k))) ⟶ S) : SheafH1 (fpqc (Spec (.of k))) (yonedaGrpObj G) S ≃*
      PicHom (fpqc (Spec (.of k))) (Gm (Spec (.of k))) S (specOver k A) :=
  MulEquiv.ofBijective (toPicHom (S := S) θ) (bijective_toPicHom θ hS s₀)

end Final

end SGA.SGA1.ExposeXI
