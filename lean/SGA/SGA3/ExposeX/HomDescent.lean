/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeXI.Representability
import SGA.SGA3.ExposeX.HomSections

/-!
# SGA 3, Exposé X, 2.1: homomorphisms of groups of multiplicative type and universal homeomorphisms

Let `j : S₀ ⟶ S` be a universal homeomorphism (for example a surjective closed immersion, defined by a nil ideal), and let `H` and
`G` be groups of multiplicative type over `S`.

* `splitSieve_mem`: the `S`-schemes over which `H` and `G` are diagonalizable form an fpqc covering.
* 2.1, first assertion: `bijective_baseChange_map`: the homomorphisms `H ⟶ G` are the homomorphisms `H_{S₀} ⟶ G_{S₀}`. SGA
  states this for closed immersions.
* 2.2 (trivial groups, in part): two groups of multiplicative type which are isomorphic over `S₀` are isomorphic; `H` is
  diagonalizable iff `H_{S₀}` is isomorphic to some `D_{S₀}(M)`.
-/

universe u

open CategoryTheory Limits Opposite AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
open MonObj SGA.SGA3.ExposeVIII SGA.SGA3.ExposeIX GroupScheme

namespace SGA.SGA3.ExposeX

variable {S : Scheme.{u}} {H G : Grp (Over S)}

section Sieve

/-- The `S`-schemes over which `H` and `G` are diagonalizable. -/
def IsSplitOver (H G : Grp (Over S)) (T : Over S) : Prop :=
  ∃ (M N : Type u) (_ : CommGroup M) (_ : CommGroup N), IsSplitBy ((GroupScheme.baseChange T.hom).obj H) M ∧
    IsSplitBy ((GroupScheme.baseChange T.hom).obj G) N

lemma IsSplitOver.of_hom {T T' : Over S} (h : IsSplitOver H G T) (f : T' ⟶ T) : IsSplitOver H G T' := by
  obtain ⟨M, N, _, _, hM, hN⟩ := h
  exact ⟨M, N, inferInstance, inferInstance, hM.of_comp f.left (Over.w f), hN.of_comp f.left (Over.w f)⟩

/-- The sieve of the maps `T' ⟶ T` such that `H` and `G` are diagonalizable over `T'`. -/
def splitSieve (H G : Grp (Over S)) (T : Over S) : Sieve T where
  arrows T' _ := IsSplitOver H G T'
  downward_closed h f := h.of_hom f

/-- Groups of multiplicative type are diagonalizable locally for the fpqc topology. -/
theorem splitSieve_mem (hH : IsMultiplicativeType H) (hG : IsMultiplicativeType G) (T : Over S) :
    splitSieve H G T ∈ SGA.SGA1.ExposeXI.fpqc S T := by
  have h := fun s ↦ hH.exists_common_splitting hG s
  choose U S' f M N hM hN hs h1 h2 h3 h4 h5 using h
  rw [GrothendieckTopology.mem_over_iff]
  let V (s : S) : T.left.Opens := T.hom ⁻¹ᵁ U s
  let 𝒰 : T.left.OpenCover := Scheme.openCoverOfIsOpenCover T.left V (top_unique fun t _ ↦
    TopologicalSpace.Opens.mem_iSup.mpr ⟨T.hom t, hs _⟩)
  let W (s : S) : Scheme.{u} := pullback (f s) (T.hom ∣_ U s)
  let w (s : S) : W s ⟶ (V s).toScheme := pullback.snd (f s) (T.hom ∣_ U s)
  have hw (s : S) : (@Surjective ⊓ @Flat ⊓ @QuasiCompact : MorphismProperty Scheme.{u}) (w s) := by
    have := h1 s
    have := h2 s
    have := h3 s
    exact ⟨⟨inferInstanceAs (Surjective (pullback.snd (f s) (T.hom ∣_ U s))),
      inferInstanceAs (Flat (pullback.snd (f s) (T.hom ∣_ U s)))⟩,
      inferInstanceAs (QuasiCompact (pullback.snd (f s) (T.hom ∣_ U s)))⟩
  refine SGA.SGA1.ExposeXI.mem_fpqcTopology_of_openCover _ 𝒰 W w hw fun (s : S) ↦ ?_
  rw [Sieve.overEquiv_iff]
  let := hM s
  let := hN s
  have e : pullback.fst (f s) (T.hom ∣_ U s) ≫ f s ≫ (U s).ι = (w s ≫ (V s).ι) ≫ T.hom := by
    rw [pullback.condition_assoc, morphismRestrict_ι, Category.assoc]
  exact ⟨M s, N s, inferInstance, inferInstance, (h4 s).of_comp (pullback.fst (f s) (T.hom ∣_ U s)) e,
    (h5 s).of_comp (pullback.fst (f s) (T.hom ∣_ U s)) e⟩

end Sieve

section Glue

lemma isSheaf_yoneda (Y : Over S) : Presieve.IsSheaf (SGA.SGA1.ExposeXI.fpqc S) (yoneda.obj Y) :=
  have : (Scheme.fpqcTopology.{u}.over S).Subcanonical := GrothendieckTopology.subcanonical_over _ _
  GrothendieckTopology.Subcanonical.isSheaf_of_isRepresentable (yoneda.obj Y)

/-- Two homomorphisms over `T` are equal if they are equal on an fpqc covering of `T`. -/
lemma HomSections.ext_of_sieve {T : Over S} (R : Sieve T) (hR : R ∈ SGA.SGA1.ExposeXI.fpqc S T) {φ ψ : HomSections H G T}
    (h : ∀ ⦃T' : Over S⦄ (f : T' ⟶ T), R f → φ.res f = ψ.res f) : φ = ψ := by
  refine HomSections.ext_app fun Z f x ↦ ?_
  refine (isSheaf_yoneda G.X _ (GrothendieckTopology.pullback_stable _ f hR)).isSeparatedFor.ext fun Z' k hk ↦ ?_
  change k ≫ φ.app f x = k ≫ ψ.app f x
  rw [← HomSections.app_comp, ← HomSections.app_comp]
  have h1 := congrArg (fun χ : HomSections H G Z' ↦ χ.app (𝟙 Z') (k ≫ x)) (h (k ≫ f) hk)
  simp only [HomSections.res_app, Category.id_comp] at h1
  exact h1

/-- Homomorphisms on an fpqc covering glue. -/
lemma HomSections.exists_glue {T : Over S} (R : Sieve T) (hR : R ∈ SGA.SGA1.ExposeXI.fpqc S T)
    (φ : ∀ ⦃T' : Over S⦄ (f : T' ⟶ T), R f → HomSections H G T')
    (hφ : ∀ ⦃T' T'' : Over S⦄ (f : T' ⟶ T) (hf : R f) (g : T'' ⟶ T'),
      (φ f hf).res g = φ (g ≫ f) (R.downward_closed hf g)) :
    ∃ ψ : HomSections H G T, ∀ ⦃T' : Over S⦄ (f : T' ⟶ T) (hf : R f), ψ.res f = φ f hf := by
  -- the value at a point `x ∈ H(Z)`, for `f : Z ⟶ T`
  have hval (Z : Over S) (f : Z ⟶ T) (x : Z ⟶ H.X) : ∃ y : Z ⟶ G.X, ∀ ⦃Z' : Over S⦄ (k : Z' ⟶ Z) (hk : R (k ≫ f)),
      k ≫ y = (φ (k ≫ f) hk).app (𝟙 Z') (k ≫ x) := by
    let fam : Presieve.FamilyOfElements (yoneda.obj G.X) (R.pullback f).arrows :=
      fun Z' k hk ↦ (φ (k ≫ f) hk).app (𝟙 Z') (k ≫ x)
    have hfam : fam.Compatible := by
      refine (Presieve.compatible_iff_sieveCompatible fam).mpr fun Z' Z'' k g hk ↦ ?_
      change (φ ((g ≫ k) ≫ f) _).app (𝟙 Z'') ((g ≫ k) ≫ x) = g ≫ (φ (k ≫ f) hk).app (𝟙 Z') (k ≫ x)
      have e1 := hφ (k ≫ f) hk g
      have e2 : (φ ((g ≫ k) ≫ f) ((R.pullback f).downward_closed hk g)) = (φ (k ≫ f) hk).res g := by
        rw [e1]
        congr 1
      rw [e2, HomSections.res_app, Category.id_comp, Category.assoc, ← HomSections.app_comp, Category.comp_id]
    obtain ⟨y, hy, -⟩ := isSheaf_yoneda G.X (R.pullback f) (GrothendieckTopology.pullback_stable _ f hR) fam hfam
    exact ⟨y, fun Z' k hk ↦ hy k hk⟩
  choose a ha using hval
  have hsep {Z : Over S} (f : Z ⟶ T) {y y' : Z ⟶ G.X} (h : ∀ ⦃Z' : Over S⦄ (k : Z' ⟶ Z), R (k ≫ f) → k ≫ y = k ≫ y') :
      y = y' := (isSheaf_yoneda G.X _ (GrothendieckTopology.pullback_stable _ f hR)).isSeparatedFor.ext
        fun Z' k hk ↦ h k hk
  have hcongr {T' : Over S} {f f' : T' ⟶ T} (e : f = f') (hf : R f) (hf' : R f') : φ f hf = φ f' hf' := by
    subst e
    rfl
  refine ⟨HomSections.mk' (fun Z f x ↦ a Z f x) (fun Z f x y ↦ hsep f fun Z' k hk ↦ ?_)
    (fun Z Z' f h x ↦ hsep (h ≫ f) fun Z'' k hk ↦ ?_), fun T' f hf ↦ HomSections.ext_app fun Z k x ↦ ?_⟩
  · rw [ha _ f _ k hk, MonObj.comp_mul, MonObj.comp_mul, HomSections.app_mul, ha _ f x k hk, ha _ f y k hk]
  · have hk' : R ((k ≫ h) ≫ f) := by rwa [Category.assoc]
    rw [ha _ (h ≫ f) _ k hk, hcongr (Category.assoc k h f).symm hk hk']
    exact (congrArg (fun y ↦ (φ _ hk').app (𝟙 Z'') y) (Category.assoc k h x).symm).trans
      ((ha Z f x (k ≫ h) hk').symm.trans (Category.assoc _ _ _))
  · rw [HomSections.res_app, HomSections.mk'_app]
    have hk : R (𝟙 Z ≫ k ≫ f) := by
      rw [Category.id_comp]
      exact R.downward_closed hf k
    have e1 : a Z (k ≫ f) x = (φ (𝟙 Z ≫ k ≫ f) hk).app (𝟙 Z) x :=
      (Category.id_comp _).symm.trans ((ha Z (k ≫ f) x (𝟙 Z) hk).trans (congrArg _ (Category.id_comp x)))
    rw [e1, hcongr (Category.id_comp (k ≫ f)) hk (R.downward_closed hf k), ← hφ f hf k, HomSections.res_app,
      Category.id_comp]

end Glue

section Theorem

/-- A morphism of schemes is a universal homeomorphism if all its base changes are homeomorphisms. -/
def IsUniversalHomeomorph {S₀ S : Scheme.{u}} (j : S₀ ⟶ S) : Prop :=
  ∀ ⦃T : Scheme.{u}⦄ (f : T ⟶ S), IsHomeomorph (pullback.fst f j)

/-- A surjective closed immersion is a universal homeomorphism. -/
lemma isUniversalHomeomorph_of_isClosedImmersion {S₀ S : Scheme.{u}} (j : S₀ ⟶ S) [IsClosedImmersion j] [Surjective j] :
    IsUniversalHomeomorph j := fun T f ↦
  (isHomeomorph_iff_isEmbedding_surjective).mpr
    ⟨(pullback.fst f j).isClosedEmbedding.isEmbedding, (pullback.fst f j).surjective⟩

variable {S₀ : Scheme.{u}} {j : S₀ ⟶ S} (hj : IsUniversalHomeomorph j)

include hj in
lemma isHomeomorph_fst (T : Over S) : IsHomeomorph (fst T (Over.mk j)).left := hj T.hom

include hj in
/-- X.2.1, first assertion, in terms of sections: if `j : S₀ ⟶ S` is a universal homeomorphism, every homomorphism over `S₀` comes
from exactly one homomorphism over `S`. -/
theorem bijective_res (hH : IsMultiplicativeType H) (hG : IsMultiplicativeType G) :
    Function.Bijective (HomSections.res (H := H) (G := G) (toUnit (Over.mk j))) := by
  have hR := splitSieve_mem hH hG (𝟙_ (Over S))
  have hloc (T : Over S) (hT : IsSplitOver H G T) : Function.Bijective (HomSections.res (H := H) (G := G)
      (fst T (Over.mk j))) := by
    obtain ⟨M, N, _, _, hM, hN⟩ := hT
    exact bijective_res_of_isHomeomorph _ hM hN (isHomeomorph_fst hj T)
  have hu {T : Over S} (f : T ⟶ 𝟙_ (Over S)) : fst T (Over.mk j) ≫ f = snd T (Over.mk j) ≫ toUnit (Over.mk j) :=
    toUnit_unique _ _
  have hres {T T' T'' : Over S} (f : T' ⟶ T) (g : T'' ⟶ T') (φ : HomSections H G T) : (φ.res f).res g = φ.res (g ≫ f) :=
    HomSections.ext_app fun Z k x ↦ by
      rw [HomSections.res_app, HomSections.res_app, HomSections.res_app, Category.assoc]
  refine ⟨fun φ ψ h ↦ HomSections.ext_of_sieve _ hR fun T f hf ↦ (hloc T hf).1 ?_, fun φ₀ ↦ ?_⟩
  · rw [hres, hres, hu f, ← hres, ← hres, h]
  · let φ (T : Over S) (hT : IsSplitOver H G T) : HomSections H G T :=
      ((hloc T hT).2 (φ₀.res (snd T (Over.mk j)))).choose
    have hφ (T : Over S) (hT : IsSplitOver H G T) : (φ T hT).res (fst T (Over.mk j)) = φ₀.res (snd T (Over.mk j)) :=
      ((hloc T hT).2 (φ₀.res (snd T (Over.mk j)))).choose_spec
    obtain ⟨ψ, hψ⟩ := HomSections.exists_glue (splitSieve H G (𝟙_ (Over S))) hR (fun T f hf ↦ φ T hf)
      fun T T' f hf g ↦ by
        have hf' : IsSplitOver H G T := hf
        refine (hloc T' (hf'.of_hom g)).1 ?_
        rw [hres, hφ T' (hf'.of_hom g)]
        have e : fst T' (Over.mk j) ≫ g = (g ▷ Over.mk j) ≫ fst T (Over.mk j) := by simp
        have e' : (g ▷ Over.mk j) ≫ snd T (Over.mk j) = snd T' (Over.mk j) := by simp
        rw [e, ← hres, hφ T hf', hres, e']
    refine ⟨ψ, HomSections.ext_of_sieve _ (splitSieve_mem hH hG (Over.mk j)) fun T f hf ↦ ?_⟩
    rw [hres]
    have e1 := hψ (f ≫ toUnit (Over.mk j)) (show IsSplitOver H G T from hf)
    rw [e1]
    have e2 : f = lift (𝟙 T) f ≫ snd T (Over.mk j) := by simp
    have e3 : lift (𝟙 T) f ≫ fst T (Over.mk j) = 𝟙 T := by simp
    conv_rhs => rw [e2]
    rw [← hres, ← hφ T hf, hres, e3]
    exact HomSections.ext_app fun Z k x ↦ by rw [HomSections.res_app, Category.comp_id]

/-- The homomorphism over `T` defined by a homomorphism of the base changes. -/
noncomputable def sectionsOfHom {T : Over S} (u : (GroupScheme.baseChange T.hom).obj H ⟶ (GroupScheme.baseChange T.hom).obj G) :
    HomSections H G T :=
  HomSections.mk' (fun _ f x ↦ (leftPoints G f).symm (leftPoints H f x ≫ u.hom.hom))
    (fun _ f x y ↦ by
      have h := MonObj.mul_comp (M := ((GroupScheme.baseChange T.hom).obj H).X)
        (N := ((GroupScheme.baseChange T.hom).obj G).X) (leftPoints H f x) (leftPoints H f y) u.hom.hom
      rw [map_mul]
      exact (congrArg (leftPoints G f).symm h).trans (map_mul (leftPoints G f).symm _ _))
    fun _ _ f h x ↦ by
      refine (leftPoints G (h ≫ f)).injective ?_
      rw [MulEquiv.apply_symm_apply, leftPoints_comp, leftPoints_comp, MulEquiv.apply_symm_apply]
      exact Category.assoc _ _ _

/-- A homomorphism over `S`. -/
noncomputable def homOfSections (φ : HomSections H G (𝟙_ (Over S))) : H ⟶ G :=
  yonedaGrpFullyFaithful.preimage
    { app T := GrpCat.ofHom (φ.1 T (toUnit T.unop).op)
      naturality T T' g := by
        ext x
        have := φ.2 (toUnit T.unop).op g x
        refine Eq.trans ?_ this.symm
        have e : (toUnit T.unop).op ≫ g = (toUnit T'.unop).op := Quiver.Hom.unop_inj (toUnit_unique _ _)
        rw [e]
        rfl }

lemma comp_homOfSections (φ : HomSections H G (𝟙_ (Over S))) {T : Over S} (x : T ⟶ H.X) :
    x ≫ (homOfSections φ).hom.hom = φ.app (toUnit T) x := by
  have h := yonedaGrpFullyFaithful.map_preimage (X := H) (Y := G)
    { app T := GrpCat.ofHom (φ.1 T (toUnit T.unop).op)
      naturality T T' g := by
        ext x
        have := φ.2 (toUnit T.unop).op g x
        refine Eq.trans ?_ this.symm
        have e : (toUnit T.unop).op ≫ g = (toUnit T'.unop).op := Quiver.Hom.unop_inj (toUnit_unique _ _)
        rw [e]
        rfl }
  exact congr(($(h).app (op T)).hom x)

include hj in
/-- X.2.1, first assertion: if `j : S₀ ⟶ S` is a universal homeomorphism (SGA: a closed immersion defined by a nil ideal), the
functor `H ↦ H_{S₀}` from groups of multiplicative type over `S` to groups of multiplicative type over `S₀` is fully faithful. -/
theorem bijective_baseChange_map (hH : IsMultiplicativeType H) (hG : IsMultiplicativeType G) :
    Function.Bijective fun u : H ⟶ G ↦ (GroupScheme.baseChange j).map u := by
  have key (u : H ⟶ G) {Z : Over S} (f : Z ⟶ Over.mk j) (x : Z ⟶ H.X) :
      leftPoints H f x ≫ ((GroupScheme.baseChange j).map u).hom.hom = leftPoints G f (x ≫ u.hom.hom) := by
    refine (GroupScheme.pointsMulEquiv j G.X (overLeft f)).injective ?_
    refine (GroupScheme.pointsMulEquiv_comp_map j u _).trans ?_
    refine (congrArg (· ≫ u.hom.hom) (MulEquiv.apply_symm_apply (GroupScheme.pointsMulEquiv j H.X (overLeft f)) _)).trans ?_
    refine Eq.trans ?_ (MulEquiv.apply_symm_apply (GroupScheme.pointsMulEquiv j G.X (overLeft f)) _).symm
    exact Category.assoc _ _ _
  refine ⟨fun u v h ↦ ?_, fun u₀ ↦ ?_⟩
  · let s (w : H ⟶ G) : HomSections H G (𝟙_ (Over S)) :=
      HomSections.mk' (fun _ _ x ↦ x ≫ w.hom.hom) (fun _ _ x y ↦ MonObj.mul_comp _ _ _) fun _ _ _ _ _ ↦ Category.assoc _ _ _
    have hs : s u = s v := (bijective_res hj hH hG).1 (HomSections.ext_app fun Z f x ↦ by
      refine (leftPoints G f).injective ?_
      refine (key u f x).symm.trans (Eq.trans ?_ (key v f x))
      exact congrArg (fun w : (GroupScheme.baseChange j).obj H ⟶ (GroupScheme.baseChange j).obj G ↦
        leftPoints H f x ≫ w.hom.hom) h)
    refine Grp.hom_ext _ _ ?_
    have h1 := congrArg (fun φ : HomSections H G (𝟙_ (Over S)) ↦ φ.app (toUnit H.X) (𝟙 H.X)) hs
    have hid (w : H ⟶ G) : (s w).app (toUnit H.X) (𝟙 H.X) = w.hom.hom := Category.id_comp w.hom.hom
    exact (hid u).symm.trans (h1.trans (hid v))
  · obtain ⟨φ, hφ⟩ := (bijective_res hj hH hG).2 (sectionsOfHom (T := Over.mk j) u₀)
    refine ⟨homOfSections φ, Grp.hom_ext _ _ ?_⟩
    refine yoneda.map_injective ?_
    ext Z y
    let Z' : Over S := (Over.map j).obj Z.unop
    let f : Z' ⟶ Over.mk j := Over.homMk Z.unop.hom rfl
    let x : Z' ⟶ H.X := GroupScheme.pointsMulEquiv j H.X Z.unop y
    have hy : leftPoints H f x = y := by
      refine (GroupScheme.pointsMulEquiv j H.X Z.unop).injective ?_
      refine (MulEquiv.apply_symm_apply _ _).trans ?_
      ext1
      exact Category.id_comp (Over.Hom.left x)
    change y ≫ ((GroupScheme.baseChange j).map (homOfSections φ)).hom.hom = y ≫ u₀.hom.hom
    rw [← hy]
    have h1 := congrArg (fun ψ : HomSections H G (Over.mk j) ↦ ψ.app f x) hφ
    have h2 : x ≫ (homOfSections φ).hom.hom = (leftPoints G f).symm (leftPoints H f x ≫ u₀.hom.hom) := by
      refine (comp_homOfSections φ x).trans (Eq.trans ?_ h1)
      change φ.app (toUnit Z') x = φ.app (f ≫ toUnit (Over.mk j)) x
      rw [toUnit_unique (toUnit Z') (f ≫ toUnit (Over.mk j))]
    refine (key (homOfSections φ) f x).trans ?_
    rw [h2]
    exact MulEquiv.apply_symm_apply _ _

include hj in
/-- X.2.1: two groups of multiplicative type over `S` which are isomorphic over `S₀` are isomorphic over `S`. -/
theorem nonempty_iso_of_baseChange (hH : IsMultiplicativeType H) (hG : IsMultiplicativeType G)
    (e : (GroupScheme.baseChange j).obj H ≅ (GroupScheme.baseChange j).obj G) : Nonempty (H ≅ G) := by
  obtain ⟨u, hu⟩ := (bijective_baseChange_map hj hH hG).2 e.hom
  obtain ⟨v, hv⟩ := (bijective_baseChange_map hj hG hH).2 e.inv
  dsimp only at hu hv
  refine ⟨⟨u, v, (bijective_baseChange_map hj hH hH).1 ?_, (bijective_baseChange_map hj hG hG).1 ?_⟩⟩
  · change (GroupScheme.baseChange j).map (u ≫ v) = (GroupScheme.baseChange j).map (𝟙 H)
    rw [Functor.map_comp, hu, hv, e.hom_inv_id, CategoryTheory.Functor.map_id]
  · change (GroupScheme.baseChange j).map (v ≫ u) = (GroupScheme.baseChange j).map (𝟙 G)
    rw [Functor.map_comp, hu, hv, e.inv_hom_id, CategoryTheory.Functor.map_id]

include hj in
/-- X.2.2, trivial groups: a group of multiplicative type is diagonalizable if it is so over `S₀`. -/
theorem isDiagonalizable_of_baseChange (hH : IsMultiplicativeType H)
    (h : IsDiagonalizable ((GroupScheme.baseChange j).obj H)) : IsDiagonalizable H := by
  obtain ⟨M, _, ⟨e⟩⟩ := h
  exact ⟨M, _, nonempty_iso_of_baseChange hj hH (isMultiplicativeType_diagonalizableGroup S M)
    (e ≪≫ (baseChangeDiagonalizableGroupIso j).symm)⟩

/-- The base change of a universal homeomorphism is a universal homeomorphism. -/
lemma IsUniversalHomeomorph.pullback_fst (hj : IsUniversalHomeomorph j) {T : Scheme.{u}} (f : T ⟶ S) :
    IsUniversalHomeomorph (pullback.fst f j) := fun T' g ↦ by
  let e := pullbackRightPullbackFstIso f j g
  have h1 : pullback.fst g (pullback.fst f j) = e.hom ≫ pullback.fst (g ≫ f) j :=
    (pullbackRightPullbackFstIso_hom_fst f j g).symm
  rw [h1]
  exact (hj (g ≫ f)).comp e.hom.homeomorph.isHomeomorph

/-- A universal homeomorphism is a homeomorphism. -/
lemma IsUniversalHomeomorph.isHomeomorph (hj : IsUniversalHomeomorph j) : IsHomeomorph j := by
  have h2 : j = inv (pullback.snd (𝟙 S) j) ≫ pullback.fst (𝟙 S) j := by
    rw [IsIso.eq_inv_comp, ← pullback.condition, Category.comp_id]
  rw [h2]
  exact (hj (𝟙 S)).comp (inv (pullback.snd (𝟙 S) j)).homeomorph.isHomeomorph

include hj in
/-- X.2.2, locally trivial groups: a group of multiplicative type is locally diagonalizable if it is so over `S₀`. -/
theorem isLocallyDiagonalizable_of_baseChange (hH : IsMultiplicativeType H)
    (h : IsLocallyDiagonalizable ((GroupScheme.baseChange j).obj H)) : IsLocallyDiagonalizable H := fun s ↦ by
  obtain ⟨s₀, rfl⟩ := hj.isHomeomorph.surjective s
  obtain ⟨U₀, hs₀, hU₀⟩ := h s₀
  let U : S.Opens := ⟨j '' U₀, hj.isHomeomorph.isOpenMap _ U₀.isOpen⟩
  refine ⟨U, ⟨s₀, hs₀, rfl⟩, isDiagonalizable_of_baseChange (hj.pullback_fst U.ι) (hH.baseChange U.ι) ?_⟩
  have hr : Set.range (pullback.snd U.ι j) ⊆ Set.range U₀.ι := by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨x, rfl⟩
    obtain ⟨y, hy, hxy⟩ := (pullback.fst U.ι j x).2
    have e : j (pullback.snd U.ι j x) = j y := by
      rw [hxy, ← Scheme.Hom.comp_apply, ← pullback.condition]
      rfl
    rw [hj.isHomeomorph.injective e]
    exact hy
  refine IsDiagonalizable.baseChange_of_eq ((hU₀.of_comp' rfl).of_comp
    (IsOpenImmersion.lift U₀.ι (pullback.snd U.ι j) hr) (k := pullback.snd U.ι j ≫ j) ?_) pullback.condition
  rw [← Category.assoc, IsOpenImmersion.lift_fac]

end Theorem

end SGA.SGA3.ExposeX
