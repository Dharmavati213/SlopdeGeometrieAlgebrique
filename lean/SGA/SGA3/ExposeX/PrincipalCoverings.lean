/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA3.ExposeX.Characters
import SGA.SGA3.ExposeX.GroupDescent

/-!
# Diagonalizable groups over a principal covering, and descent

Let `P` be an `S`-scheme on which a group `Δ` acts. The action is principal (`IsPrincipalAction`) if two points of `P` with values
in the same `S`-scheme differ, locally, by a unique element of `Δ`.

* `isPrincipalAction_of_isIso`: this holds if `(σ, p) ↦ (p, σ p)` is an isomorphism from `∐_Δ P` to `P ×_S P`.
* `GroupDescent.ofModule`: if `Δ` acts on the commutative group `M`, the group scheme `D_P(M)` has a descent datum.
* `exists_grp_of_module`: so there is a group scheme `H` over `S` with `H_P = D_P(M)`, and the action of `Δ` on the characters of
  `H` over `P` is the action on `M`.

## References

* SGA 3, Exposé X, §1.
-/

universe w u

open CategoryTheory Limits Opposite AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
open MonObj SGA.SGA3.ExposeVIII SGA.SGA3.ExposeIX GroupScheme

namespace SGA.SGA3.ExposeX

variable {S : Scheme.{u}} {P : Over S} {Δ : Type w} [Group Δ]

/-- The spectrum of the residue field of a point of `Z`, as an `S`-scheme. -/
noncomputable abbrev ptOver (Z : Over S) (z : Z.left) : Over S := Over.mk (Z.left.fromSpecResidueField z ≫ Z.hom)

/-- The map from the spectrum of the residue field. -/
noncomputable abbrev ptι (Z : Over S) (z : Z.left) : ptOver Z z ⟶ Z := Over.homMk (Z.left.fromSpecResidueField z)

lemma ptι_apply (Z : Over S) (z : Z.left) (y : (ptOver Z z).left) : (ptι Z z).left y = z :=
  Scheme.fromSpecResidueField_apply z y

instance (Z : Over S) (z : Z.left) : Nonempty (ptOver Z z).left :=
  ⟨IsLocalRing.closedPoint (Z.left.residueField z)⟩

/-- The action of `Δ` on the `S`-scheme `P` is principal: two points of `P` with values in the same `S`-scheme differ, locally, by a
unique element of `Δ`. Here `σ ∈ Δ` acts on points by `a ↦ a ≫ (act σ).hom`. -/
structure IsPrincipalAction (act : Δ →* Aut P) : Prop where
  exists_diff : ∀ ⦃Z : Over S⦄ (a b : Z ⟶ P), ∃ l : LocallyConstant Z.left Δ, ∀ ⦃Z' : Over S⦄ (h : Z' ⟶ Z) (σ : Δ),
    (∀ z, l (h.left z) = σ) → h ≫ b = h ≫ a ≫ (act σ).hom
  eq_one : ∀ ⦃Z : Over S⦄ [Nonempty Z.left] (a : Z ⟶ P) (σ : Δ), a ≫ (act σ).hom = a → σ = 1

section Aut

variable (act : Δ →* Aut P)

lemma act_mul_hom (σ σ' : Δ) : (act (σ * σ')).hom = (act σ').hom ≫ (act σ).hom := by rw [map_mul]; rfl

lemma act_one_hom : (act 1).hom = 𝟙 P := by rw [map_one]; rfl

lemma act_hom_inv (σ : Δ) : (act σ).hom ≫ (act σ⁻¹).hom = 𝟙 P := by
  rw [← act_mul_hom, inv_mul_cancel, act_one_hom]

lemma act_inv_hom (σ : Δ) : (act σ⁻¹).hom ≫ (act σ).hom = 𝟙 P := by
  rw [← act_mul_hom, mul_inv_cancel, act_one_hom]

end Aut

namespace IsPrincipalAction

variable {act : Δ →* Aut P} (hP : IsPrincipalAction act) {Z Z' : Over S}

/-- The locally constant function with values in `Δ` which sends `a` to `b`. -/
noncomputable def diff (a b : Z ⟶ P) : LocallyConstant Z.left Δ := (hP.exists_diff a b).choose

lemma comp_eq_of_diff (a b : Z ⟶ P) (h : Z' ⟶ Z) {σ : Δ} (hσ : ∀ z, hP.diff a b (h.left z) = σ) :
    h ≫ b = h ≫ a ≫ (act σ).hom := (hP.exists_diff a b).choose_spec h σ hσ

include hP in
lemma eq_of_comp_eq [Nonempty Z.left] (a : Z ⟶ P) {σ σ' : Δ} (h : a ≫ (act σ).hom = a ≫ (act σ').hom) : σ = σ' := by
  refine (inv_mul_eq_one.mp (hP.eq_one a _ ?_))
  rw [act_mul_hom, reassoc_of% h.symm, act_hom_inv, Category.comp_id]

/-- The difference of `a` and `b` at a point, if one knows it on some scheme over that point. -/
lemma diff_apply_eq (a b : Z ⟶ P) (h : Z' ⟶ Z) {σ : Δ} (hσ : h ≫ b = h ≫ a ≫ (act σ).hom) (z : Z'.left) :
    hP.diff a b (h.left z) = σ := by
  have h1 : (ptι Z' z ≫ h) ≫ b = (ptι Z' z ≫ h) ≫ a ≫ (act (hP.diff a b (h.left z))).hom :=
    hP.comp_eq_of_diff a b (ptι Z' z ≫ h) fun y ↦ by
      rw [Over.comp_left, Scheme.Hom.comp_apply, ptι_apply]
  have h2 : (ptι Z' z ≫ h) ≫ b = (ptι Z' z ≫ h) ≫ a ≫ (act σ).hom := by rw [Category.assoc, hσ, Category.assoc]
  refine hP.eq_of_comp_eq ((ptι Z' z ≫ h) ≫ a) ?_
  exact (Category.assoc _ _ _).trans ((h1.symm.trans h2).trans (Category.assoc _ _ _).symm)

/-- At a point, `b` is the translate of `a`. -/
lemma ptι_comp (a b : Z ⟶ P) (z : Z.left) : ptι Z z ≫ b = ptι Z z ≫ a ≫ (act (hP.diff a b z)).hom :=
  hP.comp_eq_of_diff a b _ fun y ↦ by rw [ptι_apply]

lemma diff_comp (a b : Z ⟶ P) (h : Z' ⟶ Z) (z : Z'.left) : hP.diff (h ≫ a) (h ≫ b) z = hP.diff a b (h.left z) := by
  have h1 := hP.ptι_comp (h ≫ a) (h ≫ b) z
  have h2 := hP.diff_apply_eq a b (ptι Z' z ≫ h) (σ := hP.diff (h ≫ a) (h ≫ b) z) (by
    rw [Category.assoc, Category.assoc, h1, Category.assoc]) (Classical.arbitrary _)
  rw [← h2, Over.comp_left, Scheme.Hom.comp_apply, ptι_apply]

lemma diff_mul (a b c : Z ⟶ P) (z : Z.left) : hP.diff a c z = hP.diff b c z * hP.diff a b z := by
  have h2 := hP.diff_apply_eq a c (ptι Z z) (σ := hP.diff b c z * hP.diff a b z) (by
    rw [hP.ptι_comp b c z, ← Category.assoc, hP.ptι_comp a b z, act_mul_hom, Category.assoc, Category.assoc])
    (Classical.arbitrary _)
  rw [← h2, ptι_apply]

lemma diff_self (a : Z ⟶ P) (z : Z.left) : hP.diff a a z = 1 := by
  have h2 := hP.diff_apply_eq a a (ptι Z z) (σ := 1) (by rw [act_one_hom, Category.comp_id]) (Classical.arbitrary _)
  rw [← h2, ptι_apply]

lemma diff_act (a : Z ⟶ P) (σ : Δ) (z : Z.left) : hP.diff a (a ≫ (act σ).hom) z = σ := by
  have h2 := hP.diff_apply_eq a (a ≫ (act σ).hom) (ptι Z z) (σ := σ) rfl (Classical.arbitrary _)
  rwa [ptι_apply] at h2

end IsPrincipalAction

section OfIso

/-- If `(σ, p) ↦ (p, σ p)` is an isomorphism from `∐_Δ P` to `P ×_S P`, the action is principal. -/
theorem isPrincipalAction_of_isIso {Δ : Type u} [Group Δ] (act : Δ →* Aut P)
    (h : IsIso (Sigma.desc fun σ : Δ ↦ (lift (𝟙 P) (act σ).hom).left : ∐ (fun _ : Δ ↦ P.left) ⟶ (P ⊗ P).left)) :
    IsPrincipalAction act := by
  let F : Δ → Scheme.{u} := fun _ ↦ P.left
  let φ : ∐ F ⟶ (P ⊗ P).left := Sigma.desc fun σ : Δ ↦ (lift (𝟙 P) (act σ).hom).left
  have hφ : IsIso φ := h
  have hι (σ : Δ) : Sigma.ι F σ ≫ φ = (lift (𝟙 P) (act σ).hom).left := Sigma.ι_desc _ _
  -- the part of `P × P` where the second coordinate is `σ` times the first
  let V (σ : Δ) : (P ⊗ P).left.Opens := (inv φ) ⁻¹ᵁ (Sigma.ι F σ).opensRange
  have hVcov (x : (P ⊗ P).left) : ∃ σ, x ∈ V σ := by
    obtain ⟨σ, y, hy⟩ := (sigmaOpenCover F).exists_eq (inv φ x)
    exact ⟨σ, y, hy⟩
  have hVdisj {x : (P ⊗ P).left} {σ σ' : Δ} (h : x ∈ V σ) (h' : x ∈ V σ') : σ = σ' := by
    by_contra hne
    have := disjoint_opensRange_sigmaι F σ σ' hne
    exact (this.le_bot ⟨h, h'⟩ : _)
  -- a map with values in `V σ`
  have hV {Z : Over S} (t : Z ⟶ P ⊗ P) (σ : Δ) (ht : ∀ z, t.left z ∈ V σ) : t ≫ snd P P = t ≫ fst P P ≫ (act σ).hom := by
    have hr : Set.range (t.left ≫ inv φ) ⊆ Set.range (Sigma.ι F σ) := by
      rintro _ ⟨z, rfl⟩
      exact ht z
    let m : Z.left ⟶ P.left := IsOpenImmersion.lift (Sigma.ι F σ) (t.left ≫ inv φ) hr
    have hm : m ≫ Sigma.ι F σ = t.left ≫ inv φ := IsOpenImmersion.lift_fac _ _ _
    have e : t.left = m ≫ (lift (𝟙 P) (act σ).hom).left := by
      rw [← hι, reassoc_of% hm, IsIso.inv_hom_id, Category.comp_id]
    have e1 : (lift (𝟙 P) (act σ).hom).left ≫ (fst P P).left = 𝟙 _ := by
      rw [← Over.comp_left, lift_fst]; rfl
    have e2 : (lift (𝟙 P) (act σ).hom).left ≫ (snd P P).left = (act σ).hom.left := by
      rw [← Over.comp_left, lift_snd]
    ext1
    rw [Over.comp_left, Over.comp_left, Over.comp_left, e, Category.assoc, Category.assoc, e2, reassoc_of% e1]
  have hV' {Z : Over S} (t : Z ⟶ P ⊗ P) (σ : Δ) (ht : t ≫ snd P P = t ≫ fst P P ≫ (act σ).hom) (z : Z.left) :
      t.left z ∈ V σ := by
    have e : t = (t ≫ fst P P) ≫ lift (𝟙 P) (act σ).hom := by
      ext1
      · rw [Category.assoc, Category.assoc, lift_fst, Category.comp_id]
      · rw [Category.assoc, Category.assoc, lift_snd, ht]
    have e' : t.left ≫ inv φ = (t ≫ fst P P).left ≫ Sigma.ι F σ := by
      rw [IsIso.comp_inv_eq, Category.assoc, hι, ← Over.comp_left, ← e]
    exact ⟨(t ≫ fst P P).left z, by rw [← Scheme.Hom.comp_apply, ← e', Scheme.Hom.comp_apply]⟩
  refine ⟨fun Z a b ↦ ?_, fun Z _ a σ ha ↦ ?_⟩
  · choose g hg using fun z : Z.left ↦ hVcov ((lift a b).left z)
    have hloc (σ : Δ) : g ⁻¹' {σ} = (lift a b).left ⁻¹' (V σ) := by
      ext z
      exact ⟨fun hz ↦ (show g z = σ from hz) ▸ hg z, fun hz ↦ hVdisj (hg z) hz⟩
    refine ⟨⟨g, IsLocallyConstant.iff_isOpen_fiber.mpr fun σ ↦ ?_⟩, fun Z' h σ hσ ↦ ?_⟩
    · rw [hloc]
      exact (V σ).isOpen.preimage (lift a b).left.continuous
    · have := hV (h ≫ lift a b) σ fun z ↦ by
        have e : (h ≫ lift a b).left z = (lift a b).left (h.left z) := by rw [Over.comp_left, Scheme.Hom.comp_apply]
        rw [e]
        exact hσ z ▸ hg (h.left z)
      simpa using this
  · obtain ⟨z⟩ := (inferInstance : Nonempty Z.left)
    refine hVdisj (x := (lift a a).left z) (hV' (lift a a) σ ?_ z) (hV' (lift a a) 1 ?_ z)
    · rw [lift_snd, lift_fst_assoc, ha]
    · rw [lift_snd, lift_fst_assoc, act_one_hom, Category.comp_id]

end OfIso

section Twist

variable {M : Type u} [CommGroup M] [MulDistribMulAction Δ M] {T T' : Scheme.{u}}

/-- The action of a locally constant function with values in `Δ` on the characters of `M`. -/
noncomputable def charTwist (l : LocallyConstant T Δ) : (M →* Γ(T, ⊤)ˣ) →* (M →* Γ(T, ⊤)ˣ) where
  toFun χ :=
    { toFun m := Scheme.evalUnit (l.map fun σ ↦ σ⁻¹ • m) χ
      map_one' := by
        have : (l.map fun σ ↦ σ⁻¹ • (1 : M)) = 1 := LocallyConstant.ext fun x ↦ smul_one _
        rw [this, Scheme.evalUnit_one_left]
      map_mul' m m' := by
        have : (l.map fun σ ↦ σ⁻¹ • (m * m')) = (l.map fun σ ↦ σ⁻¹ • m) * l.map fun σ ↦ σ⁻¹ • m' :=
          LocallyConstant.ext fun x ↦ smul_mul' _ _ _
        rw [this, Scheme.evalUnit_mul_left] }
  map_one' := MonoidHom.ext fun m ↦ Scheme.evalUnit_one_right _
  map_mul' χ χ' := MonoidHom.ext fun m ↦ Scheme.evalUnit_mul_right _ χ χ'

lemma charTwist_apply (l : LocallyConstant T Δ) (χ : M →* Γ(T, ⊤)ˣ) (m : M) :
    charTwist l χ m = Scheme.evalUnit (l.map fun σ ↦ σ⁻¹ • m) χ := rfl

/-- The value of `charTwist l χ` where `l` is equal to `σ`. -/
lemma res_charTwist (l : LocallyConstant T Δ) (χ : M →* Γ(T, ⊤)ˣ) (m : M) {σ : Δ} {V : T.Opens}
    (hV : ∀ x ∈ V, l x = σ) : Scheme.res V (charTwist l χ m : Γ(T, ⊤)) = Scheme.res V (χ (σ⁻¹ • m) : Γ(T, ⊤)) :=
  Scheme.res_evalUnit _ χ fun x hx ↦ show (l x)⁻¹ • m = σ⁻¹ • m by rw [hV x hx]

lemma charTwist_const (l : LocallyConstant T Δ) (χ : M →* Γ(T, ⊤)ˣ) (m : M) {σ : Δ} (hl : ∀ x, l x = σ) :
    charTwist l χ m = χ (σ⁻¹ • m) := by
  have : (l.map fun σ ↦ σ⁻¹ • m) = LocallyConstant.const T (σ⁻¹ • m) := LocallyConstant.ext fun x ↦ by
    change (l x)⁻¹ • m = _
    rw [hl]
    rfl
  rw [charTwist_apply, this, Scheme.evalUnit_const]

lemma charTwist_charTwist (l l' l'' : LocallyConstant T Δ) (h : ∀ x, l'' x = l' x * l x) (χ : M →* Γ(T, ⊤)ˣ) :
    charTwist l' (charTwist l χ) = charTwist l'' χ := by
  refine MonoidHom.ext fun m ↦ ?_
  rw [charTwist_apply l'']
  refine Scheme.eq_evalUnit _ _ _ fun x ↦ ?_
  let V : T.Opens := ⟨l ⁻¹' {l x} ∩ l' ⁻¹' {l' x}, (l.isLocallyConstant _).inter (l'.isLocallyConstant _)⟩
  refine ⟨V, ⟨rfl, rfl⟩, ?_⟩
  rw [res_charTwist l' (charTwist l χ) m (σ := l' x) (V := V) fun y hy ↦ hy.2,
    res_charTwist l χ _ (σ := l x) (V := V) fun y hy ↦ hy.1]
  change _ = Scheme.res V (χ ((l'' x)⁻¹ • m) : Γ(T, ⊤))
  rw [h, mul_inv_rev, mul_smul]

lemma appTop_charTwist (g : T' ⟶ T) (l : LocallyConstant T Δ) (l' : LocallyConstant T' Δ) (h : ∀ x, l' x = l (g x))
    (χ : M →* Γ(T, ⊤)ˣ) : (Units.map (g.appTop.hom : Γ(T, ⊤) →* Γ(T', ⊤))).comp (charTwist l χ) =
      charTwist l' ((Units.map (g.appTop.hom : Γ(T, ⊤) →* Γ(T', ⊤))).comp χ) := by
  refine MonoidHom.ext fun m ↦ ?_
  refine (Scheme.appTop_evalUnit g (l.map fun σ ↦ σ⁻¹ • m) χ).trans ?_
  rw [charTwist_apply]
  have : Scheme.pullbackLocallyConstant g (l.map fun σ ↦ σ⁻¹ • m) = l'.map fun σ ↦ σ⁻¹ • m :=
    LocallyConstant.ext fun x ↦ by
      change (l (g x))⁻¹ • m = (l' x)⁻¹ • m
      rw [h]
  rw [this]
  rfl

end Twist

section Descent

variable {act : Δ →* Aut P} (hP : IsPrincipalAction act) (M : Type u) [CommGroup M] [MulDistribMulAction Δ M]

/-- The points of `D_P(M)` over a map to `P` are the characters of `M`. -/
noncomputable def dPoints {Z : Over S} (a : Z ⟶ P) :
    PtsOver (Grp.mk (diagonalizableGroup P.left M)) a ≃* (M →* Γ(Z.left, ⊤)ˣ) :=
  diagonalizableGroupPoints (M := M) (overLeft a)

variable {M} in
lemma dPoints_pull {Z Z' : Over S} {a : Z ⟶ P} {a' : Z' ⟶ P} (h : Z' ⟶ Z) (e : h ≫ a = a')
    (x : PtsOver (Grp.mk (diagonalizableGroup P.left M)) a) :
    dPoints M a' (pull h e x) = (Units.map (h.left.appTop.hom : Γ(Z.left, ⊤) →* Γ(Z'.left, ⊤))).comp (dPoints M a x) :=
  diagonalizableGroupPoints_comp (Over.homMk h.left congr(($e).left) : overLeft a' ⟶ overLeft a) x

/-- The descent datum on `D_P(M)` defined by an action of `Δ` on `M`. -/
noncomputable def GroupDescent.ofModule : GroupDescent (Grp.mk (diagonalizableGroup P.left M)) where
  tr a b := ((dPoints M b).symm.toMonoidHom.comp (charTwist (hP.diff a b))).comp (dPoints M a).toMonoidHom
  tr_pull {Z Z' a b a' b'} h e e' x := by
    subst e e'
    refine (dPoints M (h ≫ b)).injective ?_
    refine (MulEquiv.apply_symm_apply (dPoints M (h ≫ b)) _).trans ?_
    rw [dPoints_pull]
    refine Eq.trans ?_ (congrArg _ (MulEquiv.apply_symm_apply (dPoints M b) _).symm)
    refine Eq.trans ?_ (appTop_charTwist h.left (hP.diff a b) (hP.diff (h ≫ a) (h ≫ b)) (hP.diff_comp a b h) _).symm
    exact congrArg (charTwist _) (dPoints_pull h rfl x)
  tr_tr {Z} a b c x := by
    refine (dPoints M c).injective ?_
    refine (MulEquiv.apply_symm_apply (dPoints M c) _).trans ?_
    refine Eq.trans ?_ (MulEquiv.apply_symm_apply (dPoints M c) _).symm
    refine (congrArg (charTwist _) (MulEquiv.apply_symm_apply (dPoints M b) _)).trans ?_
    exact charTwist_charTwist _ _ _ (hP.diff_mul a b c) _
  tr_self {Z} a x := by
    refine (dPoints M a).injective ?_
    refine (MulEquiv.apply_symm_apply (dPoints M a) _).trans (MonoidHom.ext fun m ↦ ?_)
    exact (charTwist_const _ _ m (hP.diff_self a)).trans (by rw [inv_one, one_smul]; rfl)

lemma dPoints_tr {Z : Over S} (a b : Z ⟶ P) (x : PtsOver (Grp.mk (diagonalizableGroup P.left M)) a) :
    dPoints M b ((GroupDescent.ofModule hP M).tr a b x) = charTwist (hP.diff a b) (dPoints M a x) :=
  MulEquiv.apply_symm_apply (dPoints M b) _

include hP in
/-- X.1.1, existence. Let `P ⟶ S` have sections locally for the fpqc topology, with a principal action of `Δ`. Let `M` be a
commutative group on which `Δ` acts. There is a group scheme `H`, affine over `S`, with an isomorphism of `H_P` with `D_P(M)`, such
that `σ ∈ Δ` acts on the characters of `H` over `P` as on `M`. -/
theorem exists_grp_of_module (hloc : HasLocalSections P) : ∃ (H : Grp (Over S))
    (e : (GroupScheme.baseChange P.hom).obj H ≅ Grp.mk (diagonalizableGroup P.left M)), IsAffineHom H.X.hom ∧
      ∀ (σ : Δ) (m : M), Chars.res (act σ⁻¹).hom (charOf e (𝟙 P) m) = charOf e (𝟙 P) (σ • m) := by
  obtain ⟨H, e, hH, he⟩ := (GroupDescent.ofModule hP M).exists_grp hloc
  refine ⟨H, e, hH, fun σ m ↦ Chars.ext_app fun Z f x ↦ ?_⟩
  rw [Chars.res_app, charOf_app, charOf_app]
  have key {a : Z ⟶ P} (y : Z ⟶ H.X) : pointCharEquiv e a y = dPoints M a (leftPoints H a y ≫ e.hom.hom.hom) := rfl
  rw [Category.comp_id, Category.comp_id, key, key, ← he f (f ≫ (act σ⁻¹).hom) x, dPoints_tr]
  rw [charTwist_const _ _ m (hP.diff_act f σ⁻¹), inv_inv]

end Descent

end SGA.SGA3.ExposeX
