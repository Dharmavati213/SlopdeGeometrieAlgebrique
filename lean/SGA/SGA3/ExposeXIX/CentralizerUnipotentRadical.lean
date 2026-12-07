/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA3.ExposeXII.MaximalTorusContainsCentre
import SGA.SGA3.ExposeXII.NilpotentRank
import SGA.SGA3.ExposeXIX.ReductiveCentralizers
import SGA.SGA3.ExposeXIX.TorusInvariants

/-!
# SGA 3, Exposé XIX, 1.3.1: `rad^u(Centr(Q)) = rad^u(G) ∩ Centr(Q)`

Let `k` be an algebraically closed field, `G` a smooth connected affine group over `k`, `K` a subtorus of `G`, `c : D ⟶ G` its
centralizer and `j : R ⟶ G` the unipotent radical of `G`.

* `conjAction j hn ψ`: a group `Q` with a homomorphism `ψ : Q ⟶ G` acts on a normal subgroup `R` of `G` by conjugation.
* `connectedSpace_torusChar`: the split torus `D(ℤ ^ r)` over a field is connected.
* `exists_unipotentRadical_centralizer`: 1.3.1, as an equality. The intersection `R ∩ D` is a closed subgroup `l : I ⟶ D`, and it is
  the unipotent radical of `D`. In particular the intersection is smooth and connected.

The proof is SGA's. `K` acts on `R` by conjugation, and `R ∩ D` is the subgroup of invariants `R^K`. It is smooth and connected by 1.4
(`exists_invariants`, `connectedSpace_invariants`). So it lies in `rad^u(D)` (it is unipotent, and normal in `D`). Conversely
`rad^u(D) ⊆ R` (`exists_fac_of_centralizer`, from the Chevalley seminar's result on points).
-/

set_option backward.isDefEq.respectTransparency.types false

universe u

open CategoryTheory Limits Opposite AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
open MonObj SGA.SGA3.ExposeVIII SGA.SGA3.ExposeIX SGA.SGA3.ExposeXI SGA.SGA3.ExposeXII
open CategoryTheory.PresheafGroupAction
open SGA.SGA3.ExposeXVII (IsUnipotent isMonHom_of_comp_mono)

namespace SGA.SGA3.ExposeXIX

section Conjugation

variable {S : Scheme.{u}} {R G Q : Grp (Over S)} (j : R ⟶ G) [Mono j.hom.hom] (hn : (rangeFunctor j.hom.hom).IsNormal) (ψ : Q ⟶ G)

omit [Mono j.hom.hom] in
include hn in
lemma exists_conjPoint {X : Over S} (q : X ⟶ Q.X) (x : X ⟶ R.X) :
    ∃ y : X ⟶ R.X, y ≫ j.hom.hom = (q ≫ ψ.hom.hom) * (x ≫ j.hom.hom) * (q ≫ ψ.hom.hom)⁻¹ :=
  (mem_rangeFunctor_iff _ _).mp ((hn (op X)).conj_mem _ ⟨x, rfl⟩ (q ≫ ψ.hom.hom))

/-- The conjugate `ψ(q) x ψ(q)⁻¹` of a point `x` of the normal subgroup `R` by a point `q` of `Q`, as a point of `R`. -/
noncomputable def conjPoint {X : Over S} (q : X ⟶ Q.X) (x : X ⟶ R.X) : X ⟶ R.X := (exists_conjPoint j hn ψ q x).choose

omit [Mono j.hom.hom] in
lemma conjPoint_comp {X : Over S} (q : X ⟶ Q.X) (x : X ⟶ R.X) :
    conjPoint j hn ψ q x ≫ j.hom.hom = (q ≫ ψ.hom.hom) * (x ≫ j.hom.hom) * (q ≫ ψ.hom.hom)⁻¹ :=
  (exists_conjPoint j hn ψ q x).choose_spec

lemma eq_conjPoint_iff {X : Over S} (q : X ⟶ Q.X) (x y : X ⟶ R.X) :
    y = conjPoint j hn ψ q x ↔ y ≫ j.hom.hom = (q ≫ ψ.hom.hom) * (x ≫ j.hom.hom) * (q ≫ ψ.hom.hom)⁻¹ := by
  rw [← conjPoint_comp j hn ψ q x]
  exact (cancel_mono j.hom.hom).symm

lemma conjPoint_mul {X : Over S} (q : X ⟶ Q.X) (x x' : X ⟶ R.X) :
    conjPoint j hn ψ q (x * x') = conjPoint j hn ψ q x * conjPoint j hn ψ q x' := by
  refine ((eq_conjPoint_iff j hn ψ q _ _).mpr ?_).symm
  rw [MonObj.mul_comp, MonObj.mul_comp, conjPoint_comp, conjPoint_comp]
  group

lemma one_conjPoint {X : Over S} (x : X ⟶ R.X) : conjPoint j hn ψ 1 x = x := by
  refine ((eq_conjPoint_iff j hn ψ 1 x x).mpr ?_).symm
  rw [MonObj.one_comp, inv_one, _root_.one_mul, _root_.mul_one]

lemma mul_conjPoint {X : Over S} (q q' : X ⟶ Q.X) (x : X ⟶ R.X) :
    conjPoint j hn ψ (q * q') x = conjPoint j hn ψ q (conjPoint j hn ψ q' x) := by
  refine ((eq_conjPoint_iff j hn ψ _ x _).mpr ?_).symm
  rw [conjPoint_comp, conjPoint_comp, MonObj.mul_comp]
  group

lemma comp_conjPoint {X Y : Over S} (f : Y ⟶ X) (q : X ⟶ Q.X) (x : X ⟶ R.X) :
    f ≫ conjPoint j hn ψ q x = conjPoint j hn ψ (f ≫ q) (f ≫ x) := by
  refine (eq_conjPoint_iff j hn ψ _ _ _).mpr ?_
  rw [Category.assoc, conjPoint_comp, MonObj.comp_mul, MonObj.comp_mul, GrpObj.comp_inv, Category.assoc, Category.assoc]

/-- Conjugation by `ψ(q)`, as an automorphism of the group of points of `R`. -/
noncomputable def conjAut {X : Over S} (q : X ⟶ Q.X) : MulAut (X ⟶ R.X) where
  toFun := conjPoint j hn ψ q
  invFun := conjPoint j hn ψ q⁻¹
  left_inv x := by rw [← mul_conjPoint, inv_mul_cancel, one_conjPoint]
  right_inv x := by rw [← mul_conjPoint, mul_inv_cancel, one_conjPoint]
  map_mul' := conjPoint_mul j hn ψ q

/-- The action of `Q` on the normal subgroup `R` of `G` by conjugation through `ψ : Q ⟶ G`. -/
noncomputable def conjAction : PresheafGroupAction (yonedaGrpObj R.X) (yonedaGrpObj Q.X) where
  toMulAut U :=
    { toFun q := conjAut j hn ψ (X := U.unop) q
      map_one' := MulEquiv.ext fun x ↦ one_conjPoint j hn ψ x
      map_mul' q q' := MulEquiv.ext fun x ↦ mul_conjPoint j hn ψ q q' x }
  map_toMulAut f q x := comp_conjPoint j hn ψ f.unop q x

/-- A point `x` of `R` is invariant under conjugation by `Q` iff it commutes with the points of `ψ(Q)`. -/
lemma isInvariant_conjAction_iff {X : Over S} (x : X ⟶ R.X) : (conjAction j hn ψ).IsInvariant x ↔
    ∀ ⦃Z : Over S⦄ (f : Z ⟶ X) (q : Z ⟶ Q.X), Commute (f ≫ x ≫ j.hom.hom) (q ≫ ψ.hom.hom) := by
  refine forall₃_congr fun Z f q ↦ ?_
  change conjPoint j hn ψ q (f ≫ x) = f ≫ x ↔ _
  rw [eq_comm, eq_conjPoint_iff, Category.assoc, eq_mul_inv_iff_mul_eq]
  exact Iff.rfl

end Conjugation

section Torus

variable {k : Type u} [Field k]

/-- The split torus `D(ℤ ^ r)` over a field is connected: it is the spectrum of the domain `k[ℤ ^ r]`. -/
lemma connectedSpace_torusChar (r : ℕ) : ConnectedSpace (diagonalizableGroup (Spec (.of k)) (TorusChar.{u} r)).left := by
  let M := TorusChar.{u} r
  have : IsDomain (MonoidAlgebra k M) := NoZeroDivisors.to_isDomain _
  have : IrreducibleSpace (Spec (.of (MonoidAlgebra k M))) := inferInstanceAs (IrreducibleSpace (PrimeSpectrum (MonoidAlgebra k M)))
  have hcon : ConnectedSpace (specMonoidAlgebra k M).left := inferInstanceAs (ConnectedSpace (Spec (.of (MonoidAlgebra k M))))
  let e := diagonalizableGroupSpecIso (M := M) k
  have he : e.hom.hom.hom ≫ e.inv.hom.hom = 𝟙 _ := congr(($(e.hom_inv_id)).hom.hom)
  have hsurj : Function.Surjective e.inv.hom.hom.left := fun x ↦ ⟨e.hom.hom.hom.left x, by
    change (e.hom.hom.hom.left ≫ e.inv.hom.hom.left) x = x
    rw [← Over.comp_left, he, Over.id_left]
    rfl⟩
  exact @Function.Surjective.connectedSpace _ _ _ hcon _ _ hsurj e.inv.hom.hom.left.continuous

end Torus

section Centralizer

variable {k : Type u} [Field k] [IsAlgClosed k] {G : Grp (Over (Spec (.of k)))} [IsAffineHom G.X.hom] [Smooth G.X.hom]
  [ConnectedSpace G.X.left]

/-- XIX 1.3.1: let `G` be a smooth connected affine group over an algebraically closed field, `K` a subtorus, `c : D ⟶ G` the centralizer
of `K` (a closed subgroup whose points are the points of `G` that centralize `K`), and `j : R ⟶ G` the unipotent radical of `G`. There is a
closed subgroup `l : I ⟶ D` such that
* the points of `I` are the points of `G` that lie in `R` and in `D`: `I` is the intersection `rad^u(G) ∩ Centr(K)`;
* `l` is a smooth connected unipotent normal subgroup of `D`, and every such subgroup of `D` lies in it: `I` is `rad^u(Centr(K))`.

This is SGA's equality `rad^u(Centr(K)) = rad^u(G) ∩ Centr(K)`, with the intersection itself (no reduced or connected part is taken).
(SGA writes `Q` for the torus.) -/
theorem exists_unipotentRadical_centralizer {K : SubgroupSections G (Over.mk (𝟙 (Spec (.of k))))} (hK : IsTorusSubgroup K)
    {D : Grp (Over (Spec (.of k)))} (c : D ⟶ G) [IsClosedImmersion c.hom.hom.left]
    (hc : rangeSections c (Over.mk (𝟙 (Spec (.of k)))) = centralizerSections K) {R : Grp (Over (Spec (.of k)))} {j : R ⟶ G}
    (hj : IsConnectedUnipotentNormal j) (hmax : ∀ (U : Grp (Over (Spec (.of k)))) (i : U ⟶ G), IsConnectedUnipotentNormal i → ∃ v : U ⟶ R, v ≫ j = i) :
    ∃ (I : Grp (Over (Spec (.of k)))) (l : I ⟶ D),
      (∀ ⦃W : Over (Spec (.of k))⦄ (g : W ⟶ G.X), (∃ v : W ⟶ I.X, v ≫ l.hom.hom ≫ c.hom.hom = g) ↔
        (∃ x : W ⟶ R.X, x ≫ j.hom.hom = g) ∧ ∃ d : W ⟶ D.X, d ≫ c.hom.hom = g) ∧
      IsConnectedUnipotentNormal l ∧ ∀ (U : Grp (Over (Spec (.of k)))) (i : U ⟶ D), IsConnectedUnipotentNormal i → ∃ v : U ⟶ I, v ≫ l = i := by
  let T : Over (Spec (.of k)) := Over.mk (𝟙 (Spec (.of k)))
  let toT (Z : Over (Spec (.of k))) : Z ⟶ T := Over.homMk Z.hom (Category.comp_id _)
  -- the torus `K`, as a homomorphism `ψ : Q ⟶ G` from a torus
  obtain ⟨r, φ, hφ, hKφ⟩ := exists_torusSections_mono hK
  let D₀ : Grp (Over (Spec (.of k))) := Grp.mk (diagonalizableGroup (Spec (.of k)) (TorusChar.{u} r))
  let Q : Grp (Over (Spec (.of k))) := (GroupScheme.baseChange (𝟙 (Spec (.of k)))).obj D₀
  let ψ₀ : Q ⟶ (GroupScheme.baseChange (𝟙 (Spec (.of k)))).obj G := homOfSectionsOver φ
  let ψ : Q ⟶ G := ψ₀ ≫ (GroupScheme.baseChangeId G).hom
  have hψm : Mono ψ₀.hom.hom := mono_homOfSectionsOver hφ
  have hQm : IsMultiplicativeType Q := (isMultiplicativeType_diagonalizableGroup _ _).baseChange _
  have hQs : Smooth Q.X.hom := by
    have := smooth_torusChar (Spec (.of k)) r
    exact inferInstanceAs (Smooth (pullback.snd D₀.X.hom (𝟙 (Spec (.of k)))))
  have hQc : ConnectedSpace Q.X.left := by
    have : ConnectedSpace D₀.X.left := connectedSpace_torusChar r
    have : ConnectedSpace (Spec (.of k)) := inferInstanceAs (ConnectedSpace (PrimeSpectrum k))
    exact connectedSpace_pullback_of_isAlgClosed_of_connectedSpace D₀.X.hom (𝟙 (Spec (.of k)))
  have hKψ : K = rangeSections ψ T := by
    rw [hKφ, ← image_homOfSectionsOver, image_eq_rangeSections]
  have hQt : IsTorus Q := (isTorusSubgroup_image_iff (T := T) ψ₀ hQm).mp (by rwa [image_homOfSectionsOver, ← hKφ])
  -- a point of `G` is in `D` iff it commutes with the points of `ψ(Q)`
  have hD ⦃W : Over (Spec (.of k))⦄ (g : W ⟶ G.X) : (∃ d : W ⟶ D.X, d ≫ c.hom.hom = g) ↔
      ∀ ⦃Z : Over (Spec (.of k))⦄ (f : Z ⟶ W) (q : Z ⟶ Q.X), Commute (f ≫ g) (q ≫ ψ.hom.hom) := by
    rw [← mem_rangeSections c (toT W) g, hc, mem_centralizerSections, hKψ]
    constructor
    · intro h Z f q
      exact h f (q ≫ ψ.hom.hom) ⟨q, rfl⟩
    · rintro h Z f _ ⟨q, rfl⟩
      exact h f q
  -- `Q` acts on `R` by conjugation; the invariants are `R ∩ D`
  have hjc := hj.isClosedImmersion
  have hRs := hj.smooth
  have hRc := hj.connectedSpace
  have hRa : IsAffineHom R.X.hom := by
    rw [← Over.w j.hom.hom]
    infer_instance
  have hRsep : IsSeparated R.X.hom := isSeparated_hom_of_field R.X
  have hjm : Mono j.hom.hom := Over.mono_of_mono_left _
  have hcm : Mono c.hom.hom := Over.mono_of_mono_left _
  let a := conjAction j hj.isNormal ψ
  have hInv ⦃W : Over (Spec (.of k))⦄ (x : W ⟶ R.X) : a.IsInvariant x ↔ ∃ d : W ⟶ D.X, d ≫ c.hom.hom = x ≫ j.hom.hom :=
    (isInvariant_conjAction_iff j hj.isNormal ψ x).trans (hD _).symm
  obtain ⟨I, t, htc, hIs, ht⟩ := exists_invariants a hQm
  have hIc : ConnectedSpace I.X.left := connectedSpace_invariants a hQt t ht
  have htm : Mono t.hom.hom := Over.mono_of_mono_left _
  have hmemt ⦃W : Over (Spec (.of k))⦄ (x : W ⟶ R.X) : a.IsInvariant x ↔ ∃ v : W ⟶ I.X, v ≫ t.hom.hom = x := by
    rw [← mem_invariants_iff, ← ht]
    exact mem_rangeFunctor_iff _ _
  -- the map `I ⟶ D`
  obtain ⟨l₀, hl₀⟩ := (hInv t.hom.hom).mp ((hmemt _).mpr ⟨𝟙 _, Category.id_comp _⟩)
  have : IsMonHom l₀ := isMonHom_of_comp_mono c (t ≫ j) l₀ hl₀
  let l : I ⟶ D := Grp.homMk l₀
  have hl : l.hom.hom ≫ c.hom.hom = t.hom.hom ≫ j.hom.hom := hl₀
  -- `I` is the intersection
  have hint ⦃W : Over (Spec (.of k))⦄ (g : W ⟶ G.X) : (∃ v : W ⟶ I.X, v ≫ l.hom.hom ≫ c.hom.hom = g) ↔
      (∃ x : W ⟶ R.X, x ≫ j.hom.hom = g) ∧ ∃ d : W ⟶ D.X, d ≫ c.hom.hom = g := by
    constructor
    · rintro ⟨v, rfl⟩
      refine ⟨⟨v ≫ t.hom.hom, ?_⟩, ⟨v ≫ l.hom.hom, Category.assoc _ _ _⟩⟩
      rw [Category.assoc, hl]
    · rintro ⟨⟨x, rfl⟩, ⟨d, hd⟩⟩
      obtain ⟨v, rfl⟩ := (hmemt x).mp ((hInv x).mpr ⟨d, hd⟩)
      exact ⟨v, by rw [hl, Category.assoc]⟩
  have hlc : IsClosedImmersion l.hom.hom.left := by
    have : IsClosedImmersion (l.hom.hom.left ≫ c.hom.hom.left) := by
      have h1 : l.hom.hom.left ≫ c.hom.hom.left = t.hom.hom.left ≫ j.hom.hom.left := congrArg CommaMorphism.left hl
      rw [h1]
      infer_instance
    exact IsClosedImmersion.of_comp_isClosedImmersion l.hom.hom.left c.hom.hom.left
  have hlm : Mono l.hom.hom := Over.mono_of_mono_left _
  -- `I` is normal in `D`
  have hconj ⦃W : Over (Spec (.of k))⦄ (g : W ⟶ D.X) (y : W ⟶ I.X) : ∃ v : W ⟶ I.X, v ≫ l.hom.hom = g * (y ≫ l.hom.hom) * g⁻¹ := by
    have h1 : (g * (y ≫ l.hom.hom) * g⁻¹) ≫ c.hom.hom = (g ≫ c.hom.hom) * ((y ≫ t.hom.hom) ≫ j.hom.hom) * (g ≫ c.hom.hom)⁻¹ := by
      rw [MonObj.mul_comp, MonObj.mul_comp, GrpObj.inv_comp, Category.assoc, hl, Category.assoc]
    obtain ⟨x, hx⟩ := (mem_rangeFunctor_iff _ _).mp ((hj.isNormal (op W)).conj_mem _ ⟨y ≫ t.hom.hom, rfl⟩ (g ≫ c.hom.hom))
    obtain ⟨v, hv⟩ := (hint _).mpr ⟨⟨x, hx.trans h1.symm⟩, ⟨_, rfl⟩⟩
    exact ⟨v, (cancel_mono c.hom.hom).mp ((Category.assoc _ _ _).trans hv)⟩
  have hnorm : (rangeFunctor l.hom.hom).IsNormal := fun U ↦ ⟨fun n hn g ↦ by
    obtain ⟨y, rfl⟩ := hn
    exact hconj g y⟩
  refine ⟨I, l, hint, ⟨hlc, hIs, hIc, hj.isUnipotent.subgroup t, hnorm⟩, fun U i hi ↦ ?_⟩
  -- `rad^u(D)` lies in `I`
  obtain ⟨w, hw⟩ := exists_fac_of_centralizer hK c hc i hi hj hmax
  obtain ⟨v₀, hv₀⟩ := (hint (i.hom.hom ≫ c.hom.hom)).mpr ⟨⟨w.hom.hom, congr(($hw).hom.hom)⟩, ⟨i.hom.hom, rfl⟩⟩
  have hv₀' : v₀ ≫ l.hom.hom = i.hom.hom := (cancel_mono c.hom.hom).mp ((Category.assoc _ _ _).trans hv₀)
  have : IsMonHom v₀ := isMonHom_of_comp_mono l i v₀ hv₀'
  exact ⟨Grp.homMk v₀, Grp.hom_ext _ _ hv₀'⟩

end Centralizer

end SGA.SGA3.ExposeXIX
