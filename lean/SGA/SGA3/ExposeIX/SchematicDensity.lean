/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import Mathlib.AlgebraicGeometry.Morphisms.Separated
import SGA.Foundations.CommAlg.SeparatingFamilyTorsion
import SGA.Foundations.SchematicDensityBaseChange
import SGA.SGA3.ExposeIX.TorsionPoints

/-!
# SGA 3, Exposé IX, 4.1–4.7: schematic density

A family of morphisms `f i : Z i ⟶ X` is schematically dense if a function on an open subset of `X` is zero as soon as its restrictions to
all `Z i` are zero (`IsSchematicallyDense`). SGA has families of subschemes; here the `f i` may be any morphisms.

* 4.1: `isIso_of_dense` and `hom_ext_of_dense`: the definition of SGA with closed subschemes, and the form with separated schemes.
  Conversely (`hom_ext_of_isIso`, `isSchematicallyDense_of_isIso`), SGA's definition gives the form with separated schemes (the
  equalizer is a closed subscheme), and that form gives ours with `Y = 𝔸¹_ℤ`, so the three are equivalent.
* 4.2: `dense_of_nilpotent`. 4.3: `dense_of_fibres`. 4.4: `dense_baseChange_of_fibres`. 4.5.0: `dense_of_faithfullyFlat`.
  4.5: `dense_field_iff`. 4.6: `dense_opens_of_fibres`, for `X` locally noetherian.
* 4.7: `dense_torsion`: in a group of multiplicative type and of finite type, the kernels of `x ↦ xⁿ` are schematically dense, over any base.

Missing: 4.6 for `X` locally of finite presentation over `S`.
-/

universe w u

open CategoryTheory Limits Opposite AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
open MonObj SGA.SGA3.ExposeVIII GroupScheme AlgebraicGeometry.SchematicDensity

namespace SGA.SGA3.ExposeIX

section Definition

variable {X : Scheme.{u}} {I : Type w} {Z : I → Scheme.{u}} {f : ∀ i, Z i ⟶ X}

/-- The restriction of a schematically dense family to an open subset is schematically dense. -/
theorem dense_restrict (hf : IsSchematicallyDense f) (U : X.Opens) : IsSchematicallyDense fun i ↦ f i ∣_ U := by
  intro V s hs
  refine hf (U.ι ''ᵁ V) s fun i ↦ ?_
  have h1 := hs i
  rw [morphismRestrict_app] at h1
  have h2 : Function.Injective ((Z i).presheaf.map (eqToHom (image_morphismRestrict_preimage (f i) U V)).op) :=
    (ConcreteCategory.bijective_of_isIso ((Z i).presheaf.map (eqToHom (image_morphismRestrict_preimage (f i) U V)).op)).1
  refine h2 ?_
  rw [map_zero]
  exact h1

/-- IX.4.1: let the family `f i : Z i ⟶ X` be schematically dense, `U` an open subset of `X` and `j : U' ⟶ U` a closed immersion. If all
`f i⁻¹ U ⟶ U` factor through `j`, then `j` is an isomorphism. SGA takes this as the definition; the converse is
`isSchematicallyDense_of_isIso`. -/
theorem isIso_of_dense (hf : IsSchematicallyDense f) {U : X.Opens} {U' : Scheme.{u}} (j : U' ⟶ U) [IsClosedImmersion j]
    (h : ∀ i, ∃ l : (f i ⁻¹ᵁ U).toScheme ⟶ U', l ≫ j = f i ∣_ U) : IsIso j := by
  have h1 (V : U.toScheme.Opens) : Function.Injective (j.app V) := by
    refine (injective_iff_map_eq_zero _).mpr fun s hs ↦ dense_restrict hf U V s fun i ↦ ?_
    obtain ⟨l, hl⟩ := h i
    have h2 : (l ≫ j).app V s = 0 := by
      rw [Scheme.Hom.comp_app]
      change l.app (j ⁻¹ᵁ V) (j.app V s) = 0
      rw [hs, map_zero]
    have h3 : ∀ {k : (f i ⁻¹ᵁ U).toScheme ⟶ U} (_ : l ≫ j = k), k.app V s = 0 := by
      rintro _ rfl
      exact h2
    exact h3 hl
  refine (IsZariskiLocalAtTarget.iff_of_iSup_eq_top (P := MorphismProperty.isomorphisms Scheme.{u}) (f := j)
    (fun V : U.toScheme.affineOpens ↦ (V : U.toScheme.Opens)) (iSup_affineOpens_eq_top _)).mpr fun V ↦ ?_
  change IsIso (j ∣_ (V : U.toScheme.Opens))
  have hV : IsAffine (V : U.toScheme.Opens).toScheme := V.2
  have hj : IsClosedImmersion (j ∣_ (V : U.toScheme.Opens)) := inferInstance
  refine IsClosedImmersion.isIso_of_injective_of_isAffine ?_
  intro a b hab
  have h4 : j.app ((V : U.toScheme.Opens).ι ''ᵁ ⊤) a = j.app ((V : U.toScheme.Opens).ι ''ᵁ ⊤) b := by
    have h5 : (j ∣_ (V : U.toScheme.Opens)).app ⊤ a = (j ∣_ (V : U.toScheme.Opens)).app ⊤ b := hab
    rw [morphismRestrict_app] at h5
    exact (ConcreteCategory.bijective_of_isIso
      (U'.presheaf.map (eqToHom (image_morphismRestrict_preimage j (V : U.toScheme.Opens) ⊤)).op)).1 h5
  exact h1 _ h4

/-- IX.4.1: let the family `f i : Z i ⟶ X` be schematically dense, where `X` is an `S`-scheme. Two `S`-morphisms from an open subset `U` of
`X` to a separated `S`-scheme `Y` which agree on all `f i⁻¹ U` are equal. -/
theorem hom_ext_of_dense (hf : IsSchematicallyDense f) {S Y : Scheme.{u}} (y : Y ⟶ S) [IsSeparated y] {U : X.Opens}
    (u v : U.toScheme ⟶ Y) (huv : u ≫ y = v ≫ y) (h : ∀ i, (f i ∣_ U) ≫ u = (f i ∣_ U) ≫ v) : u = v := by
  let D := pullback.lift u v huv
  have h1 : IsClosedImmersion (pullback.fst D (pullback.diagonal y)) := inferInstance
  have h2 : IsIso (pullback.fst D (pullback.diagonal y)) := by
    refine isIso_of_dense hf _ fun i ↦ ⟨pullback.lift (f i ∣_ U) ((f i ∣_ U) ≫ u) ?_, pullback.lift_fst _ _ _⟩
    refine pullback.hom_ext ?_ ?_
    · rw [Category.assoc, Category.assoc, pullback.lift_fst, pullback.diagonal_fst, Category.comp_id]
    · rw [Category.assoc, Category.assoc, pullback.lift_snd, pullback.diagonal_snd, Category.comp_id, h]
  have h3 := pullback.condition (f := D) (g := pullback.diagonal y)
  have h4 : pullback.fst D (pullback.diagonal y) ≫ u = pullback.fst D (pullback.diagonal y) ≫ v := by
    have e1 := congrArg (· ≫ pullback.fst y y) h3
    have e2 := congrArg (· ≫ pullback.snd y y) h3
    simp only [D, Category.assoc, pullback.lift_fst, pullback.lift_snd, pullback.diagonal_fst, pullback.diagonal_snd,
      Category.comp_id] at e1 e2
    rw [e1, e2]
  rwa [cancel_epi] at h4

/-- IX.4.1, the form with separated schemes from SGA's definition: if every closed immersion
`j : U' ⟶ U` into an open subset of `X` through which all `f i⁻¹ U ⟶ U` factor is an isomorphism,
then two `S`-morphisms from `U` to a separated `S`-scheme which agree on all `f i⁻¹ U` are equal:
their equalizer, the inverse image of the diagonal, is such a `j`. -/
theorem hom_ext_of_isIso
    (h : ∀ (U : X.Opens) (U' : Scheme.{u}) (j : U' ⟶ U) [IsClosedImmersion j],
      (∀ i, ∃ l : (f i ⁻¹ᵁ U).toScheme ⟶ U', l ≫ j = f i ∣_ U) → IsIso j)
    {S Y : Scheme.{u}} (y : Y ⟶ S) [IsSeparated y] {U : X.Opens} (u v : U.toScheme ⟶ Y)
    (huv : u ≫ y = v ≫ y) (hi : ∀ i, (f i ∣_ U) ≫ u = (f i ∣_ U) ≫ v) : u = v := by
  let w : U.toScheme ⟶ pullback y y := pullback.lift u v huv
  let j := pullback.snd (pullback.diagonal y) w
  have : IsClosedImmersion j := inferInstance
  have hfac (i : I) : ((f i ∣_ U) ≫ u) ≫ pullback.diagonal y = (f i ∣_ U) ≫ w := by
    apply pullback.hom_ext
    · rw [Category.assoc, pullback.diagonal_fst, Category.comp_id, Category.assoc, pullback.lift_fst]
    · rw [Category.assoc, pullback.diagonal_snd, Category.comp_id, Category.assoc, pullback.lift_snd,
        hi i]
  have := h U _ j fun i ↦ ⟨pullback.lift _ _ (hfac i), pullback.lift_snd _ _ _⟩
  have hc := pullback.condition (f := pullback.diagonal y) (g := w)
  have e1 : j ≫ u = pullback.fst (pullback.diagonal y) w :=
    calc j ≫ u = j ≫ w ≫ pullback.fst y y := by rw [pullback.lift_fst]
      _ = pullback.fst (pullback.diagonal y) w ≫ pullback.diagonal y ≫ pullback.fst y y := by
        rw [← Category.assoc, ← hc, Category.assoc]
      _ = _ := by simp
  have e2 : j ≫ v = pullback.fst (pullback.diagonal y) w :=
    calc j ≫ v = j ≫ w ≫ pullback.snd y y := by rw [pullback.lift_snd]
      _ = pullback.fst (pullback.diagonal y) w ≫ pullback.diagonal y ≫ pullback.snd y y := by
        rw [← Category.assoc, ← hc, Category.assoc]
      _ = _ := by simp
  exact (cancel_epi j).1 (e1.trans e2.symm)

/-- A function vanishing on `f`, transported along equalities of open subsets, still vanishes. -/
lemma app_map_eqToHom_eq_zero {X Z : Scheme.{u}} (g : Z ⟶ X) {U V : X.Opens} {W : Z.Opens}
    (h : V = U) (hW : W = g ⁻¹ᵁ V) (s : Γ(X, U)) (hs : g.app U s = 0) :
    (g.app V ≫ Z.presheaf.map (eqToHom hW).op) (X.presheaf.map (eqToHom h).op s) = 0 := by
  subst h hW
  simpa using hs

/-- IX.4.1, converse: SGA's definition implies ours. A function `s` on `U` is a morphism
`U ⟶ 𝔸¹_ℤ`; if it vanishes on the `f i`, it agrees there with `0`, so it is `0`. -/
theorem isSchematicallyDense_of_isIso
    (h : ∀ (U : X.Opens) (U' : Scheme.{u}) (j : U' ⟶ U) [IsClosedImmersion j],
      (∀ i, ∃ l : (f i ⁻¹ᵁ U).toScheme ⟶ U', l ≫ j = f i ∣_ U) → IsIso j) :
    IsSchematicallyDense f := by
  intro U s hs
  let e := AffineSpace.toSpecMvPolyIntEquiv (X := U.toScheme) PUnit.{u + 1}
  let u := e.symm fun _ ↦ U.topIso.inv s
  let v := e.symm fun _ ↦ 0
  have key (i : I) : (f i ∣_ U).appTop (U.topIso.inv s) = 0 := by
    rw [morphismRestrict_appTop, Scheme.Opens.topIso_inv]
    exact app_map_eqToHom_eq_zero (f i) _ _ s (hs i)
  have huv : u = v := by
    refine hom_ext_of_isIso h (terminal.from _) u v (terminal.hom_ext _ _) fun i ↦ ?_
    apply (AffineSpace.toSpecMvPolyIntEquiv PUnit.{u + 1}).injective
    funext k
    rw [AffineSpace.toSpecMvPolyIntEquiv_comp, AffineSpace.toSpecMvPolyIntEquiv_comp]
    simp only [u, v, e, Equiv.apply_symm_apply]
    exact (key i).trans (map_zero _).symm
  have := congrFun (congrArg e huv) PUnit.unit
  simp only [u, v, Equiv.apply_symm_apply] at this
  exact (ConcreteCategory.bijective_of_isIso U.topIso.inv).1 (this.trans (map_zero _).symm)

end Definition

section Families

variable {S X : Scheme.{u}} {p : X ⟶ S} {I : Type w} {Z : I → Scheme.{u}} {f : ∀ i, Z i ⟶ X}

/-- IX.4.2, over an affine base `Spec A`: let `N` be a nilpotent ideal of `A` such that the modules `Nⁿ / Nⁿ⁺¹` are projective over `A / N`
(SGA: locally free). If the `Z i` are flat over `A` and the family is schematically dense over `A / N`, it is schematically dense. `X` need
not be flat. (In general, work locally on the base.) -/
theorem dense_of_nilpotent {A : Type u} [CommRing A] {p : X ⟶ Spec (.of A)} (N : Ideal A) (hN : IsNilpotent N)
    [∀ n, Module.Projective (A ⧸ N) (↥(N ^ n) ⧸ (N • ⊤ : Submodule A ↥(N ^ n)))] [∀ i, Flat (f i ≫ p)]
    (h : IsSchematicallyDense fun i ↦ baseChangeMap p (specAlg A (A ⧸ N)) (f i)) : IsSchematicallyDense f :=
  .of_isNilpotent N hN h

/-- IX.4.3: let `X` be a locally noetherian `S`-scheme and the `Z i` flat over `S`. If the family is schematically dense in all fibres, it
is schematically dense. `X` need not be flat. -/
theorem dense_of_fibres [IsLocallyNoetherian X] [∀ i, Flat (f i ≫ p)]
    (h : ∀ s : S, IsSchematicallyDense fun i ↦ baseChangeMap p (S.fromSpecResidueField s) (f i)) : IsSchematicallyDense f :=
  .of_fibres h

/-- IX.4.4: under the conditions of 4.3, the family is schematically dense after every base change `T ⟶ S`. SGA assumes that `S` is locally
noetherian; this is not needed. -/
theorem dense_baseChange_of_fibres [IsLocallyNoetherian X] [∀ i, Flat (f i ≫ p)]
    (h : ∀ s : S, IsSchematicallyDense fun i ↦ baseChangeMap p (S.fromSpecResidueField s) (f i)) {T : Scheme.{u}} (k : T ⟶ S) :
    IsSchematicallyDense fun i ↦ baseChangeMap p k (f i) :=
  .baseChange_of_fibres h k

/-- IX.4.5.0: a family which is schematically dense after a faithfully flat base change is schematically dense. -/
theorem dense_of_faithfullyFlat {S' : Scheme.{u}} (k : S' ⟶ S) [Flat k] [Surjective k]
    (h : IsSchematicallyDense fun i ↦ baseChangeMap p k (f i)) : IsSchematicallyDense f :=
  .of_baseChange_flat k h

/-- IX.4.5: let `X` be a scheme over a field `k` and `K` an extension of `k`. The family is schematically dense iff it is so over `K`. No
finiteness condition on `X` is needed, as the editors say. -/
theorem dense_field_iff {k K : Type u} [Field k] [Field K] [Algebra k K] {p : X ⟶ Spec (.of k)} :
    (IsSchematicallyDense fun i ↦ baseChangeMap p (specAlg k K) (f i)) ↔ IsSchematicallyDense f := by
  refine ⟨fun h ↦ ?_, .baseChange_field⟩
  have h1 : Flat (specAlg k K) := Flat.SpecMap_iff.mpr (RingHom.flat_algebraMap_iff.mpr inferInstance)
  have h2 : Surjective (specAlg k K) := ⟨fun y ↦ by
    have : Subsingleton (Spec (.of k)) := inferInstanceAs (Subsingleton (PrimeSpectrum k))
    exact ⟨(⊥ : PrimeSpectrum K), Subsingleton.elim _ _⟩⟩
  exact .of_baseChange_flat _ h

/-- IX.4.6, for `X` locally noetherian: let `X` be flat over `S` and `U` an open subset of `X` such that `U_s` is schematically dense in
`X_s` for all `s`. Then `U` is schematically dense in `X`. -/
theorem dense_opens_of_fibres [IsLocallyNoetherian X] [Flat p] (U : X.Opens)
    (h : ∀ s : S, IsSchematicallyDense fun _ : Unit ↦ baseChangeMap p (S.fromSpecResidueField s) U.ι) :
    IsSchematicallyDense fun _ : Unit ↦ U.ι :=
  .of_fibres (p := p) h

end Families

section Torsion

variable {S : Scheme.{u}} {G : Grp (Over S)}

/-- The points of `G` which are killed by `n` come from points of `K`. -/
def ContainsTorsion (n : ℕ) {K : Over S} (c : K ⟶ G.X) : Prop :=
  ∀ ⦃T : Over S⦄ (x : T ⟶ G.X), x ^ n = 1 → ∃ y : T ⟶ K, y ≫ c = x

lemma ContainsTorsion.baseChange {n : ℕ} {K : Over S} {c : K ⟶ G.X} (hc : ContainsTorsion n c) {S' : Scheme.{u}} (k : S' ⟶ S) :
    ContainsTorsion (G := (GroupScheme.baseChange k).obj G) n ((Over.pullback k).map c) := by
  intro T x hx
  obtain ⟨y, hy⟩ := hc (GroupScheme.pointsMulEquiv k G.X T x)
    ((map_pow (GroupScheme.pointsMulEquiv k G.X T) x n).symm.trans
      ((congrArg (GroupScheme.pointsMulEquiv k G.X T) hx).trans (map_one (GroupScheme.pointsMulEquiv k G.X T))))
  refine ⟨((Over.mapPullbackAdj k).homEquiv T K) y, ?_⟩
  refine (((Over.mapPullbackAdj k).homEquiv_naturality_right y c).symm.trans
    (congrArg ((Over.mapPullbackAdj k).homEquiv T G.X) hy)).trans ?_
  exact MulEquiv.symm_apply_apply (GroupScheme.pointsMulEquiv k G.X T) x

/-- IX.4.7 for a diagonalizable group over an affine base. -/
private lemma dense_torsion_of_iso {R : Type u} [CommRing R] {G : Grp (Over (Spec (.of R)))} {M : Type u} [CommGroup M] [Group.FG M]
    (E : G ≅ Grp.mk (specMonoidAlgebra R M)) {K : ℕ+ → Over (Spec (.of R))} (c : ∀ n, K n ⟶ G.X) (hc : ∀ n : ℕ+, ContainsTorsion n (c n)) :
    IsSchematicallyDense fun n ↦ (c n).left := by
  let j : specMonoidAlgebra R M ⟶ G.X := E.inv.hom.hom
  have hj : IsMonHom j := E.inv.hom.isMonHom_hom
  have hji : E.hom.hom.hom ≫ j = 𝟙 _ := congr(($(E.hom_inv_id)).hom.hom)
  have hij : j ≫ E.hom.hom.hom = 𝟙 _ := congr(($(E.inv_hom_id)).hom.hom)
  have hiso : IsIso j := ⟨E.hom.hom.hom, hij, hji⟩
  let Q (n : ℕ+) : Type u := M ⧸ (powMonoidHom (n : ℕ) : M →* M).range
  let W (n : ℕ+) : Over (Spec (.of R)) := specMonoidAlgebra R (Q n)
  let z (n : ℕ+) : W n ⟶ specMonoidAlgebra R M :=
    Over.homMk (V := specMonoidAlgebra R M) (Spec.map (CommRingCat.ofHom (MonoidAlgebra.torsionMap R M n).toRingHom)) (by
      change Spec.map _ ≫ Spec.map _ = Spec.map _
      rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
      congr 2
      exact RingHom.ext fun r ↦ (MonoidAlgebra.torsionMap R M n).commutes r)
  have hz (n : ℕ+) : z n ^ (n : ℕ) = 1 := by
    refine (specMonoidAlgebraPoints (R := R) (M := M) (W n)).injective ?_
    rw [map_pow, map_one]
    refine MonoidHom.ext fun m ↦ Units.ext ?_
    have h1 : Scheme.Hom.toRingHom (A := .of (MonoidAlgebra R M)) (z n).left (MonoidAlgebra.single m 1) =
        (Scheme.ΓSpecIso (.of (MonoidAlgebra R (Q n)))).inv (MonoidAlgebra.torsionMap R M n (MonoidAlgebra.single m 1)) :=
      congr(($(Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom (MonoidAlgebra.torsionMap R M n).toRingHom))).hom
        (MonoidAlgebra.single m 1)).symm
    have h2 : QuotientGroup.mk' (powMonoidHom (n : ℕ) : M →* M).range (m ^ (n : ℕ)) = 1 := (QuotientGroup.eq_one_iff _).mpr ⟨m, rfl⟩
    have h3 : (MonoidAlgebra.torsionMap R M n (MonoidAlgebra.single m 1)) ^ (n : ℕ) = 1 := by
      rw [MonoidAlgebra.torsionMap_single, MonoidAlgebra.single_pow, one_pow, ← map_pow, h2]
      rfl
    have h4 : ((Scheme.ΓSpecIso (.of (MonoidAlgebra R (Q n)))).inv.hom
        (MonoidAlgebra.torsionMap R M n (MonoidAlgebra.single m 1))) ^ (n : ℕ) = 1 := by
      rw [← map_pow, h3, map_one]
    exact (congrArg (· ^ (n : ℕ)) h1).trans h4
  have hy (n : ℕ+) : ∃ y : W n ⟶ K n, y ≫ c n = z n ≫ j := hc n _ (by rw [← MonObj.pow_comp, hz, MonObj.one_comp])
  choose y hy using hy
  let jl : Spec (.of (MonoidAlgebra R M)) ⟶ G.X.left := j.left
  have hjl : IsIso jl := inferInstanceAs (IsIso ((Over.forget _).map j))
  refine dense_of_separating fun x ↦ ⟨.of (MonoidAlgebra R M), jl, inferInstance, ℕ+, fun n ↦ .of (MonoidAlgebra R (Q n)),
    fun n ↦ CommRingCat.ofHom (MonoidAlgebra.torsionMap R M n).toRingHom, id, fun n ↦ (y n).left, ?_, fun n ↦ ?_,
    MonoidAlgebra.isSeparatingFamily_torsionMap R M⟩
  · rw [Set.range_eq_univ.mpr (Scheme.Hom.surjective _)]
    trivial
  · exact (congr(($(hy n)).left)).symm

/-- IX.4.7: let `G` be a group of multiplicative type and of finite type over `S`. The kernels of the maps `x ↦ xⁿ`, `n > 0`, form a
schematically dense family in `G`. More generally, this is true for a family of morphisms `c n : K n ⟶ G` such that all points which are
killed by `n` come from `K n`. -/
theorem dense_torsion (hG : IsMultiplicativeType G) [LocallyOfFiniteType G.X.hom] {K : ℕ+ → Over S} (c : ∀ n, K n ⟶ G.X)
    (hc : ∀ n : ℕ+, ContainsTorsion n (c n)) : IsSchematicallyDense fun n ↦ (c n).left := by
  refine .of_local_covering fun x ↦ ?_
  obtain ⟨U, S', g, hs, h1, h2, h3, M, hM, hsplit⟩ := hG (G.X.hom x)
  obtain ⟨s', hs'⟩ := g.surjective ⟨G.X.hom x, hs⟩
  obtain ⟨_, ⟨V, hV, rfl⟩, hsV, -⟩ := S'.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ s') isOpen_univ
  let R : Type u := Γ(S', V)
  let m : Spec (.of R) ⟶ S' := IsAffineOpen.fromSpec hV
  have hm : IsOpenImmersion m := hV.isOpenImmersion_fromSpec
  let k : Spec (.of R) ⟶ S := m ≫ g ≫ U.ι
  have hk : Flat k := inferInstance
  obtain ⟨r, hr⟩ : s' ∈ Set.range m := by
    rw [hV.range_fromSpec]
    exact hsV
  have hkr : k r = G.X.hom x := by
    change U.ι (g (m r)) = _
    rw [hr, hs']
    rfl
  have hne : Nonempty (Spec (.of R)) := ⟨r⟩
  have hsplit' : IsSplitBy ((GroupScheme.baseChange k).obj G) M := IsSplitBy.of_comp (f := g ≫ U.ι) hsplit m rfl
  obtain ⟨e⟩ := hsplit'
  have hft : LocallyOfFiniteType ((GroupScheme.baseChange k).obj G).X.hom :=
    inferInstanceAs (LocallyOfFiniteType (pullback.snd G.X.hom k))
  have hiso : MorphismProperty.RespectsIso (@LocallyOfFiniteType.{u} : MorphismProperty Scheme.{u}) :=
    MorphismProperty.IsStableUnderBaseChange.respectsIso
  have hq : Flat (pullback.fst G.X.hom k) := inferInstance
  have hfg : Group.FG M := (locallyOfFiniteType_diagonalizableGroup_iff (Spec (.of R)) M).mp
    ((IsSplitBy.hom_iff (@LocallyOfFiniteType.{u} : MorphismProperty Scheme.{u}) ⟨e⟩).mp hft)
  refine ⟨((GroupScheme.baseChange k).obj G).X.left, pullback.fst G.X.hom k, hq,
    fun n ↦ ((Over.pullback k).obj (K n)).left, fun n ↦ ((Over.pullback k).map (c n)).left, fun n ↦ pullback.fst (K n).hom k, ?_,
    fun n ↦ (pullback.lift_fst _ _ _).symm, dense_torsion_of_iso (e ≪≫ diagonalizableGroupSpecIso R) _ fun n ↦ (hc n).baseChange k⟩
  obtain ⟨x', hx', -⟩ := Scheme.Pullback.exists_preimage_pullback (f := G.X.hom) (g := k) x r hkr.symm
  exact ⟨x', hx'⟩

end Torsion

end SGA.SGA3.ExposeIX
