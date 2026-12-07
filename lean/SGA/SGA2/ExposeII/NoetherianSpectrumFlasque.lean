/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA2.ExposeII.KoszulProZero
import SGA.SGA2.ExposeII.KoszulCohomologyZero
import SGA.SGA2.ExposeII.InjectiveFlasque

/-!
# SGA 2, Exposé II, 10: rings with a noetherian spectrum

`A` is a ring and `Spec(A)` is a noetherian space. II.10 says that the following conditions are equivalent:

* for all finite families `f` in `A`, all `i > 0` and all injective modules `M`, `Hⁱ((f), M) = 0`;
* the same for `i = 1` only;
* for every injective module `M`, the sheaf `M~` is flasque.

The proof does not use II.5. The link between the conditions is the following one (`KoszulTorsionLift`), for a list
`f` and one more element `g`. If `x ∈ M` is killed by powers of the `f_j`, the section `x / gⁿ` of `M~` on `D(g)` comes from
an element `z` of `M` which is killed by powers of the `f_j`.

* `koszulHomology_isEssentiallyZero_iff_flasque`: II.10, with condition (c) of II.9;
* `stableKoszulCohomology_isZero_iff_flasque`: II.10, with condition (b) of II.9.
-/

noncomputable section

universe u

open CategoryTheory Limits Opposite AlgebraicGeometry TopologicalSpace

namespace SGA.SGA2.ExposeII

set_option backward.isDefEq.respectTransparency false

section Algebra

variable {R : Type u} [CommRing R]

/-- The elements `a` with `gᵐ a ∈ (fᵐ)` satisfy `gᵐ⁻ⁿ a ∈ (fⁿ)`, if `m` is large compared with `n`. -/
def KoszulColonBound (g : R) (fs : List R) : Prop :=
  ∀ n : ℕ, ∃ m, n ≤ m ∧ ∀ a : R, g ^ m * a ∈ koszulIdeal (fs.map fun f ↦ f ^ m) →
    g ^ (m - n) * a ∈ koszulIdeal (fs.map fun f ↦ f ^ n)

/-- A map of systems of modules gives a map of the systems of the elements killed by powers of `g`. -/
def variableAnnihilatorSystemMap {F G : ℕᵒᵖ ⥤ ModuleCat.{u} R} (α : F ⟶ G) (g : R) :
    variableAnnihilatorSystem F g ⟶ variableAnnihilatorSystem G g where
  app n := ModuleCat.ofHom (torsionByMap (g ^ n.unop) (α.app n).hom)
  naturality {m n} h := by
    ext y
    refine Subtype.ext ?_
    obtain ⟨x, hx⟩ : Submodule.torsionBy R (F.obj m) (g ^ m.unop) := y
    change (α.app n).hom (g ^ (m.unop - n.unop) • F.map h x) =
      g ^ (m.unop - n.unop) • G.map h ((α.app m).hom x)
    rw [map_smul]
    exact congrArg (g ^ (m.unop - n.unop) • ·) (ConcreteCategory.congr_hom (α.naturality h) x)

/-- Isomorphic systems of modules: the elements killed by powers of `g` form essentially zero systems together. -/
theorem variableAnnihilatorSystem_isEssentiallyZero_of_iso {F G : ℕᵒᵖ ⥤ ModuleCat.{u} R} (e : F ≅ G) {g : R}
    (H : IsEssentiallyZero (variableAnnihilatorSystem G g)) :
    IsEssentiallyZero (variableAnnihilatorSystem F g) := by
  have (n : ℕᵒᵖ) : Mono ((variableAnnihilatorSystemMap e.hom g).app n) := by
    refine (ModuleCat.mono_iff_injective _).2 fun x y hxy ↦ Subtype.ext ?_
    exact ((ModuleCat.mono_iff_injective (e.hom.app n)).1 inferInstance) (congrArg Subtype.val hxy)
  exact IsEssentiallyZero.of_mono (variableAnnihilatorSystemMap e.hom g) H

/-- The case of the quotients of `R` by a decreasing sequence of ideals. -/
theorem variableAnnihilatorSystem_ringModIdeals_isEssentiallyZero_iff (g : R) (I : ℕᵒᵖ ⥤ Ideal R) :
    IsEssentiallyZero (variableAnnihilatorSystem (localCohomology.ringModIdeals I) g) ↔
      ∀ n : ℕ, ∃ m, n ≤ m ∧ ∀ a : R, g ^ m * a ∈ I.obj (op m) → g ^ (m - n) * a ∈ I.obj (op n) := by
  constructor
  · intro H n
    obtain ⟨k, h, hk⟩ := H (op n)
    refine ⟨k.unop, leOfHom h.unop, fun a ha ↦ ?_⟩
    let y : (variableAnnihilatorSystem (localCohomology.ringModIdeals I) g).obj k :=
      ⟨Submodule.Quotient.mk (p := I.obj k) a, (Submodule.Quotient.mk_eq_zero (I.obj k)).2 ha⟩
    have hy := congrArg Subtype.val (ConcreteCategory.congr_hom hk y)
    exact (Submodule.Quotient.mk_eq_zero (I.obj (op n))).1 hy
  · intro H n
    obtain ⟨m, hnm, hm⟩ := H n.unop
    refine ⟨op m, (homOfLE hnm).op, ?_⟩
    ext y
    refine Subtype.ext ?_
    obtain ⟨x, hx⟩ : Submodule.torsionBy R (R ⧸ I.obj (op m)) (g ^ m) := y
    obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    exact (Submodule.Quotient.mk_eq_zero (I.obj n)).2
      (hm a ((Submodule.Quotient.mk_eq_zero (I.obj (op m))).1 hx))

/-- The last term in the exact sequence for `H₁(f, g)`: it is essentially zero if and only if `KoszulColonBound` holds. -/
theorem variableAnnihilatorSystem_zero_isEssentiallyZero_iff (g : R) (fs : List R) :
    IsEssentiallyZero (variableAnnihilatorSystem (koszulHomologySystem (ModuleCat.of R R) fs 0) g) ↔
      KoszulColonBound g fs :=
  Iff.trans ⟨variableAnnihilatorSystem_isEssentiallyZero_of_iso (koszulHomologyZeroSystemIsoQuotients fs).symm,
    variableAnnihilatorSystem_isEssentiallyZero_of_iso (koszulHomologyZeroSystemIsoQuotients fs)⟩
    (variableAnnihilatorSystem_ringModIdeals_isEssentiallyZero_iff g (koszulIdealPowersDiagram fs))

/-- `(fᵐ) ⊆ (fⁿ)` for `n ≤ m`. -/
theorem koszulIdeal_map_pow_le (fs : List R) {n m : ℕ} (h : n ≤ m) :
    koszulIdeal (fs.map fun f ↦ f ^ m) ≤ koszulIdeal (fs.map fun f ↦ f ^ n) :=
  koszulIdeal_pow_antitone fs h

/-- For `x ∈ E` killed by `(fⁿ)`, the fraction `x / gⁿ` is equal to an element `z` of `E` killed by a power of the `f_j`. -/
def KoszulTorsionLift (g : R) (fs : List R) (E : ModuleCat.{u} R) : Prop :=
  ∀ (n : ℕ) (x : E), (∀ r ∈ koszulIdeal (fs.map fun f ↦ f ^ n), r • x = 0) →
    ∃ (z : E) (N k : ℕ), (∀ r ∈ koszulIdeal (fs.map fun f ↦ f ^ N), r • z = 0) ∧
      g ^ k • (g ^ n • z - x) = 0

/-- The bound on ideals gives the lifting property for every injective module. -/
theorem KoszulColonBound.torsionLift {g : R} {fs : List R} (H : KoszulColonBound g fs)
    (E : ModuleCat.{u} R) [Injective E] : KoszulTorsionLift g fs E := by
  intro n x hx
  obtain ⟨m, hnm, hm⟩ := H n
  let I := koszulIdeal (fs.map fun f ↦ f ^ m)
  let p : ModuleCat.of R R →ₗ[R] ModuleCat.of R (R ⧸ I) := g ^ m • I.mkQ
  let q : ModuleCat.of R R →ₗ[R] E := g ^ (m - n) • LinearMap.toSpanSingleton R E x
  have hpq : LinearMap.ker p ≤ LinearMap.ker q := by
    intro a ha
    have h₁ : I.mkQ (g ^ m * a) = 0 := by
      have h₀ : g ^ m • I.mkQ a = 0 := ha
      rwa [← map_smul, smul_eq_mul] at h₀
    have h₂ := hm a ((Submodule.Quotient.mk_eq_zero I).1 h₁)
    change g ^ (m - n) • (a • x) = 0
    rw [smul_smul]
    exact hx _ h₂
  obtain ⟨φ, hφ⟩ := exists_linearMap_extension_of_ker_le p q hpq
  refine ⟨φ (I.mkQ 1), m, m - n, fun r hr ↦ ?_, ?_⟩
  · rw [← map_smul, ← map_smul, smul_eq_mul, mul_one]
    have h₁ : I.mkQ r = 0 := (Submodule.Quotient.mk_eq_zero I).2 hr
    rw [h₁, map_zero]
  · have h₁ : g ^ m • φ (I.mkQ 1) = g ^ (m - n) • x := by
      have h₂ := LinearMap.congr_fun hφ (1 : R)
      have h₃ : φ (g ^ m • I.mkQ 1) = g ^ (m - n) • ((1 : R) • x) := h₂
      rwa [map_smul, one_smul] at h₃
    rw [smul_sub, smul_smul, ← pow_add, Nat.sub_add_cancel hnm, h₁, sub_self]

/-- The lifting property for all injective modules gives the bound on ideals. -/
theorem koszulColonBound_of_torsionLift {g : R} {fs : List R}
    (H : ∀ (E : ModuleCat.{u} R) [Injective E], KoszulTorsionLift g fs E) : KoszulColonBound g fs := by
  intro n
  let I := koszulIdeal (fs.map fun f ↦ f ^ n)
  let Q : ModuleCat.{u} R := ModuleCat.of R (R ⧸ I)
  let T : ModuleCat.{u} R := ModuleCat.of R (Submodule.torsionBy R (R ⧸ I) (g ^ n))
  let ι : T ⟶ Q := ModuleCat.ofHom (Submodule.torsionBy R (R ⧸ I) (g ^ n)).subtype
  have hι : Mono ι := (ModuleCat.mono_iff_injective _).2 Subtype.val_injective
  obtain ⟨E, hE, j, hjm⟩ : ∃ (E : ModuleCat.{u} R) (_ : Injective E) (j : T ⟶ E), Mono j :=
    ⟨Injective.under T, inferInstance, Injective.ι T, inferInstance⟩
  let J : Q ⟶ E := Injective.factorThru j ι
  have hJ : ι ≫ J = j := Injective.comp_factorThru j ι
  let x : E := J (I.mkQ 1)
  have hJx (a : R) : J (I.mkQ a) = a • x := by
    have h₁ : I.mkQ a = a • I.mkQ 1 := by rw [← map_smul, smul_eq_mul, mul_one]
    rw [h₁]
    exact map_smul J.hom a (I.mkQ 1)
  obtain ⟨z, N, k, hz, hk⟩ := H E n x fun r hr ↦ by
    rw [← hJx, show I.mkQ r = 0 from (Submodule.Quotient.mk_eq_zero I).2 hr]
    exact map_zero J.hom
  let m := N + n + k
  refine ⟨m, by omega, fun a ha ↦ ?_⟩
  have hw : g ^ n • I.mkQ (g ^ (m - n) * a) = 0 := by
    rw [← map_smul, smul_eq_mul, ← mul_assoc, ← pow_add, show n + (m - n) = m by omega]
    exact (Submodule.Quotient.mk_eq_zero I).2 (koszulIdeal_map_pow_le fs (show n ≤ m by omega) ha)
  let w : T := ⟨I.mkQ (g ^ (m - n) * a), hw⟩
  have hjw : j w = 0 := by
    have h₁ : j w = J (I.mkQ (g ^ (m - n) * a)) := (ConcreteCategory.congr_hom hJ w).symm
    have h₂ : g ^ k • x = g ^ (n + k) • z := by
      rw [smul_sub, sub_eq_zero, smul_smul, ← pow_add] at hk
      rw [← hk, add_comm]
    have h₃ : (g ^ (m - n) * a) • x = (g ^ m * a) • z := by
      have e₁ : g ^ (m - n) * a = (g ^ N * a) * g ^ k := by
        rw [show m - n = N + k by omega, pow_add]
        ring
      have e₂ : g ^ m * a = (g ^ N * a) * g ^ (n + k) := by
        rw [show m = N + (n + k) by omega, pow_add g N]
        ring
      rw [e₁, e₂, mul_smul _ (g ^ k), mul_smul _ (g ^ (n + k)), h₂]
    rw [h₁, hJx, h₃]
    exact hz _ (koszulIdeal_map_pow_le fs (show N ≤ m by omega) ha)
  have hj : Function.Injective j := (ModuleCat.mono_iff_injective _).1 inferInstance
  have hw₀ : w = 0 := hj (hjw.trans (map_zero j.hom).symm)
  exact (Submodule.Quotient.mk_eq_zero I).1 (congrArg Subtype.val hw₀)

/-- If `H₁` of every list is essentially zero, the bound on ideals holds. -/
theorem koszulColonBound_of_isEssentiallyZero (g : R) (fs : List R)
    (H : IsEssentiallyZero (koszulHomologySystem (ModuleCat.of R R) (g :: fs) 1)) :
    KoszulColonBound g fs := by
  refine (variableAnnihilatorSystem_zero_isEssentiallyZero_iff g fs).1 ?_
  have (n : ℕᵒᵖ) : Epi ((koszulConsHomologyProjection (ModuleCat.of R R) g fs 0).app n) :=
    scalarCofiberHomologyProjection_epi _ _ 0
  exact IsEssentiallyZero.of_epi (koszulConsHomologyProjection (ModuleCat.of R R) g fs 0) H

/-- If the bound on ideals holds for all lists, `H_i` is essentially zero for all lists and all `i > 0`. -/
theorem koszulHomology_isEssentiallyZero_of_colonBound
    (H : ∀ (g : R) (fs : List R), KoszulColonBound g fs) (fs : List R) (i : ℕ) (hi : 0 < i) :
    IsEssentiallyZero (koszulHomologySystem (ModuleCat.of R R) fs i) := by
  induction fs generalizing i with
  | nil =>
    intro n
    exact ⟨n, 𝟙 n, (koszulComplex_isZero_homology (ModuleCat.of R R) [] i hi).eq_of_src _ _⟩
  | cons g fs ih =>
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi.ne'
    refine IsEssentiallyZero.of_exact (koszulConsHomologyInr _ g fs j)
      (koszulConsHomologyProjection _ g fs j) (koszulConsHomology_exact _ g fs j) (ih _ hi) ?_
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · exact (variableAnnihilatorSystem_zero_isEssentiallyZero_iff g fs).2 (H g fs)
    · intro n
      obtain ⟨k, h, hk⟩ := ih j hj n
      refine ⟨k, h, ?_⟩
      ext y
      refine Subtype.ext ?_
      obtain ⟨x, hx⟩ : Submodule.torsionBy R
        ((koszulHomologySystem (ModuleCat.of R R) fs j).obj k) (g ^ k.unop) := y
      change g ^ (k.unop - n.unop) • (koszulHomologySystem (ModuleCat.of R R) fs j).map h x = 0
      rw [hk]
      exact smul_zero _

end Algebra

section Sheaf

variable {R : CommRingCat.{u}}

/-- The complement of `V(f)` for a list `f`. -/
theorem affineSupportComplement_koszulIdeal_cons (g : R) (fs : List R) :
    affineSupportComplement (koszulIdeal (g :: fs)) =
      PrimeSpectrum.basicOpen g ⊔ affineSupportComplement (koszulIdeal fs) := by
  ext p
  have h₁ : p ∈ PrimeSpectrum.basicOpen g ↔ p ∉ PrimeSpectrum.zeroLocus {g} :=
    (PrimeSpectrum.mem_basicOpen g p).trans (by rw [PrimeSpectrum.mem_zeroLocus, Set.singleton_subset_iff]; rfl)
  change p ∉ PrimeSpectrum.zeroLocus (koszulIdeal (g :: fs) : Set R) ↔
    p ∈ PrimeSpectrum.basicOpen g ∨ p ∉ PrimeSpectrum.zeroLocus (koszulIdeal fs : Set R)
  rw [h₁, koszulIdeal_cons, PrimeSpectrum.zeroLocus_sup, Set.mem_inter_iff, not_and_or,
    PrimeSpectrum.zeroLocus_span]

/-- An element which vanishes off `V(f)` is killed by the `N`-th powers of the `f_j`, for `N` large. -/
theorem exists_koszulIdeal_smul_eq_zero {fs : List R} {E : ModuleCat.{u} R} {z : E}
    (hz : tilde.toOpen E (affineSupportComplement (koszulIdeal fs)) z = 0) :
    ∃ N : ℕ, ∀ N' ≥ N, ∀ r ∈ koszulIdeal (fs.map fun f ↦ f ^ N'), r • z = 0 := by
  have h₁ (f : R) (hf : f ∈ fs) : ∃ n : ℕ, f ^ n • z = 0 := by
    refine (tilde_toOpen_basicOpen_eq_zero_iff E f z).1 ?_
    have hle : PrimeSpectrum.basicOpen f ≤ affineSupportComplement (koszulIdeal fs) := by
      intro p hp hp'
      exact hp (hp' (Ideal.subset_span hf))
    have h₂ := ConcreteCategory.congr_hom (tilde.toOpen_res E _ _ (homOfLE hle)) z
    refine h₂.symm.trans ?_
    exact (congrArg ((affineTildeSheaf E).presheaf.map (homOfLE hle).op) hz).trans
      (map_zero ((affineTildeSheaf E).presheaf.map (homOfLE hle).op).hom)
  choose n hn using h₁
  let N := (fs.attach.map fun f ↦ n f.1 f.2).sum
  refine ⟨N, fun N' hN' r hr ↦ ?_⟩
  have hle : koszulIdeal (fs.map fun f ↦ f ^ N') ≤ (LinearMap.toSpanSingleton R E z).ker := by
    refine Ideal.span_le.2 ?_
    intro a ha
    obtain ⟨f, hf, rfl⟩ := List.mem_map.1 (show a ∈ fs.map fun f ↦ f ^ N' from ha)
    have h₃ : n f hf ≤ N' := by
      refine le_trans ?_ hN'
      exact List.single_le_sum (fun _ _ ↦ Nat.zero_le _) _
        (List.mem_map.2 ⟨⟨f, hf⟩, List.mem_attach _ _, rfl⟩)
    change f ^ N' • z = 0
    rw [← Nat.sub_add_cancel h₃, pow_add, mul_smul, hn f hf, smul_zero]
  exact hle hr

/-- An element killed by powers of the `f_j` vanishes off `V(f)`. -/
theorem toOpen_complement_koszulIdeal_eq_zero {fs : List R} {E : ModuleCat.{u} R} {z : E} {N : ℕ}
    (hz : ∀ r ∈ koszulIdeal (fs.map fun f ↦ f ^ N), r • z = 0) :
    tilde.toOpen E (affineSupportComplement (koszulIdeal fs)) z = 0 := by
  rw [koszulIdeal_eq_span_get, affineSupportComplement_span, tilde_toOpen_iSup_eq_zero_iff]
  intro i
  refine (tilde_toOpen_basicOpen_eq_zero_iff E _ z).2 ⟨N, hz _ (Ideal.subset_span ?_)⟩
  exact List.mem_map.2 ⟨fs.get i, List.get_mem _ _, rfl⟩

/-- A section of `E~` over an open subset of `D(g)` is zero if it is killed by a power of `g`. -/
theorem tilde_section_eq_zero_of_pow_smul {E : ModuleCat.{u} R} {g : R} {O : (Spec R).Opens}
    (hO : O ≤ PrimeSpectrum.basicOpen g) (y : (affineTildeSheaf E).presheaf.obj (op O)) (n : ℕ)
    (hy : g ^ n • y = 0) : y = 0 := by
  have hcov (p : O) : ∃ h : R, p.1 ∈ PrimeSpectrum.basicOpen h ∧ PrimeSpectrum.basicOpen h ≤ O := by
    obtain ⟨_, ⟨_, ⟨h, rfl⟩, rfl⟩, h₁, h₂⟩ := PrimeSpectrum.isBasis_basic_opens.exists_subset_of_mem_open p.2 O.2
    exact ⟨h, h₁, h₂⟩
  choose h hp hle using hcov
  refine (affineTildeSheaf E).eq_of_locally_eq' (fun p ↦ PrimeSpectrum.basicOpen (h p)) O
    (fun p ↦ homOfLE (hle p)) (fun p hpO ↦ Opens.mem_iSup.2 ⟨⟨p, hpO⟩, hp ⟨p, hpO⟩⟩) y 0 fun p ↦ ?_
  obtain ⟨k, hk⟩ := PrimeSpectrum.basicOpen_le_basicOpen_iff (h p) g |>.1 ((hle p).trans hO)
  obtain ⟨a, ha⟩ := Ideal.mem_span_singleton'.1 hk
  have hinj := ((Module.End.isUnit_iff _).1 (IsLocalizedModule.map_units (S := Submonoid.powers (h p))
    (tilde.toOpen E (PrimeSpectrum.basicOpen (h p))).hom ⟨h p ^ (k * n), k * n, rfl⟩)).1
  refine (hinj ?_).trans (map_zero _).symm
  change h p ^ (k * n) • (affineTildeSheaf E).presheaf.map (homOfLE (hle p)).op y =
    h p ^ (k * n) • (0 : (affineTildeSheaf E).presheaf.obj (op (PrimeSpectrum.basicOpen (h p))))
  rw [smul_zero, pow_mul, ← ha, mul_pow, mul_smul, ← map_smul, hy, map_zero, smul_zero]

/-- If the sheaf `E~` is flasque, the lifting property holds. -/
theorem koszulTorsionLift_of_flasque (E : ModuleCat.{u} R) (h : TopCat.Sheaf.IsFlasque (affineTildeAbSheaf E))
    (g : R) (fs : List R) : KoszulTorsionLift g fs E := by
  intro n x hx
  let F := affineTildeSheaf E
  let D : (Spec R).Opens := PrimeSpectrum.basicOpen g
  let W : (Spec R).Opens := affineSupportComplement (koszulIdeal fs)
  -- the section `x / gⁿ` on `D(g)`
  obtain ⟨s, hs⟩ : ∃ s : F.presheaf.obj (op D), g ^ n • s = tilde.toOpen E D x := by
    obtain ⟨s, hs⟩ := ((Module.End.isUnit_iff _).1 (IsLocalizedModule.map_units (S := Submonoid.powers g)
      (tilde.toOpen E D).hom ⟨g ^ n, n, rfl⟩)).2 (tilde.toOpen E D x)
    exact ⟨s, hs⟩
  -- it is zero on `D(g) ∩ W`
  have hs₀ : F.presheaf.map (homOfLE (show D ⊓ W ≤ D from inf_le_left)).op s = 0 := by
    refine tilde_section_eq_zero_of_pow_smul (g := g) inf_le_left _ n ?_
    rw [← map_smul, hs]
    have h₁ := ConcreteCategory.congr_hom (tilde.toOpen_res E D (D ⊓ W) (homOfLE inf_le_left)) x
    have h₂ := ConcreteCategory.congr_hom (tilde.toOpen_res E W (D ⊓ W) (homOfLE inf_le_right)) x
    refine h₁.trans (h₂.symm.trans ?_)
    have h₃ : tilde.toOpen E W x = 0 := toOpen_complement_koszulIdeal_eq_zero hx
    exact (congrArg (F.presheaf.map (homOfLE (show D ⊓ W ≤ W from inf_le_right)).op) h₃).trans
      (map_zero (F.presheaf.map (homOfLE (show D ⊓ W ≤ W from inf_le_right)).op).hom)
  -- glue it with `0` on `W`
  let V : Bool → (Spec R).Opens := fun b ↦ bif b then D else W
  let sf (b : Bool) : F.presheaf.obj (op (V b)) := match b with
    | true => s
    | false => 0
  have hsf : TopCat.Presheaf.IsCompatible F.1 V sf := by
    rintro (_ | _) (_ | _)
    · rfl
    · have h₁ : F.presheaf.map (homOfLE (show W ⊓ D ≤ D from inf_le_right)).op s = 0 := by
        have h₂ := congrArg (F.presheaf.map (homOfLE (show W ⊓ D ≤ D ⊓ W from le_of_eq (inf_comm W D))).op) hs₀
        rw [map_zero, ← ConcreteCategory.comp_apply, ← Functor.map_comp] at h₂
        exact h₂
      exact (map_zero _).trans h₁.symm
    · exact hs₀.trans (map_zero _).symm
    · rfl
  obtain ⟨t, ht, -⟩ := F.existsUnique_gluing V sf hsf
  -- extend to the whole space
  obtain ⟨z', hz'⟩ := (AddCommGrpCat.epi_iff_surjective _).1
    (h.epi (homOfLE (show iSup V ≤ ⊤ from le_top)).op) t
  obtain ⟨z, rfl⟩ : ∃ z : E, tilde.toOpen E ⊤ z = z' := by
    refine ⟨(tilde.isoTop E).inv z', ?_⟩
    exact ConcreteCategory.congr_hom (tilde.isoTop E).inv_hom_id z'
  have hzt (b : Bool) : tilde.toOpen E (V b) z = sf b := by
    rw [← ht b]
    have h₁ : tilde.toOpen E (iSup V) z = t := hz'
    rw [← h₁]
    rfl
  obtain ⟨N, hN⟩ := exists_koszulIdeal_smul_eq_zero (fs := fs) (z := z) (hzt false)
  have hD : tilde.toOpen E D (g ^ n • z - x) = 0 := by
    rw [map_sub, map_smul, show tilde.toOpen E D z = s from hzt true, hs, sub_self]
  obtain ⟨k, hk⟩ := (tilde_toOpen_basicOpen_eq_zero_iff E g _).1 hD
  exact ⟨z, N, k, hN N le_rfl, hk⟩

/-- If the lifting property holds, the sections of `E~` over the complement of `V(f)` come from `E`. -/
theorem toOpen_surjective_of_torsionLift (E : ModuleCat.{u} R) (H : ∀ (g : R) (fs : List R), KoszulTorsionLift g fs E)
    (fs : List R) : Function.Surjective (tilde.toOpen E (affineSupportComplement (koszulIdeal fs))) := by
  induction fs with
  | nil =>
    intro s
    refine ⟨0, (affineTildeSheaf E).eq_of_locally_eq' (fun i : PEmpty.{1} ↦ i.elim) _ (fun i ↦ i.elim) ?_ _ _
      fun i ↦ i.elim⟩
    intro p hp
    exact (hp (by simp [koszulIdeal_nil])).elim
  | cons g fs ih =>
    intro s
    let F := affineTildeSheaf E
    let D : (Spec R).Opens := PrimeSpectrum.basicOpen g
    let W : (Spec R).Opens := affineSupportComplement (koszulIdeal fs)
    let O : (Spec R).Opens := affineSupportComplement (koszulIdeal (g :: fs))
    have hO : O = D ⊔ W := affineSupportComplement_koszulIdeal_cons g fs
    have hD : D ≤ O := hO ▸ le_sup_left
    have hW : W ≤ O := hO ▸ le_sup_right
    obtain ⟨z₀, hz₀⟩ := ih (F.presheaf.map (homOfLE hW).op s)
    obtain ⟨s', hs'⟩ : ∃ s', s' = s - tilde.toOpen E O z₀ := ⟨_, rfl⟩
    have hs'W : F.presheaf.map (homOfLE hW).op s' = 0 := by
      rw [hs', map_sub, sub_eq_zero, ← hz₀]
      rfl
    -- `s'` is a fraction on `D(g)`
    obtain ⟨⟨y, ⟨_, n, rfl⟩⟩, hy⟩ := IsLocalizedModule.surj (Submonoid.powers g) (tilde.toOpen E D).hom
      (F.presheaf.map (homOfLE hD).op s')
    have hy' : g ^ n • F.presheaf.map (homOfLE hD).op s' = tilde.toOpen E D y := hy
    -- the numerator is killed by powers of the `f_j` and of `g`
    have hyW (f : R) (hf : f ∈ fs) : ∃ k : ℕ, (g * f) ^ k • y = 0 := by
      refine (tilde_toOpen_basicOpen_eq_zero_iff E (g * f) y).1 ?_
      have h₁ : PrimeSpectrum.basicOpen (g * f) ≤ D := PrimeSpectrum.basicOpen_mul_le_left g f
      have h₂ : PrimeSpectrum.basicOpen (g * f) ≤ W :=
        (PrimeSpectrum.basicOpen_mul_le_right g f).trans fun p hp hp' ↦ hp (hp' (Ideal.subset_span hf))
      have h₃ := congrArg (F.presheaf.map (homOfLE h₁).op) hy'
      have h₄ := congrArg (F.presheaf.map (homOfLE h₂).op) hs'W
      rw [map_smul, ← ConcreteCategory.comp_apply, ← Functor.map_comp] at h₃
      rw [map_zero, ← ConcreteCategory.comp_apply, ← Functor.map_comp] at h₄
      have h₅ := ConcreteCategory.congr_hom (tilde.toOpen_res E _ _ (homOfLE h₁)) y
      refine h₅.symm.trans (h₃.symm.trans ?_)
      exact (congrArg (g ^ n • ·) h₄).trans (smul_zero _)
    choose k hk using hyW
    let K := (fs.attach.map fun f ↦ k f.1 f.2).sum
    have hK (f : R) (hf : f ∈ fs) : k f hf ≤ K :=
      List.single_le_sum (fun _ _ ↦ Nat.zero_le _) _ (List.mem_map.2 ⟨⟨f, hf⟩, List.mem_attach _ _, rfl⟩)
    have hker : ∀ r ∈ koszulIdeal (fs.map fun f ↦ f ^ (n + K)), r • g ^ K • y = 0 := by
      intro r hr
      have hle : koszulIdeal (fs.map fun f ↦ f ^ (n + K)) ≤ (LinearMap.toSpanSingleton R E (g ^ K • y)).ker := by
        refine Ideal.span_le.2 ?_
        intro a ha
        obtain ⟨f, hf, rfl⟩ := List.mem_map.1 (show a ∈ fs.map fun f ↦ f ^ (n + K) from ha)
        change f ^ (n + K) • g ^ K • y = 0
        have e₁ : f ^ (n + K) * g ^ K = (f ^ (n + (K - k f hf)) * g ^ (K - k f hf)) * (g * f) ^ k f hf := by
          obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (hK f hf)
          rw [show K - k f hf = d by omega, hd]
          ring
        rw [smul_smul, e₁, mul_smul, hk f hf, smul_zero]
      exact hle hr
    obtain ⟨z, N, l, hz, hl⟩ := H g fs (n + K) (g ^ K • y) hker
    refine ⟨z₀ + z, ?_⟩
    have key : tilde.toOpen E O z = s' := by
      refine F.eq_of_locally_eq₂ (homOfLE hD) (homOfLE hW) hO.le _ _ ?_ ?_
      · refine sub_eq_zero.1 (tilde_section_eq_zero_of_pow_smul (g := g) le_rfl _ (n + K) ?_)
        have h₁ : tilde.toOpen E D (g ^ (n + K) • z - g ^ K • y) = 0 :=
          (tilde_toOpen_basicOpen_eq_zero_iff E g _).2 ⟨l, hl⟩
        rw [map_sub, map_smul, map_smul, ← hy', smul_smul, ← pow_add, add_comm K n, ← smul_sub] at h₁
        exact h₁
      · rw [hs'W]
        exact toOpen_complement_koszulIdeal_eq_zero hz
    rw [map_add, key, hs', add_sub_cancel]

/-- If the lifting property holds and the spectrum is noetherian, `E~` is flasque. -/
theorem flasque_of_torsionLift [NoetherianSpace (PrimeSpectrum R)] (E : ModuleCat.{u} R)
    (H : ∀ (g : R) (fs : List R), KoszulTorsionLift g fs E) : TopCat.Sheaf.IsFlasque (affineTildeAbSheaf E) where
  epi {U V} i := by
    refine (AddCommGrpCat.epi_iff_surjective _).2 fun s ↦ ?_
    obtain ⟨I, hI, hIV⟩ : ∃ I : Ideal R, I.FG ∧ PrimeSpectrum.zeroLocus (I : Set R) = (V.unop : Set (Spec R))ᶜ := by
      let V' : Opens (PrimeSpectrum R) := V.unop
      have hc : IsCompact (V' : Set (PrimeSpectrum R)) := NoetherianSpace.isCompact _
      obtain ⟨I, hI, h⟩ := (PrimeSpectrum.isCompact_isOpen_iff_ideal).1 ⟨hc, V'.2⟩
      exact ⟨I, hI, by rw [← h, compl_compl]⟩
    obtain ⟨t, rfl⟩ := hI
    have hV : V.unop = affineSupportComplement (koszulIdeal t.toList) := by
      refine Opens.ext ?_
      change _ = (PrimeSpectrum.zeroLocus (koszulIdeal t.toList : Set R))ᶜ
      rw [← compl_compl (V.unop : Set (Spec R)), ← hIV]
      congr 3
      simp [koszulIdeal]
    obtain ⟨x, hx⟩ : ∃ x, tilde.toOpen E V.unop x = s := by
      have h₁ := toOpen_surjective_of_torsionLift E H t.toList
      rw [← hV] at h₁
      exact h₁ s
    exact ⟨tilde.toOpen E U.unop x, hx⟩

/-- **II.10**, with condition (c) of II.9: if `Spec(R)` is a noetherian space, the systems `H_i(fⁿ)` are essentially zero
for all lists `f` and all `i > 0` (or only for `i = 1`) if and only if `M~` is flasque for every injective module `M`. -/
theorem koszulHomology_isEssentiallyZero_iff_flasque [NoetherianSpace (PrimeSpectrum R)] :
    List.TFAE [
      ∀ (fs : List R) (i : ℕ), 0 < i → IsEssentiallyZero (koszulHomologySystem (ModuleCat.of R R) fs i),
      ∀ fs : List R, IsEssentiallyZero (koszulHomologySystem (ModuleCat.of R R) fs 1),
      ∀ (E : ModuleCat.{u} R) [Injective E], TopCat.Sheaf.IsFlasque (affineTildeAbSheaf E)] := by
  tfae_have 1 → 2 := fun h fs ↦ h fs 1 one_pos
  tfae_have 2 → 3 := fun h E _ ↦ flasque_of_torsionLift E fun g fs ↦
    (koszulColonBound_of_isEssentiallyZero g fs (h (g :: fs))).torsionLift E
  tfae_have 3 → 1 := fun h fs i hi ↦ koszulHomology_isEssentiallyZero_of_colonBound
    (fun g fs ↦ koszulColonBound_of_torsionLift fun E _ ↦ koszulTorsionLift_of_flasque E (h E) g fs) fs i hi
  tfae_finish

/-- **II.10**, with condition (b) of II.9: if `Spec(R)` is a noetherian space, `Hⁱ((f), M) = 0` for all lists `f`, all
`i > 0` (or only for `i = 1`) and all injective modules `M`, if and only if `M~` is flasque for every injective module `M`.

Compared with SGA: "the preceding conditions" are those of II.9; here it is (b). By II.9, (b) and (c) are equivalent in
each degree, and (a) and (b) are equivalent for all degrees together. -/
theorem stableKoszulCohomology_isZero_iff_flasque [NoetherianSpace (PrimeSpectrum R)] :
    List.TFAE [
      ∀ (fs : List R) (i : ℕ), 0 < i → ∀ (E : ModuleCat.{u} R) [Injective E], IsZero (stableKoszulCohomology fs E i),
      ∀ (fs : List R) (E : ModuleCat.{u} R) [Injective E], IsZero (stableKoszulCohomology fs E 1),
      ∀ (E : ModuleCat.{u} R) [Injective E], TopCat.Sheaf.IsFlasque (affineTildeAbSheaf E)] := by
  have h := koszulHomology_isEssentiallyZero_iff_flasque (R := R)
  simp only [II_9_b_iff_c]
  exact h

end Sheaf

end SGA.SGA2.ExposeII
