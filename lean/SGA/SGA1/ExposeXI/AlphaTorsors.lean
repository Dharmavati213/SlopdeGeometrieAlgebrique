/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeXI.ArtinSchreierCohomology
import SGA.SGA1.ExposeXI.Kummer

/-!
# SGA 1, XI.6.11: torsors under `α_{pⁿ}`

Let `S` be a scheme of characteristic `p`. `AlphaS` is the kernel `α_{pⁿ}` of the `n`-th iterate
`Fⁿ` of the Frobenius of `𝔾_a`, as a sheaf of groups for the fpqc topology. The sequence
`0 → α_{pⁿ} → 𝔾_a → 𝔾_a → 0` is exact (`alpha_isShortExact`), and XI.4.5 gives the exact sequence

`0 → Γ(S, 𝒪_S) / Γ(S, 𝒪_S)^{pⁿ} → H¹(S, α_{pⁿ}) → Ker(Fⁿ : H¹(S, 𝒪_S) → H¹(S, 𝒪_S)) → 0`

(`alpha_exact`). If every function on `S` is a `pⁿ`-th power, then
`H¹(S, α_{pⁿ}) ≅ Ker(Fⁿ : H¹(S, 𝒪_S) → H¹(S, 𝒪_S))` (`alphaRight_bijective`). This is SGA's
statement: there `S` is proper over an algebraically closed field `k` and `H⁰(S, 𝒪_S) = k`.

As in `ArtinSchreierCohomology`, the group `𝔾_a` is written multiplicatively and `H¹(S, 𝒪_S)` is the
fpqc group `H¹(S, 𝔾_a)`, which is the Zariski group by XI.5.3.
-/

universe u

open CategoryTheory Opposite Limits AlgebraicGeometry Polynomial

namespace SGA.SGA1.ExposeXI

variable (S : Scheme.{u}) (p : ℕ) [hp : Fact p.Prime] (n : ℕ) (hS : (p : Γ(S, ⊤)) = 0)

/-- In a ring where `p = 0`, raising to the power `pⁿ` is additive. -/
lemma add_pow_pow_of_natCast_eq_zero {R : Type*} [CommRing R] (hR : (p : R) = 0) (a b : R) :
    (a + b) ^ p ^ n = a ^ p ^ n + b ^ p ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, pow_mul, pow_mul, pow_mul, ih,
      ArtinSchreier.add_pow_of_natCast_eq_zero hp.out hR]

/-- XI.6.11: the `n`-th iterate `Fⁿ : 𝔾_{a,S} → 𝔾_{a,S}` of the Frobenius, `a ↦ a^{pⁿ}`. -/
def frobPowGa : Ga S ⟶ Ga S where
  app T := GrpCat.ofHom (AddMonoidHom.toMultiplicative
    { toFun a := a ^ p ^ n
      map_zero' := zero_pow (pow_ne_zero n hp.out.ne_zero)
      map_add' a b := add_pow_pow_of_natCast_eq_zero p n
        (natCast_eq_zero_of_over S p hS T.unop) a b })
  naturality T T' f := by
    ext a
    exact (map_pow f.unop.left.appTop.hom _ (p ^ n)).symm

lemma frobPowGa_app_apply (T : (Over S)ᵒᵖ) (a : Γ(T.unop.left, ⊤)) :
    (frobPowGa S p n hS).app T (Multiplicative.ofAdd a) = Multiplicative.ofAdd (a ^ p ^ n) := rfl

/-- `frobPowGa` for `n = 1` is the Frobenius. -/
lemma frobPowGa_one : frobPowGa S p 1 hS = frobGa S p hS := by
  ext T a
  let b : Γ(T.unop.left, ⊤) := Multiplicative.toAdd a
  exact congrArg (Multiplicative.ofAdd (α := Γ(T.unop.left, ⊤)))
    (show b ^ p ^ 1 = b ^ p by rw [pow_one])

/-- `Fⁿ⁺¹` is `Fⁿ` followed by `F`. -/
lemma frobPowGa_succ : frobPowGa S p (n + 1) hS = frobPowGa S p n hS ≫ frobGa S p hS := by
  ext T a
  let b : Γ(T.unop.left, ⊤) := Multiplicative.toAdd a
  exact congrArg (Multiplicative.ofAdd (α := Γ(T.unop.left, ⊤)))
    (show b ^ p ^ (n + 1) = (b ^ p ^ n) ^ p by rw [pow_succ, pow_mul])

/-- XI.6.11: the sheaf `α_{pⁿ}`, kernel of `Fⁿ`: the functions `a` with `a^{pⁿ} = 0`. -/
abbrev AlphaS : (Over S)ᵒᵖ ⥤ GrpCat.{u} := PresheafOfGroups.kernel (frobPowGa S p n hS)

/-- XI.6.11: the inclusion `α_{pⁿ} → 𝔾_{a,S}`. -/
abbrev alphaι : AlphaS S p n hS ⟶ Ga S := PresheafOfGroups.kernelι (frobPowGa S p n hS)

theorem isSheaf_AlphaS :
    Presieve.IsSheaf (fpqc S) (AlphaS S p n hS ⋙ CategoryTheory.forget GrpCat) :=
  PresheafOfGroups.isSheaf_kernel (isSheaf_Ga S) (isSheaf_Ga S).isSeparated

lemma AlphaS_isCommutative : PresheafOfGroups.IsCommutative (AlphaS S p n hS) :=
  fun T a b ↦ Subtype.ext (Ga_isCommutative S T a.1 b.1)

/-- XI.6.11: the group `H¹(S, α_{pⁿ})`. -/
noncomputable instance : CommGroup (H1 (fpqc S) (AlphaS S p n hS)) :=
  H1.commGroup (AlphaS_isCommutative S p n hS) (isSheaf_AlphaS S p n hS)

variable {p} in
/-- Every element of a ring becomes a `pⁿ`-th power in a free extension. -/
lemma faithfullyFlat_adjoinRoot (A : Type u) [CommRing A] (a : A) :
    Module.FaithfullyFlat A (AdjoinRoot (X ^ p ^ n - C a)) :=
  have : NeZero (p ^ n) := ⟨pow_ne_zero n hp.out.ne_zero⟩
  inferInstanceAs (Module.FaithfullyFlat A (KummerAlgebra A (p ^ n) a))

/-- XI.6.11: `Fⁿ` is locally surjective for the fpqc topology. -/
theorem frobPowGa_locallySurjective (T : Over S) (c : (Ga S).obj (op T)) :
    ∃ R ∈ fpqc S T, ∀ ⦃V : Over S⦄ (f : V ⟶ T), R f →
      ∃ g : (Ga S).obj (op V), (frobPowGa S p n hS).app (op V) g = (Ga S).map f.op c := by
  obtain ⟨R, hR, hQ⟩ := exists_fpqc_cover_of_affine (T := T)
    (fun W g ↦ ∃ v : Γ(W, ⊤), v ^ p ^ n = g.appTop (Multiplicative.toAdd c))
    (fun W W' h g ⟨v, hv⟩ ↦ ⟨h.appTop v, by
      rw [← map_pow, hv, Scheme.Hom.comp_appTop]; rfl⟩)
    (fun A g ↦ by
      let a : A := (Scheme.ΓSpecIso A).hom (g.appTop (Multiplicative.toAdd c))
      have := faithfullyFlat_adjoinRoot (p := p) n A a
      refine ⟨CommRingCat.of (AdjoinRoot (X ^ p ^ n - C a)),
        CommRingCat.ofHom (algebraMap A _),
        RingHom.faithfullyFlat_algebraMap_iff.mpr this, ?_⟩
      refine ⟨(Scheme.ΓSpecIso _).inv (AdjoinRoot.root _), ?_⟩
      have hroot : (AdjoinRoot.root (X ^ p ^ n - C a)) ^ p ^ n = algebraMap A _ a := by
        have := AdjoinRoot.eval₂_root (X ^ p ^ n - C a)
        rwa [eval₂_sub, eval₂_X_pow, eval₂_C, sub_eq_zero] at this
      rw [← map_pow, hroot]
      exact ΓSpecIso_inv_map_appTop (CommRingCat.ofHom (algebraMap A _)) g _)
  refine ⟨R, hR, fun V f hf ↦ ?_⟩
  obtain ⟨v, hv⟩ := hQ f hf
  refine ⟨Multiplicative.ofAdd v, ?_⟩
  rw [frobPowGa_app_apply, hv]
  rfl

/-- XI.6.11: the sequence `0 → α_{pⁿ} → 𝔾_a → 𝔾_a → 0` is exact on the fpqc site of `S`. -/
theorem alpha_isShortExact :
    PresheafOfGroups.IsShortExact (fpqc S) (alphaι S p n hS) (frobPowGa S p n hS) :=
  PresheafOfGroups.isShortExact_kernel (frobPowGa_locallySurjective S p n hS)

/-- XI.6.11: the coboundary `Γ(S, 𝒪_S) → H¹(S, α_{pⁿ})`. -/
noncomputable def alphaConnecting :
    Multiplicative Γ(S, ⊤) →* H1 (fpqc S) (AlphaS S p n hS) :=
  (alpha_isShortExact S p n hS).connectingHom (isSheaf_AlphaS S p n hS) (isSheaf_Ga S)
    (isSheaf_Ga S) Over.mkIdTerminal (AlphaS_isCommutative S p n hS) (Ga_isCommutative S)

/-- XI.6.11: the map `H¹(S, α_{pⁿ}) → H¹(S, 𝒪_S)`. -/
noncomputable def alphaH1Map : H1 (fpqc S) (AlphaS S p n hS) →* H1 (fpqc S) (Ga S) :=
  H1.mapHom (isSheaf_AlphaS S p n hS) (isSheaf_Ga S) (AlphaS_isCommutative S p n hS)
    (Ga_isCommutative S) (alphaι S p n hS)

/-- XI.6.11: the map `Fⁿ : H¹(S, 𝒪_S) → H¹(S, 𝒪_S)`. -/
noncomputable def frobPowH1 : H1 (fpqc S) (Ga S) →* H1 (fpqc S) (Ga S) :=
  H1.mapHom (isSheaf_Ga S) (isSheaf_Ga S) (Ga_isCommutative S) (Ga_isCommutative S)
    (frobPowGa S p n hS)

/-- `Fⁿ⁺¹` on `H¹(S, 𝒪_S)` is `Fⁿ` followed by `F`, so `frobPowH1` is the `n`-th iterate of
`frobH1`. -/
theorem frobPowH1_succ (x : H1 (fpqc S) (Ga S)) :
    frobPowH1 S p (n + 1) hS x = frobH1 S p hS (frobPowH1 S p n hS x) := by
  change H1.map (frobPowGa S p (n + 1) hS) (isSheaf_Ga S) x =
    H1.map (frobGa S p hS) (isSheaf_Ga S) (H1.map (frobPowGa S p n hS) (isSheaf_Ga S) x)
  rw [H1.map_map, frobPowGa_succ]

/-- XI.6.11: `Fⁿ` on `H⁰(S, 𝒪_S) = Γ(S, 𝒪_S)`. -/
noncomputable def frobPowΓ : Multiplicative Γ(S, ⊤) →* Multiplicative Γ(S, ⊤) :=
  ((frobPowGa S p n hS).app (op (Over.mk (𝟙 S)))).hom

lemma frobPowΓ_apply (a : Γ(S, ⊤)) :
    frobPowΓ S p n hS (Multiplicative.ofAdd a) = Multiplicative.ofAdd (a ^ p ^ n) :=
  frobPowGa_app_apply S p n hS (op (Over.mk (𝟙 S))) a

/-- XI.6.11, exactness at `Γ(S, 𝒪_S)`. -/
theorem alphaConnecting_ker : (alphaConnecting S p n hS).ker = (frobPowΓ S p n hS).range := by
  ext c
  exact (alpha_isShortExact S p n hS).connecting_eq_trivialClass_iff (isSheaf_AlphaS S p n hS)
    (isSheaf_Ga S) (isSheaf_Ga S) Over.mkIdTerminal c

/-- XI.6.11, exactness at `H¹(S, α_{pⁿ})`. -/
theorem alphaH1Map_ker : (alphaH1Map S p n hS).ker = (alphaConnecting S p n hS).range := by
  ext x
  obtain ⟨P, rfl⟩ := H1.mk_surjective x
  exact (alpha_isShortExact S p n hS).map_eq_trivialClass_iff (isSheaf_Ga S)
    (isSheaf_Ga S) Over.mkIdTerminal P

/-- XI.6.11, exactness at the first `H¹(S, 𝒪_S)`. -/
theorem frobPowH1_ker : (frobPowH1 S p n hS).ker = (alphaH1Map S p n hS).range := by
  ext x
  obtain ⟨P, rfl⟩ := H1.mk_surjective x
  refine ((alpha_isShortExact S p n hS).map_p_eq_trivialClass_iff (isSheaf_Ga S)
    (isSheaf_Ga S) P).trans ⟨fun ⟨Q, hQ⟩ ↦ ⟨Q.class, hQ⟩, fun ⟨y, hy⟩ ↦ ?_⟩
  obtain ⟨Q, rfl⟩ := H1.mk_surjective y
  exact ⟨Q, hy⟩

/-- XI.6.11: the map `Γ(S, 𝒪_S) / Γ(S, 𝒪_S)^{pⁿ} → H¹(S, α_{pⁿ})`. -/
noncomputable def alphaLeft :
    Multiplicative Γ(S, ⊤) ⧸ (frobPowΓ S p n hS).range →* H1 (fpqc S) (AlphaS S p n hS) :=
  cokerLift (alphaConnecting_ker S p n hS)

/-- XI.6.11: the map `H¹(S, α_{pⁿ}) → Ker(Fⁿ : H¹(S, 𝒪_S) → H¹(S, 𝒪_S))`. -/
noncomputable def alphaRight :
    H1 (fpqc S) (AlphaS S p n hS) →* (frobPowH1 S p n hS).ker :=
  kerRestrict (frobPowH1_ker S p n hS)

/-- XI.6.11: the exact sequence
`0 → Γ(S, 𝒪_S) / Γ(S, 𝒪_S)^{pⁿ} → H¹(S, α_{pⁿ}) → Ker(Fⁿ | H¹(S, 𝒪_S)) → 0`. -/
theorem alpha_exact :
    Function.Injective (alphaLeft S p n hS) ∧
      (alphaRight S p n hS).ker = (alphaLeft S p n hS).range ∧
      Function.Surjective (alphaRight S p n hS) :=
  ⟨cokerLift_injective _, kerRestrict_ker _ (alphaH1Map_ker S p n hS) _,
    kerRestrict_surjective _⟩

/-- XI.6.11: if every function on `S` is a `pⁿ`-th power (e.g. if `Γ(S, 𝒪_S)` is a perfect field),
then `H¹(S, α_{pⁿ}) ≅ Ker(Fⁿ : H¹(S, 𝒪_S) → H¹(S, 𝒪_S))`. -/
theorem alphaRight_bijective (h : ∀ a : Γ(S, ⊤), ∃ b, b ^ p ^ n = a) :
    Function.Bijective (alphaRight S p n hS) := by
  refine kerRestrict_bijective_of_surjective (alphaConnecting_ker S p n hS)
    (alphaH1Map_ker S p n hS) _ fun a ↦ ?_
  obtain ⟨b, hb⟩ := h (Multiplicative.toAdd a)
  exact ⟨Multiplicative.ofAdd b, by rw [frobPowΓ_apply, hb]; rfl⟩

end SGA.SGA1.ExposeXI
