/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.SGA1.ExposeXI.ArtinSchreierCohomology
import SGA.SGA1.ExposeXI.ArtinSchreierWittAlgebra

/-!
# SGA 1, XI.6.11: the Artin–Schreier–Witt sequence

XI.6.11 remarks that the theory of XI.6.7–XI.6.10 has an analogue for the group `ℤ/pⁿ`, with the
group `W_n` of Witt vectors of length `n` in place of `𝔾_a`. Let `S` be a scheme of characteristic
`p`. On the fpqc site of `S`:

* `Wn S p n`: the sheaf `T ↦ W_n(Γ(T, 𝒪_T))`, with its Frobenius `F` (`frobWn`) and `℘ = id - F`
  (`wpWn`);
* `ZpnS`: the kernel of `℘`. If `Γ(T, 𝒪_T)` is a domain, its group of sections over `T` is `ℤ/pⁿ`
  (`mem_ZpnS_iff_mem_range`);
* `artinSchreierWitt_isShortExact`: the sequence `0 → (ℤ/pⁿ)_S → W_n → W_n → 0` is exact;
* `artinSchreierWitt_exact`: the exact sequence
  `0 → W_n(Γ(S, 𝒪_S)) / ℘ → H¹(S, ℤ/pⁿ) → H¹(S, W_n)^F → 0`, and its two special cases
  (`artinSchreierWittLeft_bijective`, `artinSchreierWittRight_bijective`).

Groups are written multiplicatively, as in `ArtinSchreierCohomology`. The comparison of
`H¹(S, (ℤ/pⁿ)_S)` with the homomorphisms `π₁(S) → ℤ/pⁿ` is not done here.
-/

universe u

open CategoryTheory Opposite Limits AlgebraicGeometry

namespace SGA.SGA1.ExposeXI

open ArtinSchreierWitt

variable (S : Scheme.{u}) (p : ℕ) [hp : Fact p.Prime] (n : ℕ) (hS : (p : Γ(S, ⊤)) = 0)

/-- XI.6.11: the group sheaf `W_n`, `T ↦ W_n(Γ(T, 𝒪_T))` (the additive group, written
multiplicatively). -/
noncomputable def Wn : (Over S)ᵒᵖ ⥤ GrpCat.{u} where
  obj T := GrpCat.of (Multiplicative (TruncatedWittVector p n Γ(T.unop.left, ⊤)))
  map f := GrpCat.ofHom (AddMonoidHom.toMultiplicative
    (wittMap (p := p) (n := n) f.unop.left.appTop.hom).toAddMonoidHom)
  map_id T := by
    refine GrpCat.hom_ext (MonoidHom.ext fun x ↦ TruncatedWittVector.ext (p := p) fun i ↦ ?_)
    let y : TruncatedWittVector p n Γ(T.unop.left, ⊤) := x
    change (wittMap (p := p) (n := n) (𝟙 T.unop.left : T.unop.left ⟶ _).appTop.hom y).coeff i =
      y.coeff i
    rw [coeff_wittMap]
    simp only [Scheme.Hom.id_appTop]
    rfl
  map_comp f g := by
    refine GrpCat.hom_ext (MonoidHom.ext fun x ↦ TruncatedWittVector.ext (p := p) fun i ↦ ?_)
    let y : TruncatedWittVector p n _ := x
    change (wittMap (p := p) (n := n) (g.unop.left ≫ f.unop.left).appTop.hom y).coeff i =
      (wittMap g.unop.left.appTop.hom (wittMap f.unop.left.appTop.hom y)).coeff i
    rw [coeff_wittMap, coeff_wittMap, coeff_wittMap, Scheme.Hom.comp_appTop]
    rfl

lemma Wn_isCommutative : PresheafOfGroups.IsCommutative (Wn S p n) :=
  fun T (a b : Multiplicative (TruncatedWittVector p n Γ(T.unop.left, ⊤))) ↦ mul_comm a b

/-- XI.6.11: `W_n` is an fpqc sheaf, since as a sheaf of sets it is `𝒪ⁿ`. -/
theorem isSheaf_Wn : Presieve.IsSheaf (fpqc S) (Wn S p n ⋙ CategoryTheory.forget GrpCat) := by
  have hO := isSheaf_ringPresheaf S
  intro T R hR x hx
  -- the family of the `i`-th coefficients
  let c (i : Fin n) : Presieve.FamilyOfElements
      (ringPresheaf S ⋙ CategoryTheory.forget CommRingCat) R :=
    fun V f hf ↦ TruncatedWittVector.coeff i
      (show TruncatedWittVector p n Γ(V.left, ⊤) from x f hf)
  have hc (i : Fin n) : (c i).Compatible := fun Y₁ Y₂ Z g₁ g₂ f₁ f₂ h₁ h₂ w ↦
    congr_arg (fun y : TruncatedWittVector p n Γ(Z.left, ⊤) ↦ y.coeff i) (hx g₁ g₂ h₁ h₂ w)
  choose a ha hau using fun i ↦ hO R hR (c i) (hc i)
  let t : TruncatedWittVector p n Γ(T.left, ⊤) := TruncatedWittVector.mk p a
  refine ⟨t, fun V f hf ↦ ?_, fun y hy ↦ ?_⟩
  · refine TruncatedWittVector.ext (p := p) fun i ↦ ?_
    change (wittMap f.left.appTop.hom t).coeff i = _
    refine (coeff_wittMap _ _ _).trans ?_
    have ht : t.coeff i = a i := TruncatedWittVector.coeff_mk _ _
    rw [ht]
    exact ha i f hf
  · refine TruncatedWittVector.ext (p := p) fun i ↦ ?_
    refine (hau i _ fun V f hf ↦ ?_).trans (TruncatedWittVector.coeff_mk _ _).symm
    exact congr_arg (fun z : TruncatedWittVector p n Γ(V.left, ⊤) ↦ z.coeff i) (hy f hf)

/-- XI.6.11: the Frobenius `F : W_n → W_n`. -/
noncomputable def frobWn : Wn S p n ⟶ Wn S p n where
  app T := GrpCat.ofHom (AddMonoidHom.toMultiplicative
    (wittFrob (p := p) (n := n) (natCast_eq_zero_of_over S p hS T.unop)).toAddMonoidHom)
  naturality T T' f := by
    refine GrpCat.hom_ext (MonoidHom.ext fun x ↦ ?_)
    exact (wittMap_wittFrob (natCast_eq_zero_of_over S p hS T.unop)
      (natCast_eq_zero_of_over S p hS T'.unop) f.unop.left.appTop.hom
      (show TruncatedWittVector p n Γ(T.unop.left, ⊤) from x)).symm

/-- XI.6.11: `℘ = id - F : W_n → W_n`. -/
noncomputable def wpWn : Wn S p n ⟶ Wn S p n :=
  PresheafOfGroups.homMul (Wn_isCommutative S p n) (𝟙 _)
    (PresheafOfGroups.homInv (Wn_isCommutative S p n) (frobWn S p n hS))

lemma wpWn_app_apply (T : (Over S)ᵒᵖ) (a : TruncatedWittVector p n Γ(T.unop.left, ⊤)) :
    (wpWn S p n hS).app T (Multiplicative.ofAdd a) =
      Multiplicative.ofAdd (a - wittFrob (natCast_eq_zero_of_over S p hS T.unop) a) := by
  change Multiplicative.ofAdd (a + -(wittFrob (natCast_eq_zero_of_over S p hS T.unop) a)) = _
  rw [← sub_eq_add_neg]

/-- XI.6.11: the sheaf `(ℤ/pⁿ)_S`, kernel of `℘`: the sections `x` of `W_n` with `F x = x`. -/
noncomputable abbrev ZpnS : (Over S)ᵒᵖ ⥤ GrpCat.{u} :=
  PresheafOfGroups.kernel (wpWn S p n hS)

/-- XI.6.11: the inclusion `(ℤ/pⁿ)_S → W_n`. -/
noncomputable abbrev zpnι : ZpnS S p n hS ⟶ Wn S p n :=
  PresheafOfGroups.kernelι (wpWn S p n hS)

/-- XI.6.11: a section `x` of `W_n` over `T` is in `(ℤ/pⁿ)_S` if and only if `F x = x`. -/
lemma mem_ZpnS_iff (T : (Over S)ᵒᵖ) (a : TruncatedWittVector p n Γ(T.unop.left, ⊤)) :
    (wpWn S p n hS).app T (Multiplicative.ofAdd a) = 1 ↔
      wittFrob (natCast_eq_zero_of_over S p hS T.unop) a = a := by
  rw [wpWn_app_apply]
  change a - _ = 0 ↔ _
  rw [sub_eq_zero, eq_comm]

/-- XI.6.11: if `Γ(T, 𝒪_T)` is a domain, the sections of `(ℤ/pⁿ)_S` over `T` are those of
`W_n(𝔽_p) ≅ ℤ/pⁿ`. -/
theorem mem_ZpnS_iff_mem_range (T : (Over S)ᵒᵖ) [IsDomain Γ(T.unop.left, ⊤)]
    [CharP Γ(T.unop.left, ⊤) p] (a : TruncatedWittVector p n Γ(T.unop.left, ⊤)) :
    (wpWn S p n hS).app T (Multiplicative.ofAdd a) = 1 ↔
      a ∈ Set.range (zmodPowHom (p := p) n Γ(T.unop.left, ⊤)) :=
  (mem_ZpnS_iff S p n hS T a).trans (wittFrob_eq_self_iff_mem_range n Γ(T.unop.left, ⊤) a)

theorem isSheaf_ZpnS : Presieve.IsSheaf (fpqc S) (ZpnS S p n hS ⋙ CategoryTheory.forget GrpCat) :=
  PresheafOfGroups.isSheaf_kernel (isSheaf_Wn S p n) (isSheaf_Wn S p n).isSeparated

lemma ZpnS_isCommutative : PresheafOfGroups.IsCommutative (ZpnS S p n hS) :=
  fun T a b ↦ Subtype.ext (Wn_isCommutative S p n T a.1 b.1)

/-- XI.6.11: the group `H¹(S, ℤ/pⁿ)`. -/
noncomputable instance : CommGroup (H1 (fpqc S) (ZpnS S p n hS)) :=
  H1.commGroup (ZpnS_isCommutative S p n hS) (isSheaf_ZpnS S p n hS)

/-- XI.6.11: the group `H¹(S, W_n)`. -/
noncomputable instance : CommGroup (H1 (fpqc S) (Wn S p n)) :=
  H1.commGroup (Wn_isCommutative S p n) (isSheaf_Wn S p n)

/-- XI.6.11: `℘ : W_n → W_n` is locally surjective for the fpqc topology. -/
theorem wpWn_locallySurjective (T : Over S) (c : (Wn S p n).obj (op T)) :
    ∃ R ∈ fpqc S T, ∀ ⦃V : Over S⦄ (f : V ⟶ T), R f →
      ∃ g : (Wn S p n).obj (op V), (wpWn S p n hS).app (op V) g = (Wn S p n).map f.op c := by
  have hT : (p : Γ(T.left, ⊤)) = 0 := natCast_eq_zero_of_over S p hS T
  let c' : TruncatedWittVector p n Γ(T.left, ⊤) := c
  obtain ⟨R, hR, hQ⟩ := exists_fpqc_cover_of_affine (T := T)
    (fun W g ↦ ∃ (hW : (p : Γ(W, ⊤)) = 0) (v : TruncatedWittVector p n Γ(W, ⊤)),
      v - wittFrob hW v = wittMap g.appTop.hom c')
    (fun W W' h g ⟨hW, v, hv⟩ ↦ by
      have hW' : (p : Γ(W', ⊤)) = 0 := by rw [← map_natCast h.appTop.hom, hW, map_zero]
      refine ⟨hW', wittMap h.appTop.hom v, ?_⟩
      rw [← wittMap_wittFrob hW hW', ← map_sub, hv, ← wittMap_comp, Scheme.Hom.comp_appTop]
      rfl)
    (fun A g ↦ by
      have hA : (p : A) = 0 := by
        rw [← map_natCast ((Scheme.ΓSpecIso A).hom.hom.comp g.appTop.hom), hT, map_zero]
      obtain ⟨B, _, hB, f, v, hf, hv⟩ := exists_faithfullyFlat_sub_frobenius_eq hA
        (wittMap ((Scheme.ΓSpecIso A).hom.hom.comp g.appTop.hom) c')
      let φ : A ⟶ CommRingCat.of B := CommRingCat.ofHom f
      let ι : B →+* Γ(Spec (CommRingCat.of B), ⊤) := (Scheme.ΓSpecIso (CommRingCat.of B)).inv.hom
      have hW : (p : Γ(Spec (CommRingCat.of B), ⊤)) = 0 := by rw [← map_natCast ι, hB, map_zero]
      refine ⟨CommRingCat.of B, φ, hf, hW, wittMap ι v, ?_⟩
      rw [← wittMap_wittFrob hB hW, ← map_sub, hv, ← wittMap_comp, ← wittMap_comp]
      exact congrArg (fun k : Γ(T.left, ⊤) →+* _ ↦ wittMap k c')
        (RingHom.ext fun a ↦ ΓSpecIso_inv_map_appTop φ g a))
  refine ⟨R, hR, fun V f hf ↦ ?_⟩
  obtain ⟨hW, v, hv⟩ := hQ f hf
  refine ⟨Multiplicative.ofAdd v, ?_⟩
  rw [wpWn_app_apply, hv]
  rfl

/-- XI.6.11: the Artin–Schreier–Witt sequence `0 → (ℤ/pⁿ)_S → W_n → W_n → 0` is exact on the fpqc
site of `S`. -/
theorem artinSchreierWitt_isShortExact :
    PresheafOfGroups.IsShortExact (fpqc S) (zpnι S p n hS) (wpWn S p n hS) :=
  PresheafOfGroups.isShortExact_kernel (wpWn_locallySurjective S p n hS)

/-- XI.6.11: the coboundary `∂ : W_n(Γ(S, 𝒪_S)) → H¹(S, ℤ/pⁿ)`. -/
noncomputable def artinSchreierWittConnecting :
    Multiplicative (TruncatedWittVector p n Γ(S, ⊤)) →* H1 (fpqc S) (ZpnS S p n hS) :=
  (artinSchreierWitt_isShortExact S p n hS).connectingHom (isSheaf_ZpnS S p n hS)
    (isSheaf_Wn S p n) (isSheaf_Wn S p n) Over.mkIdTerminal (ZpnS_isCommutative S p n hS)
    (Wn_isCommutative S p n)

/-- XI.6.11: the map `H¹(S, ℤ/pⁿ) → H¹(S, W_n)`. -/
noncomputable def artinSchreierWittH1Map :
    H1 (fpqc S) (ZpnS S p n hS) →* H1 (fpqc S) (Wn S p n) :=
  H1.mapHom (isSheaf_ZpnS S p n hS) (isSheaf_Wn S p n) (ZpnS_isCommutative S p n hS)
    (Wn_isCommutative S p n) (zpnι S p n hS)

/-- XI.6.11: the Frobenius `F` acting on `H¹(S, W_n)`. -/
noncomputable def frobWnH1 : H1 (fpqc S) (Wn S p n) →* H1 (fpqc S) (Wn S p n) :=
  H1.mapHom (isSheaf_Wn S p n) (isSheaf_Wn S p n) (Wn_isCommutative S p n)
    (Wn_isCommutative S p n) (frobWn S p n hS)

/-- XI.6.11: the map induced by `℘` on `H¹(S, W_n)`. -/
noncomputable def wpWnH1 : H1 (fpqc S) (Wn S p n) →* H1 (fpqc S) (Wn S p n) :=
  H1.mapHom (isSheaf_Wn S p n) (isSheaf_Wn S p n) (Wn_isCommutative S p n)
    (Wn_isCommutative S p n) (wpWn S p n hS)

/-- XI.6.11: the kernel of `℘` on `H¹(S, W_n)` is the subgroup `H¹(S, W_n)^F` of invariants of the
Frobenius. -/
theorem mem_wpWnH1_ker_iff (x : H1 (fpqc S) (Wn S p n)) :
    x ∈ (wpWnH1 S p n hS).ker ↔ frobWnH1 S p n hS x = x := by
  have h : wpWnH1 S p n hS x = x * (frobWnH1 S p n hS x)⁻¹ := by
    change H1.map (wpWn S p n hS) (isSheaf_Wn S p n) x = _
    rw [wpWn, H1.map_homMul, H1.map_homInv, H1.map_id]
    rfl
  rw [MonoidHom.mem_ker, h, mul_inv_eq_one, eq_comm]

/-- XI.6.11: `℘` on `W_n(Γ(S, 𝒪_S))`. -/
noncomputable def wpWnΓ : Multiplicative (TruncatedWittVector p n Γ(S, ⊤)) →*
    Multiplicative (TruncatedWittVector p n Γ(S, ⊤)) :=
  ((wpWn S p n hS).app (op (Over.mk (𝟙 S)))).hom

lemma wpWnΓ_apply (a : TruncatedWittVector p n Γ(S, ⊤)) :
    wpWnΓ S p n hS (Multiplicative.ofAdd a) = Multiplicative.ofAdd (a - wittFrob hS a) :=
  wpWn_app_apply S p n hS (op (Over.mk (𝟙 S))) a

/-- XI.6.11, exactness at `W_n(Γ(S, 𝒪_S))`: the kernel of `∂` is the image of `℘`. -/
theorem artinSchreierWittConnecting_ker :
    (artinSchreierWittConnecting S p n hS).ker = (wpWnΓ S p n hS).range := by
  ext c
  exact (artinSchreierWitt_isShortExact S p n hS).connecting_eq_trivialClass_iff
    (isSheaf_ZpnS S p n hS) (isSheaf_Wn S p n) (isSheaf_Wn S p n) Over.mkIdTerminal c

/-- XI.6.11, exactness at `H¹(S, ℤ/pⁿ)`. -/
theorem artinSchreierWittH1Map_ker :
    (artinSchreierWittH1Map S p n hS).ker = (artinSchreierWittConnecting S p n hS).range := by
  ext x
  obtain ⟨P, rfl⟩ := H1.mk_surjective x
  exact (artinSchreierWitt_isShortExact S p n hS).map_eq_trivialClass_iff (isSheaf_Wn S p n)
    (isSheaf_Wn S p n) Over.mkIdTerminal P

/-- XI.6.11, exactness at the first `H¹(S, W_n)`. -/
theorem wpWnH1_ker : (wpWnH1 S p n hS).ker = (artinSchreierWittH1Map S p n hS).range := by
  ext x
  obtain ⟨P, rfl⟩ := H1.mk_surjective x
  refine ((artinSchreierWitt_isShortExact S p n hS).map_p_eq_trivialClass_iff (isSheaf_Wn S p n)
    (isSheaf_Wn S p n) P).trans ⟨fun ⟨Q, hQ⟩ ↦ ⟨Q.class, hQ⟩, fun ⟨y, hy⟩ ↦ ?_⟩
  obtain ⟨Q, rfl⟩ := H1.mk_surjective y
  exact ⟨Q, hy⟩

/-- XI.6.11: the map `W_n(Γ(S, 𝒪_S)) / ℘ → H¹(S, ℤ/pⁿ)` induced by `∂`. -/
noncomputable def artinSchreierWittLeft :
    Multiplicative (TruncatedWittVector p n Γ(S, ⊤)) ⧸ (wpWnΓ S p n hS).range →*
      H1 (fpqc S) (ZpnS S p n hS) :=
  cokerLift (artinSchreierWittConnecting_ker S p n hS)

/-- XI.6.11: the map `H¹(S, ℤ/pⁿ) → H¹(S, W_n)^F`, where `H¹(S, W_n)^F` is the kernel of `℘`
(`mem_wpWnH1_ker_iff`). -/
noncomputable def artinSchreierWittRight :
    H1 (fpqc S) (ZpnS S p n hS) →* (wpWnH1 S p n hS).ker :=
  kerRestrict (wpWnH1_ker S p n hS)

/-- XI.6.11: the exact sequence
`0 → W_n(Γ(S, 𝒪_S)) / ℘ → H¹(S, ℤ/pⁿ) → H¹(S, W_n)^F → 0`: the first map is injective, its image is
the kernel of the second, and the second is surjective. -/
theorem artinSchreierWitt_exact :
    Function.Injective (artinSchreierWittLeft S p n hS) ∧
      (artinSchreierWittRight S p n hS).ker = (artinSchreierWittLeft S p n hS).range ∧
      Function.Surjective (artinSchreierWittRight S p n hS) :=
  ⟨cokerLift_injective _, kerRestrict_ker _ (artinSchreierWittH1Map_ker S p n hS) _,
    kerRestrict_surjective _⟩

/-- XI.6.11: if `H¹(S, W_n)^F = 0`, then `H¹(S, ℤ/pⁿ) ≅ W_n(Γ(S, 𝒪_S)) / ℘`. -/
theorem artinSchreierWittLeft_bijective
    (h : ∀ x : H1 (fpqc S) (Wn S p n), frobWnH1 S p n hS x = x → x = 1) :
    Function.Bijective (artinSchreierWittLeft S p n hS) :=
  cokerLift_bijective_of_ker_eq_bot _ (artinSchreierWittH1Map_ker S p n hS)
    (wpWnH1_ker S p n hS) ((Subgroup.eq_bot_iff_forall _).2 fun x hx ↦
      h x ((mem_wpWnH1_ker_iff S p n hS x).1 hx))

/-- XI.6.11: if `℘` is surjective on `W_n(Γ(S, 𝒪_S))`, then `H¹(S, ℤ/pⁿ) ≅ H¹(S, W_n)^F`. -/
theorem artinSchreierWittRight_bijective
    (h : ∀ a : TruncatedWittVector p n Γ(S, ⊤), ∃ b, b - wittFrob hS b = a) :
    Function.Bijective (artinSchreierWittRight S p n hS) := by
  refine kerRestrict_bijective_of_surjective (artinSchreierWittConnecting_ker S p n hS)
    (artinSchreierWittH1Map_ker S p n hS) _ fun a ↦ ?_
  obtain ⟨b, hb⟩ := h (Multiplicative.toAdd a)
  exact ⟨Multiplicative.ofAdd b, by rw [wpWnΓ_apply, hb]; rfl⟩

end SGA.SGA1.ExposeXI
