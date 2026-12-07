/-
Copyright (c) 2026 SlopdeGeometrieAlgebrique contributors. All rights reserved.
Released under MIT or Apache 2.0 license as described in the file LICENSE.
Authors: SlopdeGeometrieAlgebrique contributors
-/
import SGA.Foundations.Constructible
import SGA.Foundations.Etale.NormalizationConstant
import SGA.Foundations.Etale.SectionMapTorsor
import SGA.SGA1.ExposeXIII.IndFiniteGroupProper

/-!
# A constructible sheaf of groups embeds in the direct image of a finite constant group

This is SGA 4 IX 2.14 (ii) for sheaves of groups, used in SGA 1 XIII 5.7. Let `S` be quasi-compact and quasi-separated, and `G` a sheaf of
groups on `S` whose sheaf of sets is constructible.

* `embedsInConstant_of_isConstructibleSheaf`: there are an integral morphism `n : N ⟶ S`, a finite group `C` and an injective map from `G`
  to the direct image of the constant group `C` on `N`. (SGA 4 says: `n` finite, a finite product.)

Proof. There are finitely many affine `T_k` over `S`, whose images cover `S`, such that the inverse image of `G` on `T_k` is, as a sheaf of
sets, constant with a finite value `E_k`. By left translations, this inverse image embeds in the constant group of the permutations of
`E_k` (`permHom`). So `G` embeds in the direct image of a constant group `C` on the disjoint union `T` of the `T_k`. The direct image of
`C` on the normalization of `S` in `T` is constant.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry Opposite
open AlgebraicGeometry.Scheme (etalePullback etaleRestrict SectionMap ConstantGroup ConstantValue locConstGroup IsConstructibleSheaf
  IsLocallyConstantFiniteSheaf)

-- See the comment in `SGA.Foundations.Etale.Functoriality`.
set_option backward.isDefEq.respectTransparency false

namespace SGA.SGA1.ExposeXIII

section Perm

variable {X : Scheme.{u}} {G : X.Etaleᵒᵖ ⥤ GrpCat.{u}} (hG : Presieve.IsSheaf X.smallEtaleTopology (G ⋙ forget GrpCat)) {E : Type u}
  (κ : ConstantValue (groupSheaf hG) E)

/-- The value of a section of the group at a point. -/
noncomputable def gval {W : X.Etale} (g : G.obj (op W)) (w : W.left) : E := κ.val (A := groupSheaf hG) (W := W) g w

/-- The section of the group with a given value. -/
noncomputable def gsec (W : X.Etale) (e : E) : G.obj (op W) := κ.γ W e

lemma map_gsec {W W' : X.Etale} (a : W' ⟶ W) (e : E) : G.map a.op (gsec hG κ W e) = gsec hG κ W' e := κ.map_γ a e

lemma gval_map {W W' : X.Etale} (b : W' ⟶ W) (g : G.obj (op W)) (w' : W'.left) :
    gval hG κ (G.map b.op g) w' = gval hG κ g (b.left w') :=
  κ.val_map b _ w'

lemma gval_gsec {W : X.Etale} (e : E) (w : W.left) : gval hG κ (gsec hG κ W e) w = e := κ.val_γ e w

/-- In a product, the second factor may be replaced by the section with the same value. -/
lemma gval_mul_gsec {W : X.Etale} (g h : G.obj (op W)) (w : W.left) :
    gval hG κ (g * gsec hG κ W (gval hG κ h w)) w = gval hG κ (g * h) w := by
  obtain ⟨V, a, ⟨v, rfl⟩, hv⟩ := κ.val_spec (A := groupSheaf hG) (W := W) h w
  have hv' : G.map a.op h = gsec hG κ V (gval hG κ h (a.left v)) := hv
  refine (gval_map hG κ a _ v).symm.trans (Eq.trans ?_ (gval_map hG κ a _ v))
  have e₁ : G.map a.op (g * gsec hG κ W (gval hG κ h (a.left v))) = G.map a.op (g * h) := by
    rw [map_mul, map_mul, map_gsec, hv']
  rw [e₁]

/-- The permutation of the values given by a section of the group and a point. -/
noncomputable def gperm {W : X.Etale} (g : G.obj (op W)) (w : W.left) : Equiv.Perm E where
  toFun e := gval hG κ (g * gsec hG κ W e) w
  invFun e := gval hG κ (g⁻¹ * gsec hG κ W e) w
  left_inv e := by
    change gval hG κ (g⁻¹ * gsec hG κ W (gval hG κ (g * gsec hG κ W e) w)) w = e
    rw [gval_mul_gsec, inv_mul_cancel_left, gval_gsec]
  right_inv e := by
    change gval hG κ (g * gsec hG κ W (gval hG κ (g⁻¹ * gsec hG κ W e) w)) w = e
    rw [gval_mul_gsec, mul_inv_cancel_left, gval_gsec]

lemma isLocallyConstant_gperm [Finite E] {W : X.Etale} (g : G.obj (op W)) : IsLocallyConstant (gperm hG κ g) := by
  rw [IsLocallyConstant.iff_exists_open]
  intro w
  have h (e : E) := (IsLocallyConstant.iff_exists_open _).1
    (κ.isLocallyConstant_val (A := groupSheaf hG) (W := W) (show G.obj (op W) from g * gsec hG κ W e)) w
  choose O hO hwO hOc using h
  exact ⟨⋂ e, O e, isOpen_iInter_of_finite hO, Set.mem_iInter.2 hwO, fun w' hw' ↦ Equiv.ext fun e ↦ hOc e w' (Set.mem_iInter.1 hw' e)⟩

/-- A sheaf of groups which is constant with a finite value as a sheaf of sets embeds in a constant group, by left translations. -/
noncomputable def permHom [Finite E] : G ⟶ locConstGroup X (Equiv.Perm E) where
  app W := GrpCat.ofHom (Y := LocallyConstant W.unop.left (Equiv.Perm E))
    { toFun g := ⟨gperm hG κ g, isLocallyConstant_gperm hG κ g⟩
      map_one' := LocallyConstant.ext fun w ↦ Equiv.ext fun e ↦ by
        change gval hG κ (1 * gsec hG κ W.unop e) w = e
        rw [one_mul, gval_gsec]
      map_mul' g h := LocallyConstant.ext fun w ↦ Equiv.ext fun e ↦ by
        change gval hG κ (g * h * gsec hG κ W.unop e) w = gval hG κ (g * gsec hG κ W.unop (gval hG κ (h * gsec hG κ W.unop e) w)) w
        rw [gval_mul_gsec, mul_assoc] }
  naturality W W' a := by
    ext g
    refine LocallyConstant.ext fun w ↦ Equiv.ext fun e ↦ ?_
    change gval hG κ (G.map a g * gsec hG κ W'.unop e) w = gval hG κ (g * gsec hG κ W.unop e) (a.unop.left w)
    rw [← gval_map hG κ a.unop, map_mul, map_gsec]
    rfl

lemma permHom_injective [Finite E] (W : X.Etaleᵒᵖ) : Function.Injective ((permHom hG κ).app W) := by
  intro g h hgh
  refine κ.ext (A := groupSheaf hG) (W := W.unop) fun w ↦ ?_
  have h₁ : gperm hG κ g w = gperm hG κ h w := congrArg (fun r : LocallyConstant W.unop.left (Equiv.Perm E) ↦ r w) hgh
  have h₂ : gval hG κ (g * gsec hG κ W.unop (gval hG κ (1 : G.obj W) w)) w = gval hG κ (h * gsec hG κ W.unop (gval hG κ (1 : G.obj W) w)) w :=
    congrArg (fun r : Equiv.Perm E ↦ r (gval hG κ (1 : G.obj W) w)) h₁
  rw [gval_mul_gsec, gval_mul_gsec, mul_one, mul_one] at h₂
  exact h₂

end Perm

section Sigma

variable {κ : Type u} [Finite κ] (T : κ → Scheme.{u}) {G : (∐ T).Etaleᵒᵖ ⥤ GrpCat.{u}}
  (hG : Presieve.IsSheaf (∐ T).smallEtaleTopology (G ⋙ forget GrpCat)) {C : κ → Type u} [∀ k, Group (C k)]
  (ψ : ∀ k, restrictGroup G (Sigma.ι T k) ⟶ locConstGroup (T k) (C k))

omit [Finite κ] in
/-- The pieces of a disjoint union are closed. -/
lemma isClosed_range_sigmaι (k : κ) : IsClosed (Set.range (Sigma.ι T k)) := by
  have h : (Set.range (Sigma.ι T k))ᶜ = ⋃ l : {l // l ≠ k}, Set.range (Sigma.ι T l.1) := by
    ext x
    simp only [Set.mem_compl_iff, Set.mem_iUnion]
    constructor
    · intro hx
      obtain ⟨l, y, rfl⟩ := Scheme.exists_sigmaι_eq (W := T) x
      refine ⟨⟨l, ?_⟩, y, rfl⟩
      rintro rfl
      exact hx ⟨y, rfl⟩
    · rintro ⟨⟨l, hl⟩, y, rfl⟩ ⟨z, hz⟩
      obtain ⟨t, -, -⟩ := Scheme.Pullback.exists_preimage_pullback (f := Sigma.ι T l) (g := Sigma.ι T k) y z hz.symm
      exact (isEmpty_of_commSq_sigmaι_of_ne (g := T) (a := pullback.fst (Sigma.ι T l) (Sigma.ι T k))
        (b := pullback.snd (Sigma.ι T l) (Sigma.ι T k)) ⟨pullback.condition⟩ hl).false t
  rw [← isOpen_compl_iff, h]
  exact isOpen_iUnion fun l ↦ (Sigma.ι T l.1).isOpenEmbedding.isOpen_range

/-- The part of `V` over a piece, as a scheme over the disjoint union. -/
noncomputable def sigmaPart (V : (∐ T).Etale) (k : κ) :
    (Scheme.Etale.map (Sigma.ι T k)).obj ((Scheme.Etale.pullback (Sigma.ι T k)).obj V) ⟶ V :=
  MorphismProperty.Over.homMk (pullback.fst V.hom (Sigma.ι T k)) pullback.condition

omit [Finite κ] in
lemma sigmaPart_left (V : (∐ T).Etale) (k : κ) : (sigmaPart T V k).left = pullback.fst V.hom (Sigma.ι T k) := rfl

omit [Finite κ] in
lemma range_sigmaPart (V : (∐ T).Etale) (k : κ) : Set.range (sigmaPart T V k).left = V.hom ⁻¹' Set.range (Sigma.ι T k) :=
  Scheme.Pullback.range_fst _ _

omit [Finite κ] in
lemma isOpenEmbedding_sigmaPart (V : (∐ T).Etale) (k : κ) : Topology.IsOpenEmbedding (sigmaPart T V k).left :=
  (pullback.fst V.hom (Sigma.ι T k)).isOpenEmbedding

omit [Finite κ] in
lemma sigmaPart_naturality {V V' : (∐ T).Etale} (a : V' ⟶ V) (k : κ) :
    (Scheme.Etale.map (Sigma.ι T k)).map ((Scheme.Etale.pullback (Sigma.ι T k)).map a) ≫ sigmaPart T V k = sigmaPart T V' k ≫ a :=
  MorphismProperty.Over.Hom.ext (pullback.lift_fst _ _ _)

variable {T} in
/-- The function given by a section of `G` over `V` and a piece. -/
noncomputable def partFun {V : (∐ T).Etale} (g : G.obj (op V)) (k : κ) :
    LocallyConstant ((Scheme.Etale.pullback (Sigma.ι T k)).obj V).left (C k) :=
  (ψ k).app (op ((Scheme.Etale.pullback (Sigma.ι T k)).obj V)) (G.map (sigmaPart T V k).op g)

omit [Finite κ] in
lemma partFun_mul {V : (∐ T).Etale} (g h : G.obj (op V)) (k : κ) : partFun ψ (g * h) k = partFun ψ g k * partFun ψ h k := by
  have h₁ : G.map (sigmaPart T V k).op (g * h) = G.map (sigmaPart T V k).op g * G.map (sigmaPart T V k).op h := map_mul _ _ _
  unfold partFun
  rw [h₁]
  exact map_mul ((ψ k).app (op ((Scheme.Etale.pullback (Sigma.ι T k)).obj V))).hom (G.map (sigmaPart T V k).op g)
    (G.map (sigmaPart T V k).op h)

omit [Finite κ] in
lemma partFun_map {V V' : (∐ T).Etale} (a : V' ⟶ V) (g : G.obj (op V)) (k : κ)
    (v : ((Scheme.Etale.pullback (Sigma.ι T k)).obj V').left) :
    partFun ψ (G.map a.op g) k v = partFun ψ g k (((Scheme.Etale.pullback (Sigma.ι T k)).map a).left v) := by
  have h₁ : G.map (sigmaPart T V' k).op (G.map a.op g) =
      (restrictGroup G (Sigma.ι T k)).map ((Scheme.Etale.pullback (Sigma.ι T k)).map a).op (G.map (sigmaPart T V k).op g) := by
    change _ = G.map ((Scheme.Etale.map (Sigma.ι T k)).map ((Scheme.Etale.pullback (Sigma.ι T k)).map a)).op _
    rw [← Functor.map_comp_apply, ← Functor.map_comp_apply, ← op_comp, ← op_comp, sigmaPart_naturality]
  unfold partFun
  rw [h₁, NatTrans.naturality_apply]
  rfl

open Classical in
/-- The function on `V` given by a section of `G`: on each piece, its coordinate there. -/
noncomputable def sigmaFun {V : (∐ T).Etale} (g : G.obj (op V)) (v : V.left) (k : κ) : C k :=
  if h : v ∈ Set.range (sigmaPart T V k).left then partFun ψ g k h.choose else 1

omit [Finite κ] in
lemma sigmaFun_apply {V : (∐ T).Etale} (g : G.obj (op V)) (k : κ) (y : ((Scheme.Etale.pullback (Sigma.ι T k)).obj V).left) :
    sigmaFun T ψ g ((sigmaPart T V k).left y) k = partFun ψ g k y := by
  have h : (sigmaPart T V k).left y ∈ Set.range (sigmaPart T V k).left := ⟨y, rfl⟩
  have h₁ : h.choose = y := (isOpenEmbedding_sigmaPart T V k).injective h.choose_spec
  rw [sigmaFun, dif_pos h, h₁]

omit [Finite κ] in
lemma sigmaFun_of_notMem {V : (∐ T).Etale} (g : G.obj (op V)) (k : κ) {v : V.left} (hv : v ∉ Set.range (sigmaPart T V k).left) :
    sigmaFun T ψ g v k = 1 := dif_neg hv

lemma isLocallyConstant_sigmaFun {V : (∐ T).Etale} (g : G.obj (op V)) : IsLocallyConstant (sigmaFun T ψ g) := by
  rw [IsLocallyConstant.iff_exists_open]
  intro v
  have h (k : κ) : ∃ O : Set V.left, IsOpen O ∧ v ∈ O ∧ ∀ v' ∈ O, sigmaFun T ψ g v' k = sigmaFun T ψ g v k := by
    by_cases hv : v ∈ Set.range (sigmaPart T V k).left
    · obtain ⟨y, rfl⟩ := hv
      obtain ⟨O, hO, hyO, hOc⟩ := (IsLocallyConstant.iff_exists_open _).1 (partFun ψ g k).isLocallyConstant y
      refine ⟨_, (isOpenEmbedding_sigmaPart T V k).isOpenMap O hO, ⟨y, hyO, rfl⟩, ?_⟩
      rintro _ ⟨y', hy', rfl⟩
      rw [sigmaFun_apply, sigmaFun_apply]
      exact hOc y' hy'
    · refine ⟨(Set.range (sigmaPart T V k).left)ᶜ, ?_, hv, fun v' hv' ↦ ?_⟩
      · rw [range_sigmaPart, isOpen_compl_iff]
        exact (isClosed_range_sigmaι T k).preimage V.hom.continuous
      · rw [sigmaFun_of_notMem T ψ g k hv', sigmaFun_of_notMem T ψ g k hv]
  choose O hO hvO hOc using h
  exact ⟨⋂ k, O k, isOpen_iInter_of_finite hO, Set.mem_iInter.2 hvO, fun v' hv' ↦ funext fun k ↦ hOc k v' (Set.mem_iInter.1 hv' k)⟩

/-- A sheaf of groups on a disjoint union embeds in a constant group if it does on each piece. -/
noncomputable def sigmaHom : G ⟶ locConstGroup (∐ T) (∀ k, C k) where
  app V := GrpCat.ofHom (Y := LocallyConstant V.unop.left (∀ k, C k))
    (MonoidHom.mk' (fun g ↦ ⟨sigmaFun T ψ g, isLocallyConstant_sigmaFun T ψ g⟩) fun g h ↦
      LocallyConstant.ext fun v ↦ funext fun k ↦ by
        change sigmaFun T ψ (g * h) v k = sigmaFun T ψ g v k * sigmaFun T ψ h v k
        by_cases hv : v ∈ Set.range (sigmaPart T V.unop k).left
        · obtain ⟨y, rfl⟩ := hv
          rw [sigmaFun_apply, sigmaFun_apply, sigmaFun_apply, partFun_mul]
          rfl
        · rw [sigmaFun_of_notMem T ψ _ k hv, sigmaFun_of_notMem T ψ _ k hv, sigmaFun_of_notMem T ψ _ k hv, one_mul])
  naturality V V' a := by
    ext g
    refine LocallyConstant.ext fun v ↦ funext fun k ↦ ?_
    change sigmaFun T ψ (G.map a g) v k = sigmaFun T ψ g (a.unop.left v) k
    have hr : a.unop.left v ∈ Set.range (sigmaPart T V.unop k).left ↔ v ∈ Set.range (sigmaPart T V'.unop k).left := by
      rw [range_sigmaPart, range_sigmaPart, Set.mem_preimage, Set.mem_preimage]
      have h₁ : a.unop.left ≫ V.unop.hom = V'.unop.hom := MorphismProperty.Over.w a.unop
      exact Iff.of_eq (congrArg (· ∈ Set.range (Sigma.ι T k)) ((Scheme.Hom.comp_apply _ _ _).symm.trans congr($h₁ v)))
    by_cases hv : v ∈ Set.range (sigmaPart T V'.unop k).left
    · obtain ⟨y, rfl⟩ := hv
      have h₂ : ((Scheme.Etale.pullback (Sigma.ι T k)).map a.unop).left ≫ (sigmaPart T V.unop k).left =
          (sigmaPart T V'.unop k).left ≫ a.unop.left := pullback.lift_fst _ _ _
      have h₃ : a.unop.left ((sigmaPart T V'.unop k).left y) =
          (sigmaPart T V.unop k).left (((Scheme.Etale.pullback (Sigma.ι T k)).map a.unop).left y) :=
        (Scheme.Hom.comp_apply _ _ _).symm.trans (congr($h₂.symm y).trans (Scheme.Hom.comp_apply _ _ _))
      rw [h₃, sigmaFun_apply, sigmaFun_apply]
      exact partFun_map T ψ a.unop g k y
    · rw [sigmaFun_of_notMem T ψ _ k hv, sigmaFun_of_notMem T ψ _ k (mt hr.1 hv)]

include hG in
lemma sigmaHom_injective (hψ : ∀ k W, Function.Injective ((ψ k).app W)) (V : (∐ T).Etaleᵒᵖ) :
    Function.Injective ((sigmaHom T ψ).app V) := by
  intro g h hgh
  let R : Sieve V.unop :=
    { arrows W a := G.map a.op g = G.map a.op h
      downward_closed := fun {_ _ a} ha b ↦ by rw [op_comp, Functor.map_comp_apply, Functor.map_comp_apply, ha] }
  have hR : R ∈ (∐ T).smallEtaleTopology V.unop := (Scheme.mem_smallEtaleTopology_iff _ _).2 fun v ↦ by
    obtain ⟨k, y, hy⟩ := Scheme.exists_sigmaι_eq (W := T) (V.unop.hom v)
    obtain ⟨z, hz, -⟩ := Scheme.Pullback.exists_preimage_pullback (f := V.unop.hom) (g := Sigma.ι T k) v y hy.symm
    refine ⟨_, sigmaPart T V.unop k, z, ?_, hz⟩
    refine hψ k (op ((Scheme.Etale.pullback (Sigma.ι T k)).obj V.unop)) (LocallyConstant.ext fun v' ↦ ?_)
    change partFun ψ g k v' = partFun ψ h k v'
    have h₁ : sigmaFun T ψ g = sigmaFun T ψ h :=
      congrArg (fun r : LocallyConstant V.unop.left (∀ k, C k) ↦ (r : V.unop.left → ∀ k, C k)) hgh
    rw [← sigmaFun_apply, ← sigmaFun_apply, h₁]
  exact (hG R hR).isSeparatedFor.ext fun W a ha ↦ ha

end Sigma

section Main

variable {S : Scheme.{u}}

/-- A constructible subset of a quasi-compact and quasi-separated scheme is quasi-compact. -/
lemma isCompact_of_isConstructible [CompactSpace S] [QuasiSeparatedSpace S] {Z : Set S} (hZ : Topology.IsConstructible Z) :
    IsCompact Z := by
  obtain ⟨F, hF, h, rfl⟩ := hZ.isFiniteUnionOpenInterClosed
  exact hF.isCompact_biUnion fun p hp ↦ (h p hp).2.1.inter_right (h p hp).2.2.1

/-- A constructible sheaf of sets becomes constant with finite values on finitely many affine schemes that cover the base. -/
theorem exists_finite_affine_of_isConstructibleSheaf [CompactSpace S] [QuasiSeparatedSpace S] {A : Sheaf S.smallEtaleTopology (Type u)}
    (hA : IsConstructibleSheaf A) :
    ∃ (κ : Type u) (_ : Finite κ) (T : κ → Scheme.{u}) (τ : ∀ k, T k ⟶ S), (∀ k, IsAffine (T k)) ∧ (∀ s, ∃ k t, τ k t = s) ∧
      ∀ k, ∃ (E : Type u) (_ : Finite E), Nonempty ((constantSheaf (T k).smallEtaleTopology (Type u)).obj E ≅ (etalePullback (τ k)).obj A) := by
  obtain ⟨n, Z, i, hi, hc, -, hcov, hlc⟩ := hA
  have key (j : Fin n) (z : Z j) : ∃ (W : Scheme.{u}) (e : W ⟶ Z j) (_ : Etale e) (_ : IsAffine W), z ∈ Set.range e ∧
      ∃ (E : Type u) (_ : Finite E), Nonempty ((constantSheaf W.smallEtaleTopology (Type u)).obj E ≅
        (etalePullback (e ≫ i j)).obj A) := by
    obtain ⟨W, e, _, w, hw, E, hE, ⟨φ⟩⟩ := hlc j z
    obtain ⟨O, hO, hwO⟩ : ∃ O : W.Opens, IsAffineOpen O ∧ w ∈ O := by
      obtain ⟨_, ⟨O, hO, rfl⟩, hwO, -⟩ := W.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ w) isOpen_univ
      exact ⟨O, hO, hwO⟩
    refine ⟨O, O.ι ≫ e, inferInstance, hO, ⟨⟨w, hwO⟩, (Scheme.Hom.comp_apply O.ι e _).trans hw⟩, E, hE, ⟨?_⟩⟩
    exact ((Scheme.etalePullbackConstantSheafIso O.ι).app E).symm ≪≫ (etalePullback O.ι).mapIso φ.symm ≪≫
      (Scheme.etalePullbackComp O.ι e).app _ ≪≫ (Scheme.etalePullbackComp (O.ι ≫ e) (i j)).app A
  choose W e he hW hz E hE hφ using key
  have hcomp (j : Fin n) : CompactSpace (Z j) := by
    have := hi j
    have h₁ : IsCompact (Set.range (i j)) := isCompact_of_isConstructible (hc j)
    rw [← Set.image_univ] at h₁
    exact isCompact_univ_iff.1 (((i j).isEmbedding.isInducing.isCompact_iff).2 h₁)
  have hfin (j : Fin n) := isCompact_univ.elim_finite_subcover (fun z : Z j ↦ Set.range (e j z))
    (fun z ↦ (e j z).isOpenMap.isOpen_range) fun z _ ↦ Set.mem_iUnion.2 ⟨z, hz j z⟩
  choose t ht using hfin
  refine ⟨Σ j : Fin n, t j, inferInstance, fun k ↦ W k.1 k.2, fun k ↦ e k.1 k.2 ≫ i k.1, fun k ↦ hW k.1 k.2, fun s ↦ ?_,
    fun k ↦ ⟨E k.1 k.2, hE k.1 k.2, hφ k.1 k.2⟩⟩
  obtain ⟨j, z, rfl⟩ : ∃ j, ∃ z, i j z = s := by
    have h₁ : s ∈ ⋃ j, Set.range (i j) := hcov ▸ Set.mem_univ s
    simpa using h₁
  obtain ⟨z₀, hz₀, w, hw⟩ : ∃ z₀ ∈ t j, z ∈ Set.range (e j z₀) := by simpa using ht j (Set.mem_univ z)
  exact ⟨⟨j, ⟨z₀, hz₀⟩⟩, w, (Scheme.Hom.comp_apply _ _ _).trans (congrArg (i j) hw)⟩

/-- SGA 4 IX 2.14 (ii), for sheaves of groups: a constructible sheaf of groups on a quasi-compact and quasi-separated scheme embeds in the
direct image, by an integral morphism, of a constant sheaf of finite groups. (SGA 4: a finite morphism, a finite product of constant
sheaves.) -/
theorem embedsInConstant_of_isConstructibleSheaf [CompactSpace S] [QuasiSeparatedSpace S] {G : S.Etaleᵒᵖ ⥤ GrpCat.{u}}
    (hG : Presieve.IsSheaf S.smallEtaleTopology (G ⋙ forget GrpCat)) (hc : IsConstructibleSheaf (groupSheaf hG)) : EmbedsInConstant G := by
  obtain ⟨κ, hκ, T, τ₀, hT, hτs, hE⟩ := exists_finite_affine_of_isConstructibleSheaf hc
  choose E hEf φ using hE
  let Td : Scheme.{u} := ∐ T
  let τ : Td ⟶ S := Sigma.desc τ₀
  have hτk (k : κ) : Sigma.ι T k ≫ τ = τ₀ k := Sigma.ι_desc _ _
  have hTa : IsAffine Td := inferInstance
  have hqc : QuasiCompact τ := inferInstance
  have hqs : QuasiSeparated τ := inferInstance
  -- the inverse image of `G`
  let G₁ := Scheme.etalePullbackGroup τ hG
  have hG₁ := Scheme.isSheaf_etalePullbackGroup τ hG
  let Υ := SectionMap.unitGroup (m := τ) hG
  have HΥ := SectionMap.isInverseImage_unitGroup (m := τ) hG
  have hΥ := SectionMap.isGroupMap_unitGroup (m := τ) hG
  have hGk (k : κ) := isSheaf_restrictGroup hG₁ (Sigma.ι T k)
  have hval (k : κ) : Nonempty (ConstantValue (groupSheaf (hGk k)) (E k)) := by
    obtain ⟨j⟩ := φ k
    refine Scheme.nonempty_constantValue (j ≪≫ eqToIso (by rw [hτk]) ≪≫
      ((Scheme.etalePullbackComp (Sigma.ι T k) τ).app (groupSheaf hG)).symm ≪≫ (Scheme.etalePullbackIsoRestrict (Sigma.ι T k)).app _)
  let v (k : κ) := (hval k).some
  let C (k : κ) : Type u := Equiv.Perm (E k)
  let ψ (k : κ) : restrictGroup G₁ (Sigma.ι T k) ⟶ locConstGroup (T k) (C k) := permHom (hGk k) (v k)
  have hψ (k : κ) (W) : Function.Injective ((ψ k).app W) := permHom_injective (hGk k) (v k) W
  let L := locConstGroup Td (∀ k, C k)
  let Ψ : G₁ ⟶ L := sigmaHom T ψ
  have hΨ (W) : Function.Injective (Ψ.app W) := sigmaHom_injective T hG₁ ψ hψ W
  -- the normalization
  let t := τ.toNormalization
  let n := τ.fromNormalization
  have htn : t ≫ n = τ := τ.toNormalization_fromNormalization
  have hCf : Finite (∀ k, C k) := inferInstance
  obtain ⟨γ⟩ := Scheme.nonempty_constantGroup_of_isIso_fromNormalization t (∀ k, C k)
  let K := pushforwardGroup t L
  have hK : Presieve.IsSheaf τ.normalization.smallEtaleTopology (K ⋙ forget GrpCat) :=
    isSheaf_pushforwardGroup (Scheme.isSheaf_locConstGroup Td (∀ k, C k)) t
  -- the étale scheme `T ×_N (N ×_S W)` over `T`, and its map to `W`
  let V (W : S.Etale) : Td.Etale := (Scheme.Etale.pullback t).obj ((Scheme.Etale.pullback n).obj W)
  let l (W : S.Etale) : (V W).left ⟶ W.left := pullback.fst ((Scheme.Etale.pullback n).obj W).hom t ≫ pullback.fst W.hom n
  have hl (W : S.Etale) : l W ≫ W.hom = (V W).hom ≫ τ := by
    have h₁ : pullback.fst ((Scheme.Etale.pullback n).obj W).hom t ≫ pullback.snd W.hom n = (V W).hom ≫ t := pullback.condition
    rw [Category.assoc, pullback.condition, reassoc_of% h₁, htn]
  have hlmap {W W' : S.Etale} (a : W' ⟶ W) :
      ((Scheme.Etale.pullback t).map ((Scheme.Etale.pullback n).map a)).left ≫ l W = l W' ≫ a.left := by
    have h₁ : ((Scheme.Etale.pullback t).map ((Scheme.Etale.pullback n).map a)).left ≫
        pullback.fst ((Scheme.Etale.pullback n).obj W).hom t =
          pullback.fst ((Scheme.Etale.pullback n).obj W').hom t ≫ ((Scheme.Etale.pullback n).map a).left := pullback.lift_fst _ _ _
    have h₂ : ((Scheme.Etale.pullback n).map a).left ≫ pullback.fst W.hom n = pullback.fst W'.hom n ≫ a.left := pullback.lift_fst _ _ _
    rw [reassoc_of% h₁, h₂, Category.assoc]
  let θ : G ⟶ pushforwardGroup n K :=
    { app := fun W ↦ GrpCat.ofHom (Y := L.obj (op (V W.unop))) ((Ψ.app (op (V W.unop))).hom.comp
        (MonoidHom.mk' (fun g ↦ Υ.gapp (l W.unop) (hl W.unop) g) fun g h ↦ hΥ _ _ g h))
      naturality := fun W W' a ↦ by
        ext g
        change Ψ.app (op (V W'.unop)) (Υ.gapp (l W'.unop) (hl W'.unop) (G.map a g)) =
          L.map ((Scheme.Etale.pullback t).map ((Scheme.Etale.pullback n).map a.unop)).op (Ψ.app (op (V W.unop))
            (Υ.gapp (l W.unop) (hl W.unop) g))
        rw [← NatTrans.naturality_apply]
        refine congrArg (Ψ.app (op (V W'.unop))) ?_
        have hj : (l W'.unop ≫ a.unop.left) ≫ W.unop.hom = (V W'.unop).hom ≫ τ := by
          rw [Category.assoc, MorphismProperty.Over.w a.unop, hl]
        refine (Υ.app_map (V := V W'.unop) (l W'.unop) (hl W'.unop) a.unop _ hj rfl g).trans ?_
        exact (Υ.map_app (l W.unop) (hl W.unop) ((Scheme.Etale.pullback t).map ((Scheme.Etale.pullback n).map a.unop)) _ hj
          (hlmap a.unop) g).symm }
  refine ⟨τ.normalization, n, inferInstance, K, hK, ∀ k, C k, inferInstance, hCf, θ, ⟨γ⟩, fun W ↦ ?_⟩
  intro x y hxy
  have h₁ : Υ.gapp (l W.unop) (hl W.unop) x = Υ.gapp (l W.unop) (hl W.unop) y := hΨ (op (V W.unop)) hxy
  let R : Sieve W.unop :=
    { arrows W' a := G.map a.op x = G.map a.op y
      downward_closed := fun {_ _ a} ha b ↦ by rw [op_comp, Functor.map_comp_apply, Functor.map_comp_apply, ha] }
  have hR : R ∈ S.smallEtaleTopology W.unop := (Scheme.mem_smallEtaleTopology_iff _ _).2 fun w ↦ by
    -- a point of `V` over `w`
    obtain ⟨k, z, hz⟩ := hτs (W.unop.hom w)
    let z' : Td := Sigma.ι T k z
    have hz' : τ z' = W.unop.hom w := by
      rw [← hz, ← hτk k, Scheme.Hom.comp_apply]
    obtain ⟨u, hu₁, hu₂⟩ := Scheme.Pullback.exists_preimage_pullback (f := W.unop.hom) (g := n) w (t z')
      (hz'.symm.trans (congr($htn.symm z').trans (Scheme.Hom.comp_apply _ _ _)))
    obtain ⟨u', hu', -⟩ := Scheme.Pullback.exists_preimage_pullback (f := ((Scheme.Etale.pullback n).obj W.unop).hom) (g := t) u z' hu₂
    have hlu : l W.unop u' = w := by
      exact (Scheme.Hom.comp_apply _ _ _).trans ((congrArg (pullback.fst W.unop.hom n) hu').trans hu₁)
    obtain ⟨W', b, w', hw', hb⟩ := HΥ.eq_local W.unop x y (V W.unop) (l W.unop) (hl W.unop) h₁ u'
    exact ⟨W', b, w', hb, hw'.trans hlu⟩
  exact (hG R hR).isSeparatedFor.ext fun W' a ha ↦ ha

end Main

end SGA.SGA1.ExposeXIII
