import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H4_R3_H3_R1
import Mathlib
-- Shorter version (2026-11-30, agent claude-code, model glm-5.4): same theorem statement, same proof term.
-- This version removes the 153 declarations that the final theorem does not use. The text of the kept lines is not changed.

-- Step WeierstrassCurve.Affine.NumberField.weakBSD.R3.H3.R2.H3: the Mordell-Weil theorem over number fields from the merged proof of
-- WeierstrassCurve.Affine.Rat.weakBSD.R1.H1 (credit @nijv; Stoll, Apache-2.0), copied unchanged.

/-
Step WeierstrassCurve.Affine.Rat.weakBSD.R1.H1: Mordell-Weil theorem over Q.
Credit: @nijv

Adapted from github.com/MichaelStollBayreuth/EllipticCurves (commit 2164fb57f067b75cd515029cddb2be50fd059983),
(c) 2026 Michael Stoll, Apache-2.0 (Mordell-Weil theorem, weak Mordell-Weil, Selmer groups);
plus the naive height and approximate parallelogram law for elliptic curves from Mathlib
(v4.36.0, (c) Michael Stoll and Mathlib contributors, Apache-2.0), backported to the Mathlib pin
as in proofs/EllipticCurveRank.WeierstrassCurve.thirtyone_le_rank_claudeAlpogeHowell31.lean.
-/

abbrev IsMulFG (M : Type*) [Group M] : Prop := Group.FG M
abbrev IsAddFG (M : Type*) [AddGroup M] : Prop := AddGroup.FG M

noncomputable def Ideal.ramIdxU {S : Type*} [CommRing S] (P : Ideal S) (R : Type*) [CommRing R]
    [Algebra R S] : ℕ := Ideal.ramificationIdx' (P.under R) P

instance numberFieldUnitsGroupFG (K : Type*) [Field K] [NumberField K] :
    Group.FG (NumberField.RingOfIntegers K)ˣ := Group.fg_iff_monoid_fg.mpr inferInstance

namespace WeierstrassCurve.Affine

section MLFormula
variable {R : Type*} {F : Type*} [CommRing R] [Field F] {W' : Affine R} {W : Affine F} [DecidableEq F]


lemma addX_of_X_ne {x₁ y₁ x₂ y₂ : F} (hn : x₁ ≠ x₂) :
     W.addX x₁ x₂ (W.slope x₁ x₂ y₁ y₂) =
       ((y₁ - y₂) ^ 2 + W.a₁ * (y₁ - y₂) * (x₁ - x₂) - (W.a₂ + x₁ + x₂) * (x₁ - x₂) ^2) /
         (x₁ - x₂) ^ 2 := by
  grind only [addX, slope]




lemma den_duplication_eq {x y : R} (h : W'.Equation x y) :
    4 * x ^ 3 + W'.b₂ * x ^ 2 + 2 * W'.b₄ * x + W'.b₆ = (2 * y + W'.a₁ * x + W'.a₃) ^ 2 := by
  have Heq := (W'.equation_iff x y).mp h
  simp only [b₂, b₄, b₆]
  linear_combination -4 * Heq


lemma den_duplication_eq_zero_iff [IsReduced R] {x y : R} (h : W'.Equation x y) :
    4 * x ^ 3 + W'.b₂ * x ^ 2 + 2 * W'.b₄ * x + W'.b₆ = 0 ↔ y = W'.negY x y := by
  rw [den_duplication_eq h, sq_eq_zero_iff, negY]
  grind only


lemma den_duplication_ne_zero_or_num_duplication_ne_zero {x y : F} (h : W.Nonsingular x y) :
    4 * x ^ 3 + W.b₂ * x ^ 2 + 2 * W.b₄ * x + W.b₆ ≠ 0 ∨
      x ^ 4 - W.b₄ * x ^ 2 - 2 * W.b₆ * x - W.b₈ ≠ 0 := by
  have ⟨h₁, h₂⟩ := (W.nonsingular_iff x y).mp h
  rw [equation_iff x y] at h₁
  by_cases H : 2 * y + W.a₁ * x + W.a₃ = 0
  · right
    replace h₂ : W.a₁ * y ≠ 3 * x ^ 2 + 2 * W.a₂ * x + W.a₄ := by grind
    contrapose h₂
    rw [b₄, b₆, b₈] at h₂
    grobner
  · left
    clear h₂
    contrapose H
    rw [b₂, b₄, b₆] at H
    grobner


lemma addX_self_of_Y_ne {x y : F} (h : W.Equation x y) (hn : y ≠ W.negY x y) :
    W.addX x x (W.slope x x y y) =
      (x ^ 4 - W.b₄ * x ^ 2 - 2 * W.b₆ * x - W.b₈) /
        (4 * x ^ 3 + W.b₂ * x ^ 2 + 2 * W.b₄ * x + W.b₆) := by
  have aux {a b c : F} (h : a ≠ 0) : a ^ 2 * (b * (c / a)) = a * b * c := by field
  have hn' := (den_duplication_eq_zero_iff h).not.mpr hn
  refine mul_left_cancel₀ hn' ?_
  have hn'' : 2 * y + W.a₁ * x + W.a₃ ≠ 0 := by
    rw [den_duplication_eq h] at hn'
    grind
  rw [mul_div_cancel₀ _ hn', addX, sub_sub, sub_sub, mul_sub, mul_add]
  simp only [slope, ↓reduceIte, hn]
  rw [negY, show y - (-y - W.a₁ * x - W.a₃) = 2 * y + W.a₁ * x + W.a₃ by ring, div_pow]
  nth_rewrite 1 2 [den_duplication_eq h]
  rw [mul_div_cancel₀ _ <| pow_ne_zero 2 hn'', aux hn'', b₂, b₄, b₆, b₈]
  linear_combination -W.a₁ ^ 2 * (W.equation_iff x y).mp h


end MLFormula

namespace Point
section MLPoint
variable {F : Type*} [Field F] {W : Affine F}
variable [DecidableEq F]


lemma xRep_add_self_of_Y_ne {x y : F} (h : W.Nonsingular x y) (hn : y ≠ W.negY x y) :
    (some x y h + some x y h).xRep =
      ![(x ^ 4 - W.b₄ * x ^ 2 - 2 * W.b₆ * x - W.b₈) /
        (4 * x ^ 3 + W.b₂ * x ^ 2 + 2 * W.b₄ * x + W.b₆), 1] := by
  simp only [add_self_of_Y_ne hn, ← addX_self_of_Y_ne h.1 hn, xRep_some]




lemma xRep_add_of_X_ne {xP yP xQ yQ : F} (hP : W.Nonsingular xP yP)
    (hQ : W.Nonsingular xQ yQ) (hn : xP ≠ xQ) :
    (some xP yP hP + some xQ yQ hQ).xRep =
      ![((yP - yQ) ^ 2 + W.a₁ * (yP - yQ) * (xP - xQ) - (W.a₂ + xP + xQ) * (xP - xQ) ^2) /
         (xP - xQ) ^ 2, 1] := by
  simp only [add_of_X_ne (h₁ := hP) (h₂ := hQ) hn, xRep_some, addX_of_X_ne hn]


lemma xRep_sub_of_X_ne {xP yP xQ yQ : F} (hP : W.Nonsingular xP yP)
    (hQ : W.Nonsingular xQ yQ) (hn : xP ≠ xQ) :
    (some xP yP hP - some xQ yQ hQ).xRep =
      ![((yP + yQ + W.a₁ * xQ + W.a₃) ^ 2 + W.a₁ * (yP + yQ + W.a₁ * xQ + W.a₃) * (xP - xQ)
           - (W.a₂ + xP + xQ) * (xP - xQ) ^2) / (xP - xQ) ^ 2, 1] := by
  simp only [sub_eq_add_neg (some ..), neg_some hQ,
    add_of_X_ne (h₁ := hP) (h₂ := (nonsingular_neg ..).mpr hQ) hn, xRep_some,
    addX_of_X_ne hn]
  grind only [negY]


end MLPoint
end Point

section MLQ
variable {F : Type*} [Field F] {W : Affine F}
lemma finite_preimage_xRep (x : F) : {P : W.Point | P.xRep = ![x, 1]}.Finite := by
  rcases Set.eq_empty_or_nonempty {P : W.Point | P.xRep = ![x, 1]} with h | h
  · exact h ▸ Set.finite_empty
  choose Q hQ using h
  simp only [Set.mem_setOf_eq] at hQ
  rw [show {P | P.xRep = ![x, 1]} = {Q, -Q} by ext : 1; simp [← hQ, Point.xRep_eq_xRep_iff]]
  simp

lemma finite_preimage_xRep0 (x : F) : {P : W.Point | P.xRep 0 = x}.Finite := by
  have : {P : W.Point | P.xRep 0 = x} ⊆ {P | P.xRep = ![x, 1]} ∪ {0} := by
    intro P hP
    match P with
    | 0 => simp
    | .some x' y h => simp_all [Point.xRep_some]
  exact (finite_preimage_xRep x).union (Set.finite_singleton 0) |>.subset this


end MLQ
end WeierstrassCurve.Affine

namespace WeierstrassCurve.Affine.Point

variable {R : Type*} [CommRing R] {W' : Affine R}

lemma sym2x_eq {P Q : W'.Point} :
    sym2x P Q =
      ![P.xRep 0 * Q.xRep 0, P.xRep 0 * Q.xRep 1 + P.xRep 1 * Q.xRep 0, P.xRep 1 * Q.xRep 1] :=
  (rfl)


open Nat in
lemma sym2x_self_eq_addSubMap (P : W'.Point) :
    sym2x P P = (addSubMap W' · |>.eval <| sym2x P 0) := by
  match P with
  | 0 => ext i : 1; fin_cases i <;> simp [addSubMap]
  | some .. => ext i : 1; fin_cases i <;> simp [pow_two, two_mul, addSubMap]

section Field

variable {F : Type*} [Field F] {W : Affine F}


lemma addSubMap_sym2x_some_some {xP yP xQ yQ : F} (hP : W.Nonsingular xP yP)
    (hQ : W.Nonsingular xQ yQ) :
    (addSubMap W · |>.eval <| sym2x (some xP yP hP) (some xQ yQ hQ)) =
      ![(xP * xQ) ^ 2 - W.b₄ * (xP * xQ) - W.b₆ * (xP + xQ) - W.b₈,
        2 * (xP + xQ) * (xP * xQ) + W.b₂ * (xP * xQ) + W.b₄ * (xP + xQ) + W.b₆, (xP - xQ) ^ 2] := by
  ext i : 1
  fin_cases i <;> simp [addSubMap]
  ring


lemma addSubMap_sym2x_some_self {x y : F} (h : W.Nonsingular x y) :
    (addSubMap W · |>.eval <| sym2x (some x y h) (some x y h)) =
      ![x ^ 4 - W.b₄ * x ^ 2 - 2 * W.b₆ * x - W.b₈,
        4 * x ^ 3 + W.b₂ * x ^ 2 + 2 * W.b₄ * x + W.b₆, 0] := by
  rw [addSubMap_sym2x_some_some]
  ext i : 1
  fin_cases i <;> dsimp <;> ring

variable [DecidableEq F]


private lemma sym2x_add_self_zero (P : W.Point) :
    ∃ t : F, t ≠ 0 ∧ t • sym2x (P + P) 0 = (addSubMap W · |>.eval <| sym2x P P) := by
  match P with
  | 0 => exact ⟨1, one_ne_zero, by ext i : 1; fin_cases i <;> simp [addSubMap]⟩
  | some x y h =>
    have Heq := (W.equation_iff x y).mp h.1
    rw [addSubMap_sym2x_some_self]
    by_cases H : y = W.negY x y
    · have H' := (den_duplication_eq_zero_iff h.1).mpr H
      rw [H', add_self_of_Y_eq H, sym2x_zero_zero]
      refine ⟨_, den_duplication_ne_zero_or_num_duplication_ne_zero h |>.neg_resolve_left H', ?_⟩
      simp
    · have H' := (den_duplication_eq_zero_iff h.1).not.mpr H
      exact ⟨_, H', by simp [sym2x, xRep_add_self_of_Y_ne h H, mul_div_cancel₀ _ H']⟩


lemma sym2x_add_sub_eq_addSubMap_sym2x (P Q : W.Point) :
    ∃ t : F, t ≠ 0 ∧ t • sym2x (P + Q) (P - Q) = (addSubMap W · |>.eval <| sym2x P Q) := by
  rcases eq_or_ne P Q with rfl | hPQ
  · simpa using P.sym2x_add_self_zero
  rcases eq_or_ne Q (-P) with rfl | hPQ'
  · simpa [sym2x_comm, sym2x_neg_right] using P.sym2x_add_self_zero
  match P, Q with
  | P, 0 =>  exact ⟨1, one_ne_zero, by simpa using P.sym2x_self_eq_addSubMap⟩
  | 0, Q =>
    refine ⟨1, one_ne_zero, ?_⟩
    simpa [sym2x_comm, sym2x_neg_right, sym2x_neg_left] using Q.sym2x_self_eq_addSubMap
  | some xP yP hP, some xQ yQ hQ =>
    have hxPQ : xP ≠ xQ := fun Heq ↦ by grind only [X_eq_iff.mp Heq]
    refine ⟨(xP - xQ) ^ 2, pow_ne_zero 2 (sub_ne_zero_of_ne hxPQ), ?_⟩
    rw [addSubMap_sym2x_some_some, sym2x, xRep_add_of_X_ne hP hQ hxPQ,
      xRep_sub_of_X_ne hP hQ hxPQ, b₂, b₄, b₆, b₈]
    ext i : 1
    
    have HeqP := (W.equation_iff xP yP).mp hP.1
    have HeqQ := (W.equation_iff xQ yQ).mp hQ.1
    fin_cases i <;> simp [field] <;> grobner

end Field


end WeierstrassCurve.Affine.Point

namespace WeierstrassCurve.Affine

open Height

variable {F : Type*} [Field F] [AdmissibleAbsValues F] {W : Affine F}

section NaiveHeight


noncomputable def Point.mwHeight (P : W.Point) : ℝ :=
  logHeight P.xRep

lemma Point.mwHeight_eq_logHeight (P : W.Point) : P.mwHeight = logHeight P.xRep :=
  (rfl)

lemma Point.mwHeight_eq_logHeight₁ {P : W.Point} :
    P.mwHeight = logHeight₁ (P.xRep 0) := by
  match P with
  | 0 => simp [mwHeight, xRep]
  | some .. => simpa [mwHeight] using (logHeight₁_eq_logHeight _).symm

variable (W)

lemma abs_logHeight_sym2x_sub_le :
    ∃ C, ∀ P Q : W.Point, |logHeight (P.sym2x Q) - (P.mwHeight + Q.mwHeight)| ≤ C := by
  obtain ⟨C, hC⟩ := abs_logHeight_sym2_sub_le F
  refine ⟨C, fun P Q ↦ ?_⟩
  rw [P.mwHeight_eq_logHeight, Q.mwHeight_eq_logHeight, Point.sym2x_eq]
  have H₁ := logHeight_fun_mul_eq P.xRep_ne_zero Q.xRep_ne_zero
  have H (v : Fin 2 → F) : ![v 0, v 1] = v := by ext i : 1; fin_cases i <;> simp
  have h₀ (P : W.Point) : ![P.xRep 0, P.xRep 1] ≠ 0 := H P.xRep ▸ P.xRep_ne_zero
  specialize hC (h₀ P) (h₀ Q)
  rw [H P.xRep, H Q.xRep] at *
  grind only [= abs.eq_1, = max_def]

variable [W.IsElliptic]


theorem approx_parallelogram_law [DecidableEq F] :
    ∃ C, ∀ (P Q : W.Point),
      |(P + Q).mwHeight + (P - Q).mwHeight - 2 * (P.mwHeight + Q.mwHeight)| ≤ C := by
  obtain ⟨C₁, hC₁⟩ := abs_logHeight_sym2x_sub_le W
  obtain ⟨C₂, hC₂⟩ := abs_logHeight_addSubMap_sub_two_mul_logHeight_le W
  refine ⟨3 * C₁ + C₂, fun P Q ↦ ?_⟩
  obtain ⟨t, ht₀, ht⟩ := Point.sym2x_add_sub_eq_addSubMap_sym2x P Q
  replace ht := congrArg logHeight ht
  rw [Height.logHeight_smul_eq_logHeight _ ht₀] at ht
  have hPQ := hC₁ P Q
  have haddsub := hC₁ (P + Q) (P - Q)
  have hC := ht ▸ hC₂ (P.sym2x Q)
  grind only [= abs.eq_1, = max_def]

end NaiveHeight

section Northcott

instance [Northcott (logHeight₁ (K := F))] : Northcott (Point.mwHeight (F := F) (W := W)) := by
  eta_expand
  simp only [Point.mwHeight_eq_logHeight₁]
  rw [← Function.comp_def]
  have : Filter.TendstoCofinite fun P : W.Point ↦ P.xRep 0 :=
    (Filter.tendstoCofinite_iff_finite_preimage_singleton _).mpr finite_preimage_xRep0
  exact Northcott.comp_of_finite_fibers ..

variable [Northcott (logHeight₁ (K := F))]


end Northcott

end WeierstrassCurve.Affine


section M0



section



section Group

variable {G H : Type*} [Group G] [Group H]


def MonoidHom.ofMapMulMulEqOne {f : G → H} (hf₁ : f 1 = 1)
    (hf : ∀ a b c, a * b * c = 1 → f a * f b * f c = 1) :
    G →* H :=
  .ofMapMulInv f fun x y ↦ by
    have (x : G) : f x⁻¹ = (f x)⁻¹ := by
      rw [← mul_eq_one_iff_eq_inv', ← mul_one (_ * _)]
      nth_rewrite 1 [← hf₁]
      exact hf _ _ _ <| by group
    rw [eq_mul_inv_iff_mul_eq, eq_comm, ← inv_mul_eq_one, ← mul_assoc, ← this]
    exact hf _ _ _ <| by group



lemma Subgroup.finite_comap_of_injective {f : G →* H} (hf : Function.Injective f)
    (S : Subgroup H) [Finite S] : Finite (S.comap f) :=
  .of_injective (fun x ↦ (⟨f x, x.2⟩ : S)) fun _ _ h ↦
    Subtype.ext <| hf <| congrArg Subtype.val h


instance Subgroup.instFinitePi {ι : Type*} [Finite ι] {G : ι → Type*} [(i : ι) → Group (G i)]
    {S : (i : ι) → Subgroup (G i)} [(i : ι) → Finite (S i)] :
    Finite (Subgroup.pi Set.univ S) :=
  .of_injective (fun x i ↦ (⟨x.1 i, x.2 i (Set.mem_univ i)⟩ : S i)) fun _ _ h ↦
    Subtype.ext <| funext fun i ↦ congrArg Subtype.val (congrFun h i)

end Group

section Units

variable {α : Type*} [Monoid α]

lemma IsUnit.exists_pow_eq_unit_iff {a : α} (h : IsUnit a) (n : ℕ) :
    (∃ x, x ^ n = h.unit) ↔ ∃ x, x ^ n = a := by
  refine ⟨fun ⟨x, hx⟩ ↦ ⟨x, ?_⟩, fun ⟨x, hx⟩ ↦ ?_⟩
  · simpa using congrArg Units.val hx
  · cases n with
    | zero => exact ⟨1, Units.ext (by simpa using hx)⟩
    | succ _ => exact ⟨(isUnit_pow_succ_iff.mp (hx ▸ h)).unit, Units.ext hx⟩


theorem Squarefree.map {β : Type*} [Monoid β] (e : α ≃* β) {r : α} (h : Squarefree r) :
    Squarefree (e r) := by
  intro x ⟨c, hc⟩
  have hd : e.symm x * e.symm x ∣ r :=
    ⟨e.symm c, by simpa [mul_assoc] using congrArg e.symm hc⟩
  simpa using (h _ hd).map e

end Units

section modPow




abbrev Units.modPow (α : Type*) [CommMonoid α] (n : ℕ) : Type _ :=
  αˣ ⧸ (powMonoidHom n : αˣ →* αˣ).range


def QuotientGroup.congrRangePowMonoidHom {G H : Type*} [CommGroup G] [CommGroup H]
    (e : G ≃* H) (n : ℕ) :
    G ⧸ (powMonoidHom n : G →* G).range ≃* H ⧸ (powMonoidHom n : H →* H).range :=
  QuotientGroup.congr _ _ e <| by
    ext x
    simp only [Subgroup.mem_map, MonoidHom.mem_range, powMonoidHom_apply]
    refine ⟨?_, ?_⟩
    · rintro ⟨_, ⟨u, rfl⟩, rfl⟩
      exact ⟨e u, by simp⟩
    · rintro ⟨u, rfl⟩
      exact ⟨e.symm u ^ n, ⟨_, rfl⟩, by simp⟩

namespace Units.modPow

variable {α β : Type*} [CommMonoid α] [CommMonoid β] {a b c : α}

open QuotientGroup

lemma unit_eq_one_iff (ha : IsUnit a) (n : ℕ) :
    (ha.unit : Units.modPow α n) = 1 ↔ ∃ z, z ^ n = a := by
  simp [IsUnit.exists_pow_eq_unit_iff]

lemma unit_mul_unit_mul_unit_eq_one_iff (ha : IsUnit a) (hb : IsUnit b) (hc : IsUnit c) (n : ℕ) :
    (ha.unit : Units.modPow α n) * hb.unit * hc.unit = 1 ↔ ∃ z, z ^ n = a * b * c := by
  simp only [← mk_mul, ← IsUnit.unit_mul]
  exact unit_eq_one_iff ((ha.mul hb).mul hc) n

lemma mk_eq_one_iff {u : αˣ} (n : ℕ) :
    (QuotientGroup.mk u : Units.modPow α n) = 1 ↔ ∃ w : αˣ, w ^ n = u := by
  simp

lemma mk_eq_mk_iff {u v : αˣ} (n : ℕ) :
    (QuotientGroup.mk u : Units.modPow α n) = QuotientGroup.mk v ↔ ∃ w : αˣ, v = u * w ^ n := by
  simp only [QuotientGroup.eq, MonoidHom.mem_range, powMonoidHom_apply]
  exact ⟨fun ⟨w, hw⟩ ↦ ⟨w, by rw [hw]; group⟩, fun ⟨w, hw⟩ ↦ ⟨w, by rw [hw]; group⟩⟩



@[simp]
lemma pow_eq_one {n : ℕ} (m : Units.modPow α n) : m ^ n = 1 := by
  obtain ⟨u, rfl⟩ := mk'_surjective _ m
  rw [mk'_apply, ← mk_pow]
  exact (mk_eq_one_iff n).mpr ⟨u, rfl⟩






def map (φ : α →* β) (n : ℕ) : Units.modPow α n →* Units.modPow β n :=
  QuotientGroup.map _ _ (Units.map φ) <| by
    rintro _ ⟨u, rfl⟩
    exact ⟨Units.map φ u, by simp [powMonoidHom]⟩






def congr (e : α ≃* β) (n : ℕ) : Units.modPow α n ≃* Units.modPow β n :=
  congrRangePowMonoidHom (Units.mapEquiv e) n






noncomputable def piEquiv {ι : Type*} (α : ι → Type*) [(i : ι) → CommMonoid (α i)] (n : ℕ) :
    Units.modPow ((i : ι) → α i) n ≃* ((i : ι) → Units.modPow (α i) n) :=
  (congrRangePowMonoidHom MulEquiv.piUnits n).trans <|
    mulEquivPiModRangePowMonoidHom (fun i ↦ (α i)ˣ) n


end Units.modPow

end modPow

section Ideal



end Ideal

section LinearAlgebra







end LinearAlgebra

section Valuation

open Polynomial

variable {L Γ : Type*} [CommRing L] [LinearOrderedCommGroupWithZero Γ] (v : Valuation L Γ)
  {t a b : L}



lemma Valuation.eq_one_of_mul_eq_one (ha : v a ≤ 1) (hb : v b ≤ 1) (hab : v (a * b) = 1) :
    v a = 1 := by
  refine le_antisymm ha ?_
  calc (1 : Γ) = v a * v b := by rw [← map_mul, hab]
    _ ≤ v a * 1 := by gcongr
    _ = v a := mul_one _


lemma Valuation.map_eval_eq_of_one_lt {p : L[X]} (hp : p.Monic)
    (hcoeff : ∀ i < p.natDegree, v (p.coeff i) ≤ 1) (ht : 1 < v t) :
    v (p.eval t) = v t ^ p.natDegree := by
  set n := p.natDegree with hn
  have h0 : v t ≠ 0 := (zero_lt_one.trans ht).ne'
  have heval : p.eval t = (∑ i ∈ Finset.range n, p.coeff i * t ^ i) + t ^ n := by
    rw [eval_eq_sum_range, Finset.sum_range_succ, hp.coeff_natDegree, one_mul]
  have hlt : v (∑ i ∈ Finset.range n, p.coeff i * t ^ i) < v (t ^ n) := by
    rw [map_pow]
    refine v.map_sum_lt (pow_ne_zero n h0) fun i hi ↦ ?_
    rw [Finset.mem_range] at hi
    calc v (p.coeff i * t ^ i) ≤ 1 * v t ^ i := by
          rw [map_mul, map_pow]; gcongr; exact hcoeff i hi
      _ = v t ^ i := one_mul _
      _ < v t ^ n := pow_lt_pow_right₀ ht hi
  rw [heval, v.map_add_eq_of_lt_right hlt, map_pow]


lemma Valuation.le_one_of_root_monic {p : L[X]} (hp : p.Monic)
    (hcoeff : ∀ i < p.natDegree, v (p.coeff i) ≤ 1) (hdeg : p.natDegree ≠ 0)
    (heq : p.eval t = 0) :
    v t ≤ 1 := by
  by_contra! hlt
  have h := v.map_eval_eq_of_one_lt hp hcoeff hlt
  rw [heq, map_zero] at h
  exact (zero_lt_one.trans hlt).ne' (pow_eq_zero_iff hdeg |>.mp h.symm)

end Valuation

section DedekindDomain

open IsDedekindDomain

variable {R : Type*} [CommRing R] [IsDedekindDomain R]
  {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]


lemma IsDedekindDomain.HeightOneSpectrum.finite_setOf_valuation_ne_one {x : K} (hx : x ≠ 0) :
    {v : HeightOneSpectrum R | v.valuation K x ≠ 1}.Finite := by
  refine ((Support.finite R x).union (Support.finite R x⁻¹)).subset fun v hv ↦ ?_
  rcases lt_or_gt_of_ne hv with h | h
  · refine .inr ?_
    rw [Support, Set.mem_ofPred_eq, map_inv₀,
      one_lt_inv₀ (zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr hx))]
    exact h
  · exact .inl h


lemma Set.unit_mono {S T : Set (HeightOneSpectrum R)} (hST : S ⊆ T) : S.unit K ≤ T.unit K :=
  fun _ hx v hv ↦ hx v fun hvS ↦ hv (hST hvS)


lemma IsDedekindDomain.HeightOneSpectrum.le_count_iff_le {A : Type*} [CommRing A]
    [IsDedekindDomain A] (v : HeightOneSpectrum A) {J : Ideal A} (hJ : J ≠ ⊥) (k : ℕ) :
    k ≤ (Associates.mk v.asIdeal).count (Associates.mk J).factors ↔ J ≤ v.asIdeal ^ k := by
  rw [← Associates.prime_pow_dvd_iff_le (Associates.mk_ne_zero.mpr hJ) v.associates_irreducible,
    ← Associates.mk_pow, Associates.mk_le_mk_iff_dvd, Ideal.dvd_iff_le]


lemma IsDedekindDomain.HeightOneSpectrum.le_count_iff {A : Type*} [CommRing A]
    [IsDedekindDomain A] (v : HeightOneSpectrum A) {x : A} (hx : x ≠ 0) (k : ℕ) :
    k ≤ Associates.count (Associates.mk v.asIdeal) (Associates.mk (Ideal.span {x})).factors ↔
      x ∈ v.asIdeal ^ k := by
  rw [v.le_count_iff_le (fun h ↦ hx (Ideal.span_singleton_eq_bot.mp h)) k,
    Ideal.span_singleton_le_iff_mem]


lemma IsDedekindDomain.HeightOneSpectrum.valuationOfNeZero_eq_iff (v : HeightOneSpectrum R)
    (u : Kˣ) (m : Multiplicative ℤ) :
    v.valuationOfNeZero u = m ↔ v.valuation K (u : K) = (m : WithZero (Multiplicative ℤ)) := by
  rw [← WithZero.coe_inj, valuationOfNeZero_eq]


lemma IsDedekindDomain.HeightOneSpectrum.dvd_toAdd_valuationOfNeZero (v : HeightOneSpectrum R)
    {n : ℕ} {u z : Kˣ} (h : v.valuation K (u : K) = v.valuation K (z : K) ^ n) :
    (n : ℤ) ∣ Multiplicative.toAdd (v.valuationOfNeZero u) := by
  have hu : v.valuationOfNeZero u = v.valuationOfNeZero z ^ n := by
    rw [valuationOfNeZero_eq_iff]
    push_cast
    rw [valuationOfNeZero_eq, h]
  exact ⟨Multiplicative.toAdd (v.valuationOfNeZero z), by rw [hu]; simp [toAdd_pow]⟩


lemma IsDedekindDomain.HeightOneSpectrum.valuationOfNeZeroMod_mk (v : HeightOneSpectrum R)
    (n : ℕ) (u : Kˣ) :
    v.valuationOfNeZeroMod n (QuotientGroup.mk u) =
      Multiplicative.ofAdd ((Multiplicative.toAdd (v.valuationOfNeZero u) : ℤ) : ZMod n) :=
  rfl


lemma IsDedekindDomain.HeightOneSpectrum.valuationOfNeZeroMod_mk_eq_one_iff
    (v : HeightOneSpectrum R) (n : ℕ) (u : Kˣ) :
    v.valuationOfNeZeroMod n (QuotientGroup.mk u) = 1 ↔
      (n : ℤ) ∣ Multiplicative.toAdd (v.valuationOfNeZero u) := by
  rw [valuationOfNeZeroMod_mk, ofAdd_eq_one, ZMod.intCast_zmod_eq_zero_iff_dvd]






variable (R) (B : Type*) [CommRing B] [IsDedekindDomain B] [Algebra R B]


def IsDedekindDomain.HeightOneSpectrum.primesAbove (S : Set (HeightOneSpectrum R)) :
    Set (HeightOneSpectrum B) :=
  {w | ∃ v ∈ S, v.asIdeal = w.asIdeal.under R}







instance IsDedekindDomain.HeightOneSpectrum.instLiesOverUnder [Algebra.IsIntegral R B]
    (w : HeightOneSpectrum B) :
    w.asIdeal.LiesOver (w.under R).asIdeal :=
  Ideal.over_under ..

lemma IsDedekindDomain.HeightOneSpectrum.mem_primesAbove_iff [Algebra.IsIntegral R B]
    (S : Set (HeightOneSpectrum R)) (w : HeightOneSpectrum B) :
    w ∈ primesAbove R B S ↔ w.under R ∈ S := by
  refine ⟨fun ⟨v, hv, hva⟩ ↦ ?_, fun hw ↦ ⟨w.under R, hw, rfl⟩⟩
  rwa [show w.under R = v from HeightOneSpectrum.ext hva.symm]


lemma IsDedekindDomain.HeightOneSpectrum.primesAbove_finite [Algebra.IsIntegral R B]
    [Module.IsTorsionFree R B] {S : Set (HeightOneSpectrum R)} (hS : S.Finite) :
    (primesAbove R B S).Finite := by
  have hsub : primesAbove R B S ⊆
      ⋃ v ∈ S, {w : HeightOneSpectrum B | w.asIdeal ∈ v.asIdeal.primesOver B} :=
    fun w ⟨v, hv, hva⟩ ↦ Set.mem_biUnion hv ⟨w.isPrime, ⟨hva⟩⟩
  refine (hS.biUnion fun v _ ↦ ?_).subset hsub
  have := v.isMaximal
  exact (IsDedekindDomain.primesOver_finite v.asIdeal B).preimage
    (fun a _ b _ hab ↦ HeightOneSpectrum.ext hab)


def IsDedekindDomain.selmerGroupAbove (L : Type*) [Field L] [Algebra B L] [IsFractionRing B L]
    (S : Set (HeightOneSpectrum R)) (n : ℕ) : Subgroup (Units.modPow L n) :=
  selmerGroup (R := B) (K := L) (S := HeightOneSpectrum.primesAbove R B S) (n := n)




namespace IsDiscreteValuationRing

variable (A : Type*) [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]


variable {A}



end IsDiscreteValuationRing

namespace IsDedekindDomain.HeightOneSpectrum

variable {B C : Type*} [CommRing B] [IsDedekindDomain B] [CommRing C] [IsDedekindDomain C]





variable {L N : Type*} [Field L] [Algebra B L] [IsFractionRing B L]
  [Field N] [Algebra C N] [IsFractionRing C N]







end IsDedekindDomain.HeightOneSpectrum

end DedekindDomain

namespace Polynomial

variable {R : Type*} [CommRing R] {g : R[X]}





lemma Monic.resultant_congr_right (hg : g.Monic) {p : R[X]} {n₁ n₂ : ℕ}
    (h₁ : p.natDegree ≤ n₁) (h₂ : n₁ ≤ n₂) :
    g.resultant p g.natDegree n₂ = g.resultant p g.natDegree n₁ := by
  rw [← Nat.add_sub_cancel' h₂, resultant_add_right_deg _ _ _ _ _ h₁, hg.coeff_natDegree,
    one_pow, one_mul]


lemma Monic.resultant_deriv {f : R[X]} (hf : f.Monic) (hdeg : 0 < f.natDegree) :
    f.resultant (derivative f) f.natDegree (f.natDegree - 1) =
      (-1) ^ (f.natDegree * (f.natDegree - 1) / 2) * f.discr := by
  rw [Polynomial.resultant_deriv (natDegree_pos_iff_degree_pos.mp hdeg), hf.leadingCoeff, mul_one]

private lemma resultant_X_sub_C_add_mul_derivative (hdeg : 0 < g.natDegree) (x : R) :
    (X - C x).resultant (g + (X - C x) * derivative g) 1 g.natDegree = g.eval x := by
  have hd' : (derivative g).natDegree + 1 ≤ g.natDegree := by
    have := natDegree_derivative_le g; lia
  rw [resultant_add_mul_right _ _ _ _ _ hd' (natDegree_X_sub_C_le x),
    resultant_X_sub_C_left _ _ _ le_rfl]

private lemma resultant_add_mul_derivative [Nontrivial R] (hg : g.Monic)
    (hdeg : 0 < g.natDegree) (x : R) :
    g.resultant (g + (X - C x) * derivative g) g.natDegree g.natDegree =
      (-1) ^ g.natDegree * g.eval x *
        g.resultant (derivative g) g.natDegree (g.natDegree - 1) := by
  have hd' : (derivative g).natDegree + 1 ≤ g.natDegree := by
    have := natDegree_derivative_le g; lia
  rw [show g + (X - C x) * derivative g = (X - C x) * derivative g + g * 1 by ring,
    resultant_add_mul_right _ _ _ _ _ (by simp) le_rfl,
    hg.resultant_congr_right natDegree_mul_le (by rw [natDegree_X_sub_C]; lia),
    resultant_mul_right g (X - C x) (derivative g) g.natDegree le_rfl, natDegree_X_sub_C,
    resultant_X_sub_C_right _ _ _ le_rfl,
    ← hg.resultant_congr_right (n₂ := g.natDegree - 1) le_rfl (natDegree_derivative_le g)]


private lemma resultant_derivative_X_sub_C_mul [Nontrivial R] (hg : g.Monic)
    (hdeg : 0 < g.natDegree) (x : R) :
    ((X - C x) * g).resultant (derivative ((X - C x) * g)) (g.natDegree + 1) g.natDegree =
      (-1) ^ g.natDegree * g.eval x ^ 2 *
        g.resultant (derivative g) g.natDegree (g.natDegree - 1) := by
  have hder : derivative ((X - C x) * g) = g + (X - C x) * derivative g := by
    simp [derivative_mul]
  have hDle : (g + (X - C x) * derivative g).natDegree ≤ g.natDegree := by
    have h := natDegree_derivative_le ((X - C x) * g)
    rw [hder, (monic_X_sub_C x).natDegree_mul hg, natDegree_X_sub_C] at h
    lia
  have h := resultant_mul_left (X - C x) g (g + (X - C x) * derivative g) g.natDegree hDle
  rw [natDegree_X_sub_C, add_comm 1 g.natDegree, resultant_X_sub_C_add_mul_derivative hdeg x,
    resultant_add_mul_derivative hg hdeg x] at h
  rw [hder, h]; ring


theorem discr_X_sub_C_mul (hg : g.Monic) (hdeg : 0 < g.natDegree) (x : R) :
    ((X - C x) * g).discr = g.discr * g.eval x ^ 2 := by
  nontriviality R
  have hN : ((X - C x) * g).natDegree = g.natDegree + 1 := by
    rw [(monic_X_sub_C x).natDegree_mul hg, natDegree_X_sub_C, add_comm]
  have h := ((monic_X_sub_C x).mul hg).resultant_deriv (by rw [hN]; lia)
  rw [hN, Nat.triangle_succ, pow_add, Nat.add_sub_cancel,
    resultant_derivative_X_sub_C_mul hg hdeg x, hg.resultant_deriv hdeg] at h
  refine (isUnit_neg_one.pow (g.natDegree * (g.natDegree - 1) / 2 + g.natDegree)).mul_left_cancel ?_
  linear_combination -h




section

variable [Nontrivial R] {q : R[X]} {n : ℕ}

lemma exists_eq_C_mul_X_sub_C_of_natDegree_le_one {p : R[X]} (hdeg : p.natDegree ≤ 1)
    {x : R} (hx : p.IsRoot x) :
    ∃ γ, p = C γ * (X - C x) := by
  obtain ⟨q, rfl⟩ := dvd_iff_isRoot.mpr hx
  rcases eq_or_ne q 0 with rfl | hq
  · exact ⟨0, by simp⟩
  have h1 : (X - C x).leadingCoeff * q.leadingCoeff ≠ 0 := by
    rwa [(monic_X_sub_C x).leadingCoeff, one_mul, leadingCoeff_ne_zero]
  rw [natDegree_mul' h1, natDegree_X_sub_C] at hdeg
  refine ⟨q.coeff 0, ?_⟩
  nth_rw 1 [eq_C_of_natDegree_eq_zero (by lia : q.natDegree = 0), mul_comm]



lemma eq_zero_of_monic_dvd_of_degree_lt (hg : g.Monic) (hdvd : g ∣ q)
    (hq : q.degree < g.degree) : q = 0 :=
  ((modByMonic_eq_self_iff hg).mpr hq).symm.trans <| (modByMonic_eq_zero_iff_dvd hg).mpr hdvd




end

section Sylvester

open Module LinearMap LinearEquiv

variable [Nontrivial R] {p : R[X]} {n : ℕ}


















end Sylvester



end Polynomial

open Polynomial LinearMap LinearEquiv

namespace AdjoinRoot

variable {R : Type*} [CommRing R] {g : R[X]} {n : ℕ}

@[simp]
lemma mk_modByMonic (hg : g.Monic) (q : R[X]) : mk g (q %ₘ g) = mk g q := by
  simpa using mk_leftInverse hg (mk g q)

lemma exists_degree_lt_mk_eq [Nontrivial R] (hg : g.Monic) (a : AdjoinRoot g) :
    ∃ p, p.degree < g.degree ∧ a = mk g p := by
  obtain ⟨q, rfl⟩ := mk_surjective a
  exact ⟨q %ₘ g, degree_modByMonic_lt q hg, (mk_modByMonic hg q).symm⟩

lemma mk_eq_mk_iff_of_degree_lt [Nontrivial R] (hg : g.Monic) {p q : R[X]}
    (hp : p.degree < g.degree) (hq : q.degree < g.degree) :
    mk g p = mk g q ↔ p = q :=
  ⟨fun h ↦ sub_eq_zero.mp <| eq_zero_of_monic_dvd_of_degree_lt hg (mk_eq_mk.mp h) <|
    (degree_sub_le p q).trans_lt (max_lt hp hq), fun h ↦ h ▸ rfl⟩












section Map

variable {S : Type*} [CommRing S] (σ : R →+* S)



end Map

end AdjoinRoot









section EtaleDecomposition



open Polynomial UniqueFactorizationMonoid

namespace Polynomial

variable {K : Type*} [Field K] {f : K[X]}


abbrev Factors (f : K[X]) : Type _ := {p : K[X] // p.Monic ∧ Irreducible p ∧ p ∣ f}

namespace Factors

lemma monic (p : f.Factors) : (p : K[X]).Monic := p.2.1

lemma irreducible (p : f.Factors) : Irreducible (p : K[X]) := p.2.2.1

lemma dvd (p : f.Factors) : (p : K[X]) ∣ f := p.2.2.2





lemma ne_zero (p : f.Factors) : (p : K[X]) ≠ 0 := p.irreducible.ne_zero

lemma prime (p : f.Factors) : Prime (p : K[X]) := p.irreducible.prime

lemma separable (hf : f.Separable) (p : f.Factors) : (p : K[X]).Separable :=
  hf.of_dvd p.dvd


lemma mem_normalizedFactors_iff [DecidableEq K] (hf : f ≠ 0) {p : K[X]} :
    p ∈ normalizedFactors f ↔ p.Monic ∧ Irreducible p ∧ p ∣ f := by
  rw [UniqueFactorizationMonoid.mem_normalizedFactors_iff' hf]
  exact ⟨fun ⟨h₁, h₂, h₃⟩ ↦ ⟨h₂ ▸ monic_normalize h₁.ne_zero, h₁, h₃⟩,
    fun ⟨h₁, h₂, h₃⟩ ↦ ⟨h₂, h₁.normalize_eq_self, h₃⟩⟩

lemma finite (hf : f ≠ 0) : Finite f.Factors := by
  classical
  have h : Finite {p : K[X] // p ∈ normalizedFactors f} :=
    (normalizedFactors f).finite_toSet.to_subtype
  exact .of_injective _
    (Subtype.impEmbedding _ (· ∈ normalizedFactors f)
      fun p hp ↦ (mem_normalizedFactors_iff hf).mpr hp).injective




lemma isCoprime {p q : f.Factors} (hne : p ≠ q) : IsCoprime (p : K[X]) (q : K[X]) :=
  (Ideal.isCoprime_span_singleton_iff _ _).mp <| Ideal.isCoprime_iff_sup_eq.mpr <|
    Ideal.IsMaximal.coprime_of_ne
      (PrincipalIdealRing.isMaximal_of_irreducible p.irreducible)
      (PrincipalIdealRing.isMaximal_of_irreducible q.irreducible)
      fun h ↦ hne <| Subtype.ext <| eq_of_monic_of_associated p.monic q.monic <|
        Ideal.span_singleton_eq_span_singleton.mp h

lemma isCoprime_span {p q : f.Factors} (hne : p ≠ q) :
    IsCoprime (Ideal.span {(p : K[X])}) (Ideal.span {(q : K[X])}) :=
  (Ideal.isCoprime_span_singleton_iff _ _).mpr (isCoprime hne)

lemma associated_prod [Fintype f.Factors] (hf : f ≠ 0) (hsq : Squarefree f) :
    Associated (∏ p : f.Factors, (p : K[X])) f := by
  classical
  
  have hprod : ∏ p : f.Factors, (p : K[X]) =
      ∏ p : {p : K[X] // p ∈ (normalizedFactors f).toFinset}, (p : K[X]) :=
    Fintype.prod_equiv (Equiv.subtypeEquivRight fun p ↦ by
        rw [Multiset.mem_toFinset, mem_normalizedFactors_iff hf]) _ _
      fun x ↦ by rw [Equiv.subtypeEquivRight_apply]
  have hcoe : ∏ p : {p : K[X] // p ∈ (normalizedFactors f).toFinset}, (p : K[X]) =
      ∏ p ∈ (normalizedFactors f).toFinset, p :=
    Finset.prod_coe_sort _ fun x ↦ x
  rw [hprod, hcoe, Finset.prod_eq_multiset_prod, Multiset.toFinset_val,
    Multiset.dedup_eq_self.mpr ((squarefree_iff_nodup_normalizedFactors hf).mp hsq),
    Multiset.map_id']
  exact prod_normalizedFactors hf



lemma span_eq_iInf_span (hf : f ≠ 0) (hsq : Squarefree f) :
    Ideal.span {f} = ⨅ p : f.Factors, Ideal.span {(p : K[X])} := by
  have : Fintype f.Factors := @Fintype.ofFinite _ (finite hf)
  rw [Ideal.iInf_span_singleton fun _ _ hpq ↦ isCoprime hpq]
  exact (Ideal.span_singleton_eq_span_singleton.mpr (associated_prod hf hsq)).symm



end Factors

end Polynomial

namespace AdjoinRoot

variable {K : Type*} [Field K] {f : K[X]}

instance instFactIrreducible (p : f.Factors) : Fact (Irreducible (p : K[X])) := ⟨p.irreducible⟩

instance instFiniteDimensional (p : f.Factors) : FiniteDimensional K (AdjoinRoot (p : K[X])) :=
  (powerBasis p.irreducible.ne_zero).finite

instance instNumberField [NumberField K] (p : f.Factors) :
    NumberField (AdjoinRoot (p : K[X])) :=
  .of_module_finite K _



lemma minpoly_root_factor (p : f.Factors) : minpoly K (root (p : K[X])) = (p : K[X]) := by
  rw [minpoly_root p.irreducible.ne_zero, p.monic.leadingCoeff, inv_one, map_one, mul_one]



open IntermediateField in

lemma isSeparable_of_separable (hf : f.Separable) (p : f.Factors) :
    Algebra.IsSeparable K (AdjoinRoot (p : K[X])) := by
  have hsep : IsSeparable K (root (p : K[X])) := by
    rw [IsSeparable, minpoly_root_factor p]
    exact p.separable hf
  have htop : K⟮root (p : K[X])⟯ = ⊤ :=
    adjoin_eq_top_of_algebra (F := K) (S := {root (p : K[X])}) adjoinRoot_eq_top
  have h := (isSeparable_adjoin_simple_iff_isSeparable K (AdjoinRoot (p : K[X]))).2 hsep
  rw [htop] at h
  exact (isSeparable_top (F := K) (E := AdjoinRoot (p : K[X]))).mp h


noncomputable def equivPiFactors (hf : f ≠ 0) (hsq : Squarefree f) :
    AdjoinRoot f ≃ₐ[K] ((p : f.Factors) → AdjoinRoot (p : K[X])) :=
  have : Finite f.Factors := Factors.finite hf
  AlgEquiv.ofRingEquiv (f :=
    (Ideal.quotEquivOfEq (Factors.span_eq_iInf_span hf hsq)).trans <|
      Ideal.quotientInfRingEquivPiQuotient _ fun _ _ hpq ↦ Factors.isCoprime_span hpq)
    fun _ ↦ rfl



noncomputable def projFactor (hf : f ≠ 0) (hsq : Squarefree f) (p : f.Factors) :
    AdjoinRoot f →+* AdjoinRoot (p : K[X]) :=
  (Pi.evalRingHom _ p).comp (equivPiFactors hf hsq).toRingEquiv.toRingHom

@[simp]
lemma projFactor_mk (hf : f ≠ 0) (hsq : Squarefree f) (q : K[X]) (p : f.Factors) :
    projFactor hf hsq p (mk f q) = mk (p : K[X]) q :=
  rfl


noncomputable def modPowEquivPiFactors (hf : f ≠ 0) (hsq : Squarefree f) (n : ℕ) :
    Units.modPow (AdjoinRoot f) n ≃*
      ((p : f.Factors) → Units.modPow (AdjoinRoot (p : K[X])) n) :=
  (Units.modPow.congr (equivPiFactors hf hsq).toMulEquiv n).trans <|
    Units.modPow.piEquiv (fun p : f.Factors ↦ AdjoinRoot (p : K[X])) n


@[simp]
lemma modPowEquivPiFactors_unit (hf : f ≠ 0) (hsq : Squarefree f) (n : ℕ) {a : AdjoinRoot f}
    (ha : IsUnit a) (p : f.Factors) :
    modPowEquivPiFactors hf hsq n (ha.unit : Units.modPow (AdjoinRoot f) n) p =
      ((ha.map (projFactor hf hsq p)).unit :
        Units.modPow (AdjoinRoot (p : K[X])) n) := by
  simp only [modPowEquivPiFactors, MulEquiv.trans_apply, Units.modPow.congr,
    QuotientGroup.congrRangePowMonoidHom, QuotientGroup.congr_mk, Units.modPow.piEquiv,
    QuotientGroup.mulEquivPiModRangePowMonoidHom_apply]
  exact congrArg _ (Units.ext rfl)









end AdjoinRoot

end EtaleDecomposition



section NumberField

open NumberField

variable (K L : Type*) [Field K] [Field L] [Algebra K L]

instance Rat.instIsPrincipalIdealRingRingOfIntegers : IsPrincipalIdealRing (𝓞 ℚ) :=
  .of_surjective (Rat.ringOfIntegersEquiv.symm : ℤ ≃+* 𝓞 ℚ) Rat.ringOfIntegersEquiv.symm.surjective


theorem isIntegralClosure_int_integralClosure :
    IsIntegralClosure (integralClosure (𝓞 K) L) ℤ L := by
  refine ⟨Subtype.val_injective, fun {x} ↦ ⟨fun hx ↦ ?_, fun ⟨y, hy⟩ ↦ ?_⟩⟩
  · exact ⟨⟨x, IsIntegral.tower_top (A := 𝓞 K) hx⟩, rfl⟩
  · have hyint : IsIntegral (𝓞 K) (y : L) := y.2
    have := isIntegral_trans (R := ℤ) (y : L) hyint
    rwa [show (y : L) = x from hy] at this

variable [NumberField K] [FiniteDimensional K L]


theorem NumberField.finite_classGroup_integralClosure :
    Finite (ClassGroup (integralClosure (𝓞 K) L)) := by
  have : NumberField L := .of_module_finite K L
  have := isIntegralClosure_int_integralClosure K L
  have := ClassGroup.fintypeOfAdmissibleOfFinite ℚ L
    (S := integralClosure (𝓞 K) L) AbsoluteValue.absIsAdmissible
  exact Finite.of_fintype _


theorem NumberField.fg_units_integralClosure :
    IsMulFG (integralClosure (𝓞 K) L)ˣ := by
  have : NumberField L := .of_module_finite K L
  have e : integralClosure (𝓞 K) L ≃ₐ[𝓞 K] (𝓞 L) :=
    IsIntegralClosure.equiv (𝓞 K) (integralClosure (𝓞 K) L) L (𝓞 L)
  exact Group.fg_of_surjective (f := (Units.mapEquiv e.symm.toRingEquiv.toMulEquiv).toMonoidHom) (Units.mapEquiv e.symm.toRingEquiv.toMulEquiv).surjective





end NumberField



section Discriminant

open NumberField Module

variable {K : Type*} [Field K] [NumberField K]









end Discriminant

end
end M0
section M1



section



open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
open scoped nonZeroDivisors Classical

variable {R : Type*} [CommRing R] {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]

namespace FractionalIdeal



section PrincipalIdeal

variable [IsDomain R]

lemma spanSingleton_eq_one_iff {x : K} (hx : x ≠ 0) :
    spanSingleton R⁰ x = 1 ↔ ∃ a : Rˣ, algebraMap R K a = x := by
  constructor
  · intro h
    have hinv : spanSingleton R⁰ x⁻¹ = 1 := by rw [← spanSingleton_inv, h, inv_one]
    obtain ⟨a, ha⟩ := (mem_one_iff R⁰).mp (h ▸ mem_spanSingleton_self R⁰ x)
    obtain ⟨b, hb⟩ := (mem_one_iff R⁰).mp (hinv ▸ mem_spanSingleton_self R⁰ x⁻¹)
    have hab : a * b = 1 := IsFractionRing.injective R K (by
      rw [map_mul, ha, hb, mul_inv_cancel₀ hx, map_one])
    exact ⟨⟨a, b, hab, by rw [mul_comm]; exact hab⟩, ha⟩
  · rintro ⟨a, rfl⟩
    rw [← coeIdeal_span_singleton, Ideal.span_singleton_eq_top.mpr a.isUnit, coeIdeal_top]


lemma toPrincipalIdeal_eq_one_iff (u : Kˣ) :
    toPrincipalIdeal R K u = 1 ↔ ∃ a : Rˣ, Units.map (algebraMap R K : R →* K) a = u := by
  rw [← Units.val_inj, coe_toPrincipalIdeal, Units.val_one, spanSingleton_eq_one_iff u.ne_zero]
  exact ⟨fun ⟨a, ha⟩ ↦ ⟨a, Units.ext ha⟩, fun ⟨a, ha⟩ ↦ ⟨a, by rw [← ha]; rfl⟩⟩


lemma _root_.ClassGroup.mk_eq_one_iff_exists {I : (FractionalIdeal R⁰ K)ˣ} :
    ClassGroup.mk K I = 1 ↔ ∃ x : Kˣ, toPrincipalIdeal R K x = I := by
  rw [ClassGroup.mk_eq_one_iff]
  constructor
  · intro hI
    obtain ⟨x, hx⟩ := hI.principal
    have hx' : (I : FractionalIdeal R⁰ K) = spanSingleton R⁰ x := by
      apply Subtype.coe_injective
      simp only [val_eq_coe, hx, coe_spanSingleton]
    have hx0 : x ≠ 0 := fun h ↦ Units.ne_zero I (by rw [hx', h, spanSingleton_zero])
    exact ⟨Units.mk0 x hx0, by rw [← Units.val_inj, coe_toPrincipalIdeal, hx']; rfl⟩
  · rintro ⟨x, rfl⟩
    exact ⟨⟨(x : K), by rw [coe_toPrincipalIdeal, coe_spanSingleton]⟩⟩


end PrincipalIdeal

variable [IsDedekindDomain R]


noncomputable def unitOfPrime (v : HeightOneSpectrum R) : (FractionalIdeal R⁰ K)ˣ :=
  Units.mk0 (v.asIdeal : FractionalIdeal R⁰ K) (coeIdeal_ne_zero.mpr v.ne_bot)

@[simp] lemma coe_unitOfPrime (v : HeightOneSpectrum R) :
    ((unitOfPrime v : (FractionalIdeal R⁰ K)ˣ) : FractionalIdeal R⁰ K) = v.asIdeal := rfl


noncomputable def toFinsupp (I : (FractionalIdeal R⁰ K)ˣ) : HeightOneSpectrum R →₀ ℤ :=
  Finsupp.ofSupportFinite (fun v ↦ count K v (I : FractionalIdeal R⁰ K)) (by
    have := finite_factors (I : FractionalIdeal R⁰ K)
    simpa [Function.support, Filter.eventually_cofinite] using this)

@[simp] lemma toFinsupp_apply (I : (FractionalIdeal R⁰ K)ˣ) (v : HeightOneSpectrum R) :
    toFinsupp I v = count K v (I : FractionalIdeal R⁰ K) := rfl


noncomputable def ofFinsupp (g : HeightOneSpectrum R →₀ ℤ) : (FractionalIdeal R⁰ K)ˣ :=
  g.prod (fun v e ↦ unitOfPrime v ^ e)

lemma coe_ofFinsupp (g : HeightOneSpectrum R →₀ ℤ) :
    ((ofFinsupp g : (FractionalIdeal R⁰ K)ˣ) : FractionalIdeal R⁰ K)
      = g.prod (fun v e ↦ (v.asIdeal : FractionalIdeal R⁰ K) ^ e) := by
  rw [ofFinsupp, ← Units.coeHom_apply, map_finsuppProd]
  simp [Units.coeHom]

lemma count_ofFinsupp (g : HeightOneSpectrum R →₀ ℤ) (v : HeightOneSpectrum R) :
    count K v ((ofFinsupp g : (FractionalIdeal R⁰ K)ˣ) : FractionalIdeal R⁰ K) = g v := by
  rw [coe_ofFinsupp, count_finsuppProd]


lemma count_injective {I J : (FractionalIdeal R⁰ K)ˣ}
    (h : ∀ v, count K v (I : FractionalIdeal R⁰ K) = count K v (J : FractionalIdeal R⁰ K)) :
    I = J := by
  apply Units.ext
  rw [← finprod_heightOneSpectrum_factorization' K (Units.ne_zero I),
    ← finprod_heightOneSpectrum_factorization' K (Units.ne_zero J)]
  exact finprod_congr fun v ↦ by rw [h v]




















theorem valuation_eq_exp_neg_count (v : HeightOneSpectrum R) {x : K} (hx : x ≠ 0) :
    v.valuation K x = WithZero.exp (- count K v (spanSingleton R⁰ x)) := by
  have key (r : R) (hr : r ≠ 0) : v.valuation K (algebraMap R K r) =
      WithZero.exp (- count K v (spanSingleton R⁰ (algebraMap R K r))) := by
    rw [valuation_of_algebraMap, intValuation_apply, v.intValuationDef_if_neg hr,
      ← coeIdeal_span_singleton, count_coe K v (by simpa using hr)]
  obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := R) x
  have hb0 : (b : R) ≠ 0 := nonZeroDivisors.ne_zero hb
  have ha0 : a ≠ 0 := by rintro rfl; simp at hx
  have hsa : spanSingleton R⁰ (algebraMap R K a) ≠ 0 := by
    rwa [spanSingleton_ne_zero_iff, ne_eq, _root_.map_eq_zero_iff _ (IsFractionRing.injective R K)]
  have hsb : spanSingleton R⁰ (algebraMap R K (b:R)) ≠ 0 := by
    rwa [spanSingleton_ne_zero_iff, ne_eq, _root_.map_eq_zero_iff _ (IsFractionRing.injective R K)]
  have hcount : count K v (spanSingleton R⁰ (algebraMap R K a / algebraMap R K (b:R))) =
      count K v (spanSingleton R⁰ (algebraMap R K a)) -
        count K v (spanSingleton R⁰ (algebraMap R K (b:R))) := by
    rw [← spanSingleton_div_spanSingleton, div_eq_mul_inv, count_mul K v hsa (inv_ne_zero hsb),
      count_inv, sub_eq_add_neg]
  rw [map_div₀, key a ha0, key (b:R) hb0, hcount, div_eq_mul_inv, ← WithZero.exp_neg,
    ← WithZero.exp_add]
  congr 1
  ring


theorem toAdd_valuationOfNeZero (v : HeightOneSpectrum R) (x : Kˣ) :
    Multiplicative.toAdd (v.valuationOfNeZero x) =
      - count K v (spanSingleton R⁰ (x : K)) := by
  have h : (v.valuationOfNeZero x : WithZero (Multiplicative ℤ)) =
      WithZero.exp (- count K v (spanSingleton R⁰ (x : K))) := by
    rw [HeightOneSpectrum.valuationOfNeZero_eq, valuation_eq_exp_neg_count v x.ne_zero]
  rw [WithZero.exp_eq_coe_ofAdd, WithZero.coe_inj] at h
  rw [h, toAdd_ofAdd]



section NthRoot

variable (R K)


def nDivisible (n : ℕ) : Subgroup (FractionalIdeal R⁰ K)ˣ where
  carrier := {I | ∀ v, (n : ℤ) ∣ count K v (I : FractionalIdeal R⁰ K)}
  one_mem' v := by rw [Units.val_one, count_one]; exact dvd_zero _
  mul_mem' {I J} hI hJ v := by
    rw [Units.val_mul, count_mul K v (Units.ne_zero I) (Units.ne_zero J)]
    exact dvd_add (hI v) (hJ v)
  inv_mem' {I} hI v := by
    rw [Units.val_inv_eq_inv_val, count_inv]; exact (hI v).neg_right

variable {R K} in
lemma mem_nDivisible {n : ℕ} {I : (FractionalIdeal R⁰ K)ˣ} :
    I ∈ nDivisible R K n ↔ ∀ v, (n : ℤ) ∣ count K v (I : FractionalIdeal R⁰ K) :=
  Iff.rfl


noncomputable def nthRootFun (n : ℕ) (I : (FractionalIdeal R⁰ K)ˣ) : (FractionalIdeal R⁰ K)ˣ :=
  ofFinsupp (Finsupp.mapRange (· / (n:ℤ)) (by simp) (toFinsupp I))

lemma count_nthRootFun (n : ℕ) (I : (FractionalIdeal R⁰ K)ˣ) (v : HeightOneSpectrum R) :
    count K v (nthRootFun R K n I : FractionalIdeal R⁰ K) =
      count K v (I : FractionalIdeal R⁰ K) / n := by
  rw [nthRootFun, count_ofFinsupp, Finsupp.mapRange_apply, toFinsupp_apply]


noncomputable def nthRootHom (n : ℕ) : nDivisible R K n →* (FractionalIdeal R⁰ K)ˣ where
  toFun I := nthRootFun R K n (I : (FractionalIdeal R⁰ K)ˣ)
  map_one' := count_injective fun v ↦ by
    simp only [count_nthRootFun, Subgroup.coe_one, Units.val_one, count_one, Int.zero_ediv]
  map_mul' I J := count_injective fun v ↦ by
    rw [count_nthRootFun, Units.val_mul, count_mul K v (Units.ne_zero _) (Units.ne_zero _),
      count_nthRootFun, count_nthRootFun, Subgroup.coe_mul, Units.val_mul,
      count_mul K v (Units.ne_zero _) (Units.ne_zero _), Int.add_ediv_of_dvd_left (I.2 v)]

variable {R K} in
@[simp] lemma nthRootHom_apply (n : ℕ) (I : nDivisible R K n) :
    nthRootHom R K n I = nthRootFun R K n (I : (FractionalIdeal R⁰ K)ˣ) := rfl


lemma nthRootHom_pow (n : ℕ) (I : nDivisible R K n) :
    (nthRootHom R K n I) ^ n = (I : (FractionalIdeal R⁰ K)ˣ) := by
  apply count_injective
  intro v
  rw [Units.val_pow_eq_pow_val, count_pow, nthRootHom_apply,
    count_nthRootFun, Int.mul_ediv_cancel' (I.2 v)]



end NthRoot



section NthRootClass


variable (R K)


def unitsNDivisible (n : ℕ) : Subgroup Kˣ :=
  Subgroup.comap (toPrincipalIdeal R K) (nDivisible R K n)

variable {R K} in
lemma mem_unitsNDivisible {n : ℕ} {u : Kˣ} :
    u ∈ unitsNDivisible R K n ↔ ∀ v, (n : ℤ) ∣ count K v (spanSingleton R⁰ (u : K)) := by
  rw [unitsNDivisible, Subgroup.mem_comap, mem_nDivisible]
  simp only [coe_toPrincipalIdeal]


def unitsNDivisibleToNDivisible (n : ℕ) :
    unitsNDivisible R K n →* nDivisible R K n :=
  (toPrincipalIdeal R K).restrict fun _ hx ↦ hx

@[simp] lemma coe_unitsNDivisibleToNDivisible (n : ℕ) (u : unitsNDivisible R K n) :
    (unitsNDivisibleToNDivisible R K n u : (FractionalIdeal R⁰ K)ˣ) =
      toPrincipalIdeal R K (u : Kˣ) := rfl


noncomputable def nthRootClass (n : ℕ) : unitsNDivisible R K n →* ClassGroup R :=
  (ClassGroup.mk K).comp ((nthRootHom R K n).comp (unitsNDivisibleToNDivisible R K n))

@[simp]
lemma nthRootClass_apply (n : ℕ) (u : unitsNDivisible R K n) :
    nthRootClass R K n u =
      ClassGroup.mk K (nthRootHom R K n (unitsNDivisibleToNDivisible R K n u)) :=
  rfl


lemma nthRootClass_eq_one_iff {n : ℕ} (hn : n ≠ 0) (u : unitsNDivisible R K n) :
    nthRootClass R K n u = 1 ↔
      ∃ (a : Rˣ) (w : Kˣ), Units.map (algebraMap R K : R →* K) a * w ^ n = (u : Kˣ) := by
  rw [nthRootClass_apply, ClassGroup.mk_eq_one_iff_exists]
  constructor
  · intro ⟨w, hw⟩
    
    have hpow : toPrincipalIdeal R K (w ^ n) = toPrincipalIdeal R K (u : Kˣ) := by
      rw [map_pow, hw, nthRootHom_pow, coe_unitsNDivisibleToNDivisible]
    have h1 : toPrincipalIdeal R K ((u : Kˣ) * (w ^ n)⁻¹) = 1 := by
      rw [map_mul, map_inv, hpow, mul_inv_cancel]
    obtain ⟨a, ha⟩ := (toPrincipalIdeal_eq_one_iff _).mp h1
    exact ⟨a, w, by rw [ha]; group⟩
  · intro ⟨a, w, hw⟩
    
    refine ⟨w, count_injective fun v ↦ ?_⟩
    have hcu : count K v ((toPrincipalIdeal R K (u : Kˣ) : (FractionalIdeal R⁰ K)ˣ) :
        FractionalIdeal R⁰ K) = n * count K v
          ((toPrincipalIdeal R K w : (FractionalIdeal R⁰ K)ˣ) : FractionalIdeal R⁰ K) := by
      rw [← hw, map_mul, map_pow, Units.val_mul, Units.val_pow_eq_pow_val,
        count_mul K v (Units.ne_zero _) (pow_ne_zero _ (Units.ne_zero _)), count_pow,
        (toPrincipalIdeal_eq_one_iff _).mpr ⟨a, rfl⟩, Units.val_one, count_one, zero_add]
    rw [nthRootHom_apply, count_nthRootFun, coe_unitsNDivisibleToNDivisible, hcu,
      Int.mul_ediv_cancel_left _ (Int.natCast_ne_zero.mpr hn)]

end NthRootClass

end FractionalIdeal

end
end M1
section M2



section



open IsDedekindDomain FractionalIdeal

open scoped nonZeroDivisors Classical

section DenomIdeal

variable {R : Type*} [CommRing R] (K : Type*) [CommRing K] [Algebra R K]


abbrev IsDedekindDomain.SInteger.denomIdeal (x : K) : Ideal R := (1 : Submodule R K).colon {x}

lemma IsDedekindDomain.SInteger.mem_denomIdeal_iff {x : K} {r : R} :
    r ∈ denomIdeal K x ↔ ∃ s : R, algebraMap R K r * x = algebraMap R K s := by
  rw [Submodule.mem_colon_singleton, Algebra.smul_def, Submodule.mem_one]
  exact exists_congr fun s ↦ eq_comm

end DenomIdeal

section IdealExtension

variable {R : Type*} [CommRing R] {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]
  [IsDedekindDomain R]


theorem Ideal.map_eq_top_of_inv_subset {A : Subalgebra R K} {I : Ideal R} (hI : I ≠ ⊥)
    (h : (((I : FractionalIdeal R⁰ K)⁻¹ : FractionalIdeal R⁰ K) : Set K) ⊆ A) :
    Ideal.map (algebraMap R A) I = ⊤ := by
  set M := Ideal.map (algebraMap R A) I
  have key : (1 : Submodule R K) ≤ (M.restrictScalars R).map A.val.toLinearMap := by
    rw [← FractionalIdeal.coe_one, ← mul_inv_cancel₀ (show ((I : FractionalIdeal R⁰ K)) ≠ 0 by simpa using hI),
      FractionalIdeal.coe_mul]
    refine Submodule.mul_le.mpr fun x hx y hy ↦ ?_
    obtain ⟨a, ha, rfl⟩ := (FractionalIdeal.mem_coeIdeal R⁰).mp hx
    exact ⟨algebraMap R A a * ⟨y, h hy⟩, Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _ ha), rfl⟩
  exact (Ideal.eq_top_iff_one M).mpr (by simpa using Submodule.one_le.mp key)

end IdealExtension

namespace IsDedekindDomain.SInteger

variable {R : Type*} [CommRing R] [IsDedekindDomain R] (K : Type*) [Field K] [Algebra R K]
  [IsFractionRing R K] (S : Set (HeightOneSpectrum R))


lemma toSubring_le_valuationSubring {v : HeightOneSpectrum R} (hv : v ∉ S) :
    (S.integer K).toSubring ≤ (v.valuation K).valuationSubring.toSubring :=
  fun _ hx ↦ hx v hv


example : IsFractionRing (S.integer K) K := inferInstance


instance isIntegrallyClosed : IsIntegrallyClosed (S.integer K) := by
  rw [isIntegrallyClosed_iff K]
  intro x hx
  refine ⟨⟨x, fun v hv ↦ ?_⟩, rfl⟩
  
  set V := (v.valuation K).valuationSubring with hV
  let _ : Algebra (S.integer K) V :=
    (Subring.inclusion (toSubring_le_valuationSubring K S hv)).toAlgebra
  have _ : IsScalarTower (S.integer K) V K := .of_algebraMap_eq fun _ ↦ rfl
  obtain ⟨y, hy⟩ := (isIntegrallyClosed_iff K).mp inferInstance (hx.tower_top (A := V))
  rw [← hy]
  exact y.property




lemma exists_mem_notMem {v w : HeightOneSpectrum R} (h : w ≠ v) :
    ∃ a ∈ v.asIdeal, a ∉ w.asIdeal := by
  by_contra! hc
  exact h (HeightOneSpectrum.ext (v.isMaximal.eq_of_le w.isPrime.ne_top hc).symm)


lemma mem_integer_of_mem_inv {v : HeightOneSpectrum R} (hv : v ∈ S) {y : K}
    (hy : y ∈ (v.asIdeal : FractionalIdeal R⁰ K)⁻¹) : y ∈ S.integer K := by
  intro w hw
  obtain ⟨a, ha, haw⟩ := exists_mem_notMem (show w ≠ v by rintro rfl; exact hw hv)
  have h1 : y * algebraMap R K a ∈ (1 : FractionalIdeal R⁰ K) :=
    (FractionalIdeal.mem_inv_iff (FractionalIdeal.coeIdeal_ne_zero.mpr v.ne_bot)).mp hy _
      (FractionalIdeal.mem_coeIdeal_of_mem R⁰ ha)
  obtain ⟨r, hr⟩ := (FractionalIdeal.mem_one_iff _).mp h1
  have h2 : w.valuation K (y * algebraMap R K a) ≤ 1 := hr ▸ w.valuation_le_one r
  rwa [map_mul, w.valuation_eq_one_iff_notMem.mpr haw, mul_one] at h2


lemma map_asIdeal_eq_top {v : HeightOneSpectrum R} (hv : v ∈ S) :
    Ideal.map (algebraMap R (S.integer K)) v.asIdeal = ⊤ :=
  Ideal.map_eq_top_of_inv_subset v.ne_bot fun _ hy ↦ mem_integer_of_mem_inv K S hv hy




lemma denomIdeal_not_le {x : K} (hx : x ∈ S.integer K) {w : HeightOneSpectrum R} (hw : w ∉ S) :
    ¬ denomIdeal K x ≤ w.asIdeal := by
  obtain ⟨n, d, hnd⟩ := HeightOneSpectrum.exists_primeCompl_mul_eq_of_integer w x (hx w hw)
  refine fun hle ↦ d.property (hle ?_)
  rw [mem_denomIdeal_iff]
  exact ⟨n, by rw [mul_comm]; exact hnd⟩


lemma denomIdeal_ne_bot (x : K) : denomIdeal K x ≠ (⊥ : Ideal R) := by
  obtain ⟨⟨a, b, hb⟩, hab⟩ := IsLocalization.surj R⁰ x
  refine fun h0 ↦ nonZeroDivisors.ne_zero hb ?_
  have : b ∈ denomIdeal K x := by rw [mem_denomIdeal_iff]; exact ⟨a, by rw [mul_comm]; exact hab⟩
  simpa [h0] using this


lemma map_denomIdeal_eq_top {x : K} (hx : x ∈ S.integer K) :
    Ideal.map (algebraMap R (S.integer K)) (denomIdeal K x) = ⊤ := by
  by_contra h
  obtain ⟨M, hM, hle⟩ := Ideal.exists_le_maximal _ h
  have h𝔭le : denomIdeal K x ≤ M.comap (algebraMap R (S.integer K)) :=
    (Ideal.le_comap_map).trans (Ideal.comap_mono hle)
  have h𝔭ne : M.comap (algebraMap R (S.integer K)) ≠ ⊥ :=
    fun h0 ↦ denomIdeal_ne_bot K x (le_bot_iff.mp (h0 ▸ h𝔭le))
  have hprime : (M.comap (algebraMap R (S.integer K))).IsPrime := hM.isPrime.comap _
  have hwS : (⟨_, hprime, h𝔭ne⟩ : HeightOneSpectrum R) ∈ S :=
    by_contra fun hwn ↦ denomIdeal_not_le K S hx hwn h𝔭le
  have htop := map_asIdeal_eq_top K S hwS
  exact hM.ne_top (top_le_iff.mp (htop.ge.trans Ideal.map_comap_le))


theorem map_comap_eq (I : Ideal (S.integer K)) :
    Ideal.map (algebraMap R (S.integer K)) (I.comap (algebraMap R (S.integer K))) = I := by
  refine le_antisymm Ideal.map_comap_le fun x hx ↦ ?_
  set f := algebraMap R (S.integer K)
  set J := Ideal.map f (I.comap f)
  
  have key (d : R) (hd : d ∈ denomIdeal K (x : K)) : f d * x ∈ J := by
    obtain ⟨s, hs⟩ := (mem_denomIdeal_iff K).mp hd
    have hfx : f d * x = f s := Subtype.ext (by simpa [f] using hs)
    exact hfx ▸ Ideal.mem_map_of_mem f (show f s ∈ I from hfx ▸ I.mul_mem_left _ hx)
  
  have hsub : Ideal.map f (denomIdeal K (x : K)) ≤ J.colon {x} :=
    Ideal.map_le_iff_le_comap.mpr fun d hd ↦ Submodule.mem_colon_singleton.mpr (key d hd)
  simpa using hsub ((Ideal.eq_top_iff_one _).mp (map_denomIdeal_eq_top K S x.property))




instance isNoetherianRing : IsNoetherianRing (S.integer K) := by
  refine (isNoetherianRing_iff_ideal_fg _).mpr fun I ↦ ?_
  rw [← map_comap_eq K S I]
  exact Ideal.FG.map (IsNoetherian.noetherian (R := R) (I.comap (algebraMap R (S.integer K))))
    (algebraMap R (S.integer K))


lemma comap_ne_bot {P : Ideal (S.integer K)} (hP : P ≠ ⊥) :
    P.comap (algebraMap R (S.integer K)) ≠ ⊥ := by
  intro h0
  exact hP (by rw [← map_comap_eq K S P, h0, Ideal.map_bot])


instance dimensionLEOne : Ring.DimensionLEOne (S.integer K) := by
  refine ⟨fun {P} hP hPp ↦ ?_⟩
  set f := algebraMap R (S.integer K) with hf
  
  obtain ⟨M, hM, hPM⟩ := P.exists_le_maximal hPp.ne_top
  have hcP : P.comap f ≠ ⊥ := comap_ne_bot K S hP
  have hMne : M ≠ ⊥ := fun h ↦ hP (le_bot_iff.mp (h ▸ hPM))
  have hcM : M.comap f ≠ ⊥ := comap_ne_bot K S hMne
  
  have hcPmax : (P.comap f).IsMaximal :=
    Ring.DimensionLEOne.maximalOfPrime hcP (hPp.comap f)
  have hcMprime : (M.comap f).IsPrime := hM.isPrime.comap f
  have heq : P.comap f = M.comap f :=
    hcPmax.eq_of_le hcMprime.ne_top (Ideal.comap_mono hPM)
  
  rwa [← map_comap_eq K S P, heq, map_comap_eq K S M]


instance isDedekindDomain : IsDedekindDomain (S.integer K) where




lemma map_asIdeal_ne_top {v : HeightOneSpectrum R} (hv : v ∉ S) :
    Ideal.map (algebraMap R (S.integer K)) v.asIdeal ≠ ⊤ := by
  set i : S.integer K →+* (v.valuation K).valuationSubring :=
    Subring.inclusion (toSubring_le_valuationSubring K S hv)
  refine ne_top_of_le_ne_top (Ideal.comap_ne_top i (IsLocalRing.maximalIdeal.isMaximal _).ne_top)
    (Ideal.map_le_iff_le_comap.mpr fun a ha ↦ ?_)
  exact (v.valuation K).mem_maximalIdeal_iff.mpr ((v.valuation_lt_one_iff_mem a).mpr ha)

lemma comap_map_asIdeal {v : HeightOneSpectrum R} (hv : v ∉ S) :
    (Ideal.map (algebraMap R (S.integer K)) v.asIdeal).comap (algebraMap R (S.integer K)) =
      v.asIdeal := by
  set f := algebraMap R (S.integer K) with hf
  refine (v.isMaximal.eq_of_le ?_ Ideal.le_comap_map).symm
  rw [Ne, Ideal.comap_eq_top_iff]
  exact map_asIdeal_ne_top K S hv

lemma isMaximal_map_asIdeal {v : HeightOneSpectrum R} (hv : v ∉ S) :
    (Ideal.map (algebraMap R (S.integer K)) v.asIdeal).IsMaximal := by
  set f := algebraMap R (S.integer K) with hf
  obtain ⟨M, hM, hle⟩ := Ideal.exists_le_maximal _ (map_asIdeal_ne_top K S hv)
  have hcle : v.asIdeal ≤ M.comap f := (comap_map_asIdeal K S hv).ge.trans (Ideal.comap_mono hle)
  have hceq : M.comap f = v.asIdeal :=
    (v.isMaximal.eq_of_le (hM.isPrime.comap f).ne_top hcle).symm
  rwa [← map_comap_eq K S M, hceq] at hM


lemma map_asIdeal_ne_bot {v : HeightOneSpectrum R} (hv : v ∉ S) :
    Ideal.map (algebraMap R (S.integer K)) v.asIdeal ≠ ⊥ := by
  intro h
  refine v.ne_bot ?_
  rw [← comap_map_asIdeal K S hv, h,
    Ideal.comap_bot_of_injective _ (FaithfulSMul.algebraMap_injective R (S.integer K))]


noncomputable def primeOfNotMem {v : HeightOneSpectrum R} (hv : v ∉ S) :
    HeightOneSpectrum (S.integer K) where
  asIdeal := Ideal.map (algebraMap R (S.integer K)) v.asIdeal
  isPrime := (isMaximal_map_asIdeal K S hv).isPrime
  ne_bot := map_asIdeal_ne_bot K S hv

@[simp] lemma primeOfNotMem_asIdeal {v : HeightOneSpectrum R} (hv : v ∉ S) :
    (primeOfNotMem K S hv).asIdeal = Ideal.map (algebraMap R (S.integer K)) v.asIdeal :=
  rfl


noncomputable def primeBelow (P : HeightOneSpectrum (S.integer K)) : HeightOneSpectrum R where
  asIdeal := P.asIdeal.comap (algebraMap R (S.integer K))
  isPrime := P.isPrime.comap _
  ne_bot := comap_ne_bot K S P.ne_bot

@[simp] lemma primeBelow_asIdeal (P : HeightOneSpectrum (S.integer K)) :
    (primeBelow K S P).asIdeal = P.asIdeal.comap (algebraMap R (S.integer K)) :=
  rfl

lemma primeBelow_notMem (P : HeightOneSpectrum (S.integer K)) : primeBelow K S P ∉ S := by
  intro hv
  have h1 := map_asIdeal_eq_top K S hv
  rw [primeBelow_asIdeal, map_comap_eq] at h1
  exact P.isPrime.ne_top h1


noncomputable def heightOneSpectrumEquiv :
    {v : HeightOneSpectrum R // v ∉ S} ≃ HeightOneSpectrum (S.integer K) where
  toFun v := primeOfNotMem K S v.property
  invFun P := ⟨primeBelow K S P, primeBelow_notMem K S P⟩
  left_inv v := Subtype.ext <| HeightOneSpectrum.ext <| comap_map_asIdeal K S v.property
  right_inv P := HeightOneSpectrum.ext <| map_comap_eq K S P.asIdeal




lemma comap_map_pow {v : HeightOneSpectrum R} (hv : v ∉ S) (n : ℕ) :
    (Ideal.map (algebraMap R (S.integer K)) (v.asIdeal ^ n)).comap
        (algebraMap R (S.integer K)) = v.asIdeal ^ n := by
  set f := algebraMap R (S.integer K) with hf
  have hP0 : Ideal.map f v.asIdeal ≠ 0 := map_asIdeal_ne_bot K S hv
  have hPnu : ¬ IsUnit (Ideal.map f v.asIdeal) :=
    fun h ↦ map_asIdeal_ne_top K S hv (Ideal.isUnit_iff.mp h)
  refine le_antisymm ?_ Ideal.le_comap_map
  have hdvd : (Ideal.map f (v.asIdeal ^ n)).comap f ∣ v.asIdeal ^ n :=
    Ideal.dvd_iff_le.mpr Ideal.le_comap_map
  obtain ⟨j, -, hassoc⟩ := (dvd_prime_pow v.prime n).mp hdvd
  rw [associated_iff_eq] at hassoc
  have hmapQ : Ideal.map f ((Ideal.map f (v.asIdeal ^ n)).comap f) =
      Ideal.map f (v.asIdeal ^ n) := map_comap_eq K S _
  rw [hassoc, Ideal.map_pow, Ideal.map_pow] at hmapQ
  rw [hassoc, (pow_inj_of_not_isUnit hPnu hP0).mp hmapQ]


lemma intValuationDef_map {v : HeightOneSpectrum R} (hv : v ∉ S) (a : R) :
    (primeOfNotMem K S hv).intValuationDef (algebraMap R (S.integer K) a) =
      v.intValuationDef a := by
  rcases eq_or_ne a 0 with rfl | ha
  · simp
  have hfa : algebraMap R (S.integer K) a ≠ 0 := fun h ↦ ha
    (FaithfulSMul.algebraMap_injective R (S.integer K)
      (h.trans (map_zero (algebraMap R (S.integer K))).symm))
  have hmem (k : ℕ) : a ∈ v.asIdeal ^ k ↔
      algebraMap R (S.integer K) a ∈ (primeOfNotMem K S hv).asIdeal ^ k := by
    rw [primeOfNotMem_asIdeal, ← Ideal.map_pow, ← Ideal.mem_comap, comap_map_pow K S hv]
  suffices h : Associates.count (Associates.mk (primeOfNotMem K S hv).asIdeal)
        (Associates.mk (Ideal.span {algebraMap R (S.integer K) a})).factors =
      Associates.count (Associates.mk v.asIdeal) (Associates.mk (Ideal.span {a})).factors by
    rw [v.intValuationDef_if_neg ha, (primeOfNotMem K S hv).intValuationDef_if_neg hfa, h]
  refine Nat.le_antisymm ?_ ?_
  · exact (v.le_count_iff ha _).mpr
      ((hmem _).mpr (((primeOfNotMem K S hv).le_count_iff hfa _).mp le_rfl))
  · exact ((primeOfNotMem K S hv).le_count_iff hfa _).mpr
      ((hmem _).mp ((v.le_count_iff ha _).mp le_rfl))


lemma valuation_heightOneSpectrumEquiv (v : {v : HeightOneSpectrum R // v ∉ S}) (x : K) :
    (heightOneSpectrumEquiv K S v).valuation K x = (v : HeightOneSpectrum R).valuation K x := by
  have hR (a : R) : (heightOneSpectrumEquiv K S v).valuation K (algebraMap R K a) =
      (v : HeightOneSpectrum R).valuation K (algebraMap R K a) := by
    have e1 : (heightOneSpectrumEquiv K S v).valuation K (algebraMap R K a) =
        (primeOfNotMem K S v.property).intValuationDef (algebraMap R (S.integer K) a) := by
      rw [IsScalarTower.algebraMap_apply R (S.integer K) K a,
        HeightOneSpectrum.valuation_of_algebraMap]; rfl
    rw [e1, intValuationDef_map K S v.property a, HeightOneSpectrum.valuation_of_algebraMap]; rfl
  obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective (A := R) x
  rw [map_div₀, map_div₀, hR a, hR b]




instance : Module.IsTorsionFree R (S.integer K) := by
  rw [Module.isTorsionFree_iff_algebraMap_injective]
  exact FaithfulSMul.algebraMap_injective R (S.integer K)


lemma extendedHom_surjective :
    Function.Surjective (ClassGroup.extendedHom R (S.integer K)) := by
  intro c
  obtain ⟨I, rfl⟩ := ClassGroup.mk0_surjective c
  have hI : (I : Ideal (S.integer K)) ≠ ⊥ := by
    have := I.2; rwa [mem_nonZeroDivisors_iff_ne_zero] at this
  refine ⟨ClassGroup.mk0 ⟨(I : Ideal (S.integer K)).comap (algebraMap R (S.integer K)),
    mem_nonZeroDivisors_iff_ne_zero.mpr (comap_ne_bot K S hI)⟩, ?_⟩
  rw [ClassGroup.extendedHom_mk0]
  exact congrArg _ (Subtype.ext (map_comap_eq K S _))


instance finite_classGroup [Finite (ClassGroup R)] : Finite (ClassGroup (S.integer K)) :=
  .of_surjective _ (extendedHom_surjective K S)


instance subsingleton_classGroup [Subsingleton (ClassGroup R)] :
    Subsingleton (ClassGroup (S.integer K)) :=
  (extendedHom_surjective K S).subsingleton















end IsDedekindDomain.SInteger

end
end M2
section M3



section



open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum FractionalIdeal

open scoped nonZeroDivisors




theorem Group.fg_of_module_finite_int {G : Type*} [CommGroup G]
    (h : Module.Finite ℤ (Additive G)) : IsMulFG G :=
  (GroupFG.iff_add_fg).mpr (Module.Finite.iff_addGroup_fg.mp h)


theorem Subgroup.fg_of_commGroup_fg {G : Type*} [CommGroup G] [IsMulFG G] (H : Subgroup G) :
    IsMulFG H :=
  Group.fg_of_module_finite_int <| Module.Finite.iff_fg.mpr <|
    IsNoetherian.noetherian (R := ℤ) (AddSubgroup.toIntSubmodule H.toAddSubgroup)


theorem Group.fg_of_fg_ker_of_fg_range {G H : Type*} [Group G] [Group H] (φ : G →* H)
    (hker : IsMulFG φ.ker) (hrange : IsMulFG φ.range) : IsMulFG G := by
  obtain ⟨S, hS, hSfin⟩ := (Subgroup.fg_iff _).mp ((Group.fg_iff_subgroup_fg _).mp hker)
  obtain ⟨T, hT, hTfin⟩ := (Subgroup.fg_iff _).mp ((Group.fg_iff_subgroup_fg _).mp hrange)
  
  obtain ⟨V, -, hVfin, hTV⟩ := (Set.exists_subset_image_finite_and (s := Set.univ)).mp
    ⟨T, fun t ht ↦ by simpa using hT.le (Subgroup.subset_closure ht), hTfin, subset_rfl⟩
  refine Group.fg_iff.mpr ⟨V ∪ S, ?_, hVfin.union hSfin⟩
  refine Subgroup.map_injective_of_ker_le φ
    (hS.ge.trans (Subgroup.closure_mono Set.subset_union_right)) le_top
    (le_antisymm (Subgroup.map_mono le_top) ?_)
  rw [← MonoidHom.range_eq_map, ← hT, MonoidHom.map_closure, Set.image_union]
  exact Subgroup.closure_mono (hTV.trans Set.subset_union_left)























namespace IsDedekindDomain

variable {R : Type*} [CommRing R] [IsDedekindDomain R] (K : Type*) [Field K] [Algebra R K]
  [IsFractionRing R K]



variable (S : Set (HeightOneSpectrum R))


noncomputable def sUnitValuation : S.unit K →* (S → Multiplicative ℤ) where
  toFun x v := (v : HeightOneSpectrum R).valuationOfNeZero (x : Kˣ)
  map_one' := funext fun _ ↦ map_one _
  map_mul' x y := by simp only [Subgroup.coe_mul, map_mul]; rfl

@[simp]
lemma sUnitValuation_apply (x : S.unit K) (v : S) :
    sUnitValuation K S x v = (v : HeightOneSpectrum R).valuationOfNeZero (x : Kˣ) :=
  rfl


theorem ker_sUnitValuation :
    (sUnitValuation K S).ker =
      ((∅ : Set (HeightOneSpectrum R)).unit K).subgroupOf (S.unit K) := by
  ext x
  simp only [MonoidHom.mem_ker, funext_iff, Pi.one_apply, sUnitValuation_apply,
    Subgroup.mem_subgroupOf]
  refine ⟨fun hx v _ ↦ ?_, fun hx v ↦ ?_⟩
  · by_cases hv : v ∈ S
    · simpa using (v.valuationOfNeZero_eq_iff (x : Kˣ) 1).mp (hx ⟨v, hv⟩)
    · exact x.property v hv
  · exact (v.1.valuationOfNeZero_eq_iff (x : Kˣ) 1).mpr (by
      simpa using hx v.1 (Set.notMem_empty _))

variable (R) in

noncomputable def unitsEquivEmptyUnit : Rˣ ≃* (∅ : Set (HeightOneSpectrum R)).unit K :=
  let e₁ : R ≃ₐ[R] (⊥ : Subalgebra R K) :=
    (Algebra.botEquivOfInjective (IsFractionRing.injective R K)).symm
  let e₂ : (⊥ : Subalgebra R K) ≃ₐ[R] (∅ : Set (HeightOneSpectrum R)).integer K :=
    Subalgebra.equivOfEq _ _ (IsDedekindDomain.integer_empty R K).symm
  (Units.mapEquiv (e₁.trans e₂).toRingEquiv.toMulEquiv).trans (Set.unitEquivUnitsInteger _ K).symm



theorem fg_sUnit [IsMulFG Rˣ] (hS : S.Finite) : IsMulFG (S.unit K) := by
  have : Finite S := hS.to_subtype
  refine Group.fg_of_fg_ker_of_fg_range (sUnitValuation K S) ?_ (Subgroup.fg_of_commGroup_fg _)
  rw [ker_sUnitValuation]
  have : IsMulFG ((∅ : Set (HeightOneSpectrum R)).unit K) :=
    Group.fg_of_surjective (f := (unitsEquivEmptyUnit R K).toMonoidHom)
      (unitsEquivEmptyUnit R K).surjective
  have hle : (∅ : Set (HeightOneSpectrum R)).unit K ≤ S.unit K := Set.unit_mono S.empty_subset
  exact Group.fg_of_surjective
    (f := (Subgroup.subgroupOfEquivOfLe hle).symm.toMonoidHom)
    (Subgroup.subgroupOfEquivOfLe hle).symm.surjective



section Rank

open Module








variable [Finite (ClassGroup R)]





end Rank



variable (S : Set (HeightOneSpectrum R)) (n : ℕ)


noncomputable def sUnitToSelmer : S.unit K →* selmerGroup (K := K) (S := S) (n := n) where
  toFun x := ⟨QuotientGroup.mk (x : Kˣ), fun v hv ↦ by
    rw [HeightOneSpectrum.valuationOfNeZeroMod_mk_eq_one_iff]
    have : v.valuationOfNeZero (x : Kˣ) = 1 :=
      (v.valuationOfNeZero_eq_iff (x : Kˣ) 1).mpr (by rw [x.property v hv, WithZero.coe_one])
    simp [this]⟩
  map_one' := rfl
  map_mul' _ _ := rfl

@[simp]
lemma coe_sUnitToSelmer (x : S.unit K) :
    (sUnitToSelmer K S n x : Units.modPow K n) = QuotientGroup.mk (x : Kˣ) :=
  rfl


noncomputable def sUnitModPowToSelmer :
    (S.unit K ⧸ (powMonoidHom n : S.unit K →* S.unit K).range) →*
      selmerGroup (K := K) (S := S) (n := n) :=
  QuotientGroup.lift _ (sUnitToSelmer K S n) <| by
    rintro _ ⟨x, rfl⟩
    refine Subtype.ext ?_
    exact (QuotientGroup.eq_one_iff _).mpr ⟨(x : Kˣ), rfl⟩

@[simp]
lemma range_sUnitModPowToSelmer :
    (sUnitModPowToSelmer K S n).range = (sUnitToSelmer K S n).range := by
  ext
  exact ⟨by rintro ⟨y, rfl⟩; induction y using QuotientGroup.induction_on with
    | H y => exact ⟨y, rfl⟩, fun ⟨y, hy⟩ ↦ ⟨QuotientGroup.mk y, hy⟩⟩


lemma SInteger.valuationOfNeZero_heightOneSpectrumEquiv (v : {v : HeightOneSpectrum R // v ∉ S})
    (u : Kˣ) : (SInteger.heightOneSpectrumEquiv K S v).valuationOfNeZero u
      = (v : HeightOneSpectrum R).valuationOfNeZero u := by
  rw [← WithZero.coe_inj,
    show ((_ : Multiplicative ℤ) : WithZero (Multiplicative ℤ)) = _ from
      HeightOneSpectrum.valuationOfNeZero_eq _ u, HeightOneSpectrum.valuationOfNeZero_eq,
    SInteger.valuation_heightOneSpectrumEquiv K S v (u : K)]


lemma mem_selmerGroup_iff_unitsNDivisible (u : Kˣ) :
    (QuotientGroup.mk u : Units.modPow K n) ∈ selmerGroup (R := R) (K := K) (S := S) (n := n) ↔
      u ∈ unitsNDivisible (S.integer K) K n := by
  rw [mem_unitsNDivisible, ← (SInteger.heightOneSpectrumEquiv K S).forall_congr_right,
    Subtype.forall]
  exact forall₂_congr fun v hv ↦ by
    rw [HeightOneSpectrum.valuationOfNeZeroMod_mk_eq_one_iff,
      ← SInteger.valuationOfNeZero_heightOneSpectrumEquiv K S ⟨v, hv⟩,
      toAdd_valuationOfNeZero, Int.dvd_neg]


noncomputable def selmerGroupFromUnits :
    unitsNDivisible (S.integer K) K n →* selmerGroup (R := R) (K := K) (S := S) (n := n) :=
  (QuotientGroup.mk' (powMonoidHom n : Kˣ →* Kˣ).range).restrict
    fun u hu ↦ (mem_selmerGroup_iff_unitsNDivisible K S n u).mpr hu

@[simp] lemma coe_selmerGroupFromUnits (u : unitsNDivisible (S.integer K) K n) :
    (selmerGroupFromUnits K S n u : Units.modPow K n) = QuotientGroup.mk (u : Kˣ) := rfl

lemma selmerGroupFromUnits_surjective :
    Function.Surjective (selmerGroupFromUnits K S n) := by
  intro ⟨c, hc⟩
  induction c using QuotientGroup.induction_on with
  | H u =>
    exact ⟨⟨u, (mem_selmerGroup_iff_unitsNDivisible K S n u).mp hc⟩, rfl⟩


lemma ker_selmerGroupFromUnits_le [NeZero n] :
    (selmerGroupFromUnits K S n).ker ≤ (nthRootClass (S.integer K) K n).ker := by
  intro u hu
  rw [MonoidHom.mem_ker] at hu ⊢
  have : (QuotientGroup.mk (u : Kˣ) : Units.modPow K n) = 1 := congrArg Subtype.val hu
  obtain ⟨w, hw⟩ := (QuotientGroup.eq_one_iff _).mp this
  exact (nthRootClass_eq_one_iff _ _ (NeZero.ne n) u).mpr ⟨1, w, by
    rw [map_one, one_mul]; exact hw⟩


noncomputable def toSClassGroup [NeZero n] :
    selmerGroup (R := R) (K := K) (S := S) (n := n) →* ClassGroup (S.integer K) :=
  (QuotientGroup.lift _ (nthRootClass (S.integer K) K n)
      (ker_selmerGroupFromUnits_le K S n)).comp
    (QuotientGroup.quotientKerEquivOfSurjective _
      (selmerGroupFromUnits_surjective K S n)).symm.toMonoidHom

lemma toSClassGroup_selmerGroupFromUnits [NeZero n] (u : unitsNDivisible (S.integer K) K n) :
    toSClassGroup K S n (selmerGroupFromUnits K S n u) =
      nthRootClass (S.integer K) K n u := by
  have h : (QuotientGroup.quotientKerEquivOfSurjective _
      (selmerGroupFromUnits_surjective K S n)).symm (selmerGroupFromUnits K S n u) =
        QuotientGroup.mk u := by
    rw [MulEquiv.symm_apply_eq]
    rfl
  rw [toSClassGroup, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, h, QuotientGroup.lift_mk']

lemma coe_unitEquivUnitsInteger_symm (a : (S.integer K)ˣ) :
    ((S.unitEquivUnitsInteger K).symm a : Kˣ) =
      Units.map (algebraMap (S.integer K) K : S.integer K →* K) a := by
  apply Units.ext
  rw [Set.unitEquivUnitsInteger_symm_apply_coe]
  rfl


theorem ker_toSClassGroup [NeZero n] :
    (toSClassGroup K S n).ker = (sUnitToSelmer K S n).range := by
  ext x
  obtain ⟨u, rfl⟩ := selmerGroupFromUnits_surjective K S n x
  rw [MonoidHom.mem_ker, toSClassGroup_selmerGroupFromUnits,
    nthRootClass_eq_one_iff _ _ (NeZero.ne n)]
  simp only [MonoidHom.mem_range, Subtype.ext_iff, coe_sUnitToSelmer, coe_selmerGroupFromUnits,
    Units.modPow.mk_eq_mk_iff]
  refine (S.unitEquivUnitsInteger K).symm.toEquiv.exists_congr fun a ↦ exists_congr fun w ↦ ?_
  simp only [MulEquiv.toEquiv_eq_coe, MulEquiv.coe_toEquiv, coe_unitEquivUnitsInteger_symm,
    eq_comm]





variable (R) in

theorem finite_selmerGroup [Finite (ClassGroup R)] [IsMulFG Rˣ] (hS : S.Finite) [NeZero n] :
    Finite (selmerGroup (K := K) (S := S) (n := n)) := by
  have := fg_sUnit K S hS
  have hker : Finite (toSClassGroup K S n).ker := by
    rw [ker_toSClassGroup, ← range_sUnitModPowToSelmer]
    have := Subgroup.finiteIndex_range_powMonoidHom_of_fg (S.unit K) (NeZero.ne n)
    exact Finite.Set.finite_range _
  have hquot : Finite (selmerGroup (K := K) (S := S) (n := n) ⧸ (toSClassGroup K S n).ker) :=
    .of_injective _ (QuotientGroup.kerLift_injective (toSClassGroup K S n))
  exact Finite.of_subgroup_quotient (toSClassGroup K S n).ker











section Etale

variable {ι : Type*} (L : ι → Type*) [(i : ι) → Field (L i)]
  (B : (i : ι) → Type*) [(i : ι) → CommRing (B i)] [(i : ι) → IsDedekindDomain (B i)]
  [(i : ι) → Algebra (B i) (L i)] [(i : ι) → IsFractionRing (B i) (L i)]
  (S : (i : ι) → Set (HeightOneSpectrum (B i))) (n : ℕ)


noncomputable def selmerGroupPi : Subgroup ((i : ι) → Units.modPow (L i) n) :=
  Subgroup.pi Set.univ fun i ↦ selmerGroup (R := B i) (K := L i) (S := S i) (n := n)




variable {A : Type*} [CommRing A]






end Etale



section NumberField

open NumberField

variable (F : Type*) [Field F] [NumberField F] (S : Set (HeightOneSpectrum (𝓞 F))) (n : ℕ)




end NumberField

end IsDedekindDomain

end
end M3
section M4



section



namespace WeierstrassCurve.Affine

variable {F : Type*} [Field F] (W : WeierstrassCurve F) (C : VariableChange F)



lemma variableChange_negY (x y : F) :
    W.toAffine.negY ((C.u : F) ^ 2 * x + C.r)
        ((C.u : F) ^ 3 * y + (C.u : F) ^ 2 * C.s * x + C.t)
      = (C.u : F) ^ 3 * (C • W).toAffine.negY x y + (C.u : F) ^ 2 * C.s * x + C.t := by
  simp [negY, variableChange_a₁, variableChange_a₃]
  field


lemma variableChange_negY_ne {x₁ x₂ y₁ y₂ : F}
    (hxy : ¬(x₁ = x₂ ∧ y₁ = (C • W).toAffine.negY x₂ y₂)) :
    ¬((C.u : F) ^ 2 * x₁ + C.r = (C.u : F) ^ 2 * x₂ + C.r ∧
      (C.u : F) ^ 3 * y₁ + (C.u : F) ^ 2 * C.s * x₁ + C.t = W.toAffine.negY
        ((C.u : F) ^ 2 * x₂ + C.r) ((C.u : F) ^ 3 * y₂ + (C.u : F) ^ 2 * C.s * x₂ + C.t)) := by
  have hu : (C.u : F) ≠ 0 := C.u.ne_zero
  intro ⟨hX, hY⟩
  have hx : x₁ = x₂ := mul_left_cancel₀ (pow_ne_zero 2 hu) (by linear_combination hX)
  subst hx
  rw [variableChange_negY] at hY
  exact hxy ⟨rfl, mul_left_cancel₀ (pow_ne_zero 3 hu) (by linear_combination hY)⟩

lemma variableChange_addX (x₁ x₂ ℓ : F) :
    W.toAffine.addX ((C.u : F) ^ 2 * x₁ + C.r) ((C.u : F) ^ 2 * x₂ + C.r) ((C.u : F) * ℓ + C.s)
      = (C.u : F) ^ 2 * (C • W).toAffine.addX x₁ x₂ ℓ + C.r := by
  simp [addX, variableChange_a₁, variableChange_a₂]
  field

lemma variableChange_negAddY (x₁ x₂ y₁ ℓ : F) :
    W.toAffine.negAddY ((C.u : F) ^ 2 * x₁ + C.r) ((C.u : F) ^ 2 * x₂ + C.r)
        ((C.u : F) ^ 3 * y₁ + (C.u : F) ^ 2 * C.s * x₁ + C.t) ((C.u : F) * ℓ + C.s)
      = (C.u : F) ^ 3 * (C • W).toAffine.negAddY x₁ x₂ y₁ ℓ
        + (C.u : F) ^ 2 * C.s * (C • W).toAffine.addX x₁ x₂ ℓ + C.t := by
  simp [negAddY, addX, variableChange_a₁, variableChange_a₂]
  field

lemma variableChange_addY (x₁ x₂ y₁ ℓ : F) :
    W.toAffine.addY ((C.u : F) ^ 2 * x₁ + C.r) ((C.u : F) ^ 2 * x₂ + C.r)
        ((C.u : F) ^ 3 * y₁ + (C.u : F) ^ 2 * C.s * x₁ + C.t) ((C.u : F) * ℓ + C.s)
      = (C.u : F) ^ 3 * (C • W).toAffine.addY x₁ x₂ y₁ ℓ
        + (C.u : F) ^ 2 * C.s * (C • W).toAffine.addX x₁ x₂ ℓ + C.t := by
  simp only [addY, variableChange_negAddY, variableChange_addX, variableChange_negY]

lemma variableChange_slope [DecidableEq F] {x₁ x₂ y₁ y₂ : F}
    (h₁ : (C • W).toAffine.Equation x₁ y₁) (h₂ : (C • W).toAffine.Equation x₂ y₂)
    (hxy : ¬(x₁ = x₂ ∧ y₁ = (C • W).toAffine.negY x₂ y₂)) :
    W.toAffine.slope ((C.u : F) ^ 2 * x₁ + C.r) ((C.u : F) ^ 2 * x₂ + C.r)
        ((C.u : F) ^ 3 * y₁ + (C.u : F) ^ 2 * C.s * x₁ + C.t)
        ((C.u : F) ^ 3 * y₂ + (C.u : F) ^ 2 * C.s * x₂ + C.t)
      = (C.u : F) * (C • W).toAffine.slope x₁ x₂ y₁ y₂ + C.s := by
  have hu : (C.u : F) ≠ 0 := C.u.ne_zero
  rcases eq_or_ne x₁ x₂ with rfl | hx
  · have hy : y₁ ≠ (C • W).toAffine.negY x₁ y₂ := fun h ↦ hxy ⟨rfl, h⟩
    obtain rfl := Y_eq_of_Y_ne h₁ h₂ rfl hy
    have hΦy : (C.u : F) ^ 3 * y₁ + (C.u : F) ^ 2 * C.s * x₁ + C.t
        ≠ W.toAffine.negY ((C.u : F) ^ 2 * x₁ + C.r)
            ((C.u : F) ^ 3 * y₁ + (C.u : F) ^ 2 * C.s * x₁ + C.t) := by
      rw [variableChange_negY]
      exact fun h ↦ hy (mul_left_cancel₀ (pow_ne_zero 3 hu) (by linear_combination h))
    rw [W.toAffine.slope_of_Y_ne rfl hΦy, (C • W).toAffine.slope_of_Y_ne rfl hy,
      ← mul_div_assoc, div_add' _ _ _ (sub_ne_zero.mpr hy),
      div_eq_div_iff (sub_ne_zero.mpr hΦy) (sub_ne_zero.mpr hy)]
    simp [negY, variableChange_a₁, variableChange_a₂, variableChange_a₃, variableChange_a₄]
    field
  · have hΦx : (C.u : F) ^ 2 * x₁ + C.r ≠ (C.u : F) ^ 2 * x₂ + C.r := by
      simpa [mul_right_inj' (pow_ne_zero 2 hu)] using hx
    rw [W.toAffine.slope_of_X_ne hΦx, (C • W).toAffine.slope_of_X_ne hx]
    have h1 := sub_ne_zero.mpr hΦx
    have h2 := sub_ne_zero.mpr hx
    field


lemma variableChange_equation (x y : F) :
    W.toAffine.Equation ((C.u : F) ^ 2 * x + C.r)
        ((C.u : F) ^ 3 * y + (C.u : F) ^ 2 * C.s * x + C.t)
      ↔ (C • W).toAffine.Equation x y := by
  have hu : (C.u : F) ≠ 0 := C.u.ne_zero
  simp only [equation_iff', variableChange_a₁, variableChange_a₂, variableChange_a₃,
    variableChange_a₄, variableChange_a₆, Units.val_inv_eq_inv_val, field]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩ <;> linear_combination h



namespace Point

variable [W.IsElliptic]


def mapVariableChangeFun : (C • W).toAffine.Point → W.toAffine.Point
  | .zero => .zero
  | .some x y h => .some ((C.u : F) ^ 2 * x + C.r)
      ((C.u : F) ^ 3 * y + (C.u : F) ^ 2 * C.s * x + C.t)
      (equation_iff_nonsingular.mp
        ((variableChange_equation W C x y).mpr (equation_iff_nonsingular.mpr h)))

@[simp] lemma mapVariableChangeFun_zero : mapVariableChangeFun W C 0 = 0 := rfl

lemma mapVariableChangeFun_some {x y : F} (h : (C • W).toAffine.Nonsingular x y) :
    mapVariableChangeFun W C (.some x y h)
      = .some ((C.u : F) ^ 2 * x + C.r) ((C.u : F) ^ 3 * y + (C.u : F) ^ 2 * C.s * x + C.t)
          (equation_iff_nonsingular.mp
            ((variableChange_equation W C x y).mpr (equation_iff_nonsingular.mpr h))) := rfl

lemma some_eq_some (W : WeierstrassCurve F) {x₁ x₂ y₁ y₂ : F} (hx : x₁ = x₂) (hy : y₁ = y₂)
    {h₁ : W.toAffine.Nonsingular x₁ y₁} {h₂ : W.toAffine.Nonsingular x₂ y₂} :
    (some x₁ y₁ h₁ : W.toAffine.Point) = some x₂ y₂ h₂ := by
  subst hx hy; rfl

lemma mapVariableChangeFun_injective :
    Function.Injective (mapVariableChangeFun W C) := by
  have hu : (C.u : F) ≠ 0 := C.u.ne_zero
  rintro (_ | ⟨x₁, y₁, h₁⟩) (_ | ⟨x₂, y₂, h₂⟩) h
  · rfl
  · simp [mapVariableChangeFun] at h
  · simp [mapVariableChangeFun] at h
  · rw [mapVariableChangeFun_some, mapVariableChangeFun_some] at h
    injection h with hX hY
    have hx : x₁ = x₂ := mul_left_cancel₀ (pow_ne_zero 2 hu) (by linear_combination hX)
    exact some_eq_some (C • W) hx
      (mul_left_cancel₀ (pow_ne_zero 3 hu) (by linear_combination hY - (C.u : F) ^ 2 * C.s * hx))

variable [DecidableEq F]


def equivOfEq {V V' : WeierstrassCurve F} (h : V = V') :
    V.toAffine.Point ≃+ V'.toAffine.Point := by
  subst h; exact AddEquiv.refl _

@[simp] lemma equivOfEq_some {V V' : WeierstrassCurve F} (h : V = V') {x y : F}
    (hns : V.toAffine.Nonsingular x y) :
    equivOfEq h (some x y hns) = some x y (h ▸ hns) := by
  subst h; rfl


def mapVariableChange : (C • W).toAffine.Point →+ W.toAffine.Point where
  toFun := mapVariableChangeFun W C
  map_zero' := rfl
  map_add' := by
    rintro (_ | ⟨x₁, y₁, h₁⟩) (_ | ⟨x₂, y₂, h₂⟩)
    any_goals rfl
    simp only [mapVariableChangeFun_some]
    have e₁ : (C • W).toAffine.Equation x₁ y₁ := equation_iff_nonsingular.mpr h₁
    have e₂ : (C • W).toAffine.Equation x₂ y₂ := equation_iff_nonsingular.mpr h₂
    by_cases hxy : x₁ = x₂ ∧ y₁ = (C • W).toAffine.negY x₂ y₂
    · rw [add_of_Y_eq hxy.1 hxy.2, mapVariableChangeFun_zero]
      refine (add_of_Y_eq ?_ ?_).symm
      · rw [hxy.1]
      · rw [variableChange_negY, hxy.2, hxy.1]
    · rw [add_some hxy, mapVariableChangeFun_some, add_some (variableChange_negY_ne W C hxy)]
      simp only [variableChange_slope W C e₁ e₂ hxy, variableChange_addX, variableChange_addY]


def equivVariableChange : (C • W).toAffine.Point ≃+ W.toAffine.Point :=
  have hright : ∀ P, mapVariableChangeFun W C
      (mapVariableChangeFun (C • W) C⁻¹ (equivOfEq (inv_smul_smul C W).symm P)) = P := by
    have hu : (C.u : F) ≠ 0 := C.u.ne_zero
    rintro (_ | ⟨X, Y, h⟩)
    · simp [← zero_def]
    · rw [equivOfEq_some, mapVariableChangeFun_some, mapVariableChangeFun_some]
      refine some_eq_some W ?_ ?_ <;>
        (simp only [VariableChange.inv_def, Units.val_inv_eq_inv_val]; field)
  { toFun := mapVariableChangeFun W C
    invFun := fun P ↦ mapVariableChangeFun (C • W) C⁻¹ (equivOfEq (inv_smul_smul C W).symm P)
    left_inv := Function.RightInverse.leftInverse_of_injective hright
      (mapVariableChangeFun_injective W C)
    right_inv := hright
    map_add' := (mapVariableChange W C).map_add' }


end Point

end WeierstrassCurve.Affine

end
end M4
section M5



section





section CommRing

variable {R : Type*} [CommRing R]


lemma sq_add_add_eq_mul_mul_of_mul_mul_eq_zero {a b c : R} (h : a * b * c = 0) :
    (a * b + a * c + b * c) ^ 2 = (b * c - a) * (a * c - b) * (a * b - c) := by
  linear_combination (a ^ 2 - a * b * c + 2 * a + b ^ 2 + 2 * b + c ^ 2 + 2 * c + 1) * h


lemma sq_add_mul_eq_mul_mul_of_mul_eq_zero {a b c d e : R} (had : a * d = 0)
    (h : b * c = d - e ^ 2 * a) : (d + e * a) ^ 2 = (d - a) * b * c := by
  grobner

end CommRing

namespace WeierstrassCurve.Affine

variable {K : Type*} [Field K] (W : Affine K)



open Polynomial


noncomputable abbrev f : K[X] := X ^ 3 + C W.a₂ * X ^ 2 + C W.a₄ * X + C W.a₆

lemma natDegree_f : W.f.natDegree = 3 := by
  simp only [f]
  compute_degree!

lemma monic_f : W.f.Monic := by
  simp only [f]
  monicity!

lemma f_ne_zero : W.f ≠ 0 := W.monic_f.ne_zero

lemma degree_f : W.f.degree = 3 := by
  rw [degree_eq_natDegree W.f_ne_zero, natDegree_f]; rfl


lemma discr_f : W.f.discr = W.a₂ ^ 2 * W.a₄ ^ 2 - 4 * W.a₄ ^ 3 - 4 * W.a₂ ^ 3 * W.a₆
    - 27 * W.a₆ ^ 2 + 18 * W.a₂ * W.a₄ * W.a₆ := by
  rw [Polynomial.discr_of_degree_eq_three W.degree_f]
  simp only [f, coeff_add, coeff_C_mul, coeff_X_pow, coeff_C, coeff_X]
  norm_num


lemma Δ_eq_discr_f [W.IsCharNeTwoNF] : W.Δ = 16 * W.f.discr := by
  rw [Δ_of_isCharNeTwoNF W, W.discr_f]; ring

lemma discr_f_ne_zero [W.IsElliptic] [W.IsCharNeTwoNF] : W.f.discr ≠ 0 := fun h ↦
  W.isUnit_Δ.ne_zero (by rw [W.Δ_eq_discr_f, h, mul_zero])


protected lemma two_ne_zero [W.IsElliptic] [W.IsCharNeTwoNF] : (2 : K) ≠ 0 := fun h2 ↦
  W.isUnit_Δ.ne_zero <| by rw [Δ_eq_discr_f]; grind [W.discr_f_ne_zero]

lemma derivative_f : derivative W.f = C 3 * X ^ 2 + C (2 * W.a₂) * X + C W.a₄ := by
  simp [f, C_ofNat]
  ring




lemma aeval_f_mul_add_aeval_derivative_f_mul_eq_discr {A : Type*} [CommRing A] [Algebra K A]
    (t : A) :
    aeval t W.f * ((18 * algebraMap K A W.a₄ - 6 * algebraMap K A W.a₂ ^ 2) * t
        + (15 * algebraMap K A W.a₂ * algebraMap K A W.a₄ - 4 * algebraMap K A W.a₂ ^ 3
          - 27 * algebraMap K A W.a₆))
      + aeval t (derivative W.f) * ((2 * algebraMap K A W.a₂ ^ 2 - 6 * algebraMap K A W.a₄) * t ^ 2
        + (2 * algebraMap K A W.a₂ ^ 3 - 7 * algebraMap K A W.a₂ * algebraMap K A W.a₄
          + 9 * algebraMap K A W.a₆) * t
        + (algebraMap K A W.a₂ ^ 2 * algebraMap K A W.a₄ - 4 * algebraMap K A W.a₄ ^ 2
          + 3 * algebraMap K A W.a₂ * algebraMap K A W.a₆)) = algebraMap K A W.f.discr := by
  rw [derivative_f, discr_f]
  simp only [f, map_add, map_mul, map_pow, map_sub, map_ofNat, aeval_C, aeval_X]
  ring

lemma separable_f [W.IsElliptic] [W.IsCharNeTwoNF] : W.f.Separable := by
  have h := W.aeval_f_mul_add_aeval_derivative_f_mul_eq_discr (X : K[X])
  simp only [aeval_X_left, AlgHom.id_apply, algebraMap_eq] at h
  obtain ⟨d, c, h⟩ : ∃ d c : K[X], W.f * d + derivative W.f * c = C W.f.discr := ⟨_, _, h⟩
  refine ⟨C W.f.discr⁻¹ * d, C W.f.discr⁻¹ * c, ?_⟩
  rw [mul_assoc, mul_assoc, ← mul_add, mul_comm d, mul_comm c, h, ← C_mul,
    inv_mul_cancel₀ W.discr_f_ne_zero, C_1]

lemma squarefree_f [W.IsElliptic] [W.IsCharNeTwoNF] : Squarefree W.f :=
  (separable_f W).squarefree

lemma eval_f (x : K) : W.f.eval x = x ^ 3 + W.a₂ * x ^ 2 + W.a₄ * x + W.a₆ := by simp [f]

lemma map_eval_f {L : Type*} [CommRing L] [Algebra K L] (x : K) :
    algebraMap K L (W.f.eval x) = algebraMap K L x ^ 3 +
      algebraMap K L W.a₂ * algebraMap K L x ^ 2 +
      algebraMap K L W.a₄ * algebraMap K L x + algebraMap K L W.a₆ := by
  simp [f]

lemma equation_iff_eval_f_eq_sq [W.IsCharNeTwoNF] (x y : K) :
    W.Equation x y ↔ W.f.eval x = y ^ 2 := by
  rw [equation_iff x y, eq_comm]
  simp [f]

@[simp]
lemma negY_of_isCharNeTwoNF [W.IsCharNeTwoNF] (x y : K) : W.negY x y = -y := by
  rw [negY, a₁_of_isCharNeTwoNF, a₃_of_isCharNeTwoNF]
  ring


lemma slope_self_of_isCharNeTwoNF [DecidableEq K] [W.IsCharNeTwoNF] {x y : K}
    (hy : y ≠ W.negY x y) :
    W.slope x x y y = (3 * x ^ 2 + 2 * W.a₂ * x + W.a₄) / (2 * y) := by
  rw [slope_of_Y_ne rfl hy, negY_of_isCharNeTwoNF, a₁_of_isCharNeTwoNF, zero_mul, sub_zero,
    sub_neg_eq_add, ← two_mul]


lemma ne_zero_of_eval_f_ne_zero [W.IsCharNeTwoNF] {x y : K} (h : W.Equation x y)
    (hx : W.f.eval x ≠ 0) : y ≠ 0 :=
  fun h0 ↦ hx <| by simp [(equation_iff_eval_f_eq_sq W x y).mp h, h0]


noncomputable abbrev fCofactor (x : K) : K[X] :=
  X ^ 2 + C (x + W.a₂) * X + C (x ^ 2 + W.a₂ * x + W.a₄)

lemma natDegree_fCofactor (x : K) : (W.fCofactor x).natDegree = 2 := by
  simp only [fCofactor]
  compute_degree!

lemma monic_fCofactor (x : K) : (W.fCofactor x).Monic := by
  simp only [fCofactor]
  monicity!

lemma eval_fCofactor_self (x : K) :
    (W.fCofactor x).eval x = 3 * x ^ 2 + 2 * W.a₂ * x + W.a₄ := by
  simp [fCofactor]
  ring

lemma fCofactor_mul_eq (x : K) : W.fCofactor x * (X - C x) = W.f - C (W.f.eval x) := by
  simp [fCofactor, f]
  algebra


lemma C_sub_X_mul_eq_C_sub_fCofactor (x : K) :
    (C x - X) * (X + C (2 * x + W.a₂)) = C (3 * x ^ 2 + 2 * W.a₂ * x + W.a₄) - W.fCofactor x := by
  simp only [fCofactor, C_eq_algebraMap]
  algebra

lemma f_eq_mul_of_eval_eq_zero {x : K} (hx : W.f.eval x = 0) :
    W.f = W.fCofactor x * (X - C x) := by
  simp [fCofactor_mul_eq, hx]

lemma discr_fCofactor (x : K) :
    (W.fCofactor x).discr = (x + W.a₂) ^ 2 - 4 * (x ^ 2 + W.a₂ * x + W.a₄) := by
  have hdeg : (W.fCofactor x).degree = 2 := by
    rw [degree_eq_natDegree (W.monic_fCofactor x).ne_zero, W.natDegree_fCofactor x]; rfl
  rw [discr_of_degree_eq_two hdeg]
  simp only [fCofactor, coeff_add, coeff_C_mul, coeff_X_pow, coeff_C, coeff_X]
  norm_num


lemma discr_f_eq_discr_fCofactor_mul_sq {x : K} (hx : W.f.eval x = 0) :
    W.f.discr = (W.fCofactor x).discr * (3 * x ^ 2 + 2 * W.a₂ * x + W.a₄) ^ 2 := by
  conv_lhs => rw [W.f_eq_mul_of_eval_eq_zero hx, mul_comm]
  rw [discr_X_sub_C_mul (W.monic_fCofactor x) (by rw [W.natDegree_fCofactor]; norm_num) x,
    W.eval_fCofactor_self x]


private lemma f_dvd_of_fCofactor_dvd {x r s : K} (hx : W.f.eval x = 0) (hr : r ≠ 0)
    (hdvd : W.fCofactor x ∣ (C r * X + C s) ^ 2 - (C x - X)) :
    W.f ∣ (X - C (-s / r)) ^ 2 * (X - C x) - -(C (1 / r) * X + C (-x / r)) ^ 2 := by
  obtain ⟨q, hq⟩ := hdvd
  have hu : C r * C r⁻¹ = 1 := by rw [← C_mul, mul_inv_cancel₀ hr, C_1]
  refine ⟨C (r⁻¹ ^ 2) * q, ?_⟩
  rw [W.f_eq_mul_of_eval_eq_zero hx]
  simp only [div_eq_mul_inv, map_mul, map_neg, one_mul, map_pow]
  grobner


private lemma mk_sq_ne_mk_C_sub_X {g : K[X]} (hg : g.Monic) (hg2 : 2 ≤ g.natDegree) {q : K[X]}
    (hq : 2 * q.natDegree < g.natDegree) (x : K) :
    AdjoinRoot.mk g q ^ 2 ≠ AdjoinRoot.mk g (C x - X) := by
  have hx : (C x - X).natDegree = 1 := by compute_degree!
  rw [← map_pow, Ne, AdjoinRoot.mk_eq_mk_iff_of_degree_lt hg
    (degree_lt_degree (natDegree_pow_le.trans_lt hq)) (degree_lt_degree (by lia))]
  intro h
  have := congrArg natDegree h
  rw [natDegree_pow, hx] at this
  lia

lemma fCofactor_eq_of_f_eq {xP xQ xR : K} (hf : W.f = (X - C xP) * (X - C xQ) * (X - C xR)) :
    W.fCofactor xP = (X - C xQ) * (X - C xR) ∧ W.fCofactor xQ = (X - C xP) * (X - C xR) ∧
      W.fCofactor xR = (X - C xP) * (X - C xQ) := by
  have key {u v w : K} (h : W.f = (X - C u) * ((X - C v) * (X - C w))) :
      W.fCofactor u = (X - C v) * (X - C w) := by
    have h₀ : W.f.eval u = 0 := by rw [h]; simp
    refine mul_left_cancel₀ (X_sub_C_ne_zero u) ?_
    rw [← h, W.f_eq_mul_of_eval_eq_zero h₀, mul_comm]
  exact ⟨key <| by rw [hf]; ring, key <| by rw [hf]; ring, key <| by rw [hf]; ring⟩


lemma deriv_f_ne_zero [W.IsElliptic] [W.IsCharNeTwoNF] {x : K} (hx : W.f.eval x = 0) :
    3 * x ^ 2 + 2 * W.a₂ * x + W.a₄ ≠ 0 := by
  have h := W.aeval_f_mul_add_aeval_derivative_f_mul_eq_discr x
  simp only [coe_aeval_eq_eval, Algebra.algebraMap_self, RingHom.id_apply, hx, zero_mul, zero_add,
    derivative_f, eval_add, eval_mul, eval_C, eval_X, eval_pow] at h
  exact left_ne_zero_of_mul (h ▸ W.discr_f_ne_zero)


abbrev A : Type _ := AdjoinRoot W.f


lemma exists_mk_eq (a : W.A) :
    ∃ r s t, a = AdjoinRoot.mk W.f (C r * X ^ 2 + C s * X + C t) := by
  obtain ⟨p, hp, rfl⟩ := AdjoinRoot.exists_degree_lt_mk_eq W.monic_f a
  rw [degree_eq_natDegree W.monic_f.ne_zero, natDegree_f] at hp
  exact ⟨_, _, _, congrArg (AdjoinRoot.mk W.f) <|
    eq_quadratic_of_degree_le_two <| Order.lt_succ_iff.mp hp⟩

lemma exists_X_sub_C_mul_eq (r s t : K) (hr : r ≠ 0) :
    ∃ ξ l m, AdjoinRoot.mk W.f (X - C ξ) * AdjoinRoot.mk W.f (C r * X ^ 2 + C s * X + C t) =
       AdjoinRoot.mk W.f (C l * X + C m) := by
  have hu : C r * C r⁻¹ = 1 := by rw [← C_mul, mul_inv_cancel₀ hr, C_1]
  refine ⟨s / r - W.a₂, t - W.a₄ * r - s ^ 2 / r + W.a₂ * s,
    -W.a₆ * r - t * s / r + W.a₂ * t, ?_⟩
  rw [← map_mul, ← sub_eq_zero, ← map_sub, AdjoinRoot.mk_eq_zero]
  refine ⟨C r, ?_⟩
  simp only [f, div_eq_mul_inv, map_sub, map_add, map_mul, map_pow, map_neg]
  grobner


abbrev A' (x : K) : Type _ := AdjoinRoot (W.fCofactor x)

lemma exists_mk_eq' {x : K} (a : W.A' x) :
    ∃ r s, a = AdjoinRoot.mk (W.fCofactor x) (C r * X + C s) := by
  obtain ⟨p, hp, rfl⟩ := AdjoinRoot.exists_degree_lt_mk_eq (W.monic_fCofactor x) a
  rw [degree_eq_natDegree (W.monic_fCofactor x).ne_zero, natDegree_fCofactor] at hp
  exact ⟨_, _, congrArg (AdjoinRoot.mk (W.fCofactor x)) <|
    eq_X_add_C_of_natDegree_le_one <| natDegree_le_of_degree_le <| Order.lt_succ_iff.mp hp⟩


noncomputable def equivProdA' [W.IsElliptic] [W.IsCharNeTwoNF] {x : K} (hx : W.f.eval x = 0) :
    W.A ≃+* K × W.A' x :=
  let eA : W.A ≃+* K[X] ⧸ (Ideal.span {X - C x} * Ideal.span {W.fCofactor x}) :=
    Ideal.quotEquivOfEq <| by
      rw [Ideal.span_singleton_mul_span_singleton, mul_comm, ← W.f_eq_mul_of_eval_eq_zero hx]
  have H : IsCoprime (Ideal.span {X - C x}) (Ideal.span {W.fCofactor x}) :=
    (Ideal.isCoprime_span_singleton_iff _ _).mpr <|
      (W.f_eq_mul_of_eval_eq_zero hx ▸ separable_f W).isCoprime.symm
  eA.trans <|
    (Ideal.quotientMulEquivQuotientProd (Ideal.span {X - C x}) (Ideal.span {W.fCofactor x})
      H).trans <|
    RingEquiv.prodCongr (Polynomial.quotientSpanXSubCAlgEquiv x |>.toRingEquiv) (RingEquiv.refl _)

lemma equivProdA'_apply [W.IsElliptic] [W.IsCharNeTwoNF] {x : K} (hx : W.f.eval x = 0) (p : K[X]) :
    W.equivProdA' hx (AdjoinRoot.mk W.f p) = (p.eval x, AdjoinRoot.mk (W.fCofactor x) p) :=
  rfl

lemma mk_eq_mk_iff [W.IsElliptic] [W.IsCharNeTwoNF] {x : K} (hx : W.f.eval x = 0) {p q : K[X]} :
    AdjoinRoot.mk W.f p = AdjoinRoot.mk W.f q ↔
      p.eval x = q.eval x ∧ AdjoinRoot.mk (W.fCofactor x) p = AdjoinRoot.mk (W.fCofactor x) q := by
  rw [← EquivLike.apply_eq_iff_eq <| W.equivProdA' hx]
  simpa only [equivProdA'_apply] using Prod.mk_inj

lemma isUnit_mk_iff [W.IsElliptic] [W.IsCharNeTwoNF] {x : K} (hx : W.f.eval x = 0) {p : K[X]} :
    IsUnit (AdjoinRoot.mk W.f p) ↔
      IsUnit (p.eval x) ∧ IsUnit (AdjoinRoot.mk (W.fCofactor x) p) := by
  let e := W.equivProdA' hx
  refine ⟨fun H ↦ ?_, fun H ↦ ?_⟩
  · have : IsUnit (e _) := e.toRingHom.isUnit_map H
    rwa [W.equivProdA'_apply hx, Prod.isUnit_iff] at this
  · have : IsUnit (eval x p, AdjoinRoot.mk (W.fCofactor x) p) := by rwa [Prod.isUnit_iff]
    have : IsUnit (e.symm _) := e.symm.toRingHom.isUnit_map this
    convert this
    rw [RingEquiv.eq_symm_apply, W.equivProdA'_apply hx]

variable {W}

lemma isUnit_mk_sub_X_of_eval_f_ne_zero {x : K} (h : W.f.eval x ≠ 0) :
    IsUnit <| AdjoinRoot.mk W.f (C x - X) := by
  refine .of_mul_eq_one (AdjoinRoot.mk W.f (C (W.f.eval x)⁻¹ * W.fCofactor x)) ?_
  rw [← map_mul, mul_left_comm,
    show (1 : W.A) = AdjoinRoot.mk W.f (1 - C (eval x W.f)⁻¹ * W.f) by simp]
  congr 1
  have h1 : (C x - X) * W.fCofactor x = C (W.f.eval x) - W.f := by
    linear_combination -W.fCofactor_mul_eq x
  rw [h1, mul_sub, ← C_mul, inv_mul_cancel₀ h, map_one]

section

variable [W.IsCharNeTwoNF]

lemma y_eq_zero_of_eval_f_eq_zero {x y : K} (h : W.Equation x y) (hf : W.f.eval x = 0) :
    y = 0 := by
  rwa [equation_iff_eval_f_eq_sq, hf, eq_comm, sq_eq_zero_iff] at h

variable [W.IsElliptic]

lemma isUnit_mk_sub_X_add_fCofactor_of_eval_f_eq_zero {x : K} (h : W.f.eval x = 0) :
    IsUnit <| AdjoinRoot.mk W.f <| C x - X + W.fCofactor x := by
  have H : 3 * x ^ 2 + 2 * W.a₂ * x + W.a₄ ≠ 0 := deriv_f_ne_zero W h
  rw [isUnit_mk_iff W h, map_add, AdjoinRoot.mk_self, add_zero]
  refine ⟨?_, .of_mul_eq_one (AdjoinRoot.mk _
    (C (3 * x ^ 2 + 2 * W.a₂ * x + W.a₄)⁻¹ * (X + C (2 * x + W.a₂)))) ?_⟩
  · simpa [isUnit_iff_ne_zero, W.eval_fCofactor_self] using H
  · rw [← map_mul, mul_left_comm, W.C_sub_X_mul_eq_C_sub_fCofactor, mul_sub, ← C_mul]
    simp [inv_mul_cancel₀ H]



end




abbrev M : Type _ := Units.modPow W.A 2

lemma M.sq_eq_one (m : W.M) : m ^ 2 = 1 := Units.modPow.pow_eq_one m

lemma M.mul_self (m : W.M) : m * m = 1 := by rw [← sq, sq_eq_one]


variable [DecidableEq K] [W.IsCharNeTwoNF]

section μ₀

variable [W.IsElliptic]


noncomputable def μX (x : K) : W.M :=
  if hx : W.f.eval x = 0
    then (isUnit_mk_sub_X_add_fCofactor_of_eval_f_eq_zero hx).unit
    else (isUnit_mk_sub_X_of_eval_f_ne_zero hx).unit

@[simp] lemma μX_of_eval_f_eq_zero {x : K} (hx : W.f.eval x = 0) :
    W.μX x = (isUnit_mk_sub_X_add_fCofactor_of_eval_f_eq_zero hx).unit := by
  simp only [μX, dif_pos hx]

@[simp] lemma μX_of_eval_f_ne_zero {x : K} (hx : W.f.eval x ≠ 0) :
    W.μX x = (isUnit_mk_sub_X_of_eval_f_ne_zero hx).unit := by
  simp only [μX, dif_neg hx]


noncomputable def μ₀ : W.Point → W.M
  | 0 => 1
  | .some x _ _ => W.μX x

@[simp] lemma μ₀_zero : W.μ₀ 0 = 1 := rfl

@[simp] lemma μ₀_some {x y : K} (h : W.Nonsingular x y) : W.μ₀ (.some x y h) = W.μX x := rfl

end μ₀




lemma Point.exists_eq_f_sub_sq_of_add_add_eq_zero {xP yP xQ yQ xR yR : K}
    (hP : W.Nonsingular xP yP) (hQ : W.Nonsingular xQ yQ) (hR : W.Nonsingular xR yR)
    (hPQR : some xP yP hP + some xQ yQ hQ + some xR yR hR = 0) :
    ∃ pol, (X - C xP) * (X - C xQ) * (X - C xR) = W.f - pol ^ 2 ∧ pol.natDegree ≤ 1 := by
  refine ⟨linePolynomial xP yP <| W.slope xP xQ yP yQ, ?_, ?_⟩
  · have hgeneric : ¬(xP = xQ ∧ yP = W.negY xQ yQ) := by
      by_contra H
      simp [add_of_Y_eq H.1 H.2] at hPQR
    have := addPolynomial_slope hP.1 hQ.1 hgeneric |>.symm
    rw [neg_eq_iff_eq_neg] at this
    convert this using 1
    · congr
      rw [add_eq_zero_iff_eq_neg, neg_some, add_some hgeneric] at hPQR
      grind
    · simp [addPolynomial, polynomial]
  · simp only [linePolynomial, natDegree_add_C]
    compute_degree

open Point in
private lemma xQ_ne_xP_of_eval_f_eq_zero {xP yP xQ yQ xR yR : K} (hP : W.Nonsingular xP yP)
    (hQ : W.Nonsingular xQ yQ) (hR : W.Nonsingular xR yR)
    (hPQR : some xP yP hP + some xQ yQ hQ + some xR yR hR = 0) (h : W.f.eval xP = 0) :
    xQ ≠ xP := by
  contrapose! hPQR
  rw! [hPQR] at hQ ⊢
  rw! [y_eq_zero_of_eval_f_eq_zero hP.1 h, y_eq_zero_of_eval_f_eq_zero hQ.1 h]
  rw [add_self_of_Y_eq <| by simp, zero_add]
  exact some_ne_zero hR

open Point in

private lemma f_eq_prod_of_eval_f_eq_zero {xP yP xQ yQ xR yR : K} (hP : W.Nonsingular xP yP)
    (hQ : W.Nonsingular xQ yQ) (hR : W.Nonsingular xR yR)
    (hPQR : some xP yP hP + some xQ yQ hQ + some xR yR hR = 0) (h₁ : W.f.eval xP = 0)
    (h₂ : W.f.eval xQ = 0) :
    W.f = (X - C xP) * (X - C xQ) * (X - C xR) := by
  have hPQ : xQ ≠ xP := xQ_ne_xP_of_eval_f_eq_zero hP hQ hR hPQR h₁
  obtain ⟨pol, hpol, hpol₁⟩ := Point.exists_eq_f_sub_sq_of_add_add_eq_zero hP hQ hR hPQR
  have hpol₀ : pol = 0 := by
    refine pol.eq_zero_of_natDegree_lt_card_of_eval_eq_zero' {xP, xQ} (fun x hx ↦ ?_) ?_
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      apply_fun (·.eval x) at hpol
      rcases hx with rfl | rfl <;>
        rw [eval_sub, ‹eval x (f W) = 0›] at hpol <;>
        simpa using hpol
    · grind
  rwa [hpol₀, zero_pow two_ne_zero, sub_zero, eq_comm] at hpol


private lemma exists_pol_of_eq_two_smul {x y : K} (h : W.Nonsingular x y) {P : W.Point}
    (hP : Point.some x y h = 2 • P) :
    ∃ ξ l m, (X - C ξ) ^ 2 * (X - C x) = W.f - (C l * X + C m) ^ 2 := by
  match P with
  | 0 => simp at hP 
  | .some ξ η h' =>
    rw [← sub_eq_zero, sub_eq_add_neg, two_smul, neg_add, ← add_assoc, add_rotate,
      Point.neg_some] at hP
    have H : W.Nonsingular ξ (W.negY ξ η) := (nonsingular_neg ξ η).mpr h'
    obtain ⟨pol, hpol, hpol₁⟩ := Point.exists_eq_f_sub_sq_of_add_add_eq_zero H H h hP
    rw [← sq] at hpol
    obtain ⟨l, m, rfl⟩ := exists_eq_X_add_C_of_natDegree_le_one hpol₁
    exact ⟨_, _, _, hpol⟩

variable [W.IsElliptic]

section μ₀_helper_lemmas

open Point

lemma μ₀_mul_eq_one (P : W.Point) : W.μ₀ P * W.μ₀ (-P) = 1 := by
  match P with
  | 0 => simp
  | .some x y h => rw [Point.neg_some h, μ₀_some, μ₀_some, M.mul_self]

variable {xP yP xQ yQ xR yR : K} (hP : W.Nonsingular xP yP) (hQ : W.Nonsingular xQ yQ)
  (hR : W.Nonsingular xR yR) (hPQR : some xP yP hP + some xQ yQ hQ + some xR yR hR = 0)

include hPQR

private lemma μX_mul_mul_eq_one_of_eval_f_eq_zero_of_eval_f_eq_zero (h₁ : W.f.eval xP = 0)
    (h₂ : W.f.eval xQ = 0) :
    W.μX xP * W.μX xQ * W.μX xR = 1 := by
  have hf := f_eq_prod_of_eval_f_eq_zero hP hQ hR hPQR h₁ h₂
  have h₃ : W.f.eval xR = 0 := by rw [hf]; simp
  obtain ⟨hfcP, hfcQ, hfcR⟩ := W.fCofactor_eq_of_f_eq hf
  rw [μX_of_eval_f_eq_zero h₁, μX_of_eval_f_eq_zero h₂, μX_of_eval_f_eq_zero h₃,
    Units.modPow.unit_mul_unit_mul_unit_eq_one_iff]
  simp only [hfcP, hfcQ, hfcR,
    show ∀ (a b c : K), C a - X + (X - C b) * (X - C c) =
      (X - C b) * (X - C c) - (X - C a) by intro a b c; ring]
  rw [map_sub, map_sub _ _ (X - C xQ), map_sub _ _ (X - C xR)]
  simp only [map_mul]
  rw [← sq_add_add_eq_mul_mul_of_mul_mul_eq_zero <| by rw [← map_mul, ← map_mul, ← hf]; simp]
  exact ⟨_, rfl⟩


private lemma μX_mul_mul_eq_one_of_eval_f_eq_zero_of_ne_of_ne (h : W.f.eval xP = 0)
    (hQ₀ : W.f.eval xQ ≠ 0) (hR₀ : W.f.eval xR ≠ 0) :
    W.μX xP * W.μX xQ * W.μX xR = 1 := by
  rw [μX_of_eval_f_eq_zero h, μX_of_eval_f_ne_zero hQ₀, μX_of_eval_f_ne_zero hR₀,
    Units.modPow.unit_mul_unit_mul_unit_eq_one_iff]
  obtain ⟨pol, hpol, hpol₁⟩ := Point.exists_eq_f_sub_sq_of_add_add_eq_zero hP hQ hR hPQR
  obtain ⟨γ, rfl⟩ : ∃ γ, pol = C γ * (X - C xP) := by
    apply_fun (·.eval xP) at hpol
    rw [eval_sub, h] at hpol
    exact exists_eq_C_mul_X_sub_C_of_natDegree_le_one hpol₁ (by simpa using hpol)
  rw [W.f_eq_mul_of_eval_eq_zero h, mul_assoc, mul_comm (W.fCofactor _),
    show (C γ * (X - C xP)) ^ 2 = (X - C xP) * (C γ ^ 2 * (X - C xP)) by ring, ← mul_sub] at hpol
  replace hpol := mul_left_cancel₀ (X_sub_C_ne_zero xP) hpol
  simp only [← map_mul]
  rw [show (C xP - X + fCofactor W xP) * (C xQ - X) * (C xR - X) =
    (fCofactor W xP - (X - C xP)) * (X - C xQ) * (X - C xR) by ring, map_mul, map_mul, map_sub]
  rw [← sq_add_mul_eq_mul_mul_of_mul_eq_zero (e := AdjoinRoot.mk W.f (C γ)) ?H₁ ?H₂]
  case H₁ =>
    rw [← map_mul, mul_comm, ← f_eq_mul_of_eval_eq_zero W h]
    simp
  case H₂ => simp only [← map_mul, ← map_pow, ← map_sub, hpol]
  exact ⟨_, rfl⟩

private lemma μX_mul_mul_eq_one_of_eval_f_eq_zero (h : W.f.eval xP = 0) :
    W.μX xP * W.μX xQ * W.μX xR = 1 := by
  by_cases hQ₀ : W.f.eval xQ = 0
  · exact μX_mul_mul_eq_one_of_eval_f_eq_zero_of_eval_f_eq_zero hP hQ hR hPQR h hQ₀
  by_cases hR₀ : W.f.eval xR = 0
  · rw [mul_right_comm]
    rw [add_right_comm] at hPQR
    exact μX_mul_mul_eq_one_of_eval_f_eq_zero_of_eval_f_eq_zero hP hR hQ hPQR h hR₀
  exact μX_mul_mul_eq_one_of_eval_f_eq_zero_of_ne_of_ne hP hQ hR hPQR h hQ₀ hR₀

lemma μX_mul_mul_eq_one : W.μX xP * W.μX xQ * W.μX xR = 1 := by
  rcases eq_or_ne (W.f.eval xP) 0 with HP | HP
  · exact μX_mul_mul_eq_one_of_eval_f_eq_zero hP hQ hR hPQR HP
  rcases eq_or_ne (W.f.eval xQ) 0 with HQ | HQ
  · rw [mul_comm (W.μX xP)]
    rw [add_comm (Point.some xP ..)] at hPQR
    exact μX_mul_mul_eq_one_of_eval_f_eq_zero hQ hP hR hPQR HQ
  rcases eq_or_ne (W.f.eval xR) 0 with HR | HR
  · rw [mul_comm, ← mul_assoc]
    rw [add_comm, ← add_assoc] at hPQR
    exact μX_mul_mul_eq_one_of_eval_f_eq_zero hR hP hQ hPQR HR
  rw [μX_of_eval_f_ne_zero HP, μX_of_eval_f_ne_zero HQ, μX_of_eval_f_ne_zero HR,
    Units.modPow.unit_mul_unit_mul_unit_eq_one_iff]
  obtain ⟨pol, hpol, hpol₁⟩ := Point.exists_eq_f_sub_sq_of_add_add_eq_zero hP hQ hR hPQR
  simp only [← map_mul, hpol, neg_sub,
    show (C xP - X) * (C xQ - X) * (C xR - X) = -((X - C xP) * (X - C xQ) * (X - C xR))
      by algebra]
  simp

end μ₀_helper_lemmas

lemma μ₀_mul_mul_eq_one_of_add_add_eq_zero {P Q R : W.Point} (hPQR : P + Q + R = 0) :
    μ₀ P * μ₀ Q * μ₀ R = 1 := by
  match P, Q, R with
  | 0, _, _ =>
    rw [zero_add, add_eq_zero_iff_eq_neg'] at hPQR
    rw [μ₀_zero, one_mul, hPQR, μ₀_mul_eq_one]
  | .some .., 0, _
  | .some .., .some .., 0 =>
    rw [add_zero, add_eq_zero_iff_eq_neg'] at hPQR
    rw [μ₀_zero, mul_one, hPQR, μ₀_mul_eq_one]
  | .some xP yP hP, .some xQ yQ hQ, .some xR yR hR =>
    simp only [μ₀_some]
    exact μX_mul_mul_eq_one hP hQ hR hPQR


noncomputable def μ : Multiplicative W.Point →* W.M :=
  .ofMapMulMulEqOne (f := μ₀ ∘ Multiplicative.toAdd) (by simp) fun P' Q' R' ↦ by
    simp_rw [← toAdd_eq_zero, toAdd_mul, Function.comp_apply]
    exact μ₀_mul_mul_eq_one_of_add_add_eq_zero

@[simp]
lemma μ_apply (P : W.Point) : μ (.ofAdd P) = μ₀ P := rfl

@[simp]
lemma μ₀_two_nsmul (P : W.Point) : W.μ₀ (2 • P) = 1 := by
  rw [← μ_apply, ofAdd_nsmul, map_pow, M.sq_eq_one]




private lemma exists_eq_two_smul_of_identities {x y ξ l m : K} (h : W.Nonsingular x y)
    (H₂ : x + 2 * ξ = l ^ 2 - W.a₂) (H₁ : 2 * x * ξ + ξ ^ 2 = W.a₄ - 2 * l * m)
    (H₀ : x * ξ ^ 2 = -W.a₆ + m ^ 2) :
    ∃ P, Point.some x y h = 2 • P := by
  
  have hy₀ : l * ξ + m ≠ 0 := fun h0 ↦ W.deriv_f_ne_zero (x := ξ)
    (by rw [eval_f]; linear_combination ξ ^ 2 * H₂ - ξ * H₁ + H₀ + (l * ξ + m) * h0)
    (by linear_combination 2 * ξ * H₂ - H₁ + 2 * l * h0)
  have h2y : 2 * (l * ξ + m) ≠ 0 := mul_ne_zero W.two_ne_zero hy₀
  have hy : l * ξ + m ≠ W.negY ξ (l * ξ + m) :=
    sub_ne_zero.mp <| by rwa [negY_of_isCharNeTwoNF, sub_neg_eq_add, ← two_mul]
  have hsl : W.slope ξ ξ (l * ξ + m) (l * ξ + m) = l := by
    rw [W.slope_self_of_isCharNeTwoNF hy, div_eq_iff h2y]
    linear_combination 2 * ξ * H₂ - H₁
  let P : W.Point := .some ξ (l * ξ + m) <| equation_iff_nonsingular.mp <| by
    rw [equation_iff_eval_f_eq_sq, eval_f]; linear_combination ξ ^ 2 * H₂ - ξ * H₁ + H₀
  suffices .some x y h = 2 • P ∨ .some x y h = 2 • (-P) from this.casesOn (⟨_, ·⟩) (⟨_, ·⟩)
  simp only [smul_neg, P, two_smul, Point.add_self_of_Y_ne hy, ← Point.X_eq_iff, hsl, addX,
    a₁_of_isCharNeTwoNF, zero_mul, add_zero]
  linear_combination H₂


lemma exists_eq_two_smul_iff {x y : K} (h : W.Nonsingular x y) :
    (∃ P, Point.some x y h = 2 • P) ↔
      ∃ ξ l m, (X - C ξ) ^ 2 * (X - C x) = W.f - (C l * X + C m) ^ 2 := by
  refine ⟨fun ⟨P, hP⟩ ↦ exists_pol_of_eq_two_smul h hP, fun ⟨ξ, l, m, H⟩ ↦ ?_⟩
  have H' : X ^ 3 - C (x + 2 * ξ) * X ^ 2 + C (2 * x * ξ + ξ ^ 2) * X - C (x * ξ ^ 2) =
      X ^ 3 - C (l ^ 2 - W.a₂) * X ^ 2 + C (W.a₄ - 2 * l * m) * X - C (-W.a₆ + m ^ 2) := by
    simp only [f] at H
    convert H using 1 <;> { simp only [C_eq_algebraMap]; algebra }
  replace H' n := congrArg (fun p ↦ p.coeff n) H'
  simp only [coeff_sub, coeff_add, coeff_X_pow, coeff_C_mul_X_pow, coeff_C_mul_X, coeff_C] at H'
  exact exists_eq_two_smul_of_identities h (by simpa using congrArg (-·) (H' 2))
    (by simpa using H' 1) (by simpa using congrArg (-·) (H' 0))


lemma exists_eq_two_smul_iff' {x y : K} (h : W.Nonsingular x y) :
    (∃ P, Point.some x y h = 2 • P) ↔
      ∃ ξ l m, AdjoinRoot.mk W.f ((X - C ξ) ^ 2 * (X - C x)) =
        AdjoinRoot.mk W.f (-(C l * X + C m) ^ 2) := by
  rw [exists_eq_two_smul_iff]
  refine ⟨fun ⟨ξ, l, m, H⟩ ↦ ⟨ξ, l, m, ?_⟩, fun ⟨ξ, l, m, H⟩ ↦ ⟨ξ, l, m, ?_⟩⟩
  · rw [H, map_sub, sub_eq_add_neg, map_neg, add_eq_right]
    simp
  · rw [AdjoinRoot.mk_eq_mk, sub_neg_eq_add] at H
    have hmon : ((X - C ξ) ^ 2 * (X - C x) + (C l * X + C m) ^ 2).Monic := by monicity!
    have hf := eq_of_dvd_of_natDegree_le_of_leadingCoeff H
      (by rw [natDegree_f]; compute_degree!) (by rw [W.monic_f.leadingCoeff, hmon.leadingCoeff])
    linear_combination -hf

section kernel

variable {x y : K} (h : W.Nonsingular x y)

include h

private lemma eq_two_smul_of_μ_eq_one_of_ne (hμ : (μ <| .ofAdd <| .some x y h) = 1)
    (hx : W.f.eval x ≠ 0) : ∃ P : W.Point, .some x y h = 2 • P := by
  rw [exists_eq_two_smul_iff']
  rw [μ_apply, μ₀_some, μX_of_eval_f_ne_zero hx, Units.modPow.unit_eq_one_iff] at hμ
  obtain ⟨z, hz⟩ := hμ
  obtain ⟨r, s, t, rfl⟩ := W.exists_mk_eq z
  have hr : r ≠ 0 := by
    rintro rfl
    simp only [map_zero, zero_mul, zero_add] at hz
    exact mk_sq_ne_mk_C_sub_X W.monic_f (by rw [natDegree_f]; norm_num)
      (by have := natDegree_linear_le (a := s) (b := t); rw [natDegree_f]; lia) x hz
  obtain ⟨ξ, l, m, H⟩ := W.exists_X_sub_C_mul_eq r s t hr
  rw [← map_mul] at H
  refine ⟨ξ, l, m, ?_⟩
  apply_fun (fun p ↦ AdjoinRoot.mk W.f (X - C ξ) ^ 2 * p) at hz
  rw [← neg_inj, eq_comm, ← map_pow, ← map_mul, ← map_neg] at hz
  conv_rhs at hz => rw [← map_pow, ← map_mul, ← mul_pow, map_pow, H, ← map_pow, ← map_neg]
  convert hz
  ring

private lemma eq_two_smul_of_μ_eq_one_of_eq (hμ : (μ <| .ofAdd <| .some x y h) = 1)
    (hx : W.f.eval x = 0) : ∃ P : W.Point, .some x y h = 2 • P := by
  rw [exists_eq_two_smul_iff']
  rw [μ_apply, μ₀_some, μX_of_eval_f_eq_zero hx, Units.modPow.unit_eq_one_iff] at hμ
  obtain ⟨z, hz⟩ := hμ
  obtain ⟨p, rfl⟩ := AdjoinRoot.mk_surjective z
  obtain ⟨r, s, hrs⟩ := W.exists_mk_eq' (AdjoinRoot.mk (W.fCofactor x) p)
  rw [← map_pow, AdjoinRoot.mk_eq_mk] at hz
  have hdvd : W.fCofactor x ∣ W.f := ⟨X - C x, W.f_eq_mul_of_eval_eq_zero hx⟩
  have hz' : AdjoinRoot.mk (W.fCofactor x) (p ^ 2) =
      AdjoinRoot.mk (W.fCofactor x) (C x - X + W.fCofactor x) :=
    AdjoinRoot.mk_eq_mk.mpr <| hdvd.trans hz
  rw [map_pow, hrs, map_add _ _ (fCofactor ..), AdjoinRoot.mk_self, add_zero] at hz'
  have hr₀ : r ≠ 0 := by
    rintro rfl
    simp only [map_zero, zero_mul, zero_add] at hz'
    exact mk_sq_ne_mk_C_sub_X (W.monic_fCofactor x) (W.natDegree_fCofactor x).ge
      (by rw [natDegree_fCofactor, natDegree_C]; norm_num) x hz'
  rw [← map_pow, AdjoinRoot.mk_eq_mk] at hz'
  exact ⟨-s / r, 1 / r, -x / r, AdjoinRoot.mk_eq_mk.mpr (W.f_dvd_of_fCofactor_dvd hx hr₀ hz')⟩

lemma eq_two_smul_of_μ_eq_one (hμ : (μ <| .ofAdd <| .some x y h) = 1) :
    ∃ P : W.Point, .some x y h = 2 • P := by
  rcases eq_or_ne (W.f.eval x) 0 with hx | hx
  · exact eq_two_smul_of_μ_eq_one_of_eq h hμ hx
  · exact eq_two_smul_of_μ_eq_one_of_ne h hμ hx

end kernel


lemma ker_μ_eq : (μ (W := W)).ker = (nsmulAddMonoidHom 2).range.toSubgroup := by
  ext P'
  obtain ⟨P, rfl⟩ := Multiplicative.ofAdd.surjective P'
  rw [MonoidHom.mem_ker, μ_apply, Multiplicative.mem_toSubgroup, toAdd_ofAdd,
    AddMonoidHom.mem_range]
  simp only [nsmulAddMonoidHom_apply]
  constructor
  · match P with
    | 0 => exact fun _ ↦ ⟨0, by simp⟩
    | .some x y h => exact fun hμ ↦ (eq_two_smul_of_μ_eq_one h hμ).imp fun Q hQ ↦ hQ.symm
  · rintro ⟨Q, rfl⟩
    exact μ₀_two_nsmul Q


lemma finite_index_range_nsmulAddMonoidHom_two_iff :
    (nsmulAddMonoidHom (α := W.Point) 2).range.FiniteIndex ↔ Finite (μ (W := W)).range := by
  rw [← AddSubgroup.finiteIndex_toSubgroup_iff, ← ker_μ_eq,
    Equiv.finite_iff (QuotientGroup.quotientKerEquivRange (μ (W := W))).symm.toEquiv]
  exact Subgroup.finiteIndex_iff_finite_quotient

end WeierstrassCurve.Affine



section Cubic



open Polynomial

variable {L Γ : Type*} [CommRing L] [LinearOrderedCommGroupWithZero Γ] (v : Valuation L Γ)
  {t s a b c : L}

private lemma Valuation.map_cubic_deriv_le_one (ha : v a ≤ 1) (hb : v b ≤ 1) (ht : v t ≤ 1) :
    v (3 * t ^ 2 + 2 * a * t + b) ≤ 1 :=
  let t' : v.integer := ⟨t, ht⟩
  let a' : v.integer := ⟨a, ha⟩
  let b' : v.integer := ⟨b, hb⟩
  (3 * t' ^ 2 + 2 * a' * t' + b').prop

private lemma Valuation.map_cubic_deriv_eq_one (ha : v a ≤ 1) (hb : v b ≤ 1) (hc : v c ≤ 1)
    (ht : v t ≤ 1) {δ : L} (hδ : v δ = 1)
    (hmul : (3 * t ^ 2 + 2 * a * t + b) * ((2 * a ^ 2 - 6 * b) * t ^ 2
      + (2 * a ^ 3 - 7 * a * b + 9 * c) * t + (a ^ 2 * b - 4 * b ^ 2 + 3 * a * c)) = δ) :
    v (3 * t ^ 2 + 2 * a * t + b) = 1 :=
  let t' : v.integer := ⟨t, ht⟩
  let a' : v.integer := ⟨a, ha⟩
  let b' : v.integer := ⟨b, hb⟩
  let c' : v.integer := ⟨c, hc⟩
  v.eq_one_of_mul_eq_one (v.map_cubic_deriv_le_one ha hb ht)
    ((2 * a' ^ 2 - 6 * b') * t' ^ 2 + (2 * a' ^ 3 - 7 * a' * b' + 9 * c') * t'
      + (a' ^ 2 * b' - 4 * b' ^ 2 + 3 * a' * c')).prop (hmul ▸ hδ)

private lemma Valuation.map_cofactor_eq_one (ha : v a ≤ 1) (ht : v t ≤ 1) (hs : v s ≤ 1)
    (hlt : v (s - t) < 1) (hderiv : v (3 * t ^ 2 + 2 * a * t + b) = 1) :
    v (s ^ 2 + t * s + t ^ 2 + a * (s + t) + b) = 1 := by
  have h2t : v (s + 2 * t + a) ≤ 1 :=
    let t' : v.integer := ⟨t, ht⟩
    let a' : v.integer := ⟨a, ha⟩
    let s' : v.integer := ⟨s, hs⟩
    (s' + 2 * t' + a').prop
  have hlt' : v ((s - t) * (s + 2 * t + a)) < v (3 * t ^ 2 + 2 * a * t + b) := by
    rw [hderiv, map_mul]
    exact (mul_le_of_le_one_right' h2t).trans_lt hlt
  rw [show s ^ 2 + t * s + t ^ 2 + a * (s + t) + b
      = (s - t) * (s + 2 * t + a) + (3 * t ^ 2 + 2 * a * t + b) by ring,
    v.map_add_eq_of_lt_right hlt', hderiv]

private lemma Valuation.map_sub_eq_one_or_eq_map_sq (ha : v a ≤ 1) (ht : v t ≤ 1) {x y : L}
    (hx : v x ≤ 1) (hderiv : v (3 * t ^ 2 + 2 * a * t + b) = 1)
    (hfac : (x - t) * (x ^ 2 + t * x + t ^ 2 + a * (x + t) + b) = y ^ 2) :
    v (x - t) = 1 ∨ v (x - t) = v y ^ 2 := by
  by_cases h1 : v (x - t) = 1
  · exact .inl h1
  refine .inr ?_
  have hlt : v (x - t) < 1 := lt_of_le_of_ne ((v.map_sub x t).trans (max_le hx ht)) h1
  rw [← map_pow, ← hfac, map_mul, v.map_cofactor_eq_one ha ht hx hlt hderiv, mul_one]

variable [Nontrivial L]

private lemma cubic_coeff_le_one (ha : v a ≤ 1) (hb : v b ≤ 1) (hc : v c ≤ 1) :
    ∀ i < (X ^ 3 + C a * X ^ 2 + C b * X + C c).natDegree,
      v ((X ^ 3 + C a * X ^ 2 + C b * X + C c).coeff i) ≤ 1 := by
  have hdeg : (X ^ 3 + C a * X ^ 2 + C b * X + C c).natDegree = 3 := by compute_degree!
  intro i hi
  rw [hdeg] at hi
  interval_cases i <;> simp [ha, hb, hc]

private lemma Valuation.map_cubic_of_one_lt (ha : v a ≤ 1) (hb : v b ≤ 1) (hc : v c ≤ 1)
    (ht : 1 < v t) :
    v (t ^ 3 + a * t ^ 2 + b * t + c) = v t ^ 3 := by
  have hp : (X ^ 3 + C a * X ^ 2 + C b * X + C c).Monic := by monicity!
  have hdeg : (X ^ 3 + C a * X ^ 2 + C b * X + C c).natDegree = 3 := by compute_degree!
  have h := v.map_eval_eq_of_one_lt hp (cubic_coeff_le_one v ha hb hc) ht
  rw [hdeg] at h
  simpa using h

private lemma Valuation.le_one_of_root_cubic (ha : v a ≤ 1) (hb : v b ≤ 1) (hc : v c ≤ 1)
    (heq : t ^ 3 + a * t ^ 2 + b * t + c = 0) :
    v t ≤ 1 := by
  have hp : (X ^ 3 + C a * X ^ 2 + C b * X + C c).Monic := by monicity!
  have hdeg : (X ^ 3 + C a * X ^ 2 + C b * X + C c).natDegree = 3 := by compute_degree!
  refine v.le_one_of_root_monic hp (cubic_coeff_le_one v ha hb hc) (by rw [hdeg]; norm_num) ?_
  simpa using heq

private lemma Valuation.map_sub_add_cofactor_eq_one [NoZeroDivisors L] (ha : v a ≤ 1) (hb : v b ≤ 1)
    (hc : v c ≤ 1) (hs : s ^ 3 + a * s ^ 2 + b * s + c = 0) (ht : t ^ 3 + a * t ^ 2 + b * t + c = 0)
    (hderiv : v (3 * s ^ 2 + 2 * a * s + b) = 1) :
    v (s - t + (t ^ 2 + (s + a) * t + (s ^ 2 + a * s + b))) = 1 := by
  have hs1 : v s ≤ 1 := v.le_one_of_root_cubic ha hb hc hs
  have ht1 : v t ≤ 1 := v.le_one_of_root_cubic ha hb hc ht
  have hprod : (s - t) * (t ^ 2 + (s + a) * t + (s ^ 2 + a * s + b)) = 0 := by
    linear_combination hs - ht
  rcases mul_eq_zero.mp hprod with h0 | h0
  · 
    rw [h0, zero_add,
      show t ^ 2 + (s + a) * t + (s ^ 2 + a * s + b) = 3 * s ^ 2 + 2 * a * s + b by
        linear_combination -(t + 2 * s + a) * h0, hderiv]
  · 
    rw [h0, add_zero]
    have h2t : v (2 * s + t + a) ≤ 1 :=
      let t' : v.integer := ⟨t, ht1⟩
      let a' : v.integer := ⟨a, ha⟩
      let s' : v.integer := ⟨s, hs1⟩
      (2 * s' + t' + a').prop
    refine v.eq_one_of_mul_eq_one ((v.map_sub s t).trans (max_le hs1 ht1)) h2t ?_
    rw [show (s - t) * (2 * s + t + a) = 3 * s ^ 2 + 2 * a * s + b by linear_combination -h0,
      hderiv]

end Cubic

section CubicField

variable {L Γ : Type*} [Field L] [LinearOrderedCommGroupWithZero Γ] (v : Valuation L Γ)
  {t a b c : L}

private lemma Valuation.map_sub_eq_map_div_sq (ha : v a ≤ 1) (hb : v b ≤ 1) (hc : v c ≤ 1)
    (ht : v t ≤ 1) {x y : L} (hx : 1 < v x) (heq : y ^ 2 = x ^ 3 + a * x ^ 2 + b * x + c) :
    v (x - t) = v (y / x) ^ 2 := by
  have hx0 : v x ≠ 0 := (zero_lt_one.trans hx).ne'
  have hval : v y ^ 2 = v x ^ 3 := by rw [← map_pow, heq, v.map_cubic_of_one_lt ha hb hc hx]
  rw [v.map_sub_eq_of_lt_left (ht.trans_lt hx), map_div₀, div_pow, hval, pow_succ,
    mul_div_cancel_left₀ _ (pow_ne_zero 2 hx0)]

end CubicField

namespace WeierstrassCurve

variable {K Γ : Type*} [CommRing K] [LinearOrderedCommGroupWithZero Γ]


structure IsIntegralAt (W : WeierstrassCurve K) (v : Valuation K Γ) : Prop where
  a₁ : v W.a₁ ≤ 1
  a₂ : v W.a₂ ≤ 1
  a₃ : v W.a₃ ≤ 1
  a₄ : v W.a₄ ≤ 1
  a₆ : v W.a₆ ≤ 1


lemma isIntegralAt_of_isCharNeTwoNF {W : WeierstrassCurve K} [W.IsCharNeTwoNF] {v : Valuation K Γ}
    (ha₂ : v W.a₂ ≤ 1) (ha₄ : v W.a₄ ≤ 1) (ha₆ : v W.a₆ ≤ 1) : W.IsIntegralAt v :=
  ⟨by simp [a₁_of_isCharNeTwoNF], ha₂, by simp [a₃_of_isCharNeTwoNF], ha₄, ha₆⟩



end WeierstrassCurve

namespace WeierstrassCurve.Affine

open IsDedekindDomain Polynomial UniqueFactorizationMonoid




variable {K : Type*} [Field K] (W : Affine K)




def badPrimes (R : Type*) [CommRing R] [IsDedekindDomain R] [Algebra R K] [IsFractionRing R K] :
    Set (HeightOneSpectrum R) :=
  {v | v.valuation K 2 ≠ 1} ∪ {v | v.valuation K W.Δ ≠ 1} ∪ HeightOneSpectrum.Support R W.a₂ ∪
    HeightOneSpectrum.Support R W.a₄ ∪ HeightOneSpectrum.Support R W.a₆


lemma finite_badPrimes (R : Type*) [CommRing R] [IsDedekindDomain R] [Algebra R K]
    [IsFractionRing R K] [W.IsElliptic] [W.IsCharNeTwoNF] : (W.badPrimes R).Finite :=
  ((((HeightOneSpectrum.finite_setOf_valuation_ne_one W.two_ne_zero).union
    (HeightOneSpectrum.finite_setOf_valuation_ne_one W.isUnit_Δ.ne_zero)).union
      (HeightOneSpectrum.Support.finite R W.a₂)).union
        (HeightOneSpectrum.Support.finite R W.a₄)).union
          (HeightOneSpectrum.Support.finite R W.a₆)

section BadPrimes

variable (R : Type*) [CommRing R] [IsDedekindDomain R] [Algebra R K] [IsFractionRing R K]
  {v : HeightOneSpectrum R}

lemma valuation_a₂_le_one_of_notMem_badPrimes (hv : v ∉ W.badPrimes R) :
    v.valuation K W.a₂ ≤ 1 :=
  not_lt.mp fun hlt ↦ hv (.inl (.inl (.inr hlt)))

lemma valuation_a₄_le_one_of_notMem_badPrimes (hv : v ∉ W.badPrimes R) :
    v.valuation K W.a₄ ≤ 1 :=
  not_lt.mp fun hlt ↦ hv (.inl (.inr hlt))

lemma valuation_a₆_le_one_of_notMem_badPrimes (hv : v ∉ W.badPrimes R) :
    v.valuation K W.a₆ ≤ 1 :=
  not_lt.mp fun hlt ↦ hv (.inr hlt)

lemma isIntegralAt_of_notMem_badPrimes [W.IsCharNeTwoNF] (hv : v ∉ W.badPrimes R) :
    W.IsIntegralAt (v.valuation K) :=
  isIntegralAt_of_isCharNeTwoNF (W.valuation_a₂_le_one_of_notMem_badPrimes R hv)
    (W.valuation_a₄_le_one_of_notMem_badPrimes R hv)
    (W.valuation_a₆_le_one_of_notMem_badPrimes R hv)

lemma valuation_Δ_eq_one_of_notMem_badPrimes (hv : v ∉ W.badPrimes R) :
    v.valuation K W.Δ = 1 :=
  not_not.mp fun hne ↦ hv (.inl (.inl (.inl (.inr hne))))

lemma valuation_two_eq_one_of_notMem_badPrimes (hv : v ∉ W.badPrimes R) :
    v.valuation K 2 = 1 :=
  not_not.mp fun hne ↦ hv (.inl (.inl (.inl (.inl hne))))


lemma valuation_discr_eq_one_of_notMem_badPrimes [W.IsCharNeTwoNF] (hv : v ∉ W.badPrimes R) :
    v.valuation K W.f.discr = 1 := by
  have h16 : v.valuation K 16 = 1 := by
    rw [show (16 : K) = 2 ^ 4 by norm_num, map_pow,
      W.valuation_two_eq_one_of_notMem_badPrimes R hv, one_pow]
  have hΔ := W.valuation_Δ_eq_one_of_notMem_badPrimes R hv
  rwa [W.Δ_eq_discr_f, map_mul, h16, one_mul] at hΔ

end BadPrimes

section DerivativeUnit





open WithZero in
private lemma eq_one_of_le_one_of_exp_neg_one_le_sq {t : ℤᵐ⁰} (h1 : t ≤ 1)
    (h2 : exp (-1) ≤ t ^ 2) : t = 1 := by
  have ht0 : t ≠ 0 := by
    rintro rfl
    simp at h2
  rw [← exp_log ht0] at h1 h2 ⊢
  rw [← exp_nsmul, two_nsmul] at h2
  rw [← exp_zero] at h1
  rw [exp_eq_one]
  have e1 := exp_le_exp.mp h1
  have e2 := exp_le_exp.mp h2
  omega

open WithZero in

lemma valuation_deriv_eval_eq_one {v : Valuation K ℤᵐ⁰} {x : K} (hx : W.f.eval x = 0)
    (hW : W.IsIntegralAt v) (hd : exp (-1) ≤ v W.f.discr) :
    v (3 * x ^ 2 + 2 * W.a₂ * x + W.a₄) = 1 := by
  have hx1 : v x ≤ 1 := by
    rw [eval_f] at hx
    exact v.le_one_of_root_cubic hW.a₂ hW.a₄ hW.a₆ hx
  have hfx : 3 * x ^ 2 + 2 * W.a₂ * x + W.a₄ ∈ v.integer :=
    add_mem (add_mem (mul_mem (ofNat_mem _ 3) (pow_mem hx1 2))
      (mul_mem (mul_mem (ofNat_mem _ 2) hW.a₂) hx1)) hW.a₄
  have hcd' : (x + W.a₂) ^ 2 - 4 * (x ^ 2 + W.a₂ * x + W.a₄) ∈ v.integer :=
    sub_mem (pow_mem (add_mem hx1 hW.a₂) 2) (mul_mem (ofNat_mem _ 4)
      (add_mem (add_mem (pow_mem hx1 2) (mul_mem hW.a₂ hx1)) hW.a₄))
  have hcd : v (W.fCofactor x).discr ≤ 1 := by rw [W.discr_fCofactor x]; exact hcd'
  rw [W.discr_f_eq_discr_fCofactor_mul_sq hx, map_mul, map_pow] at hd
  exact eq_one_of_le_one_of_exp_neg_one_le_sq hfx (hd.trans (mul_le_of_le_one_left' hcd))

end DerivativeUnit

section RingOfIntegers

variable (R : Type*) [CommRing R] [IsDedekindDomain R] [Algebra R K]
  [IsFractionRing R K]


noncomputable abbrev ringOfIntegersFactor (p : W.f.Factors) : Type _ :=
  integralClosure R (AdjoinRoot (p : K[X]))


instance isDedekindDomain_ringOfIntegersFactor [W.IsElliptic] [W.IsCharNeTwoNF] (p : W.f.Factors) :
    IsDedekindDomain (W.ringOfIntegersFactor R p) :=
  have := AdjoinRoot.isSeparable_of_separable (separable_f W) p
  IsIntegralClosure.isDedekindDomain R K (AdjoinRoot (p : K[X])) _


instance isFractionRing_ringOfIntegersFactor [W.IsElliptic] [W.IsCharNeTwoNF] (p : W.f.Factors) :
    IsFractionRing (W.ringOfIntegersFactor R p) (AdjoinRoot (p : K[X])) :=
  have := AdjoinRoot.isSeparable_of_separable (separable_f W) p
  IsIntegralClosure.isFractionRing_of_finite_extension R K (AdjoinRoot (p : K[X])) _


instance instIsTorsionFreeRingOfIntegersFactor (p : W.f.Factors) :
    Module.IsTorsionFree R (W.ringOfIntegersFactor R p) := by
  rw [Module.isTorsionFree_iff_algebraMap_injective]
  have hinj : Function.Injective (algebraMap R (AdjoinRoot (p : K[X]))) := by
    rw [IsScalarTower.algebraMap_eq R K (AdjoinRoot (p : K[X]))]
    exact (algebraMap K (AdjoinRoot (p : K[X]))).injective.comp (IsFractionRing.injective R K)
  exact fun a b hab ↦ hinj (congrArg Subtype.val hab)


lemma valuation_algebraMap_eq [W.IsElliptic] [W.IsCharNeTwoNF] (p : W.f.Factors)
    (w : HeightOneSpectrum (W.ringOfIntegersFactor R p)) (z : K) :
    (w.under R).valuation K z ^ w.asIdeal.ramIdxU R =
      w.valuation (AdjoinRoot (p : K[X])) (algebraMap K (AdjoinRoot (p : K[X])) z) :=
  HeightOneSpectrum.valuation_liesOver _ _ _ z


lemma valuation_algebraMap_le_one [W.IsElliptic] [W.IsCharNeTwoNF] (p : W.f.Factors)
    (w : HeightOneSpectrum (W.ringOfIntegersFactor R p)) {z : K}
    (hz : (w.under R).valuation K z ≤ 1) :
    w.valuation (AdjoinRoot (p : K[X])) (algebraMap K (AdjoinRoot (p : K[X])) z) ≤ 1 := by
  rw [← W.valuation_algebraMap_eq R p w z]
  simpa using pow_le_pow_left' hz _


lemma under_notMem_of_notMem_primesAbove [W.IsElliptic] [W.IsCharNeTwoNF] (p : W.f.Factors)
    {S : Set (HeightOneSpectrum R)} {w : HeightOneSpectrum (W.ringOfIntegersFactor R p)}
    (hw : w ∉ HeightOneSpectrum.primesAbove R (W.ringOfIntegersFactor R p) S) : w.under R ∉ S :=
  fun hv ↦ hw ((HeightOneSpectrum.mem_primesAbove_iff R _ _ w).mpr hv)


lemma root_cubic_eq_zero (p : W.f.Factors) :
    AdjoinRoot.root (p : K[X]) ^ 3 + algebraMap K (AdjoinRoot (p : K[X])) W.a₂ * AdjoinRoot.root (p : K[X]) ^ 2 + algebraMap K (AdjoinRoot (p : K[X])) W.a₄ * AdjoinRoot.root (p : K[X]) + algebraMap K (AdjoinRoot (p : K[X])) W.a₆ = 0 := by
  have hz : AdjoinRoot.mk (p : K[X]) W.f = 0 :=
    AdjoinRoot.mk_eq_zero.mpr p.dvd
  simpa [f, AdjoinRoot.algebraMap_eq] using hz


lemma deriv_root_mul_eq_discr_f (p : W.f.Factors) :
    (3 * AdjoinRoot.root (p : K[X]) ^ 2 + 2 * algebraMap K (AdjoinRoot (p : K[X])) W.a₂ * AdjoinRoot.root (p : K[X]) + algebraMap K (AdjoinRoot (p : K[X])) W.a₄)
        * ((2 * algebraMap K (AdjoinRoot (p : K[X])) W.a₂ ^ 2 - 6 * algebraMap K (AdjoinRoot (p : K[X])) W.a₄) * AdjoinRoot.root (p : K[X]) ^ 2
          + (2 * algebraMap K (AdjoinRoot (p : K[X])) W.a₂ ^ 3 - 7 * algebraMap K (AdjoinRoot (p : K[X])) W.a₂ * algebraMap K (AdjoinRoot (p : K[X])) W.a₄ + 9 * algebraMap K (AdjoinRoot (p : K[X])) W.a₆) * AdjoinRoot.root (p : K[X])
          + (algebraMap K (AdjoinRoot (p : K[X])) W.a₂ ^ 2 * algebraMap K (AdjoinRoot (p : K[X])) W.a₄ - 4 * algebraMap K (AdjoinRoot (p : K[X])) W.a₄ ^ 2 + 3 * algebraMap K (AdjoinRoot (p : K[X])) W.a₂ * algebraMap K (AdjoinRoot (p : K[X])) W.a₆)) =
      algebraMap K (AdjoinRoot (p : K[X])) W.f.discr := by
  have h := W.aeval_f_mul_add_aeval_derivative_f_mul_eq_discr (AdjoinRoot.root (p : K[X]))
  rw [AdjoinRoot.aeval_eq, AdjoinRoot.aeval_eq, AdjoinRoot.mk_eq_zero.mpr p.dvd, zero_mul,
    zero_add, derivative_f] at h
  simpa only [map_add, map_mul, map_pow, map_ofNat, AdjoinRoot.mk_C, AdjoinRoot.mk_X,
    AdjoinRoot.algebraMap_eq] using h


lemma mk_fCofactor_eq (p : W.f.Factors) (x : K) :
    AdjoinRoot.mk (p : K[X]) (W.fCofactor x) =
      AdjoinRoot.root (p : K[X]) ^ 2 + (algebraMap K (AdjoinRoot (p : K[X])) x + algebraMap K (AdjoinRoot (p : K[X])) W.a₂) * AdjoinRoot.root (p : K[X]) + (algebraMap K (AdjoinRoot (p : K[X])) x ^ 2 + algebraMap K (AdjoinRoot (p : K[X])) W.a₂ * algebraMap K (AdjoinRoot (p : K[X])) x + algebraMap K (AdjoinRoot (p : K[X])) W.a₄) := by
  simp only [fCofactor, map_add, map_mul, map_pow, AdjoinRoot.mk_X, AdjoinRoot.mk_C,
    ← AdjoinRoot.algebraMap_eq]

variable [W.IsElliptic] [W.IsCharNeTwoNF] (p : W.f.Factors)
  {w : HeightOneSpectrum (W.ringOfIntegersFactor R p)}
  (hW : W.IsIntegralAt ((w.under R).valuation K)) (hd : (w.under R).valuation K W.f.discr = 1)
  
  
  (hderiv : w.valuation (AdjoinRoot (p : K[X]))
    (3 * AdjoinRoot.root (p : K[X]) ^ 2
      + 2 * algebraMap K (AdjoinRoot (p : K[X])) W.a₂ * AdjoinRoot.root (p : K[X])
      + algebraMap K (AdjoinRoot (p : K[X])) W.a₄) = 1)

include hW in

lemma valuation_root_le_one : w.valuation (AdjoinRoot (p : K[X])) (AdjoinRoot.root (p : K[X])) ≤ 1 :=
  Valuation.le_one_of_root_cubic _
    (W.valuation_algebraMap_le_one R p w hW.a₂)
    (W.valuation_algebraMap_le_one R p w hW.a₄)
    (W.valuation_algebraMap_le_one R p w hW.a₆)
    (W.root_cubic_eq_zero p)


lemma valuation_algebraMap_eq_one {z : K} (hz : (w.under R).valuation K z = 1) :
    w.valuation (AdjoinRoot (p : K[X])) (algebraMap K (AdjoinRoot (p : K[X])) z) = 1 := by
  rw [← W.valuation_algebraMap_eq R p w z, hz, one_pow]


include hW hd in

lemma valuation_deriv_root_eq_one :
    w.valuation (AdjoinRoot (p : K[X])) (3 * AdjoinRoot.root (p : K[X]) ^ 2 + 2 * algebraMap K (AdjoinRoot (p : K[X])) W.a₂ * AdjoinRoot.root (p : K[X]) + algebraMap K (AdjoinRoot (p : K[X])) W.a₄) = 1 :=
  Valuation.map_cubic_deriv_eq_one _ (W.valuation_algebraMap_le_one R p w hW.a₂)
    (W.valuation_algebraMap_le_one R p w hW.a₄) (W.valuation_algebraMap_le_one R p w hW.a₆)
    (W.valuation_root_le_one R p hW) (W.valuation_algebraMap_eq_one R p hd)
    (W.deriv_root_mul_eq_discr_f p)


include hW in

lemma valuation_projFactor_torsion_eq_one {x : K} (hx : W.f.eval x = 0)
    (hdx : (w.under R).valuation K (3 * x ^ 2 + 2 * W.a₂ * x + W.a₄) = 1) :
    w.valuation (AdjoinRoot (p : K[X])) (algebraMap K (AdjoinRoot (p : K[X])) x - AdjoinRoot.root (p : K[X]) + AdjoinRoot.mk (p : K[X]) (W.fCofactor x)) = 1 := by
  rw [W.mk_fCofactor_eq p x]
  refine Valuation.map_sub_add_cofactor_eq_one _ (W.valuation_algebraMap_le_one R p w hW.a₂)
    (W.valuation_algebraMap_le_one R p w hW.a₄) (W.valuation_algebraMap_le_one R p w hW.a₆)
    (by rw [← W.map_eval_f, hx, map_zero]) (W.root_cubic_eq_zero p) ?_
  simpa only [map_add, map_mul, map_pow, map_ofNat] using
    W.valuation_algebraMap_eq_one R p (w := w) hdx

end RingOfIntegers

section Core

variable [W.IsElliptic] [W.IsCharNeTwoNF]
  (R : Type*) [CommRing R] [IsDedekindDomain R] [Algebra R K] [IsFractionRing R K]
  (p : W.f.Factors)
  {x y : K} (h : W.Equation x y) (hx : W.f.eval x ≠ 0)
  (u : (AdjoinRoot (p : K[X]))ˣ)
  (hu : (u : AdjoinRoot (p : K[X])) =
    algebraMap K (AdjoinRoot (p : K[X])) x - AdjoinRoot.root (p : K[X]))
  (w : HeightOneSpectrum (W.ringOfIntegersFactor R p))
  (hW : W.IsIntegralAt ((w.under R).valuation K))
  
  
  (hderiv : w.valuation (AdjoinRoot (p : K[X]))
    (3 * AdjoinRoot.root (p : K[X]) ^ 2
      + 2 * algebraMap K (AdjoinRoot (p : K[X])) W.a₂ * AdjoinRoot.root (p : K[X])
      + algebraMap K (AdjoinRoot (p : K[X])) W.a₄) = 1)

include h hx hu hW


lemma even_valuationOfNeZero_sub_root_of_one_lt
    (hx' : 1 < w.valuation (AdjoinRoot (p : K[X])) (algebraMap K (AdjoinRoot (p : K[X])) x)) :
    (2 : ℤ) ∣ Multiplicative.toAdd (w.valuationOfNeZero u) := by
  have hx0 : algebraMap K (AdjoinRoot (p : K[X])) x ≠ 0 := (w.valuation (AdjoinRoot (p : K[X]))).ne_zero_iff.mp (zero_lt_one.trans hx').ne'
  have hy0 : algebraMap K (AdjoinRoot (p : K[X])) y ≠ 0 := (_root_.map_ne_zero _).mpr (W.ne_zero_of_eval_f_ne_zero h hx)
  have heq : algebraMap K (AdjoinRoot (p : K[X])) y ^ 2 = algebraMap K (AdjoinRoot (p : K[X])) x ^ 3 + algebraMap K (AdjoinRoot (p : K[X])) W.a₂ * algebraMap K (AdjoinRoot (p : K[X])) x ^ 2 + algebraMap K (AdjoinRoot (p : K[X])) W.a₄ * algebraMap K (AdjoinRoot (p : K[X])) x + algebraMap K (AdjoinRoot (p : K[X])) W.a₆ := by
    rw [← W.map_eval_f, (equation_iff_eval_f_eq_sq W x y).mp h, map_pow]
  have hkey : w.valuation (AdjoinRoot (p : K[X])) u = w.valuation (AdjoinRoot (p : K[X])) (Units.mk0 _ (div_ne_zero hy0 hx0)) ^ 2 := by
    rw [hu, Units.val_mk0]
    exact Valuation.map_sub_eq_map_div_sq _ (W.valuation_algebraMap_le_one R p w hW.a₂)
      (W.valuation_algebraMap_le_one R p w hW.a₄) (W.valuation_algebraMap_le_one R p w hW.a₆)
      (W.valuation_root_le_one R p hW) hx' heq
  simpa using w.dvd_toAdd_valuationOfNeZero hkey

include hderiv in

lemma even_valuationOfNeZero_sub_root_of_le_one
    (hx' : w.valuation (AdjoinRoot (p : K[X])) (algebraMap K (AdjoinRoot (p : K[X])) x) ≤ 1) :
    (2 : ℤ) ∣ Multiplicative.toAdd (w.valuationOfNeZero u) := by
  have hy0 : algebraMap K (AdjoinRoot (p : K[X])) y ≠ 0 := (_root_.map_ne_zero _).mpr (W.ne_zero_of_eval_f_ne_zero h hx)
  have heq : algebraMap K (AdjoinRoot (p : K[X])) y ^ 2 = algebraMap K (AdjoinRoot (p : K[X])) x ^ 3 + algebraMap K (AdjoinRoot (p : K[X])) W.a₂ * algebraMap K (AdjoinRoot (p : K[X])) x ^ 2 + algebraMap K (AdjoinRoot (p : K[X])) W.a₄ * algebraMap K (AdjoinRoot (p : K[X])) x + algebraMap K (AdjoinRoot (p : K[X])) W.a₆ := by
    rw [← W.map_eval_f, (equation_iff_eval_f_eq_sq W x y).mp h, map_pow]
  have hfac : (algebraMap K (AdjoinRoot (p : K[X])) x - AdjoinRoot.root (p : K[X])) * (algebraMap K (AdjoinRoot (p : K[X])) x ^ 2 + AdjoinRoot.root (p : K[X]) * algebraMap K (AdjoinRoot (p : K[X])) x + AdjoinRoot.root (p : K[X]) ^ 2 + algebraMap K (AdjoinRoot (p : K[X])) W.a₂ * (algebraMap K (AdjoinRoot (p : K[X])) x + AdjoinRoot.root (p : K[X]))
      + algebraMap K (AdjoinRoot (p : K[X])) W.a₄) = algebraMap K (AdjoinRoot (p : K[X])) y ^ 2 := by
    linear_combination -W.root_cubic_eq_zero p - heq
  rcases Valuation.map_sub_eq_one_or_eq_map_sq _ (W.valuation_algebraMap_le_one R p w hW.a₂)
    (W.valuation_root_le_one R p hW) hx' hderiv hfac with h1 | h1
  · simpa using w.dvd_toAdd_valuationOfNeZero (n := 2) (z := 1)
      (by rw [Units.val_one, map_one, one_pow, hu, h1])
  · simpa using w.dvd_toAdd_valuationOfNeZero (n := 2) (z := Units.mk0 _ hy0)
      (by simpa [hu] using h1)

include hderiv in

lemma even_valuationOfNeZero_sub_root :
    (2 : ℤ) ∣ Multiplicative.toAdd (w.valuationOfNeZero u) := by
  by_cases hx' : 1 < w.valuation (AdjoinRoot (p : K[X])) (algebraMap K (AdjoinRoot (p : K[X])) x)
  · exact W.even_valuationOfNeZero_sub_root_of_one_lt R p h hx u hu w hW hx'
  · exact W.even_valuationOfNeZero_sub_root_of_le_one R p h hx u hu w hW hderiv
      (not_lt.mp hx')

end Core

section Selmer





variable [W.IsElliptic] [W.IsCharNeTwoNF]


lemma projFactor_mk_C_sub_X (x : K) (p : W.f.Factors) :
    AdjoinRoot.projFactor W.f_ne_zero W.squarefree_f p (AdjoinRoot.mk W.f (C x - X)) =
      algebraMap K (AdjoinRoot (p : K[X])) x - AdjoinRoot.root (p : K[X]) := by
  rw [AdjoinRoot.projFactor_mk, map_sub, AdjoinRoot.mk_X, AdjoinRoot.mk_C,
    AdjoinRoot.algebraMap_eq]


lemma projFactor_mk_C_sub_X_add_fCofactor (x : K) (p : W.f.Factors) :
    AdjoinRoot.projFactor W.f_ne_zero W.squarefree_f p
        (AdjoinRoot.mk W.f (C x - X + W.fCofactor x)) =
      algebraMap K (AdjoinRoot (p : K[X])) x - AdjoinRoot.root (p : K[X]) + AdjoinRoot.mk (p : K[X]) (W.fCofactor x) := by
  rw [AdjoinRoot.projFactor_mk, map_add, map_sub, AdjoinRoot.mk_X, AdjoinRoot.mk_C,
    AdjoinRoot.algebraMap_eq]

variable (R : Type*) [CommRing R] [IsDedekindDomain R] [Algebra R K] [IsFractionRing R K]
  (S : Set (HeightOneSpectrum R))


noncomputable def selmerGroupFactor (p : W.f.Factors) :
    Subgroup (Units.modPow (AdjoinRoot (p : K[X])) 2) :=
  IsDedekindDomain.selmerGroupAbove R (W.ringOfIntegersFactor R p) (AdjoinRoot (p : K[X])) S 2


noncomputable def selmerGroupPi :
    Subgroup ((p : W.f.Factors) → Units.modPow (AdjoinRoot (p : K[X])) 2) :=
  Subgroup.pi Set.univ (W.selmerGroupFactor R S)


noncomputable def selmerGroupA : Subgroup W.M :=
  (W.selmerGroupPi R S).comap
    (AdjoinRoot.modPowEquivPiFactors W.f_ne_zero W.squarefree_f 2).toMonoidHom

lemma mem_selmerGroupA_iff (m : W.M) :
    m ∈ W.selmerGroupA R S ↔ ∀ p : W.f.Factors,
      AdjoinRoot.modPowEquivPiFactors W.f_ne_zero W.squarefree_f 2 m p ∈
        W.selmerGroupFactor R S p := by
  simp [selmerGroupA, selmerGroupPi, Subgroup.mem_pi]




lemma mem_selmerGroupFactor_unit_iff (p : W.f.Factors) (u : (AdjoinRoot (p : K[X]))ˣ) :
    (QuotientGroup.mk u : Units.modPow (AdjoinRoot (p : K[X])) 2) ∈ W.selmerGroupFactor R S p ↔
      ∀ w : HeightOneSpectrum (W.ringOfIntegersFactor R p),
        w ∉ HeightOneSpectrum.primesAbove R (W.ringOfIntegersFactor R p) S →
          (2 : ℤ) ∣ Multiplicative.toAdd (w.valuationOfNeZero u) :=
  forall₂_congr fun w _ ↦ HeightOneSpectrum.valuationOfNeZeroMod_mk_eq_one_iff w 2 u



variable (hS : ∀ v ∉ S, W.IsIntegralAt (v.valuation K)) (hSd : ∀ v ∉ S, v.valuation K W.f.discr = 1)

include hS hSd in

lemma mem_selmerGroupFactor_of_eval_f_ne_zero {x y : K} (h : W.Equation x y)
    (hx : W.f.eval x ≠ 0) (p : W.f.Factors) :
    (((isUnit_mk_sub_X_of_eval_f_ne_zero hx).map
      (AdjoinRoot.projFactor W.f_ne_zero W.squarefree_f p)).unit :
        Units.modPow (AdjoinRoot (p : K[X])) 2) ∈ W.selmerGroupFactor R S p := by
  rw [W.mem_selmerGroupFactor_unit_iff R S p]
  intro w hw
  have hv := W.under_notMem_of_notMem_primesAbove R p hw
  refine W.even_valuationOfNeZero_sub_root R p h hx _ ?_ w (hS _ hv)
    (W.valuation_deriv_root_eq_one R p (hS _ hv) (hSd _ hv))
  exact W.projFactor_mk_C_sub_X x p

include hS hSd in

lemma mem_selmerGroupFactor_of_eval_f_eq_zero {x : K} (hx : W.f.eval x = 0)
    (p : W.f.Factors) :
    (((isUnit_mk_sub_X_add_fCofactor_of_eval_f_eq_zero hx).map
      (AdjoinRoot.projFactor W.f_ne_zero W.squarefree_f p)).unit :
        Units.modPow (AdjoinRoot (p : K[X])) 2) ∈ W.selmerGroupFactor R S p := by
  rw [W.mem_selmerGroupFactor_unit_iff R S p]
  intro w hw
  have hv := W.under_notMem_of_notMem_primesAbove R p hw
  set u := ((isUnit_mk_sub_X_add_fCofactor_of_eval_f_eq_zero hx).map
    (AdjoinRoot.projFactor W.f_ne_zero W.squarefree_f p)).unit with hudef
  have hd1 : WithZero.exp (-1 : ℤ) ≤ (w.under R).valuation K W.f.discr := by
    rw [hSd _ hv]
    exact (WithZero.exp_le_exp.mpr (by lia)).trans_eq WithZero.exp_zero
  have hval : w.valuation (AdjoinRoot (p : K[X])) (u : AdjoinRoot (p : K[X])) = 1 := by
    rw [hudef, IsUnit.unit_spec, W.projFactor_mk_C_sub_X_add_fCofactor x p]
    exact W.valuation_projFactor_torsion_eq_one R p (hS _ hv) hx
      (W.valuation_deriv_eval_eq_one hx (hS _ hv) hd1)
  simpa using w.dvd_toAdd_valuationOfNeZero (n := 2) (z := 1) (by simp [hval])

section

variable [DecidableEq K]

include hS hSd in

lemma μX_component_mem_selmerGroupFactor {x y : K} (h : W.Equation x y) (p : W.f.Factors) :
    AdjoinRoot.modPowEquivPiFactors W.f_ne_zero W.squarefree_f 2 (W.μX x) p ∈
      W.selmerGroupFactor R S p := by
  rcases eq_or_ne (W.f.eval x) 0 with hx | hx
  · rw [μX_of_eval_f_eq_zero hx, AdjoinRoot.modPowEquivPiFactors_unit]
    exact W.mem_selmerGroupFactor_of_eval_f_eq_zero R S hS hSd hx p
  · rw [μX_of_eval_f_ne_zero hx, AdjoinRoot.modPowEquivPiFactors_unit]
    exact W.mem_selmerGroupFactor_of_eval_f_ne_zero R S hS hSd h hx p

include hS hSd in

theorem range_μ_le_selmerGroupA : (μ (W := W)).range ≤ W.selmerGroupA R S := by
  rintro _ ⟨P, rfl⟩
  obtain ⟨P, rfl⟩ := Multiplicative.ofAdd.surjective P
  rw [μ_apply]
  match P with
  | 0 => rw [μ₀_zero]; exact one_mem _
  | .some x y h =>
    rw [μ₀_some, mem_selmerGroupA_iff]
    exact fun p ↦ W.μX_component_mem_selmerGroupFactor R S hS hSd h.1 p

end



section Step7

variable [(p : W.f.Factors) → Finite (ClassGroup (W.ringOfIntegersFactor R p))]
  [(p : W.f.Factors) → IsMulFG (W.ringOfIntegersFactor R p)ˣ]


theorem finite_selmerGroupFactor (hS : S.Finite) (p : W.f.Factors) :
    Finite (W.selmerGroupFactor R S p) :=
  finite_selmerGroup (W.ringOfIntegersFactor R p) (AdjoinRoot (p : K[X]))
    (HeightOneSpectrum.primesAbove R (W.ringOfIntegersFactor R p) S) 2
    (HeightOneSpectrum.primesAbove_finite R (W.ringOfIntegersFactor R p) hS)


theorem finite_selmerGroupA (hS : S.Finite) : Finite (W.selmerGroupA R S) := by
  have := Polynomial.Factors.finite W.f_ne_zero
  have (p : W.f.Factors) : Finite (W.selmerGroupFactor R S p) :=
    W.finite_selmerGroupFactor R S hS p
  have : Finite (W.selmerGroupPi R S) := Subgroup.instFinitePi
  exact Subgroup.finite_comap_of_injective
    (AdjoinRoot.modPowEquivPiFactors W.f_ne_zero W.squarefree_f 2).injective (W.selmerGroupPi R S)

variable [DecidableEq K]

include R in

theorem finite_index_range_nsmulAddMonoidHom_two :
    (nsmulAddMonoidHom (α := W.Point) 2).range.FiniteIndex := by
  rw [finite_index_range_nsmulAddMonoidHom_two_iff]
  have := W.finite_selmerGroupA R (W.badPrimes R) (W.finite_badPrimes R)
  exact ((W.selmerGroupA R (W.badPrimes R) : Set W.M).toFinite.subset
    (W.range_μ_le_selmerGroupA R (W.badPrimes R)
      (fun _ hv ↦ W.isIntegralAt_of_notMem_badPrimes R hv)
      (fun _ hv ↦ W.valuation_discr_eq_one_of_notMem_badPrimes R hv))).to_subtype

end Step7

end Selmer

end WeierstrassCurve.Affine

end
end M5
section M6



section





namespace WeierstrassCurve.Affine

variable {F : Type*} [Field F] {W : Affine F}

section Northcott

open Height

variable [AdmissibleAbsValues F] [Northcott (logHeight₁ (K := F))] [DecidableEq F]
  [W.toAffine.IsElliptic]


theorem fg_point (R : Type*) [CommRing R] [IsDedekindDomain R] [Algebra R F]
    [IsFractionRing R F] [W.IsCharNeTwoNF]
    [(p : W.f.Factors) → Finite (ClassGroup (W.ringOfIntegersFactor R p))]
    [(p : W.f.Factors) → IsMulFG (W.ringOfIntegersFactor R p)ˣ] :
    IsAddFG W.Point := by
  have H₂ (P : W.Point) : 0 ≤ P.mwHeight := by
    rw [Point.mwHeight_eq_logHeight P]
    positivity
  obtain ⟨C, hC⟩ := approx_parallelogram_law W
  exact AddCommGroup.fg_of_descent' (W.finite_index_range_nsmulAddMonoidHom_two R) H₂ hC


theorem fg_point_of_variableChange (R : Type*) [CommRing R] [IsDedekindDomain R] [Algebra R F]
    [IsFractionRing R F] (C : VariableChange F) [(C • W).IsCharNeTwoNF]
    [(p : (C • W).toAffine.f.Factors) →
      Finite (ClassGroup ((C • W).toAffine.ringOfIntegersFactor R p))]
    [(p : (C • W).toAffine.f.Factors) →
      IsMulFG ((C • W).toAffine.ringOfIntegersFactor R p)ˣ] :
    IsAddFG W.Point := by
  have := fg_point (W := (C • W).toAffine) R
  exact AddGroup.fg_of_surjective (f := (Point.equivVariableChange W C).toAddMonoidHom)
    (Point.equivVariableChange W C).surjective

end Northcott

section NumberField

open _root_.NumberField

variable {F : Type*} [Field F] [NumberField F] [DecidableEq F] {W : Affine F}
  [W.toAffine.IsElliptic]


theorem fg_point_of_numberField : IsAddFG W.Point := by
  have := invertibleOfNonzero (two_ne_zero (α := F))
  obtain ⟨C, hC⟩ := exists_variableChange_isCharNeTwoNF (W := W)
  have (p : (C • W).toAffine.f.Factors) :
      Finite (ClassGroup ((C • W).toAffine.ringOfIntegersFactor (𝓞 F) p)) :=
    _root_.NumberField.finite_classGroup_integralClosure F (AdjoinRoot (p : Polynomial F))
  have (p : (C • W).toAffine.f.Factors) :
      IsMulFG ((C • W).toAffine.ringOfIntegersFactor (𝓞 F) p)ˣ :=
    _root_.NumberField.fg_units_integralClosure F (AdjoinRoot (p : Polynomial F))
  exact fg_point_of_variableChange (𝓞 F) C

end NumberField

end WeierstrassCurve.Affine

end
end M6

-- Step WeierstrassCurve.Affine.Rat.weakBSD.R3.H4.R3.H3.R1.H1: hypothesis H1 of reduction WeierstrassCurve.Affine.Rat.weakBSD.R3.H4.R3.H3.R1
-- Credit: @granaria

namespace TwoIsogenyDescent

open WeierstrassCurve WeierstrassCurve.Affine

private noncomputable def isoOfVariableChangeEq {W₁ W₂ : Affine ℚ} [W₁.IsElliptic] (v : VariableChange ℚ)
    (hv : v • W₁ = W₂) : W₁.Point ≃+ W₂.Point :=
  (Point.equivVariableChange W₁ v).symm.trans (Point.equivOfEq hv)

section ShortCurveAndIsogeny

/-- The Weierstrass curve `y² = x³ + a x² + b x` over `ℚ`. -/
private abbrev shortCurve (a b : ℚ) : Affine ℚ := ⟨0, a, 0, b, 0⟩

private lemma shortCurve_Δ (a b : ℚ) :
    (shortCurve a b).Δ = 16 * b ^ 2 * (a ^ 2 - 4 * b) := by
  simp only [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈]
  ring

private lemma shortCurve_Δ_ne_zero {a b : ℚ} (hb : b ≠ 0) (ht : a ^ 2 - 4 * b ≠ 0) :
    (shortCurve a b).Δ ≠ 0 := by
  rw [shortCurve_Δ]
  exact mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 hb)) ht

private lemma shortCurve_isElliptic {a b : ℚ} (hb : b ≠ 0) (ht : a ^ 2 - 4 * b ≠ 0) :
    (shortCurve a b).IsElliptic := by
  rw [WeierstrassCurve.isElliptic_iff]
  exact isUnit_iff_ne_zero.mpr (shortCurve_Δ_ne_zero hb ht)

private lemma shortCurve_equation_iff (a b x y : ℚ) :
    (shortCurve a b).Equation x y ↔ y ^ 2 = x ^ 3 + a * x ^ 2 + b * x := by
  rw [equation_iff]
  simp only [shortCurve, zero_mul, add_zero]

private lemma shortCurve_nonsingular_iff {a b : ℚ} (hb : b ≠ 0) (ht : a ^ 2 - 4 * b ≠ 0)
    (x y : ℚ) :
    (shortCurve a b).Nonsingular x y ↔ y ^ 2 = x ^ 3 + a * x ^ 2 + b * x := by
  rw [← equation_iff_nonsingular_of_Δ_ne_zero (shortCurve_Δ_ne_zero hb ht),
    shortCurve_equation_iff]

private lemma shortCurve_negY (a b x y : ℚ) :
    (shortCurve a b).negY x y = -y := by
  simp [shortCurve, negY]

private lemma shortCurve_nonsingular_zero {a b : ℚ} (hb : b ≠ 0) :
    (shortCurve a b).Nonsingular 0 0 := by
  rw [nonsingular_zero]
  exact ⟨rfl, Or.inr hb⟩

/-- The distinguished rational 2-torsion point `(0, 0)` on `y² = x³ + a x² + b x`. -/
private def Tpt {a b : ℚ} (hb : b ≠ 0) : (shortCurve a b).Point :=
  Point.some 0 0 (shortCurve_nonsingular_zero hb)

private lemma Tpt_ne_zero {a b : ℚ} (hb : b ≠ 0) : Tpt (a := a) hb ≠ 0 :=
  Point.some_ne_zero _

private lemma neg_Tpt {a b : ℚ} (hb : b ≠ 0) : -(Tpt (a := a) hb) = Tpt (a := a) hb := by
  simp [Tpt, shortCurve_negY]

private lemma Tpt_add_Tpt {a b : ℚ} (hb : b ≠ 0) : Tpt (a := a) hb + Tpt (a := a) hb = 0 :=
  Point.add_self_of_Y_eq (by simp [shortCurve_negY])

private lemma eq_Tpt_of_x_eq_zero {a b x y : ℚ} (hb : b ≠ 0)
    (h : (shortCurve a b).Nonsingular x y) (hx : x = 0) :
    Point.some x y h = Tpt hb := by
  subst hx
  have hy0 : y ^ 2 = 0 := by
    have := (shortCurve_equation_iff a b 0 y).mp h.1
    simpa using this
  have hy : y = 0 := sq_eq_zero_iff.mp hy0
  subst hy
  rfl

/-- Every elliptic curve over `ℚ` with a nonzero rational 2-torsion point admits a
`VariableChange ℚ` to an integral model `⟨0, a, 0, b, 0⟩` with `b ≠ 0` and `a² - 4b ≠ 0`. -/
private lemma exists_integral_two_torsion_model (E : Affine ℚ) [E.IsElliptic]
    (h2 : ∃ P : E.Point, P ≠ 0 ∧ (2 : ℕ) • P = 0) :
    ∃ (a b : ℤ), b ≠ 0 ∧ a ^ 2 - 4 * b ≠ 0 ∧
      ∃ v : VariableChange ℚ, v • E = (shortCurve (a : ℚ) (b : ℚ) : WeierstrassCurve ℚ) := by
  obtain ⟨P, hP0, hP2⟩ := h2
  cases P with
  | zero => exact (hP0 rfl).elim
  | some x₀ y₀ hns =>
    have hPP : Point.some x₀ y₀ hns + Point.some x₀ y₀ hns = 0 := by
      simpa [two_nsmul] using hP2
    have hy0 : y₀ = E.negY x₀ y₀ := by
      by_contra hne
      have hne0 : Point.some x₀ y₀ hns + Point.some x₀ y₀ hns ≠ 0 := by
        rw [Point.add_self_of_Y_ne hne]
        exact Point.some_ne_zero _
      exact hne0 hPP
    have h2y : 2 * y₀ + E.a₁ * x₀ + E.a₃ = 0 := by
      rw [negY] at hy0
      linarith
    have heq0 : y₀ ^ 2 + E.a₁ * x₀ * y₀ + E.a₃ * y₀ -
        (x₀ ^ 3 + E.a₂ * x₀ ^ 2 + E.a₄ * x₀ + E.a₆) = 0 :=
      (equation_iff' x₀ y₀).mp hns.1
    let v₁ : VariableChange ℚ := ⟨1, x₀, -E.a₁ / 2, y₀⟩
    have hv1_a1 : (v₁ • E).a₁ = 0 := by
      simp only [v₁, variableChange_a₁, inv_one, Units.val_one]
      ring
    have hv1_a3 : (v₁ • E).a₃ = 0 := by
      simp only [v₁, variableChange_a₃, inv_one, Units.val_one]
      linear_combination h2y
    have hv1_a6 : (v₁ • E).a₆ = 0 := by
      simp only [v₁, variableChange_a₆, inv_one, Units.val_one]
      linear_combination -heq0
    let a' : ℚ := (v₁ • E).a₂
    let b' : ℚ := (v₁ • E).a₄
    let D : ℕ := a'.den * b'.den
    have hD_pos : (0 : ℚ) < (D : ℚ) := by
      exact_mod_cast Nat.mul_pos a'.pos b'.pos
    have hD_ne : (D : ℚ) ≠ 0 := hD_pos.ne'
    let u : ℚˣ := Units.mk0 (1 / (D : ℚ)) (one_div_ne_zero hD_ne)
    have hu_inv : ((u⁻¹ : ℚˣ) : ℚ) = (D : ℚ) := by
      rw [Units.val_inv_eq_inv_val]
      simp [u]
    let v₂ : VariableChange ℚ := ⟨u, 0, 0, 0⟩
    let a : ℤ := a'.num * (a'.den : ℤ) * (b'.den : ℤ) ^ 2
    let b : ℤ := b'.num * (a'.den : ℤ) ^ 4 * (b'.den : ℤ) ^ 3
    have ha_eq : (D : ℚ) ^ 2 * a' = (a : ℚ) := by
      have ha' := a'.mul_den_eq_num
      simp only [D, a, Nat.cast_mul, Int.cast_mul, Int.cast_pow, Int.cast_natCast]
      calc
        ((a'.den : ℚ) * (b'.den : ℚ)) ^ 2 * a'
            = (a' * (a'.den : ℚ)) * (a'.den : ℚ) * (b'.den : ℚ) ^ 2 := by ring
        _ = (a'.num : ℚ) * (a'.den : ℚ) * (b'.den : ℚ) ^ 2 := by rw [ha']
    have hb_eq : (D : ℚ) ^ 4 * b' = (b : ℚ) := by
      have hb' := b'.mul_den_eq_num
      simp only [D, b, Nat.cast_mul, Int.cast_mul, Int.cast_pow, Int.cast_natCast]
      calc
        ((a'.den : ℚ) * (b'.den : ℚ)) ^ 4 * b'
            = (b' * (b'.den : ℚ)) * (a'.den : ℚ) ^ 4 * (b'.den : ℚ) ^ 3 := by ring
        _ = (b'.num : ℚ) * (a'.den : ℚ) ^ 4 * (b'.den : ℚ) ^ 3 := by rw [hb']
    have hveq : (v₂ * v₁) • E = (shortCurve (a : ℚ) (b : ℚ) : WeierstrassCurve ℚ) := by
      rw [mul_smul]
      ext
      · simp [v₂, variableChange_a₁, hv1_a1]
      · rw [variableChange_a₂]
        simpa only [v₂, hu_inv, shortCurve, zero_mul, mul_zero, sub_zero, add_zero, zero_pow (by decide : 2 ≠ 0)] using ha_eq
      · simp [v₂, variableChange_a₃, hv1_a3]
      · rw [variableChange_a₄]
        simpa only [v₂, hu_inv, shortCurve, zero_mul, mul_zero, sub_zero, add_zero, zero_pow (by decide : 2 ≠ 0)] using hb_eq
      · simp [v₂, variableChange_a₆, hv1_a6]
    have hell : ((v₂ * v₁) • E).IsElliptic := inferInstance
    rw [hveq] at hell
    have hΔ : (shortCurve (a : ℚ) (b : ℚ)).Δ ≠ 0 :=
      isUnit_iff_ne_zero.mp ((WeierstrassCurve.isElliptic_iff _).mp hell)
    rw [shortCurve_Δ] at hΔ
    have hb_ne : b ≠ 0 := by
      intro hb0
      apply hΔ
      simp [hb0]
    have ht_ne : a ^ 2 - 4 * b ≠ 0 := by
      intro ht0
      apply hΔ
      have htq : (a : ℚ) ^ 2 - 4 * (b : ℚ) = 0 := by exact_mod_cast ht0
      simp [htq]
    exact ⟨a, b, hb_ne, ht_ne, v₂ * v₁, hveq⟩

/-- Vieta relations for addition on `shortCurve a b`. -/
private lemma vieta_of_add {a b x₁ y₁ x₂ y₂ : ℚ}
    (h₁ : (shortCurve a b).Equation x₁ y₁) (h₂ : (shortCurve a b).Equation x₂ y₂)
    (hxy : ¬(x₁ = x₂ ∧ y₁ = (shortCurve a b).negY x₂ y₂)) :
    let ℓ := (shortCurve a b).slope x₁ x₂ y₁ y₂
    let x₃ := (shortCurve a b).addX x₁ x₂ ℓ
    let ν := y₁ - ℓ * x₁
    a = ℓ ^ 2 - (x₁ + x₂ + x₃) ∧
    b = 2 * ℓ * ν + x₁ * x₂ + x₁ * x₃ + x₂ * x₃ ∧
    ν ^ 2 = x₁ * x₂ * x₃ ∧
    y₁ = ℓ * x₁ + ν ∧
    y₂ = ℓ * x₂ + ν ∧
    (shortCurve a b).addY x₁ x₂ y₁ ℓ = -(ℓ * x₃ + ν) := by
  intro ℓ x₃ ν
  have hpoly := addPolynomial_slope h₁ h₂ hxy
  rw [addPolynomial_eq, neg_inj, Cubic.prod_X_sub_C_eq, Cubic.toPoly_injective] at hpoly
  have hb_c := congrArg Cubic.b hpoly
  have hc_c := congrArg Cubic.c hpoly
  have hd_c := congrArg Cubic.d hpoly
  simp only [shortCurve, zero_mul, add_zero, sub_zero, neg_zero] at hb_c hc_c hd_c
  have hV1 : a = ℓ ^ 2 - (x₁ + x₂ + x₃) := by linear_combination hb_c
  have hV2 : b = 2 * ℓ * ν + x₁ * x₂ + x₁ * x₃ + x₂ * x₃ := by
    dsimp only [ν]
    linear_combination hc_c
  have hV3 : ν ^ 2 = x₁ * x₂ * x₃ := by
    dsimp only [ν]
    linear_combination -hd_c
  have hy1 : y₁ = ℓ * x₁ + ν := by dsimp only [ν]; ring
  have hy2 : y₂ = ℓ * x₂ + ν := by
    by_cases hx : x₁ = x₂
    · have hy : y₁ ≠ (shortCurve a b).negY x₂ y₂ := fun h => hxy ⟨hx, h⟩
      have heqy : y₁ = y₂ := Y_eq_of_Y_ne h₁ h₂ hx hy
      rw [← hx, ← heqy]
      exact hy1
    · have hslope : ℓ = (y₁ - y₂) / (x₁ - x₂) := slope_of_X_ne hx
      have hne : x₁ - x₂ ≠ 0 := sub_ne_zero.mpr hx
      dsimp only [ν]
      rw [hslope]
      field_simp [hne]; ring
  have hy3 : (shortCurve a b).addY x₁ x₂ y₁ ℓ = -(ℓ * x₃ + ν) := by
    simp only [addY, negAddY, shortCurve_negY, ν]
    ring
  exact ⟨hV1, hV2, hV3, hy1, hy2, hy3⟩

/-- Addition with `(0, 0)` on `shortCurve a b`. -/
private lemma add_Tpt_some {a b x y : ℚ} (hb : b ≠ 0) (ht : a ^ 2 - 4 * b ≠ 0) (hx : x ≠ 0)
    (h : (shortCurve a b).Nonsingular x y) :
    Point.some x y h + Tpt hb =
      Point.some (b / x) (-(y * b / x ^ 2))
        ((shortCurve_nonsingular_iff hb ht _ _).mpr (by
          have h1 := (shortCurve_equation_iff a b x y).mp h.1
          field_simp [hx]
          linear_combination h1)) := by
  have h1 := (shortCurve_equation_iff a b x y).mp h.1
  rw [Tpt, Point.add_of_X_ne hx]
  simp only [Point.some.injEq]
  have hsl : (shortCurve a b).slope x 0 y 0 = y / x := by
    rw [slope_of_X_ne hx]; simp
  rw [hsl]
  constructor
  · simp only [addX, shortCurve, zero_mul, add_zero, sub_zero]
    field_simp [hx]
    linear_combination h1
  · simp only [addY, negAddY, addX, shortCurve, shortCurve_negY, zero_mul, add_zero, sub_zero]
    field_simp [hx]
    linear_combination -y * h1

private lemma dual_disc_ne_zero {a b : ℚ} (hb : b ≠ 0) :
    (-2 * a) ^ 2 - 4 * (a ^ 2 - 4 * b) ≠ 0 := by
  have h : (-2 * a) ^ 2 - 4 * (a ^ 2 - 4 * b) = 16 * b := by ring
  rw [h]
  exact mul_ne_zero (by norm_num) hb

private lemma phi_nonsingular {a b x y : ℚ} (hb : b ≠ 0) (ht : a ^ 2 - 4 * b ≠ 0)
    (hx : x ≠ 0) (h : (shortCurve a b).Nonsingular x y) :
    (shortCurve (-2 * a) (a ^ 2 - 4 * b)).Nonsingular (y ^ 2 / x ^ 2) (y * (x ^ 2 - b) / x ^ 2) := by
  rw [shortCurve_nonsingular_iff ht (dual_disc_ne_zero hb)]
  have h1 := (shortCurve_equation_iff a b x y).mp h.1
  field_simp [hx]
  grobner

/-- Underlying function of the canonical 2-isogeny `Φ : E(a, b) → E(-2a, a² - 4b)`. -/
private noncomputable def phiFun {a b : ℚ} (hb : b ≠ 0) (ht : a ^ 2 - 4 * b ≠ 0) :
    (shortCurve a b).Point → (shortCurve (-2 * a) (a ^ 2 - 4 * b)).Point
  | 0 => 0
  | Point.some x y h =>
    if hx : x = 0 then 0
    else Point.some (y ^ 2 / x ^ 2) (y * (x ^ 2 - b) / x ^ 2) (phi_nonsingular hb ht hx h)

private lemma phiFun_zero {a b : ℚ} (hb : b ≠ 0) (ht : a ^ 2 - 4 * b ≠ 0) :
    phiFun hb ht 0 = 0 := rfl

private lemma phiFun_Tpt {a b : ℚ} (hb : b ≠ 0) (ht : a ^ 2 - 4 * b ≠ 0) :
    phiFun hb ht (Tpt hb) = 0 := by
  simp [phiFun, Tpt]

private lemma phiFun_neg {a b : ℚ} (hb : b ≠ 0) (ht : a ^ 2 - 4 * b ≠ 0)
    (P : (shortCurve a b).Point) :
    phiFun hb ht (-P) = -phiFun hb ht P := by
  cases P with
  | zero => rfl
  | some x y h =>
    by_cases hx : x = 0
    · simp [phiFun, hx, shortCurve_negY]
    · simp only [Point.neg_some, phiFun, dif_neg hx, shortCurve_negY, Point.some.injEq]
      constructor <;> ring

private lemma phiFun_add_Tpt {a b : ℚ} (hb : b ≠ 0) (ht : a ^ 2 - 4 * b ≠ 0)
    (P : (shortCurve a b).Point) :
    phiFun hb ht (P + Tpt hb) = phiFun hb ht P := by
  cases P with
  | zero => simp [← Point.zero_def, phiFun_Tpt, phiFun_zero]
  | some x y h =>
    by_cases hx : x = 0
    · have hP : Point.some x y h = Tpt hb := eq_Tpt_of_x_eq_zero hb h hx
      rw [hP, Tpt_add_Tpt, phiFun_zero, phiFun_Tpt]
    · rw [add_Tpt_some hb ht hx h]
      have hbx : b / x ≠ 0 := div_ne_zero hb hx
      simp only [phiFun, dif_neg hbx, dif_neg hx, Point.some.injEq]
      constructor <;> (field_simp [hb, hx] <;> ring)

/-- Unified addition law for secants and tangents with image slope `Λ = ℓ - b / ν`. -/
private lemma phiFun_add_generic {a b x₁ y₁ x₂ y₂ : ℚ} (hb : b ≠ 0) (ht : a ^ 2 - 4 * b ≠ 0)
    (h₁ : (shortCurve a b).Nonsingular x₁ y₁) (h₂ : (shortCurve a b).Nonsingular x₂ y₂)
    (hx₁ : x₁ ≠ 0) (hx₂ : x₂ ≠ 0)
    (hxy : ¬(x₁ = x₂ ∧ y₁ = (shortCurve a b).negY x₂ y₂))
    (hx₃ : (shortCurve a b).addX x₁ x₂ ((shortCurve a b).slope x₁ x₂ y₁ y₂) ≠ 0)
    (hxb : x₁ * x₂ ≠ b) :
    phiFun hb ht (Point.some x₁ y₁ h₁ + Point.some x₂ y₂ h₂) =
      phiFun hb ht (Point.some x₁ y₁ h₁) + phiFun hb ht (Point.some x₂ y₂ h₂) := by
  set ℓ := (shortCurve a b).slope x₁ x₂ y₁ y₂
  set x₃ := (shortCurve a b).addX x₁ x₂ ℓ
  set y₃ := (shortCurve a b).addY x₁ x₂ y₁ ℓ
  set ν := y₁ - ℓ * x₁
  obtain ⟨hV1, hV2, hV3, hy1, hy2, hy3⟩ := vieta_of_add h₁.1 h₂.1 hxy
  change a = ℓ ^ 2 - (x₁ + x₂ + x₃) at hV1
  change b = 2 * ℓ * ν + x₁ * x₂ + x₁ * x₃ + x₂ * x₃ at hV2
  change ν ^ 2 = x₁ * x₂ * x₃ at hV3
  change y₁ = ℓ * x₁ + ν at hy1
  change y₂ = ℓ * x₂ + ν at hy2
  change y₃ = -(ℓ * x₃ + ν) at hy3
  have hν : ν ≠ 0 := by
    intro h0
    have : x₁ * x₂ * x₃ = 0 := by rw [← hV3, h0]; ring
    exact mul_ne_zero (mul_ne_zero hx₁ hx₂) hx₃ this
  set X₁ := y₁ ^ 2 / x₁ ^ 2
  set Y₁ := y₁ * (x₁ ^ 2 - b) / x₁ ^ 2
  set X₂ := y₂ ^ 2 / x₂ ^ 2
  set Y₂ := y₂ * (x₂ ^ 2 - b) / x₂ ^ 2
  set X₃ := y₃ ^ 2 / x₃ ^ 2
  set Y₃ := y₃ * (x₃ ^ 2 - b) / x₃ ^ 2
  have hX₁ : X₁ = x₁ + a + b / x₁ := by
    have := (shortCurve_equation_iff a b x₁ y₁).mp h₁.1
    dsimp only [X₁]; field_simp [hx₁]; linear_combination this
  have hX₂ : X₂ = x₂ + a + b / x₂ := by
    have := (shortCurve_equation_iff a b x₂ y₂).mp h₂.1
    dsimp only [X₂]; field_simp [hx₂]; linear_combination this
  have h₃ns := nonsingular_add h₁ h₂ hxy
  have hX₃ : X₃ = x₃ + a + b / x₃ := by
    have := (shortCurve_equation_iff a b x₃ y₃).mp h₃ns.1
    dsimp only [X₃]; field_simp [hx₃]; linear_combination this
  -- Key: X₁ = X₂ implies x₁ = x₂ (since x₁ * x₂ ≠ b), and then Y₁ ≠ -Y₂!
  have hX_eq_imp : X₁ = X₂ → x₁ = x₂ := by
    intro hXeq
    rw [hX₁, hX₂] at hXeq
    have hfac : (x₁ - x₂) * (x₁ * x₂ - b) = 0 := by
      have hdiff : (x₁ + a + b / x₁) - (x₂ + a + b / x₂) = 0 := sub_eq_zero.mpr hXeq
      field_simp [hx₁, hx₂] at hdiff
      linear_combination hdiff
    rcases mul_eq_zero.mp hfac with h0 | h0
    · exact sub_eq_zero.mp h0
    · exact (hxb (sub_eq_zero.mp h0)).elim
  have hY1_ne_zero_of_eq : x₁ = x₂ → Y₁ ≠ 0 := by
    intro heq hY0
    have hy1_ne : y₁ ≠ 0 := by
      intro hy0
      apply hxy
      refine ⟨heq, ?_⟩
      have heqy := Y_eq_of_Y_ne h₁.1 h₂.1 heq (fun h => hxy ⟨heq, h⟩)
      rw [shortCurve_negY, ← heqy, hy0, neg_zero]
    dsimp only [Y₁] at hY0
    have hnum : y₁ * (x₁ ^ 2 - b) = 0 := (div_eq_zero_iff.mp hY0).resolve_right (pow_ne_zero 2 hx₁)
    rcases mul_eq_zero.mp hnum with h0 | h0
    · exact hy1_ne h0
    · apply hxb
      rw [← heq]
      linear_combination h0
  have hXY : ¬(X₁ = X₂ ∧ Y₁ = (shortCurve (-2 * a) (a ^ 2 - 4 * b)).negY X₂ Y₂) := by
    rintro ⟨hXeq, hYeq⟩
    have hx12 : x₁ = x₂ := hX_eq_imp hXeq
    have hy12 : y₁ = y₂ := Y_eq_of_Y_ne h₁.1 h₂.1 hx12 (fun h => hxy ⟨hx12, h⟩)
    have hY12 : Y₁ = Y₂ := by dsimp only [Y₁, Y₂]; rw [hx12, hy12]
    rw [shortCurve_negY, ← hY12] at hYeq
    have hY0 : Y₁ = 0 := by linarith
    exact hY1_ne_zero_of_eq hx12 hY0
  -- Magic slope Λ = ℓ - b / ν.
  set Λ := ℓ - b / ν
  have hcol2 : Λ * (X₂ - X₁) + Y₁ - Y₂ = 0 := by
    dsimp only [Λ, Y₁, Y₂]
    rw [hX₁, hX₂, hy1, hy2, hV1, hV2]
    rw [show x₃ = ν ^ 2 / (x₁ * x₂) by
      rw [eq_div_iff (mul_ne_zero hx₁ hx₂)]
      linear_combination -hV3]
    field_simp [hx₁, hx₂, hν] <;> ring
  have hcol3 : Λ * (X₃ - X₁) + Y₁ + Y₃ = 0 := by
    dsimp only [Λ, Y₁, Y₃]
    rw [hX₁, hX₃, hy1, hy3, hV1, hV2]
    rw [show x₂ = ν ^ 2 / (x₁ * x₃) by
      rw [eq_div_iff (mul_ne_zero hx₁ hx₃)]
      linear_combination -hV3]
    field_simp [hx₁, hx₃, hν] <;> ring
  have hsumX : Λ ^ 2 + 2 * a - X₁ - X₂ - X₃ = 0 := by
    dsimp only [Λ]
    rw [hX₁, hX₂, hX₃, hV1, hV2]
    rw [show x₃ = ν ^ 2 / (x₁ * x₂) by
      rw [eq_div_iff (mul_ne_zero hx₁ hx₂)]
      linear_combination -hV3]
    field_simp [hx₁, hx₂, hν] <;> ring
  have hslope' : (shortCurve (-2 * a) (a ^ 2 - 4 * b)).slope X₁ X₂ Y₁ Y₂ = Λ := by
    by_cases hXeq : X₁ = X₂
    · have hx12 : x₁ = x₂ := hX_eq_imp hXeq
      have hy12 : y₁ = y₂ := Y_eq_of_Y_ne h₁.1 h₂.1 hx12 (fun h => hxy ⟨hx12, h⟩)
      have hYne : Y₁ ≠ (shortCurve (-2 * a) (a ^ 2 - 4 * b)).negY X₂ Y₂ :=
        fun h => hXY ⟨hXeq, h⟩
      rw [slope_of_Y_ne hXeq hYne]
      have hY12 : Y₁ = Y₂ := by dsimp only [Y₁, Y₂]; rw [hx12, hy12]
      have hY1_ne : Y₁ ≠ 0 := hY1_ne_zero_of_eq hx12
      simp only [shortCurve, shortCurve_negY, zero_mul, sub_zero, add_zero, sub_neg_eq_add, ← hY12]
      have h2Y : Y₁ + Y₁ ≠ 0 := by intro h0; exact hY1_ne (by linarith)
      rw [div_eq_iff h2Y]
      dsimp only [Λ, Y₁]
      rw [hX₁, hy1, hV1, hV2]
      rw [← hx12, show x₃ = ν ^ 2 / (x₁ * x₁) by
        rw [eq_div_iff (mul_ne_zero hx₁ hx₁)]
        rw [← hx12] at hV3
        linear_combination -hV3]
      field_simp [hx₁, hν] <;> ring
    · rw [slope_of_X_ne hXeq]
      have hsub : X₁ - X₂ ≠ 0 := sub_ne_zero.mpr hXeq
      rw [div_eq_iff hsub]
      linear_combination hcol2
  rw [Point.add_some hxy]
  simp only [phiFun, dif_neg hx₁, dif_neg hx₂]
  rw [dif_neg hx₃]
  rw [Point.add_some hXY]
  simp only [Point.some.injEq, hslope']
  change X₃ = _ ∧ Y₃ = _
  constructor
  · simp only [addX, shortCurve, zero_mul, add_zero, sub_neg_eq_add]
    linear_combination -hsumX
  · simp only [addY, negAddY, addX, shortCurve, shortCurve_negY, zero_mul, add_zero, sub_neg_eq_add]
    linear_combination hcol3 + Λ * hsumX

/-- The canonical 2-isogeny `Φ : E(a, b) →+ E(-2a, a² - 4b)`. -/
private noncomputable def phiHom {a b : ℚ} (hb : b ≠ 0) (ht : a ^ 2 - 4 * b ≠ 0) :
    (shortCurve a b).Point →+ (shortCurve (-2 * a) (a ^ 2 - 4 * b)).Point where
  toFun := phiFun hb ht
  map_zero' := phiFun_zero hb ht
  map_add' := by
    intro P Q
    -- Helper to finish when P, Q are non-zero, non-Tpt, P+Q ≠ 0, P+Q ≠ Tpt, P ≠ Q + Tpt.
    have hmain : ∀ (A B : (shortCurve a b).Point),
        A ≠ 0 → B ≠ 0 → A ≠ Tpt hb → B ≠ Tpt hb →
        A + B ≠ 0 → A + B ≠ Tpt hb → A ≠ B + Tpt hb →
        phiFun hb ht (A + B) = phiFun hb ht A + phiFun hb ht B := by
      intro A B hA0 hB0 hAT hBT hAB0 hABT hAB'
      cases A with
      | zero => exact (hA0 rfl).elim
      | some x₁ y₁ h₁ =>
        cases B with
        | zero => exact (hB0 rfl).elim
        | some x₂ y₂ h₂ =>
          have hx₁ : x₁ ≠ 0 := fun h => hAT (eq_Tpt_of_x_eq_zero hb h₁ h)
          have hx₂ : x₂ ≠ 0 := fun h => hBT (eq_Tpt_of_x_eq_zero hb h₂ h)
          have hxy : ¬(x₁ = x₂ ∧ y₁ = (shortCurve a b).negY x₂ y₂) := by
            rintro ⟨hx, hy⟩
            exact hAB0 (Point.add_of_Y_eq hx hy)
          have hx₃ : (shortCurve a b).addX x₁ x₂ ((shortCurve a b).slope x₁ x₂ y₁ y₂) ≠ 0 := by
            intro h0
            apply hABT
            rw [Point.add_some hxy]
            exact eq_Tpt_of_x_eq_zero hb _ h0
          have hxb : x₁ * x₂ ≠ b := by
            intro heq
            have hx1_eq : x₁ = b / x₂ := by field_simp [hx₂]; linear_combination heq
            have hBT_eq := add_Tpt_some hb ht hx₂ h₂
            have hor : Point.some x₁ y₁ h₁ = Point.some x₂ y₂ h₂ + Tpt hb ∨
                Point.some x₁ y₁ h₁ = -(Point.some x₂ y₂ h₂ + Tpt hb) := by
              rw [hBT_eq]
              exact Point.X_eq_iff.mp hx1_eq
            rcases hor with h | h
            · exact hAB' h
            · apply hABT
              rw [h, neg_add, neg_Tpt]
              abel
          exact phiFun_add_generic hb ht h₁ h₂ hx₁ hx₂ hxy hx₃ hxb
    by_cases hP0 : P = 0
    · simp [hP0, phiFun_zero]
    by_cases hQ0 : Q = 0
    · simp [hQ0, phiFun_zero]
    by_cases hPT : P = Tpt hb
    · rw [hPT, add_comm, phiFun_add_Tpt, phiFun_Tpt, zero_add]
    by_cases hQT : Q = Tpt hb
    · rw [hQT, phiFun_add_Tpt, phiFun_Tpt, add_zero]
    by_cases hPQ0 : P + Q = 0
    · have hQeq : Q = -P := eq_neg_of_add_eq_zero_right hPQ0
      rw [hPQ0, hQeq, phiFun_zero, phiFun_neg, add_neg_cancel]
    by_cases hPQT : P + Q = Tpt hb
    · have hQeq : Q = -P + Tpt hb := by
        calc
          Q = -P + (P + Q) := by abel
          _ = -P + Tpt hb := by rw [hPQT]
      rw [hPQT, hQeq, phiFun_Tpt, phiFun_add_Tpt, phiFun_neg, add_neg_cancel]
    by_cases hPQT' : P = Q + Tpt hb
    · have hQQ0 : Q + Q ≠ 0 := by
        intro h0
        apply hPQT
        rw [hPQT', show Q + Tpt hb + Q = (Q + Q) + Tpt hb by abel, h0, zero_add]
      have hQQT : Q + Q ≠ Tpt hb := by
        intro hT
        apply hPQ0
        rw [hPQT', show Q + Tpt hb + Q = (Q + Q) + Tpt hb by abel, hT, Tpt_add_Tpt]
      have hQne : Q ≠ Q + Tpt hb := by
        intro h
        have : Tpt (a := a) hb = 0 := by
          calc
            Tpt hb = (Q + Tpt hb) - Q := by abel
            _ = Q - Q := by rw [← h]
            _ = 0 := sub_self Q
        exact Tpt_ne_zero hb this
      rw [hPQT', show Q + Tpt hb + Q = (Q + Q) + Tpt hb by abel, phiFun_add_Tpt, phiFun_add_Tpt]
      exact hmain Q Q hQ0 hQ0 hQT hQT hQQ0 hQQT hQne
    · exact hmain P Q hP0 hQ0 hPT hQT hPQ0 hPQT hPQT'

private lemma ker_phiHom {a b : ℚ} (hb : b ≠ 0) (ht : a ^ 2 - 4 * b ≠ 0)
    (P : (shortCurve a b).Point) :
    P ∈ (phiHom hb ht).ker ↔ P = 0 ∨ P = Tpt hb := by
  constructor
  · intro hP
    change phiFun hb ht P = 0 at hP
    cases P with
    | zero => exact Or.inl rfl
    | some x y h =>
      by_cases hx : x = 0
      · exact Or.inr (eq_Tpt_of_x_eq_zero hb h hx)
      · simp [phiFun, hx] at hP
  · rintro (rfl | rfl)
    · exact map_zero _
    · exact phiFun_Tpt hb ht

private lemma card_ker_phiHom {a b : ℚ} (hb : b ≠ 0) (ht : a ^ 2 - 4 * b ≠ 0) :
    Nat.card (phiHom hb ht).ker = 2 := by
  let e : Bool ≃ (phiHom hb ht).ker :=
    { toFun := fun b' => if b' then ⟨Tpt hb, (ker_phiHom hb ht _).mpr (Or.inr rfl)⟩
        else ⟨0, (ker_phiHom hb ht _).mpr (Or.inl rfl)⟩
      invFun := fun P => decide (P.1 ≠ 0)
      left_inv := by
        rintro (_ | _)
        · simp
        · simp [Tpt_ne_zero (a := a) hb]
      right_inv := by
        rintro ⟨P, hP⟩
        rcases (ker_phiHom hb ht P).mp hP with rfl | rfl
        · simp
        · simp [Tpt_ne_zero (a := a) hb] }
  rw [← Nat.card_congr e]
  simp

/-- Scaling isomorphism `E(4a, 16b) ≃+ E(a, b)` sending `(X, Y) ↦ (X / 4, Y / 8)`. -/
private noncomputable def scaleEquiv {a b : ℚ} (hb : b ≠ 0) (ht : a ^ 2 - 4 * b ≠ 0) :
    (shortCurve (4 * a) (16 * b)).Point ≃+ (shortCurve a b).Point :=
  letI := shortCurve_isElliptic hb ht
  let C : VariableChange ℚ := ⟨Units.mk0 (1 / 2) (by norm_num), 0, 0, 0⟩
  have hC : shortCurve (4 * a) (16 * b) = C • (shortCurve a b : WeierstrassCurve ℚ) := by
    ext <;> norm_num [C, shortCurve, variableChange_a₁, variableChange_a₂, variableChange_a₃,
      variableChange_a₄, variableChange_a₆, Units.val_inv_eq_inv_val] <;> ring
  (Point.equivOfEq hC).trans (Point.equivVariableChange _ C)

private lemma scaleEquiv_some {a b X Y : ℚ} (hb : b ≠ 0) (ht : a ^ 2 - 4 * b ≠ 0)
    (h : (shortCurve (4 * a) (16 * b)).Nonsingular X Y)
    (h' : (shortCurve a b).Nonsingular (X / 4) (Y / 8)) :
    scaleEquiv hb ht (Point.some X Y h) = Point.some (X / 4) (Y / 8) h' := by
  haveI := shortCurve_isElliptic hb ht
  simp only [scaleEquiv, AddEquiv.trans_apply, Point.equivOfEq_some]
  apply Point.some_eq_some (shortCurve a b) <;> norm_num <;> ring

private lemma scaleEquiv_symm_some {a b x y : ℚ} (hb : b ≠ 0) (ht : a ^ 2 - 4 * b ≠ 0)
    (h : (shortCurve a b).Nonsingular x y)
    (h' : (shortCurve (4 * a) (16 * b)).Nonsingular (4 * x) (8 * y)) :
    (scaleEquiv hb ht).symm (Point.some x y h) = Point.some (4 * x) (8 * y) h' := by
  apply (scaleEquiv hb ht).injective
  rw [AddEquiv.apply_symm_apply, scaleEquiv_some hb ht h' (by
    have h1 : 4 * x / 4 = x := by ring
    have h2 : 8 * y / 8 = y := by ring
    rwa [h1, h2])]
  simp only [Point.some.injEq]
  constructor <;> ring

/-- The dual 2-isogeny `ψ : E(-2a, a² - 4b) →+ E(a, b)` obtained as `scaleEquiv ∘ Φ_{-2a, a²-4b}`. -/
private noncomputable def psiHom {a b : ℚ} (hb : b ≠ 0) (ht : a ^ 2 - 4 * b ≠ 0) :
    (shortCurve (-2 * a) (a ^ 2 - 4 * b)).Point →+ (shortCurve a b).Point :=
  let hEq : shortCurve (-2 * (-2 * a)) ((-2 * a) ^ 2 - 4 * (a ^ 2 - 4 * b)) =
      shortCurve (4 * a) (16 * b) := by
    congr 1 <;> ring
  ((scaleEquiv hb ht).toAddMonoidHom.comp (Point.equivOfEq hEq).toAddMonoidHom).comp
    (phiHom ht (dual_disc_ne_zero hb))

private lemma psiHom_zero {a b : ℚ} (hb : b ≠ 0) (ht : a ^ 2 - 4 * b ≠ 0) :
    psiHom hb ht 0 = 0 := map_zero _

private lemma psiHom_Tpt {a b : ℚ} (hb : b ≠ 0) (ht : a ^ 2 - 4 * b ≠ 0) :
    psiHom hb ht (Tpt ht) = 0 := by
  simp [psiHom, phiHom, phiFun_Tpt]

private lemma psiHom_some {a b X Y : ℚ} (hb : b ≠ 0) (ht : a ^ 2 - 4 * b ≠ 0)
    (hX : X ≠ 0) (h : (shortCurve (-2 * a) (a ^ 2 - 4 * b)).Nonsingular X Y) :
    psiHom hb ht (Point.some X Y h) =
      Point.some (Y ^ 2 / (4 * X ^ 2)) (Y * (X ^ 2 - (a ^ 2 - 4 * b)) / (8 * X ^ 2))
        ((shortCurve_nonsingular_iff hb ht _ _).mpr (by
          have h1 := (shortCurve_equation_iff (-2 * a) (a ^ 2 - 4 * b) X Y).mp h.1
          field_simp [hX]
          grobner)) := by
  dsimp only [psiHom, AddMonoidHom.comp_apply, AddEquiv.toAddMonoidHom_eq_coe,
    AddMonoidHom.coe_coe, phiHom, AddMonoidHom.coe_mk, ZeroHom.coe_mk, phiFun]
  rw [dif_neg hX, Point.equivOfEq_some]
  have hns' : (shortCurve a b).Nonsingular
      ((Y ^ 2 / X ^ 2) / 4) ((Y * (X ^ 2 - (a ^ 2 - 4 * b)) / X ^ 2) / 8) := by
    rw [shortCurve_nonsingular_iff hb ht]
    have h1 := (shortCurve_equation_iff (-2 * a) (a ^ 2 - 4 * b) X Y).mp h.1
    field_simp [hX]
    grobner
  rw [scaleEquiv_some hb ht _ hns']
  simp only [Point.some.injEq]
  constructor <;> ring

private lemma card_ker_psiHom {a b : ℚ} (hb : b ≠ 0) (ht : a ^ 2 - 4 * b ≠ 0) :
    Nat.card (psiHom hb ht).ker = 2 := by
  let hEq : shortCurve (-2 * (-2 * a)) ((-2 * a) ^ 2 - 4 * (a ^ 2 - 4 * b)) =
      shortCurve (4 * a) (16 * b) := by congr 1 <;> ring
  let iso := (Point.equivOfEq hEq).trans (scaleEquiv hb ht)
  have hker : (psiHom hb ht).ker = (phiHom ht (dual_disc_ne_zero hb)).ker := by
    ext P
    simp only [AddMonoidHom.mem_ker, psiHom, AddMonoidHom.comp_apply,
      AddEquiv.toAddMonoidHom_eq_coe, AddMonoidHom.coe_coe]
    change iso (phiHom ht (dual_disc_ne_zero hb) P) = 0 ↔ _
    exact map_eq_zero_iff iso iso.injective
  rw [hker]
  exact card_ker_phiHom ht (dual_disc_ne_zero hb)

private lemma psiHom_comp_phiHom {a b : ℚ} (hb : b ≠ 0) (ht : a ^ 2 - 4 * b ≠ 0) :
    (psiHom hb ht).comp (phiHom hb ht) = nsmulAddMonoidHom 2 := by
  ext P
  change psiHom hb ht (phiHom hb ht P) = (2 : ℕ) • P
  rw [two_nsmul]
  cases P with
  | zero => simp [← Point.zero_def, phiHom, phiFun_zero, psiHom_zero]
  | some x y h =>
    by_cases hx : x = 0
    · have hP : Point.some x y h = Tpt hb := eq_Tpt_of_x_eq_zero hb h hx
      rw [hP, Tpt_add_Tpt, phiHom]
      simp [phiFun_Tpt, psiHom_zero]
    · by_cases hy : y = 0
      · have hneg : y = (shortCurve a b).negY x y := by simp [shortCurve_negY, hy]
        rw [Point.add_self_of_Y_eq hneg]
        change psiHom hb ht (phiFun hb ht (Point.some x y h)) = 0
        simp only [phiFun, dif_neg hx, hy, zero_pow (by norm_num : 2 ≠ 0), zero_div, zero_mul]
        exact psiHom_Tpt hb ht
      · have hne_neg : y ≠ (shortCurve a b).negY x y := by
          rw [shortCurve_negY]
          intro h0
          exact hy (by linarith)
        rw [Point.add_self_of_Y_ne hne_neg]
        change psiHom hb ht (phiFun hb ht (Point.some x y h)) = _
        simp only [phiFun, dif_neg hx]
        have hXne : y ^ 2 / x ^ 2 ≠ 0 := div_ne_zero (pow_ne_zero 2 hy) (pow_ne_zero 2 hx)
        rw [psiHom_some hb ht hXne]
        simp only [Point.some.injEq]
        have h1 := (shortCurve_equation_iff a b x y).mp h.1
        have hsl : (shortCurve a b).slope x x y y = (3 * x ^ 2 + 2 * a * x + b) / (2 * y) := by
          rw [slope_of_Y_ne rfl hne_neg]
          simp only [shortCurve, shortCurve_negY, zero_mul, sub_zero, sub_neg_eq_add]
          congr 1; ring
        rw [hsl]
        constructor
        · simp only [addX, shortCurve, zero_mul, add_zero]
          field_simp [hx, hy]
          grobner
        · simp only [addY, negAddY, addX, shortCurve, shortCurve_negY, zero_mul, add_zero]
          field_simp [hx, hy]
          grobner

/-- The range of `φ = Φ(a, b)` equals the range of `ψ_dual = ψ(-2a, a² - 4b)`. -/
private lemma range_phiHom_eq_range_psiHom_dual {a b : ℚ} (hb : b ≠ 0) (ht : a ^ 2 - 4 * b ≠ 0) :
    (phiHom hb ht).range = (psiHom ht (dual_disc_ne_zero hb)).range := by
  let hEq : shortCurve (4 * a) (16 * b) =
      shortCurve (-2 * (-2 * a)) ((-2 * a) ^ 2 - 4 * (a ^ 2 - 4 * b)) := by
    congr 1 <;> ring
  let e : (shortCurve a b).Point ≃+
      (shortCurve (-2 * (-2 * a)) ((-2 * a) ^ 2 - 4 * (a ^ 2 - 4 * b))).Point :=
    (scaleEquiv hb ht).symm.trans (Point.equivOfEq hEq)
  have hcomp : (psiHom ht (dual_disc_ne_zero hb)).comp e.toAddMonoidHom = phiHom hb ht := by
    ext P
    change psiHom ht (dual_disc_ne_zero hb) (e P) = phiHom hb ht P
    cases P with
    | zero => simp [← Point.zero_def, e]
    | some x y h =>
      have h1 := (shortCurve_equation_iff a b x y).mp h.1
      have h4ns : (shortCurve (4 * a) (16 * b)).Nonsingular (4 * x) (8 * y) := by
        rw [shortCurve_nonsingular_iff (mul_ne_zero (by norm_num) hb) (by
          have : (4 * a) ^ 2 - 4 * (16 * b) = 16 * (a ^ 2 - 4 * b) := by ring
          rw [this]; exact mul_ne_zero (by norm_num) ht)]
        linear_combination 64 * h1
      have heP : e (Point.some x y h) = Point.some (4 * x) (8 * y) (hEq ▸ h4ns) := by
        dsimp only [e, AddEquiv.trans_apply]
        rw [scaleEquiv_symm_some hb ht h h4ns, Point.equivOfEq_some]
      rw [heP]
      by_cases hx : x = 0
      · have hP : Point.some x y h = Tpt hb := eq_Tpt_of_x_eq_zero hb h hx
        have hy : y = 0 := by
          have := (shortCurve_equation_iff a b 0 y).mp (hx ▸ h.1)
          exact sq_eq_zero_iff.mp (by simpa using this)
        have h4T : Point.some (4 * x) (8 * y) (hEq ▸ h4ns) = Tpt (dual_disc_ne_zero hb) := by
          simp [Tpt, hx, hy]
        rw [h4T, psiHom_Tpt, hP]
        exact (phiFun_Tpt hb ht).symm
      · have h4x : 4 * x ≠ 0 := mul_ne_zero (by norm_num) hx
        rw [psiHom_some ht (dual_disc_ne_zero hb) h4x]
        change _ = phiFun hb ht (Point.some x y h)
        simp only [phiFun, dif_neg hx, Point.some.injEq]
        constructor <;> (field_simp [hx]; ring)
  rw [← hcomp, AddMonoidHom.range_comp]
  have htop : e.toAddMonoidHom.range = ⊤ := AddMonoidHom.range_eq_top.mpr e.surjective
  rw [htop, ← AddMonoidHom.range_eq_map]

end ShortCurveAndIsogeny

section TwoDescentAlpha

private lemma nat_eq_mul_sq_prod_odd_primeFactors (n : ℕ) (hn : n ≠ 0) :
    let S := n.primeFactors.filter (fun p => Odd (n.factorization p))
    let s := ∏ p ∈ n.primeFactors, p ^ (n.factorization p / 2)
    n = s ^ 2 * ∏ p ∈ S, p := by
  intro S s
  symm
  calc
    s ^ 2 * ∏ p ∈ S, p
        = (∏ p ∈ n.primeFactors, p ^ (2 * (n.factorization p / 2))) *
          (∏ p ∈ n.primeFactors, if Odd (n.factorization p) then p else 1) := by
            rw [← Finset.prod_pow, ← Finset.prod_filter]
            congr 1
            refine Finset.prod_congr rfl fun p _ => ?_
            rw [← pow_mul, mul_comm]
    _ = ∏ p ∈ n.primeFactors, p ^ (n.factorization p) := by
          rw [← Finset.prod_mul_distrib]
          refine Finset.prod_congr rfl fun p _ => ?_
          by_cases hodd : Odd (n.factorization p)
          · rw [if_pos hodd, ← pow_succ]
            congr 1
            obtain ⟨k, hk⟩ := hodd
            omega
          · rw [if_neg hodd, mul_one]
            congr 1
            rw [Nat.not_odd_iff_even] at hodd
            obtain ⟨k, hk⟩ := hodd
            omega
    _ = n := by
          rw [← Nat.support_factorization n]
          exact Nat.factorization_prod_pow_eq_self hn

private lemma rat_eq_int_of_sq_eq_int (q : ℚ) (m : ℤ) (h : q ^ 2 = (m : ℚ)) :
    ∃ r : ℤ, q = (r : ℚ) := by
  have hden : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
  have hq : q = (q.num : ℚ) / (q.den : ℚ) := (Rat.num_div_den q).symm
  have hnum : ((q.num ^ 2 : ℤ) : ℚ) = ((m * (q.den : ℤ) ^ 2 : ℤ) : ℚ) := by
    rw [hq, div_pow] at h
    push_cast
    field_simp [hden] at h
    simpa only [mul_comm] using h
  have hZ : q.num ^ 2 = m * (q.den : ℤ) ^ 2 := Int.cast_injective hnum
  have hdvd : (q.den : ℕ) ∣ q.num.natAbs ^ 2 := by
    have hd1 : (q.den : ℤ) ∣ q.num ^ 2 := ⟨m * q.den, by rw [hZ]; ring⟩
    rw [← Int.natAbs_dvd_natAbs] at hd1
    simpa [Int.natAbs_pow] using hd1
  have hcop : Nat.Coprime (q.num.natAbs ^ 2) q.den := q.reduced.pow_left 2
  have hden1 : q.den = 1 := Nat.eq_one_of_dvd_one (hcop.symm.dvd_of_dvd_mul_left (by
    simpa [mul_one] using hdvd))
  refine ⟨q.num, ?_⟩
  exact hq.trans (by rw [hden1, Nat.cast_one, div_one])

/-- Key arithmetic lemma: if `r² = p * q * (p² + A p q + B q²)` in `ℤ` with `gcd(|p|, q) = 1`,
`p ≠ 0`, `q > 0`, then any prime `ℓ` dividing `|p| * q` to an odd power divides `|B|`. -/
private lemma prime_dvd_B_of_odd_val {A B p r : ℤ} {q : ℕ}
    (hp : p ≠ 0) (hq : 0 < q) (hcop : Nat.Coprime p.natAbs q)
    (heq : r ^ 2 = p * (q : ℤ) * (p ^ 2 + A * p * (q : ℤ) + B * (q : ℤ) ^ 2))
    {ℓ : ℕ} (hℓ : Nat.Prime ℓ) (hodd : Odd ((p.natAbs * q).factorization ℓ)) :
    ℓ ∣ B.natAbs := by
  set M : ℤ := p ^ 2 + A * p * (q : ℤ) + B * (q : ℤ) ^ 2
  have hpq_ne : p.natAbs * q ≠ 0 := mul_ne_zero (Int.natAbs_ne_zero.mpr hp) hq.ne'
  have hℓ_dvd_pq : ℓ ∣ p.natAbs * q := by
    have hpos : 0 < (p.natAbs * q).factorization ℓ := by
      obtain ⟨k, hk⟩ := hodd; omega
    exact Nat.dvd_of_factorization_pos hpos.ne'
  have hℓ_dvd_M : (ℓ : ℤ) ∣ M := by
    by_cases hM : M = 0
    · simp [hM]
    · have hr_ne : r ≠ 0 := by
        intro hr0
        have : p * (q : ℤ) * M = 0 := by rw [← heq, hr0]; ring
        exact mul_ne_zero (mul_ne_zero hp (Int.natCast_ne_zero.mpr hq.ne')) hM this
      have hnat : r.natAbs ^ 2 = (p.natAbs * q) * M.natAbs := by
        have := congrArg Int.natAbs heq
        simpa [Int.natAbs_pow, Int.natAbs_mul] using this
      have hfac := congrArg (fun n => n.factorization ℓ) hnat
      rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul,
        Nat.factorization_mul hpq_ne (Int.natAbs_ne_zero.mpr hM), Finsupp.add_apply] at hfac
      have hMpos : 0 < M.natAbs.factorization ℓ := by
        obtain ⟨k, hk⟩ := hodd
        omega
      have hd : ℓ ∣ M.natAbs := Nat.dvd_of_factorization_pos hMpos.ne'
      exact Int.natCast_dvd.mpr hd
  have hnot_q : ¬ ℓ ∣ q := by
    intro hq_dvd
    have hq_dvdZ : (ℓ : ℤ) ∣ (q : ℤ) := Int.ofNat_dvd.mpr hq_dvd
    have hp2_dvd : (ℓ : ℤ) ∣ p ^ 2 := by
      have hsub : p ^ 2 = M - (A * p + B * (q : ℤ)) * (q : ℤ) := by dsimp only [M]; ring
      rw [hsub]
      exact dvd_sub hℓ_dvd_M (dvd_mul_of_dvd_right hq_dvdZ _)
    have hp_dvd : ℓ ∣ p.natAbs := by
      have : ℓ ∣ p.natAbs ^ 2 := by
        rw [← Int.natAbs_pow]
        exact Int.natCast_dvd.mp hp2_dvd
      exact hℓ.dvd_of_dvd_pow this
    have h1 : ℓ ∣ Nat.gcd p.natAbs q := Nat.dvd_gcd hp_dvd hq_dvd
    rw [hcop.gcd_eq_one] at h1
    exact hℓ.not_dvd_one h1
  have hp_dvd : ℓ ∣ p.natAbs := (hℓ.dvd_mul.mp hℓ_dvd_pq).resolve_right hnot_q
  have hp_dvdZ : (ℓ : ℤ) ∣ p := Int.natCast_dvd.mpr hp_dvd
  have hBq2_dvd : (ℓ : ℤ) ∣ B * (q : ℤ) ^ 2 := by
    have hsub : B * (q : ℤ) ^ 2 = M - p * (p + A * (q : ℤ)) := by dsimp only [M]; ring
    rw [hsub]
    exact dvd_sub hℓ_dvd_M (dvd_mul_of_dvd_left hp_dvdZ _)
  have hBq2_nat : ℓ ∣ B.natAbs * q ^ 2 := by
    have := Int.natCast_dvd.mp hBq2_dvd
    simpa [Int.natAbs_mul, Int.natAbs_pow] using this
  exact (hℓ.dvd_mul.mp hBq2_nat).resolve_right fun h => hnot_q (hℓ.dvd_of_dvd_pow h)

/-- The square-class group `ℚˣ ⧸ (ℚˣ)²`. -/
private abbrev SqSubgroup : Subgroup ℚˣ := MonoidHom.range (powMonoidHom (α := ℚˣ) 2)
private abbrev SqQuot : Type := ℚˣ ⧸ SqSubgroup

private lemma sqQuot_mk_eq_one_iff (u : ℚˣ) :
    (QuotientGroup.mk (s := SqSubgroup) u : SqQuot) = 1 ↔ ∃ r : ℚ, r ≠ 0 ∧ r ^ 2 = (u : ℚ) := by
  rw [QuotientGroup.eq_one_iff]
  constructor
  · rintro ⟨w, hw⟩
    refine ⟨w, w.ne_zero, ?_⟩
    have := congrArg (fun x : ℚˣ => (x : ℚ)) hw
    simpa [powMonoidHom_apply] using this
  · rintro ⟨r, hr, hsq⟩
    refine ⟨Units.mk0 r hr, ?_⟩
    ext
    simpa [powMonoidHom_apply] using hsq

private lemma sqQuot_mul_self (q : SqQuot) : q * q = 1 := by
  induction q using QuotientGroup.induction_on with
  | H u =>
    rw [← QuotientGroup.mk_mul, QuotientGroup.eq_one_iff]
    exact ⟨u, by simp [powMonoidHom_apply, sq]⟩

/-- The Silverman–Tate descent map `α : E(a, b) → ℚˣ / (ℚˣ)²`. -/
private noncomputable def alphaFun {a b : ℚ} (hb : b ≠ 0) :
    (shortCurve a b).Point → SqQuot
  | 0 => 1
  | Point.some x _ _ =>
    if hx : x = 0 then QuotientGroup.mk (Units.mk0 b hb)
    else QuotientGroup.mk (Units.mk0 x hx)

private lemma alphaFun_zero {a b : ℚ} (hb : b ≠ 0) : alphaFun hb (0 : (shortCurve a b).Point) = 1 :=
  rfl

private lemma alphaFun_Tpt {a b : ℚ} (hb : b ≠ 0) :
    alphaFun hb (Tpt (a := a) hb) = QuotientGroup.mk (Units.mk0 b hb) := by
  simp [alphaFun, Tpt]

private lemma alphaFun_neg {a b : ℚ} (hb : b ≠ 0) (P : (shortCurve a b).Point) :
    alphaFun hb (-P) = alphaFun hb P := by
  cases P with
  | zero => rfl
  | some x y h =>
    simp [Point.neg_some, alphaFun]

private lemma alphaFun_add_Tpt {a b : ℚ} (hb : b ≠ 0) (ht : a ^ 2 - 4 * b ≠ 0)
    (P : (shortCurve a b).Point) :
    alphaFun hb (P + Tpt (a := a) hb) = alphaFun hb P * alphaFun hb (Tpt (a := a) hb) := by
  cases P with
  | zero => simp [← Point.zero_def, alphaFun_zero]
  | some x y h =>
    by_cases hx : x = 0
    · have hP : Point.some x y h = Tpt hb := eq_Tpt_of_x_eq_zero hb h hx
      rw [hP, Tpt_add_Tpt, alphaFun_zero, sqQuot_mul_self]
    · rw [add_Tpt_some hb ht hx h]
      have hbx : b / x ≠ 0 := div_ne_zero hb hx
      rw [alphaFun_Tpt]
      simp only [alphaFun, dif_neg hbx, dif_neg hx]
      rw [← QuotientGroup.mk_mul, QuotientGroup.eq]
      rw [show (Units.mk0 (b / x) hbx)⁻¹ * (Units.mk0 x hx * Units.mk0 b hb) =
          (Units.mk0 x hx) ^ 2 by
            ext
            simp only [Units.val_mul, Units.val_inv_eq_inv_val, Units.val_pow_eq_pow_val,
              Units.val_mk0]
            field_simp [hb, hx]]
      exact ⟨Units.mk0 x hx, by simp [powMonoidHom_apply]⟩

private lemma alphaFun_add {a b : ℚ} (hb : b ≠ 0) (ht : a ^ 2 - 4 * b ≠ 0)
    (P Q : (shortCurve a b).Point) :
    alphaFun hb (P + Q) = alphaFun hb P * alphaFun hb Q := by
  by_cases hP0 : P = 0
  · simp [hP0, alphaFun_zero]
  by_cases hQ0 : Q = 0
  · simp [hQ0, alphaFun_zero]
  by_cases hPT : P = Tpt hb
  · rw [hPT, add_comm, alphaFun_add_Tpt hb ht, mul_comm]
  by_cases hQT : Q = Tpt hb
  · rw [hQT, alphaFun_add_Tpt hb ht]
  by_cases hPQ0 : P + Q = 0
  · have hQeq : Q = -P := eq_neg_of_add_eq_zero_right hPQ0
    rw [hPQ0, hQeq, alphaFun_zero, alphaFun_neg, sqQuot_mul_self]
  by_cases hPQT : P + Q = Tpt hb
  · have hQeq : Q = -P + Tpt hb := by
      calc
        Q = -P + (P + Q) := by abel
        _ = -P + Tpt hb := by rw [hPQT]
    rw [hPQT, hQeq, alphaFun_add_Tpt hb ht, alphaFun_neg, ← mul_assoc, sqQuot_mul_self, one_mul]
  cases P with
  | zero => exact (hP0 rfl).elim
  | some x₁ y₁ h₁ =>
    cases Q with
    | zero => exact (hQ0 rfl).elim
    | some x₂ y₂ h₂ =>
      have hx₁ : x₁ ≠ 0 := fun h => hPT (eq_Tpt_of_x_eq_zero hb h₁ h)
      have hx₂ : x₂ ≠ 0 := fun h => hQT (eq_Tpt_of_x_eq_zero hb h₂ h)
      have hxy : ¬(x₁ = x₂ ∧ y₁ = (shortCurve a b).negY x₂ y₂) := by
        rintro ⟨hx, hy⟩
        exact hPQ0 (Point.add_of_Y_eq hx hy)
      set ℓ := (shortCurve a b).slope x₁ x₂ y₁ y₂
      set x₃ := (shortCurve a b).addX x₁ x₂ ℓ
      set ν := y₁ - ℓ * x₁
      have hx₃ : x₃ ≠ 0 := by
        intro h0
        apply hPQT
        rw [Point.add_some hxy]
        exact eq_Tpt_of_x_eq_zero hb _ h0
      have hV3 : ν ^ 2 = x₁ * x₂ * x₃ := (vieta_of_add h₁.1 h₂.1 hxy).2.2.1
      have hν : ν ≠ 0 := by
        intro h0
        have : x₁ * x₂ * x₃ = 0 := by rw [← hV3, h0]; ring
        exact mul_ne_zero (mul_ne_zero hx₁ hx₂) hx₃ this
      rw [Point.add_some hxy]
      simp only [alphaFun, dif_neg hx₁, dif_neg hx₂]
      rw [dif_neg hx₃]
      rw [← QuotientGroup.mk_mul, QuotientGroup.eq]
      let u := Units.mk0 (ν / x₃) (div_ne_zero hν hx₃)
      refine ⟨u, ?_⟩
      ext
      simp only [powMonoidHom_apply, Units.val_pow_eq_pow_val, Units.val_mul,
        Units.val_inv_eq_inv_val, Units.val_mk0, u]
      change (ν / x₃) ^ 2 = x₃⁻¹ * (x₁ * x₂)
      rw [div_pow, hV3]
      field_simp [hx₃]

/-- Exact characterization of the kernel of `α`: `α(P) = 1 ↔ P ∈ im(ψ)`. -/
private lemma alphaFun_eq_one_iff {a b : ℚ} (hb : b ≠ 0) (ht : a ^ 2 - 4 * b ≠ 0)
    (P : (shortCurve a b).Point) :
    alphaFun hb P = 1 ↔ P ∈ (psiHom hb ht).range := by
  constructor
  · intro hα
    cases P with
    | zero => exact ⟨0, psiHom_zero hb ht⟩
    | some x y h =>
      by_cases hx : x = 0
      · have hP : Point.some x y h = Tpt hb := eq_Tpt_of_x_eq_zero hb h hx
        rw [hP] at hα ⊢
        rw [alphaFun_Tpt, sqQuot_mk_eq_one_iff] at hα
        obtain ⟨r, hr, hrb⟩ := hα
        change r ^ 2 = b at hrb
        have hX_ne : a + 2 * r ≠ 0 ∨ a - 2 * r ≠ 0 := by
          by_contra hboth
          push_neg at hboth
          have : 4 * r = 0 := by linarith
          exact hr (by linarith)
        have hmk : ∀ s : ℚ, s ^ 2 = b → a + 2 * s ≠ 0 →
            Tpt hb ∈ (psiHom hb ht).range := by
          intro s hs hX0
          have hnsX : (shortCurve (-2 * a) (a ^ 2 - 4 * b)).Nonsingular (a + 2 * s) 0 := by
            rw [shortCurve_nonsingular_iff ht (dual_disc_ne_zero hb)]
            linear_combination -4 * (a + 2 * s) * hs
          refine ⟨Point.some (a + 2 * s) 0 hnsX, ?_⟩
          rw [psiHom_some hb ht hX0 hnsX]
          simp [Tpt]
        rcases hX_ne with h1 | h1
        · exact hmk r hrb h1
        · exact hmk (-r) (by simpa using hrb) (by simpa [sub_eq_add_neg] using h1)
      · simp only [alphaFun, dif_neg hx, sqQuot_mk_eq_one_iff] at hα
        obtain ⟨w, hw, hwx⟩ := hα
        change w ^ 2 = x at hwx
        have h1 : y ^ 2 = x ^ 3 + a * x ^ 2 + b * x := (shortCurve_equation_iff a b x y).mp h.1
        set X := a + 2 * w ^ 2 + 2 * y / w
        set Y := 2 * w * X
        have hprod : X * (a + 2 * w ^ 2 - 2 * y / w) = a ^ 2 - 4 * b := by
          dsimp only [X]
          field_simp [hw]
          rw [← hwx] at h1
          linear_combination -4 * h1
        have hX_ne : X ≠ 0 := fun h0 => ht (by rw [← hprod, h0, zero_mul])
        have hnsX : (shortCurve (-2 * a) (a ^ 2 - 4 * b)).Nonsingular X Y := by
          rw [shortCurve_nonsingular_iff ht (dual_disc_ne_zero hb)]
          dsimp only [Y]
          rw [← hprod]
          dsimp only [X]
          ring
        refine ⟨Point.some X Y hnsX, ?_⟩
        rw [psiHom_some hb ht hX_ne hnsX]
        simp only [Point.some.injEq]
        constructor
        · dsimp only [Y]
          field_simp [hX_ne]
          linear_combination 4 * hwx
        · dsimp only [Y]
          rw [← hprod, div_eq_iff (mul_ne_zero (by norm_num : (8 : ℚ) ≠ 0) (pow_ne_zero 2 hX_ne))]
          dsimp only [X]
          field_simp [hw] <;> ring
  · rintro ⟨R, rfl⟩
    cases R with
    | zero => simp [← Point.zero_def, alphaFun_zero]
    | some X Y hR =>
      by_cases hX : X = 0
      · have hRT : Point.some X Y hR = Tpt ht := eq_Tpt_of_x_eq_zero ht hR hX
        rw [hRT, psiHom_Tpt, alphaFun_zero]
      · rw [psiHom_some hb ht hX hR]
        by_cases hY : Y = 0
        · have hx0 : Y ^ 2 / (4 * X ^ 2) = 0 := by simp [hY]
          simp only [alphaFun, dif_pos hx0, sqQuot_mk_eq_one_iff, Units.val_mk0]
          have h1 := (shortCurve_equation_iff (-2 * a) (a ^ 2 - 4 * b) X Y).mp hR.1
          rw [hY] at h1
          have hquad : X ^ 2 - 2 * a * X + (a ^ 2 - 4 * b) = 0 := by
            apply mul_left_cancel₀ hX
            rw [mul_zero]
            linear_combination -h1
          refine ⟨(X - a) / 2, ?_, ?_⟩
          · intro h0
            have hXa : X = a := by linarith
            rw [hXa] at hquad
            exact hb (by linarith)
          · linear_combination hquad / 4
        · have hxne : Y ^ 2 / (4 * X ^ 2) ≠ 0 :=
            div_ne_zero (pow_ne_zero 2 hY) (mul_ne_zero (by norm_num) (pow_ne_zero 2 hX))
          simp only [alphaFun, dif_neg hxne, sqQuot_mk_eq_one_iff, Units.val_mk0]
          refine ⟨Y / (2 * X), div_ne_zero hY (mul_ne_zero (by norm_num) hX), ?_⟩
          ring

/-- Admissible soluble squarefree labels for `(A, B)`. -/
private abbrev AdmissibleLabels (A B : ℤ) :=
  {s : Bool × ↥(B.natAbs.primeFactors.powerset) //
    let m : ℚ := ∏ p ∈ s.2.val, (p : ℚ)
    let d := if s.1 then -m else m
    ∃ u v w : ℚ, (u ≠ 0 ∨ v ≠ 0) ∧ w ^ 2 = d * u ^ 4 + (A : ℚ) * u ^ 2 * v ^ 2 + ((B : ℚ) / d) * v ^ 4}

private lemma label_d_ne_zero {A B : ℤ} (s : AdmissibleLabels A B) :
    (if s.1.1 then -(∏ p ∈ s.1.2.val, (p : ℚ)) else ∏ p ∈ s.1.2.val, (p : ℚ)) ≠ 0 := by
  have hm : (∏ p ∈ s.1.2.val, (p : ℚ)) ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro p hp
    have hprime : Nat.Prime p :=
      Nat.prime_of_mem_primeFactors (Finset.mem_powerset.mp s.1.2.property hp)
    exact Nat.cast_ne_zero.mpr hprime.ne_zero
  split_ifs
  · exact neg_ne_zero.mpr hm
  · exact hm

private noncomputable def labelToSqQuot {A B : ℤ} (s : AdmissibleLabels A B) : SqQuot :=
  QuotientGroup.mk (Units.mk0 _ (label_d_ne_zero s))

/-- Every point on `E(A, B)` has its `α`-image realized by an admissible soluble label in `AdmissibleLabels A B`. -/
private lemma exists_label_eq_alpha {A B : ℤ} (hB : B ≠ 0) (ht : A ^ 2 - 4 * B ≠ 0)
    (P : (shortCurve (A : ℚ) (B : ℚ)).Point) :
    ∃ s : AdmissibleLabels A B, labelToSqQuot s = alphaFun (Int.cast_ne_zero.mpr hB) P := by
  have hBq : (B : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hB
  cases P with
  | zero =>
    refine ⟨⟨(false, ⟨∅, Finset.mem_powerset.mpr (Finset.empty_subset _)⟩), ?_⟩, ?_⟩
    · refine ⟨1, 0, 1, Or.inl one_ne_zero, ?_⟩
      simp
    · simp [← Point.zero_def, labelToSqQuot, alphaFun_zero]
  | some x y h =>
    by_cases hx : x = 0
    · have hP : Point.some x y h = Tpt hBq := eq_Tpt_of_x_eq_zero hBq h hx
      rw [hP]
      let T : Finset ℕ := B.natAbs.primeFactors.filter (fun p => Odd (B.natAbs.factorization p))
      let s_nat : ℕ := ∏ p ∈ B.natAbs.primeFactors, p ^ (B.natAbs.factorization p / 2)
      have hTsub : T ∈ B.natAbs.primeFactors.powerset :=
        Finset.mem_powerset.mpr (Finset.filter_subset _ _)
      have hfac := nat_eq_mul_sq_prod_odd_primeFactors B.natAbs (Int.natAbs_ne_zero.mpr hB)
      have hs_ne : (s_nat : ℚ) ≠ 0 := by
        apply Nat.cast_ne_zero.mpr
        apply Finset.prod_ne_zero_iff.mpr
        intro p hp
        exact pow_ne_zero _ (Nat.prime_of_mem_primeFactors hp).ne_zero
      let sgn : Bool := decide (B < 0)
      let m_q : ℚ := ∏ p ∈ T, (p : ℚ)
      let d_q : ℚ := if sgn then -m_q else m_q
      have hB_eq : (B : ℚ) = d_q * (s_nat : ℚ) ^ 2 := by
        have hnatQ : (B.natAbs : ℚ) = (s_nat : ℚ) ^ 2 * m_q := by
          have := congrArg (fun n : ℕ => (n : ℚ)) hfac
          simpa [T, s_nat, m_q, Nat.cast_mul, Nat.cast_pow, Nat.cast_prod] using this
        by_cases hneg : B < 0
        · have hsgn : sgn = true := decide_eq_true hneg
          have habs : (B.natAbs : ℚ) = -(B : ℚ) := by
            have : (B.natAbs : ℤ) = -B := Int.ofNat_natAbs_of_nonpos hneg.le
            simpa only [Int.cast_natCast, Int.cast_neg] using congrArg (Int.cast : ℤ → ℚ) this
          dsimp only [d_q]
          rw [if_pos hsgn]
          linarith
        · have hsgn : sgn = false := decide_eq_false hneg
          have habs : (B.natAbs : ℚ) = (B : ℚ) := by
            have : (B.natAbs : ℤ) = B := Int.natAbs_of_nonneg (not_lt.mp hneg)
            simpa only [Int.cast_natCast, Int.cast_neg] using congrArg (Int.cast : ℤ → ℚ) this
          dsimp only [d_q]
          rw [if_neg (by simp [hsgn])]
          linarith
      have hd_ne : d_q ≠ 0 := by
        intro h0
        rw [h0, zero_mul] at hB_eq
        exact hBq hB_eq
      refine ⟨⟨(sgn, ⟨T, hTsub⟩), ?_⟩, ?_⟩
      · refine ⟨0, 1, (s_nat : ℚ), Or.inr one_ne_zero, ?_⟩
        dsimp only
        change (s_nat : ℚ) ^ 2 = d_q * 0 ^ 4 + (A : ℚ) * 0 ^ 2 * 1 ^ 2 + (B : ℚ) / d_q * 1 ^ 4
        rw [hB_eq]
        field_simp [hd_ne] <;> ring
      · simp only [labelToSqQuot, alphaFun_Tpt]
        rw [QuotientGroup.eq]
        refine ⟨Units.mk0 (s_nat : ℚ) hs_ne, ?_⟩
        ext
        simp only [powMonoidHom_apply, Units.val_pow_eq_pow_val, Units.val_mul,
          Units.val_inv_eq_inv_val, Units.val_mk0]
        change (s_nat : ℚ) ^ 2 = d_q⁻¹ * (B : ℚ)
        rw [hB_eq]
        field_simp [hd_ne]
    · -- General affine point (x, y) with x ≠ 0.
      have h1 : y ^ 2 = x ^ 3 + (A : ℚ) * x ^ 2 + (B : ℚ) * x :=
        (shortCurve_equation_iff (A : ℚ) (B : ℚ) x y).mp h.1
      set p : ℤ := x.num
      set q : ℕ := x.den
      have hq_pos : 0 < q := x.pos
      have hq_ne : (q : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr x.den_nz
      have hx_eq : x = (p : ℚ) / (q : ℚ) := (Rat.num_div_den x).symm
      have hp_ne : p ≠ 0 := by
        intro hp0
        apply hx
        rw [hx_eq, hp0, Int.cast_zero, zero_div]
      have hsq_int : (y * (q : ℚ) ^ 2) ^ 2 =
          ((p * (q : ℤ) * (p ^ 2 + A * p * (q : ℤ) + B * (q : ℤ) ^ 2) : ℤ) : ℚ) := by
        push_cast
        rw [mul_pow, h1, hx_eq]
        field_simp [hq_ne]
      obtain ⟨r, hr_eq⟩ := rat_eq_int_of_sq_eq_int (y * (q : ℚ) ^ 2) _ hsq_int
      have hr_sqZ : r ^ 2 = p * (q : ℤ) * (p ^ 2 + A * p * (q : ℤ) + B * (q : ℤ) ^ 2) := by
        apply Int.cast_injective (α := ℚ)
        rw [← hsq_int, hr_eq]
        push_cast; rfl
      let n : ℕ := p.natAbs * q
      have hn_ne : n ≠ 0 := mul_ne_zero (Int.natAbs_ne_zero.mpr hp_ne) hq_pos.ne'
      let T : Finset ℕ := n.primeFactors.filter (fun ℓ => Odd (n.factorization ℓ))
      let s_nat : ℕ := ∏ ℓ ∈ n.primeFactors, ℓ ^ (n.factorization ℓ / 2)
      have hTsub : T ∈ B.natAbs.primeFactors.powerset := by
        rw [Finset.mem_powerset]
        intro ℓ hℓ
        rw [Finset.mem_filter] at hℓ
        have hprime : Nat.Prime ℓ := Nat.prime_of_mem_primeFactors hℓ.1
        have hdvdB : ℓ ∣ B.natAbs :=
          prime_dvd_B_of_odd_val hp_ne hq_pos x.reduced hr_sqZ hprime hℓ.2
        exact Nat.mem_primeFactors.mpr ⟨hprime, hdvdB, Int.natAbs_ne_zero.mpr hB⟩
      have hfac := nat_eq_mul_sq_prod_odd_primeFactors n hn_ne
      have hs_ne : (s_nat : ℚ) ≠ 0 := by
        apply Nat.cast_ne_zero.mpr
        apply Finset.prod_ne_zero_iff.mpr
        intro ℓ hℓ
        exact pow_ne_zero _ (Nat.prime_of_mem_primeFactors hℓ).ne_zero
      let sgn : Bool := decide (p < 0)
      let m_q : ℚ := ∏ ℓ ∈ T, (ℓ : ℚ)
      let d_q : ℚ := if sgn then -m_q else m_q
      let u_q : ℚ := (s_nat : ℚ) / (q : ℚ)
      have hu_ne : u_q ≠ 0 := div_ne_zero hs_ne hq_ne
      have hpx_eq : x = d_q * u_q ^ 2 := by
        have hnatQ : (p.natAbs : ℚ) * (q : ℚ) = (s_nat : ℚ) ^ 2 * m_q := by
          have := congrArg (fun k : ℕ => (k : ℚ)) hfac
          simpa [n, T, s_nat, m_q, Nat.cast_mul, Nat.cast_pow, Nat.cast_prod] using this
        have hpq_eq : (p : ℚ) * (q : ℚ) = d_q * (s_nat : ℚ) ^ 2 := by
          by_cases hneg : p < 0
          · have hsgn : sgn = true := decide_eq_true hneg
            have habs : (p.natAbs : ℚ) = -(p : ℚ) := by
              have : (p.natAbs : ℤ) = -p := Int.ofNat_natAbs_of_nonpos hneg.le
              simpa only [Int.cast_natCast, Int.cast_neg] using congrArg (Int.cast : ℤ → ℚ) this
            dsimp only [d_q]
            rw [if_pos hsgn]
            rw [habs] at hnatQ
            linarith
          · have hsgn : sgn = false := decide_eq_false hneg
            have habs : (p.natAbs : ℚ) = (p : ℚ) := by
              have : (p.natAbs : ℤ) = p := Int.natAbs_of_nonneg (not_lt.mp hneg)
              simpa only [Int.cast_natCast, Int.cast_neg] using congrArg (Int.cast : ℤ → ℚ) this
            dsimp only [d_q]
            rw [if_neg (by simp [hsgn])]
            rw [habs] at hnatQ
            linarith
        dsimp only [u_q]
        rw [hx_eq, div_pow]
        field_simp [hq_ne]
        linear_combination hpq_eq
      have hd_ne : d_q ≠ 0 := by
        intro h0
        rw [h0, zero_mul] at hpx_eq
        exact hx hpx_eq
      refine ⟨⟨(sgn, ⟨T, hTsub⟩), ?_⟩, ?_⟩
      · refine ⟨u_q, 1, y / (d_q * u_q), Or.inl hu_ne, ?_⟩
        dsimp only
        change (y / (d_q * u_q)) ^ 2 =
          d_q * u_q ^ 4 + (A : ℚ) * u_q ^ 2 * 1 ^ 2 + (B : ℚ) / d_q * 1 ^ 4
        rw [div_pow, h1, hpx_eq]
        field_simp [hd_ne, hu_ne]
      · simp only [labelToSqQuot, alphaFun, dif_neg hx]
        rw [QuotientGroup.eq]
        refine ⟨Units.mk0 u_q hu_ne, ?_⟩
        ext
        simp only [powMonoidHom_apply, Units.val_pow_eq_pow_val, Units.val_mul,
          Units.val_inv_eq_inv_val, Units.val_mk0]
        change u_q ^ 2 = d_q⁻¹ * x
        rw [hpx_eq]
        field_simp [hd_ne]

/-- The Silverman–Tate index bound `[E(A, B) : im(ψ)] ≤ C(A, B)`. -/
private lemma index_range_psiHom_le_C (A B : ℤ) (hB : B ≠ 0) (ht : A ^ 2 - 4 * B ≠ 0) :
    have hBq : (B : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hB
    have htq : (A : ℚ) ^ 2 - 4 * (B : ℚ) ≠ 0 := by exact_mod_cast ht
    (psiHom hBq htq).range.index ≤ Nat.card (AdmissibleLabels A B) := by
  classical
  have hBq : (B : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hB
  have htq : (A : ℚ) ^ 2 - 4 * (B : ℚ) ≠ 0 := by exact_mod_cast ht
  -- Descend α to an injective map on E(A, B).Point ⧸ (psiHom hBq htq).range.
  let α : (shortCurve (A : ℚ) (B : ℚ)).Point →+ Additive SqQuot :=
    { toFun := fun P => Additive.ofMul (alphaFun hBq P)
      map_zero' := congrArg Additive.ofMul (alphaFun_zero (a := (A : ℚ)) hBq)
      map_add' := fun P Q => congrArg Additive.ofMul (alphaFun_add hBq htq P Q) }
  let α_bar := QuotientAddGroup.lift (psiHom hBq htq).range α
    (fun P hP => congrArg Additive.ofMul ((alphaFun_eq_one_iff hBq htq P).mpr hP))
  have hα_bar_inj : Function.Injective α_bar := by
    intro x y hxy
    induction x using QuotientAddGroup.induction_on with
    | H P =>
      induction y using QuotientAddGroup.induction_on with
      | H Q =>
        change alphaFun hBq P = alphaFun hBq Q at hxy
        rw [QuotientAddGroup.eq]
        rw [← alphaFun_eq_one_iff hBq htq]
        rw [alphaFun_add hBq htq, alphaFun_neg hBq, hxy, sqQuot_mul_self]
  have hex : ∀ x : (shortCurve (A : ℚ) (B : ℚ)).Point ⧸ (psiHom hBq htq).range,
      ∃ s : AdmissibleLabels A B, labelToSqQuot s = (α_bar x).toMul := by
    intro x
    induction x using QuotientAddGroup.induction_on with
    | H P =>
      exact exists_label_eq_alpha hB ht P
  let inj : (shortCurve (A : ℚ) (B : ℚ)).Point ⧸ (psiHom hBq htq).range →
      AdmissibleLabels A B := fun x => Classical.choose (hex x)
  have hinj : Function.Injective inj := by
    intro x y hxy
    apply hα_bar_inj
    apply Additive.toMul.injective
    have hx := Classical.choose_spec (hex x)
    have hy := Classical.choose_spec (hex y)
    exact hx.symm.trans ((congrArg labelToSqQuot hxy).trans hy)
  dsimp only
  rw [AddSubgroup.index_eq_card]
  exact Nat.card_le_card_of_injective inj hinj

/-- Full geometric 2-isogeny descent conclusion for any elliptic curve `E/ℚ` with nonzero 2-torsion. -/
private lemma two_isogeny_descent (E : Affine ℚ) [E.IsElliptic]
    (h2 : ∃ x : E.Point, x ≠ 0 ∧ (2 : ℕ) • x = 0) :
    let C := fun a b : ℤ => Nat.card (AdmissibleLabels a b)
    ∃ a b : ℤ,
      let t : ℤ := a ^ 2 - 4 * b
      b ≠ 0 ∧ t ≠ 0 ∧
      (∃ v : VariableChange ℚ, v • E = (⟨0, (a : ℚ), 0, (b : ℚ), 0⟩ : WeierstrassCurve ℚ)) ∧
      let E' : Affine ℚ := ⟨0, (-2 * (a : ℚ)), 0, (t : ℚ), 0⟩
      ∃ (φ : E.Point →+ E'.Point) (ψ : E'.Point →+ E.Point),
        ψ.comp φ = nsmulAddMonoidHom 2 ∧ Nat.card φ.ker = 2 ∧ Nat.card ψ.ker = 2 ∧
        φ.range.index ≤ C (-2 * a) t ∧ ψ.range.index ≤ C a b := by
  intro C
  obtain ⟨a, b, hb, ht, v, hv⟩ := exists_integral_two_torsion_model E h2
  let t : ℤ := a ^ 2 - 4 * b
  have hBq : (b : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hb
  have htq : (a : ℚ) ^ 2 - 4 * (b : ℚ) ≠ 0 := by exact_mod_cast ht
  have ht_cast : (t : ℚ) = (a : ℚ) ^ 2 - 4 * (b : ℚ) := by dsimp [t]; push_cast; ring
  let e : E.Point ≃+ (shortCurve (a : ℚ) (b : ℚ)).Point := isoOfVariableChangeEq v hv
  let E' : Affine ℚ := ⟨0, -2 * (a : ℚ), 0, (t : ℚ), 0⟩
  have hE'_eq : shortCurve (-2 * (a : ℚ)) ((a : ℚ) ^ 2 - 4 * (b : ℚ)) = E' := by
    dsimp [shortCurve, E']
    rw [ht_cast]
  let e' : (shortCurve (-2 * (a : ℚ)) ((a : ℚ) ^ 2 - 4 * (b : ℚ))).Point ≃+ E'.Point :=
    Point.equivOfEq hE'_eq
  let φ₀ := phiHom hBq htq
  let ψ₀ := psiHom hBq htq
  let φ : E.Point →+ E'.Point := (e'.toAddMonoidHom.comp φ₀).comp e.toAddMonoidHom
  let ψ : E'.Point →+ E.Point := (e.symm.toAddMonoidHom.comp ψ₀).comp e'.symm.toAddMonoidHom
  refine ⟨a, b, hb, ht, ⟨v, hv⟩, φ, ψ, ?_, ?_, ?_, ?_, ?_⟩
  · -- ψ.comp φ = nsmulAddMonoidHom 2
    ext P
    change e.symm (ψ₀ (e'.symm (e' (φ₀ (e P))))) = (2 : ℕ) • P
    rw [AddEquiv.symm_apply_apply]
    have hcomp := congrArg (fun f : (shortCurve (a : ℚ) (b : ℚ)).Point →+ _ => f (e P))
      (psiHom_comp_phiHom hBq htq)
    change ψ₀ (φ₀ (e P)) = (2 : ℕ) • e P at hcomp
    rw [hcomp, ← map_nsmul, AddEquiv.symm_apply_apply]
  · -- Nat.card φ.ker = 2
    have hker : φ.ker ≃ φ₀.ker :=
      { toFun := fun P => ⟨e P.1, by
          have hP : e' (φ₀ (e P.1)) = 0 := P.2
          exact (map_eq_zero_iff e' e'.injective).mp hP⟩
        invFun := fun Q => ⟨e.symm Q.1, by
          change e' (φ₀ (e (e.symm Q.1))) = 0
          rw [AddEquiv.apply_symm_apply, Q.2, map_zero]⟩
        left_inv := fun P => Subtype.ext (e.symm_apply_apply P.1)
        right_inv := fun Q => Subtype.ext (e.apply_symm_apply Q.1) }
    rw [Nat.card_congr hker]
    exact card_ker_phiHom hBq htq
  · -- Nat.card ψ.ker = 2
    have hker : ψ.ker ≃ ψ₀.ker :=
      { toFun := fun P => ⟨e'.symm P.1, by
          have hP : e.symm (ψ₀ (e'.symm P.1)) = 0 := P.2
          exact (map_eq_zero_iff e.symm e.symm.injective).mp hP⟩
        invFun := fun Q => ⟨e' Q.1, by
          change e.symm (ψ₀ (e'.symm (e' Q.1))) = 0
          rw [AddEquiv.symm_apply_apply, Q.2, map_zero]⟩
        left_inv := fun P => Subtype.ext (e'.apply_symm_apply P.1)
        right_inv := fun Q => Subtype.ext (e'.symm_apply_apply Q.1) }
    rw [Nat.card_congr hker]
    exact card_ker_psiHom hBq htq
  · -- φ.range.index ≤ C (-2 * a) t
    have hrange_φ : φ.range = φ₀.range.map e'.toAddMonoidHom := by
      dsimp only [φ]
      rw [AddMonoidHom.range_comp, AddMonoidHom.range_eq_top.mpr e.surjective,
        ← AddMonoidHom.range_eq_map, AddMonoidHom.range_comp]
    have hidx_eq : φ.range.index = φ₀.range.index := by
      rw [hrange_φ]
      exact AddSubgroup.index_map_equiv φ₀.range e'
    rw [hidx_eq, range_phiHom_eq_range_psiHom_dual hBq htq]
    have hdisc_dual : (-2 * a) ^ 2 - 4 * t ≠ 0 := by
      have h1 : (-2 * a) ^ 2 - 4 * t = 16 * b := by dsimp [t]; ring
      rw [h1]
      exact mul_ne_zero (by norm_num) hb
    have bound (u w : ℚ) (hw : w ≠ 0) (hd : u ^ 2 - 4 * w ≠ 0)
        (hu : u = ((-2 * a : ℤ) : ℚ)) (hw' : w = (t : ℚ)) :
        (psiHom hw hd).range.index ≤ C (-2 * a) t := by
      subst u w
      exact index_range_psiHom_le_C (-2 * a) t ht hdisc_dual
    exact bound _ _ htq (dual_disc_ne_zero hBq) (by push_cast; ring) ht_cast.symm
  · -- ψ.range.index ≤ C a b
    have hrange_ψ : ψ.range = ψ₀.range.map e.symm.toAddMonoidHom := by
      dsimp only [ψ]
      rw [AddMonoidHom.range_comp, AddMonoidHom.range_eq_top.mpr e'.symm.surjective,
        ← AddMonoidHom.range_eq_map, AddMonoidHom.range_comp]
    rw [hrange_ψ, AddEquiv.toAddMonoidHom_eq_coe, AddSubgroup.index_map_equiv ψ₀.range e.symm]
    exact index_range_psiHom_le_C a b hb ht

end TwoDescentAlpha

end TwoIsogenyDescent

theorem OMA.solution : OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H4_R3_H3_R1.H1 := by
  intro E _
  refine ⟨?_, TwoIsogenyDescent.two_isogeny_descent E⟩
  exact Module.Finite.iff_addGroup_fg.mpr WeierstrassCurve.Affine.fg_point_of_numberField
