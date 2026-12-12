import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H3_R3_H2_R1_H1_R1
import Mathlib

-- Step WeierstrassCurve.Affine.NumberField.weakBSD.R3.H3.R3.H2.R1.H1.R1.H1: hypothesis H1 of reduction WeierstrassCurve.Affine.NumberField.weakBSD.R3.H3.R3.H2.R1.H1.R1
-- Credit: @granaria

/-
# Exact 3-descent cardinality formula over arbitrary number fields

We prove `OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H3_R3_H2_R1_H1_R1.H1`:
for every number field `K` and elliptic curve `E : WeierstrassCurve.Affine K`,
`Nat.card S = Nat.card E(K)[3] * (Nat.card (F / 3 F) * Nat.card Ш(E/K)[3])`,
where `F = E(K) / torsion` and `S` is the 3-Selmer group defined inside `Z ⧸ B`.

The proof combines four self-contained parts:
1. **Surjectivity of `[3]` on `E(K̄)`**: short Weierstrass reduction via
   `variableChangeUnitOneEquiv` and a degree-9 polynomial root with Bézout resultant certificate
   `U · N + V · ψ₃ = 64 (4a³ + 27b²)²`.
2. **Continuous Galois cohomology identifications**: `C⁰(G_K, E(K̄)) ≃+ E(K̄)`,
   `ker(d⁰) ≃+ E(K)`, surjectivity of `[3]` on `C⁰`, and `im(d⁰) = ker(π¹)` in `TopModuleCat ℤ`.
3. **Kummer 3-descent cardinality and torsion splitting**: unconditional `Nat.card` identity
   `Nat.card S = Nat.card (E(K) / 3 E(K)) * Nat.card Ш(E/K)[3]` (adapted from the abstract
   Kummer count in `Rat.weakBSD.R1.H2.R1.H2.R2.H2.R2.H2.R2`, credit `@andrewleber`), together
   with `Nat.card (E(K) / 3 E(K)) = Nat.card E(K)[3] * Nat.card (F / 3 F)` from finiteness of
   the 3-primary torsion `E(K)[3^∞]`.
4. **Finiteness of `E(K)[3^∞]`**: integral short Weierstrass model over `𝓞 K`, choice of a
   height-one prime `v ∤ 6 (4 A³ + 27 B²)` (residue field cardinality `absNorm v.asIdeal`),
   valuation preservation `val (x(3P)) = val x > 1` on the formal kernel of reduction, and
   injective reduction `E(K)[3^∞] ↪ Option ((𝓞 K ⧸ v) × (𝓞 K ⧸ v))`.
-/

namespace OMA.R3H3R3H2R1H1R1H1

open Filter CategoryTheory Limits ContinuousCohomology TopRep ContRepresentation
open scoped Topology BigOperators

/- ## Section 1: Surjectivity of `[3]` on elliptic curves over algebraically closed char-0 fields -/

section SurjectiveThree

open WeierstrassCurve WeierstrassCurve.Affine Polynomial

variable {L : Type*} [Field L] [DecidableEq L]

/-- Variable change `(X, Y) ↦ (X + r, Y + s X + t)` induces an isomorphism of point groups
`(⟨1, r, s, t⟩ • W).Point ≃+ W.Point`. -/
private def variableChangeUnitOneEquiv (W : WeierstrassCurve.Affine L) (r s t : L) :
    (VariableChange.mk (1 : Lˣ) r s t • W).toAffine.Point ≃+ W.Point := by
  let C : VariableChange L := ⟨1, r, s, t⟩
  let W' : WeierstrassCurve.Affine L := (C • W).toAffine
  have ha1 : W'.a₁ = W.a₁ + 2 * s := by
    change (C • W).a₁ = _; simp [C, variableChange_a₁]
  have ha2 : W'.a₂ = W.a₂ - s * W.a₁ + 3 * r - s ^ 2 := by
    change (C • W).a₂ = _; simp [C, variableChange_a₂]
  have ha3 : W'.a₃ = W.a₃ + r * W.a₁ + 2 * t := by
    change (C • W).a₃ = _; simp [C, variableChange_a₃]
  have ha4 : W'.a₄ = W.a₄ - s * W.a₃ + 2 * r * W.a₂ - (t + r * s) * W.a₁ + 3 * r ^ 2 - 2 * s * t := by
    change (C • W).a₄ = _; simp [C, variableChange_a₄]
  have ha6 : W'.a₆ = W.a₆ + r * W.a₄ + r ^ 2 * W.a₂ + r ^ 3 - t * W.a₃ - t ^ 2 - r * t * W.a₁ := by
    change (C • W).a₆ = _; simp [C, variableChange_a₆]
  have heq_iff (x y : L) : W.Equation (x + r) (y + s * x + t) ↔ W'.Equation x y := by
    rw [equation_iff', equation_iff', ha1, ha2, ha3, ha4, ha6]
    constructor <;> intro h <;> linear_combination h
  have hns_iff (x y : L) : W.Nonsingular (x + r) (y + s * x + t) ↔ W'.Nonsingular x y := by
    rw [nonsingular_iff', nonsingular_iff', heq_iff]
    refine and_congr_right fun _ ↦ ?_
    have hY : 2 * (y + s * x + t) + W.a₁ * (x + r) + W.a₃ = 2 * y + W'.a₁ * x + W'.a₃ := by
      rw [ha1, ha3]; ring
    have hX : W.a₁ * (y + s * x + t) - (3 * (x + r) ^ 2 + 2 * W.a₂ * (x + r) + W.a₄) =
        (W'.a₁ * y - (3 * x ^ 2 + 2 * W'.a₂ * x + W'.a₄)) - s * (2 * y + W'.a₁ * x + W'.a₃) := by
      rw [ha1, ha2, ha3, ha4]; ring
    rw [hY, hX]
    constructor
    · rintro (h1 | h2)
      · by_cases h0 : 2 * y + W'.a₁ * x + W'.a₃ = 0
        · left; rw [h0, mul_zero, sub_zero] at h1; exact h1
        · right; exact h0
      · right; exact h2
    · rintro (h1 | h2)
      · by_cases h0 : 2 * y + W'.a₁ * x + W'.a₃ = 0
        · left; rw [h0, mul_zero, sub_zero]; exact h1
        · right; exact h0
      · right; exact h2
  have hnegY (x y : L) : W.negY (x + r) (y + s * x + t) = W'.negY x y + s * x + t := by
    simp only [negY, ha1, ha3]; ring
  have hslope (x₁ x₂ y₁ y₂ : L) (h₁ : W'.Equation x₁ y₁) (h₂ : W'.Equation x₂ y₂)
      (hxy : ¬(x₁ = x₂ ∧ y₁ = W'.negY x₂ y₂)) :
      W.slope (x₁ + r) (x₂ + r) (y₁ + s * x₁ + t) (y₂ + s * x₂ + t) =
        W'.slope x₁ x₂ y₁ y₂ + s := by
    by_cases hx : x₁ = x₂
    · have hy : y₁ ≠ W'.negY x₂ y₂ := fun h ↦ hxy ⟨hx, h⟩
      rcases hx, Y_eq_of_Y_ne h₁ h₂ hx hy with ⟨rfl, rfl⟩
      have hy' : y₁ + s * x₁ + t ≠ W.negY (x₁ + r) (y₁ + s * x₁ + t) := by
        rw [hnegY]; intro h; apply hy; linear_combination h
      rw [slope_of_Y_ne rfl hy', slope_of_Y_ne rfl hy]
      have hden : (y₁ + s * x₁ + t) - W.negY (x₁ + r) (y₁ + s * x₁ + t) = y₁ - W'.negY x₁ y₁ := by
        rw [hnegY]; ring
      have hden0 : y₁ - W'.negY x₁ y₁ ≠ 0 := sub_ne_zero.mpr hy
      rw [hden]
      field_simp [hden0]
      simp only [negY, ha1, ha2, ha3, ha4]
      ring
    · have hx' : x₁ + r ≠ x₂ + r := fun h ↦ hx (add_right_cancel h)
      rw [slope_of_X_ne hx', slope_of_X_ne hx]
      have hdx : x₁ - x₂ ≠ 0 := sub_ne_zero.mpr hx
      have hdx' : (x₁ + r) - (x₂ + r) = x₁ - x₂ := by ring
      rw [hdx']
      field_simp [hdx]
      ring
  have haddX (x₁ x₂ ℓ : L) :
      W.addX (x₁ + r) (x₂ + r) (ℓ + s) = W'.addX x₁ x₂ ℓ + r := by
    simp only [addX, ha1, ha2]; ring
  have haddY (x₁ x₂ y₁ ℓ : L) :
      W.addY (x₁ + r) (x₂ + r) (y₁ + s * x₁ + t) (ℓ + s) =
        W'.addY x₁ x₂ y₁ ℓ + s * W'.addX x₁ x₂ ℓ + t := by
    simp only [addY, negAddY, negY, addX, ha1, ha2, ha3]; ring
  refine
    { toFun := fun P ↦ match P with
        | .zero => .zero
        | .some x y h => .some (x + r) (y + s * x + t) ((hns_iff x y).mpr h)
      invFun := fun Q ↦ match Q with
        | .zero => .zero
        | .some x y h => .some (x - r) (y - s * (x - r) - t)
            ((hns_iff (x - r) (y - s * (x - r) - t)).mp (by
              have hx : x - r + r = x := by ring
              have hy : y - s * (x - r) - t + s * (x - r) + t = y := by ring
              rwa [hx, hy]))
      left_inv := fun P ↦ by
        cases P with
        | zero => rfl
        | some x y h =>
          simp only [Point.some.injEq]
          exact ⟨by ring, by ring⟩
      right_inv := fun Q ↦ by
        cases Q with
        | zero => rfl
        | some x y h =>
          simp only [Point.some.injEq]
          exact ⟨by ring, by ring⟩
      map_add' := fun P Q ↦ by
        cases P with
        | zero =>
          cases Q <;> rfl
        | some x₁ y₁ h₁ =>
          cases Q with
          | zero => rfl
          | some x₂ y₂ h₂ =>
            by_cases hxy : x₁ = x₂ ∧ y₁ = W'.negY x₂ y₂
            · have hx' : x₁ + r = x₂ + r := congrArg (· + r) hxy.1
              have hy' : y₁ + s * x₁ + t = W.negY (x₂ + r) (y₂ + s * x₂ + t) := by
                rw [hnegY, hxy.1, hxy.2]
              rw [Point.add_of_Y_eq hxy.1 hxy.2, Point.add_of_Y_eq hx' hy']
              rfl
            · have hxy' : ¬(x₁ + r = x₂ + r ∧
                  y₁ + s * x₁ + t = W.negY (x₂ + r) (y₂ + s * x₂ + t)) := by
                rintro ⟨hx', hy'⟩
                apply hxy
                have hx : x₁ = x₂ := add_right_cancel hx'
                rw [hnegY, hx] at hy'
                exact ⟨hx, by linear_combination hy'⟩
              rw [Point.add_some hxy, Point.add_some hxy']
              simp only [Point.some.injEq]
              rw [hslope x₁ x₂ y₁ y₂ h₁.1 h₂.1 hxy, haddX, haddY]
              exact ⟨rfl, rfl⟩ }

private def evalN (a b x : L) : L :=
  x ^ 9 - 12 * a * x ^ 7 - 96 * b * x ^ 6 + 30 * a ^ 2 * x ^ 5 - 24 * a * b * x ^ 4 +
    (36 * a ^ 3 + 48 * b ^ 2) * x ^ 3 + 48 * a ^ 2 * b * x ^ 2 +
    (9 * a ^ 4 + 96 * a * b ^ 2) * x + (8 * a ^ 3 * b + 64 * b ^ 3)

private def evalPsi3 (a b x : L) : L :=
  3 * x ^ 4 + 6 * a * x ^ 2 + 12 * b * x - a ^ 2

omit [DecidableEq L] in
private lemma bezout_N_psi3 (a b x : L) :
    (189 * x ^ 3 + 405 * a * x + 729 * b) * evalN a b x +
      (-63 * x ^ 8 + 747 * a * x ^ 6 + 6057 * b * x ^ 5 - 1785 * a ^ 2 * x ^ 4 +
        2286 * a * b * x ^ 3 - (2499 * a ^ 3 + 3924 * b ^ 2) * x ^ 2 - 2487 * a ^ 2 * b * x -
        (1024 * a ^ 4 + 7992 * a * b ^ 2)) * evalPsi3 a b x =
      64 * (4 * a ^ 3 + 27 * b ^ 2) ^ 2 := by
  unfold evalN evalPsi3
  ring

omit [DecidableEq L] in
private lemma N_sub_x_psi3_sq (a b x : L) :
    evalN a b x - x * (evalPsi3 a b x) ^ 2 =
      (x ^ 3 + a * x + b) *
        (-8 * x ^ 6 - 40 * a * x ^ 4 - 160 * b * x ^ 3 + 40 * a ^ 2 * x ^ 2 +
          32 * a * b * x + 8 * a ^ 3 + 64 * b ^ 2) := by
  unfold evalN evalPsi3
  ring

/-- Explicit x-coordinate formula for `3 • P` on a short Weierstrass curve `y² = x³ + a x + b`. -/
private lemma short_three_nsmul_x [CharZero L]
    (W : WeierstrassCurve.Affine L) (h1 : W.a₁ = 0) (h2 : W.a₂ = 0) (h3 : W.a₃ = 0)
    {x y : L} (hP : W.Nonsingular x y) (hy : y ≠ 0) (hpsi3 : evalPsi3 W.a₄ W.a₆ x ≠ 0) :
    ∃ (y₃ : L) (h₃ : W.Nonsingular (evalN W.a₄ W.a₆ x / (evalPsi3 W.a₄ W.a₆ x) ^ 2) y₃),
      (3 : ℕ) • Point.some x y hP = Point.some (evalN W.a₄ W.a₆ x / (evalPsi3 W.a₄ W.a₆ x) ^ 2) y₃ h₃ := by
  let a := W.a₄
  let b := W.a₆
  have hpsi3' : evalPsi3 a b x ≠ 0 := hpsi3
  have hy2 : y ^ 2 = x ^ 3 + a * x + b := by
    have he := (W.equation_iff x y).mp hP.1
    simp only [h1, h2, h3, zero_mul, add_zero] at he
    exact he
  have hy_ne_neg : y ≠ W.negY x y := by
    simp only [negY, h1, h3, zero_mul, sub_zero]
    intro h
    have h2y : (2 : L) * y = 0 := by linear_combination h
    exact (mul_ne_zero (by norm_num : (2 : L) ≠ 0) hy) h2y
  have h2P : Point.some x y hP + Point.some x y hP =
      Point.some _ _ (nonsingular_add hP hP fun hxy ↦ hy_ne_neg hxy.2) :=
    Point.add_self_of_Y_ne hy_ne_neg
  let ℓ₁ := W.slope x x y y
  let x₂ := W.addX x x ℓ₁
  let y₂ := W.addY x x y ℓ₁
  have hℓ₁ : ℓ₁ = (3 * x ^ 2 + a) / (2 * y) := by
    dsimp only [ℓ₁]
    rw [slope_of_Y_ne rfl hy_ne_neg]
    simp only [negY, h1, h2, h3, zero_mul, mul_zero, add_zero, sub_zero, a]
    congr 1; ring
  have hx₂_sub : x₂ - x = -evalPsi3 a b x / (4 * y ^ 2) := by
    have h4y2 : 4 * y ^ 2 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 2 hy)
    dsimp only [x₂]
    simp only [addX, h1, h2, zero_mul, add_zero, sub_zero, hℓ₁, evalPsi3]
    rw [div_pow, show (2 * y) ^ 2 = 4 * y ^ 2 by ring]
    field_simp [h4y2]
    linear_combination -12 * x * hy2
  have hx₂_ne : x₂ ≠ x := by
    rw [← sub_ne_zero, hx₂_sub]
    exact div_ne_zero (neg_ne_zero.mpr hpsi3) (mul_ne_zero (by norm_num) (pow_ne_zero 2 hy))
  have h3P : (3 : ℕ) • Point.some x y hP =
      Point.some (W.addX x₂ x (W.slope x₂ x y₂ y)) (W.addY x₂ x y₂ (W.slope x₂ x y₂ y))
        (nonsingular_add (nonsingular_add hP hP fun hxy ↦ hy_ne_neg hxy.2) hP
          fun hxy ↦ hx₂_ne hxy.1) := by
    rw [show (3 : ℕ) = 2 + 1 from rfl, add_nsmul, two_nsmul, one_nsmul, h2P]
    exact Point.add_of_X_ne hx₂_ne
  have hx₃_eq : W.addX x₂ x (W.slope x₂ x y₂ y) = evalN a b x / (evalPsi3 a b x) ^ 2 := by
    have hdx : x₂ - x ≠ 0 := sub_ne_zero.mpr hx₂_ne
    have h2y : 2 * y ≠ 0 := mul_ne_zero (by norm_num) hy
    have h4y2 : 4 * y ^ 2 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 2 hy)
    have hℓ₂ : W.slope x₂ x y₂ y = -ℓ₁ + 8 * y ^ 3 / evalPsi3 a b x := by
      rw [slope_of_X_ne hx₂_ne]
      have hy₂_eq : y₂ - y = -(ℓ₁ * (x₂ - x) + 2 * y) := by
        dsimp only [y₂]
        simp only [addY, negAddY, negY, h1, h3, zero_mul, sub_zero]
        ring
      rw [hy₂_eq, hx₂_sub]
      field_simp [hdx, h4y2, hpsi3']
      ring
    have hx₃_clean : W.addX x₂ x (W.slope x₂ x y₂ y) =
        x - 8 * (3 * x ^ 2 + a) * y ^ 2 / evalPsi3 a b x + 64 * y ^ 6 / (evalPsi3 a b x) ^ 2 := by
      simp only [addX, h1, h2, zero_mul, add_zero, sub_zero, hℓ₂]
      have hx₂_eq : x₂ = ℓ₁ ^ 2 - 2 * x := by
        dsimp only [x₂]; simp [addX, h1, h2]; ring
      rw [hx₂_eq, hℓ₁]
      field_simp [h2y, hpsi3']
      ring
    rw [hx₃_clean]
    have hnum : x * (evalPsi3 a b x) ^ 2 - 8 * (3 * x ^ 2 + a) * y ^ 2 * evalPsi3 a b x +
        64 * y ^ 6 = evalN a b x := by
      unfold evalN evalPsi3
      linear_combination
        (-8 * (-a ^ 3 - 5 * a ^ 2 * x ^ 2 - 4 * a * b * x + 5 * a * x ^ 4 -
          8 * a * x * y ^ 2 - 8 * b ^ 2 + 20 * b * x ^ 3 - 8 * b * y ^ 2 +
          x ^ 6 - 8 * x ^ 3 * y ^ 2 - 8 * y ^ 4)) * hy2
    have hpsi2 : (evalPsi3 a b x) ^ 2 ≠ 0 := pow_ne_zero 2 hpsi3'
    rw [show x - 8 * (3 * x ^ 2 + a) * y ^ 2 / evalPsi3 a b x +
          64 * y ^ 6 / (evalPsi3 a b x) ^ 2 =
        (x * (evalPsi3 a b x) ^ 2 - 8 * (3 * x ^ 2 + a) * y ^ 2 * evalPsi3 a b x +
          64 * y ^ 6) / (evalPsi3 a b x) ^ 2 by field_simp [hpsi3', hpsi2], hnum]
  refine ⟨W.addY x₂ x y₂ (W.slope x₂ x y₂ y), ?_, ?_⟩
  · rw [← hx₃_eq]
    exact nonsingular_add (nonsingular_add hP hP fun hxy ↦ hy_ne_neg hxy.2) hP
      fun hxy ↦ hx₂_ne hxy.1
  · rw [h3P]
    simp only [Point.some.injEq]
    exact ⟨hx₃_eq, trivial⟩

/-- Surjectivity of `[3]` on a short Weierstrass elliptic curve over an algebraically closed
field of characteristic `0`. -/
private lemma nsmul_three_surjective_short [IsAlgClosed L] [CharZero L]
    (W : WeierstrassCurve.Affine L) [W.IsElliptic]
    (h1 : W.a₁ = 0) (h2 : W.a₂ = 0) (h3 : W.a₃ = 0) :
    Function.Surjective (nsmulAddMonoidHom (α := W.Point) 3) := by
  let a := W.a₄
  let b := W.a₆
  have hΔ : 4 * a ^ 3 + 27 * b ^ 2 ≠ 0 := by
    have hΔW : W.Δ ≠ 0 := W.coe_Δ' ▸ W.Δ'.ne_zero
    intro h0
    apply hΔW
    have hΔeq : W.Δ = -16 * (4 * a ^ 3 + 27 * b ^ 2) := by
      simp only [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
        WeierstrassCurve.b₆, WeierstrassCurve.b₈, h1, h2, h3, a, b]
      ring
    rw [hΔeq, h0, mul_zero]
  intro Q
  cases Q with
  | zero =>
    exact ⟨0, by simp; rfl⟩
  | some x₀ y₀ hQ =>
    by_cases hy₀ : y₀ = 0
    · refine ⟨Point.some x₀ y₀ hQ, ?_⟩
      have hneg : y₀ = W.negY x₀ y₀ := by
        simp [negY, h1, h3, hy₀]
      have h2Q : Point.some x₀ y₀ hQ + Point.some x₀ y₀ hQ = 0 := Point.add_self_of_Y_eq hneg
      change (3 : ℕ) • Point.some x₀ y₀ hQ = Point.some x₀ y₀ hQ
      rw [show (3 : ℕ) = 2 + 1 from rfl, add_nsmul, two_nsmul, one_nsmul, h2Q, zero_add]
    · have hQ_eq : y₀ ^ 2 = x₀ ^ 3 + a * x₀ + b := by
        have he := (W.equation_iff x₀ y₀).mp hQ.1
        simp only [h1, h2, h3, zero_mul, add_zero] at he
        exact he
      have hcub₀ : x₀ ^ 3 + a * x₀ + b ≠ 0 := by
        rw [← hQ_eq]
        exact pow_ne_zero 2 hy₀
      let Npoly : L[X] :=
        X ^ 9 - C (12 * a) * X ^ 7 - C (96 * b) * X ^ 6 + C (30 * a ^ 2) * X ^ 5 -
          C (24 * a * b) * X ^ 4 + C (36 * a ^ 3 + 48 * b ^ 2) * X ^ 3 +
          C (48 * a ^ 2 * b) * X ^ 2 + C (9 * a ^ 4 + 96 * a * b ^ 2) * X +
          C (8 * a ^ 3 * b + 64 * b ^ 3)
      let psiPoly : L[X] := C 3 * X ^ 4 + C (6 * a) * X ^ 2 + C (12 * b) * X - C (a ^ 2)
      let poly : L[X] := Npoly - C x₀ * psiPoly ^ 2
      have hdeg_poly : poly.degree = (9 : WithBot ℕ) := by
        have hlt_pow : ∀ (c : L) (k : ℕ), k < 9 → (C c * X ^ k).degree < (9 : WithBot ℕ) := by
          intro c k hk
          exact (degree_C_mul_X_pow_le k c).trans_lt (WithBot.coe_lt_coe.mpr hk)
        have hlt_C : ∀ c : L, (C c).degree < (9 : WithBot ℕ) := fun c ↦
          degree_C_le.trans_lt (by decide)
        have hpsi_le : psiPoly.degree ≤ (4 : WithBot ℕ) := by
          refine (degree_sub_le _ _).trans (max_le ?_ (degree_C_le.trans (by decide)))
          refine (degree_add_le _ _).trans (max_le ?_
            ((degree_C_mul_X_le _).trans (by decide)))
          refine (degree_add_le _ _).trans (max_le ?_
            ((degree_C_mul_X_pow_le 2 _).trans (by decide)))
          exact degree_C_mul_X_pow_le 4 _
        have htail_lt : (C x₀ * psiPoly ^ 2).degree < (9 : WithBot ℕ) := by
          have h1' : (psiPoly ^ 2).degree ≤ (8 : WithBot ℕ) := by
            rw [sq]
            exact (degree_mul_le _ _).trans (add_le_add hpsi_le hpsi_le)
          calc
            (C x₀ * psiPoly ^ 2).degree ≤ (C x₀).degree + (psiPoly ^ 2).degree := degree_mul_le _ _
            _ ≤ (0 : WithBot ℕ) + (8 : WithBot ℕ) := add_le_add degree_C_le h1'
            _ < (9 : WithBot ℕ) := by decide
        have hNpoly_eq : Npoly = X ^ 9 +
            (-C (12 * a) * X ^ 7 - C (96 * b) * X ^ 6 + C (30 * a ^ 2) * X ^ 5 -
              C (24 * a * b) * X ^ 4 + C (36 * a ^ 3 + 48 * b ^ 2) * X ^ 3 +
              C (48 * a ^ 2 * b) * X ^ 2 + C (9 * a ^ 4 + 96 * a * b ^ 2) * X +
              C (8 * a ^ 3 * b + 64 * b ^ 3)) := by
          dsimp only [Npoly]; ring
        have hR_lt : (-C (12 * a) * X ^ 7 - C (96 * b) * X ^ 6 + C (30 * a ^ 2) * X ^ 5 -
            C (24 * a * b) * X ^ 4 + C (36 * a ^ 3 + 48 * b ^ 2) * X ^ 3 +
            C (48 * a ^ 2 * b) * X ^ 2 + C (9 * a ^ 4 + 96 * a * b ^ 2) * X +
            C (8 * a ^ 3 * b + 64 * b ^ 3)).degree < (9 : WithBot ℕ) := by
          have hneg7 : (-C (12 * a) * X ^ 7).degree < (9 : WithBot ℕ) := by
            rw [neg_mul, degree_neg]; exact hlt_pow _ 7 (by omega)
          have h1x : (C (9 * a ^ 4 + 96 * a * b ^ 2) * X).degree < (9 : WithBot ℕ) :=
            (degree_C_mul_X_le _).trans_lt (by decide)
          refine (degree_add_le _ _).trans_lt (max_lt ?_ (hlt_C _))
          refine (degree_add_le _ _).trans_lt (max_lt ?_ h1x)
          refine (degree_add_le _ _).trans_lt (max_lt ?_ (hlt_pow _ 2 (by omega)))
          refine (degree_add_le _ _).trans_lt (max_lt ?_ (hlt_pow _ 3 (by omega)))
          refine (degree_sub_le _ _).trans_lt (max_lt ?_ (hlt_pow _ 4 (by omega)))
          refine (degree_add_le _ _).trans_lt (max_lt ?_ (hlt_pow _ 5 (by omega)))
          refine (degree_sub_le _ _).trans_lt (max_lt hneg7 (hlt_pow _ 6 (by omega)))
        have hNdeg : Npoly.degree = (9 : WithBot ℕ) := by
          rw [hNpoly_eq, degree_add_eq_left_of_degree_lt (by simpa [degree_X_pow] using hR_lt),
            degree_X_pow]
          rfl
        dsimp only [poly]
        rw [degree_sub_eq_left_of_degree_lt (hNdeg ▸ htail_lt), hNdeg]
      have hdeg_ne : poly.degree ≠ 0 := by
        rw [hdeg_poly]; decide
      obtain ⟨x, hxroot⟩ := IsAlgClosed.exists_root poly hdeg_ne
      have hN_eval : Npoly.eval x = evalN a b x := by simp [Npoly, evalN]
      have hpsi_eval : psiPoly.eval x = evalPsi3 a b x := by simp [psiPoly, evalPsi3]
      have hroot : evalN a b x = x₀ * (evalPsi3 a b x) ^ 2 := by
        have hx' : poly.eval x = 0 := hxroot
        simp only [poly, eval_sub, eval_mul, eval_C, eval_pow, hN_eval, hpsi_eval,
          sub_eq_zero] at hx'
        exact hx'
      have hpsi3 : evalPsi3 a b x ≠ 0 := by
        intro h0
        have hN0 : evalN a b x = 0 := by rw [hroot, h0]; ring
        have hbez := bezout_N_psi3 a b x
        rw [hN0, h0, mul_zero, mul_zero, add_zero] at hbez
        have h64 : (64 : L) ≠ 0 := by norm_num
        exact mul_ne_zero h64 (pow_ne_zero 2 hΔ) hbez.symm
      have hcub : x ^ 3 + a * x + b ≠ 0 := by
        intro h0
        have hdiv := N_sub_x_psi3_sq a b x
        rw [h0, zero_mul, sub_eq_zero] at hdiv
        have hxx0 : x * (evalPsi3 a b x) ^ 2 = x₀ * (evalPsi3 a b x) ^ 2 := hdiv.symm.trans hroot
        have hxeq : x = x₀ := mul_right_cancel₀ (pow_ne_zero 2 hpsi3) hxx0
        rw [hxeq] at h0
        exact hcub₀ h0
      obtain ⟨y, hy2⟩ := IsAlgClosed.exists_pow_nat_eq (x ^ 3 + a * x + b) Nat.zero_lt_two
      have hy : y ≠ 0 := by
        intro h0; rw [h0, zero_pow two_ne_zero] at hy2; exact hcub hy2.symm
      have hP_eq : W.Equation x y := by
        rw [equation_iff]
        simp only [h1, h2, h3, zero_mul, add_zero]
        exact hy2
      have hP : W.Nonsingular x y := W.equation_iff_nonsingular.mp hP_eq
      obtain ⟨y₃, h₃, h3P⟩ := short_three_nsmul_x W h1 h2 h3 hP hy hpsi3
      have hx₃_eq : evalN a b x / (evalPsi3 a b x) ^ 2 = x₀ := by
        rw [hroot, mul_div_cancel_right₀ _ (pow_ne_zero 2 hpsi3)]
      rcases (Point.X_eq_iff (h₁ := h₃) (h₂ := hQ)).mp hx₃_eq with hpos | hneg
      · exact ⟨Point.some x y hP, by change (3 : ℕ) • Point.some x y hP = _; rw [h3P, hpos]⟩
      · refine ⟨-Point.some x y hP, ?_⟩
        change (3 : ℕ) • (-Point.some x y hP) = Point.some x₀ y₀ hQ
        rw [smul_neg, h3P, hneg, neg_neg]

/-- Multiplication by `3` is surjective on `W.Point` for every elliptic curve `W` over an
algebraically closed field `L` of characteristic `0`. -/
private lemma nsmul_three_surjective_algClosed [IsAlgClosed L] [CharZero L]
    (W : WeierstrassCurve.Affine L) [W.IsElliptic] :
    Function.Surjective (nsmulAddMonoidHom (α := W.Point) 3) := by
  let s : L := -W.a₁ / 2
  let r : L := -(W.a₂ - s * W.a₁ - s ^ 2) / 3
  let t : L := -(W.a₃ + r * W.a₁) / 2
  let C : VariableChange L := ⟨1, r, s, t⟩
  let W' : WeierstrassCurve.Affine L := (C • W).toAffine
  have h1 : W'.a₁ = 0 := by
    change (C • W).a₁ = 0
    simp only [C, variableChange_a₁, inv_one, Units.val_one, one_mul, s]
    have h2 : (2 : L) ≠ 0 := by norm_num
    field_simp [h2]; ring
  have h2 : W'.a₂ = 0 := by
    change (C • W).a₂ = 0
    simp only [C, variableChange_a₂, inv_one, Units.val_one, one_pow, one_mul, r]
    have h3 : (3 : L) ≠ 0 := by norm_num
    field_simp [h3]; ring
  have h3 : W'.a₃ = 0 := by
    change (C • W).a₃ = 0
    simp only [C, variableChange_a₃, inv_one, Units.val_one, one_pow, one_mul, t]
    have h2 : (2 : L) ≠ 0 := by norm_num
    field_simp [h2]; ring
  let e : W'.Point ≃+ W.Point := variableChangeUnitOneEquiv W r s t
  have hsurj' := nsmul_three_surjective_short W' h1 h2 h3
  intro Q
  obtain ⟨P, hP⟩ := hsurj' (e.symm Q)
  refine ⟨e P, ?_⟩
  change (3 : ℕ) • e P = Q
  rw [← map_nsmul]
  change e (nsmulAddMonoidHom (α := W'.Point) 3 P) = Q
  rw [hP, AddEquiv.apply_symm_apply]

end SurjectiveThree

/- ## Section 2: Continuous Galois cohomology identifications -/

section GaloisCohomology

open WeierstrassCurve WeierstrassCurve.Affine
open scoped Classical Pointwise

private lemma iCycles_one_injective {R G : Type} [CommRing R] [TopologicalSpace R]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] (Y : TopRep R G) :
    Function.Injective (ConcreteCategory.hom ((homogeneousCochains Y).iCycles 1)) := by
  let C := homogeneousCochains Y
  have hnext : (ComplexShape.up ℕ).next 1 = 2 := by simp
  let e : C.cycles 1 ≅ TopModuleCat.ker (C.d 1 2) :=
    (C.cyclesIsKernel 1 2 hnext).conePointUniqueUpToIso (TopModuleCat.isLimitKer (C.d 1 2))
  have hcomp : CategoryStruct.comp e.hom (TopModuleCat.kerι (C.d 1 2)) = C.iCycles 1 :=
    (C.cyclesIsKernel 1 2 hnext).conePointUniqueUpToIso_hom_comp
      (TopModuleCat.isLimitKer (C.d 1 2)) WalkingParallelPair.zero
  have he_inj : Function.Injective e.hom.hom := by
    intro x y hxy
    calc
      x = e.inv.hom (e.hom.hom x) :=
        (congrArg (fun m : C.cycles 1 ⟶ C.cycles 1 ↦ m.hom x) e.hom_inv_id).symm
      _ = e.inv.hom (e.hom.hom y) := congrArg e.inv.hom hxy
      _ = y := congrArg (fun m : C.cycles 1 ⟶ C.cycles 1 ↦ m.hom y) e.hom_inv_id
  intro x y hxy
  apply he_inj
  apply Subtype.ext
  have hx : (TopModuleCat.kerι (C.d 1 2)).hom (e.hom.hom x) = (C.iCycles 1).hom x :=
    congrArg (fun m : C.cycles 1 ⟶ C.X 1 ↦ m.hom x) hcomp
  have hy : (TopModuleCat.kerι (C.d 1 2)).hom (e.hom.hom y) = (C.iCycles 1).hom y :=
    congrArg (fun m : C.cycles 1 ⟶ C.X 1 ↦ m.hom y) hcomp
  exact hx.trans (hxy.trans hy.symm)

private lemma pi_one_surjective_and_ker {R G : Type} [CommRing R] [TopologicalSpace R]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] (Y : TopRep R G) :
    let C := homogeneousCochains Y
    let d := (ConcreteCategory.hom (C.toCycles 0 1)).toLinearMap.toAddMonoidHom
    let f := (ConcreteCategory.hom (π Y 1)).toLinearMap.toAddMonoidHom
    Function.Surjective f ∧ f.ker = d.range := by
  let C := homogeneousCochains Y
  let d := (ConcreteCategory.hom (C.toCycles 0 1)).toLinearMap.toAddMonoidHom
  let f := (ConcreteCategory.hom (π Y 1)).toLinearMap.toAddMonoidHom
  have hprev : (ComplexShape.up ℕ).prev 1 = 0 := by simp
  let e : C.homology 1 ≅ TopModuleCat.coker (C.toCycles 0 1) :=
    (C.homologyIsCokernel 0 1 hprev).coconePointUniqueUpToIso
      (TopModuleCat.isColimitCoker (C.toCycles 0 1))
  have hcomp : CategoryStruct.comp (C.homologyπ 1) e.hom = TopModuleCat.cokerπ (C.toCycles 0 1) :=
    (C.homologyIsCokernel 0 1 hprev).comp_coconePointUniqueUpToIso_hom
      (TopModuleCat.isColimitCoker (C.toCycles 0 1)) WalkingParallelPair.one
  have he_inj : Function.Injective e.hom.hom := by
    intro x y hxy
    calc
      x = e.inv.hom (e.hom.hom x) :=
        (congrArg (fun m : C.homology 1 ⟶ C.homology 1 ↦ m.hom x) e.hom_inv_id).symm
      _ = e.inv.hom (e.hom.hom y) := congrArg e.inv.hom hxy
      _ = y := congrArg (fun m : C.homology 1 ⟶ C.homology 1 ↦ m.hom y) e.hom_inv_id
  have happly : ∀ z : C.cycles 1,
      e.hom.hom (f z) = (TopModuleCat.cokerπ (C.toCycles 0 1)).hom z :=
    fun z ↦ congrArg (fun m : C.cycles 1 ⟶ TopModuleCat.coker (C.toCycles 0 1) ↦ m.hom z) hcomp
  constructor
  · intro y
    obtain ⟨z, hz⟩ := TopModuleCat.cokerπ_surjective (C.toCycles 0 1) (e.hom.hom y)
    refine ⟨z, he_inj ?_⟩
    rw [happly z, hz]
  · ext z
    simp only [AddMonoidHom.mem_ker, AddMonoidHom.mem_range]
    have h0 : f z = 0 ↔ e.hom.hom (f z) = 0 := by
      constructor
      · intro h; rw [h, map_zero]
      · intro h; exact he_inj (by rw [h, map_zero])
    rw [h0, happly z, TopModuleCat.hom_cokerπ, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    rfl

variable {K : Type} [Field K] [NumberField K] [DecidableEq K]
  (E : WeierstrassCurve.Affine K) [E.IsElliptic]

omit [NumberField K] [DecidableEq K] [E.IsElliptic] in
private lemma open_fixing_subgroup (P : (E⁄(AlgebraicClosure K)).Point) :
    ∃ H : Subgroup (Field.absoluteGaloisGroup K),
      IsOpen (H : Set (Field.absoluteGaloisGroup K)) ∧
      ∀ h ∈ H, (E.galoisRepresentation.ρ h) P = P := by
  cases P with
  | zero =>
    refine ⟨⊤, isOpen_univ, fun h _ ↦ ?_⟩
    change WeierstrassCurve.Affine.Point.map h.toAlgHom (0 : (E⁄(AlgebraicClosure K)).Point) = 0
    rfl
  | some x y hP =>
    let L₁ : IntermediateField K (AlgebraicClosure K) := IntermediateField.adjoin K {x}
    let L₂ : IntermediateField K (AlgebraicClosure K) := IntermediateField.adjoin K {y}
    have : FiniteDimensional K L₁ :=
      IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral (R := K) x)
    have : FiniteDimensional K L₂ :=
      IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral (R := K) y)
    let H : Subgroup (Field.absoluteGaloisGroup K) := L₁.fixingSubgroup ⊓ L₂.fixingSubgroup
    have hH_open : IsOpen (H : Set (Field.absoluteGaloisGroup K)) :=
      (L₁.fixingSubgroup_isOpen).inter (L₂.fixingSubgroup_isOpen)
    refine ⟨H, hH_open, fun h hh ↦ ?_⟩
    let h' : AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K := h
    have hx : h' x = x :=
      (IntermediateField.mem_fixingSubgroup_iff L₁ h').mp hh.1 x
        (IntermediateField.mem_adjoin_simple_self K x)
    have hy : h' y = y :=
      (IntermediateField.mem_fixingSubgroup_iff L₂ h').mp hh.2 y
        (IntermediateField.mem_adjoin_simple_self K y)
    change WeierstrassCurve.Affine.Point.map (W' := E) h.toAlgHom (.some x y hP) = .some x y hP
    rw [WeierstrassCurve.Affine.Point.map_some]
    simp only [WeierstrassCurve.Affine.Point.some.injEq]
    exact ⟨hx, hy⟩

private noncomputable def cochain0Equiv :
    ((homogeneousCochains E.galoisRepresentation).X 0) ≃+ E.galoisRepresentation := by
  let X := E.galoisRepresentation
  haveI : DiscreteTopology X := ⟨rfl⟩
  have hcont : ∀ P : X, Continuous (fun g : Field.absoluteGaloisGroup K ↦ X.ρ g P) := by
    intro P
    obtain ⟨H, hH_open, hH_fix⟩ := open_fixing_subgroup E P
    rw [continuous_discrete_rng]
    intro Q
    rw [isOpen_iff_mem_nhds]
    intro g₀ hg₀
    refine mem_nhds_iff.mpr
      ⟨g₀ • (H : Set (Field.absoluteGaloisGroup K)), ?_,
        hH_open.leftCoset g₀, ⟨1, H.one_mem, mul_one g₀⟩⟩
    rintro _ ⟨h, hh, rfl⟩
    simp only [Set.mem_preimage, Set.mem_singleton_iff] at hg₀ ⊢
    change X.ρ (g₀ * h) P = Q
    have hmul : X.ρ (g₀ * h) P = X.ρ g₀ (X.ρ h P) := by rw [map_mul]; rfl
    rw [hmul, hH_fix h hh]
    exact hg₀
  refine
    { toFun := fun σ ↦ σ.1 1
      invFun := fun P ↦
        ⟨⟨fun g ↦ X.ρ g P, hcont P⟩, by
          intro g
          ext h
          change X.ρ g (X.ρ (g⁻¹ * h) P) = X.ρ h P
          have hmul : X.ρ g (X.ρ (g⁻¹ * h) P) = X.ρ (g * (g⁻¹ * h)) P :=
            (congrArg (fun f ↦ f P) (map_mul X.ρ g (g⁻¹ * h))).symm
          rw [hmul, mul_inv_cancel_left]⟩
      left_inv := fun σ ↦ by
        apply Subtype.ext
        ext g
        have hg := congrArg (fun f : C(Field.absoluteGaloisGroup K, X) ↦ f g) (σ.2 g)
        change X.ρ g (σ.1 (g⁻¹ * g)) = σ.1 g at hg
        rw [inv_mul_cancel] at hg
        exact hg
      right_inv := fun P ↦ by
        change X.ρ 1 P = P
        rw [map_one]
        rfl
      map_add' := fun _ _ ↦ rfl }

private noncomputable def kerDEquiv :
    ((ConcreteCategory.hom ((homogeneousCochains E.galoisRepresentation).toCycles 0 1)).toLinearMap.toAddMonoidHom).ker ≃+
      E.Point := by
  let X := E.galoisRepresentation
  let C := homogeneousCochains X
  let d := (ConcreteCategory.hom (C.toCycles 0 1)).toLinearMap.toAddMonoidHom
  let ιE : E.Point →+ X :=
    WeierstrassCurve.Affine.Point.baseChange (W' := E) K (AlgebraicClosure K)
  have hιE_inj : Function.Injective ιE :=
    WeierstrassCurve.Affine.Point.map_injective (Algebra.ofId K (AlgebraicClosure K))
  have hιE_zero : ιE 0 = 0 := rfl
  have hi_inj := iCycles_one_injective X
  have hker_iff (σ : C.X 0) : σ ∈ d.ker ↔ ∀ g : Field.absoluteGaloisGroup K,
      X.ρ g (cochain0Equiv E σ) = cochain0Equiv E σ := by
    have hdi : d σ = 0 ↔ (C.d 0 1).hom σ = 0 := by
      have hfac := congrArg (fun m : C.X 0 ⟶ C.X 1 ↦ m.hom σ) (C.toCycles_i 0 1)
      simp only [TopModuleCat.hom_comp, ContinuousLinearMap.comp_apply] at hfac
      constructor
      · intro h
        rw [← hfac]
        change (C.iCycles 1).hom (d σ) = 0
        rw [h, map_zero]
      · intro h
        apply hi_inj
        rw [map_zero]
        exact hfac.trans h
    rw [AddMonoidHom.mem_ker, hdi]
    have hd_eval : ∀ g₁ g₂ : Field.absoluteGaloisGroup K,
        (((C.d 0 1).hom σ).1 g₁) g₂ = σ.1 g₂ - σ.1 g₁ := by
      intro g₁ g₂
      exact congrArg
        (fun F : C(Field.absoluteGaloisGroup K, C(Field.absoluteGaloisGroup K, X)) ↦ (F g₁) g₂)
        (TopRep.homogeneousCochains.d_apply X 0 σ)
    constructor
    · intro h0 g
      have h12 : σ.1 g - σ.1 1 = 0 := by
        have h := hd_eval 1 g
        rw [h0] at h
        exact h.symm
      have heq : σ.1 g = σ.1 1 := sub_eq_zero.mp h12
      have hinv := congrArg (fun f : C(Field.absoluteGaloisGroup K, X) ↦ f g) (σ.2 g)
      change X.ρ g (σ.1 (g⁻¹ * g)) = σ.1 g at hinv
      rw [inv_mul_cancel] at hinv
      exact hinv.trans heq
    · intro hfix
      apply Subtype.ext
      ext g₁ g₂
      change (((C.d 0 1).hom σ).1 g₁) g₂ = 0
      rw [hd_eval g₁ g₂]
      have hval : ∀ g : Field.absoluteGaloisGroup K, σ.1 g = σ.1 1 := fun g ↦ by
        have hinv := congrArg (fun f : C(Field.absoluteGaloisGroup K, X) ↦ f g) (σ.2 g)
        change X.ρ g (σ.1 (g⁻¹ * g)) = σ.1 g at hinv
        rw [inv_mul_cancel] at hinv
        exact hinv.symm.trans (hfix g)
      rw [hval g₂, hval g₁, sub_self]
  have hfixed_iff (P : X) :
      (∀ g : Field.absoluteGaloisGroup K, X.ρ g P = P) ↔ P ∈ ιE.range := by
    constructor
    · intro hfix
      cases P with
      | zero => exact ⟨0, hιE_zero⟩
      | some x y hP =>
        have hxfix : ∀ g : AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K, g x = x := fun g ↦ by
          have hg := hfix g
          change WeierstrassCurve.Affine.Point.map g.toAlgHom (.some x y hP) = .some x y hP at hg
          rw [WeierstrassCurve.Affine.Point.map_some, WeierstrassCurve.Affine.Point.some.injEq] at hg
          exact hg.1
        have hyfix : ∀ g : AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K, g y = y := fun g ↦ by
          have hg := hfix g
          change WeierstrassCurve.Affine.Point.map g.toAlgHom (.some x y hP) = .some x y hP at hg
          rw [WeierstrassCurve.Affine.Point.map_some, WeierstrassCurve.Affine.Point.some.injEq] at hg
          exact hg.2
        obtain ⟨x₀, rfl⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed x).mpr hxfix
        obtain ⟨y₀, rfl⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed y).mpr hyfix
        have hP₀ : E.Nonsingular x₀ y₀ :=
          (E.baseChange_nonsingular (f := Algebra.ofId K (AlgebraicClosure K))
            (RingHom.injective _) x₀ y₀).mp hP
        exact ⟨.some x₀ y₀ hP₀, rfl⟩
    · rintro ⟨P₀, rfl⟩ g
      exact WeierstrassCurve.Affine.Point.map_baseChange (W' := E) g.toAlgHom P₀
  let φ : E.Point →+ d.ker :=
    { toFun := fun P ↦ ⟨(cochain0Equiv E).symm (ιE P), (hker_iff _).mpr <| by
        rw [AddEquiv.apply_symm_apply]
        exact (hfixed_iff _).mpr ⟨P, rfl⟩⟩
      map_zero' := by ext : 1; simp
      map_add' := fun P Q ↦ by ext : 1; simp }
  have hφ_bij : Function.Bijective φ := by
    constructor
    · intro P Q h
      have h1 : (cochain0Equiv E).symm (ιE P) = (cochain0Equiv E).symm (ιE Q) :=
        congrArg Subtype.val h
      exact hιE_inj ((cochain0Equiv E).symm.injective h1)
    · rintro ⟨σ, hσ⟩
      obtain ⟨P, hP⟩ := (hfixed_iff (cochain0Equiv E σ)).mp ((hker_iff σ).mp hσ)
      refine ⟨P, ?_⟩
      ext : 1
      change (cochain0Equiv E).symm (ιE P) = σ
      rw [hP, AddEquiv.symm_apply_apply]
  exact (AddEquiv.ofBijective φ hφ_bij).symm

omit [DecidableEq K] in
private lemma nsmul_three_surjective_cochain0 :
    Function.Surjective (nsmulAddMonoidHom (α := (homogeneousCochains E.galoisRepresentation).X 0) 3) := by
  let e := cochain0Equiv E
  have : (E⁄(AlgebraicClosure K)).IsElliptic := by
    rw [WeierstrassCurve.isElliptic_iff]
    change IsUnit (E.map (algebraMap K (AlgebraicClosure K))).Δ
    rw [WeierstrassCurve.map_Δ]
    exact E.isUnit_Δ.map (algebraMap K (AlgebraicClosure K))
  have h3_alg : Function.Surjective (nsmulAddMonoidHom (α := E.galoisRepresentation) 3) :=
    nsmul_three_surjective_algClosed (E⁄(AlgebraicClosure K))
  intro σ
  obtain ⟨P, hP⟩ := h3_alg (e σ)
  refine ⟨e.symm P, ?_⟩
  apply e.injective
  change e ((3 : ℕ) • e.symm P) = e σ
  rw [map_nsmul, AddEquiv.apply_symm_apply]
  exact hP

end GaloisCohomology

/- ## Section 3: Pure abelian-group Kummer count and torsion splitting -/

section AbelianGroupLemmas

/-- Unconditional Kummer count for the `m`-torsion subcomplex of an exact pair `B → Z → H`
(adapted from `Rat.weakBSD.R1.H2.R1.H2.R2.H2.R2.H2.R2`, credit `@andrewleber`). -/
private lemma kummer_selmer_card
    {B Z H : Type*} [AddCommGroup B] [AddCommGroup Z] [AddCommGroup H]
    (d : B →+ Z) (f : Z →+ H) (L : AddSubgroup H) (m : ℕ)
    (hz : ∀ b, f (d b) = 0) (hex : ∀ z, f z = 0 → ∃ b, d b = z)
    (hf : Function.Surjective f) (hm : ∀ x : B, ∃ y, m • y = x) :
    let Z₀ := (nsmulAddMonoidHom (α := Z) m).ker
    let B₀ := ((nsmulAddMonoidHom m).ker.map d).comap Z₀.subtype
    let q := QuotientAddGroup.mk' B₀
    let S := ((L.comap f).comap Z₀.subtype).map q
    Nat.card S = Nat.card (d.ker ⧸ (nsmulAddMonoidHom (α := d.ker) m).range) *
      Nat.card {x : L // m • x = 0} := by
  dsimp only
  let Z₀ := (nsmulAddMonoidHom (α := Z) m).ker
  let B₀ := ((nsmulAddMonoidHom m).ker.map d).comap Z₀.subtype
  let q := QuotientAddGroup.mk' B₀
  let U := (L.comap f).comap Z₀.subtype
  let S := U.map q
  -- First identify `S ≃+ C ⧸ N` where `C = L.comap f ⊓ Z₀` and `N = ((m • ·).ker.map d).comap C.subtype`.
  let C : AddSubgroup Z := L.comap f ⊓ Z₀
  let N : AddSubgroup C := ((nsmulAddMonoidHom m).ker.map d).comap C.subtype
  have hB₀_le_U : B₀ ≤ U := by
    rintro z ⟨b, _, hdb⟩
    change f z.val ∈ L
    have hfz : f z.val = 0 := by rw [← (show d b = z.val from hdb), hz b]
    rw [hfz]
    exact L.zero_mem
  let φ : C →+ S :=
    { toFun := fun c ↦ ⟨q ⟨c.val, c.2.2⟩, ⟨⟨c.val, c.2.2⟩, c.2.1, rfl⟩⟩
      map_zero' := by ext; rfl
      map_add' := fun _ _ ↦ by ext; rfl }
  have hφ_surj : Function.Surjective φ := by
    rintro ⟨s, ⟨z, hzU, rfl⟩⟩
    exact ⟨⟨z.val, hzU, z.2⟩, by ext; rfl⟩
  have hφ_ker : φ.ker = N := by
    ext c
    rw [AddMonoidHom.mem_ker]
    change (⟨q ⟨c.val, c.2.2⟩, _⟩ : S) = 0 ↔ c ∈ N
    rw [Subtype.ext_iff]
    change (QuotientAddGroup.mk' B₀) ⟨c.val, c.2.2⟩ = 0 ↔ c.val ∈ (nsmulAddMonoidHom m).ker.map d
    rw [QuotientAddGroup.mk'_apply, QuotientAddGroup.eq_zero_iff]
    rfl
  have hS_card : Nat.card S = Nat.card (C ⧸ N) := by
    rw [← hφ_ker]
    exact (Nat.card_congr (QuotientAddGroup.quotientKerEquivOfSurjective φ hφ_surj).toEquiv).symm
  rw [hS_card]
  -- Now prove `Nat.card (C ⧸ N) = Nat.card (d.ker ⧸ m d.ker) * Nat.card {x : L // m • x = 0}`.
  let qN : C →+ C ⧸ N := QuotientAddGroup.mk' N
  let p : C →+ (nsmulAddMonoidHom (α := L) m).ker :=
    { toFun := fun z ↦ ⟨⟨f z.val, z.2.1⟩, Subtype.ext (by
        change m • f z.val = 0
        rw [← map_nsmul, show m • z.val = 0 from z.2.2, map_zero])⟩
      map_zero' := Subtype.ext (Subtype.ext f.map_zero)
      map_add' := fun _ _ ↦ Subtype.ext (Subtype.ext (f.map_add _ _)) }
  let π : C ⧸ N →+ (nsmulAddMonoidHom (α := L) m).ker := QuotientAddGroup.lift N p (by
    rintro x ⟨t, _, hx⟩
    apply Subtype.ext
    apply Subtype.ext
    change f x.val = 0
    rw [← (show d t = x.val from hx), hz])
  have onto : Function.Surjective π := by
    intro x
    obtain ⟨z, hz'⟩ := hf x.1.1
    have h0 : f (m • z) = 0 := by rw [map_nsmul, hz']; exact congrArg Subtype.val x.2
    obtain ⟨b, hb⟩ := hex _ h0
    obtain ⟨t, ht⟩ := hm b
    have hlocal : f (z - d t) = x.1.1 := by rw [map_sub, hz, sub_zero, hz']
    have htors : m • (z - d t) = 0 := by rw [nsmul_sub, ← map_nsmul, ht, hb, sub_self]
    exact ⟨qN ⟨z - d t, (show f (z - d t) ∈ L from hlocal.symm ▸ x.1.2), htors⟩,
      Subtype.ext (Subtype.ext hlocal)⟩
  let D := ((nsmulAddMonoidHom (α := Z) m).ker).comap d
  let c : D →+ C := (d.comp D.subtype).codRestrict C (fun b ↦
    ⟨show f (d b.val) ∈ L from (hz b.val).symm ▸ L.zero_mem, b.2⟩)
  let s : D →+ π.ker := (qN.comp c).codRestrict π.ker (fun b ↦ by
    apply Subtype.ext
    apply Subtype.ext
    exact hz b.val)
  let mult : D →+ d.ker :=
    ((nsmulAddMonoidHom (α := B) m).comp D.subtype).codRestrict _ (fun b ↦ by
      change d (m • b.val) = 0
      rw [map_nsmul]
      exact b.2)
  let t : D →+ (d.ker ⧸ (nsmulAddMonoidHom (α := d.ker) m).range) :=
    (QuotientAddGroup.mk' (nsmulAddMonoidHom (α := d.ker) m).range).comp mult
  have hs : Function.Surjective s := by
    rintro ⟨u, hu⟩
    obtain ⟨z, rfl⟩ := QuotientAddGroup.mk'_surjective N u
    have h0 : f z.val = 0 := congrArg (fun a : (nsmulAddMonoidHom (α := L) m).ker ↦ a.1.1) hu
    obtain ⟨b, hb⟩ := hex _ h0
    exact ⟨⟨b, show d b ∈ (nsmulAddMonoidHom (α := Z) m).ker from hb.symm ▸ z.2.2⟩,
      Subtype.ext (congrArg qN (Subtype.ext hb))⟩
  have ht : Function.Surjective t := by
    intro u
    obtain ⟨v, rfl⟩ := QuotientAddGroup.mk'_surjective _ u
    obtain ⟨b, hb⟩ := hm v.val
    have h0 : m • d b = 0 := by rw [← map_nsmul, hb]; exact v.2
    refine ⟨⟨b, h0⟩, ?_⟩
    exact congrArg (QuotientAddGroup.mk' _) (Subtype.ext hb)
  have keq : s.ker = t.ker := by
    ext b
    change s b = 0 ↔ t b = 0
    constructor
    · intro h
      have hq : qN (c b) = 0 := congrArg Subtype.val h
      obtain ⟨v, hv, he⟩ := (QuotientAddGroup.eq_zero_iff ..).mp hq
      have hd : d (b.val - v) = 0 := by rw [map_sub, show d v = d b.val from he, sub_self]
      apply (QuotientAddGroup.eq_zero_iff ..).mpr
      exact ⟨⟨b.val - v, hd⟩, Subtype.ext (by
        change m • (b.val - v) = m • b.val
        rw [nsmul_sub, show m • v = 0 from hv, sub_zero])⟩
    · intro h
      obtain ⟨v, hv⟩ := (QuotientAddGroup.eq_zero_iff ..).mp h
      apply Subtype.ext
      apply (QuotientAddGroup.eq_zero_iff ..).mpr
      refine ⟨b.val - v.val, ?_, ?_⟩
      · change m • (b.val - v.val) = 0
        rw [nsmul_sub, show m • v.val = m • b.val from congrArg Subtype.val hv, sub_self]
      · change d (b.val - v.val) = d b.val
        rw [map_sub, show d v.val = 0 from v.2, sub_zero]
  have hcard : Nat.card π.ker = Nat.card (d.ker ⧸ (nsmulAddMonoidHom (α := d.ker) m).range) := by
    rw [← Nat.card_congr (QuotientAddGroup.quotientKerEquivOfSurjective s hs).toEquiv,
        ← Nat.card_congr (QuotientAddGroup.quotientKerEquivOfSurjective t ht).toEquiv, keq]
  have h := π.ker.card_mul_index
  rw [AddSubgroup.index_ker, AddMonoidHom.range_eq_top.mpr onto,
    Nat.card_congr AddSubgroup.topEquiv.toEquiv, hcard] at h
  have hker_eq : Nat.card (nsmulAddMonoidHom (α := L) m).ker = Nat.card {x : L // m • x = 0} := by
    apply Nat.card_congr
    exact
      { toFun := fun x ↦ ⟨x.val, x.2⟩
        invFun := fun x ↦ ⟨x.val, x.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
  rw [← h, hker_eq]

private lemma quotient_three_card_of_equiv {U V : Type*} [AddCommGroup U] [AddCommGroup V]
    (e : U ≃+ V) :
    Nat.card (U ⧸ (nsmulAddMonoidHom (α := U) 3).range) =
      Nat.card (V ⧸ (nsmulAddMonoidHom (α := V) 3).range) := by
  apply Nat.card_congr
  refine (QuotientAddGroup.congr _ _ e ?_).toEquiv
  ext v
  constructor
  · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
    exact ⟨e x, (map_nsmul e 3 x).symm⟩
  · rintro ⟨x, rfl⟩
    refine ⟨(3 : ℕ) • e.symm x, ⟨e.symm x, rfl⟩, ?_⟩
    exact (map_nsmul e 3 _).trans (congrArg ((3 : ℕ) • ·) (e.apply_symm_apply x))

/-- For any abelian group `A` with finite 3-primary torsion subgroup `A[3^∞]`,
`Nat.card (A / 3 A) = Nat.card A[3] * Nat.card ((A / torsion) / 3 (A / torsion))`. -/
private lemma card_quotient_three_eq_torsion_mul_free
    {A : Type*} [AddCommGroup A]
    (hT3_fin : Finite {a : A // ∃ k : ℕ, (3 ^ k : ℕ) • a = 0}) :
    let F := A ⧸ Submodule.torsion ℤ A
    Nat.card (A ⧸ (nsmulAddMonoidHom (α := A) 3).range) =
      Nat.card (nsmulAddMonoidHom (α := A) 3).ker *
        Nat.card (F ⧸ (nsmulAddMonoidHom (α := F) 3).range) := by
  dsimp only
  let T : Submodule ℤ A := Submodule.torsion ℤ A
  let F := A ⧸ T
  let qA : A →+ A ⧸ (nsmulAddMonoidHom (α := A) 3).range := QuotientAddGroup.mk' _
  let qF : F →+ F ⧸ (nsmulAddMonoidHom (α := F) 3).range := QuotientAddGroup.mk' _
  let πT : A →+ F := T.mkQ.toAddMonoidHom
  -- Surjection `ψ : A / 3 A →+ F / 3 F`
  let ψ : (A ⧸ (nsmulAddMonoidHom (α := A) 3).range) →+
      (F ⧸ (nsmulAddMonoidHom (α := F) 3).range) :=
    QuotientAddGroup.lift (nsmulAddMonoidHom (α := A) 3).range (qF.comp πT) (by
      rintro _ ⟨a, rfl⟩
      change (QuotientAddGroup.mk' (nsmulAddMonoidHom (α := F) 3).range) (πT ((3 : ℕ) • a)) = 0
      rw [QuotientAddGroup.mk'_apply, QuotientAddGroup.eq_zero_iff, map_nsmul]
      exact ⟨πT a, rfl⟩)
  have hψ_surj : Function.Surjective ψ := by
    intro y
    obtain ⟨z, rfl⟩ := QuotientAddGroup.mk'_surjective _ y
    obtain ⟨a, rfl⟩ := T.mkQ_surjective z
    exact ⟨qA a, rfl⟩
  -- `φ : T →+ A / 3 A` has `φ.range = ψ.ker` and `φ.ker = 3 T`
  let φ : T →+ (A ⧸ (nsmulAddMonoidHom (α := A) 3).range) :=
    qA.comp T.toAddSubgroup.subtype
  have hφ_range : φ.range = ψ.ker := by
    ext u
    obtain ⟨a, rfl⟩ := QuotientAddGroup.mk'_surjective _ u
    rw [AddMonoidHom.mem_ker, AddMonoidHom.mem_range]
    change (∃ t : T, qA t.1 = qA a) ↔
      (πT a : F ⧸ (nsmulAddMonoidHom (α := F) 3).range) = 0
    rw [QuotientAddGroup.eq_zero_iff]
    constructor
    · rintro ⟨t, ht⟩
      have hsub : (QuotientAddGroup.mk' (nsmulAddMonoidHom (α := A) 3).range) (a - t.1) = 0 := by
        change qA (a - t.1) = 0
        rw [map_sub, ht, sub_self]
      rw [QuotientAddGroup.mk'_apply, QuotientAddGroup.eq_zero_iff] at hsub
      obtain ⟨b, hb⟩ := hsub
      refine ⟨πT b, ?_⟩
      change (3 : ℕ) • πT b = πT a
      rw [← map_nsmul, show (3 : ℕ) • b = a - t.1 from hb, map_sub]
      have ht0 : πT t.1 = 0 := (Submodule.Quotient.mk_eq_zero T).mpr t.2
      rw [ht0, sub_zero]
    · rintro ⟨w, hw⟩
      obtain ⟨b, rfl⟩ := T.mkQ_surjective w
      have hsub : πT (a - (3 : ℕ) • b) = 0 := by
        rw [map_sub, map_nsmul]
        exact sub_eq_zero.mpr hw.symm
      have htmem : a - (3 : ℕ) • b ∈ T := (Submodule.Quotient.mk_eq_zero T).mp hsub
      refine ⟨⟨a - (3 : ℕ) • b, htmem⟩, ?_⟩
      change qA (a - (3 : ℕ) • b) = qA a
      have h3b0 : qA ((3 : ℕ) • b) = 0 := by
        change (QuotientAddGroup.mk' (nsmulAddMonoidHom (α := A) 3).range) ((3 : ℕ) • b) = 0
        rw [QuotientAddGroup.mk'_apply, QuotientAddGroup.eq_zero_iff]
        exact ⟨b, rfl⟩
      rw [map_sub, h3b0, sub_zero]
  have hφ_ker : φ.ker = (nsmulAddMonoidHom (α := T) 3).range := by
    ext t
    rw [AddMonoidHom.mem_ker, AddMonoidHom.mem_range]
    change (QuotientAddGroup.mk' (nsmulAddMonoidHom (α := A) 3).range) t.1 = 0 ↔
      ∃ s : T, (3 : ℕ) • s = t
    rw [QuotientAddGroup.mk'_apply, QuotientAddGroup.eq_zero_iff]
    constructor
    · rintro ⟨a, ha⟩
      obtain ⟨⟨n, hn⟩, hnt⟩ := (Submodule.mem_torsion_iff t.1).mp t.2
      have haT : a ∈ T := by
        rw [Submodule.mem_torsion_iff]
        have h3n : (3 * n : ℤ) ∈ nonZeroDivisors ℤ :=
          mem_nonZeroDivisors_iff_ne_zero.mpr
            (mul_ne_zero (by norm_num) (mem_nonZeroDivisors_iff_ne_zero.mp hn))
        refine ⟨⟨3 * n, h3n⟩, ?_⟩
        change (3 * n : ℤ) • a = 0
        rw [mul_comm, mul_smul]
        have h3a : (3 : ℤ) • a = t.1 := by
          change ((3 : ℕ) : ℤ) • a = t.1
          rw [natCast_zsmul]
          exact ha
        rw [h3a]
        exact hnt
      exact ⟨⟨a, haT⟩, Subtype.ext ha⟩
    · rintro ⟨s, rfl⟩
      exact ⟨s.1, rfl⟩
  have hker_card : Nat.card ψ.ker = Nat.card (T ⧸ (nsmulAddMonoidHom (α := T) 3).range) := by
    rw [← hφ_range, ← hφ_ker]
    exact (Nat.card_congr (QuotientAddGroup.quotientKerEquivOfSurjective
      (φ.rangeRestrict) φ.rangeRestrict_surjective).toEquiv).symm.trans (by
      apply Nat.card_congr
      refine (QuotientAddGroup.congr _ _ (AddEquiv.refl T) ?_).toEquiv
      ext t
      simp [AddMonoidHom.mem_ker])
  have hsplit : Nat.card (A ⧸ (nsmulAddMonoidHom (α := A) 3).range) =
      Nat.card (T ⧸ (nsmulAddMonoidHom (α := T) 3).range) *
        Nat.card (F ⧸ (nsmulAddMonoidHom (α := F) 3).range) := by
    have h := ψ.ker.card_mul_index
    rw [AddSubgroup.index_ker, AddMonoidHom.range_eq_top.mpr hψ_surj,
      Nat.card_congr AddSubgroup.topEquiv.toEquiv, hker_card] at h
    exact h.symm
  rw [hsplit]
  congr 1
  -- Now prove `Nat.card (T ⧸ 3 T) = Nat.card A[3]` using `Finite T3`.
  let T3 : AddSubgroup A :=
    { carrier := {a : A | ∃ k : ℕ, (3 ^ k : ℕ) • a = 0}
      zero_mem' := ⟨0, by simp⟩
      add_mem' := fun {a b} ⟨k₁, h₁⟩ ⟨k₂, h₂⟩ ↦ by
        refine ⟨k₁ + k₂, ?_⟩
        rw [smul_add, pow_add]
        have h1' : (3 ^ k₁ * 3 ^ k₂) • a = 0 := by rw [mul_comm, mul_smul, h₁, smul_zero]
        have h2' : (3 ^ k₁ * 3 ^ k₂) • b = 0 := by rw [mul_smul, h₂, smul_zero]
        rw [h1', h2', add_zero]
      neg_mem' := fun {a} ⟨k, hk⟩ ↦ ⟨k, by rw [smul_neg, hk, neg_zero]⟩ }
  have : Finite T3 := hT3_fin
  have hT3_le_T : ∀ a : A, a ∈ T3 → a ∈ T := by
    rintro a ⟨k, hk⟩
    rw [Submodule.mem_torsion_iff]
    refine ⟨⟨(3 ^ k : ℕ), mem_nonZeroDivisors_iff_ne_zero.mpr (by positivity)⟩, ?_⟩
    change ((3 ^ k : ℕ) : ℤ) • a = 0
    rwa [natCast_zsmul]
  let ι3 : T3 →+ T :=
    { toFun := fun x ↦ ⟨x.1, hT3_le_T x.1 x.2⟩
      map_zero' := rfl
      map_add' := fun _ _ ↦ rfl }
  let qT : T →+ T ⧸ (nsmulAddMonoidHom (α := T) 3).range := QuotientAddGroup.mk' _
  let j : (T3 ⧸ (nsmulAddMonoidHom (α := T3) 3).range) →+
      (T ⧸ (nsmulAddMonoidHom (α := T) 3).range) :=
    QuotientAddGroup.lift (nsmulAddMonoidHom (α := T3) 3).range (qT.comp ι3) (by
      rintro _ ⟨x, rfl⟩
      change (QuotientAddGroup.mk' (nsmulAddMonoidHom (α := T) 3).range) (ι3 ((3 : ℕ) • x)) = 0
      rw [QuotientAddGroup.mk'_apply, QuotientAddGroup.eq_zero_iff, map_nsmul]
      exact ⟨ι3 x, rfl⟩)
  have hj_bij : Function.Bijective j := by
    constructor
    · rw [← AddMonoidHom.ker_eq_bot_iff, eq_bot_iff]
      intro u hu
      obtain ⟨x, rfl⟩ := QuotientAddGroup.mk'_surjective _ u
      change (QuotientAddGroup.mk' (nsmulAddMonoidHom (α := T) 3).range) (ι3 x) = 0 at hu
      rw [QuotientAddGroup.mk'_apply, QuotientAddGroup.eq_zero_iff] at hu
      obtain ⟨t, ht⟩ := hu
      obtain ⟨k, hk⟩ := x.2
      have ht3 : t.1 ∈ T3 := by
        refine ⟨k + 1, ?_⟩
        rw [pow_succ, mul_smul]
        have h3t : (3 : ℕ) • t.1 = x.1 := congrArg Subtype.val ht
        rw [h3t, hk]
      change (QuotientAddGroup.mk' (nsmulAddMonoidHom (α := T3) 3).range) x = 0
      rw [QuotientAddGroup.mk'_apply, QuotientAddGroup.eq_zero_iff]
      exact ⟨⟨t.1, ht3⟩, Subtype.ext (show (3 : ℕ) • t.1 = x.1 from congrArg Subtype.val ht)⟩
    · intro u
      obtain ⟨t, rfl⟩ := QuotientAddGroup.mk'_surjective _ u
      obtain ⟨⟨n, hn⟩, hnt⟩ := (Submodule.mem_torsion_iff t.1).mp t.2
      have hnt' : n • t.1 = 0 := hnt
      have hn0 : n ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hn
      let m : ℕ := n.natAbs
      have hm_pos : 0 < m := Int.natAbs_pos.mpr hn0
      have hmt : m • t.1 = 0 := by
        have h1 : (m : ℤ) • t.1 = 0 := by
          rcases Int.natAbs_eq n with h | h
          · rw [← h]; exact hnt'
          · have h2 : (m : ℤ) = -n := by omega
            rw [h2, neg_smul, hnt', neg_zero]
        rwa [natCast_zsmul] at h1
      let k : ℕ := m.factorization 3
      have hpow_dvd : 3 ^ k ∣ m := Nat.ordProj_dvd m 3
      obtain ⟨r, hr⟩ := hpow_dvd
      have hr0 : r ≠ 0 := by
        intro h0; rw [h0, mul_zero] at hr; omega
      have h3_ndvd_r : ¬ 3 ∣ r := by
        intro h3r
        obtain ⟨r', rfl⟩ := h3r
        have hdvd : 3 ^ (k + 1) ∣ m := ⟨r', by rw [hr, pow_succ]; ring⟩
        have hle : k + 1 ≤ m.factorization 3 :=
          ((Nat.Prime.pow_dvd_iff_le_factorization (by decide : Nat.Prime 3) hm_pos.ne').mp hdvd)
        omega
      have hcop : Nat.Coprime 3 r := (Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 3)).mpr h3_ndvd_r
      have hgcd : Int.gcd (3 : ℤ) (r : ℤ) = 1 := by
        change Nat.gcd (3 : ℤ).natAbs (r : ℤ).natAbs = 1
        simpa [Nat.Coprime] using hcop
      let uZ : ℤ := Int.gcdA (3 : ℤ) (r : ℤ)
      let vZ : ℤ := Int.gcdB (3 : ℤ) (r : ℤ)
      have hbez : (3 : ℤ) * uZ + (r : ℤ) * vZ = 1 := by
        have h := Int.gcd_eq_gcd_ab (3 : ℤ) (r : ℤ)
        rw [hgcd] at h
        simpa [uZ, vZ] using h.symm
      let xA : A := ((r : ℤ) * vZ) • t.1
      have hxA_mem : xA ∈ T3 := by
        refine ⟨k, ?_⟩
        change (3 ^ k : ℕ) • (((r : ℤ) * vZ) • t.1) = 0
        have h1 : ((3 ^ k : ℕ) : ℤ) • (((r : ℤ) * vZ) • t.1) = 0 := by
          rw [← mul_smul, show ((3 ^ k : ℕ) : ℤ) * ((r : ℤ) * vZ) = vZ * ((3 ^ k * r : ℕ) : ℤ) by
            push_cast; ring, ← hr, mul_smul]
          have hmtZ : (m : ℤ) • t.1 = 0 := by simpa using hmt
          rw [hmtZ, smul_zero]
        rwa [natCast_zsmul] at h1
      refine ⟨QuotientAddGroup.mk' _ ⟨xA, hxA_mem⟩, ?_⟩
      change qT (ι3 ⟨xA, hxA_mem⟩) = qT t
      rw [← sub_eq_zero, ← map_sub]
      change QuotientAddGroup.mk' (nsmulAddMonoidHom (α := T) 3).range _ = 0
      rw [QuotientAddGroup.mk'_apply, QuotientAddGroup.eq_zero_iff]
      refine ⟨(-uZ) • t, ?_⟩
      apply Subtype.ext
      change (3 : ℕ) • ((-uZ) • t.1) = xA - t.1
      have h3Z : (3 : ℕ) • ((-uZ) • t.1) = ((3 : ℤ) * (-uZ)) • t.1 := by
        rw [← natCast_zsmul, ← mul_smul]
        norm_cast
      rw [h3Z]
      have hxA_sub : xA - t.1 = ((r : ℤ) * vZ - 1) • t.1 := by
        rw [sub_smul, one_zsmul]
      rw [hxA_sub]
      congr 1
      linarith
  have hT_eq_T3 : Nat.card (T ⧸ (nsmulAddMonoidHom (α := T) 3).range) =
      Nat.card (T3 ⧸ (nsmulAddMonoidHom (α := T3) 3).range) :=
    (Nat.card_congr (AddEquiv.ofBijective j hj_bij).toEquiv).symm
  rw [hT_eq_T3]
  -- Finite group `T3`: `|T3 / 3 T3| = |T3[3]| = |A[3]|`
  let mul3 : T3 →+ T3 := nsmulAddMonoidHom (α := T3) 3
  have h1 : Nat.card mul3.ker * Nat.card mul3.range = Nat.card T3 := by
    have h := mul3.ker.card_mul_index
    rwa [AddSubgroup.index_ker] at h
  have h2 : Nat.card mul3.range * Nat.card (T3 ⧸ mul3.range) = Nat.card T3 := by
    have h := mul3.range.card_mul_index
    rwa [AddSubgroup.index_eq_card] at h
  have hpos : 0 < Nat.card mul3.range := Nat.card_pos
  have hquot_eq_ker : Nat.card (T3 ⧸ mul3.range) = Nat.card mul3.ker := by
    apply Nat.eq_of_mul_eq_mul_left hpos
    rw [h2, mul_comm, h1]
  rw [hquot_eq_ker]
  apply Nat.card_congr
  exact
    { toFun := fun x ↦ ⟨x.1.1, congrArg Subtype.val x.2⟩
      invFun := fun y ↦ ⟨⟨y.1, ⟨1, by
        rw [pow_one]
        exact y.2⟩⟩, Subtype.ext y.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

end AbelianGroupLemmas

/- ## Section 4: Finiteness of `E(K)[3^∞]` over every number field `K` -/

section FiniteThreePrimaryTorsion

open WeierstrassCurve WeierstrassCurve.Affine NumberField IsDedekindDomain
open scoped Classical

/-- Scaling `(x, y) ↦ (u² x, u³ y)` gives an isomorphism between short Weierstrass models
`y² = x³ + a x + b` and `y² = x³ + u⁴ a x + u⁶ b`. -/
private def shortScaleEquiv {K : Type*} [Field K] [DecidableEq K] (a b u : K) (hu : u ≠ 0) :
    (WeierstrassCurve.mk 0 0 0 a b).toAffine.Point ≃+
      (WeierstrassCurve.mk 0 0 0 (u ^ 4 * a) (u ^ 6 * b)).toAffine.Point := by
  let W : WeierstrassCurve.Affine K := (WeierstrassCurve.mk 0 0 0 a b).toAffine
  let W' : WeierstrassCurve.Affine K := (WeierstrassCurve.mk 0 0 0 (u ^ 4 * a) (u ^ 6 * b)).toAffine
  have hu2 : u ^ 2 ≠ 0 := pow_ne_zero 2 hu
  have hu3 : u ^ 3 ≠ 0 := pow_ne_zero 3 hu
  have hu4 : u ^ 4 ≠ 0 := pow_ne_zero 4 hu
  have hu6 : u ^ 6 ≠ 0 := pow_ne_zero 6 hu
  have heq_iff (x y : K) : W'.Equation (u ^ 2 * x) (u ^ 3 * y) ↔ W.Equation x y := by
    rw [equation_iff', equation_iff']
    simp only [W, W', zero_mul, add_zero]
    constructor
    · intro h
      apply mul_left_cancel₀ hu6
      linear_combination h
    · intro h
      linear_combination u ^ 6 * h
  have hns_iff (x y : K) : W'.Nonsingular (u ^ 2 * x) (u ^ 3 * y) ↔ W.Nonsingular x y := by
    rw [nonsingular_iff', nonsingular_iff', heq_iff]
    refine and_congr_right fun _ ↦ ?_
    simp only [W, W', zero_mul, mul_zero, add_zero, zero_sub]
    have hX : -(3 * (u ^ 2 * x) ^ 2 + u ^ 4 * a) = u ^ 4 * (-(3 * x ^ 2 + a)) := by ring
    have hY : 2 * (u ^ 3 * y) = u ^ 3 * (2 * y) := by ring
    rw [hX, hY, mul_ne_zero_iff, mul_ne_zero_iff]
    simp [hu4, hu3]
  have hnegY (x y : K) : W'.negY (u ^ 2 * x) (u ^ 3 * y) = u ^ 3 * W.negY x y := by
    simp only [negY, W, W', zero_mul, sub_zero]; ring
  have hslope (x₁ x₂ y₁ y₂ : K) (h₁ : W.Equation x₁ y₁) (h₂ : W.Equation x₂ y₂)
      (hxy : ¬(x₁ = x₂ ∧ y₁ = W.negY x₂ y₂)) :
      W'.slope (u ^ 2 * x₁) (u ^ 2 * x₂) (u ^ 3 * y₁) (u ^ 3 * y₂) =
        u * W.slope x₁ x₂ y₁ y₂ := by
    by_cases hx : x₁ = x₂
    · have hy : y₁ ≠ W.negY x₂ y₂ := fun h ↦ hxy ⟨hx, h⟩
      rcases hx, Y_eq_of_Y_ne h₁ h₂ hx hy with ⟨rfl, rfl⟩
      have hy' : u ^ 3 * y₁ ≠ W'.negY (u ^ 2 * x₁) (u ^ 3 * y₁) := by
        rw [hnegY]; exact fun h ↦ hy (mul_left_cancel₀ hu3 h)
      rw [slope_of_Y_ne rfl hy', slope_of_Y_ne rfl hy]
      have hden0 : y₁ - W.negY x₁ y₁ ≠ 0 := sub_ne_zero.mpr hy
      have hden' : u ^ 3 * y₁ - W'.negY (u ^ 2 * x₁) (u ^ 3 * y₁) = u ^ 3 * (y₁ - W.negY x₁ y₁) := by
        rw [hnegY]; ring
      rw [hden']
      simp only [W, W', zero_mul, sub_zero]
      field_simp [hu3, hden0]
      ring
    · have hx' : u ^ 2 * x₁ ≠ u ^ 2 * x₂ := fun h ↦ hx (mul_left_cancel₀ hu2 h)
      rw [slope_of_X_ne hx', slope_of_X_ne hx]
      have hdx : x₁ - x₂ ≠ 0 := sub_ne_zero.mpr hx
      have hdx' : u ^ 2 * x₁ - u ^ 2 * x₂ = u ^ 2 * (x₁ - x₂) := by ring
      rw [hdx']
      field_simp [hu2, hdx]
  refine
    { toFun := fun P ↦ match P with
        | .zero => .zero
        | .some x y h => .some (u ^ 2 * x) (u ^ 3 * y) ((hns_iff x y).mpr h)
      invFun := fun Q ↦ match Q with
        | .zero => .zero
        | .some x y h => .some (u⁻¹ ^ 2 * x) (u⁻¹ ^ 3 * y)
            ((hns_iff (u⁻¹ ^ 2 * x) (u⁻¹ ^ 3 * y)).mp (by
              have hx : u ^ 2 * (u⁻¹ ^ 2 * x) = x := by field_simp [hu]
              have hy : u ^ 3 * (u⁻¹ ^ 3 * y) = y := by field_simp [hu]
              rwa [hx, hy]))
      left_inv := fun P ↦ by
        cases P with
        | zero => rfl
        | some x y h =>
          simp only [Point.some.injEq]
          exact ⟨by field_simp [hu], by field_simp [hu]⟩
      right_inv := fun Q ↦ by
        cases Q with
        | zero => rfl
        | some x y h =>
          simp only [Point.some.injEq]
          exact ⟨by field_simp [hu], by field_simp [hu]⟩
      map_add' := fun P Q ↦ by
        cases P with
        | zero => cases Q <;> rfl
        | some x₁ y₁ h₁ =>
          cases Q with
          | zero => rfl
          | some x₂ y₂ h₂ =>
            by_cases hxy : x₁ = x₂ ∧ y₁ = W.negY x₂ y₂
            · have hx' : u ^ 2 * x₁ = u ^ 2 * x₂ := congrArg (u ^ 2 * ·) hxy.1
              have hy' : u ^ 3 * y₁ = W'.negY (u ^ 2 * x₂) (u ^ 3 * y₂) := by
                rw [hnegY, hxy.2]
              rw [Point.add_of_Y_eq hxy.1 hxy.2, Point.add_of_Y_eq hx' hy']
              rfl
            · have hxy' : ¬(u ^ 2 * x₁ = u ^ 2 * x₂ ∧
                  u ^ 3 * y₁ = W'.negY (u ^ 2 * x₂) (u ^ 3 * y₂)) := by
                rintro ⟨hx', hy'⟩
                apply hxy
                have hx : x₁ = x₂ := mul_left_cancel₀ hu2 hx'
                rw [hnegY] at hy'
                exact ⟨hx, mul_left_cancel₀ hu3 hy'⟩
              rw [Point.add_some hxy, Point.add_some hxy']
              simp only [Point.some.injEq]
              rw [hslope x₁ x₂ y₁ y₂ h₁.1 h₂.1 hxy]
              simp only [addX, addY, negAddY, negY, W, W', zero_mul, add_zero, sub_zero]
              exact ⟨by ring, by ring⟩ }

/-- Every elliptic curve over a number field `K` is isomorphic (on `K`-points) to an integral
short Weierstrass curve `y² = x³ + A x + B` with `A, B ∈ 𝓞 K` and `4 A³ + 27 B² ≠ 0`. -/
private lemma exists_integral_short_model {K : Type} [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic] :
    ∃ (A B : 𝓞 K), 4 * A ^ 3 + 27 * B ^ 2 ≠ 0 ∧
      Nonempty (E.Point ≃+
        (WeierstrassCurve.mk 0 0 0 (algebraMap (𝓞 K) K A) (algebraMap (𝓞 K) K B)).toAffine.Point) := by
  let s : K := -E.a₁ / 2
  let r : K := -(E.a₂ - s * E.a₁ - s ^ 2) / 3
  let t : K := -(E.a₃ + r * E.a₁) / 2
  let C : VariableChange K := ⟨1, r, s, t⟩
  let W₁ : WeierstrassCurve.Affine K := (C • E).toAffine
  have h1 : W₁.a₁ = 0 := by
    change (C • E).a₁ = 0
    simp only [C, variableChange_a₁, inv_one, Units.val_one, one_mul, s]
    have h2 : (2 : K) ≠ 0 := by norm_num
    field_simp [h2]; ring
  have h2 : W₁.a₂ = 0 := by
    change (C • E).a₂ = 0
    simp only [C, variableChange_a₂, inv_one, Units.val_one, one_pow, one_mul, r]
    have h3 : (3 : K) ≠ 0 := by norm_num
    field_simp [h3]; ring
  have h3 : W₁.a₃ = 0 := by
    change (C • E).a₃ = 0
    simp only [C, variableChange_a₃, inv_one, Units.val_one, one_pow, one_mul, t]
    have h2 : (2 : K) ≠ 0 := by norm_num
    field_simp [h2]; ring
  have hW₁_eq : W₁ = (WeierstrassCurve.mk 0 0 0 W₁.a₄ W₁.a₆).toAffine := by
    ext <;> first | exact h1 | exact h2 | exact h3 | rfl
  have hΔ₁ : 4 * W₁.a₄ ^ 3 + 27 * W₁.a₆ ^ 2 ≠ 0 := by
    have hΔW : W₁.Δ ≠ 0 := by
      change (C • E).Δ ≠ 0
      rw [variableChange_Δ]
      simp only [C, inv_one, Units.val_one, one_pow, one_mul]
      exact E.isUnit_Δ.ne_zero
    intro h0
    apply hΔW
    have hΔeq : W₁.Δ = -16 * (4 * W₁.a₄ ^ 3 + 27 * W₁.a₆ ^ 2) := by
      simp only [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
        WeierstrassCurve.b₆, WeierstrassCurve.b₈, h1, h2, h3]
      ring
    rw [hΔeq, h0, mul_zero]
  obtain ⟨na, da, hda, ha⟩ := IsFractionRing.div_surjective (A := 𝓞 K) W₁.a₄
  obtain ⟨nb, db, hdb, hb⟩ := IsFractionRing.div_surjective (A := 𝓞 K) W₁.a₆
  have hda0 : da ≠ 0 := nonZeroDivisors.ne_zero hda
  have hdb0 : db ≠ 0 := nonZeroDivisors.ne_zero hdb
  let d : 𝓞 K := da * db
  have hd0 : d ≠ 0 := mul_ne_zero hda0 hdb0
  have hdK : algebraMap (𝓞 K) K d ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective (𝓞 K) K)).mpr hd0
  have hdaK : algebraMap (𝓞 K) K da ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective (𝓞 K) K)).mpr hda0
  have hdbK : algebraMap (𝓞 K) K db ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective (𝓞 K) K)).mpr hdb0
  let A : 𝓞 K := na * db * d ^ 3
  let B : 𝓞 K := nb * da * d ^ 5
  have hAK : algebraMap (𝓞 K) K A = (algebraMap (𝓞 K) K d) ^ 4 * W₁.a₄ := by
    rw [← ha]
    simp only [A, d, map_mul, map_pow]
    field_simp [hdaK]
  have hBK : algebraMap (𝓞 K) K B = (algebraMap (𝓞 K) K d) ^ 6 * W₁.a₆ := by
    rw [← hb]
    simp only [B, d, map_mul, map_pow]
    field_simp [hdbK]
  have hD0 : 4 * A ^ 3 + 27 * B ^ 2 ≠ 0 := by
    intro h0
    have hK : algebraMap (𝓞 K) K (4 * A ^ 3 + 27 * B ^ 2) = 0 := by rw [h0, map_zero]
    simp only [map_add, map_mul, map_pow, map_ofNat, hAK, hBK] at hK
    have hfac : (algebraMap (𝓞 K) K d) ^ 12 * (4 * W₁.a₄ ^ 3 + 27 * W₁.a₆ ^ 2) = 0 := by
      linear_combination hK
    exact mul_ne_zero (pow_ne_zero 12 hdK) hΔ₁ hfac
  have hcast : ∀ {W W' : WeierstrassCurve.Affine K}, W = W' → W.Point ≃+ W'.Point := by
    rintro W _ rfl; exact AddEquiv.refl _
  let e1 : E.Point ≃+ W₁.Point := (variableChangeUnitOneEquiv E r s t).symm
  let e2 : W₁.Point ≃+ (WeierstrassCurve.mk 0 0 0 W₁.a₄ W₁.a₆).toAffine.Point :=
    hcast hW₁_eq
  let e3 := shortScaleEquiv W₁.a₄ W₁.a₆ (algebraMap (𝓞 K) K d) hdK
  let e4 : (WeierstrassCurve.mk 0 0 0 ((algebraMap (𝓞 K) K d) ^ 4 * W₁.a₄)
      ((algebraMap (𝓞 K) K d) ^ 6 * W₁.a₆)).toAffine.Point ≃+
      (WeierstrassCurve.mk 0 0 0 (algebraMap (𝓞 K) K A) (algebraMap (𝓞 K) K B)).toAffine.Point :=
    hcast (by rw [hAK, hBK])
  exact ⟨A, B, hD0, ⟨((e1.trans e2).trans e3).trans e4⟩⟩

/-- For any nonzero element `x` of `𝓞 K`, there exists a height-one prime `v` not containing `x`. -/
private lemma exists_heightOneSpectrum_not_mem {K : Type} [Field K] [NumberField K]
    {x : 𝓞 K} (hx : x ≠ 0) :
    ∃ v : HeightOneSpectrum (𝓞 K), x ∉ v.asIdeal := by
  let f : Polynomial ℤ := minpoly ℤ x
  have hx_int : IsIntegral ℤ x := Algebra.IsIntegral.isIntegral x
  have hf_irr : Irreducible f := minpoly.irreducible hx_int
  have hf0 : f.coeff 0 ≠ 0 := by
    intro h0
    have hdvd : Polynomial.X ∣ f := Polynomial.X_dvd_iff.mpr h0
    obtain ⟨g, hg⟩ := hdvd
    rcases hf_irr.isUnit_or_isUnit hg with hX | hg_unit
    · exact Polynomial.not_isUnit_X hX
    · obtain ⟨u, hu_unit, hu⟩ := Polynomial.isUnit_iff.mp hg_unit
      have hfx : Polynomial.aeval x f = 0 := minpoly.aeval ℤ x
      rw [hg, ← hu, map_mul, Polynomial.aeval_X, Polynomial.aeval_C] at hfx
      have hux : algebraMap ℤ (𝓞 K) u ≠ 0 := by
        intro h1
        exact hu_unit.ne_zero (Int.cast_injective (α := 𝓞 K) (by simpa using h1))
      exact mul_ne_zero hx hux hfx
  obtain ⟨p, hp_ge, hp_prime⟩ := Nat.exists_infinite_primes ((f.coeff 0).natAbs + 2)
  let I : Ideal (𝓞 K) := Ideal.span ({(p : 𝓞 K)} : Set (𝓞 K))
  have hI_ne_top : I ≠ ⊤ := by
    intro htop
    have h1mem : (1 : 𝓞 K) ∈ I := htop.symm ▸ Submodule.mem_top
    obtain ⟨u, hu⟩ := Ideal.mem_span_singleton.mp h1mem
    have hu_int : IsIntegral ℤ (algebraMap (𝓞 K) K u) :=
      (Algebra.IsIntegral.isIntegral u).map (IsScalarTower.toAlgHom ℤ (𝓞 K) K)
    have hpinv : algebraMap ℚ K (p : ℚ)⁻¹ = algebraMap (𝓞 K) K u := by
      have hpK : (p : K) ≠ 0 := Nat.cast_ne_zero.mpr hp_prime.ne_zero
      have huK : (p : K) * algebraMap (𝓞 K) K u = 1 := by
        have h := congrArg (algebraMap (𝓞 K) K) hu
        simpa [map_natCast] using h.symm
      rw [map_inv₀, map_natCast]
      exact (inv_eq_of_mul_eq_one_right huK)
    have hq_int : IsIntegral ℤ (p : ℚ)⁻¹ :=
      (isIntegral_algebraMap_iff (algebraMap ℚ K).injective).mp (hpinv.symm ▸ hu_int)
    obtain ⟨z, hz⟩ := IsIntegrallyClosed.isIntegral_iff.mp hq_int
    have hzp : z * (p : ℤ) = 1 := by
      have hq : (z : ℚ) * (p : ℚ) = 1 := by
        have hpQ : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp_prime.ne_zero
        rw [show (z : ℚ) = (p : ℚ)⁻¹ by simpa using hz, inv_mul_cancel₀ hpQ]
      exact_mod_cast hq
    have habs : z.natAbs * p = 1 := by
      have h := congrArg Int.natAbs hzp
      simpa [Int.natAbs_mul] using h
    have hp1 : p = 1 := Nat.eq_one_of_mul_eq_one_left habs
    exact hp_prime.ne_one hp1
  obtain ⟨m, hm_max, hI_le⟩ := Ideal.exists_le_maximal I hI_ne_top
  have hm_ne_bot : m ≠ ⊥ := by
    intro hbot
    have hp_mem : (p : 𝓞 K) ∈ m := hI_le (Ideal.subset_span rfl)
    rw [hbot, Ideal.mem_bot] at hp_mem
    have hp0 : p = 0 := Nat.cast_eq_zero.mp hp_mem
    exact hp_prime.ne_zero hp0
  let v : HeightOneSpectrum (𝓞 K) := ⟨m, hm_max.isPrime, hm_ne_bot⟩
  refine ⟨v, fun hx_mem ↦ ?_⟩
  obtain ⟨q, hq⟩ := Polynomial.X_dvd_iff.mpr
    (show (f - Polynomial.C (f.coeff 0)).coeff 0 = 0 by simp)
  have hc0_eq : algebraMap ℤ (𝓞 K) (f.coeff 0) = -(x * Polynomial.aeval x q) := by
    have h := congrArg (Polynomial.aeval x) hq
    rw [map_sub, map_mul, Polynomial.aeval_X, Polynomial.aeval_C, minpoly.aeval ℤ x, zero_sub] at h
    exact neg_eq_iff_eq_neg.mp h
  have hc0_mem : algebraMap ℤ (𝓞 K) (f.coeff 0) ∈ m := by
    rw [hc0_eq]
    exact m.neg_mem (m.mul_mem_right _ hx_mem)
  have hp_mem : algebraMap ℤ (𝓞 K) (p : ℤ) ∈ m := by
    simpa using hI_le (Ideal.subset_span rfl)
  have hp_ndvd : ¬ p ∣ (f.coeff 0).natAbs := by
    intro hdvd
    have hle := Nat.le_of_dvd (Int.natAbs_pos.mpr hf0) hdvd
    omega
  have hcop : Nat.Coprime p (f.coeff 0).natAbs :=
    (Nat.Prime.coprime_iff_not_dvd hp_prime).mpr hp_ndvd
  have hgcd : Int.gcd (p : ℤ) (f.coeff 0) = 1 := by
    rw [Int.gcd, Int.natAbs_natCast]
    exact hcop
  have hbez : (p : ℤ) * Int.gcdA (p : ℤ) (f.coeff 0) +
      f.coeff 0 * Int.gcdB (p : ℤ) (f.coeff 0) = 1 := by
    have h := Int.gcd_eq_gcd_ab (p : ℤ) (f.coeff 0)
    rw [hgcd] at h
    exact h.symm
  have h1_mem : (1 : 𝓞 K) ∈ m := by
    have h1 := congrArg (algebraMap ℤ (𝓞 K)) hbez
    rw [map_add, map_mul, map_mul, map_one] at h1
    rw [← h1]
    exact m.add_mem (m.mul_mem_right _ hp_mem) (m.mul_mem_right _ hc0_mem)
  exact hm_max.ne_top (Ideal.eq_top_of_isUnit_mem m h1_mem isUnit_one)

/-- Valuation helpers on `ℤₘ₀` (`WithZero (Multiplicative ℤ)`). -/
private lemma val_add_eq_left_of_lt {K Γ : Type*} [Ring K] [LinearOrderedCommGroupWithZero Γ]
    (val : Valuation K Γ) {x y : K} (h : val y < val x) : val (x + y) = val x := by
  simpa [add_comm] using Valuation.map_add_eq_of_lt_right val h

private lemma val_sub_eq_left_of_lt {K Γ : Type*} [Ring K] [LinearOrderedCommGroupWithZero Γ]
    (val : Valuation K Γ) {x y : K} (h : val y < val x) : val (x - y) = val x := by
  rw [sub_eq_add_neg]
  exact val_add_eq_left_of_lt val (by rwa [val.map_neg])

private lemma pow_lt_pow_of_one_lt {Γ : Type*} [LinearOrderedCommGroupWithZero Γ]
    {g : Γ} (hg : 1 < g) {m n : ℕ} (hmn : m < n) : g ^ m < g ^ n := by
  induction hmn with
  | refl =>
    rw [pow_succ]
    simpa using mul_lt_mul_of_pos_left hg (pow_pos (zero_lt_one.trans hg) m)
  | step _ ih =>
    rename_i k _
    refine ih.trans ?_
    rw [pow_succ]
    simpa using mul_lt_mul_of_pos_left hg (pow_pos (zero_lt_one.trans hg) k)

private lemma mul_le_pow_of_le_one {Γ : Type*} [LinearOrderedCommGroupWithZero Γ]
    {c g : Γ} (hc : c ≤ 1) (k : ℕ) : c * g ^ k ≤ g ^ k := by
  simpa using mul_le_mul_of_nonneg_right hc zero_le

/-- If `1 < v(x)` on an integral short model at a prime `v ∤ 6`, then `3 • P` is still affine
with `v(x(3 • P)) = v(x) > 1`. -/
private lemma val_three_nsmul_eq {K : Type} [Field K] [NumberField K] [DecidableEq K]
    (v : HeightOneSpectrum (𝓞 K)) {A B : 𝓞 K}
    (h6 : (6 : 𝓞 K) ∉ v.asIdeal)
    {x y : K}
    (hP : (WeierstrassCurve.mk 0 0 0 (algebraMap (𝓞 K) K A) (algebraMap (𝓞 K) K B)).toAffine.Nonsingular x y)
    (hx : 1 < v.valuation K x) :
    ∃ (x₃ y₃ : K)
      (h₃ : (WeierstrassCurve.mk 0 0 0 (algebraMap (𝓞 K) K A) (algebraMap (𝓞 K) K B)).toAffine.Nonsingular x₃ y₃),
      (3 : ℕ) • Point.some x y hP = Point.some x₃ y₃ h₃ ∧ v.valuation K x₃ = v.valuation K x := by
  let val := v.valuation K
  let a : K := algebraMap (𝓞 K) K A
  let b : K := algebraMap (𝓞 K) K B
  let W : WeierstrassCurve.Affine K := (WeierstrassCurve.mk 0 0 0 a b).toAffine
  have hval_int : ∀ z : 𝓞 K, val (algebraMap (𝓞 K) K z) ≤ 1 := fun z ↦ by
    dsimp only [val]
    rw [v.valuation_of_algebraMap]
    exact v.intValuation_le_one z
  have hval_unit : ∀ z : 𝓞 K, z ∉ v.asIdeal → val (algebraMap (𝓞 K) K z) = 1 := fun z hz ↦ by
    dsimp only [val]
    rw [v.valuation_of_algebraMap]
    exact v.intValuation_eq_one_iff.mpr hz
  have h2not : (2 : 𝓞 K) ∉ v.asIdeal := fun h ↦
    h6 (by rw [show (6 : 𝓞 K) = 2 * 3 by norm_num]; exact v.asIdeal.mul_mem_right 3 h)
  have h3not : (3 : 𝓞 K) ∉ v.asIdeal := fun h ↦
    h6 (by rw [show (6 : 𝓞 K) = 2 * 3 by norm_num]; exact v.asIdeal.mul_mem_left 2 h)
  have hv2 : val (2 : K) = 1 := by
    simpa [map_ofNat] using hval_unit 2 h2not
  have hv3 : val (3 : K) = 1 := by
    simpa [map_ofNat] using hval_unit 3 h3not
  have hva : val a ≤ 1 := hval_int A
  have hvb : val b ≤ 1 := hval_int B
  have hvN : ∀ n : ℕ, val (n : K) ≤ 1 := fun n ↦ by
    have h := hval_int (n : 𝓞 K)
    simpa [map_natCast] using h
  have hterm_lt : ∀ {c : K} {k m : ℕ}, val c ≤ 1 → k < m → val (c * x ^ k) < val x ^ m := by
    intro c k m hc hkm
    rw [map_mul, map_pow]
    exact (mul_le_pow_of_le_one hc k).trans_lt (pow_lt_pow_of_one_lt hx hkm)
  -- `y ≠ 0` because `val (y^2) = val x ^ 3 > 1`
  have hy2 : y ^ 2 = x ^ 3 + a * x + b := by
    have he := (W.equation_iff x y).mp hP.1
    simp only [W, zero_mul, add_zero] at he
    exact he
  have hvy2 : val (y ^ 2) = val x ^ 3 := by
    rw [hy2, add_assoc]
    have htail : val (a * x + b) < val (x ^ 3) := by
      rw [map_pow]
      refine (val.map_add _ _).trans_lt (max_lt ?_ ?_)
      · simpa using hterm_lt hva (by decide : 1 < 3)
      · exact hvb.trans_lt (by simpa using pow_lt_pow_of_one_lt hx (by decide : 0 < 3))
    rw [val_add_eq_left_of_lt val htail, map_pow]
  have hy_ne : y ≠ 0 := by
    intro hy0
    rw [hy0, zero_pow two_ne_zero, map_zero] at hvy2
    exact (pow_pos (zero_lt_one.trans hx) 3).ne hvy2
  -- `val (evalPsi3 a b x) = val x ^ 4`
  have hval_psi3 : val (evalPsi3 a b x) = val x ^ 4 := by
    unfold evalPsi3
    have hlead : val (3 * x ^ 4) = val x ^ 4 := by
      rw [map_mul, hv3, one_mul, map_pow]
    have hrew : 3 * x ^ 4 + 6 * a * x ^ 2 + 12 * b * x - a ^ 2 =
        3 * x ^ 4 + (6 * a * x ^ 2 + 12 * b * x - a ^ 2) := by ring
    rw [hrew]
    have htail : val (6 * a * x ^ 2 + 12 * b * x - a ^ 2) < val (3 * x ^ 4) := by
      rw [hlead]
      have h6a : val (6 * a) ≤ 1 := by
        rw [map_mul]; exact (mul_le_mul' (hvN 6) hva).trans (by simp)
      have h12b : val (12 * b) ≤ 1 := by
        rw [map_mul]; exact (mul_le_mul' (hvN 12) hvb).trans (by simp)
      have ha2 : val (a ^ 2) ≤ 1 := by
        rw [map_pow]; exact (pow_le_pow_left' hva 2).trans (by simp)
      refine (val.map_sub _ _).trans_lt (max_lt ?_ ?_)
      · refine (val.map_add _ _).trans_lt (max_lt ?_ ?_)
        · exact hterm_lt h6a (by decide : 2 < 4)
        · simpa using hterm_lt h12b (by decide : 1 < 4)
      · exact ha2.trans_lt (by simpa using pow_lt_pow_of_one_lt hx (by decide : 0 < 4))
    rw [val_add_eq_left_of_lt val htail, hlead]
  have hpsi3_ne : evalPsi3 a b x ≠ 0 := by
    intro h0
    rw [h0, map_zero] at hval_psi3
    exact (pow_pos (zero_lt_one.trans hx) 4).ne hval_psi3
  -- `val (evalN a b x) = val x ^ 9`
  have hval_N : val (evalN a b x) = val x ^ 9 := by
    unfold evalN
    have hrew : x ^ 9 - 12 * a * x ^ 7 - 96 * b * x ^ 6 + 30 * a ^ 2 * x ^ 5 -
        24 * a * b * x ^ 4 + (36 * a ^ 3 + 48 * b ^ 2) * x ^ 3 + 48 * a ^ 2 * b * x ^ 2 +
        (9 * a ^ 4 + 96 * a * b ^ 2) * x + (8 * a ^ 3 * b + 64 * b ^ 3) =
        x ^ 9 + (-12 * a * x ^ 7 - 96 * b * x ^ 6 + 30 * a ^ 2 * x ^ 5 -
        24 * a * b * x ^ 4 + (36 * a ^ 3 + 48 * b ^ 2) * x ^ 3 + 48 * a ^ 2 * b * x ^ 2 +
        (9 * a ^ 4 + 96 * a * b ^ 2) * x + (8 * a ^ 3 * b + 64 * b ^ 3)) := by ring
    rw [hrew]
    have hmul1 : ∀ {u w : K}, val u ≤ 1 → val w ≤ 1 → val (u * w) ≤ 1 := fun hu hw ↦ by
      rw [map_mul]; exact (mul_le_mul' hu hw).trans (by simp)
    have hpow1 : ∀ {u : K} (n : ℕ), val u ≤ 1 → val (u ^ n) ≤ 1 := fun n hu ↦ by
      rw [map_pow]; exact (pow_le_pow_left' hu n).trans (by simp)
    have hadd1 : ∀ {u w : K}, val u ≤ 1 → val w ≤ 1 → val (u + w) ≤ 1 := fun hu hw ↦
      (val.map_add _ _).trans (max_le hu hw)
    have hneg1 : ∀ {u : K}, val u ≤ 1 → val (-u) ≤ 1 := fun hu ↦ by rwa [val.map_neg]
    have hc7 : val (-12 * a) ≤ 1 := hmul1 (hneg1 (hvN 12)) hva
    have hc6 : val (96 * b) ≤ 1 := hmul1 (hvN 96) hvb
    have hc5 : val (30 * a ^ 2) ≤ 1 := hmul1 (hvN 30) (hpow1 2 hva)
    have hc4 : val (24 * a * b) ≤ 1 := hmul1 (hmul1 (hvN 24) hva) hvb
    have hc3 : val (36 * a ^ 3 + 48 * b ^ 2) ≤ 1 :=
      hadd1 (hmul1 (hvN 36) (hpow1 3 hva)) (hmul1 (hvN 48) (hpow1 2 hvb))
    have hc2 : val (48 * a ^ 2 * b) ≤ 1 := hmul1 (hmul1 (hvN 48) (hpow1 2 hva)) hvb
    have hc1 : val (9 * a ^ 4 + 96 * a * b ^ 2) ≤ 1 :=
      hadd1 (hmul1 (hvN 9) (hpow1 4 hva)) (hmul1 (hmul1 (hvN 96) hva) (hpow1 2 hvb))
    have hc0 : val (8 * a ^ 3 * b + 64 * b ^ 3) ≤ 1 :=
      hadd1 (hmul1 (hmul1 (hvN 8) (hpow1 3 hva)) hvb) (hmul1 (hvN 64) (hpow1 3 hvb))
    have htail : val (-12 * a * x ^ 7 - 96 * b * x ^ 6 + 30 * a ^ 2 * x ^ 5 -
        24 * a * b * x ^ 4 + (36 * a ^ 3 + 48 * b ^ 2) * x ^ 3 + 48 * a ^ 2 * b * x ^ 2 +
        (9 * a ^ 4 + 96 * a * b ^ 2) * x + (8 * a ^ 3 * b + 64 * b ^ 3)) < val (x ^ 9) := by
      rw [map_pow]
      refine (val.map_add _ _).trans_lt (max_lt ?_ (hc0.trans_lt (by simpa using pow_lt_pow_of_one_lt hx (by decide : 0 < 9))))
      refine (val.map_add _ _).trans_lt (max_lt ?_ (by simpa using hterm_lt hc1 (by decide : 1 < 9)))
      refine (val.map_add _ _).trans_lt (max_lt ?_ (hterm_lt hc2 (by decide : 2 < 9)))
      refine (val.map_add _ _).trans_lt (max_lt ?_ (hterm_lt hc3 (by decide : 3 < 9)))
      refine (val.map_sub _ _).trans_lt (max_lt ?_ (hterm_lt hc4 (by decide : 4 < 9)))
      refine (val.map_add _ _).trans_lt (max_lt ?_ (hterm_lt hc5 (by decide : 5 < 9)))
      refine (val.map_sub _ _).trans_lt (max_lt ?_ (hterm_lt hc6 (by decide : 6 < 9)))
      exact hterm_lt hc7 (by decide : 7 < 9)
    rw [val_add_eq_left_of_lt val htail, map_pow]
  obtain ⟨y₃, h₃, h3P⟩ := short_three_nsmul_x W rfl rfl rfl hP hy_ne hpsi3_ne
  refine ⟨evalN a b x / (evalPsi3 a b x) ^ 2, y₃, h₃, h3P, ?_⟩
  change val (evalN a b x / (evalPsi3 a b x) ^ 2) = val x
  rw [map_div₀, map_pow, hval_N, hval_psi3, ← pow_mul]
  have hx0 : val x ≠ 0 := (zero_lt_one.trans hx).ne'
  rw [show 4 * 2 = 8 by norm_num, show (9 : ℕ) = 8 + 1 by norm_num, pow_add, pow_one,
    mul_div_cancel_left₀ _ (pow_ne_zero 8 hx0)]

/-- No nonzero point with `1 < v(x)` can be annihilated by `3^k`. -/
private lemma not_three_pow_torsion_of_val_gt_one {K : Type} [Field K] [NumberField K] [DecidableEq K]
    (v : HeightOneSpectrum (𝓞 K)) {A B : 𝓞 K} (h6 : (6 : 𝓞 K) ∉ v.asIdeal)
    (k : ℕ) :
    ∀ {x y : K}
      (hP : (WeierstrassCurve.mk 0 0 0 (algebraMap (𝓞 K) K A) (algebraMap (𝓞 K) K B)).toAffine.Nonsingular x y),
      1 < v.valuation K x → (3 ^ k : ℕ) • Point.some x y hP ≠ 0 := by
  induction k with
  | zero =>
    intro x y hP _
    simp
  | succ k ih =>
    intro x y hP hx
    obtain ⟨x₃, y₃, h₃, h3P, hx₃⟩ := val_three_nsmul_eq v h6 hP hx
    rw [pow_succ, mul_smul, h3P]
    exact ih h₃ (hx₃.symm ▸ hx)

/-- If two integral points on `y² = x³ + a x + b` have `v(x₁ - x₂) < 1` and `v(y₁ - y₂) < 1`
at a good prime `v ∤ 6 (4 A³ + 27 B²)`, then either they are equal or `P - Q` has `1 < v(x(P - Q))`. -/
private lemma sub_eq_zero_or_val_gt_one {K : Type} [Field K] [NumberField K] [DecidableEq K]
    (v : HeightOneSpectrum (𝓞 K)) {A B : 𝓞 K}
    (hgood : (6 * (4 * A ^ 3 + 27 * B ^ 2) : 𝓞 K) ∉ v.asIdeal)
    {x₁ y₁ x₂ y₂ : K}
    (h₁ : (WeierstrassCurve.mk 0 0 0 (algebraMap (𝓞 K) K A) (algebraMap (𝓞 K) K B)).toAffine.Nonsingular x₁ y₁)
    (h₂ : (WeierstrassCurve.mk 0 0 0 (algebraMap (𝓞 K) K A) (algebraMap (𝓞 K) K B)).toAffine.Nonsingular x₂ y₂)
    (hx₁ : v.valuation K x₁ ≤ 1) (hy₁ : v.valuation K y₁ ≤ 1)
    (hx₂ : v.valuation K x₂ ≤ 1) (hy₂ : v.valuation K y₂ ≤ 1)
    (hdx : v.valuation K (x₁ - x₂) < 1) (hdy : v.valuation K (y₁ - y₂) < 1) :
    Point.some x₁ y₁ h₁ - Point.some x₂ y₂ h₂ = 0 ∨
      ∃ (x' y' : K)
        (h' : (WeierstrassCurve.mk 0 0 0 (algebraMap (𝓞 K) K A) (algebraMap (𝓞 K) K B)).toAffine.Nonsingular x' y'),
        Point.some x₁ y₁ h₁ - Point.some x₂ y₂ h₂ = Point.some x' y' h' ∧ 1 < v.valuation K x' := by
  let val := v.valuation K
  let a : K := algebraMap (𝓞 K) K A
  let b : K := algebraMap (𝓞 K) K B
  let W : WeierstrassCurve.Affine K := (WeierstrassCurve.mk 0 0 0 a b).toAffine
  have hval_int : ∀ z : 𝓞 K, val (algebraMap (𝓞 K) K z) ≤ 1 := fun z ↦ by
    dsimp only [val]; rw [v.valuation_of_algebraMap]; exact v.intValuation_le_one z
  have hval_unit : ∀ z : 𝓞 K, z ∉ v.asIdeal → val (algebraMap (𝓞 K) K z) = 1 := fun z hz ↦ by
    dsimp only [val]; rw [v.valuation_of_algebraMap]; exact v.intValuation_eq_one_iff.mpr hz
  have h2not : (2 : 𝓞 K) ∉ v.asIdeal := fun h ↦
    hgood (by rw [show (6 * (4 * A ^ 3 + 27 * B ^ 2) : 𝓞 K) = 2 * (3 * (4 * A ^ 3 + 27 * B ^ 2)) by ring]
              exact v.asIdeal.mul_mem_right _ h)
  have hDnot : (4 * A ^ 3 + 27 * B ^ 2 : 𝓞 K) ∉ v.asIdeal := fun h ↦
    hgood (v.asIdeal.mul_mem_left 6 h)
  have hv2 : val (2 : K) = 1 := by simpa [map_ofNat] using hval_unit 2 h2not
  have hvD : val (4 * a ^ 3 + 27 * b ^ 2) = 1 := by
    have hD_cast : algebraMap (𝓞 K) K (4 * A ^ 3 + 27 * B ^ 2) = 4 * a ^ 3 + 27 * b ^ 2 := by
      simp [a, b, map_ofNat]
    rw [← hD_cast]
    exact hval_unit (4 * A ^ 3 + 27 * B ^ 2) hDnot
  have hva : val a ≤ 1 := hval_int A
  have hvb : val b ≤ 1 := hval_int B
  have hvN : ∀ n : ℕ, val (n : K) ≤ 1 := fun n ↦ by simpa [map_natCast] using hval_int (n : 𝓞 K)
  have hmul1 : ∀ {u w : K}, val u ≤ 1 → val w ≤ 1 → val (u * w) ≤ 1 := fun hu hw ↦ by
    rw [map_mul]; exact (mul_le_mul' hu hw).trans (by simp)
  have hpow1 : ∀ {u : K} (n : ℕ), val u ≤ 1 → val (u ^ n) ≤ 1 := fun n hu ↦ by
    rw [map_pow]; exact (pow_le_pow_left' hu n).trans (by simp)
  have hadd1 : ∀ {u w : K}, val u ≤ 1 → val w ≤ 1 → val (u + w) ≤ 1 := fun hu hw ↦
    (val.map_add _ _).trans (max_le hu hw)
  have hsub1 : ∀ {u w : K}, val u ≤ 1 → val w ≤ 1 → val (u - w) ≤ 1 := fun hu hw ↦
    (val.map_sub _ _).trans (max_le hu hw)
  have heq₁ : y₁ ^ 2 = x₁ ^ 3 + a * x₁ + b := by
    have he := (W.equation_iff x₁ y₁).mp h₁.1
    simp only [W, zero_mul, add_zero] at he; exact he
  have heq₂ : y₂ ^ 2 = x₂ ^ 3 + a * x₂ + b := by
    have he := (W.equation_iff x₂ y₂).mp h₂.1
    simp only [W, zero_mul, add_zero] at he; exact he
  -- Good reduction at `v`: if `val y₁ < 1`, then `val (3 x₁^2 + a) = 1`.
  have hderiv_unit : val y₁ < 1 → val (3 * x₁ ^ 2 + a) = 1 := by
    intro hylt
    have hle : val (3 * x₁ ^ 2 + a) ≤ 1 := hadd1 (hmul1 (hvN 3) (hpow1 2 hx₁)) hva
    by_contra hne
    have hlt : val (3 * x₁ ^ 2 + a) < 1 := lt_of_le_of_ne hle hne
    have hbez : 9 * (2 * a * x₁ - 3 * b) * (x₁ ^ 3 + a * x₁ + b) -
        (6 * a * x₁ ^ 2 - 9 * b * x₁ + 4 * a ^ 2) * (3 * x₁ ^ 2 + a) =
        -(4 * a ^ 3 + 27 * b ^ 2) := by ring
    have hc1 : val (9 * (2 * a * x₁ - 3 * b)) ≤ 1 :=
      hmul1 (hvN 9) (hsub1 (hmul1 (hmul1 (hvN 2) hva) hx₁) (hmul1 (hvN 3) hvb))
    have hc2 : val (6 * a * x₁ ^ 2 - 9 * b * x₁ + 4 * a ^ 2) ≤ 1 :=
      hadd1 (hsub1 (hmul1 (hmul1 (hvN 6) hva) (hpow1 2 hx₁)) (hmul1 (hmul1 (hvN 9) hvb) hx₁))
        (hmul1 (hvN 4) (hpow1 2 hva))
    have hlt1 : val (9 * (2 * a * x₁ - 3 * b) * (x₁ ^ 3 + a * x₁ + b)) < 1 := by
      rw [← heq₁, map_mul, map_pow]
      have hy2lt : val y₁ ^ 2 < 1 := by
        rw [sq]
        calc val y₁ * val y₁ ≤ 1 * val y₁ := mul_le_mul_of_nonneg_right hylt.le zero_le
          _ = val y₁ := one_mul _
          _ < 1 := hylt
      calc val (9 * (2 * a * x₁ - 3 * b)) * val y₁ ^ 2 ≤ 1 * val y₁ ^ 2 :=
            mul_le_mul_of_nonneg_right hc1 zero_le
        _ = val y₁ ^ 2 := one_mul _
        _ < 1 := hy2lt
    have hlt2 : val ((6 * a * x₁ ^ 2 - 9 * b * x₁ + 4 * a ^ 2) * (3 * x₁ ^ 2 + a)) < 1 := by
      rw [map_mul]
      calc val (6 * a * x₁ ^ 2 - 9 * b * x₁ + 4 * a ^ 2) * val (3 * x₁ ^ 2 + a)
          ≤ 1 * val (3 * x₁ ^ 2 + a) := mul_le_mul_of_nonneg_right hc2 zero_le
        _ = val (3 * x₁ ^ 2 + a) := one_mul _
        _ < 1 := hlt
    have hlhs : val (-(4 * a ^ 3 + 27 * b ^ 2)) < 1 := by
      rw [← hbez]
      exact (val.map_sub _ _).trans_lt (max_lt hlt1 hlt2)
    rw [val.map_neg, hvD] at hlhs
    exact lt_irrefl 1 hlhs
  have hnegQ : -Point.some x₂ y₂ h₂ =
      Point.some x₂ (W.negY x₂ y₂) ((nonsingular_neg x₂ y₂).mpr h₂) := rfl
  have hnegY2 : W.negY x₂ y₂ = -y₂ := by simp [negY, W]
  have hval_addX_gt : ∀ {ℓ : K}, 1 < val ℓ → 1 < val (W.addX x₁ x₂ ℓ) := by
    intro ℓ hℓ
    simp only [addX, W, zero_mul, add_zero, sub_zero]
    have hℓ2 : 1 < val ℓ ^ 2 := hℓ.trans (by simpa using pow_lt_pow_of_one_lt hℓ (by decide : 1 < 2))
    have hsum_le : val (x₁ + x₂) ≤ 1 := hadd1 hx₁ hx₂
    have hrew : ℓ ^ 2 - x₁ - x₂ = ℓ ^ 2 - (x₁ + x₂) := by ring
    rw [hrew, val_sub_eq_left_of_lt val (hsum_le.trans_lt (by rwa [map_pow])), map_pow]
    exact hℓ2
  by_cases hx_eq : x₁ = x₂
  · subst hx_eq
    by_cases hy_eq : y₁ = y₂
    · subst hy_eq
      left
      exact sub_self _
    · right
      have hy_sq : y₁ ^ 2 = y₂ ^ 2 := heq₁.trans heq₂.symm
      have hy_neg : y₁ = -y₂ := (eq_or_eq_neg_of_sq_eq_sq y₁ y₂ hy_sq).resolve_left hy_eq
      have hy₁_ne : y₁ ≠ 0 := by
        intro h0
        have hy₂0 : y₂ = 0 := by rw [h0] at hy_neg; exact neg_eq_zero.mp hy_neg.symm
        exact hy_eq (h0.trans hy₂0.symm)
      have h2y₁_lt : val (2 * y₁) < 1 := by
        have hrew : 2 * y₁ = y₁ - y₂ := by linear_combination hy_neg
        rw [hrew]; exact hdy
      have hy₁_lt : val y₁ < 1 := by
        rwa [map_mul, hv2, one_mul] at h2y₁_lt
      have hsub_eq : Point.some x₁ y₁ h₁ - Point.some x₁ y₂ h₂ =
          Point.some (W.addX x₁ x₁ (W.slope x₁ x₁ y₁ y₁))
            (W.addY x₁ x₁ y₁ (W.slope x₁ x₁ y₁ y₁))
            (nonsingular_add h₁ h₁ fun h ↦ by
              have hny : W.negY x₁ y₁ = -y₁ := by simp [negY, W]
              rw [hny] at h
              exact mul_ne_zero (by norm_num : (2 : K) ≠ 0) hy₁_ne (by linear_combination h.2)) := by
        have hq : -Point.some x₁ y₂ h₂ = Point.some x₁ y₁ h₁ := by
          rw [hnegQ]
          simp only [Point.some.injEq, hnegY2, true_and]
          exact hy_neg.symm
        rw [sub_eq_add_neg, hq]
        exact Point.add_self_of_Y_ne (by
          simp only [negY]
          intro h
          exact mul_ne_zero (by norm_num : (2 : K) ≠ 0) hy₁_ne (by linear_combination h))
      refine ⟨_, _, _, hsub_eq, hval_addX_gt ?_⟩
      have hy₁_ne_neg : y₁ ≠ W.negY x₁ y₁ := by
        simp only [negY]
        intro h
        exact mul_ne_zero (by norm_num : (2 : K) ≠ 0) hy₁_ne (by linear_combination h)
      rw [slope_of_Y_ne rfl hy₁_ne_neg]
      have hslope_eq : (3 * x₁ ^ 2 + 2 * W.a₂ * x₁ + W.a₄ - W.a₁ * y₁) / (y₁ - W.negY x₁ y₁) =
          (3 * x₁ ^ 2 + a) / (2 * y₁) := by
        simp only [W, negY]
        congr 1 <;> ring
      rw [hslope_eq, map_div₀, hderiv_unit hy₁_lt]
      have h2y₁_pos : 0 < val (2 * y₁) :=
        zero_lt_iff.mpr ((Valuation.ne_zero_iff val).mpr (mul_ne_zero (by norm_num) hy₁_ne))
      rw [div_eq_mul_inv, one_mul, one_lt_inv_iff₀]
      exact ⟨h2y₁_pos, h2y₁_lt⟩
  · -- Case `x₁ ≠ x₂`
    right
    have hsub_eq : Point.some x₁ y₁ h₁ - Point.some x₂ y₂ h₂ =
        Point.some (W.addX x₁ x₂ (W.slope x₁ x₂ y₁ (W.negY x₂ y₂)))
          (W.addY x₁ x₂ y₁ (W.slope x₁ x₂ y₁ (W.negY x₂ y₂)))
          (nonsingular_add h₁ ((nonsingular_neg x₂ y₂).mpr h₂) fun h ↦ hx_eq h.1) := by
      rw [sub_eq_add_neg, hnegQ]
      exact Point.add_of_X_ne hx_eq
    refine ⟨_, _, _, hsub_eq, hval_addX_gt ?_⟩
    rw [slope_of_X_ne hx_eq, hnegY2, sub_neg_eq_add]
    by_cases hy1_lt : val y₁ < 1
    · have hy2_lt : val y₂ < 1 := by
        rw [show y₂ = y₁ - (y₁ - y₂) by ring]
        exact (val.map_sub _ _).trans_lt (max_lt hy1_lt hdy)
      have hfac_eq : (y₁ + y₂) * (y₁ - y₂) = (x₁ - x₂) * (x₁ ^ 2 + x₁ * x₂ + x₂ ^ 2 + a) := by
        linear_combination heq₁ - heq₂
      have hcub_val : val (x₁ ^ 2 + x₁ * x₂ + x₂ ^ 2 + a) = 1 := by
        have hrew : x₁ ^ 2 + x₁ * x₂ + x₂ ^ 2 + a =
            (3 * x₁ ^ 2 + a) - (x₁ - x₂) * (2 * x₁ + x₂) := by ring
        rw [hrew]
        have hsmall : val ((x₁ - x₂) * (2 * x₁ + x₂)) < val (3 * x₁ ^ 2 + a) := by
          rw [hderiv_unit hy1_lt, map_mul]
          have h21 : val (2 * x₁ + x₂) ≤ 1 := hadd1 (hmul1 (hvN 2) hx₁) hx₂
          calc val (x₁ - x₂) * val (2 * x₁ + x₂) ≤ val (x₁ - x₂) * 1 :=
                mul_le_mul_of_nonneg_left h21 zero_le
            _ = val (x₁ - x₂) := mul_one _
            _ < 1 := hdx
        rw [val_sub_eq_left_of_lt val hsmall, hderiv_unit hy1_lt]
      have hdy_ne : y₁ - y₂ ≠ 0 := by
        intro h0
        rw [h0, mul_zero] at hfac_eq
        have hcub_ne : x₁ ^ 2 + x₁ * x₂ + x₂ ^ 2 + a ≠ 0 := by
          intro hc0; rw [hc0, map_zero] at hcub_val; exact zero_ne_one hcub_val
        exact mul_ne_zero (sub_ne_zero.mpr hx_eq) hcub_ne hfac_eq.symm
      have hslope_eq : (y₁ + y₂) / (x₁ - x₂) = (x₁ ^ 2 + x₁ * x₂ + x₂ ^ 2 + a) / (y₁ - y₂) := by
        field_simp [sub_ne_zero.mpr hx_eq, hdy_ne]
        linear_combination hfac_eq
      rw [hslope_eq, map_div₀, hcub_val]
      have hdy_pos : 0 < val (y₁ - y₂) :=
        zero_lt_iff.mpr ((Valuation.ne_zero_iff val).mpr hdy_ne)
      rw [div_eq_mul_inv, one_mul, one_lt_inv_iff₀]
      exact ⟨hdy_pos, hdy⟩
    · have hy1_eq : val y₁ = 1 := le_antisymm hy₁ (not_lt.mp hy1_lt)
      have hsum_val : val (y₁ + y₂) = 1 := by
        have hrew : y₁ + y₂ = 2 * y₁ - (y₁ - y₂) := by ring
        have h2y1 : val (2 * y₁) = 1 := by rw [map_mul, hv2, hy1_eq, mul_one]
        rw [hrew, val_sub_eq_left_of_lt val (by rwa [h2y1]), h2y1]
      rw [map_div₀, hsum_val]
      have hdx_pos : 0 < val (x₁ - x₂) :=
        zero_lt_iff.mpr ((Valuation.ne_zero_iff val).mpr (sub_ne_zero.mpr hx_eq))
      rw [div_eq_mul_inv, one_mul, one_lt_inv_iff₀]
      exact ⟨hdx_pos, hdx⟩

/-- The 3-primary torsion subgroup `E(K)[3^∞]` is finite for every elliptic curve `E` over a
number field `K`. -/
private lemma finite_three_primary_torsion {K : Type} [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic] :
    Finite {P : E.Point // ∃ k : ℕ, (3 ^ k : ℕ) • P = 0} := by
  obtain ⟨A, B, hD0, ⟨eW⟩⟩ := exists_integral_short_model E
  let a : K := algebraMap (𝓞 K) K A
  let b : K := algebraMap (𝓞 K) K B
  let W : WeierstrassCurve.Affine K := (WeierstrassCurve.mk 0 0 0 a b).toAffine
  suffices hW : Finite {P : W.Point // ∃ k : ℕ, (3 ^ k : ℕ) • P = 0} by
    let φ : {P : E.Point // ∃ k : ℕ, (3 ^ k : ℕ) • P = 0} →
        {P : W.Point // ∃ k : ℕ, (3 ^ k : ℕ) • P = 0} :=
      fun P ↦ ⟨eW P.1, by
        obtain ⟨k, hk⟩ := P.2
        exact ⟨k, by rw [← map_nsmul, hk, map_zero]⟩⟩
    exact Finite.of_injective φ fun P Q h ↦ Subtype.ext (eW.injective (congrArg Subtype.val h))
  have h6D_ne : (6 * (4 * A ^ 3 + 27 * B ^ 2) : 𝓞 K) ≠ 0 :=
    mul_ne_zero (by norm_num) hD0
  obtain ⟨v, hgood⟩ := exists_heightOneSpectrum_not_mem h6D_ne
  have h6not : (6 : 𝓞 K) ∉ v.asIdeal := fun h ↦
    hgood (v.asIdeal.mul_mem_right _ h)
  let val := v.valuation K
  have hva : val a ≤ 1 := by
    dsimp only [val, a]; rw [v.valuation_of_algebraMap]; exact v.intValuation_le_one A
  have hvb : val b ≤ 1 := by
    dsimp only [val, b]; rw [v.valuation_of_algebraMap]; exact v.intValuation_le_one B
  have hval_le_of_T3 : ∀ {x y : K} (hP : W.Nonsingular x y),
      (∃ k : ℕ, (3 ^ k : ℕ) • Point.some x y hP = 0) → val x ≤ 1 ∧ val y ≤ 1 := by
    intro x y hP ⟨k, hk⟩
    have hx : val x ≤ 1 := by
      by_contra hgt
      exact not_three_pow_torsion_of_val_gt_one v h6not k hP (lt_of_not_ge hgt) hk
    have hy : val y ≤ 1 := by
      by_contra hgt
      have hylt : 1 < val y := lt_of_not_ge hgt
      have hy2_gt : 1 < val (y ^ 2) := by
        rw [map_pow]
        exact hylt.trans (by simpa using pow_lt_pow_of_one_lt hylt (by decide : 1 < 2))
      have heq : y ^ 2 = x ^ 3 + a * x + b := by
        have he := (W.equation_iff x y).mp hP.1
        simp only [W, zero_mul, add_zero] at he; exact he
      have hrhs_le : val (x ^ 3 + a * x + b) ≤ 1 := by
        have hx3 : val (x ^ 3) ≤ 1 := by
          rw [map_pow]; exact (pow_le_pow_left' hx 3).trans (by simp)
        have hax : val (a * x) ≤ 1 := by
          rw [map_mul]; exact (mul_le_mul' hva hx).trans (by simp)
        exact (val.map_add _ _).trans (max_le ((val.map_add _ _).trans (max_le hx3 hax)) hvb)
      rw [heq] at hy2_gt
      exact not_lt_of_ge hrhs_le hy2_gt
    exact ⟨hx, hy⟩
  let κ := 𝓞 K ⧸ v.asIdeal
  have hκ_fin : Finite κ := by
    obtain ⟨p₀, n₀, hn₀, _, hp₀_prime, hnv_eq⟩ := Ideal.exists_prime_and_absNorm_eq_pow v.asIdeal
    have hcard_pos : 0 < Nat.card κ := by
      have hcard_eq : Nat.card κ = Ideal.absNorm v.asIdeal := by
        dsimp only [κ]
        rw [← Submodule.cardQuot_apply, ← Ideal.absNorm_apply]
      rw [hcard_eq, hnv_eq]
      exact pow_pos hp₀_prime.pos n₀
    exact Nat.finite_of_card_ne_zero hcard_pos.ne'
  let res (z : K) (hz : val z ≤ 1) : κ :=
    Ideal.Quotient.mk v.asIdeal (v.exists_valuation_sub_lt_of_integer hz 1).choose
  have hres_diff : ∀ {z₁ z₂ : K} (hz₁ : val z₁ ≤ 1) (hz₂ : val z₂ ≤ 1),
      res z₁ hz₁ = res z₂ hz₂ → val (z₁ - z₂) < 1 := by
    intro z₁ z₂ hz₁ hz₂ heq
    set a₁ : 𝓞 K := (v.exists_valuation_sub_lt_of_integer hz₁ 1).choose
    set a₂ : 𝓞 K := (v.exists_valuation_sub_lt_of_integer hz₂ 1).choose
    have ha₁ : val (algebraMap (𝓞 K) K a₁ - z₁) < 1 :=
      (v.exists_valuation_sub_lt_of_integer hz₁ 1).choose_spec
    have ha₂ : val (algebraMap (𝓞 K) K a₂ - z₂) < 1 :=
      (v.exists_valuation_sub_lt_of_integer hz₂ 1).choose_spec
    have hmem : a₁ - a₂ ∈ v.asIdeal := Ideal.Quotient.eq.mp heq
    have hdiff_a : val (algebraMap (𝓞 K) K (a₁ - a₂)) < 1 := by
      dsimp only [val]
      rw [v.valuation_of_algebraMap]
      exact (v.intValuation_lt_one_iff_mem (a₁ - a₂)).mpr hmem
    have hrew : z₁ - z₂ =
        -(algebraMap (𝓞 K) K a₁ - z₁) + algebraMap (𝓞 K) K (a₁ - a₂) +
          (algebraMap (𝓞 K) K a₂ - z₂) := by
      rw [map_sub]; ring
    rw [hrew]
    refine (val.map_add _ _).trans_lt (max_lt ?_ ha₂)
    exact (val.map_add _ _).trans_lt (max_lt (by rwa [val.map_neg]) hdiff_a)
  let redMap : {P : W.Point // ∃ k : ℕ, (3 ^ k : ℕ) • P = 0} → Option (κ × κ) := fun P ↦
    match hP_eq : P.1 with
    | .zero => none
    | .some x y hP =>
      let hxy := hval_le_of_T3 hP (hP_eq ▸ P.2)
      some (res x hxy.1, res y hxy.2)
  have hred_inj : Function.Injective redMap := by
    rintro ⟨P, k₁, hk₁⟩ ⟨Q, k₂, hk₂⟩ hred
    apply Subtype.ext
    change P = Q
    cases P with
    | zero =>
      cases Q with
      | zero => rfl
      | some x₂ y₂ h₂ =>
        simp [redMap] at hred
    | some x₁ y₁ h₁ =>
      cases Q with
      | zero =>
        simp [redMap] at hred
      | some x₂ y₂ h₂ =>
        simp only [redMap, Option.some.injEq, Prod.mk.injEq] at hred
        have hxy₁ := hval_le_of_T3 h₁ ⟨k₁, hk₁⟩
        have hxy₂ := hval_le_of_T3 h₂ ⟨k₂, hk₂⟩
        have hdx := hres_diff hxy₁.1 hxy₂.1 hred.1
        have hdy := hres_diff hxy₁.2 hxy₂.2 hred.2
        rcases sub_eq_zero_or_val_gt_one v hgood h₁ h₂ hxy₁.1 hxy₁.2 hxy₂.1 hxy₂.2 hdx hdy with
          hzero | ⟨x', y', h', hsub, hx'⟩
        · exact sub_eq_zero.mp hzero
        · exfalso
          have hsub_tor : (3 ^ (k₁ + k₂) : ℕ) • (Point.some x₁ y₁ h₁ - Point.some x₂ y₂ h₂) = 0 := by
            rw [smul_sub, pow_add, mul_smul, mul_smul, hk₂, smul_zero, sub_zero, ← mul_smul,
              mul_comm, mul_smul, hk₁, smul_zero]
          rw [hsub] at hsub_tor
          exact not_three_pow_torsion_of_val_gt_one v h6not (k₁ + k₂) h' hx' hsub_tor
  exact Finite.of_injective redMap hred_inj

end FiniteThreePrimaryTorsion

end OMA.R3H3R3H2R1H1R1H1

theorem OMA.solution : OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H3_R3_H2_R1_H1_R1.H1 := by
  intro K _ _ _ E _
  dsimp only
  let X := E.galoisRepresentation
  let C := TopRep.homogeneousCochains X
  let d := (CategoryTheory.ConcreteCategory.hom (C.toCycles 0 1)).toLinearMap.toAddMonoidHom
  let f := (CategoryTheory.ConcreteCategory.hom (ContinuousCohomology.π X 1)).toLinearMap.toAddMonoidHom
  obtain ⟨hf_surj, hf_ker⟩ := OMA.R3H3R3H2R1H1R1H1.pi_one_surjective_and_ker X
  have hz : ∀ b : C.X 0, f (d b) = 0 := fun b ↦ by
    rw [← AddMonoidHom.mem_ker, hf_ker]
    exact ⟨b, rfl⟩
  have hex : ∀ z : C.cycles 1, f z = 0 → ∃ b : C.X 0, d b = z := fun z h ↦ by
    rw [← AddMonoidHom.mem_ker, hf_ker] at h
    exact h
  have hm : ∀ x : C.X 0, ∃ y : C.X 0, (3 : ℕ) • y = x :=
    OMA.R3H3R3H2R1H1R1H1.nsmul_three_surjective_cochain0 E
  have hkummer := OMA.R3H3R3H2R1H1R1H1.kummer_selmer_card d f E.tateShafarevich 3 hz hex hf_surj hm
  have heq_ker := OMA.R3H3R3H2R1H1R1H1.quotient_three_card_of_equiv (OMA.R3H3R3H2R1H1R1H1.kerDEquiv E)
  have hsplit := OMA.R3H3R3H2R1H1R1H1.card_quotient_three_eq_torsion_mul_free
    (OMA.R3H3R3H2R1H1R1H1.finite_three_primary_torsion E)
  rw [hkummer, heq_ker, hsplit, mul_assoc]

