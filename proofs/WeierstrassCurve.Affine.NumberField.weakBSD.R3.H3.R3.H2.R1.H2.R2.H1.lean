import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H3_R3_H2_R1_H2_R2
import Mathlib

-- Step WeierstrassCurve.Affine.NumberField.weakBSD.R3.H3.R3.H2.R1.H2.R2.H1: hypothesis H1 of reduction WeierstrassCurve.Affine.NumberField.weakBSD.R3.H3.R3.H2.R1.H2.R2
-- Credit: @granaria

/-
# Exact 3-Selmer Kummer descent sequence for elliptic curves over number fields

This file proves `OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H3_R3_H2_R1_H2_R2.H1`
unconditionally for every elliptic curve `E` over a number field `K`:

1. **Section 1** (`nsmul_three_surjective_algClosed`): Surjectivity of multiplication by `3` on
   `E(K̄)` for any elliptic curve over an algebraically closed field of characteristic `0`, via
   reduction to short Weierstrass form and an explicit degree-9 polynomial root with a Bézout
   resultant certificate `U·N + V·ψ₃ = 64(4a³ + 27b²)²`.
2. **Section 2** (`threeTorsionTopRep`, `threeTorsionIncl`, `resolutionMap_props`,
   `cochainsMap_props`, `cocyclesMap_one_props`): Construction of the `3`-torsion topological
   Galois representation `T = E[3] : TopRep ℤ G_K` with the subspace (discrete) topology and
   inclusion `u : T ⟶ E.galoisRepresentation`, and identification of the homogeneous cochains
   and `1`-cocycles of `T` with the `3`-torsion in `homogeneousCochains E.galoisRepresentation`
   via `ContinuousMap.isInducing_postcomp`.
3. **Section 3** (`cochain0Equiv`, `kerDEquiv`, `nsmul_three_surjective_cochain0`,
   `f_surjective_and_ker`): Identification of `C⁰(G_K, E(K̄)) ≃+ E(K̄)`, `ker(d⁰) ≃+ E(K)`,
   surjectivity of `[3]` on `C⁰`, and `im(d⁰) = ker(π¹)` in `TopModuleCat ℤ`.
4. **Section 4** (`kummer_three_selmer_exact`, `OMA.solution`): Pure abelian-group Kummer
   descent diagram chase producing the short exact sequence
   `0 → E(K)/3E(K) → S → Ш(E/K)[3] → 0` with `(p x).val.val = f x.val`.
-/

namespace OMA.R3H3R3H2R1H2R2H1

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
      have hN_eval : Npoly.eval x = evalN a b x := by
        simp [Npoly, evalN]
      have hpsi_eval : psiPoly.eval x = evalPsi3 a b x := by
        simp [psiPoly, evalPsi3]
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
      let P : W.Point := Point.some x y hP
      have hy_ne_neg : y ≠ W.negY x y := by
        simp only [negY, h1, h3, zero_mul, sub_zero]
        intro h
        have h2y : (2 : L) * y = 0 := by linear_combination h
        exact (mul_ne_zero (by norm_num : (2 : L) ≠ 0) hy) h2y
      have h2P : P + P = Point.some _ _ (nonsingular_add hP hP fun hxy ↦ hy_ne_neg hxy.2) :=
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
      have h3P : (3 : ℕ) • P =
          Point.some (W.addX x₂ x (W.slope x₂ x y₂ y)) (W.addY x₂ x y₂ (W.slope x₂ x y₂ y))
            (nonsingular_add (nonsingular_add hP hP fun hxy ↦ hy_ne_neg hxy.2) hP
              fun hxy ↦ hx₂_ne hxy.1) := by
        rw [show (3 : ℕ) = 2 + 1 from rfl, add_nsmul, two_nsmul, one_nsmul, h2P]
        exact Point.add_of_X_ne hx₂_ne
      have hx₃_eq : W.addX x₂ x (W.slope x₂ x y₂ y) = x₀ := by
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
          field_simp [hdx, h4y2, hpsi3]
          ring
        have hx₃_clean : W.addX x₂ x (W.slope x₂ x y₂ y) =
            x - 8 * (3 * x ^ 2 + a) * y ^ 2 / evalPsi3 a b x + 64 * y ^ 6 / (evalPsi3 a b x) ^ 2 := by
          simp only [addX, h1, h2, zero_mul, add_zero, sub_zero, hℓ₂]
          have hx₂_eq : x₂ = ℓ₁ ^ 2 - 2 * x := by
            dsimp only [x₂]; simp [addX, h1, h2]; ring
          rw [hx₂_eq, hℓ₁]
          field_simp [h2y, hpsi3]
          ring
        rw [hx₃_clean]
        have hnum : x * (evalPsi3 a b x) ^ 2 - 8 * (3 * x ^ 2 + a) * y ^ 2 * evalPsi3 a b x +
            64 * y ^ 6 = evalN a b x := by
          unfold evalN evalPsi3
          linear_combination
            (-8 * (-a ^ 3 - 5 * a ^ 2 * x ^ 2 - 4 * a * b * x + 5 * a * x ^ 4 -
              8 * a * x * y ^ 2 - 8 * b ^ 2 + 20 * b * x ^ 3 - 8 * b * y ^ 2 +
              x ^ 6 - 8 * x ^ 3 * y ^ 2 - 8 * y ^ 4)) * hy2
        have hpsi2 : (evalPsi3 a b x) ^ 2 ≠ 0 := pow_ne_zero 2 hpsi3
        rw [show x - 8 * (3 * x ^ 2 + a) * y ^ 2 / evalPsi3 a b x +
              64 * y ^ 6 / (evalPsi3 a b x) ^ 2 =
            (x * (evalPsi3 a b x) ^ 2 - 8 * (3 * x ^ 2 + a) * y ^ 2 * evalPsi3 a b x +
              64 * y ^ 6) / (evalPsi3 a b x) ^ 2 by field_simp [hpsi3, hpsi2]]
        rw [hnum, hroot, mul_div_cancel_right₀ _ hpsi2]
      rcases (Point.X_eq_iff (h₁ := nonsingular_add (nonsingular_add hP hP fun hxy ↦ hy_ne_neg hxy.2)
          hP fun hxy ↦ hx₂_ne hxy.1) (h₂ := hQ)).mp hx₃_eq with hpos | hneg
      · exact ⟨P, by change (3 : ℕ) • P = _; rw [h3P, hpos]⟩
      · refine ⟨-P, ?_⟩
        change (3 : ℕ) • (-P) = Point.some x₀ y₀ hQ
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

/- ## Section 2: General `TopRep` cohomology helpers and `3`-torsion subrepresentation -/

section ThreeTorsionTopRep

variable {R G : Type} [CommRing R] [TopologicalSpace R] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- For any topological `G`-representation `Y`, `iCycles 1` is injective and its range is
`ker (d 1 2)`. -/
private lemma iCycles_one_injective_and_range (Y : TopRep R G) :
    let C := homogeneousCochains Y
    Function.Injective (ConcreteCategory.hom (C.iCycles 1)) ∧
    ∀ y : C.X 1, (C.d 1 2).hom y = 0 → ∃ z : C.cycles 1, (C.iCycles 1).hom z = y := by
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
  constructor
  · intro x y hxy
    apply he_inj
    apply Subtype.ext
    have hx : (TopModuleCat.kerι (C.d 1 2)).hom (e.hom.hom x) = (C.iCycles 1).hom x :=
      congrArg (fun m : C.cycles 1 ⟶ C.X 1 ↦ m.hom x) hcomp
    have hy : (TopModuleCat.kerι (C.d 1 2)).hom (e.hom.hom y) = (C.iCycles 1).hom y :=
      congrArg (fun m : C.cycles 1 ⟶ C.X 1 ↦ m.hom y) hcomp
    exact hx.trans (hxy.trans hy.symm)
  · intro y hy
    let k : TopModuleCat.ker (C.d 1 2) := ⟨y, hy⟩
    refine ⟨e.inv.hom k, ?_⟩
    have hk : (C.iCycles 1).hom (e.inv.hom k) = (TopModuleCat.kerι (C.d 1 2)).hom (e.hom.hom (e.inv.hom k)) :=
      (congrArg (fun m : C.cycles 1 ⟶ C.X 1 ↦ m.hom (e.inv.hom k)) hcomp).symm
    have hinv : e.hom.hom (e.inv.hom k) = k :=
      congrArg (fun m : TopModuleCat.ker (C.d 1 2) ⟶ TopModuleCat.ker (C.d 1 2) ↦ m.hom k) e.inv_hom_id
    rw [hk, hinv]
    rfl

/-- For any topological `G`-representation `Y`, `π Y 1` is surjective with kernel `im(toCycles 0 1)`. -/
private lemma pi_one_surjective_and_ker (Y : TopRep R G) :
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

/-- The `3`-torsion submodule `{x : X | (3 : ℕ) • x = 0}` of a topological `R`-representation `X`. -/
private def threeTorsionSubmodule (X : TopRep R G) : Submodule R X where
  carrier := {x : X | (3 : ℕ) • x = 0}
  zero_mem' := by simp
  add_mem' hx hy := by
    change (3 : ℕ) • (_ + _) = 0
    rw [smul_add, hx, hy, add_zero]
  smul_mem' c x hx := by
    change (3 : ℕ) • (c • x) = 0
    rw [smul_comm, hx, smul_zero]

/-- The continuous `G`-representation on `X[3]` obtained by restricting `X.ρ`. -/
private def threeTorsionRep (X : TopRep R G) :
    ContRepresentation R G (threeTorsionSubmodule X) where
  toMonoidHom :=
    { toFun := fun g ↦ (X.ρ g).restrict (p := threeTorsionSubmodule X)
        (q := threeTorsionSubmodule X) <| by
        intro x hx
        change (3 : ℕ) • X.ρ g x = 0
        rw [← map_nsmul, hx, map_zero]
      map_one' := by
        ext ⟨x, hx⟩
        change (X.ρ 1) x = x
        rw [map_one]
        rfl
      map_mul' := fun g₁ g₂ ↦ by
        ext ⟨x, hx⟩
        change (X.ρ (g₁ * g₂)) x = (X.ρ g₁) ((X.ρ g₂) x)
        rw [map_mul]
        rfl }

/-- The `3`-torsion subrepresentation as an object of `TopRep R G`. -/
private def threeTorsionTopRep (X : TopRep R G) : TopRep R G :=
  TopRep.of (threeTorsionRep X)

/-- The canonical inclusion `u : X[3] ⟶ X` in `TopRep R G`. -/
private def threeTorsionIncl (X : TopRep R G) : threeTorsionTopRep X ⟶ X :=
  TopRep.ofHom
    { toContinuousLinearMap := (threeTorsionSubmodule X).subtypeL
      isIntertwining' := fun g ↦ by
        ext ⟨x, hx⟩
        rfl }

omit [TopologicalSpace G] [IsTopologicalGroup G] in
private lemma threeTorsionIncl_injective (X : TopRep R G) :
    Function.Injective (fun x : threeTorsionTopRep X ↦ threeTorsionIncl X x) :=
  Subtype.val_injective

omit [TopologicalSpace G] [IsTopologicalGroup G] in
private lemma threeTorsionIncl_range (X : TopRep R G) :
    Set.range (fun x : threeTorsionTopRep X ↦ threeTorsionIncl X x) =
      {x : X | (3 : ℕ) • x = 0} :=
  Subtype.range_coe

/-- At every resolution level `i`, `resolutionMap id (threeTorsionIncl X) i` is a topological
embedding (`IsInducing`), injective, its domain is `3`-torsion, and its image is the exact
`3`-torsion of `resolutionX X i`. -/
private lemma resolutionMap_threeTorsion_props (X : TopRep R G) (i : ℕ) :
    let T := threeTorsionTopRep X
    let u := threeTorsionIncl X
    let φ : resolutionX T i → resolutionX X i :=
      fun x ↦ (ContinuousCohomology.resolutionMap (ContinuousMonoidHom.id G) (X := T) u i).hom x
    Topology.IsInducing φ ∧
    Function.Injective φ ∧
    (∀ x : resolutionX T i, (3 : ℕ) • x = 0) ∧
    (∀ y : resolutionX X i, (3 : ℕ) • y = 0 → ∃ x : resolutionX T i, φ x = y) := by
  let T := threeTorsionTopRep X
  let u := threeTorsionIncl X
  induction i with
  | zero =>
    refine ⟨Topology.IsInducing.subtypeVal, Subtype.val_injective, ?_, ?_⟩
    · intro x
      exact Subtype.ext x.2
    · intro y hy
      exact ⟨⟨y, hy⟩, rfl⟩
  | succ i ih =>
    obtain ⟨ih_ind, ih_inj, ih_tor, ih_surj⟩ := ih
    let fi : C(resolutionX T i, resolutionX X i) :=
      ⟨fun x ↦ (ContinuousCohomology.resolutionMap (ContinuousMonoidHom.id G) (X := T) u i).hom x,
        (ContinuousCohomology.resolutionMap (ContinuousMonoidHom.id G) (X := T) u i).hom.cont⟩
    have hstep : (fun x : resolutionX T (i + 1) ↦
        (ContinuousCohomology.resolutionMap (ContinuousMonoidHom.id G) (X := T) u (i + 1)).hom x) =
        fi.comp := by
      funext F
      ext g
      rfl
    refine ⟨?_, ?_, ?_, ?_⟩
    · change Topology.IsInducing (fun x : resolutionX T (i + 1) ↦
        (ContinuousCohomology.resolutionMap (ContinuousMonoidHom.id G) (X := T) u (i + 1)).hom x)
      rw [hstep]
      exact fi.isInducing_postcomp ih_ind
    · intro F₁ F₂ h
      ext g
      exact ih_inj (congrArg (fun H : C(G, resolutionX X i) ↦ H g) h)
    · intro F
      ext g
      exact ih_tor (F g)
    · intro F hF
      have hpoint : ∀ g : G, ∃ x : resolutionX T i, fi x = F g := fun g ↦
        ih_surj (F g) (congrArg (fun H : C(G, resolutionX X i) ↦ H g) hF)
      let F₀ : G → resolutionX T i := fun g ↦ (hpoint g).choose
      have hF₀ : ∀ g : G, fi (F₀ g) = F g := fun g ↦ (hpoint g).choose_spec
      have hcont : Continuous F₀ := by
        rw [ih_ind.continuous_iff]
        have heq : (fun g ↦ (ContinuousCohomology.resolutionMap (ContinuousMonoidHom.id G) (X := T) u i).hom (F₀ g)) = F :=
          funext hF₀
        change Continuous (fun g ↦ (ContinuousCohomology.resolutionMap (ContinuousMonoidHom.id G) (X := T) u i).hom (F₀ g))
        rw [heq]
        exact F.continuous
      refine ⟨⟨F₀, hcont⟩, ?_⟩
      ext g
      exact hF₀ g

/-- On `n`-cochains, `cochainsMap id (threeTorsionIncl X)` is injective and identifies
`(homogeneousCochains T).X n` with the `3`-torsion of `(homogeneousCochains X).X n`. -/
private lemma cochainsMap_threeTorsion_props (X : TopRep R G) (n : ℕ) :
    let T := threeTorsionTopRep X
    let u := threeTorsionIncl X
    let Φ := ((ContinuousCohomology.cochainsMap (ContinuousMonoidHom.id G) (X := T) u).f n).hom.toAddMonoidHom
    Function.Injective Φ ∧
    (∀ σ : (homogeneousCochains T).X n, (3 : ℕ) • σ = 0) ∧
    (∀ τ : (homogeneousCochains X).X n, (3 : ℕ) • τ = 0 → ∃ σ : (homogeneousCochains T).X n, Φ σ = τ) := by
  let T := threeTorsionTopRep X
  let u := threeTorsionIncl X
  let Φ := ((ContinuousCohomology.cochainsMap (ContinuousMonoidHom.id G) (X := T) u).f n).hom.toAddMonoidHom
  obtain ⟨_, h_inj, h_tor, h_surj⟩ := resolutionMap_threeTorsion_props X (n + 1)
  have hval : ∀ σ : (homogeneousCochains T).X n,
      (Φ σ).1 = (ContinuousCohomology.resolutionMap (ContinuousMonoidHom.id G) (X := T) u (n + 1)).hom σ.1 :=
    fun _ ↦ rfl
  refine ⟨?_, ?_, ?_⟩
  · intro σ₁ σ₂ h
    apply Subtype.ext
    apply h_inj
    exact congrArg Subtype.val h
  · intro σ
    apply Subtype.ext
    exact h_tor σ.1
  · intro τ hτ
    have hτ1 : (3 : ℕ) • τ.1 = 0 := congrArg Subtype.val hτ
    obtain ⟨x, hx⟩ := h_surj τ.1 hτ1
    have hinv : ∀ g : G, (resolutionX T (n + 1)).ρ g x = x := by
      intro g
      apply h_inj
      have hcomm :=
        (ContinuousCohomology.resolutionMap (ContinuousMonoidHom.id G) (X := T) u (n + 1)).hom.isIntertwining g x
      have hx' : (ContinuousCohomology.resolutionMap (ContinuousMonoidHom.id G) (X := T) u (n + 1)).hom x = τ.1 := hx
      exact hcomm.trans ((congrArg ((resolutionX X (n + 1)).ρ g) hx').trans ((τ.2 g).trans hx'.symm))
    refine ⟨⟨x, hinv⟩, Subtype.ext hx⟩

/-- On `1`-cocycles, `cocyclesMap id (threeTorsionIncl X) 1` is injective and identifies
`cocycles T 1` with the `3`-torsion of `cocycles X 1`. -/
private lemma cocyclesMap_threeTorsion_props (X : TopRep R G) :
    let T := threeTorsionTopRep X
    let u := threeTorsionIncl X
    let ΦZ := (ContinuousCohomology.cocyclesMap (ContinuousMonoidHom.id G) (X := T) u 1).hom.toAddMonoidHom
    let Φ0 := ((ContinuousCohomology.cochainsMap (ContinuousMonoidHom.id G) (X := T) u).f 0).hom.toAddMonoidHom
    let dT := (ConcreteCategory.hom ((homogeneousCochains T).toCycles 0 1)).toLinearMap.toAddMonoidHom
    let dX := (ConcreteCategory.hom ((homogeneousCochains X).toCycles 0 1)).toLinearMap.toAddMonoidHom
    Function.Injective ΦZ ∧
    (∀ z : cocycles T 1, (3 : ℕ) • z = 0) ∧
    (∀ y : cocycles X 1, (3 : ℕ) • y = 0 → ∃ z : cocycles T 1, ΦZ z = y) ∧
    (∀ b : (homogeneousCochains T).X 0, ΦZ (dT b) = dX (Φ0 b)) := by
  let T := threeTorsionTopRep X
  let u := threeTorsionIncl X
  let CT := homogeneousCochains T
  let CX := homogeneousCochains X
  let cmap := ContinuousCohomology.cochainsMap (ContinuousMonoidHom.id G) (X := T) u
  let ΦZ := (ContinuousCohomology.cocyclesMap (ContinuousMonoidHom.id G) (X := T) u 1).hom.toAddMonoidHom
  let Φ0 := (cmap.f 0).hom.toAddMonoidHom
  let Φ1 := (cmap.f 1).hom.toAddMonoidHom
  let Φ2 := (cmap.f 2).hom.toAddMonoidHom
  let dT := (ConcreteCategory.hom (CT.toCycles 0 1)).toLinearMap.toAddMonoidHom
  let dX := (ConcreteCategory.hom (CX.toCycles 0 1)).toLinearMap.toAddMonoidHom
  obtain ⟨hiT_inj, hiT_surj⟩ := iCycles_one_injective_and_range T
  obtain ⟨hiX_inj, _⟩ := iCycles_one_injective_and_range X
  obtain ⟨hΦ1_inj, hΦ1_tor, hΦ1_surj⟩ := cochainsMap_threeTorsion_props X 1
  obtain ⟨hΦ2_inj, _, _⟩ := cochainsMap_threeTorsion_props X 2
  have hcomm_i : ∀ z : CT.cycles 1, (CX.iCycles 1).hom (ΦZ z) = Φ1 ((CT.iCycles 1).hom z) := fun z ↦
    congrArg (fun m : CT.cycles 1 ⟶ CX.X 1 ↦ m.hom z) (HomologicalComplex.cyclesMap_i cmap 1)
  have hcomm_d12 : ∀ y : CT.X 1, Φ2 ((CT.d 1 2).hom y) = (CX.d 1 2).hom (Φ1 y) := fun y ↦
    (congrArg (fun m : CT.X 1 ⟶ CX.X 2 ↦ m.hom y) (cmap.comm 1 2)).symm
  have hcomm_d01 : ∀ b : CT.X 0, Φ1 ((CT.d 0 1).hom b) = (CX.d 0 1).hom (Φ0 b) := fun b ↦
    (congrArg (fun m : CT.X 0 ⟶ CX.X 1 ↦ m.hom b) (cmap.comm 0 1)).symm
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro z₁ z₂ h
    apply hiT_inj
    apply hΦ1_inj
    rw [← hcomm_i z₁, ← hcomm_i z₂, h]
  · intro z
    apply hiT_inj
    rw [map_nsmul, map_zero]
    exact hΦ1_tor ((CT.iCycles 1).hom z)
  · intro y hy
    have hy1 : (3 : ℕ) • ((CX.iCycles 1).hom y) = 0 := by
      rw [← map_nsmul, hy, map_zero]
    obtain ⟨w, hw⟩ := hΦ1_surj ((CX.iCycles 1).hom y) hy1
    have hdT_w : (CT.d 1 2).hom w = 0 := by
      apply hΦ2_inj
      rw [map_zero, hcomm_d12 w, hw]
      exact congrArg (fun m : CX.cycles 1 ⟶ CX.X 2 ↦ m.hom y) (CX.iCycles_d 1 2)
    obtain ⟨z, hz⟩ := hiT_surj w hdT_w
    refine ⟨z, hiX_inj ?_⟩
    rw [hcomm_i z, hz, hw]
  · intro b
    apply hiX_inj
    have hT01 : (CT.iCycles 1).hom (dT b) = (CT.d 0 1).hom b :=
      congrArg (fun m : CT.X 0 ⟶ CT.X 1 ↦ m.hom b) (CT.toCycles_i 0 1)
    have hX01 : (CX.iCycles 1).hom (dX (Φ0 b)) = (CX.d 0 1).hom (Φ0 b) :=
      congrArg (fun m : CX.X 0 ⟶ CX.X 1 ↦ m.hom (Φ0 b)) (CX.toCycles_i 0 1)
    rw [hcomm_i (dT b), hT01, hcomm_d01 b, hX01]

end ThreeTorsionTopRep

/- ## Section 3: Continuous Galois cohomology identifications for `E.galoisRepresentation` -/

section GaloisCohomology

open WeierstrassCurve WeierstrassCurve.Affine
open scoped Classical Pointwise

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

/-- Evaluation at `1` identifies `0`-cochains of `E.galoisRepresentation` with `E(K̄)`. -/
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
  have hi_inj := (iCycles_one_injective_and_range X).1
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

/- ## Section 4: Pure abelian-group Kummer 3-descent exact sequence -/

section KummerExact

private lemma kummer_three_selmer_exact
    {AT YT HT AX YX HX G : Type*}
    [AddCommGroup AT] [AddCommGroup YT] [AddCommGroup HT]
    [AddCommGroup AX] [AddCommGroup YX] [AddCommGroup HX] [AddCommGroup G]
    (dT : AT →+ YT) (πT : YT →+ HT)
    (dX : AX →+ YX) (πX : YX →+ HX)
    (Φ0 : AT →+ AX) (ΦZ : YT →+ YX) (f : HT →+ HX)
    (Sha : AddSubgroup HX)
    (hπT_surj : Function.Surjective πT) (hπT_ker : πT.ker = dT.range)
    (hπX_surj : Function.Surjective πX) (hπX_ker : πX.ker = dX.range)
    (hΦ0_tor : ∀ a : AT, (3 : ℕ) • a = 0)
    (hΦ0_surj : ∀ a : AX, (3 : ℕ) • a = 0 → ∃ b : AT, Φ0 b = a)
    (hΦZ_inj : Function.Injective ΦZ)
    (hΦZ_tor : ∀ z : YT, (3 : ℕ) • z = 0)
    (hΦZ_surj : ∀ y : YX, (3 : ℕ) • y = 0 → ∃ z : YT, ΦZ z = y)
    (hcomm_d : ∀ b : AT, ΦZ (dT b) = dX (Φ0 b))
    (hcomm_π : ∀ z : YT, f (πT z) = πX (ΦZ z))
    (h3AX_surj : Function.Surjective (nsmulAddMonoidHom (α := AX) 3))
    (eK : dX.ker ≃+ G) :
    let S := Sha.comap f
    let Q := G ⧸ (nsmulAddMonoidHom (α := G) 3).range
    let Z := (nsmulAddMonoidHom (α := Sha) 3).ker
    ∃ (i : Q →+ S) (p : S →+ Z),
      Function.Injective i ∧ Function.Surjective p ∧
      i.range = p.ker ∧ ∀ x : S, (p x).val.val = f x.val := by
  intro S Q Z
  -- Every element of `HT` is `3`-torsion
  have hHT_tor : ∀ h : HT, (3 : ℕ) • h = 0 := by
    intro h
    obtain ⟨z, rfl⟩ := hπT_surj h
    rw [← map_nsmul, hΦZ_tor z, map_zero]
  -- Map `p : S →+ Z`
  let p : S →+ Z :=
    { toFun := fun x ↦ ⟨⟨f x.1, x.2⟩, by
        apply Subtype.ext
        change (3 : ℕ) • f x.1 = 0
        rw [← map_nsmul, hHT_tor x.1, map_zero]⟩
      map_zero' := by ext : 2; simp
      map_add' := fun _ _ ↦ by ext : 2; simp }
  have hp_val : ∀ x : S, (p x).val.val = f x.val := fun _ ↦ rfl
  have hp_surj : Function.Surjective p := by
    rintro ⟨⟨h, hh⟩, h3h⟩
    have h3h' : (3 : ℕ) • h = 0 := congrArg Subtype.val h3h
    obtain ⟨y, rfl⟩ := hπX_surj h
    have h3y_ker : (3 : ℕ) • y ∈ πX.ker := by
      rw [AddMonoidHom.mem_ker, map_nsmul]
      exact h3h'
    rw [hπX_ker] at h3y_ker
    obtain ⟨a, ha⟩ := h3y_ker
    obtain ⟨a', ha'⟩ := h3AX_surj a
    have hy' : (3 : ℕ) • (y - dX a') = 0 := by
      rw [smul_sub, ← map_nsmul, show (3 : ℕ) • a' = a from ha', ha, sub_self]
    obtain ⟨z, hz⟩ := hΦZ_surj (y - dX a') hy'
    have hfz : f (πT z) = πX y := by
      rw [hcomm_π z, hz, map_sub]
      have hda : πX (dX a') = 0 := by
        rw [← AddMonoidHom.mem_ker, hπX_ker]; exact ⟨a', rfl⟩
      rw [hda, sub_zero]
    have hmem : πT z ∈ S := by
      change f (πT z) ∈ Sha
      rwa [hfz]
    refine ⟨⟨πT z, hmem⟩, ?_⟩
    ext : 2
    exact hfz
  -- Helper: unique lift of `dX a` into `YT` when `dX (3 • a) = 0`
  have hlift (a : AX) (ha : dX ((3 : ℕ) • a) = 0) : ∃ z : YT, ΦZ z = dX a := by
    apply hΦZ_surj (dX a)
    rw [← map_nsmul]
    exact ha
  have hπT_indep (a₁ a₂ : AX) (h₁ : dX ((3 : ℕ) • a₁) = 0) (h₂ : dX ((3 : ℕ) • a₂) = 0)
      (heq : (3 : ℕ) • a₁ = (3 : ℕ) • a₂) (z₁ z₂ : YT)
      (hz₁ : ΦZ z₁ = dX a₁) (hz₂ : ΦZ z₂ = dX a₂) :
      πT z₁ = πT z₂ := by
    have h3diff : (3 : ℕ) • (a₁ - a₂) = 0 := by rw [smul_sub, heq, sub_self]
    obtain ⟨b, hb⟩ := hΦ0_surj (a₁ - a₂) h3diff
    have hz_eq : z₁ - z₂ = dT b := by
      apply hΦZ_inj
      rw [map_sub, hz₁, hz₂, hcomm_d b, hb, map_sub]
    rw [← sub_eq_zero, ← map_sub, hz_eq, ← AddMonoidHom.mem_ker, hπT_ker]
    exact ⟨b, rfl⟩
  let mkS (a : AX) (ha : dX ((3 : ℕ) • a) = 0) : S :=
    let z := (hlift a ha).choose
    ⟨πT z, by
      change f (πT z) ∈ Sha
      rw [hcomm_π z, (hlift a ha).choose_spec]
      have h0 : πX (dX a) = 0 := by
        rw [← AddMonoidHom.mem_ker, hπX_ker]; exact ⟨a, rfl⟩
      rw [h0]
      exact Sha.zero_mem⟩
  have hmkS_eq (a : AX) (ha : dX ((3 : ℕ) • a) = 0) (z : YT) (hz : ΦZ z = dX a) :
      (mkS a ha).1 = πT z := by
    change πT (hlift a ha).choose = πT z
    exact congrArg πT (hΦZ_inj ((hlift a ha).choose_spec.trans hz.symm))
  -- Connecting homomorphism `δ : dX.ker →+ S`
  let δ : dX.ker →+ S :=
    { toFun := fun k ↦
        let a := (h3AX_surj k.1).choose
        have ha : (3 : ℕ) • a = k.1 := (h3AX_surj k.1).choose_spec
        mkS a (by rw [ha]; exact k.2)
      map_zero' := by
        apply Subtype.ext
        let a0 := (h3AX_surj (0 : AX)).choose
        have ha0 : (3 : ℕ) • a0 = 0 := (h3AX_surj (0 : AX)).choose_spec
        have hda0 : dX ((3 : ℕ) • a0) = 0 := by rw [ha0]; exact map_zero dX
        have hz0 : ΦZ 0 = dX 0 := by simp
        exact hπT_indep a0 0 hda0 (by simp) (by simpa using ha0)
          (hlift a0 hda0).choose 0 (hlift a0 hda0).choose_spec hz0 |>.trans (map_zero πT)
      map_add' := fun k₁ k₂ ↦ by
        apply Subtype.ext
        let a₁ := (h3AX_surj k₁.1).choose
        let a₂ := (h3AX_surj k₂.1).choose
        let a₁₂ := (h3AX_surj (k₁ + k₂).1).choose
        have ha₁ : (3 : ℕ) • a₁ = k₁.1 := (h3AX_surj k₁.1).choose_spec
        have ha₂ : (3 : ℕ) • a₂ = k₂.1 := (h3AX_surj k₂.1).choose_spec
        have ha₁₂ : (3 : ℕ) • a₁₂ = (k₁ + k₂).1 := (h3AX_surj (k₁ + k₂).1).choose_spec
        have hda₁ : dX ((3 : ℕ) • a₁) = 0 := by rw [ha₁]; exact k₁.2
        have hda₂ : dX ((3 : ℕ) • a₂) = 0 := by rw [ha₂]; exact k₂.2
        have hda₁₂ : dX ((3 : ℕ) • a₁₂) = 0 := by rw [ha₁₂]; exact (k₁ + k₂).2
        have hsum : (3 : ℕ) • (a₁ + a₂) = (k₁ + k₂).1 := by rw [smul_add, ha₁, ha₂]; rfl
        have hdsum : dX ((3 : ℕ) • (a₁ + a₂)) = 0 := by rw [hsum]; exact (k₁ + k₂).2
        let z₁ := (hlift a₁ hda₁).choose
        let z₂ := (hlift a₂ hda₂).choose
        let z₁₂ := (hlift a₁₂ hda₁₂).choose
        have hz_add : ΦZ (z₁ + z₂) = dX (a₁ + a₂) := by
          rw [map_add, map_add, (hlift a₁ hda₁).choose_spec, (hlift a₂ hda₂).choose_spec]
        change πT z₁₂ = πT z₁ + πT z₂
        rw [← map_add]
        exact hπT_indep a₁₂ (a₁ + a₂) hda₁₂ hdsum
          (ha₁₂.trans hsum.symm) z₁₂ (z₁ + z₂) (hlift a₁₂ hda₁₂).choose_spec hz_add }
  have hδ_apply (k : dX.ker) (a : AX) (ha : (3 : ℕ) • a = k.1) (z : YT) (hz : ΦZ z = dX a) :
      (δ k).1 = πT z := by
    let a₀ := (h3AX_surj k.1).choose
    have ha₀ : (3 : ℕ) • a₀ = k.1 := (h3AX_surj k.1).choose_spec
    have hda₀ : dX ((3 : ℕ) • a₀) = 0 := by rw [ha₀]; exact k.2
    exact hπT_indep a₀ a hda₀ (by rw [ha]; exact k.2)
      (ha₀.trans ha.symm) (hlift a₀ hda₀).choose z (hlift a₀ hda₀).choose_spec hz
  have hδ_range : δ.range = p.ker := by
    ext x
    constructor
    · rintro ⟨k, rfl⟩
      rw [AddMonoidHom.mem_ker]
      ext : 2
      change f (δ k).1 = 0
      obtain ⟨a, ha⟩ := h3AX_surj k.1
      have ha' : (3 : ℕ) • a = k.1 := ha
      obtain ⟨z, hz⟩ := hlift a (by rw [ha']; exact k.2)
      rw [hδ_apply k a ha' z hz, hcomm_π z, hz, ← AddMonoidHom.mem_ker, hπX_ker]
      exact ⟨a, rfl⟩
    · intro hx
      have hfx : f x.1 = 0 := congrArg (fun t : Z ↦ t.1.1) hx
      obtain ⟨z, hz⟩ := hπT_surj x.1
      have hπX0 : πX (ΦZ z) = 0 := by rw [← hcomm_π z, hz, hfx]
      have hΦZ_ran : ΦZ z ∈ dX.range := by
        rw [← hπX_ker, AddMonoidHom.mem_ker]; exact hπX0
      obtain ⟨a, ha⟩ := hΦZ_ran
      have hd3a : dX ((3 : ℕ) • a) = 0 := by
        rw [map_nsmul, ha, ← map_nsmul, hΦZ_tor z, map_zero]
      refine ⟨⟨(3 : ℕ) • a, hd3a⟩, Subtype.ext ?_⟩
      exact (hδ_apply ⟨(3 : ℕ) • a, hd3a⟩ a rfl z ha.symm).trans hz
  have hδ_ker : δ.ker = (nsmulAddMonoidHom (α := dX.ker) 3).range := by
    ext k
    obtain ⟨a, ha⟩ := h3AX_surj k.1
    have ha' : (3 : ℕ) • a = k.1 := ha
    obtain ⟨z, hz⟩ := hlift a (by rw [ha']; exact k.2)
    rw [AddMonoidHom.mem_ker]
    constructor
    · intro h0
      have hπz : πT z = 0 := by
        rw [← hδ_apply k a ha' z hz, h0]; rfl
      have hz_ran : z ∈ dT.range := by
        rw [← hπT_ker, AddMonoidHom.mem_ker]; exact hπz
      obtain ⟨b, rfl⟩ := hz_ran
      have hdc : dX (a - Φ0 b) = 0 := by
        rw [map_sub, ← hcomm_d b, hz, sub_self]
      refine ⟨⟨a - Φ0 b, hdc⟩, Subtype.ext ?_⟩
      change (3 : ℕ) • (a - Φ0 b) = k.1
      rw [smul_sub, ha', ← map_nsmul, hΦ0_tor b, map_zero, sub_zero]
    · rintro ⟨c, hc⟩
      have h3c : (3 : ℕ) • c.1 = k.1 := congrArg Subtype.val hc
      apply Subtype.ext
      change (δ k).1 = 0
      have hzc : ΦZ 0 = dX c.1 := by rw [map_zero]; exact c.2.symm
      rw [hδ_apply k c.1 h3c 0 hzc, map_zero]
  -- Transfer `δ` along `eK : dX.ker ≃+ G` and descend to `Q = G ⧸ 3 G`
  let δG : G →+ S := δ.comp eK.symm.toAddMonoidHom
  have hδG_ker : δG.ker = (nsmulAddMonoidHom (α := G) 3).range := by
    ext g
    rw [AddMonoidHom.mem_ker]
    change δ (eK.symm g) = 0 ↔ g ∈ (nsmulAddMonoidHom (α := G) 3).range
    rw [← AddMonoidHom.mem_ker, hδ_ker]
    simp only [AddMonoidHom.mem_range, nsmulAddMonoidHom_apply]
    constructor
    · rintro ⟨c, hc⟩
      refine ⟨eK c, ?_⟩
      rw [← map_nsmul, hc, AddEquiv.apply_symm_apply]
    · rintro ⟨g', rfl⟩
      exact ⟨eK.symm g', by rw [← map_nsmul]⟩
  have hδG_range : δG.range = p.ker := by
    rw [← hδ_range]
    ext s
    simp only [AddMonoidHom.mem_range, δG, AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom]
    constructor
    · rintro ⟨g, rfl⟩; exact ⟨eK.symm g, rfl⟩
    · rintro ⟨k, rfl⟩; exact ⟨eK k, by simp⟩
  let i : Q →+ S := QuotientAddGroup.lift (nsmulAddMonoidHom (α := G) 3).range δG (le_of_eq hδG_ker.symm)
  have hi_inj : Function.Injective i := by
    rw [← AddMonoidHom.ker_eq_bot_iff, eq_bot_iff]
    intro q hq
    obtain ⟨g, rfl⟩ := QuotientAddGroup.mk'_surjective _ q
    have hg : g ∈ δG.ker := hq
    rw [hδG_ker] at hg
    change QuotientAddGroup.mk' (nsmulAddMonoidHom (α := G) 3).range g = 0
    rw [QuotientAddGroup.mk'_apply, QuotientAddGroup.eq_zero_iff]
    exact hg
  have hi_range : i.range = p.ker := by
    rw [← hδG_range]
    ext s
    simp only [AddMonoidHom.mem_range]
    constructor
    · rintro ⟨q, rfl⟩
      obtain ⟨g, rfl⟩ := QuotientAddGroup.mk'_surjective _ q
      exact ⟨g, rfl⟩
    · rintro ⟨g, rfl⟩
      exact ⟨QuotientAddGroup.mk' _ g, rfl⟩
  exact ⟨i, p, hi_inj, hp_surj, hi_range, hp_val⟩

end KummerExact

end OMA.R3H3R3H2R1H2R2H1

theorem OMA.solution : OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H3_R3_H2_R1_H2_R2.H1 := by
  intro K _ _ _ E _
  let X := E.galoisRepresentation
  let T := OMA.R3H3R3H2R1H2R2H1.threeTorsionTopRep X
  let u := OMA.R3H3R3H2R1H2R2H1.threeTorsionIncl X
  refine ⟨T, u, OMA.R3H3R3H2R1H2R2H1.threeTorsionIncl_injective X,
    OMA.R3H3R3H2R1H2R2H1.threeTorsionIncl_range X, ?_⟩
  let CT := TopRep.homogeneousCochains T
  let CX := TopRep.homogeneousCochains X
  let dT := (CategoryTheory.ConcreteCategory.hom (CT.toCycles 0 1)).toLinearMap.toAddMonoidHom
  let πT := (CategoryTheory.ConcreteCategory.hom (ContinuousCohomology.π T 1)).toLinearMap.toAddMonoidHom
  let dX := (CategoryTheory.ConcreteCategory.hom (CX.toCycles 0 1)).toLinearMap.toAddMonoidHom
  let πX := (CategoryTheory.ConcreteCategory.hom (ContinuousCohomology.π X 1)).toLinearMap.toAddMonoidHom
  let Φ0 := ((ContinuousCohomology.cochainsMap (ContinuousMonoidHom.id (Field.absoluteGaloisGroup K)) (X := T) u).f 0).hom.toAddMonoidHom
  let ΦZ := (ContinuousCohomology.cocyclesMap (ContinuousMonoidHom.id (Field.absoluteGaloisGroup K)) (X := T) u 1).hom.toAddMonoidHom
  let f := (ContinuousCohomology.map (ContinuousMonoidHom.id (Field.absoluteGaloisGroup K)) (X := T) u 1).hom.toAddMonoidHom
  obtain ⟨hπT_surj, hπT_ker⟩ := OMA.R3H3R3H2R1H2R2H1.pi_one_surjective_and_ker T
  obtain ⟨hπX_surj, hπX_ker⟩ := OMA.R3H3R3H2R1H2R2H1.pi_one_surjective_and_ker X
  obtain ⟨_, hΦ0_tor, hΦ0_surj⟩ := OMA.R3H3R3H2R1H2R2H1.cochainsMap_threeTorsion_props X 0
  obtain ⟨hΦZ_inj, hΦZ_tor, hΦZ_surj, hcomm_d⟩ := OMA.R3H3R3H2R1H2R2H1.cocyclesMap_threeTorsion_props X
  have hcomm_π : ∀ z : ContinuousCohomology.cocycles T 1, f (πT z) = πX (ΦZ z) := fun z ↦
    congrArg (fun m : ContinuousCohomology.cocycles T 1 ⟶ continuousCohomology 1 X ↦ m.hom z)
      (ContinuousCohomology.π_map (ContinuousMonoidHom.id (Field.absoluteGaloisGroup K)) (X := T) u 1)
  exact OMA.R3H3R3H2R1H2R2H1.kummer_three_selmer_exact dT πT dX πX Φ0 ΦZ f E.tateShafarevich
    hπT_surj hπT_ker hπX_surj hπX_ker hΦ0_tor hΦ0_surj hΦZ_inj hΦZ_tor hΦZ_surj
    hcomm_d hcomm_π (OMA.R3H3R3H2R1H2R2H1.nsmul_three_surjective_cochain0 E)
    (OMA.R3H3R3H2R1H2R2H1.kerDEquiv E)
