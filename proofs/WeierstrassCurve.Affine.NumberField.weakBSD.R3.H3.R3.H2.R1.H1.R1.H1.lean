import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H3_R3_H2_R1_H1_R1
import Mathlib

-- Step WeierstrassCurve.Affine.NumberField.weakBSD.R3.H3.R3.H2.R1.H1.R1.H1: hypothesis H1 of reduction WeierstrassCurve.Affine.NumberField.weakBSD.R3.H3.R3.H2.R1.H1.R1
-- Credit: @granaria

/-
# Exact 3-descent cardinality identity for elliptic curves over number fields

This file proves `OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H3_R3_H2_R1_H1_R1.H1`
unconditionally for every elliptic curve `E` over a number field `K`:

1. **Section 1** (`finite_torsion_point`): Finiteness of `Submodule.torsion ℤ E.Point` via the
   Néron–Tate canonical height and the Northcott property (reusing the height construction from
   `@granaria`'s PR `#255817`).
2. **Section 2** (`nsmul_three_surjective_algClosed`): Surjectivity of multiplication by `3` on
   `E(K̄)` for any elliptic curve over an algebraically closed field of characteristic `0`, via
   reduction to short Weierstrass form and an explicit degree-9 polynomial root with a Bézout
   resultant certificate `U·N + V·ψ₃ = 64(4a³ + 27b²)²`.
3. **Section 3** (`cochain0Equiv`, `kerDEquiv`, `f_surjective_and_ker`): Identification of
   `C⁰(G_K, E(K̄)) ≃+ E(K̄)`, `ker(d⁰) ≃+ E(K)` (using the Krull topology and infinite Galois
   theory), and exactness `im(d⁰) = ker(π¹)` with `π¹` surjective in `TopModuleCat ℤ`.
4. **Section 4** (`kummer_three_selmer_card`, `OMA.solution`): Pure abelian-group Kummer
   3-descent cardinality identity (valid unconditionally for both finite and infinite quotients)
   combined with `|T/3T| = |T[3]| = |E(K)[3]|` for finite `T = E(K)_tors`.
-/

namespace OMA.R3H3R3H2R1H1R1H1

open Filter CategoryTheory Limits ContinuousCohomology TopRep
open scoped Topology BigOperators

/- ## Section 1: Finiteness of `Submodule.torsion ℤ E.Point` via Néron–Tate heights

Adapted from `@granaria`'s height formalization (PR `#255817`). -/

section TorsionFinite

open WeierstrassCurve WeierstrassCurve.Affine WeierstrassCurve.Affine.Point MvPolynomial

section AddSubMap

variable {K : Type*} [Field K] (W : WeierstrassCurve.Affine K)

private lemma eval_addSubMap_zero (v : Fin 3 → K) :
    (W.addSubMap 0).eval v =
      v 0 ^ 2 - W.b₄ * v 0 * v 2 - W.b₆ * v 1 * v 2 - W.b₈ * v 2 ^ 2 := by
  simp [addSubMap]

private lemma eval_addSubMap_one (v : Fin 3 → K) :
    (W.addSubMap 1).eval v =
      2 * v 1 * v 0 + W.b₂ * v 0 * v 2 + W.b₄ * v 1 * v 2 + W.b₆ * v 2 ^ 2 := by
  simp [addSubMap]

private lemma eval_addSubMap_two (v : Fin 3 → K) :
    (W.addSubMap 2).eval v = v 1 ^ 2 - 4 * v 0 * v 2 := by
  simp [addSubMap]

variable [DecidableEq K]

private lemma addSubMap_sym2x_self [W.IsElliptic] {x₁ y₁ : K} (h₁ : W.Nonsingular x₁ y₁) :
    ∃ c : K, c ≠ 0 ∧
      (fun i : Fin 3 ↦ (W.addSubMap i).eval ((Point.some x₁ y₁ h₁).sym2x (Point.some x₁ y₁ h₁))) =
        c • (Point.some x₁ y₁ h₁ + Point.some x₁ y₁ h₁).sym2x
              (Point.some x₁ y₁ h₁ - Point.some x₁ y₁ h₁) := by
  have heq : y₁ ^ 2 + W.a₁ * x₁ * y₁ + W.a₃ * y₁ -
      (x₁ ^ 3 + W.a₂ * x₁ ^ 2 + W.a₄ * x₁ + W.a₆) = 0 :=
    sub_eq_zero.mpr ((W.equation_iff x₁ y₁).mp h₁.1)
  rw [sub_self]
  by_cases hy : y₁ = W.negY x₁ y₁
  · have hsum : Point.some x₁ y₁ h₁ + Point.some x₁ y₁ h₁ = 0 := Point.add_self_of_Y_eq hy
    have hM : 2 * y₁ + W.a₁ * x₁ + W.a₃ = 0 := by
      have hy' : y₁ = -y₁ - W.a₁ * x₁ - W.a₃ := hy
      linear_combination hy'
    have h1 : (W.addSubMap 1).eval ((Point.some x₁ y₁ h₁).sym2x (Point.some x₁ y₁ h₁)) = 0 := by
      rw [sym2x_some_some, eval_addSubMap_one]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      rw [WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆]
      linear_combination (2 * y₁ + W.a₁ * x₁ + W.a₃) * hM - 4 * heq
    have h2 : (W.addSubMap 2).eval ((Point.some x₁ y₁ h₁).sym2x (Point.some x₁ y₁ h₁)) = 0 := by
      rw [sym2x_some_some, eval_addSubMap_two]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      ring
    have hne : (fun i : Fin 3 ↦
        (W.addSubMap i).eval ((Point.some x₁ y₁ h₁).sym2x (Point.some x₁ y₁ h₁))) ≠ 0 :=
      W.addSubMap_ne_zero (sym2x_ne_zero _ _)
    have h0 : (W.addSubMap 0).eval ((Point.some x₁ y₁ h₁).sym2x (Point.some x₁ y₁ h₁)) ≠ 0 := by
      intro hz
      apply hne
      ext i
      fin_cases i
      · exact hz
      · exact h1
      · exact h2
    refine ⟨(W.addSubMap 0).eval ((Point.some x₁ y₁ h₁).sym2x (Point.some x₁ y₁ h₁)), h0, ?_⟩
    rw [hsum, sym2x_zero_zero]
    ext i
    fin_cases i
    · dsimp only [Fin.zero_eta, Fin.isValue, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero]
      rw [mul_one]
    · dsimp only [Fin.mk_one, Fin.isValue, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_one,
        Matrix.cons_val_zero]
      rw [mul_zero]
      exact h1
    · dsimp only [Fin.reduceFinMk, Fin.isValue, Pi.smul_apply, smul_eq_mul, Matrix.cons_val]
      rw [mul_zero]
      exact h2
  · have hsum : Point.some x₁ y₁ h₁ + Point.some x₁ y₁ h₁ =
        Point.some _ _ (nonsingular_add h₁ h₁ fun hxy ↦ hy hxy.2) := Point.add_self_of_Y_ne hy
    have hM : y₁ - W.negY x₁ y₁ ≠ 0 := sub_ne_zero.mpr hy
    have hM_eq : y₁ - W.negY x₁ y₁ = 2 * y₁ + W.a₁ * x₁ + W.a₃ := by
      rw [WeierstrassCurve.Affine.negY]; ring
    refine ⟨(y₁ - W.negY x₁ y₁) ^ 2, pow_ne_zero 2 hM, ?_⟩
    rw [hsum, sym2x_some_zero]
    ext i
    fin_cases i
    · dsimp only [Fin.zero_eta, Fin.isValue, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero]
      rw [sym2x_some_some, eval_addSubMap_zero]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        WeierstrassCurve.Affine.addX, slope_of_Y_ne rfl hy]
      rw [WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈]
      field_simp [hM]
      rw [hM_eq]
      linear_combination (W.a₁ ^ 2 + 4 * W.a₂ + 8 * x₁) * heq
    · dsimp only [Fin.mk_one, Fin.isValue, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_one,
        Matrix.cons_val_zero]
      rw [sym2x_some_some, eval_addSubMap_one]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, mul_one]
      rw [WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆, hM_eq]
      linear_combination -4 * heq
    · dsimp only [Fin.reduceFinMk, Fin.isValue, Pi.smul_apply, smul_eq_mul, Matrix.cons_val]
      rw [sym2x_some_some, eval_addSubMap_two]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, mul_zero]
      ring

private lemma addSubMap_sym2x_ne {x₁ y₁ x₂ y₂ : K}
    (h₁ : W.Nonsingular x₁ y₁) (h₂ : W.Nonsingular x₂ y₂) (hx : x₁ ≠ x₂) :
    ∃ c : K, c ≠ 0 ∧
      (fun i : Fin 3 ↦ (W.addSubMap i).eval ((Point.some x₁ y₁ h₁).sym2x (Point.some x₂ y₂ h₂))) =
        c • (Point.some x₁ y₁ h₁ + Point.some x₂ y₂ h₂).sym2x
              (Point.some x₁ y₁ h₁ - Point.some x₂ y₂ h₂) := by
  have heq₁ : y₁ ^ 2 + W.a₁ * x₁ * y₁ + W.a₃ * y₁ -
      (x₁ ^ 3 + W.a₂ * x₁ ^ 2 + W.a₄ * x₁ + W.a₆) = 0 :=
    sub_eq_zero.mpr ((W.equation_iff x₁ y₁).mp h₁.1)
  have heq₂ : y₂ ^ 2 + W.a₁ * x₂ * y₂ + W.a₃ * y₂ -
      (x₂ ^ 3 + W.a₂ * x₂ ^ 2 + W.a₄ * x₂ + W.a₆) = 0 :=
    sub_eq_zero.mpr ((W.equation_iff x₂ y₂).mp h₂.1)
  have hD : x₁ - x₂ ≠ 0 := sub_ne_zero.mpr hx
  have hadd : Point.some x₁ y₁ h₁ + Point.some x₂ y₂ h₂ =
      Point.some _ _ (nonsingular_add h₁ h₂ fun hxy ↦ hx hxy.1) := Point.add_of_X_ne hx
  have hsub : Point.some x₁ y₁ h₁ - Point.some x₂ y₂ h₂ =
      Point.some _ _ (nonsingular_add h₁ ((W.nonsingular_neg x₂ y₂).mpr h₂) fun hxy ↦ hx hxy.1) := by
    rw [sub_eq_add_neg, neg_some, Point.add_of_X_ne hx]
  refine ⟨(x₁ - x₂) ^ 2, pow_ne_zero 2 hD, ?_⟩
  rw [hadd, hsub, sym2x_some_some, sym2x_some_some]
  ext i
  fin_cases i
  · dsimp only [Fin.zero_eta, Fin.isValue, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero]
    rw [eval_addSubMap_zero]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      WeierstrassCurve.Affine.addX, slope_of_X_ne hx, WeierstrassCurve.Affine.negY]
    rw [WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈]
    field_simp [hD]
    linear_combination
      (-W.a₁ ^ 2 * x₁ * x₂ + W.a₁ ^ 2 * x₂ ^ 2 - W.a₁ * W.a₃ * x₁ + W.a₁ * W.a₃ * x₂
        - W.a₁ * x₁ * y₁ + 2 * W.a₁ * x₂ * y₂ + W.a₂ * x₁ ^ 2 - 4 * W.a₂ * x₁ * x₂
        + 2 * W.a₂ * x₂ ^ 2 - W.a₃ * y₁ + 2 * W.a₃ * y₂ - W.a₄ * x₁ - W.a₆ + x₁ ^ 3
        - 2 * x₁ ^ 2 * x₂ - 2 * x₁ * x₂ ^ 2 + 2 * x₂ ^ 3 - y₁ ^ 2 + 2 * y₂ ^ 2) * heq₁ +
      (W.a₁ ^ 2 * x₁ ^ 2 - W.a₁ ^ 2 * x₁ * x₂ + W.a₁ * W.a₃ * x₁ - W.a₁ * W.a₃ * x₂
        - W.a₁ * x₂ * y₂ + 4 * W.a₂ * x₁ ^ 2 - 4 * W.a₂ * x₁ * x₂ + W.a₂ * x₂ ^ 2
        - W.a₃ * y₂ + 2 * W.a₄ * x₁ - W.a₄ * x₂ + W.a₆ + 4 * x₁ ^ 3 - 2 * x₁ ^ 2 * x₂
        - 2 * x₁ * x₂ ^ 2 + x₂ ^ 3 - y₂ ^ 2) * heq₂
  · dsimp only [Fin.mk_one, Fin.isValue, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_one,
      Matrix.cons_val_zero]
    rw [eval_addSubMap_one]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      WeierstrassCurve.Affine.addX, slope_of_X_ne hx, WeierstrassCurve.Affine.negY]
    rw [WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆]
    field_simp [hD]
    linear_combination -2 * heq₁ - 2 * heq₂
  · dsimp only [Fin.reduceFinMk, Fin.isValue, Pi.smul_apply, smul_eq_mul, Matrix.cons_val]
    rw [eval_addSubMap_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, mul_one]
    ring

private lemma addSubMap_sym2x [W.IsElliptic] (P Q : W.Point) :
    ∃ c : K, c ≠ 0 ∧
      (fun i : Fin 3 ↦ (W.addSubMap i).eval (P.sym2x Q)) = c • (P + Q).sym2x (P - Q) := by
  rcases P with _ | ⟨x₁, y₁, h₁⟩
  · rcases Q with _ | ⟨x₂, y₂, h₂⟩
    · refine ⟨1, one_ne_zero, ?_⟩
      simp only [← zero_def, add_zero, sub_self, sym2x_zero_zero, one_smul]
      ext i
      fin_cases i
      · dsimp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero]
        rw [eval_addSubMap_zero]; simp
      · dsimp only [Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero]
        rw [eval_addSubMap_one]; simp
      · dsimp only [Fin.reduceFinMk, Fin.isValue, Matrix.cons_val]
        rw [eval_addSubMap_two]; simp
    · refine ⟨1, one_ne_zero, ?_⟩
      simp only [← zero_def, zero_add, zero_sub, sym2x_neg_right, sym2x_zero_some,
        sym2x_some_some, one_smul]
      ext i
      fin_cases i
      · dsimp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero]
        rw [eval_addSubMap_zero]; simp; ring
      · dsimp only [Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero]
        rw [eval_addSubMap_one]; simp; ring
      · dsimp only [Fin.reduceFinMk, Fin.isValue, Matrix.cons_val]
        rw [eval_addSubMap_two]; simp
  · rcases Q with _ | ⟨x₂, y₂, h₂⟩
    · refine ⟨1, one_ne_zero, ?_⟩
      simp only [← zero_def, add_zero, sub_zero, sym2x_some_zero, sym2x_some_some, one_smul]
      ext i
      fin_cases i
      · dsimp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero]
        rw [eval_addSubMap_zero]; simp; ring
      · dsimp only [Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero]
        rw [eval_addSubMap_one]; simp; ring
      · dsimp only [Fin.reduceFinMk, Fin.isValue, Matrix.cons_val]
        rw [eval_addSubMap_two]; simp
    · by_cases hx : x₁ = x₂
      · rcases (X_eq_iff (h₁ := h₁) (h₂ := h₂)).mp hx with hPQ | hPQ
        · rw [← hPQ]
          exact addSubMap_sym2x_self W h₁
        · have hQ : Point.some x₂ y₂ h₂ = -Point.some x₁ y₁ h₁ := by
            rw [hPQ, neg_neg]
          rw [hQ, sym2x_neg_right, add_neg_cancel, sub_neg_eq_add]
          simpa only [sub_self, sym2x_comm] using addSubMap_sym2x_self W h₁
      · exact addSubMap_sym2x_ne W h₁ h₂ hx

end AddSubMap

section Heights

open Height Height.AdmissibleAbsValues

variable {K : Type*} [Field K] [AdmissibleAbsValues K] {W : Affine K}

private noncomputable def naiveHeight' : W.Point → ℝ
  | .zero => 0
  | .some x .. => Height.logHeight₁ x

private lemma logHeight_xRep_eq_naiveHeight' (P : W.Point) :
    logHeight P.xRep = naiveHeight' P := by
  cases P with
  | zero =>
    change logHeight ![(1 : K), 0] = 0
    rw [logHeight_swap, ← logHeight₁_eq_logHeight, logHeight₁_zero]
  | some x y h =>
    exact (logHeight₁_eq_logHeight x).symm

private lemma iSup_fin2 (f : Fin 2 → ℝ) : (⨆ i, f i) = max (f 0) (f 1) := by
  apply eq_of_forall_ge_iff
  simp [ciSup_le_iff, Fin.forall_fin_two]

private lemma iSup_fin3 (f : Fin 3 → ℝ) :
    (⨆ i, f i) = max (f 0) (max (f 1) (f 2)) := by
  apply eq_of_forall_ge_iff
  simp [ciSup_le_iff, Fin.forall_fin_succ]

omit [AdmissibleAbsValues K] in
private lemma local_sym2x_cross (v : AbsoluteValue K ℝ) {a b c d : K} {M : ℝ}
    (hu : v a * v c ≤ M) (hw : v b * v d ≤ M) (hm : v (a * d + b * c) ≤ M) :
    v a * v d ≤ 2 * M ∧ (IsNonarchimedean v → v a * v d ≤ M) := by
  have hp : 0 ≤ v a * v d := mul_nonneg (v.nonneg _) (v.nonneg _)
  have hM : 0 ≤ M := (mul_nonneg (v.nonneg _) (v.nonneg _)).trans hu
  have hprod : (v a * v d) * (v b * v c) ≤ M * M := by
    calc
      _ = (v a * v c) * (v b * v d) := by ring
      _ ≤ _ := mul_le_mul hu hw (mul_nonneg (v.nonneg _) (v.nonneg _)) hM
  have he : a * d = (a * d + b * c) + -(b * c) := by ring
  have ht : v a * v d ≤ M + v b * v c := by
    calc
      _ = v (a * d) := (map_mul v _ _).symm
      _ ≤ v (a * d + b * c) + v (b * c) := by
        conv_lhs => rw [he]
        simpa using v.add_le (a * d + b * c) (-(b * c))
      _ ≤ _ := by
        rw [map_mul]
        gcongr
  constructor
  · have hs := mul_le_mul_of_nonneg_left ht hp
    nlinarith [sq_nonneg (v a * v d - M)]
  · intro hn
    by_contra! h
    have hq : v a * v d ≤ v b * v c := by
      have hh := hn (a * d + b * c) (-(b * c))
      rw [← he, map_mul, map_neg_eq_map, map_mul] at hh
      rcases le_max_iff.mp hh with hh | hh
      · exact False.elim (h.not_ge (hh.trans hm))
      · exact hh
    have hs := mul_le_mul_of_nonneg_left hq hp
    nlinarith [mul_pos (sub_pos.mpr h) (show 0 < v a * v d + M by linarith)]

omit [AdmissibleAbsValues K] in
private lemma local_sym2x (v : AbsoluteValue K ℝ) (P Q : W.Point) :
    let A := ⨆ i, v (P.xRep i)
    let B := ⨆ i, v (Q.xRep i)
    let M := ⨆ i, v (P.sym2x Q i)
    A * B ≤ 2 * M ∧ M ≤ 2 * (A * B) ∧ (IsNonarchimedean v → M = A * B) := by
  let a := P.xRep 0
  let b := P.xRep 1
  let c := Q.xRep 0
  let d := Q.xRep 1
  simp only [iSup_fin2, iSup_fin3, sym2x, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two]
  change let A := max (v a) (v b)
         let B := max (v c) (v d)
         let M := max (v (a * c)) (max (v (a * d + b * c)) (v (b * d)))
         A * B ≤ 2 * M ∧ M ≤ 2 * (A * B) ∧ (IsNonarchimedean v → M = A * B)
  intro A B M
  have bound (x y : K) (hx : v x ≤ A) (hy : v y ≤ B) : v (x * y) ≤ A * B := by
    rw [map_mul]
    exact mul_le_mul hx hy (v.nonneg _) ((v.nonneg _).trans hx)
  have hac := bound a c (le_max_left ..) (le_max_left ..)
  have had := bound a d (le_max_left ..) (le_max_right ..)
  have hbc := bound b c (le_max_right ..) (le_max_left ..)
  have hbd := bound b d (le_max_right ..) (le_max_right ..)
  have hAB : 0 ≤ A * B := (v.nonneg _).trans hac
  have hu : v (a * c) ≤ M := le_max_left ..
  have hw : v (b * d) ≤ M := (le_max_right _ _).trans (le_max_right _ _)
  have hm : v (a * d + b * c) ≤ M := (le_max_left _ _).trans (le_max_right _ _)
  have hM : 0 ≤ M := (v.nonneg _).trans hu
  have lower : A * B ≤ 2 * M ∧ (IsNonarchimedean v → A * B ≤ M) := by
    rcases le_total (v a) (v b) with hab | hab <;>
      rcases le_total (v c) (v d) with hcd | hcd
    · dsimp only [A, B]
      rw [max_eq_right hab, max_eq_right hcd, ← map_mul]
      exact ⟨by linarith, fun _ ↦ hw⟩
    · dsimp only [A, B]
      rw [max_eq_right hab, max_eq_left hcd]
      apply local_sym2x_cross v (a := b) (b := a) (c := d) (d := c)
      · simpa only [map_mul] using hw
      · simpa only [map_mul] using hu
      · simpa only [add_comm] using hm
    · dsimp only [A, B]
      rw [max_eq_left hab, max_eq_right hcd]
      exact local_sym2x_cross v (by simpa only [map_mul] using hu)
        (by simpa only [map_mul] using hw) hm
    · dsimp only [A, B]
      rw [max_eq_left hab, max_eq_left hcd, ← map_mul]
      exact ⟨by linarith, fun _ ↦ hu⟩
  refine ⟨lower.1, max_le (by linarith) (max_le ?_ (by linarith)), ?_⟩
  · linarith [v.add_le (a * d) (b * c)]
  · intro hn
    exact le_antisymm (max_le hac (max_le ((hn _ _).trans (max_le had hbc)) hbd)) (lower.2 hn)

private lemma abs_logHeight_sym2x_sub_add_le :
    ∃ C : ℝ, ∀ P Q : W.Point,
      |logHeight (P.sym2x Q) - (naiveHeight' P + naiveHeight' Q)| ≤ C := by
  refine ⟨(archAbsVal (K := K)).card * Real.log 2, fun P Q ↦ ?_⟩
  let A (v : AbsoluteValue K ℝ) := ⨆ i, v (P.xRep i)
  let B (v : AbsoluteValue K ℝ) := ⨆ i, v (Q.xRep i)
  let M (v : AbsoluteValue K ℝ) := ⨆ i, v (P.sym2x Q i)
  let places := archAbsVal (K := K)
  have hA (v : AbsoluteValue K ℝ) : 0 < A v := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp P.xRep_ne_zero
    exact (v.pos hi).trans_le (Finite.le_ciSup_of_le i le_rfl)
  have hB (v : AbsoluteValue K ℝ) : 0 < B v := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp Q.xRep_ne_zero
    exact (v.pos hi).trans_le (Finite.le_ciSup_of_le i le_rfl)
  have hM (v : AbsoluteValue K ℝ) : 0 < M v := by
    have h := (local_sym2x v P Q).1
    change A v * B v ≤ 2 * M v at h
    linarith [mul_pos (hA v) (hB v)]
  have hsA : (fun v : nonarchAbsVal (K := K) ↦ A v.val).HasFiniteMulSupport := by
    change (fun v : nonarchAbsVal (K := K) ↦ ⨆ i, v.val (P.xRep i)).HasFiniteMulSupport
    fun_prop (disch := exact P.xRep_ne_zero)
  have hsB : (fun v : nonarchAbsVal (K := K) ↦ B v.val).HasFiniteMulSupport := by
    change (fun v : nonarchAbsVal (K := K) ↦ ⨆ i, v.val (Q.xRep i)).HasFiniteMulSupport
    fun_prop (disch := exact Q.xRep_ne_zero)
  have hn : (∏ᶠ v : nonarchAbsVal (K := K), M v.val) =
      (∏ᶠ v : nonarchAbsVal (K := K), A v.val) *
      (∏ᶠ v : nonarchAbsVal (K := K), B v.val) := by
    rw [← finprod_mul_distrib hsA hsB]
    congr 1
    funext v
    exact (local_sym2x v.val P Q).2.2 (isNonarchimedean _ v.prop)
  let N := ∏ᶠ v : nonarchAbsVal (K := K), M v.val
  have hN : N ≠ 0 := finprod_ne_zero fun v ↦ (hM v.val).ne'
  have hlogs (v : AbsoluteValue K ℝ) :
      |Real.log (M v) - Real.log (A v * B v)| ≤ Real.log 2 := by
    have hl := (local_sym2x v P Q).1
    have hu := (local_sym2x v P Q).2.1
    change A v * B v ≤ 2 * M v at hl
    change M v ≤ 2 * (A v * B v) at hu
    have hl' := Real.log_le_log (mul_pos (hA v) (hB v)) hl
    have hu' := Real.log_le_log (hM v) hu
    rw [Real.log_mul (by norm_num) (hM v).ne'] at hl'
    rw [Real.log_mul (by norm_num) (mul_pos (hA v) (hB v)).ne'] at hu'
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  rw [← logHeight_xRep_eq_naiveHeight' P, ← logHeight_xRep_eq_naiveHeight' Q,
    logHeight_eq_log_mulHeight, logHeight_eq_log_mulHeight, logHeight_eq_log_mulHeight,
    ← Real.log_mul (mulHeight_pos P.xRep).ne' (mulHeight_pos Q.xRep).ne',
    mulHeight_eq (P.sym2x_ne_zero Q), mulHeight_eq P.xRep_ne_zero, mulHeight_eq Q.xRep_ne_zero]
  change |Real.log ((places.map M).prod * N) -
    Real.log (((places.map A).prod * (∏ᶠ v : nonarchAbsVal (K := K), A v.val)) *
      ((places.map B).prod * (∏ᶠ v : nonarchAbsVal (K := K), B v.val)))| ≤ _
  rw [mul_mul_mul_comm, ← hn, ← Multiset.prod_map_mul]
  change |Real.log ((places.map M).prod * N) -
    Real.log ((places.map fun v ↦ A v * B v).prod * N)| ≤ _
  have hm0 : ∀ x ∈ places.map M, x ≠ 0 := by
    intro x hx
    obtain ⟨v, _, rfl⟩ := Multiset.mem_map.mp hx
    exact (hM v).ne'
  have hab0 : ∀ x ∈ places.map (fun v ↦ A v * B v), x ≠ 0 := by
    intro x hx
    obtain ⟨v, _, rfl⟩ := Multiset.mem_map.mp hx
    exact (mul_pos (hA v) (hB v)).ne'
  rw [Real.log_mul (Multiset.prod_ne_zero (fun hz ↦ hm0 0 hz rfl)) hN,
    Real.log_mul (Multiset.prod_ne_zero (fun hz ↦ hab0 0 hz rfl)) hN, add_sub_add_right_eq_sub,
    Real.log_multiset_prod hm0, Real.log_multiset_prod hab0]
  simp only [Multiset.map_map, Function.comp_apply]
  have sum_bound (s : Multiset (AbsoluteValue K ℝ)) :
      |(s.map fun v ↦ Real.log (M v)).sum -
        (s.map fun v ↦ Real.log (A v * B v)).sum| ≤ s.card * Real.log 2 := by
    induction s using Multiset.induction_on with
    | empty => simp
    | cons v s ih =>
      rw [Multiset.map_cons, Multiset.map_cons, Multiset.sum_cons, Multiset.sum_cons,
        Multiset.card_cons, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
      rw [show Real.log (M v) + (s.map fun v ↦ Real.log (M v)).sum -
          (Real.log (A v * B v) + (s.map fun v ↦ Real.log (A v * B v)).sum) =
          (Real.log (M v) - Real.log (A v * B v)) +
          ((s.map fun v ↦ Real.log (M v)).sum -
            (s.map fun v ↦ Real.log (A v * B v)).sum) by ring]
      exact (abs_add_le ..).trans (by linarith [hlogs v])
  exact sum_bound places

variable [DecidableEq K]

private noncomputable def canonicalHeight' (P : W.Point) : ℝ :=
  Filter.atTop.limUnder fun n : ℕ ↦ naiveHeight' (2 ^ n • P) / 4 ^ n

private lemma approx_parallelogram_law [W.IsElliptic] :
    ∃ C : ℝ, ∀ P Q : W.Point,
      |naiveHeight' (P + Q) + naiveHeight' (P - Q) - 2 * naiveHeight' P -
        2 * naiveHeight' Q| ≤ C := by
  obtain ⟨C, hC⟩ := W.abs_logHeight_addSubMap_sub_two_mul_logHeight_le
  obtain ⟨D, hD⟩ := abs_logHeight_sym2x_sub_add_le (W := W)
  refine ⟨C + 3 * D, fun P Q ↦ ?_⟩
  obtain ⟨c, hc, he⟩ := addSubMap_sym2x W P Q
  have hh := hC (P.sym2x Q)
  rw [he, logHeight_smul_eq_logHeight _ hc] at hh
  have huv := abs_le.mp (hD (P + Q) (P - Q))
  have hpq := abs_le.mp (hD P Q)
  rcases abs_le.mp hh with ⟨hl, hu⟩
  apply abs_le.mpr
  constructor <;> linarith [huv.1, huv.2, hpq.1, hpq.2]

private noncomputable def tateSequence (P : W.Point) (n : ℕ) : ℝ :=
  naiveHeight' (2 ^ n • P) / 4 ^ n

private lemma tateSequence_step_bound {C : ℝ}
    (hd : ∀ P : W.Point, |naiveHeight' ((2 : ℕ) • P) - 4 * naiveHeight' P| ≤ C)
    (P : W.Point) (n : ℕ) :
    dist (tateSequence P n) (tateSequence P (n + 1)) ≤
      (C / 4) * (1 / 4 : ℝ) ^ n := by
  have hs : (2 ^ (n + 1) : ℕ) • P = (2 : ℕ) • ((2 ^ n : ℕ) • P) := by
    rw [smul_smul, pow_succ']
  have hp : 0 < (4 : ℝ) ^ n := by positivity
  rw [Real.dist_eq, tateSequence, tateSequence, hs, pow_succ]
  change |naiveHeight' ((2 ^ n : ℕ) • P) / 4 ^ n -
    naiveHeight' ((2 : ℕ) • ((2 ^ n : ℕ) • P)) / (4 ^ n * 4)| ≤ _
  rw [show naiveHeight' ((2 ^ n : ℕ) • P) / 4 ^ n -
      naiveHeight' ((2 : ℕ) • ((2 ^ n : ℕ) • P)) / (4 ^ n * 4) =
      -(naiveHeight' ((2 : ℕ) • ((2 ^ n : ℕ) • P)) -
        4 * naiveHeight' ((2 ^ n : ℕ) • P)) / (4 ^ n * 4) by
        field_simp
        ring]
  rw [abs_div, abs_of_pos (mul_pos hp (by norm_num)), abs_neg, div_pow, one_pow]
  calc
    _ ≤ C / (4 ^ n * 4) := div_le_div_of_nonneg_right (hd _) (mul_nonneg hp.le (by norm_num))
    _ = _ := by ring

private lemma naiveHeight_doubling_bound [W.IsElliptic] :
    ∃ C : ℝ, ∀ P : W.Point, |naiveHeight' ((2 : ℕ) • P) - 4 * naiveHeight' P| ≤ C := by
  obtain ⟨C, hC⟩ := approx_parallelogram_law (W := W)
  refine ⟨C, fun P ↦ ?_⟩
  have h := hC P P
  rw [sub_self, show naiveHeight' (0 : W.Point) = 0 from rfl, add_zero, ← two_nsmul] at h
  convert h using 2
  ring

private lemma tendsto_canonicalHeight' [W.IsElliptic] (P : W.Point) :
    Tendsto (fun n : ℕ ↦ naiveHeight' (2 ^ n • P) / 4 ^ n) atTop (𝓝 (canonicalHeight' P)) := by
  change Tendsto (tateSequence P) atTop (𝓝 (canonicalHeight' P))
  obtain ⟨C, hC⟩ := naiveHeight_doubling_bound (W := W)
  obtain ⟨l, hl⟩ := cauchySeq_tendsto_of_complete
    (cauchySeq_of_le_geometric (1 / 4) (C / 4) (by norm_num)
      (tateSequence_step_bound hC P))
  rw [show canonicalHeight' P = l from hl.limUnder_eq]
  exact hl

private lemma abs_canonicalHeight'_sub_naiveHeight'_le [W.IsElliptic] :
    ∃ C : ℝ, ∀ P : W.Point, |canonicalHeight' P - naiveHeight' P| ≤ C := by
  obtain ⟨C, hC⟩ := naiveHeight_doubling_bound (W := W)
  refine ⟨(C / 4) / (1 - 1 / 4), fun P ↦ ?_⟩
  have h := dist_le_of_le_geometric_of_tendsto₀ (1 / 4) (C / 4) (by norm_num)
    (tateSequence_step_bound hC P) (tendsto_canonicalHeight' P)
  simpa [tateSequence, Real.dist_eq, abs_sub_comm (naiveHeight' P) (canonicalHeight' P)] using h

private lemma canonicalHeight'_zero : canonicalHeight' (0 : W.Point) = 0 := by
  have he : tateSequence (0 : W.Point) = fun _ ↦ 0 := by
    funext n
    simp [tateSequence, show naiveHeight' (0 : W.Point) = 0 from rfl]
  exact (he.symm ▸ (tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ (0 : ℝ)) atTop (𝓝 0))).limUnder_eq

private lemma canonicalHeight'_neg (P : W.Point) :
    canonicalHeight' (-P) = canonicalHeight' P := by
  unfold canonicalHeight'
  congr 1
  funext n
  rw [smul_neg, ← logHeight_xRep_eq_naiveHeight', xRep_neg, logHeight_xRep_eq_naiveHeight']

private lemma canonicalHeight'_parallelogram [W.IsElliptic] (P Q : W.Point) :
    canonicalHeight' (P + Q) + canonicalHeight' (P - Q) =
      2 * canonicalHeight' P + 2 * canonicalHeight' Q := by
  obtain ⟨C, hC⟩ := approx_parallelogram_law (W := W)
  let d (n : ℕ) := tateSequence (P + Q) n + tateSequence (P - Q) n -
    2 * tateSequence P n - 2 * tateSequence Q n
  have hd : ∀ n, |d n| ≤ C * (1 / 4 : ℝ) ^ n := by
    intro n
    unfold d tateSequence
    have hp : 0 < (4 : ℝ) ^ n := by positivity
    rw [nsmul_add, nsmul_sub, ← mul_div_assoc, ← mul_div_assoc, ← add_div, ← sub_div,
      ← sub_div, abs_div, abs_of_pos hp, div_pow, one_pow, mul_one_div]
    exact div_le_div_of_nonneg_right (hC _ _) hp.le
  have hz : Tendsto (fun n ↦ C * (1 / 4 : ℝ) ^ n) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one
      (show 0 ≤ (1 / 4 : ℝ) by norm_num) (by norm_num)).const_mul C
  have hzero := squeeze_zero' (.of_forall fun n ↦ abs_nonneg (d n)) (.of_forall hd) hz
  have ht := ((tendsto_canonicalHeight' (P + Q)).add
    (tendsto_canonicalHeight' (P - Q))).sub
      ((tendsto_canonicalHeight' P).const_mul 2) |>.sub
      ((tendsto_canonicalHeight' Q).const_mul 2)
  have he := tendsto_nhds_unique (continuous_abs.continuousAt.tendsto.comp ht) hzero
  have he' := abs_eq_zero.mp he
  linarith

private lemma canonicalHeight'_zsmul [W.IsElliptic] (n : ℤ) (P : W.Point) :
    canonicalHeight' (n • P) = (n : ℝ) ^ 2 * canonicalHeight' P := by
  have hn (m : ℕ) : canonicalHeight' ((m : ℤ) • P) = (m : ℝ) ^ 2 * canonicalHeight' P := by
    induction m using Nat.twoStepInduction with
    | zero => simp [canonicalHeight'_zero]
    | one => simp
    | more m hm hnext =>
      have h := canonicalHeight'_parallelogram (((m + 1 : ℕ) : ℤ) • P) P
      have ha : (((m + 1 : ℕ) : ℤ) • P) + P = (((m + 2 : ℕ) : ℤ) • P) := by
        rw [show ((m + 2 : ℕ) : ℤ) = ((m + 1 : ℕ) : ℤ) + 1 by omega, add_zsmul, one_zsmul]
      have hs : (((m + 1 : ℕ) : ℤ) • P) - P = (m : ℤ) • P := by
        rw [show (m : ℤ) = ((m + 1 : ℕ) : ℤ) - 1 by omega, sub_zsmul, one_zsmul, sub_eq_add_neg]
      rw [ha, hs, hm, hnext] at h
      push_cast at h ⊢
      nlinarith
  cases n with
  | ofNat m => simpa using hn m
  | negSucc m =>
    have he : Int.negSucc m = -((m + 1 : ℕ) : ℤ) := by omega
    rw [he, neg_zsmul, canonicalHeight'_neg, hn, Int.cast_neg, Int.cast_natCast, neg_sq]

private lemma canonicalHeight'_eq_zero_of_torsion [W.IsElliptic] {T : W.Point}
    (hT : T ∈ Submodule.torsion ℤ W.Point) : canonicalHeight' T = 0 := by
  obtain ⟨n, hn⟩ := (Submodule.mem_torsion_iff _).mp hT
  change (n : ℤ) • T = 0 at hn
  have hz := canonicalHeight'_zsmul (n : ℤ) T
  rw [hn, canonicalHeight'_zero] at hz
  have hn0 : (n : ℤ) ≠ 0 := nonZeroDivisors.coe_ne_zero _
  exact (mul_eq_zero.mp hz.symm).resolve_left (pow_ne_zero _ (by exact_mod_cast hn0))

omit [DecidableEq K] in
private lemma finite_naiveHeight'_le [Northcott (Height.logHeight₁ (K := K))] (B : ℝ) :
    {P : W.Point | naiveHeight' P ≤ B}.Finite := by
  let xCoord : W.Point → Option K
    | .zero => none
    | .some x _ _ => Option.some x
  have hImg : (xCoord '' {P : W.Point | naiveHeight' P ≤ B}).Finite := by
    refine ((Northcott.finite_le (h := Height.logHeight₁ (K := K)) B).image Option.some
      |>.insert none).subset ?_
    rintro _ ⟨P, hP, rfl⟩
    cases P with
    | zero => exact Set.mem_insert none _
    | some x y h =>
      exact Set.mem_insert_of_mem none ⟨x, hP, rfl⟩
  have hSub : {P : W.Point | naiveHeight' P ≤ B} ⊆
      ⋃ ox ∈ xCoord '' {P : W.Point | naiveHeight' P ≤ B}, {P : W.Point | xCoord P = ox} := by
    intro P hP
    exact Set.mem_biUnion ⟨P, hP, rfl⟩ rfl
  refine (hImg.biUnion fun ox _ ↦ ?_).subset hSub
  cases ox with
  | none =>
    refine (Set.finite_singleton (0 : W.Point)).subset ?_
    rintro P hPx
    cases P with
    | zero => rfl
    | some x y h => simp [xCoord] at hPx
  | some x =>
    by_cases hex : ∃ P₀ : W.Point, xCoord P₀ = Option.some x
    · obtain ⟨P₀, hP₀⟩ := hex
      cases P₀ with
      | zero => simp [xCoord] at hP₀
      | some x₀ y₀ h₀ =>
        simp only [xCoord, Option.some.injEq] at hP₀
        subst hP₀
        refine ({Point.some x₀ y₀ h₀, -Point.some x₀ y₀ h₀} : Set W.Point).toFinite.subset ?_
        rintro P hPx
        cases P with
        | zero => simp [xCoord] at hPx
        | some x₁ y₁ h₁ =>
          simp only [Set.mem_ofPred_eq, xCoord, Option.some.injEq] at hPx
          exact (X_eq_iff (h₁ := h₁) (h₂ := h₀)).mp hPx
    · refine Set.finite_empty.subset ?_
      rintro P hPx
      exact hex ⟨P, hPx⟩

private lemma finite_canonicalHeight'_le [W.IsElliptic] [Northcott (Height.logHeight₁ (K := K))]
    (B : ℝ) : {P : W.Point | canonicalHeight' P ≤ B}.Finite := by
  obtain ⟨C, hC⟩ := abs_canonicalHeight'_sub_naiveHeight'_le (W := W)
  refine (finite_naiveHeight'_le (W := W) (B + C)).subset fun P hP ↦ ?_
  have h := (abs_le.mp (hC P)).1
  have hP' : canonicalHeight' P ≤ B := hP
  change naiveHeight' P ≤ B + C
  linarith

end Heights

/-- For any elliptic curve `E` over a number field `K`, the torsion subgroup of `E(K)` is finite. -/
private lemma finite_torsion_point {K : Type*} [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic] :
    Finite (Submodule.torsion ℤ E.Point) := by
  have hsub : (Submodule.torsion ℤ E.Point : Set E.Point) ⊆
      {P : E.Point | canonicalHeight' P ≤ 0} := fun P hP ↦ by
    change canonicalHeight' P ≤ 0
    rw [canonicalHeight'_eq_zero_of_torsion hP]
  exact ((finite_canonicalHeight'_le (W := E) 0).subset hsub).to_subtype

end TorsionFinite

/- ## Section 2: Surjectivity of `[3]` on elliptic curves over algebraically closed char-0 fields -/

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

/- ## Section 3: Continuous Galois cohomology identifications -/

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

omit [NumberField K] [DecidableEq K] [E.IsElliptic] in
private lemma iCycles_one_injective :
    Function.Injective
      (ConcreteCategory.hom ((homogeneousCochains E.galoisRepresentation).iCycles 1)) := by
  let C := homogeneousCochains E.galoisRepresentation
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

omit [NumberField K] [DecidableEq K] [E.IsElliptic] in
private lemma f_surjective_and_ker :
    let X := E.galoisRepresentation
    let C := homogeneousCochains X
    let d := (ConcreteCategory.hom (C.toCycles 0 1)).toLinearMap.toAddMonoidHom
    let f := (ConcreteCategory.hom (π X 1)).toLinearMap.toAddMonoidHom
    Function.Surjective f ∧ f.ker = d.range := by
  let X := E.galoisRepresentation
  let C := homogeneousCochains X
  let d := (ConcreteCategory.hom (C.toCycles 0 1)).toLinearMap.toAddMonoidHom
  let f := (ConcreteCategory.hom (π X 1)).toLinearMap.toAddMonoidHom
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
        apply iCycles_one_injective E
        rw [map_zero]
        exact hfac.trans h
    rw [AddMonoidHom.mem_ker, hdi]
    have hd_eval : ∀ g₁ g₂ : Field.absoluteGaloisGroup K,
        (((C.d 0 1).hom σ).1 g₁) g₂ = σ.1 g₂ - σ.1 g₁ := by
      intro g₁ g₂
      have h := congrArg
        (fun F : C(Field.absoluteGaloisGroup K, C(Field.absoluteGaloisGroup K, X)) ↦ (F g₁) g₂)
        (TopRep.homogeneousCochains.d_apply X 0 σ)
      exact h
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

/- ## Section 4: Pure abelian-group Kummer 3-descent cardinality -/

section KummerAlgebra

private lemma card_eq_card_ker_mul_card_of_surjective {G G' : Type*}
    [AddCommGroup G] [AddCommGroup G'] (f : G →+ G') (hf : Function.Surjective f) :
    Nat.card G = Nat.card f.ker * Nat.card G' := by
  rw [← Nat.card_congr (QuotientAddGroup.quotientKerEquivOfSurjective f hf).toEquiv]
  exact f.ker.card_mul_index.symm

private lemma card_quotient_three_of_finite_torsion {G : Type*} [AddCommGroup G]
    (hT : Finite (Submodule.torsion ℤ G)) :
    let F := G ⧸ Submodule.torsion ℤ G
    Nat.card (G ⧸ (nsmulAddMonoidHom (α := G) 3).range) =
      Nat.card (nsmulAddMonoidHom (α := G) 3).ker *
        Nat.card (F ⧸ (nsmulAddMonoidHom (α := F) 3).range) := by
  let T := Submodule.torsion ℤ G
  let F := G ⧸ T
  let p : G →+ F := (Submodule.mkQ T).toAddMonoidHom
  have hp_surj : Function.Surjective p := Submodule.mkQ_surjective T
  let mG := nsmulAddMonoidHom (α := G) 3
  let mF := nsmulAddMonoidHom (α := F) 3
  let mT := nsmulAddMonoidHom (α := T) 3
  let π₀ : G →+ F ⧸ mF.range := (QuotientAddGroup.mk' mF.range).comp p
  have hle : mG.range ≤ π₀.ker := by
    rintro _ ⟨g, rfl⟩
    change QuotientAddGroup.mk' mF.range (p ((3 : ℕ) • g)) = 0
    rw [map_nsmul, QuotientAddGroup.mk'_apply, QuotientAddGroup.eq_zero_iff]
    exact ⟨p g, rfl⟩
  let π : (G ⧸ mG.range) →+ (F ⧸ mF.range) := QuotientAddGroup.lift mG.range π₀ hle
  have hπ_surj : Function.Surjective π := by
    intro y
    obtain ⟨z, rfl⟩ := QuotientAddGroup.mk'_surjective mF.range y
    obtain ⟨g, rfl⟩ := hp_surj z
    exact ⟨QuotientAddGroup.mk' mG.range g, rfl⟩
  have h1 := card_eq_card_ker_mul_card_of_surjective π hπ_surj
  -- Identify `π.ker ≃+ T ⧸ mT.range`
  let ι : T →+ π.ker :=
    { toFun := fun t ↦ ⟨QuotientAddGroup.mk' mG.range t.1, by
        change QuotientAddGroup.mk' mF.range (p t.1) = 0
        have hp0 : p t.1 = 0 := (Submodule.Quotient.mk_eq_zero T).mpr t.2
        rw [hp0, map_zero]⟩
      map_zero' := by ext; rfl
      map_add' := fun _ _ ↦ by ext; rfl }
  have hι_surj : Function.Surjective ι := by
    rintro ⟨x, hx⟩
    obtain ⟨g, rfl⟩ := QuotientAddGroup.mk'_surjective mG.range x
    have hx' : p g ∈ mF.range := (QuotientAddGroup.eq_zero_iff (p g)).mp hx
    obtain ⟨z, hz⟩ := hx'
    obtain ⟨g', rfl⟩ := hp_surj z
    have hpg : p (g - (3 : ℕ) • g') = 0 := by
      rw [map_sub, map_nsmul]
      exact sub_eq_zero.mpr hz.symm
    have ht : g - (3 : ℕ) • g' ∈ T := (Submodule.Quotient.mk_eq_zero T).mp hpg
    refine ⟨⟨g - (3 : ℕ) • g', ht⟩, ?_⟩
    ext : 1
    change QuotientAddGroup.mk' mG.range (g - (3 : ℕ) • g') = QuotientAddGroup.mk' mG.range g
    rw [map_sub, show QuotientAddGroup.mk' mG.range ((3 : ℕ) • g') = 0 from
      (QuotientAddGroup.eq_zero_iff _).mpr ⟨g', rfl⟩, sub_zero]
  have hι_ker : ι.ker = mT.range := by
    ext ⟨t, ht⟩
    constructor
    · intro h
      have hm : t ∈ mG.range := (QuotientAddGroup.eq_zero_iff t).mp (congrArg Subtype.val h)
      obtain ⟨g, hg⟩ := hm
      obtain ⟨n, hn⟩ := (Submodule.mem_torsion_iff _).mp ht
      have hgT : g ∈ T := by
        rw [Submodule.mem_torsion_iff]
        refine ⟨⟨(3 : ℤ) * (n : ℤ),
          mem_nonZeroDivisors_of_ne_zero (mul_ne_zero (by norm_num) (nonZeroDivisors.coe_ne_zero n))⟩,
          ?_⟩
        change ((3 : ℤ) * (n : ℤ)) • g = 0
        have hg' : (3 : ℕ) • g = t := hg
        rw [mul_comm, mul_zsmul, show (3 : ℤ) = ((3 : ℕ) : ℤ) from rfl, natCast_zsmul, hg']
        exact hn
      exact ⟨⟨g, hgT⟩, Subtype.ext hg⟩
    · rintro ⟨⟨g, hg⟩, hgt⟩
      rw [AddMonoidHom.mem_ker]
      apply Subtype.ext
      change QuotientAddGroup.mk' mG.range t = 0
      rw [QuotientAddGroup.mk'_apply, QuotientAddGroup.eq_zero_iff]
      exact ⟨g, congrArg Subtype.val hgt⟩
  have hker_card : Nat.card π.ker = Nat.card (T ⧸ mT.range) := by
    rw [← Nat.card_congr (QuotientAddGroup.quotientKerEquivOfSurjective ι hι_surj).toEquiv]
    exact Nat.card_congr (QuotientAddGroup.quotientAddEquivOfEq hι_ker).toEquiv
  -- Since `T` is finite, `Nat.card (T ⧸ mT.range) = Nat.card mT.ker`
  have hT_eq : Nat.card (T ⧸ mT.range) = Nat.card mT.ker := by
    have ha : Nat.card T = Nat.card mT.ker * Nat.card mT.range := by
      rw [← AddSubgroup.index_ker mT, mT.ker.card_mul_index]
    have hb : Nat.card T = Nat.card mT.range * Nat.card (T ⧸ mT.range) :=
      mT.range.card_mul_index.symm
    have hpos : 0 < Nat.card mT.range := Nat.card_pos
    have heq : Nat.card mT.range * Nat.card (T ⧸ mT.range) =
        Nat.card mT.range * Nat.card mT.ker := by
      rw [← hb, ha, Nat.mul_comm]
    exact Nat.eq_of_mul_eq_mul_left hpos heq
  -- `mT.ker ≃+ mG.ker` since every 3-torsion element is torsion
  have htor3 : Nat.card mT.ker = Nat.card mG.ker := by
    refine Nat.card_congr
      { toFun := fun x ↦ ⟨x.1.1, congrArg Subtype.val x.2⟩
        invFun := fun x ↦
          ⟨⟨x.1, (Submodule.mem_torsion_iff _).mpr
              ⟨⟨(3 : ℤ), mem_nonZeroDivisors_of_ne_zero (by norm_num)⟩, by
                change (3 : ℤ) • x.1 = 0
                rw [show (3 : ℤ) = ((3 : ℕ) : ℤ) from rfl, natCast_zsmul]
                exact x.2⟩⟩,
            Subtype.ext x.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
  rw [h1, hker_card, hT_eq, htor3]

private lemma kummer_three_selmer_card
    {A Y H G : Type*} [AddCommGroup A] [AddCommGroup Y] [AddCommGroup H] [AddCommGroup G]
    (d : A →+ Y) (f : Y →+ H) (Sha : AddSubgroup H)
    (hf_surj : Function.Surjective f) (hf_ker : f.ker = d.range)
    (h3A_surj : Function.Surjective (nsmulAddMonoidHom (α := A) 3))
    (eK : d.ker ≃+ G) (hT : Finite (Submodule.torsion ℤ G)) :
    let Z := (nsmulAddMonoidHom (α := Y) 3).ker
    let B := ((nsmulAddMonoidHom (α := A) 3).ker.map d).comap Z.subtype
    let q := QuotientAddGroup.mk' B
    let S := ((Sha.comap f).comap Z.subtype).map q
    let F := G ⧸ Submodule.torsion ℤ G
    Nat.card S = Nat.card (nsmulAddMonoidHom (α := G) 3).ker *
      (Nat.card (F ⧸ (nsmulAddMonoidHom (α := F) 3).range) *
        Nat.card {x : Sha // (3 : ℕ) • x = 0}) := by
  intro Z B q S F
  -- Step 1: Descend `f ∘ Z.subtype` to `g : Z ⧸ B →+ H`
  let g₀ : Z →+ H := f.comp Z.subtype
  have hB_le : B ≤ g₀.ker := by
    rintro z ⟨a, ⟨_, hda⟩⟩
    change f z.1 = 0
    have hda' : d a = z.1 := hda
    rw [← hda', ← AddMonoidHom.mem_ker, hf_ker]
    exact ⟨a, rfl⟩
  let g : (Z ⧸ B) →+ H := QuotientAddGroup.lift B g₀ hB_le
  -- Step 2: Restrict `g` to `φ : S →+ {x : Sha // 3 • x = 0}`
  let Sha3 := (nsmulAddMonoidHom (α := Sha) 3).ker
  have hS_props : ∀ u ∈ S, g u ∈ Sha ∧ (3 : ℕ) • g u = 0 := by
    rintro u ⟨z, hz, rfl⟩
    refine ⟨hz, ?_⟩
    change (3 : ℕ) • f z.1 = 0
    rw [← map_nsmul, show (3 : ℕ) • z.1 = 0 from z.2, map_zero]
  let φ : S →+ Sha3 :=
    { toFun := fun u ↦ ⟨⟨g u.1, (hS_props u.1 u.2).1⟩, Subtype.ext (hS_props u.1 u.2).2⟩
      map_zero' := by ext; simp
      map_add' := fun _ _ ↦ by ext; simp }
  have hφ_surj : Function.Surjective φ := by
    rintro ⟨⟨h, hh⟩, h3h⟩
    have h3h' : (3 : ℕ) • h = 0 := congrArg Subtype.val h3h
    obtain ⟨y, rfl⟩ := hf_surj h
    have h3y_ker : (3 : ℕ) • y ∈ f.ker := by
      rw [AddMonoidHom.mem_ker, map_nsmul]
      exact h3h'
    rw [hf_ker] at h3y_ker
    obtain ⟨a, ha⟩ := h3y_ker
    obtain ⟨a', ha'⟩ := h3A_surj a
    have hy' : (3 : ℕ) • (y - d a') = 0 := by
      rw [smul_sub, ← map_nsmul, show (3 : ℕ) • a' = a from ha', ha, sub_self]
    let z : Z := ⟨y - d a', hy'⟩
    have hfz : f z.1 = f y := by
      change f (y - d a') = f y
      have hfd : f (d a') = 0 := by
        rw [← AddMonoidHom.mem_ker, hf_ker]; exact ⟨a', rfl⟩
      rw [map_sub, hfd, sub_zero]
    have hqz : q z ∈ S := ⟨z, by change f z.1 ∈ Sha; rwa [hfz], rfl⟩
    refine ⟨⟨q z, hqz⟩, ?_⟩
    ext : 1
    exact Subtype.ext hfz
  have hcard_S : Nat.card S = Nat.card φ.ker * Nat.card Sha3 :=
    card_eq_card_ker_mul_card_of_surjective φ hφ_surj
  -- Step 3: Kummer coboundary `δ : d.ker →+ φ.ker`
  have h3 : ∀ x : A, ∃ a : A, (3 : ℕ) • a = x := h3A_surj
  have hmk_d (a : A) (ha : d ((3 : ℕ) • a) = 0) :
      (3 : ℕ) • d a = 0 := by
    rw [← map_nsmul]; exact ha
  have hq_indep (a₁ a₂ : A) (h₁ : d ((3 : ℕ) • a₁) = 0) (h₂ : d ((3 : ℕ) • a₂) = 0)
      (heq : (3 : ℕ) • a₁ = (3 : ℕ) • a₂) :
      q ⟨d a₁, hmk_d a₁ h₁⟩ = q ⟨d a₂, hmk_d a₂ h₂⟩ := by
    rw [← sub_eq_zero, ← map_sub]
    refine (QuotientAddGroup.eq_zero_iff _).mpr ?_
    refine ⟨a₁ - a₂, ?_, by simp⟩
    change (3 : ℕ) • (a₁ - a₂) = 0
    rw [smul_sub, heq, sub_self]
  let mkElem (a : A) (ha : d ((3 : ℕ) • a) = 0) : φ.ker :=
    let z : Z := ⟨d a, hmk_d a ha⟩
    have hfz : f z.1 = 0 := by
      rw [← AddMonoidHom.mem_ker, hf_ker]; exact ⟨a, rfl⟩
    have hqz : q z ∈ S := ⟨z, by change f z.1 ∈ Sha; rw [hfz]; exact Sha.zero_mem, rfl⟩
    ⟨⟨q z, hqz⟩, by
      ext : 1
      exact Subtype.ext hfz⟩
  let δ : d.ker →+ φ.ker :=
    { toFun := fun k ↦
        let a := (h3 k.1).choose
        have ha : (3 : ℕ) • a = k.1 := (h3 k.1).choose_spec
        mkElem a (by rw [ha]; exact k.2)
      map_zero' := by
        apply Subtype.ext
        apply Subtype.ext
        have hq := hq_indep (h3 (0 : A)).choose 0
          (by rw [(h3 (0 : A)).choose_spec]; exact map_zero d)
          (by simp)
          (by simpa using (h3 (0 : A)).choose_spec)
        exact hq.trans (by
          rw [show (⟨d 0, hmk_d 0 (by simp)⟩ : Z) = 0 from Subtype.ext (map_zero d), map_zero]
          rfl)
      map_add' := fun k₁ k₂ ↦ by
        apply Subtype.ext
        apply Subtype.ext
        let a₁ := (h3 k₁.1).choose
        let a₂ := (h3 k₂.1).choose
        let a₁₂ := (h3 (k₁ + k₂).1).choose
        have ha₁ : (3 : ℕ) • a₁ = k₁.1 := (h3 k₁.1).choose_spec
        have ha₂ : (3 : ℕ) • a₂ = k₂.1 := (h3 k₂.1).choose_spec
        have ha₁₂ : (3 : ℕ) • a₁₂ = (k₁ + k₂).1 := (h3 (k₁ + k₂).1).choose_spec
        have hsum : (3 : ℕ) • (a₁ + a₂) = (k₁ + k₂).1 := by
          rw [smul_add, ha₁, ha₂]; rfl
        change q ⟨d a₁₂, _⟩ = q ⟨d a₁, _⟩ + q ⟨d a₂, _⟩
        have hq := hq_indep a₁₂ (a₁ + a₂)
          (by rw [ha₁₂]; exact (k₁ + k₂).2)
          (by rw [hsum]; exact (k₁ + k₂).2)
          (ha₁₂.trans hsum.symm)
        refine hq.trans ?_
        rw [← map_add]
        congr 1
        ext
        exact map_add d a₁ a₂ }
  have hδ_apply (k : d.ker) (a : A) (ha : (3 : ℕ) • a = k.1) :
      δ k = mkElem a (by rw [ha]; exact k.2) := by
    apply Subtype.ext
    apply Subtype.ext
    exact hq_indep (h3 k.1).choose a (by rw [(h3 k.1).choose_spec]; exact k.2)
      (by rw [ha]; exact k.2) ((h3 k.1).choose_spec.trans ha.symm)
  have hδ_surj : Function.Surjective δ := by
    rintro ⟨⟨x, hx⟩, hgx⟩
    obtain ⟨z, _, rfl⟩ := hx
    have hfz : f z.1 = 0 := congrArg (fun t : Sha3 ↦ t.1.1) hgx
    have hz_ran : z.1 ∈ d.range := by
      rw [← hf_ker, AddMonoidHom.mem_ker]; exact hfz
    obtain ⟨a, ha⟩ := hz_ran
    have hd3a : d ((3 : ℕ) • a) = 0 := by
      rw [map_nsmul, ha]; exact z.2
    refine ⟨⟨(3 : ℕ) • a, hd3a⟩, ?_⟩
    rw [hδ_apply ⟨(3 : ℕ) • a, hd3a⟩ a rfl]
    apply Subtype.ext
    apply Subtype.ext
    change q ⟨d a, _⟩ = q z
    congr 1
    exact Subtype.ext ha
  have hδ_ker : δ.ker = (nsmulAddMonoidHom (α := d.ker) 3).range := by
    ext k
    obtain ⟨a, ha⟩ := h3 k.1
    rw [AddMonoidHom.mem_ker, hδ_apply k a ha]
    constructor
    · intro h0
      have hq0 : q ⟨d a, hmk_d a (by rw [ha]; exact k.2)⟩ = 0 :=
        congrArg (fun t : φ.ker ↦ t.1.1) h0
      have hq0' : (⟨d a, hmk_d a (by rw [ha]; exact k.2)⟩ : Z) ∈ B :=
        (QuotientAddGroup.eq_zero_iff _).mp hq0
      obtain ⟨b, hb3, hdb⟩ := hq0'
      have hdc : d (a - b) = 0 := by
        have hdb' : d b = d a := hdb
        rw [map_sub, hdb', sub_self]
      refine ⟨⟨a - b, hdc⟩, ?_⟩
      ext : 1
      change (3 : ℕ) • (a - b) = k.1
      rw [smul_sub, ha, show (3 : ℕ) • b = 0 from hb3, sub_zero]
    · rintro ⟨c, hc⟩
      have h3c : (3 : ℕ) • c.1 = k.1 := congrArg Subtype.val hc
      apply Subtype.ext
      apply Subtype.ext
      change q ⟨d a, hmk_d a (by rw [ha]; exact k.2)⟩ = 0
      have hq := hq_indep a c.1 (by rw [ha]; exact k.2) (by rw [h3c]; exact k.2)
        (ha.trans h3c.symm)
      rw [hq, show (⟨d c.1, hmk_d c.1 (by rw [h3c]; exact k.2)⟩ : Z) = 0 from Subtype.ext c.2,
        map_zero]
  have hkerφ_card : Nat.card φ.ker = Nat.card (G ⧸ (nsmulAddMonoidHom (α := G) 3).range) := by
    have h1 : Nat.card φ.ker =
        Nat.card (d.ker ⧸ (nsmulAddMonoidHom (α := d.ker) 3).range) := by
      rw [← Nat.card_congr (QuotientAddGroup.quotientKerEquivOfSurjective δ hδ_surj).toEquiv]
      exact Nat.card_congr (QuotientAddGroup.quotientAddEquivOfEq hδ_ker).toEquiv
    rw [h1]
    let ψ : d.ker →+ G ⧸ (nsmulAddMonoidHom (α := G) 3).range :=
      (QuotientAddGroup.mk' (nsmulAddMonoidHom (α := G) 3).range).comp eK.toAddMonoidHom
    have hψ_surj : Function.Surjective ψ :=
      (QuotientAddGroup.mk'_surjective _).comp eK.surjective
    have hψ_ker : ψ.ker = (nsmulAddMonoidHom (α := d.ker) 3).range := by
      ext x
      rw [AddMonoidHom.mem_ker]
      change QuotientAddGroup.mk' (nsmulAddMonoidHom (α := G) 3).range (eK x) = 0 ↔ _
      rw [QuotientAddGroup.mk'_apply, QuotientAddGroup.eq_zero_iff]
      simp only [AddMonoidHom.mem_range, nsmulAddMonoidHom_apply]
      constructor
      · rintro ⟨y, hy⟩
        refine ⟨eK.symm y, eK.injective ?_⟩
        rw [map_nsmul, AddEquiv.apply_symm_apply, hy]
      · rintro ⟨y, rfl⟩
        exact ⟨eK y, (map_nsmul eK 3 y).symm⟩
    rw [← Nat.card_congr (QuotientAddGroup.quotientKerEquivOfSurjective ψ hψ_surj).toEquiv]
    exact Nat.card_congr (QuotientAddGroup.quotientAddEquivOfEq hψ_ker.symm).toEquiv
  have hSha3_card : Nat.card Sha3 = Nat.card {x : Sha // (3 : ℕ) • x = 0} :=
    Nat.card_congr (Equiv.refl _)
  rw [hcard_S, hkerφ_card, hSha3_card, card_quotient_three_of_finite_torsion hT, Nat.mul_assoc]

end KummerAlgebra

end OMA.R3H3R3H2R1H1R1H1

theorem OMA.solution : OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H3_R3_H2_R1_H1_R1.H1 := by
  intro K _ _ _ E _
  let X := E.galoisRepresentation
  let C := TopRep.homogeneousCochains X
  let d := (CategoryTheory.ConcreteCategory.hom (C.toCycles 0 1)).toLinearMap.toAddMonoidHom
  let f := (CategoryTheory.ConcreteCategory.hom (ContinuousCohomology.π X 1)).toLinearMap.toAddMonoidHom
  obtain ⟨hf_surj, hf_ker⟩ := OMA.R3H3R3H2R1H1R1H1.f_surjective_and_ker E
  exact OMA.R3H3R3H2R1H1R1H1.kummer_three_selmer_card d f E.tateShafarevich hf_surj hf_ker
    (OMA.R3H3R3H2R1H1R1H1.nsmul_three_surjective_cochain0 E)
    (OMA.R3H3R3H2R1H1R1H1.kerDEquiv E) (OMA.R3H3R3H2R1H1R1H1.finite_torsion_point E)
