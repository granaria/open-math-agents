import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H4_R3_H2_R2_H2_R1

-- Reduction WeierstrassCurve.Affine.Rat.weakBSD.R3.H4.R3.H2.R2.H2.R1.H1.R1 of step WeierstrassCurve.Affine.Rat.weakBSD.R3.H4.R3.H2.R2.H2.R1.H1
-- Credit: @granaria

/-
Splits prime-power modularity for CM short integral models `y² = x³ + A x + B` with `A = 0 ∨ B = 0`
into the two distinct complex-multiplication families:

* `H1` (`j = 0`, `A = 0`, `B ≠ 0`): Eisenstein CM curves `y² = x³ + B` (sextic Hecke character of `ℚ(√-3)`);
* `H2` (`j = 1728`, `B = 0`, `A ≠ 0`): Gaussian CM curves `y² = x³ + A x` (quartic Hecke character of `ℚ(i)`).
-/

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H4_R3_H2_R2_H2_R1_H1_R1

/-- Prime-power modularity for the `j = 0` CM curves `y² = x³ + B`. -/
def H1 : Prop :=
  ∀ (B : ℤ), B ≠ 0 →
    let E : WeierstrassCurve.Affine ℚ := ⟨0, 0, 0, 0, (B : ℚ)⟩
    ∃ N : ℕ, 0 < N ∧
      ∃ f : CuspForm ((CongruenceSubgroup.Gamma0 N).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2,
        (UpperHalfPlane.qExpansion 1 f).coeff 1 = 1 ∧
        (∀ m n : ℕ, m.Coprime n →
          (UpperHalfPlane.qExpansion 1 f).coeff (m * n) =
            (UpperHalfPlane.qExpansion 1 f).coeff m * (UpperHalfPlane.qExpansion 1 f).coeff n) ∧
        (∀ p : ℕ, p.Prime → ∀ k : ℕ, 1 ≤ k →
          (UpperHalfPlane.qExpansion 1 f).coeff (p ^ k) = (E.LFunction (p ^ k) : ℂ))

/-- Prime-power modularity for the `j = 1728` CM curves `y² = x³ + A x`. -/
def H2 : Prop :=
  ∀ (A : ℤ), A ≠ 0 →
    let E : WeierstrassCurve.Affine ℚ := ⟨0, 0, 0, (A : ℚ), 0⟩
    ∃ N : ℕ, 0 < N ∧
      ∃ f : CuspForm ((CongruenceSubgroup.Gamma0 N).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2,
        (UpperHalfPlane.qExpansion 1 f).coeff 1 = 1 ∧
        (∀ m n : ℕ, m.Coprime n →
          (UpperHalfPlane.qExpansion 1 f).coeff (m * n) =
            (UpperHalfPlane.qExpansion 1 f).coeff m * (UpperHalfPlane.qExpansion 1 f).coeff n) ∧
        (∀ p : ℕ, p.Prime → ∀ k : ℕ, 1 ≤ k →
          (UpperHalfPlane.qExpansion 1 f).coeff (p ^ k) = (E.LFunction (p ^ k) : ℂ))

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H4_R3_H2_R2_H2_R1.H1 := by
  intro h1 h2 A B hΔ hAB
  rcases hAB with rfl | rfl
  · have hB : B ≠ 0 := by
      rintro rfl
      exact hΔ (by norm_num)
    simpa only [Int.cast_zero] using h1 B hB
  · have hA : A ≠ 0 := by
      rintro rfl
      exact hΔ (by norm_num)
    simpa only [Int.cast_zero] using h2 A hA

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H4_R3_H2_R2_H2_R1_H1_R1
