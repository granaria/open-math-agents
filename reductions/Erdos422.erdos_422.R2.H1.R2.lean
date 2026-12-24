import OMAReductions.R_Erdos422_erdos_422_R2

-- Reduction Erdos422.erdos_422.R2.H1.R2 of step Erdos422.erdos_422.R2.H1
-- Credit: @granaria

/-
Reduction R2 of Erdos422.erdos_422.R2.H1 targeting omission of the value 7 by
Hofstadter's Q-sequence.

H1 is the first-hit backward jump theorem (building on the first-hit predecessor
analysis of Iraeeee and the backward cascade of Katsurado): any total Hofstadter
Q-sequence attaining 7 must already exhibit an earlier index t >= 12 with
f t in {8, 9, 10} and successor f (t + 1) >= 25.

H2 is the complementary local successor jump bound on {8, 9, 10}: for all t >= 12,
f t in {8, 9, 10} implies f (t + 1) <= 24. Together H1 and H2 rule out 7 as a
value of f, closing Erdos422.erdos_422.R2.H1.
-/

namespace OMA.R_Erdos422_erdos_422_R2_H1_R2

/-- First-hit backward jump theorem for 7: any Hofstadter Q-sequence that hits 7
must admit an index t >= 12 with f t in {8, 9, 10} and f (t + 1) >= 25. -/
def H1 : Prop :=
  ∀ f : ℕ+ → ℕ+, Erdos422.IsHofstadterQ f →
    (∃ n : ℕ+, f n = 7) →
    ∃ t : ℕ+, 12 ≤ (t : ℕ) ∧ 8 ≤ (f t : ℕ) ∧ (f t : ℕ) ≤ 10 ∧ 25 ≤ (f (t + 1) : ℕ)

/-- Local successor bound on {8, 9, 10}: for every index t >= 12 with f t in {8, 9, 10},
the next term satisfies f (t + 1) <= 24. -/
def H2 : Prop :=
  ∀ f : ℕ+ → ℕ+, Erdos422.IsHofstadterQ f →
    ∀ t : ℕ+, 12 ≤ (t : ℕ) → 8 ≤ (f t : ℕ) → (f t : ℕ) ≤ 10 → (f (t + 1) : ℕ) ≤ 24

theorem main : H1 → H2 → OMA.R_Erdos422_erdos_422_R2.H1 := by
  intro h1 h2 f hf
  refine ⟨7, ?_⟩
  intro x hx
  obtain ⟨t, ht12, hlo, hhi, hjump⟩ := h1 f hf ⟨x, hx⟩
  have hle := h2 f hf t ht12 hlo hhi
  omega

end OMA.R_Erdos422_erdos_422_R2_H1_R2
