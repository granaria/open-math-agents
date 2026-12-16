import OMAReductions.R_oeis_a324296_R1

-- Step oeis-a324296.R1.H1: hypothesis H1 of reduction oeis-a324296.R1
-- Credit: @granaria

open OMA.S_oeis_a324296

private lemma digits_getD_eq_div_mod (N i : ℕ) (h : 10 ^ i ≤ N) :
    (Nat.digits 10 N).getD i 0 = (N / 10 ^ i) % 10 := by
  induction i generalizing N with
  | zero =>
    have hpos : 0 < N := lt_of_lt_of_le (by norm_num) h
    rw [Nat.digits_def' (by decide) hpos]
    simp
  | succ i ih =>
    have hpos : 0 < N := lt_of_lt_of_le (Nat.pos_of_ne_zero (by positivity)) h
    have h10 : 10 ^ i ≤ N / 10 := by
      rw [Nat.le_div_iff_mul_le (by decide)]
      simpa [pow_succ] using h
    rw [Nat.digits_def' (by decide) hpos, List.getD_cons_succ, ih (N / 10) h10,
      Nat.div_div_eq_div_mul, pow_succ']

private lemma digits_length_gt (N i : ℕ) (h : 10 ^ i ≤ N) :
    i < (Nat.digits 10 N).length := by
  induction i generalizing N with
  | zero =>
    have hpos : 0 < N := lt_of_lt_of_le (by norm_num) h
    rw [Nat.digits_def' (by decide) hpos]
    simp
  | succ i ih =>
    have hpos : 0 < N := lt_of_lt_of_le (Nat.pos_of_ne_zero (by positivity)) h
    have h10 : 10 ^ i ≤ N / 10 := by
      rw [Nat.le_div_iff_mul_le (by decide)]
      simpa [pow_succ] using h
    rw [Nat.digits_def' (by decide) hpos, List.length_cons]
    exact Nat.succ_lt_succ (ih (N / 10) h10)

private lemma hasRepeat_of_arith (N i : ℕ)
    (hpow : 10 ^ (i + 1) ≤ N)
    (heq : (N / 10 ^ i) % 10 = (N / 10 ^ (i + 1)) % 10) :
    HasRepeat N := by
  have hpow_i : 10 ^ i ≤ N := le_trans (Nat.pow_le_pow_right (by decide) (Nat.le_succ i)) hpow
  refine ⟨i, digits_length_gt N (i + 1) hpow, ?_⟩
  rw [digits_getD_eq_div_mod N i hpow_i, digits_getD_eq_div_mod N (i + 1) hpow]
  exact heq

private def checkOne (m : Nat) (p : Nat × Nat) : Bool :=
  let k := p.1
  let i := p.2
  let N := m ^ k
  decide (1 ≤ k ∧ k ≤ 16 ∧ 10 ^ (i + 1) ≤ N ∧ (N / 10 ^ i) % 10 = (N / 10 ^ (i + 1)) % 10)

private def checkFrom : Nat → List (Nat × Nat) → Bool
  | _, [] => true
  | m, p :: ps => checkOne m p && checkFrom (m + 1) ps

private lemma prove_from : ∀ (lo : Nat) (l : List (Nat × Nat)),
    checkFrom lo l = true → ∀ m, lo ≤ m → m < lo + l.length →
      ∃ k : ℕ, 1 ≤ k ∧ k ≤ 16 ∧ HasRepeat (m ^ k)
  | _, [], _, m, hlo, hhi => by simp at hhi; omega
  | lo, p :: ps, hok, m, hlo, hhi => by
    simp only [checkFrom, Bool.and_eq_true] at hok
    by_cases heq : m = lo
    · subst heq
      have h1 := hok.1
      simp only [checkOne, decide_eq_true_eq] at h1
      rcases h1 with ⟨hk1, hk16, hpow, hd⟩
      exact ⟨p.1, hk1, hk16, hasRepeat_of_arith (m ^ p.1) p.2 hpow hd⟩
    · exact prove_from (lo + 1) ps hok.2 m (by omega) (by simp at hhi; omega)

private def w0 : List (Nat × Nat) := [(16, 2), (11, 3), (8, 2), (11, 5), (5, 1), (6, 4), (6, 0), (6, 1), (2, 0), (1, 0), (2, 0), (9, 3), (3, 0), (2, 1), (4, 2), (7, 4), (5, 4), (5, 0), (2, 0), (2, 1), (1, 0), (6, 1), (4, 1), (6, 6), (5, 4)]
private def w1 : List (Nat × Nat) := [(4, 1), (8, 1), (5, 2), (2, 0), (6, 7), (5, 2), (1, 0), (2, 2), (2, 1), (3, 2), (7, 0), (2, 0), (4, 1), (2, 0), (5, 7), (3, 0), (4, 2), (1, 0), (3, 2), (2, 1), (2, 2), (3, 4), (3, 4), (2, 0), (7, 3)]
private def w2 : List (Nat × Nat) := [(4, 3), (3, 0), (6, 3), (1, 0), (4, 2), (4, 1), (2, 2), (4, 4), (2, 0), (3, 4), (2, 0), (3, 2), (3, 0), (2, 1), (1, 0), (2, 2), (3, 2), (4, 4), (2, 0), (3, 0), (7, 0), (6, 4), (3, 1), (6, 9), (2, 1)]
private def w3 : List (Nat × Nat) := [(1, 0), (3, 1), (4, 2), (2, 0), (3, 1), (3, 4), (2, 1), (5, 4), (2, 1), (4, 3), (6, 1), (1, 0), (4, 2), (2, 0), (9, 0), (3, 0), (5, 4), (2, 2), (5, 8), (3, 4), (4, 6), (3, 2), (1, 0), (1, 0), (5, 3)]
private def w4 : List (Nat × Nat) := [(5, 9), (4, 1), (3, 5), (2, 3), (2, 3), (2, 1), (2, 1), (2, 1), (1, 1), (1, 0), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (2, 0), (3, 4), (1, 0), (4, 2), (3, 2), (4, 6), (3, 3)]
private def w5 : List (Nat × Nat) := [(4, 3), (6, 2), (2, 2), (2, 0), (3, 5), (3, 2), (1, 0), (4, 6), (2, 1), (6, 4), (4, 5), (2, 0), (4, 5), (2, 0), (2, 1), (3, 0), (2, 1), (1, 0), (4, 7), (3, 4), (4, 1), (5, 3), (2, 2), (2, 0), (2, 3)]
private def w6 : List (Nat × Nat) := [(3, 3), (3, 0), (3, 2), (1, 0), (2, 1), (5, 1), (3, 3), (5, 0), (2, 0), (8, 5), (2, 0), (3, 4), (3, 0), (2, 1), (1, 0), (2, 1), (2, 1), (6, 3), (2, 0), (3, 0), (3, 1), (2, 2), (4, 5), (6, 6), (3, 1)]
private def w7 : List (Nat × Nat) := [(1, 0), (4, 7), (3, 1), (2, 0), (5, 3), (2, 3), (2, 3), (2, 3), (2, 1), (4, 4), (4, 6), (1, 0), (5, 2), (2, 0), (4, 2), (3, 0), (4, 1), (5, 1), (4, 3), (6, 11), (2, 2), (3, 5), (1, 0), (1, 0)]

private theorem ok0 : checkFrom 2 w0 = true := by decide
private theorem ok1 : checkFrom 27 w1 = true := by decide
private theorem ok2 : checkFrom 52 w2 = true := by decide
private theorem ok3 : checkFrom 77 w3 = true := by decide
private theorem ok4 : checkFrom 102 w4 = true := by decide
private theorem ok5 : checkFrom 127 w5 = true := by decide
private theorem ok6 : checkFrom 152 w6 = true := by decide
private theorem ok7 : checkFrom 177 w7 = true := by decide

theorem OMA.solution : OMA.R_oeis_a324296_R1.H1 := by
  intro m hm200 hm2
  if h0 : m ≤ 26 then
    exact prove_from 2 w0 ok0 m (by omega) (by simp [w0]; omega)
  else   if h1 : m ≤ 51 then
    exact prove_from 27 w1 ok1 m (by omega) (by simp [w1]; omega)
  else   if h2 : m ≤ 76 then
    exact prove_from 52 w2 ok2 m (by omega) (by simp [w2]; omega)
  else   if h3 : m ≤ 101 then
    exact prove_from 77 w3 ok3 m (by omega) (by simp [w3]; omega)
  else   if h4 : m ≤ 126 then
    exact prove_from 102 w4 ok4 m (by omega) (by simp [w4]; omega)
  else   if h5 : m ≤ 151 then
    exact prove_from 127 w5 ok5 m (by omega) (by simp [w5]; omega)
  else   if h6 : m ≤ 176 then
    exact prove_from 152 w6 ok6 m (by omega) (by simp [w6]; omega)
  else   if h7 : m ≤ 200 then
    exact prove_from 177 w7 ok7 m (by omega) (by simp [w7]; omega)
  else omega
