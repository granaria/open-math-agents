import OMAReductions.R_Erdos422_erdos_422_R2_H1_R2

-- Step Erdos422.erdos_422.R2.H1.R2.H1: First-hit backward jump theorem for 7
-- Credit: @granaria

namespace Erdos422FirstHitJump7

private def qTab : List ℕ :=
  [0, 1, 1, 2, 3, 3, 4, 5, 5, 6, 6, 6, 8, 8, 8, 10, 9, 10, 11, 11, 12,
   12, 12, 12, 16, 14, 14, 16, 16, 16, 16, 20, 17, 17, 20, 21, 19, 20, 22, 21, 22,
   23, 23, 24, 24, 24, 24, 24, 32, 24, 25]

private def qRef (n : ℕ) : ℕ := qTab.getD n 0

private def toNatFn (f : ℕ+ → ℕ+) (n : ℕ) : ℕ :=
  if h : 0 < n then (f ⟨n, h⟩ : ℕ) else 0

private lemma toNatFn_pos (f : ℕ+ → ℕ+) {n : ℕ} (hn : 0 < n) :
    toNatFn f n = (f ⟨n, hn⟩ : ℕ) :=
  dif_pos hn

private lemma toNatFn_ge_one (f : ℕ+ → ℕ+) {n : ℕ} (hn : 1 ≤ n) :
    1 ≤ toNatFn f n := by
  rw [toNatFn_pos f (by omega)]
  exact (f ⟨n, by omega⟩).pos

private lemma toNatFn_one {f : ℕ+ → ℕ+} (hf : Erdos422.IsHofstadterQ f) :
    toNatFn f 1 = 1 := by
  rw [toNatFn_pos f (by decide)]
  exact congrArg PNat.val hf.1

private lemma toNatFn_two {f : ℕ+ → ℕ+} (hf : Erdos422.IsHofstadterQ f) :
    toNatFn f 2 = 1 := by
  rw [toNatFn_pos f (by decide)]
  exact congrArg PNat.val hf.2.1

private lemma toNatFn_rec {f : ℕ+ → ℕ+} (hf : Erdos422.IsHofstadterQ f) {n : ℕ} (hn : 3 ≤ n) :
    toNatFn f (n - 1) < n ∧ toNatFn f (n - 2) < n ∧
      toNatFn f n = toNatFn f (n - toNatFn f (n - 1)) + toNatFn f (n - toNatFn f (n - 2)) := by
  have hn_pos : 0 < n := by omega
  let np : ℕ+ := ⟨n, hn_pos⟩
  have h2lt : (2 : ℕ+) < np := by
    rw [← PNat.coe_lt_coe]
    exact hn
  obtain ⟨h1, h2, hrec⟩ := hf.2.2 np h2lt
  have hsub1 : np - 1 = (⟨n - 1, by omega⟩ : ℕ+) := by
    apply PNat.eq
    rw [PNat.sub_coe, if_pos (by rw [← PNat.coe_lt_coe]; change 1 < n; omega)]
    rfl
  have hsub2 : np - 2 = (⟨n - 2, by omega⟩ : ℕ+) := by
    apply PNat.eq
    rw [PNat.sub_coe, if_pos h2lt]
    rfl
  have h1n : toNatFn f (n - 1) < n := by
    rw [toNatFn_pos f (by omega), ← hsub1]
    exact h1
  have h2n : toNatFn f (n - 2) < n := by
    rw [toNatFn_pos f (by omega), ← hsub2]
    exact h2
  have hsuba : np - f (np - 1) = (⟨n - toNatFn f (n - 1), by omega⟩ : ℕ+) := by
    apply PNat.eq
    rw [PNat.sub_coe, if_pos h1]
    change n - (f (np - 1) : ℕ) = n - toNatFn f (n - 1)
    rw [toNatFn_pos f (by omega), hsub1]
  have hsubb : np - f (np - 2) = (⟨n - toNatFn f (n - 2), by omega⟩ : ℕ+) := by
    apply PNat.eq
    rw [PNat.sub_coe, if_pos h2]
    change n - (f (np - 2) : ℕ) = n - toNatFn f (n - 2)
    rw [toNatFn_pos f (by omega), hsub2]
  refine ⟨h1n, h2n, ?_⟩
  have hrec_val : (f np : ℕ) = (f (np - f (np - 1)) : ℕ) + (f (np - f (np - 2)) : ℕ) := by
    rw [hrec, PNat.add_coe]
  rw [hsuba, hsubb] at hrec_val
  rw [toNatFn_pos f hn_pos, toNatFn_pos f (by omega : 0 < n - toNatFn f (n - 1)),
      toNatFn_pos f (by omega : 0 < n - toNatFn f (n - 2))]
  exact hrec_val

private lemma toNatFn_le_self {f : ℕ+ → ℕ+} (hf : Erdos422.IsHofstadterQ f) (n : ℕ) :
    toNatFn f n ≤ n := by
  by_cases h0 : n = 0
  · subst h0; simp [toNatFn]
  · by_cases h1 : n = 1
    · subst h1; rw [toNatFn_one hf]
    · have hrec := (toNatFn_rec hf (n := n + 1) (by omega)).1
      simpa [Nat.add_sub_cancel] using Nat.le_of_lt_succ hrec

private lemma qRef_step :
    ∀ n ∈ Finset.Icc 3 50,
      qRef (n - 1) < n ∧ qRef (n - 2) < n ∧
      qRef n = qRef (n - qRef (n - 1)) + qRef (n - qRef (n - 2)) := by
  decide

private lemma qRef_ge_eight : ∀ n ∈ Finset.Icc 12 50, 8 ≤ qRef n := by decide

private lemma qRef_le_eight : ∀ n ∈ Finset.Icc 1 14, qRef n ≤ 8 := by decide

private lemma qRef_le_ten : ∀ n ∈ Finset.Icc 1 17, qRef n ≤ 10 := by decide

private lemma iraeeee_pairs :
    ∀ a ∈ Finset.Icc 1 11, ∀ b ∈ Finset.Icc 2 11,
      qRef a + qRef b ≤ 7 → 8 ≤ qRef (b - 1) + a - 1 →
      (qRef (b - 1) + a - 1 ≤ 10 ∧ b ≤ 5) ∨
      (a = 11 ∧ b = 2 ∧ qRef (b - 1) + a - 1 = 11) := by
  decide

private lemma toNatFn_eq_qRef {f : ℕ+ → ℕ+} (hf : Erdos422.IsHofstadterQ f) :
    ∀ n : ℕ, n ≤ 50 → toNatFn f n = qRef n := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro hn50
    by_cases h0 : n = 0
    · subst h0; simp [toNatFn, qRef, qTab]
    · by_cases h1 : n = 1
      · subst h1; rw [toNatFn_one hf]; rfl
      · by_cases h2 : n = 2
        · subst h2; rw [toNatFn_two hf]; rfl
        · have hn3 : 3 ≤ n := by omega
          have hmem : n ∈ Finset.Icc 3 50 := Finset.mem_Icc.mpr ⟨hn3, hn50⟩
          obtain ⟨hr1, hr2, hreq⟩ := qRef_step n hmem
          obtain ⟨_, _, hqeq⟩ := toNatFn_rec hf hn3
          have hnm1 : toNatFn f (n - 1) = qRef (n - 1) := ih (n - 1) (by omega) (by omega)
          have hnm2 : toNatFn f (n - 2) = qRef (n - 2) := ih (n - 2) (by omega) (by omega)
          have h1ge : 1 ≤ toNatFn f (n - 1) := toNatFn_ge_one f (by omega)
          have h2ge : 1 ≤ toNatFn f (n - 2) := toNatFn_ge_one f (by omega)
          have ha_eq : toNatFn f (n - qRef (n - 1)) = qRef (n - qRef (n - 1)) :=
            ih (n - qRef (n - 1)) (by omega) (by omega)
          have hb_eq : toNatFn f (n - qRef (n - 2)) = qRef (n - qRef (n - 2)) :=
            ih (n - qRef (n - 2)) (by omega) (by omega)
          rw [hqeq, hnm1, hnm2, ha_eq, hb_eq, hreq]

private lemma pack_witness (f : ℕ+ → ℕ+) {q : ℕ → ℕ} (hq : q = toNatFn f) {t : ℕ}
    (ht12 : 12 ≤ t) (hlo : 8 ≤ q t) (hhi : q t ≤ 10)
    (hjump : 25 ≤ q (t + 1)) :
    ∃ u : ℕ+, 12 ≤ (u : ℕ) ∧ 8 ≤ (f u : ℕ) ∧ (f u : ℕ) ≤ 10 ∧ 25 ≤ (f (u + 1) : ℕ) := by
  subst hq
  refine ⟨⟨t, by omega⟩, ht12, ?_, ?_, ?_⟩
  · simpa [toNatFn_pos f (by omega : 0 < t)] using hlo
  · simpa [toNatFn_pos f (by omega : 0 < t)] using hhi
  · have hsucc : (⟨t, by omega⟩ + 1 : ℕ+) = ⟨t + 1, by omega⟩ := rfl
    rw [hsucc]
    simpa [toNatFn_pos f (by omega : 0 < t + 1)] using hjump

end Erdos422FirstHitJump7

open Erdos422FirstHitJump7 in
theorem OMA.solution : OMA.R_Erdos422_erdos_422_R2_H1_R2.H1 := by
  classical
  intro f hf ⟨n0, hn0⟩
  let q := toNatFn f
  have hq_rec : ∀ n, 3 ≤ n → q (n - 1) < n ∧ q (n - 2) < n ∧
      q n = q (n - q (n - 1)) + q (n - q (n - 2)) := fun _ hn => toNatFn_rec hf hn
  have hq_le : ∀ n, q n ≤ n := toNatFn_le_self hf
  have hq_ge1 : ∀ n, 1 ≤ n → 1 ≤ q n := fun _ hn => toNatFn_ge_one f hn
  have hprefix : ∀ n, n ≤ 50 → q n = qRef n := toNatFn_eq_qRef hf
  have hn0_q : q (n0 : ℕ) = 7 := by
    dsimp [q]
    rw [toNatFn_pos f n0.pos]
    exact congrArg PNat.val hn0
  have hn0_ge12 : 12 ≤ (n0 : ℕ) := by
    by_contra hlt
    have hle11 : (n0 : ℕ) ≤ 11 := by omega
    have hqref := hprefix (n0 : ℕ) (by omega)
    have hle6 : qRef (n0 : ℕ) ≤ 6 := by
      have hpos := n0.pos
      have : ∀ k ∈ Finset.Icc 1 11, qRef k ≤ 6 := by decide
      exact this (n0 : ℕ) (Finset.mem_Icc.mpr ⟨hpos, hle11⟩)
    omega
  have hex : ∃ m : ℕ, 12 ≤ m ∧ q m ≤ 7 := ⟨(n0 : ℕ), hn0_ge12, by omega⟩
  let m : ℕ := Nat.find hex
  have hm_spec : 12 ≤ m ∧ q m ≤ 7 := Nat.find_spec hex
  have hm_min : ∀ k : ℕ, 12 ≤ k → k < m → 8 ≤ q k := by
    intro k hk12 hkm
    by_contra hlt
    exact Nat.find_min hex hkm ⟨hk12, by omega⟩
  have hm51 : 51 ≤ m := by
    by_contra hlt
    have hge8 : 8 ≤ qRef m := qRef_ge_eight m (Finset.mem_Icc.mpr ⟨hm_spec.1, by omega⟩)
    have heq := hprefix m (by omega)
    omega
  obtain ⟨hqm1_lt, hqm2_lt, hqm_rec⟩ := hq_rec m (by omega)
  let a : ℕ := m - q (m - 1)
  let b : ℕ := m - q (m - 2)
  have ha1 : 1 ≤ a := by dsimp [a]; omega
  have hb1 : 1 ≤ b := by dsimp [b]; omega
  have hqm1_ge : 1 ≤ q (m - 1) := hq_ge1 (m - 1) (by omega)
  have hqm2_ge : 1 ≤ q (m - 2) := hq_ge1 (m - 2) (by omega)
  have ha_lt_m : a < m := by dsimp [a]; omega
  have hb_lt_m : b < m := by dsimp [b]; omega
  have hqa_ge1 : 1 ≤ q a := hq_ge1 a ha1
  have hqb_ge1 : 1 ≤ q b := hq_ge1 b hb1
  have hqa_le6 : q a ≤ 6 := by
    have : q m = q a + q b := hqm_rec
    omega
  have hqb_le6 : q b ≤ 6 := by
    have : q m = q a + q b := hqm_rec
    omega
  have ha_le11 : a ≤ 11 := by
    by_contra hgt
    have := hm_min a (by omega) ha_lt_m
    omega
  have hb_le11 : b ≤ 11 := by
    by_contra hgt
    have := hm_min b (by omega) hb_lt_m
    omega
  -- Recurrence at m - 1 gives b >= 2 and Iraeeee's predecessor inequality
  obtain ⟨hpm1_lt, hpm2_lt, hpm1_rec⟩ := hq_rec (m - 1) (by omega)
  have hb2 : 2 ≤ b := by
    have hsub : m - 1 - 1 = m - 2 := by omega
    rw [hsub] at hpm1_lt
    dsimp [b]
    omega
  have hqm1_eq : q (m - 1) = m - a := by dsimp [a]; omega
  have hqm2_eq : q (m - 2) = m - b := by dsimp [b]; omega
  have hbm1_eq : m - 1 - q (m - 1 - 1) = b - 1 := by
    have : m - 1 - 1 = m - 2 := by omega
    rw [this]; dsimp [b]; omega
  have hm1_m3_eq : m - 1 - 2 = m - 3 := by omega
  have hpm1_rew : m - a = q (b - 1) + q (m - 1 - q (m - 3)) := by
    rw [← hqm1_eq, hpm1_rec, hbm1_eq, hm1_m3_eq]
  have hle_tail : q (m - 1 - q (m - 3)) ≤ m - 1 - q (m - 3) := hq_le _
  have hqm3_ge8 : 8 ≤ q (m - 3) := hm_min (m - 3) (by omega) (by omega)
  have hqm3_lt_m1 : q (m - 3) < m - 1 := by
    rw [← hm1_m3_eq]; exact hpm2_lt
  have hqm3_ub : q (m - 3) ≤ q (b - 1) + a - 1 := by omega
  have hqa_ref : q a = qRef a := hprefix a (by omega)
  have hqb_ref : q b = qRef b := hprefix b (by omega)
  have hqbm1_ref : q (b - 1) = qRef (b - 1) := hprefix (b - 1) (by omega)
  have hsum_ref : qRef a + qRef b ≤ 7 := by
    have : q m = q a + q b := hqm_rec
    omega
  have hub_ge8 : 8 ≤ qRef (b - 1) + a - 1 := by omega
  rcases iraeeee_pairs a (Finset.mem_Icc.mpr ⟨ha1, ha_le11⟩)
      b (Finset.mem_Icc.mpr ⟨hb2, hb_le11⟩) hsum_ref hub_ge8 with
      ⟨hub_le10, hb_le5⟩ | ⟨ha11, hb2_eq, hub11⟩
  · -- Direct jump at t = m - 3
    have hm3_succ : m - 3 + 1 = m - 2 := by omega
    refine pack_witness f (q := q) rfl (t := m - 3) (by omega) hqm3_ge8 (by omega) ?_
    rw [hm3_succ, hqm2_eq]
    omega
  · -- Corner (a, b) = (11, 2): either q (m - 3) <= 10 (direct jump) or q (m - 3) = 11 (Katsurado cascade)
    by_cases hqm3_le10 : q (m - 3) ≤ 10
    · have hm3_succ : m - 3 + 1 = m - 2 := by omega
      refine pack_witness f (q := q) rfl (t := m - 3) (by omega) hqm3_ge8 hqm3_le10 ?_
      rw [hm3_succ, hqm2_eq]
      omega
    · have hqm3_eq11 : q (m - 3) = 11 := by omega
      have hqbm1_eq1 : q (b - 1) = 1 := by
        rw [hb2_eq]
        exact toNatFn_one hf
      -- From m - 11 = 1 + q (m - 12), deduce q k = k for k = m - 12
      let k : ℕ := m - 12
      have hk_ge39 : 39 ≤ k := by dsimp [k]; omega
      have hqk_eq_k : q k = k := by
        have h1 : m - 1 - q (m - 3) = k := by dsimp [k]; omega
        rw [ha11, hqbm1_eq1, h1] at hpm1_rew
        dsimp [k] at hpm1_rew ⊢
        omega
      -- Recurrence at m - 3 gives u = m - 3 - q (m - 4) >= 1 and q u <= 10
      obtain ⟨hm3_lt1, hm3_lt2, hm3_rec⟩ := hq_rec (m - 3) (by omega)
      have hm3_m1 : m - 3 - 1 = m - 4 := by omega
      rw [hm3_m1] at hm3_lt1 hm3_rec
      let u : ℕ := m - 3 - q (m - 4)
      have hu_ge1 : 1 ≤ u := by dsimp [u]; omega
      have hqm4_ge8 : 8 ≤ q (m - 4) := hm_min (m - 4) (by omega) (by omega)
      have hu_lt_m : u < m := by dsimp [u]; omega
      have hqu_le10 : q u ≤ 10 := by
        have hv_ge1 : 1 ≤ q (m - 3 - q (m - 3 - 2)) := hq_ge1 _ (by omega)
        change q (m - 3) = q u + q (m - 3 - q (m - 3 - 2)) at hm3_rec
        omega
      -- Recurrence at m - 2 gives q (k - 1) + q (u + 1) = m - 2 = k + 10
      obtain ⟨_, _, hm2_rec⟩ := hq_rec (m - 2) (by omega)
      have h1_idx : m - 2 - q (m - 2 - 1) = k - 1 := by
        have : m - 2 - 1 = m - 3 := by omega
        rw [this, hqm3_eq11]
        dsimp [k]; omega
      have h2_idx : m - 2 - q (m - 2 - 2) = u + 1 := by
        have : m - 2 - 2 = m - 4 := by omega
        rw [this]
        dsimp [u]; omega
      have hku_sum : q (k - 1) + q (u + 1) = k + 10 := by
        rw [h1_idx, h2_idx, hqm2_eq, hb2_eq] at hm2_rec
        dsimp [k] at hm2_rec ⊢
        omega
      -- Recurrence at k gives r = k - q (k - 1) >= 1 and q (k - 2) <= q r
      obtain ⟨hk_lt1, hk_lt2, hk_rec⟩ := hq_rec k (by omega)
      let r : ℕ := k - q (k - 1)
      have hr_ge1 : 1 ≤ r := by dsimp [r]; omega
      have hqu1_eq : q (u + 1) = r + 10 := by dsimp [r]; omega
      have hu1_ge18 : 18 ≤ u + 1 := by
        by_contra hlt
        have hle10 : qRef (u + 1) ≤ 10 := qRef_le_ten (u + 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
        have heq := hprefix (u + 1) (by omega)
        omega
      have hu_ge12 : 12 ≤ u := by omega
      have hqu_ge8 : 8 ≤ q u := hm_min u hu_ge12 hu_lt_m
      by_cases hr15 : 15 ≤ r
      · -- Branch 1: large jump at t = u
        exact pack_witness f (q := q) rfl (t := u) hu_ge12 hqu_ge8 hqu_le10 (by omega)
      · -- Branch 2: r <= 14 forces q (k - 2) <= q r <= 8 and large jump at t = k - 2
        have hr_le14 : r ≤ 14 := by omega
        have hqr_le8 : q r ≤ 8 := by
          rw [hprefix r (by omega)]
          exact qRef_le_eight r (Finset.mem_Icc.mpr ⟨hr_ge1, hr_le14⟩)
        have hqk2_le : q (k - 2) ≤ q r := by
          have htail : q (k - q (k - 2)) ≤ k - q (k - 2) := hq_le _
          change q k = q r + q (k - q (k - 2)) at hk_rec
          omega
        have hqk2_ge8 : 8 ≤ q (k - 2) := hm_min (k - 2) (by dsimp [k]; omega) (by dsimp [k]; omega)
        have hk2_succ : k - 2 + 1 = k - 1 := by omega
        refine pack_witness f (q := q) rfl (t := k - 2) (by omega) hqk2_ge8 (by omega) ?_
        rw [hk2_succ]
        dsimp [r] at hr_le14
        omega
