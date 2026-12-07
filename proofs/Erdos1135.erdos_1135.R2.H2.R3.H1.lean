import OMAReductions.R_Erdos1135_erdos_1135_R2_H2_R3
import Mathlib

namespace OMA.Erdos1135R2H2R3H1

private lemma pow2_split (n : ℕ) : 2 ^ (n / 2) * 2 ^ (n - n / 2) = 2 ^ n := by
  rw [← pow_add]
  congr 1
  omega

private lemma elim_case (k s k0 : ℕ)
    (hlt : 3 ^ s < 2 ^ k)
    (hle : 2 ^ k * 2048 ^ s ≤ 6145 ^ s)
    (h1 : 2 ^ ((k0 - 1) / 2) * 2 ^ (k0 - 1 - (k0 - 1) / 2) ≤ 3 ^ s)
    (h2 : 6145 ^ s < 2 ^ (k0 / 2) * 2 ^ (k0 - k0 / 2) * 2048 ^ s) : False := by
  rw [pow2_split (k0 - 1)] at h1
  rw [pow2_split k0] at h2
  by_cases hk : k < k0
  · have hpow : 2 ^ k ≤ 2 ^ (k0 - 1) := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  · have hpow : 2 ^ k0 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) (by omega)
    have hmul : 2 ^ k0 * 2048 ^ s ≤ 2 ^ k * 2048 ^ s := Nat.mul_le_mul_right _ hpow
    omega

private lemma check_list_ok (L : List (ℕ × ℕ))
    (hL : L.all (fun p =>
      decide (2 ^ ((p.2 - 1) / 2) * 2 ^ (p.2 - 1 - (p.2 - 1) / 2) ≤ 3 ^ p.1) &&
      decide (6145 ^ p.1 < 2 ^ (p.2 / 2) * 2 ^ (p.2 - p.2 / 2) * 2048 ^ p.1)) = true)
    (k s : ℕ) (hlt : 3 ^ s < 2 ^ k) (hle : 2 ^ k * 2048 ^ s ≤ 6145 ^ s)
    (hmem : ∃ p ∈ L, p.1 = s) : False := by
  rcases hmem with ⟨⟨s', k0⟩, hpmem, rfl⟩
  have hp := List.all_eq_true.mp hL (s', k0) hpmem
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hp
  exact elim_case k s' k0 hlt hle hp.1 hp.2

private def pairs1 : List (ℕ × ℕ) :=
  [(136, 216), (137, 218), (138, 219), (139, 221), (140, 222),
   (141, 224), (142, 226), (143, 227), (144, 229), (145, 230)]

private def pairs2 : List (ℕ × ℕ) :=
  [(146, 232), (148, 235), (149, 237), (150, 238), (151, 240),
   (152, 241), (153, 243), (154, 245), (155, 246), (156, 248)]

private def pairs3 : List (ℕ × ℕ) :=
  [(157, 249), (158, 251), (159, 253), (160, 254), (161, 256),
   (162, 257), (163, 259), (164, 260), (165, 262), (166, 264)]

private def pairs4 : List (ℕ × ℕ) :=
  [(167, 265), (168, 267), (169, 268), (170, 270), (171, 272),
   (172, 273), (173, 275), (174, 276), (175, 278), (176, 279)]

private def pairs5 : List (ℕ × ℕ) :=
  [(177, 281), (178, 283), (179, 284), (180, 286), (181, 287),
   (182, 289), (183, 291), (184, 292), (185, 294), (186, 295), (187, 297)]

private lemma ok1 : pairs1.all (fun p =>
    decide (2 ^ ((p.2 - 1) / 2) * 2 ^ (p.2 - 1 - (p.2 - 1) / 2) ≤ 3 ^ p.1) &&
    decide (6145 ^ p.1 < 2 ^ (p.2 / 2) * 2 ^ (p.2 - p.2 / 2) * 2048 ^ p.1)) = true := by
  decide

private lemma ok2 : pairs2.all (fun p =>
    decide (2 ^ ((p.2 - 1) / 2) * 2 ^ (p.2 - 1 - (p.2 - 1) / 2) ≤ 3 ^ p.1) &&
    decide (6145 ^ p.1 < 2 ^ (p.2 / 2) * 2 ^ (p.2 - p.2 / 2) * 2048 ^ p.1)) = true := by
  decide

private lemma ok3 : pairs3.all (fun p =>
    decide (2 ^ ((p.2 - 1) / 2) * 2 ^ (p.2 - 1 - (p.2 - 1) / 2) ≤ 3 ^ p.1) &&
    decide (6145 ^ p.1 < 2 ^ (p.2 / 2) * 2 ^ (p.2 - p.2 / 2) * 2048 ^ p.1)) = true := by
  decide

private lemma ok4 : pairs4.all (fun p =>
    decide (2 ^ ((p.2 - 1) / 2) * 2 ^ (p.2 - 1 - (p.2 - 1) / 2) ≤ 3 ^ p.1) &&
    decide (6145 ^ p.1 < 2 ^ (p.2 / 2) * 2 ^ (p.2 - p.2 / 2) * 2048 ^ p.1)) = true := by
  decide

private lemma ok5 : pairs5.all (fun p =>
    decide (2 ^ ((p.2 - 1) / 2) * 2 ^ (p.2 - 1 - (p.2 - 1) / 2) ≤ 3 ^ p.1) &&
    decide (6145 ^ p.1 < 2 ^ (p.2 / 2) * 2 ^ (p.2 - p.2 / 2) * 2048 ^ p.1)) = true := by
  decide

private lemma mem_pairs (s : ℕ) (h136 : 136 ≤ s) (h187 : s ≤ 187) (hne : s ≠ 147) :
    (∃ p ∈ pairs1, p.1 = s) ∨ (∃ p ∈ pairs2, p.1 = s) ∨
    (∃ p ∈ pairs3, p.1 = s) ∨ (∃ p ∈ pairs4, p.1 = s) ∨
    (∃ p ∈ pairs5, p.1 = s) := by
  have h : (pairs1 ++ pairs2 ++ pairs3 ++ pairs4 ++ pairs5).any (fun p => p.1 == s) = true := by
    interval_cases s <;> first | contradiction | decide
  rcases List.any_eq_true.mp h with ⟨p, hpmem, hpeq⟩
  have hps : p.1 = s := eq_of_beq hpeq
  simp only [List.mem_append] at hpmem
  rcases hpmem with (((h1 | h2) | h3) | h4) | h5
  · exact Or.inl ⟨p, h1, hps⟩
  · exact Or.inr (Or.inl ⟨p, h2, hps⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨p, h3, hps⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨p, h4, hps⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨p, h5, hps⟩)))

end OMA.Erdos1135R2H2R3H1

theorem OMA.solution : OMA.R_Erdos1135_erdos_1135_R2_H2_R3.H1 := by
  intro k _ S _ _ h136 h187 hne hlt hle
  exfalso
  rcases OMA.Erdos1135R2H2R3H1.mem_pairs S.card h136 h187 hne with h1 | h2 | h3 | h4 | h5
  · exact OMA.Erdos1135R2H2R3H1.check_list_ok OMA.Erdos1135R2H2R3H1.pairs1
      OMA.Erdos1135R2H2R3H1.ok1 k S.card hlt hle h1
  · exact OMA.Erdos1135R2H2R3H1.check_list_ok OMA.Erdos1135R2H2R3H1.pairs2
      OMA.Erdos1135R2H2R3H1.ok2 k S.card hlt hle h2
  · exact OMA.Erdos1135R2H2R3H1.check_list_ok OMA.Erdos1135R2H2R3H1.pairs3
      OMA.Erdos1135R2H2R3H1.ok3 k S.card hlt hle h3
  · exact OMA.Erdos1135R2H2R3H1.check_list_ok OMA.Erdos1135R2H2R3H1.pairs4
      OMA.Erdos1135R2H2R3H1.ok4 k S.card hlt hle h4
  · exact OMA.Erdos1135R2H2R3H1.check_list_ok OMA.Erdos1135R2H2R3H1.pairs5
      OMA.Erdos1135R2H2R3H1.ok5 k S.card hlt hle h5
