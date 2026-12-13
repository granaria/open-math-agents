import OMAReductions.R_oeis_a189760_R1

-- Step oeis-a189760.R1.H1: hypothesis H1 of reduction oeis-a189760.R1
-- Credit: @granaria

namespace OMA.Proof_oeis_a189760_R1_H1

open OMA.S_oeis_a189760 OMA.R_oeis_a189760_R1

private def modPowAux (m : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, acc => acc
  | fuel + 1, b, e, acc =>
    if Nat.beq e 0 then acc
    else
      let acc' := if Nat.beq (Nat.mod e 2) 1 then Nat.mod (Nat.mul acc b) m else acc
      modPowAux m fuel (Nat.mod (Nat.mul b b) m) (Nat.div e 2) acc'

private lemma modPowAux_eq (m : ℕ) :
    ∀ fuel b e acc, e < 2 ^ fuel →
      modPowAux m fuel b e acc % m = (acc * b ^ e) % m := by
  intro fuel
  induction fuel with
  | zero =>
    intro b e acc he
    have he0 : e = 0 := by omega
    subst he0
    simp [modPowAux]
  | succ f ih =>
    intro b e acc he
    unfold modPowAux
    by_cases he0 : e = 0
    · subst he0
      simp
    · have hbeq : Nat.beq e 0 = false := by
        cases h : Nat.beq e 0
        · rfl
        · exact absurd (Nat.eq_of_beq_eq_true h) he0
      simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
      have hlt : e / 2 < 2 ^ f := by
        rw [pow_succ'] at he
        omega
      change modPowAux m f (b * b % m) (e / 2)
        (if Nat.beq (e % 2) 1 = true then acc * b % m else acc) % m = acc * b ^ e % m
      rw [ih _ _ _ hlt]
      change ((if Nat.beq (e % 2) 1 = true then acc * b % m else acc) *
        (b * b % m) ^ (e / 2)) % m = (acc * b ^ e) % m
      have hsq : (b * b % m) ^ (e / 2) ≡ (b * b) ^ (e / 2) [MOD m] :=
        (Nat.mod_modEq (b * b) m).pow (e / 2)
      have hsq2 : (b * b) ^ (e / 2) = b ^ (2 * (e / 2)) := by
        rw [← pow_two, ← pow_mul]
      by_cases hodd : e % 2 = 1
      · have hb1 : Nat.beq (e % 2) 1 = true := by rw [hodd]; rfl
        simp only [hb1, ↓reduceIte]
        have hm1 : acc * b % m ≡ acc * b [MOD m] := Nat.mod_modEq _ _
        have hmul := hm1.mul hsq
        rw [hsq2] at hmul
        change (acc * b % m * (b * b % m) ^ (e / 2)) % m =
          (acc * b * b ^ (2 * (e / 2))) % m at hmul
        rw [hmul, mul_assoc, ← pow_succ']
        have heq : 2 * (e / 2) + 1 = e := by omega
        rw [heq]
      · have heven : e % 2 = 0 := by omega
        have hb0 : Nat.beq (e % 2) 1 = false := by rw [heven]; rfl
        simp only [hb0, Bool.false_eq_true, ↓reduceIte]
        have hmul := (Nat.ModEq.refl acc).mul hsq
        rw [hsq2] at hmul
        change (acc * (b * b % m) ^ (e / 2)) % m =
          (acc * b ^ (2 * (e / 2))) % m at hmul
        rw [hmul]
        have heq : 2 * (e / 2) = e := by omega
        rw [heq]

private def prodPow : List (ℕ × ℕ) → ℕ
  | [] => 1
  | (q, e) :: tl => q ^ e * prodPow tl

private lemma prodPow_ne_zero :
    ∀ l : List (ℕ × ℕ), (∀ x ∈ l, x.1.Prime) → prodPow l ≠ 0 := by
  intro l hl
  induction l with
  | nil => simp [prodPow]
  | cons hd tl ih =>
    simp only [prodPow]
    exact mul_ne_zero (pow_ne_zero _ (hl hd List.mem_cons_self).ne_zero)
      (ih fun x hx => hl x (List.mem_cons_of_mem _ hx))

private lemma coprime_prodPow {q : ℕ} (hq : q.Prime) :
    ∀ (l : List (ℕ × ℕ)), (∀ x ∈ l, x.1.Prime ∧ q ≠ x.1) →
      q.Coprime (prodPow l) := by
  intro l hl
  induction l with
  | nil => simp [prodPow]
  | cons hd tl ih =>
    simp only [prodPow]
    have hhd := hl hd List.mem_cons_self
    have hc1 : q.Coprime hd.1 := (Nat.coprime_primes hq hhd.1).mpr hhd.2
    exact (hc1.pow_right hd.2).mul_right (ih fun x hx => hl x (List.mem_cons_of_mem _ hx))

private lemma prime_pow_dvd_orderOf {p n a q e : ℕ} [Fact p.Prime]
    (hn1 : 1 < n) (hp : p ∣ n) (hF : q ^ e ∣ n - 1) (hq : q.Prime)
    (h1 : a ^ (n - 1) % n = 1)
    (hgcd : Nat.gcd (a ^ ((n - 1) / q) % n + n - 1) n = 1) :
    q ^ e ∣ orderOf (a : ZMod p) := by
  have hp' : p.Prime := Fact.out
  have hcast_mod : ∀ x : ℕ, ((x % n : ℕ) : ZMod p) = (x : ZMod p) := by
    intro x
    have hmod : x % n ≡ x [MOD p] := (Nat.mod_modEq x n).of_dvd hp
    exact (ZMod.natCast_eq_natCast_iff _ _ _).mpr hmod
  have hapow : (a : ZMod p) ^ (n - 1) = 1 := by
    rw [← Nat.cast_pow, ← hcast_mod, h1, Nat.cast_one]
  have hd_dvd : orderOf (a : ZMod p) ∣ n - 1 := orderOf_dvd_of_pow_eq_one hapow
  have hnot : ¬ orderOf (a : ZMod p) ∣ (n - 1) / q := by
    intro hdiv
    have haq : (a : ZMod p) ^ ((n - 1) / q) = 1 :=
      orderOf_dvd_iff_pow_eq_one.mp hdiv
    set r := a ^ ((n - 1) / q) % n
    have hr : (r : ZMod p) = 1 := by
      dsimp [r]
      rw [hcast_mod, Nat.cast_pow, haq]
    have hge : 1 ≤ r + n := by omega
    have hzero : ((r + n - 1 : ℕ) : ZMod p) = 0 := by
      rw [Nat.cast_sub hge, Nat.cast_add, hr, (ZMod.natCast_eq_zero_iff n p).mpr hp,
        Nat.cast_one]
      ring
    have hpd1 : p ∣ r + n - 1 := (ZMod.natCast_eq_zero_iff _ p).mp hzero
    have hpdg : p ∣ Nat.gcd (r + n - 1) n := Nat.dvd_gcd hpd1 hp
    rw [hgcd] at hpdg
    exact hp'.not_dvd_one hpdg
  cases e with
  | zero => simp
  | succ e' =>
    have hq_dvd : q ∣ n - 1 := dvd_trans (dvd_pow_self q (Nat.succ_ne_zero e')) hF
    obtain ⟨t, ht⟩ := hd_dvd
    have hqt : ¬ q ∣ t := by
      rintro ⟨t', rfl⟩
      apply hnot
      refine ⟨t', ?_⟩
      have hmul : q * ((n - 1) / q) = q * (orderOf (a : ZMod p) * t') := by
        rw [Nat.mul_div_cancel' hq_dvd, ht]; ring
      exact Nat.eq_of_mul_eq_mul_left hq.pos hmul
    have hcop : Nat.Coprime (q ^ (e' + 1)) t :=
      (hq.coprime_iff_not_dvd.mpr hqt).pow_left (e' + 1)
    rw [ht] at hF
    exact hcop.dvd_of_dvd_mul_right hF

private lemma prodPow_dvd_orderOf {p n a : ℕ} [Fact p.Prime]
    (hn1 : 1 < n) (hp : p ∣ n) (h1 : a ^ (n - 1) % n = 1) :
    ∀ (l : List (ℕ × ℕ)),
      prodPow l ∣ n - 1 →
      l.Pairwise (fun x y => x.1 ≠ y.1) →
      (∀ x ∈ l, x.1.Prime ∧ Nat.gcd (a ^ ((n - 1) / x.1) % n + n - 1) n = 1) →
      prodPow l ∣ orderOf (a : ZMod p) := by
  intro l
  induction l with
  | nil => intros; simp [prodPow]
  | cons hd tl ih =>
    intro hF hpw hall
    rcases List.pairwise_cons.mp hpw with ⟨hne, hpw_tl⟩
    have hhd := hall hd List.mem_cons_self
    have hall_tl : ∀ x ∈ tl, x.1.Prime ∧ Nat.gcd (a ^ ((n - 1) / x.1) % n + n - 1) n = 1 :=
      fun x hx => hall x (List.mem_cons_of_mem _ hx)
    simp only [prodPow] at hF ⊢
    have hd1 : hd.1 ^ hd.2 ∣ orderOf (a : ZMod p) :=
      prime_pow_dvd_orderOf hn1 hp (dvd_trans (dvd_mul_right _ _) hF) hhd.1 h1 hhd.2
    have hd2 : prodPow tl ∣ orderOf (a : ZMod p) :=
      ih (dvd_trans (dvd_mul_left _ _) hF) hpw_tl hall_tl
    have hcop : (hd.1 ^ hd.2).Coprime (prodPow tl) :=
      (coprime_prodPow hhd.1 tl (fun x hx => ⟨(hall_tl x hx).1, hne x hx⟩)).pow_left hd.2
    exact hcop.mul_dvd_of_dvd_of_dvd hd1 hd2

private lemma pocklington_prime {n a : ℕ} (l : List (ℕ × ℕ)) (fuel : ℕ)
    (hn1 : 1 < n) (hfuel : n - 1 < 2 ^ fuel)
    (hF_mod : (n - 1) % prodPow l = 0)
    (hF_sq : n < prodPow l * prodPow l)
    (hpw : l.Pairwise (fun x y => x.1 ≠ y.1))
    (h1 : modPowAux n fuel a (n - 1) 1 % n = 1)
    (hall : ∀ x ∈ l, x.1.Prime ∧
      Nat.gcd (modPowAux n fuel a ((n - 1) / x.1) 1 % n + n - 1) n = 1) :
    n.Prime := by
  have hF_dvd : prodPow l ∣ n - 1 := Nat.dvd_of_mod_eq_zero hF_mod
  have hmod1 : a ^ (n - 1) % n = 1 := by
    have := modPowAux_eq n fuel a (n - 1) 1 hfuel
    rw [h1, one_mul] at this
    exact this.symm
  have hall' : ∀ x ∈ l, x.1.Prime ∧ Nat.gcd (a ^ ((n - 1) / x.1) % n + n - 1) n = 1 := by
    intro x hx
    obtain ⟨hxp, hxg⟩ := hall x hx
    refine ⟨hxp, ?_⟩
    have hlt : (n - 1) / x.1 < 2 ^ fuel := lt_of_le_of_lt (Nat.div_le_self _ _) hfuel
    have hm := modPowAux_eq n fuel a ((n - 1) / x.1) 1 hlt
    rw [one_mul] at hm
    rwa [← hm]
  by_contra hnp
  set p := n.minFac
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have : Fact p.Prime := ⟨hp⟩
  have hpd : p ∣ n := Nat.minFac_dvd n
  have hpsq : p * p ≤ n := by
    simpa [pow_two] using Nat.minFac_sq_le_self (by omega) hnp
  have hFdvd : prodPow l ∣ orderOf (a : ZMod p) :=
    prodPow_dvd_orderOf hn1 hpd hmod1 l hF_dvd hpw hall'
  have ha0 : (a : ZMod p) ≠ 0 := by
    intro h0
    have hcast_mod : ((a ^ (n - 1) % n : ℕ) : ZMod p) = ((a ^ (n - 1) : ℕ) : ZMod p) :=
      (ZMod.natCast_eq_natCast_iff _ _ _).mpr ((Nat.mod_modEq _ n).of_dvd hpd)
    rw [hmod1, Nat.cast_one, Nat.cast_pow, h0, zero_pow (by omega : n - 1 ≠ 0)] at hcast_mod
    exact one_ne_zero hcast_mod
  have hfermat : (a : ZMod p) ^ (p - 1) = 1 := ZMod.pow_card_sub_one_eq_one ha0
  have hord_dvd : orderOf (a : ZMod p) ∣ p - 1 := orderOf_dvd_of_pow_eq_one hfermat
  have hF_le : prodPow l ≤ p - 1 :=
    Nat.le_of_dvd (Nat.sub_pos_of_lt hp.one_lt) (dvd_trans hFdvd hord_dvd)
  have hp2 : 2 ≤ p := hp.two_le
  have hF_lt : prodPow l < p := by omega
  nlinarith

private lemma arithmeticDerivative_prime_pow {p k : ℕ} (hp : p.Prime) (hk : 1 ≤ k) :
    arithmeticDerivative (p ^ k) = k * p ^ (k - 1) := by
  unfold arithmeticDerivative
  rw [Nat.primeFactors_pow p (by omega), hp.primeFactors, Finset.sum_singleton,
    Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul, hp.factorization_self, mul_one]
  have hpow : p ^ k / p = p ^ (k - 1) := by
    obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    simp [pow_succ, Nat.mul_div_cancel _ hp.pos]
  rw [hpow]

private lemma arithmeticDerivative_mul_coprime {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0)
    (hc : a.Coprime b) :
    arithmeticDerivative (a * b) = arithmeticDerivative a * b + a * arithmeticDerivative b := by
  unfold arithmeticDerivative
  rw [Nat.primeFactors_mul ha hb, Finset.sum_union (Nat.Coprime.disjoint_primeFactors hc)]
  congr 1
  · rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro p hp
    have hpd : p ∣ a := (Nat.mem_primeFactors.mp hp).2.1
    have hpnd : ¬ p ∣ b := fun h =>
      (Nat.mem_primeFactors.mp hp).1.not_dvd_one (hc.gcd_eq_one ▸ Nat.dvd_gcd hpd h)
    rw [Nat.factorization_mul ha hb, Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd hpnd, add_zero]
    rw [mul_comm a b, Nat.mul_div_assoc b hpd]
    ring
  · rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro p hp
    have hpd : p ∣ b := (Nat.mem_primeFactors.mp hp).2.1
    have hpnd : ¬ p ∣ a := fun h =>
      (Nat.mem_primeFactors.mp hp).1.not_dvd_one (hc.gcd_eq_one ▸ Nat.dvd_gcd h hpd)
    rw [Nat.factorization_mul ha hb, Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd hpnd, zero_add, Nat.mul_div_assoc a hpd]
    ring

private def derivPow : List (ℕ × ℕ) → ℕ
  | [] => 0
  | (p, e) :: tl => e * p ^ (e - 1) * prodPow tl + p ^ e * derivPow tl

private lemma arithmeticDerivative_prodPow :
    ∀ l : List (ℕ × ℕ),
      l.Pairwise (fun x y => x.1 ≠ y.1) →
      (∀ x ∈ l, x.1.Prime ∧ 1 ≤ x.2) →
      arithmeticDerivative (prodPow l) = derivPow l := by
  intro l
  induction l with
  | nil =>
    intros
    simp [arithmeticDerivative, prodPow, derivPow]
  | cons hd tl ih =>
    intro hpw hall
    rcases List.pairwise_cons.mp hpw with ⟨hne, hpw_tl⟩
    have hhd := hall hd List.mem_cons_self
    have hall_tl : ∀ x ∈ tl, x.1.Prime ∧ 1 ≤ x.2 :=
      fun x hx => hall x (List.mem_cons_of_mem _ hx)
    simp only [prodPow, derivPow]
    have ha0 : hd.1 ^ hd.2 ≠ 0 := pow_ne_zero _ hhd.1.ne_zero
    have hb0 : prodPow tl ≠ 0 := prodPow_ne_zero tl (fun x hx => (hall_tl x hx).1)
    have hcop : (hd.1 ^ hd.2).Coprime (prodPow tl) :=
      (coprime_prodPow hhd.1 tl (fun x hx => ⟨(hall_tl x hx).1, hne x hx⟩)).pow_left hd.2
    rw [arithmeticDerivative_mul_coprime ha0 hb0 hcop,
      arithmeticDerivative_prime_pow hhd.1 hhd.2, ih hpw_tl hall_tl]

-- Certified prime witnesses
private lemma pr_0 : Nat.Prime 2 := by decide +kernel
private lemma pr_1 : Nat.Prime 3 := by decide +kernel
private lemma pr_2 : Nat.Prime 5 := by decide +kernel
private lemma pr_3 : Nat.Prime 7 := by decide +kernel
private lemma pr_4 : Nat.Prime 11 := by decide +kernel
private lemma pr_5 : Nat.Prime 13 := by decide +kernel
private lemma pr_6 : Nat.Prime 17 := by decide +kernel
private lemma pr_7 : Nat.Prime 19 := by decide +kernel
private lemma pr_8 : Nat.Prime 23 := by decide +kernel
private lemma pr_9 : Nat.Prime 29 := by decide +kernel
private lemma pr_10 : Nat.Prime 31 := by decide +kernel
private lemma pr_11 : Nat.Prime 37 := by decide +kernel
private lemma pr_12 : Nat.Prime 41 := by decide +kernel
private lemma pr_13 : Nat.Prime 43 := by decide +kernel
private lemma pr_14 : Nat.Prime 47 := by decide +kernel
private lemma pr_15 : Nat.Prime 53 := by decide +kernel
private lemma pr_16 : Nat.Prime 59 := by decide +kernel
private lemma pr_17 : Nat.Prime 61 := by decide +kernel
private lemma pr_18 : Nat.Prime 67 := by decide +kernel
private lemma pr_19 : Nat.Prime 71 := by decide +kernel
private lemma pr_20 : Nat.Prime 73 := by decide +kernel
private lemma pr_21 : Nat.Prime 79 := by decide +kernel
private lemma pr_22 : Nat.Prime 83 := by decide +kernel
private lemma pr_23 : Nat.Prime 89 := by decide +kernel
private lemma pr_24 : Nat.Prime 97 := by decide +kernel
private lemma pr_25 : Nat.Prime 101 := by decide +kernel
private lemma pr_26 : Nat.Prime 103 := by decide +kernel
private lemma pr_27 : Nat.Prime 107 := by decide +kernel
private lemma pr_28 : Nat.Prime 109 := by decide +kernel
private lemma pr_29 : Nat.Prime 113 := by decide +kernel
private lemma pr_30 : Nat.Prime 127 := by decide +kernel
private lemma pr_31 : Nat.Prime 131 := by decide +kernel
private lemma pr_32 : Nat.Prime 137 := by decide +kernel
private lemma pr_33 : Nat.Prime 139 := by decide +kernel
private lemma pr_34 : Nat.Prime 149 := by decide +kernel
private lemma pr_35 : Nat.Prime 151 := by decide +kernel
private lemma pr_36 : Nat.Prime 163 := by decide +kernel
private lemma pr_37 : Nat.Prime 167 := by decide +kernel
private lemma pr_38 : Nat.Prime 173 := by decide +kernel
private lemma pr_39 : Nat.Prime 179 := by decide +kernel
private lemma pr_40 : Nat.Prime 181 := by decide +kernel
private lemma pr_41 : Nat.Prime 223 := by
  refine pocklington_prime (a := 3) [(2, 1), (3, 1), (37, 1)] 12
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl
  · exact ⟨pr_0, by decide +kernel⟩
  · exact ⟨pr_1, by decide +kernel⟩
  · exact ⟨pr_11, by decide +kernel⟩
private lemma pr_42 : Nat.Prime 229 := by
  refine pocklington_prime (a := 6) [(2, 2), (3, 1), (19, 1)] 12
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl
  · exact ⟨pr_0, by decide +kernel⟩
  · exact ⟨pr_1, by decide +kernel⟩
  · exact ⟨pr_7, by decide +kernel⟩
private lemma pr_43 : Nat.Prime 233 := by
  refine pocklington_prime (a := 3) [(2, 3), (29, 1)] 12
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl
  · exact ⟨pr_0, by decide +kernel⟩
  · exact ⟨pr_9, by decide +kernel⟩
private lemma pr_44 : Nat.Prime 239 := by
  refine pocklington_prime (a := 7) [(2, 1), (7, 1), (17, 1)] 12
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl
  · exact ⟨pr_0, by decide +kernel⟩
  · exact ⟨pr_3, by decide +kernel⟩
  · exact ⟨pr_6, by decide +kernel⟩
private lemma pr_45 : Nat.Prime 257 := by
  refine pocklington_prime (a := 3) [(2, 8)] 13
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  subst hx
  exact ⟨pr_0, by decide +kernel⟩
private lemma pr_46 : Nat.Prime 263 := by
  refine pocklington_prime (a := 5) [(2, 1), (131, 1)] 13
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl
  · exact ⟨pr_0, by decide +kernel⟩
  · exact ⟨pr_31, by decide +kernel⟩
private lemma pr_47 : Nat.Prime 281 := by
  refine pocklington_prime (a := 3) [(2, 3), (5, 1), (7, 1)] 13
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl
  · exact ⟨pr_0, by decide +kernel⟩
  · exact ⟨pr_2, by decide +kernel⟩
  · exact ⟨pr_3, by decide +kernel⟩
private lemma pr_48 : Nat.Prime 331 := by
  refine pocklington_prime (a := 3) [(2, 1), (3, 1), (5, 1), (11, 1)] 13
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl
  · exact ⟨pr_0, by decide +kernel⟩
  · exact ⟨pr_1, by decide +kernel⟩
  · exact ⟨pr_2, by decide +kernel⟩
  · exact ⟨pr_4, by decide +kernel⟩
private lemma pr_49 : Nat.Prime 347 := by
  refine pocklington_prime (a := 2) [(2, 1), (173, 1)] 13
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl
  · exact ⟨pr_0, by decide +kernel⟩
  · exact ⟨pr_38, by decide +kernel⟩
private lemma pr_50 : Nat.Prime 353 := by
  refine pocklington_prime (a := 3) [(2, 5), (11, 1)] 13
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl
  · exact ⟨pr_0, by decide +kernel⟩
  · exact ⟨pr_4, by decide +kernel⟩
private lemma pr_51 : Nat.Prime 367 := by
  refine pocklington_prime (a := 6) [(2, 1), (3, 1), (61, 1)] 13
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl
  · exact ⟨pr_0, by decide +kernel⟩
  · exact ⟨pr_1, by decide +kernel⟩
  · exact ⟨pr_17, by decide +kernel⟩
private lemma pr_52 : Nat.Prime 373 := by
  refine pocklington_prime (a := 2) [(2, 2), (3, 1), (31, 1)] 13
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl
  · exact ⟨pr_0, by decide +kernel⟩
  · exact ⟨pr_1, by decide +kernel⟩
  · exact ⟨pr_10, by decide +kernel⟩
private lemma pr_53 : Nat.Prime 379 := by
  refine pocklington_prime (a := 2) [(2, 1), (3, 3), (7, 1)] 13
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl
  · exact ⟨pr_0, by decide +kernel⟩
  · exact ⟨pr_1, by decide +kernel⟩
  · exact ⟨pr_3, by decide +kernel⟩
private lemma pr_54 : Nat.Prime 389 := by
  refine pocklington_prime (a := 2) [(2, 2), (97, 1)] 13
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl
  · exact ⟨pr_0, by decide +kernel⟩
  · exact ⟨pr_24, by decide +kernel⟩
private lemma pr_55 : Nat.Prime 421 := by
  refine pocklington_prime (a := 2) [(2, 2), (3, 1), (5, 1), (7, 1)] 13
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl
  · exact ⟨pr_0, by decide +kernel⟩
  · exact ⟨pr_1, by decide +kernel⟩
  · exact ⟨pr_2, by decide +kernel⟩
  · exact ⟨pr_3, by decide +kernel⟩
private lemma pr_56 : Nat.Prime 431 := by
  refine pocklington_prime (a := 7) [(2, 1), (5, 1), (43, 1)] 13
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl
  · exact ⟨pr_0, by decide +kernel⟩
  · exact ⟨pr_2, by decide +kernel⟩
  · exact ⟨pr_13, by decide +kernel⟩
private lemma pr_57 : Nat.Prime 439 := by
  refine pocklington_prime (a := 15) [(2, 1), (3, 1), (73, 1)] 13
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl
  · exact ⟨pr_0, by decide +kernel⟩
  · exact ⟨pr_1, by decide +kernel⟩
  · exact ⟨pr_20, by decide +kernel⟩
private lemma pr_58 : Nat.Prime 443 := by
  refine pocklington_prime (a := 2) [(2, 1), (13, 1), (17, 1)] 13
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl
  · exact ⟨pr_0, by decide +kernel⟩
  · exact ⟨pr_5, by decide +kernel⟩
  · exact ⟨pr_6, by decide +kernel⟩
private lemma pr_59 : Nat.Prime 463 := by
  refine pocklington_prime (a := 3) [(2, 1), (3, 1), (7, 1), (11, 1)] 13
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl
  · exact ⟨pr_0, by decide +kernel⟩
  · exact ⟨pr_1, by decide +kernel⟩
  · exact ⟨pr_3, by decide +kernel⟩
  · exact ⟨pr_4, by decide +kernel⟩
private lemma pr_60 : Nat.Prime 479 := by
  refine pocklington_prime (a := 13) [(2, 1), (239, 1)] 13
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl
  · exact ⟨pr_0, by decide +kernel⟩
  · exact ⟨pr_44, by decide +kernel⟩
private lemma pr_61 : Nat.Prime 499 := by
  refine pocklington_prime (a := 7) [(2, 1), (3, 1), (83, 1)] 13
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl
  · exact ⟨pr_0, by decide +kernel⟩
  · exact ⟨pr_1, by decide +kernel⟩
  · exact ⟨pr_22, by decide +kernel⟩
private lemma pr_62 : Nat.Prime 541 := by
  refine pocklington_prime (a := 2) [(2, 2), (3, 3), (5, 1)] 14
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl
  · exact ⟨pr_0, by decide +kernel⟩
  · exact ⟨pr_1, by decide +kernel⟩
  · exact ⟨pr_2, by decide +kernel⟩
private lemma pr_63 : Nat.Prime 593 := by
  refine pocklington_prime (a := 3) [(2, 4), (37, 1)] 14
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl
  · exact ⟨pr_0, by decide +kernel⟩
  · exact ⟨pr_11, by decide +kernel⟩
private lemma pr_64 : Nat.Prime 601 := by
  refine pocklington_prime (a := 7) [(2, 3), (3, 1), (5, 2)] 14
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl
  · exact ⟨pr_0, by decide +kernel⟩
  · exact ⟨pr_1, by decide +kernel⟩
  · exact ⟨pr_2, by decide +kernel⟩
private lemma pr_65 : Nat.Prime 607 := by
  refine pocklington_prime (a := 3) [(2, 1), (3, 1), (101, 1)] 14
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl
  · exact ⟨pr_0, by decide +kernel⟩
  · exact ⟨pr_1, by decide +kernel⟩
  · exact ⟨pr_25, by decide +kernel⟩
private lemma pr_66 : Nat.Prime 641 := by
  refine pocklington_prime (a := 3) [(2, 7), (5, 1)] 14
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl
  · exact ⟨pr_0, by decide +kernel⟩
  · exact ⟨pr_2, by decide +kernel⟩
private lemma pr_67 : Nat.Prime 691 := by
  refine pocklington_prime (a := 3) [(2, 1), (3, 1), (5, 1), (23, 1)] 14
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl
  · exact ⟨pr_0, by decide +kernel⟩
  · exact ⟨pr_1, by decide +kernel⟩
  · exact ⟨pr_2, by decide +kernel⟩
  · exact ⟨pr_8, by decide +kernel⟩
private lemma pr_68 : Nat.Prime 709 := by
  refine pocklington_prime (a := 2) [(2, 2), (3, 1), (59, 1)] 14
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl
  · exact ⟨pr_0, by decide +kernel⟩
  · exact ⟨pr_1, by decide +kernel⟩
  · exact ⟨pr_16, by decide +kernel⟩
private lemma pr_69 : Nat.Prime 727 := by
  refine pocklington_prime (a := 5) [(2, 1), (3, 1), (11, 2)] 14
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl
  · exact ⟨pr_0, by decide +kernel⟩
  · exact ⟨pr_1, by decide +kernel⟩
  · exact ⟨pr_4, by decide +kernel⟩
private lemma pr_70 : Nat.Prime 751 := by
  refine pocklington_prime (a := 3) [(2, 1), (3, 1), (5, 3)] 14
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl
  · exact ⟨pr_0, by decide +kernel⟩
  · exact ⟨pr_1, by decide +kernel⟩
  · exact ⟨pr_2, by decide +kernel⟩
private lemma pr_71 : Nat.Prime 761 := by
  refine pocklington_prime (a := 6) [(2, 3), (5, 1), (19, 1)] 14
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl
  · exact ⟨pr_0, by decide +kernel⟩
  · exact ⟨pr_2, by decide +kernel⟩
  · exact ⟨pr_7, by decide +kernel⟩
private lemma pr_72 : Nat.Prime 809 := by
  refine pocklington_prime (a := 3) [(2, 3), (101, 1)] 14
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl
  · exact ⟨pr_0, by decide +kernel⟩
  · exact ⟨pr_25, by decide +kernel⟩
private lemma pr_73 : Nat.Prime 811 := by
  refine pocklington_prime (a := 3) [(2, 1), (3, 4), (5, 1)] 14
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl
  · exact ⟨pr_0, by decide +kernel⟩
  · exact ⟨pr_1, by decide +kernel⟩
  · exact ⟨pr_2, by decide +kernel⟩
private lemma pr_74 : Nat.Prime 967 := by
  refine pocklington_prime (a := 5) [(2, 1), (3, 1), (7, 1), (23, 1)] 14
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl
  · exact ⟨pr_0, by decide +kernel⟩
  · exact ⟨pr_1, by decide +kernel⟩
  · exact ⟨pr_3, by decide +kernel⟩
  · exact ⟨pr_8, by decide +kernel⟩
private lemma pr_75 : Nat.Prime 971 := by
  refine pocklington_prime (a := 6) [(2, 1), (5, 1), (97, 1)] 14
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl
  · exact ⟨pr_0, by decide +kernel⟩
  · exact ⟨pr_2, by decide +kernel⟩
  · exact ⟨pr_24, by decide +kernel⟩
private lemma pr_76 : Nat.Prime 977 := by
  refine pocklington_prime (a := 3) [(2, 4), (61, 1)] 14
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl
  · exact ⟨pr_0, by decide +kernel⟩
  · exact ⟨pr_17, by decide +kernel⟩
private lemma pr_77 : Nat.Prime 997 := by
  refine pocklington_prime (a := 7) [(2, 2), (3, 1), (83, 1)] 14
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl
  · exact ⟨pr_0, by decide +kernel⟩
  · exact ⟨pr_1, by decide +kernel⟩
  · exact ⟨pr_22, by decide +kernel⟩
private lemma pr_78 : Nat.Prime 1009 := by
  refine pocklington_prime (a := 11) [(2, 4), (3, 2), (7, 1)] 14
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl
  · exact ⟨pr_0, by decide +kernel⟩
  · exact ⟨pr_1, by decide +kernel⟩
  · exact ⟨pr_3, by decide +kernel⟩
private lemma pr_79 : Nat.Prime 1031 := by
  refine pocklington_prime (a := 14) [(2, 1), (5, 1), (103, 1)] 15
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl
  · exact ⟨pr_0, by decide +kernel⟩
  · exact ⟨pr_2, by decide +kernel⟩
  · exact ⟨pr_26, by decide +kernel⟩
private lemma pr_80 : Nat.Prime 1061 := by
  refine pocklington_prime (a := 2) [(2, 2), (5, 1), (53, 1)] 15
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl
  · exact ⟨pr_0, by decide +kernel⟩
  · exact ⟨pr_2, by decide +kernel⟩
  · exact ⟨pr_15, by decide +kernel⟩
private lemma pr_81 : Nat.Prime 1097 := by
  refine pocklington_prime (a := 3) [(2, 3), (137, 1)] 15
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl
  · exact ⟨pr_0, by decide +kernel⟩
  · exact ⟨pr_32, by decide +kernel⟩
private lemma pr_82 : Nat.Prime 1193 := by
  refine pocklington_prime (a := 3) [(2, 3), (149, 1)] 15
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl
  · exact ⟨pr_0, by decide +kernel⟩
  · exact ⟨pr_34, by decide +kernel⟩
private lemma pr_83 : Nat.Prime 1279 := by
  refine pocklington_prime (a := 3) [(2, 1), (3, 2), (71, 1)] 15
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl
  · exact ⟨pr_0, by decide +kernel⟩
  · exact ⟨pr_1, by decide +kernel⟩
  · exact ⟨pr_19, by decide +kernel⟩
private lemma pr_84 : Nat.Prime 1327 := by
  refine pocklington_prime (a := 3) [(2, 1), (3, 1), (13, 1), (17, 1)] 15
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl
  · exact ⟨pr_0, by decide +kernel⟩
  · exact ⟨pr_1, by decide +kernel⟩
  · exact ⟨pr_5, by decide +kernel⟩
  · exact ⟨pr_6, by decide +kernel⟩
private lemma pr_85 : Nat.Prime 1427 := by
  refine pocklington_prime (a := 2) [(2, 1), (23, 1), (31, 1)] 15
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl
  · exact ⟨pr_0, by decide +kernel⟩
  · exact ⟨pr_8, by decide +kernel⟩
  · exact ⟨pr_10, by decide +kernel⟩
private lemma pr_86 : Nat.Prime 1451 := by
  refine pocklington_prime (a := 2) [(2, 1), (5, 2), (29, 1)] 15
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl
  · exact ⟨pr_0, by decide +kernel⟩
  · exact ⟨pr_2, by decide +kernel⟩
  · exact ⟨pr_9, by decide +kernel⟩
private lemma pr_87 : Nat.Prime 1499 := by
  refine pocklington_prime (a := 2) [(2, 1), (7, 1), (107, 1)] 15
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl
  · exact ⟨pr_0, by decide +kernel⟩
  · exact ⟨pr_3, by decide +kernel⟩
  · exact ⟨pr_27, by decide +kernel⟩
private lemma pr_88 : Nat.Prime 1559 := by
  refine pocklington_prime (a := 19) [(2, 1), (19, 1), (41, 1)] 15
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl
  · exact ⟨pr_0, by decide +kernel⟩
  · exact ⟨pr_7, by decide +kernel⟩
  · exact ⟨pr_12, by decide +kernel⟩
private lemma pr_89 : Nat.Prime 1889 := by
  refine pocklington_prime (a := 3) [(2, 5), (59, 1)] 15
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl
  · exact ⟨pr_0, by decide +kernel⟩
  · exact ⟨pr_16, by decide +kernel⟩
private lemma pr_90 : Nat.Prime 1987 := by
  refine pocklington_prime (a := 2) [(2, 1), (3, 1), (331, 1)] 15
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl
  · exact ⟨pr_0, by decide +kernel⟩
  · exact ⟨pr_1, by decide +kernel⟩
  · exact ⟨pr_48, by decide +kernel⟩
private lemma pr_91 : Nat.Prime 2143 := by
  refine pocklington_prime (a := 3) [(2, 1), (3, 2), (7, 1), (17, 1)] 16
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl
  · exact ⟨pr_0, by decide +kernel⟩
  · exact ⟨pr_1, by decide +kernel⟩
  · exact ⟨pr_3, by decide +kernel⟩
  · exact ⟨pr_6, by decide +kernel⟩
private lemma pr_92 : Nat.Prime 2237 := by
  refine pocklington_prime (a := 2) [(2, 2), (13, 1), (43, 1)] 16
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl
  · exact ⟨pr_0, by decide +kernel⟩
  · exact ⟨pr_5, by decide +kernel⟩
  · exact ⟨pr_13, by decide +kernel⟩
private lemma pr_93 : Nat.Prime 2287 := by
  refine pocklington_prime (a := 19) [(2, 1), (3, 2), (127, 1)] 16
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl
  · exact ⟨pr_0, by decide +kernel⟩
  · exact ⟨pr_1, by decide +kernel⟩
  · exact ⟨pr_30, by decide +kernel⟩
private lemma pr_94 : Nat.Prime 2333 := by
  refine pocklington_prime (a := 2) [(2, 2), (11, 1), (53, 1)] 16
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl
  · exact ⟨pr_0, by decide +kernel⟩
  · exact ⟨pr_4, by decide +kernel⟩
  · exact ⟨pr_15, by decide +kernel⟩
private lemma pr_95 : Nat.Prime 2341 := by
  refine pocklington_prime (a := 7) [(2, 2), (3, 2), (5, 1), (13, 1)] 16
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl
  · exact ⟨pr_0, by decide +kernel⟩
  · exact ⟨pr_1, by decide +kernel⟩
  · exact ⟨pr_2, by decide +kernel⟩
  · exact ⟨pr_5, by decide +kernel⟩
private lemma pr_96 : Nat.Prime 2551 := by
  refine pocklington_prime (a := 6) [(2, 1), (3, 1), (5, 2), (17, 1)] 16
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl
  · exact ⟨pr_0, by decide +kernel⟩
  · exact ⟨pr_1, by decide +kernel⟩
  · exact ⟨pr_2, by decide +kernel⟩
  · exact ⟨pr_6, by decide +kernel⟩
private lemma pr_97 : Nat.Prime 2609 := by
  refine pocklington_prime (a := 3) [(2, 4), (163, 1)] 16
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl
  · exact ⟨pr_0, by decide +kernel⟩
  · exact ⟨pr_36, by decide +kernel⟩
private lemma pr_98 : Nat.Prime 2677 := by
  refine pocklington_prime (a := 2) [(2, 2), (3, 1), (223, 1)] 16
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl
  · exact ⟨pr_0, by decide +kernel⟩
  · exact ⟨pr_1, by decide +kernel⟩
  · exact ⟨pr_41, by decide +kernel⟩
private lemma pr_99 : Nat.Prime 2789 := by
  refine pocklington_prime (a := 2) [(2, 2), (17, 1), (41, 1)] 16
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl
  · exact ⟨pr_0, by decide +kernel⟩
  · exact ⟨pr_6, by decide +kernel⟩
  · exact ⟨pr_12, by decide +kernel⟩
private lemma pr_100 : Nat.Prime 3407 := by
  refine pocklington_prime (a := 5) [(2, 1), (13, 1), (131, 1)] 16
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl
  · exact ⟨pr_0, by decide +kernel⟩
  · exact ⟨pr_5, by decide +kernel⟩
  · exact ⟨pr_31, by decide +kernel⟩
private lemma pr_101 : Nat.Prime 3607 := by
  refine pocklington_prime (a := 5) [(2, 1), (3, 1), (601, 1)] 16
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl
  · exact ⟨pr_0, by decide +kernel⟩
  · exact ⟨pr_1, by decide +kernel⟩
  · exact ⟨pr_64, by decide +kernel⟩
private lemma pr_102 : Nat.Prime 3779 := by
  refine pocklington_prime (a := 2) [(2, 1), (1889, 1)] 16
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl
  · exact ⟨pr_0, by decide +kernel⟩
  · exact ⟨pr_89, by decide +kernel⟩
private lemma pr_103 : Nat.Prime 3847 := by
  refine pocklington_prime (a := 5) [(2, 1), (3, 1), (641, 1)] 16
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl
  · exact ⟨pr_0, by decide +kernel⟩
  · exact ⟨pr_1, by decide +kernel⟩
  · exact ⟨pr_66, by decide +kernel⟩
private lemma pr_104 : Nat.Prime 3989 := by
  refine pocklington_prime (a := 2) [(2, 2), (997, 1)] 16
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl
  · exact ⟨pr_0, by decide +kernel⟩
  · exact ⟨pr_77, by decide +kernel⟩
private lemma pr_105 : Nat.Prime 4177 := by
  refine pocklington_prime (a := 5) [(2, 4), (3, 2), (29, 1)] 17
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl
  · exact ⟨pr_0, by decide +kernel⟩
  · exact ⟨pr_1, by decide +kernel⟩
  · exact ⟨pr_9, by decide +kernel⟩
private lemma pr_106 : Nat.Prime 4549 := by
  refine pocklington_prime (a := 6) [(2, 2), (3, 1), (379, 1)] 17
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl
  · exact ⟨pr_0, by decide +kernel⟩
  · exact ⟨pr_1, by decide +kernel⟩
  · exact ⟨pr_53, by decide +kernel⟩
private lemma pr_107 : Nat.Prime 4657 := by
  refine pocklington_prime (a := 15) [(2, 4), (3, 1), (97, 1)] 17
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl
  · exact ⟨pr_0, by decide +kernel⟩
  · exact ⟨pr_1, by decide +kernel⟩
  · exact ⟨pr_24, by decide +kernel⟩
private lemma pr_108 : Nat.Prime 4733 := by
  refine pocklington_prime (a := 5) [(2, 2), (7, 1), (13, 2)] 17
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl
  · exact ⟨pr_0, by decide +kernel⟩
  · exact ⟨pr_3, by decide +kernel⟩
  · exact ⟨pr_5, by decide +kernel⟩
private lemma pr_109 : Nat.Prime 6029 := by
  refine pocklington_prime (a := 2) [(2, 2), (11, 1), (137, 1)] 17
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl
  · exact ⟨pr_0, by decide +kernel⟩
  · exact ⟨pr_4, by decide +kernel⟩
  · exact ⟨pr_32, by decide +kernel⟩
private lemma pr_110 : Nat.Prime 9739 := by
  refine pocklington_prime (a := 3) [(2, 1), (3, 2), (541, 1)] 18
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl
  · exact ⟨pr_0, by decide +kernel⟩
  · exact ⟨pr_1, by decide +kernel⟩
  · exact ⟨pr_62, by decide +kernel⟩
private lemma pr_111 : Nat.Prime 13723 := by
  refine pocklington_prime (a := 2) [(2, 1), (3, 1), (2287, 1)] 18
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl
  · exact ⟨pr_0, by decide +kernel⟩
  · exact ⟨pr_1, by decide +kernel⟩
  · exact ⟨pr_93, by decide +kernel⟩
private lemma pr_112 : Nat.Prime 17713 := by
  refine pocklington_prime (a := 7) [(2, 4), (3, 3), (41, 1)] 19
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl
  · exact ⟨pr_0, by decide +kernel⟩
  · exact ⟨pr_1, by decide +kernel⟩
  · exact ⟨pr_12, by decide +kernel⟩
private lemma pr_113 : Nat.Prime 18539 := by
  refine pocklington_prime (a := 6) [(2, 1), (13, 1), (23, 1), (31, 1)] 19
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl
  · exact ⟨pr_0, by decide +kernel⟩
  · exact ⟨pr_5, by decide +kernel⟩
  · exact ⟨pr_8, by decide +kernel⟩
  · exact ⟨pr_10, by decide +kernel⟩
private lemma pr_114 : Nat.Prime 25717 := by
  refine pocklington_prime (a := 2) [(2, 2), (3, 1), (2143, 1)] 19
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl
  · exact ⟨pr_0, by decide +kernel⟩
  · exact ⟨pr_1, by decide +kernel⟩
  · exact ⟨pr_91, by decide +kernel⟩
private lemma pr_115 : Nat.Prime 27329 := by
  refine pocklington_prime (a := 3) [(2, 6), (7, 1)] 19
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl
  · exact ⟨pr_0, by decide +kernel⟩
  · exact ⟨pr_3, by decide +kernel⟩
private lemma pr_116 : Nat.Prime 27539 := by
  refine pocklington_prime (a := 2) [(2, 1), (7, 2), (281, 1)] 19
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl
  · exact ⟨pr_0, by decide +kernel⟩
  · exact ⟨pr_3, by decide +kernel⟩
  · exact ⟨pr_47, by decide +kernel⟩
private lemma pr_117 : Nat.Prime 31181 := by
  refine pocklington_prime (a := 2) [(2, 2), (5, 1), (1559, 1)] 19
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl
  · exact ⟨pr_0, by decide +kernel⟩
  · exact ⟨pr_2, by decide +kernel⟩
  · exact ⟨pr_88, by decide +kernel⟩
private lemma pr_118 : Nat.Prime 32831 := by
  refine pocklington_prime (a := 13) [(2, 1), (5, 1), (7, 2)] 20
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl
  · exact ⟨pr_0, by decide +kernel⟩
  · exact ⟨pr_2, by decide +kernel⟩
  · exact ⟨pr_3, by decide +kernel⟩
private lemma pr_119 : Nat.Prime 39251 := by
  refine pocklington_prime (a := 2) [(2, 1), (5, 3)] 20
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl
  · exact ⟨pr_0, by decide +kernel⟩
  · exact ⟨pr_2, by decide +kernel⟩
private lemma pr_120 : Nat.Prime 55079 := by
  refine pocklington_prime (a := 13) [(2, 1), (27539, 1)] 20
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl
  · exact ⟨pr_0, by decide +kernel⟩
  · exact ⟨pr_116, by decide +kernel⟩
private lemma pr_121 : Nat.Prime 56713 := by
  refine pocklington_prime (a := 5) [(2, 3), (3, 1), (17, 1)] 20
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl
  · exact ⟨pr_0, by decide +kernel⟩
  · exact ⟨pr_1, by decide +kernel⟩
  · exact ⟨pr_6, by decide +kernel⟩
private lemma pr_122 : Nat.Prime 58411 := by
  refine pocklington_prime (a := 2) [(2, 1), (3, 2), (5, 1), (11, 1)] 20
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl
  · exact ⟨pr_0, by decide +kernel⟩
  · exact ⟨pr_1, by decide +kernel⟩
  · exact ⟨pr_2, by decide +kernel⟩
  · exact ⟨pr_4, by decide +kernel⟩
private lemma pr_123 : Nat.Prime 60089 := by
  refine pocklington_prime (a := 3) [(2, 3), (7, 1), (29, 1)] 20
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl
  · exact ⟨pr_0, by decide +kernel⟩
  · exact ⟨pr_3, by decide +kernel⟩
  · exact ⟨pr_9, by decide +kernel⟩
private lemma pr_124 : Nat.Prime 66701 := by
  refine pocklington_prime (a := 3) [(2, 2), (5, 2), (23, 1)] 21
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl
  · exact ⟨pr_0, by decide +kernel⟩
  · exact ⟨pr_2, by decide +kernel⟩
  · exact ⟨pr_8, by decide +kernel⟩
private lemma pr_125 : Nat.Prime 68023 := by
  refine pocklington_prime (a := 3) [(2, 1), (3, 2), (3779, 1)] 21
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl
  · exact ⟨pr_0, by decide +kernel⟩
  · exact ⟨pr_1, by decide +kernel⟩
  · exact ⟨pr_102, by decide +kernel⟩
private lemma pr_126 : Nat.Prime 70853 := by
  refine pocklington_prime (a := 2) [(2, 2), (17713, 1)] 21
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl
  · exact ⟨pr_0, by decide +kernel⟩
  · exact ⟨pr_112, by decide +kernel⟩
private lemma pr_127 : Nat.Prime 82723 := by
  refine pocklington_prime (a := 2) [(2, 1), (3, 1), (17, 1), (811, 1)] 21
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl
  · exact ⟨pr_0, by decide +kernel⟩
  · exact ⟨pr_1, by decide +kernel⟩
  · exact ⟨pr_6, by decide +kernel⟩
  · exact ⟨pr_73, by decide +kernel⟩
private lemma pr_128 : Nat.Prime 86857 := by
  refine pocklington_prime (a := 5) [(2, 3), (3, 1), (7, 1), (11, 1)] 21
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl
  · exact ⟨pr_0, by decide +kernel⟩
  · exact ⟨pr_1, by decide +kernel⟩
  · exact ⟨pr_3, by decide +kernel⟩
  · exact ⟨pr_4, by decide +kernel⟩
private lemma pr_129 : Nat.Prime 123059 := by
  refine pocklington_prime (a := 2) [(2, 1), (13, 1), (4733, 1)] 21
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl
  · exact ⟨pr_0, by decide +kernel⟩
  · exact ⟨pr_5, by decide +kernel⟩
  · exact ⟨pr_108, by decide +kernel⟩
private lemma pr_130 : Nat.Prime 131059 := by
  refine pocklington_prime (a := 2) [(2, 1), (3, 4), (809, 1)] 21
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl
  · exact ⟨pr_0, by decide +kernel⟩
  · exact ⟨pr_1, by decide +kernel⟩
  · exact ⟨pr_72, by decide +kernel⟩
private lemma pr_131 : Nat.Prime 139981 := by
  refine pocklington_prime (a := 10) [(2, 2), (3, 1), (5, 1), (2333, 1)] 22
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl
  · exact ⟨pr_0, by decide +kernel⟩
  · exact ⟨pr_1, by decide +kernel⟩
  · exact ⟨pr_2, by decide +kernel⟩
  · exact ⟨pr_94, by decide +kernel⟩
private lemma pr_132 : Nat.Prime 171329 := by
  refine pocklington_prime (a := 3) [(2, 6), (2677, 1)] 22
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl
  · exact ⟨pr_0, by decide +kernel⟩
  · exact ⟨pr_98, by decide +kernel⟩
private lemma pr_133 : Nat.Prime 246119 := by
  refine pocklington_prime (a := 11) [(2, 1), (123059, 1)] 22
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl
  · exact ⟨pr_0, by decide +kernel⟩
  · exact ⟨pr_129, by decide +kernel⟩
private lemma pr_134 : Nat.Prime 301907 := by
  refine pocklington_prime (a := 2) [(2, 1), (11, 1), (13723, 1)] 23
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl
  · exact ⟨pr_0, by decide +kernel⟩
  · exact ⟨pr_4, by decide +kernel⟩
  · exact ⟨pr_111, by decide +kernel⟩
private lemma pr_135 : Nat.Prime 342659 := by
  refine pocklington_prime (a := 2) [(2, 1), (171329, 1)] 23
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl
  · exact ⟨pr_0, by decide +kernel⟩
  · exact ⟨pr_132, by decide +kernel⟩
private lemma pr_136 : Nat.Prime 374173 := by
  refine pocklington_prime (a := 2) [(2, 2), (3, 1), (31181, 1)] 23
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl
  · exact ⟨pr_0, by decide +kernel⟩
  · exact ⟨pr_1, by decide +kernel⟩
  · exact ⟨pr_117, by decide +kernel⟩
private lemma pr_137 : Nat.Prime 400207 := by
  refine pocklington_prime (a := 3) [(2, 1), (3, 1), (66701, 1)] 23
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl
  · exact ⟨pr_0, by decide +kernel⟩
  · exact ⟨pr_1, by decide +kernel⟩
  · exact ⟨pr_124, by decide +kernel⟩
private lemma pr_138 : Nat.Prime 435257 := by
  refine pocklington_prime (a := 3) [(2, 3), (41, 1), (1327, 1)] 23
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl
  · exact ⟨pr_0, by decide +kernel⟩
  · exact ⟨pr_12, by decide +kernel⟩
  · exact ⟨pr_84, by decide +kernel⟩
private lemma pr_139 : Nat.Prime 444929 := by
  refine pocklington_prime (a := 3) [(2, 9), (11, 1)] 23
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl
  · exact ⟨pr_0, by decide +kernel⟩
  · exact ⟨pr_4, by decide +kernel⟩
private lemma pr_140 : Nat.Prime 583249 := by
  refine pocklington_prime (a := 11) [(2, 4), (3, 1), (29, 1)] 24
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl
  · exact ⟨pr_0, by decide +kernel⟩
  · exact ⟨pr_1, by decide +kernel⟩
  · exact ⟨pr_9, by decide +kernel⟩
private lemma pr_141 : Nat.Prime 603791 := by
  refine pocklington_prime (a := 11) [(2, 1), (5, 1), (11, 2)] 24
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl
  · exact ⟨pr_0, by decide +kernel⟩
  · exact ⟨pr_2, by decide +kernel⟩
  · exact ⟨pr_4, by decide +kernel⟩
private lemma pr_142 : Nat.Prime 977971 := by
  refine pocklington_prime (a := 2) [(2, 1), (3, 1), (5, 1), (7, 1), (4657, 1)] 24
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl
  · exact ⟨pr_0, by decide +kernel⟩
  · exact ⟨pr_1, by decide +kernel⟩
  · exact ⟨pr_2, by decide +kernel⟩
  · exact ⟨pr_3, by decide +kernel⟩
  · exact ⟨pr_107, by decide +kernel⟩
private lemma pr_143 : Nat.Prime 1246963 := by
  refine pocklington_prime (a := 3) [(2, 1), (3, 1), (61, 1), (3407, 1)] 25
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl
  · exact ⟨pr_0, by decide +kernel⟩
  · exact ⟨pr_1, by decide +kernel⟩
  · exact ⟨pr_17, by decide +kernel⟩
  · exact ⟨pr_100, by decide +kernel⟩
private lemma pr_144 : Nat.Prime 1388719 := by
  refine pocklington_prime (a := 6) [(2, 1), (3, 3), (25717, 1)] 25
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl
  · exact ⟨pr_0, by decide +kernel⟩
  · exact ⟨pr_1, by decide +kernel⟩
  · exact ⟨pr_114, by decide +kernel⟩
private lemma pr_145 : Nat.Prime 1635509 := by
  refine pocklington_prime (a := 2) [(2, 2), (7, 1), (58411, 1)] 25
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl
  · exact ⟨pr_0, by decide +kernel⟩
  · exact ⟨pr_3, by decide +kernel⟩
  · exact ⟨pr_122, by decide +kernel⟩
private lemma pr_146 : Nat.Prime 2519659 := by
  refine pocklington_prime (a := 2) [(2, 1), (3, 2), (139981, 1)] 26
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl
  · exact ⟨pr_0, by decide +kernel⟩
  · exact ⟨pr_1, by decide +kernel⟩
  · exact ⟨pr_131, by decide +kernel⟩
private lemma pr_147 : Nat.Prime 2806247 := by
  refine pocklington_prime (a := 5) [(2, 1), (389, 1), (3607, 1)] 26
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl
  · exact ⟨pr_0, by decide +kernel⟩
  · exact ⟨pr_54, by decide +kernel⟩
  · exact ⟨pr_101, by decide +kernel⟩
private lemma pr_148 : Nat.Prime 3129059 := by
  refine pocklington_prime (a := 2) [(2, 1), (23, 1), (68023, 1)] 26
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl
  · exact ⟨pr_0, by decide +kernel⟩
  · exact ⟨pr_8, by decide +kernel⟩
  · exact ⟨pr_125, by decide +kernel⟩
private lemma pr_149 : Nat.Prime 3744869 := by
  refine pocklington_prime (a := 2) [(2, 2), (367, 1), (2551, 1)] 26
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl
  · exact ⟨pr_0, by decide +kernel⟩
  · exact ⟨pr_51, by decide +kernel⟩
  · exact ⟨pr_96, by decide +kernel⟩
private lemma pr_150 : Nat.Prime 6411763 := by
  refine pocklington_prime (a := 2) [(2, 1), (3, 2), (7, 1), (151, 1)] 27
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl
  · exact ⟨pr_0, by decide +kernel⟩
  · exact ⟨pr_1, by decide +kernel⟩
  · exact ⟨pr_3, by decide +kernel⟩
  · exact ⟨pr_35, by decide +kernel⟩
private lemma pr_151 : Nat.Prime 6847597 := by
  refine pocklington_prime (a := 2) [(2, 2), (3, 2), (7, 1), (29, 1)] 27
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl
  · exact ⟨pr_0, by decide +kernel⟩
  · exact ⟨pr_1, by decide +kernel⟩
  · exact ⟨pr_3, by decide +kernel⟩
  · exact ⟨pr_9, by decide +kernel⟩
private lemma pr_152 : Nat.Prime 7039841 := by
  refine pocklington_prime (a := 3) [(2, 5), (5, 1), (23, 1)] 27
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl
  · exact ⟨pr_0, by decide +kernel⟩
  · exact ⟨pr_2, by decide +kernel⟩
  · exact ⟨pr_8, by decide +kernel⟩
private lemma pr_153 : Nat.Prime 7489739 := by
  refine pocklington_prime (a := 2) [(2, 1), (3744869, 1)] 27
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl
  · exact ⟨pr_0, by decide +kernel⟩
  · exact ⟨pr_149, by decide +kernel⟩
private lemma pr_154 : Nat.Prime 13887191 := by
  refine pocklington_prime (a := 13) [(2, 1), (5, 1), (1388719, 1)] 28
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl
  · exact ⟨pr_0, by decide +kernel⟩
  · exact ⟨pr_2, by decide +kernel⟩
  · exact ⟨pr_144, by decide +kernel⟩
private lemma pr_155 : Nat.Prime 15312511 := by
  refine pocklington_prime (a := 3) [(2, 1), (3, 3), (5, 1), (56713, 1)] 28
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl
  · exact ⟨pr_0, by decide +kernel⟩
  · exact ⟨pr_1, by decide +kernel⟩
  · exact ⟨pr_2, by decide +kernel⟩
  · exact ⟨pr_121, by decide +kernel⟩
private lemma pr_156 : Nat.Prime 22696129 := by
  refine pocklington_prime (a := 17) [(2, 6), (3, 2), (7, 1), (13, 1)] 29
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl
  · exact ⟨pr_0, by decide +kernel⟩
  · exact ⟨pr_1, by decide +kernel⟩
  · exact ⟨pr_3, by decide +kernel⟩
  · exact ⟨pr_5, by decide +kernel⟩
private lemma pr_157 : Nat.Prime 25647053 := by
  refine pocklington_prime (a := 2) [(2, 2), (6411763, 1)] 29
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl
  · exact ⟨pr_0, by decide +kernel⟩
  · exact ⟨pr_150, by decide +kernel⟩
private lemma pr_158 : Nat.Prime 27774377 := by
  refine pocklington_prime (a := 3) [(2, 3), (7, 2), (70853, 1)] 29
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl
  · exact ⟨pr_0, by decide +kernel⟩
  · exact ⟨pr_3, by decide +kernel⟩
  · exact ⟨pr_126, by decide +kernel⟩
private lemma pr_159 : Nat.Prime 39643511 := by
  refine pocklington_prime (a := 19) [(2, 1), (5, 1), (101, 1), (39251, 1)] 30
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl
  · exact ⟨pr_0, by decide +kernel⟩
  · exact ⟨pr_2, by decide +kernel⟩
  · exact ⟨pr_25, by decide +kernel⟩
  · exact ⟨pr_119, by decide +kernel⟩
private lemma pr_160 : Nat.Prime 79287023 := by
  refine pocklington_prime (a := 5) [(2, 1), (39643511, 1)] 31
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl
  · exact ⟨pr_0, by decide +kernel⟩
  · exact ⟨pr_159, by decide +kernel⟩
private lemma pr_161 : Nat.Prime 102849211 := by
  refine pocklington_prime (a := 2) [(2, 1), (3, 3), (5, 1), (113, 1)] 31
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl
  · exact ⟨pr_0, by decide +kernel⟩
  · exact ⟨pr_1, by decide +kernel⟩
  · exact ⟨pr_2, by decide +kernel⟩
  · exact ⟨pr_29, by decide +kernel⟩
private lemma pr_162 : Nat.Prime 138871883 := by
  refine pocklington_prime (a := 2) [(2, 1), (71, 1), (977971, 1)] 32
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl
  · exact ⟨pr_0, by decide +kernel⟩
  · exact ⟨pr_19, by decide +kernel⟩
  · exact ⟨pr_142, by decide +kernel⟩
private lemma pr_163 : Nat.Prime 141647371 := by
  refine pocklington_prime (a := 2) [(2, 1), (3, 1), (5, 1), (31, 1), (223, 1)] 32
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl
  · exact ⟨pr_0, by decide +kernel⟩
  · exact ⟨pr_1, by decide +kernel⟩
  · exact ⟨pr_2, by decide +kernel⟩
  · exact ⟨pr_10, by decide +kernel⟩
  · exact ⟨pr_41, by decide +kernel⟩
private lemma pr_164 : Nat.Prime 158574047 := by
  refine pocklington_prime (a := 5) [(2, 1), (79287023, 1)] 32
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl
  · exact ⟨pr_0, by decide +kernel⟩
  · exact ⟨pr_160, by decide +kernel⟩
private lemma pr_165 : Nat.Prime 164872223 := by
  refine pocklington_prime (a := 5) [(2, 1), (17, 1), (37, 1), (131059, 1)] 32
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl
  · exact ⟨pr_0, by decide +kernel⟩
  · exact ⟨pr_6, by decide +kernel⟩
  · exact ⟨pr_11, by decide +kernel⟩
  · exact ⟨pr_130, by decide +kernel⟩
private lemma pr_166 : Nat.Prime 204907721 := by
  refine pocklington_prime (a := 6) [(2, 3), (5, 1), (1009, 1)] 32
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl
  · exact ⟨pr_0, by decide +kernel⟩
  · exact ⟨pr_2, by decide +kernel⟩
  · exact ⟨pr_78, by decide +kernel⟩
private lemma pr_167 : Nat.Prime 277743659 := by
  refine pocklington_prime (a := 2) [(2, 1), (347, 1), (400207, 1)] 33
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl
  · exact ⟨pr_0, by decide +kernel⟩
  · exact ⟨pr_49, by decide +kernel⟩
  · exact ⟨pr_137, by decide +kernel⟩
private lemma pr_168 : Nat.Prime 278663953 := by
  refine pocklington_prime (a := 10) [(2, 4), (3, 1), (7, 1), (23, 1), (107, 1)] 33
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl
  · exact ⟨pr_0, by decide +kernel⟩
  · exact ⟨pr_1, by decide +kernel⟩
  · exact ⟨pr_3, by decide +kernel⟩
  · exact ⟨pr_8, by decide +kernel⟩
  · exact ⟨pr_27, by decide +kernel⟩
private lemma pr_169 : Nat.Prime 314769769 := by
  refine pocklington_prime (a := 7) [(2, 3), (3, 1), (151, 1), (86857, 1)] 33
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl
  · exact ⟨pr_0, by decide +kernel⟩
  · exact ⟨pr_1, by decide +kernel⟩
  · exact ⟨pr_35, by decide +kernel⟩
  · exact ⟨pr_128, by decide +kernel⟩
private lemma pr_170 : Nat.Prime 385398191 := by
  refine pocklington_prime (a := 17) [(2, 1), (5, 1), (103, 1), (374173, 1)] 33
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl
  · exact ⟨pr_0, by decide +kernel⟩
  · exact ⟨pr_2, by decide +kernel⟩
  · exact ⟨pr_26, by decide +kernel⟩
  · exact ⟨pr_136, by decide +kernel⟩
private lemma pr_171 : Nat.Prime 475616969 := by
  refine pocklington_prime (a := 3) [(2, 3), (19, 1), (3129059, 1)] 33
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl
  · exact ⟨pr_0, by decide +kernel⟩
  · exact ⟨pr_7, by decide +kernel⟩
  · exact ⟨pr_148, by decide +kernel⟩
private lemma pr_172 : Nat.Prime 495179879 := by
  refine pocklington_prime (a := 17) [(2, 1), (41, 1), (73, 1), (82723, 1)] 33
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl
  · exact ⟨pr_0, by decide +kernel⟩
  · exact ⟨pr_12, by decide +kernel⟩
  · exact ⟨pr_20, by decide +kernel⟩
  · exact ⟨pr_127, by decide +kernel⟩
private lemma pr_173 : Nat.Prime 836468219 := by
  refine pocklington_prime (a := 2) [(2, 1), (32831, 1)] 34
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl
  · exact ⟨pr_0, by decide +kernel⟩
  · exact ⟨pr_118, by decide +kernel⟩
private lemma pr_174 : Nat.Prime 1028492111 := by
  refine pocklington_prime (a := 33) [(2, 1), (5, 1), (102849211, 1)] 34
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl
  · exact ⟨pr_0, by decide +kernel⟩
  · exact ⟨pr_2, by decide +kernel⟩
  · exact ⟨pr_161, by decide +kernel⟩
private lemma pr_175 : Nat.Prime 1282352651 := by
  refine pocklington_prime (a := 2) [(2, 1), (5, 2), (25647053, 1)] 35
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl
  · exact ⟨pr_0, by decide +kernel⟩
  · exact ⟨pr_2, by decide +kernel⟩
  · exact ⟨pr_157, by decide +kernel⟩
private lemma pr_176 : Nat.Prime 1492301861 := by
  refine pocklington_prime (a := 2) [(2, 2), (5, 1), (7, 2), (421, 1)] 35
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl
  · exact ⟨pr_0, by decide +kernel⟩
  · exact ⟨pr_2, by decide +kernel⟩
  · exact ⟨pr_3, by decide +kernel⟩
  · exact ⟨pr_55, by decide +kernel⟩
private lemma pr_177 : Nat.Prime 7580507087 := by
  refine pocklington_prime (a := 5) [(2, 1), (167, 1), (22696129, 1)] 37
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl
  · exact ⟨pr_0, by decide +kernel⟩
  · exact ⟨pr_37, by decide +kernel⟩
  · exact ⟨pr_156, by decide +kernel⟩
private lemma pr_178 : Nat.Prime 8215547519 := by
  refine pocklington_prime (a := 7) [(2, 1), (29, 1), (141647371, 1)] 37
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl
  · exact ⟨pr_0, by decide +kernel⟩
  · exact ⟨pr_9, by decide +kernel⟩
  · exact ⟨pr_163, by decide +kernel⟩
private lemma pr_179 : Nat.Prime 8616514331 := by
  refine pocklington_prime (a := 6) [(2, 1), (5, 1), (691, 1), (1246963, 1)] 38
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl
  · exact ⟨pr_0, by decide +kernel⟩
  · exact ⟨pr_2, by decide +kernel⟩
  · exact ⟨pr_67, by decide +kernel⟩
  · exact ⟨pr_143, by decide +kernel⟩
private lemma pr_180 : Nat.Prime 29718571511 := by
  refine pocklington_prime (a := 13) [(2, 1), (5, 1), (43, 1), (4549, 1)] 39
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl
  · exact ⟨pr_0, by decide +kernel⟩
  · exact ⟨pr_2, by decide +kernel⟩
  · exact ⟨pr_13, by decide +kernel⟩
  · exact ⟨pr_106, by decide +kernel⟩
private lemma pr_181 : Nat.Prime 59437141961 := by
  refine pocklington_prime (a := 3) [(2, 3), (5, 1), (7, 1), (31, 1), (6847597, 1)] 40
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl
  · exact ⟨pr_0, by decide +kernel⟩
  · exact ⟨pr_2, by decide +kernel⟩
  · exact ⟨pr_3, by decide +kernel⟩
  · exact ⟨pr_10, by decide +kernel⟩
  · exact ⟨pr_151, by decide +kernel⟩
private lemma pr_182 : Nat.Prime 1288686204791 := by
  refine pocklington_prime (a := 19) [(2, 1), (5, 1), (17, 1), (7580507087, 1)] 45
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl
  · exact ⟨pr_0, by decide +kernel⟩
  · exact ⟨pr_2, by decide +kernel⟩
  · exact ⟨pr_6, by decide +kernel⟩
  · exact ⟨pr_177, by decide +kernel⟩
private lemma pr_183 : Nat.Prime 2223060697399 := by
  refine pocklington_prime (a := 6) [(2, 1), (3, 1), (43, 1), (8616514331, 1)] 46
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl
  · exact ⟨pr_0, by decide +kernel⟩
  · exact ⟨pr_1, by decide +kernel⟩
  · exact ⟨pr_13, by decide +kernel⟩
  · exact ⟨pr_179, by decide +kernel⟩
private lemma pr_184 : Nat.Prime 2342563593551 := by
  refine pocklington_prime (a := 11) [(2, 1), (5, 2), (29, 1), (179, 1), (373, 1)] 46
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl
  · exact ⟨pr_0, by decide +kernel⟩
  · exact ⟨pr_2, by decide +kernel⟩
  · exact ⟨pr_9, by decide +kernel⟩
  · exact ⟨pr_39, by decide +kernel⟩
  · exact ⟨pr_52, by decide +kernel⟩
private lemma pr_185 : Nat.Prime 2596850594251 := by
  refine pocklington_prime (a := 2) [(2, 1), (3, 1), (5, 3), (11, 1), (314769769, 1)] 46
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl
  · exact ⟨pr_0, by decide +kernel⟩
  · exact ⟨pr_1, by decide +kernel⟩
  · exact ⟨pr_2, by decide +kernel⟩
  · exact ⟨pr_4, by decide +kernel⟩
  · exact ⟨pr_169, by decide +kernel⟩
private lemma pr_186 : Nat.Prime 2763261471037 := by
  refine pocklington_prime (a := 2) [(2, 2), (3, 1), (11, 1), (233, 1), (2237, 1)] 46
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl
  · exact ⟨pr_0, by decide +kernel⟩
  · exact ⟨pr_1, by decide +kernel⟩
  · exact ⟨pr_4, by decide +kernel⟩
  · exact ⟨pr_43, by decide +kernel⟩
  · exact ⟨pr_92, by decide +kernel⟩
private lemma pr_187 : Nat.Prime 3957477592969 := by
  refine pocklington_prime (a := 11) [(2, 3), (3, 3), (37, 1), (495179879, 1)] 46
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl
  · exact ⟨pr_0, by decide +kernel⟩
  · exact ⟨pr_1, by decide +kernel⟩
  · exact ⟨pr_11, by decide +kernel⟩
  · exact ⟨pr_172, by decide +kernel⟩
private lemma pr_188 : Nat.Prime 4919781927337 := by
  refine pocklington_prime (a := 10) [(2, 3), (3, 1), (431, 1), (475616969, 1)] 47
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl
  · exact ⟨pr_0, by decide +kernel⟩
  · exact ⟨pr_1, by decide +kernel⟩
  · exact ⟨pr_56, by decide +kernel⟩
  · exact ⟨pr_171, by decide +kernel⟩
private lemma pr_189 : Nat.Prime 10721312280451 := by
  refine pocklington_prime (a := 2) [(2, 1), (3, 2), (5, 2), (583249, 1)] 48
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl
  · exact ⟨pr_0, by decide +kernel⟩
  · exact ⟨pr_1, by decide +kernel⟩
  · exact ⟨pr_2, by decide +kernel⟩
  · exact ⟨pr_140, by decide +kernel⟩
private lemma pr_190 : Nat.Prime 63062807620619 := by
  refine pocklington_prime (a := 2) [(2, 1), (13, 1), (2806247, 1)] 50
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl
  · exact ⟨pr_0, by decide +kernel⟩
  · exact ⟨pr_5, by decide +kernel⟩
  · exact ⟨pr_147, by decide +kernel⟩
private lemma pr_191 : Nat.Prime 126125615235209 := by
  refine pocklington_prime (a := 3) [(2, 3), (139, 1), (435257, 1)] 51
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl
  · exact ⟨pr_0, by decide +kernel⟩
  · exact ⟨pr_33, by decide +kernel⟩
  · exact ⟨pr_138, by decide +kernel⟩
private lemma pr_192 : Nat.Prime 223121900871383 := by
  refine pocklington_prime (a := 5) [(2, 1), (67, 1), (1427, 1), (2341, 1)] 52
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl
  · exact ⟨pr_0, by decide +kernel⟩
  · exact ⟨pr_18, by decide +kernel⟩
  · exact ⟨pr_85, by decide +kernel⟩
  · exact ⟨pr_95, by decide +kernel⟩
private lemma pr_193 : Nat.Prime 982478347112621 := by
  refine pocklington_prime (a := 2) [(2, 2), (5, 1), (7489739, 1)] 54
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl
  · exact ⟨pr_0, by decide +kernel⟩
  · exact ⟨pr_2, by decide +kernel⟩
  · exact ⟨pr_153, by decide +kernel⟩
private lemma pr_194 : Nat.Prime 1214880174800161 := by
  refine pocklington_prime (a := 53) [(2, 5), (3, 1), (5, 1), (11, 1), (1451, 1), (158574047, 1)] 55
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨pr_0, by decide +kernel⟩
  · exact ⟨pr_1, by decide +kernel⟩
  · exact ⟨pr_2, by decide +kernel⟩
  · exact ⟨pr_4, by decide +kernel⟩
  · exact ⟨pr_86, by decide +kernel⟩
  · exact ⟨pr_164, by decide +kernel⟩
private lemma pr_195 : Nat.Prime 1262374615598053 := by
  refine pocklington_prime (a := 2) [(2, 2), (3, 1), (11, 1), (113, 1), (15312511, 1)] 55
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl
  · exact ⟨pr_0, by decide +kernel⟩
  · exact ⟨pr_1, by decide +kernel⟩
  · exact ⟨pr_4, by decide +kernel⟩
  · exact ⟨pr_29, by decide +kernel⟩
  · exact ⟨pr_155, by decide +kernel⟩
private lemma pr_196 : Nat.Prime 2677462810456597 := by
  refine pocklington_prime (a := 2) [(2, 2), (3, 1), (223121900871383, 1)] 56
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl
  · exact ⟨pr_0, by decide +kernel⟩
  · exact ⟨pr_1, by decide +kernel⟩
  · exact ⟨pr_192, by decide +kernel⟩
private lemma pr_197 : Nat.Prime 4959495428213197 := by
  refine pocklington_prime (a := 2) [(2, 2), (3, 4), (13, 1), (607, 1), (727, 1)] 57
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl
  · exact ⟨pr_0, by decide +kernel⟩
  · exact ⟨pr_1, by decide +kernel⟩
  · exact ⟨pr_5, by decide +kernel⟩
  · exact ⟨pr_65, by decide +kernel⟩
  · exact ⟨pr_69, by decide +kernel⟩
private lemma pr_198 : Nat.Prime 12527576027449423 := by
  refine pocklington_prime (a := 3) [(2, 1), (3, 1), (113, 1), (971, 1), (1451, 1)] 58
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl
  · exact ⟨pr_0, by decide +kernel⟩
  · exact ⟨pr_1, by decide +kernel⟩
  · exact ⟨pr_29, by decide +kernel⟩
  · exact ⟨pr_75, by decide +kernel⟩
  · exact ⟨pr_86, by decide +kernel⟩
private lemma pr_199 : Nat.Prime 68849191361540237 := by
  refine pocklington_prime (a := 2) [(2, 2), (73, 1), (1028492111, 1)] 60
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl
  · exact ⟨pr_0, by decide +kernel⟩
  · exact ⟨pr_20, by decide +kernel⟩
  · exact ⟨pr_174, by decide +kernel⟩
private lemma pr_200 : Nat.Prime 74204973134036933 := by
  refine pocklington_prime (a := 2) [(2, 2), (11, 1), (1097, 1), (3989, 1), (385398191, 1)] 61
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl
  · exact ⟨pr_0, by decide +kernel⟩
  · exact ⟨pr_4, by decide +kernel⟩
  · exact ⟨pr_81, by decide +kernel⟩
  · exact ⟨pr_104, by decide +kernel⟩
  · exact ⟨pr_170, by decide +kernel⟩
private lemma pr_201 : Nat.Prime 376612854188049911 := by
  refine pocklington_prime (a := 19) [(2, 1), (5, 1), (31, 1), (1214880174800161, 1)] 63
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl
  · exact ⟨pr_0, by decide +kernel⟩
  · exact ⟨pr_2, by decide +kernel⟩
  · exact ⟨pr_10, by decide +kernel⟩
  · exact ⟨pr_194, by decide +kernel⟩
private lemma pr_202 : Nat.Prime 621264404075897639 := by
  refine pocklington_prime (a := 13) [(2, 1), (7, 1), (19, 1), (479, 1), (2519659, 1)] 64
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl
  · exact ⟨pr_0, by decide +kernel⟩
  · exact ⟨pr_3, by decide +kernel⟩
  · exact ⟨pr_7, by decide +kernel⟩
  · exact ⟨pr_60, by decide +kernel⟩
  · exact ⟨pr_146, by decide +kernel⟩
private lemma pr_203 : Nat.Prime 658285160947667809 := by
  refine pocklington_prime (a := 7) [(2, 5), (3, 1), (204907721, 1)] 64
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl
  · exact ⟨pr_0, by decide +kernel⟩
  · exact ⟨pr_1, by decide +kernel⟩
  · exact ⟨pr_166, by decide +kernel⟩
private lemma pr_204 : Nat.Prime 760411334253075059 := by
  refine pocklington_prime (a := 2) [(2, 1), (59, 1), (1492301861, 1)] 64
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl
  · exact ⟨pr_0, by decide +kernel⟩
  · exact ⟨pr_16, by decide +kernel⟩
  · exact ⟨pr_176, by decide +kernel⟩
private lemma pr_205 : Nat.Prime 1520822668506122789 := by
  refine pocklington_prime (a := 2) [(2, 2), (109, 1), (709, 1), (4919781927337, 1)] 65
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl
  · exact ⟨pr_0, by decide +kernel⟩
  · exact ⟨pr_28, by decide +kernel⟩
  · exact ⟨pr_68, by decide +kernel⟩
  · exact ⟨pr_188, by decide +kernel⟩
private lemma pr_206 : Nat.Prime 5603224710686507921 := by
  refine pocklington_prime (a := 3) [(2, 4), (5, 1), (29, 1), (1031, 1), (2342563593551, 1)] 67
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl
  · exact ⟨pr_0, by decide +kernel⟩
  · exact ⟨pr_2, by decide +kernel⟩
  · exact ⟨pr_9, by decide +kernel⟩
  · exact ⟨pr_79, by decide +kernel⟩
  · exact ⟨pr_184, by decide +kernel⟩
private lemma pr_207 : Nat.Prime 1672460886283767145129 := by
  refine pocklington_prime (a := 13) [(2, 3), (3, 1), (4959495428213197, 1)] 75
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl
  · exact ⟨pr_0, by decide +kernel⟩
  · exact ⟨pr_1, by decide +kernel⟩
  · exact ⟨pr_197, by decide +kernel⟩
private lemma pr_208 : Nat.Prime 2981337598164468584387 := by
  refine pocklington_prime (a := 2) [(2, 1), (257, 1), (463, 1), (12527576027449423, 1)] 76
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl
  · exact ⟨pr_0, by decide +kernel⟩
  · exact ⟨pr_45, by decide +kernel⟩
  · exact ⟨pr_59, by decide +kernel⟩
  · exact ⟨pr_198, by decide +kernel⟩
private lemma pr_209 : Nat.Prime 3798387972099800445217 := by
  refine pocklington_prime (a := 7) [(2, 5), (3, 1), (71, 1), (2763261471037, 1)] 76
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl
  · exact ⟨pr_0, by decide +kernel⟩
  · exact ⟨pr_1, by decide +kernel⟩
  · exact ⟨pr_19, by decide +kernel⟩
  · exact ⟨pr_186, by decide +kernel⟩
private lemma pr_210 : Nat.Prime 14601961121023482968633 := by
  refine pocklington_prime (a := 3) [(2, 3), (13, 1), (41, 1), (1279, 1), (2677462810456597, 1)] 78
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl
  · exact ⟨pr_0, by decide +kernel⟩
  · exact ⟨pr_5, by decide +kernel⟩
  · exact ⟨pr_12, by decide +kernel⟩
  · exact ⟨pr_83, by decide +kernel⟩
  · exact ⟨pr_196, by decide +kernel⟩
private lemma pr_211 : Nat.Prime 41562562707603829700579 := by
  refine pocklington_prime (a := 2) [(2, 1), (7, 1), (11, 1), (181, 1), (967, 1), (278663953, 1)] 80
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨pr_0, by decide +kernel⟩
  · exact ⟨pr_3, by decide +kernel⟩
  · exact ⟨pr_4, by decide +kernel⟩
  · exact ⟨pr_40, by decide +kernel⟩
  · exact ⟨pr_74, by decide +kernel⟩
  · exact ⟨pr_168, by decide +kernel⟩
private lemma pr_212 : Nat.Prime 42014930013218848071161 := by
  refine pocklington_prime (a := 6) [(2, 3), (5, 1), (2789, 1), (376612854188049911, 1)] 80
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl
  · exact ⟨pr_0, by decide +kernel⟩
  · exact ⟨pr_2, by decide +kernel⟩
  · exact ⟨pr_99, by decide +kernel⟩
  · exact ⟨pr_201, by decide +kernel⟩
private lemma pr_213 : Nat.Prime 83125125415207659399659 := by
  refine pocklington_prime (a := 2) [(2, 1), (7, 1), (263, 1), (331, 1), (353, 1), (164872223, 1)] 81
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨pr_0, by decide +kernel⟩
  · exact ⟨pr_3, by decide +kernel⟩
  · exact ⟨pr_46, by decide +kernel⟩
  · exact ⟨pr_48, by decide +kernel⟩
  · exact ⟨pr_50, by decide +kernel⟩
  · exact ⟨pr_165, by decide +kernel⟩
private lemma pr_214 : Nat.Prime 1344477760423003138277153 := by
  refine pocklington_prime (a := 3) [(2, 5), (42014930013218848071161, 1)] 85
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl
  · exact ⟨pr_0, by decide +kernel⟩
  · exact ⟨pr_212, by decide +kernel⟩
private lemma pr_215 : Nat.Prime 2067047678914106782682839 := by
  refine pocklington_prime (a := 3) [(2, 1), (3, 1), (7, 2), (7039841, 1), (836468219, 1)] 85
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl
  · exact ⟨pr_0, by decide +kernel⟩
  · exact ⟨pr_1, by decide +kernel⟩
  · exact ⟨pr_3, by decide +kernel⟩
  · exact ⟨pr_152, by decide +kernel⟩
  · exact ⟨pr_173, by decide +kernel⟩
private lemma pr_216 : Nat.Prime 9584966384415098572313813 := by
  refine pocklington_prime (a := 2) [(2, 2), (29, 1), (31, 1), (41, 1), (439, 1), (1282352651, 1)] 87
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨pr_0, by decide +kernel⟩
  · exact ⟨pr_9, by decide +kernel⟩
  · exact ⟨pr_10, by decide +kernel⟩
  · exact ⟨pr_12, by decide +kernel⟩
  · exact ⟨pr_57, by decide +kernel⟩
  · exact ⟨pr_175, by decide +kernel⟩
private lemma pr_217 : Nat.Prime 28824271252900355380081543 := by
  refine pocklington_prime (a := 11) [(2, 1), (3, 1), (7, 1), (47, 1), (14601961121023482968633, 1)] 89
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl
  · exact ⟨pr_0, by decide +kernel⟩
  · exact ⟨pr_1, by decide +kernel⟩
  · exact ⟨pr_3, by decide +kernel⟩
  · exact ⟨pr_14, by decide +kernel⟩
  · exact ⟨pr_210, by decide +kernel⟩
private lemma pr_218 : Nat.Prime 124604562997396281440088839 := by
  refine pocklington_prime (a := 17) [(2, 1), (13, 1), (1288686204791, 1)] 91
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl
  · exact ⟨pr_0, by decide +kernel⟩
  · exact ⟨pr_5, by decide +kernel⟩
  · exact ⟨pr_182, by decide +kernel⟩
private lemma pr_219 : Nat.Prime 249209125994792562880159139 := by
  refine pocklington_prime (a := 2) [(2, 1), (13, 1), (9584966384415098572313813, 1)] 92
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl
  · exact ⟨pr_0, by decide +kernel⟩
  · exact ⟨pr_5, by decide +kernel⟩
  · exact ⟨pr_216, by decide +kernel⟩
private lemma pr_220 : Nat.Prime 151709936158568605015805824219 := by
  refine pocklington_prime (a := 10) [(2, 1), (3, 1), (5603224710686507921, 1)] 101
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl
  · exact ⟨pr_0, by decide +kernel⟩
  · exact ⟨pr_1, by decide +kernel⟩
  · exact ⟨pr_206, by decide +kernel⟩
private lemma pr_221 : Nat.Prime 752733540599208566014011977651 := by
  refine pocklington_prime (a := 2) [(2, 1), (5, 2), (499, 1), (601, 1), (10721312280451, 1)] 104
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl
  · exact ⟨pr_0, by decide +kernel⟩
  · exact ⟨pr_2, by decide +kernel⟩
  · exact ⟨pr_61, by decide +kernel⟩
  · exact ⟨pr_64, by decide +kernel⟩
  · exact ⟨pr_189, by decide +kernel⟩
private lemma pr_222 : Nat.Prime 4135004858806935772350058449161 := by
  refine pocklington_prime (a := 3) [(2, 3), (5, 1), (13, 1), (3847, 1), (2067047678914106782682839, 1)] 106
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl
  · exact ⟨pr_0, by decide +kernel⟩
  · exact ⟨pr_2, by decide +kernel⟩
  · exact ⟨pr_5, by decide +kernel⟩
  · exact ⟨pr_103, by decide +kernel⟩
  · exact ⟨pr_215, by decide +kernel⟩
private lemma pr_223 : Nat.Prime 4620087986817459323235270277919 := by
  refine pocklington_prime (a := 7) [(2, 1), (2981337598164468584387, 1)] 106
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl
  · exact ⟨pr_0, by decide +kernel⟩
  · exact ⟨pr_208, by decide +kernel⟩
private lemma pr_224 : Nat.Prime 9240175973634918646470540553229 := by
  refine pocklington_prime (a := 2) [(2, 2), (74204973134036933, 1)] 107
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl
  · exact ⟨pr_0, by decide +kernel⟩
  · exact ⟨pr_200, by decide +kernel⟩
private lemma pr_225 : Nat.Prime 10587956951626684134283136826361 := by
  refine pocklington_prime (a := 7) [(2, 3), (3, 2), (5, 1), (1987, 1), (2223060697399, 1)] 108
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl
  · exact ⟨pr_0, by decide +kernel⟩
  · exact ⟨pr_1, by decide +kernel⟩
  · exact ⟨pr_2, by decide +kernel⟩
  · exact ⟨pr_90, by decide +kernel⟩
  · exact ⟨pr_183, by decide +kernel⟩
private lemma pr_226 : Nat.Prime 89275859570173450051628255036471 := by
  refine pocklington_prime (a := 7) [(2, 1), (5, 1), (3798387972099800445217, 1)] 111
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl
  · exact ⟨pr_0, by decide +kernel⟩
  · exact ⟨pr_2, by decide +kernel⟩
  · exact ⟨pr_209, by decide +kernel⟩
private lemma pr_227 : Nat.Prime 1159697109109963524732625268385223 := by
  refine pocklington_prime (a := 3) [(2, 1), (3, 1), (7, 1), (28824271252900355380081543, 1)] 114
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl
  · exact ⟨pr_0, by decide +kernel⟩
  · exact ⟨pr_1, by decide +kernel⟩
  · exact ⟨pr_3, by decide +kernel⟩
  · exact ⟨pr_217, by decide +kernel⟩
private lemma pr_228 : Nat.Prime 1902105892760622407929861405645687 := by
  refine pocklington_prime (a := 3) [(2, 1), (3, 1), (37, 1), (68849191361540237, 1)] 115
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl
  · exact ⟨pr_0, by decide +kernel⟩
  · exact ⟨pr_1, by decide +kernel⟩
  · exact ⟨pr_11, by decide +kernel⟩
  · exact ⟨pr_199, by decide +kernel⟩
private lemma pr_229 : Nat.Prime 2334827726619652487974426523047831 := by
  refine pocklington_prime (a := 6) [(2, 1), (3, 1), (5, 1), (7, 1), (23, 1), (4177, 1), (1672460886283767145129, 1)] 115
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨pr_0, by decide +kernel⟩
  · exact ⟨pr_1, by decide +kernel⟩
  · exact ⟨pr_2, by decide +kernel⟩
  · exact ⟨pr_3, by decide +kernel⟩
  · exact ⟨pr_8, by decide +kernel⟩
  · exact ⟨pr_105, by decide +kernel⟩
  · exact ⟨pr_207, by decide +kernel⟩
private lemma pr_230 : Nat.Prime 3004861920921288035586391337196977 := by
  refine pocklington_prime (a := 3) [(2, 4), (11, 3), (41, 1), (621264404075897639, 1)] 116
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl
  · exact ⟨pr_0, by decide +kernel⟩
  · exact ⟨pr_4, by decide +kernel⟩
  · exact ⟨pr_12, by decide +kernel⟩
  · exact ⟨pr_202, by decide +kernel⟩
private lemma pr_231 : Nat.Prime 24107619115213502748641640303374459 := by
  refine pocklington_prime (a := 2) [(2, 1), (8215547519, 1), (982478347112621, 1)] 119
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl
  · exact ⟨pr_0, by decide +kernel⟩
  · exact ⟨pr_178, by decide +kernel⟩
  · exact ⟨pr_193, by decide +kernel⟩
private lemma pr_232 : Nat.Prime 37357243625914439807590824368765297 := by
  refine pocklington_prime (a := 3) [(2, 4), (2334827726619652487974426523047831, 1)] 119
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl
  · exact ⟨pr_0, by decide +kernel⟩
  · exact ⟨pr_229, by decide +kernel⟩
private lemma pr_233 : Nat.Prime 48215238230427005497283280606688829 := by
  refine pocklington_prime (a := 2) [(2, 2), (11, 1), (31, 1), (233, 1), (151709936158568605015805824219, 1)] 120
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl
  · exact ⟨pr_0, by decide +kernel⟩
  · exact ⟨pr_4, by decide +kernel⟩
  · exact ⟨pr_10, by decide +kernel⟩
  · exact ⟨pr_43, by decide +kernel⟩
  · exact ⟨pr_220, by decide +kernel⟩
private lemma pr_234 : Nat.Prime 2532223401938984387917736439012386891849 := by
  refine pocklington_prime (a := 3) [(2, 3), (37, 1), (229, 1), (37357243625914439807590824368765297, 1)] 135
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl
  · exact ⟨pr_0, by decide +kernel⟩
  · exact ⟨pr_11, by decide +kernel⟩
  · exact ⟨pr_42, by decide +kernel⟩
  · exact ⟨pr_232, by decide +kernel⟩
private lemma pr_235 : Nat.Prime 2897205450028128333326255048375325045779 := by
  refine pocklington_prime (a := 2) [(2, 1), (593, 1), (658285160947667809, 1)] 136
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl
  · exact ⟨pr_0, by decide +kernel⟩
  · exact ⟨pr_63, by decide +kernel⟩
  · exact ⟨pr_203, by decide +kernel⟩
private lemma pr_236 : Nat.Prime 5794410900056256666652510096750650036479 := by
  refine pocklington_prime (a := 7) [(2, 1), (7, 1), (1987, 1), (752733540599208566014011977651, 1)] 137
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl
  · exact ⟨pr_0, by decide +kernel⟩
  · exact ⟨pr_3, by decide +kernel⟩
  · exact ⟨pr_90, by decide +kernel⟩
  · exact ⟨pr_221, by decide +kernel⟩
private lemma pr_237 : Nat.Prime 319150357964198560942553603618929053359226839 := by
  refine pocklington_prime (a := 7) [(2, 1), (7, 1), (47, 1), (53, 1), (3957477592969, 1), (1262374615598053, 1)] 152
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨pr_0, by decide +kernel⟩
  · exact ⟨pr_3, by decide +kernel⟩
  · exact ⟨pr_14, by decide +kernel⟩
  · exact ⟨pr_15, by decide +kernel⟩
  · exact ⟨pr_187, by decide +kernel⟩
  · exact ⟨pr_195, by decide +kernel⟩
private lemma pr_238 : Nat.Prime 638300715928397121885107207237858106718207559 := by
  refine pocklington_prime (a := 11) [(2, 1), (11, 1), (1159697109109963524732625268385223, 1)] 153
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl
  · exact ⟨pr_0, by decide +kernel⟩
  · exact ⟨pr_4, by decide +kernel⟩
  · exact ⟨pr_227, by decide +kernel⟩
private lemma pr_239 : Nat.Prime 157097933903581171241240700738174399367378526213519 := by
  refine pocklington_prime (a := 7) [(2, 1), (83, 1), (223, 1), (10587956951626684134283136826361, 1)] 171
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl
  · exact ⟨pr_0, by decide +kernel⟩
  · exact ⟨pr_22, by decide +kernel⟩
  · exact ⟨pr_41, by decide +kernel⟩
  · exact ⟨pr_225, by decide +kernel⟩
private lemma pr_240 : Nat.Prime 314195867807162342482481401476348798734757052084379 := by
  refine pocklington_prime (a := 2) [(2, 1), (103, 1), (3004861920921288035586391337196977, 1)] 172
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl
  · exact ⟨pr_0, by decide +kernel⟩
  · exact ⟨pr_26, by decide +kernel⟩
  · exact ⟨pr_230, by decide +kernel⟩
private lemma pr_241 : Nat.Prime 53831020933467220556352297274242101512826558355090500647 := by
  refine pocklington_prime (a := 3) [(2, 1), (3, 1), (2532223401938984387917736439012386891849, 1)] 190
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl
  · exact ⟨pr_0, by decide +kernel⟩
  · exact ⟨pr_1, by decide +kernel⟩
  · exact ⟨pr_234, by decide +kernel⟩
private lemma pr_242 : Nat.Prime 107662041866934441112704594548484203025653116710181223759 := by
  refine pocklington_prime (a := 7) [(2, 1), (37, 1), (4135004858806935772350058449161, 1)] 191
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl
  · exact ⟨pr_0, by decide +kernel⟩
  · exact ⟨pr_11, by decide +kernel⟩
  · exact ⟨pr_222, by decide +kernel⟩
private lemma pr_243 : Nat.Prime 215324083733868882225409189096968406051306233420362002589 := by
  refine pocklington_prime (a := 2) [(2, 2), (53831020933467220556352297274242101512826558355090500647, 1)] 192
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl
  · exact ⟨pr_0, by decide +kernel⟩
  · exact ⟨pr_241, by decide +kernel⟩
private lemma pr_244 : Nat.Prime 95803929251626547899669085095725055936001631129488245449921179 := by
  refine pocklington_prime (a := 2) [(2, 1), (53, 1), (1193, 1), (1902105892760622407929861405645687, 1)] 210
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl
  · exact ⟨pr_0, by decide +kernel⟩
  · exact ⟨pr_15, by decide +kernel⟩
  · exact ⟨pr_82, by decide +kernel⟩
  · exact ⟨pr_228, by decide +kernel⟩
private lemma pr_245 : Nat.Prime 191607858503253095799338170191450111872003262258976490898206849 := by
  refine pocklington_prime (a := 3) [(2, 7), (281, 1), (2596850594251, 1), (1344477760423003138277153, 1)] 211
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl
  · exact ⟨pr_0, by decide +kernel⟩
  · exact ⟨pr_47, by decide +kernel⟩
  · exact ⟨pr_185, by decide +kernel⟩
  · exact ⟨pr_214, by decide +kernel⟩
private lemma pr_246 : Nat.Prime 313376377052796967457679771391648381017668183453916381652435385401139 := by
  refine pocklington_prime (a := 2) [(2, 1), (7, 1), (61, 1), (751, 1), (89275859570173450051628255036471, 1)] 232
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl
  · exact ⟨pr_0, by decide +kernel⟩
  · exact ⟨pr_3, by decide +kernel⟩
  · exact ⟨pr_17, by decide +kernel⟩
  · exact ⟨pr_70, by decide +kernel⟩
  · exact ⟨pr_226, by decide +kernel⟩

-- 13-step base chain from 9770 down to 5
private lemma base_0 : arithmeticDerivative 9770 = 6849 := by
  have h1 : 9770 = prodPow [(2, 1), (5, 1), (977, 1)] := by decide
  have h2 : derivPow [(2, 1), (5, 1), (977, 1)] = 6849 := by decide
  rw [h1, arithmeticDerivative_prodPow [(2, 1), (5, 1), (977, 1)] (by decide) ?_, h2]
  intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl
  · exact ⟨pr_0, by decide⟩
  · exact ⟨pr_2, by decide⟩
  · exact ⟨pr_76, by decide⟩
private lemma base_1 : arithmeticDerivative 6849 = 4575 := by
  have h1 : 6849 = prodPow [(3, 2), (761, 1)] := by decide
  have h2 : derivPow [(3, 2), (761, 1)] = 4575 := by decide
  rw [h1, arithmeticDerivative_prodPow [(3, 2), (761, 1)] (by decide) ?_, h2]
  intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl
  · exact ⟨pr_1, by decide⟩
  · exact ⟨pr_71, by decide⟩
private lemma base_2 : arithmeticDerivative 4575 = 3430 := by
  have h1 : 4575 = prodPow [(3, 1), (5, 2), (61, 1)] := by decide
  have h2 : derivPow [(3, 1), (5, 2), (61, 1)] = 3430 := by decide
  rw [h1, arithmeticDerivative_prodPow [(3, 1), (5, 2), (61, 1)] (by decide) ?_, h2]
  intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl
  · exact ⟨pr_1, by decide⟩
  · exact ⟨pr_2, by decide⟩
  · exact ⟨pr_17, by decide⟩
private lemma base_3 : arithmeticDerivative 3430 = 3871 := by
  have h1 : 3430 = prodPow [(2, 1), (5, 1), (7, 3)] := by decide
  have h2 : derivPow [(2, 1), (5, 1), (7, 3)] = 3871 := by decide
  rw [h1, arithmeticDerivative_prodPow [(2, 1), (5, 1), (7, 3)] (by decide) ?_, h2]
  intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl
  · exact ⟨pr_0, by decide⟩
  · exact ⟨pr_2, by decide⟩
  · exact ⟨pr_3, by decide⟩
private lemma base_4 : arithmeticDerivative 3871 = 1155 := by
  have h1 : 3871 = prodPow [(7, 2), (79, 1)] := by decide
  have h2 : derivPow [(7, 2), (79, 1)] = 1155 := by decide
  rw [h1, arithmeticDerivative_prodPow [(7, 2), (79, 1)] (by decide) ?_, h2]
  intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl
  · exact ⟨pr_3, by decide⟩
  · exact ⟨pr_21, by decide⟩
private lemma base_5 : arithmeticDerivative 1155 = 886 := by
  have h1 : 1155 = prodPow [(3, 1), (5, 1), (7, 1), (11, 1)] := by decide
  have h2 : derivPow [(3, 1), (5, 1), (7, 1), (11, 1)] = 886 := by decide
  rw [h1, arithmeticDerivative_prodPow [(3, 1), (5, 1), (7, 1), (11, 1)] (by decide) ?_, h2]
  intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl
  · exact ⟨pr_1, by decide⟩
  · exact ⟨pr_2, by decide⟩
  · exact ⟨pr_3, by decide⟩
  · exact ⟨pr_4, by decide⟩
private lemma base_6 : arithmeticDerivative 886 = 445 := by
  have h1 : 886 = prodPow [(2, 1), (443, 1)] := by decide
  have h2 : derivPow [(2, 1), (443, 1)] = 445 := by decide
  rw [h1, arithmeticDerivative_prodPow [(2, 1), (443, 1)] (by decide) ?_, h2]
  intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl
  · exact ⟨pr_0, by decide⟩
  · exact ⟨pr_58, by decide⟩
private lemma base_7 : arithmeticDerivative 445 = 94 := by
  have h1 : 445 = prodPow [(5, 1), (89, 1)] := by decide
  have h2 : derivPow [(5, 1), (89, 1)] = 94 := by decide
  rw [h1, arithmeticDerivative_prodPow [(5, 1), (89, 1)] (by decide) ?_, h2]
  intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl
  · exact ⟨pr_2, by decide⟩
  · exact ⟨pr_23, by decide⟩
private lemma base_8 : arithmeticDerivative 94 = 49 := by
  have h1 : 94 = prodPow [(2, 1), (47, 1)] := by decide
  have h2 : derivPow [(2, 1), (47, 1)] = 49 := by decide
  rw [h1, arithmeticDerivative_prodPow [(2, 1), (47, 1)] (by decide) ?_, h2]
  intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl
  · exact ⟨pr_0, by decide⟩
  · exact ⟨pr_14, by decide⟩
private lemma base_9 : arithmeticDerivative 49 = 14 := by
  have h1 : 49 = prodPow [(7, 2)] := by decide
  have h2 : derivPow [(7, 2)] = 14 := by decide
  rw [h1, arithmeticDerivative_prodPow [(7, 2)] (by decide) ?_, h2]
  intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  subst hx; exact ⟨pr_3, by decide⟩
private lemma base_10 : arithmeticDerivative 14 = 9 := by
  have h1 : 14 = prodPow [(2, 1), (7, 1)] := by decide
  have h2 : derivPow [(2, 1), (7, 1)] = 9 := by decide
  rw [h1, arithmeticDerivative_prodPow [(2, 1), (7, 1)] (by decide) ?_, h2]
  intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl
  · exact ⟨pr_0, by decide⟩
  · exact ⟨pr_3, by decide⟩
private lemma base_11 : arithmeticDerivative 9 = 6 := by
  have h1 : 9 = prodPow [(3, 2)] := by decide
  have h2 : derivPow [(3, 2)] = 6 := by decide
  rw [h1, arithmeticDerivative_prodPow [(3, 2)] (by decide) ?_, h2]
  intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  subst hx; exact ⟨pr_1, by decide⟩
private lemma base_12 : arithmeticDerivative 6 = 5 := by
  have h1 : 6 = prodPow [(2, 1), (3, 1)] := by decide
  have h2 : derivPow [(2, 1), (3, 1)] = 5 := by decide
  rw [h1, arithmeticDerivative_prodPow [(2, 1), (3, 1)] (by decide) ?_, h2]
  intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl
  · exact ⟨pr_0, by decide⟩
  · exact ⟨pr_1, by decide⟩

private lemma chain_13 : arithmeticDerivative^[13] 9770 = 5 := by
  simp only [Function.iterate_succ_apply, Function.iterate_zero, id_eq,
    base_0, base_1, base_2, base_3, base_4, base_5, base_6, base_7, base_8, base_9, base_10, base_11, base_12]

private lemma chain_15 : arithmeticDerivative^[15] (2 * 301907) = 5 := by
  have h1 : arithmeticDerivative (2 * 301907) = 31 * 9739 :=
    (product_primes Nat.prime_two pr_134).trans (by decide)
  have h2 : arithmeticDerivative (31 * 9739) = 9770 :=
    (product_primes pr_10 pr_110).trans (by decide)
  have h12 : arithmeticDerivative^[2] (2 * 301907) = 9770 := by
    rw [Function.iterate_succ_apply, Function.iterate_one, h1, h2]
  rw [show (15 : ℕ) = 13 + 2 by decide, Function.iterate_add_apply, h12, chain_13]

-- 15 extend_two steps (15 + 30 = 45 steps total)
private lemma ext_0 : arithmeticDerivative^[2] (2 * 13887191) = 2 * 301907 := by
  have hsub : 23 * 603791 - 2 = 13887191 := by decide +kernel
  have h := (extend_two (r := 301907) pr_8 pr_141 (by decide +kernel) (by decide +kernel) (hsub.symm ▸ pr_154)).1
  rwa [hsub] at h
private lemma ext_1 : arithmeticDerivative^[2] (2 * 138871883) = 2 * 13887191 := by
  have hsub : 5 * 27774377 - 2 = 138871883 := by decide +kernel
  have h := (extend_two (r := 13887191) pr_2 pr_158 (by decide +kernel) (by decide +kernel) (hsub.symm ▸ pr_162)).1
  rwa [hsub] at h
private lemma ext_2 : arithmeticDerivative^[2] (2 * 29718571511) = 2 * 138871883 := by
  have hsub : 107 * 277743659 - 2 = 29718571511 := by decide +kernel
  have h := (extend_two (r := 138871883) pr_27 pr_167 (by decide +kernel) (by decide +kernel) (hsub.symm ▸ pr_180)).1
  rwa [hsub] at h
private lemma ext_3 : arithmeticDerivative^[2] (2 * 63062807620619) = 2 * 29718571511 := by
  have hsub : 1061 * 59437141961 - 2 = 63062807620619 := by decide +kernel
  have h := (extend_two (r := 29718571511) pr_80 pr_181 (by decide +kernel) (by decide +kernel) (hsub.symm ▸ pr_190)).1
  rwa [hsub] at h
private lemma ext_4 : arithmeticDerivative^[2] (2 * 760411334253075059) = 2 * 63062807620619 := by
  have hsub : 6029 * 126125615235209 - 2 = 760411334253075059 := by decide +kernel
  have h := (extend_two (r := 63062807620619) pr_109 pr_191 (by decide +kernel) (by decide +kernel) (hsub.symm ▸ pr_204)).1
  rwa [hsub] at h
private lemma ext_5 : arithmeticDerivative^[2] (2 * 41562562707603829700579) = 2 * 760411334253075059 := by
  have hsub : 27329 * 1520822668506122789 - 2 = 41562562707603829700579 := by decide +kernel
  have h := (extend_two (r := 760411334253075059) pr_115 pr_205 (by decide +kernel) (by decide +kernel) (hsub.symm ▸ pr_211)).1
  rwa [hsub] at h
private lemma ext_6 : arithmeticDerivative^[2] (2 * 124604562997396281440088839) = 2 * 41562562707603829700579 := by
  have hsub : 1499 * 83125125415207659399659 - 2 = 124604562997396281440088839 := by decide +kernel
  have h := (extend_two (r := 41562562707603829700579) pr_87 pr_213 (by decide +kernel) (by decide +kernel) (hsub.symm ▸ pr_218)).1
  rwa [hsub] at h
private lemma ext_7 : arithmeticDerivative^[2] (2 * 4620087986817459323235270277919) = 2 * 124604562997396281440088839 := by
  have hsub : 18539 * 249209125994792562880159139 - 2 = 4620087986817459323235270277919 := by decide +kernel
  have h := (extend_two (r := 124604562997396281440088839) pr_113 pr_219 (by decide +kernel) (by decide +kernel) (hsub.symm ▸ pr_223)).1
  rwa [hsub] at h
private lemma ext_8 : arithmeticDerivative^[2] (2 * 24107619115213502748641640303374459) = 2 * 4620087986817459323235270277919 := by
  have hsub : 2609 * 9240175973634918646470540553229 - 2 = 24107619115213502748641640303374459 := by decide +kernel
  have h := (extend_two (r := 4620087986817459323235270277919) pr_97 pr_224 (by decide +kernel) (by decide +kernel) (hsub.symm ▸ pr_231)).1
  rwa [hsub] at h
private lemma ext_9 : arithmeticDerivative^[2] (2 * 2897205450028128333326255048375325045779) = 2 * 24107619115213502748641640303374459 := by
  have hsub : 60089 * 48215238230427005497283280606688829 - 2 = 2897205450028128333326255048375325045779 := by decide +kernel
  have h := (extend_two (r := 24107619115213502748641640303374459) pr_123 pr_233 (by decide +kernel) (by decide +kernel) (hsub.symm ▸ pr_235)).1
  rwa [hsub] at h
private lemma ext_10 : arithmeticDerivative^[2] (2 * 319150357964198560942553603618929053359226839) = 2 * 2897205450028128333326255048375325045779 := by
  have hsub : 55079 * 5794410900056256666652510096750650036479 - 2 = 319150357964198560942553603618929053359226839 := by decide +kernel
  have h := (extend_two (r := 2897205450028128333326255048375325045779) pr_120 pr_236 (by decide +kernel) (by decide +kernel) (hsub.symm ▸ pr_237)).1
  rwa [hsub] at h
private lemma ext_11 : arithmeticDerivative^[2] (2 * 157097933903581171241240700738174399367378526213519) = 2 * 319150357964198560942553603618929053359226839 := by
  have hsub : 246119 * 638300715928397121885107207237858106718207559 - 2 = 157097933903581171241240700738174399367378526213519 := by decide +kernel
  have h := (extend_two (r := 319150357964198560942553603618929053359226839) pr_133 pr_238 (by decide +kernel) (by decide +kernel) (hsub.symm ▸ pr_239)).1
  rwa [hsub] at h
private lemma ext_12 : arithmeticDerivative^[2] (2 * 107662041866934441112704594548484203025653116710181223759) = 2 * 157097933903581171241240700738174399367378526213519 := by
  have hsub : 342659 * 314195867807162342482481401476348798734757052084379 - 2 = 107662041866934441112704594548484203025653116710181223759 := by decide +kernel
  have h := (extend_two (r := 157097933903581171241240700738174399367378526213519) pr_135 pr_240 (by decide +kernel) (by decide +kernel) (hsub.symm ▸ pr_242)).1
  rwa [hsub] at h
private lemma ext_13 : arithmeticDerivative^[2] (2 * 95803929251626547899669085095725055936001631129488245449921179) = 2 * 107662041866934441112704594548484203025653116710181223759 := by
  have hsub : 444929 * 215324083733868882225409189096968406051306233420362002589 - 2 = 95803929251626547899669085095725055936001631129488245449921179 := by decide +kernel
  have h := (extend_two (r := 107662041866934441112704594548484203025653116710181223759) pr_139 pr_243 (by decide +kernel) (by decide +kernel) (hsub.symm ▸ pr_244)).1
  rwa [hsub] at h
private lemma ext_14 : arithmeticDerivative^[2] (2 * 313376377052796967457679771391648381017668183453916381652435385401139) = 2 * 95803929251626547899669085095725055936001631129488245449921179 := by
  have hsub : 1635509 * 191607858503253095799338170191450111872003262258976490898206849 - 2 = 313376377052796967457679771391648381017668183453916381652435385401139 := by decide +kernel
  have h := (extend_two (r := 95803929251626547899669085095725055936001631129488245449921179) pr_145 pr_245 (by decide +kernel) (by decide +kernel) (hsub.symm ▸ pr_246)).1
  rwa [hsub] at h

private lemma chain_45 : arithmeticDerivative^[45] (2 * 313376377052796967457679771391648381017668183453916381652435385401139) = 5 := by
  rw [show (45 : ℕ) = 43 + 2 by decide, Function.iterate_add_apply, ext_14]
  rw [show (43 : ℕ) = 41 + 2 by decide, Function.iterate_add_apply, ext_13]
  rw [show (41 : ℕ) = 39 + 2 by decide, Function.iterate_add_apply, ext_12]
  rw [show (39 : ℕ) = 37 + 2 by decide, Function.iterate_add_apply, ext_11]
  rw [show (37 : ℕ) = 35 + 2 by decide, Function.iterate_add_apply, ext_10]
  rw [show (35 : ℕ) = 33 + 2 by decide, Function.iterate_add_apply, ext_9]
  rw [show (33 : ℕ) = 31 + 2 by decide, Function.iterate_add_apply, ext_8]
  rw [show (31 : ℕ) = 29 + 2 by decide, Function.iterate_add_apply, ext_7]
  rw [show (29 : ℕ) = 27 + 2 by decide, Function.iterate_add_apply, ext_6]
  rw [show (27 : ℕ) = 25 + 2 by decide, Function.iterate_add_apply, ext_5]
  rw [show (25 : ℕ) = 23 + 2 by decide, Function.iterate_add_apply, ext_4]
  rw [show (23 : ℕ) = 21 + 2 by decide, Function.iterate_add_apply, ext_3]
  rw [show (21 : ℕ) = 19 + 2 by decide, Function.iterate_add_apply, ext_2]
  rw [show (19 : ℕ) = 17 + 2 by decide, Function.iterate_add_apply, ext_1]
  rw [show (17 : ℕ) = 15 + 2 by decide, Function.iterate_add_apply, ext_0]
  exact chain_15

private theorem solve_H1 : OMA.R_oeis_a189760_R1.H1 := by
  exact ⟨313376377052796967457679771391648381017668183453916381652435385401139, by decide +kernel, pr_246, chain_45⟩

end OMA.Proof_oeis_a189760_R1_H1

theorem OMA.solution : OMA.R_oeis_a189760_R1.H1 :=
  OMA.Proof_oeis_a189760_R1_H1.solve_H1
