import OMAReductions.R_mo_116563_R2
import Mathlib

-- Step mo-116563.R2.H1
-- Credit: @granaria
-- Verified with the local definitions inlined via lake env lean --stdin.
-- The read-only filesystem prevented the Obsidian session entry.

open Matrix Finset OMA.S_mo_116563 OMA.R_mo_116563_R2
namespace RowForms

variable {n m k : ℕ}

abbrev Sq (n : ℕ) := Matrix (Fin n) (Fin n) ℤ

structure Good (H : Sq n) : Prop where
  low : ∀ i j, j < i → H i j = 0
  pos : ∀ i, 0 < H i i
  red : ∀ i j, i < j → 0 ≤ H i j ∧ H i j < H j j

theorem Good.detEq {H : Sq n} (h : Good H) : H.det = ∏ i, H i i :=
  det_of_isUpperTriangular (fun i j hij => h.low i j hij)

theorem Good.detPos {H : Sq n} (h : Good H) : 0 < H.det := by
  rw [h.detEq]
  exact prod_pos fun i _ => h.pos i

def rows (X : Matrix (Fin k) (Fin n) ℤ) := LinearMap.range X.vecMulLinear

theorem own (X : Matrix (Fin k) (Fin n) ℤ) (i : Fin k) : X i ∈ rows X :=
  ⟨Pi.single i 1, single_one_vecMul i X⟩

theorem factor {X : Matrix (Fin k) (Fin n) ℤ} {Z : Matrix (Fin m) (Fin n) ℤ}
    (h : ∀ i, Z i ∈ rows X) : ∃ U : Matrix (Fin m) (Fin k) ℤ, Z = U * X := by
  choose u hu using fun i => show ∃ v, v ᵥ* X = Z i from h i
  exact ⟨Matrix.of u, Matrix.ext fun i j => congrFun (hu i).symm j⟩

theorem reduce (L : Submodule ℤ (Fin n → ℤ)) (T : Sq n)
    (ht : ∀ i, T i ∈ L) (hl : ∀ i j, j < i → T i j = 0)
    (hp : ∀ i, 0 < T i i) (x : Fin n → ℤ) (s : ℕ) :
    ∃ y : Fin n → ℤ, x - y ∈ L ∧ (∀ j : Fin n, j.val < s → y j = x j) ∧
      ∀ j : Fin n, s ≤ j.val → 0 ≤ y j ∧ y j < T j j := by
  suffices ∀ b : ℕ, b ≤ n → ∃ y : Fin n → ℤ, x - y ∈ L ∧
      (∀ j : Fin n, j.val < s → y j = x j) ∧
      ∀ j : Fin n, s ≤ j.val → j.val < b → 0 ≤ y j ∧ y j < T j j by
    obtain ⟨y, h, e, r⟩ := this n le_rfl
    exact ⟨y, h, e, fun j hj => r j hj j.isLt⟩
  intro b
  induction b with
  | zero => exact fun _ => ⟨x, by simp, fun _ _ => rfl, fun _ _ hj => by omega⟩
  | succ b ih =>
    intro hb
    obtain ⟨y, hy, he, hr⟩ := ih (by omega)
    by_cases h : s ≤ b
    · let i : Fin n := ⟨b, hb⟩
      let z := y - (y i / T i i) • T i
      have ez (j : Fin n) (hj : j.val < b) : z j = y j := by
        simp [z, hl i j hj]
      refine ⟨z, ?_, fun j hj => (ez j (by omega)).trans (he j hj), ?_⟩
      · unfold z
        rw [sub_sub_eq_add_sub, add_sub_right_comm]
        exact L.add_mem hy (L.smul_mem _ (ht i))
      intro j hj hj'
      by_cases hjb : j.val < b
      · rw [ez j hjb]
        exact hr j hj hjb
      have ji : j = i := Fin.ext (by change j.val = b; omega)
      subst j
      have e : z i = y i % T i i := by
        simp only [z, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
        rw [mul_comm]
        exact sub_eq_of_eq_add (Int.emod_add_mul_ediv _ _).symm
      rw [e]
      exact ⟨Int.emod_nonneg _ (hp i).ne', Int.emod_lt_of_pos _ (hp i)⟩
    exact ⟨y, hy, he, fun j hj hj' => by omega⟩

theorem normal (X : Matrix (Fin k) (Fin n) ℤ) (Y : Matrix (Fin n) (Fin k) ℤ)
    (d : ℤ) (hd : d ≠ 0) (hy : Y * X = d • (1 : Sq n)) :
    ∃ H : Sq n, Good H ∧ (∃ U : Matrix (Fin k) (Fin n) ℤ, X = U * H) ∧
      ∃ V : Matrix (Fin n) (Fin k) ℤ, H = V * X := by
  let L := rows X
  have piv (i : Fin n) : ∃ t : Fin n → ℤ, t ∈ L ∧ (∀ j, j < i → t j = 0) ∧
      0 < t i ∧ ∀ x ∈ L, (∀ j, j < i → x j = 0) → 0 < x i → t i ≤ x i := by
    let P := fun a : ℤ => 0 < a ∧ ∃ x ∈ L, (∀ j, j < i → x j = 0) ∧ x i = a
    have ex : ∃ a, P a := by
      have h : (d • (1 : Sq n)) i ∈ L := by
        rw [← hy]
        exact ⟨Y i, rfl⟩
      refine ⟨d * d, mul_self_pos.mpr hd, _, L.smul_mem d h, ?_, ?_⟩
      · intro j hj
        simp only [Pi.smul_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, if_neg hj.ne', mul_zero]
      · simp only [Pi.smul_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, if_true, mul_one]
    obtain ⟨a, ⟨ha, x, hx, hz, he⟩, hmin⟩ :=
      Int.exists_least_of_bdd (P := P) ⟨0, fun _ h => h.1.le⟩ ex
    subst a
    exact ⟨x, hx, hz, ha, fun y h₁ h₂ h₃ => hmin _ ⟨h₃, y, h₁, h₂, rfl⟩⟩
  choose t ht hl hp hm using piv
  let T : Sq n := Matrix.of t
  choose f hf he hr using fun i : Fin n => reduce L T ht hl hp (t i) (i.val + 1)
  let H : Sq n := Matrix.of f
  have diagH (i : Fin n) : H i i = T i i := he i i (by omega)
  have good : Good H :=
    ⟨fun i j h => (he i j (by omega)).trans (hl i j h),
     fun i => by rw [diagH]; exact hp i,
     fun i j h => by rw [diagH]; exact hr i j h⟩
  have memH (i : Fin n) : H i ∈ L := by
    change f i ∈ L
    simpa using L.sub_mem (ht i) (hf i)
  refine ⟨H, good, factor ?_, factor memH⟩
  intro i
  obtain ⟨y, hy, _, ry⟩ := reduce (rows H) H (own H) good.low good.pos (X i) 0
  have hL : X i - y ∈ L := by
    obtain ⟨V, hV⟩ := factor memH
    obtain ⟨v, hv⟩ := hy
    refine ⟨v ᵥ* V, ?_⟩
    change v ᵥ* H = _ at hv
    rw [hV, ← vecMul_vecMul] at hv
    exact hv
  have yl : y ∈ L := by simpa using L.sub_mem (own X i) hL
  have yz : y = 0 := by
    funext j
    induction j using (wellFounded_lt (α := Fin n)).induction with
    | h j ih =>
      obtain ⟨a, b⟩ := ry j (Nat.zero_le _)
      rw [diagH] at b
      exact le_antisymm (le_of_not_gt fun h => b.not_ge (hm j y yl ih h)) a
  simpa [yz] using hy

theorem pivot {H : Sq n} (h : Good H) (U : Sq n) (i j : Fin n)
    (hz : ∀ l, l < j → U i l = 0) : (U * H) i j = U i j * H j j := by
  rw [mul_apply, sum_eq_single j]
  · intro l _ hl
    rcases lt_or_gt_of_ne hl with hlt | hgt
    · rw [hz l hlt, zero_mul]
    rw [h.low l j hgt, mul_zero]
  · simp

theorem rigid {H K U : Sq n} (h : Good H) (k : Good K) (u : U.det = 1)
    (e : U * H = K) : U = 1 := by
  have low (i j : Fin n) (hj : j < i) : U i j = 0 := by
    induction j using (wellFounded_lt (α := Fin n)).induction with
    | h j ih =>
      have a := pivot h U i j (fun l hl => ih l hl (hl.trans hj))
      rw [e, k.low i j hj] at a
      exact (mul_eq_zero.mp a.symm).resolve_right (h.pos j).ne'
  have dd (i : Fin n) : U i i = 1 := by
    have a := pivot h U i i (low i)
    rw [e] at a
    have p := k.pos i
    rw [a, mul_pos_iff_of_pos_right (h.pos i)] at p
    apply Int.eq_one_of_dvd_one p.le
    rw [← u, det_of_isUpperTriangular (show U.IsUpperTriangular from fun i j => low i j)]
    exact dvd_prod_of_mem _ (mem_univ i)
  apply sub_eq_zero.mp
  ext i j
  induction j using (wellFounded_lt (α := Fin n)).induction with
  | h j ih =>
    rcases lt_trichotomy i j with hij | hij | hij
    · have a := pivot h (U - 1) i j ih
      rw [Matrix.sub_mul, e, Matrix.one_mul, Matrix.sub_apply] at a
      obtain ⟨hl, hr⟩ := h.red i j hij
      obtain ⟨kl, kr⟩ := k.red i j hij
      have b := pivot h U j j (low j)
      rw [e, dd, one_mul] at b
      rw [b] at kr
      change (U - 1) i j = 0
      have p := h.pos j
      rcases lt_trichotomy ((U - 1) i j) 0 with lt | eq | gt
      · have := mul_le_mul_of_nonneg_right (show (U - 1) i j ≤ -1 by omega) p.le
        rw [neg_one_mul] at this
        omega
      · exact eq
      · have := mul_le_mul_of_nonneg_right (show 1 ≤ (U - 1) i j by omega) p.le
        rw [one_mul] at this
        omega
    · subst j
      simp [dd]
    · simp [low i j hij, hij.ne']

abbrev Diags (n g : ℕ) := {d : Fin n → Fin (g + 1) // (∏ i, (d i).val) = g}
abbrev Code (n g : ℕ) := Σ d : Diags n g, (j : Fin n) → Fin j.val → Fin (d.val j).val

variable {g : ℕ}

theorem size (n g : ℕ) : Fintype.card (Code n g) = sublatticeCount n g := by
  unfold Code sublatticeCount
  rw [Fintype.card_sigma, sum_subtype (F := inferInstanceAs (Fintype (Diags n g))) _ (p := fun d : Fin n → Fin (g+1) =>
    (∏ i, (d i).val) = g) (by simp)]
  simp [Fintype.card_pi]

def mat (c : Code n g) : Sq n := Matrix.of fun i j =>
  if h : i < j then ((c.2 j ⟨i.val, h⟩).val : ℤ)
  else if i = j then ((c.1.val i).val : ℤ) else 0

theorem diagM (c : Code n g) (i : Fin n) : mat c i i = ((c.1.val i).val : ℤ) := by
  simp [mat]

theorem goodM (hg : 0 < g) (c : Code n g) : Good (mat c) := by
  constructor
  · intro i j h
    simp [mat, h.not_gt, h.ne']
  · intro i
    rw [diagM]
    have hd := dvd_prod_of_mem (fun j => (c.1.val j).val) (mem_univ i)
    rw [c.1.property] at hd
    exact_mod_cast Nat.pos_of_dvd_of_pos hd hg
  · intro i j h
    rw [diagM]
    simp only [mat, of_apply, dif_pos h]
    exact ⟨by omega, by exact_mod_cast (c.2 j ⟨i.val, h⟩).isLt⟩

theorem detM (hg : 0 < g) (c : Code n g) : (mat c).det = (g : ℤ) := by
  rw [(goodM hg c).detEq]
  simp_rw [diagM]
  exact_mod_cast c.1.property

theorem inj : Function.Injective (mat (n := n) (g := g)) := by
  rintro ⟨d, a⟩ ⟨e, b⟩ h
  have hd : d = e := by
    apply Subtype.ext
    funext i
    apply Fin.ext
    have hh := congrArg (fun M : Sq n => M i i) h
    simp only [diagM] at hh
    exact_mod_cast hh
  subst e
  have hab : a = b := by
    funext j l
    apply Fin.ext
    let i : Fin n := ⟨l.val, l.isLt.trans j.isLt⟩
    have hh := congrArg (fun M : Sq n => M i j) h
    simp only [mat, of_apply, dif_pos (show i < j from l.isLt)] at hh
    exact_mod_cast hh
  rw [hab]

theorem encode {H : Sq n} (h : Good H) (e : H.det = (g : ℤ)) :
    ∃ c : Code n g, mat c = H := by
  have bound (i : Fin n) : H i i ≤ (g : ℤ) := by
    rw [← e]
    apply Int.le_of_dvd h.detPos
    rw [h.detEq]
    exact dvd_prod_of_mem _ (mem_univ i)
  let d : Fin n → Fin (g+1) := fun i => ⟨(H i i).toNat, by have := bound i; omega⟩
  have de (i : Fin n) : ((d i).val : ℤ) = H i i := Int.toNat_of_nonneg (h.pos i).le
  have dp : (∏ i, (d i).val) = g := by
    apply Nat.cast_injective (R := ℤ)
    rw [Nat.cast_prod, ← e, h.detEq]
    exact prod_congr rfl fun i _ => de i
  let a : (j : Fin n) → Fin j.val → Fin (d j).val := fun j l =>
    let i : Fin n := ⟨l.val, l.isLt.trans j.isLt⟩
    ⟨(H i j).toNat, by
      have := h.red i j l.isLt
      have := de j
      omega⟩
  refine ⟨⟨⟨d, dp⟩, a⟩, ?_⟩
  ext i j
  rcases lt_trichotomy i j with hij | hij | hij
  · simp only [mat, of_apply, dif_pos hij]
    exact Int.toNat_of_nonneg (h.red i j hij).1
  · subst j
    rw [diagM]
    exact de i
  · simp [mat, hij.not_gt, hij.ne', h.low i j hij]

abbrev Special (n : ℕ) := {U : Sq n // U.det = 1}

theorem square {M : Sq n} (hg : 0 < g) (hm : M.det = (g : ℤ)) :
    ∃ c : Code n g, ∃ U : Special n, M = U.val * mat c := by
  have hp : 0 < M.det := hm.symm ▸ (show (0 : ℤ) < g by omega)
  obtain ⟨H, h, ⟨U, hu⟩, V, hv⟩ := normal M M.adjugate _ hp.ne' (adjugate_mul M)
  have he := congrArg Matrix.det hu
  rw [det_mul] at he
  have hd : U.det = 1 := by
    have pos := hp
    rw [he, mul_pos_iff_of_pos_right h.detPos] at pos
    apply Int.eq_one_of_dvd_one pos.le
    refine ⟨V.det, mul_right_cancel₀ hp.ne' ?_⟩
    rw [one_mul, mul_assoc, ← det_mul, ← hv]
    exact he
  rw [hd, one_mul] at he
  obtain ⟨c, rfl⟩ := encode h (he.symm.trans hm)
  exact ⟨c, ⟨U, hd⟩, hu⟩

theorem unique (hg : 0 < g) {c b : Code n g} {U V : Special n}
    (e : U.val * mat c = V.val * mat b) : c = b ∧ U = V := by
  have left : V.val.adjugate * V.val = 1 := by rw [adjugate_mul, V.property, one_smul]
  have right : V.val * V.val.adjugate = 1 := by rw [mul_adjugate, V.property, one_smul]
  have d := congrArg Matrix.det left
  rw [det_mul, V.property, mul_one, det_one] at d
  have a : V.val.adjugate * U.val * mat c = mat b := by
    rw [Matrix.mul_assoc, e, ← Matrix.mul_assoc, left, Matrix.one_mul]
  have t := rigid (goodM hg c) (goodM hg b)
    (show (V.val.adjugate * U.val).det = 1 by rw [det_mul, d, U.property, one_mul]) a
  rw [t, Matrix.one_mul] at a
  refine ⟨inj a, Subtype.ext ?_⟩
  have r := congrArg (fun Z => V.val * Z) t
  rwa [← Matrix.mul_assoc, right, Matrix.one_mul, Matrix.mul_one] at r

variable {p : MinorIndex n m → ℤ}

theorem split {A : IntMatrix n m} (ha : HasMinors p A)
    (i : MinorIndex n m) (hi : p i ≠ 0) :
    ∃ (M : Sq n) (E : IntMatrix n m) (R : Matrix (Fin (n+m)) (Fin n) ℤ),
      0 < M.det ∧ A = M * E ∧ M = A * R ∧ E * R = 1 := by
  let J := (1 : Sq (n+m)).submatrix i id
  let D := Aᵀ.submatrix i id
  have dj : J * Aᵀ = D := by
    unfold J D
    simpa using (submatrix_mul (1 : Sq (n+m)) Aᵀ i id id Function.bijective_id).symm
  have dp : D.det = p i := by
    unfold D
    rw [← transpose_submatrix, det_transpose, ha i]
  obtain ⟨H, h, ⟨U, hu⟩, V, hv⟩ :=
    normal Aᵀ (D.adjugate * J) (p i) hi (by rw [Matrix.mul_assoc, dj, adjugate_mul, dp])
  have a : A = Hᵀ * Uᵀ := by rw [← transpose_mul, ← hu, transpose_transpose]
  have b : Hᵀ = A * Vᵀ := by rw [hv, transpose_mul, transpose_transpose]
  have hp : 0 < Hᵀ.det := by rw [det_transpose]; exact h.detPos
  refine ⟨Hᵀ, Uᵀ, Vᵀ, hp, a, b, ?_⟩
  have r : Hᵀ * (Uᵀ * Vᵀ) = Hᵀ := by rw [← Matrix.mul_assoc, ← a, ← b]
  apply smul_right_injective (Sq n) hp.ne'
  have t := congrArg (fun Z => Hᵀ.adjugate * Z) r
  change Hᵀ.adjugate * (Hᵀ * (Uᵀ * Vᵀ)) = Hᵀ.adjugate * Hᵀ at t
  rwa [← Matrix.mul_assoc, adjugate_mul, Matrix.smul_mul, Matrix.one_mul] at t

theorem minorsMul (M : Sq n) (E : IntMatrix n m) (i : MinorIndex n m) :
    ((M * E).submatrix id i).det = M.det * (E.submatrix id i).det := by
  rw [submatrix_mul _ _ _ _ _ Function.bijective_id, det_mul]
  rfl

theorem content {A : IntMatrix n m} (ha : HasMinors p A)
    {M : Sq n} {E : IntMatrix n m} {R : Matrix (Fin (n+m)) (Fin n) ℤ}
    (a : A = M * E) (b : M = A * R) :
    ((minorIndices n m).gcd fun i => (p i).natAbs : ℕ) = M.det.natAbs := by
  apply Nat.dvd_antisymm
  · rw [← Int.natCast_dvd, b, detProduct]
    refine Finset.dvd_sum fun i hi => ?_
    rw [ha i]
    exact dvd_mul_of_dvd_left (Int.natCast_dvd.mpr (Finset.gcd_dvd (f := fun j => (p j).natAbs) hi)) _
  · apply Finset.dvd_gcd
    intro i _
    rw [← ha i, a, minorsMul, Int.natAbs_dvd_natAbs]
    exact dvd_mul_right _ _

theorem recover {A B : IntMatrix n m} (ha : HasMinors p A) (hb : HasMinors p B)
    {M : Sq n} {E : IntMatrix n m} {R : Matrix (Fin (n+m)) (Fin n) ℤ}
    (hp : 0 < M.det) (a : A = M * E) (b : M = A * R) :
    (B * R).det = M.det ∧ B = B * R * E := by
  have hd (T : Matrix (Fin (n+m)) (Fin n) ℤ) : (B * T).det = (A * T).det := by
    rw [detProduct, detProduct]
    exact sum_congr rfl fun i _ => by rw [ha i, hb i]
  have e : (B * R).det = M.det := (hd R).trans (congrArg Matrix.det b.symm)
  refine ⟨e, ext_iff_mulVec.mpr fun v => ?_⟩
  have h : (B * R).cramer (B *ᵥ v) = M.det • E *ᵥ v := by
    calc
      _ = (A * R).cramer (A *ᵥ v) := by
        funext i
        rw [cramer_apply, cramer_apply, ← mul_updateCol, ← mul_updateCol, hd]
      _ = _ := by
        rw [← b, a, cramer_eq_adjugate_mulVec, ← mulVec_mulVec, mulVec_mulVec,
          adjugate_mul, smul_mulVec, one_mulVec]
  apply smul_right_injective _ hp.ne'
  have r := mulVec_cramer (B * R) (B *ᵥ v)
  rw [h, e, mulVec_smul, mulVec_mulVec] at r
  exact r.symm

end RowForms

open RowForms

theorem OMA.solution : OMA.R_mo_116563_R2.H1 := by
  intro n m _ _ p hne hex g I
  obtain ⟨i, hi⟩ := hne
  obtain ⟨A, ha⟩ := hex
  obtain ⟨M, E, R, hp, a, b, er⟩ := RowForms.split ha i hi
  have gd : (g : ℤ) = M.det := by
    have h : g = M.det.natAbs := content ha a b
    rw [h, Int.natAbs_of_nonneg hp.le]
  have hg : 0 < g := by omega
  let f : I ≃ Code n g := (Fintype.equivFinOfCardEq (size n g)).symm
  refine ⟨fun j => mat (f j) * E, ?_, ?_⟩
  · intro j l
    rw [minorsMul, detM hg, gd, ← ha l, a, minorsMul]
  intro B hb
  obtain ⟨d, r⟩ := recover ha hb hp a b
  obtain ⟨c, U, hu⟩ := square hg (d.trans gd.symm)
  refine ⟨(f.symm c, U), ?_, ?_⟩
  · change B = U.val * (mat (f (f.symm c)) * E)
    rw [f.apply_symm_apply, ← Matrix.mul_assoc, ← hu]
    exact r
  rintro ⟨j, V⟩ hv
  change B = V.val * (mat (f j) * E) at hv
  have eq : V.val * mat (f j) = U.val * mat c := by
    rw [← hu, hv, Matrix.mul_assoc, Matrix.mul_assoc, er, Matrix.mul_one]
  obtain ⟨h, u⟩ := RowForms.unique hg eq
  exact Prod.ext (f.eq_symm_apply.mpr h) u
