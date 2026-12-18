import OMAReductions.R_opg_linear_size_circuits_for_stable_0_1_2_sorting_R2
-- Step opg-linear-size-circuits-for-stable-0-1-2-sorting.R2.H1
-- Credit: @granaria

namespace OMA.Thermometer

open OMA.S_opg_linear_size_circuits_for_stable_0_1_2_sorting
open OMA.R_opg_linear_size_circuits_for_stable_0_1_2_sorting_R2

abbrev Input (n : ℕ) := {x : List (Fin 3) // x.length = n}
abbrev Bit (n : ℕ) := Input n → Bool
abbrev Gates := List (Op × ℕ × ℕ)

variable {n : ℕ} {G H : Gates} {a b : Bit n}

def vals (G : Gates) (x : Input n) := G.foldl step (enc x.val)

lemma size_vals (G : Gates) (x : Input n) :
    (vals G x).length = 2 * n + G.length := by
  obtain ⟨v, e, h⟩ := foldl_step_len G (enc x.val)
  rw [vals, e, List.length_append, h, enc_length, x.property]

-- A wire has a fixed index, independent of the particular input.
def Has (G : Gates) (a : Bit n) : Prop :=
  ∃ i : ℕ, ∀ x : Input n, (vals G x)[i]? = some (a x)

def Ready (G : Gates) (l : List (Bit n)) : Prop := ∀ a ∈ l, Has G a

lemma Has.lift (ha : Has G a) (e : G <+: H) : Has H a := by
  obtain ⟨i, hi⟩ := ha
  obtain ⟨t, rfl⟩ := e
  refine ⟨i, fun x => ?_⟩
  obtain ⟨v, hv, _⟩ := foldl_step_len t (vals G x)
  have lt : i < (vals G x).length := by
    by_contra! h
    have := hi x
    rw [List.getElem?_eq_none_iff.mpr h] at this
    contradiction
  rw [vals, List.foldl_append]
  change (t.foldl step (vals G x))[i]? = _
  rw [hv, List.getElem?_append_left lt, hi]

lemma Ready.lift {l : List (Bit n)} (h : Ready G l) (e : G <+: H) :
    Ready H l := fun u hu => (h u hu).lift e

lemma emit (G : Gates) (g : Op × ℕ × ℕ) (u : Bit n)
    (h : ∀ x : Input n, step (vals G x) g = vals G x ++ [u x]) :
    ∃ H : Gates, G <+: H ∧ H.length = G.length + 1 ∧ Has H u := by
  refine ⟨G ++ [g], ⟨_, rfl⟩, by simp, 2 * n + G.length, fun x => ?_⟩
  rw [vals, List.foldl_append, List.foldl_cons, List.foldl_nil]
  change (step (vals G x) g)[_]? = _
  rw [h, ← size_vals G x, List.getElem?_concat_length]

lemma zeroWire (G : Gates) :
    ∃ H : Gates, G <+: H ∧ H.length = G.length + 1 ∧
      Has H (fun _ : Input n => false) := by
  apply emit G (.and, 2 * n + G.length, 0)
  intro x
  have e : (vals G x)[2 * n + G.length]? = none :=
    List.getElem?_eq_none_iff.mpr (by rw [size_vals])
  simp [step, List.getD_eq_getElem?_getD, e]

lemma gate (op : Op) (ha : Has G a) (hb : Has G b) :
    ∃ H : Gates, G <+: H ∧ H.length = G.length + 1 ∧
      Has H (fun x => match op with
        | .and => a x && b x
        | .or => a x || b x
        | .not => !(a x)) := by
  obtain ⟨i, hi⟩ := ha
  obtain ⟨j, hj⟩ := hb
  apply emit G (op, i, j)
  intro x
  cases op <;> simp only [step, List.getD_eq_getElem?_getD, hi, hj, Option.getD_some]

lemma half (ha : Has G a) (hb : Has G b) :
    ∃ H : Gates, G <+: H ∧ H.length = G.length + 4 ∧
      ∃ s c : Bit n, Has H s ∧ Has H c ∧
        ∀ x, (s x).toNat + 2 * (c x).toNat = (a x).toNat + (b x).toNat := by
  obtain ⟨P, e, le, hc⟩ := gate .and ha hb
  obtain ⟨Q, f, lf, ho⟩ := gate .or (ha.lift e) (hb.lift e)
  obtain ⟨R, g, lg, hn⟩ := gate .not (hc.lift f) (hc.lift f)
  obtain ⟨S, h, lh, hs⟩ := gate .and (ho.lift g) hn
  refine ⟨S, e.trans (f.trans (g.trans h)), by omega, _, _, hs,
    hc.lift (f.trans (g.trans h)), fun x => ?_⟩
  change ((a x || b x) && !(a x && b x)).toNat + 2 * (a x && b x).toNat = _
  cases a x <;> cases b x <;> rfl

lemma full {d : Bit n} (ha : Has G a) (hb : Has G b) (hd : Has G d) :
    ∃ H : Gates, G <+: H ∧ H.length = G.length + 9 ∧
      ∃ s c : Bit n, Has H s ∧ Has H c ∧
        ∀ x, (s x).toNat + 2 * (c x).toNat =
          (a x).toNat + (b x).toNat + (d x).toNat := by
  obtain ⟨P, e, le, u, v, hu, hv, ev⟩ := half ha hb
  obtain ⟨Q, f, lf, s, w, hs, hw, ew⟩ := half hu (hd.lift e)
  obtain ⟨R, g, lg, hc⟩ := gate .or (hv.lift f) hw
  refine ⟨R, e.trans (f.trans g), by omega, s, _, hs.lift g, hc, fun x => ?_⟩
  have h₁ := ev x
  have h₂ := ew x
  change (s x).toNat + 2 * (v x || w x).toNat = _
  have bound (z : Bool) : z.toNat ≤ 1 := by cases z <;> decide
  have := bound (a x)
  have hb' := bound (b x)
  have hd' := bound (d x)
  cases hv' : v x <;> cases hw' : w x <;>
    simp [hv', hw'] at h₁ h₂ ⊢ <;> omega

-- Little-endian binary words, with the final carry kept as a new digit.
def value : List (Bit n) → Input n → ℕ
  | [], _ => 0
  | u :: us, x => (u x).toNat + 2 * value us x

lemma ripple (l r : List (Bit n)) (d : Bit n) (eq : l.length = r.length)
    (hl : Ready G l) (hr : Ready G r) (hd : Has G d) :
    ∃ H : Gates, G <+: H ∧ H.length = G.length + 9 * l.length ∧
      ∃ t : List (Bit n), Ready H t ∧ t.length = l.length + 1 ∧
        ∀ x, value t x = value l x + value r x + (d x).toNat := by
  induction l generalizing G r d with
  | nil =>
    have : r = [] := List.length_eq_zero_iff.mp eq.symm
    subst r
    exact ⟨G, by simp, by simp, [d], by simpa [Ready] using hd, rfl, by simp [value]⟩
  | cons u us ih =>
    cases r with
    | nil => simp at eq
    | cons v vs =>
      simp only [List.length_cons, Nat.succ.injEq] at eq
      simp only [Ready, List.forall_mem_cons] at hl hr
      obtain ⟨P, e, le, s, c, hs, hc, hsc⟩ := full hl.1 hr.1 hd
      obtain ⟨Q, f, lf, t, ht, lt, et⟩ :=
        ih vs c eq (Ready.lift hl.2 e) (Ready.lift hr.2 e) hc
      refine ⟨Q, e.trans f, by rw [List.length_cons]; omega, s :: t,
        ?_, by simp [lt], fun x => ?_⟩
      · rw [Ready, List.forall_mem_cons]
        exact ⟨hs.lift f, ht⟩
      · rw [value, value, value, et]
        have := hsc x
        omega

def weight (l : List (Bit n)) (x : Input n) : ℕ :=
  (l.map (fun u => (u x).toNat)).sum

-- The extra term on the left pays for the ripple adder at the next level.
lemma tree (k : ℕ) (l : List (Bit n)) (hl : Ready G l)
    (hz : Has G (fun _ : Input n => false)) (len : l.length ≤ 2 ^ k) :
    ∃ H : Gates, G <+: H ∧ H.length + 9 * (k + 2) ≤ G.length + 18 * 2 ^ k ∧
      ∃ t : List (Bit n), Ready H t ∧ t.length = k + 1 ∧
        ∀ x, value t x = weight l x := by
  induction k generalizing G l with
  | zero =>
    cases l with
    | nil =>
      exact ⟨G, by simp, by simp, [fun _ => false], by simpa [Ready] using hz,
        rfl, by simp [value, weight]⟩
    | cons u us =>
      simp at len
      subst us
      exact ⟨G, by simp, by simp, [u], hl, rfl, by simp [value, weight]⟩
  | succ k ih =>
    rw [pow_succ] at len ⊢
    have split := List.take_append_drop (2 ^ k) l
    have both : Ready G (l.take (2 ^ k) ++ l.drop (2 ^ k)) := by rw [split]; exact hl
    rw [Ready, List.forall_mem_append] at both
    obtain ⟨P, e, le, a, ha, la, ea⟩ :=
      ih (l.take (2 ^ k)) both.1 hz (by simp)
    obtain ⟨Q, f, lf, b, hb, lb, eb⟩ :=
      ih (l.drop (2 ^ k)) (Ready.lift both.2 e) (hz.lift e)
        (by rw [List.length_drop]; omega)
    obtain ⟨R, g, lg, t, ht, lt, et⟩ :=
      ripple a b _ (la.trans lb.symm) (ha.lift f) hb (hz.lift (e.trans f))
    refine ⟨R, e.trans (f.trans g), by omega, t, ht, by omega, fun x => ?_⟩
    rw [et, ea, eb]
    simp [weight]

lemma value_lt (l : List (Bit n)) (x : Input n) : value l x < 2 ^ l.length := by
  induction l with
  | nil => simp [value]
  | cons u us ih =>
    rw [value, List.length_cons, pow_succ]
    cases u x <;> simp <;> omega

lemma value_high (l : List (Bit n)) (u : Bit n) (x : Input n) :
    value (l ++ [u]) x = value l x + 2 ^ l.length * (u x).toNat := by
  induction l with
  | nil => simp [value]
  | cons v vs ih =>
    rw [List.cons_append, value, ih, value, List.length_cons, pow_succ]
    ring

-- Collect any family of outputs that each need one more gate.
lemma layer (m : ℕ) (u : ℕ → Bit n)
    (build : ∀ i < m, ∀ P : Gates, G <+: P →
      ∃ Q : Gates, P <+: Q ∧ Q.length = P.length + 1 ∧ Has Q (u i)) :
    ∃ H : Gates, G <+: H ∧ H.length = G.length + m ∧ ∀ i < m, Has H (u i) := by
  induction m with
  | zero => exact ⟨G, by simp, rfl, by simp⟩
  | succ m ih =>
    obtain ⟨P, e, le, hp⟩ := ih (fun i hi => build i (by omega))
    obtain ⟨Q, f, lf, hq⟩ := build m (by omega) P e
    refine ⟨Q, e.trans f, by omega, fun i hi => ?_⟩
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl | lt
    · exact hq
    · exact (hp i lt).lift f

-- Fuse decoding and cumulative OR. For a new high digit b of weight M,
-- the low half of the threshold table uses OR with b, the high half AND.
def thresh (l : List (Bit n)) (i : ℕ) : Bit n := fun x => decide (i < value l x)

lemma decode (l : List (Bit n)) (hl : Ready G l)
    (hz : Has G (fun _ : Input n => false)) :
    ∃ H : Gates, G <+: H ∧ H.length ≤ G.length + 2 * 2 ^ l.length ∧
      ∀ i < 2 ^ l.length, Has H (thresh l i) := by
  induction l using List.reverseRecOn with
  | nil =>
    refine ⟨G, by simp, by simp, fun i _ => ?_⟩
    rw [show thresh ([] : List (Bit n)) i = (fun _ => false) by
      funext x; simp [thresh, value]]
    exact hz
  | append_singleton l u ih =>
    rw [Ready, List.forall_mem_append] at hl
    have hu : Has G u := hl.2 u (by simp)
    obtain ⟨P, e, le, hp⟩ := ih hl.1
    have len : 2 ^ (l ++ [u]).length = 2 ^ l.length * 2 := by simp [pow_succ]
    suffices build : ∀ i < 2 ^ (l ++ [u]).length, ∀ Q : Gates, P <+: Q →
        ∃ R : Gates, Q <+: R ∧ R.length = Q.length + 1 ∧ Has R (thresh (l ++ [u]) i) by
      obtain ⟨R, f, lf, hr⟩ := layer _ _ build
      exact ⟨R, e.trans f, by omega, hr⟩
    intro i hi Q f
    have hb := hu.lift (e.trans f)
    by_cases h : i < 2 ^ l.length
    · have eq : thresh (l ++ [u]) i = fun x => u x || thresh l i x := by
        funext x
        rw [thresh, value_high]
        cases u x <;> simp [thresh]
        omega
      rw [eq]
      exact gate .or hb ((hp i h).lift f)
    · have eq : thresh (l ++ [u]) i = fun x => u x && thresh l (i - 2 ^ l.length) x := by
        funext x
        have := value_lt l x
        rw [thresh, value_high]
        cases u x <;> simp [thresh] <;> omega
      rw [eq]
      exact gate .and hb ((hp _ (by omega : i - 2 ^ l.length < 2 ^ l.length)).lift f)

-- Read just the first bit of each encoded symbol.
def flags (n : ℕ) : List (Bit n) :=
  (List.range n).map (fun i x => (enc x.val).getD (2 * i) false)

lemma input_ready (n : ℕ) : Ready [] (flags n) := by
  rw [Ready, flags, List.forall_mem_map]
  intro i hi
  have lt := List.mem_range.mp hi
  refine ⟨2 * i, fun x => ?_⟩
  have h : 2 * i < (enc x.val).length := by rw [enc_length, x.property]; omega
  simp [vals, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]

lemma count_flags (x : List (Fin 3)) :
    ((List.range x.length).map (fun i => ((enc x).getD (2 * i) false).toNat)).sum =
      x.countP (fun a => decide (a = 2)) := by
  induction x with
  | nil => rfl
  | cons a xs ih =>
    rw [List.length_cons, List.range_succ_eq_map, List.map_cons, List.sum_cons,
      List.map_map, List.countP_cons]
    have e : enc (a :: xs) = decide (a = 2) :: decide (a = 1) :: enc xs := rfl
    simp only [Function.comp_def, e, Nat.mul_succ, List.getD_cons_succ, Nat.mul_zero]
    rw [ih]
    by_cases h : a = 2 <;> simp [h, Nat.add_comm]

lemma weight_flags (x : Input n) :
    weight (flags n) x = x.val.countP (fun a => decide (a = 2)) := by
  simpa only [weight, flags, List.map_map, Function.comp_def, x.property] using
    count_flags x.val

lemma count_split (x : List (Fin 3)) :
    x.countP (fun a => decide (a ≠ 2)) + x.countP (fun a => decide (a = 2)) =
      x.length := by
  induction x with
  | nil => rfl
  | cons a xs ih =>
    simp only [List.countP_cons, List.length_cons, decide_eq_true_eq]
    split <;> (try split) <;> omega

lemma unary (a b : ℕ) :
    (List.range (a + b)).reverse.map (fun i => decide (i < b)) =
      List.replicate a false ++ List.replicate b true := by
  induction a with
  | zero =>
    simp only [zero_add, List.replicate_zero, List.nil_append]
    have h := List.map_eq_replicate_iff.mpr
      (show ∀ i ∈ (List.range b).reverse, decide (i < b) = true by simp)
    simpa using h
  | succ a ih =>
    rw [Nat.succ_add, List.range_succ, List.reverse_append, List.map_append, ih,
      List.replicate_succ]
    simp

lemma outputs (l : List (Bit n)) (hl : Ready G l) :
    ∃ o : List ℕ, ∀ x : Input n, (Circuit.mk G o).eval (enc x.val) =
      l.map (fun u => u x) := by
  induction l with
  | nil => exact ⟨[], fun _ => rfl⟩
  | cons u us ih =>
    rw [Ready, List.forall_mem_cons] at hl
    obtain ⟨i, hi⟩ := hl.1
    obtain ⟨o, ho⟩ := ih hl.2
    refine ⟨i :: o, fun x => ?_⟩
    change (vals G x).getD i false :: (Circuit.mk G o).eval (enc x.val) =
      u x :: us.map (fun v => v x)
    rw [ho, List.getD_eq_getElem?_getD, hi]
    rfl

lemma height (n : ℕ) : ∃ k : ℕ, n ≤ 2 ^ k ∧ 2 ^ k ≤ 2 * n + 1 := by
  have ex : ∃ k : ℕ, n ≤ 2 ^ k := ⟨n, Nat.lt_two_pow_self.le⟩
  refine ⟨Nat.find ex, Nat.find_spec ex, ?_⟩
  cases h : Nat.find ex with
  | zero => simp
  | succ k =>
    have := Nat.find_min ex (show k < Nat.find ex by omega)
    rw [pow_succ]
    omega

end OMA.Thermometer

open OMA.Thermometer in
theorem OMA.solution : OMA.R_opg_linear_size_circuits_for_stable_0_1_2_sorting_R2.H1 := by
  refine ⟨44, fun n => ?_⟩
  obtain ⟨k, lower, upper⟩ := height n
  obtain ⟨G, _, lg, hz⟩ := zeroWire (n := n) []
  have ready := (input_ready n).lift (show [] <+: G by simp)
  obtain ⟨P, e, lp, t, ht, lt, et⟩ :=
    tree k (flags n) ready hz (by simpa [flags] using lower)
  obtain ⟨Q, _, lq, hq⟩ := decode t ht (hz.lift e)
  rw [lt, pow_succ] at lq hq
  have hout : Ready Q ((List.range n).reverse.map (thresh t)) := by
    rw [Ready, List.forall_mem_map]
    intro i hi
    simp only [List.mem_reverse, List.mem_range] at hi
    exact hq i (by omega)
  obtain ⟨o, ho⟩ := outputs _ hout
  refine ⟨⟨Q, o⟩, ?_, fun x hx => ?_⟩
  · change Q.length ≤ _
    simp only [List.length_nil] at lg
    omega
  · rw [ho ⟨x, hx⟩, List.map_map]
    simp only [Function.comp_def, thresh, et, weight_flags]
    have hn := (count_split x).trans hx
    rw [← hn]
    exact unary _ _
