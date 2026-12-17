import OMAReductions.R_ComplexityTheory_P_eq_BPP_R5_H2_R1_H2_R1
import Mathlib

/-! Masked majority by a stack machine. -/
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/ComplexityTheory.P_eq_BPP.R5.H1.lean (via LTS Wiki)
-- Credit to the R5.H1 contributors for subroutine embedding and tm2_ampLoop.
-- Credit: @granaria

namespace MaskVote
open Turing Computability StateTransition ComplexityTheory BitstringEncoding


abbrev W := List Bool
abbrev Test := W × W → Bool
abbrev Code (R : Test) := TM2ComputableInPolyTime bitEncode bitEncode R

inductive Slot where
  | I | Y | S | Z | K | T | H | D
  deriving DecidableEq
open Slot Sum
instance : Fintype Slot := ⟨{I,Y,S,Z,K,T,H,D}, by intro i; cases i <;> decide⟩
abbrev G (M : FinTM2) := Sum.elim (fun _ : Slot => Bool) M.Γ
abbrev L (M : FinTM2) := Fin 14 ⊕ M.Λ
abbrev Q (M : FinTM2) := Option Bool × M.σ
abbrev Cmd (M : FinTM2) := TM2.Stmt (G M) (L M) (Q M)
abbrev C (M : FinTM2) := TM2.Cfg (G M) (L M) (Q M)
abbrev St (M : FinTM2) := ∀ i, List (M.Γ i)
variable {M : FinTM2} {R : Test}

def join (a : Slot → W) (b : St M) : ∀ i, List (G M i)
  | inl i => a i
  | inr i => b i

def sub : TM2.Stmt M.Γ M.Λ M.σ → Cmd M
  | .push k f q => .push (inr k) (fun s => f s.2) (sub q)
  | .peek k f q => .peek (inr k) (fun s o => (s.1, f s.2 o)) (sub q)
  | .pop k f q => .pop (inr k) (fun s o => (s.1, f s.2 o)) (sub q)
  | .load f q => .load (fun s => (s.1, f s.2)) (sub q)
  | .branch f q r => .branch (fun s => f s.2) (sub q) (sub r)
  | .goto f => .goto (fun s => inr (f s.2))
  | .halt => .goto (fun _ => inl 8)

def liftC (a : Slot → W) (c : M.Cfg) : C M :=
  ⟨some (c.l.elim (inl 8) inr), (none, c.var), join a c.stk⟩

lemma embed (a : Slot → W) (q : TM2.Stmt M.Γ M.Λ M.σ) (v : M.σ) (b : St M) :
    TM2.stepAux (sub q) (none, v) (join a b) = liftC a (TM2.stepAux q v b) := by
  have up (g : St M) (i : M.K) (l : List (M.Γ i)) :
      Function.update (join a g) (inr i) l = join a (Function.update g i l) := by
    funext j
    cases j with
    | inl j => rfl
    | inr j =>
      by_cases e : j = i
      · subst j; simp [Function.update, join]
      · simp [join, Function.update, e]
  induction q generalizing v b <;> simp only [sub, TM2.stepAux, join]
  case push k f q ih => erw [up]; exact ih _ _
  case peek k f q ih => exact ih _ _
  case pop k f q ih => erw [up]; exact ih _ _
  case load f q ih => exact ih _ _
  case branch f q r h g => cases f v <;> [exact g _ _; exact h _ _]
  all_goals rfl

def go (i : Fin 14) : Cmd M := .load (fun _ => (none, M.initialState)) (.goto fun _ => inl i)
def readB (j : Slot) (q : Cmd M) : Cmd M := .pop (inl j) (fun s o => (o,s.2)) q
def put (j : Slot) (q : Cmd M) : Cmd M := .push (inl j) (fun s => s.1.getD false) q
def skip (q : Cmd M) : Cmd M := .pop (inl I) (fun s _ => s) q
def mark (q : Cmd M) : Cmd M := .push (inl K) (fun _ => true) q
def six (q : Cmd M) : Cmd M := mark (mark (mark (mark (mark (mark q)))))
def scan (j : Slot) (q r : Cmd M) : Cmd M := readB j (.branch (fun s => s.1.isSome) q r)
def send (A : Code R) (f : Option Bool → Bool) (q : Cmd A.tm) : Cmd A.tm :=
  .push (inr A.tm.k₀) (fun s => A.inputAlphabet.symm (f s.1)) q

-- Read the three words in reverse onto Y, S and Z. Each mask bit adds
-- six rounds to K, and the end marker adds twelve. T restores Z and Y.
-- Pushing the masked bits in reverse builds the verifier input in order.
def prog (A : Code R) : L A.tm → Cmd A.tm
  | inr j => sub (A.tm.m j)
  | inl 0 => readB I (.branch (fun s => s.1.getD false)
      (skip (skip (readB I (skip (skip (put Y (go 0))))))) (go 1))
  | inl 1 => readB I (.branch (fun s => s.1.getD false)
      (skip (skip (readB I (skip (skip (put S (go 1))))))) (go 2))
  | inl 2 => scan I (readB I (skip (put Z (six (go 2))))) (six (six (go 3)))
  | inl 3 => scan K (go 4) (go 9)
  | inl 4 => scan Z (put T (.pop (inl S) (fun s o =>
      (some (xor (o.getD false) (s.1.getD false)),s.2))
      (send A (fun _ => false) (send A (·.getD false) (send A (fun _ => true) (go 4))))))
      (go 5)
  | inl 5 => scan T (put Z (go 5)) (send A (fun _ => false) (go 6))
  | inl 6 => scan Y (put T (send A (fun _ => false) (send A (fun _ => true)
      (send A (·.getD false) (send A (fun _ => true) (send A (fun _ => true)
      (send A (fun _ => true) (go 6)))))))) (go 7)
  | inl 7 => scan T (put Y (go 7))
      (.load (fun _ => (none,A.tm.initialState)) (.goto fun _ => inr A.tm.main))
  | inl 8 => .pop (inr A.tm.k₁) (fun s o => (o.map A.outputAlphabet,s.2))
      (.branch (fun s => s.1.getD false) (put H (go 3)) (put D (go 3)))
  | inl 9 => scan Y (go 9) (go 10)
  | inl 10 => scan S (go 10) (go 11)
  | inl 11 => scan Z (go 11) (go 12)
  | inl 12 => scan D (readB H (go 12))
      (.peek (inl H) (fun s o => (some o.isSome,s.2)) (put I (go 13)))
  | inl 13 => scan H (go 13) (.load (fun _ => (none,A.tm.initialState)) .halt)

variable (A : Code R)
abbrev F := TM2.step (prog A)
def Run (a b : C A.tm) (n : ℕ) := Nonempty (EvalsToInTime (F A) a (some b) n)

variable {A} {a b c : C A.tm} {n m : ℕ}
lemma Run.add (p : Run A a b n) (q : Run A b c m) : Run A a c (n+m) := by
  rw [Nat.add_comm]
  exact ⟨EvalsToInTime.trans _ _ _ _ _ _ p.some q.some⟩

lemma Run.le (p : Run A a b n) (h : n ≤ m) : Run A a b m :=
  ⟨⟨p.some.toEvalsTo, p.some.steps_le_m.trans h⟩⟩

lemma one {l : L A.tm} {v : Q A.tm} {s : ∀ i, List (G A.tm i)}
    (h : ∀ i, (TM2.stepAux (prog A l) v s).stk i = b.stk i)
    (hl : (TM2.stepAux (prog A l) v s).l = b.l := by rfl)
    (hv : (TM2.stepAux (prog A l) v s).var = b.var := by rfl) :
    Run A ⟨some l,v,s⟩ b 1 := by
  have e : TM2.stepAux (prog A l) v s = b := by
    generalize TM2.stepAux (prog A l) v s = u at *
    cases u; cases b
    congr 1
    exact funext h
  exact ⟨⟨⟨1, congrArg some e⟩, le_rfl⟩⟩

lemma Run.pre (p : Run A b c n) (q : Run A a b 1) : Run A a c (n+1) :=
  (q.add p).le (by omega)

variable (A)
def host (i y s z : W) (k : ℕ) (t : W) (h d : ℕ) : Slot → W
  | I => i
  | Y => y
  | S => s
  | Z => z
  | K => List.replicate k true
  | T => t
  | H => List.replicate h true
  | D => List.replicate d false

def cfg (l : Fin 14) (i y s z : W) (k : ℕ) (t : W) (h d : ℕ) (w : W := []) : C A.tm :=
  ⟨some (inl l), (none,A.tm.initialState), join (host i y s z k t h d)
    (Function.update (fun _ => []) A.tm.k₀ (w.map A.inputAlphabet.symm))⟩

lemma first (x i y : W) : Run A
    (cfg A 0 (delimit (bitEncode x) ++ i) y [] [] 0 [] 0 0)
    (cfg A 1 i (x.reverse ++ y) [] [] 0 [] 0 0) (x.length+1) := by
  induction x generalizing y with
  | nil => exact one (by rintro (j|j); cases j <;> rfl; rfl)
  | cons b x ih =>
    simp only [List.reverse_cons, List.append_assoc, List.singleton_append, List.length_cons]
    exact (ih (b::y)).pre (one (by rintro (j|j); cases j <;> rfl; rfl))

lemma second (x i y s : W) : Run A
    (cfg A 1 (delimit (bitEncode x) ++ i) y s [] 0 [] 0 0)
    (cfg A 2 i y (x.reverse ++ s) [] 0 [] 0 0) (x.length+1) := by
  induction x generalizing s with
  | nil => exact (one (by rintro (j|j); cases j <;> rfl; rfl))
  | cons b x ih =>
    simp only [List.reverse_cons, List.append_assoc, List.singleton_append, List.length_cons]
    exact (ih (b::s)).pre (one (by rintro (j|j); cases j <;> rfl; rfl))

lemma third (x y s z : W) (k : ℕ) : Run A
    (cfg A 2 (bitEncode x) y s z k [] 0 0)
    (cfg A 3 [] y s (x.reverse ++ z) (k+6*(x.length+2)) [] 0 0) (x.length+1) := by
  induction x generalizing z k with
  | nil => exact (one (by rintro (j|j); cases j <;> rfl; rfl))
  | cons b x ih =>
    simp only [List.reverse_cons, List.append_assoc, List.singleton_append, List.length_cons]
    rw [show k+6*(x.length+1+2) = k+6+6*(x.length+2) by omega]
    exact (ih (b::z) (k+6)).pre (one (by rintro (j|j); cases j <;> rfl; rfl))

def mask (s : W) : W → W
  | [] => []
  | u::z => mask s.tail z ++ [xor (s.head?.getD false) u]

@[simp] lemma mlen (s z : W) : (mask s z).length = z.length := by
  induction z generalizing s <;> simp_all [mask]

lemma enc (b : Bool) (x : W) : bitEncode (b::x) = true::b::false::bitEncode x := rfl
lemma encA (x y : W) : bitEncode (x++y) = bitEncode x ++ bitEncode y := by
  induction x with
  | nil => rfl
  | cons b x ih => simp [enc, ih]

lemma swipe (y s z t w : W) (k h d : ℕ) : Run A
    (cfg A 4 [] y s z k t h d w)
    (cfg A 5 [] y (s.drop z.length) [] k (z.reverse ++ t) h d
      (bitEncode (mask s z) ++ w)) (z.length+1) := by
  induction z generalizing s t w with
  | nil => exact (one (by rintro (j|j); cases j <;> rfl; rfl))
  | cons u z ih =>
    rw [mask, encA, List.append_assoc, List.reverse_cons, List.append_assoc,
      List.singleton_append, List.length_cons,
      show s.drop (z.length+1) = s.tail.drop z.length by cases s <;> simp]
    refine (ih s.tail (u::t) (true::xor (s.head?.getD false) u::false::w)).pre (one ?_)
    rintro (j|j)
    · cases j <;> rfl
    · by_cases e : j = A.tm.k₀
      · subst j; simp [prog, cfg, scan, readB, put, send, go, TM2.stepAux, join, host, Function.update]
      · simp [prog, cfg, scan, readB, put, send, go, TM2.stepAux, join, host, Function.update, e]

lemma back (y s z t w : W) (k h d : ℕ) : Run A
    (cfg A 5 [] y s z k t h d w)
    (cfg A 6 [] y s (t.reverse ++ z) k [] h d (false::w)) (t.length+1) := by
  induction t generalizing z with
  | nil =>
    refine one ?_
    rintro (j|j)
    · cases j <;> rfl
    · by_cases e : j = A.tm.k₀
      · subst j; simp [prog, cfg, scan, readB, send, go, TM2.stepAux, join, host, Function.update]
      · simp [prog, cfg, scan, readB, send, go, TM2.stepAux, join, host, Function.update, e]
  | cons b t ih =>
    simp only [List.reverse_cons, List.append_assoc, List.singleton_append, List.length_cons]
    exact (ih (b::z)).pre (one (by rintro (j|j); cases j <;> rfl; rfl))

def preBits (y : W) := (bitEncode y).flatMap fun b => [true,b]
lemma front (y s z t w : W) (k h d : ℕ) : Run A
    (cfg A 6 [] y s z k t h d w)
    (cfg A 7 [] [] s z k (y.reverse ++ t) h d (preBits y.reverse ++ w)) (y.length+1) := by
  induction y generalizing t w with
  | nil => exact (one (by rintro (j|j); cases j <;> rfl; rfl))
  | cons b y ih =>
    simp only [List.reverse_cons, List.append_assoc, List.singleton_append, List.length_cons,
      preBits, encA, List.flatMap_append]
    refine (ih (b::t) (true::true::true::b::true::false::w)).pre (one ?_)
    rintro (j|j)
    · cases j <;> rfl
    · by_cases e : j = A.tm.k₀
      · subst j; simp [prog, cfg, scan, readB, put, send, go, TM2.stepAux, join, host, Function.update]
      · simp [prog, cfg, scan, readB, put, send, go, TM2.stepAux, join, host, Function.update, e]

lemma sim (a : Slot → W) (u v : A.tm.Cfg) (n : ℕ)
    (e : (flip bind A.tm.step)^[n] (some u) = some v) :
    Run A (liftC a u) (liftC a v) n := by
  induction n generalizing v with
  | zero =>
    cases Option.some.inj e
    exact ⟨EvalsToInTime.refl _ _⟩
  | succ n ih =>
    rw [Function.iterate_succ_apply'] at e
    cases he : (flip bind A.tm.step)^[n] (some u) with
    | none => rw [he] at e; cases e
    | some w =>
      rw [he] at e
      refine (ih w he).add ?_
      rcases w with ⟨_|l,x,s⟩
      · cases e
      change some (TM2.stepAux (A.tm.m l) x s) = some v at e
      cases Option.some.inj e
      exact ⟨⟨⟨1, congrArg some (embed a (A.tm.m l) x s)⟩, le_rfl⟩⟩

def ready (y s z : W) (k h d : ℕ) := host [] y s z k [] h d

lemma start (y s z t w : W) (k h d : ℕ) : Run A
    (cfg A 7 [] y s z k t h d w)
    (liftC (ready (t.reverse ++ y) s z k h d)
      (initList A.tm (w.map A.inputAlphabet.symm))) (t.length+1) := by
  induction t generalizing y with
  | nil =>
    refine one ?_
    rintro (j|j)
    · cases j <;> rfl
    · change Function.update (fun i => ([] : List (A.tm.Γ i))) A.tm.k₀
        (w.map A.inputAlphabet.symm) j = (initList A.tm (w.map A.inputAlphabet.symm)).stk j
      by_cases e : j = A.tm.k₀
      · subst j; simp [initList]
      · simp [initList, Function.update, e]
  | cons b t ih =>
    simp only [List.reverse_cons, List.append_assoc, List.singleton_append, List.length_cons]
    exact (ih (b::y)).pre (one (by rintro (j|j); cases j <;> rfl; rfl))

lemma ret (y s z : W) (k h d : ℕ) (b : Bool) : Run A
    (liftC (ready y s z k h d) (haltList A.tm [A.outputAlphabet.symm b]))
    (cfg A 3 [] y s z k [] (h+b.toNat) (d+(!b).toNat)) 1 := by
  cases b <;> refine one ?_ ?_ ?_ <;>
    simp [haltList, prog, join, ready, host, cfg, TM2.stepAux, put, go,
      Function.update, List.replicate_succ]
  all_goals
    constructor
    · intro i; cases i <;> rfl
    · intro i; by_cases e : i = A.tm.k₁
      · subst i; simp
      · simp [e]

lemma call (y s z : W) (k h d : ℕ) (p : W × W) :
    let b := R p
    Run A (cfg A 7 [] [] s z k y h d (bitEncode p))
      (cfg A 3 [] y.reverse s z k [] (h+b.toNat) (d+(!b).toNat))
      (y.length+1+A.time.eval (bitEncode p).length+1) := by
  have t := A.outputsFun p
  have r := start A [] s z y (bitEncode p) k h d
  rw [List.append_nil] at r
  exact (r.add ((sim A _ _ _ _ t.evals_in_steps).le t.steps_le_m)).add
    (ret A _ _ _ _ _ _ (R p))

def doneC (b : Bool) : C A.tm :=
  ⟨none,(none,A.tm.initialState),join (host [b] [] [] [] 0 [] 0 0)
    (Function.update (fun _ => []) A.tm.k₀ [])⟩

lemma drain (b : Bool) (h : ℕ) : Run A
    (cfg A 13 [b] [] [] [] 0 [] h 0) (doneC A b) (h+1) := by
  induction h with
  | zero => exact (one (by rintro (j|j); cases j <;> rfl; rfl))
  | succ h ih => exact ih.pre (one (by rintro (j|j); cases j <;> rfl; rfl))

lemma compareHD (h d : ℕ) : Run A (cfg A 12 [] [] [] [] 0 [] h d)
    (doneC A (decide (d<h))) (h+d+2) := by
  induction d generalizing h with
  | zero =>
    cases h with
    | zero => exact (drain A false 0).pre (one (by rintro (j|j); cases j <;> rfl; rfl))
    | succ h =>
      rw [decide_eq_true (Nat.succ_pos h)]
      exact (drain A true (h+1)).pre (one (by rintro (j|j); cases j <;> rfl; rfl))
  | succ d ih =>
    cases h with
    | zero =>
      simp only [Nat.not_lt_zero, decide_false] at *
      exact (ih 0).pre (one (by rintro (j|j); cases j <;> rfl; rfl))
    | succ h =>
      simp only [Nat.succ_lt_succ_iff]
      exact (((ih h).pre (one (by rintro (j|j); cases j <;> rfl; rfl))).le (by omega))

lemma clean (y s z : W) (h d : ℕ) : Run A (cfg A 3 [] y s z 0 [] h d)
    (doneC A (decide (d<h))) (y.length+s.length+z.length+h+d+6) := by
  have cz : Run A (cfg A 11 [] [] [] z 0 [] h d)
      (doneC A (decide (d<h))) (h+d+3+z.length) := by
    induction z with
    | nil => exact (compareHD A h d).pre (one (by rintro (j|j); cases j <;> rfl; rfl))
    | cons b z ih => exact ih.pre (one (by rintro (j|j); cases j <;> rfl; rfl))
  have cs : Run A (cfg A 10 [] [] s z 0 [] h d)
      (doneC A (decide (d<h))) (h+d+3+z.length+1+s.length) := by
    induction s with
    | nil => exact cz.pre (one (by rintro (j|j); cases j <;> rfl; rfl))
    | cons b s ih => exact ih.pre (one (by rintro (j|j); cases j <;> rfl; rfl))
  have cy : Run A (cfg A 9 [] y s z 0 [] h d)
      (doneC A (decide (d<h))) (h+d+3+z.length+1+s.length+1+y.length) := by
    induction y with
    | nil => exact cs.pre (one (by rintro (j|j); cases j <;> rfl; rfl))
    | cons b y ih => exact ih.pre (one (by rintro (j|j); cases j <;> rfl; rfl))
  exact (cy.pre (one (by rintro (j|j); cases j <;> rfl; rfl))).le (by omega)

lemma len (x : W) : (bitEncode x).length = 3*x.length := by
  induction x with
  | nil => rfl
  | cons b x ih => rw [enc]; simp only [List.length_cons, ih]; omega

lemma form (y w : W) :
    preBits y ++ false::bitEncode w = bitEncode (y,w) := by
  change _ = delimit (bitEncode y) ++ bitEncode w
  unfold preBits
  generalize bitEncode y = l
  induction l <;> simp_all [delimit]

def cost (n m : ℕ) := 2*m+2*n+6+A.time.eval (6*n+1+3*m)

lemma cycle (y s z : W) (k h d : ℕ) :
    let b := R (y.reverse, mask s z)
    Run A (cfg A 3 [] y s z (k+1) [] h d)
      (cfg A 3 [] y (s.drop z.length) z k [] (h+b.toNat) (d+(!b).toNat))
      (cost A y.length z.length) := by
  have r := (swipe A y s z [] [] k h d).pre (a := cfg A 3 [] y s z (k+1) [] h d)
    (one (by rintro (j|j); cases j <;> rfl; rfl))
  simp only [List.append_nil] at r
  have u := r.add (back A y _ [] _ _ k h d)
  simp only [List.reverse_reverse, List.append_nil, List.length_reverse] at u
  have v := u.add (front A y _ z [] _ k h d)
  simp only [List.append_nil, form] at v
  have t := v.add (call A y.reverse _ z k h d (y.reverse,mask s z))
  have eq : (bitEncode (y.reverse,mask s z)).length = 6*y.length+1+3*z.length := by
    change (delimit (bitEncode y.reverse) ++ bitEncode (mask s z)).length = _
    simp [len]; omega
  rw [eq, List.reverse_reverse, List.length_reverse] at t
  exact t.le (by unfold cost; omega)

def count (R : Test) (y z : W) : ℕ → W → ℕ
  | 0, _ => 0
  | k+1, s => (R (y, mask s z)).toNat + count R y z k (s.drop z.length)

-- With h hits and d misses already recorded, the remaining k tests
-- yield a strict majority exactly when k + d < h + 2 * new hits.
lemma loop (y s z : W) (k h d : ℕ) :
    let c := count R y.reverse z k s
    Run A (cfg A 3 [] y s z k [] h d)
      (doneC A (decide (k+d < h+2*c)))
      (k*(cost A y.length z.length+1)+y.length+s.length+z.length+h+d+6) := by
  induction k generalizing s h d with
  | zero => simpa [count] using clean A y s z h d
  | succ k ih =>
    let b := R (y.reverse, mask s z)
    have t := (cycle A y s z k h d).add
      (ih (s.drop z.length) (h+b.toNat) (d+(!b).toNat))
    have hb : b.toNat + (!b).toNat = 1 := by cases b <;> rfl
    have e : decide (k+1+d < h+2*(b.toNat+count R y.reverse z k (s.drop z.length))) =
        decide (k+(d+(!b).toNat) < h+b.toNat+2*count R y.reverse z k (s.drop z.length)) :=
      decide_eq_decide.mpr (by omega)
    dsimp only [count]
    rw [e, Nat.succ_mul k]
    apply t.le
    rw [List.length_drop]
    omega

def vote (R : Test) (p : W × W × W) :=
  let k := 6*(p.2.2.length+2)
  decide (k < 2*count R p.1 p.2.2.reverse k p.2.1.reverse)

def machine : FinTM2 :=
  letI := A.tm.kFin
  letI := A.tm.ΛFin
  letI := A.tm.σFin
  { K := Slot ⊕ A.tm.K
    k₀ := inl I
    k₁ := inl I
    Γ := G A.tm
    Λ := L A.tm
    main := inl 0
    σ := Q A.tm
    initialState := (none,A.tm.initialState)
    Γk₀Fin := inferInstanceAs (Fintype Bool)
    m := prog A }

lemma io (w : W) :
    (initList (machine A) w).stk = join (host w [] [] [] 0 [] 0 0)
      (Function.update (fun _ => []) A.tm.k₀ []) := by
  funext i
  rcases i with j|j
  · cases j <;> rfl
  · change ([] : List (A.tm.Γ j)) = Function.update (fun _ => []) A.tm.k₀ [] j
    by_cases e : j = A.tm.k₀
    · subst j; simp
    · simp [Function.update, e]

lemma monoP (p : Polynomial ℕ) {a b : ℕ} (h : a ≤ b) : p.eval a ≤ p.eval b := by
  induction p using Polynomial.induction_on' with
  | add f g hf hg => simpa only [Polynomial.eval_add] using Nat.add_le_add hf hg
  | monomial n c =>
    simp only [Polynomial.eval_monomial]
    exact Nat.mul_le_mul_left c (Nat.pow_le_pow_left h n)

open Polynomial in
noncomputable def bound : Polynomial ℕ := 6*(X+2)*(4*X+7+A.time)+2*X+9

lemma poly (A : Code R) : IsPolyTime (vote R) := by
  refine ⟨{ tm := machine A
            inputAlphabet := Equiv.refl Bool
            outputAlphabet := Equiv.refl Bool
            time := bound A
            outputsFun := ?_ }⟩
  rintro ⟨y,s,z⟩
  let w := bitEncode (y,s,z)
  have f := first A y (delimit (bitEncode s) ++ bitEncode z) []
  have g := second A s (bitEncode z) y.reverse []
  have r := third A z y.reverse s.reverse [] 0
  have t := loop A y.reverse s.reverse z.reverse (6*(z.length+2)) 0 0
  simp only [List.append_nil, List.reverse_reverse, List.length_reverse,
    Nat.zero_add, Nat.add_zero] at f g r t
  have u := ((f.add g).add r).add t
  have ini : initList (machine A) w = cfg A 0 w [] [] [] 0 [] 0 0 := by
    exact congrArg (fun s => TM2.Cfg.mk (some (inl 0)) (none,A.tm.initialState) s) (io A w)
  have fin (b : Bool) : haltList (machine A) [b] = doneC A b :=
    congrArg (fun s => TM2.Cfg.mk none (none,A.tm.initialState) s) (io A [b])
  have ew : w.length = 6*y.length+1+(6*s.length+1+3*z.length) := by
    change (delimit (bitEncode y) ++ (delimit (bitEncode s) ++ bitEncode z)).length = _
    simp [len]; omega
  have hm := monoP A.time (show 6*y.length+1+3*z.length ≤ w.length by omega)
  have hp := Nat.mul_le_mul (show 6*(z.length+2) ≤ 6*(w.length+2) by omega)
    (show cost A y.length z.length+1 ≤ 4*w.length+7+A.time.eval w.length by
      unfold cost; omega)
  change TM2OutputsInTime (machine A) (w.map id)
    (some ([vote R (y,s,z)].map id)) ((bound A).eval w.length)
  erw [List.map_id, List.map_id]
  unfold TM2OutputsInTime
  erw [Option.map_some, ini, fin]
  apply Nonempty.some
  change Run A (cfg A 0 w [] [] [] 0 [] 0 0) (doneC A (vote R (y,s,z))) _
  apply u.le
  simp only [bound, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X,
    Polynomial.eval_ofNat]
  omega

lemma maskFn {m : ℕ} (x z : Fin m → Bool) (r : W) :
    mask ((List.ofFn x).reverse ++ r) (List.ofFn z).reverse =
      List.ofFn fun i => xor (x i) (z i) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [List.ofFn_succ' x, List.ofFn_succ' z,
      List.ofFn_succ' (fun i => xor (x i) (z i))]
    simp only [List.concat_eq_append, List.reverse_append, List.reverse_singleton,
      List.nil_append, List.cons_append, mask, List.tail_cons, List.head?_cons,
      Option.getD_some]
    rw [ih]

lemma countFn {m k : ℕ} (y : W) (s : Fin k → Fin m → Bool) (z : Fin m → Bool) :
    count R y (List.ofFn z).reverse k (List.ofFn fun i => List.ofFn (s i)).flatten.reverse =
      ∑ i, (R (y, List.ofFn fun j => xor (s i j) (z j))).toNat := by
  induction k with
  | zero => simp [count]
  | succ k ih =>
    rw [List.ofFn_succ', List.concat_eq_append, List.flatten_append,
      List.flatten_singleton, List.reverse_append, count, maskFn, Fin.sum_univ_castSucc]
    rw [show (List.ofFn z).reverse.length = (List.ofFn (s (Fin.last k))).reverse.length
      by simp, List.drop_left, ih, Nat.add_comm]

end MaskVote

open MaskVote in
theorem OMA.solution : OMA.R_ComplexityTheory_P_eq_BPP_R5_H2_R1_H2_R1.H2 := by
  rintro p R ⟨A⟩
  refine ⟨vote R, poly A, ?_⟩
  intro n y m k s z
  simp only [vote, List.length_ofFn, Finset.card_filter]
  erw [countFn (R := R) (List.ofFn y) s z]
  have e (b : Bool) : b.toNat = if b = true then 1 else 0 := by cases b <;> rfl
  simp only [e]
  rfl