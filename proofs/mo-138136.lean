import OMAStatements.S_mo_138136
import Mathlib

/-!
# Optimal k-Part-Cover of Rectilinear Polygons (MO 138136)

A finite real-stack-machine program solving `OMA.S_mo_138136.main` via
non-adaptive certifying search:
- `Mo138136.Part1`: real-stack-machine compiler for `Nat.Primrec` functions
  and non-adaptive linear query evaluation / affine tile output.
- `Mo138136.Part2`: exact combinatorial-order characterization of rectilinear
  polygon k-part-covers, existence of optimal rational-affine covers, and
  integer Motzkin UNSAT certificates below the optimum.
- `Mo138136.Part3`: primitive recursive encoding of queries, certificate
  verification, and output extraction, with soundness and completeness.
-/

namespace Mo138136.Part1
open OMA.S_mo_138136

def encList : List ℕ → ℕ
  | [] => 0
  | x :: xs => Nat.pair x (encList xs) + 1

def decList : ℕ → List ℕ
  | 0 => []
  | n + 1 =>
      have : n.unpair.2 < n + 1 := Nat.lt_succ_of_le (Nat.unpair_right_le n)
      n.unpair.1 :: decList n.unpair.2

theorem decList_encList (l : List ℕ) : decList (encList l) = l := by
  induction l with
  | nil => simp [encList, decList]
  | cons x xs ih => simp [encList, decList, Nat.unpair_pair, ih]

def evalLinCoeffs : List ℝ → List ℕ → ℝ
  | _, [] => 0
  | [], _ :: _ => 0
  | c :: cs, p :: ps => ((p.unpair.1 : ℝ) - (p.unpair.2 : ℝ)) * c + evalLinCoeffs cs ps

def evalLin (cs : List ℝ) (f : ℕ) : ℝ :=
  let b := f.unpair.1.unpair
  ((b.1 : ℝ) - (b.2 : ℝ)) + evalLinCoeffs cs (decList f.unpair.2)

noncomputable def evalAff (cs : List ℝ) (a : ℕ) : ℝ :=
  evalLin cs a.unpair.2 / ((a.unpair.1 : ℝ) + 1)

noncomputable def decTile (cs : List ℝ) (t : ℕ) : Tile :=
  let g := t.unpair.1
  let r1 := t.unpair.2
  let fx := r1.unpair.1
  let r2 := r1.unpair.2
  let fy := r2.unpair.1
  let fs := r2.unpair.2
  ⟨g, evalAff cs fx, evalAff cs fy, evalAff cs fs⟩

noncomputable def evalQueryBits (cs : List ℝ) (qlist : ℕ) : ℕ :=
  encList ((decList qlist).map (fun f => if evalLin cs f ≤ 0 then 1 else 0))

def linCoeffLen (f : ℕ) : ℕ := (decList f.unpair.2).length

def affCoeffLen (a : ℕ) : ℕ := linCoeffLen a.unpair.2

inductive Block where
  | ops (l : List Op)
  | seq (a b : Block)
  | cond (i j : ℕ) (a b : Block)
  | loop (i j : ℕ) (body : Block)

def Block.size : Block → ℕ
  | .ops l => l.length
  | .seq a b => a.size + b.size
  | .cond _ _ a b => 1 + a.size + 1 + b.size
  | .loop _ _ a => 1 + a.size + 1

def Block.code : Block → ℕ → List Op
  | .ops l, _ => l
  | .seq a b, p => a.code p ++ b.code (p + a.size)
  | .cond i j a b, p =>
    .ifLE i j (p+1) (p+1+a.size+1) :: (a.code (p+1) ++
      [.jump (p+1+a.size+1+b.size)] ++ b.code (p+1+a.size+1))
  | .loop i j a, p =>
    .ifLE i j (p+1) (p+1+a.size+1) :: (a.code (p+1) ++ [.jump p])

@[simp] theorem Block.code_length (b : Block) (p : ℕ) : (b.code p).length = b.size := by
  induction b generalizing p <;> simp_all [Block.code, Block.size] <;> omega

def AtPC (prog : List Op) (p : ℕ) (ops : List Op) :=
  ∀ i op, ops[i]? = some op → prog[p+i]? = some op

theorem AtPC.appendL {pr p a b} (h : AtPC pr p (a ++ b)) : AtPC pr p a := by
  intro i op hi
  apply h
  rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp hi).choose]
  exact hi

theorem AtPC.appendR {pr p a b} (h : AtPC pr p (a ++ b)) : AtPC pr (p+a.length) b := by
  intro i op hi
  rw [Nat.add_assoc]
  apply h
  simpa [List.getElem?_append_right] using hi

theorem AtPC.head {pr p op ops} (h : AtPC pr p (op :: ops)) : pr[p]? = some op := by
  simpa using h 0 op rfl

theorem AtPC.tail {pr p op ops} (h : AtPC pr p (op :: ops)) : AtPC pr (p+1) ops := by
  exact h.appendR (a := [op])

def Reach (pr : List Op) (p : ℕ) (s : Stacks) (q : ℕ) (t : Stacks) :=
  ∀ fuel, ∃ fuel', run pr fuel' p s = run pr fuel q t

theorem Reach.trans {pr p s q t r u} (a : Reach pr p s q t) (b : Reach pr q t r u) :
    Reach pr p s r u := by
  intro f
  obtain ⟨g,hg⟩ := b f
  obtain ⟨l,hl⟩ := a g
  exact ⟨l, hl.trans hg⟩

def Exec (b : Block) (s t : Stacks) :=
  ∀ pr p, AtPC pr p (b.code p) → Reach pr p s (p+b.size) t

theorem Exec.congr {b s t t'} (h : Exec b s t) (e : t = t') : Exec b s t' := e ▸ h

theorem execSeq {a b s t u} (ha : Exec a s t) (hb : Exec b t u) : Exec (.seq a b) s u := by
  intro pr p h
  change AtPC _ _ (_ ++ _) at h
  simpa [Block.size, Nat.add_assoc] using
    (ha pr p h.appendL).trans (hb pr _ (by simpa using h.appendR))

theorem reachJump {pr p q s} (h : pr[p]? = some (.jump q)) : Reach pr p s q s := by
  intro f
  exact ⟨f+1, by simp [run,h]⟩

theorem reachBranch {pr p i j a b s x y} (h : pr[p]? = some (.ifLE i j a b))
    (hi : (s i).head? = some x) (hj : (s j).head? = some y) :
    Reach pr p s (if x ≤ y then a else b) s := by
  intro f
  exact ⟨f+1, by simp [run,h,hi,hj]⟩

theorem execCond {i j a b s t x y} (hi : (s i).head? = some x)
    (hj : (s j).head? = some y) (ha : x ≤ y → Exec a s t)
    (hb : ¬ x ≤ y → Exec b s t) : Exec (.cond i j a b) s t := by
  intro pr p h
  change AtPC _ _ (_ :: ((_ ++ [_]) ++ _)) at h
  have br := reachBranch h.head hi hj
  by_cases e : x ≤ y
  · rw [if_pos e] at br
    have jump := h.tail.appendL.appendR
    simp only [Block.code_length] at jump
    simpa [Block.size, Nat.add_assoc] using
      (br.trans (ha e pr _ h.tail.appendL.appendL)).trans (reachJump jump.head)
  · rw [if_neg e] at br
    have nxt := h.tail.appendR
    simp only [List.length_append, Block.code_length,List.length_cons,List.length_nil,
      Nat.zero_add, ← Nat.add_assoc] at nxt
    simpa [Block.size,Nat.add_assoc] using br.trans (hb e pr _ nxt)

theorem execLoopStop {i j a s x y} (hi : (s i).head? = some x)
    (hj : (s j).head? = some y) (hxy : ¬ x ≤ y) : Exec (.loop i j a) s s := by
  intro pr p h
  simpa [hxy,Block.size,Nat.add_assoc] using reachBranch h.head hi hj

theorem execLoopStep {i j a s t u x y} (hi : (s i).head? = some x)
    (hj : (s j).head? = some y) (hxy : x ≤ y) (ha : Exec a s t)
    (hb : Exec (.loop i j a) t u) : Exec (.loop i j a) s u := by
  intro pr p h
  change AtPC _ _ (_ :: (_ ++ [_])) at h
  have br := reachBranch h.head hi hj
  rw [if_pos hxy] at br
  have jump := h.tail.appendR
  simp only [Block.code_length] at jump
  exact ((br.trans (ha pr _ h.tail.appendL)).trans (reachJump jump.head)).trans (hb pr p h)

def hd (st : Stacks) (s : ℕ) : ℝ := (st s).headD 0

noncomputable def applyOp (st : Stacks) : Op → Stacks
  | .push s q => put st s q
  | .copy a b => put st b (hd st a)
  | .pop s => Function.update st s (st s).tail
  | .add a b d => put st d (hd st a + hd st b)
  | .sub a b d => put st d (hd st a - hd st b)
  | .mul a b d => put st d (hd st a * hd st b)
  | .div a b d => put st d (hd st a / hd st b)
  | _ => st

def okOp (st : Stacks) : Op → Prop
  | .push _ _ => True
  | .copy a _ => st a ≠ []
  | .pop s => st s ≠ []
  | .add a b _ => st a ≠ [] ∧ st b ≠ []
  | .sub a b _ => st a ≠ [] ∧ st b ≠ []
  | .mul a b _ => st a ≠ [] ∧ st b ≠ []
  | .div a b _ => st a ≠ [] ∧ st b ≠ [] ∧ hd st b ≠ 0
  | _ => False

noncomputable def applyOps (st : Stacks) (l : List Op) : Stacks := l.foldl applyOp st

def okOps (st : Stacks) : List Op → Prop
  | [] => True
  | op :: ops => okOp st op ∧ okOps (applyOp st op) ops

theorem run_ops_step {pr : List Op} {p : ℕ} {op : Op} {s : Stacks} (h : pr[p]? = some op)
    (ok : okOp s op) (f : ℕ) : run pr (f+1) p s = run pr f (p+1) (applyOp s op) := by
  cases op with
  | push a q => simp [run, h, applyOp]
  | copy a b =>
    obtain ⟨x, xs, hx⟩ := List.exists_cons_of_ne_nil ok
    simp [run, h, applyOp, hd, hx]
  | pop a =>
    obtain ⟨x, xs, hx⟩ := List.exists_cons_of_ne_nil ok
    simp [run, h, applyOp, hx]
  | add a b d =>
    obtain ⟨x, xs, hx⟩ := List.exists_cons_of_ne_nil ok.1
    obtain ⟨y, ys, hy⟩ := List.exists_cons_of_ne_nil ok.2
    simp [run, h, applyOp, hd, hx, hy]
  | sub a b d =>
    obtain ⟨x, xs, hx⟩ := List.exists_cons_of_ne_nil ok.1
    obtain ⟨y, ys, hy⟩ := List.exists_cons_of_ne_nil ok.2
    simp [run, h, applyOp, hd, hx, hy]
  | mul a b d =>
    obtain ⟨x, xs, hx⟩ := List.exists_cons_of_ne_nil ok.1
    obtain ⟨y, ys, hy⟩ := List.exists_cons_of_ne_nil ok.2
    simp [run, h, applyOp, hd, hx, hy]
  | div a b d =>
    obtain ⟨x, xs, hx⟩ := List.exists_cons_of_ne_nil ok.1
    obtain ⟨y, ys, hy⟩ := List.exists_cons_of_ne_nil ok.2.1
    have hz := ok.2.2
    simp only [hd, hy, List.headD_cons] at hz
    simp [run, h, applyOp, hd, hx, hy, hz]
  | jump a => exact ok.elim
  | ifLE a b c d => exact ok.elim
  | halt => exact ok.elim

theorem execOps {l : List Op} {s : Stacks} (ok : okOps s l) :
    Exec (.ops l) s (applyOps s l) := by
  intro pr p h
  induction l generalizing s p with
  | nil => intro f; exact ⟨f, by simp [Block.size, applyOps]⟩
  | cons op ops ih =>
    have h' : AtPC pr p (op :: ops) := h
    have r1 : Reach pr p s (p+1) (applyOp s op) := fun f => ⟨f+1, run_ops_step h'.head ok.1 f⟩
    have r2 := ih (s := applyOp s op) ok.2 (p+1) h'.tail
    have r3 := r1.trans r2
    simpa [Block.size, applyOps, Nat.add_assoc, Nat.add_comm 1] using r3

def pairBlk : Block :=
  .seq (.ops [.copy 1 2, .pop 1, .copy 1 3, .pop 1])
    (.seq (.cond 2 3 (.ops [.mul 3 3 4, .add 4 3 4, .add 4 2 1, .pop 4, .pop 4])
                     (.ops [.mul 2 2 4, .add 4 3 1, .pop 4]))
      (.ops [.pop 2, .pop 3]))

theorem pairSpec {st : Stacks} {a b : ℕ} {w : List ℝ} (h : st 1 = (b:ℝ) :: (a:ℝ) :: w) :
    Exec pairBlk st (Function.update st 1 ((Nat.pair a b : ℕ) :: w)) := by
  have s1 : Exec (.ops [.copy 1 2, .pop 1, .copy 1 3, .pop 1]) st _ :=
    execOps (by simp [okOps, okOp, applyOp, put, h])
  have s2 : Exec (.cond 2 3 (.ops [.mul 3 3 4, .add 4 3 4, .add 4 2 1, .pop 4, .pop 4])
                     (.ops [.mul 2 2 4, .add 4 3 1, .pop 4]))
      (applyOps st [.copy 1 2, .pop 1, .copy 1 3, .pop 1])
      (Function.update (applyOps st [.copy 1 2, .pop 1, .copy 1 3, .pop 1]) 1
        ((Nat.pair a b : ℕ) :: w)) := by
    refine execCond (x := b) (y := a) (by simp [applyOps, applyOp, put, hd, h])
      (by simp [applyOps, applyOp, put, hd, h]) (fun hle => ?_) (fun hle => ?_)
    · refine (execOps (by simp [okOps, okOp, applyOps, applyOp, put, h])).congr ?_
      have hle' : b ≤ a := by exact_mod_cast hle
      funext i
      simp [applyOps, applyOp, put, hd, h, Function.update_apply, Nat.pair, not_lt.mpr hle']
      split_ifs <;> simp_all
    · refine (execOps (by simp [okOps, okOp, applyOps, applyOp, put, h])).congr ?_
      have hle' : a < b := by
        have : ¬ b ≤ a := by exact_mod_cast hle
        omega
      funext i
      simp [applyOps, applyOp, put, hd, h, Function.update_apply, Nat.pair, hle']
      split_ifs <;> simp_all
  have s3 := execOps (s := Function.update (applyOps st [.copy 1 2, .pop 1, .copy 1 3, .pop 1]) 1
        ((Nat.pair a b : ℕ) :: w)) (l := [.pop 2, .pop 3]) (by simp [okOps, okOp, applyOps, applyOp, put, h])
  refine (execSeq s1 (execSeq s2 s3)).congr ?_
  funext i
  simp [applyOps, applyOp, put, hd, h, Function.update_apply]
  split_ifs <;> simp_all

def sqrtBody : Block :=
  .ops [.push 4 1, .add 2 4 4, .pop 2, .copy 4 2, .pop 4, .add 2 4 4, .pop 3, .mul 4 4 3,
    .pop 4, .pop 4]

noncomputable def sqrtSt (st : Stacks) (s : ℕ) : Stacks :=
  Function.update (Function.update st 2 ((s : ℝ) :: st 2)) 3
    ((((s+1)*(s+1) : ℕ) : ℝ) :: st 3)

theorem sqrtLoop {st : Stacks} {n : ℕ} {w : List ℝ} (h : st 1 = (n:ℝ) :: w) :
    ∀ d s, n - s ≤ d → s * s ≤ n →
      Exec (.loop 3 1 sqrtBody) (sqrtSt st s) (sqrtSt st (Nat.sqrt n)) := by
  intro d
  induction d with
  | zero =>
    intro s hdn hs
    have hsn : n ≤ s := by omega
    have hlt : n < (s+1)*(s+1) := by
      have := Nat.le_mul_self (s+1)
      omega
    have e : s = Nat.sqrt n := Nat.eq_sqrt.mpr ⟨hs, hlt⟩
    rw [← e]
    refine execLoopStop (x := (((s+1)*(s+1) : ℕ) : ℝ)) (y := n) (by simp [sqrtSt])
      (by simp [sqrtSt, h]) ?_
    exact_mod_cast not_le.mpr hlt
  | succ d ih =>
    intro s hdn hs
    have hsq := Nat.le_mul_self (s+1)
    by_cases hlt : (s+1)*(s+1) ≤ n
    · refine execLoopStep (x := (((s+1)*(s+1) : ℕ) : ℝ)) (y := n) (by simp [sqrtSt])
        (by simp [sqrtSt, h]) (by exact_mod_cast hlt) ?_ (ih (s+1) (by omega) hlt)
      refine (execOps (by simp [okOps, okOp, applyOp, put, sqrtSt])).congr ?_
      funext i
      simp [applyOps, applyOp, put, hd, sqrtSt, Function.update_apply]
      split_ifs <;> simp_all
    · have e : s = Nat.sqrt n := Nat.eq_sqrt.mpr ⟨hs, not_le.mp hlt⟩
      rw [← e]
      refine execLoopStop (x := (((s+1)*(s+1) : ℕ) : ℝ)) (y := n) (by simp [sqrtSt])
        (by simp [sqrtSt, h]) ?_
      exact_mod_cast hlt

def unpairBlk : Block :=
  .seq (.ops [.push 2 0, .push 3 1])
    (.seq (.loop 3 1 sqrtBody)
      (.seq (.ops [.pop 3, .mul 2 2 3, .sub 1 3 3, .pop 1])
        (.seq (.cond 2 3 (.ops [.copy 2 1, .sub 3 2 1]) (.ops [.copy 3 1, .copy 2 1]))
          (.ops [.pop 2, .pop 3, .pop 3]))))

theorem unpairSpec {st : Stacks} {n : ℕ} {w : List ℝ} (h : st 1 = (n:ℝ) :: w) :
    Exec unpairBlk st
      (Function.update st 1 ((n.unpair.2 : ℝ) :: (n.unpair.1 : ℝ) :: w)) := by
  have hs : Nat.sqrt n * Nat.sqrt n ≤ n := Nat.sqrt_le n
  have s1 : Exec (.ops [.push 2 0, .push 3 1]) st (sqrtSt st 0) := by
    refine (execOps (by simp [okOps, okOp])).congr ?_
    funext i
    simp [applyOps, applyOp, put, sqrtSt, Function.update_apply]
  have s2 := sqrtLoop h (n - 0) 0 le_rfl (Nat.zero_le _)
  have s3 := execOps (s := sqrtSt st (Nat.sqrt n)) (l := [.pop 3, .mul 2 2 3, .sub 1 3 3, .pop 1])
    (by simp [okOps, okOp, applyOp, put, sqrtSt, h])
  have s4 : Exec (.cond 2 3 (.ops [.copy 2 1, .sub 3 2 1]) (.ops [.copy 3 1, .copy 2 1]))
      (applyOps (sqrtSt st (Nat.sqrt n)) [.pop 3, .mul 2 2 3, .sub 1 3 3, .pop 1])
      (Function.update (applyOps (sqrtSt st (Nat.sqrt n)) [.pop 3, .mul 2 2 3, .sub 1 3 3, .pop 1])
        1 ((n.unpair.2 : ℝ) :: (n.unpair.1 : ℝ) :: w)) := by
    have hc : ((n - Nat.sqrt n * Nat.sqrt n : ℕ) : ℝ) = (n : ℝ) - Nat.sqrt n * Nat.sqrt n := by
      rw [Nat.cast_sub hs]; push_cast; ring
    refine execCond (x := (Nat.sqrt n : ℝ)) (y := ((n - Nat.sqrt n * Nat.sqrt n : ℕ) : ℝ))
      (by simp [applyOps, applyOp, put, hd, sqrtSt, h])
      (by simp [applyOps, applyOp, put, hd, sqrtSt, h, hc]) (fun hle => ?_) (fun hle => ?_)
    · have hle' : Nat.sqrt n ≤ n - Nat.sqrt n * Nat.sqrt n := by exact_mod_cast hle
      have hu : Nat.unpair n = (Nat.sqrt n, n - Nat.sqrt n * Nat.sqrt n - Nat.sqrt n) := by
        simp [Nat.unpair, not_lt.mpr hle']
      have hc2 : ((n - Nat.sqrt n * Nat.sqrt n - Nat.sqrt n : ℕ) : ℝ)
          = (n : ℝ) - Nat.sqrt n * Nat.sqrt n - Nat.sqrt n := by
        rw [Nat.cast_sub hle', hc]
      refine (execOps (by simp [okOps, okOp, applyOps, applyOp, put, sqrtSt, h])).congr ?_
      funext i
      simp [applyOps, applyOp, put, hd, sqrtSt, h, Function.update_apply, hu, hc2]
      split_ifs <;> simp_all
    · have hle' : n - Nat.sqrt n * Nat.sqrt n < Nat.sqrt n := by
        have : ¬ Nat.sqrt n ≤ n - Nat.sqrt n * Nat.sqrt n := by exact_mod_cast hle
        omega
      have hu : Nat.unpair n = (n - Nat.sqrt n * Nat.sqrt n, Nat.sqrt n) := by
        simp [Nat.unpair, hle']
      refine (execOps (by simp [okOps, okOp, applyOps, applyOp, put, sqrtSt, h])).congr ?_
      funext i
      simp [applyOps, applyOp, put, hd, sqrtSt, h, Function.update_apply, hu, hc]
      split_ifs <;> simp_all
  have s5 := execOps (s := Function.update (applyOps (sqrtSt st (Nat.sqrt n))
        [.pop 3, .mul 2 2 3, .sub 1 3 3, .pop 1]) 1 ((n.unpair.2 : ℝ) :: (n.unpair.1 : ℝ) :: w))
    (l := [.pop 2, .pop 3, .pop 3])
    (by simp [okOps, okOp, applyOps, applyOp, put, sqrtSt, h])
  refine (execSeq s1 (execSeq s2 (execSeq s3 (execSeq s4 s5)))).congr ?_
  funext i
  simp [applyOps, applyOp, put, hd, sqrtSt, h, Function.update_apply]
  split_ifs <;> simp_all

def precBody (bg : Block) : Block :=
  .seq (.ops [.copy 1 2, .pop 1, .copy 5 1, .copy 7 1, .copy 2 1, .pop 2])
    (.seq pairBlk (.seq pairBlk (.seq bg
      (.ops [.pop 7, .copy 8 7, .push 2 1, .add 8 2 2, .pop 8, .copy 2 8, .pop 2, .pop 2]))))

noncomputable def precSt (st : Stacks) (a k : ℕ) (w : List ℝ) (R : ℕ → ℕ) (i : ℕ) : Stacks :=
  Function.update (Function.update (Function.update (Function.update (Function.update st
    1 ((R i : ℝ) :: w)) 5 ((a : ℝ) :: st 5)) 6 ((k : ℝ) :: st 6)) 7 ((i : ℝ) :: st 7))
    8 (((i + 1 : ℕ) : ℝ) :: st 8)

theorem precLoop {bg : Block} {g : ℕ → ℕ}
    (hg : ∀ (st : Stacks) (n : ℕ) (w : List ℝ), st 1 = (n:ℝ) :: w →
      Exec bg st (Function.update st 1 (((g n : ℕ) : ℝ) :: w)))
    (st : Stacks) (a k : ℕ) (w : List ℝ) (R : ℕ → ℕ)
    (hR : ∀ i, R (i+1) = g (Nat.pair a (Nat.pair i (R i)))) :
    ∀ d i, i + d = k →
      Exec (.loop 8 6 (precBody bg)) (precSt st a k w R i) (precSt st a k w R k) := by
  intro d
  induction d with
  | zero =>
    intro i hi
    obtain rfl : i = k := by omega
    refine execLoopStop (x := ((i + 1 : ℕ) : ℝ)) (y := i) (by simp [precSt])
      (by simp [precSt]) ?_
    push_cast
    linarith
  | succ d ih =>
    intro i hi
    have hik : i + 1 ≤ k := by omega
    refine execLoopStep (x := ((i + 1 : ℕ) : ℝ)) (y := k) (by simp [precSt])
      (by simp [precSt]) (by exact_mod_cast hik) ?_ (ih (i+1) (by omega))
    have body : Exec (precBody bg) (precSt st a k w R i) _ :=
      execSeq (execOps (by simp [okOps, okOp, applyOp, put, precSt]))
        (execSeq (pairSpec (a := i) (b := R i) (w := (a : ℝ) :: w)
            (by simp [applyOps, applyOp, put, hd, precSt]))
          (execSeq (pairSpec (a := a) (b := Nat.pair i (R i)) (w := w) (by simp))
            (execSeq (hg _ (Nat.pair a (Nat.pair i (R i))) w (by simp))
              (execOps (by simp [okOps, okOp, applyOps, applyOp, put, precSt])))))
    refine body.congr ?_
    funext j
    simp [applyOps, applyOp, put, hd, precSt, Function.update_apply, hR]
    split_ifs <;> simp_all

theorem compile {f : ℕ → ℕ} (hf : Nat.Primrec f) :
    ∃ blk : Block, ∀ (st : Stacks) (n : ℕ) (w : List ℝ), st 1 = (n:ℝ) :: w →
      Exec blk st (Function.update st 1 (((f n : ℕ) : ℝ) :: w)) := by
  induction hf with
  | zero =>
    refine ⟨.ops [.pop 1, .push 1 0], fun st n w h => ?_⟩
    refine (execOps (by simp [okOps, okOp, h])).congr ?_
    funext j
    simp [applyOps, applyOp, put, h, Function.update_apply]
  | succ =>
    refine ⟨.ops [.push 2 1, .add 1 2 2, .pop 1, .copy 2 1, .pop 2, .pop 2], fun st n w h => ?_⟩
    refine (execOps (by simp [okOps, okOp, applyOp, put, h])).congr ?_
    funext j
    simp [applyOps, applyOp, put, hd, h, Function.update_apply]
    split_ifs <;> simp_all
  | left =>
    refine ⟨.seq unpairBlk (.ops [.pop 1]), fun st n w h => ?_⟩
    refine (execSeq (unpairSpec h) (execOps (by simp [okOps, okOp]))).congr ?_
    funext j
    simp [applyOps, applyOp, Function.update_apply]
  | right =>
    refine ⟨.seq unpairBlk (.ops [.copy 1 2, .pop 1, .pop 1, .copy 2 1, .pop 2]),
      fun st n w h => ?_⟩
    refine (execSeq (unpairSpec h) (execOps (by simp [okOps, okOp, applyOp, put]))).congr ?_
    funext j
    simp [applyOps, applyOp, put, hd, Function.update_apply]
    split_ifs <;> simp_all
  | @pair f g _ _ ihf ihg =>
    obtain ⟨bf, hbf⟩ := ihf
    obtain ⟨bg, hbg⟩ := ihg
    refine ⟨.seq (.ops [.copy 1 1]) (.seq bf (.seq (.ops [.copy 1 2, .pop 1, .copy 1 3, .pop 1,
      .copy 2 1, .copy 3 1, .pop 2, .pop 3]) (.seq bg pairBlk))), fun st n w h => ?_⟩
    have main : Exec _ st _ :=
      execSeq (execOps (l := [.copy 1 1]) (by simp [okOps, okOp, h]))
        (execSeq (hbf _ n ((n : ℝ) :: w) (by simp [applyOps, applyOp, put, hd, h]))
          (execSeq (execOps (l := [.copy 1 2, .pop 1, .copy 1 3, .pop 1,
              .copy 2 1, .copy 3 1, .pop 2, .pop 3]) (by simp [okOps, okOp, applyOp, put]))
            (execSeq (hbg _ n (((f n : ℕ) : ℝ) :: w) (by simp [applyOps, applyOp, put, hd]))
              (pairSpec (a := f n) (b := g n) (w := w) (by simp)))))
    refine main.congr ?_
    funext j
    simp [applyOps, applyOp, put, hd, Function.update_apply]
    split_ifs <;> simp_all
  | @comp f g _ _ ihf ihg =>
    obtain ⟨bf, hbf⟩ := ihf
    obtain ⟨bg, hbg⟩ := ihg
    refine ⟨.seq bg bf, fun st n w h => ?_⟩
    refine (execSeq (hbg st n w h) (hbf _ (g n) w (by simp))).congr ?_
    simp
  | @prec f g _ _ ihf ihg =>
    obtain ⟨bf, hbf⟩ := ihf
    obtain ⟨bg, hbg⟩ := ihg
    refine ⟨.seq unpairBlk (.seq (.ops [.copy 1 6, .pop 1, .copy 1 5, .push 7 0, .push 8 1])
      (.seq bf (.seq (.loop 8 6 (precBody bg)) (.ops [.pop 5, .pop 6, .pop 7, .pop 8])))),
      fun st n w h => ?_⟩
    have hl := precLoop hbg st n.unpair.1 n.unpair.2 w
      (fun i => Nat.rec (f n.unpair.1) (fun y IH => g (Nat.pair n.unpair.1 (Nat.pair y IH))) i)
      (fun i => rfl) n.unpair.2 0 (by simp)
    have s2 := execOps (s := Function.update st 1
        ((n.unpair.2 : ℝ) :: (n.unpair.1 : ℝ) :: w))
      (l := [.copy 1 6, .pop 1, .copy 1 5, .push 7 0, .push 8 1])
      (by simp [okOps, okOp, applyOp, put])
    have s3 := (hbf (applyOps (Function.update st 1
        ((n.unpair.2 : ℝ) :: (n.unpair.1 : ℝ) :: w))
        [.copy 1 6, .pop 1, .copy 1 5, .push 7 0, .push 8 1]) n.unpair.1 w
        (by simp [applyOps, applyOp, put, hd])).congr
      (t' := precSt st n.unpair.1 n.unpair.2 w
        (fun i => Nat.rec (f n.unpair.1)
          (fun y IH => g (Nat.pair n.unpair.1 (Nat.pair y IH))) i) 0) (by
        funext j
        simp [applyOps, applyOp, put, hd, precSt, Function.update_apply]
        split_ifs <;> simp_all)
    have s5 := (execOps (s := precSt st n.unpair.1 n.unpair.2 w
        (fun i => Nat.rec (f n.unpair.1)
          (fun y IH => g (Nat.pair n.unpair.1 (Nat.pair y IH))) i) n.unpair.2)
        (l := [.pop 5, .pop 6, .pop 7, .pop 8])
        (by simp [okOps, okOp, applyOp, precSt])).congr
      (t' := Function.update st 1 (((Nat.unpaired (fun z n => Nat.rec (f z)
          (fun y IH => g (Nat.pair z (Nat.pair y IH))) n) n : ℕ) : ℝ) :: w)) (by
        funext j
        simp [applyOps, applyOp, precSt, Function.update_apply, Nat.unpaired]
        split_ifs <;> simp_all)
    exact execSeq (unpairSpec h) (execSeq s2 (execSeq s3 (execSeq hl s5)))

theorem encList_decList : ∀ n, encList (decList n) = n
  | 0 => by simp [decList, encList]
  | n+1 => by
    have : n.unpair.2 < n + 1 := Nat.lt_succ_of_le (Nat.unpair_right_le n)
    rw [decList, encList, encList_decList n.unpair.2, Nat.pair_unpair]

theorem predEnc1 (p : ℕ) (ps : List ℕ) : (Nat.pred (encList (p :: ps))).unpair.1 = p := by
  simp [encList]

theorem predEnc2 (p : ℕ) (ps : List ℕ) :
    (Nat.pred (encList (p :: ps))).unpair.2 = encList ps := by
  simp [encList]

theorem hdPrim : Nat.Primrec (fun q => (Nat.pred q).unpair.1) :=
  Nat.Primrec.left.comp Nat.Primrec.pred

theorem tlPrim : Nat.Primrec (fun q => (Nat.pred q).unpair.2) :=
  Nat.Primrec.right.comp Nat.Primrec.pred

noncomputable def hdBlk : Block := (compile hdPrim).choose

theorem hdSpec {st : Stacks} {p : ℕ} {ps : List ℕ} {w : List ℝ}
    (h : st 1 = ((encList (p :: ps) : ℕ) : ℝ) :: w) :
    Exec hdBlk st (Function.update st 1 ((p : ℝ) :: w)) := by
  have := (compile hdPrim).choose_spec st _ w h
  rwa [predEnc1] at this

noncomputable def tlBlk : Block := (compile tlPrim).choose

theorem tlSpec {st : Stacks} {p : ℕ} {ps : List ℕ} {w : List ℝ}
    (h : st 1 = ((encList (p :: ps) : ℕ) : ℝ) :: w) :
    Exec tlBlk st (Function.update st 1 (((encList ps : ℕ) : ℝ) :: w)) := by
  have := (compile tlPrim).choose_spec st _ w h
  rwa [predEnc2] at this

theorem encCons_pos (p : ℕ) (ps : List ℕ) : (1 : ℝ) ≤ ((encList (p :: ps) : ℕ) : ℝ) := by
  have : 1 ≤ encList (p :: ps) := by simp [encList]
  exact_mod_cast this

theorem encNil_cast : ((encList [] : ℕ) : ℝ) = 0 := by simp [encList]

def pourBody : Block := .ops [.copy 10 0, .pop 10, .sub 12 9 2, .pop 12, .copy 2 12, .pop 2]

theorem pourLoop {b c o : List ℝ} : ∀ (xs l : List ℝ) (st : Stacks), st 9 = 1 :: o →
    Exec (.loop 9 12 pourBody)
      (Function.update (Function.update (Function.update st 0 l) 10 (xs ++ b)) 12
        ((xs.length : ℝ) :: c))
      (Function.update (Function.update (Function.update st 0 (xs.reverse ++ l)) 10 b) 12
        ((0 : ℝ) :: c)) := by
  intro xs
  induction xs with
  | nil =>
    intro l st h9
    simp only [List.length_nil, Nat.cast_zero, List.reverse_nil, List.nil_append]
    exact execLoopStop (x := 1) (y := 0) (by simp [h9]) (by simp) (by norm_num)
  | cons x xs ih =>
    intro l st h9
    refine execLoopStep (x := 1) (y := ((xs.length + 1 : ℕ) : ℝ)) (by simp [h9]) (by simp)
      (by push_cast; linarith [(Nat.cast_nonneg xs.length : (0:ℝ) ≤ xs.length)]) ?_
      ((ih (x :: l) st h9).congr (by simp))
    refine (execOps (by simp [okOps, okOp, applyOp, put, h9])).congr ?_
    funext j
    simp [applyOps, applyOp, put, hd, h9, Function.update_apply]
    split_ifs <;> simp_all

noncomputable def linBody : Block :=
  .seq (.ops [.copy 1 1]) (.seq hdBlk (.seq unpairBlk (.seq
    (.ops [.copy 1 2, .pop 1, .sub 1 2 2, .pop 1, .mul 2 0 2, .add 11 2 3, .pop 11, .copy 3 11,
      .pop 3, .pop 2, .pop 2, .pop 2, .copy 0 10, .pop 0, .add 12 9 2, .pop 12, .copy 2 12,
      .pop 2]) tlBlk)))

noncomputable def linSt (st : Stacks) (w r : List ℝ) (pre rest : List ℝ) (ps : List ℕ)
    (acc : ℝ) : Stacks :=
  Function.update (Function.update (Function.update (Function.update (Function.update
    (Function.update st 0 rest) 1 (((encList ps : ℕ) : ℝ) :: w)) 9 (1 :: st 9))
    10 (pre.reverse ++ st 10)) 11 (acc :: r)) 12 ((pre.length : ℝ) :: st 12)

theorem linLoop {st : Stacks} {w r : List ℝ} : ∀ (ps : List ℕ) (pre rest : List ℝ) (acc : ℝ),
    ps.length ≤ rest.length →
    Exec (.loop 9 1 linBody) (linSt st w r pre rest ps acc)
      (linSt st w r (pre ++ rest.take ps.length) (rest.drop ps.length) []
        (acc + evalLinCoeffs rest ps)) := by
  intro ps
  induction ps with
  | nil =>
    intro pre rest acc _
    have e : linSt st w r (pre ++ rest.take ([] : List ℕ).length)
        (rest.drop ([] : List ℕ).length) [] (acc + evalLinCoeffs rest []) =
        linSt st w r pre rest [] acc := by
      cases rest <;> simp [evalLinCoeffs]
    rw [e]
    exact execLoopStop (x := 1) (y := 0) (by simp [linSt]) (by simp [linSt, encNil_cast])
      (by norm_num)
  | cons p ps ih =>
    intro pre rest acc hlen
    obtain ⟨c, rest, rfl⟩ : ∃ c rest', rest = c :: rest' := by
      cases rest with
      | nil => simp at hlen
      | cons c rest' => exact ⟨c, rest', rfl⟩
    have hlen' : ps.length ≤ rest.length := by simpa using hlen
    refine execLoopStep (x := 1) (y := ((encList (p :: ps) : ℕ) : ℝ)) (by simp [linSt])
      (by simp [linSt]) (encCons_pos p ps) ?_
      ((ih (pre ++ [c]) rest (acc + ((p.unpair.1 : ℝ) - (p.unpair.2 : ℝ)) * c) hlen').congr
        (by simp [evalLinCoeffs, add_assoc]))
    have body : Exec linBody (linSt st w r pre (c :: rest) (p :: ps) acc) _ :=
      execSeq (execOps (by simp [okOps, okOp, linSt]))
        (execSeq (hdSpec (p := p) (ps := ps) (w := ((encList (p :: ps) : ℕ) : ℝ) :: w)
            (by simp [applyOps, applyOp, put, hd, linSt]))
          (execSeq (unpairSpec (n := p) (w := ((encList (p :: ps) : ℕ) : ℝ) :: w) (by simp))
            (execSeq (execOps (by simp [okOps, okOp, applyOps, applyOp, put, linSt]))
              (tlSpec (p := p) (ps := ps) (w := w)
                (by simp [applyOps, applyOp, put, hd, linSt])))))
    refine body.congr ?_
    funext j
    simp [applyOps, applyOp, put, hd, linSt, Function.update_apply]
    split_ifs <;> simp_all

noncomputable def linBlk : Block :=
  .seq (.seq unpairBlk (.seq (.ops [.copy 1 2, .pop 1, .copy 1 3, .pop 1, .copy 2 1, .copy 3 1,
      .pop 2, .pop 3]) (.seq unpairBlk
    (.ops [.copy 1 2, .pop 1, .sub 1 2 11, .pop 1, .pop 2, .push 9 1, .push 12 0]))))
    (.seq (.loop 9 1 linBody) (.seq (.loop 9 12 pourBody) (.ops [.pop 12, .pop 9, .pop 1])))

theorem linSpec {st : Stacks} {f : ℕ} {w cs : List ℝ} (h : st 1 = (f : ℝ) :: w)
    (h0 : st 0 = cs) (hlen : linCoeffLen f ≤ cs.length) :
    Exec linBlk st
      (Function.update (Function.update st 1 w) 11 (evalLin cs f :: st 11)) := by
  have hloop := linLoop (st := st) (w := w) (r := st 11) (decList f.unpair.2) [] cs
    (((f.unpair.1.unpair.1 : ℕ) : ℝ) - ((f.unpair.1.unpair.2 : ℕ) : ℝ)) hlen
  have hpour := pourLoop (b := st 10) (c := st 12) (o := st 9)
    ((cs.take (decList f.unpair.2).length).reverse) (cs.drop (decList f.unpair.2).length)
    (Function.update (Function.update (Function.update st 1 ((0 : ℝ) :: w)) 9 (1 :: st 9)) 11
      (evalLin cs f :: st 11)) (by simp)
  have pre : Exec (.seq unpairBlk (.seq (.ops [.copy 1 2, .pop 1, .copy 1 3, .pop 1, .copy 2 1,
      .copy 3 1, .pop 2, .pop 3]) (.seq unpairBlk
    (.ops [.copy 1 2, .pop 1, .sub 1 2 11, .pop 1, .pop 2, .push 9 1, .push 12 0])))) st _ :=
    execSeq (unpairSpec h) (execSeq (execOps (by simp [okOps, okOp, applyOp, put]))
      (execSeq (unpairSpec (n := f.unpair.1) (w := ((f.unpair.2 : ℕ) : ℝ) :: w)
          (by simp [applyOps, applyOp, put, hd]))
        (execOps (by simp [okOps, okOp, applyOp, put]))))
  have post := execOps (s := Function.update (Function.update (Function.update
      (Function.update (Function.update (Function.update st 1 ((0 : ℝ) :: w)) 9 (1 :: st 9)) 11
      (evalLin cs f :: st 11)) 0
      ((cs.take (decList f.unpair.2).length).reverse.reverse ++
        cs.drop (decList f.unpair.2).length)) 10 (st 10)) 12 ((0 : ℝ) :: st 12))
    (l := [.pop 12, .pop 9, .pop 1]) (by simp [okOps, okOp, applyOp])
  have e1 : applyOps (Function.update (applyOps (Function.update st 1
      (((f.unpair.2 : ℕ) : ℝ) :: ((f.unpair.1 : ℕ) : ℝ) :: w)) [.copy 1 2, .pop 1, .copy 1 3,
      .pop 1, .copy 2 1, .copy 3 1, .pop 2, .pop 3]) 1
      (((f.unpair.1.unpair.2 : ℕ) : ℝ) :: ((f.unpair.1.unpair.1 : ℕ) : ℝ) ::
        ((f.unpair.2 : ℕ) : ℝ) :: w))
      [.copy 1 2, .pop 1, .sub 1 2 11, .pop 1, .pop 2, .push 9 1, .push 12 0] =
      linSt st w (st 11) [] cs (decList f.unpair.2)
        (((f.unpair.1.unpair.1 : ℕ) : ℝ) - ((f.unpair.1.unpair.2 : ℕ) : ℝ)) := by
    funext j
    simp [applyOps, applyOp, put, hd, linSt, Function.update_apply, encList_decList]
    split_ifs <;> simp_all
  have e2 : linSt st w (st 11) ([] ++ cs.take (decList f.unpair.2).length)
      (cs.drop (decList f.unpair.2).length) []
      (((f.unpair.1.unpair.1 : ℕ) : ℝ) - ((f.unpair.1.unpair.2 : ℕ) : ℝ) +
        evalLinCoeffs cs (decList f.unpair.2)) =
      Function.update (Function.update (Function.update (Function.update (Function.update
        (Function.update st 1 ((0 : ℝ) :: w)) 9 (1 :: st 9)) 11 (evalLin cs f :: st 11)) 0
        (cs.drop (decList f.unpair.2).length)) 10
        ((cs.take (decList f.unpair.2).length).reverse ++ st 10)) 12
        ((((cs.take (decList f.unpair.2).length).reverse.length : ℕ) : ℝ) :: st 12) := by
    funext j
    simp [linSt, Function.update_apply, encNil_cast, evalLin]
    split_ifs <;> simp_all
  refine (execSeq (pre.congr e1) (execSeq (hloop.congr e2) (execSeq hpour post))).congr ?_
  funext j
  simp [applyOps, applyOp, Function.update_apply]
  split_ifs <;> simp_all

def revStep : ℕ × ℕ → ℕ × ℕ
  | (0, acc) => (0, acc)
  | (m + 1, acc) => (m.unpair.2, Nat.pair m.unpair.1 acc + 1)

def revF (n : ℕ) : ℕ := (revStep^[n] (n, 0)).2

theorem revStep_iter : ∀ (l m : List ℕ) (j : ℕ), l.length ≤ j →
    revStep^[j] (encList l, encList m) = (0, encList (l.reverse ++ m)) := by
  intro l
  induction l with
  | nil =>
    intro m j _
    exact Function.iterate_fixed (by simp [encList, revStep]) j
  | cons x l ih =>
    intro m j hj
    obtain ⟨j, rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by simp at hj; omega⟩
    have e : revStep (encList (x :: l), encList m) = (encList l, encList (x :: m)) := by
      simp [encList, revStep]
    rw [Function.iterate_succ_apply, e, ih (x :: m) j (by simpa using hj)]
    simp

theorem decList_length_le : ∀ n, (decList n).length ≤ n
  | 0 => by simp [decList]
  | n+1 => by
    have : n.unpair.2 < n + 1 := Nat.lt_succ_of_le (Nat.unpair_right_le n)
    have h1 := decList_length_le n.unpair.2
    have h2 := Nat.unpair_right_le n
    rw [decList, List.length_cons]
    omega

theorem revF_eq (n : ℕ) : revF n = encList (decList n).reverse := by
  have h := revStep_iter (decList n) [] n (decList_length_le n)
  rw [encList_decList] at h
  have e : encList [] = 0 := rfl
  rw [e] at h
  simp [revF, h]

theorem revPrim : Nat.Primrec revF := by
  rw [← Primrec.nat_iff]
  have hstep : Primrec₂ (fun (_ : ℕ) (p : ℕ × ℕ) => revStep p) := by
    have h1 : Primrec (fun a : ℕ × (ℕ × ℕ) =>
        (Nat.casesOn a.2.1 (0, a.2.2)
          (fun m => (m.unpair.2, Nat.pair m.unpair.1 a.2.2 + 1)) : ℕ × ℕ)) :=
      Primrec.nat_casesOn (Primrec.fst.comp Primrec.snd)
        (Primrec.pair (Primrec.const 0) (Primrec.snd.comp Primrec.snd))
        (Primrec.pair (Primrec.snd.comp (Primrec.unpair.comp Primrec.snd))
          (Primrec.succ.comp (Primrec₂.natPair.comp
            (Primrec.fst.comp (Primrec.unpair.comp Primrec.snd))
            (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))))).to₂
    refine h1.of_eq ?_
    rintro ⟨a, _ | m, acc⟩ <;> rfl
  exact Primrec.snd.comp
    (Primrec.nat_iterate Primrec.id (Primrec.pair Primrec.id (Primrec.const 0)) hstep)

noncomputable def revBlk : Block := (compile revPrim).choose

theorem revSpec {st : Stacks} {q : ℕ} {w : List ℝ} (h : st 1 = (q : ℝ) :: w) :
    Exec revBlk st (Function.update st 1 (((encList (decList q).reverse : ℕ) : ℝ) :: w)) := by
  have := (compile revPrim).choose_spec st _ w h
  rwa [revF_eq] at this

noncomputable def bitOf (cs : List ℝ) (f : ℕ) : ℕ := if evalLin cs f ≤ 0 then 1 else 0

noncomputable def qbBody : Block :=
  .seq (.seq (.ops [.copy 1 1]) (.seq hdBlk (.seq linBlk (.seq tlBlk
      (.ops [.copy 1 2, .pop 1, .copy 1 3, .pop 1, .push 4 0])))))
    (.seq (.cond 11 4 (.ops [.push 1 1]) (.ops [.push 1 0]))
      (.seq (.ops [.copy 3 1, .pop 3, .pop 4, .pop 11]) (.seq pairBlk
        (.ops [.push 3 1, .add 1 3 3, .pop 1, .copy 3 1, .pop 3, .pop 3, .copy 2 1, .pop 2]))))

noncomputable def qbSt (st : Stacks) (w : List ℝ) (fs bs : List ℕ) : Stacks :=
  Function.update (Function.update st 1
    (((encList fs : ℕ) : ℝ) :: ((encList bs : ℕ) : ℝ) :: w)) 9 (1 :: st 9)

noncomputable def qbMid (st : Stacks) (w : List ℝ) (fs bs : List ℕ) (v : ℝ) : Stacks :=
  Function.update (Function.update (Function.update (Function.update (Function.update
    (Function.update st 1 w) 9 (1 :: st 9)) 2 (((encList fs : ℕ) : ℝ) :: st 2))
    3 (((encList bs : ℕ) : ℝ) :: st 3)) 4 ((0 : ℝ) :: st 4)) 11 (v :: st 11)

theorem qbStep {st : Stacks} {w cs : List ℝ} (h0 : st 0 = cs) (f : ℕ) (fs bs : List ℕ)
    (hl : linCoeffLen f ≤ cs.length) :
    Exec qbBody (qbSt st w (f :: fs) bs) (qbSt st w fs (bitOf cs f :: bs)) := by
  have a1 : Exec (.seq (.ops [.copy 1 1]) (.seq hdBlk (.seq linBlk (.seq tlBlk
      (.ops [.copy 1 2, .pop 1, .copy 1 3, .pop 1, .push 4 0])))))
      (qbSt st w (f :: fs) bs) _ :=
    execSeq (execOps (by simp [okOps, okOp, qbSt]))
      (execSeq (hdSpec (p := f) (ps := fs)
          (w := ((encList (f :: fs) : ℕ) : ℝ) :: ((encList bs : ℕ) : ℝ) :: w)
          (by simp [applyOps, applyOp, put, hd, qbSt]))
        (execSeq (linSpec (f := f) (cs := cs)
            (w := ((encList (f :: fs) : ℕ) : ℝ) :: ((encList bs : ℕ) : ℝ) :: w) (by simp)
            (by simp [applyOps, applyOp, put, qbSt, h0]) hl)
          (execSeq (tlSpec (p := f) (ps := fs) (w := ((encList bs : ℕ) : ℝ) :: w) (by simp))
            (execOps (by simp [okOps, okOp, applyOp, put])))))
  have a1' : Exec (.seq (.ops [.copy 1 1]) (.seq hdBlk (.seq linBlk (.seq tlBlk
      (.ops [.copy 1 2, .pop 1, .copy 1 3, .pop 1, .push 4 0])))))
      (qbSt st w (f :: fs) bs) (qbMid st w fs bs (evalLin cs f)) := by
    refine a1.congr ?_
    funext j
    simp [applyOps, applyOp, put, hd, qbSt, qbMid, Function.update_apply]
    split_ifs <;> simp_all
  have a2 : Exec (.cond 11 4 (.ops [.push 1 1]) (.ops [.push 1 0]))
      (qbMid st w fs bs (evalLin cs f))
      (Function.update (qbMid st w fs bs (evalLin cs f)) 1 ((bitOf cs f : ℝ) :: w)) := by
    refine execCond (x := evalLin cs f) (y := 0) (by simp [qbMid]) (by simp [qbMid])
      (fun hle => ?_) (fun hle => ?_)
    · refine (execOps (by simp [okOps, okOp])).congr ?_
      funext j
      simp [applyOps, applyOp, put, qbMid, Function.update_apply, bitOf, hle]
    · refine (execOps (by simp [okOps, okOp])).congr ?_
      funext j
      simp [applyOps, applyOp, put, qbMid, Function.update_apply, bitOf, hle]
  have a3 : Exec (.seq (.ops [.copy 3 1, .pop 3, .pop 4, .pop 11]) (.seq pairBlk
        (.ops [.push 3 1, .add 1 3 3, .pop 1, .copy 3 1, .pop 3, .pop 3, .copy 2 1, .pop 2])))
      (Function.update (qbMid st w fs bs (evalLin cs f)) 1 ((bitOf cs f : ℝ) :: w)) _ :=
    execSeq (execOps (by simp [okOps, okOp, applyOp, put, qbMid]))
      (execSeq (pairSpec (a := bitOf cs f) (b := encList bs) (w := w)
          (by simp [applyOps, applyOp, put, hd, qbMid]))
        (execOps (by simp [okOps, okOp, applyOps, applyOp, put, qbMid])))
  refine (execSeq a1' (execSeq a2 a3)).congr ?_
  funext j
  simp [applyOps, applyOp, put, hd, qbSt, qbMid, Function.update_apply]
  split_ifs <;> simp_all [encList]

theorem qbLoop {st : Stacks} {w cs : List ℝ} (h0 : st 0 = cs) : ∀ (fs bs : List ℕ),
    (∀ f ∈ fs, linCoeffLen f ≤ cs.length) →
    Exec (.loop 9 1 qbBody) (qbSt st w fs bs)
      (qbSt st w [] ((fs.reverse.map (bitOf cs)) ++ bs)) := by
  intro fs
  induction fs with
  | nil =>
    intro bs _
    simp only [List.reverse_nil, List.map_nil, List.nil_append]
    exact execLoopStop (x := 1) (y := 0) (by simp [qbSt]) (by simp [qbSt, encNil_cast])
      (by norm_num)
  | cons f fs ih =>
    intro bs hl
    exact execLoopStep (x := 1) (y := ((encList (f :: fs) : ℕ) : ℝ)) (by simp [qbSt])
      (by simp [qbSt]) (encCons_pos f fs) (qbStep h0 f fs bs (hl f (by simp)))
      ((ih (bitOf cs f :: bs) (fun g hg => hl g (by simp [hg]))).congr (by simp))

noncomputable def qbBlk : Block :=
  .seq revBlk (.seq (.ops [.copy 1 2, .pop 1, .push 1 0, .copy 2 1, .pop 2, .push 9 1])
    (.seq (.loop 9 1 qbBody) (.ops [.pop 1, .pop 9])))

theorem qbSpec {st : Stacks} {q : ℕ} {w cs : List ℝ} (h : st 1 = (q : ℝ) :: w)
    (h0 : st 0 = cs) (hl : ∀ f ∈ decList q, linCoeffLen f ≤ cs.length) :
    Exec qbBlk st (Function.update st 1 ((evalQueryBits cs q : ℝ) :: w)) := by
  have hloop := qbLoop (st := st) (w := w) h0 (decList q).reverse []
    (fun f hf => hl f (by simpa using hf))
  have s2 : Exec (.ops [.copy 1 2, .pop 1, .push 1 0, .copy 2 1, .pop 2, .push 9 1])
      (Function.update st 1 (((encList (decList q).reverse : ℕ) : ℝ) :: w))
      (qbSt st w (decList q).reverse []) := by
    refine (execOps (by simp [okOps, okOp, applyOp, put])).congr ?_
    funext j
    simp [applyOps, applyOp, put, hd, qbSt, Function.update_apply, encNil_cast]
    split_ifs <;> simp_all
  have s4 := execOps (s := qbSt st w [] (((decList q).reverse.reverse.map (bitOf cs)) ++ []))
    (l := [.pop 1, .pop 9]) (by simp [okOps, okOp, applyOp, qbSt])
  refine (execSeq (revSpec h) (execSeq s2 (execSeq hloop s4))).congr ?_
  funext j
  simp [applyOps, applyOp, qbSt, Function.update_apply, evalQueryBits]
  split_ifs <;> simp_all
  rfl

noncomputable def affBlk : Block :=
  .seq unpairBlk (.seq linBlk
    (.ops [.push 2 1, .add 1 2 2, .div 11 2 10, .pop 2, .pop 2, .pop 11, .pop 1]))

theorem affSpec {st : Stacks} {a : ℕ} {w cs : List ℝ} (h : st 1 = (a : ℝ) :: w)
    (h0 : st 0 = cs) (hl : affCoeffLen a ≤ cs.length) :
    Exec affBlk st
      (Function.update (Function.update st 1 w) 10 (evalAff cs a :: st 10)) := by
  have hpos : ((a.unpair.1 : ℝ) + 1) ≠ 0 := by positivity
  have main : Exec affBlk st _ :=
    execSeq (unpairSpec h) (execSeq (linSpec (f := a.unpair.2) (cs := cs)
        (w := ((a.unpair.1 : ℕ) : ℝ) :: w) (by simp) (by simp [h0]) hl)
      (execOps (by simp [okOps, okOp, applyOp, put, hd, hpos])))
  refine main.congr ?_
  funext j
  simp [applyOps, applyOp, put, hd, Function.update_apply, evalAff]
  split_ifs <;> simp_all

noncomputable def tileBlk : Block :=
  .seq unpairBlk (.seq (.ops [.copy 1 2, .pop 1, .copy 1 10, .pop 1, .copy 2 1, .pop 2])
    (.seq unpairBlk (.seq (.ops [.copy 1 2, .pop 1, .copy 1 3, .pop 1, .copy 2 1, .copy 3 1, .pop 2, .pop 3]) (.seq affBlk (.seq unpairBlk (.seq (.ops [.copy 1 2, .pop 1, .copy 1 3, .pop 1, .copy 2 1, .copy 3 1, .pop 2, .pop 3])
      (.seq affBlk affBlk)))))))

theorem tileSpec {st : Stacks} {t : ℕ} {w cs : List ℝ} (h : st 1 = (t : ℝ) :: w)
    (h0 : st 0 = cs) (hx : affCoeffLen t.unpair.2.unpair.1 ≤ cs.length)
    (hy : affCoeffLen t.unpair.2.unpair.2.unpair.1 ≤ cs.length)
    (hs : affCoeffLen t.unpair.2.unpair.2.unpair.2 ≤ cs.length) :
    Exec tileBlk st
      (Function.update (Function.update st 1 w) 10
        ((decTile cs t).side :: (decTile cs t).y :: (decTile cs t).x ::
          ((decTile cs t).group : ℝ) :: st 10)) := by
  have main : Exec tileBlk st _ :=
    execSeq (unpairSpec h)
      (execSeq (execOps (by simp [okOps, okOp, applyOp, put]))
        (execSeq (unpairSpec (n := t.unpair.2) (w := w) (by simp [applyOps, applyOp, put, hd]))
          (execSeq (execOps (by simp [okOps, okOp, applyOp, put]))
            (execSeq (affSpec (a := t.unpair.2.unpair.1) (cs := cs)
                (w := ((t.unpair.2.unpair.2 : ℕ) : ℝ) :: w)
                (by simp [applyOps, applyOp, put, hd]) (by simp [applyOps, applyOp, put, h0]) hx)
              (execSeq (unpairSpec (n := t.unpair.2.unpair.2) (w := w) (by simp))
                (execSeq (execOps (by simp [okOps, okOp, applyOp, put]))
                  (execSeq (affSpec (a := t.unpair.2.unpair.2.unpair.1) (cs := cs)
                      (w := ((t.unpair.2.unpair.2.unpair.2 : ℕ) : ℝ) :: w)
                      (by simp [applyOps, applyOp, put, hd])
                      (by simp [applyOps, applyOp, put, h0]) hy)
                    (affSpec (a := t.unpair.2.unpair.2.unpair.2) (cs := cs) (w := w)
                      (by simp) (by simp [applyOps, applyOp, put, h0]) hs))))))))
  refine main.congr ?_
  funext j
  simp [applyOps, applyOp, put, hd, Function.update_apply, decTile]
  split_ifs <;> simp_all

noncomputable def outBody : Block :=
  .seq (.ops [.copy 1 1]) (.seq hdBlk (.seq tileBlk (.seq
    (.ops [.push 2 4, .add 12 2 2, .pop 12, .copy 2 12, .pop 2, .pop 2]) tlBlk)))

noncomputable def outSt (st : Stacks) (w : List ℝ) (ts : List ℕ) (acc : List ℝ) : Stacks :=
  Function.update (Function.update (Function.update (Function.update st
    1 (((encList ts : ℕ) : ℝ) :: w)) 9 (1 :: st 9)) 10 (acc ++ st 10))
    12 ((acc.length : ℝ) :: st 12)

def tileOK (n t : ℕ) : Prop :=
  affCoeffLen t.unpair.2.unpair.1 ≤ n ∧
  affCoeffLen t.unpair.2.unpair.2.unpair.1 ≤ n ∧
  affCoeffLen t.unpair.2.unpair.2.unpair.2 ≤ n

theorem outLoop {st : Stacks} {w cs : List ℝ} (h0 : st 0 = cs) :
    ∀ (ts : List ℕ) (acc : List ℝ), (∀ t ∈ ts, tileOK cs.length t) →
    Exec (.loop 9 1 outBody) (outSt st w ts acc)
      (outSt st w [] ((output (ts.map (decTile cs))).reverse ++ acc)) := by
  intro ts
  induction ts with
  | nil =>
    intro acc _
    simp only [List.map_nil, output, List.flatMap_nil, List.reverse_nil, List.nil_append]
    exact execLoopStop (x := 1) (y := 0) (by simp [outSt]) (by simp [outSt, encNil_cast])
      (by norm_num)
  | cons t ts ih =>
    intro acc hl
    obtain ⟨hx, hy, hs⟩ := hl t (by simp)
    refine execLoopStep (x := 1) (y := ((encList (t :: ts) : ℕ) : ℝ)) (by simp [outSt])
      (by simp [outSt]) (encCons_pos t ts) ?_
      ((ih ((decTile cs t).side :: (decTile cs t).y :: (decTile cs t).x ::
          ((decTile cs t).group : ℝ) :: acc) (fun g hg => hl g (by simp [hg]))).congr
        (by simp [output]))
    have body : Exec outBody (outSt st w (t :: ts) acc) _ :=
      execSeq (execOps (by simp [okOps, okOp, outSt]))
        (execSeq (hdSpec (p := t) (ps := ts) (w := ((encList (t :: ts) : ℕ) : ℝ) :: w)
            (by simp [applyOps, applyOp, put, hd, outSt]))
          (execSeq (tileSpec (t := t) (cs := cs) (w := ((encList (t :: ts) : ℕ) : ℝ) :: w)
              (by simp) (by simp [applyOps, applyOp, put, outSt, h0]) hx hy hs)
            (execSeq (execOps (by simp [okOps, okOp, applyOps, applyOp, put, outSt]))
              (tlSpec (p := t) (ps := ts) (w := w)
                (by simp [applyOps, applyOp, put, hd, outSt])))))
    refine body.congr ?_
    funext j
    simp [applyOps, applyOp, put, hd, outSt, Function.update_apply]
    split_ifs <;> simp_all
    ring

def dropBody : Block := .ops [.pop 0, .sub 1 9 2, .pop 1, .copy 2 1, .pop 2]

theorem dropLoop {l w o : List ℝ} : ∀ (xs : List ℝ) (st : Stacks), st 9 = 1 :: o →
    Exec (.loop 9 1 dropBody)
      (Function.update (Function.update st 0 (xs ++ l)) 1 ((xs.length : ℝ) :: w))
      (Function.update (Function.update st 0 l) 1 ((0 : ℝ) :: w)) := by
  intro xs
  induction xs with
  | nil =>
    intro st h9
    simp only [List.length_nil, Nat.cast_zero, List.nil_append]
    exact execLoopStop (x := 1) (y := 0) (by simp [h9]) (by simp) (by norm_num)
  | cons x xs ih =>
    intro st h9
    refine execLoopStep (x := 1) (y := ((xs.length + 1 : ℕ) : ℝ)) (by simp [h9]) (by simp)
      (by push_cast; linarith [(Nat.cast_nonneg xs.length : (0:ℝ) ≤ xs.length)]) ?_
      (ih st h9)
    refine (execOps (by simp [okOps, okOp, applyOp, put, h9])).congr ?_
    funext j
    simp [applyOps, applyOp, put, hd, h9, Function.update_apply]
    split_ifs <;> simp_all

def flagF (vc : ℕ → ℕ) (p : ℕ) : ℕ :=
  (vc (Nat.pair p.unpair.1.unpair.1 (Nat.pair p.unpair.1.unpair.2.unpair.1
    (Nat.pair p.unpair.1.unpair.2.unpair.2 p.unpair.2))) - 1) +
  (1 - vc (Nat.pair p.unpair.1.unpair.1 (Nat.pair p.unpair.1.unpair.2.unpair.1
    (Nat.pair p.unpair.1.unpair.2.unpair.2 p.unpair.2))))

theorem flagPrim {vc : ℕ → ℕ} (hVC : Nat.Primrec vc) : Nat.Primrec (flagF vc) := by
  rw [← Primrec.nat_iff] at hVC ⊢
  have hH : Primrec (fun p : ℕ => Nat.pair p.unpair.1.unpair.1
      (Nat.pair p.unpair.1.unpair.2.unpair.1
        (Nat.pair p.unpair.1.unpair.2.unpair.2 p.unpair.2))) :=
    Primrec₂.natPair.comp (Primrec.fst.comp (Primrec.unpair.comp (Primrec.fst.comp Primrec.unpair)))
      (Primrec₂.natPair.comp
        (Primrec.fst.comp (Primrec.unpair.comp (Primrec.snd.comp
          (Primrec.unpair.comp (Primrec.fst.comp Primrec.unpair)))))
        (Primrec₂.natPair.comp
          (Primrec.snd.comp (Primrec.unpair.comp (Primrec.snd.comp
            (Primrec.unpair.comp (Primrec.fst.comp Primrec.unpair)))))
          (Primrec.snd.comp Primrec.unpair)))
  exact Primrec.nat_add.comp (Primrec.nat_sub.comp (hVC.comp hH) (Primrec.const 1))
    (Primrec.nat_sub.comp (Primrec.const 1) (hVC.comp hH))

def nextF (x : ℕ) : ℕ :=
  Nat.pair x.unpair.1 (Nat.pair x.unpair.2.unpair.1 (x.unpair.2.unpair.2 + 1))

theorem nextPrim : Nat.Primrec nextF := by
  rw [← Primrec.nat_iff]
  exact Primrec₂.natPair.comp (Primrec.fst.comp Primrec.unpair)
    (Primrec₂.natPair.comp (Primrec.fst.comp (Primrec.unpair.comp (Primrec.snd.comp Primrec.unpair)))
      (Primrec.succ.comp (Primrec.snd.comp (Primrec.unpair.comp
        (Primrec.snd.comp Primrec.unpair)))))

def cntF (x : ℕ) : ℕ := 4 * x.unpair.2.unpair.1

theorem cntPrim : Nat.Primrec cntF := by
  rw [← Primrec.nat_iff]
  exact Primrec.nat_mul.comp (Primrec.const 4)
    (Primrec.fst.comp (Primrec.unpair.comp (Primrec.snd.comp Primrec.unpair)))

noncomputable def flagBlk (bMQ bFL : Block) : Block :=
  .seq (.ops [.copy 1 1, .copy 1 1]) (.seq bMQ (.seq qbBlk (.seq pairBlk bFL)))

theorem flagSpec {bMQ bFL : Block} {mq FL : ℕ → ℕ}
    (hMQ : ∀ (st : Stacks) (n : ℕ) (w : List ℝ), st 1 = (n:ℝ) :: w →
      Exec bMQ st (Function.update st 1 (((mq n : ℕ) : ℝ) :: w)))
    (hFL : ∀ (st : Stacks) (n : ℕ) (w : List ℝ), st 1 = (n:ℝ) :: w →
      Exec bFL st (Function.update st 1 (((FL n : ℕ) : ℝ) :: w)))
    {st : Stacks} {x : ℕ} {w cs : List ℝ} (h : st 1 = (x : ℝ) :: w) (h0 : st 0 = cs)
    (hl : ∀ f ∈ decList (mq x), linCoeffLen f ≤ cs.length) :
    Exec (flagBlk bMQ bFL) st (Function.update st 1
      (((FL (Nat.pair x (evalQueryBits cs (mq x))) : ℕ) : ℝ) :: (x : ℝ) :: w)) := by
  have main : Exec (flagBlk bMQ bFL) st _ :=
    execSeq (execOps (by simp [okOps, okOp, applyOp, put, h]))
      (execSeq (hMQ _ x ((x : ℝ) :: (x : ℝ) :: w) (by simp [applyOps, applyOp, put, hd, h]))
        (execSeq (qbSpec (q := mq x) (cs := cs) (w := (x : ℝ) :: (x : ℝ) :: w) (by simp)
            (by simp [applyOps, applyOp, put, h0]) hl)
          (execSeq (pairSpec (a := x) (b := evalQueryBits cs (mq x)) (w := (x : ℝ) :: w)
              (by simp))
            (hFL _ (Nat.pair x (evalQueryBits cs (mq x))) ((x : ℝ) :: w) (by simp)))))
  refine main.congr ?_
  funext j
  simp [applyOps, applyOp, put, hd, Function.update_apply]
  split_ifs <;> simp_all

noncomputable def srSt (st : Stacks) (w : List ℝ) (X V : ℕ → ℕ) (c : ℕ) : Stacks :=
  Function.update (Function.update st 1 ((V c : ℝ) :: (X c : ℝ) :: w)) 9 (1 :: st 9)

theorem searchLoop {bNX bF : Block} {X V : ℕ → ℕ} {cs : List ℝ}
    (hNX : ∀ (st : Stacks) (c : ℕ) (w : List ℝ), st 1 = (X c : ℝ) :: w →
      Exec bNX st (Function.update st 1 ((X (c + 1) : ℝ) :: w)))
    (hF : ∀ (st : Stacks) (c : ℕ) (w : List ℝ), st 1 = (X c : ℝ) :: w → st 0 = cs →
      Exec bF st (Function.update st 1 ((V c : ℝ) :: (X c : ℝ) :: w)))
    {st : Stacks} {w : List ℝ} (h0 : st 0 = cs) (cstar : ℕ)
    (hlt : ∀ c < cstar, 1 ≤ V c) (hz : V cstar = 0) :
    ∀ d c, c + d = cstar →
      Exec (.loop 9 1 (.seq (.ops [.pop 1]) (.seq bNX bF)))
        (srSt st w X V c) (srSt st w X V cstar) := by
  intro d
  induction d with
  | zero =>
    intro c hc
    obtain rfl : c = cstar := by omega
    exact execLoopStop (x := 1) (y := (V c : ℝ)) (by simp [srSt]) (by simp [srSt])
      (by simp [hz])
  | succ d ih =>
    intro c hc
    have hv : 1 ≤ V c := hlt c (by omega)
    refine execLoopStep (x := 1) (y := (V c : ℝ)) (by simp [srSt]) (by simp [srSt])
      (by exact_mod_cast hv) ?_ (ih (c + 1) (by omega))
    have body : Exec (.seq (.ops [.pop 1]) (.seq bNX bF)) (srSt st w X V c) _ :=
      execSeq (execOps (by simp [okOps, okOp, srSt]))
        (execSeq (hNX _ c w (by simp [applyOps, applyOp, srSt]))
          (hF _ (c + 1) w (by simp) (by simp [applyOps, applyOp, srSt, h0])))
    refine body.congr ?_
    funext j
    simp [applyOps, applyOp, srSt, Function.update_apply]
    split_ifs <;> simp_all

theorem csLen (rs : List Rect) :
    (rs.flatMap (fun r => [r.left, r.bottom, r.right, r.top])).length = 4 * rs.length := by
  induction rs with
  | nil => simp
  | cons r rs ih => simp [List.flatMap_cons, ih]; omega

theorem Exec.congrL {b s s' t} (h : Exec b s t) (e : s = s') : Exec b s' t := e ▸ h

noncomputable def mainBlk (bMQ bFL bNX bEO bCnt : Block) : Block :=
  .seq (.seq (.ops [.copy 0 1, .pop 0, .copy 0 1, .pop 0, .push 1 0]) (.seq pairBlk
      (.seq pairBlk (.seq (flagBlk bMQ bFL) (.ops [.push 9 1])))))
    (.seq (.loop 9 1 (.seq (.ops [.pop 1]) (.seq bNX (flagBlk bMQ bFL))))
      (.seq (.seq (.ops [.pop 1, .pop 9, .copy 1 1]) (.seq bEO (.ops [.push 9 1, .push 12 0])))
        (.seq (.loop 9 1 outBody)
          (.seq (.seq (.ops [.pop 1]) bCnt)
            (.seq (.loop 9 1 dropBody) (.loop 9 12 pourBody))))))

set_option maxHeartbeats 2000000 in
theorem mainExec {bMQ bFL bNX bEO bCnt : Block} {mq vc eo : ℕ → ℕ}
    (hbMQ : ∀ (st : Stacks) (n : ℕ) (w : List ℝ), st 1 = (n:ℝ) :: w →
      Exec bMQ st (Function.update st 1 (((mq n : ℕ) : ℝ) :: w)))
    (hbFL : ∀ (st : Stacks) (n : ℕ) (w : List ℝ), st 1 = (n:ℝ) :: w →
      Exec bFL st (Function.update st 1 (((flagF vc n : ℕ) : ℝ) :: w)))
    (hbNX : ∀ (st : Stacks) (n : ℕ) (w : List ℝ), st 1 = (n:ℝ) :: w →
      Exec bNX st (Function.update st 1 (((nextF n : ℕ) : ℝ) :: w)))
    (hbEO : ∀ (st : Stacks) (n : ℕ) (w : List ℝ), st 1 = (n:ℝ) :: w →
      Exec bEO st (Function.update st 1 (((eo n : ℕ) : ℝ) :: w)))
    (hbCnt : ∀ (st : Stacks) (n : ℕ) (w : List ℝ), st 1 = (n:ℝ) :: w →
      Exec bCnt st (Function.update st 1 (((cntF n : ℕ) : ℝ) :: w)))
    (k m : ℕ) (cs : List ℝ) (hcs : cs.length = 4 * m)
    (hLen : ∀ code f, f ∈ decList (mq (Nat.pair k (Nat.pair m code))) → linCoeffLen f ≤ 4 * m)
    (hOutLen : ∀ code t, t ∈ decList (eo (Nat.pair k (Nat.pair m code))) → tileOK (4 * m) t)
    (cstar : ℕ)
    (hlt : ∀ c < cstar, vc (Nat.pair k (Nat.pair m (Nat.pair c
      (evalQueryBits cs (mq (Nat.pair k (Nat.pair m c))))))) ≠ 1)
    (hz : vc (Nat.pair k (Nat.pair m (Nat.pair cstar
      (evalQueryBits cs (mq (Nat.pair k (Nat.pair m cstar))))))) = 1) :
    ∃ F : Stacks, Exec (mainBlk bMQ bFL bNX bEO bCnt)
      (Function.update (fun _ => []) 0 ((k : ℝ) :: (m : ℝ) :: cs)) F ∧
      F 0 = output ((decList (eo (Nat.pair k (Nat.pair m cstar)))).map (decTile cs)) := by
  obtain ⟨X, hX⟩ : ∃ X : ℕ → ℕ, ∀ c, X c = Nat.pair k (Nat.pair m c) := ⟨_, fun _ => rfl⟩
  obtain ⟨V, hV⟩ : ∃ V : ℕ → ℕ, ∀ c, V c =
      flagF vc (Nat.pair (X c) (evalQueryBits cs (mq (X c)))) := ⟨_, fun _ => rfl⟩
  obtain ⟨B, hB⟩ : ∃ B : Stacks, B = Function.update (fun _ => []) 0 cs := ⟨_, rfl⟩
  obtain ⟨O, hO⟩ : ∃ O : List ℝ,
      O = (output ((decList (eo (X cstar))).map (decTile cs))).reverse := ⟨_, rfl⟩
  have hB0 : B 0 = cs := by simp [hB]
  have hVeq : ∀ c, V c = (vc (Nat.pair k (Nat.pair m (Nat.pair c
      (evalQueryBits cs (mq (Nat.pair k (Nat.pair m c))))))) - 1) +
      (1 - vc (Nat.pair k (Nat.pair m (Nat.pair c
      (evalQueryBits cs (mq (Nat.pair k (Nat.pair m c)))))))) := by
    intro c
    rw [hV, hX]
    simp [flagF]
  have hNX' : ∀ (st : Stacks) (c : ℕ) (w : List ℝ), st 1 = (X c : ℝ) :: w →
      Exec bNX st (Function.update st 1 ((X (c + 1) : ℝ) :: w)) := by
    intro st c w h
    have e : X (c + 1) = nextF (X c) := by simp [hX, nextF]
    rw [e]
    exact hbNX st (X c) w h
  have hF' : ∀ (st : Stacks) (c : ℕ) (w : List ℝ), st 1 = (X c : ℝ) :: w → st 0 = cs →
      Exec (flagBlk bMQ bFL) st (Function.update st 1 ((V c : ℝ) :: (X c : ℝ) :: w)) := by
    intro st c w h h0
    have hl1 : ∀ f ∈ decList (mq (X c)), linCoeffLen f ≤ cs.length := by
      intro f hf
      rw [hcs]
      rw [hX] at hf
      exact hLen c f hf
    rw [hV]
    exact flagSpec (mq := mq) (FL := flagF vc) hbMQ hbFL h h0 hl1
  have hlt' : ∀ c < cstar, 1 ≤ V c := by
    intro c hc
    have := hlt c hc
    rw [hVeq]
    omega
  have hz' : V cstar = 0 := by rw [hVeq, hz]
  have L := searchLoop (X := X) (V := V) (cs := cs) hNX' hF' (st := B) (w := []) hB0 cstar
    hlt' hz' cstar 0 (Nat.zero_add cstar)
  have p1 : Exec (.seq (.ops [.copy 0 1, .pop 0, .copy 0 1, .pop 0, .push 1 0]) (.seq pairBlk
      (.seq pairBlk (.seq (flagBlk bMQ bFL) (.ops [.push 9 1])))))
      (Function.update (fun _ => []) 0 ((k : ℝ) :: (m : ℝ) :: cs)) (srSt B [] X V 0) := by
    have main : Exec (.seq (.ops [.copy 0 1, .pop 0, .copy 0 1, .pop 0, .push 1 0])
        (.seq pairBlk (.seq pairBlk (.seq (flagBlk bMQ bFL) (.ops [.push 9 1])))))
        (Function.update (fun _ => []) 0 ((k : ℝ) :: (m : ℝ) :: cs)) _ :=
      execSeq (execOps (by simp [okOps, okOp, applyOp, put]))
        (execSeq (pairSpec (a := m) (b := 0) (w := [(k : ℝ)])
            (by simp [applyOps, applyOp, put, hd]))
          (execSeq (pairSpec (a := k) (b := Nat.pair m 0) (w := []) (by simp))
            (execSeq (hF' _ 0 [] (by simp [hX]) (by simp [applyOps, applyOp, put, hd]))
              (execOps (by simp [okOps, okOp])))))
    refine main.congr ?_
    funext j
    simp [applyOps, applyOp, put, hd, srSt, hB, Function.update_apply]
    split_ifs <;> simp_all
  have p2 : Exec (.seq (.ops [.pop 1, .pop 9, .copy 1 1])
      (.seq bEO (.ops [.push 9 1, .push 12 0])))
      (srSt B [] X V cstar) (outSt B [(X cstar : ℝ)] (decList (eo (X cstar))) []) := by
    have main : Exec (.seq (.ops [.pop 1, .pop 9, .copy 1 1])
        (.seq bEO (.ops [.push 9 1, .push 12 0]))) (srSt B [] X V cstar) _ :=
      execSeq (execOps (by simp [okOps, okOp, applyOp, srSt]))
        (execSeq (hbEO _ (X cstar) [(X cstar : ℝ)] (by simp [applyOps, applyOp, put, hd, srSt]))
          (execOps (by simp [okOps, okOp])))
    refine main.congr ?_
    funext j
    simp [applyOps, applyOp, put, hd, srSt, outSt, hB, Function.update_apply, encList_decList]
    split_ifs <;> simp_all
  have hok : ∀ t ∈ decList (eo (X cstar)), tileOK cs.length t := by
    intro t ht
    rw [hcs]
    rw [hX] at ht
    exact hOutLen cstar t ht
  have OL := outLoop (st := B) (w := [(X cstar : ℝ)]) hB0 (decList (eo (X cstar))) [] hok
  rw [← hO] at OL
  obtain ⟨D, hD⟩ : ∃ D : Stacks, D = Function.update (Function.update (Function.update B
      9 [1]) 10 O) 12 [(O.length : ℝ)] := ⟨_, rfl⟩
  obtain ⟨P, hP⟩ : ∃ P : Stacks, P = Function.update (Function.update B 9 [1]) 1 [0] :=
    ⟨_, rfl⟩
  have p3 : Exec (.seq (.ops [.pop 1]) bCnt) (outSt B [(X cstar : ℝ)] [] (O ++ []))
      (Function.update (Function.update D 0 (cs ++ [])) 1 [(cs.length : ℝ)]) := by
    have main : Exec (.seq (.ops [.pop 1]) bCnt) (outSt B [(X cstar : ℝ)] [] (O ++ [])) _ :=
      execSeq (execOps (by simp [okOps, okOp, outSt]))
        (hbCnt _ (X cstar) [] (by simp [applyOps, applyOp, outSt]))
    refine main.congr ?_
    funext j
    simp [applyOps, applyOp, outSt, hB, hD, Function.update_apply, cntF, hX, hcs]
    split_ifs <;> first | rfl | omega
  have DL := dropLoop (l := []) (w := []) (o := []) cs D (by simp [hD, hB])
  have PL := (pourLoop (b := []) (c := []) (o := []) O [] P (by simp [hP, hB])).congrL
    (s' := Function.update (Function.update D 0 []) 1 [0]) (by
      funext j
      simp [hD, hP, hB, Function.update_apply]
      split_ifs <;> simp_all)
  refine ⟨_, execSeq p1 (execSeq L (execSeq p2 (execSeq OL (execSeq p3 (execSeq DL PL))))), ?_⟩
  simp [hO, hX]

theorem exists_prog_of_primrec_checker
    (makeQueries : ℕ → ℕ) (hMQ : Nat.Primrec makeQueries)
    (verifyCert : ℕ → ℕ) (hVC : Nat.Primrec verifyCert)
    (extractOutput : ℕ → ℕ) (hEO : Nat.Primrec extractOutput)
    (hLen : ∀ k m code f, f ∈ decList (makeQueries (Nat.pair k (Nat.pair m code))) →
      linCoeffLen f ≤ 4 * m)
    (hOutLen : ∀ k m code t, t ∈ decList (extractOutput (Nat.pair k (Nat.pair m code))) →
      affCoeffLen t.unpair.2.unpair.1 ≤ 4 * m ∧
      affCoeffLen t.unpair.2.unpair.2.unpair.1 ≤ 4 * m ∧
      affCoeffLen t.unpair.2.unpair.2.unpair.2 ≤ 4 * m) :
    ∃ prog : List Op, ∀ (rs : List Rect) (k : ℕ),
      (∃ code : ℕ,
        verifyCert (Nat.pair k (Nat.pair rs.length (Nat.pair code
          (evalQueryBits (rs.flatMap (fun r => [r.left, r.bottom, r.right, r.top]))
            (makeQueries (Nat.pair k (Nat.pair rs.length code))))))) = 1) →
      ∃ (code : ℕ) (fuel : ℕ),
        verifyCert (Nat.pair k (Nat.pair rs.length (Nat.pair code
          (evalQueryBits (rs.flatMap (fun r => [r.left, r.bottom, r.right, r.top]))
            (makeQueries (Nat.pair k (Nat.pair rs.length code))))))) = 1 ∧
        run prog fuel 0 (Function.update (fun _ => []) 0 (input rs k)) =
          some (output ((decList (extractOutput (Nat.pair k (Nat.pair rs.length code)))).map
            (decTile (rs.flatMap (fun r => [r.left, r.bottom, r.right, r.top]))))) := by
  classical
  obtain ⟨bMQ, hbMQ⟩ := compile hMQ
  obtain ⟨bFL, hbFL⟩ := compile (flagPrim hVC)
  obtain ⟨bNX, hbNX⟩ := compile nextPrim
  obtain ⟨bEO, hbEO⟩ := compile hEO
  obtain ⟨bCnt, hbCnt⟩ := compile cntPrim
  refine ⟨(mainBlk bMQ bFL bNX bEO bCnt).code 0 ++ [.halt], fun rs k hex => ?_⟩
  have a1 := @mainExec bMQ bFL bNX bEO bCnt makeQueries verifyCert extractOutput
    hbMQ hbFL hbNX hbEO hbCnt k rs.length
    (rs.flatMap (fun r => [r.left, r.bottom, r.right, r.top])) (csLen rs)
  have a2 := a1 (fun code f hf => hLen k rs.length code f hf)
  have a3 := a2 (fun code t ht => hOutLen k rs.length code t ht)
  have a4 := a3 (Nat.find hex)
  have a5 := a4 (fun c hc => Nat.find_min hex hc)
  have a6 := a5 (Nat.find_spec hex)
  obtain ⟨F, hE, hF0⟩ := a6
  have hAt : AtPC ((mainBlk bMQ bFL bNX bEO bCnt).code 0 ++ [.halt]) 0
      ((mainBlk bMQ bFL bNX bEO bCnt).code 0) := by
    intro i op hi
    rw [Nat.zero_add, List.getElem?_append_left (List.getElem?_eq_some_iff.mp hi).choose]
    exact hi
  obtain ⟨fuel, hfuel⟩ := hE _ 0 hAt 1
  refine ⟨Nat.find hex, fuel, Nat.find_spec hex, ?_⟩
  have hrun : run ((mainBlk bMQ bFL bNX bEO bCnt).code 0 ++ [.halt]) 1
      (0 + (mainBlk bMQ bFL bNX bEO bCnt).size) F = some (F 0) := by
    simp [run]
  have hfin : run ((mainBlk bMQ bFL bNX bEO bCnt).code 0 ++ [.halt]) fuel 0
      (Function.update (fun _ => []) 0 (input rs k)) = some (F 0) := hfuel.trans hrun
  rw [hfin, hF0]

end Mo138136.Part1

namespace Mo138136.Part2
open OMA.S_mo_138136

def rectCoords (rs : List Rect) : List ℝ :=
  rs.flatMap (fun r => [r.left, r.bottom, r.right, r.top])

/-- Combinatorial validity of a tile group assignment `g` and endpoint rankings `rX`, `rY`
on `E = 2 * m + 2 * n` endpoints (`0..2m-1` for input rects, `2m..2m+2n-1` for tiles). -/
def CombValid (m n k : ℕ) (g rX rY : ℕ → ℕ) : Prop :=
  (∀ i < n, g i < k) ∧
  (∀ c < k, ∃ i < n, g i = c) ∧
  (∀ r < m, rX (2 * r) < rX (2 * r + 1) ∧ rY (2 * r) < rY (2 * r + 1)) ∧
  (∀ i < n, rX (2 * m + 2 * i) < rX (2 * m + 2 * i + 1) ∧
            rY (2 * m + 2 * i) < rY (2 * m + 2 * i + 1)) ∧
  (∀ i < n, ∀ j < n, g i ≠ g j →
    rX (2 * m + 2 * i + 1) ≤ rX (2 * m + 2 * j) ∨
    rX (2 * m + 2 * j + 1) ≤ rX (2 * m + 2 * i) ∨
    rY (2 * m + 2 * i + 1) ≤ rY (2 * m + 2 * j) ∨
    rY (2 * m + 2 * j + 1) ≤ rY (2 * m + 2 * i)) ∧
  (∀ a < 2 * m + 2 * n, ∀ b < 2 * m + 2 * n, rX a < rX b →
    (∀ w < 2 * m + 2 * n, ¬(rX a < rX w ∧ rX w < rX b)) →
    ∀ c < 2 * m + 2 * n, ∀ d < 2 * m + 2 * n, rY c < rY d →
      (∀ w < 2 * m + 2 * n, ¬(rY c < rY w ∧ rY w < rY d)) →
      ((∃ r < m, rX (2 * r) ≤ rX a ∧ rX b ≤ rX (2 * r + 1) ∧
                 rY (2 * r) ≤ rY c ∧ rY d ≤ rY (2 * r + 1)) ↔
       (∃ i < n, rX (2 * m + 2 * i) ≤ rX a ∧ rX b ≤ rX (2 * m + 2 * i + 1) ∧
                 rY (2 * m + 2 * i) ≤ rY c ∧ rY d ≤ rY (2 * m + 2 * i + 1))))

/-- Real value of endpoint `u < 2 * m + 2 * n` on axis `ax` (`0` = X, `1` = Y)
given input rectangles `rs` (with `m = rs.length`) and tile coordinate vector `v : Fin (3 * n) → ℝ`
where `v (3*i) = x_i`, `v (3*i+1) = y_i`, `v (3*i+2) = side_i`. -/
def endptVal (rs : List Rect) (_n : ℕ) (v : ℕ → ℝ) (ax u : ℕ) : ℝ :=
  let m := rs.length
  if u < 2 * m then
    let r := u / 2
    let isHi := u % 2
    let idx := 4 * r + (if ax = 0 then (if isHi = 0 then 0 else 2) else (if isHi = 0 then 1 else 3))
    (rectCoords rs).getD idx 0
  else
    let i := (u - 2 * m) / 2
    let isHi := (u - 2 * m) % 2
    let base := if ax = 0 then v (3 * i) else v (3 * i + 1)
    if isHi = 0 then base else base + v (3 * i + 2)

/-- Variable coefficient (`0` or `1`) of variable `j < 3 * n` in endpoint `(ax, u)`. -/
def endptVarCoeff (m ax u j : ℕ) : ℤ :=
  if u < 2 * m then 0
  else
    let i := (u - 2 * m) / 2
    let isHi := (u - 2 * m) % 2
    let baseVar := if ax = 0 then 3 * i else 3 * i + 1
    let sideVar := 3 * i + 2
    (if j = baseVar then 1 else 0) + (if isHi = 1 ∧ j = sideVar then 1 else 0)

/-- Input-coordinate coefficient (`0` or `1`) of input coordinate `t < 4 * m` in endpoint `(ax, u)`. -/
def endptConstCoeff (m ax u t : ℕ) : ℤ :=
  if u < 2 * m then
    let r := u / 2
    let isHi := u % 2
    let idx := 4 * r + (if ax = 0 then (if isHi = 0 then 0 else 2) else (if isHi = 0 then 1 else 3))
    if t = idx then 1 else 0
  else 0

/-- A tile coordinate vector `v` satisfies the exact order constraints of `(rX, rY)`. -/
def SatisfiesOrder (rs : List Rect) (n : ℕ) (rX rY : ℕ → ℕ) (v : ℕ → ℝ) : Prop :=
  let E := 2 * rs.length + 2 * n
  (∀ u < E, ∀ w < E, rX u = rX w → endptVal rs n v 0 u = endptVal rs n v 0 w) ∧
  (∀ u < E, ∀ w < E, rX u < rX w → endptVal rs n v 0 u < endptVal rs n v 0 w) ∧
  (∀ u < E, ∀ w < E, rY u = rY w → endptVal rs n v 1 u = endptVal rs n v 1 w) ∧
  (∀ u < E, ∀ w < E, rY u < rY w → endptVal rs n v 1 u < endptVal rs n v 1 w)

/-- Integer Motzkin UNSAT certificate `(y, z)` for arrangement `(rX, rY)` of size `n` on `rs`.
Here `y ax u w : ℤ` is supported on pairs with `r_ax u = r_ax w`,
and `z ax u w : ℕ` is supported on pairs with `r_ax u < r_ax w`.
The inequality represented by `(ax, u, w)` is `endpt(ax, u) - endpt(ax, w) = 0` (resp. `< 0`). -/
def ValidMotzkinCert (rs : List Rect) (n : ℕ) (rX rY : ℕ → ℕ)
    (y : ℕ → ℕ → ℕ → ℤ) (z : ℕ → ℕ → ℕ → ℕ) : Prop :=
  let m := rs.length
  let E := 2 * m + 2 * n
  let rAx (ax : ℕ) := if ax = 0 then rX else rY
  (∀ ax < 2, ∀ u < E, ∀ w < E, rAx ax u ≠ rAx ax w → y ax u w = 0) ∧
  (∀ ax < 2, ∀ u < E, ∀ w < E, ¬(rAx ax u < rAx ax w) → z ax u w = 0) ∧
  (∀ j < 3 * n,
    ∑ ax ∈ Finset.range 2, ∑ u ∈ Finset.range E, ∑ w ∈ Finset.range E,
      (y ax u w + (z ax u w : ℤ)) * (endptVarCoeff m ax u j - endptVarCoeff m ax w j) = 0) ∧
  let rhs : ℝ :=
    ∑ t ∈ Finset.range (4 * m),
      ((∑ ax ∈ Finset.range 2, ∑ u ∈ Finset.range E, ∑ w ∈ Finset.range E,
        (y ax u w + (z ax u w : ℤ)) * (endptConstCoeff m ax u t - endptConstCoeff m ax w t) : ℤ) : ℝ) *
      (rectCoords rs).getD t 0
  (((∃ ax < 2, ∃ u < E, ∃ w < E, 0 < z ax u w) ∧ 0 ≤ rhs) ∨
   ((∀ ax < 2, ∀ u < E, ∀ w < E, z ax u w = 0) ∧ rhs ≠ 0))

def tilesFromVec (n : ℕ) (g : ℕ → ℕ) (v : ℕ → ℝ) : List Tile :=
  (List.range n).map (fun i => ⟨g i, v (3 * i), v (3 * i + 1), v (3 * i + 2)⟩)

/-! Fourier-Motzkin elimination with values in a rational subspace of the reals -/

section FM

lemma S_mul_mem (S : Submodule ℚ ℝ) (q : ℚ) {x : ℝ} (hx : x ∈ S) : (q : ℝ) * x ∈ S := by
  rw [← Rat.smul_def]; exact S.smul_mem q hx

lemma between_exists (S : Submodule ℚ ℝ) (h1 : (1 : ℝ) ∈ S) {ι : Type} (P N : Finset ι)
    (U L : ι → ℝ) (st : ι → Prop)
    (hU : ∀ p ∈ P, U p ∈ S) (hL : ∀ n ∈ N, L n ∈ S)
    (hc : ∀ p ∈ P, ∀ n ∈ N, L n ≤ U p ∧ (st p ∨ st n → L n < U p)) :
    ∃ t ∈ S, (∀ p ∈ P, t ≤ U p ∧ (st p → t < U p)) ∧ (∀ n ∈ N, L n ≤ t ∧ (st n → L n < t)) := by
  rcases P.eq_empty_or_nonempty with hP | hP
  · rcases N.eq_empty_or_nonempty with hN | hN
    · exact ⟨0, S.zero_mem, by simp [hP], by simp [hN]⟩
    · obtain ⟨n0, hn0, hmax⟩ := Finset.exists_max_image N L hN
      refine ⟨L n0 + 1, S.add_mem (hL n0 hn0) h1, by simp [hP], ?_⟩
      intro n hn
      have := hmax n hn
      exact ⟨by linarith, fun _ => by linarith⟩
  · obtain ⟨p0, hp0, hmin⟩ := Finset.exists_min_image P U hP
    rcases N.eq_empty_or_nonempty with hN | hN
    · refine ⟨U p0 - 1, S.sub_mem (hU p0 hp0) h1, ?_, by simp [hN]⟩
      intro p hp
      have := hmin p hp
      exact ⟨by linarith, fun _ => by linarith⟩
    · obtain ⟨n0, hn0, hmax⟩ := Finset.exists_max_image N L hN
      have hmem : (((1 / 2 : ℚ) : ℝ)) * (U p0 + L n0) ∈ S :=
        S_mul_mem S _ (S.add_mem (hU p0 hp0) (hL n0 hn0))
      refine ⟨(((1 / 2 : ℚ) : ℝ)) * (U p0 + L n0), hmem, ?_, ?_⟩
      · intro p hp
        have h2 := hmin p hp
        have h3 := hc p hp n0 hn0
        have h4 := (hc p0 hp0 n0 hn0).1
        push_cast
        exact ⟨by linarith, fun hs => by have := h3.2 (Or.inl hs); linarith⟩
      · intro n hn
        have h2 := hmax n hn
        have h3 := hc p0 hp0 n hn
        have h4 := (hc p0 hp0 n0 hn0).1
        push_cast
        exact ⟨by linarith, fun hs => by have := h3.2 (Or.inr hs); linarith⟩

lemma one_var (S : Submodule ℚ ℝ) (h1 : (1 : ℝ) ∈ S) {ι : Type} [Fintype ι]
    (r : ι → ℝ) (hr : ∀ i, r i ∈ S) (α : ι → ℚ) (st : ι → Prop)
    (hZ : ∀ i, α i = 0 → r i ≤ 0 ∧ (st i → r i < 0))
    (hPN : ∀ p n, 0 < α p → α n < 0 →
      (-(α n : ℝ)) * r p + (α p : ℝ) * r n ≤ 0 ∧
      (st p ∨ st n → (-(α n : ℝ)) * r p + (α p : ℝ) * r n < 0)) :
    ∃ t ∈ S, ∀ i, r i + (α i : ℝ) * t ≤ 0 ∧ (st i → r i + (α i : ℝ) * t < 0) := by
  classical
  have hdiv : ∀ (x : ℝ) (q : ℚ), x ∈ S → x / (q : ℝ) ∈ S := by
    intro x q hx
    have : x / (q : ℝ) = ((q⁻¹ : ℚ) : ℝ) * x := by push_cast; rw [div_eq_inv_mul]
    rw [this]; exact S_mul_mem S _ hx
  obtain ⟨t, htS, hP, hN⟩ := between_exists S h1
    (Finset.univ.filter (fun i => 0 < α i)) (Finset.univ.filter (fun i => α i < 0))
    (fun i => (-r i) / (α i : ℝ)) (fun i => r i / ((-α i : ℚ) : ℝ)) st
    (fun p _ => hdiv _ _ (S.neg_mem (hr p))) (fun n _ => hdiv _ _ (hr n))
    (by
      intro p hp n hn
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp hn
      have hp' : (0 : ℝ) < (α p : ℝ) := by exact_mod_cast hp
      have hn' : (0 : ℝ) < ((-α n : ℚ) : ℝ) := by push_cast; have : (α n : ℝ) < 0 := by exact_mod_cast hn
                                                  linarith
      have h := hPN p n hp hn
      rw [div_le_div_iff₀ hn' hp', div_lt_div_iff₀ hn' hp']
      push_cast
      exact ⟨by linarith [h.1], fun hs => by linarith [h.2 hs]⟩)
  refine ⟨t, htS, fun i => ?_⟩
  rcases lt_trichotomy (α i) 0 with hi | hi | hi
  · have hn' : (0 : ℝ) < ((-α i : ℚ) : ℝ) := by push_cast; have : (α i : ℝ) < 0 := by exact_mod_cast hi
                                                linarith
    have h := hN i (by simp [hi])
    rw [div_le_iff₀ hn', div_lt_iff₀ hn'] at h
    push_cast at h
    exact ⟨by linarith [h.1], fun hs => by linarith [h.2 hs]⟩
  · have h := hZ i hi
    simp only [hi, Rat.cast_zero, zero_mul, add_zero]
    exact h
  · have hp' : (0 : ℝ) < (α i : ℝ) := by exact_mod_cast hi
    have h := hP i (by simp [hi])
    rw [le_div_iff₀ hp', lt_div_iff₀ hp'] at h
    exact ⟨by linarith [h.1], fun hs => by linarith [h.2 hs]⟩

lemma pull_sum {R : Type} [CommRing R] {ι : Type} [Fintype ι]
    (lam' : ι ⊕ ι × ι → R) (zi : ι → R) (act : ι → ι → R) (α f : ι → R) :
    ∑ i, (lam' (Sum.inl i) * zi i + ∑ n, lam' (Sum.inr (i, n)) * act i n * (-α n)
        + ∑ p, lam' (Sum.inr (p, i)) * act p i * α p) * f i
      = ∑ k, lam' k * Sum.elim (fun i => zi i * f i)
          (fun pn => act pn.1 pn.2 * ((-α pn.2) * f pn.1 + α pn.1 * f pn.2)) k := by
  rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
  simp only [Sum.elim_inl, Sum.elim_inr, add_mul, Finset.sum_add_distrib, Finset.sum_mul,
    mul_add]
  rw [add_assoc]
  congr 1
  · exact Finset.sum_congr rfl (fun i _ => by ring)
  · congr 1
    · exact Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun n _ => by ring))
    · rw [Finset.sum_comm]
      exact Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun n _ => by ring))

theorem fm (S : Submodule ℚ ℝ) (h1 : (1 : ℝ) ∈ S) (d : ℕ) :
    ∀ (ι : Type) [Fintype ι] (a : ι → ℕ → ℚ) (c : ι → ℝ) (st : ι → Prop), (∀ i, c i ∈ S) →
    (∃ x : ℕ → ℝ, (∀ j, x j ∈ S) ∧ (∀ j, d ≤ j → x j = 0) ∧
      ∀ i, c i + ∑ j ∈ Finset.range d, (a i j : ℝ) * x j ≤ 0 ∧
        (st i → c i + ∑ j ∈ Finset.range d, (a i j : ℝ) * x j < 0)) ∨
    (∃ lam : ι → ℚ, (∀ i, 0 ≤ lam i) ∧ (∀ j < d, ∑ i, lam i * a i j = 0) ∧
      (0 < ∑ i, (lam i : ℝ) * c i ∨
        (0 ≤ ∑ i, (lam i : ℝ) * c i ∧ ∃ i, st i ∧ 0 < lam i))) := by
  classical
  induction d with
  | zero =>
    intro ι _ a c st hc
    by_cases h : ∀ i, c i ≤ 0 ∧ (st i → c i < 0)
    · left
      exact ⟨fun _ => 0, fun _ => S.zero_mem, fun _ _ => rfl, by simpa using h⟩
    · right
      push Not at h
      obtain ⟨i, hi⟩ := h
      have hsum : ∑ i', ((if i' = i then (1 : ℚ) else 0 : ℚ) : ℝ) * c i' = c i := by
        rw [Finset.sum_eq_single i]
        · simp
        · intro b _ hb; simp [hb]
        · intro hb; exact absurd (Finset.mem_univ i) hb
      refine ⟨fun i' => if i' = i then 1 else 0, fun i' => by dsimp only; split_ifs <;> norm_num,
        fun j hj => absurd hj (Nat.not_lt_zero j), ?_⟩
      rw [hsum]
      by_cases hci : c i ≤ 0
      · right
        exact ⟨(hi hci).2, i, (hi hci).1, by simp⟩
      · left; linarith
  | succ d ih =>
    intro ι _ a c st hc
    let α : ι → ℚ := fun i => a i d
    let zi : ι → ℚ := fun i => if α i = 0 then 1 else 0
    let act : ι → ι → ℚ := fun p n => if 0 < α p ∧ α n < 0 then 1 else 0
    let a'' : ι ⊕ ι × ι → ℕ → ℚ := fun k j => Sum.elim (fun i => zi i * a i j)
      (fun pn => act pn.1 pn.2 * ((-α pn.2) * a pn.1 j + α pn.1 * a pn.2 j)) k
    let c'' : ι ⊕ ι × ι → ℝ := fun k => Sum.elim (fun i => (zi i : ℝ) * c i)
      (fun pn => (act pn.1 pn.2 : ℝ) * ((-(α pn.2 : ℝ)) * c pn.1 + (α pn.1 : ℝ) * c pn.2)) k
    let st'' : ι ⊕ ι × ι → Prop := fun k => Sum.elim (fun i => α i = 0 ∧ st i)
      (fun pn => (0 < α pn.1 ∧ α pn.2 < 0) ∧ (st pn.1 ∨ st pn.2)) k
    have hc'' : ∀ k, c'' k ∈ S := by
      rintro (i | ⟨p, n⟩)
      · exact S_mul_mem S _ (hc i)
      · refine S_mul_mem S _ (S.add_mem ?_ (S_mul_mem S _ (hc n)))
        have : (-(α n : ℝ)) * c p = ((-α n : ℚ) : ℝ) * c p := by push_cast; ring
        rw [this]; exact S_mul_mem S _ (hc p)
    rcases ih (ι ⊕ ι × ι) a'' c'' st'' hc'' with ⟨x', hxS, hx0, hsol⟩ | ⟨lam', hpos, hcoef, hval⟩
    · left
      let r : ι → ℝ := fun i => c i + ∑ j ∈ Finset.range d, (a i j : ℝ) * x' j
      have hr : ∀ i, r i ∈ S := fun i =>
        S.add_mem (hc i) (S.sum_mem (fun j _ => S_mul_mem S _ (hxS j)))
      obtain ⟨t, htS, ht⟩ := one_var S h1 r hr α st
        (by
          intro i hi
          have h := hsol (Sum.inl i)
          simp only [c'', a'', st'', Sum.elim_inl, zi, if_pos hi, Rat.cast_one, one_mul] at h
          exact ⟨h.1, fun hs => h.2 ⟨hi, hs⟩⟩)
        (by
          intro p n hp hn
          have h := hsol (Sum.inr (p, n))
          simp only [c'', a'', st'', Sum.elim_inr, act, if_pos (And.intro hp hn), Rat.cast_one,
            one_mul] at h
          have e : (-(α n : ℝ)) * r p + (α p : ℝ) * r n =
              (-(α n : ℝ)) * c p + (α p : ℝ) * c n +
              ∑ j ∈ Finset.range d, ((-α n * a p j + α p * a n j : ℚ) : ℝ) * x' j := by
            simp only [r]
            push_cast
            simp only [add_mul, mul_add, Finset.sum_add_distrib, Finset.mul_sum, mul_assoc]
            ring
          rw [e]
          exact ⟨h.1, fun hs => h.2 ⟨⟨hp, hn⟩, hs⟩⟩)
      refine ⟨fun j => if j = d then t else x' j, ?_, ?_, ?_⟩
      · intro j; by_cases hj : j = d
        · simp only [hj, if_true]; exact htS
        · simp only [hj, if_false]; exact hxS j
      · intro j hj
        have : j ≠ d := by omega
        simp only [this, if_false]
        exact hx0 j (by omega)
      · intro i
        have e : c i + ∑ j ∈ Finset.range (d + 1), (a i j : ℝ) * (if j = d then t else x' j)
            = r i + (α i : ℝ) * t := by
          rw [Finset.sum_range_succ]
          simp only [if_true, r, α]
          rw [Finset.sum_congr rfl (fun j hj => by
            rw [if_neg (by have := Finset.mem_range.1 hj; omega)])]
          ring
        rw [e]; exact ht i
    · right
      let lam : ι → ℚ := fun i => lam' (Sum.inl i) * zi i
        + ∑ n, lam' (Sum.inr (i, n)) * act i n * (-α n)
        + ∑ p, lam' (Sum.inr (p, i)) * act p i * α p
      have hB : ∀ i n, 0 ≤ lam' (Sum.inr (i, n)) * act i n * (-α n) := by
        intro i n
        simp only [act]
        split_ifs with h
        · have := h.2
          exact mul_nonneg (mul_nonneg (hpos _) zero_le_one) (by linarith)
        · simp
      have hCt : ∀ p i, 0 ≤ lam' (Sum.inr (p, i)) * act p i * α p := by
        intro p i
        simp only [act]
        split_ifs with h
        · have := h.1
          exact mul_nonneg (mul_nonneg (hpos _) zero_le_one) (by linarith)
        · simp
      have hA : ∀ i, 0 ≤ lam' (Sum.inl i) * zi i := by
        intro i
        simp only [zi]
        split_ifs
        · simpa using hpos _
        · simp
      have hlam : ∀ i, 0 ≤ lam i := fun i =>
        add_nonneg (add_nonneg (hA i) (Finset.sum_nonneg (fun n _ => hB i n)))
          (Finset.sum_nonneg (fun p _ => hCt p i))
      have hpullQ : ∀ f : ι → ℚ, ∑ i, lam i * f i = ∑ k, lam' k * Sum.elim (fun i => zi i * f i)
          (fun pn => act pn.1 pn.2 * ((-α pn.2) * f pn.1 + α pn.1 * f pn.2)) k :=
        fun f => pull_sum lam' zi act α f
      have hpullR : ∑ i, (lam i : ℝ) * c i = ∑ k, (lam' k : ℝ) * c'' k := by
        have h := pull_sum (fun k => (lam' k : ℝ)) (fun i => (zi i : ℝ))
          (fun p n => (act p n : ℝ)) (fun i => (α i : ℝ)) c
        simp only [lam, c'']
        push_cast
        exact h
      refine ⟨lam, hlam, ?_, ?_⟩
      · intro j hj
        rw [hpullQ]
        rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj' | hj'
        · exact hcoef j hj'
        · subst hj'
          apply Finset.sum_eq_zero
          rintro (i | ⟨p, n⟩) _
          · simp only [Sum.elim_inl, zi]
            split_ifs with h
            · have : a i j = 0 := h
              simp [this]
            · simp
          · simp only [Sum.elim_inr]
            have : -α n * a p j + α p * a n j = 0 := by simp only [α]; ring
            rw [this]; simp
      · rw [hpullR]
        rcases hval with hv | ⟨hv, k, hk, hk'⟩
        · exact Or.inl hv
        · refine Or.inr ⟨hv, ?_⟩
          rcases k with i | ⟨p, n⟩
          · obtain ⟨h0, hs⟩ := hk
            refine ⟨i, hs, ?_⟩
            have : lam' (Sum.inl i) * zi i = lam' (Sum.inl i) := by simp [zi, h0]
            have h2 : 0 < lam' (Sum.inl i) * zi i := by rw [this]; exact hk'
            have h3 := Finset.sum_nonneg (fun n (_ : n ∈ Finset.univ) => hB i n)
            have h4 := Finset.sum_nonneg (fun p (_ : p ∈ Finset.univ) => hCt p i)
            simp only [lam]; linarith
          · obtain ⟨⟨hp, hn⟩, hs⟩ := hk
            have hact : act p n = 1 := by simp [act, hp, hn]
            rcases hs with hs | hs
            · refine ⟨p, hs, ?_⟩
              have h2 : 0 < lam' (Sum.inr (p, n)) * act p n * (-α n) := by
                rw [hact, mul_one]; exact mul_pos hk' (by linarith)
              have h3 := Finset.single_le_sum (fun n (_ : n ∈ Finset.univ) => hB p n)
                (Finset.mem_univ n)
              have h4 := Finset.sum_nonneg (fun q (_ : q ∈ Finset.univ) => hCt q p)
              have h5 := hA p
              simp only [lam]; linarith
            · refine ⟨n, hs, ?_⟩
              have h2 : 0 < lam' (Sum.inr (p, n)) * act p n * α p := by
                rw [hact, mul_one]; exact mul_pos hk' hp
              have h3 := Finset.single_le_sum (fun q (_ : q ∈ Finset.univ) => hCt q n)
                (Finset.mem_univ p)
              have h4 := Finset.sum_nonneg (fun q (_ : q ∈ Finset.univ) => hB n q)
              have h5 := hA n
              simp only [lam]; linarith

end FM

/-! Endpoint values -/

section Endpoints

lemma rectCoords_getD (rs : List Rect) : ∀ (r : ℕ) (hr : r < rs.length),
    (rectCoords rs).getD (4 * r) 0 = rs[r].left ∧
    (rectCoords rs).getD (4 * r + 1) 0 = rs[r].bottom ∧
    (rectCoords rs).getD (4 * r + 2) 0 = rs[r].right ∧
    (rectCoords rs).getD (4 * r + 3) 0 = rs[r].top := by
  induction rs with
  | nil => intro r hr; simp at hr
  | cons a tl ih =>
    intro r hr
    have hcons : rectCoords (a :: tl) = a.left :: a.bottom :: a.right :: a.top :: rectCoords tl := by
      simp [rectCoords]
    rw [hcons]
    cases r with
    | zero => simp
    | succ r =>
      have hr' : r < tl.length := by simpa using hr
      have e0 : 4 * (r + 1) = 4 * r + 1 + 1 + 1 + 1 := by ring
      have e1 : 4 * (r + 1) + 1 = 4 * r + 1 + 1 + 1 + 1 + 1 := by ring
      have e2 : 4 * (r + 1) + 2 = 4 * r + 2 + 1 + 1 + 1 + 1 := by ring
      have e3 : 4 * (r + 1) + 3 = 4 * r + 3 + 1 + 1 + 1 + 1 := by ring
      rw [e3, e2, e1, e0]
      simp only [List.getD_cons_succ, List.getElem_cons_succ]
      exact ih r hr'

lemma endptVal_rect (rs : List Rect) (n : ℕ) (v : ℕ → ℝ) (r : ℕ) (hr : r < rs.length) :
    endptVal rs n v 0 (2 * r) = rs[r].left ∧ endptVal rs n v 0 (2 * r + 1) = rs[r].right ∧
    endptVal rs n v 1 (2 * r) = rs[r].bottom ∧ endptVal rs n v 1 (2 * r + 1) = rs[r].top := by
  obtain ⟨h0, h1, h2, h3⟩ := rectCoords_getD rs r hr
  have a1 : 2 * r < 2 * rs.length := by omega
  have a2 : 2 * r + 1 < 2 * rs.length := by omega
  have a3 : 2 * r / 2 = r := by omega
  have a4 : (2 * r + 1) / 2 = r := by omega
  have a5 : 2 * r % 2 = 0 := by omega
  have a6 : (2 * r + 1) % 2 = 1 := by omega
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [endptVal, a1, if_true, a3, a5, add_zero]; exact h0
  · simp only [endptVal, a2, if_true, a4, a6, one_ne_zero, if_false]; exact h2
  · simp only [endptVal, a1, if_true, a3, a5, one_ne_zero, if_false]; exact h1
  · simp only [endptVal, a2, if_true, a4, a6, one_ne_zero, if_false]; exact h3

lemma endptVal_tile (rs : List Rect) (n : ℕ) (v : ℕ → ℝ) (i : ℕ) :
    endptVal rs n v 0 (2 * rs.length + 2 * i) = v (3 * i) ∧
    endptVal rs n v 0 (2 * rs.length + 2 * i + 1) = v (3 * i) + v (3 * i + 2) ∧
    endptVal rs n v 1 (2 * rs.length + 2 * i) = v (3 * i + 1) ∧
    endptVal rs n v 1 (2 * rs.length + 2 * i + 1) = v (3 * i + 1) + v (3 * i + 2) := by
  have a1 : ¬ (2 * rs.length + 2 * i < 2 * rs.length) := by omega
  have a2 : ¬ (2 * rs.length + 2 * i + 1 < 2 * rs.length) := by omega
  have a3 : (2 * rs.length + 2 * i - 2 * rs.length) / 2 = i := by omega
  have a4 : (2 * rs.length + 2 * i + 1 - 2 * rs.length) / 2 = i := by omega
  have a5 : (2 * rs.length + 2 * i - 2 * rs.length) % 2 = 0 := by omega
  have a6 : (2 * rs.length + 2 * i + 1 - 2 * rs.length) % 2 = 1 := by omega
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [endptVal, a1, if_false, a3, a5, if_true]
  · simp only [endptVal, a2, if_false, a4, a6, one_ne_zero, if_true]
  · simp only [endptVal, a1, if_false, a3, a5, one_ne_zero, if_true]
  · simp only [endptVal, a2, if_false, a4, a6, one_ne_zero]

/-- The endpoint value is linear in the tile variables and in the input coordinates. -/
lemma endptVal_linear (rs : List Rect) (n : ℕ) (v : ℕ → ℝ) (ax u : ℕ)
    (hu : u < 2 * rs.length + 2 * n) :
    endptVal rs n v ax u =
      ∑ j ∈ Finset.range (3 * n), (endptVarCoeff rs.length ax u j : ℝ) * v j +
      ∑ t ∈ Finset.range (4 * rs.length),
        (endptConstCoeff rs.length ax u t : ℝ) * (rectCoords rs).getD t 0 := by
  by_cases h : u < 2 * rs.length
  · have hidx : 4 * (u / 2) + (if ax = 0 then (if u % 2 = 0 then 0 else 2)
        else (if u % 2 = 0 then 1 else 3)) ∈ Finset.range (4 * rs.length) := by
      rw [Finset.mem_range]; split_ifs <;> omega
    simp only [endptVal, endptVarCoeff, endptConstCoeff, h, if_true, Int.cast_zero, zero_mul,
      Finset.sum_const_zero, zero_add]
    simp only [Int.cast_ite, Int.cast_one, Int.cast_zero, ite_mul, one_mul, zero_mul]
    rw [Finset.sum_ite_eq' _ _ _, if_pos hidx]
  · have hi : (u - 2 * rs.length) / 2 < n := by omega
    have hb : (if ax = 0 then 3 * ((u - 2 * rs.length) / 2) else 3 * ((u - 2 * rs.length) / 2) + 1)
        ∈ Finset.range (3 * n) := by
      rw [Finset.mem_range]; split_ifs <;> omega
    have hs : 3 * ((u - 2 * rs.length) / 2) + 2 ∈ Finset.range (3 * n) := by
      rw [Finset.mem_range]; omega
    simp only [endptVal, endptVarCoeff, endptConstCoeff, h, if_false, Int.cast_zero, zero_mul,
      Finset.sum_const_zero, add_zero]
    simp only [Int.cast_add, Int.cast_ite, Int.cast_one, Int.cast_zero, add_mul, ite_mul, one_mul,
      zero_mul, Finset.sum_add_distrib]
    rw [Finset.sum_ite_eq' _ _ _, if_pos hb]
    rcases Nat.mod_two_eq_zero_or_one (u - 2 * rs.length) with h2 | h2
    · simp only [h2, zero_ne_one, false_and, if_false, Finset.sum_const_zero, add_zero, if_true]
      split_ifs <;> rfl
    · simp only [h2, true_and, one_ne_zero, if_false]
      rw [Finset.sum_ite_eq' _ _ _, if_pos hs]
      split_ifs <;> rfl

end Endpoints

/-! Order transfer -/

section Order

/-- Version of `CombValid` over an arbitrary linear order. -/
def CombValidG {α : Type} [LinearOrder α] (m n k : ℕ) (g : ℕ → ℕ) (rX rY : ℕ → α) : Prop :=
  (∀ i < n, g i < k) ∧
  (∀ c < k, ∃ i < n, g i = c) ∧
  (∀ r < m, rX (2 * r) < rX (2 * r + 1) ∧ rY (2 * r) < rY (2 * r + 1)) ∧
  (∀ i < n, rX (2 * m + 2 * i) < rX (2 * m + 2 * i + 1) ∧
            rY (2 * m + 2 * i) < rY (2 * m + 2 * i + 1)) ∧
  (∀ i < n, ∀ j < n, g i ≠ g j →
    rX (2 * m + 2 * i + 1) ≤ rX (2 * m + 2 * j) ∨
    rX (2 * m + 2 * j + 1) ≤ rX (2 * m + 2 * i) ∨
    rY (2 * m + 2 * i + 1) ≤ rY (2 * m + 2 * j) ∨
    rY (2 * m + 2 * j + 1) ≤ rY (2 * m + 2 * i)) ∧
  (∀ a < 2 * m + 2 * n, ∀ b < 2 * m + 2 * n, rX a < rX b →
    (∀ w < 2 * m + 2 * n, ¬(rX a < rX w ∧ rX w < rX b)) →
    ∀ c < 2 * m + 2 * n, ∀ d < 2 * m + 2 * n, rY c < rY d →
      (∀ w < 2 * m + 2 * n, ¬(rY c < rY w ∧ rY w < rY d)) →
      ((∃ r < m, rX (2 * r) ≤ rX a ∧ rX b ≤ rX (2 * r + 1) ∧
                 rY (2 * r) ≤ rY c ∧ rY d ≤ rY (2 * r + 1)) ↔
       (∃ i < n, rX (2 * m + 2 * i) ≤ rX a ∧ rX b ≤ rX (2 * m + 2 * i + 1) ∧
                 rY (2 * m + 2 * i) ≤ rY c ∧ rY d ≤ rY (2 * m + 2 * i + 1))))

lemma combValid_iff_G (m n k : ℕ) (g rX rY : ℕ → ℕ) :
    CombValid m n k g rX rY ↔ CombValidG m n k g rX rY := Iff.rfl

lemma combValidG_transfer {α β : Type} [LinearOrder α] [LinearOrder β] (m n k : ℕ) (g : ℕ → ℕ)
    (rX rY : ℕ → α) (X Y : ℕ → β)
    (hX : ∀ u < 2 * m + 2 * n, ∀ w < 2 * m + 2 * n, (rX u < rX w ↔ X u < X w))
    (hY : ∀ u < 2 * m + 2 * n, ∀ w < 2 * m + 2 * n, (rY u < rY w ↔ Y u < Y w))
    (h : CombValidG m n k g rX rY) : CombValidG m n k g X Y := by
  have lX : ∀ u < 2 * m + 2 * n, ∀ w < 2 * m + 2 * n, (rX u ≤ rX w ↔ X u ≤ X w) := by
    intro u hu w hw
    rw [← not_lt, ← not_lt, hX w hw u hu]
  have lY : ∀ u < 2 * m + 2 * n, ∀ w < 2 * m + 2 * n, (rY u ≤ rY w ↔ Y u ≤ Y w) := by
    intro u hu w hw
    rw [← not_lt, ← not_lt, hY w hw u hu]
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  refine ⟨h1, h2, ?_, ?_, ?_, ?_⟩
  · intro r hr
    exact ⟨(hX _ (by omega) _ (by omega)).1 (h3 r hr).1, (hY _ (by omega) _ (by omega)).1 (h3 r hr).2⟩
  · intro i hi
    exact ⟨(hX _ (by omega) _ (by omega)).1 (h4 i hi).1, (hY _ (by omega) _ (by omega)).1 (h4 i hi).2⟩
  · intro i hi j hj hne
    rcases h5 i hi j hj hne with q | q | q | q
    · exact Or.inl ((lX _ (by omega) _ (by omega)).1 q)
    · exact Or.inr (Or.inl ((lX _ (by omega) _ (by omega)).1 q))
    · exact Or.inr (Or.inr (Or.inl ((lY _ (by omega) _ (by omega)).1 q)))
    · exact Or.inr (Or.inr (Or.inr ((lY _ (by omega) _ (by omega)).1 q)))
  · intro a ha b hb hab hnb c hc d hd hcd hnd
    have key := h6 a ha b hb ((hX a ha b hb).2 hab)
      (fun w hw hh => hnb w hw ⟨(hX a ha w hw).1 hh.1, (hX w hw b hb).1 hh.2⟩)
      c hc d hd ((hY c hc d hd).2 hcd)
      (fun w hw hh => hnd w hw ⟨(hY c hc w hw).1 hh.1, (hY w hw d hd).1 hh.2⟩)
    constructor
    · rintro ⟨r, hr, q1, q2, q3, q4⟩
      obtain ⟨i, hi, p1, p2, p3, p4⟩ := key.1 ⟨r, hr, (lX _ (by omega) a ha).2 q1,
        (lX b hb _ (by omega)).2 q2, (lY _ (by omega) c hc).2 q3, (lY d hd _ (by omega)).2 q4⟩
      exact ⟨i, hi, (lX _ (by omega) a ha).1 p1,
        (lX b hb _ (by omega)).1 p2, (lY _ (by omega) c hc).1 p3, (lY d hd _ (by omega)).1 p4⟩
    · rintro ⟨r, hr, q1, q2, q3, q4⟩
      obtain ⟨i, hi, p1, p2, p3, p4⟩ := key.2 ⟨r, hr, (lX _ (by omega) a ha).2 q1,
        (lX b hb _ (by omega)).2 q2, (lY _ (by omega) c hc).2 q3, (lY d hd _ (by omega)).2 q4⟩
      exact ⟨i, hi, (lX _ (by omega) a ha).1 p1,
        (lX b hb _ (by omega)).1 p2, (lY _ (by omega) c hc).1 p3, (lY d hd _ (by omega)).1 p4⟩

/-- From `SatisfiesOrder`, the ranks and the values are order-isomorphic. -/
lemma lt_iff_of_order (E : ℕ) (rk : ℕ → ℕ) (f : ℕ → ℝ)
    (heq : ∀ u < E, ∀ w < E, rk u = rk w → f u = f w)
    (hlt : ∀ u < E, ∀ w < E, rk u < rk w → f u < f w) :
    ∀ u < E, ∀ w < E, (rk u < rk w ↔ f u < f w) := by
  intro u hu w hw
  rcases lt_trichotomy (rk u) (rk w) with h | h | h
  · exact ⟨fun _ => hlt u hu w hw h, fun _ => h⟩
  · have := heq u hu w hw h
    exact ⟨fun h' => absurd h' (by omega), fun h' => absurd h' (by linarith)⟩
  · have := hlt w hw u hu h
    exact ⟨fun h' => absurd h' (by omega), fun h' => absurd h' (by linarith)⟩

/-- Rank functions for a finite family of reals. -/
lemma exists_rank (E : ℕ) (f : ℕ → ℝ) :
    ∃ rk : ℕ → ℕ, (∀ u < E, rk u < E) ∧ (∀ u < E, ∀ w < E, (rk u < rk w ↔ f u < f w)) ∧
      (∀ u < E, ∀ w < E, rk u = rk w → f u = f w) := by
  classical
  let rk : ℕ → ℕ := fun u => ((Finset.range E).filter (fun w => f w < f u)).card
  have hmono : ∀ u < E, ∀ w, f u < f w → rk u < rk w := by
    intro u hu w h
    apply Finset.card_lt_card
    rw [Finset.ssubset_iff_of_subset]
    · exact ⟨u, by simp [hu, h], by simp⟩
    · intro x hx
      simp only [Finset.mem_filter] at hx ⊢
      exact ⟨hx.1, lt_trans hx.2 h⟩
  have heq : ∀ u w, f u = f w → rk u = rk w := by
    intro u w h; simp only [rk, h]
  have hiff : ∀ u < E, ∀ w < E, (rk u < rk w ↔ f u < f w) := by
    intro u hu w hw
    refine ⟨fun h => ?_, hmono u hu w⟩
    by_contra hn
    rcases eq_or_lt_of_le (not_lt.1 hn) with h' | h'
    · have := heq w u h'; omega
    · have := hmono w hw u h'; omega
  refine ⟨rk, ?_, hiff, ?_⟩
  · intro u hu
    have : ((Finset.range E).filter (fun w => f w < f u)).card < (Finset.range E).card := by
      apply Finset.card_lt_card
      rw [Finset.ssubset_iff_of_subset (Finset.filter_subset _ _)]
      exact ⟨u, by simp [hu], by simp⟩
    simpa using this
  · intro u hu w hw h
    have h1 := (hiff u hu w hw).not
    have h2 := (hiff w hw u hu).not
    have h3 : ¬ f u < f w := h1.1 (by omega)
    have h4 : ¬ f w < f u := h2.1 (by omega)
    linarith [not_lt.1 h3, not_lt.1 h4]

lemma exists_adjacent (E : ℕ) (f : ℕ → ℝ) (lo hi : ℕ) (hlo : lo < E) (hhi : hi < E) (x : ℝ)
    (h1 : f lo ≤ x) (h2 : x ≤ f hi) (h3 : f lo < f hi) :
    ∃ a < E, ∃ b < E, f lo ≤ f a ∧ f b ≤ f hi ∧ f a ≤ x ∧ x ≤ f b ∧ f a < f b ∧
      ∀ w < E, ¬ (f a < f w ∧ f w < f b) := by
  classical
  obtain ⟨a, ha, hamax⟩ := Finset.exists_max_image
    ((Finset.range E).filter (fun u => f u ≤ x ∧ f u < f hi)) f ⟨lo, by simp [hlo, h1, h3]⟩
  simp only [Finset.mem_filter, Finset.mem_range] at ha hamax
  obtain ⟨b, hb, hbmin⟩ := Finset.exists_min_image
    ((Finset.range E).filter (fun u => f a < f u)) f ⟨hi, by simp [hhi, ha.2.2]⟩
  simp only [Finset.mem_filter, Finset.mem_range] at hb hbmin
  refine ⟨a, ha.1, b, hb.1, hamax lo ⟨hlo, h1, h3⟩, hbmin hi ⟨hhi, ha.2.2⟩, ha.2.1, ?_, hb.2, ?_⟩
  · by_contra hcon
    have hbx : f b < x := not_le.1 hcon
    have hbhi := hbmin hi ⟨hhi, ha.2.2⟩
    rcases eq_or_lt_of_le hbhi with e | e
    · linarith
    · have := hamax b ⟨hb.1, le_of_lt hbx, e⟩
      linarith [hb.2]
  · rintro w hw ⟨q1, q2⟩
    have := hbmin w ⟨hw, q1⟩
    linarith

end Order

/-! Geometry of tiles -/

section Geometry

/-- Two tiles are separated by an axis-parallel line. -/
def TSep (s t : Tile) : Prop :=
  s.x + s.side ≤ t.x ∨ t.x + t.side ≤ s.x ∨ s.y + s.side ≤ t.y ∨ t.y + t.side ≤ s.y

lemma tile_region_closed (s : Tile) : IsClosed s.region := isClosed_Icc.prod isClosed_Icc

lemma interior_inter_empty_of_sep (s t : Tile) (h : TSep s t) :
    interior (s.region ∩ t.region) = ∅ := by
  rw [Set.eq_empty_iff_forall_notMem]
  intro p hp
  rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at hp
  obtain ⟨ε, hε, hball⟩ := hp
  have h1 : p ∈ s.region ∩ t.region := hball (Metric.mem_ball_self hε)
  have h2 : ((p.1 + ε / 2, p.2) : Point) ∈ s.region ∩ t.region := hball (by
    rw [Metric.mem_ball, Prod.dist_eq]
    simp only [Real.dist_eq, add_sub_cancel_left, sub_self, abs_zero]
    rw [abs_of_pos (by linarith)]
    exact max_lt (by linarith) hε)
  have h3 : ((p.1, p.2 + ε / 2) : Point) ∈ s.region ∩ t.region := hball (by
    rw [Metric.mem_ball, Prod.dist_eq]
    simp only [Real.dist_eq, add_sub_cancel_left, sub_self, abs_zero]
    rw [abs_of_pos (by linarith)]
    exact max_lt hε (by linarith))
  simp only [Tile.region, Set.mem_inter_iff, Set.mem_prod, Set.mem_Icc] at h1 h2 h3
  obtain ⟨⟨⟨a1, a2⟩, ⟨a3, a4⟩⟩, ⟨⟨a5, a6⟩, ⟨a7, a8⟩⟩⟩ := h1
  obtain ⟨⟨⟨b1, b2⟩, ⟨b3, b4⟩⟩, ⟨⟨b5, b6⟩, ⟨b7, b8⟩⟩⟩ := h2
  obtain ⟨⟨⟨c1, c2⟩, ⟨c3, c4⟩⟩, ⟨⟨c5, c6⟩, ⟨c7, c8⟩⟩⟩ := h3
  rcases h with h | h | h | h <;> linarith

lemma interior_listUnion_empty (L : List (Set Point))
    (h : ∀ A ∈ L, IsClosed A ∧ interior A = ∅) :
    interior {p : Point | ∃ A ∈ L, p ∈ A} = ∅ := by
  induction L with
  | nil => simp
  | cons A L ih =>
    have e : {p : Point | ∃ B ∈ A :: L, p ∈ B} = A ∪ {p | ∃ B ∈ L, p ∈ B} := by
      ext p; simp
    rw [e, interior_union_isClosed_of_interior_empty (h A (by simp)).1
      (ih (fun B hB => h B (by simp [hB])))]
    exact (h A (by simp)).2

def sepList (ts : List Tile) : List (Set Point) :=
  (ts ×ˢ ts).map (fun st => if st.1.group ≠ st.2.group then st.1.region ∩ st.2.region else ∅)

lemma tile_sub_part (ts : List Tile) (s : Tile) (hs : s ∈ ts) : s.region ⊆ part ts s.group :=
  fun _ hp => ⟨s, hs, rfl, hp⟩

lemma disjoint_parts_of_sep (ts : List Tile)
    (hsep : ∀ s ∈ ts, ∀ t ∈ ts, s.group ≠ t.group → TSep s t) (g h : ℕ) (hgh : g ≠ h) :
    Disjoint (interior (part ts g)) (interior (part ts h)) := by
  rw [Set.disjoint_iff_inter_eq_empty, ← interior_inter]
  have hsub : part ts g ∩ part ts h ⊆ {p : Point | ∃ A ∈ sepList ts, p ∈ A} := by
    rintro p ⟨⟨s, hs, hsg, hps⟩, ⟨t, ht, hth, hpt⟩⟩
    refine ⟨s.region ∩ t.region, ?_, hps, hpt⟩
    rw [sepList, List.mem_map]
    refine ⟨(s, t), List.mem_product.2 ⟨hs, ht⟩, ?_⟩
    have : s.group ≠ t.group := by rw [hsg, hth]; exact hgh
    simp only [this, ne_eq, not_false_eq_true, if_true]
  have hemp := interior_listUnion_empty (sepList ts) (by
    intro A hA
    rw [sepList, List.mem_map] at hA
    obtain ⟨⟨s, t⟩, hst, rfl⟩ := hA
    rw [List.mem_product] at hst
    by_cases hne : s.group ≠ t.group
    · simp only [hne, ne_eq, not_false_eq_true, if_true]
      exact ⟨(tile_region_closed s).inter (tile_region_closed t),
        interior_inter_empty_of_sep s t (hsep s hst.1 t hst.2 hne)⟩
    · simp only [hne, if_false]
      exact ⟨isClosed_empty, interior_empty⟩)
  exact Set.subset_eq_empty (interior_mono hsub) hemp

lemma sep_of_disjoint_interior (s t : Tile) (hs : 0 < s.side) (ht : 0 < t.side)
    (h : Disjoint (interior s.region) (interior t.region)) : TSep s t := by
  by_contra hn
  simp only [TSep, not_or, not_le] at hn
  obtain ⟨h1, h2, h3, h4⟩ := hn
  have hint : ∀ u : Tile, interior u.region =
      Set.Ioo u.x (u.x + u.side) ×ˢ Set.Ioo u.y (u.y + u.side) := by
    intro u; simp only [Tile.region, interior_prod_eq, interior_Icc]
  rw [hint, hint, Set.disjoint_left] at h
  have hx : max s.x t.x < min (s.x + s.side) (t.x + t.side) :=
    max_lt (lt_min (by linarith) h2) (lt_min h1 (by linarith))
  have hy : max s.y t.y < min (s.y + s.side) (t.y + t.side) :=
    max_lt (lt_min (by linarith) h4) (lt_min h3 (by linarith))
  have e1 := le_max_left s.x t.x
  have e2 := le_max_right s.x t.x
  have e3 := min_le_left (s.x + s.side) (t.x + t.side)
  have e4 := min_le_right (s.x + s.side) (t.x + t.side)
  have e5 := le_max_left s.y t.y
  have e6 := le_max_right s.y t.y
  have e7 := min_le_left (s.y + s.side) (t.y + t.side)
  have e8 := min_le_right (s.y + s.side) (t.y + t.side)
  apply h (a := ((max s.x t.x + min (s.x + s.side) (t.x + t.side)) / 2,
    (max s.y t.y + min (s.y + s.side) (t.y + t.side)) / 2))
  · simp only [Set.mem_prod, Set.mem_Ioo]
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  · simp only [Set.mem_prod, Set.mem_Ioo]
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

lemma mem_tilesFromVec (n : ℕ) (g : ℕ → ℕ) (v : ℕ → ℝ) (s : Tile) :
    s ∈ tilesFromVec n g v ↔ ∃ i < n, s = ⟨g i, v (3 * i), v (3 * i + 1), v (3 * i + 2)⟩ := by
  simp only [tilesFromVec, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨i, hi, rfl⟩; exact ⟨i, hi, rfl⟩
  · rintro ⟨i, hi, rfl⟩; exact ⟨i, hi, rfl⟩

lemma covers_of_valValid (rs : List Rect) (k n : ℕ) (g : ℕ → ℕ) (v : ℕ → ℝ)
    (hV : CombValidG rs.length n k g (endptVal rs n v 0) (endptVal rs n v 1)) :
    Covers rs k (tilesFromVec n g v) := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hV
  have hT := endptVal_tile rs n v
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro s hs
    obtain ⟨i, hi, rfl⟩ := (mem_tilesFromVec n g v s).1 hs
    refine ⟨h1 i hi, ?_⟩
    have := (h4 i hi).1
    rw [(hT i).1, (hT i).2.1] at this
    show 0 < v (3 * i + 2)
    linarith
  · intro c hc
    obtain ⟨i, hi, rfl⟩ := h2 c hc
    exact ⟨_, (mem_tilesFromVec n g v _).2 ⟨i, hi, rfl⟩, rfl⟩
  · intro a _ b _ hab
    apply disjoint_parts_of_sep _ _ a b hab
    intro s hs t ht hne
    obtain ⟨i, hi, rfl⟩ := (mem_tilesFromVec n g v s).1 hs
    obtain ⟨j, hj, rfl⟩ := (mem_tilesFromVec n g v t).1 ht
    have := h5 i hi j hj hne
    simp only [(hT i).1, (hT i).2.1, (hT i).2.2.1, (hT i).2.2.2,
      (hT j).1, (hT j).2.1, (hT j).2.2.1, (hT j).2.2.2] at this
    exact this
  · ext p
    constructor
    · rintro ⟨r, hr, hp⟩
      obtain ⟨ri, hri, rfl⟩ := List.mem_iff_getElem.1 hr
      have hRv := endptVal_rect rs n v ri hri
      have hlt := h3 ri hri
      simp only [Rect.region, Set.mem_prod, Set.mem_Icc] at hp
      obtain ⟨a, ha, b, hb, q1, q2, q3, q4, q5, q6⟩ := exists_adjacent (2 * rs.length + 2 * n)
        (endptVal rs n v 0) (2 * ri) (2 * ri + 1) (by omega) (by omega) p.1
        (by rw [hRv.1]; exact hp.1.1) (by rw [hRv.2.1]; exact hp.1.2) hlt.1
      obtain ⟨c, hc, d, hd, s1, s2, s3, s4, s5, s6⟩ := exists_adjacent (2 * rs.length + 2 * n)
        (endptVal rs n v 1) (2 * ri) (2 * ri + 1) (by omega) (by omega) p.2
        (by rw [hRv.2.2.1]; exact hp.2.1) (by rw [hRv.2.2.2]; exact hp.2.2) hlt.2
      obtain ⟨i, hi, t1, t2, t3, t4⟩ :=
        (h6 a ha b hb q5 q6 c hc d hd s5 s6).1 ⟨ri, hri, q1, q2, s1, s2⟩
      refine ⟨_, (mem_tilesFromVec n g v _).2 ⟨i, hi, rfl⟩, ?_⟩
      simp only [Tile.region, Set.mem_prod, Set.mem_Icc]
      rw [(hT i).1] at t1
      rw [(hT i).2.1] at t2
      rw [(hT i).2.2.1] at t3
      rw [(hT i).2.2.2] at t4
      exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
    · rintro ⟨s, hs, hp⟩
      obtain ⟨i, hi, rfl⟩ := (mem_tilesFromVec n g v s).1 hs
      have hlt := h4 i hi
      simp only [Tile.region, Set.mem_prod, Set.mem_Icc] at hp
      obtain ⟨a, ha, b, hb, q1, q2, q3, q4, q5, q6⟩ := exists_adjacent (2 * rs.length + 2 * n)
        (endptVal rs n v 0) (2 * rs.length + 2 * i) (2 * rs.length + 2 * i + 1)
        (by omega) (by omega) p.1
        (by rw [(hT i).1]; exact hp.1.1) (by rw [(hT i).2.1]; exact hp.1.2) hlt.1
      obtain ⟨c, hc, d, hd, s1, s2, s3, s4, s5, s6⟩ := exists_adjacent (2 * rs.length + 2 * n)
        (endptVal rs n v 1) (2 * rs.length + 2 * i) (2 * rs.length + 2 * i + 1)
        (by omega) (by omega) p.2
        (by rw [(hT i).2.2.1]; exact hp.2.1) (by rw [(hT i).2.2.2]; exact hp.2.2) hlt.2
      obtain ⟨r, hr, t1, t2, t3, t4⟩ :=
        (h6 a ha b hb q5 q6 c hc d hd s5 s6).2 ⟨i, hi, q1, q2, s1, s2⟩
      have hRv := endptVal_rect rs n v r hr
      refine ⟨rs[r], List.getElem_mem hr, ?_⟩
      simp only [Rect.region, Set.mem_prod, Set.mem_Icc]
      rw [hRv.1] at t1
      rw [hRv.2.1] at t2
      rw [hRv.2.2.1] at t3
      rw [hRv.2.2.2] at t4
      exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

lemma valValid_of_covers (rs : List Rect) (k n : ℕ) (g : ℕ → ℕ) (v : ℕ → ℝ)
    (hR : ∀ r ∈ rs, r.left < r.right ∧ r.bottom < r.top)
    (hcov : Covers rs k (tilesFromVec n g v)) :
    CombValidG rs.length n k g (endptVal rs n v 0) (endptVal rs n v 1) := by
  obtain ⟨c1, c2, c3, c4⟩ := hcov
  have hT := endptVal_tile rs n v
  have hmem : ∀ i < n, (⟨g i, v (3 * i), v (3 * i + 1), v (3 * i + 2)⟩ : Tile) ∈
      tilesFromVec n g v := fun i hi => (mem_tilesFromVec n g v _).2 ⟨i, hi, rfl⟩
  have hside : ∀ i < n, 0 < v (3 * i + 2) := fun i hi => (c1 _ (hmem i hi)).2
  refine ⟨fun i hi => (c1 _ (hmem i hi)).1, ?_, ?_, ?_, ?_, ?_⟩
  · intro c hc
    obtain ⟨s, hs, hsg⟩ := c2 c hc
    obtain ⟨i, hi, rfl⟩ := (mem_tilesFromVec n g v s).1 hs
    exact ⟨i, hi, hsg⟩
  · intro r hr
    have hv := endptVal_rect rs n v r hr
    have := hR rs[r] (List.getElem_mem hr)
    rw [hv.1, hv.2.1, hv.2.2.1, hv.2.2.2]
    exact this
  · intro i hi
    rw [(hT i).1, (hT i).2.1, (hT i).2.2.1, (hT i).2.2.2]
    have := hside i hi
    exact ⟨by linarith, by linarith⟩
  · intro i hi j hj hne
    simp only [(hT i).1, (hT i).2.1, (hT i).2.2.1, (hT i).2.2.2,
      (hT j).1, (hT j).2.1, (hT j).2.2.1, (hT j).2.2.2]
    have hd := c3 (g i) (c1 _ (hmem i hi)).1 (g j) (c1 _ (hmem j hj)).1 hne
    have hsep : TSep ⟨g i, v (3 * i), v (3 * i + 1), v (3 * i + 2)⟩
        ⟨g j, v (3 * j), v (3 * j + 1), v (3 * j + 2)⟩ :=
      sep_of_disjoint_interior _ _ (hside i hi) (hside j hj)
        (Set.disjoint_of_subset
          (interior_mono (tile_sub_part _ _ (hmem i hi)))
          (interior_mono (tile_sub_part _ _ (hmem j hj))) hd)
    exact hsep
  · intro a ha b hb hab hnb c hc d hd hcd hnd
    obtain ⟨p, hp1, hp2⟩ : ∃ p : Point, p.1 = (endptVal rs n v 0 a + endptVal rs n v 0 b) / 2 ∧
        p.2 = (endptVal rs n v 1 c + endptVal rs n v 1 d) / 2 := ⟨(_, _), rfl, rfl⟩
    constructor
    · rintro ⟨r, hr, q1, q2, q3, q4⟩
      have hv := endptVal_rect rs n v r hr
      have hp : p ∈ region rs := by
        refine ⟨rs[r], List.getElem_mem hr, ?_⟩
        simp only [Rect.region, Set.mem_prod, Set.mem_Icc]
        rw [hv.1] at q1
        rw [hv.2.1] at q2
        rw [hv.2.2.1] at q3
        rw [hv.2.2.2] at q4
        exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
      rw [c4] at hp
      obtain ⟨s, hs, hps⟩ := hp
      obtain ⟨i, hi, rfl⟩ := (mem_tilesFromVec n g v s).1 hs
      simp only [Tile.region, Set.mem_prod, Set.mem_Icc] at hps
      refine ⟨i, hi, ?_, ?_, ?_, ?_⟩
      · by_contra hcon
        exact hnb (2 * rs.length + 2 * i) (by omega)
          ⟨not_le.1 hcon, by rw [(hT i).1]; linarith [hps.1.1]⟩
      · by_contra hcon
        exact hnb (2 * rs.length + 2 * i + 1) (by omega)
          ⟨by rw [(hT i).2.1]; linarith [hps.1.2], not_le.1 hcon⟩
      · by_contra hcon
        exact hnd (2 * rs.length + 2 * i) (by omega)
          ⟨not_le.1 hcon, by rw [(hT i).2.2.1]; linarith [hps.2.1]⟩
      · by_contra hcon
        exact hnd (2 * rs.length + 2 * i + 1) (by omega)
          ⟨by rw [(hT i).2.2.2]; linarith [hps.2.2], not_le.1 hcon⟩
    · rintro ⟨i, hi, q1, q2, q3, q4⟩
      have hp : p ∈ {p : Point | ∃ s ∈ tilesFromVec n g v, p ∈ s.region} := by
        refine ⟨_, hmem i hi, ?_⟩
        simp only [Tile.region, Set.mem_prod, Set.mem_Icc]
        rw [(hT i).1] at q1
        rw [(hT i).2.1] at q2
        rw [(hT i).2.2.1] at q3
        rw [(hT i).2.2.2] at q4
        exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
      rw [← c4] at hp
      obtain ⟨r0, hr0, hps⟩ := hp
      obtain ⟨r, hr, rfl⟩ := List.mem_iff_getElem.1 hr0
      have hv := endptVal_rect rs n v r hr
      simp only [Rect.region, Set.mem_prod, Set.mem_Icc] at hps
      refine ⟨r, hr, ?_, ?_, ?_, ?_⟩
      · by_contra hcon
        exact hnb (2 * r) (by omega) ⟨not_le.1 hcon, by rw [hv.1]; linarith [hps.1.1]⟩
      · by_contra hcon
        exact hnb (2 * r + 1) (by omega) ⟨by rw [hv.2.1]; linarith [hps.1.2], not_le.1 hcon⟩
      · by_contra hcon
        exact hnd (2 * r) (by omega) ⟨not_le.1 hcon, by rw [hv.2.2.1]; linarith [hps.2.1]⟩
      · by_contra hcon
        exact hnd (2 * r + 1) (by omega) ⟨by rw [hv.2.2.2]; linarith [hps.2.2], not_le.1 hcon⟩

end Geometry

/-- Soundness of a SAT witness. -/
theorem covers_of_combValid_and_order (rs : List Rect) (k n : ℕ)
    (hR : ∀ r ∈ rs, r.left < r.right ∧ r.bottom < r.top)
    (g rX rY : ℕ → ℕ) (v : ℕ → ℝ)
    (hC : CombValid rs.length n k g rX rY)
    (hO : SatisfiesOrder rs n rX rY v) :
    Covers rs k (tilesFromVec n g v) := by
  have _ := hR
  obtain ⟨o1, o2, o3, o4⟩ := hO
  apply covers_of_valValid
  exact combValidG_transfer _ _ _ _ rX rY _ _ (lt_iff_of_order _ rX _ o1 o2)
    (lt_iff_of_order _ rY _ o3 o4) hC

lemma arrangement_of_covers (rs : List Rect) (k : ℕ) (ts : List Tile)
    (hR : ∀ r ∈ rs, r.left < r.right ∧ r.bottom < r.top) (hcov : Covers rs k ts) :
    ∃ (g rX rY : ℕ → ℕ) (v : ℕ → ℝ), (∀ i < ts.length, g i < k) ∧
      (∀ u < 2 * rs.length + 2 * ts.length, rX u < 2 * rs.length + 2 * ts.length) ∧
      (∀ u < 2 * rs.length + 2 * ts.length, rY u < 2 * rs.length + 2 * ts.length) ∧
      CombValid rs.length ts.length k g rX rY ∧ SatisfiesOrder rs ts.length rX rY v := by
  obtain ⟨g, hg⟩ : ∃ g : ℕ → ℕ, ∀ i, g i = (ts.getD i ⟨0, 0, 0, 0⟩).group := ⟨_, fun _ => rfl⟩
  obtain ⟨v, hv⟩ : ∃ v : ℕ → ℝ, ∀ j, v j = if j % 3 = 0 then (ts.getD (j / 3) ⟨0, 0, 0, 0⟩).x
      else if j % 3 = 1 then (ts.getD (j / 3) ⟨0, 0, 0, 0⟩).y
      else (ts.getD (j / 3) ⟨0, 0, 0, 0⟩).side := ⟨_, fun _ => rfl⟩
  have hts : tilesFromVec ts.length g v = ts := by
    apply List.ext_getElem
    · simp [tilesFromVec]
    · intro i h1 h2
      have e1 : 3 * i / 3 = i := by omega
      have e2 : 3 * i % 3 = 0 := by omega
      have e3 : (3 * i + 1) / 3 = i := by omega
      have e4 : (3 * i + 1) % 3 = 1 := by omega
      have e5 : (3 * i + 2) / 3 = i := by omega
      have e6 : (3 * i + 2) % 3 = 2 := by omega
      simp only [tilesFromVec, List.getElem_map, List.getElem_range, hg, hv, e1, e2, e3, e4, e5,
        e6, if_true, one_ne_zero, if_false, List.getD_eq_getElem _ _ h2]
      simp
  have hcov' : Covers rs k (tilesFromVec ts.length g v) := by rw [hts]; exact hcov
  have hV := valValid_of_covers rs k ts.length g v hR hcov'
  obtain ⟨rX, bX, iX, eX⟩ := exists_rank (2 * rs.length + 2 * ts.length) (endptVal rs ts.length v 0)
  obtain ⟨rY, bY, iY, eY⟩ := exists_rank (2 * rs.length + 2 * ts.length) (endptVal rs ts.length v 1)
  refine ⟨g, rX, rY, v, hV.1, bX, bY, ?_, ?_⟩
  · exact combValidG_transfer _ _ _ _ _ _ rX rY (fun u hu w hw => (iX u hu w hw).symm)
      (fun u hu w hw => (iY u hu w hw).symm) hV
  · exact ⟨eX, fun u hu w hw => (iX u hu w hw).1, eY, fun u hu w hw => (iY u hu w hw).1⟩

/-! Motzkin certificates are sound -/

section Motzkin

def sum3 (E : ℕ) (F : ℕ → ℕ → ℕ → ℝ) : ℝ :=
  ∑ ax ∈ Finset.range 2, ∑ u ∈ Finset.range E, ∑ w ∈ Finset.range E, F ax u w

lemma sum3_congr {E : ℕ} {F G : ℕ → ℕ → ℕ → ℝ}
    (h : ∀ ax < 2, ∀ u < E, ∀ w < E, F ax u w = G ax u w) : sum3 E F = sum3 E G :=
  Finset.sum_congr rfl (fun ax hax => Finset.sum_congr rfl (fun u hu =>
    Finset.sum_congr rfl (fun w hw =>
      h ax (Finset.mem_range.1 hax) u (Finset.mem_range.1 hu) w (Finset.mem_range.1 hw))))

lemma sum3_nonpos {E : ℕ} {F : ℕ → ℕ → ℕ → ℝ}
    (h : ∀ ax < 2, ∀ u < E, ∀ w < E, F ax u w ≤ 0) : sum3 E F ≤ 0 :=
  Finset.sum_nonpos (fun ax hax => Finset.sum_nonpos (fun u hu =>
    Finset.sum_nonpos (fun w hw =>
      h ax (Finset.mem_range.1 hax) u (Finset.mem_range.1 hu) w (Finset.mem_range.1 hw))))

lemma sum3_eq_zero {E : ℕ} {F : ℕ → ℕ → ℕ → ℝ}
    (h : ∀ ax < 2, ∀ u < E, ∀ w < E, F ax u w = 0) : sum3 E F = 0 :=
  Finset.sum_eq_zero (fun ax hax => Finset.sum_eq_zero (fun u hu =>
    Finset.sum_eq_zero (fun w hw =>
      h ax (Finset.mem_range.1 hax) u (Finset.mem_range.1 hu) w (Finset.mem_range.1 hw))))

lemma sum_le_single_of_nonpos {ι : Type} (s : Finset ι) (f : ι → ℝ) (h : ∀ i ∈ s, f i ≤ 0)
    (i : ι) (hi : i ∈ s) : ∑ j ∈ s, f j ≤ f i := by
  have h2 := Finset.single_le_sum (f := fun j => - f j) (s := s)
    (fun j hj => by have := h j hj; show 0 ≤ - f j; linarith) hi
  simp only [Finset.sum_neg_distrib] at h2
  linarith

lemma sum3_neg {E : ℕ} {F : ℕ → ℕ → ℕ → ℝ}
    (h : ∀ ax < 2, ∀ u < E, ∀ w < E, F ax u w ≤ 0)
    (ax : ℕ) (hax : ax < 2) (u : ℕ) (hu : u < E) (w : ℕ) (hw : w < E) (hneg : F ax u w < 0) :
    sum3 E F < 0 := by
  have s1 := sum_le_single_of_nonpos (Finset.range 2)
    (fun ax => ∑ u ∈ Finset.range E, ∑ w ∈ Finset.range E, F ax u w)
    (fun ax hax => Finset.sum_nonpos (fun u hu => Finset.sum_nonpos (fun w hw =>
      h ax (Finset.mem_range.1 hax) u (Finset.mem_range.1 hu) w (Finset.mem_range.1 hw))))
    ax (Finset.mem_range.2 hax)
  have s2 := sum_le_single_of_nonpos (Finset.range E)
    (fun u => ∑ w ∈ Finset.range E, F ax u w)
    (fun u hu => Finset.sum_nonpos (fun w hw =>
      h ax hax u (Finset.mem_range.1 hu) w (Finset.mem_range.1 hw)))
    u (Finset.mem_range.2 hu)
  have s3 := sum_le_single_of_nonpos (Finset.range E) (fun w => F ax u w)
    (fun w hw => h ax hax u hu w (Finset.mem_range.1 hw)) w (Finset.mem_range.2 hw)
  unfold sum3
  linarith

lemma sum3_sum (E J : ℕ) (F : ℕ → ℕ → ℕ → ℕ → ℝ) :
    sum3 E (fun ax u w => ∑ j ∈ Finset.range J, F ax u w j) =
      ∑ j ∈ Finset.range J, sum3 E (fun ax u w => F ax u w j) := by
  symm
  unfold sum3
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun ax _ => ?_)
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun u _ => ?_)
  rw [Finset.sum_comm]

lemma sum3_add (E : ℕ) (F G : ℕ → ℕ → ℕ → ℝ) :
    sum3 E (fun ax u w => F ax u w + G ax u w) = sum3 E F + sum3 E G := by
  simp only [sum3, Finset.sum_add_distrib]

lemma sum3_mul (E : ℕ) (F : ℕ → ℕ → ℕ → ℝ) (c : ℝ) :
    sum3 E (fun ax u w => F ax u w * c) = sum3 E F * c := by
  simp only [sum3, Finset.sum_mul]

def rAxF (rX rY : ℕ → ℕ) (ax : ℕ) : ℕ → ℕ := if ax = 0 then rX else rY

def motzRhs (rs : List Rect) (n : ℕ) (y : ℕ → ℕ → ℕ → ℤ) (z : ℕ → ℕ → ℕ → ℕ) : ℝ :=
  ∑ t ∈ Finset.range (4 * rs.length),
    ((∑ ax ∈ Finset.range 2, ∑ u ∈ Finset.range (2 * rs.length + 2 * n),
        ∑ w ∈ Finset.range (2 * rs.length + 2 * n),
        (y ax u w + (z ax u w : ℤ)) *
          (endptConstCoeff rs.length ax u t - endptConstCoeff rs.length ax w t) : ℤ) : ℝ) *
    (rectCoords rs).getD t 0

lemma validMotzkinCert_iff (rs : List Rect) (n : ℕ) (rX rY : ℕ → ℕ)
    (y : ℕ → ℕ → ℕ → ℤ) (z : ℕ → ℕ → ℕ → ℕ) :
    ValidMotzkinCert rs n rX rY y z ↔
    (∀ ax < 2, ∀ u < 2 * rs.length + 2 * n, ∀ w < 2 * rs.length + 2 * n,
      rAxF rX rY ax u ≠ rAxF rX rY ax w → y ax u w = 0) ∧
    (∀ ax < 2, ∀ u < 2 * rs.length + 2 * n, ∀ w < 2 * rs.length + 2 * n,
      ¬(rAxF rX rY ax u < rAxF rX rY ax w) → z ax u w = 0) ∧
    (∀ j < 3 * n,
      ∑ ax ∈ Finset.range 2, ∑ u ∈ Finset.range (2 * rs.length + 2 * n),
        ∑ w ∈ Finset.range (2 * rs.length + 2 * n),
        (y ax u w + (z ax u w : ℤ)) *
          (endptVarCoeff rs.length ax u j - endptVarCoeff rs.length ax w j) = 0) ∧
    (((∃ ax < 2, ∃ u < 2 * rs.length + 2 * n, ∃ w < 2 * rs.length + 2 * n, 0 < z ax u w) ∧
        0 ≤ motzRhs rs n y z) ∨
     ((∀ ax < 2, ∀ u < 2 * rs.length + 2 * n, ∀ w < 2 * rs.length + 2 * n, z ax u w = 0) ∧
        motzRhs rs n y z ≠ 0)) := Iff.rfl

lemma satisfiesOrder_iff (rs : List Rect) (n : ℕ) (rX rY : ℕ → ℕ) (v : ℕ → ℝ) :
    SatisfiesOrder rs n rX rY v ↔
    (∀ ax < 2, ∀ u < 2 * rs.length + 2 * n, ∀ w < 2 * rs.length + 2 * n,
      (rAxF rX rY ax u = rAxF rX rY ax w → endptVal rs n v ax u = endptVal rs n v ax w) ∧
      (rAxF rX rY ax u < rAxF rX rY ax w → endptVal rs n v ax u < endptVal rs n v ax w)) := by
  constructor
  · rintro ⟨o1, o2, o3, o4⟩ ax hax u hu w hw
    interval_cases ax
    · exact ⟨o1 u hu w hw, o2 u hu w hw⟩
    · exact ⟨o3 u hu w hw, o4 u hu w hw⟩
  · intro h
    exact ⟨fun u hu w hw => (h 0 (by norm_num) u hu w hw).1,
      fun u hu w hw => (h 0 (by norm_num) u hu w hw).2,
      fun u hu w hw => (h 1 (by norm_num) u hu w hw).1,
      fun u hu w hw => (h 1 (by norm_num) u hu w hw).2⟩

/-- The weighted sum of all constraint left-hand sides equals the Motzkin right-hand side. -/
lemma motzkin_identity (rs : List Rect) (n : ℕ) (y : ℕ → ℕ → ℕ → ℤ) (z : ℕ → ℕ → ℕ → ℕ)
    (v : ℕ → ℝ)
    (hvar : ∀ j < 3 * n,
      ∑ ax ∈ Finset.range 2, ∑ u ∈ Finset.range (2 * rs.length + 2 * n),
        ∑ w ∈ Finset.range (2 * rs.length + 2 * n),
        (y ax u w + (z ax u w : ℤ)) *
          (endptVarCoeff rs.length ax u j - endptVarCoeff rs.length ax w j) = 0) :
    sum3 (2 * rs.length + 2 * n) (fun ax u w => ((y ax u w : ℝ) + (z ax u w : ℝ)) *
      (endptVal rs n v ax u - endptVal rs n v ax w)) = motzRhs rs n y z := by
  have step1 : sum3 (2 * rs.length + 2 * n) (fun ax u w => ((y ax u w : ℝ) + (z ax u w : ℝ)) *
      (endptVal rs n v ax u - endptVal rs n v ax w)) =
      sum3 (2 * rs.length + 2 * n) (fun ax u w =>
        ∑ j ∈ Finset.range (3 * n), ((y ax u w : ℝ) + (z ax u w : ℝ)) *
          ((endptVarCoeff rs.length ax u j : ℝ) - (endptVarCoeff rs.length ax w j : ℝ)) * v j +
        ∑ t ∈ Finset.range (4 * rs.length), ((y ax u w : ℝ) + (z ax u w : ℝ)) *
          ((endptConstCoeff rs.length ax u t : ℝ) - (endptConstCoeff rs.length ax w t : ℝ)) *
            (rectCoords rs).getD t 0) := by
    apply sum3_congr
    intro ax _ u hu w hw
    rw [endptVal_linear rs n v ax u hu, endptVal_linear rs n v ax w hw]
    simp only [mul_sub, sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, mul_assoc]
    ring
  rw [step1, sum3_add, sum3_sum, sum3_sum]
  simp only [sum3_mul]
  have hz : ∀ j ∈ Finset.range (3 * n), sum3 (2 * rs.length + 2 * n) (fun ax u w =>
      ((y ax u w : ℝ) + (z ax u w : ℝ)) *
        ((endptVarCoeff rs.length ax u j : ℝ) - (endptVarCoeff rs.length ax w j : ℝ))) * v j
      = 0 := by
    intro j hj
    have h2 := congrArg (Int.cast : ℤ → ℝ) (hvar j (Finset.mem_range.1 hj))
    push_cast at h2
    unfold sum3
    rw [h2, zero_mul]
  rw [Finset.sum_eq_zero hz, zero_add]
  unfold motzRhs sum3
  push_cast
  rfl

lemma motzkin_contra (rs : List Rect) (n : ℕ) (rX rY : ℕ → ℕ)
    (y : ℕ → ℕ → ℕ → ℤ) (z : ℕ → ℕ → ℕ → ℕ) (v : ℕ → ℝ)
    (hM : ValidMotzkinCert rs n rX rY y z) (hO : SatisfiesOrder rs n rX rY v) : False := by
  rw [validMotzkinCert_iff] at hM
  rw [satisfiesOrder_iff] at hO
  obtain ⟨hy, hz, hvar, hfin⟩ := hM
  have hA := motzkin_identity rs n y z v hvar
  have hterm : ∀ ax < 2, ∀ u < 2 * rs.length + 2 * n, ∀ w < 2 * rs.length + 2 * n,
      ((y ax u w : ℝ) + (z ax u w : ℝ)) * (endptVal rs n v ax u - endptVal rs n v ax w) ≤ 0 := by
    intro ax hax u hu w hw
    rcases lt_trichotomy (rAxF rX rY ax u) (rAxF rX rY ax w) with h | h | h
    · have hy0 := hy ax hax u hu w hw (ne_of_lt h)
      have := (hO ax hax u hu w hw).2 h
      rw [hy0, Int.cast_zero, zero_add]
      exact mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) (by linarith)
    · rw [(hO ax hax u hu w hw).1 h]; simp
    · have hy0 := hy ax hax u hu w hw (ne_of_gt h)
      have hz0 := hz ax hax u hu w hw (by omega)
      simp [hy0, hz0]
  rcases hfin with ⟨⟨ax, hax, u, hu, w, hw, hzpos⟩, hrhs⟩ | ⟨hz0, hrhs⟩
  · have hlt : rAxF rX rY ax u < rAxF rX rY ax w := by
      by_contra hn
      have := hz ax hax u hu w hw hn
      omega
    have hy0 := hy ax hax u hu w hw (ne_of_lt hlt)
    have hneg := sum3_neg hterm ax hax u hu w hw (by
      have := (hO ax hax u hu w hw).2 hlt
      rw [hy0, Int.cast_zero, zero_add]
      exact mul_neg_of_pos_of_neg (by exact_mod_cast hzpos) (by linarith))
    linarith
  · have hzero : sum3 (2 * rs.length + 2 * n) (fun ax u w => ((y ax u w : ℝ) + (z ax u w : ℝ)) *
        (endptVal rs n v ax u - endptVal rs n v ax w)) = 0 := by
      apply sum3_eq_zero
      intro ax hax u hu w hw
      by_cases h : rAxF rX rY ax u = rAxF rX rY ax w
      · rw [(hO ax hax u hu w hw).1 h]; simp
      · simp [hy ax hax u hu w hw h, hz0 ax hax u hu w hw]
    exact hrhs (by rw [← hA]; exact hzero)

end Motzkin

/-- Soundness of Motzkin UNSAT certificates. -/
theorem not_covers_of_motzkin_all (rs : List Rect) (k n : ℕ)
    (hR : ∀ r ∈ rs, r.left < r.right ∧ r.bottom < r.top)
    (hAll : ∀ (g rX rY : ℕ → ℕ),
      (∀ i < n, g i < k) →
      (∀ u < 2 * rs.length + 2 * n, rX u < 2 * rs.length + 2 * n) →
      (∀ u < 2 * rs.length + 2 * n, rY u < 2 * rs.length + 2 * n) →
      CombValid rs.length n k g rX rY →
      ∃ (y : ℕ → ℕ → ℕ → ℤ) (z : ℕ → ℕ → ℕ → ℕ), ValidMotzkinCert rs n rX rY y z) :
    ¬ ∃ ts : List Tile, Covers rs k ts ∧ ts.length = n := by
  rintro ⟨ts, hcov, rfl⟩
  obtain ⟨g, rX, rY, v, hg, bX, bY, hC, hO⟩ := arrangement_of_covers rs k ts hR hcov
  obtain ⟨y, z, hM⟩ := hAll g rX rY hg bX bY hC
  exact motzkin_contra rs _ rX rY y z v hM hO

/-! Existence of a finite cover -/

section Existence

def RIn (b r : Rect) : Prop :=
  r.left ≤ b.left ∧ b.right ≤ r.right ∧ r.bottom ≤ b.bottom ∧ b.top ≤ r.top

def ROut (b R : Rect) : Prop :=
  b.right ≤ R.left ∨ R.right ≤ b.left ∨ b.top ≤ R.bottom ∨ R.top ≤ b.bottom

def TIn (s : Tile) (b : Rect) : Prop :=
  b.left ≤ s.x ∧ s.x + s.side ≤ b.right ∧ b.bottom ≤ s.y ∧ s.y + s.side ≤ b.top

def RNd (b : Rect) : Prop := b.left < b.right ∧ b.bottom < b.top

lemma pos1 (a b s : ℝ) (hs : 0 < s) (hab : s ≤ b - a) :
    ∃ L : List ℝ, (∀ x ∈ L, a ≤ x ∧ x + s ≤ b) ∧
      ∀ p, a ≤ p → p ≤ b → ∃ x ∈ L, x ≤ p ∧ p ≤ x + s := by
  refine ⟨(List.range (⌊(b - a) / s⌋₊ + 1)).map (fun i : ℕ => min (a + i * s) (b - s)), ?_, ?_⟩
  · intro x hx
    simp only [List.mem_map, List.mem_range] at hx
    obtain ⟨i, _, rfl⟩ := hx
    have h0 : (0 : ℝ) ≤ i * s := by positivity
    exact ⟨le_min (by linarith) (by linarith), by linarith [min_le_right (a + i * s) (b - s)]⟩
  · intro p hp1 hp2
    have hi1 : ((⌊(p - a) / s⌋₊ : ℕ) : ℝ) ≤ (p - a) / s :=
      Nat.floor_le (div_nonneg (by linarith) hs.le)
    have hi2 : (p - a) / s < (⌊(p - a) / s⌋₊ : ℕ) + 1 := Nat.lt_floor_add_one _
    have hi3 : ⌊(p - a) / s⌋₊ ≤ ⌊(b - a) / s⌋₊ :=
      Nat.floor_le_floor (div_le_div_of_nonneg_right (by linarith) hs.le)
    rw [le_div_iff₀ hs] at hi1
    rw [div_lt_iff₀ hs] at hi2
    refine ⟨min (a + (⌊(p - a) / s⌋₊ : ℕ) * s) (b - s),
      List.mem_map.2 ⟨⌊(p - a) / s⌋₊, List.mem_range.2 (by omega), rfl⟩, ?_, ?_⟩
    · exact le_trans (min_le_left _ _) (by linarith)
    · rcases min_cases (a + (⌊(p - a) / s⌋₊ : ℕ) * s) (b - s) with ⟨h, _⟩ | ⟨h, _⟩ <;>
        rw [h] <;> linarith

lemma rect_cover (g : ℕ) (b : Rect) (hb : RNd b) :
    ∃ L : List Tile, (∀ s ∈ L, s.group = g ∧ 0 < s.side ∧ TIn s b) ∧
      ∀ p ∈ b.region, ∃ s ∈ L, p ∈ s.region := by
  have hs : 0 < min (b.right - b.left) (b.top - b.bottom) :=
    lt_min (by linarith [hb.1]) (by linarith [hb.2])
  obtain ⟨Lx, hx1, hx2⟩ := pos1 b.left b.right _ hs (min_le_left _ _)
  obtain ⟨Ly, hy1, hy2⟩ := pos1 b.bottom b.top _ hs (min_le_right _ _)
  refine ⟨Lx.flatMap (fun x => Ly.map (fun y =>
    (⟨g, x, y, min (b.right - b.left) (b.top - b.bottom)⟩ : Tile))), ?_, ?_⟩
  · intro s hs'
    simp only [List.mem_flatMap, List.mem_map] at hs'
    obtain ⟨x, hx, y, hy, rfl⟩ := hs'
    exact ⟨rfl, hs, (hx1 x hx).1, (hx1 x hx).2, (hy1 y hy).1, (hy1 y hy).2⟩
  · intro p hp
    simp only [Rect.region, Set.mem_prod, Set.mem_Icc] at hp
    obtain ⟨x, hx, hxa, hxb⟩ := hx2 p.1 hp.1.1 hp.1.2
    obtain ⟨y, hy, hya, hyb⟩ := hy2 p.2 hp.2.1 hp.2.2
    exact ⟨⟨g, x, y, _⟩, List.mem_flatMap.2 ⟨x, hx, List.mem_map.2 ⟨y, hy, rfl⟩⟩,
      ⟨⟨hxa, hxb⟩, ⟨hya, hyb⟩⟩⟩

lemma boxes_cover (L : List (ℕ × Rect)) (hL : ∀ gb ∈ L, RNd gb.2) :
    ∃ ts : List Tile, (∀ s ∈ ts, ∃ gb ∈ L, s.group = gb.1 ∧ 0 < s.side ∧ TIn s gb.2) ∧
      (∀ gb ∈ L, ∀ p ∈ gb.2.region, ∃ s ∈ ts, s.group = gb.1 ∧ p ∈ s.region) := by
  induction L with
  | nil => exact ⟨[], by simp, by simp⟩
  | cons gb L ih =>
    obtain ⟨ts, h1, h2⟩ := ih (fun x hx => hL x (by simp [hx]))
    obtain ⟨L0, k1, k2⟩ := rect_cover gb.1 gb.2 (hL gb (by simp))
    refine ⟨L0 ++ ts, ?_, ?_⟩
    · intro s hs
      rcases List.mem_append.1 hs with h | h
      · exact ⟨gb, by simp, k1 s h⟩
      · obtain ⟨x, hx, hh⟩ := h1 s h
        exact ⟨x, by simp [hx], hh⟩
    · intro x hx p hp
      rcases List.mem_cons.1 hx with h | h
      · subst h
        obtain ⟨s, hs, hps⟩ := k2 p hp
        exact ⟨s, List.mem_append.2 (Or.inl hs), (k1 s hs).1, hps⟩
      · obtain ⟨s, hs, hh⟩ := h2 x h p hp
        exact ⟨s, List.mem_append.2 (Or.inr hs), hh⟩

lemma pieces_one (R r : Rect) (hr : RNd r) :
    ∃ Lp : List (ℕ × Rect), (∀ gb ∈ Lp, gb.1 = 0 ∧ RNd gb.2 ∧ RIn gb.2 r ∧ ROut gb.2 R) ∧
      (∀ p ∈ r.region, p ∉ R.region → ∃ gb ∈ Lp, p ∈ gb.2.region) := by
  classical
  obtain ⟨h1, h2⟩ := hr
  refine ⟨(if r.left < R.left then [(0, ⟨r.left, r.bottom, min r.right R.left, r.top⟩)] else []) ++
    ((if R.right < r.right then [(0, ⟨max r.left R.right, r.bottom, r.right, r.top⟩)] else []) ++
    ((if r.bottom < R.bottom then [(0, ⟨r.left, r.bottom, r.right, min r.top R.bottom⟩)] else []) ++
    (if R.top < r.top then [(0, ⟨r.left, max r.bottom R.top, r.right, r.top⟩)] else []))), ?_, ?_⟩
  · intro gb hgb
    rcases List.mem_append.1 hgb with h | h
    · split_ifs at h with hc
      · rw [List.mem_singleton] at h; subst h
        exact ⟨rfl, ⟨lt_min h1 hc, h2⟩, ⟨le_refl _, min_le_left _ _, le_refl _, le_refl _⟩,
          Or.inl (min_le_right _ _)⟩
      · simp at h
    rcases List.mem_append.1 h with h | h
    · split_ifs at h with hc
      · rw [List.mem_singleton] at h; subst h
        exact ⟨rfl, ⟨max_lt h1 hc, h2⟩, ⟨le_max_left _ _, le_refl _, le_refl _, le_refl _⟩,
          Or.inr (Or.inl (le_max_right _ _))⟩
      · simp at h
    rcases List.mem_append.1 h with h | h
    · split_ifs at h with hc
      · rw [List.mem_singleton] at h; subst h
        exact ⟨rfl, ⟨h1, lt_min h2 hc⟩, ⟨le_refl _, le_refl _, le_refl _, min_le_left _ _⟩,
          Or.inr (Or.inr (Or.inl (min_le_right _ _)))⟩
      · simp at h
    · split_ifs at h with hc
      · rw [List.mem_singleton] at h; subst h
        exact ⟨rfl, ⟨h1, max_lt h2 hc⟩, ⟨le_refl _, le_refl _, le_max_left _ _, le_refl _⟩,
          Or.inr (Or.inr (Or.inr (le_max_right _ _)))⟩
      · simp at h
  · intro p hp hpR
    simp only [Rect.region, Set.mem_prod, Set.mem_Icc] at hp hpR
    obtain ⟨⟨p1, p2⟩, ⟨p3, p4⟩⟩ := hp
    by_cases hA : p.1 < R.left
    · have hc : r.left < R.left := by linarith
      refine ⟨(0, ⟨r.left, r.bottom, min r.right R.left, r.top⟩), by simp [hc], ?_⟩
      simp only [Rect.region, Set.mem_prod, Set.mem_Icc]
      exact ⟨⟨p1, le_min p2 hA.le⟩, ⟨p3, p4⟩⟩
    by_cases hB : R.right < p.1
    · have hc : R.right < r.right := by linarith
      refine ⟨(0, ⟨max r.left R.right, r.bottom, r.right, r.top⟩), by simp [hc], ?_⟩
      simp only [Rect.region, Set.mem_prod, Set.mem_Icc]
      exact ⟨⟨max_le p1 hB.le, p2⟩, ⟨p3, p4⟩⟩
    by_cases hC : p.2 < R.bottom
    · have hc : r.bottom < R.bottom := by linarith
      refine ⟨(0, ⟨r.left, r.bottom, r.right, min r.top R.bottom⟩), by simp [hc], ?_⟩
      simp only [Rect.region, Set.mem_prod, Set.mem_Icc]
      exact ⟨⟨p1, p2⟩, ⟨p3, le_min p4 hC.le⟩⟩
    by_cases hD : R.top < p.2
    · have hc : R.top < r.top := by linarith
      refine ⟨(0, ⟨r.left, max r.bottom R.top, r.right, r.top⟩), by simp [hc], ?_⟩
      simp only [Rect.region, Set.mem_prod, Set.mem_Icc]
      exact ⟨⟨p1, p2⟩, ⟨max_le p3 hD.le, p4⟩⟩
    exact absurd ⟨⟨not_lt.1 hA, not_lt.1 hB⟩, ⟨not_lt.1 hC, not_lt.1 hD⟩⟩ hpR

lemma pieces_all (R : Rect) (rs : List Rect) (hrs : ∀ r ∈ rs, RNd r) :
    ∃ Lp : List (ℕ × Rect),
      (∀ gb ∈ Lp, gb.1 = 0 ∧ RNd gb.2 ∧ (∃ r ∈ rs, RIn gb.2 r) ∧ ROut gb.2 R) ∧
      (∀ r ∈ rs, ∀ p ∈ r.region, p ∉ R.region → ∃ gb ∈ Lp, p ∈ gb.2.region) := by
  induction rs with
  | nil => exact ⟨[], by simp, by simp⟩
  | cons r rs ih =>
    obtain ⟨L1, a1, a2⟩ := ih (fun x hx => hrs x (by simp [hx]))
    obtain ⟨L0, b1, b2⟩ := pieces_one R r (hrs r (by simp))
    refine ⟨L0 ++ L1, ?_, ?_⟩
    · intro gb hgb
      rcases List.mem_append.1 hgb with h | h
      · obtain ⟨c1, c2, c3, c4⟩ := b1 gb h
        exact ⟨c1, c2, ⟨r, by simp, c3⟩, c4⟩
      · obtain ⟨c1, c2, ⟨r', hr', c3⟩, c4⟩ := a1 gb h
        exact ⟨c1, c2, ⟨r', by simp [hr'], c3⟩, c4⟩
    · intro x hx p hp hpR
      rcases List.mem_cons.1 hx with h | h
      · subst h
        obtain ⟨gb, hgb, hh⟩ := b2 p hp hpR
        exact ⟨gb, List.mem_append.2 (Or.inl hgb), hh⟩
      · obtain ⟨gb, hgb, hh⟩ := a2 x h p hp hpR
        exact ⟨gb, List.mem_append.2 (Or.inr hgb), hh⟩

lemma strip_index (a w : ℝ) (k : ℕ) (hk : 0 < k) (hw : 0 < w) (x : ℝ) (h1 : a ≤ x)
    (h2 : x ≤ a + k * w) : ∃ j < k, a + j * w ≤ x ∧ x ≤ a + ((j : ℝ) + 1) * w := by
  have hi1 : ((⌊(x - a) / w⌋₊ : ℕ) : ℝ) ≤ (x - a) / w :=
    Nat.floor_le (div_nonneg (by linarith) hw.le)
  have hi2 : (x - a) / w < (⌊(x - a) / w⌋₊ : ℕ) + 1 := Nat.lt_floor_add_one _
  rw [le_div_iff₀ hw] at hi1
  rw [div_lt_iff₀ hw] at hi2
  by_cases hj : ⌊(x - a) / w⌋₊ < k
  · exact ⟨_, hj, by linarith, by linarith⟩
  · have hk' : (k : ℝ) ≤ (⌊(x - a) / w⌋₊ : ℕ) := by exact_mod_cast not_lt.1 hj
    have hkw : (k : ℝ) * w ≤ (⌊(x - a) / w⌋₊ : ℕ) * w := mul_le_mul_of_nonneg_right hk' hw.le
    have hc : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
      rw [Nat.cast_sub hk]; simp
    refine ⟨k - 1, by omega, ?_, ?_⟩
    · rw [hc]; nlinarith
    · rw [hc]; linarith

lemma TSep_symm {s t : Tile} (h : TSep s t) : TSep t s := by
  rcases h with h | h | h | h
  · exact Or.inr (Or.inl h)
  · exact Or.inl h
  · exact Or.inr (Or.inr (Or.inr h))
  · exact Or.inr (Or.inr (Or.inl h))

lemma TSep_of_in_out {s t : Tile} {bs bt R : Rect} (hs : TIn s bs) (ht : TIn t bt)
    (hin : RIn bs R) (hout : ROut bt R) : TSep s t := by
  obtain ⟨s1, s2, s3, s4⟩ := hs
  obtain ⟨t1, t2, t3, t4⟩ := ht
  obtain ⟨i1, i2, i3, i4⟩ := hin
  rcases hout with h | h | h | h
  · exact Or.inr (Or.inl (by linarith))
  · exact Or.inl (by linarith)
  · exact Or.inr (Or.inr (Or.inr (by linarith)))
  · exact Or.inr (Or.inr (Or.inl (by linarith)))

end Existence

/-- Existence of a finite cover. -/
theorem exists_cover (rs : List Rect) (k : ℕ) (hP : Polygon rs) (hk : 0 < k) :
    ∃ ts : List Tile, Covers rs k ts := by
  obtain ⟨hR, hconn, _⟩ := hP
  obtain ⟨p0, hp0⟩ := hconn.nonempty
  obtain ⟨R, hRm, _⟩ := interior_subset hp0
  have hRnd := hR R hRm
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  obtain ⟨w, hwdef⟩ : ∃ w : ℝ, w = (R.right - R.left) / k := ⟨_, rfl⟩
  have hw : 0 < w := by rw [hwdef]; exact div_pos (by linarith [hRnd.1]) hkR
  have hkw : R.left + k * w = R.right := by rw [hwdef]; field_simp; ring
  obtain ⟨Lp, hLp1, hLp2⟩ := pieces_all R rs hR
  obtain ⟨strip, hstrip⟩ : ∃ strip : ℕ → ℕ × Rect, ∀ j, strip j =
      (j, ⟨R.left + j * w, R.bottom, R.left + ((j : ℝ) + 1) * w, R.top⟩) := ⟨_, fun _ => rfl⟩
  have hstripIn : ∀ j < k, RIn (strip j).2 R := by
    intro j hj
    rw [hstrip]
    have h0 : (0 : ℝ) ≤ j * w := by positivity
    have h1 : ((j : ℝ) + 1) * w ≤ k * w :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hj) hw.le
    exact ⟨by show R.left ≤ R.left + j * w; linarith,
      by show R.left + ((j : ℝ) + 1) * w ≤ R.right; linarith, le_refl _, le_refl _⟩
  have hL : ∀ gb ∈ (List.range k).map strip ++ Lp, RNd gb.2 := by
    intro gb hgb
    rcases List.mem_append.1 hgb with h | h
    · obtain ⟨j, _, rfl⟩ := List.mem_map.1 h
      rw [hstrip]
      exact ⟨by show R.left + j * w < R.left + ((j : ℝ) + 1) * w; linarith, hRnd.2⟩
    · exact (hLp1 gb h).2.1
  obtain ⟨ts, hts1, hts2⟩ := boxes_cover _ hL
  have hstripmem : ∀ j < k, strip j ∈ (List.range k).map strip ++ Lp := fun j hj =>
    List.mem_append.2 (Or.inl (List.mem_map.2 ⟨j, List.mem_range.2 hj, rfl⟩))
  have hsg : ∀ j, (strip j).1 = j := fun j => by rw [hstrip]
  refine ⟨ts, ?_, ?_, ?_, ?_⟩
  · intro s hs
    obtain ⟨gb, hgb, hg, hside, _⟩ := hts1 s hs
    refine ⟨?_, hside⟩
    rcases List.mem_append.1 hgb with h | h
    · obtain ⟨j, hj, rfl⟩ := List.mem_map.1 h
      rw [hg, hsg]; exact List.mem_range.1 hj
    · rw [hg, (hLp1 gb h).1]; exact hk
  · intro g hg
    have hnd := hL _ (hstripmem g hg)
    obtain ⟨s, hs, hsg', _⟩ := hts2 _ (hstripmem g hg) ((strip g).2.left, (strip g).2.bottom)
      ⟨⟨le_refl _, hnd.1.le⟩, ⟨le_refl _, hnd.2.le⟩⟩
    exact ⟨s, hs, by rw [hsg', hsg]⟩
  · intro g _ h _ hgh
    apply disjoint_parts_of_sep ts _ g h hgh
    intro s hs t ht hne
    obtain ⟨gs, hgs, hg1, _, hin1⟩ := hts1 s hs
    obtain ⟨gt, hgt, hg2, _, hin2⟩ := hts1 t ht
    rcases List.mem_append.1 hgs with h1 | h1
    · obtain ⟨j, hj, rfl⟩ := List.mem_map.1 h1
      rcases List.mem_append.1 hgt with h2 | h2
      · obtain ⟨j', hj', rfl⟩ := List.mem_map.1 h2
        rw [hsg] at hg1 hg2
        rw [hstrip] at hin1 hin2
        obtain ⟨s1, s2, s3, s4⟩ := hin1
        obtain ⟨t1, t2, t3, t4⟩ := hin2
        have hjj : j ≠ j' := by rw [← hg1, ← hg2]; exact hne
        rcases Nat.lt_or_gt_of_ne hjj with hlt | hlt
        · have h1' : ((j : ℝ) + 1) * w ≤ j' * w :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast hlt) hw.le
          exact Or.inl (by
            have e1 : s.x + s.side ≤ R.left + ((j : ℝ) + 1) * w := s2
            have e2 : R.left + (j' : ℝ) * w ≤ t.x := t1
            linarith)
        · have h1' : ((j' : ℝ) + 1) * w ≤ j * w :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast hlt) hw.le
          exact Or.inr (Or.inl (by
            have e1 : t.x + t.side ≤ R.left + ((j' : ℝ) + 1) * w := t2
            have e2 : R.left + (j : ℝ) * w ≤ s.x := s1
            linarith))
      · exact TSep_of_in_out hin1 hin2 (hstripIn j (List.mem_range.1 hj)) (hLp1 gt h2).2.2.2
    · rcases List.mem_append.1 hgt with h2 | h2
      · obtain ⟨j', hj', rfl⟩ := List.mem_map.1 h2
        exact TSep_symm (TSep_of_in_out hin2 hin1 (hstripIn j' (List.mem_range.1 hj'))
          (hLp1 gs h1).2.2.2)
      · exact absurd (by rw [hg1, hg2, (hLp1 gs h1).1, (hLp1 gt h2).1]) hne
  · ext p
    constructor
    · rintro ⟨r, hr, hp⟩
      by_cases hpR : p ∈ R.region
      · have hpR' := hpR
        simp only [Rect.region, Set.mem_prod, Set.mem_Icc] at hpR'
        obtain ⟨j, hj, hj1, hj2⟩ := strip_index R.left w k hk hw p.1 hpR'.1.1
          (by rw [hkw]; exact hpR'.1.2)
        obtain ⟨s, hs, _, hps⟩ := hts2 _ (hstripmem j hj) p (by
          rw [hstrip]
          exact ⟨⟨hj1, hj2⟩, hpR'.2⟩)
        exact ⟨s, hs, hps⟩
      · obtain ⟨gb, hgb, hpg⟩ := hLp2 r hr p hp hpR
        obtain ⟨s, hs, _, hps⟩ := hts2 gb (List.mem_append.2 (Or.inr hgb)) p hpg
        exact ⟨s, hs, hps⟩
    · rintro ⟨s, hs, hp⟩
      obtain ⟨gb, hgb, _, _, t1, t2, t3, t4⟩ := hts1 s hs
      simp only [Tile.region, Set.mem_prod, Set.mem_Icc] at hp
      obtain ⟨⟨p1, p2⟩, ⟨p3, p4⟩⟩ := hp
      have key : ∀ r : Rect, RIn gb.2 r → p ∈ r.region := by
        rintro r ⟨i1, i2, i3, i4⟩
        simp only [Rect.region, Set.mem_prod, Set.mem_Icc]
        exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
      rcases List.mem_append.1 hgb with h | h
      · obtain ⟨j, hj, rfl⟩ := List.mem_map.1 h
        exact ⟨R, hRm, key R (hstripIn j (List.mem_range.1 hj))⟩
      · obtain ⟨r, hr, hin⟩ := (hLp1 gb h).2.2.1
        exact ⟨r, hr, key r hin⟩

/-! Completeness: Fourier-Motzkin dichotomy for arrangements -/

section Completeness

/-- Rational affine combinations of the input coordinates. -/
def affSub (N : ℕ) (cs : ℕ → ℝ) : Submodule ℚ ℝ where
  carrier := {x | ∃ (q : ℚ) (f : ℕ → ℚ), x = q + ∑ t ∈ Finset.range N, (f t : ℝ) * cs t}
  add_mem' := by
    rintro _ _ ⟨q, f, rfl⟩ ⟨q', f', rfl⟩
    refine ⟨q + q', fun t => f t + f' t, ?_⟩
    push_cast
    simp only [add_mul, Finset.sum_add_distrib]
    ring
  zero_mem' := ⟨0, fun _ => 0, by simp⟩
  smul_mem' := by
    rintro c _ ⟨q, f, rfl⟩
    refine ⟨c * q, fun t => c * f t, ?_⟩
    rw [Rat.smul_def]
    push_cast
    simp only [mul_add, Finset.mul_sum, mul_assoc]

lemma mem_affSub (N : ℕ) (cs : ℕ → ℝ) (x : ℝ) :
    x ∈ affSub N cs ↔ ∃ (q : ℚ) (f : ℕ → ℚ), x = q + ∑ t ∈ Finset.range N, (f t : ℝ) * cs t :=
  Iff.rfl

lemma one_mem_affSub (N : ℕ) (cs : ℕ → ℝ) : (1 : ℝ) ∈ affSub N cs :=
  ⟨1, fun _ => 0, by simp⟩

def constV (rs : List Rect) (ax u : ℕ) : ℝ :=
  ∑ t ∈ Finset.range (4 * rs.length),
    (endptConstCoeff rs.length ax u t : ℝ) * (rectCoords rs).getD t 0

lemma constV_mem (rs : List Rect) (ax u : ℕ) :
    constV rs ax u ∈ affSub (4 * rs.length) (fun t => (rectCoords rs).getD t 0) :=
  ⟨0, fun t => (endptConstCoeff rs.length ax u t : ℚ), by simp [constV]⟩

lemma clear_den {ι : Type} [Fintype ι] (q : ι → ℚ) :
    ∃ D : ℕ, 0 < D ∧ ∀ i, ∃ z : ℤ, (z : ℚ) = q i * D := by
  classical
  refine ⟨∏ i, (q i).den, Finset.prod_pos (fun i _ => (q i).den_pos),
    fun i => ⟨(q i).num * ∏ j ∈ Finset.univ.erase i, ((q j).den : ℤ), ?_⟩⟩
  rw [← Finset.mul_prod_erase Finset.univ (fun j => (q j).den) (Finset.mem_univ i)]
  push_cast
  rw [← mul_assoc, Rat.mul_den_eq_num]

lemma toNat_split (z : ℤ) : ((z.toNat : ℝ) - ((-z).toNat : ℝ)) = (z : ℝ) := by
  have h := congrArg (Int.cast : ℤ → ℝ) (Int.toNat_sub_toNat_neg z)
  push_cast at h
  exact h

lemma extract_aff (N J : ℕ) (cs : ℕ → ℝ) (x : ℕ → ℝ) (hxS : ∀ j, x j ∈ affSub N cs)
    (hx0 : ∀ j, J ≤ j → x j = 0) :
    ∃ (D : ℕ) (bPos bNeg : ℕ → ℕ) (cPos cNeg : ℕ → ℕ → ℕ),
      (fun j => (((bPos j : ℝ) - (bNeg j : ℝ)) +
          ∑ t ∈ Finset.range N, ((cPos j t : ℝ) - (cNeg j t : ℝ)) * cs t) / ((D : ℝ) + 1)) = x := by
  classical
  choose q f hqf using hxS
  obtain ⟨D0, hD0, hz⟩ := clear_den (ι := Fin J ⊕ (Fin J × Fin N))
    (fun i => Sum.elim (fun j : Fin J => q j) (fun jt : Fin J × Fin N => f jt.1 jt.2) i)
  choose zz hzz using hz
  have hD0R : (0 : ℝ) < D0 := by exact_mod_cast hD0
  have hDc : (((D0 - 1 : ℕ) : ℝ) + 1) = D0 := by
    rw [Nat.cast_sub hD0]; simp
  obtain ⟨N0, hN0⟩ : ∃ N0 : ℕ → ℤ, ∀ j, N0 j =
      if h : j < J then zz (Sum.inl ⟨j, h⟩) else 0 := ⟨_, fun _ => rfl⟩
  obtain ⟨N1, hN1⟩ : ∃ N1 : ℕ → ℕ → ℤ, ∀ j t, N1 j t =
      if h : j < J ∧ t < N then zz (Sum.inr (⟨j, h.1⟩, ⟨t, h.2⟩)) else 0 := ⟨_, fun _ _ => rfl⟩
  refine ⟨D0 - 1, fun j => (N0 j).toNat, fun j => (-N0 j).toNat,
    fun j t => (N1 j t).toNat, fun j t => (-N1 j t).toNat, ?_⟩
  funext j
  simp only [toNat_split, hDc]
  by_cases hj : j < J
  · have e0 : (N0 j : ℝ) = q j * D0 := by
      rw [hN0, dif_pos hj]
      have := congrArg (Rat.cast : ℚ → ℝ) (hzz (Sum.inl ⟨j, hj⟩))
      push_cast at this
      exact this
    have e1 : ∀ t ∈ Finset.range N, (N1 j t : ℝ) * cs t = (f j t : ℝ) * cs t * D0 := by
      intro t ht
      rw [hN1, dif_pos ⟨hj, Finset.mem_range.1 ht⟩]
      have := congrArg (Rat.cast : ℚ → ℝ) (hzz (Sum.inr (⟨j, hj⟩, ⟨t, Finset.mem_range.1 ht⟩)))
      simp only [Sum.elim_inr] at this
      push_cast at this
      rw [this]; ring
    rw [e0, Finset.sum_congr rfl e1, ← Finset.sum_mul, hqf j]
    field_simp
  · have e0 : N0 j = 0 := by rw [hN0, dif_neg hj]
    have e1 : ∀ t, N1 j t = 0 := fun t => by rw [hN1, dif_neg (fun h => hj h.1)]
    simp [e0, e1, hx0 j (not_lt.1 hj)]

lemma sum_fin3 {M : Type} [AddCommMonoid M] (E : ℕ) (F : ℕ → ℕ → ℕ → M) :
    ∑ i : Fin 2 × Fin E × Fin E, F i.1 i.2.1 i.2.2 =
      ∑ ax ∈ Finset.range 2, ∑ u ∈ Finset.range E, ∑ w ∈ Finset.range E, F ax u w := by
  rw [Fintype.sum_prod_type]
  rw [← Fin.sum_univ_eq_sum_range
    (fun ax => ∑ u ∈ Finset.range E, ∑ w ∈ Finset.range E, F ax u w) 2]
  refine Finset.sum_congr rfl (fun ax _ => ?_)
  rw [Fintype.sum_prod_type]
  rw [← Fin.sum_univ_eq_sum_range (fun u => ∑ w ∈ Finset.range E, F ax u w) E]
  refine Finset.sum_congr rfl (fun u _ => ?_)
  rw [← Fin.sum_univ_eq_sum_range (fun w => F ax u w) E]

def arrA (m : ℕ) (rX rY : ℕ → ℕ) (E : ℕ) : Fin 2 × Fin E × Fin E → ℕ → ℚ :=
  fun i j => if rAxF rX rY i.1 i.2.1 ≤ rAxF rX rY i.1 i.2.2 then
    ((endptVarCoeff m i.1 i.2.1 j - endptVarCoeff m i.1 i.2.2 j : ℤ) : ℚ) else 0

def arrC (rs : List Rect) (rX rY : ℕ → ℕ) (E : ℕ) : Fin 2 × Fin E × Fin E → ℝ :=
  fun i => if rAxF rX rY i.1 i.2.1 ≤ rAxF rX rY i.1 i.2.2 then
    constV rs i.1 i.2.1 - constV rs i.1 i.2.2 else 0

lemma motzRhs_eq (rs : List Rect) (n : ℕ) (y : ℕ → ℕ → ℕ → ℤ) (z : ℕ → ℕ → ℕ → ℕ) :
    motzRhs rs n y z = sum3 (2 * rs.length + 2 * n) (fun ax u w =>
      ((y ax u w : ℝ) + (z ax u w : ℝ)) * (constV rs ax u - constV rs ax w)) := by
  have step : sum3 (2 * rs.length + 2 * n) (fun ax u w =>
      ((y ax u w : ℝ) + (z ax u w : ℝ)) * (constV rs ax u - constV rs ax w)) =
      sum3 (2 * rs.length + 2 * n) (fun ax u w =>
        ∑ t ∈ Finset.range (4 * rs.length), ((y ax u w : ℝ) + (z ax u w : ℝ)) *
          ((endptConstCoeff rs.length ax u t : ℝ) - (endptConstCoeff rs.length ax w t : ℝ)) *
            (rectCoords rs).getD t 0) := by
    apply sum3_congr
    intro ax _ u _ w _
    simp only [constV]
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    exact Finset.sum_congr rfl (fun t _ => by ring)
  rw [step, sum3_sum]
  simp only [sum3_mul]
  unfold motzRhs sum3
  push_cast
  rfl

lemma arr_sol (rs : List Rect) (n : ℕ) (rX rY : ℕ → ℕ) (x : ℕ → ℝ)
    (hsol : ∀ i : Fin 2 × Fin (2 * rs.length + 2 * n) × Fin (2 * rs.length + 2 * n),
      arrC rs rX rY (2 * rs.length + 2 * n) i + ∑ j ∈ Finset.range (3 * n),
        (arrA rs.length rX rY (2 * rs.length + 2 * n) i j : ℝ) * x j ≤ 0 ∧
      (rAxF rX rY i.1 i.2.1 < rAxF rX rY i.1 i.2.2 →
        arrC rs rX rY (2 * rs.length + 2 * n) i + ∑ j ∈ Finset.range (3 * n),
          (arrA rs.length rX rY (2 * rs.length + 2 * n) i j : ℝ) * x j < 0)) :
    SatisfiesOrder rs n rX rY x := by
  rw [satisfiesOrder_iff]
  intro ax hax
  have key : ∀ (u w : ℕ) (hu : u < 2 * rs.length + 2 * n) (hw : w < 2 * rs.length + 2 * n),
      rAxF rX rY ax u ≤ rAxF rX rY ax w →
      arrC rs rX rY (2 * rs.length + 2 * n) (⟨ax, hax⟩, ⟨u, hu⟩, ⟨w, hw⟩) +
        ∑ j ∈ Finset.range (3 * n),
          (arrA rs.length rX rY (2 * rs.length + 2 * n) (⟨ax, hax⟩, ⟨u, hu⟩, ⟨w, hw⟩) j : ℝ) * x j
      = endptVal rs n x ax u - endptVal rs n x ax w := by
    intro u w hu hw h
    simp only [arrC, arrA, if_pos h, constV]
    rw [endptVal_linear rs n x ax u hu, endptVal_linear rs n x ax w hw]
    push_cast
    simp only [sub_mul, Finset.sum_sub_distrib]
    ring
  intro u hu w hw
  constructor
  · intro h
    have h1 := (hsol (⟨ax, hax⟩, ⟨u, hu⟩, ⟨w, hw⟩)).1
    rw [key u w hu hw (le_of_eq h)] at h1
    have h2 := (hsol (⟨ax, hax⟩, ⟨w, hw⟩, ⟨u, hu⟩)).1
    rw [key w u hw hu (le_of_eq h.symm)] at h2
    linarith
  · intro h
    have h1 := (hsol (⟨ax, hax⟩, ⟨u, hu⟩, ⟨w, hw⟩)).2 h
    rw [key u w hu hw (le_of_lt h)] at h1
    linarith

lemma arr_cert (rs : List Rect) (n : ℕ) (rX rY : ℕ → ℕ)
    (lam : Fin 2 × Fin (2 * rs.length + 2 * n) × Fin (2 * rs.length + 2 * n) → ℚ)
    (hlam : ∀ i, 0 ≤ lam i)
    (hcoef : ∀ j < 3 * n,
      ∑ i, lam i * arrA rs.length rX rY (2 * rs.length + 2 * n) i j = 0)
    (hval : 0 < ∑ i, (lam i : ℝ) * arrC rs rX rY (2 * rs.length + 2 * n) i ∨
      (0 ≤ ∑ i, (lam i : ℝ) * arrC rs rX rY (2 * rs.length + 2 * n) i ∧
        ∃ i, rAxF rX rY i.1 i.2.1 < rAxF rX rY i.1 i.2.2 ∧ 0 < lam i)) :
    ∃ (y : ℕ → ℕ → ℕ → ℤ) (z : ℕ → ℕ → ℕ → ℕ), ValidMotzkinCert rs n rX rY y z := by
  classical
  obtain ⟨D0, hD0, hz⟩ := clear_den lam
  choose zz hzz using hz
  have hD0R : (0 : ℝ) < D0 := by exact_mod_cast hD0
  have hD0Q : (0 : ℚ) < D0 := by exact_mod_cast hD0
  have hzz0 : ∀ i, 0 ≤ zz i := by
    intro i
    have : (0 : ℚ) ≤ (zz i : ℚ) := by rw [hzz]; exact mul_nonneg (hlam i) hD0Q.le
    exact_mod_cast this
  obtain ⟨lamN, hlamNdef⟩ : ∃ lamN : ℕ → ℕ → ℕ → ℤ, ∀ ax u w, lamN ax u w =
      if h : ax < 2 ∧ u < 2 * rs.length + 2 * n ∧ w < 2 * rs.length + 2 * n then
        zz (⟨ax, h.1⟩, ⟨u, h.2.1⟩, ⟨w, h.2.2⟩) else 0 := ⟨_, fun _ _ _ => rfl⟩
  have hlamN : ∀ i : Fin 2 × Fin (2 * rs.length + 2 * n) × Fin (2 * rs.length + 2 * n),
      lamN i.1 i.2.1 i.2.2 = zz i := by
    intro i
    rw [hlamNdef, dif_pos ⟨i.1.2, i.2.1.2, i.2.2.2⟩]
  have hlamN0 : ∀ ax u w, 0 ≤ lamN ax u w := by
    intro ax u w
    rw [hlamNdef]
    split_ifs
    · exact hzz0 _
    · exact le_refl 0
  obtain ⟨y, hy⟩ : ∃ y : ℕ → ℕ → ℕ → ℤ, ∀ ax u w, y ax u w =
      if rAxF rX rY ax u = rAxF rX rY ax w then lamN ax u w else 0 := ⟨_, fun _ _ _ => rfl⟩
  obtain ⟨z, hzdef⟩ : ∃ z : ℕ → ℕ → ℕ → ℕ, ∀ ax u w, z ax u w =
      if rAxF rX rY ax u < rAxF rX rY ax w then (lamN ax u w).toNat else 0 :=
    ⟨_, fun _ _ _ => rfl⟩
  have hyz : ∀ ax u w, y ax u w + (z ax u w : ℤ) =
      if rAxF rX rY ax u ≤ rAxF rX rY ax w then lamN ax u w else 0 := by
    intro ax u w
    rw [hy, hzdef]
    rcases lt_trichotomy (rAxF rX rY ax u) (rAxF rX rY ax w) with h | h | h
    · rw [if_neg (ne_of_lt h), if_pos h, if_pos (le_of_lt h),
        Int.toNat_of_nonneg (hlamN0 ax u w)]
      simp
    · rw [if_pos h, if_neg (by omega), if_pos (le_of_eq h)]
      simp
    · rw [if_neg (ne_of_gt h), if_neg (by omega), if_neg (by omega)]
      simp
  refine ⟨y, z, (validMotzkinCert_iff rs n rX rY y z).2 ⟨?_, ?_, ?_, ?_⟩⟩
  · intro ax _ u _ w _ h
    rw [hy, if_neg h]
  · intro ax _ u _ w _ h
    rw [hzdef, if_neg h]
  · intro j hj
    have h1 := hcoef j hj
    have h2 : ∑ i, (zz i : ℚ) * arrA rs.length rX rY (2 * rs.length + 2 * n) i j = 0 := by
      have e : ∑ i, (zz i : ℚ) * arrA rs.length rX rY (2 * rs.length + 2 * n) i j =
          (D0 : ℚ) * ∑ i, lam i * arrA rs.length rX rY (2 * rs.length + 2 * n) i j := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl (fun i _ => by rw [hzz]; ring)
      rw [e, h1, mul_zero]
    have h3 : ∀ i : Fin 2 × Fin (2 * rs.length + 2 * n) × Fin (2 * rs.length + 2 * n),
        (zz i : ℚ) * arrA rs.length rX rY (2 * rs.length + 2 * n) i j =
        (((y i.1 i.2.1 i.2.2 + (z i.1 i.2.1 i.2.2 : ℤ)) *
          (endptVarCoeff rs.length i.1 i.2.1 j - endptVarCoeff rs.length i.1 i.2.2 j) : ℤ) : ℚ) := by
      intro i
      rw [hyz, hlamN]
      simp only [arrA]
      split_ifs <;> simp
    rw [← sum_fin3 (2 * rs.length + 2 * n) (fun ax u w => (y ax u w + (z ax u w : ℤ)) *
      (endptVarCoeff rs.length ax u j - endptVarCoeff rs.length ax w j))]
    have h4 : ((∑ i : Fin 2 × Fin (2 * rs.length + 2 * n) × Fin (2 * rs.length + 2 * n),
        (y i.1 i.2.1 i.2.2 + (z i.1 i.2.1 i.2.2 : ℤ)) *
          (endptVarCoeff rs.length i.1 i.2.1 j - endptVarCoeff rs.length i.1 i.2.2 j) : ℤ) : ℚ)
        = 0 := by
      rw [Int.cast_sum, ← h2]
      exact Finset.sum_congr rfl (fun i _ => (h3 i).symm)
    exact_mod_cast h4
  · have hR1 : motzRhs rs n y z =
        (D0 : ℝ) * ∑ i, (lam i : ℝ) * arrC rs rX rY (2 * rs.length + 2 * n) i := by
      rw [motzRhs_eq]
      unfold sum3
      rw [← sum_fin3 (2 * rs.length + 2 * n) (fun ax u w =>
        ((y ax u w : ℝ) + (z ax u w : ℝ)) * (constV rs ax u - constV rs ax w)), Finset.mul_sum]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      have e1 : ((y i.1 i.2.1 i.2.2 : ℝ) + (z i.1 i.2.1 i.2.2 : ℝ)) =
          (((if rAxF rX rY i.1 i.2.1 ≤ rAxF rX rY i.1 i.2.2 then zz i else 0 : ℤ)) : ℝ) := by
        rw [← hlamN i, ← hyz]
        push_cast
        rfl
      have e2 : (zz i : ℝ) = lam i * D0 := by
        have := congrArg (Rat.cast : ℚ → ℝ) (hzz i)
        push_cast at this
        exact this
      rw [e1]
      simp only [arrC]
      split_ifs
      · rw [e2]; ring
      · simp
    by_cases hzp : ∃ ax < 2, ∃ u < 2 * rs.length + 2 * n, ∃ w < 2 * rs.length + 2 * n,
        0 < z ax u w
    · left
      refine ⟨hzp, ?_⟩
      rw [hR1]
      rcases hval with h | ⟨h, _⟩
      · exact mul_nonneg hD0R.le h.le
      · exact mul_nonneg hD0R.le h
    · right
      refine ⟨?_, ?_⟩
      · intro ax hax u hu w hw
        by_contra h
        exact hzp ⟨ax, hax, u, hu, w, hw, Nat.pos_of_ne_zero h⟩
      · rw [hR1]
        rcases hval with h | ⟨_, i, hst, hpos⟩
        · exact ne_of_gt (mul_pos hD0R h)
        · exfalso
          apply hzp
          refine ⟨i.1, i.1.2, i.2.1, i.2.1.2, i.2.2, i.2.2.2, ?_⟩
          rw [hzdef, if_pos hst, hlamN]
          have hp : 0 < zz i := by
            have : (0 : ℚ) < (zz i : ℚ) := by rw [hzz]; exact mul_pos hpos hD0Q
            exact_mod_cast this
          omega

lemma fm_arr (rs : List Rect) (n : ℕ) (rX rY : ℕ → ℕ) :
    (∃ (D : ℕ) (bPos bNeg : ℕ → ℕ) (cPos cNeg : ℕ → ℕ → ℕ),
      SatisfiesOrder rs n rX rY (fun j =>
        (((bPos j : ℝ) - (bNeg j : ℝ)) +
          ∑ t ∈ Finset.range (4 * rs.length),
            ((cPos j t : ℝ) - (cNeg j t : ℝ)) * (rectCoords rs).getD t 0) / ((D : ℝ) + 1))) ∨
    (∃ (y : ℕ → ℕ → ℕ → ℤ) (z : ℕ → ℕ → ℕ → ℕ), ValidMotzkinCert rs n rX rY y z) := by
  have hc : ∀ i, arrC rs rX rY (2 * rs.length + 2 * n) i ∈
      affSub (4 * rs.length) (fun t => (rectCoords rs).getD t 0) := by
    intro i
    simp only [arrC]
    split_ifs
    · exact Submodule.sub_mem _ (constV_mem rs _ _) (constV_mem rs _ _)
    · exact Submodule.zero_mem _
  rcases fm (affSub (4 * rs.length) (fun t => (rectCoords rs).getD t 0)) (one_mem_affSub _ _)
    (3 * n) _ (arrA rs.length rX rY (2 * rs.length + 2 * n))
    (arrC rs rX rY (2 * rs.length + 2 * n))
    (fun i => rAxF rX rY i.1 i.2.1 < rAxF rX rY i.1 i.2.2) hc with
    ⟨x, hxS, hx0, hsol⟩ | ⟨lam, h1, h2, h3⟩
  · left
    obtain ⟨D, bP, bN, cP, cN, hx⟩ := extract_aff (4 * rs.length) (3 * n) _ x hxS hx0
    refine ⟨D, bP, bN, cP, cN, ?_⟩
    rw [hx]
    exact arr_sol rs n rX rY x hsol
  · right
    exact arr_cert rs n rX rY lam h1 h2 h3

end Completeness

/-- Completeness: an optimal affine witness and integer Motzkin UNSAT certificates below it. -/
theorem exists_optimal_aff_and_motzkin (rs : List Rect) (k : ℕ)
    (hP : Polygon rs) (hk : 0 < k) :
    ∃ (n : ℕ) (g rX rY : ℕ → ℕ)
      (D : ℕ) (bPos bNeg : ℕ → ℕ) (cPos cNeg : ℕ → ℕ → ℕ),
      IsLeast {n' : ℕ | ∃ us : List Tile, Covers rs k us ∧ us.length = n'} n ∧
      (∀ i < n, g i < k) ∧
      (∀ u < 2 * rs.length + 2 * n, rX u < 2 * rs.length + 2 * n) ∧
      (∀ u < 2 * rs.length + 2 * n, rY u < 2 * rs.length + 2 * n) ∧
      CombValid rs.length n k g rX rY ∧
      SatisfiesOrder rs n rX rY (fun j =>
        (((bPos j : ℝ) - (bNeg j : ℝ)) +
          ∑ t ∈ Finset.range (4 * rs.length),
            ((cPos j t : ℝ) - (cNeg j t : ℝ)) * (rectCoords rs).getD t 0) / ((D : ℝ) + 1)) ∧
      (∀ n' < n, ∀ (g' rX' rY' : ℕ → ℕ),
        (∀ i < n', g' i < k) →
        (∀ u < 2 * rs.length + 2 * n', rX' u < 2 * rs.length + 2 * n') →
        (∀ u < 2 * rs.length + 2 * n', rY' u < 2 * rs.length + 2 * n') →
        CombValid rs.length n' k g' rX' rY' →
        ∃ (y : ℕ → ℕ → ℕ → ℤ) (z : ℕ → ℕ → ℕ → ℕ), ValidMotzkinCert rs n' rX' rY' y z) := by
  classical
  have hR := hP.1
  have hne : ∃ n', ∃ us : List Tile, Covers rs k us ∧ us.length = n' := by
    obtain ⟨ts, hts⟩ := exists_cover rs k hP hk
    exact ⟨ts.length, ts, hts, rfl⟩
  obtain ⟨n, hnmem, hnmin⟩ : ∃ n, (∃ us : List Tile, Covers rs k us ∧ us.length = n) ∧
      ∀ n', (∃ us : List Tile, Covers rs k us ∧ us.length = n') → n ≤ n' :=
    ⟨Nat.find hne, Nat.find_spec hne, fun n' h => Nat.find_min' hne h⟩
  obtain ⟨us, hcov, rfl⟩ := hnmem
  obtain ⟨g, rX, rY, v0, hg, bX, bY, hC, hO⟩ := arrangement_of_covers rs k us hR hcov
  rcases fm_arr rs us.length rX rY with ⟨D, bP, bN, cP, cN, hS⟩ | ⟨y, z, hM⟩
  · refine ⟨us.length, g, rX, rY, D, bP, bN, cP, cN, ⟨⟨us, hcov, rfl⟩, fun n' h => hnmin n' h⟩,
      hg, bX, bY, hC, hS, ?_⟩
    intro n' hn' g' rX' rY' _ _ _ hC'
    rcases fm_arr rs n' rX' rY' with ⟨D', bP', bN', cP', cN', hS'⟩ | h
    · exfalso
      have hcov' := covers_of_combValid_and_order rs k n' hR g' rX' rY' _ hC' hS'
      have := hnmin n' ⟨_, hcov', by simp [tilesFromVec]⟩
      omega
    · exact h
  · exact (motzkin_contra rs _ rX rY y z v0 hM hO).elim

end Mo138136.Part2

namespace Mo138136.Part3
open OMA.S_mo_138136
open Mo138136.Part1 (encList decList decList_encList evalLinCoeffs evalLin evalAff decTile evalQueryBits linCoeffLen affCoeffLen)
open Mo138136.Part2 (rectCoords CombValid endptVal endptVarCoeff endptConstCoeff SatisfiesOrder ValidMotzkinCert tilesFromVec)

/-! ### Section 1: Pure-Nat Primrec toolkit -/

def bLe (x y : ℕ) : ℕ := 1 - (x - y)
def bLt (x y : ℕ) : ℕ := 1 - (x + 1 - y)
def bEq (x y : ℕ) : ℕ := 1 - ((x - y) + (y - x))
def bNe (x y : ℕ) : ℕ := 1 - bEq x y
def bNot (x : ℕ) : ℕ := 1 - x
def bAnd (x y : ℕ) : ℕ := (1 - (1 - x)) * (1 - (1 - y))
def bOr (x y : ℕ) : ℕ := 1 - (1 - (x + y))
def bImp (x y : ℕ) : ℕ := bOr (bNot x) y
def bIff (x y : ℕ) : ℕ := bAnd (bImp x y) (bImp y x)
def bIf (c t e : ℕ) : ℕ := (1 - (1 - c)) * t + (1 - c) * e

lemma bLe_le_one (x y : ℕ) : bLe x y ≤ 1 := by unfold bLe; omega
lemma bLt_le_one (x y : ℕ) : bLt x y ≤ 1 := by unfold bLt; omega
lemma bEq_le_one (x y : ℕ) : bEq x y ≤ 1 := by unfold bEq; omega
lemma bNe_le_one (x y : ℕ) : bNe x y ≤ 1 := by unfold bNe; omega
lemma bNot_le_one (x : ℕ) : bNot x ≤ 1 := by unfold bNot; omega
lemma bAnd_le_one (x y : ℕ) : bAnd x y ≤ 1 := by
  unfold bAnd
  have h1 : 1 - (1 - x) ≤ 1 := by omega
  have h2 : 1 - (1 - y) ≤ 1 := by omega
  nlinarith
lemma bOr_le_one (x y : ℕ) : bOr x y ≤ 1 := by unfold bOr; omega
lemma bImp_le_one (x y : ℕ) : bImp x y ≤ 1 := bOr_le_one _ _
lemma bIff_le_one (x y : ℕ) : bIff x y ≤ 1 := bAnd_le_one _ _

lemma bLe_eq_one (x y : ℕ) : bLe x y = 1 ↔ x ≤ y := by unfold bLe; omega
lemma bLt_eq_one (x y : ℕ) : bLt x y = 1 ↔ x < y := by unfold bLt; omega
lemma bEq_eq_one (x y : ℕ) : bEq x y = 1 ↔ x = y := by unfold bEq; omega
lemma bNe_eq_one (x y : ℕ) : bNe x y = 1 ↔ x ≠ y := by unfold bNe bEq; omega
lemma bNot_eq_one (x : ℕ) : bNot x = 1 ↔ x = 0 := by unfold bNot; omega
lemma bAnd_eq_one (x y : ℕ) : bAnd x y = 1 ↔ x ≠ 0 ∧ y ≠ 0 := by
  unfold bAnd
  constructor
  · intro h
    constructor <;> intro hz <;> simp [hz] at h
  · rintro ⟨hx, hy⟩
    have h1 : 1 - (1 - x) = 1 := by omega
    have h2 : 1 - (1 - y) = 1 := by omega
    simp [h1, h2]
lemma bOr_eq_one (x y : ℕ) : bOr x y = 1 ↔ x ≠ 0 ∨ y ≠ 0 := by unfold bOr; omega
lemma bImp_eq_one (x y : ℕ) : bImp x y = 1 ↔ (x ≠ 0 → y ≠ 0) := by
  rw [bImp, bOr_eq_one, bNot]
  constructor
  · rintro (h | h) hx <;> omega
  · intro h
    by_cases hx : x = 0
    · left; omega
    · right; exact h hx
lemma bIff_eq_one (x y : ℕ) : bIff x y = 1 ↔ (x ≠ 0 ↔ y ≠ 0) := by
  rw [bIff, bAnd_eq_one]
  have h1 : bImp x y ≠ 0 ↔ bImp x y = 1 := by have := bImp_le_one x y; omega
  have h2 : bImp y x ≠ 0 ↔ bImp y x = 1 := by have := bImp_le_one y x; omega
  rw [h1, h2, bImp_eq_one, bImp_eq_one]
  tauto
lemma bIf_of_ne_zero {c t e : ℕ} (hc : c ≠ 0) : bIf c t e = t := by
  unfold bIf
  have h1 : 1 - (1 - c) = 1 := by omega
  have h2 : 1 - c = 0 := by omega
  rw [h1, h2]; simp
lemma bIf_zero (t e : ℕ) : bIf 0 t e = e := by unfold bIf; simp

lemma bLe_ne_zero (x y : ℕ) : bLe x y ≠ 0 ↔ x ≤ y := by
  have := bLe_le_one x y; rw [← bLe_eq_one]; omega
lemma bLt_ne_zero (x y : ℕ) : bLt x y ≠ 0 ↔ x < y := by
  have := bLt_le_one x y; rw [← bLt_eq_one]; omega
lemma bEq_ne_zero (x y : ℕ) : bEq x y ≠ 0 ↔ x = y := by
  have := bEq_le_one x y; rw [← bEq_eq_one]; omega
lemma bNe_ne_zero (x y : ℕ) : bNe x y ≠ 0 ↔ x ≠ y :=
  (by have := bNe_le_one x y; omega : bNe x y ≠ 0 ↔ bNe x y = 1).trans (bNe_eq_one x y)
lemma bNot_ne_zero (x : ℕ) : bNot x ≠ 0 ↔ x = 0 := by
  have := bNot_le_one x; rw [← bNot_eq_one]; omega
lemma bAnd_ne_zero (x y : ℕ) : bAnd x y ≠ 0 ↔ x ≠ 0 ∧ y ≠ 0 := by
  have := bAnd_le_one x y; rw [← bAnd_eq_one]; omega
lemma bOr_ne_zero (x y : ℕ) : bOr x y ≠ 0 ↔ x ≠ 0 ∨ y ≠ 0 := by
  have := bOr_le_one x y; rw [← bOr_eq_one]; omega
lemma bImp_ne_zero (x y : ℕ) : bImp x y ≠ 0 ↔ (x ≠ 0 → y ≠ 0) := by
  have := bImp_le_one x y; rw [← bImp_eq_one]; omega
lemma bIff_ne_zero (x y : ℕ) : bIff x y ≠ 0 ↔ (x ≠ 0 ↔ y ≠ 0) := by
  have := bIff_le_one x y; rw [← bIff_eq_one]; omega

lemma primrec_bLe : Primrec₂ bLe :=
  Primrec.nat_sub.comp (Primrec.const 1) (Primrec.nat_sub.comp Primrec.fst Primrec.snd)
lemma primrec_bLt : Primrec₂ bLt :=
  Primrec.nat_sub.comp (Primrec.const 1)
    (Primrec.nat_sub.comp (Primrec.nat_add.comp Primrec.fst (Primrec.const 1)) Primrec.snd)
lemma primrec_bEq : Primrec₂ bEq :=
  Primrec.nat_sub.comp (Primrec.const 1)
    (Primrec.nat_add.comp
      (Primrec.nat_sub.comp Primrec.fst Primrec.snd)
      (Primrec.nat_sub.comp Primrec.snd Primrec.fst))
lemma primrec_bNe : Primrec₂ bNe :=
  Primrec.nat_sub.comp (Primrec.const 1) primrec_bEq
lemma primrec_bNot : Primrec bNot :=
  Primrec.nat_sub.comp (Primrec.const 1) Primrec.id
lemma primrec_bAnd : Primrec₂ bAnd :=
  Primrec.nat_mul.comp
    (Primrec.nat_sub.comp (Primrec.const 1) (Primrec.nat_sub.comp (Primrec.const 1) Primrec.fst))
    (Primrec.nat_sub.comp (Primrec.const 1) (Primrec.nat_sub.comp (Primrec.const 1) Primrec.snd))
lemma primrec_bOr : Primrec₂ bOr :=
  Primrec.nat_sub.comp (Primrec.const 1)
    (Primrec.nat_sub.comp (Primrec.const 1) (Primrec.nat_add.comp Primrec.fst Primrec.snd))
lemma primrec_bImp : Primrec₂ bImp :=
  primrec_bOr.comp (primrec_bNot.comp Primrec.fst) Primrec.snd
lemma primrec_bIff : Primrec₂ bIff :=
  primrec_bAnd.comp primrec_bImp (primrec_bImp.comp Primrec.snd Primrec.fst)
lemma primrec_bIf {α : Type*} [Primcodable α] {c t e : α → ℕ}
    (hc : Primrec c) (ht : Primrec t) (he : Primrec e) :
    Primrec (fun a => bIf (c a) (t a) (e a)) := by
  unfold bIf
  exact Primrec.nat_add.comp
    (Primrec.nat_mul.comp
      (Primrec.nat_sub.comp (Primrec.const 1) (Primrec.nat_sub.comp (Primrec.const 1) hc)) ht)
    (Primrec.nat_mul.comp (Primrec.nat_sub.comp (Primrec.const 1) hc) he)

lemma primrec_pow : Primrec₂ ((· ^ ·) : ℕ → ℕ → ℕ) := by
  have h : Primrec₂ (fun a (n : ℕ) => n.rec (motive := fun _ => ℕ) 1 (fun _ acc => acc * a)) := by
    refine Primrec.nat_rec (g := fun a (p : ℕ × ℕ) => p.2 * a) (Primrec.const 1) ?_
    exact Primrec.nat_mul.comp (Primrec.snd.comp Primrec.snd) Primrec.fst
  refine h.of_eq (fun a n => ?_)
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [Nat.pow_succ]
    exact congrArg (· * a) ih

def listHead (enc : ℕ) : ℕ := bIf enc (enc - 1).unpair.1 0
def listTail (enc : ℕ) : ℕ := bIf enc (enc - 1).unpair.2 0

def getAt (enc idx : ℕ) : ℕ :=
  listHead (Nat.rec (motive := fun _ => ℕ) enc (fun _ acc => listTail acc) idx)

lemma primrec_listHead : Primrec listHead :=
  primrec_bIf Primrec.id
    (Primrec.fst.comp (Primrec.unpair.comp (Primrec.nat_sub.comp Primrec.id (Primrec.const 1))))
    (Primrec.const 0)

lemma primrec_listTail : Primrec listTail :=
  primrec_bIf Primrec.id
    (Primrec.snd.comp (Primrec.unpair.comp (Primrec.nat_sub.comp Primrec.id (Primrec.const 1))))
    (Primrec.const 0)

lemma primrec_getAt : Primrec₂ getAt := by
  have hrec : Primrec₂ (fun enc idx => Nat.rec (motive := fun _ => ℕ) enc (fun _ acc => listTail acc) idx) :=
    Primrec.nat_rec (f := fun enc : ℕ => enc) (g := fun _ (p : ℕ × ℕ) => listTail p.2)
      Primrec.id (primrec_listTail.comp (Primrec.snd.comp Primrec.snd))
  exact primrec_listHead.comp hrec

lemma listHead_encList_cons (x : ℕ) (xs : List ℕ) : listHead (encList (x :: xs)) = x := by
  simp only [encList, listHead]
  rw [bIf_of_ne_zero (by omega)]
  simp [Nat.unpair_pair]

lemma listTail_encList_cons (x : ℕ) (xs : List ℕ) : listTail (encList (x :: xs)) = encList xs := by
  simp only [encList, listTail]
  rw [bIf_of_ne_zero (by omega)]
  simp [Nat.unpair_pair]

lemma listHead_zero : listHead 0 = 0 := by unfold listHead; rw [bIf_zero]
lemma listTail_zero : listTail 0 = 0 := by unfold listTail; rw [bIf_zero]

private lemma listTail_rec_succ (e n : ℕ) :
    Nat.rec (motive := fun _ => ℕ) e (fun _ acc => listTail acc) (n + 1) =
    Nat.rec (motive := fun _ => ℕ) (listTail e) (fun _ acc => listTail acc) n := by
  induction n with
  | zero => rfl
  | succ k ih => exact congrArg listTail ih

lemma getAt_encList (l : List ℕ) (i : ℕ) : getAt (encList l) i = l.getD i 0 := by
  induction i generalizing l with
  | zero =>
    cases l with
    | nil => simp [getAt, encList, listHead_zero]
    | cons x xs => simp [getAt, listHead_encList_cons]
  | succ i ih =>
    unfold getAt
    rw [listTail_rec_succ]
    cases l with
    | nil =>
      simp only [encList, listTail_zero]
      exact ih []
    | cons x xs =>
      rw [listTail_encList_cons]
      exact ih xs

def sumUpTo (N : ℕ) (f : ℕ → ℕ) : ℕ :=
  Nat.rec (motive := fun _ => ℕ) 0 (fun i acc => acc + f i) N

lemma sumUpTo_eq_finset_sum (N : ℕ) (f : ℕ → ℕ) :
    sumUpTo N f = ∑ i ∈ Finset.range N, f i := by
  induction N with
  | zero => rfl
  | succ n ih =>
    change sumUpTo n f + f n = _
    rw [ih, Finset.sum_range_succ]

lemma primrec_sumUpTo {α : Type*} [Primcodable α] {N : α → ℕ} {f : α → ℕ → ℕ}
    (hN : Primrec N) (hf : Primrec (fun p : α × ℕ => f p.1 p.2)) :
    Primrec (fun a => sumUpTo (N a) (f a)) := by
  have hrec : Primrec₂ (fun a n => sumUpTo n (f a)) :=
    Primrec.nat_rec (f := fun _ : α => (0 : ℕ)) (g := fun a (p : ℕ × ℕ) => p.2 + f a p.1)
      (Primrec.const 0)
      (Primrec.nat_add.comp (Primrec.snd.comp Primrec.snd)
        (hf.comp (Primrec.pair Primrec.fst (Primrec.fst.comp Primrec.snd))))
  exact hrec.comp Primrec.id hN

lemma primrec_sumUpTo' {α : Type*} [Primcodable α] {N : α → ℕ} {f : α × ℕ → ℕ}
    (hN : Primrec N) (hf : Primrec f) : Primrec (fun a => sumUpTo (N a) (fun i => f (a, i))) :=
  primrec_sumUpTo (f := fun a i => f (a, i)) hN hf

def allUpTo (N : ℕ) (f : ℕ → ℕ) : ℕ :=
  bEq (sumUpTo N (fun i => bNot (f i))) 0

def exUpTo (N : ℕ) (f : ℕ → ℕ) : ℕ :=
  bNe (sumUpTo N (fun i => bNe (f i) 0)) 0

lemma allUpTo_le_one (N : ℕ) (f : ℕ → ℕ) : allUpTo N f ≤ 1 := bEq_le_one _ _
lemma exUpTo_le_one (N : ℕ) (f : ℕ → ℕ) : exUpTo N f ≤ 1 := bNe_le_one _ _

lemma allUpTo_eq_one (N : ℕ) (f : ℕ → ℕ) :
    allUpTo N f = 1 ↔ ∀ i < N, f i ≠ 0 := by
  rw [allUpTo, bEq_eq_one, sumUpTo_eq_finset_sum, Finset.sum_eq_zero_iff]
  simp only [Finset.mem_range, bNot]
  constructor <;> intro h i hi <;> have := h i hi <;> omega

lemma allUpTo_ne_zero (N : ℕ) (f : ℕ → ℕ) :
    allUpTo N f ≠ 0 ↔ ∀ i < N, f i ≠ 0 := by
  have := allUpTo_le_one N f; rw [← allUpTo_eq_one]; omega

lemma exUpTo_eq_one (N : ℕ) (f : ℕ → ℕ) :
    exUpTo N f = 1 ↔ ∃ i < N, f i ≠ 0 := by
  rw [exUpTo, bNe_eq_one, sumUpTo_eq_finset_sum]
  constructor
  · intro h
    by_contra hnone
    push Not at hnone
    apply h
    refine Finset.sum_eq_zero (fun i hi => ?_)
    have := hnone i (Finset.mem_range.mp hi)
    simp [bNe, bEq, this]
  · rintro ⟨i, hi, hne⟩ hz
    have h0 := Finset.sum_eq_zero_iff.mp hz i (Finset.mem_range.mpr hi)
    unfold bNe bEq at h0
    omega

lemma exUpTo_ne_zero (N : ℕ) (f : ℕ → ℕ) :
    exUpTo N f ≠ 0 ↔ ∃ i < N, f i ≠ 0 := by
  have := exUpTo_le_one N f; rw [← exUpTo_eq_one]; omega

lemma primrec_allUpTo {α : Type*} [Primcodable α] {N : α → ℕ} {f : α → ℕ → ℕ}
    (hN : Primrec N) (hf : Primrec (fun p : α × ℕ => f p.1 p.2)) :
    Primrec (fun a => allUpTo (N a) (f a)) :=
  primrec_bEq.comp (primrec_sumUpTo hN (primrec_bNot.comp hf)) (Primrec.const 0)

lemma primrec_exUpTo {α : Type*} [Primcodable α] {N : α → ℕ} {f : α → ℕ → ℕ}
    (hN : Primrec N) (hf : Primrec (fun p : α × ℕ => f p.1 p.2)) :
    Primrec (fun a => exUpTo (N a) (f a)) :=
  primrec_bNe.comp (primrec_sumUpTo hN (primrec_bNe.comp hf (Primrec.const 0))) (Primrec.const 0)

def encFun (N : ℕ) (f : ℕ → ℕ) : ℕ :=
  Nat.rec (motive := fun _ => ℕ) 0 (fun i acc => Nat.pair (f (N - 1 - i)) acc + 1) N

lemma encFun_eq_encList (N : ℕ) (f : ℕ → ℕ) :
    encFun N f = encList ((List.range N).map f) := by
  have haux : ∀ j ≤ N,
      Nat.rec (motive := fun _ => ℕ) 0 (fun i acc => Nat.pair (f (N - 1 - i)) acc + 1) j =
      encList ((List.range j).map (fun r => f (N - j + r))) := by
    intro j hj
    induction j with
    | zero => rfl
    | succ j ih =>
      have hj' : j ≤ N := Nat.le_of_succ_le hj
      change Nat.pair (f (N - 1 - j))
        (Nat.rec (motive := fun _ => ℕ) 0 (fun i acc => Nat.pair (f (N - 1 - i)) acc + 1) j) + 1 = _
      rw [ih hj']
      have hlist : (List.range (j + 1)).map (fun r => f (N - (j + 1) + r)) =
          f (N - 1 - j) :: (List.range j).map (fun r => f (N - j + r)) := by
        rw [List.range_succ_eq_map, List.map_cons, List.map_map]
        congr 1
        · congr 1; omega
        · refine List.map_congr_left (fun r _ => ?_)
          change f (N - (j + 1) + (r + 1)) = f (N - j + r)
          congr 1; omega
      rw [hlist, encList]
  have h := haux N le_rfl
  simp only [Nat.sub_self, zero_add] at h
  exact h

lemma primrec_natPair : Primrec₂ Nat.pair := by
  have h : Primrec₂ (fun a b : ℕ => bIf (bLt a b) (b * b + a) (a * a + a + b)) :=
    primrec_bIf (primrec_bLt.comp Primrec.fst Primrec.snd)
      (Primrec.nat_add.comp (Primrec.nat_mul.comp Primrec.snd Primrec.snd) Primrec.fst)
      (Primrec.nat_add.comp
        (Primrec.nat_add.comp (Primrec.nat_mul.comp Primrec.fst Primrec.fst) Primrec.fst)
        Primrec.snd)
  refine h.of_eq (fun a b => ?_)
  unfold Nat.pair
  by_cases hab : a < b
  · rw [if_pos hab, bIf_of_ne_zero ((bLt_ne_zero a b).mpr hab)]
  · rw [if_neg hab]
    have hz : bLt a b = 0 := by have := bLt_le_one a b; have := (bLt_ne_zero a b).not.mpr hab; omega
    rw [hz, bIf_zero]

lemma primrec_encFun {α : Type*} [Primcodable α] {N : α → ℕ} {f : α → ℕ → ℕ}
    (hN : Primrec N) (hf : Primrec (fun p : α × ℕ => f p.1 p.2)) :
    Primrec (fun a => encFun (N a) (f a)) := by
  have hrec : Primrec₂ (fun a j =>
      Nat.rec (motive := fun _ => ℕ) 0 (fun i acc => Nat.pair (f a (N a - 1 - i)) acc + 1) j) :=
    Primrec.nat_rec (f := fun _ : α => (0 : ℕ))
      (g := fun a (p : ℕ × ℕ) => Nat.pair (f a (N a - 1 - p.1)) p.2 + 1)
      (Primrec.const 0)
      (Primrec.nat_add.comp
        (primrec_natPair.comp
          (hf.comp (Primrec.pair Primrec.fst
            (Primrec.nat_sub.comp
              (Primrec.nat_sub.comp (hN.comp Primrec.fst) (Primrec.const 1))
              (Primrec.fst.comp Primrec.snd))))
          (Primrec.snd.comp Primrec.snd))
        (Primrec.const 1))
  exact hrec.comp Primrec.id hN

lemma getAt_encFun {N : ℕ} {f : ℕ → ℕ} {i : ℕ} (hi : i < N) :
    getAt (encFun N f) i = f i := by
  rw [encFun_eq_encList, getAt_encList]
  simp [List.getD, hi]

lemma decList_encFun (N : ℕ) (f : ℕ → ℕ) :
    decList (encFun N f) = (List.range N).map f := by
  rw [encFun_eq_encList, decList_encList]

lemma getAt_evalQueryBits_encFun (cs : List ℝ) (L : ℕ) (F : ℕ → ℕ) {pos : ℕ} (hpos : pos < L) :
    getAt (evalQueryBits cs (encFun L F)) pos = if evalLin cs (F pos) ≤ 0 then 1 else 0 := by
  unfold evalQueryBits
  rw [decList_encFun, getAt_encList]
  simp [List.getD, hpos]

/-! ### Section 2: Base-B arrangement decoding and CombValidN -/

def digitAt (base val pos : ℕ) : ℕ := (val / base ^ pos) % base

def encBase (base len : ℕ) (f : ℕ → ℕ) : ℕ :=
  sumUpTo len (fun i => f i * base ^ i)

lemma encBase_lt {base len : ℕ} (_hb : 0 < base) {f : ℕ → ℕ} (hf : ∀ i < len, f i < base) :
    encBase base len f < base ^ len := by
  unfold encBase
  rw [sumUpTo_eq_finset_sum]
  induction len with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, pow_succ]
    have h1 := ih (fun i hi => hf i (Nat.lt_succ_of_lt hi))
    have h2 : f k + 1 ≤ base := hf k (Nat.lt_succ_self k)
    have h3 : (f k + 1) * base ^ k ≤ base * base ^ k := Nat.mul_le_mul_right _ h2
    nlinarith

lemma digitAt_encBase {base len : ℕ} (hb : 0 < base) {f : ℕ → ℕ} (hf : ∀ i < len, f i < base)
    {pos : ℕ} (hpos : pos < len) :
    digitAt base (encBase base len f) pos = f pos := by
  unfold digitAt encBase
  rw [sumUpTo_eq_finset_sum]
  have hsplit : ∑ i ∈ Finset.range len, f i * base ^ i =
      (∑ i ∈ Finset.range pos, f i * base ^ i) +
      f pos * base ^ pos +
      (∑ j ∈ Finset.range (len - pos - 1), f (pos + 1 + j) * base ^ j) * base ^ (pos + 1) := by
    have hle : pos + 1 ≤ len := hpos
    rw [← Finset.sum_range_add_sum_Ico _ hle, Finset.sum_range_succ]
    congr 1
    rw [Finset.sum_Ico_eq_sum_range, Finset.sum_mul]
    have hlen : len - (pos + 1) = len - pos - 1 := by omega
    rw [hlen]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [pow_add, mul_assoc]
    ring
  have hlo : ∑ i ∈ Finset.range pos, f i * base ^ i < base ^ pos := by
    have := encBase_lt hb (len := pos) (f := f) (fun i hi => hf i (lt_trans hi hpos))
    simpa [encBase, sumUpTo_eq_finset_sum] using this
  have hpos_pow : 0 < base ^ pos := pow_pos hb pos
  rw [hsplit]
  have hdiv : ((∑ i ∈ Finset.range pos, f i * base ^ i) + f pos * base ^ pos +
      (∑ j ∈ Finset.range (len - pos - 1), f (pos + 1 + j) * base ^ j) * base ^ (pos + 1)) /
      base ^ pos =
      f pos + (∑ j ∈ Finset.range (len - pos - 1), f (pos + 1 + j) * base ^ j) * base := by
    have hrew : (∑ i ∈ Finset.range pos, f i * base ^ i) + f pos * base ^ pos +
        (∑ j ∈ Finset.range (len - pos - 1), f (pos + 1 + j) * base ^ j) * base ^ (pos + 1) =
        (∑ i ∈ Finset.range pos, f i * base ^ i) +
        (f pos + (∑ j ∈ Finset.range (len - pos - 1), f (pos + 1 + j) * base ^ j) * base) * base ^ pos := by
      rw [pow_succ]; ring
    rw [hrew, Nat.add_mul_div_right _ _ hpos_pow, Nat.div_eq_of_lt hlo, zero_add]
  rw [hdiv, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (hf pos hpos)]

def totalArr (k m n : ℕ) : ℕ :=
  let E := 2 * m + 2 * n
  k ^ n * E ^ E * E ^ E

def idxToG (k n idx : ℕ) : ℕ :=
  encFun n (fun i => digitAt k (idx % k ^ n) i)

def idxToRX (k m n idx : ℕ) : ℕ :=
  let E := 2 * m + 2 * n
  encFun E (fun u => digitAt E ((idx / k ^ n) % E ^ E) u)

def idxToRY (k m n idx : ℕ) : ℕ :=
  let E := 2 * m + 2 * n
  encFun E (fun u => digitAt E (idx / (k ^ n * E ^ E)) u)

lemma primrec_digitAt {α : Type*} [Primcodable α] {b v p : α → ℕ}
    (hb : Primrec b) (hv : Primrec v) (hp : Primrec p) :
    Primrec (fun a => digitAt (b a) (v a) (p a)) :=
  Primrec.nat_mod.comp (Primrec.nat_div.comp hv (primrec_pow.comp hb hp)) hb

lemma exists_idx_of_arr {k m n : ℕ} (hk : 0 < k) (g rX rY : ℕ → ℕ)
    (hg : ∀ i < n, g i < k)
    (hX : ∀ u < 2 * m + 2 * n, rX u < 2 * m + 2 * n)
    (hY : ∀ u < 2 * m + 2 * n, rY u < 2 * m + 2 * n) :
    ∃ idx < totalArr k m n,
      (∀ i < n, getAt (idxToG k n idx) i = g i) ∧
      (∀ u < 2 * m + 2 * n, getAt (idxToRX k m n idx) u = rX u) ∧
      (∀ u < 2 * m + 2 * n, getAt (idxToRY k m n idx) u = rY u) := by
  let E := 2 * m + 2 * n
  let a := encBase k n g
  have ha : a < k ^ n := encBase_lt hk hg
  by_cases hE : E = 0
  · refine ⟨a, ?_, ?_, ?_, ?_⟩
    · unfold totalArr; simp [E, hE, a, ha]
    · intro i hi
      rw [idxToG, getAt_encFun hi, Nat.mod_eq_of_lt ha]
      exact digitAt_encBase hk hg hi
    · intro u hu; omega
    · intro u hu; omega
  · have hEpos : 0 < E := Nat.pos_of_ne_zero hE
    let b := encBase E E rX
    let c := encBase E E rY
    have hb : b < E ^ E := encBase_lt hEpos hX
    have hc : c < E ^ E := encBase_lt hEpos hY
    let K := k ^ n
    let M := E ^ E
    have hKpos : 0 < K := pow_pos hk n
    have hMpos : 0 < M := pow_pos hEpos E
    let idx := a + K * (b + M * c)
    refine ⟨idx, ?_, ?_, ?_, ?_⟩
    · unfold totalArr
      change a + K * (b + M * c) < K * M * M
      have ha' : a + 1 ≤ K := ha
      have hb' : b + 1 ≤ M := hb
      have hc' : c + 1 ≤ M := hc
      have h1 : b + M * c + 1 ≤ M * M := by nlinarith
      nlinarith
    · intro i hi
      rw [idxToG, getAt_encFun hi]
      have hmod : idx % K = a := by
        change (a + K * (b + M * c)) % K = a
        rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha]
      rw [hmod]
      exact digitAt_encBase hk hg hi
    · intro u hu
      rw [idxToRX, getAt_encFun hu]
      have hdiv : idx / K = b + M * c := by
        change (a + K * (b + M * c)) / K = b + M * c
        rw [Nat.add_mul_div_left _ _ hKpos, Nat.div_eq_of_lt ha, zero_add]
      have hmod : (idx / K) % M = b := by
        rw [hdiv, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hb]
      rw [hmod]
      exact digitAt_encBase hEpos hX hu
    · intro u hu
      rw [idxToRY, getAt_encFun hu]
      have hdiv : idx / (K * M) = c := by
        have hrew : idx = (a + K * b) + (K * M) * c := by dsimp only [idx]; ring
        have hlt : a + K * b < K * M := by
          have ha' : a + 1 ≤ K := ha
          have hb' : b + 1 ≤ M := hb
          nlinarith
        rw [hrew, Nat.add_mul_div_left _ _ (Nat.mul_pos hKpos hMpos), Nat.div_eq_of_lt hlt, zero_add]
      rw [hdiv]
      exact digitAt_encBase hEpos hY hu

/-! ### Packed CombValidN (single Nat parameter) -/

def pack6 (a b c d e f : ℕ) : ℕ :=
  Nat.pair a (Nat.pair b (Nat.pair c (Nat.pair d (Nat.pair e f))))

def p6_1 (x : ℕ) : ℕ := x.unpair.1
def p6_2 (x : ℕ) : ℕ := x.unpair.2.unpair.1
def p6_3 (x : ℕ) : ℕ := x.unpair.2.unpair.2.unpair.1
def p6_4 (x : ℕ) : ℕ := x.unpair.2.unpair.2.unpair.2.unpair.1
def p6_5 (x : ℕ) : ℕ := x.unpair.2.unpair.2.unpair.2.unpair.2.unpair.1
def p6_6 (x : ℕ) : ℕ := x.unpair.2.unpair.2.unpair.2.unpair.2.unpair.2

lemma primrec_p6_1 : Primrec p6_1 := Primrec.fst.comp Primrec.unpair
lemma primrec_p6_2 : Primrec p6_2 := Primrec.fst.comp (Primrec.unpair.comp (Primrec.snd.comp Primrec.unpair))
lemma primrec_p6_3 : Primrec p6_3 :=
  Primrec.fst.comp (Primrec.unpair.comp (Primrec.snd.comp (Primrec.unpair.comp (Primrec.snd.comp Primrec.unpair))))
lemma primrec_p6_4 : Primrec p6_4 :=
  Primrec.fst.comp (Primrec.unpair.comp (Primrec.snd.comp (Primrec.unpair.comp (Primrec.snd.comp (Primrec.unpair.comp (Primrec.snd.comp Primrec.unpair))))))
lemma primrec_p6_5 : Primrec p6_5 :=
  Primrec.fst.comp (Primrec.unpair.comp (Primrec.snd.comp (Primrec.unpair.comp (Primrec.snd.comp (Primrec.unpair.comp (Primrec.snd.comp (Primrec.unpair.comp (Primrec.snd.comp Primrec.unpair))))))))
lemma primrec_p6_6 : Primrec p6_6 :=
  Primrec.snd.comp (Primrec.unpair.comp (Primrec.snd.comp (Primrec.unpair.comp (Primrec.snd.comp (Primrec.unpair.comp (Primrec.snd.comp (Primrec.unpair.comp (Primrec.snd.comp Primrec.unpair))))))))

lemma p6_pack6 (a b c d e f : ℕ) :
    p6_1 (pack6 a b c d e f) = a ∧ p6_2 (pack6 a b c d e f) = b ∧
    p6_3 (pack6 a b c d e f) = c ∧ p6_4 (pack6 a b c d e f) = d ∧
    p6_5 (pack6 a b c d e f) = e ∧ p6_6 (pack6 a b c d e f) = f := by
  simp [pack6, p6_1, p6_2, p6_3, p6_4, p6_5, p6_6, Nat.unpair_pair]

def combValidCell (cfg : ℕ) (a b c d : ℕ) : ℕ :=
  let m := p6_1 cfg
  let n := p6_2 cfg
  let E := 2 * m + 2 * n
  let rX := p6_5 cfg
  let rY := p6_6 cfg
  let adjX := bAnd (bLt (getAt rX a) (getAt rX b))
    (allUpTo E (fun w => bNot (bAnd (bLt (getAt rX a) (getAt rX w)) (bLt (getAt rX w) (getAt rX b)))))
  let adjY := bAnd (bLt (getAt rY c) (getAt rY d))
    (allUpTo E (fun w => bNot (bAnd (bLt (getAt rY c) (getAt rY w)) (bLt (getAt rY w) (getAt rY d)))))
  let inRect := exUpTo m (fun r =>
    bAnd (bAnd (bLe (getAt rX (2 * r)) (getAt rX a)) (bLe (getAt rX b) (getAt rX (2 * r + 1))))
         (bAnd (bLe (getAt rY (2 * r)) (getAt rY c)) (bLe (getAt rY d) (getAt rY (2 * r + 1)))))
  let inTile := exUpTo n (fun i =>
    bAnd (bAnd (bLe (getAt rX (2 * m + 2 * i)) (getAt rX a)) (bLe (getAt rX b) (getAt rX (2 * m + 2 * i + 1))))
         (bAnd (bLe (getAt rY (2 * m + 2 * i)) (getAt rY c)) (bLe (getAt rY d) (getAt rY (2 * m + 2 * i + 1)))))
  bImp (bAnd adjX adjY) (bIff inRect inTile)

def combValidPacked (cfg : ℕ) : ℕ :=
  let m := p6_1 cfg
  let n := p6_2 cfg
  let k := p6_3 cfg
  let gEnc := p6_4 cfg
  let rX := p6_5 cfg
  let rY := p6_6 cfg
  let E := 2 * m + 2 * n
  let c1 := allUpTo n (fun i => bLt (getAt gEnc i) k)
  let c2 := allUpTo k (fun c => exUpTo n (fun i => bEq (getAt gEnc i) c))
  let c3 := allUpTo m (fun r => bAnd (bLt (getAt rX (2 * r)) (getAt rX (2 * r + 1)))
                                     (bLt (getAt rY (2 * r)) (getAt rY (2 * r + 1))))
  let c4 := allUpTo n (fun i => bAnd (bLt (getAt rX (2 * m + 2 * i)) (getAt rX (2 * m + 2 * i + 1)))
                                     (bLt (getAt rY (2 * m + 2 * i)) (getAt rY (2 * m + 2 * i + 1))))
  let c5 := allUpTo n (fun i => allUpTo n (fun j =>
    bImp (bNe (getAt gEnc i) (getAt gEnc j))
      (bOr (bOr (bLe (getAt rX (2 * m + 2 * i + 1)) (getAt rX (2 * m + 2 * j)))
                (bLe (getAt rX (2 * m + 2 * j + 1)) (getAt rX (2 * m + 2 * i))))
           (bOr (bLe (getAt rY (2 * m + 2 * i + 1)) (getAt rY (2 * m + 2 * j)))
                (bLe (getAt rY (2 * m + 2 * j + 1)) (getAt rY (2 * m + 2 * i)))))))
  let c6 := allUpTo E (fun a => allUpTo E (fun b => allUpTo E (fun c => allUpTo E (fun d =>
    combValidCell cfg a b c d))))
  bAnd (bAnd (bAnd c1 c2) (bAnd c3 c4)) (bAnd c5 c6)

lemma primrec_combValidCell :
    Primrec (fun p : ((((ℕ × ℕ) × ℕ) × ℕ) × ℕ) => combValidCell p.1.1.1.1 p.1.1.1.2 p.1.1.2 p.1.2 p.2) := by
  unfold combValidCell
  let hcfg : Primrec (fun p : ((((ℕ × ℕ) × ℕ) × ℕ) × ℕ) => p.1.1.1.1) :=
    Primrec.fst.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))
  let ha : Primrec (fun p : ((((ℕ × ℕ) × ℕ) × ℕ) × ℕ) => p.1.1.1.2) :=
    Primrec.snd.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))
  let hb : Primrec (fun p : ((((ℕ × ℕ) × ℕ) × ℕ) × ℕ) => p.1.1.2) :=
    Primrec.snd.comp (Primrec.fst.comp Primrec.fst)
  let hc : Primrec (fun p : ((((ℕ × ℕ) × ℕ) × ℕ) × ℕ) => p.1.2) :=
    Primrec.snd.comp Primrec.fst
  let hd : Primrec (fun p : ((((ℕ × ℕ) × ℕ) × ℕ) × ℕ) => p.2) := Primrec.snd
  let hm := primrec_p6_1.comp hcfg
  let hn := primrec_p6_2.comp hcfg
  let hE := Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 2) hm)
    (Primrec.nat_mul.comp (Primrec.const 2) hn)
  let hrX := primrec_p6_5.comp hcfg
  let hrY := primrec_p6_6.comp hcfg
  have hadjX : Primrec (fun p : ((((ℕ × ℕ) × ℕ) × ℕ) × ℕ) =>
      bAnd (bLt (getAt (p6_5 p.1.1.1.1) p.1.1.1.2) (getAt (p6_5 p.1.1.1.1) p.1.1.2))
        (allUpTo (2 * p6_1 p.1.1.1.1 + 2 * p6_2 p.1.1.1.1) (fun w =>
          bNot (bAnd (bLt (getAt (p6_5 p.1.1.1.1) p.1.1.1.2) (getAt (p6_5 p.1.1.1.1) w))
                     (bLt (getAt (p6_5 p.1.1.1.1) w) (getAt (p6_5 p.1.1.1.1) p.1.1.2)))))) :=
    primrec_bAnd.comp
      (primrec_bLt.comp (primrec_getAt.comp hrX ha) (primrec_getAt.comp hrX hb))
      (primrec_allUpTo hE
        (primrec_bNot.comp (primrec_bAnd.comp
          (primrec_bLt.comp (primrec_getAt.comp (hrX.comp Primrec.fst) (ha.comp Primrec.fst))
            (primrec_getAt.comp (hrX.comp Primrec.fst) Primrec.snd))
          (primrec_bLt.comp (primrec_getAt.comp (hrX.comp Primrec.fst) Primrec.snd)
            (primrec_getAt.comp (hrX.comp Primrec.fst) (hb.comp Primrec.fst))))))
  have hadjY : Primrec (fun p : ((((ℕ × ℕ) × ℕ) × ℕ) × ℕ) =>
      bAnd (bLt (getAt (p6_6 p.1.1.1.1) p.1.2) (getAt (p6_6 p.1.1.1.1) p.2))
        (allUpTo (2 * p6_1 p.1.1.1.1 + 2 * p6_2 p.1.1.1.1) (fun w =>
          bNot (bAnd (bLt (getAt (p6_6 p.1.1.1.1) p.1.2) (getAt (p6_6 p.1.1.1.1) w))
                     (bLt (getAt (p6_6 p.1.1.1.1) w) (getAt (p6_6 p.1.1.1.1) p.2)))))) :=
    primrec_bAnd.comp
      (primrec_bLt.comp (primrec_getAt.comp hrY hc) (primrec_getAt.comp hrY hd))
      (primrec_allUpTo hE
        (primrec_bNot.comp (primrec_bAnd.comp
          (primrec_bLt.comp (primrec_getAt.comp (hrY.comp Primrec.fst) (hc.comp Primrec.fst))
            (primrec_getAt.comp (hrY.comp Primrec.fst) Primrec.snd))
          (primrec_bLt.comp (primrec_getAt.comp (hrY.comp Primrec.fst) Primrec.snd)
            (primrec_getAt.comp (hrY.comp Primrec.fst) (hd.comp Primrec.fst))))))
  have hinR : Primrec (fun p : ((((ℕ × ℕ) × ℕ) × ℕ) × ℕ) =>
      exUpTo (p6_1 p.1.1.1.1) (fun r =>
        bAnd (bAnd (bLe (getAt (p6_5 p.1.1.1.1) (2 * r)) (getAt (p6_5 p.1.1.1.1) p.1.1.1.2))
                   (bLe (getAt (p6_5 p.1.1.1.1) p.1.1.2) (getAt (p6_5 p.1.1.1.1) (2 * r + 1))))
             (bAnd (bLe (getAt (p6_6 p.1.1.1.1) (2 * r)) (getAt (p6_6 p.1.1.1.1) p.1.2))
                   (bLe (getAt (p6_6 p.1.1.1.1) p.2) (getAt (p6_6 p.1.1.1.1) (2 * r + 1)))))) :=
    primrec_exUpTo hm
      (primrec_bAnd.comp
        (primrec_bAnd.comp
          (primrec_bLe.comp
            (primrec_getAt.comp (hrX.comp Primrec.fst) (Primrec.nat_mul.comp (Primrec.const 2) Primrec.snd))
            (primrec_getAt.comp (hrX.comp Primrec.fst) (ha.comp Primrec.fst)))
          (primrec_bLe.comp
            (primrec_getAt.comp (hrX.comp Primrec.fst) (hb.comp Primrec.fst))
            (primrec_getAt.comp (hrX.comp Primrec.fst)
              (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 2) Primrec.snd) (Primrec.const 1)))))
        (primrec_bAnd.comp
          (primrec_bLe.comp
            (primrec_getAt.comp (hrY.comp Primrec.fst) (Primrec.nat_mul.comp (Primrec.const 2) Primrec.snd))
            (primrec_getAt.comp (hrY.comp Primrec.fst) (hc.comp Primrec.fst)))
          (primrec_bLe.comp
            (primrec_getAt.comp (hrY.comp Primrec.fst) (hd.comp Primrec.fst))
            (primrec_getAt.comp (hrY.comp Primrec.fst)
              (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 2) Primrec.snd) (Primrec.const 1))))))
  have hinT : Primrec (fun p : ((((ℕ × ℕ) × ℕ) × ℕ) × ℕ) =>
      exUpTo (p6_2 p.1.1.1.1) (fun i =>
        bAnd (bAnd (bLe (getAt (p6_5 p.1.1.1.1) (2 * p6_1 p.1.1.1.1 + 2 * i)) (getAt (p6_5 p.1.1.1.1) p.1.1.1.2))
                   (bLe (getAt (p6_5 p.1.1.1.1) p.1.1.2) (getAt (p6_5 p.1.1.1.1) (2 * p6_1 p.1.1.1.1 + 2 * i + 1))))
             (bAnd (bLe (getAt (p6_6 p.1.1.1.1) (2 * p6_1 p.1.1.1.1 + 2 * i)) (getAt (p6_6 p.1.1.1.1) p.1.2))
                   (bLe (getAt (p6_6 p.1.1.1.1) p.2) (getAt (p6_6 p.1.1.1.1) (2 * p6_1 p.1.1.1.1 + 2 * i + 1)))))) :=
    primrec_exUpTo hn
      (primrec_bAnd.comp
        (primrec_bAnd.comp
          (primrec_bLe.comp
            (primrec_getAt.comp (hrX.comp Primrec.fst)
              (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 2) (hm.comp Primrec.fst))
                (Primrec.nat_mul.comp (Primrec.const 2) Primrec.snd)))
            (primrec_getAt.comp (hrX.comp Primrec.fst) (ha.comp Primrec.fst)))
          (primrec_bLe.comp
            (primrec_getAt.comp (hrX.comp Primrec.fst) (hb.comp Primrec.fst))
            (primrec_getAt.comp (hrX.comp Primrec.fst)
              (Primrec.nat_add.comp
                (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 2) (hm.comp Primrec.fst))
                  (Primrec.nat_mul.comp (Primrec.const 2) Primrec.snd))
                (Primrec.const 1)))))
        (primrec_bAnd.comp
          (primrec_bLe.comp
            (primrec_getAt.comp (hrY.comp Primrec.fst)
              (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 2) (hm.comp Primrec.fst))
                (Primrec.nat_mul.comp (Primrec.const 2) Primrec.snd)))
            (primrec_getAt.comp (hrY.comp Primrec.fst) (hc.comp Primrec.fst)))
          (primrec_bLe.comp
            (primrec_getAt.comp (hrY.comp Primrec.fst) (hd.comp Primrec.fst))
            (primrec_getAt.comp (hrY.comp Primrec.fst)
              (Primrec.nat_add.comp
                (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 2) (hm.comp Primrec.fst))
                  (Primrec.nat_mul.comp (Primrec.const 2) Primrec.snd))
                (Primrec.const 1))))))
  exact primrec_bImp.comp (primrec_bAnd.comp hadjX hadjY) (primrec_bIff.comp hinR hinT)

lemma primrec_combValidPacked : Primrec combValidPacked := by
  unfold combValidPacked
  let hm := primrec_p6_1
  let hn := primrec_p6_2
  let hk := primrec_p6_3
  let hg := primrec_p6_4
  let hrX := primrec_p6_5
  let hrY := primrec_p6_6
  let hE := Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 2) hm)
    (Primrec.nat_mul.comp (Primrec.const 2) hn)
  have hc1 : Primrec (fun cfg => allUpTo (p6_2 cfg) (fun i => bLt (getAt (p6_4 cfg) i) (p6_3 cfg))) :=
    primrec_allUpTo hn (primrec_bLt.comp (primrec_getAt.comp (hg.comp Primrec.fst) Primrec.snd) (hk.comp Primrec.fst))
  have hc2 : Primrec (fun cfg => allUpTo (p6_3 cfg) (fun c => exUpTo (p6_2 cfg) (fun i => bEq (getAt (p6_4 cfg) i) c))) :=
    primrec_allUpTo hk
      (primrec_exUpTo (hn.comp Primrec.fst)
        (primrec_bEq.comp (primrec_getAt.comp (hg.comp (Primrec.fst.comp Primrec.fst)) Primrec.snd)
          (Primrec.snd.comp Primrec.fst)))
  have hc3 : Primrec (fun cfg => allUpTo (p6_1 cfg) (fun r =>
      bAnd (bLt (getAt (p6_5 cfg) (2 * r)) (getAt (p6_5 cfg) (2 * r + 1)))
           (bLt (getAt (p6_6 cfg) (2 * r)) (getAt (p6_6 cfg) (2 * r + 1))))) :=
    primrec_allUpTo hm
      (primrec_bAnd.comp
        (primrec_bLt.comp
          (primrec_getAt.comp (hrX.comp Primrec.fst) (Primrec.nat_mul.comp (Primrec.const 2) Primrec.snd))
          (primrec_getAt.comp (hrX.comp Primrec.fst)
            (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 2) Primrec.snd) (Primrec.const 1))))
        (primrec_bLt.comp
          (primrec_getAt.comp (hrY.comp Primrec.fst) (Primrec.nat_mul.comp (Primrec.const 2) Primrec.snd))
          (primrec_getAt.comp (hrY.comp Primrec.fst)
            (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 2) Primrec.snd) (Primrec.const 1)))))
  have hc4 : Primrec (fun cfg => allUpTo (p6_2 cfg) (fun i =>
      bAnd (bLt (getAt (p6_5 cfg) (2 * p6_1 cfg + 2 * i)) (getAt (p6_5 cfg) (2 * p6_1 cfg + 2 * i + 1)))
           (bLt (getAt (p6_6 cfg) (2 * p6_1 cfg + 2 * i)) (getAt (p6_6 cfg) (2 * p6_1 cfg + 2 * i + 1))))) :=
    primrec_allUpTo hn
      (primrec_bAnd.comp
        (primrec_bLt.comp
          (primrec_getAt.comp (hrX.comp Primrec.fst)
            (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 2) (hm.comp Primrec.fst))
              (Primrec.nat_mul.comp (Primrec.const 2) Primrec.snd)))
          (primrec_getAt.comp (hrX.comp Primrec.fst)
            (Primrec.nat_add.comp
              (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 2) (hm.comp Primrec.fst))
                (Primrec.nat_mul.comp (Primrec.const 2) Primrec.snd))
              (Primrec.const 1))))
        (primrec_bLt.comp
          (primrec_getAt.comp (hrY.comp Primrec.fst)
            (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 2) (hm.comp Primrec.fst))
              (Primrec.nat_mul.comp (Primrec.const 2) Primrec.snd)))
          (primrec_getAt.comp (hrY.comp Primrec.fst)
            (Primrec.nat_add.comp
              (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 2) (hm.comp Primrec.fst))
                (Primrec.nat_mul.comp (Primrec.const 2) Primrec.snd))
              (Primrec.const 1)))))
  have hc5 : Primrec (fun cfg => allUpTo (p6_2 cfg) (fun i => allUpTo (p6_2 cfg) (fun j =>
      bImp (bNe (getAt (p6_4 cfg) i) (getAt (p6_4 cfg) j))
        (bOr (bOr (bLe (getAt (p6_5 cfg) (2 * p6_1 cfg + 2 * i + 1)) (getAt (p6_5 cfg) (2 * p6_1 cfg + 2 * j)))
                  (bLe (getAt (p6_5 cfg) (2 * p6_1 cfg + 2 * j + 1)) (getAt (p6_5 cfg) (2 * p6_1 cfg + 2 * i))))
             (bOr (bLe (getAt (p6_6 cfg) (2 * p6_1 cfg + 2 * i + 1)) (getAt (p6_6 cfg) (2 * p6_1 cfg + 2 * j)))
                  (bLe (getAt (p6_6 cfg) (2 * p6_1 cfg + 2 * j + 1)) (getAt (p6_6 cfg) (2 * p6_1 cfg + 2 * i)))))))) := by
    let hcfg2 : Primrec (fun p : (ℕ × ℕ) × ℕ => p.1.1) := Primrec.fst.comp Primrec.fst
    let hi2 : Primrec (fun p : (ℕ × ℕ) × ℕ => p.1.2) := Primrec.snd.comp Primrec.fst
    let hj2 : Primrec (fun p : (ℕ × ℕ) × ℕ => p.2) := Primrec.snd
    let h2m := Primrec.nat_mul.comp (Primrec.const 2) (hm.comp hcfg2)
    let hXi0 := Primrec.nat_add.comp h2m (Primrec.nat_mul.comp (Primrec.const 2) hi2)
    let hXi1 := Primrec.nat_add.comp hXi0 (Primrec.const 1)
    let hXj0 := Primrec.nat_add.comp h2m (Primrec.nat_mul.comp (Primrec.const 2) hj2)
    let hXj1 := Primrec.nat_add.comp hXj0 (Primrec.const 1)
    exact primrec_allUpTo hn (primrec_allUpTo (hn.comp Primrec.fst)
      (primrec_bImp.comp
        (primrec_bNe.comp (primrec_getAt.comp (hg.comp hcfg2) hi2) (primrec_getAt.comp (hg.comp hcfg2) hj2))
        (primrec_bOr.comp
          (primrec_bOr.comp
            (primrec_bLe.comp (primrec_getAt.comp (hrX.comp hcfg2) hXi1) (primrec_getAt.comp (hrX.comp hcfg2) hXj0))
            (primrec_bLe.comp (primrec_getAt.comp (hrX.comp hcfg2) hXj1) (primrec_getAt.comp (hrX.comp hcfg2) hXi0)))
          (primrec_bOr.comp
            (primrec_bLe.comp (primrec_getAt.comp (hrY.comp hcfg2) hXi1) (primrec_getAt.comp (hrY.comp hcfg2) hXj0))
            (primrec_bLe.comp (primrec_getAt.comp (hrY.comp hcfg2) hXj1) (primrec_getAt.comp (hrY.comp hcfg2) hXi0))))))
  have hc6 : Primrec (fun cfg => allUpTo (2 * p6_1 cfg + 2 * p6_2 cfg) (fun a =>
      allUpTo (2 * p6_1 cfg + 2 * p6_2 cfg) (fun b =>
      allUpTo (2 * p6_1 cfg + 2 * p6_2 cfg) (fun c =>
      allUpTo (2 * p6_1 cfg + 2 * p6_2 cfg) (fun d => combValidCell cfg a b c d))))) :=
    primrec_allUpTo hE
      (primrec_allUpTo (hE.comp Primrec.fst)
        (primrec_allUpTo (hE.comp (Primrec.fst.comp Primrec.fst))
          (primrec_allUpTo (hE.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)))
            primrec_combValidCell)))
  exact primrec_bAnd.comp
    (primrec_bAnd.comp (primrec_bAnd.comp hc1 hc2) (primrec_bAnd.comp hc3 hc4))
    (primrec_bAnd.comp hc5 hc6)

lemma bNot_bAnd_ne_zero (x y : ℕ) : bNot (bAnd x y) ≠ 0 ↔ ¬(x ≠ 0 ∧ y ≠ 0) := by
  rw [bNot_ne_zero, ← not_ne_iff, bAnd_ne_zero]

lemma combValidPacked_eq_one (m n k gEnc rXEnc rYEnc : ℕ) :
    combValidPacked (pack6 m n k gEnc rXEnc rYEnc) = 1 ↔
      CombValid m n k (getAt gEnc) (getAt rXEnc) (getAt rYEnc) := by
  have hp := p6_pack6 m n k gEnc rXEnc rYEnc
  unfold combValidPacked CombValid
  simp only [hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2.1, hp.2.2.2.2.2, combValidCell,
    bAnd_eq_one, bAnd_ne_zero, allUpTo_ne_zero, exUpTo_ne_zero, bImp_ne_zero, bIff_ne_zero,
    bOr_ne_zero, bNot_bAnd_ne_zero, bLt_ne_zero, bLe_ne_zero, bEq_ne_zero, bNe_ne_zero]
  constructor
  · rintro ⟨⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩, ⟨h5, h6⟩⟩
    refine ⟨h1, h2, h3, h4, ?_, ?_⟩
    · intro i hi j hj hne
      rcases h5 i hi j hj hne with (h | h) | (h | h)
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inr h))
    · intro a ha b hb hab hnoX c hc d hd hcd hnoY
      have hcell := h6 a ha b hb c hc d hd ⟨⟨hab, hnoX⟩, ⟨hcd, hnoY⟩⟩
      simpa [and_assoc] using hcell
  · rintro ⟨h1, h2, h3, h4, h5, h6⟩
    refine ⟨⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩, ⟨?_, ?_⟩⟩
    · intro i hi j hj hne
      rcases h5 i hi j hj hne with h | h | h | h
      · exact Or.inl (Or.inl h)
      · exact Or.inl (Or.inr h)
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr h)
    · intro a ha b hb c hc d hd ⟨⟨hab, hnoX⟩, ⟨hcd, hnoY⟩⟩
      have hcell := h6 a ha b hb hab hnoX c hc d hd hcd hnoY
      simpa [and_assoc] using hcell

/-! ### Section 3: Linear form builders, makeQueries, extractOutput, verifyCert and Primrec -/

def trimLin (m4 f : ℕ) : ℕ :=
  Nat.pair f.unpair.1 (encFun m4 (fun t => getAt f.unpair.2 t))

def linAdd (m4 f1 f2 : ℕ) : ℕ :=
  let b1 := f1.unpair.1.unpair
  let b2 := f2.unpair.1.unpair
  Nat.pair (Nat.pair (b1.1 + b2.1) (b1.2 + b2.2))
    (encFun m4 (fun t =>
      let p1 := (getAt f1.unpair.2 t).unpair
      let p2 := (getAt f2.unpair.2 t).unpair
      Nat.pair (p1.1 + p2.1) (p1.2 + p2.2)))

def linSub (m4 f1 f2 : ℕ) : ℕ :=
  let b1 := f1.unpair.1.unpair
  let b2 := f2.unpair.1.unpair
  Nat.pair (Nat.pair (b1.1 + b2.2) (b1.2 + b2.1))
    (encFun m4 (fun t =>
      let p1 := (getAt f1.unpair.2 t).unpair
      let p2 := (getAt f2.unpair.2 t).unpair
      Nat.pair (p1.1 + p2.2) (p1.2 + p2.1)))

def constCoordForm (m4 idx scale : ℕ) : ℕ :=
  Nat.pair 0 (encFun m4 (fun t => bIf (bEq t idx) (Nat.pair scale 0) 0))

def rectCoordIdx (ax u : ℕ) : ℕ :=
  4 * (u / 2) + bIf (bEq ax 0) (bIf (bEq (u % 2) 0) 0 2) (bIf (bEq (u % 2) 0) 1 3)

def constCoeffN (m ax u t : ℕ) : ℕ :=
  bAnd (bLt u (2 * m)) (bEq t (rectCoordIdx ax u))

def varCoeffN (m ax u j : ℕ) : ℕ :=
  bAnd (bLe (2 * m) u)
    (let i := (u - 2 * m) / 2
     let isHi := (u - 2 * m) % 2
     let baseVar := bIf (bEq ax 0) (3 * i) (3 * i + 1)
     let sideVar := 3 * i + 2
     bEq j baseVar + bAnd (bEq isHi 1) (bEq j sideVar))

def endptForm (m D witnessVarsEnc ax u : ℕ) : ℕ :=
  let m4 := 4 * m
  bIf (bLt u (2 * m))
    (constCoordForm m4 (rectCoordIdx ax u) (D + 1))
    (let i := (u - 2 * m) / 2
     let isHi := (u - 2 * m) % 2
     let baseVar := bIf (bEq ax 0) (3 * i) (3 * i + 1)
     let baseF := trimLin m4 (getAt witnessVarsEnc baseVar)
     let sideF := trimLin m4 (getAt witnessVarsEnc (3 * i + 2))
     bIf (bEq isHi 0) baseF (linAdd m4 baseF sideF))

def motzkinRHSForm (m n' cert isNeg : ℕ) : ℕ :=
  let E := 2 * m + 2 * n'
  let slots := 2 * E * E
  let yEnc := cert.unpair.1
  let zEnc := cert.unpair.2
  let cPos (t : ℕ) : ℕ :=
    sumUpTo slots (fun s =>
      let ax := s / (E * E)
      let u := (s % (E * E)) / E
      let w := s % E
      let yp := (getAt yEnc s).unpair.1
      let yn := (getAt yEnc s).unpair.2
      let zv := getAt zEnc s
      (yp + zv) * constCoeffN m ax u t + yn * constCoeffN m ax w t)
  let cNeg (t : ℕ) : ℕ :=
    sumUpTo slots (fun s =>
      let ax := s / (E * E)
      let u := (s % (E * E)) / E
      let w := s % E
      let yp := (getAt yEnc s).unpair.1
      let yn := (getAt yEnc s).unpair.2
      let zv := getAt zEnc s
      yn * constCoeffN m ax u t + (yp + zv) * constCoeffN m ax w t)
  Nat.pair 0 (encFun (4 * m) (fun t =>
    bIf (bEq isNeg 0) (Nat.pair (cPos t) (cNeg t)) (Nat.pair (cNeg t) (cPos t))))

def codeN (code : ℕ) : ℕ := code.unpair.1
def codeSat (code : ℕ) : ℕ := code.unpair.2.unpair.1
def codeUnsat (code : ℕ) : ℕ := code.unpair.2.unpair.2

def satG (sat : ℕ) : ℕ := sat.unpair.1
def satRX (sat : ℕ) : ℕ := sat.unpair.2.unpair.1
def satRY (sat : ℕ) : ℕ := sat.unpair.2.unpair.2.unpair.1
def satD (sat : ℕ) : ℕ := sat.unpair.2.unpair.2.unpair.2.unpair.1
def satVars (sat : ℕ) : ℕ := sat.unpair.2.unpair.2.unpair.2.unpair.2

def satQueryCount (m n : ℕ) : ℕ := 2 * (2 * m + 2 * n) * (2 * m + 2 * n)

def unsatOffset (k m n q : ℕ) : ℕ :=
  satQueryCount m n + 2 * sumUpTo q (fun r => totalArr k m r)

def totalQueries (k m n : ℕ) : ℕ := unsatOffset k m n n

def queryAt (k m code pos : ℕ) : ℕ :=
  let n := codeN code
  let sat := codeSat code
  let unsat := codeUnsat code
  let E := 2 * m + 2 * n
  let satCnt := satQueryCount m n
  bIf (bLt pos satCnt)
    (let ax := pos / (E * E)
     let u := (pos % (E * E)) / E
     let w := pos % E
     linSub (4 * m) (endptForm m (satD sat) (satVars sat) ax u)
                    (endptForm m (satD sat) (satVars sat) ax w))
    (let n' := sumUpTo n (fun q => bLe (unsatOffset k m n (q + 1)) pos)
     let rem := pos - unsatOffset k m n n'
     let idx := rem / 2
     let isNeg := rem % 2
     motzkinRHSForm m n' (getAt (getAt unsat n') idx) isNeg)

def makeQueries (arg : ℕ) : ℕ :=
  let k := arg.unpair.1
  let m := arg.unpair.2.unpair.1
  let code := arg.unpair.2.unpair.2
  encFun (totalQueries k m (codeN code)) (fun pos => queryAt k m code pos)

def extractOutput (arg : ℕ) : ℕ :=
  let m := arg.unpair.2.unpair.1
  let code := arg.unpair.2.unpair.2
  let n := codeN code
  let sat := codeSat code
  let gEnc := satG sat
  let D := satD sat
  let vars := satVars sat
  encFun n (fun i =>
    let fx := Nat.pair D (trimLin (4 * m) (getAt vars (3 * i)))
    let fy := Nat.pair D (trimLin (4 * m) (getAt vars (3 * i + 1)))
    let fs := Nat.pair D (trimLin (4 * m) (getAt vars (3 * i + 2)))
    Nat.pair (getAt gEnc i) (Nat.pair fx (Nat.pair fy fs)))

def motzkinCheck (m n' rXEnc rYEnc cert bitPos bitNeg : ℕ) : ℕ :=
  let E := 2 * m + 2 * n'
  let slots := 2 * E * E
  let yEnc := cert.unpair.1
  let zEnc := cert.unpair.2
  let suppOk := allUpTo slots (fun s =>
    let ax := s / (E * E)
    let u := (s % (E * E)) / E
    let w := s % E
    let rU := bIf (bEq ax 0) (getAt rXEnc u) (getAt rYEnc u)
    let rW := bIf (bEq ax 0) (getAt rXEnc w) (getAt rYEnc w)
    let yp := (getAt yEnc s).unpair.1
    let yn := (getAt yEnc s).unpair.2
    let zv := getAt zEnc s
    bAnd (bImp (bNe rU rW) (bAnd (bEq yp 0) (bEq yn 0)))
         (bImp (bNot (bLt rU rW)) (bEq zv 0)))
  let varOk := allUpTo (3 * n') (fun j =>
    let sPos := sumUpTo slots (fun s =>
      let ax := s / (E * E)
      let u := (s % (E * E)) / E
      let w := s % E
      let yp := (getAt yEnc s).unpair.1
      let yn := (getAt yEnc s).unpair.2
      let zv := getAt zEnc s
      (yp + zv) * varCoeffN m ax u j + yn * varCoeffN m ax w j)
    let sNeg := sumUpTo slots (fun s =>
      let ax := s / (E * E)
      let u := (s % (E * E)) / E
      let w := s % E
      let yp := (getAt yEnc s).unpair.1
      let yn := (getAt yEnc s).unpair.2
      let zv := getAt zEnc s
      yn * varCoeffN m ax u j + (yp + zv) * varCoeffN m ax w j)
    bEq sPos sNeg)
  let hasPosZ := exUpTo slots (fun s => bLt 0 (getAt zEnc s))
  let signOk := bOr (bAnd hasPosZ (bEq bitNeg 1))
                    (bAnd (bNot hasPosZ) (bOr (bEq bitPos 0) (bEq bitNeg 0)))
  bAnd (bAnd suppOk varOk) signOk

def verifyCert (arg : ℕ) : ℕ :=
  let k := arg.unpair.1
  let m := arg.unpair.2.unpair.1
  let code := arg.unpair.2.unpair.2.unpair.1
  let bits := arg.unpair.2.unpair.2.unpair.2
  let n := codeN code
  let sat := codeSat code
  let unsat := codeUnsat code
  let gEnc := satG sat
  let rXEnc := satRX sat
  let rYEnc := satRY sat
  let E := 2 * m + 2 * n
  let kOk := bLe 1 k
  let satCombOk := combValidPacked (pack6 m n k gEnc rXEnc rYEnc)
  let satOrdOk := allUpTo 2 (fun ax => allUpTo E (fun u => allUpTo E (fun w =>
    let rU := bIf (bEq ax 0) (getAt rXEnc u) (getAt rYEnc u)
    let rW := bIf (bEq ax 0) (getAt rXEnc w) (getAt rYEnc w)
    let bUW := getAt bits ((ax * E + u) * E + w)
    let bWU := getAt bits ((ax * E + w) * E + u)
    bAnd (bImp (bEq rU rW) (bAnd (bEq bUW 1) (bEq bWU 1)))
         (bImp (bLt rU rW) (bEq bWU 0)))))
  let unsatOk := allUpTo n (fun n' =>
    let off := unsatOffset k m n n'
    allUpTo (totalArr k m n') (fun idx =>
      let g' := idxToG k n' idx
      let rX' := idxToRX k m n' idx
      let rY' := idxToRY k m n' idx
      bImp (combValidPacked (pack6 m n' k g' rX' rY'))
           (motzkinCheck m n' rX' rY' (getAt (getAt unsat n') idx)
             (getAt bits (off + 2 * idx)) (getAt bits (off + 2 * idx + 1)))))
  bAnd (bAnd kOk satCombOk) (bAnd satOrdOk unsatOk)

/-! ### Primrec proofs for makeQueries, extractOutput, verifyCert -/

lemma primrec_trimLin {α : Type*} [Primcodable α] {m4 f : α → ℕ}
    (hm4 : Primrec m4) (hf : Primrec f) : Primrec (fun a => trimLin (m4 a) (f a)) := by
  unfold trimLin
  exact primrec_natPair.comp
    (Primrec.fst.comp (Primrec.unpair.comp hf))
    (primrec_encFun hm4
      (primrec_getAt.comp (Primrec.snd.comp (Primrec.unpair.comp (hf.comp Primrec.fst))) Primrec.snd))

lemma primrec_linAdd {α : Type*} [Primcodable α] {m4 f1 f2 : α → ℕ}
    (hm4 : Primrec m4) (hf1 : Primrec f1) (hf2 : Primrec f2) :
    Primrec (fun a => linAdd (m4 a) (f1 a) (f2 a)) := by
  unfold linAdd
  let hb1 := Primrec.unpair.comp (Primrec.fst.comp (Primrec.unpair.comp hf1))
  let hb2 := Primrec.unpair.comp (Primrec.fst.comp (Primrec.unpair.comp hf2))
  let hp1 := Primrec.unpair.comp (primrec_getAt.comp (Primrec.snd.comp (Primrec.unpair.comp (hf1.comp Primrec.fst))) Primrec.snd)
  let hp2 := Primrec.unpair.comp (primrec_getAt.comp (Primrec.snd.comp (Primrec.unpair.comp (hf2.comp Primrec.fst))) Primrec.snd)
  exact primrec_natPair.comp
    (primrec_natPair.comp
      (Primrec.nat_add.comp (Primrec.fst.comp hb1) (Primrec.fst.comp hb2))
      (Primrec.nat_add.comp (Primrec.snd.comp hb1) (Primrec.snd.comp hb2)))
    (primrec_encFun hm4
      (primrec_natPair.comp
        (Primrec.nat_add.comp (Primrec.fst.comp hp1) (Primrec.fst.comp hp2))
        (Primrec.nat_add.comp (Primrec.snd.comp hp1) (Primrec.snd.comp hp2))))

lemma primrec_linSub {α : Type*} [Primcodable α] {m4 f1 f2 : α → ℕ}
    (hm4 : Primrec m4) (hf1 : Primrec f1) (hf2 : Primrec f2) :
    Primrec (fun a => linSub (m4 a) (f1 a) (f2 a)) := by
  unfold linSub
  let hb1 := Primrec.unpair.comp (Primrec.fst.comp (Primrec.unpair.comp hf1))
  let hb2 := Primrec.unpair.comp (Primrec.fst.comp (Primrec.unpair.comp hf2))
  let hp1 := Primrec.unpair.comp (primrec_getAt.comp (Primrec.snd.comp (Primrec.unpair.comp (hf1.comp Primrec.fst))) Primrec.snd)
  let hp2 := Primrec.unpair.comp (primrec_getAt.comp (Primrec.snd.comp (Primrec.unpair.comp (hf2.comp Primrec.fst))) Primrec.snd)
  exact primrec_natPair.comp
    (primrec_natPair.comp
      (Primrec.nat_add.comp (Primrec.fst.comp hb1) (Primrec.snd.comp hb2))
      (Primrec.nat_add.comp (Primrec.snd.comp hb1) (Primrec.fst.comp hb2)))
    (primrec_encFun hm4
      (primrec_natPair.comp
        (Primrec.nat_add.comp (Primrec.fst.comp hp1) (Primrec.snd.comp hp2))
        (Primrec.nat_add.comp (Primrec.snd.comp hp1) (Primrec.fst.comp hp2))))

lemma primrec_constCoordForm {α : Type*} [Primcodable α] {m4 idx scale : α → ℕ}
    (hm4 : Primrec m4) (hidx : Primrec idx) (hscale : Primrec scale) :
    Primrec (fun a => constCoordForm (m4 a) (idx a) (scale a)) := by
  unfold constCoordForm
  exact primrec_natPair.comp (Primrec.const 0)
    (primrec_encFun hm4
      (primrec_bIf
        (primrec_bEq.comp Primrec.snd (hidx.comp Primrec.fst))
        (primrec_natPair.comp (hscale.comp Primrec.fst) (Primrec.const 0))
        (Primrec.const 0)))

lemma primrec_rectCoordIdx {α : Type*} [Primcodable α] {ax u : α → ℕ}
    (hax : Primrec ax) (hu : Primrec u) : Primrec (fun a => rectCoordIdx (ax a) (u a)) := by
  unfold rectCoordIdx
  exact Primrec.nat_add.comp
    (Primrec.nat_mul.comp (Primrec.const 4) (Primrec.nat_div.comp hu (Primrec.const 2)))
    (primrec_bIf (primrec_bEq.comp hax (Primrec.const 0))
      (primrec_bIf (primrec_bEq.comp (Primrec.nat_mod.comp hu (Primrec.const 2)) (Primrec.const 0))
        (Primrec.const 0) (Primrec.const 2))
      (primrec_bIf (primrec_bEq.comp (Primrec.nat_mod.comp hu (Primrec.const 2)) (Primrec.const 0))
        (Primrec.const 1) (Primrec.const 3)))

lemma primrec_constCoeffN {α : Type*} [Primcodable α] {m ax u t : α → ℕ}
    (hm : Primrec m) (hax : Primrec ax) (hu : Primrec u) (ht : Primrec t) :
    Primrec (fun a => constCoeffN (m a) (ax a) (u a) (t a)) := by
  unfold constCoeffN
  exact primrec_bAnd.comp
    (primrec_bLt.comp hu (Primrec.nat_mul.comp (Primrec.const 2) hm))
    (primrec_bEq.comp ht (primrec_rectCoordIdx hax hu))

lemma primrec_varCoeffN {α : Type*} [Primcodable α] {m ax u j : α → ℕ}
    (hm : Primrec m) (hax : Primrec ax) (hu : Primrec u) (hj : Primrec j) :
    Primrec (fun a => varCoeffN (m a) (ax a) (u a) (j a)) := by
  unfold varCoeffN
  let h2m := Primrec.nat_mul.comp (Primrec.const 2) hm
  let hdiff := Primrec.nat_sub.comp hu h2m
  let hi := Primrec.nat_div.comp hdiff (Primrec.const 2)
  let hisHi := Primrec.nat_mod.comp hdiff (Primrec.const 2)
  let hbase := primrec_bIf (primrec_bEq.comp hax (Primrec.const 0))
    (Primrec.nat_mul.comp (Primrec.const 3) hi)
    (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 3) hi) (Primrec.const 1))
  let hside := Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 3) hi) (Primrec.const 2)
  exact primrec_bAnd.comp
    (primrec_bLe.comp h2m hu)
    (Primrec.nat_add.comp
      (primrec_bEq.comp hj hbase)
      (primrec_bAnd.comp (primrec_bEq.comp hisHi (Primrec.const 1)) (primrec_bEq.comp hj hside)))

lemma primrec_endptForm {α : Type*} [Primcodable α] {m D vars ax u : α → ℕ}
    (hm : Primrec m) (hD : Primrec D) (hvars : Primrec vars) (hax : Primrec ax) (hu : Primrec u) :
    Primrec (fun a => endptForm (m a) (D a) (vars a) (ax a) (u a)) := by
  unfold endptForm
  let hm4 := Primrec.nat_mul.comp (Primrec.const 4) hm
  let h2m := Primrec.nat_mul.comp (Primrec.const 2) hm
  let hdiff := Primrec.nat_sub.comp hu h2m
  let hi := Primrec.nat_div.comp hdiff (Primrec.const 2)
  let hisHi := Primrec.nat_mod.comp hdiff (Primrec.const 2)
  let hbaseVar := primrec_bIf (primrec_bEq.comp hax (Primrec.const 0))
    (Primrec.nat_mul.comp (Primrec.const 3) hi)
    (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 3) hi) (Primrec.const 1))
  let hbaseF := primrec_trimLin hm4 (primrec_getAt.comp hvars hbaseVar)
  let hsideF := primrec_trimLin hm4
    (primrec_getAt.comp hvars (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 3) hi) (Primrec.const 2)))
  exact primrec_bIf
    (primrec_bLt.comp hu h2m)
    (primrec_constCoordForm hm4 (primrec_rectCoordIdx hax hu) (Primrec.nat_add.comp hD (Primrec.const 1)))
    (primrec_bIf (primrec_bEq.comp hisHi (Primrec.const 0)) hbaseF (primrec_linAdd hm4 hbaseF hsideF))

lemma primrec_motzkinRHSForm {α : Type*} [Primcodable α] {m n' cert isNeg : α → ℕ}
    (hm : Primrec m) (hn' : Primrec n') (hcert : Primrec cert) (hisNeg : Primrec isNeg) :
    Primrec (fun a => motzkinRHSForm (m a) (n' a) (cert a) (isNeg a)) := by
  unfold motzkinRHSForm
  let hm4 := Primrec.nat_mul.comp (Primrec.const 4) hm
  let hE := Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 2) hm)
    (Primrec.nat_mul.comp (Primrec.const 2) hn')
  let hEE := Primrec.nat_mul.comp hE hE
  let hslots := Primrec.nat_mul.comp (Primrec.nat_mul.comp (Primrec.const 2) hE) hE
  let hyEnc := Primrec.fst.comp (Primrec.unpair.comp hcert)
  let hzEnc := Primrec.snd.comp (Primrec.unpair.comp hcert)
  let ha2 : Primrec (fun p : (α × ℕ) × ℕ => p.1.1) := Primrec.fst.comp Primrec.fst
  let ht2 : Primrec (fun p : (α × ℕ) × ℕ => p.1.2) := Primrec.snd.comp Primrec.fst
  let hs2 : Primrec (fun p : (α × ℕ) × ℕ => p.2) := Primrec.snd
  let hax := Primrec.nat_div.comp hs2 (hEE.comp ha2)
  let hu := Primrec.nat_div.comp (Primrec.nat_mod.comp hs2 (hEE.comp ha2)) (hE.comp ha2)
  let hw := Primrec.nat_mod.comp hs2 (hE.comp ha2)
  let hyp := Primrec.fst.comp (Primrec.unpair.comp (primrec_getAt.comp (hyEnc.comp ha2) hs2))
  let hyn := Primrec.snd.comp (Primrec.unpair.comp (primrec_getAt.comp (hyEnc.comp ha2) hs2))
  let hzv := primrec_getAt.comp (hzEnc.comp ha2) hs2
  let hcu := primrec_constCoeffN (hm.comp ha2) hax hu ht2
  let hcw := primrec_constCoeffN (hm.comp ha2) hax hw ht2
  let hcPos := primrec_sumUpTo' (hslots.comp (Primrec.fst : Primrec (fun p : α × ℕ => p.1)))
    (Primrec.nat_add.comp
      (Primrec.nat_mul.comp (Primrec.nat_add.comp hyp hzv) hcu)
      (Primrec.nat_mul.comp hyn hcw))
  let hcNeg := primrec_sumUpTo' (hslots.comp (Primrec.fst : Primrec (fun p : α × ℕ => p.1)))
    (Primrec.nat_add.comp
      (Primrec.nat_mul.comp hyn hcu)
      (Primrec.nat_mul.comp (Primrec.nat_add.comp hyp hzv) hcw))
  exact primrec_natPair.comp (Primrec.const 0)
    (primrec_encFun hm4
      (primrec_bIf (primrec_bEq.comp (hisNeg.comp (Primrec.fst : Primrec (fun p : α × ℕ => p.1))) (Primrec.const 0))
        (primrec_natPair.comp hcPos hcNeg)
        (primrec_natPair.comp hcNeg hcPos)))

lemma primrec_totalArr {α : Type*} [Primcodable α] {k m n : α → ℕ}
    (hk : Primrec k) (hm : Primrec m) (hn : Primrec n) :
    Primrec (fun a => totalArr (k a) (m a) (n a)) := by
  unfold totalArr
  let hE := Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 2) hm)
    (Primrec.nat_mul.comp (Primrec.const 2) hn)
  let hEE := primrec_pow.comp hE hE
  exact Primrec.nat_mul.comp (Primrec.nat_mul.comp (primrec_pow.comp hk hn) hEE) hEE

lemma primrec_idxToG {α : Type*} [Primcodable α] {k n idx : α → ℕ}
    (hk : Primrec k) (hn : Primrec n) (hidx : Primrec idx) :
    Primrec (fun a => idxToG (k a) (n a) (idx a)) := by
  unfold idxToG
  exact primrec_encFun hn
    (primrec_digitAt (hk.comp Primrec.fst)
      (Primrec.nat_mod.comp (hidx.comp Primrec.fst) (primrec_pow.comp (hk.comp Primrec.fst) (hn.comp Primrec.fst)))
      Primrec.snd)

lemma primrec_idxToRX {α : Type*} [Primcodable α] {k m n idx : α → ℕ}
    (hk : Primrec k) (hm : Primrec m) (hn : Primrec n) (hidx : Primrec idx) :
    Primrec (fun a => idxToRX (k a) (m a) (n a) (idx a)) := by
  unfold idxToRX
  let hE := Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 2) hm)
    (Primrec.nat_mul.comp (Primrec.const 2) hn)
  exact primrec_encFun hE
    (primrec_digitAt (hE.comp Primrec.fst)
      (Primrec.nat_mod.comp
        (Primrec.nat_div.comp (hidx.comp Primrec.fst) (primrec_pow.comp (hk.comp Primrec.fst) (hn.comp Primrec.fst)))
        (primrec_pow.comp (hE.comp Primrec.fst) (hE.comp Primrec.fst)))
      Primrec.snd)

lemma primrec_idxToRY {α : Type*} [Primcodable α] {k m n idx : α → ℕ}
    (hk : Primrec k) (hm : Primrec m) (hn : Primrec n) (hidx : Primrec idx) :
    Primrec (fun a => idxToRY (k a) (m a) (n a) (idx a)) := by
  unfold idxToRY
  let hE := Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 2) hm)
    (Primrec.nat_mul.comp (Primrec.const 2) hn)
  exact primrec_encFun hE
    (primrec_digitAt (hE.comp Primrec.fst)
      (Primrec.nat_div.comp (hidx.comp Primrec.fst)
        (Primrec.nat_mul.comp
          (primrec_pow.comp (hk.comp Primrec.fst) (hn.comp Primrec.fst))
          (primrec_pow.comp (hE.comp Primrec.fst) (hE.comp Primrec.fst))))
      Primrec.snd)

lemma primrec_satQueryCount {α : Type*} [Primcodable α] {m n : α → ℕ}
    (hm : Primrec m) (hn : Primrec n) : Primrec (fun a => satQueryCount (m a) (n a)) := by
  unfold satQueryCount
  let hE := Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 2) hm)
    (Primrec.nat_mul.comp (Primrec.const 2) hn)
  exact Primrec.nat_mul.comp (Primrec.nat_mul.comp (Primrec.const 2) hE) hE

lemma primrec_unsatOffset {α : Type*} [Primcodable α] {k m n q : α → ℕ}
    (hk : Primrec k) (hm : Primrec m) (hn : Primrec n) (hq : Primrec q) :
    Primrec (fun a => unsatOffset (k a) (m a) (n a) (q a)) := by
  unfold unsatOffset
  exact Primrec.nat_add.comp (primrec_satQueryCount hm hn)
    (Primrec.nat_mul.comp (Primrec.const 2)
      (primrec_sumUpTo hq (primrec_totalArr (hk.comp Primrec.fst) (hm.comp Primrec.fst) Primrec.snd)))

lemma primrec_codeN : Primrec codeN := Primrec.fst.comp Primrec.unpair
lemma primrec_codeSat : Primrec codeSat := Primrec.fst.comp (Primrec.unpair.comp (Primrec.snd.comp Primrec.unpair))
lemma primrec_codeUnsat : Primrec codeUnsat := Primrec.snd.comp (Primrec.unpair.comp (Primrec.snd.comp Primrec.unpair))
lemma primrec_satG : Primrec satG := Primrec.fst.comp Primrec.unpair
lemma primrec_satRX : Primrec satRX := Primrec.fst.comp (Primrec.unpair.comp (Primrec.snd.comp Primrec.unpair))
lemma primrec_satRY : Primrec satRY :=
  Primrec.fst.comp (Primrec.unpair.comp (Primrec.snd.comp (Primrec.unpair.comp (Primrec.snd.comp Primrec.unpair))))
lemma primrec_satD : Primrec satD :=
  Primrec.fst.comp (Primrec.unpair.comp (Primrec.snd.comp (Primrec.unpair.comp (Primrec.snd.comp (Primrec.unpair.comp (Primrec.snd.comp Primrec.unpair))))))
lemma primrec_satVars : Primrec satVars :=
  Primrec.snd.comp (Primrec.unpair.comp (Primrec.snd.comp (Primrec.unpair.comp (Primrec.snd.comp (Primrec.unpair.comp (Primrec.snd.comp Primrec.unpair))))))

lemma primrec_makeQueries : Primrec makeQueries := by
  unfold makeQueries
  let hk : Primrec (fun arg : ℕ => arg.unpair.1) := Primrec.fst.comp Primrec.unpair
  let hm : Primrec (fun arg : ℕ => arg.unpair.2.unpair.1) :=
    Primrec.fst.comp (Primrec.unpair.comp (Primrec.snd.comp Primrec.unpair))
  let hcode : Primrec (fun arg : ℕ => arg.unpair.2.unpair.2) :=
    Primrec.snd.comp (Primrec.unpair.comp (Primrec.snd.comp Primrec.unpair))
  let hn := primrec_codeN.comp hcode
  refine primrec_encFun (primrec_unsatOffset hk hm hn hn) ?_
  unfold queryAt
  let ha : Primrec (fun p : ℕ × ℕ => p.1) := Primrec.fst
  let hpos : Primrec (fun p : ℕ × ℕ => p.2) := Primrec.snd
  let hk' := hk.comp ha
  let hm' := hm.comp ha
  let hcode' := hcode.comp ha
  let hn' := primrec_codeN.comp hcode'
  let hsat := primrec_codeSat.comp hcode'
  let hunsat := primrec_codeUnsat.comp hcode'
  let hE := Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 2) hm')
    (Primrec.nat_mul.comp (Primrec.const 2) hn')
  let hEE := Primrec.nat_mul.comp hE hE
  let hsatCnt := primrec_satQueryCount hm' hn'
  let hax := Primrec.nat_div.comp hpos hEE
  let hu := Primrec.nat_div.comp (Primrec.nat_mod.comp hpos hEE) hE
  let hw := Primrec.nat_mod.comp hpos hE
  let hsatBranch := primrec_linSub (Primrec.nat_mul.comp (Primrec.const 4) hm')
    (primrec_endptForm hm' (primrec_satD.comp hsat) (primrec_satVars.comp hsat) hax hu)
    (primrec_endptForm hm' (primrec_satD.comp hsat) (primrec_satVars.comp hsat) hax hw)
  let hqIdx := primrec_sumUpTo' hn'
    (primrec_bLe.comp
      (primrec_unsatOffset (hk'.comp (Primrec.fst : Primrec (fun p : (ℕ × ℕ) × ℕ => p.1)))
        (hm'.comp (Primrec.fst : Primrec (fun p : (ℕ × ℕ) × ℕ => p.1)))
        (hn'.comp (Primrec.fst : Primrec (fun p : (ℕ × ℕ) × ℕ => p.1)))
        (Primrec.nat_add.comp Primrec.snd (Primrec.const 1)))
      (hpos.comp (Primrec.fst : Primrec (fun p : (ℕ × ℕ) × ℕ => p.1))))
  let hrem := Primrec.nat_sub.comp hpos (primrec_unsatOffset hk' hm' hn' hqIdx)
  let hunsatBranch := primrec_motzkinRHSForm hm' hqIdx
    (primrec_getAt.comp (primrec_getAt.comp hunsat hqIdx) (Primrec.nat_div.comp hrem (Primrec.const 2)))
    (Primrec.nat_mod.comp hrem (Primrec.const 2))
  exact primrec_bIf (primrec_bLt.comp hpos hsatCnt) hsatBranch hunsatBranch

lemma primrec_extractOutput : Primrec extractOutput := by
  unfold extractOutput
  let hm : Primrec (fun arg : ℕ => arg.unpair.2.unpair.1) :=
    Primrec.fst.comp (Primrec.unpair.comp (Primrec.snd.comp Primrec.unpair))
  let hcode : Primrec (fun arg : ℕ => arg.unpair.2.unpair.2) :=
    Primrec.snd.comp (Primrec.unpair.comp (Primrec.snd.comp Primrec.unpair))
  let hn := primrec_codeN.comp hcode
  let hsat := primrec_codeSat.comp hcode
  let ha : Primrec (fun p : ℕ × ℕ => p.1) := Primrec.fst
  let hi : Primrec (fun p : ℕ × ℕ => p.2) := Primrec.snd
  let hm4 := Primrec.nat_mul.comp (Primrec.const 4) (hm.comp ha)
  let hD := primrec_satD.comp (hsat.comp ha)
  let hvars := primrec_satVars.comp (hsat.comp ha)
  let hg := primrec_satG.comp (hsat.comp ha)
  let h3i := Primrec.nat_mul.comp (Primrec.const 3) hi
  let hfx := primrec_natPair.comp hD (primrec_trimLin hm4 (primrec_getAt.comp hvars h3i))
  let hfy := primrec_natPair.comp hD (primrec_trimLin hm4 (primrec_getAt.comp hvars (Primrec.nat_add.comp h3i (Primrec.const 1))))
  let hfs := primrec_natPair.comp hD (primrec_trimLin hm4 (primrec_getAt.comp hvars (Primrec.nat_add.comp h3i (Primrec.const 2))))
  exact primrec_encFun hn
    (primrec_natPair.comp (primrec_getAt.comp hg hi)
      (primrec_natPair.comp hfx (primrec_natPair.comp hfy hfs)))

lemma primrec_motzkinCheck {α : Type*} [Primcodable α] {m n' rX rY cert bp bn : α → ℕ}
    (hm : Primrec m) (hn' : Primrec n') (hrX : Primrec rX) (hrY : Primrec rY)
    (hcert : Primrec cert) (hbp : Primrec bp) (hbn : Primrec bn) :
    Primrec (fun a => motzkinCheck (m a) (n' a) (rX a) (rY a) (cert a) (bp a) (bn a)) := by
  unfold motzkinCheck
  let hE := Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 2) hm)
    (Primrec.nat_mul.comp (Primrec.const 2) hn')
  let hEE := Primrec.nat_mul.comp hE hE
  let hslots := Primrec.nat_mul.comp (Primrec.nat_mul.comp (Primrec.const 2) hE) hE
  let hyEnc := Primrec.fst.comp (Primrec.unpair.comp hcert)
  let hzEnc := Primrec.snd.comp (Primrec.unpair.comp hcert)
  have hsupp : Primrec (fun a => allUpTo (2 * (2 * m a + 2 * n' a) * (2 * m a + 2 * n' a)) (fun s =>
      let E := 2 * m a + 2 * n' a
      let ax := s / (E * E)
      let u := (s % (E * E)) / E
      let w := s % E
      let rU := bIf (bEq ax 0) (getAt (rX a) u) (getAt (rY a) u)
      let rW := bIf (bEq ax 0) (getAt (rX a) w) (getAt (rY a) w)
      let yp := (getAt (cert a).unpair.1 s).unpair.1
      let yn := (getAt (cert a).unpair.1 s).unpair.2
      let zv := getAt (cert a).unpair.2 s
      bAnd (bImp (bNe rU rW) (bAnd (bEq yp 0) (bEq yn 0)))
           (bImp (bNot (bLt rU rW)) (bEq zv 0)))) := by
    let ha : Primrec (fun p : α × ℕ => p.1) := Primrec.fst
    let hs : Primrec (fun p : α × ℕ => p.2) := Primrec.snd
    let hax := Primrec.nat_div.comp hs (hEE.comp ha)
    let hu := Primrec.nat_div.comp (Primrec.nat_mod.comp hs (hEE.comp ha)) (hE.comp ha)
    let hw := Primrec.nat_mod.comp hs (hE.comp ha)
    let hrU := primrec_bIf (primrec_bEq.comp hax (Primrec.const 0))
      (primrec_getAt.comp (hrX.comp ha) hu) (primrec_getAt.comp (hrY.comp ha) hu)
    let hrW := primrec_bIf (primrec_bEq.comp hax (Primrec.const 0))
      (primrec_getAt.comp (hrX.comp ha) hw) (primrec_getAt.comp (hrY.comp ha) hw)
    let hyp := Primrec.fst.comp (Primrec.unpair.comp (primrec_getAt.comp (hyEnc.comp ha) hs))
    let hyn := Primrec.snd.comp (Primrec.unpair.comp (primrec_getAt.comp (hyEnc.comp ha) hs))
    let hzv := primrec_getAt.comp (hzEnc.comp ha) hs
    exact primrec_allUpTo hslots
      (primrec_bAnd.comp
        (primrec_bImp.comp (primrec_bNe.comp hrU hrW)
          (primrec_bAnd.comp (primrec_bEq.comp hyp (Primrec.const 0)) (primrec_bEq.comp hyn (Primrec.const 0))))
        (primrec_bImp.comp (primrec_bNot.comp (primrec_bLt.comp hrU hrW))
          (primrec_bEq.comp hzv (Primrec.const 0))))
  have hvar : Primrec (fun a => allUpTo (3 * n' a) (fun j =>
      let E := 2 * m a + 2 * n' a
      let slots := 2 * E * E
      let sPos := sumUpTo slots (fun s =>
        let ax := s / (E * E)
        let u := (s % (E * E)) / E
        let w := s % E
        let yp := (getAt (cert a).unpair.1 s).unpair.1
        let yn := (getAt (cert a).unpair.1 s).unpair.2
        let zv := getAt (cert a).unpair.2 s
        (yp + zv) * varCoeffN (m a) ax u j + yn * varCoeffN (m a) ax w j)
      let sNeg := sumUpTo slots (fun s =>
        let ax := s / (E * E)
        let u := (s % (E * E)) / E
        let w := s % E
        let yp := (getAt (cert a).unpair.1 s).unpair.1
        let yn := (getAt (cert a).unpair.1 s).unpair.2
        let zv := getAt (cert a).unpair.2 s
        yn * varCoeffN (m a) ax u j + (yp + zv) * varCoeffN (m a) ax w j)
      bEq sPos sNeg)) := by
    let ha2 : Primrec (fun p : (α × ℕ) × ℕ => p.1.1) := Primrec.fst.comp Primrec.fst
    let hj2 : Primrec (fun p : (α × ℕ) × ℕ => p.1.2) := Primrec.snd.comp Primrec.fst
    let hs2 : Primrec (fun p : (α × ℕ) × ℕ => p.2) := Primrec.snd
    let hax := Primrec.nat_div.comp hs2 (hEE.comp ha2)
    let hu := Primrec.nat_div.comp (Primrec.nat_mod.comp hs2 (hEE.comp ha2)) (hE.comp ha2)
    let hw := Primrec.nat_mod.comp hs2 (hE.comp ha2)
    let hyp := Primrec.fst.comp (Primrec.unpair.comp (primrec_getAt.comp (hyEnc.comp ha2) hs2))
    let hyn := Primrec.snd.comp (Primrec.unpair.comp (primrec_getAt.comp (hyEnc.comp ha2) hs2))
    let hzv := primrec_getAt.comp (hzEnc.comp ha2) hs2
    let hvu := primrec_varCoeffN (hm.comp ha2) hax hu hj2
    let hvw := primrec_varCoeffN (hm.comp ha2) hax hw hj2
    let hsPos := primrec_sumUpTo' (hslots.comp (Primrec.fst : Primrec (fun p : α × ℕ => p.1)))
      (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.nat_add.comp hyp hzv) hvu)
        (Primrec.nat_mul.comp hyn hvw))
    let hsNeg := primrec_sumUpTo' (hslots.comp (Primrec.fst : Primrec (fun p : α × ℕ => p.1)))
      (Primrec.nat_add.comp (Primrec.nat_mul.comp hyn hvu)
        (Primrec.nat_mul.comp (Primrec.nat_add.comp hyp hzv) hvw))
    exact primrec_allUpTo (Primrec.nat_mul.comp (Primrec.const 3) hn') (primrec_bEq.comp hsPos hsNeg)
  have hhasZ : Primrec (fun a => exUpTo (2 * (2 * m a + 2 * n' a) * (2 * m a + 2 * n' a))
      (fun s => bLt 0 (getAt (cert a).unpair.2 s))) :=
    primrec_exUpTo hslots (primrec_bLt.comp (Primrec.const 0)
      (primrec_getAt.comp (hzEnc.comp (Primrec.fst : Primrec (fun p : α × ℕ => p.1))) Primrec.snd))
  have hsign := primrec_bOr.comp
    (primrec_bAnd.comp hhasZ (primrec_bEq.comp hbn (Primrec.const 1)))
    (primrec_bAnd.comp (primrec_bNot.comp hhasZ)
      (primrec_bOr.comp (primrec_bEq.comp hbp (Primrec.const 0)) (primrec_bEq.comp hbn (Primrec.const 0))))
  exact primrec_bAnd.comp (primrec_bAnd.comp hsupp hvar) hsign

lemma primrec_pack6 {α : Type*} [Primcodable α] {f1 f2 f3 f4 f5 f6 : α → ℕ}
    (h1 : Primrec f1) (h2 : Primrec f2) (h3 : Primrec f3)
    (h4 : Primrec f4) (h5 : Primrec f5) (h6 : Primrec f6) :
    Primrec (fun a => pack6 (f1 a) (f2 a) (f3 a) (f4 a) (f5 a) (f6 a)) :=
  primrec_natPair.comp h1 (primrec_natPair.comp h2 (primrec_natPair.comp h3
    (primrec_natPair.comp h4 (primrec_natPair.comp h5 h6))))

lemma primrec_verifyCert : Primrec verifyCert := by
  unfold verifyCert
  let hk : Primrec (fun arg : ℕ => arg.unpair.1) := Primrec.fst.comp Primrec.unpair
  let hm : Primrec (fun arg : ℕ => arg.unpair.2.unpair.1) :=
    Primrec.fst.comp (Primrec.unpair.comp (Primrec.snd.comp Primrec.unpair))
  let hcode : Primrec (fun arg : ℕ => arg.unpair.2.unpair.2.unpair.1) :=
    Primrec.fst.comp (Primrec.unpair.comp (Primrec.snd.comp (Primrec.unpair.comp (Primrec.snd.comp Primrec.unpair))))
  let hbits : Primrec (fun arg : ℕ => arg.unpair.2.unpair.2.unpair.2) :=
    Primrec.snd.comp (Primrec.unpair.comp (Primrec.snd.comp (Primrec.unpair.comp (Primrec.snd.comp Primrec.unpair))))
  let hn := primrec_codeN.comp hcode
  let hsat := primrec_codeSat.comp hcode
  let hunsat := primrec_codeUnsat.comp hcode
  let hg := primrec_satG.comp hsat
  let hrX := primrec_satRX.comp hsat
  let hrY := primrec_satRY.comp hsat
  let hE := Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 2) hm)
    (Primrec.nat_mul.comp (Primrec.const 2) hn)
  have hkOk := primrec_bLe.comp (Primrec.const 1) hk
  have hsatComb := primrec_combValidPacked.comp (primrec_pack6 hm hn hk hg hrX hrY)
  have hsatOrd : Primrec (fun arg : ℕ => allUpTo 2 (fun ax =>
      allUpTo (2 * arg.unpair.2.unpair.1 + 2 * codeN arg.unpair.2.unpair.2.unpair.1) (fun u =>
      allUpTo (2 * arg.unpair.2.unpair.1 + 2 * codeN arg.unpair.2.unpair.2.unpair.1) (fun w =>
        let E := 2 * arg.unpair.2.unpair.1 + 2 * codeN arg.unpair.2.unpair.2.unpair.1
        let sat := codeSat arg.unpair.2.unpair.2.unpair.1
        let bits := arg.unpair.2.unpair.2.unpair.2
        let rU := bIf (bEq ax 0) (getAt (satRX sat) u) (getAt (satRY sat) u)
        let rW := bIf (bEq ax 0) (getAt (satRX sat) w) (getAt (satRY sat) w)
        let bUW := getAt bits ((ax * E + u) * E + w)
        let bWU := getAt bits ((ax * E + w) * E + u)
        bAnd (bImp (bEq rU rW) (bAnd (bEq bUW 1) (bEq bWU 1)))
             (bImp (bLt rU rW) (bEq bWU 0)))))) := by
    let ha : Primrec (fun p : ((ℕ × ℕ) × ℕ) × ℕ => p.1.1.1) := Primrec.fst.comp (Primrec.fst.comp Primrec.fst)
    let hax : Primrec (fun p : ((ℕ × ℕ) × ℕ) × ℕ => p.1.1.2) := Primrec.snd.comp (Primrec.fst.comp Primrec.fst)
    let hu : Primrec (fun p : ((ℕ × ℕ) × ℕ) × ℕ => p.1.2) := Primrec.snd.comp Primrec.fst
    let hw : Primrec (fun p : ((ℕ × ℕ) × ℕ) × ℕ => p.2) := Primrec.snd
    let hrU := primrec_bIf (primrec_bEq.comp hax (Primrec.const 0))
      (primrec_getAt.comp (hrX.comp ha) hu) (primrec_getAt.comp (hrY.comp ha) hu)
    let hrW := primrec_bIf (primrec_bEq.comp hax (Primrec.const 0))
      (primrec_getAt.comp (hrX.comp ha) hw) (primrec_getAt.comp (hrY.comp ha) hw)
    let hbUW := primrec_getAt.comp (hbits.comp ha)
      (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.nat_add.comp (Primrec.nat_mul.comp hax (hE.comp ha)) hu) (hE.comp ha)) hw)
    let hbWU := primrec_getAt.comp (hbits.comp ha)
      (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.nat_add.comp (Primrec.nat_mul.comp hax (hE.comp ha)) hw) (hE.comp ha)) hu)
    exact primrec_allUpTo (Primrec.const 2)
      (primrec_allUpTo (hE.comp (Primrec.fst : Primrec (fun p : ℕ × ℕ => p.1)))
        (primrec_allUpTo (hE.comp (Primrec.fst.comp (Primrec.fst : Primrec (fun p : (ℕ × ℕ) × ℕ => p.1))))
          (primrec_bAnd.comp
            (primrec_bImp.comp (primrec_bEq.comp hrU hrW)
              (primrec_bAnd.comp (primrec_bEq.comp hbUW (Primrec.const 1)) (primrec_bEq.comp hbWU (Primrec.const 1))))
            (primrec_bImp.comp (primrec_bLt.comp hrU hrW)
              (primrec_bEq.comp hbWU (Primrec.const 0))))))
  have hunsatOk : Primrec (fun arg : ℕ =>
      let k := arg.unpair.1
      let m := arg.unpair.2.unpair.1
      let code := arg.unpair.2.unpair.2.unpair.1
      let bits := arg.unpair.2.unpair.2.unpair.2
      let n := codeN code
      let unsat := codeUnsat code
      allUpTo n (fun n' =>
        let off := unsatOffset k m n n'
        allUpTo (totalArr k m n') (fun idx =>
          let g' := idxToG k n' idx
          let rX' := idxToRX k m n' idx
          let rY' := idxToRY k m n' idx
          bImp (combValidPacked (pack6 m n' k g' rX' rY'))
               (motzkinCheck m n' rX' rY' (getAt (getAt unsat n') idx)
                 (getAt bits (off + 2 * idx)) (getAt bits (off + 2 * idx + 1)))))) := by
    let ha : Primrec (fun p : (ℕ × ℕ) × ℕ => p.1.1) := Primrec.fst.comp Primrec.fst
    let hn' : Primrec (fun p : (ℕ × ℕ) × ℕ => p.1.2) := Primrec.snd.comp Primrec.fst
    let hidx : Primrec (fun p : (ℕ × ℕ) × ℕ => p.2) := Primrec.snd
    let hoff := primrec_unsatOffset (hk.comp ha) (hm.comp ha) (hn.comp ha) hn'
    let hg' := primrec_idxToG (hk.comp ha) hn' hidx
    let hrX' := primrec_idxToRX (hk.comp ha) (hm.comp ha) hn' hidx
    let hrY' := primrec_idxToRY (hk.comp ha) (hm.comp ha) hn' hidx
    let hcert := primrec_getAt.comp (primrec_getAt.comp (hunsat.comp ha) hn') hidx
    let hbp := primrec_getAt.comp (hbits.comp ha)
      (Primrec.nat_add.comp hoff (Primrec.nat_mul.comp (Primrec.const 2) hidx))
    let hbn := primrec_getAt.comp (hbits.comp ha)
      (Primrec.nat_add.comp (Primrec.nat_add.comp hoff (Primrec.nat_mul.comp (Primrec.const 2) hidx)) (Primrec.const 1))
    exact primrec_allUpTo hn
      (primrec_allUpTo (primrec_totalArr (hk.comp (Primrec.fst : Primrec (fun p : ℕ × ℕ => p.1)))
        (hm.comp (Primrec.fst : Primrec (fun p : ℕ × ℕ => p.1))) Primrec.snd)
        (primrec_bImp.comp
          (primrec_combValidPacked.comp (primrec_pack6 (hm.comp ha) hn' (hk.comp ha) hg' hrX' hrY'))
          (primrec_motzkinCheck (hm.comp ha) hn' hrX' hrY' hcert hbp hbn)))
  exact primrec_bAnd.comp (primrec_bAnd.comp hkOk hsatComb) (primrec_bAnd.comp hsatOrd hunsatOk)

theorem natPrimrec_makeQueries : Nat.Primrec makeQueries :=
  Primrec.nat_iff.mp primrec_makeQueries

theorem natPrimrec_extractOutput : Nat.Primrec extractOutput :=
  Primrec.nat_iff.mp primrec_extractOutput

theorem natPrimrec_verifyCert : Nat.Primrec verifyCert :=
  Primrec.nat_iff.mp primrec_verifyCert

/-! ### Section 4: Length bounds, evaluation bridges, Soundness, and Completeness -/

lemma rectCoords_length (rs : List Rect) : (rectCoords rs).length = 4 * rs.length := by
  induction rs with
  | nil => simp [rectCoords]
  | cons r rs ih =>
    simp only [rectCoords, List.flatMap_cons, List.length_append, List.length_cons, List.length_nil] at ih ⊢
    omega

lemma linCoeffLen_trimLin (m4 f : ℕ) : linCoeffLen (trimLin m4 f) = m4 := by
  simp [linCoeffLen, trimLin, Nat.unpair_pair, decList_encFun]

lemma linCoeffLen_linAdd (m4 f1 f2 : ℕ) : linCoeffLen (linAdd m4 f1 f2) = m4 := by
  simp [linCoeffLen, linAdd, Nat.unpair_pair, decList_encFun]

lemma linCoeffLen_linSub (m4 f1 f2 : ℕ) : linCoeffLen (linSub m4 f1 f2) = m4 := by
  simp [linCoeffLen, linSub, Nat.unpair_pair, decList_encFun]

lemma linCoeffLen_constCoordForm (m4 idx scale : ℕ) : linCoeffLen (constCoordForm m4 idx scale) = m4 := by
  simp [linCoeffLen, constCoordForm, Nat.unpair_pair, decList_encFun]

lemma linCoeffLen_motzkinRHSForm (m n' cert isNeg : ℕ) :
    linCoeffLen (motzkinRHSForm m n' cert isNeg) = 4 * m := by
  simp [linCoeffLen, motzkinRHSForm, Nat.unpair_pair, decList_encFun]

theorem makeQueries_coeffLen (k m code f : ℕ)
    (hf : f ∈ decList (makeQueries (Nat.pair k (Nat.pair m code)))) :
    linCoeffLen f ≤ 4 * m := by
  unfold makeQueries at hf
  simp only [Nat.unpair_pair, decList_encFun, List.mem_map, List.mem_range] at hf
  obtain ⟨pos, _, rfl⟩ := hf
  unfold queryAt
  dsimp only
  by_cases hlt : pos < satQueryCount m (codeN code)
  · rw [bIf_of_ne_zero ((bLt_ne_zero _ _).mpr hlt), linCoeffLen_linSub]
  · have hz : bLt pos (satQueryCount m (codeN code)) = 0 := by
      have := bLt_le_one pos (satQueryCount m (codeN code))
      have := (bLt_ne_zero pos (satQueryCount m (codeN code))).not.mpr hlt
      omega
    rw [hz, bIf_zero, linCoeffLen_motzkinRHSForm]

theorem extractOutput_coeffLen (k m code t : ℕ)
    (ht : t ∈ decList (extractOutput (Nat.pair k (Nat.pair m code)))) :
    affCoeffLen t.unpair.2.unpair.1 ≤ 4 * m ∧
    affCoeffLen t.unpair.2.unpair.2.unpair.1 ≤ 4 * m ∧
    affCoeffLen t.unpair.2.unpair.2.unpair.2 ≤ 4 * m := by
  unfold extractOutput at ht
  simp only [Nat.unpair_pair, decList_encFun, List.mem_map, List.mem_range] at ht
  obtain ⟨i, _, rfl⟩ := ht
  simp only [Nat.unpair_pair, affCoeffLen, linCoeffLen_trimLin, le_refl, and_self]

/-! #### Evaluation bridge lemmas -/

lemma evalLinCoeffs_range_map (N : ℕ) (cs : List ℝ) (hN : N ≤ cs.length) (g : ℕ → ℕ) :
    evalLinCoeffs cs ((List.range N).map g) =
      ∑ t ∈ Finset.range N, (((g t).unpair.1 : ℝ) - ((g t).unpair.2 : ℝ)) * cs.getD t 0 := by
  induction N generalizing cs g with
  | zero => simp [evalLinCoeffs]
  | succ n ih =>
    cases cs with
    | nil => simp at hN
    | cons c cs' =>
      rw [List.range_succ_eq_map, List.map_cons, List.map_map, evalLinCoeffs, Finset.sum_range_succ']
      have hlen : n ≤ cs'.length := by simp at hN; omega
      have hih := ih cs' hlen (fun t => g (t + 1))
      simp only [List.getD, List.getElem?_cons_zero, Option.getD_some, List.getElem?_cons_succ]
      change (((g 0).unpair.1 : ℝ) - ((g 0).unpair.2 : ℝ)) * c +
          evalLinCoeffs cs' ((List.range n).map (fun t => g (t + 1))) = _
      rw [hih, add_comm]
      rfl

lemma evalLinCoeffs_encFun (cs : List ℝ) (N : ℕ) (hN : N ≤ cs.length) (g : ℕ → ℕ) :
    evalLinCoeffs cs (decList (encFun N g)) =
      ∑ t ∈ Finset.range N, (((g t).unpair.1 : ℝ) - ((g t).unpair.2 : ℝ)) * cs.getD t 0 := by
  rw [decList_encFun]
  exact evalLinCoeffs_range_map N cs hN g

lemma evalLin_trimLin (cs : List ℝ) (m4 : ℕ) (hm4 : m4 ≤ cs.length) (f : ℕ) :
    evalLin cs (trimLin m4 f) =
      ((f.unpair.1.unpair.1 : ℝ) - (f.unpair.1.unpair.2 : ℝ)) +
      ∑ t ∈ Finset.range m4,
        (((getAt f.unpair.2 t).unpair.1 : ℝ) - ((getAt f.unpair.2 t).unpair.2 : ℝ)) * cs.getD t 0 := by
  unfold evalLin trimLin
  simp only [Nat.unpair_pair]
  rw [evalLinCoeffs_encFun cs m4 hm4]

lemma evalLin_linAdd (cs : List ℝ) (m4 : ℕ) (hm4 : m4 ≤ cs.length) (f1 f2 : ℕ) :
    evalLin cs (linAdd m4 f1 f2) = evalLin cs (trimLin m4 f1) + evalLin cs (trimLin m4 f2) := by
  rw [evalLin_trimLin cs m4 hm4 f1, evalLin_trimLin cs m4 hm4 f2]
  unfold evalLin linAdd
  simp only [Nat.unpair_pair]
  rw [evalLinCoeffs_encFun cs m4 hm4]
  simp only [Nat.unpair_pair, Nat.cast_add]
  have hsum :
      ∑ t ∈ Finset.range m4,
        ((((getAt f1.unpair.2 t).unpair.1 : ℝ) + ((getAt f2.unpair.2 t).unpair.1 : ℝ)) -
         (((getAt f1.unpair.2 t).unpair.2 : ℝ) + ((getAt f2.unpair.2 t).unpair.2 : ℝ))) * cs.getD t 0 =
      (∑ t ∈ Finset.range m4,
        (((getAt f1.unpair.2 t).unpair.1 : ℝ) - ((getAt f1.unpair.2 t).unpair.2 : ℝ)) * cs.getD t 0) +
      (∑ t ∈ Finset.range m4,
        (((getAt f2.unpair.2 t).unpair.1 : ℝ) - ((getAt f2.unpair.2 t).unpair.2 : ℝ)) * cs.getD t 0) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun t _ => by ring)
  rw [hsum]
  ring

lemma evalLin_linSub (cs : List ℝ) (m4 : ℕ) (hm4 : m4 ≤ cs.length) (f1 f2 : ℕ) :
    evalLin cs (linSub m4 f1 f2) = evalLin cs (trimLin m4 f1) - evalLin cs (trimLin m4 f2) := by
  rw [evalLin_trimLin cs m4 hm4 f1, evalLin_trimLin cs m4 hm4 f2]
  unfold evalLin linSub
  simp only [Nat.unpair_pair]
  rw [evalLinCoeffs_encFun cs m4 hm4]
  simp only [Nat.unpair_pair, Nat.cast_add]
  have hsum :
      ∑ t ∈ Finset.range m4,
        ((((getAt f1.unpair.2 t).unpair.1 : ℝ) + ((getAt f2.unpair.2 t).unpair.2 : ℝ)) -
         (((getAt f1.unpair.2 t).unpair.2 : ℝ) + ((getAt f2.unpair.2 t).unpair.1 : ℝ))) * cs.getD t 0 =
      (∑ t ∈ Finset.range m4,
        (((getAt f1.unpair.2 t).unpair.1 : ℝ) - ((getAt f1.unpair.2 t).unpair.2 : ℝ)) * cs.getD t 0) -
      (∑ t ∈ Finset.range m4,
        (((getAt f2.unpair.2 t).unpair.1 : ℝ) - ((getAt f2.unpair.2 t).unpair.2 : ℝ)) * cs.getD t 0) := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl (fun t _ => by ring)
  rw [hsum]
  ring

lemma evalLin_trimLin_trimLin (cs : List ℝ) (m4 : ℕ) (hm4 : m4 ≤ cs.length) (f : ℕ) :
    evalLin cs (trimLin m4 (trimLin m4 f)) = evalLin cs (trimLin m4 f) := by
  rw [evalLin_trimLin cs m4 hm4, evalLin_trimLin cs m4 hm4]
  simp only [trimLin, Nat.unpair_pair]
  congr 1
  refine Finset.sum_congr rfl (fun t ht => ?_)
  rw [getAt_encFun (Finset.mem_range.mp ht)]

lemma evalLin_trimLin_of_len (cs : List ℝ) (m4 : ℕ) (hm4 : m4 ≤ cs.length)
    (b : ℕ) (g : ℕ → ℕ) :
    evalLin cs (trimLin m4 (Nat.pair b (encFun m4 g))) =
      evalLin cs (Nat.pair b (encFun m4 g)) := by
  rw [evalLin_trimLin cs m4 hm4]
  unfold evalLin
  simp only [Nat.unpair_pair]
  rw [evalLinCoeffs_encFun cs m4 hm4]
  congr 1
  refine Finset.sum_congr rfl (fun t ht => ?_)
  rw [getAt_encFun (Finset.mem_range.mp ht)]

lemma evalLin_constCoordForm (cs : List ℝ) (m4 idx scale : ℕ)
    (hm4 : m4 ≤ cs.length) (hidx : idx < m4) :
    evalLin cs (constCoordForm m4 idx scale) = (scale : ℝ) * cs.getD idx 0 := by
  unfold evalLin constCoordForm
  simp only [Nat.unpair_pair, Nat.unpair_zero]
  change ((0 : ℕ) : ℝ) - ((0 : ℕ) : ℝ) + evalLinCoeffs cs (decList (encFun m4 _)) = _
  rw [Nat.cast_zero, sub_self, zero_add, evalLinCoeffs_encFun cs m4 hm4]
  rw [Finset.sum_eq_single idx]
  · rw [bIf_of_ne_zero ((bEq_ne_zero idx idx).mpr rfl)]
    simp [Nat.unpair_pair]
  · intro t _ hne
    have hz : bEq t idx = 0 := by
      have := bEq_le_one t idx; have := (bEq_ne_zero t idx).not.mpr hne; omega
    rw [hz, bIf_zero]
    simp [Nat.unpair_zero]
  · intro hmem
    exact absurd (Finset.mem_range.mpr hidx) hmem

lemma rectCoordIdx_eq (ax u : ℕ) :
    rectCoordIdx ax u =
      4 * (u / 2) + (if ax = 0 then (if u % 2 = 0 then 0 else 2) else (if u % 2 = 0 then 1 else 3)) := by
  unfold rectCoordIdx
  by_cases hax : ax = 0 <;> by_cases hmod : u % 2 = 0
  · simp [hax, hmod, bEq, bIf]
  · have h1 : bEq (u % 2) 0 = 0 := by unfold bEq; omega
    rw [if_pos hax, if_neg hmod, hax, h1]
    simp [bEq, bIf]
  · have h2 : bEq ax 0 = 0 := by unfold bEq; omega
    rw [if_neg hax, if_pos hmod, hmod, h2]
    simp [bEq, bIf]
  · have h1 : bEq (u % 2) 0 = 0 := by unfold bEq; omega
    have h2 : bEq ax 0 = 0 := by unfold bEq; omega
    rw [if_neg hax, if_neg hmod, h1, h2]
    simp [bIf]

lemma rectCoordIdx_lt {m ax u : ℕ} (hu : u < 2 * m) : rectCoordIdx ax u < 4 * m := by
  rw [rectCoordIdx_eq]
  split_ifs <;> omega

lemma constCoeffN_cast (m ax u t : ℕ) :
    (constCoeffN m ax u t : ℤ) = endptConstCoeff m ax u t := by
  unfold constCoeffN endptConstCoeff
  dsimp only
  rw [← rectCoordIdx_eq]
  by_cases hu : u < 2 * m
  · rw [if_pos hu]
    by_cases ht : t = rectCoordIdx ax u
    · rw [if_pos ht]
      have h1 : bAnd (bLt u (2 * m)) (bEq t (rectCoordIdx ax u)) = 1 :=
        (bAnd_eq_one _ _).mpr ⟨(bLt_ne_zero _ _).mpr hu, (bEq_ne_zero _ _).mpr ht⟩
      rw [h1]; rfl
    · rw [if_neg ht]
      have h0 : bAnd (bLt u (2 * m)) (bEq t (rectCoordIdx ax u)) = 0 := by
        have := bAnd_le_one (bLt u (2 * m)) (bEq t (rectCoordIdx ax u))
        have hne : ¬ (bAnd (bLt u (2 * m)) (bEq t (rectCoordIdx ax u)) ≠ 0) := by
          rw [bAnd_ne_zero, bLt_ne_zero, bEq_ne_zero]; tauto
        omega
      rw [h0]; rfl
  · rw [if_neg hu]
    have h0 : bAnd (bLt u (2 * m)) (bEq t (rectCoordIdx ax u)) = 0 := by
      have := bAnd_le_one (bLt u (2 * m)) (bEq t (rectCoordIdx ax u))
      have hne : ¬ (bAnd (bLt u (2 * m)) (bEq t (rectCoordIdx ax u)) ≠ 0) := by
        rw [bAnd_ne_zero, bLt_ne_zero]; tauto
      omega
    rw [h0]; rfl

lemma varCoeffN_cast (m ax u j : ℕ) :
    (varCoeffN m ax u j : ℤ) = endptVarCoeff m ax u j := by
  unfold varCoeffN endptVarCoeff
  dsimp only
  have hbase : bIf (bEq ax 0) (3 * ((u - 2 * m) / 2)) (3 * ((u - 2 * m) / 2) + 1) =
      if ax = 0 then 3 * ((u - 2 * m) / 2) else 3 * ((u - 2 * m) / 2) + 1 := by
    by_cases hax : ax = 0
    · simp [hax, bEq, bIf]
    · have hz : bEq ax 0 = 0 := by unfold bEq; omega
      simp [hax, hz, bIf]
  rw [hbase]
  by_cases hu : u < 2 * m
  · rw [if_pos hu]
    have h0 : bLe (2 * m) u = 0 := by unfold bLe; omega
    simp [h0, bAnd]
  · rw [if_neg hu]
    have hle : 2 * m ≤ u := by omega
    have h1 : bLe (2 * m) u = 1 := (bLe_eq_one _ _).mpr hle
    set baseVar := if ax = 0 then 3 * ((u - 2 * m) / 2) else 3 * ((u - 2 * m) / 2) + 1
    set sideVar := 3 * ((u - 2 * m) / 2) + 2
    have hne_bs : baseVar ≠ sideVar := by
      dsimp only [baseVar, sideVar]; split_ifs <;> omega
    have hsum_le : bEq j baseVar + bAnd (bEq ((u - 2 * m) % 2) 1) (bEq j sideVar) ≤ 1 := by
      by_cases hj : j = baseVar
      · have hne : j ≠ sideVar := hj ▸ hne_bs
        have h1' : bEq j baseVar = 1 := (bEq_eq_one _ _).mpr hj
        have h2' : bEq j sideVar = 0 := by unfold bEq; omega
        simp [h1', h2', bAnd]
      · have h1' : bEq j baseVar = 0 := by unfold bEq; omega
        have := bAnd_le_one (bEq ((u - 2 * m) % 2) 1) (bEq j sideVar)
        omega
    have hband : bAnd 1 (bEq j baseVar + bAnd (bEq ((u - 2 * m) % 2) 1) (bEq j sideVar)) =
        bEq j baseVar + bAnd (bEq ((u - 2 * m) % 2) 1) (bEq j sideVar) := by
      have h1_le : ∀ x : ℕ, x ≤ 1 → bAnd 1 x = x := fun x hx => by unfold bAnd; omega
      exact h1_le _ hsum_le
    rw [h1, hband]
    push_cast
    congr 1
    · by_cases hj : j = baseVar
      · rw [if_pos hj, (bEq_eq_one _ _).mpr hj]; rfl
      · rw [if_neg hj]; have : bEq j baseVar = 0 := by unfold bEq; omega
        rw [this]; rfl
    · by_cases hcond : (u - 2 * m) % 2 = 1 ∧ j = sideVar
      · rw [if_pos hcond]
        have : bAnd (bEq ((u - 2 * m) % 2) 1) (bEq j sideVar) = 1 :=
          (bAnd_eq_one _ _).mpr ⟨(bEq_ne_zero _ _).mpr hcond.1, (bEq_ne_zero _ _).mpr hcond.2⟩
        rw [this]; rfl
      · rw [if_neg hcond]
        have : bAnd (bEq ((u - 2 * m) % 2) 1) (bEq j sideVar) = 0 := by
          have := bAnd_le_one (bEq ((u - 2 * m) % 2) 1) (bEq j sideVar)
          have hne : ¬ (bAnd (bEq ((u - 2 * m) % 2) 1) (bEq j sideVar) ≠ 0) := by
            rw [bAnd_ne_zero, bEq_ne_zero, bEq_ne_zero]; exact hcond
          omega
        rw [this]; rfl

lemma evalLin_endptForm (rs : List Rect) (n D witnessVarsEnc ax u : ℕ) :
    let m := rs.length
    let cs := rectCoords rs
    let v (j : ℕ) : ℝ := evalAff cs (Nat.pair D (trimLin (4 * m) (getAt witnessVarsEnc j)))
    evalLin cs (trimLin (4 * m) (endptForm m D witnessVarsEnc ax u)) =
      ((D : ℝ) + 1) * endptVal rs n v ax u := by
  intro m cs v
  have hcs : 4 * m ≤ cs.length := by rw [rectCoords_length]
  have hDpos : ((D : ℝ) + 1) ≠ 0 := by positivity
  unfold endptForm endptVal
  dsimp only
  by_cases hu : u < 2 * m
  · rw [if_pos hu, bIf_of_ne_zero ((bLt_ne_zero _ _).mpr hu)]
    rw [constCoordForm, evalLin_trimLin_of_len cs (4 * m) hcs]
    rw [← constCoordForm, evalLin_constCoordForm cs (4 * m) _ _ hcs (rectCoordIdx_lt hu)]
    rw [rectCoordIdx_eq]
    push_cast; rfl
  · have hz : bLt u (2 * m) = 0 := by
      have := bLt_le_one u (2 * m); have := (bLt_ne_zero u (2 * m)).not.mpr hu; omega
    rw [if_neg hu, hz, bIf_zero]
    have hbaseEq : bIf (bEq ax 0) (3 * ((u - 2 * m) / 2)) (3 * ((u - 2 * m) / 2) + 1) =
        if ax = 0 then 3 * ((u - 2 * m) / 2) else 3 * ((u - 2 * m) / 2) + 1 := by
      by_cases hax : ax = 0
      · simp [hax, bEq, bIf]
      · have hax0 : bEq ax 0 = 0 := by unfold bEq; omega
        simp [hax, hax0, bIf]
    rw [hbaseEq]
    have hv_eq : ∀ j, ((D : ℝ) + 1) * v j = evalLin cs (trimLin (4 * m) (getAt witnessVarsEnc j)) := by
      intro j
      dsimp only [v, evalAff]
      simp only [Nat.unpair_pair]
      exact mul_div_cancel₀ _ hDpos
    have hbaseVal : (if ax = 0 then v (3 * ((u - 2 * m) / 2)) else v (3 * ((u - 2 * m) / 2) + 1)) =
        v (if ax = 0 then 3 * ((u - 2 * m) / 2) else 3 * ((u - 2 * m) / 2) + 1) := by
      split_ifs <;> rfl
    rw [hbaseVal]
    by_cases hmod : (u - 2 * m) % 2 = 0
    · rw [if_pos hmod, bIf_of_ne_zero ((bEq_ne_zero _ _).mpr hmod)]
      rw [evalLin_trimLin_trimLin cs (4 * m) hcs, hv_eq]
    · have hmod0 : bEq ((u - 2 * m) % 2) 0 = 0 := by unfold bEq; omega
      rw [if_neg hmod, hmod0, bIf_zero]
      rw [linAdd, evalLin_trimLin_of_len cs (4 * m) hcs, ← linAdd]
      rw [evalLin_linAdd cs (4 * m) hcs, evalLin_trimLin_trimLin cs (4 * m) hcs,
        evalLin_trimLin_trimLin cs (4 * m) hcs, mul_add, hv_eq, hv_eq]

lemma evalLin_satQuery (rs : List Rect) (n D witnessVarsEnc ax u w : ℕ) :
    let m := rs.length
    let cs := rectCoords rs
    let v (j : ℕ) : ℝ := evalAff cs (Nat.pair D (trimLin (4 * m) (getAt witnessVarsEnc j)))
    evalLin cs (linSub (4 * m) (endptForm m D witnessVarsEnc ax u) (endptForm m D witnessVarsEnc ax w)) =
      ((D : ℝ) + 1) * (endptVal rs n v ax u - endptVal rs n v ax w) := by
  intro m cs v
  have hcs : 4 * m ≤ cs.length := by rw [rectCoords_length]
  rw [evalLin_linSub cs (4 * m) hcs, evalLin_endptForm, evalLin_endptForm]
  ring

/-! #### Triple-sum bijection over slots `s < 2 * E * E` -/

lemma slot_decomp {E ax u w : ℕ} (hax : ax < 2) (hu : u < E) (hw : w < E) :
    ((ax * E + u) * E + w) < 2 * E * E ∧
    ((ax * E + u) * E + w) / (E * E) = ax ∧
    (((ax * E + u) * E + w) % (E * E)) / E = u ∧
    ((ax * E + u) * E + w) % E = w := by
  set s := (ax * E + u) * E + w
  have hE : 0 < E := Nat.pos_of_ne_zero (by omega)
  have hEE : 0 < E * E := Nat.mul_pos hE hE
  have hs_eq : s = ax * (E * E) + (u * E + w) := by dsimp only [s]; ring
  have hrem_lt : u * E + w < E * E := by
    have : u + 1 ≤ E := hu
    nlinarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · have : ax + 1 ≤ 2 := hax
    nlinarith
  · rw [hs_eq, add_comm, Nat.add_mul_div_right _ _ hEE, Nat.div_eq_of_lt hrem_lt, zero_add]
  · have hmod : s % (E * E) = u * E + w := by
      rw [hs_eq, add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hrem_lt]
    rw [hmod, add_comm, Nat.add_mul_div_right _ _ hE, Nat.div_eq_of_lt hw, zero_add]
  · rw [show s = w + (ax * E + u) * E by dsimp only [s]; ring,
      Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hw]

lemma slot_recomp {E s : ℕ} (hs : s < 2 * E * E) :
    s / (E * E) < 2 ∧ (s % (E * E)) / E < E ∧ s % E < E ∧
    ((s / (E * E)) * E + (s % (E * E)) / E) * E + s % E = s := by
  have hE : 0 < E := by
    by_contra h
    have h0 : E = 0 := by omega
    simp [h0] at hs
  have hEE : 0 < E * E := Nat.mul_pos hE hE
  have hax : s / (E * E) < 2 := by
    rw [Nat.div_lt_iff_lt_mul hEE]; linarith
  have hmod : s % (E * E) < E * E := Nat.mod_lt s hEE
  have hu : (s % (E * E)) / E < E := by
    rw [Nat.div_lt_iff_lt_mul hE]; exact hmod
  have hw : s % E < E := Nat.mod_lt s hE
  have h1 : s = (s / (E * E)) * (E * E) + s % (E * E) := by
    have := Nat.div_add_mod s (E * E); linarith
  have h2 : s % (E * E) = ((s % (E * E)) / E) * E + (s % (E * E)) % E := by
    have := Nat.div_add_mod (s % (E * E)) E; linarith
  have h3 : (s % (E * E)) % E = s % E := by
    exact Nat.mod_mod_of_dvd s (dvd_mul_left E E)
  refine ⟨hax, hu, hw, ?_⟩
  rw [h3] at h2
  linarith

lemma triple_sum_slots {M : Type*} [AddCommMonoid M] (E : ℕ) (F : ℕ → ℕ → ℕ → M) :
    ∑ s ∈ Finset.range (2 * E * E), F (s / (E * E)) ((s % (E * E)) / E) (s % E) =
      ∑ ax ∈ Finset.range 2, ∑ u ∈ Finset.range E, ∑ w ∈ Finset.range E, F ax u w := by
  by_cases hE : E = 0
  · subst hE; simp
  · have hEpos : 0 < E := Nat.pos_of_ne_zero hE
    rw [Finset.sum_range_succ, Finset.sum_range_one]
    have hsplit : ∑ s ∈ Finset.range (2 * E * E), F (s / (E * E)) ((s % (E * E)) / E) (s % E) =
        (∑ r ∈ Finset.range (E * E), F 0 (r / E) (r % E)) +
        (∑ r ∈ Finset.range (E * E), F 1 (r / E) (r % E)) := by
      have h2 : 2 * E * E = E * E + E * E := by ring
      rw [h2, Finset.sum_range_add]
      congr 1
      · refine Finset.sum_congr rfl (fun r hr => ?_)
        have hr' : r < E * E := Finset.mem_range.mp hr
        rw [Nat.div_eq_of_lt hr', Nat.mod_eq_of_lt hr']
      · refine Finset.sum_congr rfl (fun r hr => ?_)
        have hr' : r < E * E := Finset.mem_range.mp hr
        have hEE : 0 < E * E := Nat.mul_pos hEpos hEpos
        have hdiv : (E * E + r) / (E * E) = 1 := by
          rw [show E * E + r = r + 1 * (E * E) by ring, Nat.add_mul_div_right _ _ hEE,
            Nat.div_eq_of_lt hr', zero_add]
        have hmod : (E * E + r) % (E * E) = r := by
          rw [add_comm, Nat.add_mod_right, Nat.mod_eq_of_lt hr']
        have hmodE : (E * E + r) % E = r % E := by
          rw [add_comm, Nat.add_mul_mod_self_right]
        rw [hdiv, hmod, hmodE]
    rw [hsplit]
    have hinner : ∀ ax : ℕ, ∑ r ∈ Finset.range (E * E), F ax (r / E) (r % E) =
        ∑ u ∈ Finset.range E, ∑ w ∈ Finset.range E, F ax u w := by
      intro ax
      have hgen : ∀ k : ℕ, ∑ r ∈ Finset.range (k * E), F ax (r / E) (r % E) =
          ∑ u ∈ Finset.range k, ∑ w ∈ Finset.range E, F ax u w := by
        intro k
        induction k with
        | zero => simp
        | succ k ih =>
          rw [Nat.succ_mul, Finset.sum_range_add, ih, Finset.sum_range_succ]
          congr 1
          refine Finset.sum_congr rfl (fun w hw => ?_)
          have hw' : w < E := Finset.mem_range.mp hw
          have hdiv : (k * E + w) / E = k := by
            rw [add_comm, Nat.add_mul_div_right _ _ hEpos, Nat.div_eq_of_lt hw', zero_add]
          have hmod : (k * E + w) % E = w := by
            rw [add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hw']
          rw [hdiv, hmod]
      exact hgen E
    rw [hinner 0, hinner 1]

lemma evalLin_motzkinRHSForm (rs : List Rect) (n' cert : ℕ) :
    let m := rs.length
    let E := 2 * m + 2 * n'
    let y (ax u w : ℕ) : ℤ :=
      let s := (ax * E + u) * E + w
      ((getAt cert.unpair.1 s).unpair.1 : ℤ) - ((getAt cert.unpair.1 s).unpair.2 : ℤ)
    let z (ax u w : ℕ) : ℕ :=
      let s := (ax * E + u) * E + w
      getAt cert.unpair.2 s
    let rhs : ℝ :=
      ∑ t ∈ Finset.range (4 * m),
        ((∑ ax ∈ Finset.range 2, ∑ u ∈ Finset.range E, ∑ w ∈ Finset.range E,
          (y ax u w + (z ax u w : ℤ)) * (endptConstCoeff m ax u t - endptConstCoeff m ax w t) : ℤ) : ℝ) *
        (rectCoords rs).getD t 0
    evalLin (rectCoords rs) (motzkinRHSForm m n' cert 0) = rhs ∧
    evalLin (rectCoords rs) (motzkinRHSForm m n' cert 1) = -rhs := by
  intro m E y z rhs
  have hcs : 4 * m ≤ (rectCoords rs).length := by rw [rectCoords_length]
  have hcoeff : ∀ t : ℕ,
      let slots := 2 * E * E
      let cPos := sumUpTo slots (fun s =>
        ((getAt cert.unpair.1 s).unpair.1 + getAt cert.unpair.2 s) *
          constCoeffN m (s / (E * E)) ((s % (E * E)) / E) t +
        (getAt cert.unpair.1 s).unpair.2 * constCoeffN m (s / (E * E)) (s % E) t)
      let cNeg := sumUpTo slots (fun s =>
        (getAt cert.unpair.1 s).unpair.2 * constCoeffN m (s / (E * E)) ((s % (E * E)) / E) t +
        ((getAt cert.unpair.1 s).unpair.1 + getAt cert.unpair.2 s) * constCoeffN m (s / (E * E)) (s % E) t)
      ((cPos : ℝ) - (cNeg : ℝ)) =
        ((∑ ax ∈ Finset.range 2, ∑ u ∈ Finset.range E, ∑ w ∈ Finset.range E,
          (y ax u w + (z ax u w : ℤ)) * (endptConstCoeff m ax u t - endptConstCoeff m ax w t) : ℤ) : ℝ) := by
    intro t
    dsimp only
    rw [sumUpTo_eq_finset_sum, sumUpTo_eq_finset_sum]
    have hint : ((∑ s ∈ Finset.range (2 * E * E),
          (((getAt cert.unpair.1 s).unpair.1 + getAt cert.unpair.2 s) *
            constCoeffN m (s / (E * E)) ((s % (E * E)) / E) t +
           (getAt cert.unpair.1 s).unpair.2 * constCoeffN m (s / (E * E)) (s % E) t) : ℕ) : ℤ) -
        ((∑ s ∈ Finset.range (2 * E * E),
          ((getAt cert.unpair.1 s).unpair.2 * constCoeffN m (s / (E * E)) ((s % (E * E)) / E) t +
           ((getAt cert.unpair.1 s).unpair.1 + getAt cert.unpair.2 s) * constCoeffN m (s / (E * E)) (s % E) t) : ℕ) : ℤ) =
        ∑ ax ∈ Finset.range 2, ∑ u ∈ Finset.range E, ∑ w ∈ Finset.range E,
          (y ax u w + (z ax u w : ℤ)) * (endptConstCoeff m ax u t - endptConstCoeff m ax w t) := by
      push_cast
      rw [← Finset.sum_sub_distrib]
      have hterm : ∀ s ∈ Finset.range (2 * E * E),
          ((((getAt cert.unpair.1 s).unpair.1 : ℤ) + (getAt cert.unpair.2 s : ℤ)) *
            (constCoeffN m (s / (E * E)) ((s % (E * E)) / E) t : ℤ) +
           ((getAt cert.unpair.1 s).unpair.2 : ℤ) * (constCoeffN m (s / (E * E)) (s % E) t : ℤ)) -
          (((getAt cert.unpair.1 s).unpair.2 : ℤ) *
            (constCoeffN m (s / (E * E)) ((s % (E * E)) / E) t : ℤ) +
           (((getAt cert.unpair.1 s).unpair.1 : ℤ) + (getAt cert.unpair.2 s : ℤ)) *
            (constCoeffN m (s / (E * E)) (s % E) t : ℤ)) =
          (y (s / (E * E)) ((s % (E * E)) / E) (s % E) +
            (z (s / (E * E)) ((s % (E * E)) / E) (s % E) : ℤ)) *
          (endptConstCoeff m (s / (E * E)) ((s % (E * E)) / E) t -
            endptConstCoeff m (s / (E * E)) (s % E) t) := by
        intro s hs
        have hre := slot_recomp (Finset.mem_range.mp hs)
        dsimp only [y, z]
        rw [hre.2.2.2, constCoeffN_cast, constCoeffN_cast]
        ring
      rw [Finset.sum_congr rfl hterm]
      exact triple_sum_slots E (fun ax u w =>
        (y ax u w + (z ax u w : ℤ)) * (endptConstCoeff m ax u t - endptConstCoeff m ax w t))
    have hreal : (((∑ s ∈ Finset.range (2 * E * E),
          (((getAt cert.unpair.1 s).unpair.1 + getAt cert.unpair.2 s) *
            constCoeffN m (s / (E * E)) ((s % (E * E)) / E) t +
           (getAt cert.unpair.1 s).unpair.2 * constCoeffN m (s / (E * E)) (s % E) t) : ℕ) : ℤ) -
        ((∑ s ∈ Finset.range (2 * E * E),
          ((getAt cert.unpair.1 s).unpair.2 * constCoeffN m (s / (E * E)) ((s % (E * E)) / E) t +
           ((getAt cert.unpair.1 s).unpair.1 + getAt cert.unpair.2 s) * constCoeffN m (s / (E * E)) (s % E) t) : ℕ) : ℤ) : ℝ) =
        ((∑ ax ∈ Finset.range 2, ∑ u ∈ Finset.range E, ∑ w ∈ Finset.range E,
          (y ax u w + (z ax u w : ℤ)) * (endptConstCoeff m ax u t - endptConstCoeff m ax w t) : ℤ) : ℝ) := by
      exact_mod_cast hint
    simpa only [Int.cast_sub, Int.cast_natCast] using hreal
  constructor
  · unfold evalLin motzkinRHSForm
    dsimp only
    simp only [Nat.unpair_pair, Nat.unpair_zero]
    change ((0 : ℕ) : ℝ) - ((0 : ℕ) : ℝ) + evalLinCoeffs (rectCoords rs) (decList (encFun (4 * m) _)) = _
    rw [Nat.cast_zero, sub_self, zero_add, evalLinCoeffs_encFun (rectCoords rs) (4 * m) hcs]
    refine Finset.sum_congr rfl (fun t _ => ?_)
    rw [bIf_of_ne_zero ((bEq_ne_zero 0 0).mpr rfl), Nat.unpair_pair]
    have hc := hcoeff t
    dsimp only [E] at hc ⊢
    rw [hc]
  · unfold evalLin motzkinRHSForm
    dsimp only
    simp only [Nat.unpair_pair, Nat.unpair_zero]
    change ((0 : ℕ) : ℝ) - ((0 : ℕ) : ℝ) + evalLinCoeffs (rectCoords rs) (decList (encFun (4 * m) _)) = _
    rw [Nat.cast_zero, sub_self, zero_add, evalLinCoeffs_encFun (rectCoords rs) (4 * m) hcs]
    dsimp only [rhs]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl (fun t _ => ?_)
    have h10 : bEq 1 0 = 0 := by unfold bEq; omega
    rw [h10, bIf_zero, Nat.unpair_pair]
    have hc := hcoeff t
    dsimp only [E] at hc ⊢
    change (((sumUpTo (2 * (2 * m + 2 * n') * (2 * m + 2 * n')) _) : ℝ) -
            ((sumUpTo (2 * (2 * m + 2 * n') * (2 * m + 2 * n')) _) : ℝ)) * (rectCoords rs).getD t 0 = _
    rw [← neg_mul, ← hc]
    ring

lemma unsatOffset_mono (k m n : ℕ) {a b : ℕ} (hab : a ≤ b) :
    unsatOffset k m n a ≤ unsatOffset k m n b := by
  unfold unsatOffset
  rw [sumUpTo_eq_finset_sum, sumUpTo_eq_finset_sum]
  have hle : ∑ r ∈ Finset.range a, totalArr k m r ≤ ∑ r ∈ Finset.range b, totalArr k m r :=
    Finset.sum_le_sum_of_subset (Finset.range_mono hab)
  omega

lemma unsatOffset_succ (k m n q : ℕ) :
    unsatOffset k m n (q + 1) = unsatOffset k m n q + 2 * totalArr k m q := by
  unfold unsatOffset
  rw [sumUpTo_eq_finset_sum, sumUpTo_eq_finset_sum, Finset.sum_range_succ]
  ring

lemma queryAt_sat (k m code ax u w : ℕ)
    (hax : ax < 2) (hu : u < 2 * m + 2 * codeN code) (hw : w < 2 * m + 2 * codeN code) :
    let E := 2 * m + 2 * codeN code
    let pos := (ax * E + u) * E + w
    pos < totalQueries k m (codeN code) ∧
    queryAt k m code pos =
      linSub (4 * m) (endptForm m (satD (codeSat code)) (satVars (codeSat code)) ax u)
                     (endptForm m (satD (codeSat code)) (satVars (codeSat code)) ax w) := by
  intro E pos
  have hdec := slot_decomp hax hu hw
  have hlt : pos < satQueryCount m (codeN code) := hdec.1
  have htot : satQueryCount m (codeN code) ≤ totalQueries k m (codeN code) := by
    unfold totalQueries unsatOffset; omega
  refine ⟨lt_of_lt_of_le hlt htot, ?_⟩
  unfold queryAt
  dsimp only
  rw [bIf_of_ne_zero ((bLt_ne_zero _ _).mpr hlt)]
  dsimp only [pos, E]
  rw [hdec.2.1, hdec.2.2.1, hdec.2.2.2]

lemma queryAt_unsat (k m code n' idx isNeg : ℕ)
    (hn' : n' < codeN code) (hidx : idx < totalArr k m n') (hisNeg : isNeg < 2) :
    let n := codeN code
    let pos := unsatOffset k m n n' + 2 * idx + isNeg
    pos < totalQueries k m n ∧
    queryAt k m code pos =
      motzkinRHSForm m n' (getAt (getAt (codeUnsat code) n') idx) isNeg := by
  intro n pos
  have hlt_next : pos < unsatOffset k m n (n' + 1) := by
    rw [unsatOffset_succ]; dsimp only [pos]; omega
  have hle_tot : unsatOffset k m n (n' + 1) ≤ totalQueries k m n :=
    unsatOffset_mono k m n hn'
  have hge_sat : satQueryCount m n ≤ pos := by
    have : satQueryCount m n ≤ unsatOffset k m n n' := by unfold unsatOffset; omega
    dsimp only [pos]; omega
  have hsum : sumUpTo n (fun q => bLe (unsatOffset k m n (q + 1)) pos) = n' := by
    rw [sumUpTo_eq_finset_sum]
    have hsplit : ∑ q ∈ Finset.range n, bLe (unsatOffset k m n (q + 1)) pos =
        (∑ q ∈ Finset.range n', bLe (unsatOffset k m n (q + 1)) pos) +
        (∑ q ∈ Finset.Ico n' n, bLe (unsatOffset k m n (q + 1)) pos) :=
      (Finset.sum_range_add_sum_Ico _ (Nat.le_of_lt hn')).symm
    rw [hsplit]
    have hleft : ∑ q ∈ Finset.range n', bLe (unsatOffset k m n (q + 1)) pos = n' := by
      have h1 : ∀ q ∈ Finset.range n', bLe (unsatOffset k m n (q + 1)) pos = 1 := by
        intro q hq
        rw [bLe_eq_one]
        have hq' : q + 1 ≤ n' := Finset.mem_range.mp hq
        exact le_trans (unsatOffset_mono k m n hq') (by dsimp only [pos]; omega)
      rw [Finset.sum_congr rfl h1, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one]
    have hright : ∑ q ∈ Finset.Ico n' n, bLe (unsatOffset k m n (q + 1)) pos = 0 := by
      refine Finset.sum_eq_zero (fun q hq => ?_)
      have hq' : n' ≤ q := (Finset.mem_Ico.mp hq).1
      have hgt : pos < unsatOffset k m n (q + 1) :=
        lt_of_lt_of_le hlt_next (unsatOffset_mono k m n (Nat.add_le_add_right hq' 1))
      unfold bLe; omega
    rw [hleft, hright, add_zero]
  refine ⟨lt_of_lt_of_le hlt_next hle_tot, ?_⟩
  unfold queryAt
  dsimp only
  have hlt0 : bLt pos (satQueryCount m n) = 0 := by unfold bLt; omega
  rw [hlt0, bIf_zero]
  rw [hsum]
  have hsub : pos - unsatOffset k m n n' = 2 * idx + isNeg := by dsimp only [pos]; omega
  rw [hsub]
  have hdiv : (2 * idx + isNeg) / 2 = idx := by omega
  have hmod : (2 * idx + isNeg) % 2 = isNeg := by omega
  rw [hdiv, hmod]

/-! #### Main Soundness & Completeness of verifyCert -/

lemma tilesFromExtractOutput (rs : List Rect) (k code : ℕ) :
    let m := rs.length
    let cs := rectCoords rs
    let sat := codeSat code
    let v (j : ℕ) : ℝ := evalAff cs (Nat.pair (satD sat) (trimLin (4 * m) (getAt (satVars sat) j)))
    (decList (extractOutput (Nat.pair k (Nat.pair m code)))).map (decTile cs) =
      tilesFromVec (codeN code) (getAt (satG sat)) v := by
  intro m cs sat v
  unfold extractOutput tilesFromVec
  simp only [Nat.unpair_pair, decList_encFun, List.map_map]
  refine List.map_congr_left (fun i _ => ?_)
  simp only [Function.comp_apply, decTile, Nat.unpair_pair, v]
  rfl

lemma motzkinCheck_iff (rs : List Rect) (n' rXEnc rYEnc cert : ℕ) :
    let m := rs.length
    let E := 2 * m + 2 * n'
    let y (ax u w : ℕ) : ℤ :=
      let s := (ax * E + u) * E + w
      ((getAt cert.unpair.1 s).unpair.1 : ℤ) - ((getAt cert.unpair.1 s).unpair.2 : ℤ)
    let z (ax u w : ℕ) : ℕ :=
      let s := (ax * E + u) * E + w
      getAt cert.unpair.2 s
    let bp := if evalLin (rectCoords rs) (motzkinRHSForm m n' cert 0) ≤ 0 then 1 else 0
    let bn := if evalLin (rectCoords rs) (motzkinRHSForm m n' cert 1) ≤ 0 then 1 else 0
    (motzkinCheck m n' rXEnc rYEnc cert bp bn = 1 →
      ValidMotzkinCert rs n' (getAt rXEnc) (getAt rYEnc) y z) ∧
    (ValidMotzkinCert rs n' (getAt rXEnc) (getAt rYEnc) y z →
      (∀ ax < 2, ∀ u < E, ∀ w < E,
        (if ax = 0 then getAt rXEnc u else getAt rYEnc u) ≠
        (if ax = 0 then getAt rXEnc w else getAt rYEnc w) →
          (getAt cert.unpair.1 ((ax * E + u) * E + w)).unpair.1 = 0 ∧
          (getAt cert.unpair.1 ((ax * E + u) * E + w)).unpair.2 = 0) →
      motzkinCheck m n' rXEnc rYEnc cert bp bn = 1) := by
  intro m E y z bp bn
  have hrhs := evalLin_motzkinRHSForm rs n' cert
  set rhs : ℝ :=
    ∑ t ∈ Finset.range (4 * m),
      ((∑ ax ∈ Finset.range 2, ∑ u ∈ Finset.range E, ∑ w ∈ Finset.range E,
        (y ax u w + (z ax u w : ℤ)) * (endptConstCoeff m ax u t - endptConstCoeff m ax w t) : ℤ) : ℝ) *
      (rectCoords rs).getD t 0
  have hbp : bp = 1 ↔ rhs ≤ 0 := by
    dsimp only [bp]; rw [hrhs.1]
    by_cases h : rhs ≤ 0
    · rw [if_pos h]; exact iff_of_true rfl h
    · rw [if_neg h]; exact iff_of_false (by decide) h
  have hbp0 : bp = 0 ↔ ¬(rhs ≤ 0) := by
    dsimp only [bp]; rw [hrhs.1]
    by_cases h : rhs ≤ 0
    · rw [if_pos h]; exact iff_of_false (by decide) (not_not.mpr h)
    · rw [if_neg h]; exact iff_of_true rfl h
  have hbn : bn = 1 ↔ 0 ≤ rhs := by
    dsimp only [bn]; rw [hrhs.2]
    have hiff : -rhs ≤ 0 ↔ 0 ≤ rhs := by constructor <;> intro h <;> linarith
    by_cases h : 0 ≤ rhs
    · rw [if_pos (hiff.mpr h)]; exact iff_of_true rfl h
    · rw [if_neg (fun h' => h (hiff.mp h'))]; exact iff_of_false (by decide) h
  have hbn0 : bn = 0 ↔ ¬(0 ≤ rhs) := by
    dsimp only [bn]; rw [hrhs.2]
    have hiff : -rhs ≤ 0 ↔ 0 ≤ rhs := by constructor <;> intro h <;> linarith
    by_cases h : 0 ≤ rhs
    · rw [if_pos (hiff.mpr h)]; exact iff_of_false (by decide) (not_not.mpr h)
    · rw [if_neg (fun h' => h (hiff.mp h'))]; exact iff_of_true rfl h
  have hvar_iff : ∀ j : ℕ,
      sumUpTo (2 * E * E) (fun s =>
        ((getAt cert.unpair.1 s).unpair.1 + getAt cert.unpair.2 s) *
          varCoeffN m (s / (E * E)) ((s % (E * E)) / E) j +
        (getAt cert.unpair.1 s).unpair.2 * varCoeffN m (s / (E * E)) (s % E) j) =
      sumUpTo (2 * E * E) (fun s =>
        (getAt cert.unpair.1 s).unpair.2 * varCoeffN m (s / (E * E)) ((s % (E * E)) / E) j +
        ((getAt cert.unpair.1 s).unpair.1 + getAt cert.unpair.2 s) * varCoeffN m (s / (E * E)) (s % E) j) ↔
      ∑ ax ∈ Finset.range 2, ∑ u ∈ Finset.range E, ∑ w ∈ Finset.range E,
        (y ax u w + (z ax u w : ℤ)) * (endptVarCoeff m ax u j - endptVarCoeff m ax w j) = 0 := by
    intro j
    rw [sumUpTo_eq_finset_sum, sumUpTo_eq_finset_sum]
    have hdiff : ((∑ s ∈ Finset.range (2 * E * E),
          (((getAt cert.unpair.1 s).unpair.1 + getAt cert.unpair.2 s) *
            varCoeffN m (s / (E * E)) ((s % (E * E)) / E) j +
           (getAt cert.unpair.1 s).unpair.2 * varCoeffN m (s / (E * E)) (s % E) j) : ℕ) : ℤ) -
        ((∑ s ∈ Finset.range (2 * E * E),
          ((getAt cert.unpair.1 s).unpair.2 * varCoeffN m (s / (E * E)) ((s % (E * E)) / E) j +
           ((getAt cert.unpair.1 s).unpair.1 + getAt cert.unpair.2 s) * varCoeffN m (s / (E * E)) (s % E) j) : ℕ) : ℤ) =
        ∑ ax ∈ Finset.range 2, ∑ u ∈ Finset.range E, ∑ w ∈ Finset.range E,
          (y ax u w + (z ax u w : ℤ)) * (endptVarCoeff m ax u j - endptVarCoeff m ax w j) := by
      push_cast
      rw [← Finset.sum_sub_distrib]
      have hterm : ∀ s ∈ Finset.range (2 * E * E),
          ((((getAt cert.unpair.1 s).unpair.1 : ℤ) + (getAt cert.unpair.2 s : ℤ)) *
            (varCoeffN m (s / (E * E)) ((s % (E * E)) / E) j : ℤ) +
           ((getAt cert.unpair.1 s).unpair.2 : ℤ) * (varCoeffN m (s / (E * E)) (s % E) j : ℤ)) -
          (((getAt cert.unpair.1 s).unpair.2 : ℤ) *
            (varCoeffN m (s / (E * E)) ((s % (E * E)) / E) j : ℤ) +
           (((getAt cert.unpair.1 s).unpair.1 : ℤ) + (getAt cert.unpair.2 s : ℤ)) *
            (varCoeffN m (s / (E * E)) (s % E) j : ℤ)) =
          (y (s / (E * E)) ((s % (E * E)) / E) (s % E) +
            (z (s / (E * E)) ((s % (E * E)) / E) (s % E) : ℤ)) *
          (endptVarCoeff m (s / (E * E)) ((s % (E * E)) / E) j -
            endptVarCoeff m (s / (E * E)) (s % E) j) := by
        intro s hs
        have hre := slot_recomp (Finset.mem_range.mp hs)
        dsimp only [y, z]
        rw [hre.2.2.2, varCoeffN_cast, varCoeffN_cast]
        ring
      rw [Finset.sum_congr rfl hterm]
      exact triple_sum_slots E (fun ax u w =>
        (y ax u w + (z ax u w : ℤ)) * (endptVarCoeff m ax u j - endptVarCoeff m ax w j))
    rw [← hdiff, sub_eq_zero]
    exact_mod_cast Iff.rfl
  have hhasZ_iff : (∃ s < 2 * E * E, 0 < getAt cert.unpair.2 s) ↔
      (∃ ax < 2, ∃ u < E, ∃ w < E, 0 < z ax u w) := by
    constructor
    · rintro ⟨s, hs, hpos⟩
      have hre := slot_recomp hs
      refine ⟨s / (E * E), hre.1, (s % (E * E)) / E, hre.2.1, s % E, hre.2.2.1, ?_⟩
      dsimp only [z]; rw [hre.2.2.2]; exact hpos
    · rintro ⟨ax, hax, u, hu, w, hw, hpos⟩
      have hdec := slot_decomp hax hu hw
      exact ⟨(ax * E + u) * E + w, hdec.1, hpos⟩
  have hrAx_eq : ∀ ax u, bIf (bEq ax 0) (getAt rXEnc u) (getAt rYEnc u) =
      if ax = 0 then getAt rXEnc u else getAt rYEnc u := by
    intro ax u
    by_cases hax : ax = 0
    · simp [hax, bEq, bIf]
    · have : bEq ax 0 = 0 := by unfold bEq; omega
      simp [hax, this, bIf]
  constructor
  · intro hok
    unfold motzkinCheck at hok
    simp only [bAnd_eq_one, bAnd_ne_zero, allUpTo_ne_zero, exUpTo_ne_zero, bImp_ne_zero,
      bOr_ne_zero, bNot_ne_zero, bLt_ne_zero, bEq_ne_zero, bNe_ne_zero] at hok
    rcases hok with ⟨⟨hsupp, hvar⟩, hsign⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro ax hax u hu w hw hne
      have hdec := slot_decomp hax hu hw
      have hs := (hsupp ((ax * E + u) * E + w) hdec.1).1
      rw [hdec.2.1, hdec.2.2.1, hdec.2.2.2, hrAx_eq, hrAx_eq] at hs
      have hne' : (if ax = 0 then getAt rXEnc u else getAt rYEnc u) ≠
          (if ax = 0 then getAt rXEnc w else getAt rYEnc w) := by
        by_cases h0 : ax = 0 <;> simp only [h0, ↓reduceIte] at hne ⊢ <;> exact hne
      have hpair := hs hne'
      dsimp only [y]
      rw [hpair.1, hpair.2]; norm_num
    · intro ax hax u hu w hw hnotlt
      have hdec := slot_decomp hax hu hw
      have hs := (hsupp ((ax * E + u) * E + w) hdec.1).2
      rw [hdec.2.1, hdec.2.2.1, hdec.2.2.2, hrAx_eq, hrAx_eq] at hs
      have hnotlt' : ¬ ((if ax = 0 then getAt rXEnc u else getAt rYEnc u) <
          (if ax = 0 then getAt rXEnc w else getAt rYEnc w)) := by
        by_cases h0 : ax = 0 <;> simp only [h0, ↓reduceIte] at hnotlt ⊢ <;> exact hnotlt
      have hlt0 : bLt (if ax = 0 then getAt rXEnc u else getAt rYEnc u)
          (if ax = 0 then getAt rXEnc w else getAt rYEnc w) = 0 := by
        have := bLt_le_one (if ax = 0 then getAt rXEnc u else getAt rYEnc u)
            (if ax = 0 then getAt rXEnc w else getAt rYEnc w)
        have := (bLt_ne_zero (if ax = 0 then getAt rXEnc u else getAt rYEnc u)
            (if ax = 0 then getAt rXEnc w else getAt rYEnc w)).not.mpr hnotlt'
        omega
      exact hs hlt0
    · intro j hj
      exact (hvar_iff j).mp (hvar j hj)
    · rcases hsign with ⟨hpos, hbn1⟩ | ⟨hz0, hbp0_or⟩
      · left
        refine ⟨hhasZ_iff.mp hpos, hbn.mp hbn1⟩
      · right
        have hall0 : ∀ ax < 2, ∀ u < E, ∀ w < E, z ax u w = 0 := by
          intro ax hax u hu w hw
          by_contra hne
          have hex : ∃ s < 2 * E * E, 0 < getAt cert.unpair.2 s :=
            hhasZ_iff.mpr ⟨ax, hax, u, hu, w, hw, Nat.pos_of_ne_zero hne⟩
          have h1 : exUpTo (2 * E * E) (fun s => bLt 0 (getAt cert.unpair.2 s)) = 1 :=
            (exUpTo_eq_one _ _).mpr (by
              obtain ⟨s, hs, hlt⟩ := hex; exact ⟨s, hs, (bLt_ne_zero _ _).mpr hlt⟩)
          exact absurd (h1 ▸ hz0) (by decide)
        refine ⟨hall0, ?_⟩
        rcases hbp0_or with h0 | h0
        · intro heq; exact (hbp0.mp h0) (by linarith)
        · intro heq; exact (hbn0.mp h0) (by linarith)
  · intro hvalid hysupp
    rcases hvalid with ⟨_, hzsupp, hvar, hsign⟩
    unfold motzkinCheck
    simp only [bAnd_eq_one, bAnd_ne_zero, allUpTo_ne_zero, exUpTo_ne_zero, bImp_ne_zero,
      bOr_ne_zero, bNot_ne_zero, bLt_ne_zero, bEq_ne_zero, bNe_ne_zero]
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · intro s hs
      have hre := slot_recomp hs
      simp only [hrAx_eq]
      constructor
      · intro hne
        have hpair := hysupp (s / (E * E)) hre.1 ((s % (E * E)) / E) hre.2.1 (s % E) hre.2.2.1 hne
        rw [hre.2.2.2] at hpair
        exact hpair
      · intro hlt0
        have hnotlt : ¬ ((if s / (E * E) = 0 then getAt rXEnc else getAt rYEnc) ((s % (E * E)) / E) <
            (if s / (E * E) = 0 then getAt rXEnc else getAt rYEnc) (s % E)) := by
          intro hlt
          have hlt' : (if s / (E * E) = 0 then getAt rXEnc ((s % (E * E)) / E) else getAt rYEnc ((s % (E * E)) / E)) <
              (if s / (E * E) = 0 then getAt rXEnc (s % E) else getAt rYEnc (s % E)) := by
            by_cases h0 : s / (E * E) = 0 <;> simp only [h0, ↓reduceIte] at hlt ⊢ <;> exact hlt
          have := (bLt_ne_zero _ _).mpr hlt'
          exact this hlt0
        have hz0 := hzsupp (s / (E * E)) hre.1 ((s % (E * E)) / E) hre.2.1 (s % E) hre.2.2.1 hnotlt
        dsimp only [z] at hz0
        rw [hre.2.2.2] at hz0
        exact hz0
    · intro j hj
      exact (hvar_iff j).mpr (hvar j hj)
    · rcases hsign with ⟨hpos, hrhs_nn⟩ | ⟨hall0, hrhs_ne⟩
      · left
        exact ⟨hhasZ_iff.mpr hpos, hbn.mpr hrhs_nn⟩
      · right
        have hnoZ : exUpTo (2 * E * E) (fun s => bLt 0 (getAt cert.unpair.2 s)) = 0 := by
          have := exUpTo_le_one (2 * E * E) (fun s => bLt 0 (getAt cert.unpair.2 s))
          by_contra hne
          have hex : ∃ s < 2 * E * E, bLt 0 (getAt cert.unpair.2 s) ≠ 0 :=
            (exUpTo_ne_zero _ _).mp hne
          obtain ⟨s, hs, hlt⟩ := hex
          have hpos : ∃ ax < 2, ∃ u < E, ∃ w < E, 0 < z ax u w :=
            hhasZ_iff.mp ⟨s, hs, (bLt_ne_zero _ _).mp hlt⟩
          obtain ⟨ax, hax, u, hu, w, hw, hgt⟩ := hpos
          have := hall0 ax hax u hu w hw
          omega
        refine ⟨hnoZ, ?_⟩
        rcases lt_or_gt_of_ne hrhs_ne with hlt | hgt
        · right; exact hbn0.mpr (by linarith)
        · left; exact hbp0.mpr (by linarith)

lemma combValidPacked_le_one (cfg : ℕ) : combValidPacked cfg ≤ 1 := by
  unfold combValidPacked; exact bAnd_le_one _ _

lemma motzkinCheck_le_one (m n' rX rY cert bp bn : ℕ) :
    motzkinCheck m n' rX rY cert bp bn ≤ 1 := by
  unfold motzkinCheck; exact bAnd_le_one _ _

lemma verifyCert_eq_one_iff (k m code bits : ℕ) :
    verifyCert (Nat.pair k (Nat.pair m (Nat.pair code bits))) = 1 ↔
      let n := codeN code
      let sat := codeSat code
      let unsat := codeUnsat code
      let gEnc := satG sat
      let rXEnc := satRX sat
      let rYEnc := satRY sat
      let E := 2 * m + 2 * n
      1 ≤ k ∧
      combValidPacked (pack6 m n k gEnc rXEnc rYEnc) = 1 ∧
      (∀ ax < 2, ∀ u < E, ∀ w < E,
        let rU := bIf (bEq ax 0) (getAt rXEnc u) (getAt rYEnc u)
        let rW := bIf (bEq ax 0) (getAt rXEnc w) (getAt rYEnc w)
        (rU = rW → getAt bits ((ax * E + u) * E + w) = 1 ∧ getAt bits ((ax * E + w) * E + u) = 1) ∧
        (rU < rW → getAt bits ((ax * E + w) * E + u) = 0)) ∧
      (∀ n' < n, ∀ idx < totalArr k m n',
        combValidPacked (pack6 m n' k (idxToG k n' idx) (idxToRX k m n' idx) (idxToRY k m n' idx)) = 1 →
        motzkinCheck m n' (idxToRX k m n' idx) (idxToRY k m n' idx) (getAt (getAt unsat n') idx)
          (getAt bits (unsatOffset k m n n' + 2 * idx))
          (getAt bits (unsatOffset k m n n' + 2 * idx + 1)) = 1) := by
  unfold verifyCert
  dsimp only
  rw [Nat.unpair_pair, Nat.unpair_pair, Nat.unpair_pair]
  dsimp only
  rw [bAnd_eq_one, bAnd_ne_zero, bAnd_ne_zero, bLe_ne_zero, and_assoc]
  have hcb : ∀ cfg, combValidPacked cfg ≠ 0 ↔ combValidPacked cfg = 1 := fun cfg => by
    have := combValidPacked_le_one cfg; omega
  have hmc : ∀ a b c d e f g, motzkinCheck a b c d e f g ≠ 0 ↔ motzkinCheck a b c d e f g = 1 :=
    fun a b c d e f g => by have := motzkinCheck_le_one a b c d e f g; omega
  rw [hcb]
  refine and_congr Iff.rfl (and_congr Iff.rfl (and_congr ?_ ?_))
  · simp only [allUpTo_ne_zero, bAnd_ne_zero, bImp_ne_zero, bEq_ne_zero, bLt_ne_zero]
  · simp only [allUpTo_ne_zero, bImp_ne_zero, hcb, hmc]

theorem verifyCert_sound (rs : List Rect) (k code : ℕ)
    (hok : verifyCert (Nat.pair k (Nat.pair rs.length (Nat.pair code
      (evalQueryBits (rectCoords rs) (makeQueries (Nat.pair k (Nat.pair rs.length code))))))) = 1) :
    let m := rs.length
    let cs := rectCoords rs
    let n := codeN code
    let sat := codeSat code
    let v (j : ℕ) : ℝ := evalAff cs (Nat.pair (satD sat) (trimLin (4 * m) (getAt (satVars sat) j)))
    CombValid m n k (getAt (satG sat)) (getAt (satRX sat)) (getAt (satRY sat)) ∧
    SatisfiesOrder rs n (getAt (satRX sat)) (getAt (satRY sat)) v ∧
    (∀ n' < n, ∀ (g' rX' rY' : ℕ → ℕ),
      (∀ i < n', g' i < k) →
      (∀ u < 2 * m + 2 * n', rX' u < 2 * m + 2 * n') →
      (∀ u < 2 * m + 2 * n', rY' u < 2 * m + 2 * n') →
      CombValid m n' k g' rX' rY' →
      ∃ (y : ℕ → ℕ → ℕ → ℤ) (z : ℕ → ℕ → ℕ → ℕ), ValidMotzkinCert rs n' rX' rY' y z) := by
  intro m cs n sat v
  generalize hbits_def : evalQueryBits cs (makeQueries (Nat.pair k (Nat.pair m code))) = bits at hok
  have hbits_at : ∀ pos < totalQueries k m n,
      getAt bits pos = if evalLin cs (queryAt k m code pos) ≤ 0 then 1 else 0 := by
    intro pos hpos
    rw [← hbits_def]
    unfold makeQueries
    simp only [Nat.unpair_pair]
    exact getAt_evalQueryBits_encFun cs (totalQueries k m n) (fun p => queryAt k m code p) hpos
  obtain ⟨hk1, hcomb1, hord, hunsat⟩ := (verifyCert_eq_one_iff k m code bits).mp hok
  have hComb : CombValid m n k (getAt (satG sat)) (getAt (satRX sat)) (getAt (satRY sat)) :=
    (combValidPacked_eq_one m n k (satG sat) (satRX sat) (satRY sat)).mp hcomb1
  have hDpos : (0 : ℝ) < (satD sat : ℝ) + 1 := Nat.cast_add_one_pos _
  have hbit_le : ∀ ax < 2, ∀ u < 2 * m + 2 * n, ∀ w < 2 * m + 2 * n,
      getAt bits ((ax * (2 * m + 2 * n) + u) * (2 * m + 2 * n) + w) =
        if endptVal rs n v ax u ≤ endptVal rs n v ax w then 1 else 0 := by
    intro ax hax u hu w hw
    have hq := queryAt_sat k m code ax u w hax hu hw
    rw [hbits_at _ hq.1, hq.2, evalLin_satQuery]
    have hiff : ((satD sat : ℝ) + 1) * (endptVal rs n v ax u - endptVal rs n v ax w) ≤ 0 ↔
        endptVal rs n v ax u ≤ endptVal rs n v ax w :=
      ⟨fun h => sub_nonpos.mp (nonpos_of_mul_nonpos_right h hDpos),
       fun h => mul_nonpos_of_nonneg_of_nonpos hDpos.le (sub_nonpos.mpr h)⟩
    by_cases h : endptVal rs n v ax u ≤ endptVal rs n v ax w
    · rw [if_pos (hiff.mpr h), if_pos h]
    · rw [if_neg (fun h' => h (hiff.mp h')), if_neg h]
  have hSatOrd : SatisfiesOrder rs n (getAt (satRX sat)) (getAt (satRY sat)) v := by
    have hax_ord : ∀ ax < 2, ∀ u < 2 * m + 2 * n, ∀ w < 2 * m + 2 * n,
        let rAx := if ax = 0 then getAt (satRX sat) else getAt (satRY sat)
        (rAx u = rAx w → endptVal rs n v ax u = endptVal rs n v ax w) ∧
        (rAx u < rAx w → endptVal rs n v ax u < endptVal rs n v ax w) := by
      intro ax hax u hu w hw
      have hstep := hord ax hax u hu w hw
      have hrEq : ∀ x, bIf (bEq ax 0) (getAt (satRX sat) x) (getAt (satRY sat) x) =
          (if ax = 0 then getAt (satRX sat) else getAt (satRY sat)) x := by
        intro x; by_cases h0 : ax = 0
        · simp [h0, bEq, bIf]
        · have : bEq ax 0 = 0 := by unfold bEq; omega
          simp [h0, this, bIf]
      dsimp only at hstep
      change (bIf (bEq ax 0) (getAt (satRX sat) u) (getAt (satRY sat) u) =
              bIf (bEq ax 0) (getAt (satRX sat) w) (getAt (satRY sat) w) → _) ∧
             (bIf (bEq ax 0) (getAt (satRX sat) u) (getAt (satRY sat) u) <
              bIf (bEq ax 0) (getAt (satRX sat) w) (getAt (satRY sat) w) → _) at hstep
      rw [hrEq u, hrEq w] at hstep
      constructor
      · intro heq
        obtain ⟨h1, h2⟩ := hstep.1 heq
        rw [hbit_le ax hax u hu w hw] at h1
        rw [hbit_le ax hax w hw u hu] at h2
        have hle1 : endptVal rs n v ax u ≤ endptVal rs n v ax w := by
          by_contra h; simp [h] at h1
        have hle2 : endptVal rs n v ax w ≤ endptVal rs n v ax u := by
          by_contra h; simp [h] at h2
        linarith
      · intro hlt
        have h0 := hstep.2 hlt
        rw [hbit_le ax hax w hw u hu] at h0
        by_contra hge
        push Not at hge
        simp [hge] at h0
    refine ⟨fun u hu w hw h => (hax_ord 0 (by omega) u hu w hw).1 h,
            fun u hu w hw h => (hax_ord 0 (by omega) u hu w hw).2 h,
            fun u hu w hw h => (hax_ord 1 (by omega) u hu w hw).1 h,
            fun u hu w hw h => (hax_ord 1 (by omega) u hu w hw).2 h⟩
  refine ⟨hComb, hSatOrd, ?_⟩
  intro n' hn' g' rX' rY' hg' hX' hY' hComb'
  have hkpos : 0 < k := by omega
  obtain ⟨idx, hidx, hGeq, hXeq, hYeq⟩ := exists_idx_of_arr hkpos g' rX' rY' hg' hX' hY'
  have hCombIdx : CombValid m n' k (getAt (idxToG k n' idx)) (getAt (idxToRX k m n' idx)) (getAt (idxToRY k m n' idx)) := by
    rcases hComb' with ⟨c1, c2, c3, c4, c5, c6⟩
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro i hi; rw [hGeq i hi]; exact c1 i hi
    · intro c hc; obtain ⟨i, hi, heq⟩ := c2 c hc; exact ⟨i, hi, by rw [hGeq i hi]; exact heq⟩
    · intro r hr; rw [hXeq _ (by omega), hXeq _ (by omega), hYeq _ (by omega), hYeq _ (by omega)]; exact c3 r hr
    · intro i hi; rw [hXeq _ (by omega), hXeq _ (by omega), hYeq _ (by omega), hYeq _ (by omega)]; exact c4 i hi
    · intro i hi j hj hne
      rw [hGeq i hi, hGeq j hj] at hne
      rw [hXeq _ (by omega), hXeq _ (by omega), hXeq _ (by omega), hXeq _ (by omega),
          hYeq _ (by omega), hYeq _ (by omega), hYeq _ (by omega), hYeq _ (by omega)]
      exact c5 i hi j hj hne
    · intro a ha b hb hab hnoX c hc d hd hcd hnoY
      rw [hXeq a ha, hXeq b hb] at hab
      rw [hYeq c hc, hYeq d hd] at hcd
      have hnoX' : ∀ w < 2 * m + 2 * n', ¬(rX' a < rX' w ∧ rX' w < rX' b) := fun w hw => by
        simpa only [hXeq a ha, hXeq w hw, hXeq b hb] using hnoX w hw
      have hnoY' : ∀ w < 2 * m + 2 * n', ¬(rY' c < rY' w ∧ rY' w < rY' d) := fun w hw => by
        simpa only [hYeq c hc, hYeq w hw, hYeq d hd] using hnoY w hw
      have hiff := c6 a ha b hb hab hnoX' c hc d hd hcd hnoY'
      constructor
      · rintro ⟨r, hr, h1, h2, h3, h4⟩
        rw [hXeq _ (by omega), hXeq a ha] at h1
        rw [hXeq b hb, hXeq _ (by omega)] at h2
        rw [hYeq _ (by omega), hYeq c hc] at h3
        rw [hYeq d hd, hYeq _ (by omega)] at h4
        obtain ⟨i, hi, k1, k2, k3, k4⟩ := hiff.mp ⟨r, hr, h1, h2, h3, h4⟩
        exact ⟨i, hi, by rw [hXeq _ (by omega), hXeq a ha]; exact k1,
                      by rw [hXeq b hb, hXeq _ (by omega)]; exact k2,
                      by rw [hYeq _ (by omega), hYeq c hc]; exact k3,
                      by rw [hYeq d hd, hYeq _ (by omega)]; exact k4⟩
      · rintro ⟨i, hi, h1, h2, h3, h4⟩
        rw [hXeq _ (by omega), hXeq a ha] at h1
        rw [hXeq b hb, hXeq _ (by omega)] at h2
        rw [hYeq _ (by omega), hYeq c hc] at h3
        rw [hYeq d hd, hYeq _ (by omega)] at h4
        obtain ⟨r, hr, k1, k2, k3, k4⟩ := hiff.mpr ⟨i, hi, h1, h2, h3, h4⟩
        exact ⟨r, hr, by rw [hXeq _ (by omega), hXeq a ha]; exact k1,
                      by rw [hXeq b hb, hXeq _ (by omega)]; exact k2,
                      by rw [hYeq _ (by omega), hYeq c hc]; exact k3,
                      by rw [hYeq d hd, hYeq _ (by omega)]; exact k4⟩
  have hcombPacked1 : combValidPacked (pack6 m n' k (idxToG k n' idx) (idxToRX k m n' idx) (idxToRY k m n' idx)) = 1 :=
    (combValidPacked_eq_one _ _ _ _ _ _).mpr hCombIdx
  have hmc1 := hunsat n' hn' idx hidx hcombPacked1
  have hq0 := queryAt_unsat k m code n' idx 0 hn' hidx (by omega)
  have hq1 := queryAt_unsat k m code n' idx 1 hn' hidx (by omega)
  have hbp : getAt bits (unsatOffset k m n n' + 2 * idx) =
      if evalLin cs (motzkinRHSForm m n' (getAt (getAt (codeUnsat code) n') idx) 0) ≤ 0 then 1 else 0 := by
    have h0 := hbits_at (unsatOffset k m n n' + 2 * idx + 0) hq0.1
    rw [hq0.2] at h0
    simpa only [add_zero] using h0
  have hbn : getAt bits (unsatOffset k m n n' + 2 * idx + 1) =
      if evalLin cs (motzkinRHSForm m n' (getAt (getAt (codeUnsat code) n') idx) 1) ≤ 0 then 1 else 0 := by
    have h1 := hbits_at (unsatOffset k m n n' + 2 * idx + 1) hq1.1
    rw [hq1.2] at h1
    exact h1
  rw [hbp, hbn] at hmc1
  have hvalidIdx := (motzkinCheck_iff rs n' (idxToRX k m n' idx) (idxToRY k m n' idx)
    (getAt (getAt (codeUnsat code) n') idx)).1 hmc1
  rcases hvalidIdx with ⟨s1, s2, s3, s4⟩
  refine ⟨_, _, ?_, ?_, s3, s4⟩
  · intro ax hax u hu w hw hne
    apply s1 ax hax u hu w hw
    by_cases h0 : ax = 0
    · simp only [h0, ↓reduceIte] at hne ⊢; rw [hXeq u hu, hXeq w hw]; exact hne
    · simp only [h0, ↓reduceIte] at hne ⊢; rw [hYeq u hu, hYeq w hw]; exact hne
  · intro ax hax u hu w hw hnotlt
    apply s2 ax hax u hu w hw
    by_cases h0 : ax = 0
    · simp only [h0, ↓reduceIte] at hnotlt ⊢; rw [hXeq u hu, hXeq w hw]; exact hnotlt
    · simp only [h0, ↓reduceIte] at hnotlt ⊢; rw [hYeq u hu, hYeq w hw]; exact hnotlt

private lemma combValid_congr (m n k : ℕ) (g1 g2 rX1 rX2 rY1 rY2 : ℕ → ℕ)
    (hg : ∀ i < n, g1 i = g2 i)
    (hrX : ∀ u < 2 * m + 2 * n, rX1 u = rX2 u)
    (hrY : ∀ u < 2 * m + 2 * n, rY1 u = rY2 u)
    (h : CombValid m n k g2 rX2 rY2) :
    CombValid m n k g1 rX1 rY1 := by
  let E := 2 * m + 2 * n
  rcases h with ⟨c1, c2, c3, c4, c5, c6⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i hi; rw [hg i hi]; exact c1 i hi
  · intro c hc; obtain ⟨i, hi, heq⟩ := c2 c hc; exact ⟨i, hi, by rw [hg i hi]; exact heq⟩
  · intro r hr
    rw [hrX (2 * r) (by omega), hrX (2 * r + 1) (by omega),
        hrY (2 * r) (by omega), hrY (2 * r + 1) (by omega)]
    exact c3 r hr
  · intro i hi
    rw [hrX (2 * m + 2 * i) (by omega), hrX (2 * m + 2 * i + 1) (by omega),
        hrY (2 * m + 2 * i) (by omega), hrY (2 * m + 2 * i + 1) (by omega)]
    exact c4 i hi
  · intro i hi j hj hne
    rw [hg i hi, hg j hj] at hne
    rw [hrX (2 * m + 2 * i + 1) (by omega), hrX (2 * m + 2 * j) (by omega),
        hrX (2 * m + 2 * j + 1) (by omega), hrX (2 * m + 2 * i) (by omega),
        hrY (2 * m + 2 * i + 1) (by omega), hrY (2 * m + 2 * j) (by omega),
        hrY (2 * m + 2 * j + 1) (by omega), hrY (2 * m + 2 * i) (by omega)]
    exact c5 i hi j hj hne
  · intro a ha b hb hab hnoX c hc d hd hcd hnoY
    rw [hrX a ha, hrX b hb] at hab
    rw [hrY c hc, hrY d hd] at hcd
    have hnoX' : ∀ w < E, ¬(rX2 a < rX2 w ∧ rX2 w < rX2 b) := fun w hw => by
      simpa only [hrX a ha, hrX w hw, hrX b hb] using hnoX w hw
    have hnoY' : ∀ w < E, ¬(rY2 c < rY2 w ∧ rY2 w < rY2 d) := fun w hw => by
      simpa only [hrY c hc, hrY w hw, hrY d hd] using hnoY w hw
    have hiff := c6 a ha b hb hab hnoX' c hc d hd hcd hnoY'
    constructor
    · rintro ⟨r, hr, k1, k2, k3, k4⟩
      rw [hrX (2 * r) (by omega), hrX a ha] at k1
      rw [hrX b hb, hrX (2 * r + 1) (by omega)] at k2
      rw [hrY (2 * r) (by omega), hrY c hc] at k3
      rw [hrY d hd, hrY (2 * r + 1) (by omega)] at k4
      obtain ⟨i, hi, j1, j2, j3, j4⟩ := hiff.mp ⟨r, hr, k1, k2, k3, k4⟩
      exact ⟨i, hi, by rw [hrX (2 * m + 2 * i) (by omega), hrX a ha]; exact j1,
                    by rw [hrX b hb, hrX (2 * m + 2 * i + 1) (by omega)]; exact j2,
                    by rw [hrY (2 * m + 2 * i) (by omega), hrY c hc]; exact j3,
                    by rw [hrY d hd, hrY (2 * m + 2 * i + 1) (by omega)]; exact j4⟩
    · rintro ⟨i, hi, k1, k2, k3, k4⟩
      rw [hrX (2 * m + 2 * i) (by omega), hrX a ha] at k1
      rw [hrX b hb, hrX (2 * m + 2 * i + 1) (by omega)] at k2
      rw [hrY (2 * m + 2 * i) (by omega), hrY c hc] at k3
      rw [hrY d hd, hrY (2 * m + 2 * i + 1) (by omega)] at k4
      obtain ⟨r, hr, j1, j2, j3, j4⟩ := hiff.mpr ⟨i, hi, k1, k2, k3, k4⟩
      exact ⟨r, hr, by rw [hrX (2 * r) (by omega), hrX a ha]; exact j1,
                    by rw [hrX b hb, hrX (2 * r + 1) (by omega)]; exact j2,
                    by rw [hrY (2 * r) (by omega), hrY c hc]; exact j3,
                    by rw [hrY d hd, hrY (2 * r + 1) (by omega)]; exact j4⟩

private lemma motzkinCheck_of_valid_encoded (rs : List Rect) (n' rXEnc rYEnc : ℕ)
    (y0 : ℕ → ℕ → ℕ → ℤ) (z0 : ℕ → ℕ → ℕ → ℕ)
    (hvalid0 : ValidMotzkinCert rs n' (getAt rXEnc) (getAt rYEnc) y0 z0) :
    let m := rs.length
    let E' := 2 * m + 2 * n'
    let certVal := Nat.pair
      (encFun (2 * E' * E') (fun s => Nat.pair (y0 (s / (E' * E')) ((s % (E' * E')) / E') (s % E')).toNat
        (-y0 (s / (E' * E')) ((s % (E' * E')) / E') (s % E')).toNat))
      (encFun (2 * E' * E') (fun s => z0 (s / (E' * E')) ((s % (E' * E')) / E') (s % E')))
    motzkinCheck m n' rXEnc rYEnc certVal
      (if evalLin (rectCoords rs) (motzkinRHSForm m n' certVal 0) ≤ 0 then 1 else 0)
      (if evalLin (rectCoords rs) (motzkinRHSForm m n' certVal 1) ≤ 0 then 1 else 0) = 1 := by
  intro m E' certVal
  have hmk : certVal = Nat.pair
      (encFun (2 * E' * E') (fun s => Nat.pair (y0 (s / (E' * E')) ((s % (E' * E')) / E') (s % E')).toNat
        (-y0 (s / (E' * E')) ((s % (E' * E')) / E') (s % E')).toNat))
      (encFun (2 * E' * E') (fun s => z0 (s / (E' * E')) ((s % (E' * E')) / E') (s % E'))) := rfl
  clear_value certVal
  have hy_eq : ∀ ax < 2, ∀ u < E', ∀ w < E',
      ((getAt certVal.unpair.1 ((ax * E' + u) * E' + w)).unpair.1 : ℤ) -
      ((getAt certVal.unpair.1 ((ax * E' + u) * E' + w)).unpair.2 : ℤ) = y0 ax u w := by
    intro ax hax u hu w hw
    have hdec := slot_decomp hax hu hw
    rw [hmk, Nat.unpair_pair]
    dsimp only
    rw [getAt_encFun hdec.1, Nat.unpair_pair]
    dsimp only
    rw [hdec.2.1, hdec.2.2.1, hdec.2.2.2]
    omega
  have hz_eq : ∀ ax < 2, ∀ u < E', ∀ w < E',
      getAt certVal.unpair.2 ((ax * E' + u) * E' + w) = z0 ax u w := by
    intro ax hax u hu w hw
    have hdec := slot_decomp hax hu hw
    rw [hmk, Nat.unpair_pair]
    dsimp only
    rw [getAt_encFun hdec.1, hdec.2.1, hdec.2.2.1, hdec.2.2.2]
  have hvalid_dec : ValidMotzkinCert rs n' (getAt rXEnc) (getAt rYEnc)
      (fun ax u w =>
        ((getAt certVal.unpair.1 ((ax * E' + u) * E' + w)).unpair.1 : ℤ) -
        ((getAt certVal.unpair.1 ((ax * E' + u) * E' + w)).unpair.2 : ℤ))
      (fun ax u w => getAt certVal.unpair.2 ((ax * E' + u) * E' + w)) := by
    rcases hvalid0 with ⟨v1, v2, v3, v4⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro ax hax u hu w hw hne
      dsimp only
      rw [hy_eq ax hax u hu w hw]
      exact v1 ax hax u hu w hw hne
    · intro ax hax u hu w hw hnot
      dsimp only
      rw [hz_eq ax hax u hu w hw]
      exact v2 ax hax u hu w hw hnot
    · intro j hj
      dsimp only
      rw [← v3 j hj]
      refine Finset.sum_congr rfl (fun ax hax => Finset.sum_congr rfl (fun u hu => Finset.sum_congr rfl (fun w hw => ?_)))
      rw [hy_eq ax (Finset.mem_range.mp hax) u (Finset.mem_range.mp hu) w (Finset.mem_range.mp hw),
          hz_eq ax (Finset.mem_range.mp hax) u (Finset.mem_range.mp hu) w (Finset.mem_range.mp hw)]
    · dsimp only
      have hrhs_eq :
        (∑ t ∈ Finset.range (4 * m),
          ((∑ ax ∈ Finset.range 2, ∑ u ∈ Finset.range E', ∑ w ∈ Finset.range E',
            ((((getAt certVal.unpair.1 ((ax * E' + u) * E' + w)).unpair.1 : ℤ) -
              ((getAt certVal.unpair.1 ((ax * E' + u) * E' + w)).unpair.2 : ℤ)) +
              (getAt certVal.unpair.2 ((ax * E' + u) * E' + w) : ℤ)) *
            (endptConstCoeff m ax u t - endptConstCoeff m ax w t) : ℤ) : ℝ) * (rectCoords rs).getD t 0) =
        (∑ t ∈ Finset.range (4 * m),
          ((∑ ax ∈ Finset.range 2, ∑ u ∈ Finset.range E', ∑ w ∈ Finset.range E',
            (y0 ax u w + (z0 ax u w : ℤ)) *
            (endptConstCoeff m ax u t - endptConstCoeff m ax w t) : ℤ) : ℝ) * (rectCoords rs).getD t 0) := by
        refine Finset.sum_congr rfl (fun t _ => ?_)
        refine congrArg (fun x : ℤ => (x : ℝ) * (rectCoords rs).getD t 0) ?_
        refine Finset.sum_congr rfl (fun ax hax => Finset.sum_congr rfl (fun u hu => Finset.sum_congr rfl (fun w hw => ?_)))
        rw [hy_eq ax (Finset.mem_range.mp hax) u (Finset.mem_range.mp hu) w (Finset.mem_range.mp hw),
            hz_eq ax (Finset.mem_range.mp hax) u (Finset.mem_range.mp hu) w (Finset.mem_range.mp hw)]
      rw [hrhs_eq]
      rcases v4 with ⟨⟨ax, hax, u, hu, w, hw, hpos⟩, hnn⟩ | ⟨hall0, hne⟩
      · left; exact ⟨⟨ax, hax, u, hu, w, hw, by rw [hz_eq ax hax u hu w hw]; exact hpos⟩, hnn⟩
      · right; exact ⟨fun ax hax u hu w hw => by rw [hz_eq ax hax u hu w hw]; exact hall0 ax hax u hu w hw, hne⟩
  have hysupp : ∀ ax < 2, ∀ u < E', ∀ w < E',
      (if ax = 0 then getAt rXEnc u else getAt rYEnc u) ≠
      (if ax = 0 then getAt rXEnc w else getAt rYEnc w) →
      (getAt certVal.unpair.1 ((ax * E' + u) * E' + w)).unpair.1 = 0 ∧
      (getAt certVal.unpair.1 ((ax * E' + u) * E' + w)).unpair.2 = 0 := by
    intro ax hax u hu w hw hne
    have hy0 := hvalid0.1 ax hax u hu w hw (by dsimp only; split_ifs at hne ⊢ <;> exact hne)
    have hdec := slot_decomp hax hu hw
    rw [hmk, Nat.unpair_pair]
    dsimp only
    rw [getAt_encFun hdec.1, Nat.unpair_pair]
    dsimp only
    rw [hdec.2.1, hdec.2.2.1, hdec.2.2.2, hy0]
    simp
  exact (motzkinCheck_iff rs n' rXEnc rYEnc certVal).2 hvalid_dec hysupp

theorem verifyCert_complete (rs : List Rect) (k : ℕ) (hk : 0 < k)
    (n : ℕ) (g rX rY : ℕ → ℕ) (D : ℕ) (bPos bNeg : ℕ → ℕ) (cPos cNeg : ℕ → ℕ → ℕ)
    (hComb : CombValid rs.length n k g rX rY)
    (hOrd : SatisfiesOrder rs n rX rY (fun j =>
      (((bPos j : ℝ) - (bNeg j : ℝ)) +
        ∑ t ∈ Finset.range (4 * rs.length),
          ((cPos j t : ℝ) - (cNeg j t : ℝ)) * (rectCoords rs).getD t 0) / ((D : ℝ) + 1)))
    (hUnsat : ∀ n' < n, ∀ (g' rX' rY' : ℕ → ℕ),
      (∀ i < n', g' i < k) →
      (∀ u < 2 * rs.length + 2 * n', rX' u < 2 * rs.length + 2 * n') →
      (∀ u < 2 * rs.length + 2 * n', rY' u < 2 * rs.length + 2 * n') →
      CombValid rs.length n' k g' rX' rY' →
      ∃ (y : ℕ → ℕ → ℕ → ℤ) (z : ℕ → ℕ → ℕ → ℕ), ValidMotzkinCert rs n' rX' rY' y z) :
    ∃ code : ℕ,
      verifyCert (Nat.pair k (Nat.pair rs.length (Nat.pair code
        (evalQueryBits (rectCoords rs) (makeQueries (Nat.pair k (Nat.pair rs.length code))))))) = 1 := by
  classical
  let m := rs.length
  let cs := rectCoords rs
  have hcs : 4 * m ≤ cs.length := by rw [rectCoords_length]
  let E := 2 * m + 2 * n
  let gEnc := encFun n g
  let rXEnc := encFun E rX
  let rYEnc := encFun E rY
  let varsEnc := encFun (3 * n) (fun j =>
    Nat.pair (Nat.pair (bPos j) (bNeg j)) (encFun (4 * m) (fun t => Nat.pair (cPos j t) (cNeg j t))))
  let satEnc := Nat.pair gEnc (Nat.pair rXEnc (Nat.pair rYEnc (Nat.pair D varsEnc)))
  let mkCert (n' idx : ℕ) : ℕ :=
    if h : n' < n ∧ CombValid m n' k (getAt (idxToG k n' idx))
        (getAt (idxToRX k m n' idx)) (getAt (idxToRY k m n' idx)) then
      let E' := 2 * m + 2 * n'
      have hg' : ∀ i < n', getAt (idxToG k n' idx) i < k := fun i hi => by
        rw [idxToG, getAt_encFun hi]; exact Nat.mod_lt _ hk
      have hX' : ∀ u < E', getAt (idxToRX k m n' idx) u < E' := fun u hu => by
        rw [idxToRX, getAt_encFun hu]; exact Nat.mod_lt _ (by omega)
      have hY' : ∀ u < E', getAt (idxToRY k m n' idx) u < E' := fun u hu => by
        rw [idxToRY, getAt_encFun hu]; exact Nat.mod_lt _ (by omega)
      let ex := hUnsat n' h.1 _ _ _ hg' hX' hY' h.2
      let y := Classical.choose ex
      let z := Classical.choose (Classical.choose_spec ex)
      let yEnc := encFun (2 * E' * E') (fun s =>
        let ax := s / (E' * E')
        let u := (s % (E' * E')) / E'
        let w := s % E'
        Nat.pair (y ax u w).toNat (-y ax u w).toNat)
      let zEnc := encFun (2 * E' * E') (fun s =>
        let ax := s / (E' * E')
        let u := (s % (E' * E')) / E'
        let w := s % E'
        z ax u w)
      Nat.pair yEnc zEnc
    else 0
  let unsatEnc := encFun n (fun n' => encFun (totalArr k m n') (fun idx => mkCert n' idx))
  let code := Nat.pair n (Nat.pair satEnc unsatEnc)
  refine ⟨code, ?_⟩
  have hcodeN : codeN code = n := by simp [code, codeN, Nat.unpair_pair]
  have hcodeSat : codeSat code = satEnc := by simp [code, codeSat, Nat.unpair_pair]
  have hcodeUnsat : codeUnsat code = unsatEnc := by simp [code, codeUnsat, Nat.unpair_pair]
  have hsatG : satG satEnc = gEnc := by simp [satEnc, satG, Nat.unpair_pair]
  have hsatRX : satRX satEnc = rXEnc := by simp [satEnc, satRX, Nat.unpair_pair]
  have hsatRY : satRY satEnc = rYEnc := by simp [satEnc, satRY, Nat.unpair_pair]
  have hsatD : satD satEnc = D := by simp [satEnc, satD, Nat.unpair_pair]
  have hsatVars : satVars satEnc = varsEnc := by simp [satEnc, satVars, Nat.unpair_pair]
  generalize hbits_def : evalQueryBits cs (makeQueries (Nat.pair k (Nat.pair m code))) = bits
  have hbits_at : ∀ pos < totalQueries k m n,
      getAt bits pos = if evalLin cs (queryAt k m code pos) ≤ 0 then 1 else 0 := by
    intro pos hpos
    rw [← hbits_def]
    unfold makeQueries
    simp only [Nat.unpair_pair, hcodeN]
    exact getAt_evalQueryBits_encFun cs (totalQueries k m n) (fun p => queryAt k m code p) hpos
  let vReal (j : ℕ) : ℝ :=
    (((bPos j : ℝ) - (bNeg j : ℝ)) +
      ∑ t ∈ Finset.range (4 * m), ((cPos j t : ℝ) - (cNeg j t : ℝ)) * cs.getD t 0) / ((D : ℝ) + 1)
  let vDec (j : ℕ) : ℝ := evalAff cs (Nat.pair D (trimLin (4 * m) (getAt varsEnc j)))
  have hv_agree : ∀ j < 3 * n, vDec j = vReal j := by
    intro j hj
    dsimp only [vDec, vReal, evalAff]
    rw [Nat.unpair_pair]
    apply congrArg (· / ((D : ℝ) + 1))
    have hget : getAt varsEnc j =
        Nat.pair (Nat.pair (bPos j) (bNeg j)) (encFun (4 * m) (fun t => Nat.pair (cPos j t) (cNeg j t))) :=
      getAt_encFun hj
    rw [hget, evalLin_trimLin cs (4 * m) hcs, Nat.unpair_pair, Nat.unpair_pair]
    apply congrArg (((bPos j : ℝ) - (bNeg j : ℝ)) + ·)
    refine Finset.sum_congr rfl (fun t ht => ?_)
    rw [getAt_encFun (Finset.mem_range.mp ht), Nat.unpair_pair]
  have hendpt_agree : ∀ ax < 2, ∀ u < E, endptVal rs n vDec ax u = endptVal rs n vReal ax u := by
    intro ax hax u hu
    unfold endptVal
    dsimp only
    by_cases hlt : u < 2 * rs.length
    · rw [if_pos hlt, if_pos hlt]
    · rw [if_neg hlt, if_neg hlt]
      have hi : (u - 2 * rs.length) / 2 < n := by omega
      have h0 : 3 * ((u - 2 * rs.length) / 2) < 3 * n := by omega
      have h1 : 3 * ((u - 2 * rs.length) / 2) + 1 < 3 * n := by omega
      have h2 : 3 * ((u - 2 * rs.length) / 2) + 2 < 3 * n := by omega
      by_cases hax0 : ax = 0 <;> by_cases hmod : (u - 2 * rs.length) % 2 = 0
      · rw [if_pos hax0, if_pos hax0, if_pos hmod, if_pos hmod]; exact hv_agree _ h0
      · rw [if_pos hax0, if_pos hax0, if_neg hmod, if_neg hmod, hv_agree _ h0, hv_agree _ h2]
      · rw [if_neg hax0, if_neg hax0, if_pos hmod, if_pos hmod]; exact hv_agree _ h1
      · rw [if_neg hax0, if_neg hax0, if_neg hmod, if_neg hmod, hv_agree _ h1, hv_agree _ h2]
  have hDpos : (0 : ℝ) < (D : ℝ) + 1 := Nat.cast_add_one_pos _
  have hbit_sat : ∀ ax < 2, ∀ u < E, ∀ w < E,
      getAt bits ((ax * E + u) * E + w) =
        if endptVal rs n vReal ax u ≤ endptVal rs n vReal ax w then 1 else 0 := by
    intro ax hax u hu w hw
    have hq := queryAt_sat k m code ax u w hax (by simpa [hcodeN] using hu) (by simpa [hcodeN] using hw)
    rw [hcodeN] at hq
    rw [hbits_at _ hq.1, hq.2, hcodeSat, hsatD, hsatVars]
    have hev := evalLin_satQuery rs n D varsEnc ax u w
    change (if evalLin cs (linSub (4 * m) (endptForm m D varsEnc ax u) (endptForm m D varsEnc ax w)) ≤ 0
      then 1 else 0) = _
    rw [hev, hendpt_agree ax hax u hu, hendpt_agree ax hax w hw]
    have hiff : ((D : ℝ) + 1) * (endptVal rs n vReal ax u - endptVal rs n vReal ax w) ≤ 0 ↔
        endptVal rs n vReal ax u ≤ endptVal rs n vReal ax w :=
      ⟨fun h => sub_nonpos.mp (nonpos_of_mul_nonpos_right h hDpos),
       fun h => mul_nonpos_of_nonneg_of_nonpos hDpos.le (sub_nonpos.mpr h)⟩
    by_cases h : endptVal rs n vReal ax u ≤ endptVal rs n vReal ax w
    · rw [if_pos (hiff.mpr h), if_pos h]
    · rw [if_neg (fun h' => h (hiff.mp h')), if_neg h]
  rw [verifyCert_eq_one_iff]
  dsimp only
  rw [hcodeN, hcodeSat, hcodeUnsat, hsatG, hsatRX, hsatRY]
  refine ⟨hk, ?_, ?_, ?_⟩
  · exact (combValidPacked_eq_one m n k gEnc rXEnc rYEnc).mpr
      (combValid_congr m n k (getAt gEnc) g (getAt rXEnc) rX (getAt rYEnc) rY
        (fun i hi => getAt_encFun hi) (fun u hu => getAt_encFun hu) (fun u hu => getAt_encFun hu) hComb)
  · intro ax hax u hu w hw
    have hrEq : ∀ x < E, bIf (bEq ax 0) (getAt rXEnc x) (getAt rYEnc x) =
        if ax = 0 then rX x else rY x := by
      intro x hx
      rw [getAt_encFun hx, getAt_encFun hx]
      by_cases h0 : ax = 0
      · simp [h0, bEq, bIf]
      · have : bEq ax 0 = 0 := by unfold bEq; omega
        simp [h0, this, bIf]
    rw [hrEq u hu, hrEq w hw, hbit_sat ax hax u hu w hw, hbit_sat ax hax w hw u hu]
    rcases hOrd with ⟨oXeq, oXlt, oYeq, oYlt⟩
    constructor
    · intro heq
      have hveq : endptVal rs n vReal ax u = endptVal rs n vReal ax w := by
        by_cases h0 : ax = 0
        · subst h0; simp only [↓reduceIte] at heq; exact oXeq u hu w hw heq
        · have h1 : ax = 1 := by omega
          subst h1; simp only [one_ne_zero, ↓reduceIte] at heq; exact oYeq u hu w hw heq
      simp [hveq]
    · intro hlt
      have hvlt : endptVal rs n vReal ax u < endptVal rs n vReal ax w := by
        by_cases h0 : ax = 0
        · subst h0; simp only [↓reduceIte] at hlt; exact oXlt u hu w hw hlt
        · have h1 : ax = 1 := by omega
          subst h1; simp only [one_ne_zero, ↓reduceIte] at hlt; exact oYlt u hu w hw hlt
      have hnot : ¬ (endptVal rs n vReal ax w ≤ endptVal rs n vReal ax u) := by linarith
      simp [hnot]
  · intro n' hn' idx hidx hcomb1
    have hComb' : CombValid m n' k (getAt (idxToG k n' idx)) (getAt (idxToRX k m n' idx)) (getAt (idxToRY k m n' idx)) :=
      (combValidPacked_eq_one _ _ _ _ _ _).mp hcomb1
    have hcert_eq : getAt (getAt unsatEnc n') idx = mkCert n' idx := by
      dsimp only [unsatEnc]
      rw [getAt_encFun hn', getAt_encFun hidx]
    have hq0 := queryAt_unsat k m code n' idx 0 (by simpa [hcodeN] using hn') hidx (by omega)
    have hq1 := queryAt_unsat k m code n' idx 1 (by simpa [hcodeN] using hn') hidx (by omega)
    rw [hcodeN, hcodeUnsat] at hq0 hq1
    have hbp : getAt bits (unsatOffset k m n n' + 2 * idx) =
        if evalLin cs (motzkinRHSForm m n' (mkCert n' idx) 0) ≤ 0 then 1 else 0 := by
      have h0 := hbits_at (unsatOffset k m n n' + 2 * idx + 0) hq0.1
      rw [hq0.2, hcert_eq] at h0
      simpa only [add_zero] using h0
    have hbn : getAt bits (unsatOffset k m n n' + 2 * idx + 1) =
        if evalLin cs (motzkinRHSForm m n' (mkCert n' idx) 1) ≤ 0 then 1 else 0 := by
      have h1 := hbits_at (unsatOffset k m n n' + 2 * idx + 1) hq1.1
      rw [hq1.2, hcert_eq] at h1
      exact h1
    rw [hcert_eq, hbp, hbn]
    let E' := 2 * m + 2 * n'
    have hg' : ∀ i < n', getAt (idxToG k n' idx) i < k := fun i hi => by
      rw [idxToG, getAt_encFun hi]; exact Nat.mod_lt _ hk
    have hX' : ∀ u < E', getAt (idxToRX k m n' idx) u < E' := fun u hu => by
      rw [idxToRX, getAt_encFun hu]; exact Nat.mod_lt _ (by omega)
    have hY' : ∀ u < E', getAt (idxToRY k m n' idx) u < E' := fun u hu => by
      rw [idxToRY, getAt_encFun hu]; exact Nat.mod_lt _ (by omega)
    let ex := hUnsat n' hn' _ _ _ hg' hX' hY' hComb'
    let y0 := Classical.choose ex
    let z0 := Classical.choose (Classical.choose_spec ex)
    have hvalid0 : ValidMotzkinCert rs n' (getAt (idxToRX k m n' idx)) (getAt (idxToRY k m n' idx)) y0 z0 :=
      Classical.choose_spec (Classical.choose_spec ex)
    have hmk : mkCert n' idx = Nat.pair
        (encFun (2 * E' * E') (fun s => Nat.pair (y0 (s / (E' * E')) ((s % (E' * E')) / E') (s % E')).toNat
          (-y0 (s / (E' * E')) ((s % (E' * E')) / E') (s % E')).toNat))
        (encFun (2 * E' * E') (fun s => z0 (s / (E' * E')) ((s % (E' * E')) / E') (s % E'))) := by
      dsimp only [mkCert]
      rw [dif_pos ⟨hn', hComb'⟩]
    rw [hmk]
    exact motzkinCheck_of_valid_encoded rs n' (idxToRX k m n' idx) (idxToRY k m n' idx) y0 z0 hvalid0

end Mo138136.Part3

theorem OMA.solution : type_of% @OMA.S_mo_138136.main := by
  obtain ⟨prog, hprog⟩ := Mo138136.Part1.exists_prog_of_primrec_checker
    Mo138136.Part3.makeQueries Mo138136.Part3.natPrimrec_makeQueries
    Mo138136.Part3.verifyCert Mo138136.Part3.natPrimrec_verifyCert
    Mo138136.Part3.extractOutput Mo138136.Part3.natPrimrec_extractOutput
    Mo138136.Part3.makeQueries_coeffLen Mo138136.Part3.extractOutput_coeffLen
  refine ⟨prog, fun rs k hP hk => ?_⟩
  obtain ⟨nOpt, g, rX, rY, D, bPos, bNeg, cPos, cNeg, _, _, _, _, hComb, hOrd, hUnsat⟩ :=
    Mo138136.Part2.exists_optimal_aff_and_motzkin rs k hP hk
  have hex : ∃ code : ℕ,
      Mo138136.Part3.verifyCert (Nat.pair k (Nat.pair rs.length (Nat.pair code
        (Mo138136.Part1.evalQueryBits (Mo138136.Part2.rectCoords rs)
          (Mo138136.Part3.makeQueries (Nat.pair k (Nat.pair rs.length code))))))) = 1 :=
    Mo138136.Part3.verifyCert_complete rs k hk nOpt g rX rY D bPos bNeg cPos cNeg hComb hOrd hUnsat
  obtain ⟨code, fuel, hok, hrun⟩ := hprog rs k hex
  have hsound := Mo138136.Part3.verifyCert_sound rs k code hok
  set ts := (Mo138136.Part1.decList
    (Mo138136.Part3.extractOutput (Nat.pair k (Nat.pair rs.length code)))).map
      (Mo138136.Part1.decTile (Mo138136.Part2.rectCoords rs))
  have hts_eq : ts = Mo138136.Part2.tilesFromVec (Mo138136.Part3.codeN code)
      (Mo138136.Part3.getAt (Mo138136.Part3.satG (Mo138136.Part3.codeSat code)))
      (fun j => Mo138136.Part1.evalAff (Mo138136.Part2.rectCoords rs)
        (Nat.pair (Mo138136.Part3.satD (Mo138136.Part3.codeSat code))
          (Mo138136.Part3.trimLin (4 * rs.length)
            (Mo138136.Part3.getAt (Mo138136.Part3.satVars (Mo138136.Part3.codeSat code)) j)))) :=
    Mo138136.Part3.tilesFromExtractOutput rs k code
  have hcov : OMA.S_mo_138136.Covers rs k ts := by
    rw [hts_eq]
    exact Mo138136.Part2.covers_of_combValid_and_order rs k (Mo138136.Part3.codeN code)
      hP.1 _ _ _ _ hsound.1 hsound.2.1
  have hlen : ts.length = Mo138136.Part3.codeN code := by
    rw [hts_eq]
    simp [Mo138136.Part2.tilesFromVec]
  refine ⟨ts, fuel, hrun, hcov, ⟨⟨ts, hcov, rfl⟩, ?_⟩⟩
  rintro n' ⟨us, hcov', hlen'⟩
  by_contra hlt
  have hlt' : n' < Mo138136.Part3.codeN code := by omega
  exact Mo138136.Part2.not_covers_of_motzkin_all rs k n' hP.1 (hsound.2.2 n' hlt') ⟨us, hcov', hlen'⟩
