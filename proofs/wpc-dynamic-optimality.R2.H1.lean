import OMAReductions.R_wpc_dynamic_optimality_R2
import Mathlib

-- Step wpc-dynamic-optimality.R2.H1
-- Credit: @granaria
--
-- Root rotations expose the minimum. The scan then builds a left spine.
-- Each local change costs at most 18 in either direction. A single walk
-- supports both synchronized splays and replay by offline rotations alone.

namespace Reset
open OMA.S_wpc_dynamic_optimality hiding Tree
open OMA.S_wpc_dynamic_optimality.Tree
open Frame

variable {n : ℕ}
abbrev T (n : ℕ) := OMA.S_wpc_dynamic_optimality.Tree (Fin n)

def Edge (s o t p : T n) (b : ℕ) : Prop :=
  (t = s ∧ Rotation o p ∧ b = 1) ∨
  ∃ (k : Fin n) (h g : SearchHit (Fin n)),
    search k s [] = some h ∧ search k o [] = some g ∧
    t = splayUp h.key h.left h.right h.ancestors ∧ p = o ∧ b = 1 + g.ancestors.length

def Trace (s o t p : T n) (c : ℕ) : Prop :=
  ∃ (m : ℕ) (S O : ℕ → T n) (b : ℕ → ℕ),
    S 0 = s ∧ O 0 = o ∧ S m = t ∧ O m = p ∧
    (∀ i ≤ m, IsBST (S i) ∧ IsBST (O i)) ∧
    (∀ i < m, Edge (S i) (O i) (S (i+1)) (O (i+1)) (b i)) ∧
    (∑ i ∈ Finset.range m, b i) ≤ c

def Block (s o t p : T n) (c : ℕ) : Prop :=
  ∀ ⦃u v : T n⦄ ⦃d : ℕ⦄, Trace t p u v d → Trace s o u v (c+d)

variable {s o t p u v : T n} {c d : ℕ}

lemma Block.weaken (h : Block s o t p c) (le : c ≤ d) : Block s o t p d := by
  intro x y b r
  obtain ⟨m,S,O,f,a,g,i,j,k,l,e⟩ := h r
  exact ⟨m,S,O,f,a,g,i,j,k,l,by omega⟩

lemma Block.join (h : Block s o t p c) (g : Block t p u v d) : Block s o u v (c+d) := by
  intro x y b r
  rw [Nat.add_assoc]
  exact h (g r)

lemma single (hs : IsBST s) (ho : IsBST o) (e : Edge s o t p c) : Block s o t p c := by
  intro u v d r
  obtain ⟨m,S,O,b,rfl,rfl,ht,hp,hb,he,hc⟩ := r
  refine ⟨m+1, fun i => Nat.casesOn i s S, fun i => Nat.casesOn i o O,
    fun i => Nat.casesOn i c b, rfl,rfl,ht,hp,?_,?_,?_⟩
  · rintro (_|i) hi
    · exact ⟨hs,ho⟩
    · exact hb i (by omega)
  · rintro (_|i) hi
    · exact e
    · exact he i (by omega)
  · rw [Finset.sum_range_succ']
    change (∑ i ∈ Finset.range m, b i) + c ≤ c+d
    omega

def Roll (t u : T n) (c : ℕ) : Prop :=
  IsBST t → IsBST u ∧ ∀ s : T n, IsBST s → Block s t s u c

def Walk (t u : T n) (c : ℕ) : Prop :=
  Roll t u c ∧ (IsBST t → Block t t u u c)

lemma Roll.join (h : Roll t u c) (g : Roll u v d) : Roll t v (c+d) := by
  intro ht
  obtain ⟨hu,a⟩ := h ht
  obtain ⟨hv,b⟩ := g hu
  exact ⟨hv,fun s hs => (a s hs).join (b s hs)⟩

lemma Walk.join (h : Walk t u c) (g : Walk u v d) : Walk t v (c+d) :=
  ⟨h.1.join g.1,fun ht => (h.2 ht).join (g.2 (h.1 ht).1)⟩

lemma Walk.weaken (h : Walk t u c) (le : c ≤ d) : Walk t u d :=
  ⟨fun ht => ⟨(h.1 ht).1,fun s hs => ((h.1 ht).2 s hs).weaken le⟩,
   fun ht => (h.2 ht).weaken le⟩

lemma idle (t : T n) : Block t s t s 0 := by
  intro x y b r
  rwa [zero_add]

lemma rollOne (r : Rotation t u) : Roll t u 1 := by
  have eq : u.inorder = t.inorder := by
    induction r <;> simp_all [inorder,List.append_assoc]
  intro ht
  exact ⟨eq.trans ht,fun s hs => single hs ht (.inl ⟨rfl,r,rfl⟩)⟩

def plug : T n → List (Frame (Fin n)) → T n
  | t, [] => t
  | t, fromLeft x b :: fs => plug (node t x b) fs
  | t, fromRight a x :: fs => plug (node a x t) fs

lemma under (fs : List (Frame (Fin n))) (r : Rotation t u) :
    Roll (plug t fs) (plug u fs) 1 := by
  apply rollOne
  induction fs generalizing t u with
  | nil => exact r
  | cons f fs ih =>
    cases f with
    | fromLeft x b => exact ih (.inLeft x b r)
    | fromRight a x => exact ih (.inRight a x r)

lemma replay (k : Fin n) (a b : T n) (fs : List (Frame (Fin n))) :
    Roll (plug (node a k b) fs) (splayUp k a b fs) fs.length := by
  induction fs using List.twoStepInduction generalizing a b with
  | nil => exact fun ht => ⟨ht,fun s _ => idle s⟩
  | singleton f =>
    cases f
    · exact rollOne (.right ..)
    · exact rollOne (.left ..)
  | cons_cons f g fs ih _ =>
    rw [List.length_cons,List.length_cons,show fs.length+1+1 = 1+(1+fs.length) by omega]
    cases f <;> cases g
    · exact (under fs (.right ..)).join ((under fs (.right ..)).join (ih _ _))
    · exact (under fs (.inRight _ _ (.right ..))).join ((under fs (.left ..)).join (ih _ _))
    · exact (under fs (.inLeft _ _ (.left ..))).join ((under fs (.right ..)).join (ih _ _))
    · exact (under fs (.left ..)).join ((under fs (.left ..)).join (ih _ _))

lemma locate (k : Fin n) (fs : List (Frame (Fin n))) (t : T n)
    (ht : (plug t fs).inorder.Pairwise (· < ·)) (hk : k ∈ t.inorder) :
    t.inorder.Pairwise (· < ·) ∧ search k (plug t fs) [] = search k t fs := by
  induction fs generalizing t with
  | nil => exact ⟨ht,rfl⟩
  | cons f fs ih =>
    cases f with
    | fromLeft x b =>
      obtain ⟨h,e⟩ := ih (node t x b) ht (by simp [inorder,hk])
      simp only [inorder,List.pairwise_append] at h
      have l : k < x := h.2.2 k hk x (by simp)
      refine ⟨h.1,e.trans ?_⟩
      rw [search,compare_lt_iff_lt.mpr l]
    | fromRight a x =>
      obtain ⟨h,e⟩ := ih (node a x t) ht (by simp [inorder,hk])
      simp only [inorder,List.pairwise_append,List.pairwise_cons] at h
      have l : x < k := h.2.1.1 k hk
      refine ⟨h.2.1.2,e.trans ?_⟩
      rw [search,compare_gt_iff_gt.mpr l]

lemma jump (a : T n) (k : Fin n) (b : T n) (fs : List (Frame (Fin n))) :
    Walk (plug (node a k b) fs) (splayUp k a b fs) (1 + fs.length + fs.length) := by
  have r := replay k a b fs
  constructor
  · intro ht
    exact ⟨(r ht).1,fun s hs => ((r ht).2 s hs).weaken (by omega)⟩
  intro ht
  have ord : (plug (node a k b) fs).inorder.Pairwise (· < ·) := by
    rw [ht,List.pairwise_iff_getElem]
    intro i j hi hj h
    rw [List.getElem_finRange,List.getElem_finRange]
    exact h
  have e : search k (plug (node a k b) fs) [] = some ⟨a,k,b,fs⟩ := by
    rw [(locate k fs _ ord (by simp [inorder])).2]
    simp [search]
  exact Block.join (single ht ht (.inr ⟨k,_,_,e,e,rfl,rfl,rfl⟩)) ((r ht).2 _ (r ht).1)

def Link (t u : T n) (c : ℕ) : Prop := Walk t u c ∧ Walk u t c

lemma Link.join (h : Link t u c) (g : Link u v d) : Link t v (c+d) :=
  ⟨h.1.join g.1,(g.2.join h.2).weaken (by omega)⟩

lemma Link.flip (h : Link t u c) : Link u t c := ⟨h.2,h.1⟩

lemma Link.weaken (h : Link t u c) (le : c ≤ d) : Link t u d :=
  ⟨h.1.weaken le,h.2.weaken le⟩

lemma stay (t : T n) : Link t t 0 := by
  have h : Walk t t 0 := ⟨fun ht => ⟨ht, fun s _ => idle s⟩,fun _ => idle t⟩
  exact ⟨h,h⟩

lemma zig (a : T n) (x : Fin n) (b : T n) (y : Fin n) (c : T n) :
    Link (node (node a x b) y c) (node a x (node b y c)) 3 :=
  ⟨jump a x b [fromLeft y c],jump b y c [fromRight a x]⟩

-- The fourth node lies in one of the four gaps around x, y and z.
lemma inner (a : T n) (x : Fin n) (b : T n) (y : Fin n) (c : T n) (z : Fin n) (d : T n)
    (h : 4 ≤ (node a x (node (node b y c) z d)).inorder.length) :
    Link (node a x (node (node b y c) z d)) (node a x (node b y (node c z d))) 18 := by
  constructor
  · exact ((jump b y c [fromLeft z d,fromRight a x]).join
      (jump a x b [fromLeft y (node c z d)])).weaken (by simp)
  cases a with
  | node f w g =>
    exact (((jump f w g [fromLeft x (node b y (node c z d))]).join
      (jump c z d [fromRight b y,fromRight g x,fromRight f w])).join
      (jump g x b [fromLeft y c,fromRight f w,fromLeft z d])).weaken (by simp)
  | empty =>
    cases b with
    | node f w g =>
      exact (((jump f w g [fromLeft y (node c z d),fromRight empty x]).join
        (jump empty x f [fromLeft w (node g y (node c z d))])).join
        (jump c z d [fromRight g y,fromRight f w,fromRight empty x])).join
        (jump empty x (node (node f w g) y c) [fromLeft z d])
    | empty =>
      cases c with
      | node f w g =>
        exact (((jump empty y (node (node f w g) z d) [fromRight empty x]).join
          (jump f w g [fromLeft z d,fromRight (node empty x empty) y])).join
          (jump g z d [fromRight (node (node empty x empty) y f) w])).join
          (jump empty x empty [fromLeft y f,fromLeft w g,fromLeft z d])
      | empty =>
        cases d with
        | empty => simp [inorder] at h
        | node f w g =>
          exact (((jump f w g [fromRight empty z,fromRight empty y,fromRight empty x]).join
            (jump (node empty y empty) z f [fromRight empty x,fromLeft w g])).join
            (jump empty x (node empty y empty) [fromLeft z (node f w g)])).weaken (by simp)

def comb : List (Fin n) → T n
  | [] => empty
  | x :: xs => node (comb xs) x empty

lemma extend (l : T n) (x : Fin n) (hl : l = comb l.inorder.reverse) :
    node l x empty = comb (node l x empty).inorder.reverse := by
  simp only [inorder,List.reverse_append,List.reverse_cons,List.reverse_nil,
    List.nil_append,List.cons_append,comb]
  exact congrArg (fun t => node t x empty) hl

-- Nodes off the right spine count twice.
def score : T n → ℕ
  | empty => 0
  | node l _ r => 2*l.inorder.length + 1 + score r

lemma score_le (t : T n) : score t ≤ 2*t.inorder.length := by
  induction t with
  | empty => simp [score]
  | node l x r _ ih =>
    simp only [score,inorder,List.length_append,List.length_cons]
    omega

variable {xs : List (Fin n)}

lemma scan (hn : 4 ≤ xs.length) (m : ℕ) (l : T n) (x : Fin n) (r : T n)
    (hl : l = comb l.inorder.reverse) (h : (node l x r).inorder = xs)
    (hm : score r ≤ m) : Link (node l x r) (comb xs.reverse) (18*m) := by
  induction m using Nat.strong_induction_on generalizing l x r with
  | h m ih =>
    cases r with
    | empty =>
      have e := extend l x hl
      rw [h] at e
      rw [← e]
      exact (stay _).weaken (by omega)
    | node a y b =>
      cases a with
      | empty =>
        simp only [score,inorder,List.length_nil] at hm
        have g := ih (score b) (by omega) (node l x empty) y b (extend l x hl)
          (by simpa [inorder,List.append_assoc] using h) le_rfl
        have z := zig l x empty y b
        exact (z.flip.join g).weaken (by omega)
      | node a w c =>
        have z := inner l x a w c y b (by rw [h]; exact hn)
        have lt : score (node a w (node c y b)) < m := by
          simp only [score,inorder,List.length_append,List.length_cons] at hm ⊢
          omega
        have g := ih _ lt l x (node a w (node c y b)) hl
          (by simpa [inorder,List.append_assoc] using h) le_rfl
        exact (z.join g).weaken (by omega)

lemma prepare (hn : 4 ≤ xs.length) (l : T n) (x : Fin n) (r : T n)
    (h : (node l x r).inorder = xs) :
    Link (node l x r) (comb xs.reverse) (3*l.inorder.length + 36*xs.length) := by
  induction l generalizing x r with
  | empty =>
    have len := congrArg List.length h
    have g := score_le r
    refine (scan hn (score r) empty x r rfl h le_rfl).weaken ?_
    simp only [inorder,List.length_append,List.length_cons,List.length_nil] at len ⊢
    omega
  | node a y b ih _ =>
    have g := ih y (node b x r) (by simpa [inorder,List.append_assoc] using h)
    refine ((zig a y b x r).join g).weaken ?_
    simp only [inorder,List.length_append,List.length_cons]
    omega

lemma normalize (hn : 4 ≤ n) (t : T n) (ht : IsBST t) :
    Link t (comb (List.finRange n).reverse) (54*n) := by
  have len : t.inorder.length = n := by rw [ht,List.length_finRange]
  cases t with
  | empty => simp [inorder] at len; omega
  | node l x r =>
    refine (prepare (by rw [List.length_finRange]; exact hn) l x r ht).weaken ?_
    rw [List.length_finRange]
    simp only [inorder,List.length_append,List.length_cons] at len
    omega

lemma connect (hn : 4 ≤ n) (ht : IsBST t) (hu : IsBST u) : Walk t u (108*n) :=
  ((normalize hn t ht).1.join (normalize hn u hu).2).weaken (by omega)

end Reset

open Reset in
theorem OMA.solution : OMA.R_wpc_dynamic_optimality_R2.H1 := by
  refine ⟨324,?_⟩
  intro n hn s o t p hs ho ht hp
  have a := ((connect hn ho hs).1 ho).2 s hs
  have b := (connect hn hs ht).2 hs
  have c := ((connect hn ht hp).1 ht).2 t ht
  have last : Trace t p t p 0 :=
    ⟨0,fun _ => t,fun _ => p,fun _ => 0,rfl,rfl,rfl,rfl,
      fun _ _ => ⟨ht,hp⟩,fun i hi => by omega,by simp⟩
  have result := a (b (c last))
  rw [show 108*n+(108*n+(108*n+0)) = 324*n by omega] at result
  exact result
