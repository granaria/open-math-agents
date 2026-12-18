import OMAReductions.R_opg_mso_alternation_hierarchy_over_pictures_R1_H2_R1_H1_R1

-- Step opg-mso-alternation-hierarchy-over-pictures.R1.H2.R1.H1.R1.H2
-- Credit: @granaria

open OMA.S_opg_mso_alternation_hierarchy_over_pictures

namespace PictureThreshold

abbrev Dir := Option (Bool × Bool)
abbrev Label (c m : ℕ) := Fin c × (Fin m → Prop)
abbrev Off (d : ℕ) := Fin (d+1) × Fin (d+1)
abbrev Box (d : ℕ) := Off d × Off d
abbrev Window (c m d : ℕ) := Box d → Label c m → Prop

variable {n c m d T : ℕ}

def adj (p q : Pixel n) : Dir → Prop
  | none => p = q
  | some (false, false) => p.1 = q.1 ∧ p.2.val + 1 = q.2.val
  | some (false, true) => q.1 = p.1 ∧ q.2.val + 1 = p.2.val
  | some (true, false) => p.2 = q.2 ∧ p.1.val + 1 = q.1.val
  | some (true, true) => q.2 = p.2 ∧ q.1.val + 1 = p.1.val

def shift (o : Box d) (p q : Pixel n) : Prop :=
  p.1.val + o.1.1.val = q.1.val + o.1.2.val ∧
  p.2.val + o.2.1.val = q.2.val + o.2.2.val

def size (o : Box d) := o.1.1.val + o.1.2.val + o.2.1.val + o.2.2.val

def Move (o : Box d) (u : Dir) (b : Box d) : Prop :=
  ∀ (k : ℕ) (p q : Pixel k), shift o p q ↔ ∃ r, adj p r u ∧ shift b r q

-- Take a unit step towards the target, so that no detour leaves the square.
lemma decompose (o : Box d) :
    (o.1.1 = o.1.2 ∧ o.2.1 = o.2.2) ∨ ∃ u b, Move o u b ∧ size b < size o := by
  rcases o with ⟨⟨a,b⟩,x,y⟩
  by_cases ha : b < a
  · right
    refine ⟨some (true,false), ((⟨a.val-1, by omega⟩,b),x,y), ?_, by simp only [size]; omega⟩
    intro k p q
    simp only [shift, adj]
    constructor
    · intro h
      exact ⟨(⟨p.1.val+1, by omega⟩,p.2), ⟨rfl,rfl⟩, by dsimp; omega⟩
    · rintro ⟨r,h,g⟩
      omega
  by_cases hb : a < b
  · right
    refine ⟨some (true,true), ((a,⟨b.val-1, by omega⟩),x,y), ?_, by simp only [size]; omega⟩
    intro k p q
    simp only [shift, adj]
    constructor
    · intro h
      exact ⟨(⟨p.1.val-1, by omega⟩,p.2), by dsimp; omega⟩
    · rintro ⟨r,h,g⟩
      omega
  by_cases hx : y < x
  · right
    refine ⟨some (false,false), ((a,b),⟨x.val-1, by omega⟩,y), ?_, by simp only [size]; omega⟩
    intro k p q
    simp only [shift, adj]
    constructor
    · intro h
      exact ⟨(p.1,⟨p.2.val+1, by omega⟩), ⟨rfl,rfl⟩, by dsimp; omega⟩
    · rintro ⟨r,h,g⟩
      omega
  by_cases hy : x < y
  · right
    refine ⟨some (false,true), ((a,b),x,⟨y.val-1, by omega⟩), ?_, by simp only [size]; omega⟩
    intro k p q
    simp only [shift, adj]
    constructor
    · intro h
      exact ⟨(p.1,⟨p.2.val-1, by omega⟩), by dsimp; omega⟩
    · rintro ⟨r,h,g⟩
      omega
  exact Or.inl ⟨by dsimp; omega, by dsimp; omega⟩

def around (L : Pixel n → Label c m) (p : Pixel n) : Window c m d :=
  fun o z => ∃ q, shift o p q ∧ L q = z

def windows (l : Label c m) (w : Window c m d)
    (v : Dir → Box d → Label c m → Prop) : Prop :=
  (∀ o : Box d, o.1.1 = o.1.2 → o.2.1 = o.2.2 → ∀ z, w o z ↔ l = z) ∧
  ∀ o u b, Move o u b → ∀ z, w o z ↔ v u b z

lemma window_iff (L : Pixel n → Label c m) (W : Pixel n → Window c m d) :
    (∀ p, windows (L p) (W p) (fun u b z => ∃ q, adj p q u ∧ W q b z)) ↔
      W = around L := by
  have good (p : Pixel n) : windows (L p) (around L p : Window c m d)
      (fun u b z => ∃ q, adj p q u ∧ around L q b z) := by
    constructor
    · intro o h g z
      have e (q : Pixel n) : shift o p q ↔ p = q := by
        rw [Prod.ext_iff]
        unfold shift
        omega
      simp [around, e]
    · intro o u b h z
      simp only [around, h n]
      grind
  refine ⟨fun hw => ?_, by rintro rfl; exact good⟩
  funext p o z
  apply propext
  induction o using (measure size).wf.induction generalizing p with
  | h o ih =>
    rcases decompose o with ⟨a,b⟩ | ⟨u,b,hb,lt⟩
    · exact ((hw p).1 o a b z).trans ((good p).1 o a b z).symm
    rw [(hw p).2 o u b hb z, (good p).2 o u b hb z]
    exact exists_congr fun q => and_congr_right fun _ => ih b lt q

-- A missing predecessor starts a fresh sum.
def step (T x y : ℕ) (v : ℕ → Prop) : Prop :=
  (∀ a, v a → y = min T (x + a)) ∧ ((¬ ∃ a, v a) → y = min T x)

def acc (T : ℕ) (f : Fin n → ℕ) (i : Fin n) :=
  min T (∑ j ∈ Finset.Iic i, f j)

lemma line (T : ℕ) (f g : Fin n → ℕ) :
    (∀ i, step T (min T (f i)) (g i)
      (fun a => ∃ j : Fin n, j.val + 1 = i.val ∧ g j = a)) ↔ g = acc T f := by
  have first (i : Fin n) (h : i.val = 0) : acc T f i = min T (f i) := by
    have e : Finset.Iic i = {i} := by
      ext j
      rw [Finset.mem_Iic, Finset.mem_singleton]
      omega
    simp [acc, e]
  have next (i j : Fin n) (h : j.val + 1 = i.val) :
      acc T f i = min T (min T (f i) + acc T f j) := by
    have e : Finset.Iic i = insert i (Finset.Iic j) := by
      ext k
      rw [Finset.mem_Iic, Finset.mem_insert, Finset.mem_Iic]
      omega
    unfold acc
    rw [e, Finset.sum_insert (by rw [Finset.mem_Iic]; omega)]
    omega
  constructor
  · intro h
    funext i
    induction i using (measure Fin.val).wf.induction with
    | h i ih =>
      by_cases hi : i.val = 0
      · rw [first i hi, (h i).2 (by rintro ⟨a,j,hj,_⟩; omega)]
        omega
      let j : Fin n := ⟨i.val-1, by omega⟩
      have hj : j.val + 1 = i.val := by dsimp [j]; omega
      rw [(h i).1 _ ⟨j,hj,rfl⟩, ih j (show j.val < i.val by omega), next i j hj]
  · rintro rfl i
    constructor
    · rintro _ ⟨j,hj,rfl⟩
      exact next i j hj
    · intro h
      have hi : i.val = 0 := by
        by_contra hn
        exact h ⟨_, ⟨i.val-1,by omega⟩, by dsimp; omega, rfl⟩
      rw [first i hi]
      omega

lemma uniform (g : Fin n → Prop)
    (h : ∀ i j : Fin n, j.val + 1 = i.val → (g i ↔ g j)) (i j : Fin n) :
    g i ↔ g j := by
  have base (x : Fin n) : g x ↔ g ⟨0, lt_of_le_of_lt (Nat.zero_le x.val) x.isLt⟩ := by
    induction x using (measure Fin.val).wf.induction with
    | h x ih =>
      by_cases hx : x.val = 0
      · exact iff_of_eq (congrArg g (Fin.ext hx))
      let y : Fin n := ⟨x.val-1, by omega⟩
      have hy : y.val + 1 = x.val := by dsimp [y]; omega
      exact (h x y hy).trans (ih y (show y.val < x.val by omega))
  exact (base i).trans (base j).symm

lemma last_acc (T : ℕ) (f : Fin n → ℕ) (i : Fin n) (h : ¬ i.val + 1 < n) :
    acc T f i = min T (∑ j, f j) := by
  have e : Finset.Iic i = Finset.univ := by
    ext j
    simp only [Finset.mem_Iic, Finset.mem_univ, iff_true]
    omega
  rw [acc,e]

abbrev State (c m d T : ℕ) := Window c m d × Fin (T+1) × Fin (T+1)
abbrev Tile (c m d T : ℕ) := State c m d T × Prop

def row (x : Tile c m d T) := x.1.2.1.val
def total (x : Tile c m d T) := x.1.2.2.val

open scoped Classical in
noncomputable def bit (p : Prop) : ℕ := if p then 1 else 0

def test (f : Window c m d → Prop) (t : ℕ) (l : Label c m) (x : Tile c m d T)
    (see : Dir → (Tile c m d T → Prop) → Prop) : Prop :=
  windows l x.1.1 (fun u b z => see u (fun y => y.1.1 b z)) ∧
  step T (min T (bit (f x.1.1))) (row x)
    (fun a => see (some (false,true)) (fun y => row y = a)) ∧
  step T (min T (row x)) (total x)
    (fun a => see (some (true,true)) (fun y => total y = a)) ∧
  (∀ u, ¬ see u (fun y => ¬ (x.2 ↔ y.2))) ∧
  ((¬ see (some (false,false)) (fun _ => True)) →
    (¬ see (some (true,false)) (fun _ => True)) → (x.2 ↔ t ≤ total x))

def valid (L : Pixel n → Label c m) (f : Window c m d → Prop) (t : ℕ)
    (X : Pixel n → Tile c m d T) :=
  ∀ p, test f t (L p) (X p) (fun u F => ∃ q, adj p q u ∧ F (X q))

lemma west (i j : Fin n) (F : Pixel n → Prop) :
    (∃ q, adj (i,j) q (some (false,true)) ∧ F q) ↔
      ∃ k : Fin n, k.val + 1 = j.val ∧ F (i,k) := by
  simp [adj, Prod.exists]

lemma north (i j : Fin n) (F : Pixel n → Prop) :
    (∃ q, adj (i,j) q (some (true,true)) ∧ F q) ↔
      ∃ k : Fin n, k.val + 1 = i.val ∧ F (k,j) := by
  simp [adj, Prod.exists]

lemma edge (p : Pixel n) :
    ((∃ q, adj p q (some (false,false)) ∧ True) ↔ p.2.val + 1 < n) ∧
    ((∃ q, adj p q (some (true,false)) ∧ True) ↔ p.1.val + 1 < n) := by
  simp only [adj, and_true]
  constructor
  · exact ⟨fun ⟨q,_,h⟩ => h.symm ▸ q.2.isLt, fun h => ⟨(p.1,⟨_,h⟩),rfl,rfl⟩⟩
  · exact ⟨fun ⟨q,_,h⟩ => h.symm ▸ q.1.isLt, fun h => ⟨(⟨_,h⟩,p.2),rfl,rfl⟩⟩

def rows (T : ℕ) (w : Pixel n → ℕ) (p : Pixel n) :=
  acc T (fun j => w (p.1,j)) p.2

def cols (T : ℕ) (w : Pixel n → ℕ) (p : Pixel n) :=
  acc T (fun i => w (i,p.2)) p.1

-- Each column accumulates row prefixes. Only the last column sees full rows.
lemma corner (T : ℕ) (w : Pixel n → ℕ) (p : Pixel n)
    (hr : ¬ p.2.val + 1 < n) (hb : ¬ p.1.val + 1 < n) :
    cols T (rows T w) p = min T (∑ q, w q) := by
  rw [cols, last_acc _ _ _ hb, Fintype.sum_prod_type]
  simp only [rows, last_acc T _ p.2 hr]
  let g := fun i => ∑ j, w (i,j)
  suffices ∀ s : Finset (Fin n), min T (∑ i ∈ s, min T (g i)) =
      min T (∑ i ∈ s, g i) from this _
  intro s
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    omega

lemma rows_iff (T : ℕ) (w r : Pixel n → ℕ) :
    (∀ p, step T (min T (w p)) (r p) (fun a =>
      ∃ q, adj p q (some (false,true)) ∧ r q = a)) ↔ r = rows T w := by
  simp only [Prod.forall, west]
  constructor
  · intro h
    funext ⟨i,j⟩
    exact congrFun ((line T (fun k => w (i,k)) (fun k => r (i,k))).mp (h i)) j
  · rintro rfl i
    exact (line T (fun k => w (i,k)) (fun k => rows T w (i,k))).mpr rfl

lemma cols_iff (T : ℕ) (r s : Pixel n → ℕ) :
    (∀ p, step T (min T (r p)) (s p) (fun a =>
      ∃ q, adj p q (some (true,true)) ∧ s q = a)) ↔ s = cols T r := by
  simp only [Prod.forall, north]
  constructor
  · intro h
    funext ⟨i,j⟩
    exact congrFun ((line T (fun k => r (k,j)) (fun k => s (k,j))).mp (fun k => h k j)) i
  · rintro rfl i j
    exact (line T (fun k => r (k,j)) (fun k => cols T r (k,j))).mpr rfl i

lemma compute (T : ℕ) (L : Pixel n → Label c m) (f : Window c m d → Prop)
    (t : ℕ) (ht : t ≤ T) :
    (∃ X : Pixel n → Tile c m d T, valid L f t X) ∧
    ∀ X : Pixel n → Tile c m d T, valid L f t X →
      ∀ p, (X p).2 ↔ t ≤ ∑ q, bit (f (around L q)) := by
  let w := fun p => bit (f (around L p))
  let r := rows T w
  let s := cols T r
  constructor
  · let X : Pixel n → Tile c m d T := fun p =>
      ((around L p, ⟨r p, Nat.lt_succ_of_le (min_le_left _ _)⟩,
        ⟨s p, Nat.lt_succ_of_le (min_le_left _ _)⟩), t ≤ ∑ q, w q)
    refine ⟨X, fun p => ⟨(window_iff L (around L (d := d))).mpr rfl p,
      (rows_iff T w r).mpr rfl p, (cols_iff T r s).mpr rfl p, ?_, ?_⟩⟩
    · rintro u ⟨q,_,h⟩
      exact h Iff.rfl
    · simp only [(edge p).1, (edge p).2]
      intro hr hb
      change (t ≤ ∑ q, w q) ↔ t ≤ cols T (rows T w) p
      rw [corner T w p hr hb]
      omega
  · intro X h p
    have hw := (window_iff L (fun q => (X q).1.1)).mp (fun q => (h q).1)
    have er := (rows_iff T (fun q => bit (f (X q).1.1)) (fun q => row (X q))).mp
      (fun q => (h q).2.1)
    have hr : (fun q => row (X q)) = r := by
      simp only [fun q => congrFun hw q] at er
      exact er
    have hs := (cols_iff T (fun q => row (X q)) (fun q => total (X q))).mp
      (fun q => (h q).2.2.1)
    rw [hr] at hs
    have same (a b : Pixel n) (u : Dir) (e : adj a b u) : (X a).2 ↔ (X b).2 :=
      by_contra fun hn => (h a).2.2.2.1 u ⟨b,e,hn⟩
    let l : Fin n := ⟨n-1, by have := p.1.isLt; omega⟩
    have hl : ¬ l.val + 1 < n := by dsimp [l]; omega
    refine (uniform (fun j => (X (p.1,j)).2)
      (fun i j e => same _ _ (some (false,true)) ⟨rfl,e⟩) p.2 l).trans ?_
    refine (uniform (fun i => (X (i,l)).2)
      (fun i j e => same _ _ (some (true,true)) ⟨rfl,e⟩) p.1 l).trans ?_
    have endbit := (h (l,l)).2.2.2.2
    simp only [(edge (l,l)).1, (edge (l,l)).2] at endbit
    refine (endbit hl hl).trans ?_
    change t ≤ total (X (l,l)) ↔ t ≤ ∑ q, w q
    have e : total (X (l,l)) = cols T (rows T w) (l,l) := congrFun hs _
    rw [e, corner T w _ hl hl]
    omega

lemma threshold (f : Pixel n → Prop) (t : ℕ) :
    (t ≤ ∑ p, bit (f p)) ↔
      ∃ S : Finset (Pixel n), t ≤ S.card ∧ ∀ p ∈ S, f p := by
  classical
  let B := Finset.univ.filter f
  have e : B.card = ∑ p, bit (f p) := Finset.card_filter f _
  rw [← e]
  constructor
  · exact fun h => ⟨B,h,fun _ hp => (Finset.mem_filter.mp hp).2⟩
  · rintro ⟨S,h,g⟩
    exact h.trans (Finset.card_le_card fun p hp =>
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,g p hp⟩)

-- One bit is read directly. The others encode a finite state by its singleton.
lemma coding (c m d T : ℕ) :
    ∃ (a : ℕ) (i : Fin a) (read : (Fin a → Prop) → Tile c m d T),
      Function.Surjective read ∧ ∀ b, (read b).2 = b i := by
  classical
  let S := State c m d T
  let a := Fintype.card (Option S)
  let e : Option S ≃ Fin a := Fintype.equivFin _
  let sing : S → S → Prop := fun s y => s = y
  have inj : Function.Injective sing := by
    intro x y h
    exact (congrFun h y).mpr rfl
  let read : (Fin a → Prop) → Tile c m d T := fun b =>
    (Function.invFun sing (fun s => b (e (some s))), b (e none))
  refine ⟨a,e none,read,?_,fun _ => rfl⟩
  rintro ⟨s,b⟩
  let code : Option S → Prop := fun o => o.elim b (sing s)
  refine ⟨fun j => code (e.symm j), ?_⟩
  simp only [read, Equiv.symm_apply_apply]
  exact Prod.ext (Function.leftInverse_invFun inj s) rfl

abbrev Rule (c m : ℕ) := ((Dir × Label c m) → Prop) → Prop

def check (P : Picture n c) (M : Fin m → Set (Pixel n)) (R : Rule c m) :=
  ∀ p : Pixel n, R (fun dt => ∃ q, adj p q dt.1 ∧ (P q, fun i => q ∈ M i) = dt.2)

variable {a : ℕ}

def compile (read : (Fin a → Prop) → Tile c m d T)
    (f : Window c m d → Prop) (t : ℕ) : Rule c (a+m) :=
  let tile := fun z : Label c (a+m) => read (fun i => z.2 (Fin.castAdd m i))
  fun obs => ∀ z, obs (none,z) →
    test f t (z.1,fun j => z.2 (Fin.natAdd a j)) (tile z)
      (fun u F => ∃ y, obs (u,y) ∧ F (tile y))

lemma compile_iff (read : (Fin a → Prop) → Tile c m d T)
    (f : Window c m d → Prop) (t : ℕ) (P : Picture n c)
    (M : Fin m → Set (Pixel n)) (A : Fin a → Set (Pixel n)) :
    check P (Fin.append A M) (compile read f t) ↔
      valid (fun p => (P p,fun j => p ∈ M j)) f t (fun p => read (fun i => p ∈ A i)) := by
  let z := fun p => (P p, fun i => p ∈ Fin.append A M i)
  let tile := fun y : Label c (a+m) => read (fun i => y.2 (Fin.castAdd m i))
  apply forall_congr'
  intro p
  have e : (fun (u : Dir) (F : Tile c m d T → Prop) =>
      ∃ y, (∃ q, adj p q u ∧ z q = y) ∧ F (tile y)) =
      (fun u F => ∃ q, adj p q u ∧ F (read (fun i => q ∈ A i))) := by
    funext u F
    apply propext
    constructor
    · rintro ⟨_,⟨q,h,rfl⟩,g⟩
      exact ⟨q,h,by simpa only [tile,z,Fin.append_left] using g⟩
    · rintro ⟨q,h,g⟩
      exact ⟨z q,⟨q,h,rfl⟩,by simpa only [tile,z,Fin.append_left] using g⟩
  change (∀ y : Label c (a+m), (∃ q, p = q ∧ z q = y) →
    test f t (y.1,fun j => y.2 (Fin.natAdd a j)) (tile y)
      (fun u F => ∃ b, (∃ q, adj p q u ∧ z q = b) ∧ F (tile b))) ↔ _
  rw [e]
  simp [tile,z]

end PictureThreshold

open PictureThreshold

theorem OMA.solution : OMA.R_opg_mso_alternation_hierarchy_over_pictures_R1_H2_R1_H1_R1.H2 := by
  classical
  intro c m _ d T Off Pattern count
  obtain ⟨a,i,read,onto,out⟩ := coding c m d T
  refine ⟨a,i,?_⟩
  intro f t ht
  refine ⟨compile read f t,?_⟩
  intro n _ P M
  let L : Pixel n → Label c m := fun p => (P p,fun j => p ∈ M j)
  obtain ⟨⟨X,hX⟩,sound⟩ := compute T L f t ht
  constructor
  · choose b hb using fun p => onto (X p)
    let A : Fin a → Set (Pixel n) := fun j => {p | b p j}
    refine ⟨A,(compile_iff read f t P M A).mpr ?_⟩
    change valid L f t (fun p => read (b p))
    rwa [funext hb]
  · intro A h p
    have v := (compile_iff read f t P M A).mp h
    have ans := sound _ v p
    rw [out] at ans
    refine (ans.trans (threshold (fun q => f (around L q)) t)).trans ?_
    unfold around
    simp only [count, shift, L, and_assoc]
    rfl
