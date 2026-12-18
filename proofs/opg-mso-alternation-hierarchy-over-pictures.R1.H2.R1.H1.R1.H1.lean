import OMAReductions.R_opg_mso_alternation_hierarchy_over_pictures_R1_H2_R1_H1_R1

-- Step opg-mso-alternation-hierarchy-over-pictures.R1.H2.R1.H1.R1.H1
-- Credit: @granaria

namespace GridHanf

open OMA.S_opg_mso_alternation_hierarchy_over_pictures
open OMA.R_opg_mso_alternation_hierarchy_over_pictures_R1_H2_R1

variable {n N c m d D l T : ℕ}

structure Board (n c m : ℕ) where
  pic : Picture n c
  marks : Fin m → Set (Pixel n)

abbrev Label (c m : ℕ) := Fin c × (Fin m → Prop)
abbrev Axis (d : ℕ) := Fin (d+1) × Fin (d+1)
abbrev Offset (d : ℕ) := Axis d × Axis d
abbrev Window (d c m : ℕ) := Offset d → Label c m → Prop

def label (A : Board n c m) (p : Pixel n) : Label c m :=
  (A.pic p, fun j => p ∈ A.marks j)

def AtOff (p x : Pixel n) (o : Offset d) : Prop :=
  p.1.val + o.1.1.val = x.1.val + o.1.2.val ∧
  p.2.val + o.2.1.val = x.2.val + o.2.2.val

def win (d : ℕ) (A : Board n c m) (p : Pixel n) : Window d c m :=
  fun o z => ∃ x, p.1.val + o.1.1.val = x.1.val + o.1.2.val ∧
    p.2.val + o.2.1.val = x.2.val + o.2.2.val ∧ label A x = z

def Near (d : ℕ) (p x : Pixel n) : Prop :=
  p.1.val ≤ x.1.val + d ∧ x.1.val ≤ p.1.val + d ∧
  p.2.val ≤ x.2.val + d ∧ x.2.val ≤ p.2.val + d

def Same (p x : Pixel n) (q y : Pixel N) : Prop :=
  p.1.val + y.1.val = q.1.val + x.1.val ∧
  p.2.val + y.2.val = q.2.val + x.2.val

variable {A : Board n c m} {B : Board N c m}
  {p x u : Pixel n} {q y v : Pixel N}

lemma encode (h : Near d p x) : ∃ o : Offset d, AtOff p x o := by
  unfold Near at h
  exact ⟨((⟨x.1.val - p.1.val, by omega⟩, ⟨p.1.val - x.1.val, by omega⟩),
    (⟨x.2.val - p.2.val, by omega⟩, ⟨p.2.val - x.2.val, by omega⟩)),
    by unfold AtOff; dsimp; constructor <;> omega⟩

lemma uniqueOff {o : Offset d} (h : AtOff p x o) (g : AtOff p u o) : x = u := by
  unfold AtOff at *
  apply Prod.ext <;> apply Fin.ext <;> omega

lemma liftPoint (h : win d A p = win d B q) (hx : Near d p x) :
    ∃ y, Same p x q y ∧ label A x = label B y := by
  obtain ⟨o, ho⟩ := encode hx
  have hw : win d A p o (label A x) := ⟨x, ho.1, ho.2, rfl⟩
  rw [h] at hw
  obtain ⟨y, hy, hy₂, e⟩ := hw
  unfold AtOff at ho
  exact ⟨y, by unfold Same; constructor <;> omega, e.symm⟩

lemma transfer (h : win D A p = win D B q) (hx : Near (D-d) p x)
    (hd : d ≤ D) (s : Same p x q y) (o : Offset d) (z : Label c m)
    (a : win d A x o z) : win d B y o z := by
  obtain ⟨u, hu, hu₂, rfl⟩ := a
  unfold Near at hx
  obtain ⟨v, hv, e⟩ := liftPoint h (x := u) (by unfold Near; omega)
  unfold Same at s hv
  exact ⟨v, by omega, by omega, e.symm⟩

lemma restrictWin (h : win D A p = win D B q) (hd : d ≤ D)
    (hx : Near (D-d) p x) (s : Same p x q y) : win d A x = win d B y := by
  funext o z
  apply propext
  refine ⟨transfer h hx hd s o z, transfer h.symm ?_ hd ?_ o z⟩
  · unfold Same at s
    unfold Near at hx ⊢
    omega
  · unfold Same at s ⊢
    omega

lemma shrink (h : win D A p = win D B q) (hd : d ≤ D) : win d A p = win d B q :=
  restrictWin h hd (by unfold Near; omega) (by unfold Same; omega)

lemma center (h : win d A p = win d B q) : label A p = label B q := by
  obtain ⟨y, hy, e⟩ := liftPoint h (x := p) (by unfold Near; omega)
  unfold Same at hy
  have : y = q := by apply Prod.ext <;> apply Fin.ext <;> omega
  rwa [this] at e

-- The tuple records exact displacements whenever either pair is close.
def Pair (d : ℕ) (p x : Pixel n) (q y : Pixel N) : Prop :=
  Near d p x ∨ Near d q y → Same p x q y

lemma Pair.flip (h : Pair d p x q y) : Pair d x p y q := by
  intro a
  have b := h (by unfold Near at a ⊢; omega)
  unfold Same at b ⊢
  omega

lemma Pair.swap (h : Pair d p x q y) : Pair d q y p x := by
  intro a
  have b := h a.symm
  unfold Same at b ⊢
  omega

lemma Pair.triangle (h : Pair (d+d) p u q v)
    (a : Near d p x) (s : Same p x q y) : Pair d u x v y := by
  intro b
  unfold Near at a b
  unfold Same at s
  have g := h (by unfold Near; omega)
  unfold Same at g ⊢
  omega

structure Good (d : ℕ) (A : Board n c m) (B : Board N c m)
    (a : Fin l → Pixel n) (b : Fin l → Pixel N) : Prop where
  localEq : ∀ i, win d A (a i) = win d B (b i)
  pairs : ∀ i j, Pair d (a i) (a j) (b i) (b j)

variable {a : Fin l → Pixel n} {b : Fin l → Pixel N}

lemma Good.swap (g : Good d A B a b) : Good d B A b a :=
  ⟨fun i => (g.localEq i).symm, fun i j => (g.pairs i j).swap⟩

lemma Good.mono (g : Good D A B a b) (hd : d ≤ D) : Good d A B a b := by
  refine ⟨fun i => shrink (g.localEq i) hd, ?_⟩
  intro i j h
  apply g.pairs
  unfold Near at h ⊢
  omega

lemma Good.add (g : Good d A B a b) (w : win d A x = win d B y)
    (s : ∀ i, Pair d (a i) x (b i) y) :
    Good d A B (Fin.snoc a x) (Fin.snoc b y) := by
  constructor
  · intro i
    cases i using Fin.lastCases with
    | last => simpa only [Fin.snoc_last] using w
    | cast i => simpa only [Fin.snoc_castSucc] using g.localEq i
  · intro i j
    cases i using Fin.lastCases <;> cases j using Fin.lastCases <;>
      simp only [Fin.snoc_last, Fin.snoc_castSucc]
    · intro _
      unfold Same
      omega
    · exact (s _).flip
    · exact s _
    · exact g.pairs _ _

def Close (d : ℕ) (a : Fin l → Pixel n) (x : Pixel n) := ∃ i, Near d (a i) x

lemma nearby (g : Good (d+d) A B a b) (hx : Close d a x) :
    ∃ y, win d A x = win d B y ∧ ∀ j, Pair d (a j) x (b j) y := by
  obtain ⟨i, hi⟩ := hx
  obtain ⟨y, s, _⟩ := liftPoint (g.localEq i) (x := x) (by unfold Near at hi ⊢; omega)
  exact ⟨y, restrictWin (g.localEq i) (by omega) (by simpa using hi) s,
    fun j => (g.pairs i j).triangle hi s⟩

def bound (l d : ℕ) := Fintype.card (Fin l × Offset d)

lemma small (S : Finset (Pixel n)) (h : ∀ x ∈ S, Close d a x) : S.card ≤ bound l d := by
  have code (x : ↥S) : ∃ k : Fin l × Offset d, AtOff (a k.1) x.val k.2 := by
    obtain ⟨i, hi⟩ := h x x.property
    obtain ⟨o, ho⟩ := encode hi
    exact ⟨(i,o), ho⟩
  choose f hf using code
  rw [← Fintype.card_coe]
  apply Fintype.card_le_of_injective f
  intro x y e
  have h' := hf x
  rw [e] at h'
  exact Subtype.ext (uniqueOff h' (hf y))

-- A second close point with the same image must have the same offset.
lemma uniqueNear (hx : Close d a x) (s : ∀ i, Pair d (a i) x (b i) y)
    (t : ∀ i, Pair d (a i) u (b i) y) : x = u := by
  obtain ⟨i, hi⟩ := hx
  have e := s i (.inl hi)
  unfold Near at hi
  unfold Same at e
  have f := t i (.inr (by unfold Near; omega))
  unfold Same at f
  apply Prod.ext <;> apply Fin.ext <;> omega

def count (A : Board n c m) (f : Window D c m → Prop) (t : ℕ) :=
  ∃ S : Finset (Pixel n), t ≤ S.card ∧ ∀ x ∈ S, f (win D A x)

def Agree (D T : ℕ) (A : Board n c m) (B : Board N c m) :=
  ∀ (f : Window D c m → Prop) (t : ℕ), t ≤ T → (count A f t ↔ count B f t)

lemma Agree.swap (h : Agree D T A B) : Agree D T B A :=
  fun f t ht => (h f t ht).symm

-- Test a smaller window using a predicate on the full observation.
lemma pattern (hd : d ≤ D) (w : Window d c m) :
    ∃ f : Window D c m → Prop, ∀ n (A : Board n c m) x,
      f (win D A x) ↔ win d A x = w := by
  refine ⟨fun z => ∃ (k : ℕ) (C : Board k c m) (p : Pixel k), win D C p = z ∧ win d C p = w, ?_⟩
  intro n A x
  exact ⟨fun ⟨_, _, _, e, h⟩ => (shrink e hd).symm.trans h, fun h => ⟨n,A,x,rfl,h⟩⟩

lemma distant (g : Good (d+d) A B a b) (hd : d ≤ D) (ht : bound l d < T)
    (h : Agree D T A B) (hx : ¬ Close d a x) :
    ∃ y, win d A x = win d B y ∧ ¬ Close d b y := by
  classical
  by_contra fail
  let S := Finset.univ.filter fun y => win d B y = win d A x
  have mem (y : Pixel N) : y ∈ S ↔ win d B y = win d A x := by simp [S]
  have nearAll (y : Pixel N) (hy : y ∈ S) : Close d b y := by
    by_contra hn
    exact fail ⟨y, ((mem y).mp hy).symm, hn⟩
  choose F hw hs using fun y : ↥S => nearby g.swap (nearAll y y.property)
  have inj : Function.Injective F := by
    intro y z e
    have s := hs y
    rw [e] at s
    exact Subtype.ext (uniqueNear (nearAll y y.property) s (hs z))
  let U := Finset.univ.image F
  have size : U.card = S.card := by
    rw [show U = Finset.univ.image F from rfl, Finset.card_image_of_injective _ inj,
      Finset.card_univ, Fintype.card_coe]
  have out : x ∉ U := by
    intro hU
    obtain ⟨y, _, ey⟩ := Finset.mem_image.mp hU
    obtain ⟨i, hi⟩ := nearAll y y.property
    have e := hs y i (.inl hi)
    rw [ey] at e
    apply hx
    refine ⟨i, ?_⟩
    unfold Near at hi ⊢
    unfold Same at e
    omega
  obtain ⟨f, hf⟩ := pattern hd (win d A x)
  have ca : count A f (S.card + 1) := by
    refine ⟨insert x U, by rw [Finset.card_insert_of_notMem out, size], ?_⟩
    intro u hu
    apply (hf n A u).mpr
    rcases Finset.mem_insert.mp hu with rfl | hu
    · rfl
    obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hu
    exact (hw y).symm.trans ((mem y).mp y.property)
  obtain ⟨V, hv, ok⟩ := (h f _ (Nat.succ_le_of_lt (lt_of_le_of_lt (small S nearAll) ht))).mp ca
  have sub : V ⊆ S := fun y hy => (mem y).mpr ((hf N B y).mp (ok y hy))
  exact Nat.not_succ_le_self _ (hv.trans (Finset.card_le_card sub))

lemma extend (g : Good (d+d) A B a b) (hd : d ≤ D) (ht : bound l d < T)
    (h : Agree D T A B) (x : Pixel n) :
    ∃ y, Good d A B (Fin.snoc a x) (Fin.snoc b y) := by
  have g' := g.mono (show d ≤ d+d by omega)
  by_cases hx : Close d a x
  · obtain ⟨y,w,s⟩ := nearby g hx
    exact ⟨y, g'.add w s⟩
  · obtain ⟨y,w,hy⟩ := distant g hd ht h hx
    refine ⟨y, g'.add w ?_⟩
    intro i e
    exact False.elim (e.elim (fun h₁ => hx ⟨i,h₁⟩) (fun h₂ => hy ⟨i,h₂⟩))

lemma Pair.equal (h : Pair 1 p x q y) : p = x ↔ q = y := by
  constructor
  · intro e
    subst x
    have s := h (.inl (by unfold Near; omega))
    unfold Same at s
    apply Prod.ext <;> apply Fin.ext <;> omega
  · intro e
    subst y
    have s := h (.inr (by unfold Near; omega))
    unfold Same at s
    apply Prod.ext <;> apply Fin.ext <;> omega

lemma Pair.horizontal (h : Pair 1 p x q y) :
    (p.1 = x.1 ∧ p.2.val + 1 = x.2.val) ↔
    (q.1 = y.1 ∧ q.2.val + 1 = y.2.val) := by
  simp only [Fin.ext_iff]
  constructor <;> intro e <;> have s := h (by unfold Near; omega) <;>
    unfold Same at s <;> omega

lemma Pair.vertical (h : Pair 1 p x q y) :
    (p.2 = x.2 ∧ p.1.val + 1 = x.1.val) ↔
    (q.2 = y.2 ∧ q.1.val + 1 = y.1.val) := by
  simp only [Fin.ext_iff]
  constructor <;> intro e <;> have s := h (by unfold Near; omega) <;>
    unfold Same at s <;> omega

def holds (φ : (pixelLanguage c m).BoundedFormula Empty l)
    (A : Board n c m) (a : Fin l → Pixel n) : Prop :=
  letI := pixelStructure A.pic A.marks
  φ.Realize default a

-- Larger observation radii and thresholds may be used for either subformula.
def Local (φ : (pixelLanguage c m).BoundedFormula Empty l) (d t : ℕ) :=
  ∀ {D T n N : ℕ} {A : Board n c m} {B : Board N c m}
    {a : Fin l → Pixel n} {b : Fin l → Pixel N},
    d ≤ D → t ≤ T → Agree D T A B → Good d A B a b → (holds φ A a ↔ holds φ B b)

set_option maxHeartbeats 1000000 in
lemma locality (φ : (pixelLanguage c m).BoundedFormula Empty l) :
    ∃ d t : ℕ, Local φ d t := by
  induction φ with
  | falsum =>
    refine ⟨1,0,?_⟩
    intro D T n N A B a b _ _ _ _
    exact Iff.rfl
  | equal s t =>
    obtain ⟨i, rfl⟩ := variable_only s
    obtain ⟨j, rfl⟩ := variable_only t
    refine ⟨1,0,?_⟩
    intro D T n N A B a b _ _ _ g
    exact (g.pairs i j).equal
  | rel R ts =>
    choose f hf using fun i => variable_only (ts i)
    rw [funext hf]
    refine ⟨1,0,?_⟩
    intro D T n N A B a b _ _ _ g
    cases R with
    | horizontal => exact (g.pairs (f 0) (f 1)).horizontal
    | vertical => exact (g.pairs (f 0) (f 1)).vertical
    | color k =>
      change A.pic (a (f 0)) = k ↔ B.pic (b (f 0)) = k
      exact iff_of_eq (congrArg (fun z : Label c m => z.1 = k) (center (g.localEq (f 0))))
    | mark k =>
      exact iff_of_eq (congrArg (fun z : Label c m => z.2 k) (center (g.localEq (f 0))))
  | imp _ _ ih₁ ih₂ =>
    obtain ⟨d,t,h₁⟩ := ih₁
    obtain ⟨e,u,h₂⟩ := ih₂
    refine ⟨max d e, max t u, ?_⟩
    intro D T n N A B a b hd ht h g
    exact imp_congr (h₁ (by omega) (by omega) h (g.mono (by omega)))
      (h₂ (by omega) (by omega) h (g.mono (by omega)))
  | @all l ψ ih =>
    obtain ⟨d,t,ih⟩ := ih
    refine ⟨d+d, max t (bound l d + 1), ?_⟩
    intro D T n N A B a b hd ht h g
    change (∀ x, holds ψ A (Fin.snoc a x)) ↔ (∀ y, holds ψ B (Fin.snoc b y))
    constructor
    · intro ha y
      obtain ⟨x,g'⟩ := extend g.swap (by omega) (by omega) h.swap y
      exact (ih (by omega) (by omega) h g'.swap).mp (ha x)
    · intro hb x
      obtain ⟨y,g'⟩ := extend g (by omega) (by omega) h x
      exact (ih (by omega) (by omega) h g').mpr (hb y)

end GridHanf

open GridHanf
open OMA.S_opg_mso_alternation_hierarchy_over_pictures

theorem OMA.solution : OMA.R_opg_mso_alternation_hierarchy_over_pictures_R1_H2_R1_H1_R1.H1 := by
  classical
  intro c m _ φ
  obtain ⟨d,T,h⟩ := locality φ
  let I := (Window d c m → Prop) × Fin (T+1)
  let _ : Fintype I := Fintype.ofFinite I
  let b := Fintype.card I
  let e : I ≃ Fin b := Fintype.equivFin I
  let f := fun j : Fin b => (e.symm j).1
  let t := fun j : Fin b => (e.symm j).2.val
  let bits := fun {n : ℕ} (A : Board n c m) (j : Fin b) => count A (f j) (t j)
  let test := fun z : Fin b → Prop =>
    ∃ (n : ℕ) (A : Board n c m), bits A = z ∧ holds φ A default
  refine ⟨d,b,T,f,t,fun j => Nat.le_of_lt_succ (e.symm j).2.isLt,test,?_⟩
  intro n _ P M
  let A : Board n c m := ⟨P,M⟩
  change holds φ A default ↔ test (bits A)
  constructor
  · exact fun ha => ⟨n,A,rfl,ha⟩
  · rintro ⟨N,B,eq,hb⟩
    have agree : Agree d T B A := by
      intro F r hr
      have u := congrFun eq (e (F, ⟨r,Nat.lt_succ_of_le hr⟩))
      simpa only [bits, f, t, Equiv.symm_apply_apply] using Iff.of_eq u
    have g : Good d B A (l := 0) default default :=
      ⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
    exact (h le_rfl le_rfl agree g).mp hb
