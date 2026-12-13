namespace Analogies

abbrev Row := List Int
abbrev View := List Row

-- A record order is shared by all rows. Missing tail coefficients are zero.
def dot : Row → Row → Int
  | a :: as, x :: xs => a*x + dot as xs
  | _, _ => 0

def plus : Row → Row → Row
  | [], ys => ys
  | xs, [] => xs
  | x :: xs, y :: ys => (x+y) :: plus xs ys

def scale (d : Int) (a : Row) := a.map (d * ·)

def combine : List (Int × Row) → Row
  | [] => []
  | (d,a) :: ts => plus (scale d a) (combine ts)

def Same (v : View) (x y : Row) : Prop := ∀ a ∈ v, dot a x = dot a y
def Counts (x : Row) := ∀ k ∈ x, 0 ≤ k
def Answers (v q : View) :=
  ∀ x y, Counts x → Counts y → Same v x y → Same q x y

theorem add_dot (a b x : Row) : dot (plus a b) x = dot a x + dot b x := by
  induction a generalizing b x with
  | nil => simp [plus, dot]
  | cons a as ih =>
    cases b <;> cases x <;> simp [plus, dot, ih, Int.add_mul, Int.add_assoc, Int.add_comm, Int.add_left_comm]

theorem scale_dot (d : Int) (a x : Row) : dot (scale d a) x = d * dot a x := by
  induction a generalizing x with
  | nil => simp [scale, dot]
  | cons a as ih =>
    cases x <;> simp [scale, dot, scale] at *
    rw [ih, Int.mul_add, Int.mul_assoc]

theorem combine_same (ts : List (Int × Row)) (v : View) (x y : Row)
    (h : Same v x y) (allowed : ∀ t ∈ ts, t.2 ∈ v) :
    dot (combine ts) x = dot (combine ts) y := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    rcases t with ⟨d, a⟩
    rw [combine, add_dot, add_dot, scale_dot, scale_dot, h a (allowed (d,a) (by simp)),
      ih (fun t ht => allowed t (by simp [ht]))]

-- The identity is checked on coefficients once, independently of the table.
theorem transfer (v : View) (q : Row) (ts : List (Int × Row)) (d : Int)
    (nz : d ≠ 0) (allowed : ∀ t ∈ ts, t.2 ∈ v)
    (identity : combine ts = scale d q) : Answers v [q] := by
  intro x y _ _ h r hr
  obtain rfl : r = q := by simpa using hr
  have eq := combine_same ts v x y h allowed
  rw [identity, scale_dot, scale_dot] at eq
  exact Int.eq_of_mul_eq_mul_left nz eq

def pos (z : Row) := z.map (fun k => max k 0)
def neg (z : Row) := z.map (fun k => max (-k) 0)

theorem split (a z : Row) : dot a (pos z) - dot a (neg z) = dot a z := by
  induction a generalizing z with
  | nil => simp [dot]
  | cons a as ih =>
    cases z with
    | nil => simp [pos, neg, dot]
    | cons k ks =>
      have e : a * max k 0 - a * max (-k) 0 = a*k := by
        rw [← Int.mul_sub, show max k 0 - max (-k) 0 = k by omega]
      change a * max k 0 + dot as (pos ks) - (a * max (-k) 0 + dot as (neg ks)) = a*k + dot as ks
      have h := ih ks
      omega

def Silent (v : View) (z : Row) := ∀ a ∈ v, dot a z = 0

-- Every invisible signed exchange supplies TWO nonnegative count tables.
theorem obstruction (v qs : View) (q z : Row) (asked : q ∈ qs)
    (silent : Silent v z) (moves : dot q z ≠ 0) : ¬ Answers v qs := by
  intro solves
  have nonneg : Counts (pos z) ∧ Counts (neg z) := by
    simp [Counts, pos, neg]
    constructor <;> intro k _ <;> omega
  have h : Same v (pos z) (neg z) := by
    intro a ha
    have e := split a z
    rw [silent a ha] at e
    omega
  have e := split q z
  rw [solves _ _ nonneg.1 nonneg.2 h q asked] at e
  omega

theorem compose (a b c : View) (ab : Answers a b) (bc : Answers b c) :
    Answers a c := by
  intro x y hx hy h
  exact bc x y hx hy (ab x y hx hy h)

-- Adding any number of clues which are silent on one exchange cannot help.
theorem prune (v clues qs : View) (q z : Row) (asked : q ∈ qs)
    (base : Silent v z) (moves : dot q z ≠ 0) (miss : Silent clues z) :
    ¬ Answers (v ++ clues) qs := by
  apply obstruction _ _ q z asked _ moves
  intro a h
  exact (List.mem_append.mp h).elim (base a) (miss a)

-- The runtime retains the counterexamples that rule out every smaller menu.
theorem minimum (v qs options chosen : View) (witnesses : List (Row × Row))
    (works : Answers (v ++ chosen) qs) (offered : chosen ⊆ options)
    (sound : ∀ t ∈ witnesses, t.1 ∈ qs ∧ Silent v t.2 ∧ dot t.1 t.2 ≠ 0)
    (covers : ∀ m : View, m ⊆ options → m.length < chosen.length →
      ∃ t ∈ witnesses, Silent m t.2) :
    chosen ⊆ options ∧ Answers (v ++ chosen) qs ∧
      ∀ m : View, m ⊆ options → Answers (v ++ m) qs → chosen.length ≤ m.length := by
  refine ⟨offered, works, ?_⟩
  intro m hm ok
  apply Nat.le_of_not_lt
  intro lt
  obtain ⟨t, ht, miss⟩ := covers m hm lt
  obtain ⟨asked, base, moves⟩ := sound t ht
  exact prune v m qs t.1 t.2 asked base moves miss ok

-- Two branches. h books leave Hill and r return to Hill, out of n books.
-- x is the one ribbon retained by an annotation.
def Feasible (n h r x : Nat) :=
  ∃ b c d : Nat, x + b = h ∧ x + c = r ∧ x + b + c + d = n

theorem interval (n h r x : Nat) :
    Feasible n h r x ↔ max 0 (h + r - n) ≤ x ∧ x ≤ min h r := by
  unfold Feasible
  constructor
  · rintro ⟨b, c, d, h₁, h₂, h₃⟩
    omega
  · intro bounds
    exact ⟨h-x, r-x, n-(h+r-x), by omega, by omega, by omega⟩

theorem recover (n h r x b c d : Nat)
    (h₁ : x + b = h) (h₂ : x + c = r) (h₃ : x + b + c + d = n) :
    b = h-x ∧ c = r-x ∧ d = n-(h+r-x) ∧ b+c = h+r-2*x ∧ (b:Int)-c = (h:Int)-r := by
  omega

end Analogies
