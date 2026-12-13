namespace Metaphors

-- A view is specified by which possible worlds its readings cannot separate.
abbrev Relation (W : Type) := W → W → Prop
def Reads {W Q : Type} (r : Relation W) (q : W → Q) :=
  ∀ x y, r x y → q x = q y

-- Connected components of the union of both indistinguishability relations.
inductive Chain {W : Type} (a b : Relation W) : Relation W where
  | left {x y} : a x y → Chain a b x y
  | right {x y} : b x y → Chain a b x y
  | refl {x} : Chain a b x x
  | symm {x y} : Chain a b x y → Chain a b y x
  | trans {x y z} : Chain a b x y → Chain a b y z → Chain a b x z

theorem common {W Q : Type} (a b : Relation W) (q : W → Q) :
    Reads (Chain a b) q ↔ Reads a q ∧ Reads b q := by
  constructor
  · exact fun h => ⟨fun x y e => h x y (.left e), fun x y e => h x y (.right e)⟩
  · rintro ⟨ha,hb⟩ x y path
    induction path with
    | left e => exact ha _ _ e
    | right e => exact hb _ _ e
    | refl => rfl
    | symm _ h => exact h.symm
    | trans _ _ u v => exact u.trans v

def Together {W : Type} (a b : Relation W) : Relation W := fun x y => a x y ∧ b x y

theorem retain {W Q : Type} (a b : Relation W) (q : W → Q) :
    Reads a q ∨ Reads b q → Reads (Together a b) q := by
  intro h x y e
  exact h.elim (fun ha => ha x y e.1) (fun hb => hb x y e.2)

-- Example where neither view works alone, even though they suffice together.
theorem complement :
    let a : Relation (Bool × Bool) := fun x y => x.1 = y.1
    let b : Relation (Bool × Bool) := fun x y => x.2 = y.2
    let q : Bool × Bool → Bool := fun x => xor x.1 x.2
    ¬Reads a q ∧ ¬Reads b q ∧ Reads (Together a b) q := by
  refine ⟨fun h => ?_, fun h => ?_, ?_⟩
  · have bad := h (false,false) (false,true) rfl
    contradiction
  · have bad := h (false,false) (true,false) rfl
    contradiction
  · intro x y h
    exact congrArg (fun u : Bool × Bool => xor u.1 u.2) (Prod.ext h.1 h.2)

-- k binary attributes, arbitrary counts. Each margin omits exactly one
-- attribute. Its cells are sums over opposite ends of a cube edge.
abbrev Table := List Bool → Int
def Margins (n : Nat) (a b : Table) :=
  ∀ p s : List Bool, p.length + s.length + 1 = n →
    a (p ++ true :: s) + a (p ++ false :: s) =
    b (p ++ true :: s) + b (p ++ false :: s)

def parity : Table
  | [] => 1
  | true :: s => parity s
  | false :: s => -parity s

theorem step (n : Nat) (a b : Table) (same : Margins n a b)
    (p s : List Bool) (len : p.length + s.length = n) :
    a (p ++ s) - b (p ++ s) =
    parity s * (a (p ++ List.replicate s.length true) - b (p ++ List.replicate s.length true)) := by
  induction s generalizing p with
  | nil => simp [parity]
  | cons v s ih =>
    simp only [List.length_cons] at len
    have h := ih (p ++ [true]) (by simp; omega)
    simp only [List.append_assoc, List.cons_append, List.nil_append] at h
    simp only [List.length_cons, List.replicate_succ]
    cases v with
    | true => exact h
    | false =>
      have eq := same p s (by omega)
      rw [parity, Int.neg_mul, ← h]
      omega

theorem oneCell (n : Nat) (a b : Table) (same : Margins n a b)
    (anchor : a (List.replicate n true) = b (List.replicate n true))
    (s : List Bool) (len : s.length = n) : a s = b s := by
  have h := step n a b same [] s (by simp [len])
  simp [len, anchor] at h
  omega

theorem opposite (p s : List Bool) :
    parity (p ++ true :: s) = -parity (p ++ false :: s) := by
  induction p with
  | nil => simp [parity]
  | cons v p ih => cases v <;> simp [parity, ih]

def positive (s : List Bool) := max (parity s) 0
def negative (s : List Bool) := max (-parity s) 0

theorem collision (n : Nat) :
    Margins n positive negative ∧
    (∀ s, 0 ≤ positive s ∧ 0 ≤ negative s) ∧
    (∀ s, positive s ≠ negative s) := by
  refine ⟨?_, ?_, ?_⟩
  · intro p s _
    unfold positive negative
    rw [opposite]
    simp [Int.add_comm]
  · intro s
    unfold positive negative
    omega
  · intro s
    have unit : parity s = 1 ∨ parity s = -1 := by
      induction s with
      | nil => simp [parity]
      | cons v s ih => cases v <;> simp only [parity] <;> omega
    unfold positive negative
    omega

-- Two directed counts, plus a net reading and a gross reading. An integer
-- parity test is useful even without knowing either individual count.
theorem crossing (d : Int) (g : Nat) :
    (∃ b c : Nat, (b : Int) - c = d ∧ b + c = g) ↔
    -(g : Int) ≤ d ∧ d ≤ (g : Int) ∧ ((g : Int) - d) % 2 = 0 := by
  constructor
  · rintro ⟨b,c,h,k⟩
    omega
  · intro h
    exact ⟨(((g : Int) + d) / 2).toNat, (((g : Int) - d) / 2).toNat, by omega, by omega⟩

-- Reconstruct levels using any one statistic equivariant under translation.
-- The hypothesis about differences can use any fixed time as origin.
theorem levelAnchor {I : Type} (a b : I → Int) (ref : I)
    (same : ∀ i, a i - a ref = b i - b ref)
    (level : (I → Int) → Int)
    (equivariant : ∀ w k, level (fun i => w i + k) = level w + k)
    (pinned : level a = level b) : a = b := by
  have shifted : a = fun i => b i + (a ref - b ref) := by
    funext i
    have h := same i
    omega
  have eq := congrArg level shifted
  rw [equivariant, pinned] at eq
  funext i
  have h := same i
  omega

theorem peakShift (a b c d k : Int) :
    max (max (a+k) (b+k)) (max (c+k) (d+k)) = max (max a b) (max c d) + k := by
  omega

-- Only the population total and the three *inclusive* pair weights
-- are known. Slack is mass in at most one of the three sets. A witness
-- always exists by assigning all slack to the empty membership.
theorem tripleWeight (n ab ac bc t : Nat) :
    (∃ x y z slack : Nat, x + t = ab ∧ y + t = ac ∧ z + t = bc ∧
      x + y + z + t + slack = n) ↔
    (ab + ac + bc - n + 1) / 2 ≤ t ∧ t ≤ min ab (min ac bc) := by
  constructor
  · rintro ⟨x, y, z, s, h1, h2, h3, h4⟩
    omega
  · intro h
    exact ⟨ab - t, ac - t, bc - t, n + 2*t - (ab + ac + bc), by omega,
      by omega, by omega, by omega⟩

-- Keeping the source recovers losses and joint answers. Direct is a
-- second, declared utility for avoiding a calculation. It can be lost
-- even when the underlying question is still answerable.
theorem keepSource (gain loss joint directGain directLoss cost extra : Int) :
    gain - loss + (directGain - directLoss) - cost ≤
      gain + joint + directGain - (cost + extra) ↔
    extra ≤ loss + joint + directLoss := by
  omega

end Metaphors
