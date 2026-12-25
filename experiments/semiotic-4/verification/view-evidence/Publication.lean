import Init

/-! Exact integer readings in a small, completely disclosed report.
    The stamp belongs to the request, not to any one renderer. -/
namespace Publication

structure Order where
  id : String
  region : String
  day : Nat
  amount : Int
  deriving DecidableEq

structure Stamp where
  scope : String
  generation : Nat
  revision : Nat
  deriving DecidableEq

abbrev Input := String × Int
abbrev Bar := String × Int × Nat × List Input

structure Report where
  stamp : Stamp
  points : List Order
  days : List (Nat × Int)
  bars : List Bar
  deriving DecidableEq

def trace {α : Type} [DecidableEq α] (key : Order → α) (group : α)
    (rows : List Order) : List Input :=
  (rows.filter fun r => decide (key r = group)).map fun r => (r.id, r.amount)

def net : List Input → Int
  | [] => 0
  | (_, amount) :: rest => amount + net rest

def project (s : Stamp) (rows : List Order) : Report :=
  { stamp := s, points := rows
    days := (rows.map Order.day).eraseDups.map fun d =>
      (d, net (trace Order.day d rows))
    bars := (rows.map Order.region).eraseDups.map fun k =>
      let inputs := trace Order.region k rows
      (k, net inputs, s.revision, inputs) }

/-- Only a full response for the current request can replace the previous report. -/
def publish (old : Report) (s : Stamp) (rows : List Order) (incoming : Option Report) : Report :=
  match incoming with
  | none => old
  | some report => if report = project s rows then report else old

theorem atomic (old : Report) (s : Stamp) (rows : List Order) (incoming : Option Report) :
    publish old s rows incoming = old ∨
    (incoming = some (project s rows) ∧ publish old s rows incoming = project s rows) := by
  cases incoming with
  | none => exact Or.inl rfl
  | some report =>
    by_cases h : report = project s rows
    · exact Or.inr (by simp [publish, h])
    · exact Or.inl (by simp [publish, h])

theorem current (old : Report) (s : Stamp) (rows : List Order) :
    publish old s rows (some (project s rows)) = project s rows := by
  simp [publish]

theorem stale (old report : Report) (s : Stamp) (rows : List Order)
    (h : report.stamp ≠ s) : publish old s rows (some report) = old := by
  have ne : report ≠ project s rows := fun eq => h (congrArg Report.stamp eq)
  simp [publish, ne]

theorem reachable {α : Type} [DecidableEq α] (key : Order → α) (group : α)
    (rows : List Order) (id : String) (value : Int) :
    (id, value) ∈ trace key group rows ↔
      ∃ r ∈ rows, key r = group ∧ r.id = id ∧ r.amount = value := by
  simp [trace, and_assoc]

/-- Partition a signed total without assuming that either part is positive. -/
theorem partition (p : Order → Bool) (rows : List Order) :
    net (trace p true rows) + net (trace p false rows) =
      net (rows.map fun r => (r.id, r.amount)) := by
  induction rows with
  | nil => rfl
  | cons r rs ih =>
    cases h : p r <;> simp [trace, h, net] at ih ⊢ <;> omega

theorem published_bar (old : Report) (s : Stamp) (rows : List Order)
    (incoming : Option Report) (k : String) (value : Int) (rev : Nat) (inputs : List Input)
    (changed : publish old s rows incoming ≠ old)
    (visible : (k, value, rev, inputs) ∈ (publish old s rows incoming).bars) :
    value = net inputs ∧ rev = s.revision ∧
      ∀ id amount, (id, amount) ∈ inputs ↔
        ∃ r ∈ (publish old s rows incoming).points, r.region = k ∧ r.id = id ∧ r.amount = amount := by
  obtain ⟨_, accepted⟩ := (atomic old s rows incoming).resolve_left changed
  rw [accepted] at visible ⊢
  obtain ⟨_, _, eq⟩ := List.mem_map.mp visible
  cases eq
  exact ⟨rfl, rfl, reachable Order.region _ rows⟩

end Publication
