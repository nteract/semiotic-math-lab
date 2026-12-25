import Margin

namespace Attribution
open ViewEvidence

/-- The contribution of one ID to each of two totals. A posted zero
    and an omitted row both contribute zero to a sum. -/
abbrev Amounts := Int × Int
abbrev Ledger := String → Amounts

def changed (ids : List String) (before after : Ledger) : List String :=
  ids.filter fun k => decide (before k ≠ after k)

def identify (ids : List String) (before after : Ledger) : Option String :=
  match changed ids before after with
  | [k] => some k
  | _ => none

theorem membership (ids : List String) (a b : Ledger) (k : String) :
    k ∈ changed ids a b ↔ k ∈ ids ∧ a k ≠ b k := by
  simp [changed]

theorem singleton (ids : List String) (a b : Ledger) (k : String) :
    identify ids a b = some k ↔ changed ids a b = [k] := by
  unfold identify
  cases changed ids a b with
  | nil => simp
  | cons i tail => cases tail <;> simp

theorem unique {ids : List String} {a b : Ledger} {k : String}
    (answer : identify ids a b = some k) :
    k ∈ ids ∧ a k ≠ b k ∧ ∀ j ∈ ids, a j ≠ b j → j = k := by
  have eq := (singleton ids a b k).mp answer
  obtain ⟨mem,diff⟩ := (membership ids a b k).mp (by simp [eq])
  refine ⟨mem,diff,?_⟩
  intro j hj ne
  have h := (membership ids a b j).mpr ⟨hj,ne⟩
  simpa [eq] using h

theorem multiple {ids : List String} {a b : Ledger} {i j : String}
    (hi : i ∈ ids) (hj : j ∈ ids) (di : a i ≠ b i) (dj : a j ≠ b j) (ne : i ≠ j) :
    identify ids a b = none := by
  cases h : identify ids a b with
  | none => rfl
  | some k =>
    have one := (unique h).2.2
    exact False.elim (ne ((one i hi di).trans (one j hj dj).symm))

/-- For a fixed roster the two contribution vectors for each ID suffice.
    Values outside the supplied roster do not enter the answer. -/
theorem records (ids : List String) :
    Enough (fun k (x : Ledger × Ledger) => (x.1 k, x.2 k))
      (fun x => identify ids x.1 x.2) (fun _ => True) (fun k => k ∈ ids) := by
  intro x y _ same
  have eq : changed ids x.1 x.2 = changed ids y.1 y.2 := by
    unfold changed
    apply List.filter_congr
    intro k hk
    have h : (x.1 k, x.2 k) = (y.1 k, y.2 k) := same k hk
    rw [Prod.mk.inj h |>.1, Prod.mk.inj h |>.2]
  simp only [identify, eq]

/-- Either of two equal shipments can move. Publishing all four totals
    and even the direction of change cannot distinguish the two cases. -/
def shipments (moved : Bool) : Ledger × Ledger :=
  (fun _ => (8, 0), fun id =>
    if id = (if moved then "B18" else "B12") then (0, 8) else (8, 0))

def sums (l : Ledger) : Amounts :=
  ((l "B12").1 + (l "B18").1, (l "B12").2 + (l "B18").2)

theorem insufficient :
    ¬ Enough (fun (_ : Unit) b => (sums (shipments b).1, sums (shipments b).2))
      (fun b => identify ["B12", "B18"] (shipments b).1 (shipments b).2)
      (fun _ => True) (fun _ => True) := by
  intro enough
  have h := enough false true trivial (by intro _ _; rfl)
  exact (by decide : identify ["B12", "B18"] (shipments false).1 (shipments false).2 ≠
    identify ["B12", "B18"] (shipments true).1 (shipments true).2) h

end Attribution
