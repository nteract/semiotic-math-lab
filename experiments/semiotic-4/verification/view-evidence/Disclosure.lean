import Publication
import ViewEvidence

namespace Disclosure
open Publication

/-- A page or filter discloses a subset of contributors. The signed total and
    denominator refer to the entire group. The empty group has no mean. -/
structure Reading where
  total : Int
  count : Nat
  visible : List Input
  deriving DecidableEq

def disclose (showId : String → Bool) (rows : List Input) : Reading :=
  ⟨net rows, rows.length, rows.filter fun r => showId r.1⟩

def Reading.mean (r : Reading) : Option (Int × Nat) :=
  if r.count = 0 then none else some (r.total, r.count)

def hidden (showId : String → Bool) (rows : List Input) : List Input :=
  rows.filter fun r => !(showId r.1)

theorem membership (p : String → Bool) (rows : List Input) (id : String) (amount : Int) :
    (id, amount) ∈ (disclose p rows).visible ↔ (id, amount) ∈ rows ∧ p id = true := by
  simp [disclose]

theorem conservation (p : String → Bool) (rows : List Input) :
    net (disclose p rows).visible + net (hidden p rows) = (disclose p rows).total ∧
    (disclose p rows).visible.length + (hidden p rows).length = (disclose p rows).count := by
  induction rows with
  | nil => exact ⟨rfl, rfl⟩
  | cons r rs ih =>
    cases h : p r.1 <;> simp [disclose, hidden, net, h] at ih ⊢ <;> omega

/-- A zero residual amount is insufficient. A zero residual count is exact. -/
theorem complete_iff (p : String → Bool) (rows : List Input) :
    (disclose p rows).visible.length = (disclose p rows).count ↔ hidden p rows = [] := by
  have h := (conservation p rows).2
  rw [← List.length_eq_zero_iff]
  omega

theorem mean_independent (p : String → Bool) (rows : List Input) :
    (disclose p rows).mean =
      match rows with
      | [] => none
      | _ :: _ => some (net rows, rows.length) := by
  cases rows <;> simp [Reading.mean, disclose]

/-- Counts in a native bar trace use one unit for each source row. -/
theorem units (rows : List Input) :
    net (rows.map fun r => (r.1, 1)) = Int.ofNat rows.length := by
  induction rows with
  | nil => rfl
  | cons r rs ih => simp [net, ih]; omega

/-- An undisclosed ID can be changed without altering the observation.
    The two ledgers have the same mean, total, count and visible contributors. -/
theorem ambiguous (p : String → Bool) (rows : List Input) (a b : String) (amount : Int)
    (ha : p a = false) (hb : p b = false) (ne : a ≠ b)
    (fresh : ∀ r ∈ rows, r.1 ≠ a) :
    disclose p ((a, amount) :: rows) = disclose p ((b, amount) :: rows) ∧
    (a, amount) ∉ ((b, amount) :: rows) := by
  constructor
  · simp [disclose, net, ha, hb]
  · intro mem
    rcases List.mem_cons.mp mem with eq | rest
    · exact ne (congrArg Prod.fst eq)
    · exact fresh _ rest rfl

end Disclosure

namespace ViewEvidence

variable {X Y S T O P A B : Type}

/-- Retain a plan after a change when the new observations distinguish every
    pair the old observations distinguished and old answers determine new ones.
    A new case must have an explicit old counterpart in the covered scope. -/
theorem transfer {before : S → X → O} {after : T → Y → P}
    {oldAnswer : X → A} {newAnswer : Y → B} {oldScope : X → Prop} {newScope : Y → Prop}
    {oldShown : S → Prop} {newShown : T → Prop} (prior : Y → X)
    (good : Enough before oldAnswer oldScope oldShown)
    (covered : ∀ x, newScope x → oldScope (prior x))
    (preserved : ∀ x y, newScope x → Agree after newShown x y →
      Agree before oldShown (prior x) (prior y))
    (determines : ∀ x y, newScope x → oldAnswer (prior x) = oldAnswer (prior y) →
      newAnswer x = newAnswer y) :
    Enough after newAnswer newScope newShown := by
  intro x y hx same
  exact determines x y hx (good _ _ (covered x hx) (preserved x y hx same))

/-- With a fixed case space and question, losing an answer requires a
    formerly separated pair which has become indistinguishable. -/
theorem lost_iff {before : S → X → O} {after : T → X → P}
    {answer : X → A} {scope : X → Prop} {oldShown : S → Prop} {newShown : T → Prop}
    (good : Enough before answer scope oldShown) :
    ¬ Enough after answer scope newShown ↔
      ∃ x y, scope x ∧ answer x ≠ answer y ∧ ¬ Agree before oldShown x y ∧ Agree after newShown x y := by
  constructor
  · intro lost
    obtain ⟨x,y,hx,diff,miss⟩ := (missed_iff _ _ _ _).mp lost
    refine ⟨x,y,hx,diff,fun eq => diff (good x y hx eq),?_⟩
    intro t ht
    exact Classical.byContradiction (fun ne => miss t ne ht)
  · rintro ⟨x,y,hx,diff,_,same⟩ enough
    exact diff (enough x y hx same)

end ViewEvidence
