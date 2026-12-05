import Std

/-! Exact signed stack offsets at one sample, and containment of a longitude
interval in one copy of the world. Coordinates use a common integral unit. -/
namespace HeadlessGeometry

def positive : List Int → Int
  | [] => 0
  | v :: vs => max v 0 + positive vs

def negative : List Int → Int
  | [] => 0
  | v :: vs => min v 0 + negative vs

/-- Earlier layers account for every signed unit exactly once. -/
theorem stack_conserves (vs : List Int) : positive vs + negative vs = vs.sum := by
  induction vs with
  | nil => rfl
  | cons v vs ih =>
    simp only [positive, negative, List.sum_cons]
    rcases Int.le_total 0 v with h | h
    · rw [Int.max_eq_left h, Int.min_eq_right h]
      omega
    · rw [Int.max_eq_right h, Int.min_eq_left h]
      omega

/-- A layer crossing zero contributes to neither stack at the crossing. -/
theorem zero_keeps_offsets (vs : List Int) :
    positive (0 :: vs) = positive vs ∧ negative (0 :: vs) = negative vs := by
  simp [positive, negative]

/-- Distinct world copies of a nonempty interval cannot both fit within
an exterior at most one world wide. Offsets separated by a positive whole
number of periods are separated by at least one period. -/
theorem world_copy_separation (west east left right a b period : Int)
    (nonempty : left < right) (width : east - west ≤ period)
    (first : west ≤ left + a) (last : right + b ≤ east) :
    b - a < period := by omega

end HeadlessGeometry
