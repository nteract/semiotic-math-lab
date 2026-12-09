namespace WindowReadings

-- Values and thresholds are ordered ranks. Every finite binary64 value is an
-- integer multiple of the smallest positive subnormal. Both zeros compare equal.
structure Bounds where
  minimum : Int
  maximum : Int
  deriving DecidableEq

def bounds (x : Int) : List Int → Bounds
  | [] => ⟨x, x⟩
  | y :: ys =>
    let tail := bounds y ys
    ⟨min x tail.minimum, max x tail.maximum⟩

inductive Quantifier where | any | all
inductive Endpoint where | minimum | maximum

def boundary : Quantifier → Endpoint
  | .any => .maximum
  | .all => .minimum

def Endpoint.read : Endpoint → Bounds → Int
  | .minimum, b => b.minimum
  | .maximum, b => b.maximum

def holds (q : Quantifier) (b : Bounds) (threshold : Int) : Prop :=
  threshold < (boundary q).read b

theorem any_iff (x : Int) (xs : List Int) (t : Int) :
    holds .any (bounds x xs) t ↔ ∃ v ∈ x :: xs, t < v := by
  induction xs generalizing x with
  | nil => simp [holds, boundary, Endpoint.read, bounds]
  | cons y ys ih =>
    change t < max x (bounds y ys).maximum ↔ _
    have tail := ih y
    change (t < (bounds y ys).maximum ↔ _) at tail
    have split : t < max x (bounds y ys).maximum ↔ t < x ∨ t < (bounds y ys).maximum := by omega
    rw [split, tail]
    simp

theorem all_iff (x : Int) (xs : List Int) (t : Int) :
    holds .all (bounds x xs) t ↔ ∀ v ∈ x :: xs, t < v := by
  induction xs generalizing x with
  | nil => simp [holds, boundary, Endpoint.read, bounds]
  | cons y ys ih =>
    change t < min x (bounds y ys).minimum ↔ _
    have tail := ih y
    change (t < (bounds y ys).minimum ↔ _) at tail
    have split : t < min x (bounds y ys).minimum ↔ t < x ∧ t < (bounds y ys).minimum := by omega
    rw [split, tail]
    simp

-- Observational minimality: preserving answers at EVERY threshold determines
-- both endpoints. This is a statement about information, not encoded byte size.
theorem answers_determine_bounds (a b : Bounds)
    (same : ∀ q t, holds q a t ↔ holds q b t) : a = b := by
  have lowerA := same .all a.minimum
  have lowerB := same .all b.minimum
  have upperA := same .any a.maximum
  have upperB := same .any b.maximum
  simp [holds, boundary, Endpoint.read] at lowerA lowerB upperA upperB
  have hmin : a.minimum = b.minimum := by omega
  have hmax : a.maximum = b.maximum := by omega
  cases a; cases b
  simp_all

theorem sum_count_insufficient :
    ¬ ∃ read : Int × Nat → Bool, ∀ a b : Int,
      read (a + b, 2) = decide (8 < max a b) := by
  rintro ⟨read, exact⟩
  have one : read (10, 2) = true := exact 0 10
  have two : read (10, 2) = false := exact 5 5
  simp_all

theorem range_cannot_locate_first :
    ¬ ∃ read : Bounds → Bool, ∀ a b : Int,
      read (bounds a [b]) = decide (8 < a) := by
  rintro ⟨read, exact⟩
  have one : read ⟨0, 10⟩ = true := exact 10 0
  have two : read ⟨0, 10⟩ = false := exact 0 10
  simp_all

-- Samples carry original positions. Keeping only strict record highs suffices
-- to find the earliest crossing at any threshold, including across ties.
abbrev Sample := Nat × Int

def firstAbove (t : Int) : List Sample → Option Nat
  | [] => none
  | (i, v) :: xs => if t < v then some i else firstAbove t xs

def recordsAfter (peak : Int) : List Sample → List Sample
  | [] => []
  | (i, v) :: xs =>
    if peak < v then (i, v) :: recordsAfter v xs else recordsAfter peak xs

def recordHighs : List Sample → List Sample
  | [] => []
  | (i, v) :: xs => (i, v) :: recordsAfter v xs

theorem suffix_first (xs : List Sample) (t peak : Int) (h : peak ≤ t) :
    firstAbove t (recordsAfter peak xs) = firstAbove t xs := by
  induction xs generalizing peak with
  | nil => rfl
  | cons p xs ih =>
    obtain ⟨i, v⟩ := p
    by_cases record : peak < v
    · by_cases crossed : t < v
      · simp [recordsAfter, firstAbove, record, crossed]
      · simp [recordsAfter, firstAbove, record, crossed, ih v (by omega)]
    · have below : ¬ t < v := by omega
      simp [recordsAfter, firstAbove, record, below, ih peak h]

theorem records_preserve_first (xs : List Sample) (t : Int) :
    firstAbove t (recordHighs xs) = firstAbove t xs := by
  cases xs with
  | nil => rfl
  | cons p xs =>
    obtain ⟨i, v⟩ := p
    by_cases crossed : t < v
    · simp [recordHighs, firstAbove, crossed]
    · simp [recordHighs, firstAbove, crossed, suffix_first xs t v (by omega)]

-- The links in a row address the full index. Slicing never renumbers a row.
def page (rows : Array α) (offset limit : Nat) : Array α :=
  rows.extract offset (offset + limit)

theorem page_lookup (rows : Array α) (offset limit i : Nat) :
    (page rows offset limit)[i]? =
      (if i < limit ∧ offset + i < rows.size then rows[offset + i]? else none) := by
  rw [page, Array.getElem?_extract]
  split <;> split <;> first | rfl | omega

theorem page_visit_bound (rows : Array α) (offset limit : Nat) :
    (page rows offset limit).size = min limit (rows.size - offset) := by
  rw [page, Array.size_extract]
  omega

end WindowReadings
