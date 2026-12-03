import Std

namespace ChartGrounding

structure Inputs (Truth Count : Type) where
  sameSource : Truth
  complete : Truth
  needsComplete : Truth
  matched : Count
  required : Count
  numeric : Count
  needsNumeric : Truth

abbrev Observation := Inputs Bool Nat

structure Connectives (Truth Count : Type) where
  neg : Truth → Truth
  conj : Truth → Truth → Truth
  disj : Truth → Truth → Truth
  lt : Count → Count → Truth

inductive Guard where
  | stale | missingCoverage | missingTarget | missingNumeric
  deriving DecidableEq, Repr

inductive Decision where
  | staleSource | incomplete | notFound | nonNumeric | answered
  deriving DecidableEq, Repr

def Guard.expression (logic : Connectives Truth Count) (o : Inputs Truth Count) : Guard → Truth
  | .stale => logic.neg o.sameSource
  | .missingCoverage => logic.conj (logic.neg o.complete) (logic.disj o.needsComplete (logic.lt o.matched o.required))
  | .missingTarget => logic.lt o.matched o.required
  | .missingNumeric => logic.conj o.needsNumeric (logic.lt o.numeric o.matched)

def Guard.test (o : Observation) (g : Guard) : Bool :=
  g.expression ⟨Bool.not, Bool.and, Bool.or, fun a b => decide (a < b)⟩ o

def rules : List (Guard × Decision) :=
  [(.stale, .staleSource), (.missingCoverage, .incomplete),
   (.missingTarget, .notFound), (.missingNumeric, .nonNumeric)]

def runRules (o : Observation) : List (Guard × Decision) → Decision
  | [] => .answered
  | (guard, reason) :: rest => if guard.test o then reason else runRules o rest

def assess (o : Observation) := runRules o rules

theorem answered_iff (o : Observation) :
    assess o = .answered ↔
      o.sameSource = true ∧ (o.needsComplete = true → o.complete = true) ∧
      o.required ≤ o.matched ∧ (o.needsNumeric = true → o.matched ≤ o.numeric) := by
  cases o with | mk s c g m r n q =>
    cases s <;> cases c <;> cases g <;> cases q <;>
      by_cases hm : m < r <;> by_cases hn : n < m <;>
      simp [assess, rules, runRules, Guard.test, Guard.expression, hm, hn] <;> omega

theorem stale_iff (o : Observation) :
    assess o = .staleSource ↔ o.sameSource = false := by
  simp [assess, rules, runRules, Guard.test, Guard.expression]
  split <;> simp_all
  split <;> simp_all
  split <;> simp_all

theorem absent_iff (o : Observation) :
    assess o = .notFound ↔ o.sameSource = true ∧ o.complete = true ∧ o.matched < o.required := by
  cases o with | mk s c g m r n q =>
    cases s <;> cases c <;> cases g <;> cases q <;>
      by_cases hm : m < r <;> by_cases hn : n < m <;>
      simp [assess, rules, runRules, Guard.test, Guard.expression, hm, hn]

theorem insufficient_iff (o : Observation) :
    assess o = .incomplete ↔ o.sameSource = true ∧ o.complete = false ∧
      (o.needsComplete = true ∨ o.matched < o.required) := by
  cases o with | mk s c g m r n q =>
    cases s <;> cases c <;> cases g <;> cases q <;>
      by_cases hm : m < r <;> by_cases hn : n < m <;>
      simp [assess, rules, runRules, Guard.test, Guard.expression, hm, hn]

theorem nonNumeric_iff (o : Observation) :
    assess o = .nonNumeric ↔ o.sameSource = true ∧
      (o.needsComplete = true → o.complete = true) ∧ o.required ≤ o.matched ∧
      o.needsNumeric = true ∧ o.numeric < o.matched := by
  cases o with | mk s c g m r n q =>
    cases s <;> cases c <;> cases g <;> cases q <;>
      by_cases hm : m < r <;> by_cases hn : n < m <;>
      simp [assess, rules, runRules, Guard.test, Guard.expression, hm, hn] <;> omega

def fromTargets (ids : List α) (present numeric : α → Bool) (sameSource complete global needsNumeric : Bool) :
    Observation :=
  let found := ids.filter present
  ⟨sameSource, complete, global, found.length, ids.length, (found.filter numeric).length, needsNumeric⟩

private theorem every_survives {ids : List α} {p : α → Bool}
    (all : ids.length ≤ (ids.filter p).length) : ∀ id ∈ ids, p id = true := by
  induction ids with
  | nil => simp
  | cons head rest ih =>
    cases h : p head with
    | false =>
      have bounded := List.length_filter_le p rest
      simp [List.filter, h] at all
      omega
    | true =>
      have tail : rest.length ≤ (rest.filter p).length := by simpa [List.filter, h] using all
      simpa [h] using ih tail

/-- Count comparisons establish an individual witness for every requested ID,
including a numeric observation when the caller requested arithmetic. -/
theorem every_answered_target {ids : List α} {present numeric : α → Bool} {s c g q : Bool}
    (answer : assess (fromTargets ids present numeric s c g q) = .answered) :
    ∀ id ∈ ids, present id = true ∧ (q = true → numeric id = true) := by
  obtain ⟨_, _, found, numbers⟩ := (answered_iff _).mp answer
  intro id member
  have observed := every_survives found id member
  exact ⟨observed, fun requested => every_survives (numbers requested) id (List.mem_filter.mpr ⟨member, observed⟩)⟩

/-- A reader with a proper prefix and even the exact total cannot determine
whether a fresh ID occurs in the full chart. Both completions add one row. -/
theorem absence_requires_evidence [DecidableEq α] (seen : List α) (fresh alternate : α)
    (unseen : fresh ∉ seen) (diff : fresh ≠ alternate) :
    ¬ ∃ reader : List α → Nat → Bool, ∀ suffix : List α,
      reader seen (seen.length + suffix.length) = decide (fresh ∈ seen ++ suffix) := by
  rintro ⟨reader, spec⟩
  have yes := spec [fresh]
  have no := spec [alternate]
  simp [unseen, diff] at yes no
  simp_all

/-- The largest numerical value has the same ambiguity. The unseen value can
exceed every already observed value and any prediction from the prefix. -/
theorem maximum_requires_evidence (seen : List Nat) :
    ¬ ∃ reader : List Nat → Nat → Nat, ∀ n : Nat,
      reader seen (seen.length + 1) = max (seen.foldl max 0) n := by
  rintro ⟨reader, spec⟩
  have h := spec (reader seen (seen.length + 1) + 1)
  omega

end ChartGrounding
