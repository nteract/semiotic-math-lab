import Disclosure

namespace Margin
open Publication Disclosure ViewEvidence

inductive Cell where
  | oldLeft | oldRight | newLeft | newRight
  deriving DecidableEq
open Cell

abbrev Totals := Cell → Int

def bars (a b c d : Int) : Totals
  | oldLeft => a
  | oldRight => b
  | newLeft => c
  | newRight => d

def shift (t : Totals) : Int :=
  (t newLeft - t newRight) - (t oldLeft - t oldRight)

def swing (t : Totals) := (shift t).natAbs

def revised (t : Totals) (l r : Int) : Totals :=
  bars (t oldLeft) (t oldRight) (t newLeft + l) (t newRight + r)

theorem deltas (t : Totals) :
    shift t = (t newLeft - t oldLeft) - (t newRight - t oldRight) := by
  unfold shift
  omega

/-- An equal move from left to right changes the signed gap by twice the amount. -/
theorem move (t : Totals) (n : Int) :
    shift (revised t (-n) n) = shift t - 2 * n := by
  simp [shift, revised, bars]
  omega

theorem reverse (a b c d : Int) :
    swing (bars a b c d) = swing (bars b a d c) := by
  have h : shift (bars a b c d) = -shift (bars b a d c) := by
    simp [shift, bars]
    omega
  simp [swing, h]

/-- Hiding contributors preserves the answer when each published total
    still covers the full group. -/
theorem partial_totals (rows : Cell → List Input) (visible : Cell → String → Bool) :
    swing (fun k => (disclose (visible k) (rows k)).total) = swing (fun k => net (rows k)) := by
  rfl

/-- In the unrestricted integer model, for a catalog of individual totals,
    every cell is needed even if we only ask how far the lead moved. -/
theorem required (shown : Cell → Prop) :
    Enough (fun k (t : Totals) => t k) swing (fun _ => True) shown ↔ ∀ k, shown k := by
  constructor
  · intro enough k
    apply Classical.byContradiction
    intro absent
    have eq := enough (fun _ => 0) (fun j => if j = k then 1 else 0) trivial (by
      intro j hj
      have ne : j ≠ k := fun h => absent (h ▸ hj)
      simp [ne])
    cases k <;> simp [swing, shift] at eq
  · intro all x y _ same
    exact congrArg swing (funext fun k => same k (all k))

/-- Transfer to a new view by recovering the four totals. A view need
    not disclose a contributor ID to determine the swing. -/
theorem recover {S X O : Type} (read : S → X → O) (shown : S → Prop)
    (totals : X → Totals) (scope : X → Prop)
    (recoverable : ∀ x y, scope x → Agree read shown x y → ∀ k, totals x k = totals y k) :
    Enough read (fun x => swing (totals x)) scope shown := by
  apply transfer totals ((required (fun _ => True)).mpr (fun _ => trivial))
  · exact fun _ _ => trivial
  · exact fun x y hx eq k _ => recoverable x y hx eq k
  · exact fun _ _ _ h => h

end Margin
