import Init

/-!
Cases are possible complete tables. A signal is the reading a particular
reader can actually recover. Use a product for multiple answers. The proof
does not assume that rows in a chart are individually identifiable.
-/
namespace ViewEvidence

variable {X S V O A : Type}

def Agree (read : S → X → O) (shown : S → Prop) (x y : X) : Prop :=
  ∀ s, shown s → read s x = read s y

def Enough (read : S → X → O) (answer : X → A) (scope : X → Prop)
    (shown : S → Prop) : Prop :=
  ∀ x y, scope x → Agree read shown x y → answer x = answer y

def Breaks (read : S → X → O) (x y : X) (s : S) : Prop := read s x ≠ read s y

def Hits (read : S → X → O) (answer : X → A) (scope : X → Prop)
    (shown : S → Prop) : Prop :=
  ∀ x y, scope x → answer x ≠ answer y → ∃ s, shown s ∧ Breaks read x y s

/-- Current case uses a singleton scope. Reusable designs use every case. -/
theorem enough_iff_hits (read : S → X → O) (answer : X → A)
    (scope : X → Prop) (shown : S → Prop) :
    Enough read answer scope shown ↔ Hits read answer scope shown := by
  classical
  constructor
  · intro h x y hx neq
    apply Classical.byContradiction
    intro none
    apply neq
    apply h x y hx
    intro s hs
    exact Classical.byContradiction (fun ne => none ⟨s,hs,ne⟩)
  · intro h x y hx same
    apply Classical.byContradiction
    intro ne
    obtain ⟨s,hs,diff⟩ := h x y hx ne
    exact diff (same s hs)

/-- One unhit pair is a counterexample, even if all other cases agree. -/
theorem missed_iff (read : S → X → O) (answer : X → A)
    (scope : X → Prop) (shown : S → Prop) :
    ¬ Enough read answer scope shown ↔
      ∃ x y, scope x ∧ answer x ≠ answer y ∧ ∀ s, Breaks read x y s → ¬ shown s := by
  classical
  constructor
  · intro bad
    apply Classical.byContradiction
    intro none
    apply bad
    intro x y hx same
    exact Classical.byContradiction (fun ne =>
      none ⟨x,y,hx,ne,fun s diff hs => diff (same s hs)⟩)
  · rintro ⟨x,y,hx,ne,disjoint⟩ h
    obtain ⟨s,hs,diff⟩ := (enough_iff_hits _ _ _ _).mp h x y hx ne
    exact disjoint s diff hs

theorem reusable_iff (read : S → X → O) (answer : X → A) (shown : S → Prop) :
    Enough read answer (fun _ => True) shown ↔
      ∀ x, Enough read answer (fun z => z = x) shown := by
  constructor
  · intro all _ a b _ same
    exact all a b trivial same
  · intro each a b _ same
    exact each a a b rfl same

/-- A certificate transfers to every case in the same observable class. -/
theorem reuse {read : S → X → O} {answer : X → A} {shown : S → Prop} {x y : X}
    (h : Enough read answer (fun z => z = x) shown) (xy : Agree read shown x y) :
    Enough read answer (fun z => z = y) shown := by
  intro a b ha yb
  change a = y at ha
  subst a
  have xb : Agree read shown x b := fun s hs => (xy s hs).trans (yb s hs)
  exact (h x y rfl xy).symm.trans (h x b rfl xb)

def Exposes (shows : V → S → Prop) (chosen : V → Prop) (s : S) : Prop :=
  ∃ v, chosen v ∧ shows v s

def Remove (chosen : V → Prop) (v w : V) : Prop := chosen w ∧ w ≠ v

def PrivatePair (read : S → X → O) (answer : X → A) (scope : X → Prop)
    (shows : V → S → Prop) (chosen : V → Prop) (v : V) : Prop :=
  ∃ x y, scope x ∧ answer x ≠ answer y ∧
    (∃ s, shows v s ∧ Breaks read x y s) ∧
    ∀ w, chosen w → w ≠ v → ∀ s, shows w s → read s x = read s y

/-- A chart is indispensable precisely when its deletion exposes two
    disagreeing cases on which all the other displayed charts agree. -/
theorem private_iff {read : S → X → O} {answer : X → A} {scope : X → Prop}
    {shows : V → S → Prop} {chosen : V → Prop} {v : V}
    (good : Enough read answer scope (Exposes shows chosen)) :
    PrivatePair read answer scope shows chosen v ↔
      ¬ Enough read answer scope (Exposes shows (Remove chosen v)) := by
  classical
  constructor
  · rintro ⟨x,y,hx,diff,_,same⟩ less
    apply diff
    apply less x y hx
    rintro s ⟨w,⟨hw,ne⟩,hs⟩
    exact same w hw ne s hs
  · intro bad
    obtain ⟨x,y,hx,diff,miss⟩ := (missed_iff _ _ _ _).mp bad
    obtain ⟨s,⟨w,hw,hs⟩,dist⟩ := (enough_iff_hits _ _ _ _).mp good x y hx diff
    have eq : w = v := Classical.byContradiction (fun ne => miss s dist ⟨w,⟨hw,ne⟩,hs⟩)
    refine ⟨x,y,hx,diff,⟨s,eq ▸ hs,dist⟩,?_⟩
    intro u hu ne t ht
    exact Classical.byContradiction (fun d => miss t d ⟨u,⟨hu,ne⟩,ht⟩)

/-- With positive per-view effort, every view in a minimum-cost readable
    plan has such a witness. The converse would only show irredundancy. -/
theorem minimum_has_witness {read : S → X → O} {answer : X → A} {scope : X → Prop}
    {shows : V → S → Prop} {chosen : V → Prop} (cost : (V → Prop) → Nat)
    (good : Enough read answer scope (Exposes shows chosen))
    (cheapest : ∀ p, (∀ v, p v → chosen v) → Enough read answer scope (Exposes shows p) →
      cost chosen ≤ cost p)
    (drops : ∀ v, chosen v → cost (Remove chosen v) < cost chosen)
    (v : V) (hv : chosen v) :
    PrivatePair read answer scope shows chosen v := by
  apply (private_iff good).mpr
  intro reduced
  exact Nat.not_lt_of_ge (cheapest _ (fun _ h => h.1) reduced) (drops v hv)

/-- A lower-cost representation which supplies a superset of all readable
    signals can safely replace the old one within a fixed scope. -/
theorem more_evidence {read : S → X → O} {answer : X → A} {scope : X → Prop}
    {a b : S → Prop} (h : Enough read answer scope a) (more : ∀ s, a s → b s) :
    Enough read answer scope b := by
  intro x y hx same
  exact h x y hx (fun s hs => same s (more s hs))

/-- A lower bound needs more than a witness per selected chart. Every
    cheaper admissible arrangement, even a disjoint one, must collapse
    some differently answered pair. Costs can also count signals. -/
theorem minimum_iff {read : S → X → O} {answer : X → A} {scope : X → Prop}
    (shows : V → S → Prop) (chosen : V → Prop) (cost : (V → Prop) → Nat)
    (admissible : (V → Prop) → Prop)
    (good : Enough read answer scope (Exposes shows chosen)) (feasible : admissible chosen) :
    (admissible chosen ∧ Enough read answer scope (Exposes shows chosen) ∧
      ∀ p, admissible p → Enough read answer scope (Exposes shows p) → cost chosen ≤ cost p) ↔
    (∀ p, admissible p → cost p < cost chosen → ∃ x y, scope x ∧ answer x ≠ answer y ∧
      ∀ s, Breaks read x y s → ¬ Exposes shows p s) := by
  constructor
  · rintro ⟨_,_,h⟩ p hp lt
    apply (missed_iff _ _ _ _).mp
    intro covers
    exact Nat.not_lt_of_ge (h p hp covers) lt
  · intro h
    refine ⟨feasible,good,?_⟩
    intro p hp enough
    exact Nat.le_of_not_gt (fun lt => (missed_iff _ _ _ _).mpr (h p hp lt) enough)

end ViewEvidence
