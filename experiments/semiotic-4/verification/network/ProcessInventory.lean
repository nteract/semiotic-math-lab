import Std

namespace ProcessInventory

/-- Signed cumulative flows in chronological order, including the empty prefix. -/
def prefixes : List Int → List Int
  | [] => [0]
  | x :: xs => 0 :: (prefixes xs).map (x + ·)

def need : List Int → Int
  | [] => 0
  | x :: xs => max 0 (need xs - x)

def feasible (s : Int) (xs : List Int) := ∀ p ∈ prefixes xs, 0 ≤ s + p

theorem minimumOpening (s : Int) (xs : List Int) :
    feasible s xs ↔ need xs ≤ s := by
  induction xs generalizing s with
  | nil => simp [feasible, prefixes, need]
  | cons x xs ih =>
    have step : feasible s (x :: xs) ↔ 0 ≤ s ∧ feasible (s + x) xs := by
      simp [feasible, prefixes, Int.add_assoc]
    rw [step, ih, need]
    omega

/-- Net balance and lowest and highest prefixes, including the empty one.
This is the left-to-right scan in process_inventory.rs. -/
def scan (net low high : Int) : List Int → Int × Int × Int
  | [] => (net, low, high)
  | x :: xs => scan (net+x) (min low (net+x)) (max high (net+x)) xs

theorem scan_spec (xs : List Int) (net low high : Int)
    (l : low ≤ net) (h : net ≤ high) :
    scan net low high xs =
      (net + xs.sum, min low (net - need xs), max high (net + need (xs.map (fun v => -v)))) := by
  induction xs generalizing net low high with
  | nil => simp [scan, need, Int.min_eq_left l, Int.max_eq_left h]
  | cons x xs ih =>
    rw [scan, ih _ _ _ (by omega) (by omega)]
    simp only [List.sum_cons, List.map_cons, need]
    have nonneg (ys : List Int) : 0 ≤ need ys := by cases ys <;> rw [need] <;> omega
    have := nonneg xs
    have := nonneg (xs.map (fun v => -v))
    simp only [Prod.mk.injEq]
    omega

theorem scan_minimum (xs : List Int) (s : Int) :
    feasible s xs ↔ -(scan 0 0 0 xs).2.1 ≤ s := by
  rw [minimumOpening, scan_spec xs 0 0 0 (by decide) (by decide)]
  have h : 0 ≤ need xs := by cases xs <;> rw [need] <;> omega
  simp only
  omega

/-- Increasing the opening to any other feasible amount cannot reduce
the maximum occupied height. -/
theorem peak_minimum (xs : List Int) (s : Int) (ok : feasible s xs) :
    (scan 0 0 0 xs).2.2 - (scan 0 0 0 xs).2.1 ≤ (scan s s s xs).2.2 := by
  have h := (scan_minimum xs s).mp ok
  rw [scan_spec xs 0 0 0 (by decide) (by decide)] at h
  rw [scan_spec xs 0 0 0 (by decide) (by decide), scan_spec xs s s s (by omega) (by omega)]
  simp only at *
  omega

def capacity (xs : List Int) := (scan 0 0 0 xs).2.2 - (scan 0 0 0 xs).2.1

/-- Each competing lane can choose its own feasible opening and any
additional slack. Its full reserved height must contain every event. -/
inductive Fits : List (List Int) → Int → Prop
  | empty {slack : Int} (ok : 0 ≤ slack) : Fits [] slack
  | lane {xs : List Int} {rest : List (List Int)} {opening space tail : Int}
      (ok : feasible opening xs) (room : (scan opening opening opening xs).2.2 ≤ space)
      (more : Fits rest tail) : Fits (xs :: rest) (space + tail)

theorem leastCapacity (lanes : List (List Int)) :
    Fits lanes (lanes.map capacity).sum ∧
    ∀ reserved, Fits lanes reserved → (lanes.map capacity).sum ≤ reserved := by
  constructor
  · induction lanes with
    | nil => exact .empty (by decide)
    | cons xs ys ih =>
      simp only [List.map_cons, List.sum_cons]
      apply Fits.lane (opening := -(scan 0 0 0 xs).2.1) _ _ ih
      · rw [scan_minimum]; omega
      · unfold capacity
        rw [scan_spec xs 0 0 0 (by decide) (by decide), scan_spec _ _ _ _ (by omega) (by omega)]
        simp only
        omega
  · intro reserved fits
    induction fits with
    | empty ok => exact ok
    | lane ok room _ ih =>
      have bound := peak_minimum _ _ ok
      simp only [List.map_cons, List.sum_cons, capacity] at *
      omega

/-- The scale is maximal given fixed lane envelopes, common value units and
a prescribed separation budget. The feasible inequality is in plot units. -/
theorem maximumScale (capacity budget unit : Rat) (pos : 0 < capacity)
    (fit : capacity * unit = budget) :
    capacity * unit ≤ budget ∧ ∀ u : Rat, capacity * u ≤ budget → u ≤ unit := by
  refine ⟨by grind, fun u h => Rat.le_of_mul_le_mul_left ?_ pos⟩
  grind

/-- Optimal positioning within a nonempty run. A boundary's stack can
slide between offsets zero and the unused lane height. An unchanged
block has preferred next offset x + shift, where shift is the outgoing
upper ports minus the incoming upper ports at the next boundary. -/
def clip (a b y : Int) := min b (max a y)
def travel (x y : Int) := max (x-y) (y-x)
def gap (a b y : Int) := max 0 (max (a-y) (y-b))

/-- For any proposed following offset y, clipping y gives a realizable
minimum-cost predecessor. This is the invariant used by the reverse pass. -/
structure Best (P : Int → Int → Prop) (a b cost : Int) : Prop where
  ordered : a ≤ b
  attain : ∀ y, P (clip a b y) cost
  lower : ∀ x e, P x e → ∀ y, cost + gap a b y ≤ e + travel x y

theorem first (room : Int) (ok : 0 ≤ room) :
    Best (fun x e => 0 ≤ x ∧ x ≤ room ∧ e = 0) 0 room 0 := by
  constructor
  · exact ok
  · intro y; unfold clip; omega
  · intro x e hx y; unfold gap travel; omega

def More (P : Int → Int → Prop) (shift room x cost : Int) :=
  0 ≤ x ∧ x ≤ room ∧ ∃ p e, P p e ∧ cost = e + travel (p + shift) x

private theorem projection (a b room y : Int) (h : a ≤ b) (r : 0 ≤ room) :
    let z := clip (clip 0 room a) (clip 0 room b) y
    0 ≤ z ∧ z ≤ room ∧ gap a b z = max 0 (max (-b) (a-room)) := by
  simp only [gap, clip]
  omega

private theorem cost_step (a b room x y : Int) (h : a ≤ b) (r : 0 ≤ x) (s : x ≤ room) :
    max 0 (max (-b) (a-room)) + gap (clip 0 room a) (clip 0 room b) y ≤
    gap a b x + travel x y := by
  unfold gap clip travel
  omega

theorem extend {P : Int → Int → Prop} {a b cost : Int} (best : Best P a b cost)
    (shift room : Int) (ok : 0 ≤ room) :
    Best (More P shift room) (clip 0 room (a+shift)) (clip 0 room (b+shift))
      (cost + max 0 (max (-(b+shift)) (a+shift-room))) := by
  have ab := best.ordered
  constructor
  · unfold clip; omega
  · intro y
    let z := clip (clip 0 room (a+shift)) (clip 0 room (b+shift)) y
    obtain ⟨l,u,g⟩ := projection (a+shift) (b+shift) room y (by omega) ok
    refine ⟨l,u,_,cost,best.attain (z-shift),?_⟩
    change gap (a+shift) (b+shift) z = _ at g
    change _ = cost + travel (clip a b (z-shift)+shift) z
    have dist : travel (clip a b (z-shift)+shift) z = gap (a+shift) (b+shift) z := by
      unfold travel clip gap
      omega
    rw [dist, g]
  · intro x e hx y
    obtain ⟨l,u,p,t,hp,eq⟩ := hx
    have prev := best.lower p t hp (x-shift)
    have step := cost_step (a+shift) (b+shift) room x y (by omega) l u
    unfold gap travel at *
    omega

theorem optimalTravel {P : Int → Int → Prop} {a b cost : Int} (best : Best P a b cost) :
    P (clip a b ((a+b)/2)) cost ∧ ∀ x e, P x e → cost ≤ e := by
  refine ⟨best.attain _, ?_⟩
  intro x e hx
  have := best.lower x e hx x
  unfold gap travel at this
  omega

def ease (t : Rat) := t*t*(3-2*t)

theorem sweep (t : Rat) (h : 0 ≤ t) (u : t ≤ 1) : 0 ≤ ease t ∧ ease t ≤ 1 := by
  have a := Rat.mul_nonneg (Rat.mul_nonneg h h) (show 0 ≤ 3-2*t by grind)
  have b : 0 ≤ 1-t := by grind
  have c := Rat.mul_nonneg (Rat.mul_nonneg b b) (show 0 ≤ 1+2*t by grind)
  unfold ease
  constructor <;> grind

def center (a b t : Rat) := a + (b-a)*ease t

def bezier (a b c d t : Rat) :=
  (1-t)^3*a + 3*(1-t)^2*t*b + 3*(1-t)*t^2*c + t^3*d

/-- Controls one third of the way in from each end make time affine and
the ordinate exactly the polynomial used by the hit test. -/
theorem bezier_hit (a b x dx t : Rat) :
    bezier x (x+dx) (x+2*dx) (x+3*dx) t = x+3*dx*t ∧
    bezier a a b b t = center a b t := by
  unfold bezier center ease
  constructor <;> grind

theorem hermiteShape (a b t : Rat) :
    center a b t = a + (3*(b-a))*t^2 + (-2*(b-a))*t^3 ∧
    2*(3*(b-a))*1 + 3*(-2*(b-a))*1^2 = 0 := by
  unfold center ease
  constructor <;> grind

theorem verticalWidth (a b half t : Rat) :
    center (a+half) (b+half) t - center (a-half) (b-half) t = 2*half := by
  unfold center
  grind

/-- A Hermite span of duration h, displacement d, and end velocities v,w.
The squared-acceleration cost is specified in closed form with denominators
cleared by h³. No sampling or bound on the number of knots is used. -/
def numerator (h d v w : Rat) := 3*(2*d-h*(v+w))^2 + (h*(w-v))^2

/-- A local Hermite polynomial v*x + b*x² + a*x³. Its acceleration
is 2*b + 6*a*x. Integrating the square termwise gives this cost. -/
theorem hermiteCost (h v b a : Rat) :
    numerator h (v*h+b*h^2+a*h^3) v (v+2*b*h+3*a*h^2) =
    (4*b^2*h + 12*b*a*h^2 + 12*a^2*h^3)*h^3 := by
  unfold numerator
  grind

structure Knot where
  t : Rat
  y : Rat
  v : Rat

inductive Spline : Knot → Knot → Rat → Prop
  | stop (p : Knot) : Spline p p 0
  | step {p q r : Knot} {cost tail : Rat}
      (elapsed : 0 < q.t-p.t)
      (energy : cost*(q.t-p.t)^3 = numerator (q.t-p.t) (q.y-p.y) p.v q.v)
      (rest : Spline q r tail) : Spline p r (cost+tail)

def potential (d : Rat) (p : Knot) :=
  12*d*(1-2*p.t)*p.v + 24*d*p.y - 12*d^2*p.t*(3-6*p.t+4*p.t^2)

private theorem square (x : Rat) : 0 ≤ x^2 := by
  by_cases h : 0 ≤ x
  · have := Rat.mul_nonneg h h
    grind
  · have g : 0 ≤ -x := by grind
    have := Rat.mul_nonneg g g
    grind

set_option maxHeartbeats 2000000 in
private theorem segment (d t y v h z w : Rat) :
    (potential d ⟨t+h,y+z,w⟩ - potential d ⟨t,y,v⟩)*h^3 ≤ numerator h z v w := by
  have a := square (2*z-h*(v+w)-2*d*h^3)
  have b := square (h*(w-v)-6*d*h^2*(1-2*t-h))
  simp only [potential, numerator]
  grind

theorem telescope (d : Rat) (p q : Knot) (cost : Rat) (s : Spline p q cost) :
    potential d q - potential d p ≤ cost := by
  induction s with
  | stop => grind
  | @step p r q e tail pos energy rest ih =>
    have seg := segment d p.t p.y p.v (r.t-p.t) (r.y-p.y) r.v
    have eq : (⟨p.t+(r.t-p.t), p.y+(r.y-p.y), r.v⟩ : Knot) = r := by
      congr 1 <;> grind
    rw [eq, ← energy] at seg
    have positive : 0 < (r.t-p.t)^3 := by
      have := Rat.mul_pos (Rat.mul_pos pos pos) pos
      grind
    have bound : potential d r - potential d p ≤ e := Rat.le_of_mul_le_mul_right seg positive
    grind

/-- The single smoothstep attains the global minimum over all finite
piecewise cubic competitors with the same end heights and horizontal tangents. -/
theorem minimumBending (d : Rat) :
    Spline ⟨0,0,0⟩ ⟨1,d,0⟩ (12*d^2) ∧
    ∀ e : Rat, Spline ⟨0,0,0⟩ ⟨1,d,0⟩ e → 12*d^2 ≤ e := by
  constructor
  · have span : Spline ⟨0,0,0⟩ ⟨1,d,0⟩ (12*d^2 + 0) :=
      .step (q := ⟨1,d,0⟩) (by change (0:Rat) < 1-0; grind) (by simp only [numerator]; grind) (.stop _)
    rw [Rat.add_zero] at span
    exact span
  · intro e path
    have := telescope d _ _ _ path
    simp only [potential] at this
    grind

end ProcessInventory
