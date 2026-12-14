import Init

/-!
A chevron discloses a sector of headings, without a magnitude. Coordinates
and velocities are integers in a common positive unit (finite binary64
values, for instance, are integer multiples of 2^(-1074)). No claim here
about conversion, projection of physical data, rounding or perception.
-/
namespace MotionEvidence

structure Vec where
  x : Int
  y : Int

def dot (d v : Vec) : Int := d.x * v.x + d.y * v.y

/-- Membership includes both boundary rays but excludes a zero mixture. -/
def Sector (l r v : Vec) : Prop :=
  ∃ k a b : Int, 0 < k ∧ 0 ≤ a ∧ 0 ≤ b ∧ 0 < a + b ∧
    k * v.x = a * l.x + b * r.x ∧ k * v.y = a * l.y + b * r.y

/-- Each of the four axial sectors in its signed, possibly permuted basis.
    The transverse coordinate may have either sign. -/
theorem axial {u v : Int} (hu : 0 < u) (low : -u ≤ 2*v) (high : 2*v ≤ u) :
    Sector ⟨2,-1⟩ ⟨2,1⟩ ⟨u,v⟩ := by
  refine ⟨4, u-2*v, u+2*v, ?_⟩
  simp only
  omega

/-- In the signed basis of the diagonal sector, both coordinates are positive. -/
theorem diagonal {u v : Int} (low : v < 2*u) (high : u < 2*v) :
    Sector ⟨2,1⟩ ⟨1,2⟩ ⟨u,v⟩ := by
  refine ⟨3, 2*u-v, 2*v-u, ?_⟩
  simp only
  omega

theorem reflect (l r v : Vec) (h : Sector l r v) (s t : Int) :
    Sector ⟨s*l.x,t*l.y⟩ ⟨s*r.x,t*r.y⟩ ⟨s*v.x,t*v.y⟩ := by
  obtain ⟨k,a,b,hk,ha,hb,hab,hx,hy⟩ := h
  refine ⟨k,a,b,hk,ha,hb,hab,?_,?_⟩ <;> simp only <;> grind

theorem swap (l r v : Vec) (h : Sector l r v) :
    Sector ⟨l.y,l.x⟩ ⟨r.y,r.x⟩ ⟨v.y,v.x⟩ := by
  obtain ⟨k,a,b,hk,ha,hb,hab,hx,hy⟩ := h
  exact ⟨k,a,b,hk,ha,hb,hab,hy,hx⟩

theorem sector_positive {d l r v : Vec} (hv : Sector l r v)
    (hl : 0 < dot d l) (hr : 0 < dot d r) : 0 < dot d v := by
  obtain ⟨k,a,b,hk,ha,hb,hab,hx,hy⟩ := hv
  have linear : k * dot d v = a * dot d l + b * dot d r := by
    unfold dot
    grind
  have al := Int.mul_le_mul_of_nonneg_left (show 1 ≤ dot d l by omega) ha
  have br := Int.mul_le_mul_of_nonneg_left (show 1 ≤ dot d r by omega) hb
  by_cases bad : 0 < dot d v
  · exact bad
  have neg := Int.mul_le_mul_of_nonneg_left (show dot d v ≤ 0 by omega) (show 0 ≤ k by omega)
  omega

def neg (v : Vec) : Vec := ⟨-v.x,-v.y⟩

theorem reverse_dot (d v : Vec) : dot (neg d) v = -dot d v := by
  simp [dot, neg, Int.neg_mul, Int.neg_add]

/-- d points from A to B. This is minus half the local squared-gap rate.
    Positive means closing. It makes no prediction about a future crossing. -/
def closingRate (d a b : Vec) := dot d a - dot d b

theorem closing {d al ar bl br a b : Vec} (ha : Sector al ar a) (hb : Sector bl br b)
    (al' : 0 < dot d al) (ar' : 0 < dot d ar)
    (bl' : 0 < dot (neg d) bl) (br' : 0 < dot (neg d) br) :
    0 < closingRate d a b := by
  have pos := sector_positive ha al' ar'
  have pos' := sector_positive hb bl' br'
  rw [reverse_dot] at pos'
  unfold closingRate
  omega

theorem opening {d al ar bl br a b : Vec} (ha : Sector al ar a) (hb : Sector bl br b)
    (al' : dot d al < 0) (ar' : dot d ar < 0)
    (bl' : dot (neg d) bl < 0) (br' : dot (neg d) br < 0) :
    closingRate d a b < 0 := by
  have pos := sector_positive (d := neg d) ha (by rw [reverse_dot]; omega) (by rw [reverse_dot]; omega)
  rw [reverse_dot] at pos bl' br'
  have pos' := sector_positive (d := d) hb (by omega) (by omega)
  unfold closingRate
  omega

/-- If the two inward projections disagree, two strictly positive choices
    of speed factors give opposite answers with identical exact headings. -/
theorem speed_matters {p q : Int} (hp : 0 < p) (hq : q < 0) :
    ∃ a b c d : Int, 0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧
      0 < a*p + b*q ∧ c*p + d*q < 0 := by
  have pos := Int.mul_pos hp (show 0 < -q by omega)
  refine ⟨-2*q, p, -q, 2*p, by omega, hp, by omega, by omega, ?_, ?_⟩ <;> grind

def scale (n : Int) (v : Vec) : Vec := ⟨n*v.x, n*v.y⟩

theorem scale_dot (d v : Vec) (n : Int) : dot d (scale n v) = n * dot d v := by
  unfold dot scale
  simp only
  grind

theorem scale_left {n : Int} (hn : 0 < n) (l r : Vec) : Sector l r (scale n l) := by
  refine ⟨1,n,0,by omega,by omega,by omega,by omega,?_,?_⟩ <;> simp [scale]

theorem scale_right {n : Int} (hn : 0 < n) (l r : Vec) : Sector l r (scale n r) := by
  refine ⟨1,0,n,by omega,by omega,by omega,by omega,?_,?_⟩ <;> simp [scale]

theorem sector_nonnegative {d l r v : Vec} (hv : Sector l r v)
    (hl : 0 ≤ dot d l) (hr : 0 ≤ dot d r) : 0 ≤ dot d v := by
  obtain ⟨k,a,b,hk,ha,hb,hab,hx,hy⟩ := hv
  have linear : k * dot d v = a * dot d l + b * dot d r := by unfold dot; grind
  have al := Int.mul_nonneg ha hl
  have br := Int.mul_nonneg hb hr
  by_cases bad : 0 ≤ dot d v
  · exact bad
  have neg := Int.mul_pos hk (show 0 < -dot d v by omega)
  rw [Int.mul_neg] at neg
  omega

/-- A negative projection can dominate any fixed contribution by increasing
    the speed on just that boundary ray. -/
theorem necessary {p q : Int} (h : ∀ m n : Int, 0 < m → 0 < n → 0 < m*p + n*q) :
    0 ≤ p ∧ 0 ≤ q ∧ 0 < p + q := by
  have h1 := h 1 1 (by decide) (by decide)
  simp only [Int.one_mul] at h1
  by_cases hp : p < 0
  · have hn := h (q+1) 1 (by omega) (by omega)
    have bad := Int.mul_le_mul_of_nonneg_left (show p ≤ -1 by omega) (show 0 ≤ q+1 by omega)
    simp at hn bad
    omega
  by_cases hq : q < 0
  · have hn := h 1 (p+1) (by omega) (by omega)
    have bad := Int.mul_le_mul_of_nonneg_left (show q ≤ -1 by omega) (show 0 ≤ p+1 by omega)
    simp at hn bad
    omega
  omega

def certifies (p q s t : Int) : Prop :=
  0 ≤ p ∧ 0 ≤ q ∧ 0 ≤ s ∧ 0 ≤ t ∧ ((0 < p ∧ 0 < q) ∨ (0 < s ∧ 0 < t))

/-- Exact criterion for two closed sectors, allowing arbitrary positive
    rescaling of either velocity. In particular, one tangent boundary is
    harmless if the other sector is strictly inward. -/
theorem closing_iff (d al ar bl br : Vec) :
    (∀ a b : Vec, Sector al ar a → Sector bl br b → 0 < closingRate d a b) ↔
      certifies (dot d al) (dot d ar) (dot (neg d) bl) (dot (neg d) br) := by
  constructor
  · intro h
    have edge (u v : Vec)
        (ha : ∀ n : Int, 0 < n → Sector al ar (scale n u))
        (hb : ∀ n : Int, 0 < n → Sector bl br (scale n v)) :
        0 ≤ dot d u ∧ 0 ≤ dot (neg d) v ∧ 0 < dot d u + dot (neg d) v := by
      apply necessary
      intro m n hm hn
      have pos := h _ _ (ha m hm) (hb n hn)
      unfold closingRate at pos
      rw [scale_dot, scale_dot] at pos
      rw [reverse_dot, Int.mul_neg]
      omega
    have ll := edge al bl (fun _ h => scale_left h _ _) (fun _ h => scale_left h _ _)
    have lr := edge al br (fun _ h => scale_left h _ _) (fun _ h => scale_right h _ _)
    have rl := edge ar bl (fun _ h => scale_right h _ _) (fun _ h => scale_left h _ _)
    have rr := edge ar br (fun _ h => scale_right h _ _) (fun _ h => scale_right h _ _)
    unfold certifies
    omega
  · rintro ⟨hp,hq,hs,ht,h⟩ a b ha hb
    have pa := sector_nonnegative ha hp hq
    have pb := sector_nonnegative hb hs ht
    rw [reverse_dot] at pb
    unfold closingRate
    cases h with
    | inl h =>
      have pos := sector_positive ha h.1 h.2
      omega
    | inr h =>
      have pos := sector_positive hb h.1 h.2
      rw [reverse_dot] at pos
      omega

theorem opening_iff (d al ar bl br : Vec) :
    (∀ a b : Vec, Sector al ar a → Sector bl br b → closingRate d a b < 0) ↔
      certifies (-(dot d al)) (-(dot d ar)) (-(dot (neg d) bl)) (-(dot (neg d) br)) := by
  have reverse : ∀ a b, closingRate (neg d) a b = -closingRate d a b := by
    intro a b
    unfold closingRate
    rw [reverse_dot, reverse_dot]
    omega
  simpa only [reverse, Int.neg_pos, reverse_dot] using closing_iff (neg d) al ar bl br

end MotionEvidence
