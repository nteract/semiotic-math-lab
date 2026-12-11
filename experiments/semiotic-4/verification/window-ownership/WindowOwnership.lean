import Init

namespace WindowOwnership

-- Endpoints and observations are ordered ranks. The replay maps finite IEEE
-- binary64 values to ranks by their bits, identifying the two signed zeros.
def Ordered (edge : Int → Int) : Prop := ∀ i j, i ≤ j → edge i ≤ edge j

-- Multiplication by a positive hop in exact dyadic units, followed by an
-- order-preserving rounding, supplies monotone grid starts. Adding a fixed
-- width to those starts and rounding supplies monotone fractional-hop ends.
theorem rounded_starts {round : Int → Int} (hr : Ordered round)
    {hop : Int} (hp : 0 < hop) : Ordered (fun k => round (k * hop)) := by
  intro i j hij
  exact hr _ _ (Int.mul_le_mul_of_nonneg_right hij (by omega))

theorem rounded_ends {start round : Int → Int} (hs : Ordered start) (hr : Ordered round)
    (width : Int) : Ordered (fun k => round (start k + width)) := by
  intro i j hij
  have := hs i j hij
  exact hr _ _ (by omega)

def Owns (start stop : Int → Int) (t k : Int) : Prop :=
  start k ≤ t ∧ t < stop k

-- These are precisely the four cuts checked by the owner search. Endpoints
-- need only be monotone, so the result also applies to rounded endpoints.
theorem exact_band {start stop : Int → Int} (hs : Ordered start) (he : Ordered stop)
    {t first last : Int} (a : start last ≤ t) (b : t < start (last + 1))
    (c : stop (first - 1) ≤ t) (d : t < stop first) (k : Int) :
    Owns start stop t k ↔ first ≤ k ∧ k ≤ last := by
  constructor
  · rintro ⟨h₁, h₂⟩
    constructor
    · by_cases bad : k < first
      · have := he k (first - 1) (by omega)
        omega
      · omega
    · by_cases bad : last < k
      · have := hs (last + 1) k (by omega)
        omega
      · omega
  · rintro ⟨left, right⟩
    exact ⟨Int.le_trans (hs k last right) a, Int.lt_of_lt_of_le d (he first k left)⟩

-- Width is a whole number of hops, and both sides use the same indexed edge.
theorem whole_hops {edge : Int → Int} (h : Ordered edge) {t last width : Int}
    (lo : edge last ≤ t) (hi : t < edge (last + 1)) (k : Int) :
    Owns edge (fun i => edge (i + width)) t k ↔ last + 1 - width ≤ k ∧ k ≤ last := by
  apply exact_band h (fun i j hij => h (i + width) (j + width) (by omega)) lo hi
  · simpa only [show last + 1 - width - 1 + width = last by omega] using lo
  · simpa only [show last + 1 - width + width = last + 1 by omega] using hi

theorem tumbling_unique {edge : Int → Int} (h : Ordered edge) {t last : Int}
    (lo : edge last ≤ t) (hi : t < edge (last + 1)) (k : Int) :
    Owns edge (fun i => edge (i + 1)) t k ↔ k = last := by
  rw [whole_hops h lo hi]
  omega

-- A run of n consecutive integer IDs, including negative event times.
def indices (first : Int) (n : Nat) : List Int :=
  (List.range n).map (fun (j : Nat) => first + (j : Int))

theorem indices_exact (first k : Int) (n : Nat) :
    k ∈ indices first n ↔ first ≤ k ∧ k < first + (n : Int) := by
  simp only [indices, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨j, hj, rfl⟩
    omega
  · rintro ⟨lo, hi⟩
    exact ⟨(k - first).toNat, by omega, by omega⟩

theorem indices_unique (first : Int) (n : Nat) : (indices first n).Nodup := by
  apply List.Pairwise.map _ _ List.nodup_range
  intro a b ne eq
  apply ne
  omega

theorem enumerated_owners {start stop : Int → Int} (hs : Ordered start) (he : Ordered stop)
    {t first last : Int} (a : start last ≤ t) (b : t < start (last + 1))
    (c : stop (first - 1) ≤ t) (d : t < stop first) (ordered : first ≤ last) :
    let keys := indices first (last + 1 - first).toNat
    keys.Nodup ∧ ∀ k, k ∈ keys ↔ Owns start stop t k := by
  refine ⟨indices_unique _ _, fun k => ?_⟩
  rw [indices_exact, exact_band hs he a b c d]
  omega

-- This executable specification is used by the replay on actual renderer bytes.
def countWindow (lo hi : Int) (samples : List Int) : Nat :=
  (samples.filter (fun t => decide (lo ≤ t ∧ t < hi))).length

theorem count_batches (lo hi : Int) (xs ys : List Int) :
    countWindow lo hi (xs ++ ys) = countWindow lo hi xs + countWindow lo hi ys := by
  simp [countWindow, List.filter_append]

-- Splitting a window anywhere inside it conserves every observation, even
-- with duplicates at the cut or unordered timestamps.
theorem count_split (lo mid hi : Int) (ordered₁ : lo ≤ mid) (ordered₂ : mid ≤ hi)
    (xs : List Int) :
    countWindow lo mid xs + countWindow mid hi xs = countWindow lo hi xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    by_cases a : lo ≤ x <;> by_cases b : x < mid <;> by_cases c : x < hi <;>
      simp_all [countWindow] <;> omega

end WindowOwnership
