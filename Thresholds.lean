import Init

/-!
# Exact recount thresholds
Fla. Stat. §§ 102.141(7) and 102.166(1). The denominator is contest votes.
A numerical screen alone cannot decide whether an order is required.
-/
namespace Florida

inductive Stage where
  | machine | manual
  deriving Repr, DecidableEq

/-- A legally relevant vote difference and the contest-wide count of votes.
The difference is a nonnegative count supplied or computed for this contest. -/
structure Snapshot where
  gap : Nat
  total : Nat
  deriving Repr, DecidableEq

def scale : Stage → Nat
  | .machine => 200
  | .manual => 400

def cutoff (s : Stage) (total : Nat) : Nat := total / scale s

def valid (r : Snapshot) : Bool := decide (0 < r.total ∧ r.gap ≤ r.total)

def within (s : Stage) (r : Snapshot) : Bool :=
  decide (0 < r.total ∧ scale s * r.gap ≤ r.total)

theorem within_iff (s : Stage) (r : Snapshot) :
    within s r = true ↔ 0 < r.total ∧ scale s * r.gap ≤ r.total :=
  decide_eq_true_iff

theorem outside_iff (s : Stage) (r : Snapshot) :
    within s r = false ↔ ¬(0 < r.total ∧ scale s * r.gap ≤ r.total) :=
  decide_eq_false_iff_not

theorem machine_exact (r : Snapshot) :
    within .machine r = true ↔ 0 < r.total ∧ 200 * r.gap ≤ r.total := by
  simp [within_iff, scale]

theorem manual_exact (r : Snapshot) :
    within .manual r = true ↔ 0 < r.total ∧ 400 * r.gap ≤ r.total := by
  simp [within_iff, scale]

theorem integer_cutoff (s : Stage) (r : Snapshot) :
    within s r = true ↔ 0 < r.total ∧ r.gap ≤ cutoff s r.total := by
  cases s <;> simp [within_iff, cutoff, scale] <;> omega

theorem valid_if_within (s : Stage) (r : Snapshot) (h : within s r = true) :
    valid r = true := by
  cases s <;> simp [within_iff, valid, scale] at * <;> omega

theorem no_zero_denominator (s : Stage) (g : Nat) : within s ⟨g,0⟩ = false := by
  simp [within]

theorem positive_tie_within (s : Stage) {n : Nat} (h : 0 < n) :
    within s ⟨0,n⟩ = true := by simp [within, h]

theorem boundary_inclusive (s : Stage) {g : Nat} (hg : 0 < g) :
    within s ⟨g, scale s * g⟩ = true ∧ within s ⟨g+1, scale s * g⟩ = false := by
  cases s <;> simp [within_iff, outside_iff, scale] <;> omega

theorem largest_qualifying_gap (s : Stage) {n : Nat} (hn : 0 < n) :
    within s ⟨cutoff s n,n⟩ = true ∧ within s ⟨cutoff s n + 1,n⟩ = false := by
  cases s <;> simp [within_iff, outside_iff, scale, cutoff] <;> omega

theorem nested_on_same_snapshot (r : Snapshot) (h : within .manual r = true) :
    within .machine r = true := by
  rw [manual_exact] at h
  rw [machine_exact]
  omega

theorem machine_only_iff (r : Snapshot) :
    (within .machine r = true ∧ within .manual r = false) ↔
    200 * r.gap ≤ r.total ∧ r.total < 400 * r.gap := by
  simp [within_iff, outside_iff, scale]
  omega

theorem closer_stays_within (s : Stage) {g k n : Nat} (hk : k ≤ g)
    (h : within s ⟨g,n⟩ = true) : within s ⟨k,n⟩ = true := by
  cases s <;> simp [within_iff, scale] at * <;> omega

/-- A single additional contest vote for a third candidate can matter even
when the relevant pair and their difference stay fixed. -/
theorem one_more_vote_iff (s : Stage) {g n : Nat} (hg : 0 < g) :
    (within s ⟨g,n⟩ = false ∧ within s ⟨g,n+1⟩ = true) ↔ n + 1 = scale s * g := by
  cases s <;> simp [within_iff, outside_iff, scale] <;> omega

def difference (a b : Nat) : Nat := (a - b) + (b - a)

/-- Only the two potentially decisive candidates are named. The third field
sums all remaining votes for this office, including eligible write-ins. -/
structure Votes where
  a : Nat
  b : Nat
  others : Nat := 0
  deriving Repr, DecidableEq

def snapshot (v : Votes) : Snapshot := ⟨difference v.a v.b, v.a + v.b + v.others⟩

theorem swap_candidates (a b k : Nat) :
    snapshot ⟨a,b,k⟩ = snapshot ⟨b,a,k⟩ := by
  simp [snapshot, difference, Nat.add_comm]

theorem contest_gap_bounded (v : Votes) : (snapshot v).gap ≤ (snapshot v).total := by
  simp only [snapshot, difference]
  omega

theorem no_dropped_vote_advantage (s : Stage) (a b k : Nat)
    (h : within s (snapshot ⟨a,b,0⟩) = true) : within s (snapshot ⟨a,b,k⟩) = true := by
  cases s <;> simp [within_iff, scale, snapshot] at * <;> omega

/-- With two candidates only, votes and margin must have the same parity. -/
theorem two_candidate_parity (a b : Nat) : difference a b % 2 = (a+b) % 2 := by
  unfold difference
  omega

theorem smallest_close_contest (s : Stage) (a b : Nat) (hab : a ≠ b)
    (h : within s (snapshot ⟨a,b,0⟩) = true) : scale s + 1 ≤ a + b := by
  have hp := two_candidate_parity a b
  cases s <;> simp [within_iff, snapshot, scale, difference] at * <;> omega

theorem smallest_attained (s : Stage) :
    let k := scale s / 2
    within s (snapshot ⟨k+1,k,0⟩) = true ∧ (k+1)+k = scale s + 1 := by
  cases s <;> decide

/-- Parameterize every non-tied two-candidate race *exactly* at a cutoff.
The leader is named first. The difference must be even. -/
theorem exact_boundary_iff (s : Stage) (a b : Nat) (hab : b < a) :
    scale s * (a - b) = a + b ↔
    ∃ k : Nat, 0 < k ∧ a = (scale s + 1) * k ∧ b = (scale s - 1) * k := by
  cases s <;> simp only [scale] <;> constructor
  · intro h; exact ⟨(a-b)/2, by omega, by omega, by omega⟩
  · rintro ⟨k, _, _, _⟩; omega
  · intro h; exact ⟨(a-b)/2, by omega, by omega, by omega⟩
  · rintro ⟨k, _, _, _⟩; omega

theorem smallest_exact_boundary (s : Stage) (a b : Nat) (hab : b < a)
    (h : scale s * (a - b) = a + b) : 2 * scale s ≤ a + b := by
  obtain ⟨k, hk, ha, hb⟩ := (exact_boundary_iff s a b hab).mp h
  cases s <;> simp only [scale] at * <;> omega

def combine (x y : Votes) : Votes := ⟨x.a+y.a, x.b+y.b, x.others+y.others⟩

def aggregate : List Votes → Votes
  | [] => ⟨0,0,0⟩
  | x :: xs => combine x (aggregate xs)

theorem combine_comm (x y : Votes) : combine x y = combine y x := by
  simp [combine, Nat.add_comm]

theorem combine_assoc (x y z : Votes) : combine (combine x y) z = combine x (combine y z) := by
  simp [combine, Nat.add_assoc]

theorem aggregate_append (xs ys : List Votes) :
    aggregate (xs ++ ys) = combine (aggregate xs) (aggregate ys) := by
  induction xs with
  | nil => simp [aggregate, combine]
  | cons x xs ih => simp [aggregate, ih, combine_assoc]

theorem aggregate_order {xs ys : List Votes} (h : xs.Perm ys) : aggregate xs = aggregate ys := by
  induction h with
  | nil => rfl
  | cons x h ih => simp [aggregate, ih]
  | swap x y xs => simp [aggregate, ← combine_assoc, combine_comm y x]
  | trans _ _ ih jh => exact ih.trans jh

theorem aggregate_total (xs : List Votes) :
    (snapshot (aggregate xs)).total = (xs.map (fun x => (snapshot x).total)).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp [aggregate, combine, snapshot] at *
    omega

/-- If the same candidate leads everywhere, the gaps add exactly. -/
theorem same_leader_adds (xs : List Votes) (h : ∀ x ∈ xs, x.b ≤ x.a) :
    (aggregate xs).b ≤ (aggregate xs).a ∧
    (snapshot (aggregate xs)).gap = (xs.map (fun x => (snapshot x).gap)).sum := by
  induction xs with
  | nil => exact ⟨by decide, by decide⟩
  | cons x xs ih =>
    have hx := h x (by simp)
    have rest := ih (fun z hz => h z (by simp [hz]))
    simp [aggregate, combine, snapshot, difference] at rest ⊢
    omega

/-- Two comfortable local wins can cancel almost entirely statewide. -/
theorem local_screens_can_miss (s : Stage) :
    let x : Votes := ⟨800,200,0⟩
    let y : Votes := ⟨201,799,0⟩
    within s (snapshot x) = false ∧ within s (snapshot y) = false ∧
    within s (snapshot (aggregate [x,y])) = true := by
  cases s <;> decide

end Florida
