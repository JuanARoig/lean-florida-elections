import Recounts

/-!
# Manual review
One contest, with at most one newly credited vote per reviewed ballot.
Human determinations are inputs. No mark recognition is attempted.
-/
namespace Florida

/-- A mathematical sensitivity calculation. An outcome definition is an input
to the legal rule. These are two possible targets in a plurality contest. -/
inductive Target where
  | eraseLead | takeLead
  deriving Repr, DecidableEq

def necessary (target : Target) (gap : Nat) : Nat :=
  match target with
  | .eraseLead => gap
  | .takeLead => gap + 1

/-- Allocate at most 'pool' previously uncounted votes between the two sides.
The rest may be uncredited or go to other choices. -/
def possible (target : Target) (leader trailer pool : Nat) : Prop :=
  ∃ x y : Nat, x+y ≤ pool ∧
    match target with
    | .eraseLead => leader + x ≤ trailer + y
    | .takeLead => leader + x < trailer + y

theorem sharp_capacity (t : Target) {a b : Nat} (h : b ≤ a) (p : Nat) :
    possible t a b p ↔ necessary t (a-b) ≤ p := by
  cases t <;> simp only [possible, necessary] <;> constructor
  · rintro ⟨x,y,hxy,h⟩; omega
  · intro hp; exact ⟨0,a-b,by omega,by omega⟩
  · rintro ⟨x,y,hxy,h⟩; omega
  · intro hp; exact ⟨0,a-b+1,by omega,by omega⟩

theorem marginal_pool {a b : Nat} (h : b < a) (p : Nat) :
    (possible .eraseLead a b p ∧ ¬ possible .takeLead a b p) ↔ p = a-b := by
  rw [sharp_capacity _ (Nat.le_of_lt h), sharp_capacity _ (Nat.le_of_lt h)]
  simp [necessary]
  omega

theorem possible_exactly_when_required (c : Contest) (e : Evidence) (p : Pool)
    (t : Target) {a b : Nat} (h : b < a) (hg : e.returns.gap = a-b)
    (he : screen .manual c e = .required) :
    manual c ⟨e,p,some (necessary t e.returns.gap)⟩ = .required ↔
      possible t a b (available p) := by
  rw [manual_required_iff, sharp_capacity t (Nat.le_of_lt h)]
  cases t <;> simp [he, hg, necessary] <;> omega

theorem target_changes_duty_iff (c : Contest) (e : Evidence) (p : Pool)
    (he : screen .manual c e = .required) (hg : 0 < e.returns.gap) :
    (manual c ⟨e,p,some e.returns.gap⟩ = .required ∧
      manual c ⟨e,p,some (e.returns.gap+1)⟩ = .tooFewBallots) ↔
    available p = e.returns.gap := by
  rw [manual_required_iff, too_few_iff _ _ _ _ he]
  simp [he, hg]
  omega

structure Reviewer where
  id : Nat
  elector : Bool
  involvedCandidate : Bool
  party : Option Nat
  deriving Repr, DecidableEq

def partySpread (xs : List Reviewer) : Bool :=
  decide (2 ≤ (xs.filterMap Reviewer.party).eraseDups.length)

def validTeam (possibleToMix : Bool) (xs : List Reviewer) : Bool :=
  decide (2 ≤ xs.length ∧ (xs.map Reviewer.id).Nodup) &&
    xs.all (fun x => x.elector && !x.involvedCandidate) &&
    (!possibleToMix || partySpread xs)

theorem team_eligibility (canMix : Bool) (xs : List Reviewer) (h : validTeam canMix xs = true) :
    2 ≤ xs.length ∧ (xs.map Reviewer.id).Nodup ∧
      ∀ x ∈ xs, x.elector = true ∧ x.involvedCandidate = false := by
  simp [validTeam, List.all_eq_true] at h
  exact ⟨h.1.1.1, h.1.1.2, h.1.2⟩

theorem diversity_when_possible (xs : List Reviewer) (h : validTeam true xs = true) :
    partySpread xs = true := by
  simp [validTeam] at h
  exact h.2

/-- Agency certification, ability to sort multiple contests concurrently,
and sorting during the machine recount are recorded facts. -/
structure ReviewConditions where
  openToPublic : Bool
  humanReview : Bool
  certifiedSorter : Bool
  simultaneousCountingAndSorting : Bool
  sortedDuringRecount : Bool
  wholeJurisdiction : Bool
  deriving Repr

def reviewReady (x : ReviewConditions) : Bool :=
  x.openToPublic && x.humanReview && x.certifiedSorter &&
    x.simultaneousCountingAndSorting && x.sortedDuringRecount && x.wholeJurisdiction

inductive Finding where
  | creditA | creditB | creditOther | noClearChoice
  deriving Repr, DecidableEq

inductive Judgment where
  | settled (decision : Finding)
  | referred (board : Option Finding)
  deriving Repr, DecidableEq

structure Paper where
  decision : Judgment
  duplicate : Bool := false
  comparedWithOriginal : Bool := false
  deriving Repr, DecidableEq

def finding (p : Paper) : Option Finding :=
  if p.duplicate && !p.comparedWithOriginal then none
  else match p.decision with
    | .settled d => some d
    | .referred d => d

theorem referral_waits (dup checked : Bool) :
    finding ⟨.referred none,dup,checked⟩ = none := by
  simp [finding]

theorem duplicate_waits (j : Judgment) : finding ⟨j,true,false⟩ = none := by rfl

theorem board_decides (d : Finding) : finding ⟨.referred (some d),true,true⟩ = some d := by rfl

structure Ledger where
  added : Votes
  noVote : Nat
  pending : Nat
  deriving Repr, DecidableEq

def enter (d : Option Finding) (l : Ledger) : Ledger :=
  match d with
  | some .creditA => {l with added := {l.added with a := l.added.a + 1}}
  | some .creditB => {l with added := {l.added with b := l.added.b + 1}}
  | some .creditOther => {l with added := {l.added with others := l.added.others + 1}}
  | some .noClearChoice => {l with noVote := l.noVote + 1}
  | none => {l with pending := l.pending + 1}

def ledger : List Paper → Ledger
  | [] => ⟨⟨0,0,0⟩,0,0⟩
  | p :: ps => enter (finding p) (ledger ps)

theorem enter_conserves (d : Option Finding) (l : Ledger) :
    let updated := enter d l
    (snapshot updated.added).total + updated.noVote + updated.pending =
    (snapshot l.added).total + l.noVote + l.pending + 1 := by
  cases d with
  | none => rfl
  | some f => cases f <;> simp [enter, snapshot] <;> omega

theorem accounting (ps : List Paper) :
    (snapshot (ledger ps).added).total + (ledger ps).noVote + (ledger ps).pending = ps.length := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    rw [ledger, enter_conserves, ih, List.length_cons]

theorem pending_iff (ps : List Paper) :
    0 < (ledger ps).pending ↔ ∃ p ∈ ps, finding p = none := by
  induction ps with
  | nil => simp [ledger]
  | cons p ps ih =>
    cases h : finding p with
    | none => simp [ledger, h, enter]
    | some d => cases d <;> simp [ledger, h, enter, ih]

theorem ledger_order {ps qs : List Paper} (h : ps.Perm qs) : ledger ps = ledger qs := by
  induction h with
  | nil => rfl
  | cons p _ ih => simp [ledger, ih]
  | swap p q ps =>
    have commute (x y : Option Finding) (l : Ledger) :
        enter x (enter y l) = enter y (enter x l) := by
      cases x with
      | none => cases y with
        | none => rfl
        | some b => cases b <;> rfl
      | some a => cases y with
        | none => cases a <;> rfl
        | some b => cases a <;> cases b <;> rfl
    exact commute _ _ _
  | trans _ _ ih jh => exact ih.trans jh

/-- Require exactly one adjudication record per supplied opportunity.
The caller authenticates ballot identities and the two classifications. -/
def finish (v : Votes) (p : Pool) (ps : List Paper) : Option Votes :=
  if ps.length = available p ∧ (ledger ps).pending = 0 then some (combine v (ledger ps).added)
  else none

theorem no_unfinished_count (v : Votes) (p : Pool) (ps : List Paper)
    (h : ∃ x ∈ ps, finding x = none) : finish v p ps = none := by
  have := (pending_iff ps).mpr h
  simp [finish, Nat.ne_of_gt this]

theorem credited_bound (v w : Votes) (p : Pool) (ps : List Paper)
    (h : finish v p ps = some w) :
    (snapshot v).total ≤ (snapshot w).total ∧
    (snapshot w).total + (ledger ps).noVote = (snapshot v).total + available p := by
  have h₁ := accounting ps
  simp [finish] at h
  rw [← h.2]
  simp only [snapshot, combine] at h₁ ⊢
  omega

theorem lead_protected (v w : Votes) (p : Pool) (ps : List Paper)
    (h : finish v p ps = some w) (ha : v.b + available p < v.a) : w.b < w.a := by
  have h₁ := accounting ps
  simp [finish] at h
  rw [← h.2]
  simp only [snapshot, combine] at h₁ ⊢
  omega

end Florida
