import Thresholds

/-!
# Ordering a recount
Input classifications and legal findings are made outside the model.
An exception lifts the modeled duty to order. It is not a prohibition.
-/
namespace Florida

inductive Contest where
  | office | retention | measure
  | preferencePrimary | partyCommittee
  deriving Repr, DecidableEq

/-- Exclusions in Florida Division of Elections Reference Guide 0010. -/
def covered : Contest → Bool
  | .preferencePrimary | .partyCommittee => false
  | _ => true

/-- 'complete' is a verified written request from all required eligible
candidates for this particular stage. Ambiguous coverage needs review. -/
inductive Request where
  | absent | oral | ineligible | complete | unclear
  deriving Repr, DecidableEq

def candidateRequest : Contest → Request → Request
  | .measure, _ => .absent
  | _, r => r

structure Evidence where
  returns : Snapshot
  request : Request := .absent
  deriving Repr, DecidableEq

inductive Decision where
  | required
  | outside
  | writtenException
  | tooFewBallots
  | excluded
  | review
  deriving Repr, DecidableEq

/-- A tied office race does not by itself identify a defeated candidate.
Do not turn a zero denominator or an impossible difference into a negative. -/
def screen (s : Stage) (c : Contest) (e : Evidence) : Decision :=
  if !covered c then .excluded
  else if !valid e.returns || (c == .office && e.returns.gap == 0) then .review
  else if !within s e.returns then .outside
  else match candidateRequest c e.request with
    | .complete => .writtenException
    | .unclear => .review
    | _ => .required

def machine (c : Contest) (e : Evidence) : Decision := screen .machine c e

/-- Counts cover the entire relevant jurisdiction. The number of votes
needed is supplied separately from the reported margin. -/
structure Pool where
  over : Nat
  under : Nat
  deriving Repr, DecidableEq

def available (p : Pool) := p.over + p.under

structure Second where
  evidence : Evidence
  pool : Pool
  needed : Option Nat
  deriving Repr, DecidableEq

def manual (c : Contest) (r : Second) : Decision :=
  let d := screen .manual c r.evidence
  if d ≠ .required then d
  else match r.needed with
    | none | some 0 => .review
    | some (k+1) => if available r.pool < k+1 then .tooFewBallots else .required

theorem screen_required_iff (s : Stage) (c : Contest) (e : Evidence) :
    screen s c e = .required ↔
      covered c = true ∧ valid e.returns = true ∧
      (c = .office → e.returns.gap ≠ 0) ∧ within s e.returns = true ∧
      candidateRequest c e.request ≠ .complete ∧ candidateRequest c e.request ≠ .unclear := by
  unfold screen
  cases h : candidateRequest c e.request <;> simp <;> grind

theorem manual_required_iff (c : Contest) (r : Second) :
    manual c r = .required ↔ screen .manual c r.evidence = .required ∧
      ∃ n, r.needed = some n ∧ 0 < n ∧ n ≤ available r.pool := by
  unfold manual
  by_cases h : screen .manual c r.evidence = .required
  · cases h' : r.needed with
    | none => simp [h]
    | some k => cases k <;> simp [h] <;> omega
  · simp [h]

theorem machine_bound (c : Contest) (e : Evidence) (h : machine c e = .required) :
    200 * e.returns.gap ≤ e.returns.total := by
  have h₁ := (screen_required_iff .machine c e).mp h
  exact ((machine_exact e.returns).mp h₁.2.2.2.1).2

theorem manual_bound (c : Contest) (r : Second) (h : manual c r = .required) :
    400 * r.evidence.returns.gap ≤ r.evidence.returns.total := by
  have h₁ := ((manual_required_iff c r).mp h).1
  have h₂ := (screen_required_iff .manual c r.evidence).mp h₁
  exact ((manual_exact r.evidence.returns).mp h₂.2.2.2.1).2

theorem manual_implies_same_machine (c : Contest) (r : Second)
    (h : manual c r = .required) : machine c r.evidence = .required := by
  obtain ⟨hc,hv,ht,hw,hr,hu⟩ :=
    (screen_required_iff _ _ _).mp ((manual_required_iff c r).mp h).1
  exact (screen_required_iff _ _ _).mpr
    ⟨hc,hv,ht,nested_on_same_snapshot _ hw,hr,hu⟩

theorem oral_has_no_effect (s : Stage) (c : Contest) (r : Snapshot) :
    screen s c ⟨r,.oral⟩ = screen s c ⟨r,.absent⟩ := by
  cases c <;> rfl

theorem no_measure_waiver (s : Stage) (r : Snapshot) (q : Request) :
    screen s .measure ⟨r,q⟩ = screen s .measure ⟨r,.absent⟩ := by rfl

theorem complete_request (s : Stage) (c : Contest) (r : Snapshot)
    (hc : c = .office ∨ c = .retention)
    (h : screen s c ⟨r,.absent⟩ = .required) :
    screen s c ⟨r,.complete⟩ = .writtenException := by
  rcases hc with rfl | rfl <;> unfold screen at * <;>
    simp [covered, candidateRequest] at * <;> grind

theorem office_tie_review (s : Stage) (n : Nat) (q : Request) :
    screen s .office ⟨⟨0,n⟩,q⟩ = .review := by simp [screen, covered]

theorem exclusions (s : Stage) (e : Evidence) :
    screen s .preferencePrimary e = .excluded ∧
    screen s .partyCommittee e = .excluded := by exact ⟨rfl,rfl⟩

theorem too_few_iff (c : Contest) (e : Evidence) (p : Pool) (k : Nat)
    (h : screen .manual c e = .required) :
    manual c ⟨e,p,some (k+1)⟩ = .tooFewBallots ↔ available p < k+1 := by
  simp [manual, h]

theorem equality_is_enough (c : Contest) (e : Evidence) (p : Pool)
    (h : screen .manual c e = .required) (hp : 0 < available p) :
    manual c ⟨e,p,some (available p)⟩ = .required := by
  simp [manual_required_iff, h, hp]

theorem unknown_need_review (c : Contest) (e : Evidence) (p : Pool)
    (h : screen .manual c e = .required) : manual c ⟨e,p,none⟩ = .review := by
  simp [manual, h]

theorem pool_monotone (c : Contest) (e : Evidence) (p q : Pool) (k : Option Nat)
    (h : manual c ⟨e,p,k⟩ = .required) (hp : available p ≤ available q) :
    manual c ⟨e,q,k⟩ = .required := by
  obtain ⟨hs,n,hn,hn',h₁⟩ := (manual_required_iff _ _).mp h
  exact (manual_required_iff _ _).mpr ⟨hs,n,hn,hn',Nat.le_trans h₁ hp⟩

/-- Only the mandatory route. A second stage cannot run on invented returns. -/
inductive Route where
  | firstOnly (reason : Decision)
  | awaitingSecond
  | secondStage (decision : Decision)
  deriving Repr, DecidableEq

def route (c : Contest) (first : Evidence) (second : Option Second) : Route :=
  let d := machine c first
  if d ≠ .required then .firstOnly d
  else match second with
    | none => .awaitingSecond
    | some r => .secondStage (manual c r)

theorem two_stage_iff (c : Contest) (first : Evidence) (r : Second) :
    route c first (some r) = .secondStage .required ↔
    machine c first = .required ∧ manual c r = .required := by
  simp [route]
  grind

theorem no_invented_second (c : Contest) (first : Evidence)
    (h : machine c first = .required) : route c first none = .awaitingSecond := by
  simp [route, h]

theorem stopped_route (c : Contest) (first : Evidence) (s : Option Second)
    (h : machine c first ≠ .required) : route c first s = .firstOnly (machine c first) := by
  simp [route, h]

/-- Even with total, pool and waiver status unchanged, the second report
can cross the manual cutoff in either direction. -/
theorem updated_returns_matter :
    let x : Evidence := ⟨⟨50,20000⟩,.absent⟩
    let y : Evidence := ⟨⟨52,20000⟩,.absent⟩
    let p : Pool := ⟨15,85⟩
    route .office x (some ⟨y,p,some 53⟩) = .secondStage .outside ∧
    route .office y (some ⟨x,p,some 51⟩) = .secondStage .required := by
  decide

end Florida
