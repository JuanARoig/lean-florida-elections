import Review

/-!
# Procedure and reporting
The core screens are independent of the identity of the ordering authority.
Chapter 2026-26, Laws of Florida, §§ 23–24 and 34 changes that identity for
single-county federal and state races effective January 1, 2027.
-/
namespace Florida

inductive Version where
  | before2027 | from2027
  deriving Repr, DecidableEq

inductive Scope where
  | multicounty | singleCountyFederalOrState | singleCountyLocal
  deriving Repr, DecidableEq

inductive Authority where
  | secretary | certifyingBoard
  deriving Repr, DecidableEq

def authority : Version → Scope → Authority
  | _, .multicounty => .secretary
  | .before2027, .singleCountyFederalOrState => .secretary
  | _, _ => .certifyingBoard

theorem authority_change_iff (s : Scope) :
    authority .before2027 s ≠ authority .from2027 s ↔ s = .singleCountyFederalOrState := by
  cases s <;> decide

inductive Election where
  | primary | general
  deriving Repr, DecidableEq

inductive Filing where
  | first | second | official
  deriving Repr, DecidableEq

/-- Local calendar day offsets and minutes since midnight on the due date.
These are the ordinary state-reporting deadlines where applicable. -/
structure Due where
  day : Nat
  minute : Nat
  deriving Repr, DecidableEq

def deadline : Election → Filing → Due
  | .primary, .first => ⟨3,720⟩
  | .general, .first => ⟨4,720⟩
  | .primary, .second => ⟨5,900⟩
  | .general, .second => ⟨9,900⟩
  | .primary, .official => ⟨8,720⟩
  | .general, .official => ⟨13,720⟩

def timely (atTime due : Due) : Bool :=
  decide (atTime.minute < 1440 ∧
    (atTime.day < due.day ∨ (atTime.day = due.day ∧ atTime.minute ≤ due.minute)))

theorem ordered_deadlines (e : Election) :
    (deadline e .first).day < (deadline e .second).day ∧
    (deadline e .second).day < (deadline e .official).day := by
  cases e <;> decide

theorem due_minute_counts (e : Election) (s : Filing) :
    let d := deadline e s
    timely d d = true ∧ timely ⟨d.day,d.minute+1⟩ d = false := by
  cases e <;> cases s <;> decide

/-- An emergency under § 102.112(4) requires a deadline determined by the
Elections Canvassing Commission. No default extension is invented. -/
def officialDeadline (e : Election) (emergency : Bool) (commission : Option Due) : Option Due :=
  if emergency then commission else some (deadline e .official)

theorem no_assumed_extension (e : Election) : officialDeadline e true none = none := by rfl

/-- Each county supplies a full vote vector for the relevant pair plus all
other votes. The caller keeps candidate identities consistent across counties. -/
inductive Progress where
  | completed (newVotes : Votes)
  | unfinished (detailedExplanation : Bool)
  deriving Repr, DecidableEq

structure County where
  first : Votes
  progress : Progress
  deriving Repr, DecidableEq

def secondVotes (r : County) : Votes :=
  match r.progress with
  | .completed v => v
  | .unfinished _ => r.first

def hasExplanation (r : County) : Bool :=
  match r.progress with
  | .completed _ => true
  | .unfinished good => good

def mustFinish (r : County) : Bool :=
  match r.progress with
  | .completed _ => false
  | .unfinished _ => true

theorem fallback_exact (v : Votes) (d : Bool) :
    let county : County := ⟨v,.unfinished d⟩
    secondVotes county = v ∧ hasExplanation county = d ∧ mustFinish county = true := by
  exact ⟨rfl,rfl,rfl⟩

def firstReport (xs : List County) : Snapshot := snapshot (aggregate (xs.map County.first))
def secondReport (xs : List County) : Snapshot := snapshot (aggregate (xs.map secondVotes))

theorem all_unfinished (xs : List County) (h : ∀ x ∈ xs, mustFinish x = true) :
    secondReport xs = firstReport xs := by
  have heq : xs.map secondVotes = xs.map County.first := by
    apply List.map_congr_left
    intro x hx
    have hm := h x hx
    cases x with
    | mk v p => cases p <;> simp_all [mustFinish, secondVotes]
  rw [secondReport, firstReport, heq]

theorem report_order {xs ys : List County} (h : xs.Perm ys) :
    firstReport xs = firstReport ys ∧ secondReport xs = secondReport ys := by
  exact ⟨congrArg snapshot (aggregate_order (h.map _)),
         congrArg snapshot (aggregate_order (h.map _))⟩

/-- Preserving a late county's first returns does not undo a timely county's
change. Here it puts the combined contest exactly inside the manual cutoff. -/
theorem mixed_counties :
    let xs : List County := [⟨⟨5026,4974,0⟩,.completed ⟨5025,4975,0⟩⟩,
      ⟨⟨5000,5000,0⟩,.unfinished true⟩]
    firstReport xs = ⟨52,20000⟩ ∧ secondReport xs = ⟨50,20000⟩ ∧
    within .manual (firstReport xs) = false ∧ within .manual (secondReport xs) = true := by
  decide

/-- A separate procedural check for a detected machine error. Day 11 is
included. This check has no power to exclude votes. -/
structure Correction where
  causeIdentified : Bool
  corrected : Bool
  repeatedAsNecessary : Bool
  immediatelyReported : Bool
  resolutionAndPrevention : Bool
  incidentDay : Nat
  deriving Repr

def correctionOK (x : Correction) : Bool :=
  x.causeIdentified && x.corrected && x.repeatedAsNecessary && x.immediatelyReported &&
    x.resolutionAndPrevention && decide (x.incidentDay ≤ 11)

theorem report_after_eleven (x : Correction) (h : 11 < x.incidentDay) :
    correctionOK x = false := by simp [correctionOK, Nat.not_le_of_gt h]

/-- A precinct counter discrepancy under § 102.141(7)(b) is resolved in
favor of the counters. This is a check on the resulting vote vector. -/
def touchscreenOK (overall counters filed : Votes) : Bool :=
  if overall = counters then decide (filed = overall) else decide (filed = counters)

theorem counters_control (overall counters filed : Votes) :
    touchscreenOK overall counters filed = true ↔ filed = counters := by
  unfold touchscreenOK
  split <;> simp_all

structure Audit where
  version : Version
  scope : Scope
  counties : List County
  firstRequest : Request
  secondRequest : Request
  pool : Pool
  needed : Option Nat
  deriving Repr

/-- Pairwise office example with county-level fallback. Compliance evidence
and the substantive obligation remain separate outputs. -/
def officeRoute (a : Audit) : Route :=
  route .office ⟨firstReport a.counties,a.firstRequest⟩
    (some ⟨⟨secondReport a.counties,a.secondRequest⟩,a.pool,a.needed⟩)

def orderValid (a : Audit) (machineBy manualBy : Authority) : Bool :=
  decide (officeRoute a = .secondStage .required ∧
          machineBy = authority a.version a.scope ∧ manualBy = authority a.version a.scope)

theorem orders_need_both_thresholds (a : Audit) (x y : Authority) (h : orderValid a x y = true) :
    x = y ∧ within .machine (firstReport a.counties) = true ∧
    within .manual (secondReport a.counties) = true ∧
    ∃ n, a.needed = some n ∧ 0 < n ∧ n ≤ available a.pool := by
  simp only [orderValid, decide_eq_true_eq, officeRoute, two_stage_iff] at h
  obtain ⟨⟨hm,hh⟩,hx,hy⟩ := h
  have h₁ := (screen_required_iff _ _ _).mp hm
  obtain ⟨hs,hn⟩ := (manual_required_iff _ _).mp hh
  have h₂ := (screen_required_iff _ _ _).mp hs
  exact ⟨hx.trans hy.symm,h₁.2.2.2.1,h₂.2.2.2.1,hn⟩

structure Record where
  machineBy : Authority
  manualBy : Authority
  possibleToMix : Bool
  team : List Reviewer
  conditions : ReviewConditions
  papers : List Paper
  deriving Repr

/-- Check one team's completed review on the mandatory two-stage route.
The example requires the machine work to be complete for final totals.
A late case still has a duty, but needs a separate completed record. -/
def checkedResult (a : Audit) (r : Record) : Option Votes :=
  if orderValid a r.machineBy r.manualBy &&
     a.counties.all (fun c => hasExplanation c && !mustFinish c) &&
     validTeam r.possibleToMix r.team && reviewReady r.conditions then
    finish (aggregate (a.counties.map secondVotes)) a.pool r.papers
  else none

theorem successful_review (a : Audit) (r : Record) (w : Votes) (h : checkedResult a r = some w) :
    officeRoute a = .secondStage .required ∧
    r.machineBy = authority a.version a.scope ∧ r.manualBy = authority a.version a.scope ∧
    r.conditions.openToPublic = true ∧ r.conditions.humanReview = true ∧
    (ledger r.papers).pending = 0 ∧ r.papers.length = available a.pool := by
  simp [checkedResult, orderValid, reviewReady, finish] at h
  grind

theorem result_conserves_votes (a : Audit) (r : Record) (w : Votes)
    (h : checkedResult a r = some w) :
    (snapshot w).total + (ledger r.papers).noVote =
      (secondReport a.counties).total + available a.pool := by
  unfold checkedResult at h
  split at h
  · exact (credited_bound _ _ _ _ h).2
  · contradiction

theorem incomplete_cannot_finalize (a : Audit) (r : Record)
    (c : County) (hc : c ∈ a.counties) (late : mustFinish c = true) :
    checkedResult a r = none := by
  have ha : a.counties.all (fun z => hasExplanation z && !mustFinish z) = false := by
    apply Bool.eq_false_iff.mpr
    intro h
    have := List.all_eq_true.mp h c hc
    simp [late] at this
  simp [checkedResult, ha]

end Florida
