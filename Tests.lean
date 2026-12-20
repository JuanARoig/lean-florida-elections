import Examples

open Florida

private def checkEq {α : Type} [DecidableEq α] [Repr α]
    (label : String) (got expected : α) : IO Unit := do
  unless got = expected do
    throw <| IO.userError s!"{label} expected {repr expected}, got {repr got}"

/-- Use whole basis points as a reference and include invalid zero totals. -/
private def screenTests : IO Nat := do
  let mut tried := 0
  for s in [Stage.machine, .manual] do
    let basisPoints := if s = .machine then 50 else 25
    for total in [:10001] do
      let limit := total * basisPoints / 10000
      for gap in [0,limit-1,limit,limit+1,total,total+1] do
        let expected := decide (0 < total ∧ 10000 * gap ≤ basisPoints * total)
        checkEq "basis points" (within s ⟨gap,total⟩) expected
        tried := tried + 1
    for a in [:501] do
      for b in [:501] do
        let r := snapshot ⟨a,b,0⟩
        let diff := max a b - min a b
        checkEq "difference" r.gap diff
        checkEq "two candidates" (within s r)
          (decide (0 < a+b ∧ diff ≤ ((a+b) * basisPoints) / 10000))
        tried := tried + 1
  return tried

private def exceptionTests : IO Nat := do
  let mut tried := 0
  for gap in [1:41] do
    for offset in [0,1,2] do
      let total := 400 * gap + offset - 1
      for over in [:7] do
        for under in [:44] do
          for need in [gap, gap+1] do
            let r : Second := ⟨⟨⟨gap,total⟩,.absent⟩,⟨over,under⟩,some need⟩
            let expected := if offset == 0 then Decision.outside
              else if over + under ≥ need then .required else .tooFewBallots
            checkEq "manual exception" (manual .office r) expected
            tried := tried + 1
  let n : Snapshot := ⟨25,10000⟩
  for s in [Stage.machine,.manual] do
    checkEq "oral" (screen s .office ⟨n,.oral⟩) .required
    checkEq "ineligible" (screen s .office ⟨n,.ineligible⟩) .required
    checkEq "judge" (screen s .retention ⟨n,.complete⟩) .writtenException
    checkEq "unresolved" (screen s .office ⟨n,.unclear⟩) .review
    checkEq "measure" (screen s .measure ⟨n,.complete⟩) .required
    checkEq "PPP" (screen s .preferencePrimary ⟨n,.absent⟩) .excluded
    checkEq "party" (screen s .partyCommittee ⟨n,.absent⟩) .excluded
    checkEq "impossible" (screen s .office ⟨⟨51,50⟩,.absent⟩) .review
    checkEq "empty" (screen s .office ⟨⟨0,0⟩,.absent⟩) .review
    checkEq "tie" (screen s .office ⟨⟨0,500⟩,.absent⟩) .review
  checkEq "need missing" (manual .office ⟨⟨n,.absent⟩,⟨8,18⟩,none⟩) .review
  checkEq "need zero" (manual .office ⟨⟨n,.absent⟩,⟨8,18⟩,some 0⟩) .review
  return tried

private def reviewTests : IO Unit := do
  let a : Paper := ⟨.settled .creditA,false,false⟩
  let b : Paper := ⟨.referred (some .creditB),true,true⟩
  let x : Paper := ⟨.settled .creditOther,false,false⟩
  let noVote : Paper := ⟨.settled .noClearChoice,false,false⟩
  let pending : Paper := ⟨.referred none,false,false⟩
  let unchecked := {b with comparedWithOriginal := false}
  checkEq "six papers" (ledger [a,b,x,noVote,pending,unchecked]) ⟨⟨1,1,1⟩,1,2⟩
  let votes : Votes := ⟨401,399,0⟩
  let p : Pool := ⟨1,2⟩
  checkEq "unfinished" (finish votes p [a,b,pending]) none
  checkEq "count mismatch" (finish votes p [a,b]) none
  checkEq "tie" (finish votes p [b,b,noVote]) (some ⟨401,401,0⟩)
  checkEq "reversal" (finish votes p [b,b,b]) (some ⟨401,402,0⟩)
  let t : Reviewer := ⟨1,true,false,some 1⟩
  let u : Reviewer := ⟨2,true,false,some 2⟩
  checkEq "no double role" (validTeam true [t,{u with id := 1}]) false
  checkEq "too few reviewers" (validTeam false [t]) false
  checkEq "candidate" (validTeam false [t,{u with involvedCandidate := true}]) false
  checkEq "single party" (validTeam true [t,{u with party := some 1}]) false
  checkEq "no other party available" (validTeam false [t,{u with party := some 1}]) true
  let r : Record := ⟨.secretary,.secretary,true,[t,u],⟨true,true,true,true,true,true⟩,[b,b,b]⟩
  let audit : Audit := ⟨.before2027,.singleCountyFederalOrState,
    [⟨⟨402,398,0⟩,.completed votes⟩],.absent,.absent,p,some 3⟩
  checkEq "integrated review" (checkedResult audit r) (some ⟨401,402,0⟩)
  checkEq "wrong authority" (checkedResult {audit with version := .from2027} r) none
  let localOrder := {r with machineBy := .certifyingBoard, manualBy := .certifyingBoard}
  checkEq "revised authority" (checkedResult {audit with version := .from2027} localOrder)
    (some ⟨401,402,0⟩)
  checkEq "second waiver" (officeRoute {audit with secondRequest := .complete})
    (.secondStage .writtenException)
  checkEq "first waiver" (officeRoute {audit with firstRequest := .complete})
    (.firstOnly .writtenException)
  checkEq "closed review" (checkedResult audit
    {r with conditions := {r.conditions with openToPublic := false}}) none
  let late := {audit with counties := [⟨votes,.unfinished true⟩]}
  checkEq "fallback" (officeRoute late) (.secondStage .required)
  checkEq "outstanding work" (checkedResult late r) none
  checkEq "incident report" (correctionOK ⟨true,true,true,true,true,12⟩) false
  checkEq "counters" (touchscreenOK ⟨0,0,0⟩ votes votes) true
  checkEq "general day 9" (timely ⟨9,900⟩ (deadline .general .second)) true
  checkEq "primary day 5" (timely ⟨5,901⟩ (deadline .primary .second)) false
  checkEq "emergency" (officialDeadline .general true none) none

private def historyTests : IO Unit := do
  checkEq "distinct counties" (rows2018.map CountyRow.name).eraseDups.length 67
  checkEq "governor" (statewide CountyRow.governor) ⟨4076186,4043723,100652⟩
  checkEq "senate" (statewide CountyRow.senate) ⟨4099505,4089472,1028⟩
  checkEq "agriculture" (statewide CountyRow.agriculture) ⟨4026201,4032954,0⟩
  checkEq "governor local" (localWithin .machine CountyRow.governor) []
  checkEq "senate local" (localWithin .machine CountyRow.senate) ["Monroe"]
  checkEq "agriculture local" (localWithin .machine CountyRow.agriculture) []
  for row in rows2018 do
    let x := row.agriculture
    unless x.a + x.b > 0 && 10000 * (max x.a x.b - min x.a x.b) > 50 * (x.a+x.b) do
      throw <| IO.userError s!"Unexpected Agriculture margin in {row.name}"

def main : IO Unit := do
  let n ← screenTests
  let m ← exceptionTests
  reviewTests
  historyTests
  IO.println s!"Passed {n} threshold checks and {m} manual exception checks."
  IO.println "Procedural cases and three 67-county comparisons passed."
