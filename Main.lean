import Examples

open Florida

private def usage : String :=
  "Usage\n  recount limits TOTAL\n  recount pair A B OTHER\n" ++
  "  recount machine KIND GAP TOTAL [REQUEST]\n" ++
  "  recount manual KIND GAP TOTAL OVER UNDER NEEDED [REQUEST]\n" ++
  "  recount case KIND GAP1 TOTAL1 GAP2 TOTAL2 OVER UNDER NEEDED [REQUEST1 REQUEST2]\n" ++
  "  recount replay 2018\n\n" ++
  "KIND is office, retention, or measure. REQUEST is none, oral, ineligible, written, or unclear.\n" ++
  "Use ? for an unknown NEEDED. Supply votes for the affected contest only.\n" ++
  "Example  recount case office 52 20000 50 20000 15 35 50"

private def number (s : String) : Except String Nat := do
  let some n := s.toNat? | throw "Expected a nonnegative whole number."
  return n

private def kind : String → Except String Contest
  | "office" => .ok .office
  | "retention" => .ok .retention
  | "measure" => .ok .measure
  | _ => .error "Choose office, retention, or measure."

private def request : List String → Except String Request
  | [] | ["none"] => .ok .absent
  | ["oral"] => .ok .oral
  | ["ineligible"] => .ok .ineligible
  | ["written"] => .ok .complete
  | ["unclear"] => .ok .unclear
  | _ => .error "Invalid request. See --help."

private def evidence (gap total : String) (req : List String) : Except String Evidence := do
  let r : Snapshot := ⟨← number gap, ← number total⟩
  unless valid r do throw "Total must be positive and the gap cannot exceed it."
  return ⟨r, ← request req⟩

private def second (gap total over under need : String) (req : List String) : Except String Second := do
  let e ← evidence gap total req
  let p : Pool := ⟨← number over, ← number under⟩
  if need == "?" then return ⟨e,p,none⟩
  let n ← number need
  if n == 0 then throw "Enter a positive required count or ? if unknown."
  return ⟨e,p,some n⟩

private def reason : Decision → String
  | .required => "order required"
  | .outside => "outside threshold"
  | .writtenException => "written exception"
  | .tooFewBallots => "too few overvotes and undervotes"
  | .excluded => "excluded contest"
  | .review => "review needed"

private def band (r : Snapshot) : String :=
  if !valid r then "invalid"
  else if within .manual r then "within both cutoffs"
  else if within .machine r then "machine cutoff only"
  else "outside both cutoffs"

private def showRace (label : String) (f : CountyRow → Votes) : String :=
  let r := snapshot (statewide f)
  s!"{label} | gap {r.gap} of {r.total} | {band r} | counties within 0.5% {(localWithin .machine f).length}"

private def query (args : List String) : Except String String := do
  match args with
  | ["limits",n] =>
    let total ← number n
    if total == 0 then throw "Total must be positive."
    return s!"Maximum gap | machine {cutoff .machine total} | manual {cutoff .manual total}"
  | ["pair",a,b,other] =>
    let v : Votes := ⟨← number a, ← number b, ← number other⟩
    let r := snapshot v
    unless valid r do throw "The contest has no votes."
    if r.gap == 0 then return "Tied pair | review needed"
    return s!"Gap {r.gap} of {r.total} | {band r} | tie {r.gap} | pass {r.gap + 1}"
  | "machine" :: k :: g :: n :: req =>
    let c ← kind k
    return reason (machine c (← evidence g n req))
  | "manual" :: k :: g :: n :: over :: under :: needed :: req =>
    let c ← kind k
    return reason (manual c (← second g n over under needed req))
  | "case" :: k :: g :: n :: g' :: n' :: over :: under :: needed :: req =>
    let c ← kind k
    unless req.length == 0 || req.length == 2 do throw "Supply both request statuses or neither."
    let e ← evidence g n (req.take 1)
    let r ← second g' n' over under needed (req.drop 1)
    match route c e (some r) with
    | .firstOnly d => return s!"Machine | {reason d} | stop"
    | .awaitingSecond => return "Waiting for second returns"
    | .secondStage d => return s!"Machine | order required\nManual | {reason d}"
  | ["replay","2018"] =>
    return String.intercalate "\n" [
      s!"2018 official final results | {rows2018.length} counties | numerical comparison only",
      showRace "Governor" CountyRow.governor, showRace "U.S. Senate" CountyRow.senate,
      showRace "Agriculture" CountyRow.agriculture]
  | ["--help"] | ["-h"] => return usage
  | _ => throw usage

def main (args : List String) : IO UInt32 := do
  match query args with
  | .ok out => IO.println out; return 0
  | .error err => IO.eprintln err; return 2
