# Sources and assumptions

The project covers selected Florida recount rules. The reference date is
December 20, 2026. Each proof establishes a property of the definitions and
inputs in this repository. Legal interpretation, ballot evidence and the
accuracy of transcribed data require separate review.

## From returns to an order

| Source | Implementation | Scope |
| --- | --- | --- |
| [§ 102.141(5), (7), Fla. Stat.](https://www.flsenate.gov/Laws/Statutes/2025/102.141) | `machine`, `firstReport`, `secondVotes` | First unofficial returns, inclusive 0.5% comparison, written exception, county fallback |
| [§ 102.166(1)](https://www.flsenate.gov/Laws/Statutes/2025/102.166) | `manual`, `manual_required_iff` | Second unofficial returns, inclusive 0.25% comparison, written exception, overvote and undervote exception |
| [§ 97.021](https://www.flsenate.gov/Laws/Statutes/2025/0097.021) | `Pool` | Accept external classifications of overvotes and undervotes |
| [Division of Elections Guide 0010, December 2023](https://soe.dos.state.fl.us/pdf/DE%20Guide%200010%20-%20Recount%20Procedure%20Summary_Final%2020231208.pdf) | `covered`, `route`, `guide_examples` | Exclusions, sequence of reports and three numerical illustrations |
| [Division of Elections FAQ, question 12](https://dos.fl.gov/elections/contacts/frequently-asked-questions/faq-elections) | `candidateRequest` | Candidate requests, including judicial candidates where eligible |
| [§ 100.181](https://www.flsenate.gov/Laws/Statutes/2025/0100.181) and [§ 105.051](https://www.flsenate.gov/Laws/Statutes/2025/0105.051) | `office_tie_review`, `guide_examples` | Reasons to supply the relevant comparison and refer ties for review |

### What the caller must establish

1. **Contest and comparison.** Determine which candidate was defeated or
   eliminated, or how far a measure or retention question was from the
   required outcome. The library excludes presidential preference primaries
   and political party executive committee elections per Guide 0010. The
   command line accepts only the three covered contest types.
2. **Vote totals.** Use all counted votes for the affected office or question,
   including credited write-ins. Exclude overvotes, undervotes and votes
   in unrelated contests. Keep the two compared choices in the same order
   across counties, even where the local leader changes. Supply each county
   once. The program does not select the advancing candidates or derive a
   supermajority threshold.
3. **Written requests.** A complete request means that the appropriate
   candidates have validly asked in writing to forgo that stage. This is a
   factual and legal input. An oral or ineligible request has no effect.
   Ambiguous coverage is referred for review if it matters. A candidate
   cannot waive a recount of a ballot measure. An exception removes the
   modeled duty to order a recount. It does not prohibit one.
4. **Votes needed to change the outcome.** Provide the legally determined
   positive number and the jurisdiction-wide overvote and undervote counts.
   The exception applies if their sum is strictly smaller than that number.
   The statute uses an outcome test. The model permits the caller to leave
   that test unresolved.

A zero gap with a positive denominator meets both numerical tests.
For an office, the model refers ties to review because the gap alone does
not identify a defeated candidate. Section 100.181 addresses certain
final ties by lot. The program makes no draw or final tie determination.
A zero denominator fails both numerical tests and goes to review for
covered contests. The CLI rejects invalid totals before evaluating a case.

[Recounts.lean](Recounts.lean) keeps the two reports and their requests
separate. `manual_implies_same_machine` applies to identical evidence.
`updated_returns_matter` proves why the distinction matters when the
second tally changes. `route` models the mandatory path only. It waits
for missing second returns when the first stage requires an order.

### What a ballot pool can change

[Review.lean](Review.lean) holds existing credits fixed and allows at most
one new vote per reviewed ballot for one office. If A leads B by `g > 0`,
then B can reach a tie with `g` new votes and take the lead with `g + 1`.
`sharp_capacity` proves both bounds are attainable in this abstract allocation
model. `target_changes_duty_iff` proves that, once the other conditions hold,
the two targets change the manual decision exactly when the pool equals `g`.
Neither target is presumed to govern every legal outcome. This calculation
does not predict what reviewers will find on any actual ballot.

## Procedure and applicable version

[Chapter 2026-26, Laws of Florida](https://laws.flrules.org/2026/26),
§§ 23, 24 and 34, amends both recount sections with an effective date
of January 1, 2027. The [2026 text of § 102.141](https://flsenate.gov/Laws/Statutes/2026/0102.141)
and [§ 102.166](https://flsenate.gov/Laws/Statutes/2026/0102.166) already
incorporates the amendments. Select the applicable version explicitly in
[Florida.lean](Florida.lean). The version flag controls ordering authority only.

| Race | `before2027` under the 2025 text | `from2027` under the amended text |
| --- | --- | --- |
| Multicounty | Secretary of State | Secretary of State |
| Single-county federal or state | Secretary of State | Certifying board |
| Other single-county | Certifying board | Certifying board |

The board is the county canvassing board or the responsible local certifying
board. `authority_change_iff` isolates the row that changes. The CLI tests
thresholds and exceptions independently of who issues an order.

Ordinary state reporting times are represented as day offsets from the
election and minutes since midnight. Apply the schedules only where the
filing requirements of § 102.141(5), (7)(c) and
[§ 102.112(2), (4)](https://www.flsenate.gov/Laws/Statutes/2025/102.112)
apply, including the relevant Secretary-ordered recount condition.

| Election | First unofficial | Second unofficial | Official |
| --- | --- | --- | --- |
| Primary | Day 3, noon | Day 5, 3 p.m. | Day 8, noon |
| General | Day 4, noon | Day 9, 3 p.m. | Day 13, noon |

- If a county cannot finish on time, its second report repeats its first
  returns. A detailed explanation and completion of the work are still
  required. `mixed_counties` shows how another county’s timely changes
  affect the combined margin. For an applicable emergency, the commission’s
  official filing deadline must be supplied separately.
- `correctionOK` and `touchscreenOK` separately test selected duties under
  § 102.141(7)(a)–(b), including the day 11 incident report and reliance on
  precinct counters in a discrepancy.
- Under § 102.166(2)–(5), `reviewReady` and `validTeam` check recorded facts
  about public human review, certified sorting and team composition.
  Unresolved referrals wait for the board. Duplicate ballots wait for
  comparison with the originals. The caller supplies voter-intent findings,
  ballot identity, review completeness and the feasibility of mixing parties.
- `checkedResult` is a restricted example for one office and one review team.
  It requires complete machine work, proper orders at both stages, and one
  resolved entry per supplied ballot. `result_conserves_votes` accounts for
  each entry as a new vote or an uncredited ballot. The deadline and equipment
  checks are independent of this example.

The library omits mark recognition, ballot custody, notice, election
contests in court and certification decisions. It does not implement the
full [Florida Administrative Code Rule 1S-2.031](https://flrules.org/gateway/RuleNo.asp?id=1S-2.031)
or every procedure for each voting system.

## Guide examples

[Examples.lean](Examples.lean) uses the raw counts on page 4 of Guide 0010.
The following results are numerical comparisons before exceptions.

| Example | Gap and total | Machine | Manual |
| --- | --- | --- | --- |
| Two candidates | 9,845 − 9,755 = 90 of 19,600 | Yes | No |
| Majority against the remaining candidates combined | 4,583 − (3,260 + 1,319) = 4 of 9,162 | Yes | Yes |
| Second and third place | 4,075 − 4,010 = 65 of 15,400 | Yes | No |

The first two printed percentage subtractions in the guide differ from
ordinary subtraction. The displayed shares give 0.46 and 0.04 percentage
points, respectively. The raw totals yield about 0.4592% and 0.0437%.
All three pairs of threshold decisions match the guide. The separate
`rounding_counterexample` illustrates how display rounding can change a
decision if used in place of the original counts.

## 2018 general election

The Florida Division of Elections publishes county results for November 6,
2018. The links in the first column lead to the original county tables.

| Office | A | B | Other votes | Contest total |
| --- | --- | --- | ---: | ---: |
| [Governor](https://results.elections.myflorida.com/DetailRpt.Asp?ELECTIONDATE=11%2F6%2F2018&RACE=GOV) | DeSantis 4,076,186 | Gillum 4,043,723 | 100,652 | 8,220,561 |
| [U.S. Senate](https://results.elections.myflorida.com/DetailRpt.Asp?ELECTIONDATE=11%2F6%2F2018&RACE=USS) | Scott 4,099,505 | Nelson 4,089,472 | 1,028 | 8,190,005 |
| [Commissioner of Agriculture](https://results.elections.myflorida.com/DetailRpt.Asp?DATAMODE=&DIST=&ELECTIONDATE=11%2F6%2F2018&GRP=&PARTY=&RACE=AGR) | Caldwell 4,026,201 | Fried 4,032,954 | 0 | 8,059,155 |

For each county and race, `rows2018` keeps the first two columns in source
order and sums all remaining candidate columns, including write-ins, into
`others`. The statewide proofs sum these 67 rows per office. Compare the
[Governor and Cabinet summary](https://results.elections.myflorida.com/SummaryRpt.asp?DATAMODE=&ElectionDate=11%2F6%2F2018&Race=CAB)
and [federal summary](https://results.elections.myflorida.com/SummaryRpt.asp?DATAMODE=&ElectionDate=11%2F6%2F2018&Race=FED).
The checked rows are stored locally, so verification requires no live data feed.

The county comparisons are hypothetical tests on final subtotals within
statewide contests. No county is assigned an independent duty to order a
statewide recount. For examples of the actual 2018 decisions, see the
[Governor machine recount order](https://files.floridados.gov/media/700281/machine-recount-order-governor.pdf)
and [U.S. Senate manual recount order](https://files.floridados.gov/media/700303/manual-recount-us-senate-english.pdf).
The project does not reconstruct the 2018 unofficial returns.
