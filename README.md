# Florida election recounts in Lean 4

[![Verify](https://github.com/JuanARoig/lean-florida-elections/actions/workflows/ci.yml/badge.svg)](https://github.com/JuanARoig/lean-florida-elections/actions/workflows/ci.yml)
[![Lean 4.37.1](https://img.shields.io/badge/Lean-4.37.1-315c83)](lean-toolchain)
[![MITNC-1.0](https://img.shields.io/badge/license-MITNC--1.0-86432c)](LICENSE)

**Can every county be outside Florida’s 0.5% recount threshold while the state as a whole is inside 0.25%?**

Yes. In Florida’s 2018 Commissioner of Agriculture election, the final margin
exceeded 0.5% in **all 67 counties**. Statewide, Nikki Fried led Matt Caldwell
by **6,753 votes out of 8,059,155** (0.0838%). Each candidate led in different
counties, so their local leads largely canceled out.

[`agriculture_statewide_manual`](Examples.lean) proves both facts from the county
rows. It adds votes for each candidate across counties before taking the
absolute difference. Applying a cutoff to each county first would miss this case.

![Final statewide margins in 2018 compared with the two cutoffs. Governor 0.3949%, U.S. Senate 0.1225%, Commissioner of Agriculture 0.0838%.](margins.svg)

These are [official final results](SOURCES.md#2018-general-election). They
illustrate the arithmetic. Florida uses **two sets of unofficial returns**
to decide whether to order recounts.

## Run it

Install [Elan](https://github.com/leanprover/elan) and run these commands
from the repository root. The project pins Lean 4.37.1 and uses no external
Lean packages.

```sh
lake build
lake exe recount replay 2018
lake exe recount limits 20000
lake exe recount case office 52 20000 50 20000 15 35 50
```

The last command starts with a 52-vote gap in 20,000 votes. The second
report puts the gap at 50. There are 15 overvotes and 35 undervotes. With
50 supplied as the number of votes needed to change the outcome, it prints

```text
Machine | order required
Manual | order required
```

Change the last argument to `51` and the manual decision becomes
`too few overvotes and undervotes`. Use `'?'` for an unresolved legal question
and the result is `review needed`. The program keeps that input separate
from the margin. Under the assumptions in [Review.lean](Review.lean), 50
new votes can erase a 50-vote lead and 51 can reverse it.

## How close is close enough?

For a positive number of votes `n` in the affected contest and a legally
relevant gap `g`, the comparisons use integers. Equality counts.

| Stage | Returns used | Test | Largest gap at 20,000 votes |
| --- | --- | --- | ---: |
| Machine, § 102.141(7) | First unofficial | `200 × g ≤ n` (0.5%) | 100 |
| Manual, § 102.166(1) | Second unofficial | `400 × g ≤ n` (0.25%) | 50 |

The denominator includes all votes counted for that contest. One additional
vote for a third candidate can change the result even if the leading pair
stays fixed. Try these two commands.

```sh
lake exe recount pair 5024 4974 1    # 50 of 9,999 is outside both cutoffs
lake exe recount pair 5024 4974 2    # 50 of 10,000 is exactly 0.5%
```

With exactly two candidates, the margin and the total have the same parity.
This forces an even margin at either exact boundary. Lean proves that the
following are the smallest possible non-tied results and characterizes
**every** exact boundary, with the leader listed first.

| Stage | Smallest result inside or on the cutoff | All results exactly on the cutoff, integer k ≥ 1 |
| --- | --- | --- |
| Machine | 101–100 | (201k, 199k) |
| Manual | 201–200 | (401k, 399k) |

See `smallest_close_contest`, `smallest_attained` and `exact_boundary_iff`
in [Thresholds.lean](Thresholds.lean).

## Using the calculator

```text
recount limits TOTAL
recount pair A B OTHER
recount machine KIND GAP TOTAL [REQUEST]
recount manual KIND GAP TOTAL OVER UNDER NEEDED [REQUEST]
recount case KIND GAP1 TOTAL1 GAP2 TOTAL2 OVER UNDER NEEDED [REQUEST1 REQUEST2]
recount replay 2018
```

- `KIND` accepts `office`, `retention` or `measure`. Supply the relevant contest
  gap. For `pair`, choose the decisive pair and include all remaining counted
  votes in `OTHER`.
- `REQUEST` defaults to `none`. Other values are `oral`, `ineligible`, `written`
  and `unclear`. Use `written` only for a verified, complete request by the
  eligible candidates for that stage. Candidate requests have no effect on measures.
- `OVER` and `UNDER` cover the entire jurisdiction for the contest. Supply a
  positive `NEEDED` or `'?'`. Tied office races go to review. Zero totals and
  gaps larger than the total cause an input error.
- `case` follows the mandatory sequence. A first-stage exception stops this
  path. Use `manual` to examine a second report independently.

This is an educational model of selected Florida recount provisions.
[Sources and assumptions](SOURCES.md) explains which judgments stay with
election officials and how the January 1, 2027 change in ordering authority
is handled. The calculator cannot certify an election or provide legal advice.

## Proofs and verification

| Module | Named theorems | Examples |
| --- | ---: | --- |
| [Thresholds](Thresholds.lean) | 29 | Exact cutoffs, parity, county aggregation |
| [Recounts](Recounts.lean) | 18 | Two-stage decisions, written requests, strict ballot exception |
| [Review](Review.lean) | 16 | Ties and reversals, counting teams, referrals, ballot accounting |
| [Florida](Florida.lean) | 14 | Ordering authority, deadlines, late returns, completed reviews |
| [Examples](Examples.lean) | 11 | State guidance, rounding, 2018 county sums |

```sh
lake test         # numerical, procedural and historical checks
bash verify.sh    # full Linux verification, including the CLI and proof replay
```

[Tests.lean](Tests.lean) runs 622,014 threshold checks and 73,920 manual
exception checks, plus procedural and county data tests. [Audit.lean](Audit.lean)
limits axiom dependencies to `propext`, `Classical.choice` and `Quot.sound`.
This rejects unfinished proofs. [verify.sh](verify.sh) replays the five modules
with `leanchecker` and `leanchecker-paranoid`, then exports **88 theorems** and
their dependencies for `con-ron`, `con-leche` and `nanoda_bin`.

## License

Copyright © 2026 Juan Andres Roig. The original project material uses the
[MIT + NO CLAUDE License (MITNC-1.0)](LICENSE), a source-available license with
an exclusion for Anthropic and related parties. See the
[original template](https://github.com/the-shop/mitnc). The legal texts and
official results remain attributable to their respective sources.
