# Faster coverage tests

These modules replace three Boolean tests used in the generator. Their Lean theorems hold for arbitrary row data and budgets. The proofs use propext, Classical.choice and Quot.sound. No test result from the benchmark is used in a proof.

| Input test | Replacement | Equality theorem |
| --- | --- | --- |
| `Chess.Generator.Scan.Plain.test` | `Plain.Fast.quick` | `Chess.Generator.Scan.Plain.Fast.quick_eq` |
| `Chess.Post.Match.Scan.test` | `Match.Scan.Fast.test` | `Chess.Post.Match.Scan.Fast.test_eq` |
| `Chess.Post.Check.fourTests` | `Check.Fast.checks` | `Chess.Post.Check.Fast.checks_eq` |

## Proof structure

PlainPlan and PlainFast compile the unweighted cover search. The state keeps the remaining escape squares in the original scan order. Each option has a fixed price and a list of attacked squares in the initial scope. The proof shows that each step only removes squares, and that filtering the current list yields exactly the same next state. Equal compiled options have the same effect on the remaining computation, so the search can remove duplicates. Mandatory groups and optional choices are evaluated on demand. PlainQuick computes shared blockers once per mandatory pin and evaluates the price and attack predicates only at supported squares.

MatchFast constructs the same ordered list of payments. It computes the task list once per row. For a fixed square, source identity and kind, all possible victims have the same hit list. The new code shares that list and omits a repeated availability test already established by the source filter. The original matching recursion consumes the result.

CheckOffers builds optional weighted bids only for the first uncovered escape. The result at each square is proved to equal the corresponding filter of the original, including order. CheckFast proves the recursive search equal while keeping the active escape list. It evaluates the light test before the strong tests and reuses a repeated strong result when the budgets are equal. The conjunction is proved identical.

## Replay

Use Lean 4.19.0, a POSIX Python 3 environment, and the project's compiled baseline. With `lean` and `leanc` on PATH, build the scale dependencies and run the benchmark from the project root.

```sh
python3 scale/build.py 1 ScanSolve ScanMatchGo WeightedTests
python3 plain/replay_plain.py
```

The replay script imports the scale build helper. It checks and compiles the six new proof files plus PlainBench, links directly against the existing Lean object files, runs both versions separately and compares every Boolean result. Each CPU total includes process startup. The per-row times use the monotonic wall clock and may vary with machine contention.

The direct inputs in plain_samples.txt came from generator batch 8, path `0 7 6 14 0 17 21 12`, using the no-castle king step at (4, 0). They cover the first eight unweighted and weighted calls and two matching calls on that step. Each line contains the suite, ordinal, scalar inputs and 23 raw values. The unweighted input is the budget. Matching uses w, z and b. The weighted test uses the active-list length, h, w, d and price. Its state reads only those fields, with losses computed from h and the length. PlainBench fills the other state fields with inert values. The direct samples deliberately include expensive branches and do not measure end-to-end archive throughput.
