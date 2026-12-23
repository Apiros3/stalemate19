# Proved acceleration of the reserve calculation

The main result is `Chess.Cpp.Victim.Exec.Fast.evaluateRow_eq` in ReserveFast.lean. For every input array it proves equality with `Chess.Cpp.Victim.Exec.evaluateRow`. The result covers the base reserve and both functions in the surface, including obstacle flags and all victim prices. It requires no input validation or supplied distance table.

## Geometry and breadth-first search

ReserveGeo computes a list of reachable destinations on an empty board for each officer and source. Each arc carries its destination and all intermediate squares that must remain clear. The theorem `fires_iff` equates the test on an arc with the original legal edge predicate. The stationary pieces are filtered once per mask. The proof still excludes the moving piece itself and handles the special castling obstruction.

ReserveStep uses a queue and a 64-entry distance array. The first visit to an unseen destination sets its distance and enqueues it. A second visit leaves it unchanged. The theorem `block_ok` describes the effect of processing the entire current frontier, including multiple routes to one destination. ReservePath proves by induction that every distance agrees with the original breadth-first layers and that the queue represents exactly the next frontier. The search stops after nine layers. Off-board lookups retain the reference function.

## Reverse scan and mask loop

ReservePeel replaces the logical test for an occupied square with a direct lookup of its kind. Cached predecessor lists cover every admissible source and cache the intermediate squares. With one move remaining, the candidate source is the piece's reference square. The scan keeps the original removal order, castling step, stopping criteria and recursion bound. The theorem `trial_eq` proves equality for all residual states, orders and fuel values.

ReserveFast caches the three empty-board geometries for the initial check. Each return mask gets one table for its budget probes. In the absence of castling the same table can be used again for victim prices. The proof establishes equality of each budget probe, the update for a single mask, the recursive sweep, and finally the entire result. The final theorem uses only `propext`, `Classical.choice` and `Quot.sound`.

This optimization concerns numerical reserve and victim prices. Candidate coverage, the assignment audit and the final recursive search are separate parts of the checker.

## Optional regression check

After building the five proof modules, run this from the directory containing ReserveRun.lean, with the compiled modules and their prerequisites in LEAN_PATH.

```bash
lean -s 131072 -j1 -DwarningAsError=true --run ReserveRun.lean sample10.txt
```

The ten archived candidates were selected after shuffling the concatenated 17-ply and 18-ply records with Python's `random.Random(3145)`. The test compares the base reserve, 64 victim prices and 64 stationary flags on each row. A Lean interpreter run matched all values and measured 4,456 ms for the accelerated implementation and 17,167 ms for the original, including startup of the cached tables. These timings were taken under concurrent compilation and do not represent native checker throughput.
