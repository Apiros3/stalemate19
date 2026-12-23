# The bitboard board invariant

The Lean kernel verifies `BitSearch.Fast.Site.actualRule : GeometryRule geometry Whole` without hypotheses. Theorem `actualEquivalent` in GeoRule.lean states that for any setup vector, window, cache choice and prior visit count, the optimized bitboard run and the earlier bitboard run return the same answer and visit count. The two implementations are Fast.run and BitSearch.run.

The top-level application in GeoApply.lean replaces the board premise of ScanBridge. The resulting `Chess.Generator.Scan.minimum_after_layout` still requires the two simulation statements linking the earlier bitboard run to the separate indexed model and the numerical premise. `actualRule` is independent of those statements.

## Proof structure

* LineCore and LineStage track the occupant and location maps in both directions. A move removes a captured piece when present, moves the selected piece, and may move a castling rook. Each operation preserves the inverse maps. The proof handles en passant by allowing the capture and destination squares to differ.
* LineBytes and LinePaid connect these operations to actual ByteArray writes. LinePaint and LineMasks prove that the color and king occupancy masks agree with the resulting maps, including promotion and both rook moves. The proof tracks the king kind for each identity and preserves all live royal pieces.
* LineWhole proves initialization. LineIssue proves the required move shape for every original move emitted by the traversal. LineRights proves any surviving right still has its original king and rook on their home squares. LineEP proves the intermediate square of a double pawn advance is empty, and that its associated capture square cannot contain a friendly piece or a king.
* LineInvariant combines the transition facts under a finite test on three shared geometry tables. It permits any nonnegative charge value. The prior search proof requires only the values 0 and 1.
* GeoStep factors the original table construction by definitional equality. GeoDecomp and GeoFold prove how the two nested loops populate the relevant fields. GeoTrack proves that any pawn bit on the two target tables arose from the corresponding legal geometric pattern. GeoBetween proves the actual table entries on aligned rays. GeoRule finishes the static check with kernel reduction over the four castling pairs and the candidate double steps. This discharges the finite geometry premise without trusting an external run.

The main proofs print only propext, Classical.choice and Quot.sound. The optional 19-module rebuild script check_invariants.sh requires LEAN_PATH to contain the base, extension and Formal compiled modules as absolute paths. It uses a fresh directory. The log is invariants.log.
