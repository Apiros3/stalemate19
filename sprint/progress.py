"""Summarize completed tasks in the local Rush full run."""
from pathlib import Path

directory = Path(__file__).resolve().parent / "runs" / "rush-full"
if not (directory / "SprintForest.lean").is_file():
    raise SystemExit("No full run schedule found. Run the plan or full command first.")

for label, patterns in (("Packets", ("SprintPacket*",)), ("Joins", ("SprintNode*", "SprintForest"))):
    sources = [f for pattern in patterns for f in directory.glob(pattern + ".lean")]
    done = sum(f.with_suffix(".stamp").is_file() for f in sources)
    ratio = done / len(sources) if sources else 0
    bar = ("#" * int(32 * ratio)).ljust(32, "-")
    print(f"{label:7} [{bar}] {done:4} / {len(sources):4}  {ratio:5.1%}")
print("Counts reflect local checkpoints. Task durations vary.")
