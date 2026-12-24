"""Show the number of checkpoints for the current full schedule."""

import json
from build import FULL

manifest = FULL / "schedule.json"
if not manifest.is_file():
    raise SystemExit("No schedule yet. Run ./verify plan or ./verify full first.")

schedule = json.loads(manifest.read_text())
for label, packet in (("Packets", True), ("Joins", False)):
    names = [n for n in schedule if n.startswith("SprintPacket") == packet]
    count = sum(
        (FULL / (n + ".stamp")).is_file() and (FULL / (n + ".olean")).is_file() for n in names
    )
    percent = count / len(names) if names else 0
    print(f"{label:7} {count:4} / {len(names):4}  {percent:5.1%}")
print("Task durations vary. Use ./verify check to validate all checkpoints.")
