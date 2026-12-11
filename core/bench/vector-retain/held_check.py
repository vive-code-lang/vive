"""Follow both mandatory values through removal, refill, settlement and allocator refusal."""
from itertools import product
import json
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
CORE = HERE.parents[1]
sys.path.insert(0, str(CORE.parent))
from core.bench.held_owners import record_pair

out = Path(sys.argv[1])
out.mkdir()
cases = [(a, b, 0, 0, deny) for a, b in product((0, 1, 2**64-1), repeat=2) for deny in (-1, 0, 1, 2, 3)]
answers = record_pair(HERE / "held.vive", CORE, cases, out / "held")
refs = [dict(first=a, second=b, deny=deny, result=answer)
        for (a, b, _, _, deny), answer in zip(cases, answers, strict=True)]
(out/'reference.json').write_text(json.dumps(refs)+'\n')
print(len(cases),'mandatory removed-outlives-refill histories and Reference outcomes')
