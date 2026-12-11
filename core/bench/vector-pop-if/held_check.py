"""Settle a mandatory popped value after restoring and refilling its original vector."""
from itertools import product
import json
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
CORE = HERE.parents[1]
sys.path.insert(0, str(CORE.parent))
from core.bench.held_owners import record_pair

out, issuer = map(Path, sys.argv[1:])
out.mkdir()
cases = [(a, b, mode, 0, deny) for a, b, mode, deny in
         product((0, 1, 2**64-1), (0, 1, 2**64-1), (0, 1), (-1, 0, 1, 2, 3))]
answers = record_pair(HERE / "held.vive", issuer, cases, out / "native")
refs = [dict(case=case, answer=answer) for case, answer in zip(cases, answers, strict=True)]
(out/'reference.json').write_text(json.dumps(refs)+'\n')
print(len(cases),'mandatory tail/restoration/refill histories and Reference outcomes')
