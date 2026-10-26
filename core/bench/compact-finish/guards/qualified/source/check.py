"""Compare immediate, joined and previously spent compaction vacancies."""
import argparse
from importlib import import_module
from itertools import product
from pathlib import Path
import sys
import tempfile

HERE=Path(__file__).resolve().parent
CORE=HERE.parents[1]
sys.path.insert(0,str(CORE))
probe=import_module("bench.deque-gap.check")
MASK=(1<<64)-1


def expected(n, skip, route, external, deny):
    calls = int(n != 0)
    if n and deny == 0:
        return False, 0, calls, []
    read = []
    events = []
    h = 7
    for i in range(n):
        token = calls
        calls += 1
        if token == deny:
            break
        read.append((token,16,i))
    else:
        holes = min(skip,n)
        events.extend(read[:holes])
        read = read[holes:]
        kept = []
        if route != 1 and not read:
            h += 15
        elif route in (0,2):
            kept.append(read.pop(0))
            h += 21
        else:
            if route == 3:
                kept.append(read.pop(0))
            token = calls
            calls += 1
            if token == deny:
                h += 81
            else:
                extra = (token,16,external)
                if holes:
                    kept.append(extra)
                    h += 21
                else:
                    events.append(extra)
                    h += 31
        read = kept + read
    for item in reversed(read):
        events.append(item)
        h = ((h*33+item[2])*33+(item[2]^90)) & MASK
    return True,h,calls,events


def cases():
    for n in range(9):
        for skip, route, external, deny in product(range(n+2),range(4),(53,99),range(-1,n+3)):
            yield n,skip,route,external,deny


if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--sanitize",action="store_true")
    args=p.parse_args()
    with tempfile.TemporaryDirectory() as d:
        n,refs=probe.check(HERE/"holdout.vive","guard_holdout",cases(),expected,args.sanitize,Path(d))
        print(f"{n} custody histories and {refs} independent reference cases passed")
