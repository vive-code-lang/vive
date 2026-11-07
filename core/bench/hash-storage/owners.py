"""Follow client owner addresses across holes, clear, refill and allocation refusal."""
import argparse
from itertools import product
import os
from pathlib import Path
import json
import subprocess as sp
import tempfile

from client import BIN,CORE,HERE,prepare_owners
from hash_backing import BACKING
from check import rows


def model(kind,case,deny):
    reserve,n,holes,refill=case
    room=BACKING[kind].reserve(reserve)
    attempts=0
    live={}
    groups=[]

    def allocate():
        nonlocal attempts
        ordinal=attempts
        attempts+=1
        return None if ordinal==deny else ordinal

    def backing():
        return all(allocate() is not None for _ in range(BACKING[kind].allocations))

    def fill(count):
        nonlocal room
        for tag in range(count):
            owner=allocate()
            if owner is None:return False
            if len(live)==room:
                if not backing():
                    groups.append([(owner,16,tag)])
                    return False
                room=BACKING[kind].grow(room)
            live[tag]=owner
        return True

    def clear():
        if live:groups.append([(owner,16,tag) for tag,owner in live.items()])
        live.clear()

    ok=(not room or backing()) and fill(n)
    if ok and holes:
        for tag in range(0,n,2 if holes==1 else 1):
            query=allocate() if kind=="set" else -1
            if query is None:
                ok=False;break
            groups.append([(live.pop(tag),16,tag)])
            if kind=="set":groups.append([(query,16,tag)])
    old=len(live)
    if ok:
        clear()
        ok=fill(refill)
    clear()
    return (int(ok),old*33*33+refill if ok else 0,attempts),groups


def first_insert(kind, case, denied):
    key, value, _, retry = case
    if denied == 0:
        return (False, 0, 1), []
    owners = [(0, 16, value)]
    if kind == "map":
        if denied == 1:
            return (False, 0, 2), [[(0, 16, key)]]
        owners = [(0, 16, key), (1, 16, value)]
    first_backing = len(owners)
    backing_allocations = BACKING[kind].allocations
    allocated = first_backing + backing_allocations
    if first_backing <= denied < allocated:
        # The refused insert returns the original owners and an empty table.
        digest = 13
        for word in (key, value, 0, 0, retry):
            digest = (digest * 33 + word) % (1 << 64)
        return (True, digest, denied + 1 + retry * backing_allocations), [owners]
    return (True, 1, allocated), [owners]


def check_traces(tmp, kind, src, entry, trials, predict, reference_case, sanitize):
    flags = ["-fsanitize=address,undefined", "-fno-sanitize-recover=all"] if sanitize else []
    (tmp / "unit.c").write_bytes(sp.check_output([BIN / "nativeC", "export", src, entry, "vive_hash_trace"]))
    exe = tmp / "owners"
    sp.run([os.getenv("CC", "cc"), "-std=c11", "-O2", *flags, "-I", CORE / "runtime", "-I", tmp,
            HERE / "audit.c", "-o", exe], check=True)
    observed = rows(exe, [(*case, deny) for case, deny in trials])
    releases = refs = failures = 0
    for number, ((case, deny), line) in enumerate(zip(trials, observed, strict=True)):
        header, groups = predict(kind, case, deny)
        words = line.split()
        actual = [tuple(map(int, value.split(","))) for value in words[3:]]
        assert tuple(map(int, words[:3])) == header, (kind, case, deny, words, header)
        offset = 0
        for group in groups:
            assert sorted(actual[offset:offset + len(group)]) == sorted(group), (kind, case, deny, actual, groups)
            offset += len(group)
        assert offset == len(actual)
        releases += offset
        failures += 0 <= deny < header[2]
        if reference_case(number, case, deny):
            refusal = ["--deny-allocation", str(deny)] if deny >= 0 else []
            result = json.loads(sp.check_output([BIN / "nativeC", "reference", src, entry,
                                                *map(str, case), *refusal, "--fuel", "2500000"]))
            assert result == dict(status="ok" if header[0] else "err",
                                  result=header[1] if header[0] else None), (kind, case, deny, result, header)
            refs += 1
    print(kind, entry, len(trials), "native histories;", refs, "Reference;",
          releases, "original owner releases;", failures, "injected refusals")


def check(tmp, sanitize):
    for kind in ("map", "set"):
        cases = list(product((0, 5, 9), (0, 1, 4, 8), range(3), (0, 1, 4, 8)))
        trials = [(case, -1) for case in cases]
        for case in cases:
            reserve, count, holes, refill = case
            if reserve == 0 and holes == 1 and count in (4, 8) and refill in (4, 8):
                attempts = model(kind, case, -1)[0][2]
                trials.extend((case, deny) for deny in range(attempts + 1))
        check_traces(tmp, kind, prepare_owners(tmp, kind), "owner_trace", trials, model,
                     lambda i, c, d: i % 37 == 0 or d >= 0 and c == (0, 8, 1, 8), sanitize)

        maximum = (1 << 64) - 1
        first = product((0, 11, maximum), (0, 22, maximum), range(2), range(2))
        trials = [(case, deny) for case in first for deny in (-1, 0, 1, 2, 3)]
        check_traces(tmp, kind, HERE / f"first_{kind}_owners.vive", f"first_owned_{kind}",
                     trials, first_insert, lambda i, c, d: i % 7 == 0 or c[:2] == (11, 22), sanitize)


if __name__=="__main__":
    ap=argparse.ArgumentParser(description=__doc__);ap.add_argument("--sanitize",action="store_true")
    with tempfile.TemporaryDirectory() as d:check(Path(d),ap.parse_args().sanitize)
