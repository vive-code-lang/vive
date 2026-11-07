"""Exercise immutable hash-table probes across full hash collisions and allocator refusal."""
import argparse
from itertools import product
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile

from check import BIN, CORE, HERE, MASK, build, digest

sys.path.insert(0, str(HERE.parent / "hash-storage"))
from hash_backing import BACKING


def expected(is_map, n, target, deny):
    backing = BACKING["map" if is_map else "set"].initial_allocations(n)
    payloads = [(8, 17)] * n
    if is_map:
        payloads = [x for i in range(n) for x in ((8, 17), (16, i))]
    payloads.append((8, 17))
    total = backing + len(payloads)
    refused = 0 <= deny < total
    attempts = deny + 1 if refused else total
    events = [(backing + i, size, head) for i, (size, head) in enumerate(payloads)
              if not refused or backing + i < deny]
    if refused:
        return False, 0, attempts, events
    h = 31
    if target < n:
        values = [target, 17] + ([target, target ^ 90] * 2 if is_map else [target, 17])
        h = 7
        for value in values:
            h = (h * 33 + value) & MASK
    return True, h, attempts, events


def rejected(tmp):
    std = os.path.relpath(CORE / "std/owned_hash_map.vive", tmp.resolve())
    cases = {
        "query_origin": (
            "proc bad in map:ref<HashMap<word,word>> q:ref<word> v?:ref<word>@q ok map q v err map q\n"
            "  call map_get<word,word> map q v else miss\n  return ok\nmiss:\n  return err\nend",
            "must derive from"),
        "mutate_held": (
            "proc bad in map:HashMap<word,word> q:word v:word observed?:word ok = observed err =\n"
            "  locals view:ref<HashMap<word,word>> needle:ref<word> data:ref<word>\n"
            "  ref.local view map\n  ref.local needle q\n  call map_get<word,word> view needle data else miss\n"
            "  drop needle\n  drop view\n  call map_put<word,word> map q v -> observe observe\n"
            "observe:\n  ref.word observed data\n  return ok\nmiss:\n  return err\nend", "live read span or reference"),
    }
    for tag, (body, reason) in cases.items():
        source = tmp / f"{tag}.vive"
        source.write_text(f"import {std}\n{body}\n")
        result = subprocess.run([BIN / "vive", "check", source], capture_output=True, text=True)
        assert result.returncode and reason in result.stderr + result.stdout, (tag, result)


def main(sanitize):
    assert digest([0, 0, 1, 17]) == digest([1, 1099511628275, 1, 17])
    source = HERE / "collections.vive"
    count = refs = 0
    with tempfile.TemporaryDirectory() as d:
        tmp = Path(d)
        for is_map in (True, False):
            name = "read_map" if is_map else "read_set"
            exe = build(tmp, source, name, sanitize)
            cases = [(n, t, deny) for n in (0, 1, 2, 3, 4, 5, 8, 11)
                     for t, deny in product((*range(n + 2), MASK), range(-1, (2 if is_map else 1) * n + 5))]
            raw = "".join(f"{n} {t} {d}\n" for n, t, d in cases)
            rows = subprocess.check_output([exe], input=raw, text=True).splitlines()
            for i, ((n, target, deny), row) in enumerate(zip(cases, rows, strict=True)):
                ok, h, attempts, expected_events = expected(is_map, n, target, deny)
                a, b, c, *tokens = row.split()
                events = [tuple(map(int, v.split(","))) for v in tokens]
                assert (int(a), int(b), int(c), sorted(events)) == (ok, h, attempts, expected_events), (name, n, target, deny, row)
                if ok:
                    assert events[0] == expected_events[-1], (name, n, target, deny, events)
                if i % 67 == 0 or (n in (1, 2) and target in (0, 1) and deny == -1):
                    opts = ["--deny-allocation", str(deny)] if deny >= 0 else []
                    ref = json.loads(subprocess.check_output([BIN / "nativeC", "reference", source,
                                                              name, str(n), str(target), *opts]))
                    assert ref == {"status": "ok" if ok else "err", "result": h if ok else None}, (name, n, target, deny, ref)
                    refs += 1
            count += len(cases)
        rejected(tmp)
    print(f"{count} map/set collision, resident identity and denial histories, {refs} reference "
          "checks and two rejected loans passed")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--sanitize", action="store_true")
    main(parser.parse_args().sanitize)
