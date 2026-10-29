"""Lower a checked two-entry edit into Core and execute it with mandatory owners."""
import argparse
import json
import os
from pathlib import Path
import subprocess

parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("core", type=Path, help="Core source with a built vive and nativeC")
parser.add_argument("scratch", type=Path)
parser.add_argument("--cc", default="clang")
parser.add_argument("--sanitize", action="store_true")
args = parser.parse_args()
here = Path(__file__).resolve().parent
core = args.core.resolve()
out = args.scratch.resolve()
out.mkdir(parents=True, exist_ok=True)
libs = core / ".lake/build/lib/lean"
env = {**os.environ, "LEAN_PATH": f"{out}:{libs}"}

def run(argv, **kwargs):
    return subprocess.run(argv, text=True, check=True, stdout=subprocess.PIPE, **kwargs).stdout

run(["lean", "-o", out / "Checker.olean", "Checker.lean"], cwd=here, env=env)
body = run(["lean", "Lower.lean"], cwd=here, env=env)
src = out / "client.vive"
src.write_text((here / "client.vive.in").read_text().replace("# EDIT_PAIR", body))
bins = core / ".lake/build/bin"
admission = run([bins / "vive", "check", src]).strip()
unit = run([bins / "nativeC", "export", src, "visit_pair", "vive_visit_pair"])
(out / "unit.c").write_text(unit)
(out / "host.c").write_text('''#include "owner_trace.h"
#include "unit.c"
int main(void) {
    unsigned mask, mode;
    int deny;
    while (scanf("%u %u %d", &mask, &mode, &deny) == 3) {
        trace_begin(deny);
        uint64_t result = UINT64_MAX;
        bool ok = vive_visit_pair(mask, mode, &result);
        trace_print(ok, result);
    }
}
''')
flags = ["-O2", "-std=c11", "-I", core / "runtime", "-I", core / "bench/owned-vector"]
if args.sanitize:
    flags += ["-g", "-fsanitize=address,undefined", "-fno-sanitize-recover=all"]
run([args.cc, *flags, out / "host.c", "-o", out / "host"])

def batch(cases):
    return run([out / "host"], input="".join(f"{mask} {mode} {deny}\n" for mask, mode, deny in cases)).splitlines()

def decode(row):
    success, result, attempts, *events = row.split()
    released = [tuple(map(int, event.split(","))) for event in events]
    assert len({attempt for attempt, _, _ in released}) == len(released)
    assert all(size == 16 for _, size, _ in released)
    return int(success), int(result), int(attempts), released

def expected(mask, mode, acquired=True):
    positions = [i for i in range(8) if mask & (1 << i)]
    resident = [i + 10 for i in positions]
    visits = min(2, len(resident))
    displaced = []
    if visits == 2:
        if mode == 0:
            resident[0], resident[1] = resident[1], resident[0]
        elif acquired:
            displaced.append(resident[0])
            resident[0] = 90
    value = 0
    for i, tag in zip(positions, resident):
        value = (value * 257 + i + tag) % 2**64
    return (value * 257 + visits) % 2**64, displaced + resident


summaries = {}
for mode, name in enumerate(("swap", "replace")):
    normal = batch([(mask, mode, -1) for mask in range(256)])
    (out / f"{name}-normal.tsv").write_text("\n".join(normal) + "\n")
    denials = []
    allocations = {}
    for mask, row in zip(range(256), normal, strict=True):
        ok, result, attempts, releases = decode(row)
        digest, tags = expected(mask, mode)
        assert ok and result == digest and [tag for _, _, tag in releases] == tags, (mask, row)
        allocations[mask] = {attempt: tag for attempt, _, tag in releases}
        denials.extend((mask, mode, i) for i in range(attempts))

    denied = batch(denials)
    (out / f"{name}-denied.tsv").write_text("\n".join(denied) + "\n")
    release_count = sum(len(r) for r in allocations.values())
    recovered = 0
    for (mask, _, deny), row in zip(denials, denied, strict=True):
        ok, result, attempts, releases = decode(row)
        assert attempts == deny + 1, (mask, deny, row)
        if allocations[mask].get(deny) == 90:
            digest, tags = expected(mask, mode, acquired=False)
            assert ok and result == digest, (mask, deny, row)
            recovered += 1
        else:
            assert not ok and result == 2**64 - 1, (mask, deny, row)
            tags = [tag for attempt, tag in sorted(allocations[mask].items()) if attempt < deny]
        assert [tag for _, _, tag in releases] == tags, (mask, deny, row)
        release_count += len(releases)

    reference, reference_denials = {}, []
    for mask in [0, 1, 2, 3, 5, 18, 36, 128, 129, 170, 254, 255]:
        invocation = [bins / "nativeC", "reference", src, "visit_pair", str(mask), str(mode), "--fuel", "20000"]
        report = json.loads(run(invocation))
        assert report == {"status": "ok", "result": expected(mask, mode)[0]}
        reference[mask] = report["result"]
        for deny in range(decode(normal[mask])[2]):
            report = json.loads(run([*invocation, "--deny-allocation", str(deny)]))
            want = {"status": "err", "result": None}
            if allocations[mask].get(deny) == 90:
                want = {"status": "ok", "result": expected(mask, mode, acquired=False)[0]}
            assert report == want, (mask, deny, report)
            reference_denials.append([mask, deny, report])
    (out / f"{name}-reference-denied.json").write_text(json.dumps(reference_denials) + "\n")
    summaries[name] = {"normal": len(normal), "denied": len(denied),
                       "recovered_during_two_holes": recovered,
                       "owner_releases": release_count, "reference": reference,
                       "reference_denials": len(reference_denials)}

summary = {"checked": admission, "modes": summaries, "generated_core_bytes": len(body.encode()),
           "generated_c_bytes": len(unit.encode())}
(out / "result.json").write_text(json.dumps(summary, indent=2) + "\n")
print(json.dumps(summary))
