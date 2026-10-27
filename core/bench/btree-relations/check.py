"""Compare borrowed ordered-set queries with Rust, sorted keys, and fail-stop allocation."""
import argparse
import itertools
import json
import os
from pathlib import Path
import subprocess as sp
import tempfile

HERE = Path(__file__).resolve().parent
CORE = HERE.parents[1]
WORD = (1 << 64) - 1


def expected(case):
    n, m, base_a, base_b, step_a, step_b, flags, op, _ = case
    def keys(n, base, step, shrink):
        start = max(n - 2, 0) if shrink else 0
        return {(base + step * i) & WORD for i in range(start, n)}
    a = keys(n, base_a, step_a, flags & 4)
    b = keys(m, base_b, step_b, flags & 8)
    if op == 1:
        h = 7
        for s in (a, b):
            h = (h * 33 + bool(s)) & WORD
            if s:
                for key in (min(s), max(s)):
                    h = (h * 33 + key) & WORD
        return h
    return (7, None, int(a <= b), int(a >= b), int(a.isdisjoint(b)), 1, int(not a),
            2 * (33 * len(a) + len(b)) + int(not a))[op]


def outputs(exe, cases):
    data = ''.join(' '.join(map(str, case)) + '\n' for case in cases)
    return sp.check_output([exe], input=data, text=True).splitlines()


def build(tmp, native, cc, sanitize, trace):
    unit = tmp / 'unit.c'
    unit.write_bytes(sp.check_output([native, 'export', HERE/'set_relations.vive', 'relations', 'vive_range']))
    flags = ['-fsanitize=address,undefined', '-fno-sanitize-recover=all'] if sanitize else []
    exe = tmp / ('trace' if trace else 'native')
    sp.run([cc, '-std=c11', '-O2', *flags, *(['-DTRACE'] if trace else []), '-I', tmp, '-I', CORE/'runtime',
            HERE.parent/'btree-bounds/range_host.c', '-o', exe], check=True)
    return exe


def trace_cases(exe):
    runs = 0
    for n, m in [(0, 0), (0, 23), (1, 33), (3, 47), (3, 48), (21, 23), (35, 9)]:
        for base_a, base_b in [(0, 0), (0, 1), (40, 0)]:
            inputs = (n, m, base_a, base_b, 2, 2, 0)
            control = (*inputs, 0, 0)
            baseline = outputs(exe, [(*control, -1)])[0].split()
            builds = int(baseline[2])
            for op in range(1, 7):
                case = (*inputs, op, 0)
                expected_value = expected(case)
                complete = outputs(exe, [(*case, -1)])[0].split()
                assert complete[:2] == ['1', str(expected_value)]
                calls = int(complete[2])
                # Empty, wrong-size subset, and extrema need no scratch allocation.
                assert builds <= calls <= builds + 2
                if op == 1:
                    assert calls == builds
                denies = list(range(calls + 1))
                base = outputs(exe, [(*control, d) for d in denies])
                normal = outputs(exe, [(*case, d) for d in denies])
                retry = outputs(exe, [(*case[:-1], 1, d) for d in denies])
                for d, b, s, t in zip(denies, base, normal, retry, strict=True):
                    build_ok, _, attempts, *released = b.split()
                    for repeated, result in enumerate((s, t)):
                        ok, h, used, *events = result.split()
                        if build_ok == '0':
                            assert [ok, h, used, *events] == ['0', '0', attempts, *released]
                        else:
                            denied = builds <= d < calls
                            assert int(ok) == (not denied or repeated == 1), (case, d, result)
                            assert int(h) == (expected_value if int(ok) else 0)
                            assert events == released
                        runs += 1
    return runs


def check_map(tmp, native, checker, cc):
    source = HERE/'map.vive'
    unit = tmp/'map.c'
    unit.write_bytes(sp.check_output([native, 'export', source, 'map_ends', 'vive_map_ends']))
    host = tmp/'map_host.c'
    host.write_text('#include <inttypes.h>\n#include <stdio.h>\n#include "map.c"\n'
                    'int main(void) { uint64_t n, h; while (scanf("%" SCNu64, &n) == 1) {'
                    'if (!vive_map_ends(n, &h)) return 2; printf("%" PRIu64 "\\n", h); } }\n')
    exe = tmp/'map'
    sp.run([cc, '-O2', '-std=c11', '-I', CORE/'runtime', host, '-o', exe], check=True)
    sizes = (0, 1, 2, 9, 10, 23, 89, 257)
    answers = []
    for n in sizes:
        h = 7
        for value in ([1, 1 ^ 90, n, n ^ 90] if n else []):
            h = (h * 33 + value) & WORD
        answers.append(str(h))
        ref = sp.check_output([native, 'reference', source, 'map_ends', str(n), '--fuel', '8000000'])
        assert json.loads(ref) == dict(status='ok', result=h)
    assert outputs(exe, [(n,) for n in sizes]) == answers
    bad = tmp/'early-drop.vive'
    text = source.read_text().replace('import ../../std/', f'import {os.path.relpath(CORE / "std", tmp)}/').replace(
        'import ../borrowed_lookup/', f'import {os.path.relpath(HERE.parent / "borrowed_lookup", tmp)}/')
    bad.write_text('import storage\n' + text.replace('  call borrow_fold payload result else bad_payload',
                                '  drop first\n  call borrow_fold payload result else bad_payload', 1))
    result = sp.run([checker, 'check', bad], capture_output=True, text=True)
    assert result.returncode == 1 and "'first' has a live read span or reference" in result.stderr, result
    wrong = tmp/'wrong-set.vive'
    wrong.write_text(f'import storage\nimport {os.path.relpath(CORE/"std/btree_set.vive", tmp)}\n'
                     'proc wrong in a:ref<BTreeSet<word>> b:ref<BTreeSet<word>> key?:ref<word>@b '
                     'ok = key err =\n  call btree_set_first<word> a key ?\n  return ok\nend\n')
    result = sp.run([checker, 'check', wrong], capture_output=True, text=True)
    assert result.returncode == 1 and "must derive from 'b'" in result.stderr, result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--bin-dir', type=Path, default=CORE/'.lake/build/bin')
    parser.add_argument('--sanitize', action='store_true')
    args = parser.parse_args()
    native = args.bin_dir/'nativeC'
    cc = os.environ.get('CC', 'cc')
    sizes = [(0, 0), (0, 1), (23, 0), (1, 1), (9, 10), (23, 23), (23, 35),
             (35, 23), (1, 17), (17, 1), (3, 47), (3, 48), (3, 49), (48, 3), (91, 91), (4, 257)]
    geometry = [(0, 0, 1, 1), (0, 1, 2, 2), (1, 0, 2, 1), (37, 0, 1, 3),
                (0, 1024, 2, 1), (WORD - 9, WORD - 3, 3, 2)]
    cases = [(*nm, *geo, f, op, 0) for nm, geo, f, op
             in itertools.product(sizes, geometry, (0, 1, 2, 3, 4, 8, 15), range(1, 8))]
    with tempfile.TemporaryDirectory() as dest:
        tmp = Path(dest)
        oracle = tmp/'rust'
        sp.run([os.getenv('RUSTC', 'rustc'), '-O', HERE/'oracle.rs', '-o', oracle], check=True)
        native_results = outputs(build(tmp, native, cc, args.sanitize, False), [(*c, -1) for c in cases])
        rust_results = outputs(oracle, cases)
        refs = 0
        for i, (case, actual, rust) in enumerate(zip(cases, native_results, rust_results, strict=True)):
            answer = expected(case)
            assert actual == f'1 {answer}' and rust == str(answer), (case, actual, rust, answer)
            if i % 97 == 0:
                result = sp.check_output([native, 'reference', HERE/'set_relations.vive', 'relations', *map(str, case),
                                          '--fuel', '8000000'])
                assert json.loads(result) == dict(status='ok', result=answer), case
                refs += 1
        traces = trace_cases(build(tmp, native, cc, args.sanitize, True))
        check_map(tmp, native, args.bin_dir/'vive', cc)
    print(f'{len(cases)} Rust and sorted-set histories, {refs} set Reference, {traces} allocation/refusal/retry '
          'histories, 8 native/reference resident-map histories and premature-release and wrong-source refusals')


if __name__ == '__main__':
    main()
