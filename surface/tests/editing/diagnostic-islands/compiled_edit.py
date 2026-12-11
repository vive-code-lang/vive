# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
"""Startup-inclusive Linux CLI comparison. The driver and adapter must be matched native builds."""
import argparse
import hashlib
import json
from pathlib import Path
import statistics
import subprocess
import sys
import tempfile
from time import perf_counter_ns

ROOT = Path(__file__).resolve().parents[4]
FIXTURE = ROOT / 'surface/tests/named-exports/left.vive'
sys.path.insert(0, str(ROOT))
from surface.tools import edit

# Same Python startup, module imports and CLI for both arms. Only the backend differs.
CLI = ('import sys; from pathlib import Path; from surface.tools import diagnostic_islands as d; '
       'd.native_frontend.BINARY=Path(sys.argv.pop(1)); raise SystemExit(d.main())')


def native_image(path):
    path = path.resolve(strict=True)
    with path.open('rb') as f:
        if f.read(4) != b'\x7fELF':
            raise ValueError(f'expected a native Linux executable, not a launcher: {path}')
        f.seek(0)
        return hashlib.file_digest(f, 'sha256').hexdigest()


def command(args, code=0):
    start = perf_counter_ns()
    p = subprocess.run(args, cwd=ROOT, capture_output=True, timeout=20)
    wall = perf_counter_ns() - start
    assert p.returncode == code, (p.returncode, p.stdout, p.stderr)
    return json.loads(p.stdout if code == 0 else p.stderr), wall


def inspect(path, revision, driver, adapter, arm, stale=False):
    args = [sys.executable, '-B', '-c', CLI, driver, path, '--single-call', '--expect', revision]
    if arm == 'snapshot':
        args.extend(['--snapshot', '--adapter', adapter])
    return command(args, 2 if stale else 0)


def check_report(report, revision, failed):
    assert (report['status'], report['profile'], report['revision'], report['core_admission']) == (
        'observed', 'one-local-scalar-call', revision, 'not-run'), report
    leaf, caller = report['declarations']
    assert (leaf['function'], leaf['expected'], leaf['return_site']) == ('step', 'Small', [3, 26]), leaf
    assert (caller['function'], caller['expected'], caller['return_site']) == ('left', 'Small', [4, 30]), caller
    assert leaf['blocked_ancestors'] == ([[3, 35]] if failed else []), leaf
    assert caller['dependency'] == dict(callee='step', call_site=[4, 37], status='blocked' if failed else 'checked')
    assert caller['check_status'] == ('not-run' if failed else 'passed')
    assert not caller['blocked_ancestors'] and caller['diagnostic'] is None
    assert report['ordinary'] == leaf['diagnostic']
    if failed:
        d = leaf['diagnostic']
        assert (d['code'], d['source'], d['line'], d['column']) == ('S_NAME', 'left.vive', 3, 33), d
        assert d['message'] == 'unbound name x', d
    else:
        assert leaf['diagnostic'] is None


def experiment(path, driver, adapter):
    healthy = FIXTURE.read_bytes()
    assert healthy.count(b'return n + 1;') == 1
    broken = healthy.replace(b'return n + 1;', b'return x + 1;')
    arms = ('ordinary', 'snapshot')
    reports = {}
    samples = []
    path.write_bytes(healthy)
    # Untimed baseline and actual execution. Never assign a value to a failed leaf.
    for arm in arms:
        report, _ = inspect(path, edit.revision(healthy), driver, adapter, arm)
        check_report(report, edit.revision(healthy), False)
        if arm == 'ordinary':
            reports['repaired'] = report
        else:
            assert report == reports['repaired']
    for pair in range(12):
        order = arms if pair % 2 == 0 else arms[::-1]
        for state, data, prior in [('failed', broken, healthy), ('repaired', healthy, broken)]:
            path.write_bytes(data)
            rev = edit.revision(data)
            if pair == 0:
                for arm in arms:
                    stale, _ = inspect(path, edit.revision(prior), driver, adapter, arm, stale=True)
                    assert stale['status'] == 'rejected' and stale['code'] == 'E_STALE'
            for arm in order:
                report, wall = inspect(path, rev, driver, adapter, arm)
                check_report(report, rev, state == 'failed')
                if state not in reports:
                    reports[state] = report
                assert report == reports[state], (state, arm, report)
                samples.append(dict(pair=pair, state=state, arm=arm, wallNs=wall))
            assert path.read_bytes() == data
    # Verify restoration through the separate compiled Surface run command.
    for n, code, want in [(3, 0, dict(status='ok', value=4)), (7, 1, dict(status='trap'))]:
        proc = subprocess.run([driver, 'run', path, '--entry', 'left', '--inputs', json.dumps([n])],
                              cwd=ROOT, capture_output=True, timeout=20)
        assert proc.returncode == code and json.loads(proc.stdout) == want, (proc.returncode, proc.stdout, proc.stderr)
    return samples, reports


def summarize(samples):
    output = {}
    for state in ('failed', 'repaired'):
        times = {arm: [s['wallNs'] for s in samples if s['arm'] == arm and s['state'] == state]
                 for arm in ('ordinary', 'snapshot')}
        ratios = sorted(b / a for a, b in zip(times['ordinary'], times['snapshot'], strict=True))
        # For 12 independent paired draws, order statistics 3 and 10 cover the median at 96.14%.
        output[state] = dict(medianMs={k: statistics.median(v) / 1e6 for k, v in times.items()},
                             medianRatio=statistics.median(ratios), ratioBand=[ratios[2], ratios[9]])
    return output


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('--surface-compiler', required=True, type=Path)
    p.add_argument('--adapter', required=True, type=Path)
    args = p.parse_args()
    if not __debug__:
        p.error('assertions must be enabled')
    driver, adapter = args.surface_compiler.resolve(), args.adapter.resolve()
    images = {k: native_image(v) for k, v in [('surfaceCompiler', driver), ('snapshot', adapter)]}
    with tempfile.TemporaryDirectory(prefix='vive-compiled-edit-') as tmp:
        samples, reports = experiment(Path(tmp) / FIXTURE.name, driver, adapter)
    print(json.dumps(dict(fixture=str(FIXTURE.relative_to(ROOT)), images=images, samples=samples,
                          reports=reports, summary=summarize(samples))))


if __name__ == '__main__':
    main()
