#!/usr/bin/env python3
"""Replay frozen source-closure controls using the real Core loader/checker."""
import argparse
import json
from pathlib import Path
import shutil
import subprocess
import sys
from unittest.mock import patch

ROOT = Path(__file__).resolve().parents[4]
sys.path.insert(0, str(ROOT))
from surface.compiler.core_interface import CoreSourceRejected, query
from surface.tools import provider_snapshot as snapshot
from surface.tools.edit import EditError

HERE = Path(__file__).resolve().parent


def run(args):
    built = subprocess.check_output(['git', 'rev-parse', args.core_tools_built_from], cwd=ROOT, text=True).strip()
    assert not subprocess.check_output(['git', 'diff', built, 'HEAD', '--', 'core'], cwd=ROOT, text=True)
    artifacts = args.artifacts.resolve()
    artifacts.mkdir(parents=True, exist_ok=False)
    for source in (HERE/'fixtures').glob('*.vive'):
        shutil.copyfile(source, artifacts/source.name)
    provider = artifacts/'provider.vive'
    original = {p: p.read_bytes() for p in artifacts.glob('*.vive')}
    capture = lambda: snapshot.capture(provider, lake=args.lake)
    base = capture()
    assert [Path(p).name for p, _ in base.sources] == ['provider.vive', 'number.vive', 'unused.vive']
    assert all(Path(p).read_bytes() == text.encode() for p, text in base.sources)
    assert base.revision == capture().revision
    assert base.interface == query(provider, lake=args.lake)
    result = subprocess.run([str(ROOT/'core/.lake/build/bin/vive'), 'run', str(provider), 'observe'],
                            check=True, text=True, capture_output=True, timeout=30)
    assert json.loads(result.stdout) == {'status': 'ok', 'result': 7}
    records = [dict(id='PS01', status='pass', loaded_files=3, ordinary_interface_equal=True,
                    actual_core_result=7)]

    for case, filename, old, new in (
        ('PS02', 'provider.vive', 'set value 0', 'set value 1'),
        ('PS03', 'number.vive', 'set value 7', 'set value 8'),
        ('PS04', 'unused.vive', 'set value 11', 'set value 12'),
    ):
        target = artifacts/filename
        target.write_text(target.read_text().replace(old, new))
        changed = capture()
        assert changed.interface == base.interface
        assert changed.revision != base.revision
        try:
            base.require_current(lake=args.lake)
        except EditError as error:
            assert error.code == 'E_STALE'
        else:
            raise AssertionError('stale snapshot accepted: ' + case)
        record = dict(id=case, status='pass', interface_equal=True, stale_rejected=True)
        if case == 'PS03':
            result = subprocess.run([str(ROOT/'core/.lake/build/bin/vive'), 'run',
                str(provider), 'observe'], check=True, text=True, capture_output=True, timeout=30)
            assert json.loads(result.stdout) == {'status': 'ok', 'result': 8}
            record['actual_core_result'] = 8
        records.append(record)
        target.write_bytes(original[target])
        assert capture().revision == base.revision
    records.append(dict(id='PS05', status='pass', restorations=3))

    number = artifacts/'number.vive'
    first, second = artifacts/'first.vive', artifacts/'second.vive'
    first.write_bytes(original[number]); second.write_bytes(original[number])
    number.unlink(); number.symlink_to(first.name)
    linked = capture()
    number.unlink(); number.symlink_to(second.name)
    retargeted = capture()
    assert linked.interface == retargeted.interface
    assert linked.revision != retargeted.revision
    linked.check_bytes()  # The old target's bytes are unchanged.
    try:
        linked.require_current(lake=args.lake)
    except EditError as error:
        assert error.code == 'E_STALE'
    else:
        raise AssertionError('retargeted imported symlink accepted')
    records.append(dict(id='PS06', status='pass', equal_target_bytes=True))
    number.unlink(); number.write_bytes(original[number])

    execute = snapshot.read_projection
    def mutate_after_query(*positional, **kwargs):
        reply = execute(*positional, **kwargs)
        number.write_bytes(original[number] + b'\n# changed after read\n')
        return reply
    with patch.object(snapshot, 'read_projection', side_effect=mutate_after_query):
        try:
            capture()
        except EditError as error:
            assert error.code == 'E_STALE'
        else:
            raise AssertionError('post-query source change accepted')
    records.append(dict(id='PS07', status='pass', stale_rejected=True))
    number.write_bytes(original[number])

    number.write_text(number.read_text().replace('set value 7', 'drop missing'))
    try:
        capture()
    except CoreSourceRejected:
        pass
    else:
        raise AssertionError('invalid Core accepted')
    number.unlink()
    try:
        capture()
    except RuntimeError:
        pass
    else:
        raise AssertionError('missing dependency accepted')
    number.write_bytes(original[number])
    records.append(dict(id='PS08', status='pass', rejected_core=True, missing_dependency_failed=True))
    assert capture().revision == base.revision
    report = dict(format='provider-snapshot-v1', source_revision=subprocess.check_output(
        ['git', 'rev-parse', 'HEAD'], cwd=ROOT, text=True).strip(),
        core_tools_built_from=built,
        source_dirty=bool(subprocess.check_output(['git', 'status', '--porcelain', '--',
            'core', 'surface/compiler', 'surface/tools', 'surface/tests/editing/provider-snapshot',
            'surface/tests/component/test_provider_snapshot.py'], cwd=ROOT, text=True).strip()),
        scope='Eight real-loader controls; transport/budget/refresh controls run separately as unit tests',
        cases=records, status='pass', source_identity='Local canonical paths plus exact UTF-8; raw paths excluded from receipt')
    args.report.write_text(json.dumps(report, indent=2)+'\n')
    print(json.dumps(dict(status='pass', cases=len(records), report=str(args.report))))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--artifacts', type=Path, required=True)
    parser.add_argument('--report', type=Path, required=True)
    parser.add_argument('--lake', required=True)
    parser.add_argument('--core-tools-built-from', required=True)
    run(parser.parse_args())


if __name__ == '__main__':
    main()
