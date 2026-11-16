#!/usr/bin/env python3
"""Real-provider module, competing-process and interrupted-publication controls."""
import argparse
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
from unittest.mock import patch

ROOT = Path(__file__).resolve().parents[4]
sys.path.insert(0, str(ROOT))
from surface.tests.native import Provider, load
from surface.tools.authored_source import Graph
from surface.tools import edit, provider_snapshot, resource_edit
from surface.tools.edit import EditError

HERE = Path(__file__).resolve().parent
BODY = '{ return Seed(3); }'


def child(arguments):
    mode, source, provider, lake, expected, body, recheck, engine = arguments
    if mode == 'crash':
        edit.os.replace = lambda *_: os._exit(79)
    try:
        result = resource_edit.apply(source, 'choose', expected, body, provider, lake=lake, recheck=recheck, core_query=engine)
        print(json.dumps(result)); return 0
    except EditError as error:
        print(json.dumps(dict(code=error.code, message=str(error)))); return 2


def main():
    if len(sys.argv) > 1 and sys.argv[1] == '--child':
        return child(sys.argv[2:])
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--artifacts', required=True, type=Path)
    parser.add_argument('--lake', required=True, type=Path)
    parser.add_argument('--recheck', choices=('checked', 'sources'), default='checked')
    parser.add_argument('--core-query', choices=('interpreted', 'compiled'), default='interpreted')
    args = parser.parse_args()
    out = args.artifacts.resolve(); out.mkdir(parents=True, exist_ok=False)
    lake = args.lake.absolute()
    for directory in ('fixtures', 'modules'):
        for file in (HERE/directory).glob('*.vive'):
            shutil.copyfile(file, out/file.name)
    source, provider = out/'client.vive', out/'provider.vive'
    original = source.read_bytes()
    captured = provider_snapshot.capture(provider, lake=lake, engine=args.core_query)
    library = Provider(provider, captured.interface)
    api = load(source, library).api()
    inspect = lambda: resource_edit.inspect(source, 'choose', provider, lake=lake, recheck=args.recheck, core_query=args.core_query)
    before = inspect()
    assert before['validation'] == 'surface-check-passed'
    report = dict(format='provider-edit-transactions-v1', status='running',
        source_revision=subprocess.check_output(['git', 'rev-parse', 'HEAD'], cwd=ROOT, text=True).strip(),
        source_dirty=bool(subprocess.check_output(['git', 'status', '--porcelain', '--',
            'core', 'surface/tools', 'surface/tests/native.py', str(HERE)], cwd=ROOT, text=True).strip()),
        contract_freeze='f0d92767', fixture_freeze='dfe4e0a2', recheck=args.recheck, core_query=args.core_query, cases=[])

    def save():
        temporary = out/'report.tmp'
        temporary.write_text(json.dumps(report, indent=2)+'\n'); temporary.replace(out/'report.json')

    def accepted():
        return resource_edit.apply(source, 'choose', before['revision'], BODY, provider, lake=lake, recheck=args.recheck, core_query=args.core_query)

    def stale():
        try:
            accepted()
        except EditError as error:
            assert error.code == 'E_STALE'
        else:
            raise AssertionError('stale transaction accepted')
        assert source.read_bytes() == original

    def passed(case, **facts):
        report['cases'].append(dict(id=case, status='passed', **facts)); save()

    save()
    try:
        dependencies = {p: p.read_bytes() for p in out.glob('*.vive') if p != source}
        assert accepted()['status'] == 'applied'
        assert source.read_bytes() == original.replace(before['body'].encode(), BODY.encode())
        assert all(p.read_bytes() == text for p, text in dependencies.items())
        passed('root-only-publication', dependencies_unchanged=True)
        source.write_bytes(original)

        for filename, old, new in [('units.vive', 'return n;', 'return Digit(2);'),
                                   ('extra.vive', '0..1', '0..2')]:
            path = out/filename; saved = path.read_bytes()
            path.write_text(path.read_text().replace(old, new))
            assert load(source, library).api() == api
            stale()
            passed('stale-'+filename, public_api_equal=True)
            path.write_bytes(saved)

        units = out/'units.vive'; saved = units.read_bytes()
        first, second = out/'first.vive', out/'second.vive'
        first.write_bytes(saved); second.write_bytes(saved)
        units.unlink(); units.symlink_to(first.name)
        linked = inspect()
        units.unlink(); units.symlink_to(second.name)
        try:
            resource_edit.apply(source, 'choose', linked['revision'], BODY, provider, lake=lake, recheck=args.recheck, core_query=args.core_query)
        except EditError as error:
            assert error.code == 'E_STALE'
        else:
            raise AssertionError('retargeted Surface dependency accepted')
        assert source.read_bytes() == original
        units.unlink(); units.write_bytes(saved)
        passed('equal-byte-import-retarget', stale_rejected=True)

        check = Graph.selection
        def mutate(graph, entry, library=None, **options):
            checked = check(graph, entry, library, **options)
            units.write_bytes(saved+b'\n// outside edit\n')
            return checked
        with patch.object(Graph, 'selection', mutate):
            stale()
        assert not list(out.glob('.*.edit-*'))
        units.write_bytes(saved)
        passed('import-change-during-validation', temporary_removed=True)

        try:
            resource_edit.apply(source, 'u.select', before['revision'], BODY, provider, lake=lake, recheck=args.recheck, core_query=args.core_query)
        except EditError as error:
            assert error.code == 'E_ENTRY'
        else:
            raise AssertionError('imported body selection accepted')
        assert source.read_bytes() == original
        passed('imported-body-refusal')

        def command(mode, body):
            return [sys.executable, str(Path(__file__).resolve()), '--child', mode,
                    str(source), str(provider), str(lake), before['revision'], body, args.recheck, args.core_query]
        bodies = [BODY, '{ return Seed(4); }']
        processes = [subprocess.Popen(command('apply', body), cwd=ROOT, stdout=subprocess.PIPE,
            stderr=subprocess.PIPE, text=True) for body in bodies]
        results = [(p.communicate(timeout=45), p.returncode) for p in processes]
        assert sorted(code for _, code in results) == [0, 2]
        assert all(not streams[1] for streams, _ in results)
        loser = next(json.loads(streams[0]) for streams, code in results if code == 2)
        winner = next(i for i, (_, code) in enumerate(results) if code == 0)
        assert loser['code'] == 'E_STALE'
        assert source.read_bytes() == original.replace(before['body'].encode(), bodies[winner].encode())
        passed('two-writers-one-revision', successes=1, stale_refusals=1, winner_body=bodies[winner])
        source.write_bytes(original)

        result = subprocess.run(command('crash', BODY), cwd=ROOT, capture_output=True, text=True, timeout=45)
        assert result.returncode == 79 and source.read_bytes() == original
        abandoned = list(out.glob('.*.edit-*'))
        assert len(abandoned) == 1
        assert abandoned[0].read_bytes() == original.replace(before['body'].encode(), BODY.encode())
        abandoned[0].unlink()
        passed('process-exit-before-replace', exit_code=79, original_preserved=True, abandoned_temporaries=1)

        fsync = os.fsync; calls = 0
        def refuse_directory(fd):
            nonlocal calls
            calls += 1
            if calls == 2: raise OSError('injected directory sync failure')
            return fsync(fd)
        with patch.object(edit.os, 'fsync', refuse_directory):
            result = accepted()
        assert result['status'] == 'applied' and result['durability'] == 'unconfirmed'
        assert source.read_bytes() == original.replace(before['body'].encode(), BODY.encode())
        assert not list(out.glob('.*.edit-*'))
        passed('directory-sync-after-publication', status_reply='applied', durability='unconfirmed')
        assert len(report['cases']) == 9
        report['status'] = 'passed'; save(); print('PASS: 9 real-provider transaction controls'); return 0
    except BaseException:
        report['status'] = 'failed'; save(); raise


if __name__ == '__main__':
    raise SystemExit(main())
