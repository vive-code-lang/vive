#!/usr/bin/env python3
"""Actual normal loop edits, provider freshness and Core grant boundaries.

The expected diagnostics and source transformations below come from the frozen
admission contract. No generated program supplies an oracle for its own result.
Runtime histories have their separate Reference/native receiver.
"""
import argparse
import importlib
import json
from pathlib import Path
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[3]
sys.path.insert(0, str(ROOT))
controls = importlib.import_module('surface.tests.resources.failure-scope.loops.controls')
BASE = ROOT / 'surface/tests/resources/loops'
CORE = ROOT / 'core/.lake/build/bin'


def refusal_cases(source, provider):
    """Literal neighboring contracts; a refusal never publishes an export/map."""
    retained = provider.replace(
        'proc close_reader in resource:Reader data?:word ok data err data',
        'proc close_reader in resource:Reader data?:word ok data err resource data')
    retained = retained.replace('failed:\n  return err', 'failed:\n  pack resource handle\n  return err')
    retained = retained.replace('proc raw_close c vloop_close in handle:word data?:word ok data err data',
        'proc raw_close c vloop_close in handle:word data?:word ok data err handle data')
    assert retained != provider
    return [
        ('pending-duty', 'S_OPERATION', source.replace('resource Reader using close_reader;', 'resource Reader;'), provider),
        ('private-operation-mix', 'S_SCOPE', source + '\nfinish = core.fixture_choice();\n', provider),
        ('retained-finalizer', 'S_LIBRARY', source, retained),
        ('different-error-domain', 'S_SCOPE', source.replace('domain Code=0..63;',
            'domain Code=0..63; domain OtherCode=0..63;').replace(
            'close_reader(take reader:Reader)->Result[Done,Code];',
            'close_reader(take reader:Reader)->Result[Done,OtherCode];').replace(
            'close_reader(h)?;', 'close_reader(h);'), provider),
    ]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--lake', type=Path, required=True)
    parser.add_argument('--artifacts', type=Path, required=True)
    args = parser.parse_args()
    out = args.artifacts.resolve(); out.mkdir(parents=True, exist_ok=False)
    lake = args.lake.absolute()
    pin = subprocess.check_output(['git', 'rev-parse', 'HEAD'], cwd=ROOT, text=True).strip()
    assert not subprocess.check_output(['git', 'status', '--porcelain', '--', 'core',
        'surface/compiler', 'surface/tools', str(Path(__file__).relative_to(ROOT))], cwd=ROOT, text=True).strip()
    data = dict(status='running', route='normal-loop-freshness-and-grants-v1',
        source_revision=pin, source_dirty=False, commands=[], cases=[],
        scope='Actual normal CLI edits and checked Core exports; runtime, async, native faults and noncooperating concurrent writers have separate boundaries.')

    def norm(value):
        return str(value).replace(str(out), '$RUNS').replace(str(lake), '$LAKE').replace(str(ROOT), '$VIVE_ROOT')

    def save():
        temporary = out / 'report.tmp'
        temporary.write_text(json.dumps(data, indent=2) + '\n'); temporary.replace(out / 'report.json')

    def run(label, argv, expected=0, *, emission=False):
        result = subprocess.run(list(map(str, argv)), cwd=ROOT, capture_output=True, text=True, timeout=120)
        row = dict(label=label, argv=[norm(a) for a in argv], exit_code=result.returncode, stderr=norm(result.stderr))
        row.update(stdout_bytes=len(result.stdout.encode())) if emission else row.update(stdout=norm(result.stdout))
        data['commands'].append(row); save()
        assert result.returncode == expected and 'Traceback' not in result.stderr, (label, result.stdout, result.stderr)
        assert not (result.stderr if expected == 0 else result.stdout), (label, 'wrong output channel')
        return result.stdout if expected == 0 else result.stderr

    def passed(policy, name, **facts):
        data['cases'].append(dict(policy=policy, id=name, status='passed', **facts)); save()

    save()
    try:
        provider_text = (BASE / 'provider.vive').read_text()
        for policy in ('keep', 'replace'):
            directory = out / policy; directory.mkdir()
            source = directory / 'client.vive'; original = controls.scope_source(policy, 'baseline')
            source.write_text(original); source.chmod(0o640)
            first = directory / 'first'; first.mkdir()
            second = directory / 'second'; second.mkdir()
            provider_a = first / 'provider.vive'; provider_b = second / 'provider.vive'
            provider_a.write_text(provider_text); provider_b.write_text(provider_text)
            provider = directory / 'provider.vive'; provider.symlink_to(provider_a)
            body = directory / 'body.txt'
            common = ['--core-library', provider, '--core-query', 'compiled', '--lake', lake]

            def inspect(label):
                reply = json.loads(run(policy + '-' + label,
                    [ROOT / 'surface/vive', 'edit', 'inspect', source, '--entry', 'run', *common]))
                assert reply['validation'] == 'surface-check-passed' and reply['core_admission'] == 'not-run'
                assert reply['revision_scope'] == 'surface-source-graph-and-core-provider-closure'
                assert 'using ' + policy in reply['body'] and reply['provider_revision']
                return reply

            def refuse_edit(label, revision, code='E_STALE', diagnostic=False):
                before = source.read_bytes()
                reply = json.loads(run(policy + '-' + label, [ROOT / 'surface/vive', 'edit', 'apply', source,
                    '--entry', 'run', '--expect', revision, '--body-file', body, *common], 2))
                assert (reply['diagnostic']['code'] if diagnostic else reply['code']) == code, reply
                assert source.read_bytes() == before and not list(directory.glob('.*.edit-*'))

            before = inspect('inspect')
            body.write_text(before['body'].replace('total:Total:=0;', 'total:Total:=1;', 1))
            applied = json.loads(run(policy + '-apply', [ROOT / 'surface/vive', 'edit', 'apply', source,
                '--entry', 'run', '--expect', before['revision'], '--body-file', body, *common]))
            expected_source = original.replace('total:Total:=0;', 'total:Total:=1;', 1)
            assert source.read_text() == expected_source and source.stat().st_mode & 0o777 == 0o640
            after = inspect('inspect-applied')
            assert after['revision'] == applied['revision'] != before['revision']
            refuse_edit('stale-retry', before['revision'])
            passed(policy, 'authored-loop-edit-and-stale-retry', source=expected_source)

            source.write_text(expected_source.replace('return true;', 'return mode<5;', 1))
            refuse_edit('private-helper-stale', after['revision'])
            changed = inspect('private-helper-inspect')
            assert changed['revision'] != after['revision'] and changed['body'] == after['body']
            source.write_text(expected_source)
            passed(policy, 'private-helper-invalidates-revision')

            provider_a.write_text(provider_text.replace('  call raw_read handle data',
                '  # private provider body edit\n  call raw_read handle data', 1))
            refuse_edit('provider-body-stale', after['revision'])
            changed = inspect('provider-body-inspect')
            assert changed['provider_revision'] != after['provider_revision']
            provider_a.write_text(provider_text)
            passed(policy, 'provider-body-invalidates-revision')

            provider.unlink(); provider.symlink_to(provider_b)
            assert provider_a.read_bytes() == provider_b.read_bytes()
            refuse_edit('provider-retarget-stale', after['revision'])
            changed = inspect('provider-retarget-inspect')
            assert changed['provider_revision'] != after['provider_revision']
            provider.unlink(); provider.symlink_to(provider_a)
            passed(policy, 'same-bytes-provider-retarget-invalidates-revision', old_target_unchanged=True)

            body.write_text(after['body'].replace('done:=close_reader(h)?;', 'done:Done:=0;', 1))
            refuse_edit('owner-abandoning-edit', after['revision'], 'S_RESOURCE', diagnostic=True)
            passed(policy, 'unsafe-loop-edit-never-publishes')

            for strategy in ('inline', 'shared'):
                program = directory / (strategy + '.vive'); mapping = program.with_suffix('.map.json')
                run(policy + '-' + strategy + '-emit', [ROOT / 'surface/vive', 'emit-core-export', source,
                    '--entry', 'run', '--calls', strategy, '--output', program, '--map', mapping, *common])
                assert mapping.is_file()
                run(policy + '-' + strategy + '-Core-check', [CORE / 'vive', 'check', program])
                export = [CORE / 'nativeC', 'export', program, 'surface_export', 'vive_loop']
                for grant, suffix in ((None, 'ungranted'), (source, 'wrong-grant')):
                    argv = export + ([] if grant is None else ['--trust-foreign-module', grant])
                    refusal = run(policy + '-' + strategy + '-' + suffix, argv, 1)
                    assert 'requires host trust' in refusal
                run(policy + '-' + strategy + '-granted', [*export, '--trust-foreign-module', provider], emission=True)
            passed(policy, 'both-Core-exports-require-exact-provider-grant', refused_exports=4)

            for name, code, text, external in refusal_cases(original, provider_text):
                subdir = directory / name; subdir.mkdir()
                path = subdir / 'client.vive'; path.write_text(text)
                external_path = subdir / 'provider.vive'; external_path.write_text(external)
                if name == 'retained-finalizer':
                    run(policy + '-' + name + '-valid-Core', [CORE / 'vive', 'check', external_path])
                opts = ['--core-library', external_path, '--core-query', 'compiled', '--lake', lake]
                for action in ('check', 'inline', 'shared'):
                    products = []
                    if action == 'check': argv = [ROOT / 'surface/vive', 'check', path, *opts]
                    else:
                        program = subdir / (action + '.vive'); mapping = program.with_suffix('.map.json')
                        products = [program, mapping]
                        argv = [ROOT / 'surface/vive', 'emit-core-export', path, '--entry', 'run', '--calls', action,
                            '--output', program, '--map', mapping, *opts]
                    reply = json.loads(run(policy + '-' + name + '-' + action, argv, 2))
                    assert reply['diagnostic']['code'] == code, (name, reply)
                    assert path.read_text() == text and external_path.read_text() == external
                    assert all(not p.exists() for p in products)
                passed(policy, name, diagnostic=code, output_publications=0)
        assert len(data['cases']) == 20
        data['status'] = 'passed'; save()
        print('PASS: 20 normal edit/freshness/grant/refusal groups; no runtime or concurrency claim')
    except BaseException:
        data['status'] = 'failed'; save(); raise


if __name__ == '__main__': main()
