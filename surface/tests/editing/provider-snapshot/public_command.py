#!/usr/bin/env python3
"""Actual public-command success, refusal and tool-failure controls."""
import argparse
import json
from pathlib import Path
import shutil
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[4]
sys.path.insert(0, str(ROOT))
from surface.tools import edit

HERE = Path(__file__).resolve().parent


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--lake', required=True, type=Path)
    parser.add_argument('--artifacts', required=True, type=Path)
    args = parser.parse_args()
    out = args.artifacts.resolve(); out.mkdir(parents=True, exist_ok=False)
    lake = args.lake.absolute()
    for file in (HERE/'fixtures').glob('*.vive'): shutil.copyfile(file, out/file.name)
    source, provider = out/'client.vive', out/'provider.vive'
    source.chmod(0o640); original = source.read_bytes()
    body = out/'body.txt'; body.write_text('{ return Seed(3); }')
    report = dict(status='running', source_revision=subprocess.check_output(
        ['git', 'rev-parse', 'HEAD'], cwd=ROOT, text=True).strip(),
        source_dirty=bool(subprocess.check_output(['git', 'status', '--porcelain', '--',
            'core', 'surface/compiler', 'surface/tools', str(HERE)], cwd=ROOT, text=True).strip()),
        protocol='surface/tests/editing/provider-snapshot/PUBLIC.md', commands=[], cases=[])

    def save():
        p = out/'report.tmp'; p.write_text(json.dumps(report, indent=2)+'\n'); p.replace(out/'report.json')
    def norm(value):
        return str(value).replace(str(out), '$RUNS').replace(str(lake), '$LAKE').replace(str(ROOT), '$VIVE_ROOT')
    def invoke(label, operation='inspect', entry='choose', options=(), expected=0, provider_path=provider,
               engine='compiled', lake_path=lake, source_path=source):
        cmd = [sys.executable, ROOT/'surface/vive', 'edit', operation, source_path, '--entry', entry]
        if provider_path is not None:
            cmd += ['--core-library', provider_path, '--lake', lake_path]
            if engine is not None: cmd += ['--core-query', engine]
        cmd += list(options)
        result = subprocess.run(list(map(str, cmd)), cwd=ROOT, capture_output=True, text=True, timeout=120)
        report['commands'].append(dict(label=label, argv=[norm(c) for c in cmd],
            exit_code=result.returncode, stdout=norm(result.stdout), stderr=norm(result.stderr))); save()
        assert result.returncode == expected, (label, result.stdout, result.stderr)
        assert not (result.stderr if expected == 0 else result.stdout), (label, 'wrong output channel')
        data = json.loads(result.stdout if expected == 0 else result.stderr)
        if expected != 0:
            assert data['status'] == ('tool-error' if expected == 3 else 'rejected')
        return data
    def passed(name, **facts):
        report['cases'].append(dict(id=name, status='pass', **facts)); save()
    def refused(label, revision, *, entry='choose', status=2, options=(), code=None):
        before = source.read_bytes()
        result = invoke(label, 'apply', entry, ['--expect', revision, '--body-file', body, *options], expected=status)
        if code: assert result.get('code') == code, result
        assert source.read_bytes() == before and not list(out.glob('.*.edit-*'))
        return result

    save()
    try:
        scalar = out/'scalar.vive'
        scalar.write_text('module scalar; domain Count = 0..9; choose(n:Count) -> Count { return n; }\n')
        old = edit.inspect(scalar, 'choose')
        assert invoke('scalar-profile', provider_path=None, source_path=scalar) == old
        passed('ordinary-scalar-profile-unchanged')
        before = invoke('provider-inspect-interpreted', engine=None)
        compiled = invoke('provider-inspect-compiled')
        assert before == compiled and before['validation'] == 'surface-check-passed'
        assert before['revision_scope'] == 'surface-source-graph-and-core-provider-closure'
        assert before['core_admission'] == 'not-run'
        passed('engine-replies-identical', interpreted_default=True)
        refused('source-only-token', edit.revision(original), code='E_STALE')
        passed('source-only-token-refused')

        applied = invoke('apply-one-body', 'apply', options=['--expect', before['revision'], '--body-file', body])
        assert source.read_bytes() == original.replace(b'{ return seed; }', b'{ return Seed(3); }')
        assert source.stat().st_mode & 0o777 == 0o640
        after = invoke('fresh-after-application')
        assert applied['revision'] == after['revision'] != before['revision']
        assert applied['validation'] == 'surface-check-passed' and applied['core_admission'] == 'not-run'
        passed('one-body-permissions-and-next-revision', native_admission=False)
        refused('stale-retry', before['revision'], code='E_STALE')
        passed('stale-retry-refused')

        for filename in ('provider.vive', 'unused.vive'):
            path = out/filename; saved = path.read_bytes()
            path.write_bytes(saved+b'\n# external same-interface source edit\n')
            refused('changed-'+filename, after['revision'], code='E_STALE')
            path.write_bytes(saved)
        passed('private-and-unused-source-stale', refusals=2)
        for entry in ('acquire', 'missing.choose'):
            refused('not-editable-'+entry, after['revision'], entry=entry, code='E_ENTRY')
        passed('bodyless-and-nonroot-selection-refused', refusals=2)
        for name, entry, replacement in (
            ('injection', 'choose', '{ return Seed(3); } pub injected() -> Seed { return 0; }'),
            ('leak', 'run', '{ match acquire(seed) { Err(e) => { return Err(e); } Ok(owner) => { return Ok(seed); } } }')):
            body.write_text(replacement)
            rejection = refused(name, after['revision'], entry=entry)
            assert rejection['diagnostic']['code'].startswith('S_')
        body.write_text('{ return Seed(3); }')
        passed('injection-and-owner-leak-refused', refusals=2)

        saved = provider.read_bytes(); provider.write_bytes(saved.replace(b'set value 0', b'drop missing'))
        result = invoke('invalid-Core-source', expected=2)
        assert result['diagnostic']['code'] == 'S_CORE_REJECTED'
        assert 'line' not in result['diagnostic']
        provider.write_bytes(saved)
        passed('Core-source-refusal-retains-category')
        invoke('missing-provider', provider_path=out/'missing.vive', expected=3)
        passed('missing-provider-is-tool-failure')

        fake = out/'fake-lake'; marker = out/'unexpected-query'
        fake.write_text('#!'+sys.executable+'\nimport pathlib,sys\n'
            'if sys.argv[1] == "build": print("injected failed refresh"); sys.exit(1)\n'
            'pathlib.Path('+repr(str(marker))+').write_text("unexpected")\n')
        fake.chmod(0o700)
        invoke('failed-refresh', lake_path=fake, expected=3)
        assert not marker.exists()
        passed('failed-refresh-never-queries-or-falls-back')
        fake.write_text('#!'+sys.executable+'\nimport sys\n'
            'if sys.argv[1] != "build": print(\'{"procedures":[],"nominals":[]}\')\n')
        invoke('missing-snapshot-envelope', lake_path=fake, engine='interpreted', expected=3)
        passed('old-interface-envelope-cannot-authorize')
        for operation, options in (('inspect', ['--expect', 'old']), ('apply', [])):
            result = invoke('arguments-'+operation, operation, options=options, expected=2)
            assert result['code'] == 'E_ARGUMENT'
        passed('invalid-edit-arguments-refused')
        good = source.read_bytes()
        source.write_bytes(good.replace(b'{ return Seed(3); }', b'{ return missing; }'))
        broken = invoke('inspect-semantic-error')
        assert broken['validation'] == 'surface-check-failed' and 'diagnostic' in broken
        repaired = invoke('repair-semantic-error', 'apply', options=[
            '--expect', broken['revision'], '--body-file', body])
        assert repaired['validation'] == 'surface-check-passed' and source.read_bytes() == good
        passed('parseable-semantic-error-inspected-and-repaired')
        assert source.read_bytes() == original.replace(b'{ return seed; }', b'{ return Seed(3); }')
        assert len(report['cases']) == 14
        report.update(status='passed', public_admission='awaiting-paired-note',
            limitations=['Finite command transport; independent runtime histories are separate.',
                         'No native admission, whole-agent token or noncooperating-writer guarantee.'])
        save(); print('PASS: 14 actual public-command controls')
    except BaseException:
        report['status'] = 'failed'; save(); raise


if __name__ == '__main__': main()
