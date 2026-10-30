#!/usr/bin/env python3
"""Replay normal resource edits against independent traces and real tmpfiles."""
import argparse
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[4]
sys.path.insert(0, str(ROOT))
from surface.tools import resource_edit
from surface.tools.edit import EditError

HERE = Path(__file__).resolve().parent


def histories(edited):
    rows = []
    for line in (HERE/'helper-histories.tsv').read_text().splitlines():
        if not line.strip() or line.startswith('#'):
            continue
        inputs, result, events = (part.strip() for part in line.split('|'))
        if edited and inputs == '11 22 1':
            assert result == '1 1 0'
            result = '1 1 3'
        rows.append((inputs, result, events))
    assert len(rows) == 12
    return rows


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--artifacts', required=True, type=Path)
    parser.add_argument('--lake', required=True, type=Path)
    parser.add_argument('--core-tools-built-from', required=True)
    parser.add_argument('--recheck', choices=('checked', 'sources'), default='checked')
    parser.add_argument('--core-query', choices=('interpreted', 'compiled'), default='interpreted')
    parser.add_argument('--via-cli', action='store_true', help='accepted edits use the actual Surface edit command')
    args = parser.parse_args()
    out = args.artifacts.resolve(); out.mkdir(parents=True, exist_ok=False)
    lake = args.lake.absolute(); tools = ROOT/'core/.lake/build/bin'
    git = lambda *arguments: subprocess.check_output(['git', *arguments], cwd=ROOT, text=True).strip()
    built = git('rev-parse', args.core_tools_built_from)
    assert not git('diff', built, 'HEAD', '--', 'core')
    report = dict(format='physical-resource-edits-v1', status='running',
        source_revision=git('rev-parse', 'HEAD'), core_tools_built_from=built,
        source_dirty=bool(git('status', '--porcelain', '--', 'core', 'surface/compiler', 'surface/tools', str(HERE))),
        recheck=args.recheck, core_query=args.core_query, accepted_edits_via_cli=args.via_cli,
        cases_freeze='dd3f5969', normal_emitter=True, commands=[], edits=[],
        reference_observations=0, native_observations=0, physical_opens=0, physical_closes=0)

    def save():
        temporary = out/'report.tmp'
        temporary.write_text(json.dumps(report, indent=2)+'\n'); temporary.replace(out/'report.json')

    def norm(text):
        return text.replace(str(out), '$RUNS').replace(str(lake), '$LAKE').replace(str(ROOT), '$VIVE_ROOT')

    def run(label, command, *, data=None, export=False):
        result = subprocess.run(list(map(str, command)), cwd=ROOT/'core', text=True, input=data,
            capture_output=True, timeout=180,
            env={**os.environ, 'ASAN_OPTIONS': 'detect_leaks=1:halt_on_error=1', 'UBSAN_OPTIONS': 'halt_on_error=1'})
        row = dict(label=label, argv=[norm(str(x)) for x in command], exit_code=result.returncode,
                   stderr=norm(result.stderr))
        row.update(dict(stdout_bytes=len(result.stdout.encode())) if export else dict(stdout=norm(result.stdout)))
        if data is not None: row['stdin'] = data
        report['commands'].append(row); save()
        assert result.returncode == 0 and not result.stderr, (label, result.stdout, result.stderr)
        return result.stdout

    def inspect(source, entry, provider):
        if not args.via_cli:
            return resource_edit.inspect(source, entry, provider, lake=lake, recheck=args.recheck, core_query=args.core_query)
        return json.loads(run('cli-inspect-'+entry, [sys.executable, ROOT/'surface/vive', 'edit',
            'inspect', source, '--entry', entry, '--core-library', provider, '--lake', lake,
            '--core-query', args.core_query]))

    def apply(source, entry, revision, body, provider):
        if not args.via_cli:
            return resource_edit.apply(source, entry, revision, body, provider,
                                      lake=lake, recheck=args.recheck, core_query=args.core_query)
        fragment = out/'cli-body.txt'; fragment.write_text(body)
        return json.loads(run('cli-apply-'+entry, [sys.executable, ROOT/'surface/vive', 'edit',
            'apply', source, '--entry', entry, '--core-library', provider, '--lake', lake,
            '--core-query', args.core_query, '--expect', revision, '--body-file', fragment]))

    assert not args.via_cli or args.recheck == 'checked', 'public CLI retains full checked rechecks'
    save()
    try:
        for kind, filename in (('scripted', 'provider.vive'), ('native', 'file-provider.vive')):
            directory = out/kind; directory.mkdir()
            source, provider = directory/'client.vive', directory/'provider.vive'
            shutil.copyfile(HERE/'helper.vive', source)
            shutil.copyfile(HERE/filename, provider)
            for stage in ('original', 'helper', 'resource'):
                if stage != 'original':
                    entry = 'choose' if stage == 'helper' else 'run'
                    before = inspect(source, entry, provider)
                    if stage == 'helper':
                        assert before['body'].count('return Err(0);') == 1
                        body = before['body'].replace('return Err(0);', 'return Err(3);')
                    else:
                        body = (HERE/'run-body.txt').read_text().strip()
                    reply = apply(source, entry, before['revision'], body, provider)
                    assert reply['status'] == 'applied' and reply['core_admission'] == 'not-run'
                    after = source.read_bytes()
                    assert inspect(source, entry, provider)['body'] == body
                    try:
                        resource_edit.apply(source, entry, before['revision'], body, provider, lake=lake, recheck=args.recheck, core_query=args.core_query)
                    except EditError as error:
                        assert error.code == 'E_STALE'
                    else:
                        raise AssertionError('stale retry accepted')
                    assert source.read_bytes() == after
                    report['edits'].append(dict(provider=kind, stage=stage, status='applied', stale_retry='rejected-unchanged'))
                rows = histories(stage != 'original')
                data = ''.join(inputs+'\n' for inputs, _, _ in rows)
                wanted = [(result+' 0 '+events).rstrip() for _, result, events in rows]
                for strategy in ('inline', 'shared'):
                    label = kind+'-'+stage+'-'+strategy
                    core, c = directory/(stage+'-'+strategy+'.vive'), directory/(stage+'-'+strategy+'.c')
                    run(label+'-emit', [sys.executable, ROOT/'surface/vive', 'emit-core-export', source,
                        '--entry', 'run', '--core-library', provider, '--lake', lake,
                        '--calls', strategy, '--core-query', args.core_query, '--output', core])
                    run(label+'-check', [tools/'vive', 'check', core])
                    if kind == 'scripted':
                        actual = run(label+'-reference', [lake, 'env', 'lean', '--run', HERE/'Trace.lean', core], data=data)
                        assert [line.rstrip() for line in actual.splitlines()] == wanted
                        report['reference_observations'] += 12
                    else:
                        c.write_text(run(label+'-export', [tools/'nativeC', 'export', core,
                            'surface_export', 'vive_result', '--trust-foreign-module', provider], export=True))
                        for profile, flags in {'O0': ['-O0'], 'O2': ['-O2'], 'sanitize': [
                                '-O1', '-g', '-fsanitize=address,undefined', '-fno-sanitize-recover=all']}.items():
                            binary = directory/(stage+'-'+strategy+'-'+profile)
                            run(label+'-'+profile+'-build', ['clang-18', '-std=c11', *flags,
                                '-I', ROOT/'core/runtime', c, HERE/'file-observer.c', '-o', binary])
                            actual = run(label+'-'+profile+'-run', [binary], data=data)
                            lines = [line.rstrip() for line in actual.splitlines()]
                            assert lines == wanted
                            # The received observer only emits C after successful
                            # tmpfile contents/handle checks and before fclose.
                            closed = sum(',C' in line for line in lines)
                            assert closed == 8
                            report['physical_opens'] += closed
                            report['physical_closes'] += closed
                            report['native_observations'] += 12
                    save()
        assert (report['reference_observations'], report['native_observations'],
                report['physical_opens'], report['physical_closes']) == (72, 216, 144, 144)
        report.update(status='passed', limitations=[
            'Independent finite Linux tmpfile histories; foreign C leaves remain trusted.',
            'Reference observes scripted provider call events, not physical file effects.',
            'Accepted edits use actual experimental CLI; cooperative-lock/final-check limits remain.' if args.via_cli
                else 'Internal editor with cooperative-lock and final-check limits; normal editor unchanged.',
            'No performance, token-efficiency or general asynchronous-resource guarantee.'])
        save(); print('PASS: 72 Reference / 216 native; 144 real opens and closes')
    except BaseException:
        report['status'] = 'failed'; save(); raise


if __name__ == '__main__':
    main()
