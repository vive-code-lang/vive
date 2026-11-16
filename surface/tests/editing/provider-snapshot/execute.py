#!/usr/bin/env python3
"""Exercise real provider-bound edits through normal Surface/Core/native tools."""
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
from surface.tools.native_frontend import Diagnostic

HERE = Path(__file__).resolve().parent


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
    lake = args.lake.absolute()
    tools = ROOT/'core/.lake/build/bin'
    git = lambda *arguments: subprocess.check_output(['git', *arguments], cwd=ROOT, text=True).strip()
    built = git('rev-parse', args.core_tools_built_from)
    assert not git('diff', built, 'HEAD', '--', 'core')
    report = dict(format='provider-bound-edit-v1', status='running', source_revision=git('rev-parse', 'HEAD'),
        core_tools_built_from=built, recheck=args.recheck, core_query=args.core_query,
        accepted_edits_via_cli=args.via_cli, cases_freeze='ae9c9a09',
        source_dirty=bool(git('status', '--porcelain', '--', 'core', 'surface/tools', 'surface/vive', str(HERE))),
        commands=[], edits=[], reference_observations=0, native_observations=0)

    def save():
        temporary = out/'report.tmp'
        temporary.write_text(json.dumps(report, indent=2)+'\n'); temporary.replace(out/'report.json')

    def norm(text):
        return text.replace(str(out), '$RUNS').replace(str(lake), '$LAKE').replace(str(ROOT), '$VIVE_ROOT')

    def run(label, command, *, export=False):
        result = subprocess.run(list(map(str, command)), cwd=ROOT/'core', text=True,
            capture_output=True, timeout=180,
            env={**os.environ, 'ASAN_OPTIONS': 'detect_leaks=1', 'UBSAN_OPTIONS': 'halt_on_error=1'})
        row = dict(label=label, argv=[norm(str(x)) for x in command], exit_code=result.returncode,
                   stderr=norm(result.stderr))
        row.update(dict(stdout_bytes=len(result.stdout.encode())) if export else dict(stdout=norm(result.stdout)))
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
        for source in (HERE/'fixtures').glob('*.vive'):
            shutil.copyfile(source, out/source.name)
        source, provider = out/'client.vive', out/'provider.vive'
        cases = json.loads((HERE/'edit-cases.json').read_text())
        inputs = list(map(str, cases['inputs']))
        flags = {'O0': ['-O0'], 'O2': ['-O2'], 'sanitize': [
            '-O1', '-g', '-fsanitize=address,undefined', '-fno-sanitize-recover=all']}
        for stage in cases['stages']:
            change = stage['edit']
            if change is not None:
                before = inspect(source, change['entry'], provider)
                reply = apply(source, change['entry'], before['revision'], change['body'], provider)
                assert reply['status'] == 'applied' and reply['core_admission'] == 'not-run'
                after = source.read_bytes()
                current = inspect(source, change['entry'], provider)
                assert current['revision'] == reply['revision'] and current['body'] == change['body']
                try:
                    resource_edit.apply(source, change['entry'], before['revision'], change['body'], provider, lake=lake, recheck=args.recheck, core_query=args.core_query)
                except EditError as error:
                    assert error.code == 'E_STALE'
                else:
                    raise AssertionError('stale edit retry succeeded')
                assert source.read_bytes() == after
                report['edits'].append(dict(stage=stage['name'], status='applied', stale_retry='rejected-unchanged'))
            for strategy in cases['strategies']:
                label = stage['name']+'-'+strategy
                core, c = out/(label+'.vive'), out/(label+'.c')
                run(label+'-emit', [sys.executable, ROOT/'surface/vive', 'emit-core-export', source,
                    '--entry', 'run', '--core-library', provider, '--lake', lake,
                    '--calls', strategy, '--core-query', args.core_query, '--output', core])
                run(label+'-check', [tools/'vive', 'check', core])
                expected = [dict(inputs=[value], ok=words is not None, words=words or [], fault=None)
                            for value, words in zip(cases['inputs'], stage['expected'], strict=True)]
                reference = run(label+'-reference', [lake, 'env', 'lean', '--run',
                    ROOT/'surface/tests/results/Reference.lean', core, 'surface_export', *inputs])
                assert [json.loads(line) for line in reference.splitlines()] == expected
                report['reference_observations'] += len(inputs)
                c.write_text(run(label+'-export', [tools/'nativeC', 'export', core, 'surface_export', 'vive_edit'], export=True))
                for profile in cases['native_profiles']:
                    binary = out/(label+'-'+profile)
                    run(label+'-'+profile+'-build', ['clang-18', '-std=c11', *flags[profile],
                        '-I', ROOT/'core/runtime', c, HERE/'host.c', '-o', binary])
                    native = run(label+'-'+profile+'-run', [binary, *inputs])
                    expected_native = [dict(input=value, ok=words is not None,
                        outputs=words if words is not None else cases['sentinels'])
                        for value, words in zip(cases['inputs'], stage['expected'], strict=True)]
                    assert [json.loads(line) for line in native.splitlines()] == expected_native
                    report['native_observations'] += len(inputs)
                save()
        before = resource_edit.inspect(source, 'run', provider, lake=lake, recheck=args.recheck, core_query=args.core_query)
        original = source.read_bytes()
        dependency = out/'unused.vive'; dependency.write_bytes(dependency.read_bytes()+b'\n# outside edit\n')
        try:
            resource_edit.apply(source, 'run', before['revision'], before['body'], provider, lake=lake, recheck=args.recheck, core_query=args.core_query)
        except EditError as error:
            assert error.code == 'E_STALE'
        else:
            raise AssertionError('changed provider accepted')
        assert source.read_bytes() == original
        report['stale_provider'] = 'rejected-unchanged'
        before = resource_edit.inspect(source, 'run', provider, lake=lake, recheck=args.recheck, core_query=args.core_query)
        leaked = '{ using keep owner := acquire(seed); return Ok(seed); }'
        try:
            resource_edit.apply(source, 'run', before['revision'], leaked, provider, lake=lake, recheck=args.recheck, core_query=args.core_query)
        except Diagnostic as error:
            report['owner_leak'] = error.record()
        else:
            raise AssertionError('owner leak accepted')
        assert source.read_bytes() == original
        assert report['reference_observations'] == 48 and report['native_observations'] == 144
        report.update(status='passed', limitations=[
            'Finite pure-record owner fixture, not physical resource release or general compiler correctness.',
            'Independent explicit outcomes; no whole-agent token or compilation performance claim.',
            'Accepted edits use actual experimental CLI; old standalone editor unchanged.' if args.via_cli
                else 'Internal edit API only; ordinary editor remains unchanged.',
            'No atomic multi-file snapshot or protection against noncooperating writers after final checks.'])
        save(); print('PASS: 48 Reference / 144 native edit observations')
    except BaseException:
        report['status'] = 'failed'; save(); raise


if __name__ == '__main__':
    main()
