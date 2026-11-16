"""Qualify ordinary public-contract inspect/apply and the edited discard policy."""
import argparse
import importlib.util
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
PRIOR = ROOT/'surface/tests/resources/buffered-writer/uncertainty'
sys.path.insert(0, str(ROOT))
from surface.tools import edit


def require(value, message):
    if not value:
        raise ValueError(message)


def module(name, path):
    spec = importlib.util.spec_from_file_location(name, path)
    loaded = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(loaded)
    return loaded


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--output', type=Path, required=True)
    parser.add_argument('--revision', required=True)
    parser.add_argument('--lake', type=Path, required=True)
    parser.add_argument('--cc', default='cc')
    args = parser.parse_args()
    if not args.output.is_absolute():
        parser.error('--output must be an absolute fresh directory')
    out = args.output.resolve()
    out.mkdir(parents=True, exist_ok=False)
    report = dict(status='running', commands=[], stale=[], native=[], retired=[])
    owned, code = [], 1

    def save():
        (out/'report.json').write_text(json.dumps(report, indent=2)+'\n')

    def git(*argv):
        return subprocess.check_output(['git', *argv], cwd=ROOT, text=True).strip()

    try:
        revision = git('rev-parse', 'HEAD')
        require(revision == git('rev-parse', args.revision), 'HEAD differs')
        require(args.lake.is_absolute() and args.lake.is_file(), 'absolute Lake required')
        cc = shutil.which(args.cc)
        require(cc, 'system C compiler required')
        tools = {name: ROOT/'core/.lake/build/bin'/name
                 for name in ('vive', 'nativeC', 'declarations', 'surfaceCompiler')}
        stats = {name: (p.stat().st_size, p.stat().st_mtime_ns) for name, p in tools.items()}
        env = dict(os.environ, PATH=os.environ.get('PATH', '')+os.pathsep+str(args.lake.parent))
        report.update(revision=revision, cc=cc,
            scope='Ordinary provider-bound one-root-body inspect/apply, two same-API stale edit refusals, and edited discard-policy Core/native O2 observations in both call modes. No captured-worker, complete agent-task, cost or native correctness proof claim.',
            build='Prebuilt tools; HEAD and tool size/mtime guards, not full build provenance.')

        def guard():
            require(git('rev-parse', 'HEAD') == revision, 'HEAD changed')
            require(all((p.stat().st_size, p.stat().st_mtime_ns) == stats[name]
                        for name, p in tools.items()), 'tool changed')

        def run(label, argv, expected=0):
            guard()
            command = list(map(str, argv))
            result = subprocess.run(command, cwd=ROOT/'core', env=env,
                capture_output=True, text=True, timeout=600)
            report['commands'].append(dict(label=label, argv=command, expected=expected,
                exit=result.returncode, stdout=result.stdout, stderr=result.stderr))
            save()
            require(result.returncode == expected,
                    label+': unexpected exit '+str(result.returncode))
            guard()
            return result

        packet = module('public_contract_sources', HERE/'sources.py')
        runtime = module('public_contract_runtime', HERE/'check.py')
        observer = module('writer_effect_observer', PRIOR/'check.py')
        provider = out/'provider.vive'
        original_provider = (PRIOR/'provider.vive').read_text()
        provider.write_text(original_provider)
        source = packet.materialize(out)
        original_source = source.read_text()
        options = ['--core-library', provider, '--core-query', 'compiled', '--lake', args.lake]
        frontend = ROOT/'surface/vive'

        def api(label):
            return json.loads(run(label, [frontend, 'api', source, '--entry', 'run', *options]).stdout)

        def inspect(label):
            result = json.loads(run(label, [frontend, 'edit', 'inspect', source,
                '--entry', 'run', '--context', *options]).stdout)
            require(result['validation'] == 'surface-check-passed' and
                result['context_status'] == 'checked-signatures', 'inspection lacks checked context')
            require(result['revision_scope'] == 'surface-source-graph-and-core-provider-closure',
                'inspection revision is not provider-bound')
            for owner, finalizer in packet.FINALIZERS.items():
                require(result['context']['resources']['writer_contract.'+owner]['trap_finalizer'] ==
                    'writer_contract.'+finalizer, 'finalizer origin differs: '+owner)
            return result

        before_api = api('api-before')
        before = inspect('inspect-before')
        start, end = edit.body_span(original_source, 'run')
        require(before['body'] == original_source[start:end], 'inspected root body differs')
        alternate = runtime.alternate_client(packet)
        alt_start, alt_end = edit.body_span(alternate, 'run')
        body = alternate[alt_start:alt_end]
        require(original_source[:start]+body+original_source[end:] == alternate,
                'alternate policy changes more than the selected root body')
        body_file = out/'alternate-body.vive'
        body_file.write_text(body)
        apply_command = [frontend, 'edit', 'apply', source, '--entry', 'run',
            '--expect', before['revision'], '--body-file', body_file, *options]

        def stale(label, expected_bytes):
            refused = run(label, apply_command, expected=2)
            result = json.loads(refused.stderr)
            require(result['status'] == 'rejected' and result['code'] == 'E_STALE',
                    'unrelated stale edit refusal')
            require(source.read_bytes() == expected_bytes, 'stale apply changed client bytes')
            report['stale'].append(dict(case=label, api_equal=True, refusal='E_STALE',
                                       client_bytes_preserved=True))

        # The edited expression is inside private finished(), outside root run().
        old = 'if mode == 0 { return score(0,0,0,0); }'
        new = 'if mode == 0 { return score(1,0,0,0); }'
        require(original_source.count(old) == 1, 'private helper mutation point changed')
        changed_source = original_source.replace(old, new, 1)
        source.write_text(changed_source)
        require(api('api-private-body-change') == before_api, 'private body edit changed API')
        stale('private-body-stale-apply', changed_source.encode())
        source.write_text(original_source)

        old, new = 'eq tag 0 -> cleaned check_dirty', 'eq tag 1 -> cleaned check_dirty'
        require(original_provider.count(old) == 1, 'provider body mutation point changed')
        provider.write_text(original_provider.replace(old, new, 1))
        require(api('api-provider-body-change') == before_api, 'provider body edit changed API')
        stale('provider-body-stale-apply', original_source.encode())
        provider.write_text(original_provider)

        applied = json.loads(run('apply-alternate-body', apply_command).stdout)
        require(applied['status'] == 'applied' and applied['core_admission'] == 'not-run',
                'ordinary apply did not publish the Source body')
        require(applied['revision'] != before['revision'], 'body edit did not change revision')
        require(source.read_text() == alternate, 'apply changed more than root run body')
        require(api('api-after') == before_api, 'valid body edit changed API')
        after = inspect('inspect-after')
        require(after['revision'] == applied['revision'] and after['body'] == body,
                'applied body/revision differs from subsequent inspection')
        report.update(api=before_api, inspect_before=before, apply=applied, inspect_after=after,
                      policy_expected=runtime.ALTERNATE, wire_expected=runtime.ALTERNATE_WIRE)
        for mode in ('inline', 'shared'):
            work = out/mode
            work.mkdir()
            core, c = work/'program.vive', work/'program.c'
            run(mode+'-Surface', [frontend, 'emit-core-export', source, '--entry', 'run',
                '--calls', mode, *options, '--output', core])
            run(mode+'-Core', [tools['vive'], 'check', core])
            c.write_text(run(mode+'-nativeC', [tools['nativeC'], 'export', core,
                'surface_export', 'vive_writer_run', '--trust-foreign-module', provider]).stdout)
            refused = run(mode+'-missing-grant', [tools['nativeC'], 'export', core,
                'surface_export', 'vive_writer_run'], expected=1)
            require('requires host trust for declaring module' in refused.stderr,
                    'unrelated missing-grant refusal')
            binary = work/'native-O2'
            owned.append(binary)
            run(mode+'-cc', [cc, '-std=c11', '-D_POSIX_C_SOURCE=200809L', '-O2',
                '-I', ROOT/'core/runtime', '-I', PRIOR, '-include', PRIOR/'writer_actor.h',
                c, PRIOR/'writer_actor.c', PRIOR/'host.c', '-o', binary])
            observed = json.loads(run(mode+'-native',
                [binary, 1, *runtime.ALTERNATE['inputs']]).stdout)
            observer.compare_native(observed, runtime.ALTERNATE, runtime.ALTERNATE_WIRE)
            require(observed['actor']['discarded'] == [33], 'discarded suffix differs')
            report['native'].append(dict(mode=mode, opt='2', observed=observed))
        require(len(report['stale']) == 2 and len(report['native']) == 2,
                'incomplete tools matrix')
        report.update(status='passed', counts=dict(stale=2, native=2),
            command_exits={str(value): sum(row['exit'] == value for row in report['commands'])
                           for value in {row['exit'] for row in report['commands']}})
        code = 0
    except Exception as error:
        report.update(status='failed', failure=str(error))
    finally:
        for binary in owned:
            if binary.is_file():
                binary_stat = binary.stat()
                report['retired'].append(dict(path=str(binary), bytes=binary_stat.st_size,
                                               allocated=binary_stat.st_blocks*512))
                binary.unlink()
        save()
        (out/'actual.exit').write_text(str(code)+'\n')
    print(json.dumps({k: report.get(k) for k in ('status', 'failure', 'counts')}))
    return code


if __name__ == '__main__':
    raise SystemExit(main())
