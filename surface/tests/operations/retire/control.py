#!/usr/bin/env python3
"""Compare hand-Core or generated Surface units with the frozen receiver."""
import argparse
import json
import os
from pathlib import Path
import shutil
import subprocess

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
CORE = ROOT/'core'


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--lake', type=Path, required=True)
    parser.add_argument('--artifacts', type=Path, required=True)
    parser.add_argument('--core-tools-built-from', required=True)
    parser.add_argument('--surface', action='store_true', help='compile the frozen Surface candidates instead of hand-Core controls')
    parser.add_argument('--include-zero', action='store_true', help='also run the independent one-literal nontrapping Surface holdout')
    args = parser.parse_args()
    if args.include_zero and not args.surface:
        parser.error('--include-zero requires --surface')
    out = args.artifacts.resolve()
    out.mkdir(parents=True, exist_ok=False)
    lake = args.lake.resolve()
    env = {**os.environ, 'PATH': str(lake.parent)+os.pathsep+os.environ['PATH']}
    corpus = json.loads((HERE/'cases.json').read_text())
    source = subprocess.check_output(['git', 'rev-parse', 'HEAD'], cwd=ROOT, text=True).strip()
    tools = subprocess.check_output(['git', 'rev-parse', args.core_tools_built_from], cwd=ROOT, text=True).strip()
    subprocess.run(['git', 'diff', '--exit-code', tools, '--', 'core'], cwd=ROOT, check=True,
                   capture_output=True, text=True)
    report = dict(status='running', source_revision=source, core_tools_built_from=tools,
        source_kind='generated Surface typed unit' if args.surface else 'hand-Core control; Surface candidate not compiled', commands=[], observations={},
        working_changes=subprocess.check_output(['git', 'status', '--porcelain', '--',
            str(HERE.relative_to(ROOT)), *(['surface/compiler'] if args.surface else [])], cwd=ROOT, text=True).splitlines())
    def save():
        temp = out/'report.tmp'
        temp.write_text(json.dumps(report, indent=2)+'\n')
        os.replace(temp, out/'report.json')
    def run(label, argv, expected=0):
        command = list(map(str, argv))
        proc = subprocess.run(command, cwd=CORE, env=env, capture_output=True, text=True, timeout=180)
        (out/(label+'.stdout')).write_text(proc.stdout)
        (out/(label+'.stderr')).write_text(proc.stderr)
        norm = lambda s: s.replace(str(out), '$RUNS').replace(str(lake), '$LAKE').replace(str(ROOT), '$VIVE_ROOT')
        receipt = dict(label=label, argv=[norm(s) for s in command], exit_code=proc.returncode,
            stdout=norm(proc.stdout), stderr=norm(proc.stderr))
        if label.endswith('-export'):
            receipt['stdout_bytes'] = len(proc.stdout.encode())
            receipt['stdout'] = 'Generated C remains outside Git.'
        report['commands'].append(receipt)
        save()
        assert proc.returncode == expected, (label, proc.returncode, proc.stderr)
        return proc.stdout, proc.stderr
    save()
    try:
        original = (CORE/'bench/resource/owned-read/protocol.vive').read_text()
        terminal = '''proc close_ready in slot:slice<word> ready:Ready@slot ok slot err slot
  locals p:Permit n:word
  unpack ready p
  unpack p n
  return ok
end'''
        assert original.count(terminal) == 1
        compilers = {name: shutil.which(name) for name in ('clang', 'gcc')}
        assert all(compilers.values()), 'both Clang and GCC are required'
        for name, cc in compilers.items(): run(name+'-version', [cc, '--version'])
        profiles = {'clang_O0': ('clang', ['-O0']), 'clang_O2': ('clang', ['-O2']),
                    'gcc_O2': ('gcc', ['-O2']),
                    'sanitized': ('clang', ['-O1', '-g', '-fsanitize=address,undefined', '-fno-sanitize-recover=all', '-fno-omit-frame-pointer'])}
        for provider_name, outcomes in corpus['expected'].items():
            if args.surface:
                outcomes = {**outcomes, 'checked-values': outcomes['returned']}
                if args.include_zero:
                    outcomes['zero-step'] = outcomes['returned']
            provider = original if provider_name == 'actual' else original.replace(terminal, terminal.replace('return ok', 'return err'))
            for variant, wanted in outcomes.items():
                label = provider_name+'-'+variant
                directory = out/label
                directory.mkdir()
                path = directory/'provider.vive'
                # Query the unchanged provider before adding test-only driver authority.
                path.write_text(provider)
                if args.surface:
                    candidate = HERE/{'returned': 'candidate.vive', 'trapped': 'candidate-trap.vive',
                        'checked-values': 'candidate-values.vive', 'zero-step': 'candidate-zero.vive'}[variant]
                    run(label+'-surface', [ROOT/'surface/vive', 'emit-core-unit', candidate, '--entry', 'retire',
                        '--core-library', path, '--core-query', 'compiled', '--lake', lake,
                        '--output', directory/'client.vive'])
                    client = (directory/'client.vive').read_text()
                else:
                    client = (HERE/('direct.vive' if variant == 'returned' else 'direct-trap.vive')).read_text()
                (directory/'client.vive').write_text(client+'\n'+(HERE/'forward.vive.inc').read_text())
                path.write_text(provider+'\n'+(HERE/'driver.vive.inc').read_text())
                run(label+'-check', [CORE/'.lake/build/bin/vive', 'check', path])
                raw, _ = run(label+'-reference', [lake, 'env', 'lean', '--run',
                    ROOT/'surface/tests/results/Reference.lean', path, 'fixture_observe', *corpus['generations']])
                rows = [json.loads(line) for line in raw.splitlines()]
                expected = [dict(inputs=[generation], ok=wanted['ok'],
                    words=wanted['words'] if wanted['ok'] else [], fault=None) for generation in corpus['generations']]
                report['observations'][label+'-reference'] = rows
                assert rows == expected, (label, rows, expected)
                c = directory/'program.c'
                c.write_text(run(label+'-export', [CORE/'.lake/build/bin/nativeC', 'export', path,
                                                 'fixture_observe', 'vive_retire_observe'])[0])
                for profile, (compiler, flags) in profiles.items():
                    binary = directory/(profile+'.bin')
                    run(label+'-'+profile+'-cc', [compilers[compiler], '-std=c11', *flags,
                        '-I', CORE/'runtime', c, HERE/'observer.c', '-o', binary])
                    observations = []
                    for generation in corpus['generations']:
                        raw, err = run(label+'-'+profile+'-'+str(generation), [binary, generation])
                        observed = json.loads(raw)
                        assert observed == wanted and not err, (label, profile, generation, observed, err)
                        observations.append(dict(generation=generation, observed=observed))
                    report['observations'][label+'-'+profile] = observations
                    save()
        closed_call = ('call close_ready root duty' if args.surface else
                       'call close_ready slot ready')
        for name, owner, old, new, hidden in (
            ('private-issuer', 'client', closed_call,
             closed_call.replace('close_ready', 'fixture_ready'), 'fixture_ready'),
            ('private-client', 'provider', 'call fixture_forward slot ready tag value -> returned trapped',
             'call surface_retire slot ready tag value -> returned trapped', 'surface_retire')):
            directory = out/name
            directory.mkdir()
            texts = dict(client=(out/'actual-returned/client.vive').read_text(),
                         provider=original+'\n'+(HERE/'driver.vive.inc').read_text())
            assert texts[owner].count(old) == 1
            texts[owner] = texts[owner].replace(old, new)
            for file, text in texts.items(): (directory/(file+'.vive')).write_text(text)
            _, error = run(name, [CORE/'.lake/build/bin/vive', 'check', directory/'provider.vive'], 1)
            assert f"procedure '{hidden}' is private to its module" in error, (name, error)
        if args.surface:
            directory = out/'siblings'
            directory.mkdir()
            shutil.copyfile(out/'actual-returned/client.vive', directory/'client.vive')
            path = directory/'provider.vive'
            sibling = (HERE/'sibling-driver.vive.inc').read_text()
            path.write_text(original+'\n'+sibling)
            run('same-empty-view-control', [CORE/'.lake/build/bin/vive', 'check', path])
            old = 'call fixture_forward a ready tag value'
            assert sibling.count(old) == 1
            path.write_text(original+'\n'+sibling.replace(old, 'call fixture_forward b ready tag value'))
            _, error = run('different-empty-view', [CORE/'.lake/build/bin/vive', 'check', path], 1)
            assert 'belongs to a different view' in error, error
            _, error = run('raw-trampoline-host', [CORE/'.lake/build/bin/nativeC', 'export',
                out/'actual-returned/provider.vive', 'fixture_forward', 'vive_forbidden'], 1)
            assert "'Ready' has no inline host layout" in error, error
            rejected = []
            for case in json.loads((HERE/'rejections.json').read_text())['cases']:
                source = out/(case['id']+'.surface.vive')
                output = out/(case['id']+'.generated.vive')
                source.write_text(case['source'])
                _, error = run(case['id'], [ROOT/'surface/vive', 'emit-core-unit', source,
                    '--entry', 'retire', '--core-library', out/'actual-returned/provider.vive',
                    '--core-query', 'compiled', '--lake', lake, '--output', output], 2)
                diagnostic = json.loads(error)['diagnostic']
                assert diagnostic['code'] == case['diagnostic'], (case, diagnostic)
                assert not output.exists(), 'a rejected unit published an output'
                rejected.append(case['id'])
            report['source_rejections'] = rejected
            report['generated_boundary_rejections'] = ['private-issuer', 'private-client',
                'different-empty-view', 'raw-trampoline-host']
        reference_count, native_count = (30, 120) if args.surface else (20, 80)
        if args.include_zero:
            reference_count += 10
            native_count += 40
            report['holdout'] = 'Core-team one-literal n+0 source; unchanged n+1 and all original controls retained'
        report.update(status='passed', reference_observations=reference_count, native_observations=native_count,
            private_boundary_rejections=2,
            limits=('Generated private Surface units; no host owning ABI or real async adapter. Refusal is a controlled provider.'
                    if args.surface else 'Hand-Core source control only. Refusal is a controlled provider; no Surface lowering or real async adapter.'))
        save()
        print(f"PASS: {report['source_kind']}; {reference_count} Reference and {native_count} native observations")
    except Exception as error:
        report.update(status='failed', error=repr(error)); save()
        raise


if __name__ == '__main__':
    main()
