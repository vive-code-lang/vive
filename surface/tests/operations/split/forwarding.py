#!/usr/bin/env python3
"""Replay frozen forwarding source cases through public Surface and Core CLIs."""
import argparse
import json
import os
from pathlib import Path
import subprocess

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
CORE = ROOT/'core'


def main():
    if not __debug__:
        raise SystemExit('qualification requires Python assertions; do not use -O or PYTHONOPTIMIZE')
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--artifacts', type=Path, required=True)
    parser.add_argument('--lake', type=Path, required=True)
    parser.add_argument('--core-tools-built-from', required=True)
    args = parser.parse_args()
    out = args.artifacts.resolve(); out.mkdir(parents=True, exist_ok=False)
    lake = args.lake.resolve()
    revision = subprocess.check_output(['git', 'rev-parse', 'HEAD'], cwd=ROOT, text=True).strip()
    tools = subprocess.check_output(['git', 'rev-parse', args.core_tools_built_from], cwd=ROOT, text=True).strip()
    subprocess.run(['git', 'diff', '--exit-code', tools, '--', 'core'], cwd=ROOT, check=True)
    corpus = json.loads((HERE/'forwarding-source.json').read_text())
    provider = CORE/'bench/resource/owned-read/protocol.vive'
    report = dict(status='running', source_revision=revision, core_tools_built_from=tools,
        source_kind='public CLI private operation forwarding admission; no runtime execution',
        working_changes=subprocess.check_output(['git', 'status', '--porcelain', '--',
            'surface/compiler', 'surface/tools', str(HERE.relative_to(ROOT))], cwd=ROOT, text=True).splitlines(),
        commands=[], source_positive=[], source_rejections=[], boundary_rejections=[], source_maps={})

    def save():
        temporary = out/'report.tmp'; temporary.write_text(json.dumps(report, indent=2)+'\n')
        os.replace(temporary, out/'report.json')

    def run(label, argv, expected=0):
        result = subprocess.run(list(map(str, argv)), cwd=CORE, text=True, capture_output=True, timeout=180)
        (out/(label+'.stdout')).write_text(result.stdout)
        (out/(label+'.stderr')).write_text(result.stderr)
        norm = lambda s: s.replace(str(out), '$RUNS').replace(str(lake), '$LAKE').replace(str(ROOT), '$VIVE_ROOT')
        report['commands'].append(dict(label=label, argv=[norm(str(a)) for a in argv],
            exit_code=result.returncode, stdout=norm(result.stdout), stderr=norm(result.stderr)))
        save()
        assert result.returncode == expected, (label, result.returncode, result.stderr)
        if expected == 0: assert not result.stderr, (label, result.stderr)
        return result.stdout, result.stderr

    def source_args(case):
        return (['--core-library', provider, '--core-query', 'compiled', '--lake', lake]
                if case.get('core_library', True) else [])

    save()
    try:
        for group in ('positive', 'negative'):
            for case in corpus[group]:
                name = case['id']; directory = out/name; directory.mkdir()
                path = directory/'client.vive'; path.write_text(case['source'])
                for filename, text in case.get('files', {}).items():
                    (directory/filename).write_text(text)
                _, error = run(name+'-source', [ROOT/'surface/vive', 'check', path, *source_args(case)],
                               0 if group == 'positive' else 2)
                if group == 'negative':
                    assert json.loads(error)['diagnostic']['code'] == case['diagnostic']
                    output = directory/'forbidden.vive'
                    _, error = run(name+'-emit', [ROOT/'surface/vive', 'emit-core-unit', path,
                        '--entry', 'finish', '--output', output, *source_args(case)], 2)
                    assert json.loads(error)['diagnostic']['code'] == case['diagnostic']
                    assert not output.exists()
                    report['source_rejections'].append(name)
                    continue
                report['source_positive'].append(name)
                if name == 'legacy-core-import':
                    continue  # Ordinary Surface resolution has its own executable suite.
                entry = {'consuming-terminal': 'retire', 'submit-ready-and-backing': 'start'}.get(name, 'finish')
                output = directory/'generated.vive'; mapping = directory/'source-map.json'
                run(name+'-emit', [ROOT/'surface/vive', 'emit-core-unit', path, '--entry', entry,
                    '--output', output, '--map', mapping, *source_args(case)])
                run(name+'-core', [CORE/'.lake/build/bin/vive', 'check', output])
                locations = json.loads(mapping.read_text())['mappings']
                assert locations and all(p['line'] == 2 and p['source'] == 'client.vive' for p in locations)
                report['source_maps'][name] = locations
                api, _ = run(name+'-api', [ROOT/'surface/vive', 'api', path, *source_args(case)])
                assert json.loads(api)['functions'] == {}

        source = out/'split-zero/client.vive'
        for command, flags in (('api', []), ('emit-core', []), ('emit-core-export', []),
                               ('emit-core-export', ['--calls', 'shared'])):
            name = 'private-'+command+('-shared' if flags else '')
            output = out/(name+'.vive')
            _, error = run(name, [ROOT/'surface/vive', command, source, '--entry', 'finish',
                '--output', output, *flags, *source_args({})], 2)
            assert json.loads(error)['diagnostic']['code'] == 'S_ENTRY' and not output.exists()
            report['boundary_rejections'].append(name)

        emitted = (out/'split-zero/generated.vive').read_text()
        forward = (HERE/'forward.vive.inc').read_text()
        client = out/'split-zero/forwarder.vive'
        client.write_text(emitted+'\n'+forward)
        run('forwarder-positive', [CORE/'.lake/build/bin/vive', 'check', client])
        _, error = run('raw-host-export', [CORE/'.lake/build/bin/nativeC', 'export', client,
            'fixture_finish', 'vive_forbidden'], 1)
        assert 'host entry requires concrete scalar results' in error, error
        report['boundary_rejections'].append('raw-host-export')
        foreign = out/'split-zero/foreign.vive'
        foreign.write_text('import forwarder.vive\n'+forward.replace('fixture_finish', 'external_finish'))
        _, error = run('private-core-client', [CORE/'.lake/build/bin/vive', 'check', foreign], 1)
        assert "procedure 'surface_finish' is private to its module" in error
        report['boundary_rejections'].append('private-core-client')

        # Independent caller contract: two roots with identical types are not
        # interchangeable. No private issuer or runtime fabrication is needed.
        sibling = '''proc sibling in root:slice<word> other:slice<word> both:Read<Both>@root notice:Receipt<Target>@root data?:buffer<word> late?:LateAck@root ok root other data late err root other both
  call surface_finish root both notice data late -> done refused
done:
  return ok
refused:
  return err
end
'''
        exact = out/'split-zero/exact-root.vive'; exact.write_text(emitted+'\n'+sibling)
        run('exact-root-positive', [CORE/'.lake/build/bin/vive', 'check', exact])
        different = out/'split-zero/different-root.vive'
        different.write_text(emitted+'\n'+sibling.replace('call surface_finish root ', 'call surface_finish other '))
        _, error = run('different-root', [CORE/'.lake/build/bin/vive', 'check', different], 1)
        assert 'belongs to a different view' in error
        report['boundary_rejections'].append('different-root')

        # Retention is not read-only access. Binding a Surface literal creates
        # a private local that the provider may write on either ordinary exit.
        directory = out/'word-writeback'; directory.mkdir()
        original = provider.read_text()
        start = original.index('proc target_first in ')
        end = original.index('\nend', start)
        body = original[start:end]
        assert body.count('  pack late p') == 1 and body.count('  return err') == 1
        body = body.replace('  pack late p', '  set value 9\n  pack late p')
        body = body.replace('  return err', '  set value 9\n  return err')
        writeback = directory/'protocol.vive'
        writeback.write_text(original[:start]+body+original[end:])
        run('writeback-provider', [CORE/'.lake/build/bin/vive', 'check', writeback])
        output = directory/'surface.vive'
        run('writeback-surface', [ROOT/'surface/vive', 'emit-core-unit', source,
            '--entry', 'finish', '--core-library', writeback, '--core-query', 'compiled',
            '--lake', lake, '--output', output])
        run('writeback-core', [CORE/'.lake/build/bin/vive', 'check', output])
        literal = directory/'literal.vive'; literal.write_text((HERE/'direct-literal.vive').read_text())
        _, error = run('literal-to-written-word', [CORE/'.lake/build/bin/vive', 'check', literal], 1)
        assert 'requires a verified read-only scalar parameter' in error
        report['boundary_rejections'].append('literal-to-written-word')
        assert (out/'split-zero/generated.vive').read_text() == emitted
        report.update(status='passed', limits='Source admission and private boundaries only; runtime evidence is separate.')
        save()
        print('PASS: 5 source positives, 16 refusals, 4 generated Core units, retained-word writeback and 8 boundary refusals')
    except Exception as error:
        report.update(status='failed', error=repr(error)); save()
        raise


if __name__ == '__main__':
    main()
