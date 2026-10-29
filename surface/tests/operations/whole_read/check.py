#!/usr/bin/env python3
"""Query real providers and preserve the whole-client boundaries, not execution."""
import argparse
import json
from pathlib import Path
import subprocess
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
sys.path.insert(0, str(ROOT))
from surface.compiler.core_calls import CoreLibrary
from surface.compiler.frontend import Diagnostic
from surface.compiler.modules import load


def main():
    if not __debug__:
        raise SystemExit('qualification requires assertions')
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--artifacts', type=Path, required=True)
    parser.add_argument('--lake', type=Path, required=True)
    parser.add_argument('--core-tools-built-from', required=True)
    parser.add_argument('--public-source', action='store_true', help='require actual normal CLI refusals')
    args = parser.parse_args()
    out = args.artifacts.resolve(); out.mkdir(parents=True, exist_ok=False)
    lake = args.lake.absolute()
    revision = subprocess.check_output(['git', 'rev-parse', 'HEAD'], cwd=ROOT, text=True).strip()
    tools = subprocess.check_output(['git', 'rev-parse', args.core_tools_built_from], cwd=ROOT, text=True).strip()
    assert tools == revision
    status = ['git', 'status', '--porcelain', '--', 'surface/compiler', 'surface/tools', str(HERE.relative_to(ROOT)), 'core']
    assert not subprocess.check_output(status, cwd=ROOT, text=True).strip()
    corpus = json.loads((HERE / 'cases.json').read_text())
    base = (ROOT / corpus['provider']).read_text()
    report = dict(status='running', source_revision=revision, core_tools_built_from=tools,
                  working_changes=[], route='normal public CLI' if args.public_source else 'modules.load(experimental_nested=True)', commands=[], refusals=[],
                  public_admission=False, native_execution=False, desired_outcomes_executed=False)

    def save():
        temporary = out / 'report.tmp'
        temporary.write_text(json.dumps(report, indent=2) + '\n'); temporary.replace(out / 'report.json')

    save()
    try:
        interfaces = {}
        for engine in ('interpreted', 'compiled'):
            directory = out / engine; directory.mkdir()
            provider = directory / 'protocol.vive'; client = directory / 'candidate.vive'
            for case in corpus['refusals']:
                provider.write_text(base + ('\n' + corpus['wrapper'] if case['wrapper'] else ''))
                source = corpus['source']
                if case['wrapper']:
                    edit = corpus['wrapper_edit']; source = source.replace(edit['old'], edit['new'])
                client.write_text(source)
                argv = [ROOT / 'surface/vive', 'core-api', provider, '--core-query', engine, '--lake', lake]
                proc = subprocess.run(list(map(str, argv)), cwd=ROOT, text=True, capture_output=True, timeout=180)
                norm = lambda s: s.replace(str(out), '$RUNS').replace(str(lake), '$LAKE').replace(str(ROOT), '$VIVE_ROOT')
                report['commands'].append(dict(label=engine + '-' + case['id'], argv=[norm(str(a)) for a in argv],
                    exit_code=proc.returncode, stdout=norm(proc.stdout), stderr=norm(proc.stderr)))
                save(); assert proc.returncode == 0 and not proc.stderr, proc.stderr
                interface = json.loads(proc.stdout); interfaces[engine, case['id']] = interface
                names = {p['name'] for p in interface['procedures']}
                assert not {'fixture_ready', 'decode_target', 'decode_ack'} & names
                assert ('fixture_target_with_ack' in names) == case['wrapper']
                if args.public_source:
                    argv = [ROOT / 'surface/vive', 'check', client, '--core-library', provider,
                            '--core-query', engine, '--lake', lake]
                    proc = subprocess.run(list(map(str, argv)), cwd=ROOT, text=True, capture_output=True, timeout=180)
                    report['commands'].append(dict(label=engine + '-' + case['id'] + '-public-refusal',
                        argv=[norm(str(a)) for a in argv], exit_code=proc.returncode,
                        stdout=norm(proc.stdout), stderr=norm(proc.stderr)))
                    save(); assert proc.returncode == 2 and not proc.stdout, proc.stderr
                    diagnostic = json.loads(proc.stderr)['diagnostic']
                else:
                    try:
                        load(client, CoreLibrary(provider, interface, directory), experimental_nested=True)
                    except Diagnostic as error:
                        diagnostic = error.record()
                    else:
                        raise AssertionError('unsupported whole client unexpectedly admitted: ' + case['id'])
                assert diagnostic['code'] == case['code'] and case['message_contains'] in diagnostic['message']
                report['refusals'].append(dict(engine=engine, case=case['id'], diagnostic=diagnostic))
                save()
        for case in corpus['refusals']:
            assert interfaces['interpreted', case['id']] == interfaces['compiled', case['id']]
        assert not subprocess.check_output(status, cwd=ROOT, text=True).strip()
        assert subprocess.check_output(['git', 'rev-parse', 'HEAD'], cwd=ROOT, text=True).strip() == revision
        report['status'] = 'passed'; save()
        print('PASS: four actual provider queries and four intended boundary refusals; no whole-client execution')
    except BaseException:
        report['status'] = 'failed'; save(); raise


if __name__ == '__main__':
    main()
