#!/usr/bin/env python3
"""Qualify source rejection versus tool failure through actual Core and Surface."""
import argparse
import json
from pathlib import Path
import subprocess
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
CORE = ROOT / 'core'
sys.path.insert(0, str(ROOT))
from surface.tests.operations.read_receiver import edit_procedure, replace_once
from surface.tests.operations.whole_read.lexical.check import prepare


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--artifacts', type=Path, required=True)
    parser.add_argument('--lake', type=Path, required=True)
    parser.add_argument('--core-tools-built-from', required=True)
    args = parser.parse_args()
    out = args.artifacts.resolve()
    out.mkdir(parents=True, exist_ok=False)
    lake = args.lake.absolute()
    revision = subprocess.check_output(['git', 'rev-parse', 'HEAD'], cwd=ROOT, text=True).strip()
    built = subprocess.check_output(['git', 'rev-parse', args.core_tools_built_from], cwd=ROOT, text=True).strip()
    assert revision == built
    assert not subprocess.check_output(['git', 'status', '--porcelain', '--',
        'surface/compiler', 'surface/tools', str(HERE.relative_to(ROOT)), 'core'], cwd=ROOT, text=True).strip()
    corpus = json.loads((HERE / 'cases.json').read_text())
    report = dict(status='running', source_revision=revision, core_tools_built_from=built,
                  working_changes=[], commands=[], cases=[], limits=corpus['limits'])

    def norm(text):
        return text.replace(str(out), '$RUNS').replace(str(lake), '$LAKE').replace(str(ROOT), '$VIVE_ROOT')

    def save():
        (out / 'report.json').write_text(json.dumps(report, indent=2) + '\n')

    def run(label, argv, expected):
        process = subprocess.run([str(a) for a in argv], cwd=CORE, capture_output=True, text=True, timeout=180)
        report['commands'].append(dict(label=label, argv=[norm(str(a)) for a in argv],
            exit_code=process.returncode, stdout=norm(process.stdout), stderr=norm(process.stderr)))
        save()
        assert process.returncode == expected, (label, process.stdout, process.stderr)
        assert not (process.stderr if expected == 0 else process.stdout), label
        return process.stdout if expected == 0 else process.stderr

    def query(engine, source):
        if engine == 'compiled': return [CORE / '.lake/build/bin/declarations', source]
        return [lake, 'env', 'lean', '--run', CORE / 'tools/declarations.lean', source]

    def surface(action, source, engine, *extra):
        return [ROOT / 'surface/vive', action, source, '--core-query', engine, '--lake', lake, *extra]

    def rejection(text, source):
        data = json.loads(text)
        assert data['status'] == 'rejected'
        diagnostic = data['diagnostic']
        assert diagnostic['code'] == 'S_CORE_REJECTED'
        assert diagnostic['phase'] == 'core-declarations' and diagnostic['source'] == str(source)
        assert diagnostic['message'] and 'line' not in diagnostic and 'column' not in diagnostic
        return data

    try:
        for case in corpus['cases']:
            source = out / (case['id'] + '.vive')
            source.write_text(case['source'])
            for engine in corpus['engines']:
                label = case['id'] + '-' + engine
                raw = run(label + '-core', query(engine, source), case['core_exit'])
                result = run(label + '-surface', surface('core-api', source, engine), case['surface_exit'])
                if case['core_exit'] == 0:
                    assert json.loads(raw) == json.loads(result)
                elif case['core_exit'] == 65:
                    data = rejection(result, source)
                    assert raw.strip() in data['diagnostic']['message']
                else:
                    assert json.loads(result)['status'] == case['surface_status']
                report['cases'].append(dict(id=case['id'], engine=engine, core_exit=case['core_exit'],
                                            surface_exit=case['surface_exit']))
        missing = out / 'missing-entry.vive'
        assert not missing.exists()
        for engine in corpus['engines']:
            run('missing-entry-' + engine + '-core', query(engine, missing), 1)
            text = run('missing-entry-' + engine + '-surface', surface('core-api', missing, engine), 3)
            assert json.loads(text)['status'] == 'tool-error'

        lexical = corpus['lexical_provider']
        candidate = prepare(out)
        provider = out / 'provider.vive'
        base = provider.read_text()
        unsafe = edit_procedure(base, 'on_late',
                                lambda body: replace_once(body, '  set kind 1', '  fault\n  set kind 1'))
        output, mapping = out / 'export.vive', out / 'export.map'
        for unsafe_body in (False, True):
            label = 'unsafe' if unsafe_body else 'safe'
            provider.write_text(unsafe if unsafe_body else base)
            for engine in corpus['engines']:
                raw = run(label + '-' + engine, query(engine, provider), lexical['core_exit'] if unsafe_body else 0)
                if unsafe_body:
                    assert "LateAck" in raw and 'no implicit disposer' in raw
            for path in (output, mapping):
                path.write_text(lexical['artifact_before'])
            for action, options in [('check', []), ('emit-core-export', [
                    '--entry', 'probe', '--output', output, '--map', mapping])]:
                text = run(label + '-' + action, [ROOT / 'surface/vive', action, candidate, *options],
                           lexical['surface_exit'] if unsafe_body else 0)
                if unsafe_body:
                    diagnostic = json.loads(text)['diagnostic']
                    assert diagnostic['code'] == 'S_CORE_REJECTED' and diagnostic['phase'] == 'core-admission'
                    assert diagnostic['source'] == str(provider) and unsafe.splitlines()[diagnostic['line'] - 1] == '  fault'
                    assert 'LateAck' in diagnostic['message'] and 'no implicit disposer' in diagnostic['message']
            for path in (output, mapping):
                assert (path.read_text() == lexical['artifact_before']) == unsafe_body

        context = run('unsafe-context', [sys.executable, ROOT / 'surface/tools/context.py', candidate,
            '--entry', 'finish_read', '--core-library', provider, '--lake', lake], 2)
        rejection(context, provider)
        report.update(status='passed', core_query_modes=corpus['engines'], source_rejection_exit=2,
                      tool_error_exit=3, previous_artifacts_preserved=True, native_execution=False)
        save()
        print(f'PASS: {len(report["commands"])} actual Core/Surface/context receipts; source and I/O failures stay distinct')
    except BaseException:
        report['status'] = 'failed'
        save()
        raise


if __name__ == '__main__':
    main()
