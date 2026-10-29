#!/usr/bin/env python3
"""Qualify source rejection versus tool failure through actual Core and Surface."""
import argparse
import json
from pathlib import Path
import re
import subprocess
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
CORE = ROOT / 'core'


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
        process = subprocess.run([str(a) for a in argv], cwd=ROOT, capture_output=True, text=True, timeout=180)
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
        candidate = out / 'lexical.vive'
        candidate.write_text((ROOT / lexical['source']).read_text())
        base = (ROOT / lexical['base']).read_text() + (ROOT / lexical['handlers']).read_text()
        unsafe, count = re.subn(r'(proc on_late[^\n]*\n)', r'\1  fault\n', base)
        assert count == 1
        for unsafe_body in (False, True):
            provider = out / ('unsafe.vive' if unsafe_body else 'provider.vive')
            provider.write_text(unsafe if unsafe_body else base)
            for engine in corpus['engines']:
                label = ('unsafe' if unsafe_body else 'safe') + '-' + engine
                raw = run(label + '-core', query(engine, provider), 65 if unsafe_body else 0)
                extra = ['--core-library', provider]
                text = run(label + '-surface', surface('check', candidate, engine, *extra), 2 if unsafe_body else 0)
                if unsafe_body:
                    assert raw.strip() in rejection(text, provider)['diagnostic']['message']
                    output, mapping = out / (engine + '.core'), out / (engine + '.map')
                    for path in (output, mapping): path.write_text(lexical['artifact_before'])
                    text = run(label + '-emit', surface('emit-core-unit', candidate, engine, *extra,
                        '--entry', 'finish', '--output', output, '--map', mapping), 2)
                    rejection(text, provider)
                    assert all(p.read_text() == lexical['artifact_before'] for p in (output, mapping))
                else:
                    assert json.loads(text)['status'] == 'checked'
        context = run('unsafe-context', [sys.executable, ROOT / 'surface/tools/context.py', candidate,
            '--entry', 'finish', '--core-library', out / 'unsafe.vive', '--lake', lake], 2)
        rejection(context, out / 'unsafe.vive')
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
