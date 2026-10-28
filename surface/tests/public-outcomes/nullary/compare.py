"""Compare generated policy artifacts at two exact Surface revisions."""
import argparse
import io
import json
from pathlib import Path
import re
import shutil
import subprocess
import tarfile
import sys

ROOT = Path(__file__).resolve().parents[4]
CORE = ROOT / 'core'
POLICY = 'ports/defradb/surface/doc_stream_action.vive'


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--before', required=True)
    parser.add_argument('--core-tools-built-from', required=True)
    parser.add_argument('--artifacts', type=Path, required=True)
    parser.add_argument('--report', type=Path, required=True)
    args = parser.parse_args()
    out = args.artifacts.resolve(); out.mkdir(parents=True, exist_ok=False)
    args.report.parent.mkdir(parents=True, exist_ok=True)
    def revision(name):
        return subprocess.check_output(['git', 'rev-parse', name], cwd=ROOT, text=True).strip()
    report = dict(status='running', core_tools=args.core_tools_built_from,
                  revisions=dict(before=revision(args.before), after=revision('HEAD')),
                  policy=POLICY, results={}, commands=[])

    def run(label, argv):
        result = subprocess.run(list(map(str, argv)), cwd=ROOT, capture_output=True, timeout=180)
        (out / (label + '.stdout')).write_bytes(result.stdout)
        (out / (label + '.stderr')).write_bytes(result.stderr)
        report['commands'].append(dict(label=label, argv=list(map(str, argv)), exit_code=result.returncode))
        assert result.returncode == 0, (label, result.stderr[-2000:])
        return result.stdout

    try:
        assert not subprocess.check_output(['git', 'status', '--porcelain'], cwd=ROOT).strip()
        run('core-identity', ['git', 'diff', '--exit-code', args.core_tools_built_from, '--', 'core'])
        compilers = {name: shutil.which(name) for name in ('gcc', 'clang')}
        objcopy = shutil.which('objcopy')
        assert all(compilers.values()) and objcopy
        report['compilers'] = {name: run(name + '-version', [path, '--version']).decode().splitlines()[0]
                               for name, path in compilers.items()}
        for arm, commit in report['revisions'].items():
            directory = out / arm; directory.mkdir()
            archive = subprocess.check_output(['git', 'archive', commit, 'surface', POLICY], cwd=ROOT)
            with tarfile.open(fileobj=io.BytesIO(archive)) as tar:
                tar.extractall(directory, filter='data')
            report['results'][arm] = {}
            for strategy in ('inline', 'shared'):
                label = arm + '-' + strategy
                ir, c = directory / (strategy + '.vive'), directory / (strategy + '.c')
                run(label + '-emit', [sys.executable, directory / 'surface/vive', 'emit-core-export',
                                     directory / POLICY, '--entry', 'doc_stream_action',
                                     '--calls', strategy, '--output', ir])
                run(label + '-admit', [CORE / '.lake/build/bin/vive', 'check', ir])
                c.write_bytes(run(label + '-export', [CORE / '.lake/build/bin/nativeC', 'export',
                                                      ir, 'surface_export', 'vive_nullary']))
                text = ir.read_text()
                record = report['results'][arm][strategy] = dict(core_bytes=ir.stat().st_size,
                    c_bytes=c.stat().st_size, core_lines=len(text.splitlines()),
                    equality_tests=len(re.findall(r'(?m)^  eq ', text)),
                    labels=len(re.findall(r'(?m)^\w+:$', text)), machine_text={})
                for name, compiler in compilers.items():
                    obj, machine = directory / (strategy + '-' + name + '.o'), directory / (strategy + '-' + name + '.text')
                    run(label + '-' + name + '-cc', [compiler, '-std=c11', '-O2', '-I', CORE / 'runtime', '-c', c, '-o', obj])
                    run(label + '-' + name + '-text', [objcopy, '-O', 'binary', '--only-section=.text', obj, machine])
                    record['machine_text'][name] = dict(bytes=machine.stat().st_size,
                        equal_to_before=(out / 'before' / machine.name).read_bytes() == machine.read_bytes())
        for strategy in ('inline', 'shared'):
            before, after = [report['results'][arm][strategy] for arm in ('before', 'after')]
            assert before['core_bytes'] > after['core_bytes'] and before['c_bytes'] > after['c_bytes']
            assert before['equality_tests'] - after['equality_tests'] == 4
            assert before['labels'] - after['labels'] == 9
        assert revision('HEAD') == report['revisions']['after']
        report['status'] = 'passed'
        report['limits'] = 'Generated-source and .text comparison for one policy; no timing, linked application size or general equivalence claim.'
    except BaseException as error:
        report.update(status='failed', error=repr(error))
        raise
    finally:
        args.report.write_text(json.dumps(report, indent=2) + '\n')


if __name__ == '__main__':
    main()
