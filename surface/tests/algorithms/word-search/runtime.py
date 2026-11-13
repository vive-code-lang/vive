"""Compare frozen sorted-span answers with Core first, then Source-owned policy."""
import argparse
import hashlib
import importlib.util
import json
from pathlib import Path
import shutil
import subprocess
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
CORE = ROOT / 'core'
parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument('phase', choices=('core', 'source'))
parser.add_argument('out', type=Path)
parser.add_argument('--core-report', type=Path)
args = parser.parse_args()
OUT = args.out.resolve()
OUT.mkdir(parents=True, exist_ok=False)
TOOLS = {name: CORE / '.lake/build/bin' / name for name in ('vive', 'nativeC')}
TOOLS.update(lake=ROOT / '.local/spec-tools/lean-4.19.0-linux/bin/lake',
             cc=Path(shutil.which('cc')).resolve())


def require(value, message):
    if not value:
        raise ValueError(message)


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def head():
    return subprocess.check_output(['git', 'rev-parse', 'HEAD'], cwd=ROOT, text=True).strip()


paths = [*HERE.glob('*'), CORE / 'std/search.vive',
         ROOT / 'surface/tests/libraries/word-spans/forwarding/SpanReference.lean',
         ROOT / 'surface/tests/libraries/word-spans/window-forwarding/observer.py',
         *(ROOT / 'surface/compiler').glob('*.py')]
frozen = {str(path.relative_to(ROOT)): digest(path) for path in paths if path.is_file()}
report = dict(status='running', phase=args.phase, head=head(), inputs=frozen,
              tools={name: dict(path=str(path), sha256=digest(path)) for name, path in TOOLS.items()},
              commands=[], reference=[], native=[], cleanup=[],
              limits='16 original manual sorted-root histories. Sortedness is a workload precondition, '
                     'not checked by Words. Source routes reuse the same answers; no timing, native theorem or agent-cost gate.')


def save():
    (OUT / 'report.json').write_text(json.dumps(report, indent=2) + '\n')


def guard():
    require(head() == report['head'], 'shared HEAD changed')
    require(all(digest(ROOT / name) == value for name, value in frozen.items()), 'input/compiler changed')
    require(all(digest(TOOLS[name]) == value['sha256'] for name, value in report['tools'].items()), 'tool changed')


def run(label, command, cwd=ROOT):
    guard()
    result = subprocess.run(list(map(str, command)), cwd=cwd, text=True,
                            capture_output=True, timeout=180)
    report['commands'].append(dict(label=label, argv=list(map(str, command)), cwd=str(cwd),
        returncode=result.returncode, stdout=result.stdout, stderr=result.stderr))
    save()
    require(result.returncode == 0, label + ': ' + result.stderr[-2000:])
    guard()
    return result.stdout


def execute(label, program, entry, rows):
    folder = OUT / label
    folder.mkdir()
    run(label + '-check', [TOOLS['vive'], 'check', program])
    tape = folder / 'input.json'
    tape.write_text(json.dumps([dict(id=row['id'], procedure=entry, backing=row['backing'],
        begin=row['begin'], end=row['end'], inputs=row['inputs']) for row in rows]) + '\n')
    actual = json.loads(run(label + '-reference', [TOOLS['lake'], 'env', 'lean', '--run',
        OUT / 'SpanReference.lean', program, tape], CORE))
    expected = [dict(id=row['id'], **row['expected'], allocations=0, owners_created=0,
        owners_released=[], elements_held=0, byte_regions=[]) for row in rows]
    require(actual == expected, label + ' Reference mismatch: ' + repr(actual))
    report['reference'].extend(dict(route=label, **row) for row in actual)
    (folder / 'generated.c').write_text(run(label + '-export', [TOOLS['nativeC'], 'export',
        program, entry, 'vive_search_bounds']))
    (folder / 'expected.h').write_text('#include <stdbool.h>\n#include <stdint.h>\n#include <stddef.h>\n'
        'bool vive_search_bounds(const uint64_t *,size_t,uint64_t,uint64_t *,uint64_t *,uint64_t *);\n')
    (folder / 'observer.c').write_text(native_observer('vive_search_bounds',
        [dict(row, span_position=0) for row in rows], None, 3))
    for optimization in ('O0', 'O3'):
        binary = folder / ('observe-' + optimization)
        run(label + '-' + optimization + '-compile', [TOOLS['cc'], '-' + optimization, '-std=c11',
            '-Wall', '-Wextra', '-I', CORE / 'runtime', '-I', folder, '-include', folder / 'expected.h',
            folder / 'generated.c', folder / 'observer.c', '-o', binary])
        actual = [json.loads(line) for line in run(label + '-' + optimization, [binary]).splitlines()]
        expected = [dict(id=row['id'], ok=True, words=row['expected']['words'],
            raw_outputs=row['expected']['words'], unchanged=True) for row in rows]
        require(actual == expected, label + ' native mismatch: ' + repr(actual))
        report['native'].extend(dict(route=label, optimization=optimization, **row) for row in actual)
        processes = subprocess.check_output(['ps', '-eo', 'args'], text=True)
        require(not any(str(binary) in line for line in processes.splitlines()), 'owned binary active')
        stat = binary.stat()
        binary.unlink()
        report['cleanup'].append(dict(path=str(binary), logical_bytes=stat.st_size,
                                      allocated_bytes=stat.st_blocks * 512))
    save()


try:
    guard()
    for name in frozen:
        target = OUT / 'captured' / name
        target.parent.mkdir(parents=True, exist_ok=True)
        shutil.copy2(ROOT / name, target)
    shutil.copy2(ROOT / 'surface/tests/libraries/word-spans/forwarding/SpanReference.lean',
                 OUT / 'SpanReference.lean')
    spec = importlib.util.spec_from_file_location('search_observer',
        OUT / 'captured/surface/tests/libraries/word-spans/window-forwarding/observer.py')
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    native_observer = module.observer
    rows = json.loads((OUT / 'captured/surface/tests/algorithms/word-search/CASES.json').read_text())['normal']
    require(len(rows) == 16, '16 manual histories')
    if args.phase == 'core':
        execute('core', OUT / 'captured/surface/tests/algorithms/word-search/controls.vive', 'search_bounds', rows)
    else:
        require(args.core_report is not None, 'Source requires the completed Core baseline')
        prior = json.loads(args.core_report.read_text())
        require(prior['status'] == 'passed' and prior['phase'] == 'core' and
                len(prior['reference']) == 16 and len(prior['native']) == 32, 'complete Core baseline')
        for name in ('surface/tests/algorithms/word-search/CASES.json', 'core/std/search.vive'):
            require(prior['inputs'][name] == frozen[name], 'unchanged independent baseline: ' + name)
        report['core_baseline'] = dict(path=str(args.core_report), sha256=digest(args.core_report), head=prior['head'])
        sys.path.insert(0, str(ROOT))
        from surface.compiler.modules import load
        from surface.compiler.frontend import Emitter
        from surface.compiler.shared import emit_shared
        source = OUT / 'captured/surface/tests/algorithms/word-search/source.vive'
        checked = load(source, None)
        require(not checked.externals, 'no provider dependencies')
        cli = [sys.executable, ROOT / 'surface/vive']
        run('normal-source-check', [*cli, 'check', source])
        api = json.loads(run('normal-source-api', [*cli, 'api', source, '--entry', 'bounds']))
        require(api['functions']['bounds']['parameters'] == [['input', 'Words'], ['key', 'Value']], 'exact API inputs')
        context = json.loads(run('normal-source-context', [sys.executable, '-m', 'surface.tools.context',
            source, '--entry', 'bounds', '--dependencies']))
        require(set(context['functions']) == {'bounds', 'bound'}, 'exact Source dependency closure')
        report['api'], report['context'] = api, context
        for route in ('inline', 'shared'):
            program = OUT / (route + '.vive')
            text, mapping = (Emitter(checked).program_export('bounds') if route == 'inline'
                             else emit_shared(checked, 'bounds'))
            program.write_text(text)
            (OUT / (route + '-map.json')).write_text(json.dumps(mapping) + '\n')
            execute(route, program, 'surface_export', rows)
    expected = (16, 32, 2) if args.phase == 'core' else (32, 64, 4)
    require(tuple(map(len, (report['reference'], report['native'], report['cleanup']))) == expected,
            'complete phase observations and cleanup')
    guard()
    report['status'] = 'passed'
    save()
    print(json.dumps(dict(status='passed', phase=args.phase, reference=expected[0],
                         native=expected[1], retired=expected[2])))
except Exception as error:
    report.update(status='failed', error=str(error))
    save()
    raise
