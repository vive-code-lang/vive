"""Execute the frozen Source word-window diamond literals with captured prebuilt Core tools."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[4]
CORE = ROOT / 'core'
parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument('out', type=Path)
parser.add_argument('--head', required=True)
args = parser.parse_args()
OUT = args.out.resolve()
OUT.mkdir(parents=True, exist_ok=False)
TOOLS = {name: CORE / '.lake/build/bin' / name for name in ('vive', 'nativeC')}
TOOLS.update(lake=ROOT / '.local/spec-tools/lean-4.19.0-linux/bin/lake',
             cc=Path(shutil.which('cc')).resolve())


def require(value, message):
    if not value:
        raise ValueError(message)


def identity(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def head():
    return subprocess.check_output(['git', 'rev-parse', 'HEAD'], cwd=ROOT, text=True).strip()


compiler = {str(path.relative_to(ROOT)): identity(path)
            for path in (ROOT / 'surface/compiler').glob('*.py')}
inputs = {str(path.relative_to(ROOT)): identity(path)
          for path in HERE.glob('*') if path.is_file()}
report = dict(status='running', head=args.head, compiler=compiler, inputs=inputs,
              tools={key: dict(path=str(path), sha256=identity(path)) for key, path in TOOLS.items()},
              commands=[], reference=[], native=[], cleanup=[],
              limits='14 manual preimplementation histories; two requested routes share window frames. '
                     'Captured Core tools, not a Core rebuild or native theorem; no performance/agent-cost gate.')


def save():
    (OUT / 'report.json').write_text(json.dumps(report, indent=2) + '\n')


def guard():
    require(head() == args.head, 'HEAD changed')
    require(all(identity(ROOT / name) == value for name, value in compiler.items()), 'compiler changed')
    require(all(identity(ROOT / name) == value for name, value in inputs.items()), 'inputs changed')
    require(all(identity(TOOLS[name]) == value['sha256'] for name, value in report['tools'].items()), 'tool changed')


def run(label, command, cwd=ROOT):
    guard()
    result = subprocess.run(list(map(str, command)), cwd=cwd, text=True,
                            capture_output=True, timeout=180)
    report['commands'].append(dict(label=label, argv=list(map(str, command)),
                                   cwd=str(cwd), returncode=result.returncode,
                                   stdout=result.stdout, stderr=result.stderr))
    save()
    require(result.returncode == 0, label + ': ' + result.stderr[-2000:])
    guard()
    return result.stdout


def observer(rows):
    lines = ['#include "expected.h"', '#include <inttypes.h>', '#include <stdio.h>',
             '#include <string.h>', 'int main(void) {']
    for row in rows:
        backing = ','.join('UINT64_C(' + str(value) + ')' for value in row['backing']) or '0'
        actuals = ['data+' + str(row['begin']), str(row['end'] - row['begin']),
                   *['UINT64_C(' + str(value) + ')' for value in row['inputs']], '&output']
        lines += ['{', f'uint64_t data[{max(1,len(row["backing"]))}]={{{backing}}};',
                  'uint64_t before[sizeof data/sizeof data[0]]; memcpy(before,data,sizeof data);',
                  'uint64_t output=UINT64_C(987654321);',
                  'bool ok=vive_direct_words(' + ','.join(actuals) + ');',
                  'printf("{\\"id\\":\\"' + row['id'] + '\\",\\"ok\\":%s,\\"output\\":%" PRIu64 ',
                  '       ",\\"unchanged\\":%s}\\n",ok?"true":"false",output,',
                  '       memcmp(data,before,sizeof data)==0?"true":"false");', '}']
    return '\n'.join([*lines, 'return 0;', '}']) + '\n'


try:
    guard()
    for directory in ('compiler', 'fixture'):
        (OUT / directory).mkdir()
    for name in compiler:
        shutil.copy2(ROOT / name, OUT / 'compiler' / Path(name).name)
    for name in inputs:
        shutil.copy2(ROOT / name, OUT / 'fixture' / Path(name).name)
    shutil.copy2(HERE.parent / 'SpanReference.lean', OUT / 'SpanReference.lean')
    report['working_diff'] = subprocess.check_output(
        ['git', 'diff', '--', 'surface/compiler'], cwd=ROOT, text=True)
    rows = json.loads((OUT / 'fixture/CASES.json').read_text())['normal']
    require(len(rows) == 14, '14 frozen original histories')
    sys.path.insert(0, str(ROOT))
    from surface.compiler.modules import load
    from surface.compiler.frontend import Emitter
    from surface.compiler.shared import emit_shared
    checked = load(OUT / 'fixture/source.vive', None)
    require(not checked.externals, 'direct reads need no provider')
    source = OUT / 'fixture/source.vive'
    run('normal-check', [sys.executable, ROOT / 'surface/vive', 'check', source])
    run('normal-context', [sys.executable, '-m', 'surface.tools.context', source,
        '--entry', 'pick', '--dependencies'])
    run('normal-inspect', [sys.executable, ROOT / 'surface/vive', 'edit', 'inspect', source,
        '--entry', 'pick'])
    entries = dict.fromkeys(row['entry'] for row in rows)
    for style in ('inline', 'shared'):
        for entry in entries:
            cohort = [row for row in rows if row['entry'] == entry]
            label = style + '-' + entry
            folder = OUT / label
            folder.mkdir()
            text, mapping = (Emitter(checked).program_export(entry) if style == 'inline'
                             else emit_shared(checked, entry))
            program = folder / 'program.vive'
            run(label + '-normal-api', [sys.executable, ROOT / 'surface/vive', 'api', source, '--entry', entry])
            run(label + '-normal-emit', [sys.executable, ROOT / 'surface/vive', 'emit-core-export', source,
                '--entry', entry, '--calls', style, '--output', program])
            require(program.read_text() == text, 'normal emitted product mismatch')
            (folder / 'map.json').write_text(json.dumps(mapping) + '\n')
            (folder / 'api.json').write_text(json.dumps(checked.api(entry), indent=2) + '\n')
            run(label + '-check', [TOOLS['vive'], 'check', program])
            tape = folder / 'input.json'
            tape.write_text(json.dumps([dict(id=row['id'], procedure='surface_export',
                backing=row['backing'], begin=row['begin'], end=row['end'], inputs=row['inputs'])
                for row in cohort]) + '\n')
            observed = json.loads(run(label + '-reference', [TOOLS['lake'], 'env', 'lean',
                '--run', OUT / 'SpanReference.lean', program, tape], CORE))
            expected = [dict(id=row['id'], ok=row['expected']['ok'],
                words=row['expected']['words'], fault=None, allocations=0,
                owners_created=0, owners_released=[], elements_held=0, byte_regions=[])
                for row in cohort]
            require(observed == expected, label + ' Reference mismatch: ' + repr(observed))
            report['reference'].extend(dict(route=style, **row) for row in observed)
            (folder / 'generated.c').write_text(run(label + '-export',
                [TOOLS['nativeC'], 'export', program, 'surface_export', 'vive_direct_words']))
            formals = ['const uint64_t *', 'size_t', *['uint64_t'] * len(cohort[0]['inputs']), 'uint64_t *']
            (folder / 'expected.h').write_text('#include <stdbool.h>\n#include <stdint.h>\n#include <stddef.h>\n'
                'bool vive_direct_words(' + ','.join(formals) + ');\n')
            (folder / 'observer.c').write_text(observer(cohort))
            for optimization in ('O0', 'O3'):
                binary = folder / ('observe-' + optimization)
                run(label + '-' + optimization + '-compile', [TOOLS['cc'], '-' + optimization,
                    '-std=c11', '-Wall', '-Wextra', '-I', CORE / 'runtime', '-I', folder,
                    '-include', folder / 'expected.h', folder / 'generated.c', folder / 'observer.c', '-o', binary])
                observed = [json.loads(line) for line in run(label + '-' + optimization, [binary]).splitlines()]
                expected = [dict(id=row['id'], ok=row['expected']['ok'],
                    output=row['expected']['words'][0] if row['expected']['ok'] else 987654321, unchanged=True) for row in cohort]
                require(observed == expected, label + ' native mismatch: ' + repr(observed))
                report['native'].extend(dict(route=style, optimization=optimization, **row) for row in observed)
                processes = subprocess.check_output(['ps', '-eo', 'args'], text=True)
                require(not any(str(binary) in line for line in processes.splitlines()), 'owned executable active')
                stat = binary.stat()
                binary.unlink()
                report['cleanup'].append(dict(path=str(binary), logical_bytes=stat.st_size,
                                               allocated_bytes=stat.st_blocks * 512))
            save()
            print('passed ' + label, flush=True)
    require(len(report['reference']) == 28 and len(report['native']) == 56, 'complete observations')
    guard()
    report['status'] = 'passed'
    save()
    print(json.dumps(dict(status='passed', reference=28, native=56,
                         retired=len(report['cleanup']))), flush=True)
except Exception as error:
    report.update(status='failed', error=str(error))
    save()
    raise
