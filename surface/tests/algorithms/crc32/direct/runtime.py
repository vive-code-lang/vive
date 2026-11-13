"""Execute exactly the reused lawful CRC histories without a Core provider."""
import argparse
import hashlib
import json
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


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


paths = [*HERE.glob('*'), HERE.parent / 'CASES.json',
         ROOT / 'surface/tests/libraries/byte-values/Reference.lean',
         *(ROOT / 'surface/compiler').glob('*.py')]
frozen = {str(path.relative_to(ROOT)): digest(path) for path in paths if path.is_file()}
report = dict(status='running', head=args.head, inputs=frozen,
    tools={name: dict(path=str(path), sha256=digest(path)) for name, path in TOOLS.items()},
    commands=[], reference=[], native=[], cleanup=[],
    limits='16 reused lawful/window histories; no new numerical oracle, old provider-refusal replay, '
           'Core baseline, performance, native theorem or whole-agent gate.')


def save():
    (OUT / 'report.json').write_text(json.dumps(report, indent=2) + '\n')


def guard():
    head = subprocess.check_output(['git', 'rev-parse', 'HEAD'], cwd=ROOT, text=True).strip()
    require(head == args.head, 'HEAD changed')
    require(all(digest(ROOT / name) == value for name, value in frozen.items()), 'compiler/input changed')
    require(all(digest(TOOLS[name]) == value['sha256'] for name, value in report['tools'].items()), 'tool changed')


def run(label, command, cwd=ROOT):
    guard()
    result = subprocess.run(list(map(str, command)), cwd=cwd, text=True, capture_output=True, timeout=180)
    report['commands'].append(dict(label=label, argv=list(map(str, command)), cwd=str(cwd),
        returncode=result.returncode, stdout=result.stdout, stderr=result.stderr))
    save()
    require(result.returncode == 0, label + ': ' + result.stderr[-2000:])
    guard()
    return result.stdout


def observer(rows):
    lines = ['#include "expected.h"', '#include <inttypes.h>', '#include <stdio.h>',
             'int main(void) {']
    for row in rows:
        data = [165, *row['bytes'], 90]
        actuals = ['data+1', str(len(row['bytes'])),
                   *['UINT64_C(' + str(value) + ')' for value in row['inputs']], '&tag', '&value']
        lines += ['{', 'uint8_t data[' + str(len(data)) + ']={' + ','.join(map(str,data)) + '};',
                  'uint64_t tag=987654321,value=987654320;',
                  'bool ok=vive_crc_direct(' + ','.join(actuals) + ');',
                  'printf("{\\"id\\":\\"' + row['id'] + '\\",\\"ok\\":%s,\\"words\\":[",ok?"true":"false");',
                  'if(ok) printf("%" PRIu64 ",%" PRIu64,tag,value);',
                  'printf("],\\"raw_outputs\\":[%" PRIu64 ",%" PRIu64 "],\\"bytes\\":[",tag,value);']
        for i in range(len(row['bytes'])):
            lines.append('printf("' + (',' if i else '') + '%u",(unsigned)data[' + str(i+1) + ']);')
        lines += ['printf("],\\"canaries\\":%s}\\n",data[0]==165&&data[' + str(len(data)-1) + ']==90?"true":"false");', '}']
    return '\n'.join([*lines, 'return 0;', '}']) + '\n'


try:
    guard()
    for name in frozen:
        target = OUT / 'captured' / name
        target.parent.mkdir(parents=True, exist_ok=True)
        shutil.copy2(ROOT / name, target)
    fixture = OUT / 'captured' / HERE.relative_to(ROOT)
    reuse = json.loads((fixture / 'REUSE.json').read_text())
    corpus_path = ROOT / reuse['corpus']
    original = subprocess.check_output(['git', 'show', reuse['revision'] + ':' + reuse['corpus']], cwd=ROOT)
    require(corpus_path.read_bytes() == original, 'exact original independent corpus')
    corpus = json.loads(original)
    rows = [dict(row, bytes=list(bytes.fromhex(row['hex'])), mutable=False,
                 expected=dict(ok=row['expected']['status'] == 'ok', words=row['expected_words'], fault=None))
            for row in corpus[reuse['group']]]
    require([row['id'] for row in rows] == reuse['ids'] and len(rows) == 16, 'exact selected histories')
    report['reuse'] = dict(reuse, ordinary_provider_refusals_not_executed=2, fresh_Core_baseline_runs=0)
    sys.path.insert(0, str(ROOT))
    from surface.compiler.modules import load
    from surface.compiler.frontend import Emitter
    from surface.compiler.shared import emit_shared
    source = fixture / 'candidate.vive'
    checked = load(source, None)
    require(not checked.externals, 'provider-free client')
    cli = [sys.executable, ROOT / 'surface/vive']
    run('normal-check', [*cli, 'check', source])
    apis = json.loads((fixture / 'APIS.json').read_text())['entries']
    for entry in ('whole', 'window'):
        api = json.loads(run('normal-api-' + entry, [*cli, 'api', source, '--entry', entry]))
        require(api == apis[entry] == checked.api(entry), 'original public API unchanged: ' + entry)
        context = json.loads(run('normal-context-' + entry, [sys.executable, '-m', 'surface.tools.context',
            source, '--entry', entry, '--dependencies']))
        require(set(context['functions']) == {entry, 'checksum'}, 'provider-free dependency closure')
    for route in ('inline', 'shared'):
        for entry in ('whole', 'window'):
            label = route + '-' + entry
            folder = OUT / label
            folder.mkdir()
            cohort = [row for row in rows if row['entry'] == entry]
            text, mapping = (Emitter(checked).program_export(entry) if route == 'inline'
                             else emit_shared(checked, entry))
            program = folder / 'program.vive'
            program.write_text(text)
            (folder / 'map.json').write_text(json.dumps(mapping) + '\n')
            run(label + '-check', [TOOLS['vive'], 'check', program])
            tape = folder / 'input.json'
            tape.write_text(json.dumps(cohort) + '\n')
            actual = json.loads(run(label + '-reference', [TOOLS['lake'], 'env', 'lean', '--run',
                OUT / 'captured/surface/tests/libraries/byte-values/Reference.lean',
                program, 'surface_export', tape], CORE))
            expected = [dict(id=row['id'], **row['expected'], bytes=row['bytes'], memory_count=1,
                allocations=0, owners_created=0, owners_released=[], elements_held=0) for row in cohort]
            require(actual == expected, label + ' Reference mismatch: ' + repr(actual))
            report['reference'].extend(dict(route=route, entry=entry, **row) for row in actual)
            (folder / 'generated.c').write_text(run(label + '-export', [TOOLS['nativeC'], 'export',
                program, 'surface_export', 'vive_crc_direct']))
            formals = ['const uint8_t *', 'size_t', *['uint64_t'] * len(cohort[0]['inputs']),
                       'uint64_t *', 'uint64_t *']
            (folder / 'expected.h').write_text('#include <stdbool.h>\n#include <stdint.h>\n#include <stddef.h>\n'
                'bool vive_crc_direct(' + ','.join(formals) + ');\n')
            (folder / 'observer.c').write_text(observer(cohort))
            for optimization in ('O0', 'O3'):
                binary = folder / ('observe-' + optimization)
                run(label + '-' + optimization + '-compile', [TOOLS['cc'], '-' + optimization, '-std=c11',
                    '-Wall', '-Wextra', '-I', CORE / 'runtime', '-I', folder, '-include', folder / 'expected.h',
                    folder / 'generated.c', folder / 'observer.c', '-o', binary])
                actual = [json.loads(line) for line in run(label + '-' + optimization, [binary]).splitlines()]
                expected = [dict(id=row['id'], **{key:row['expected'][key] for key in ('ok','words')},
                    raw_outputs=row['expected']['words'] if row['expected']['ok'] else [987654321,987654320],
                    bytes=row['bytes'], canaries=True) for row in cohort]
                require(actual == expected, label + ' native mismatch: ' + repr(actual))
                report['native'].extend(dict(route=route, entry=entry, optimization=optimization, **row) for row in actual)
                processes = subprocess.check_output(['ps','-eo','args'],text=True)
                require(not any(str(binary) in line for line in processes.splitlines()), 'owned binary active')
                stat = binary.stat()
                binary.unlink()
                report['cleanup'].append(dict(path=str(binary), logical_bytes=stat.st_size,
                                              allocated_bytes=stat.st_blocks*512))
            save()
            print('passed ' + label, flush=True)
    require(len(report['reference']) == 32 and len(report['native']) == 64 and len(report['cleanup']) == 8,
            'complete original selected comparisons')
    guard()
    report['status'] = 'passed'
    save()
    print(json.dumps(dict(status='passed', Reference=32, native=64, retired=8)))
except Exception as error:
    report.update(status='failed',error=str(error))
    save()
    raise
