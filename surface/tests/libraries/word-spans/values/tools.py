"""Normal provider-free CLI/edit flow, followed by one exact edited execution."""
import argparse
import hashlib
import json
from pathlib import Path
import shutil
import subprocess
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[4]
sys.path.insert(0, str(ROOT))
from surface.tests.compiler_sources import compiler_paths

CORE = ROOT / 'core'
parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument('out', type=Path)
args = parser.parse_args()
OUT = args.out.resolve()
OUT.mkdir(parents=True, exist_ok=False)
source = OUT / 'source.vive'
shutil.copy2(HERE / 'source.vive', source)
shutil.copy2(__file__, OUT / 'executed-tools.py')
shutil.copy2(HERE.parent / 'SpanReference.lean', OUT / 'SpanReference.lean')
original = source.read_bytes()
cli = [sys.executable, str(ROOT / 'surface/vive')]
head = subprocess.check_output(['git', 'rev-parse', 'HEAD'], cwd=ROOT, text=True).strip()
compiler = {str(path.relative_to(ROOT)): hashlib.sha256(path.read_bytes()).hexdigest()
            for path in compiler_paths(ROOT)}
report = dict(status='running', head=head, compiler=compiler, commands=[],
              plan=dict(entry='literal', original_body='{\n  return Value(input[1]);\n}',
                        replacement_body='{return Value(input[0]);}',
                        dependency_functions=['nested', 'window', 'small'],
                        edited_backing=[4, 8], edited_output=4,
                        stale_exit=2, invalid_exit=2),
              limits='Post-implementation tools; one informed edited Reference/native O3 case. '
                     'No provider/declaration host builds, new ABI or whole-agent gate.')


def require(value, message):
    if not value:
        raise ValueError(message)


def save():
    (OUT / 'report.json').write_text(json.dumps(report, indent=2) + '\n')


def run(label, command, expected=0, cwd=ROOT):
    require(subprocess.check_output(['git', 'rev-parse', 'HEAD'], cwd=ROOT,
                                   text=True).strip() == head, 'HEAD changed')
    require(all(hashlib.sha256((ROOT / name).read_bytes()).hexdigest() == value
                for name, value in compiler.items()), 'compiler changed')
    result = subprocess.run(list(map(str, command)), cwd=cwd, text=True,
                            capture_output=True, timeout=180)
    report['commands'].append(dict(label=label, argv=list(map(str, command)),
        cwd=str(cwd), returncode=result.returncode, stdout=result.stdout, stderr=result.stderr))
    save()
    require(result.returncode == expected, label + ': ' + result.stderr[-2000:])
    return result.stdout if expected == 0 else result.stderr


try:
    run('check', [*cli, 'check', source])
    api = json.loads(run('api', [*cli, 'api', source, '--entry', 'literal']))
    require(api['profile'] == 'scalar-0-readonly-words', 'Words API profile')
    require(api['functions']['literal']['parameters'] == [['input', 'Words']], 'exact view entry API')
    context = json.loads(run('context', [sys.executable, '-m', 'surface.tools.context',
        source, '--entry', 'nested', '--dependencies']))
    require(set(context['functions']) == set(report['plan']['dependency_functions']), 'selected dependency closure')
    inspected = json.loads(run('inspect', [*cli, 'edit', 'inspect', source, '--entry', 'literal']))
    require(inspected['validation'] == 'surface-check-passed' and
            inspected['body'] == report['plan']['original_body'], 'checked original body')
    require(source.read_bytes() == original, 'read commands mutated source')
    body = OUT / 'replacement.txt'
    body.write_text(report['plan']['replacement_body'])
    applied = json.loads(run('apply', [*cli, 'edit', 'apply', source, '--entry', 'literal',
        '--expect', inspected['revision'], '--body-file', body]))
    require(applied['status'] == 'applied' and applied['revision'] != inspected['revision'], 'revision-checked edit')
    changed = original.replace(report['plan']['original_body'].encode(), body.read_bytes(), 1)
    require(source.read_bytes() == changed, 'exact one-body replacement')
    require(json.loads(run('edited-api', [*cli, 'api', source, '--entry', 'literal'])) == api, 'unchanged API')
    fresh = json.loads(run('edited-context', [sys.executable, '-m', 'surface.tools.context',
        source, '--entry', 'literal', '--dependencies']))
    require(fresh['revision'] == applied['revision'], 'fresh context revision')
    stale = json.loads(run('stale-apply', [*cli, 'edit', 'apply', source, '--entry', 'literal',
        '--expect', inspected['revision'], '--body-file', body], 2))
    require(stale['code'] == 'E_STALE' and source.read_bytes() == changed, 'stale edit refused atomically')
    body.write_text('{return input[0] + 1;}')
    invalid = json.loads(run('invalid-apply', [*cli, 'edit', 'apply', source, '--entry', 'literal',
        '--expect', applied['revision'], '--body-file', body], 2))
    require(invalid['diagnostic']['code'] == 'S_UNSUPPORTED' and
            source.read_bytes() == changed, 'raw-projection edit refused atomically')
    program = OUT / 'edited.vive'
    run('edited-emit', [*cli, 'emit-core-export', source, '--entry', 'literal',
                        '--calls', 'shared', '--output', program])
    run('edited-core-check', [CORE / '.lake/build/bin/vive', 'check', program])
    tape = OUT / 'input.json'
    tape.write_text(json.dumps([dict(id='edited-first-element', procedure='surface_export',
        backing=[4, 8], begin=0, end=2, inputs=[])]) + '\n')
    observed = json.loads(run('edited-reference', [ROOT / '.local/spec-tools/lean-4.19.0-linux/bin/lake',
        'env', 'lean', '--run', OUT / 'SpanReference.lean', program, tape], cwd=CORE))
    require(len(observed) == 1 and observed[0]['ok'] and observed[0]['words'] == [4], 'edited Reference value')
    (OUT / 'generated.c').write_text(run('edited-export', [CORE / '.lake/build/bin/nativeC',
        'export', program, 'surface_export', 'vive_edited_words']))
    (OUT / 'observer.c').write_text('#include <stdbool.h>\n#include <stdint.h>\n#include <stddef.h>\n'
        'extern bool vive_edited_words(const uint64_t *,size_t,uint64_t *);\n'
        'int main(void){const uint64_t a[2]={4,8};uint64_t r=987654321;'
        'return !(vive_edited_words(a,2,&r)&&r==4&&a[0]==4&&a[1]==8);}\n')
    binary = OUT / 'observe-edited'
    run('edited-compile', [shutil.which('cc'), '-O3', '-std=c11', '-I', CORE / 'runtime',
        OUT / 'generated.c', OUT / 'observer.c', '-o', binary])
    run('edited-native', [binary])
    require(not any(str(binary) in line for line in subprocess.check_output(
        ['ps', '-eo', 'args'], text=True).splitlines()), 'edited executable active')
    stat = binary.stat()
    binary.unlink()
    report.update(status='passed', original_api=api, original_inspection=inspected,
                  applied=applied, reference=observed, native_passes=1,
                  cleanup=dict(logical_bytes=stat.st_size, allocated_bytes=stat.st_blocks * 512))
    save()
    print(json.dumps(dict(status='passed', commands=len(report['commands']),
                         expected_refusals=2, edited_reference=1, edited_native=1)))
except Exception as error:
    report.update(status='failed', error=str(error))
    save()
    raise
