"""Exercise a resident edit selected from inside a statically bound chunk visitor."""
from itertools import product
from pathlib import Path
import json
import os
import subprocess
import sys
sys.path.insert(0, str(Path(__file__).resolve().parents[3]))
from core.tests.integration.reference_cases import Call, check_calls


def run(args, data=None):
    return subprocess.run(args, input=data, text=True, capture_output=True, check=True).stdout


def replay(core, source, entry, cases, answers, path, sep=" "):
    calls = [Call(entry, case, value) for case, value in zip(cases, answers, strict=True)]
    check_calls(source, calls, core)
    with path.open('w') as raw:
        for call in calls:
            print(*call.args, call.result, sep=sep, file=raw)


def expected(back, index, halt):
    words = [11, 22, 33, 44]
    code = edits = 0
    for visit in (1, 2):
        code *= 2
        if index < 2:
            edits += 1
            words[2 * back + index] += edits
            code += visit != halt
        back ^= 1
    result = 100 * code + 20 + edits
    for word in reversed(words):
        result = 100 * result + word
    return result


def check(core, out):
    out.mkdir()
    bins = core/'.lake/build/bin'
    source = core/'spec/examples/storage-chunk-resident-edit.vive'
    checked = run([bins/'vive', 'check', source]).strip()
    declarations = json.loads(run([bins/'declarations', '--within', source]))['procedures']
    bindings = {}
    for name in ('visit_mut_chunk', 'edit_mut_item'):
        entry = next(p for p in declarations if p['name'] == name)
        bindings[name] = entry['methodBindings']
        assert any(types[0].get('name') == 'ChunkEdit' and types[1]['kind'] == 'word'
                   for types in entry['methodBindings'])
    (out/'unit.c').write_text(run([bins/'nativeC', 'export', source, 'chunk_edit_case', 'vive_chunk_edit']))
    (out/'driver.c').write_text('''#include <inttypes.h>
#include <stdio.h>
#include "unit.c"
int main(void) {
    uint64_t back, index, halt, result;
    while (scanf("%" SCNu64 " %" SCNu64 " %" SCNu64, &back, &index, &halt) == 3) {
        if (!vive_chunk_edit(back, index, halt, &result)) return 1;
        printf("%" PRIu64 "\\n", result);
    }
    return 0;
}''')
    cases = list(product((0,1), (0,1,2,2**64-1), (0,1,2)))
    tape = ''.join(' '.join(map(str,c))+'\n' for c in cases)
    answers = [expected(*c) for c in cases]
    for kind, flags in [('release',['-O3']), ('fatal',['-O2','-fsanitize=address,undefined','-fno-sanitize-recover=all'])]:
        run([os.environ['CC'], *flags, '-std=c11', '-I', core/'runtime', out/'driver.c', '-o', out/kind])
        actual = list(map(int,run([out/kind],tape).split()))
        assert actual == answers
    replay(core, source, 'chunk_edit_case', cases, answers, out/'histories.tsv')
    result = dict(source=run(['git','-C',core,'rev-parse','HEAD']).strip(), cases=len(cases),
                  reference=len(cases), checker=checked, bindings=bindings)
    (out/'qualification.json').write_text(json.dumps(result,indent=2)+'\n')
    print(result)


if __name__ == '__main__':
    check(*map(Path, sys.argv[1:]))
