"""Compare the complete edited buffer, iterator length and visitor trace with Rust 1.88."""
from itertools import product
from pathlib import Path
import json
import os
import subprocess
import sys

HERE = Path(__file__).resolve().parent
MAX = (1 << 64) - 1

def run(argv, tape=None):
    proc = subprocess.run(argv, input=tape, text=True, capture_output=True)
    if proc.returncode:
        raise RuntimeError((list(map(str, argv)), proc.stdout[-350:], proc.stderr[-1700:]))
    return proc.stdout

def histories():
    for n in (0, 1, 3, 8, 13):
        widths = sorted({0, 1, 2, 3, n, n+1, MAX})
        for width, kind, pattern, steps, fail in product(
                widths, range(4), (0, 5, MAX), sorted({0, 1, 3, n+2}), (1, 2, MAX)):
            for remainder in (range(2) if kind >= 2 else (0,)):
                yield n, width, kind, pattern, steps, fail, remainder, MAX
    for n, kind, denied in product((0, 8), range(4), (0, 1)):
        yield n, 3, kind, 5, 6, 2, 1, denied

def check(core, output):
    output.mkdir()
    bins = core/'.lake/build/bin'
    for width, count in [(1, 3), (2, 1), (4, 0)]:
        got = json.loads(run([bins/'vive', 'run', HERE/'recover.vive', 'recover', str(width)]))
        assert got == dict(status='ok', result=[count, 7]), got
    declarations = json.loads(run([bins/'declarations', '--within', HERE/'binding.vive']))
    method = next(proc for proc in declarations['procedures'] if proc['name'] == 'visit_mut_chunk')
    assert method['formals'][0]['ty']['kind'] == 'mutslice'
    assert {(policy['name'], elem['kind']) for policy, elem in method['methodBindings']} == {
        ('ReplaceAt', 'word'), ('ReverseChunk', 'word')}
    controls = {}
    for fixture, reason in [('forged-root', 'does not match the types'),
                            ('abandon', 'no implicit disposer'), ('reuse', 'not definitely live'),
                            ('repeated-child', 'cannot lend the same exclusive child')]:
        for tool, command in [('vive', ['check']), ('nativeC', ['export'])]:
            argv = [bins/tool, *command, HERE/(fixture+'.vive')]
            if tool == 'nativeC':
                argv += ['wrong', 'vive_rejected']
            proc = subprocess.run(argv, text=True, capture_output=True)
            assert proc.returncode == 1 and reason in proc.stderr, (fixture, tool, proc.stderr)
            controls[fixture+'/'+tool] = proc.stderr.strip()
    pair = HERE/'pair-binding.vive'
    (output/'pair.c').write_text(run([bins/'nativeC','export',pair,'siblings_case','vive_sibling_case']))
    (output/'siblings.c').write_text('''#include <stdio.h>
#include <inttypes.h>
#include "pair.c"
int main(void) {
    uint64_t cut, result;
    while (scanf("%" SCNu64, &cut) == 1) {
        if (!vive_sibling_case(cut, &result)) return 1;
        printf("%" PRIu64 "\\n", result);
    }
    return 0;
}''')
    inputs = [0, 1, 2, 3, 4, MAX]
    expected = []
    for cut in inputs:
        words, spare = [11, 22, 33], 77
        entered = cut <= len(words)
        if entered and cut:
            words[0], spare = spare, words[0]
            if cut < len(words):
                words[cut], spare = spare, words[cut]
        ok = 0 < cut < len(words)
        value = ((1 if ok else 2)*10 + int(entered))*100 + spare
        for word in reversed(words):
            value = 100*value + word
        expected.append(value)
        ref = json.loads(run([bins/'nativeC', 'reference', pair, 'siblings_case', str(cut)]))
        assert ref == dict(status='ok', result=value)
    run([os.environ['CC'], '-O3', '-std=c11', '-I', core/'runtime', output/'siblings.c', '-o', output/'siblings'])
    actual = run([output/'siblings'], ''.join(f'{i}\n' for i in inputs))
    assert list(map(int, actual.split())) == expected
    src = HERE/'probe.vive'
    accepted = run([bins/'vive', 'check', src])
    (output/'unit.c').write_text(run([bins/'nativeC', 'export', src, 'chunk_history', 'vive_chunks']))
    cc = os.environ['CC']
    rust = os.environ['RUSTC']
    run([rust, '--edition=2021', '-O', HERE/'stock.rs', '-o', output/'rust'])
    for label, flags in [('release', ['-O3']), ('fatal', ['-O2', '-fsanitize=address,undefined', '-fno-sanitize-recover=all'])]:
        run([cc, *flags, '-std=c11', '-I', output, '-I', core/'runtime', HERE/'native.c', '-o', output/label])
    cases = list(histories())
    wire = ''.join(' '.join(map(str, row))+'\n' for row in cases)
    native = run([output/'release'], wire).splitlines()
    fatal = run([output/'fatal'], wire).splitlines()
    expected = run([output/'rust'], wire).splitlines()
    reference = []
    visitors = 0
    refusals = 0
    setups = 0
    retained = 0
    with (output/'histories.tsv').open('w') as log:
        for i,(case, stock, release, san) in enumerate(zip(cases,expected,native,fatal,strict=True)):
            assert release == stock == san, (case,stock,release,san)
            row = list(map(int, stock.split()))
            ok,digest,attempts,constructed,calls,seen,rest,left = row[:8]
            visitors += calls
            setups += not ok
            refusals += constructed and calls >= case[5]
            retained += sum(word != 5*j+11 for j,word in enumerate(row[8+case[4]:]))
            print(*case, stock, file=log)
            if i % 149 == 0 or case[-1] != MAX:
                reference.append(' '.join(map(str,case))+' '+stock)
    tape = output/'reference.tsv'
    tape.write_text('\n'.join(reference)+'\n')
    run(['lean', '--run', HERE/'Reference.lean', src, tape])
    report=dict(cases=len(cases), callbacks=visitors, histories_with_callback_refusal=refusals,
                physically_denied_setup=setups, edited_final_words=retained, reference=len(reference),
                controls=controls, sibling_cases=len(inputs), checked=accepted.strip(), source=run(['git','-C',HERE,'rev-parse','HEAD']).strip(),
                rust=run([rust,'--version']).strip())
    (output/'qualification.json').write_text(json.dumps(report,indent=2)+'\n')
    print(report)

if __name__=='__main__':
    check(*map(Path,sys.argv[1:]))
