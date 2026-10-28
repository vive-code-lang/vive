#!/usr/bin/env python3
"""Real explicit-instance qualification against frozen independent expectations."""
import argparse
import json
import os
from pathlib import Path
import re
import shutil
import subprocess

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
CORE = ROOT / 'core'
VECTOR = HERE.parent / 'vector'
HOLDOUTS = json.loads((HERE / 'holdouts.json').read_text())
VECTOR_CASES = json.loads((VECTOR / 'cases.json').read_text())


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ('lake', 'cc', 'core-tools-built-from'):
        parser.add_argument('--' + name, required=True)
    for name in ('artifacts', 'report'):
        parser.add_argument('--' + name, type=Path, required=True)
    args = parser.parse_args()
    out = args.artifacts.resolve(); out.mkdir(parents=True, exist_ok=False)
    lake = Path(shutil.which(args.lake) or args.lake).absolute()
    cc = shutil.which(args.cc)
    if not cc: raise RuntimeError('Native compiler required; no skipped pass')
    env = {**os.environ, 'PATH': str(lake.parent) + os.pathsep + os.environ['PATH']}
    report = dict(status='running', freezes=dict(vector='61e26a79', holdouts='449e6c1f'),
                  core_tools_built_from=args.core_tools_built_from,
                  reference={}, native={}, refusals=[], controls=[], commands=[])

    def save():
        args.report.parent.mkdir(parents=True, exist_ok=True)
        temp = args.report.with_suffix('.tmp')
        temp.write_text(json.dumps(report, indent=2) + '\n'); temp.replace(args.report)

    def run(label, argv, code=0, stdin=None):
        result = subprocess.run(list(map(str, argv)), cwd=CORE, env=env, input=stdin,
                                text=True, capture_output=True, timeout=180)
        (out / (label + '.stdout')).write_text(result.stdout)
        (out / (label + '.stderr')).write_text(result.stderr)
        report['commands'].append(dict(label=label, argv=list(map(str, argv)), exit_code=result.returncode,
            stdout_bytes=len(result.stdout.encode()), stderr_bytes=len(result.stderr.encode())))
        save()
        if result.returncode != code:
            raise RuntimeError(label + ': ' + str(result.returncode) + ': ' + result.stderr[-1500:])
        return result

    def state():
        assert subprocess.run(['git', 'diff', '--quiet', 'HEAD', '--'], cwd=ROOT).returncode == 0
        return {key: subprocess.check_output(['git', 'rev-parse', ref], cwd=ROOT, text=True).strip()
                for key, ref in [('commit', 'HEAD'), ('tree', 'HEAD^{tree}') ]}

    def library(kind):
        return CORE / 'std' / ('owned_deque.vive' if kind == 'deque' else 'owned_vector.vive')

    def provider(kind):
        return ['--core-library', library(kind), '--lake', lake, '--core-query', 'compiled']

    def emit(label, source, entry, kind, strategy):
        path = out / (label + '.vive')
        run(label + '-emit', [ROOT/'surface/vive', 'emit-core-export', source, '--entry', entry,
            '--calls', strategy, *provider(kind), '--output', path])
        run(label + '-admit', [CORE/'.lake/build/bin/vive', 'check', path])
        return path

    def reference(label, path, cases):
        command = [lake, 'env', 'lean', '--run', VECTOR/'Reference.lean', path]
        command += [','.join(map(str, c['inputs'])) + '/' + str(c.get('deny_allocation', -1)) for c in cases]
        return [json.loads(line) for line in run(label, command).stdout.splitlines()]

    def values(expected):
        return dict(status='trap' if expected['status'] == 'trapped' else expected['status'],
                    words=expected.get('words', []))

    def check_reference(actual, cases, vector):
        assert len(actual) == len(cases)
        for result, case in zip(actual, cases):
            assert {k: result[k] for k in ('status', 'words')} == values(case['expected']), (case, result)
            assert result['elements_held'] == 0 and result['fault'] is None, (case, result)
            if vector: assert result['allocation_attempts'] == case['expected']['allocation_attempts']

    def observer(kind, arity, outputs):
        original = (VECTOR/'observer.c').read_text()
        if kind == 'vector': return original
        # Reuse the independent allocator, only adapt the known fixture ABI.
        prefix = original.split('int main(void) {', 1)[0]
        # Adjacent string literals need spaces INSIDE the format between words.
        scan = ' " " '.join('"%" SCNu64' for _ in range(arity)) + ' " %d"'
        arguments = ','.join('input[' + str(i) + ']' for i in range(arity))
        pointers = ','.join('words+' + str(i) for i in range(outputs))
        return prefix + f'''int main(void) {{
    uint64_t input[{arity}];
    while (scanf({scan}, {','.join('&input['+str(i)+']' for i in range(arity))}, &denied)=={arity+1}) {{
        assert(live_blocks==0);
        attempted=successful=released=0;
        uint64_t words[{outputs}];
        for (unsigned i=0;i<{outputs};++i) words[i]=UINT64_C(987654321)+i;
        bool ok=vive_vector({arguments},{pointers});
        if (!ok) for (unsigned i=0;i<{outputs};++i) assert(words[i]==UINT64_C(987654321)+i);
        printf("{{\\"status\\":\\"%s\\",\\"words\\":[",ok?"returned":"trap");
        if (ok) for (unsigned i=0;i<{outputs};++i) printf("%s%" PRIu64,i?",":"",words[i]);
        printf("],\\"live_blocks\\":%u}}\\n",live_blocks);
        assert(live_blocks==0 && successful==released);
    }}
    return 0;
}}
'''

    def native(label, path, cases, kind, outputs, flags, sanitized=False):
        directory = out/label; directory.mkdir()
        (directory/'unit.c').write_text(run(label+'-export',
            [CORE/'.lake/build/bin/nativeC', 'export', path, 'surface_export', 'vive_vector']).stdout)
        (directory/'observer.c').write_text(observer(kind, len(cases[0]['inputs']), outputs))
        binary = directory/'observe'
        run(label+'-cc', [cc, '-std=c11', *flags, '-I', CORE/'runtime', directory/'observer.c', '-o', binary])
        stdin = ''.join(' '.join(map(str, c['inputs']+[c.get('deny_allocation', -1)]))+'\n' for c in cases)
        result = run(label, [binary], stdin=stdin)
        if sanitized: assert not result.stderr, 'Sanitizer execution diagnostics'
        return [json.loads(line) for line in result.stdout.splitlines()]

    def check_native(actual, cases, vector):
        assert len(actual) == len(cases)
        for result, case in zip(actual, cases):
            if vector: assert result == case['expected'], (case, result)
            else:
                assert {k: result[k] for k in ('status', 'words')} == values(case['expected']), (case, result)
                assert result['live_blocks'] == 0

    save()
    try:
        report['source_state_start'] = state()
        run('core-source-identity', ['git', 'diff', '--exit-code', args.core_tools_built_from, '--', '.'])
        report['compiler'] = run('cc-version', [cc, '--version']).stdout.splitlines()[0]
        for case in HOLDOUTS['refusals'] + HOLDOUTS['module_refusals']:
            folder = out/case['id']; folder.mkdir()
            if case in HOLDOUTS['module_refusals']:
                for file in (HERE/'modules').glob('*.vive'): shutil.copy(file, folder/file.name)
                path = folder/Path(case['source']).name; entry = folder/'entry.vive'
            else:
                path = folder/Path(case['source']).name; shutil.copy(HERE/case['source'], path); entry = path
            text = path.read_text(); assert case['old'] in text
            path.write_text(text.replace(case['old'], case['new']))
            result = run(case['id'], [ROOT/'surface/vive', 'check', entry, *provider('vector')], 2)
            diagnostic = json.loads(result.stderr)['diagnostic']
            assert diagnostic['code'] == case['diagnostic'] and not result.stdout
            report['refusals'].append(dict(id=case['id'], diagnostic=diagnostic))
        jobs = [('vector', 'candidate.surface.vive', 'run', VECTOR_CASES['cases'], 4),
                ('identities', 'identities.surface.vive', 'run', HOLDOUTS['identities'], 1),
                ('deque', 'deque.surface.vive', 'run', HOLDOUTS['deque'], 2)]
        jobs += [('modules-'+entry, 'modules/entry.vive', entry, HOLDOUTS['identities'], 1)
                 for entry in HOLDOUTS['module_entries']]
        for kind, file, entry, cases, outputs in jobs:
            for strategy in ('inline', 'shared'):
                label = kind+'-'+strategy
                path = emit(label, HERE/file, entry, kind, strategy)
                actual = reference(label+'-reference', path, cases)
                check_reference(actual, cases, kind == 'vector')
                report['reference'][label] = actual; save()
                for profile, flags in dict(O0=['-O0'], O2=['-O2'], sanitized=[
                        '-O1', '-g', '-fsanitize=address,undefined', '-fno-omit-frame-pointer']).items():
                    name = label+'-'+profile
                    actual = native(name, path, cases, kind, outputs, flags, profile=='sanitized')
                    check_native(actual, cases, kind == 'vector')
                    report['native'][name] = actual; save()
                # Admitted wrong behavior must be rejected by the value oracle.
                mutations = list(VECTOR_CASES['controls']) if kind == 'vector' else (['wrong-end'] if kind=='deque' else [])
                for mutation in mutations:
                    text = path.read_text()
                    if mutation == 'wrong-end':
                        assert 'call deque_pop_front<word>' in text
                        text = text.replace('call deque_pop_front<word>', 'call deque_pop_back<word>')
                        case = cases[0]; wrong_words = [0, 66]
                    else:
                        operation = 'pop' if mutation == 'wrong-pop' else 'push'
                        matches = list(re.finditer(r'call vector_'+operation+r'<word> (\w+) (\w+) -> (\w+) (\w+)', text))
                        assert len(matches) == 1
                        owner, item, ok, err = matches[0].groups()
                        branch = ok if operation == 'pop' else err
                        instruction = ('  set '+item+' 0\n' if operation=='pop' else
                                       '  call vector_clear<word> '+owner+' -> mutation_done mutation_done\nmutation_done:\n')
                        assert text.count(branch+':\n') == 1
                        text = text.replace(branch+':\n', branch+':\n'+instruction)
                        case = next(c for c in cases if c['id']==VECTOR_CASES['controls'][mutation])
                        wrong_words = [0,0,0,1] if operation=='pop' else [2,0,0,0]
                    name = label+'-'+mutation; changed = out/(name+'.vive'); changed.write_text(text)
                    run(name+'-admit', [CORE/'.lake/build/bin/vive', 'check', changed])
                    ref = reference(name+'-reference', changed, [case])[0]
                    actual = native(name+'-native', changed, [case], kind, outputs, ['-O2'])[0]
                    assert ref['words'] == actual['words'] == wrong_words
                    assert ref['words'] != case['expected']['words']
                    assert ref['status'] == actual['status'] == 'returned'
                    assert ref['elements_held'] == 0 and ref['fault'] is None and actual['live_blocks'] == 0
                    if kind == 'vector':
                        assert actual == case['expected'] | dict(words=wrong_words)
                        assert ref['allocation_attempts'] == case['expected']['allocation_attempts']
                    report['controls'].append(dict(id=name, admitted=True, detected=True, reference=ref, native=actual)); save()
                print(label, 'passed', len(cases), 'Reference /', len(cases)*3, 'native', flush=True)
        report['source_state_end'] = state()
        assert report['source_state_start'] == report['source_state_end']
        report.update(status='passed', reference_count=sum(map(len, report['reference'].values())),
            native_count=sum(map(len, report['native'].values())), limits=[
                'Private explicit word instances only; no Surface generics, public owners or borrowed/anchored values.',
                'Finite observed cases, not a compiler or native-refinement proof.',
                'Deque holdouts check values and empty final custody, not fixed allocation counts or exhaustive refusal paths.',
                'No token, runtime timing or deployment-size advantage established.'])
    except Exception as error:
        report.update(status='failed', error=str(error)); raise
    finally: save()


if __name__ == '__main__':
    main()
