"""Inspect real checked collection declarations and concrete Core instances."""
import argparse
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
CORE = ROOT / 'core'
sys.path.insert(0, str(ROOT / 'surface/tests'))
from propagation.transport import caller


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--lake', required=True)
    parser.add_argument('--core-tools-built-from', required=True)
    parser.add_argument('--artifacts', type=Path, required=True)
    args = parser.parse_args()
    out = args.artifacts.resolve(); out.mkdir(parents=True, exist_ok=False)
    lake = Path(shutil.which(args.lake) or args.lake).resolve()
    env = dict(os.environ, PATH=str(lake.parent) + os.pathsep + os.environ['PATH'])
    corpus = json.loads((HERE / 'cases.json').read_text())['cases']
    expected = [dict(inputs=c['inputs'], ok=True, words=c['expected']['words'], fault=None) for c in corpus]
    report = dict(status='running', source=subprocess.check_output(['git', 'rev-parse', 'HEAD'], cwd=ROOT, text=True).strip(),
                  core_tools=args.core_tools_built_from, freeze='1d55d248', interfaces={}, groups={}, refusals=[], commands=[])

    def save():
        temp = out / 'result.tmp'; temp.write_text(json.dumps(report, indent=2) + '\n')
        temp.replace(out / 'result.json')

    def run(label, argv, code=0):
        result = subprocess.run(list(map(str, argv)), cwd=CORE, env=env, capture_output=True, text=True, timeout=180)
        (out / (label + '.stdout')).write_text(result.stdout)
        (out / (label + '.stderr')).write_text(result.stderr)
        report['commands'].append(dict(label=label, argv=list(map(str, argv)), exit_code=result.returncode,
                                      stdout_bytes=len(result.stdout.encode()), stderr=result.stderr))
        assert result.returncode == code, (label, result.returncode, result.stderr[-2000:])
        return result

    def observations(result):
        return [json.loads(line) for line in result.stdout.splitlines()]

    save()
    try:
        run('source-identity', ['git', 'diff', '--exit-code', args.core_tools_built_from, '--', '.'])
        for collection, prefix, push, pop, private in (
            ('vector', 'vector', 'vector_push', 'vector_pop', 'vector_room'),
            ('deque', 'deque', 'deque_push_back', 'deque_pop_back', 'deque_grow'),
        ):
            library = CORE / f'std/owned_{collection}.vive'
            interface = json.loads(run(collection + '-query', [ROOT / 'surface/vive', 'core-api', library,
                                   '--lake', lake, '--core-query', 'compiled']).stdout)
            report['interfaces'][collection] = interface
            procs = {p['name']: p for p in interface['procedures']}
            assert private not in procs
            parameter = dict(kind='parameter', name='T')
            owner = (dict(kind='buffer', element=parameter) if collection == 'vector' else
                     dict(kind='nominal', name='Deque', arguments=[parameter]))
            if collection == 'vector':
                assert interface['nominals'] == []
                assert procs['vector_order_at']['orderParams'] == ['T']
                assert procs['vector_release_empty']['formals'][0]['err'] is True
                assert procs['vector_get']['formals'][-1]['loanFrom'] == 'vec'
            else:
                nominal = next(n for n in interface['nominals'] if n['name'] == 'Deque')
                assert nominal['params'] == ['T'] and not nominal['constructible'] and not nominal['hostOwned']
                assert nominal['anchor'] is None and nominal.get('pairedRoots') is None
                assert next(n for n in interface['nominals'] if n['name'] == 'DequeIter')['anchor'] == owner
            for name, occupancy in ((prefix + '_init', (False, True, False)),
                                    (push, (True, True, True)), (pop, (True, True, True)),
                                    (prefix + '_drop', (True, False, False))):
                proc = procs[name]
                assert proc['params'] == ['T'] and proc['keyParams'] == proc['orderParams'] == []
                formal = proc['formals'][0]
                assert formal['ty'] == owner and tuple(formal[k] for k in ('entry', 'ok', 'err')) == occupancy
                assert all(formal.get(k) is None for k in ('loanFrom', 'loanFromAny', 'pairedFrom'))
            item = procs[push]['formals'][1]
            assert item['ty'] == parameter and tuple(item[k] for k in ('entry', 'ok', 'err')) == (True, False, True)

            source = HERE / (collection + '.vive')
            run(collection + '-admit', [CORE / '.lake/build/bin/vive', 'check', source])
            values = [','.join(map(str, c['inputs'])) for c in corpus]
            actual = observations(run(collection + '-reference', [lake, 'env', 'lean', '--run',
                                  ROOT / 'surface/tests/results/Reference.lean', source, 'roundtrip', *values]))
            assert actual == expected
            group = report['groups'][collection] = dict(reference=actual, native={})
            c = out / (collection + '.c'); host = out / (collection + '-host.c')
            c.write_text(run(collection + '-export', [CORE / '.lake/build/bin/nativeC', 'export', source, 'roundtrip', 'vive_outcome']).stdout)
            host.write_text(caller(2, 1))
            for cc in ('clang', 'gcc'):
                compiler = '/usr/sbin/' + cc
                for profile, flags in (('O2', ['-O2']), ('sanitized', ['-O1', '-g', '-fno-pie', '-no-pie',
                                      '-fsanitize=address,undefined', '-fno-sanitize-recover=all'])):
                    label = collection + '-' + cc + '-' + profile
                    binary = out / (label + '.bin')
                    run(label + '-compile', [compiler, '-std=c11', *flags, '-I', CORE / 'runtime', c, host, '-o', binary])
                    result = run(label, [binary, *values]); assert not result.stderr
                    actual = observations(result); assert actual == expected
                    group['native'][cc + '-' + profile] = actual

            text = source.read_text().replace(f'../../../../core/std/owned_{collection}.vive', os.path.relpath(library, out))
            for kind, changed, diagnostic in (
                ('wrong-owner', text.replace('values:buffer<word>' if collection == 'vector' else 'values:Deque<word>',
                                            'values:slots<word>' if collection == 'vector' else 'values:buffer<word>'),
                 'expected buffer<word>, found slots<word>' if collection == 'vector' else 'expected Deque<word>, found buffer<word>'),
                ('private-target', text.replace(push + '<word> values item', private + '<word> values'), 'private'),
            ):
                assert changed != text
                path = out / (collection + '-' + kind + '.vive'); path.write_text(changed)
                result = run(collection + '-' + kind, [CORE / '.lake/build/bin/vive', 'check', path], 1)
                assert diagnostic.lower() in result.stderr.lower(), result.stderr
                report['refusals'].append(dict(id=collection + '-' + kind, diagnostic=result.stderr))
            save()
        report.update(status='passed', reference_count=8, native_count=32)
    except BaseException as error:
        report.update(status='failed', error=repr(error)); raise
    finally:
        save()
    print('PASS: two checked interfaces, 8 Reference/32 native observations, four Core refusals')


if __name__ == '__main__':
    main()
