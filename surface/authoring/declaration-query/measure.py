"""Compare complete Surface declaration workflows; retain failures and cold cost."""
import argparse
import io
import json
import os
from pathlib import Path
import statistics
import subprocess
import sys
import tarfile
import time

ROOT = Path(__file__).resolve().parents[3]
HERE = Path(__file__).resolve().parent
VECTOR = Path('surface/tests/collections/vector')


def git(*args):
    return subprocess.check_output(['git', *args], cwd=ROOT, text=True).strip()


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--lake', type=Path, required=True)
    parser.add_argument('--artifacts', type=Path, required=True)
    parser.add_argument('--report', type=Path, required=True)
    args = parser.parse_args()
    lake = args.lake.absolute()
    artifacts = args.artifacts.resolve()
    artifacts.mkdir(parents=True, exist_ok=False)
    args.report.parent.mkdir(parents=True, exist_ok=True)
    assert not git('status', '--porcelain'), 'measure committed, clean source'
    revision = git('rev-parse', 'HEAD')
    report = dict(status='running', revision=revision, protocol_freeze='b931107c',
                  toolchain=subprocess.check_output([lake, '--version'], text=True).strip(),
                  python=sys.version, machine=os.uname().machine, warm=[], cold=[], controls=[],
                  rss_scope='GNU time maximum resident set of a process, not simultaneous tree sum',
                  cold_scope='empty Lake build cache; existing toolchain and warm OS pages allowed')

    def save():
        args.report.write_text(json.dumps(report, indent=2) + '\n')

    def normalized(text, root, directory):
        return text.replace(str(directory), '$ARTIFACTS').replace(str(root), '$VIVE_ROOT')

    def invoke(root, mode, label, arguments, directory, expected=0):
        directory.mkdir(parents=True, exist_ok=True)
        trace = directory / (label + '.stages.json')
        usage = directory / (label + '.usage')
        command = ['/usr/bin/time', '-f', '%e %U %S %M', '-o', str(usage),
                   sys.executable, str(root / HERE.relative_to(ROOT) / 'child.py'),
                   mode, str(trace), *map(str, arguments), '--lake', str(lake)]
        start = time.perf_counter()
        run = subprocess.run(command, cwd=root, capture_output=True, text=True, timeout=900)
        elapsed = time.perf_counter() - start
        (directory / (label + '.stdout')).write_text(run.stdout)
        (directory / (label + '.stderr')).write_text(run.stderr)
        timing = usage.read_text().splitlines()[-1].split()
        record = dict(label=label, mode=mode, command=command, exit_code=run.returncode,
                      wall_seconds=elapsed, user_seconds=float(timing[1]),
                      system_seconds=float(timing[2]), max_process_rss_kib=int(timing[3]),
                      stdout=normalized(run.stdout, root, directory),
                      stderr=normalized(run.stderr, root, directory),
                      stages=json.loads(trace.read_text()))
        # Save raw observations even if an expectation fails below.
        (directory / (label + '.observation.json')).write_text(json.dumps(record, indent=2) + '\n')
        assert run.returncode == expected, (label, run.returncode, run.stderr)
        assert len(record['stages']) == 2, (label, record['stages'])
        expected_build = 'declarations' if mode == 'compiled' else 'Vive.Values.Declarations'
        assert record['stages'][0]['command'][-1] == expected_build
        return record

    def workflow(root, mode, label):
        directory = root / '.local/declaration-workflows' / label
        assert not directory.exists(), directory
        source = root / VECTOR / 'program.vive'
        library = root / VECTOR / 'library.vive'
        jobs = [('public', ['core-api', library]),
                ('lexical', ['core-api', library, '--within']),
                ('check', ['check', source, '--core-library', library]),
                ('api', ['api', source, '--core-library', library])]
        for strategy in ('inline', 'shared'):
            jobs.append((strategy, ['emit-core-export', source, '--entry', 'run',
                                   '--core-library', library, '--calls', strategy,
                                   '--output', directory / (strategy + '.vive')]))
        rows = [invoke(root, mode, name, argv, directory) for name, argv in jobs]
        generated = {strategy: (directory / (strategy + '.vive')).read_text()
                     for strategy in ('inline', 'shared')}
        return dict(mode=mode, label=label, commands=rows, generated=generated,
                    wall_seconds=sum(r['wall_seconds'] for r in rows),
                    user_seconds=sum(r['user_seconds'] for r in rows),
                    system_seconds=sum(r['system_seconds'] for r in rows))

    def equivalent(left, right):
        assert left['generated'] == right['generated'], 'emitted Core changed'
        for a, b in zip(left['commands'], right['commands'], strict=True):
            assert all(a[k] == b[k] for k in ('label', 'exit_code', 'stdout', 'stderr')), (a, b)

    def cache_size(root):
        cache = root / 'core/.lake'
        binary = cache / 'build/bin/declarations'
        files = [p for p in cache.rglob('*') if p.is_file()]
        return dict(logical_bytes=sum(p.stat().st_size for p in files), files=len(files),
                    executable_bytes=binary.stat().st_size if binary.exists() else 0)

    save()
    try:
        report['existing_cache_before'] = cache_size(ROOT)
        assert report['existing_cache_before']['executable_bytes'] == 0, 'first build was already done'
        report['first_compiled_workflow'] = workflow(ROOT, 'compiled', 'first-compiled-' + artifacts.name)
        report['existing_cache_after'] = cache_size(ROOT)
        save()
        for index in range(8):
            order = ['interpreted', 'compiled'] if index % 2 == 0 else ['compiled', 'interpreted']
            pair = {mode: workflow(ROOT, mode, f'{artifacts.name}-warm-{index}-{mode}') for mode in order}
            equivalent(pair['interpreted'], pair['compiled'])
            pair['order'] = order
            report['warm'].append(pair)
            save()
        archive = subprocess.check_output(['git', 'archive', revision, 'core', 'surface'], cwd=ROOT)
        for mode in ('interpreted', 'compiled'):
            copy = artifacts / ('empty-' + mode)
            copy.mkdir()
            with tarfile.open(fileobj=io.BytesIO(archive)) as tar:
                tar.extractall(copy, filter='data')
            assert not (copy / 'core/.lake').exists()
            result = workflow(copy, mode, 'cold')
            result['cache'] = cache_size(copy)
            report['cold'].append(result)
            save()
        equivalent(*report['cold'])
        # Independent declaration edits: public/lexical scope, freshness and refusal.
        source = artifacts / 'edited.vive'
        original = ('import storage\nproc visible in value:word ok value err -\n  return ok\nend\n'
                    'private proc hidden in value:word ok value err -\n  return ok\nend\n')
        for edit, text in [('original', original), ('promoted', original.replace('private proc', 'proc')),
                           ('invalid', original.replace('return ok', 'not_an_instruction', 1))]:
            source.write_text(text)
            for within in (False, True):
                outputs = []
                for mode in ('interpreted', 'compiled'):
                    argv = ['core-api', source, *(['--within'] if within else [])]
                    row = invoke(ROOT, mode, f'{edit}-{within}-{mode}', argv,
                                 artifacts / 'controls', 3 if edit == 'invalid' else 0)
                    if edit != 'invalid':
                        data = json.loads(row['stdout'])
                        names = {p['name'] for p in data['procedures']}
                        assert names == ({'visible', 'hidden'} if within or edit == 'promoted' else {'visible'})
                    outputs.append(row)
                    report['controls'].append(row)
                    save()
                assert all(outputs[0][k] == outputs[1][k] for k in ('exit_code', 'stdout', 'stderr'))
        assert git('rev-parse', 'HEAD') == revision and not git('status', '--porcelain')
        ratios = [p['compiled']['wall_seconds'] / p['interpreted']['wall_seconds'] for p in report['warm']]
        report['summary'] = dict(warm_compiled_over_interpreted=ratios,
                                median_ratio=statistics.median(ratios), range=[min(ratios), max(ratios)],
                                cold_compiled_over_interpreted=report['cold'][1]['wall_seconds'] / report['cold'][0]['wall_seconds'])
        report['status'] = 'passed'
    except BaseException as error:
        report['status'] = 'failed'
        report['error'] = repr(error)
        raise
    finally:
        save()


if __name__ == '__main__':
    main()
