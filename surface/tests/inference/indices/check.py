"""Two frozen inference-index histories: four Reference and eight value calls."""
import argparse
import importlib.util
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
CORE = ROOT / 'core'
STACK = ROOT / 'surface/tests/resources/stack-four/check.py'
RECORD = ROOT / 'surface/tests/records/native/check.py'


def require(value, message):
    if not value:
        raise ValueError(message)


def load(name, path):
    spec = importlib.util.spec_from_file_location(name, path)
    module = importlib.util.module_from_spec(spec); spec.loader.exec_module(module)
    return module


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('output', type=Path); parser.add_argument('--revision', required=True)
    parser.add_argument('--lake', type=Path, required=True); parser.add_argument('--cc', default='cc')
    parser.add_argument('--source-evidence', type=Path, default=Path('/tmp/vive-inference-index-dev-423'))
    args = parser.parse_args(); out = args.output.resolve(); out.mkdir(parents=True, exist_ok=False)
    def git(*argv): return subprocess.check_output(['git', *map(str, argv)], cwd=ROOT, text=True).strip()
    head = git('rev-parse', 'HEAD'); require(head == git('rev-parse', args.revision), 'HEAD differs from authorized revision')
    require(git('merge-base', '--is-ancestor', 'd0a140338', head) == '', 'missing selected implementation')
    cc = shutil.which(args.cc); require(cc is not None and args.lake.is_absolute(), 'require C compiler and absolute pinned Lake')
    pins = [('3111065e4', HERE / n) for n in ('chain.vive', 'diamond.vive', 'CASES.json', 'CONTRACT.md')]
    pins += [('3bb5b8990', STACK), ('948344a7d', RECORD), ('d0a140338', ROOT / 'surface/compiler/inference.py')]
    for revision, path in pins:
        require(path.read_bytes() == subprocess.check_output(['git', 'show', f'{revision}:{path.relative_to(ROOT)}'], cwd=ROOT), f'frozen bytes differ: {path}')
    helper, reuse = load('index_guard_helpers', STACK), load('index_value_helpers', RECORD)
    identity, guarded_identity, stat_identity = helper.identity, helper.guarded_identity, helper.stat_identity
    inventory = out / 'inventory-reader.lean'; inventory.write_text('import Vive.Core.Run\nimport Vive.Compiler.Load\nimport Vive.Core.Declarations\n')
    roots, modules, sdk = helper.lean_project_closure(reader=inventory)
    require(len(modules) == 161, 'actual project import closure changed; review deliberately')
    guarded = [ROOT / p for p in git('ls-files', 'surface/compiler', 'surface/tools').splitlines() if Path(p).suffix in ('.py', '.lean')]
    guarded += [p for _, p in pins] + [v['source'] for v in modules.values()] + list((CORE / 'runtime').glob('*.h'))
    guarded += [Path(__file__), HERE / 'README.md', helper.REFERENCE, CORE / 'tools/declarations.lean', CORE / 'lean-toolchain', ROOT / 'surface/vive', ROOT / 'LICENSE', ROOT / 'NOTICE']
    identities = {str(p.relative_to(ROOT)): guarded_identity(p) for p in sorted(set(guarded))}
    require(not git('status', '--porcelain', '--', *identities), 'guarded inputs must be committed and clean')
    artifacts = {n: dict(path=str(v['artifact']), **guarded_identity(v['artifact'])) for n, v in modules.items()}
    tools = {n: CORE / '.lake/build/bin' / n for n in ('vive', 'nativeC')}
    tools.update(cc=Path(cc).absolute(), lake=args.lake, lean=args.lake.parent / 'lean', python=Path(sys.executable).resolve())
    tool_ids = {n: dict(path=str(p), **guarded_identity(p)) for n, p in tools.items()}
    evidence = {n: args.source_evidence.resolve() / n for n in ('baseline.json', 'candidate.json', 'observe.py')}
    evidence_ids = {n: guarded_identity(p) for n, p in evidence.items()}
    cases = json.loads((HERE / 'CASES.json').read_text())['cases']
    require([(c['id'], c['input_words'], c['output_words']) for c in cases] == [('late-chain-seven', [7], [7]), ('late-diamond-seven', [7], [14])], 'two frozen literal histories changed')
    report = dict(status='running', revision=head, inputs=identities, tools=tool_ids, commands=[], reference=[], value=[], products=[], retired_binaries=[],
        freezes=[dict(revision=r, path=str(p.relative_to(ROOT))) for r, p in pins],
        core_tool_build_provenance='UNKNOWN: exact prebuilt executable hashes; no matching/fresh Core build attestation or automatic build',
        lean_import_closure=dict(roots=roots, modules={n: dict(source=str(v['source'].relative_to(ROOT)), imports=v['imports']) for n, v in modules.items()}, artifacts_before=artifacts, sdk_import_boundaries=sdk,
            limits='Actual161 project source-header closure; source/artifact consistency is not attested. SDK is separately tool/version bounded.'),
        source_work_evidence=dict(files=evidence_ids, classification='Separate pre-native baseline/candidate instrumentation, not additional native histories; recorded candidate revision predates implementation commit'),
        cohorts='2 original histories,4 Reference,8 generated-value-header native observations; inline/shared and O0/O2 reuse literal oracles',
        limits='Pure scalar public entries with private record/outcome inference. No pointer, mutation, historical runtime replay, performance, size, whole-agent or native theorem claim.')
    def save():
        (out / 'report.tmp').write_text(json.dumps(report, indent=2) + '\n'); (out / 'report.tmp').replace(out / 'report.json')
    def guard():
        require(git('rev-parse', 'HEAD') == head, 'HEAD changed')
        require(all(stat_identity(ROOT / n) == v['stat'] for n, v in identities.items()), 'input stat changed')
        require(all(stat_identity(tools[n]) == v['stat'] for n, v in tool_ids.items()), 'tool stat changed')
        require(all(stat_identity(modules[n]['artifact']) == v['stat'] for n, v in artifacts.items()), 'compiled import stat changed')
        require(all(stat_identity(evidence[n]) == v['stat'] for n, v in evidence_ids.items()), 'Source evidence stat changed')
    environment = dict(os.environ, PATH=str(args.lake.parent) + os.pathsep + os.environ.get('PATH', ''))
    def run(label, argv):
        guard(); argv = list(map(str, argv))
        try: result = subprocess.run(argv, cwd=CORE, env=environment, capture_output=True, text=True, timeout=600)
        except subprocess.TimeoutExpired as error:
            report['commands'].append(dict(label=label, argv=argv, outcome='timeout', stdout=repr(error.stdout), stderr=repr(error.stderr))); save(); raise
        report['commands'].append(dict(label=label, argv=argv, cwd=str(CORE), exit=result.returncode, stdout=result.stdout, stderr=result.stderr)); save()
        require(result.returncode == 0, f'{label} exited {result.returncode}: {result.stderr}'); guard(); return result
    save()
    try:
        for name in identities:
            destination = out / 'captured' / name; destination.parent.mkdir(parents=True, exist_ok=True); shutil.copy2(ROOT / name, destination)
        for name, path in evidence.items():
            destination = out / 'source-evidence' / name; destination.parent.mkdir(exist_ok=True); shutil.copy2(path, destination)
        old = out / 'source-evidence' / 'inference-baseline.py'
        old.write_bytes(subprocess.check_output(['git', 'show', '3111065e4:surface/compiler/inference.py'], cwd=ROOT))
        report['source_work_evidence']['old_inference'] = dict(revision='3111065e4', path='surface/compiler/inference.py', identity=identity(old))
        baseline, candidate = [json.loads(evidence[n].read_text()) for n in ('baseline.json', 'candidate.json')]
        for case, before, after in zip(cases, baseline['reports'], candidate['reports']):
            require(before['id'] == after['id'] == case['id'], 'Source evidence cohort/order changed')
            require(after['inferred_contracts'] == {r['function']: r['type'] for r in case['inferred_private_inputs']}, 'inferred Source contracts differ from manual packet')
            require(all(before[k] == after[k] for k in ('api', 'products', 'inferred_contracts')), 'Source contracts/API/Core/maps changed')
            for row, builds in ((before, 6), (after, 1)):
                require(len(row['invocation_observations']) == 1 and row['invocation_observations'][0]['rounds'] == 3 and row['invocation_observations'][0]['record_dictionary_builds'] == builds, 'separate Source instrumentation differs')
            require(before['invocation_observations'][0]['rounds_contracts'] == after['invocation_observations'][0]['rounds_contracts'], 'per-round Source contracts differ')
        require(len(baseline['reports']) == len(candidate['reports']) == 2, 'Source evidence row count changed')
        run('cc-version', [tools['cc'], '--version']); report['lean_sdk_version'] = run('lean-version', [args.lake, 'env', 'lean', '--version']).stdout.strip()
        for case in cases:
            for calls in ('inline', 'shared'):
                label = case['id'] + '-' + calls; directory = out / label; directory.mkdir(); core = directory / 'entry.vive'
                run(label + '-emit', [ROOT / 'surface/vive', 'emit-core-export', HERE / case['source'], '--entry', case['entry'], '--export-name', 'index423_run', '--calls', calls, '--output', core])
                run(label + '-core', [tools['vive'], 'check', core])
                wanted = dict(inputs=case['input_words'], ok=True, words=case['output_words'], fault=None)
                observed = json.loads(run(label + '-reference', [args.lake, 'env', 'lean', '--run', helper.REFERENCE, core, 'index423_run', ','.join(map(str, case['input_words']))]).stdout)
                require(json.dumps(observed, sort_keys=True) == json.dumps(wanted, sort_keys=True), 'Reference differs from frozen literal words'); report['reference'].append(dict(id=case['id'], calls=calls, observed=observed)); save()
                products = directory / 'value'
                run(label + '-export', [tools['nativeC'], 'export-many', core, products, 'index423_run', 'vive_i423_run', '--value-root', 'vive_i423_run'])
                plans = {'run': dict(inputs=1, outputs=1, output_formals=['v0'])}
                binding = reuse.value_binding(products / 'vive_i423_run.h', 'vive_i423_run', plans['run'])
                physical = dict(id=case['id'], entry='run', flat_inputs=case['input_words'], expected=dict(value_root=dict(ok=True, words=case['output_words'])))
                caller = products / 'consumer.c'; caller.write_text(reuse.consumer([physical], plans, bindings={'run': binding}))
                report['products'].append(dict(label=label, binding=binding, files={str(p.relative_to(out)): identity(p) for p in directory.rglob('*') if p.is_file()})); save()
                for opt in ('0', '2'):
                    binary = out / (label + '-O' + opt + '.bin')
                    run(label + '-O' + opt + '-cc', [tools['cc'], '-std=c11', '-O' + opt, '-Werror=incompatible-pointer-types', '-Werror=implicit-function-declaration', '-I', CORE / 'runtime', '-I', products, products / 'vive_i423_run.c', caller, '-o', binary])
                    rows = [json.loads(line) for line in run(label + '-O' + opt + '-consumer', [binary]).stdout.splitlines()]
                    require(json.dumps(rows, sort_keys=True) == json.dumps([dict(id=case['id'], ok=True, words=case['output_words'])], sort_keys=True), 'native differs from literal oracle')
                    report['value'].append(dict(id=case['id'], calls=calls, optimization=opt, observed=rows[0], binary=identity(binary))); save()
        require(len(report['reference']) == 4 and len(report['value']) == 8, 'incomplete finite cohort'); guard(); report.update(status='passed', original_histories=2)
    except BaseException as error:
        report.update(status='failed', error=repr(error)); raise
    finally:
        prior_pass, closing_error = report['status'] == 'passed', None
        try:
            final_inputs = {n: guarded_identity(ROOT / n) for n in identities}; final_tools = {n: guarded_identity(p) for n, p in tools.items()}; final_artifacts = {n: guarded_identity(v['artifact']) for n, v in modules.items()}
            report.update(final_inputs=final_inputs, final_tools=final_tools); report['lean_import_closure']['artifacts_after'] = final_artifacts
            require(final_inputs == identities, 'input bytes/stat changed')
            require(all(v == {k: w for k, w in tool_ids[n].items() if k != 'path'} for n, v in final_tools.items()), 'tool bytes/stat changed')
            require(all(v == {k: w for k, w in artifacts[n].items() if k != 'path'} for n, v in final_artifacts.items()), 'compiled import bytes/stat changed')
            require(all(guarded_identity(evidence[n]) == v for n, v in evidence_ids.items()), 'Source evidence bytes/stat changed'); guard()
        except BaseException as error: closing_error = error; report.update(status='failed', final_guard_error=repr(error))
        for path in sorted(out.rglob('*')):
            if path.is_file() and not path.is_symlink():
                with path.open('rb') as stream: elf = stream.read(4) == b'\x7fELF'
                if elf: report['retired_binaries'].append(dict(path=str(path.relative_to(out)), **identity(path))); path.unlink()
        report['retired_allocated_bytes'] = sum(r['allocated_bytes'] for r in report['retired_binaries']); save()
        if prior_pass and closing_error is not None: raise closing_error
    print('PASS:2 inference-index histories,4 Reference,8 generated-value-header native observations')
    return 0


if __name__ == '__main__':
    try: code = main()
    except BaseException as error:
        code = error.code if isinstance(error, SystemExit) and isinstance(error.code, int) else 130 if isinstance(error, KeyboardInterrupt) else 1
        if len(sys.argv) > 1 and not sys.argv[1].startswith('-') and Path(sys.argv[1]).is_dir(): (Path(sys.argv[1]) / 'exit-code.txt').write_text(str(code) + '\n')
        raise
    else:
        (Path(sys.argv[1]) / 'exit-code.txt').write_text(str(code) + '\n'); sys.exit(code)
