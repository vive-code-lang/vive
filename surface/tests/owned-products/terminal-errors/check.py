"""Four frozen generated-Core terminal controls; no Source wrapper admission."""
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
sys.path.insert(0, str(ROOT))
from surface.compiler.core_calls import CoreLibrary
from surface.compiler.frontend import Checked
from surface.compiler.owned_products import check_product
from surface.experiments.owned_product_core import plan_for_product
from surface.tools.provider_snapshot import decode


def require(value, message):
    if not value: raise ValueError(message)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('output', type=Path); parser.add_argument('--revision', required=True)
    parser.add_argument('--lake', type=Path, required=True); parser.add_argument('--cc', default='cc')
    args = parser.parse_args(); out = args.output.resolve(); out.mkdir(parents=True, exist_ok=False)
    report = dict(status='running', commands=[], observations={}, retired=[], classification='Four new frozen internal Core controls; three separately admitted faults', limits='No Source wrapper syntax, retained-error, allocation/native-free, timing or theorem claim; original two controls and old163-word controls are not additive histories.')
    owned = []; exit_code = 1
    def git(*args): return subprocess.check_output(['git', *map(str, args)], cwd=ROOT, text=True).strip()
    def save(): (out / 'report.json').write_text(json.dumps(report, indent=2) + '\n')
    try:
        head = git('rev-parse', 'HEAD'); require(head == git('rev-parse', args.revision), 'HEAD differs from revision')
        cc = shutil.which(args.cc); require(cc and args.lake.is_absolute() and args.lake.is_file(), 'require cc and absolute Lake')
        helper_path = ROOT / 'surface/tests/resources/stack-four/check.py'
        spec = importlib.util.spec_from_file_location('terminal_guard', helper_path)
        helper = importlib.util.module_from_spec(spec); spec.loader.exec_module(helper)
        identity, guarded, stat = helper.identity, helper.guarded_identity, helper.stat_identity
        for name in ('provider.vive', 'caller.vive', 'CASES.json', 'README.md'):
            file = HERE / name
            require(file.read_bytes() == subprocess.check_output(['git', 'show', f'ef5a21d84:{file.relative_to(ROOT)}'], cwd=ROOT), 'frozen packet differs: ' + name)
        packet = json.loads((HERE / 'CASES.json').read_text()); rows = packet['cases']; require(len(rows) == 4, 'frozen cohort differs')
        reader = out / 'Reference.lean'; text = helper.REFERENCE.read_text(); old = '("fault", toJson result.fault)]))'
        require(text.count(old) == 1, 'review maintained reader change')
        reader.write_text(text.replace(old, '("fault", toJson result.fault), ("reference_elements_held", toJson result.elementsHeld)]))'))
        roots, modules, sdk = helper.lean_project_closure()
        paths = [ROOT / p for p in git('ls-files', 'surface/compiler', 'surface/tools', 'surface/experiments').splitlines() if Path(p).suffix in ('.py', '.lean')]
        paths += list(HERE.glob('*')); paths += [helper_path, helper.REFERENCE, CORE / 'lean-toolchain']
        paths += [v['source'] for v in modules.values()] + list((CORE / 'runtime').glob('*.h'))
        require(not git('status', '--porcelain', '--untracked-files=no', '--', 'core', *paths), 'guarded sources must be clean')
        inputs = {str(p): guarded(p) for p in sorted(set(paths)) if p.is_file()}; inputs[str(reader)] = guarded(reader)
        artifacts = {n: guarded(v['artifact']) for n, v in modules.items()}
        tools = {n: CORE / '.lake/build/bin' / n for n in ('vive', 'nativeC', 'declarations')}
        tools.update(lake=args.lake, lean=args.lake.parent / 'lean', cc=Path(cc), python=Path(sys.executable).resolve())
        before = {n: dict(path=str(p), **guarded(p)) for n, p in tools.items()}; snapshots = []
        report.update(revision=head, core_tree=git('rev-parse', 'HEAD:core'), inputs=inputs, tools_before=before, packet=packet, fixture_pin='ef5a21d84', build_provenance='UNKNOWN prebuilt executable association; no automatic build', lean_closure=dict(roots=roots, modules={n: dict(source=str(v['source']), imports=v['imports']) for n, v in modules.items()}, artifacts_before=artifacts, sdk_boundaries=sdk))
        def guard():
            require(git('rev-parse', 'HEAD') == head, 'HEAD changed')
            require(not git('status', '--porcelain', '--untracked-files=no', '--', 'core'), 'Core sources changed')
            require(all(stat(Path(n)) == v['stat'] for n, v in inputs.items()), 'input changed')
            require(all(stat(tools[n]) == v['stat'] for n, v in before.items()), 'tool changed')
            require(all(stat(modules[n]['artifact']) == v['stat'] for n, v in artifacts.items()), 'Lean artifact changed')
            for snapshot in snapshots: snapshot.check_bytes()
        env = dict(os.environ, LC_ALL='C', PATH=str(args.lake.parent) + os.pathsep + os.environ.get('PATH', ''))
        def run(label, argv, expected=0):
            guard(); result = subprocess.run(list(map(str, argv)), cwd=CORE, env=env, text=True, capture_output=True, timeout=300)
            report['commands'].append(dict(label=label, argv=list(map(str, argv)), exit=result.returncode, stdout=result.stdout, stderr=result.stderr)); save()
            require(result.returncode == expected, f'{label}: unexpected exit {result.returncode}'); guard()
            return result.stdout
        def capture(label, path):
            snapshot = decode(path, json.loads(run(label, [tools['declarations'], '--snapshot', path])))
            snapshots.append(snapshot)
            for name, _ in snapshot.sources: inputs[name] = guarded(Path(name))
            return snapshot
        original = capture('original-provider-before', HERE / 'provider.vive')
        staged_provider = out / 'provider.vive'; provider_text = (HERE / 'provider.vive').read_text()
        first = provider_text.splitlines()[0]; require(first.startswith('import '), 'provider import selector changed')
        destination = (HERE / first.removeprefix('import ')).resolve(strict=True)
        staged_provider.write_text(provider_text.replace(first, 'import ' + os.path.relpath(destination, out), 1))
        staged = capture('staged-provider-before', staged_provider)
        expected_closure = dict(original.sources); del expected_closure[original.entry]
        expected_closure[str(staged_provider)] = staged_provider.read_text()
        require(dict(staged.sources) == expected_closure, 'relocated provider closure differs')
        report['providers_before'] = [dict(entry=s.entry, revision=s.revision, sources=s.sources, interface=s.interface) for s in snapshots]
        checked = Checked((HERE / 'binding.vive').read_text(), CoreLibrary(staged_provider, staged.interface))
        product = check_product(checked, 'Bundle', core_name=packet['product'], owner_field='data', owner_nominal='Numbers', metadata=[('first', 'Meta'), ('second', 'Meta')])
        plan = plan_for_product(product)
        require(plan.terminal_procedure == packet['terminal'] and list(plan.source_singletons) == packet['source_terminal_singletons'], 'selected terminal differs')
        report['semantic_product'] = dict(logical=product.logical_fields, physical=product.core_fields, metadata=[dict(name=f.name, kind=f.kind, bounds=f.bounds) for f in product.metadata])
        caller = (HERE / 'caller.vive').read_text(); require(caller.count(packet['marker']) == 1, 'caller marker changed')
        original_code = caller.replace(packet['marker'], plan.render())
        mutations = [('original', None, None), ('always-ok-finish', 'refused:\n  return err', 'refused:\n  return ok'), ('always-err-finish', 'done:\n  return ok', 'done:\n  return err'), ('metadata-swap', 'pack box child s0 s1', 'pack box child s1 s0')]
        api = None
        for name, old, new in mutations:
            fault = old is not None
            if fault: require(original_code.count(old) == 1, 'mutation selector not unique: ' + name)
            source = out / (name + '.vive'); source.write_text(original_code.replace(old, new) if fault else original_code); inputs[str(source)] = guarded(source)
            run(name + '-admission', [tools['vive'], 'check', source])
            current = json.loads(run(name + '-api', [tools['declarations'], source]))
            if fault: require(current == api, 'mutant changed public interface')
            else: api = current
            actuals = [json.loads(line) for line in run(name + '-reference', [args.lake, 'env', 'lean', '--run', reader, source, packet['entry'], *[','.join(map(str, row['inputs'])) for row in rows]]).splitlines()]
            require(len(actuals) == len(rows), 'Reference row count differs')
            matches = []
            for row, actual in zip(rows, actuals):
                require(actual['inputs'] == row['inputs'] and actual['ok'] == row['expected']['ok'] and actual['fault'] is None and actual['reference_elements_held'] == row['expected']['reference_elements_held'], 'Reference status/heap differs')
                matches.append(actual['words'] == row['expected']['words'])
            require(not all(matches) if fault else all(matches), 'unchanged Reference oracle failed to discriminate')
            report['observations'][name] = dict(reference=actuals, reference_matches=matches, native=[])
            unit = out / (name + '.c'); unit.write_text(run(name + '-export', [tools['nativeC'], 'export', source, packet['entry'], 'vive_owned_terminal']))
            values = ','.join('{' + ','.join(map(str, row['inputs'])) + '}' for row in rows); wants = ','.join(str(row['expected']['words'][0]) for row in rows)
            consumer = out / (name + '-consumer.c')
            consumer.write_text('#include <stdio.h>\n#include "' + unit.name + '"\nint main(void){uint64_t in[4][2]={' + values + '},want[4]={' + wants + '};int bad=0;for(int i=0;i<4;i++){uint64_t value=987654321+i;bool ok=vive_owned_terminal(in[i][0],in[i][1],&value);printf("%d %llu\\n",ok,(unsigned long long)value);bad|=!ok||value!=want[i];}return bad;}\n')
            for opt in (('O2',) if fault else ('O0', 'O2')):
                binary = out / (name + '-' + opt + '.bin'); owned.append(binary)
                run(name + '-cc-' + opt, [cc, '-std=c11', '-' + opt, '-Werror=implicit-function-declaration', '-Werror=incompatible-pointer-types', '-I', CORE / 'runtime', consumer, '-o', binary])
                output = run(name + '-native-' + opt, [binary], 1 if fault else 0)
                observed = [line.split() for line in output.splitlines()]
                require(len(observed) == 4 and all(len(line) == 2 and line[0] == '1' for line in observed), 'native status/row count differs')
                native_matches = [int(line[1]) == row['expected']['words'][0] for line, row in zip(observed, rows)]
                require(not all(native_matches) if fault else all(native_matches), 'unchanged native oracle failed to discriminate')
                report['observations'][name]['native'].append(dict(opt=opt, rows=observed, matches=native_matches, binary=identity(binary)))
        for i, snapshot in enumerate(snapshots[:]):
            current = decode(snapshot.requested, json.loads(run('provider-after-' + str(i), [tools['declarations'], '--snapshot', snapshot.requested])))
            require(current.revision == snapshot.revision and current.sources == snapshot.sources and current.interface == snapshot.interface, 'provider changed')
        guard(); report.update(inputs_after={n: identity(Path(n)) for n in inputs}, tools_after={n: identity(p) for n, p in tools.items()}, lean_artifacts_after={n: identity(v['artifact']) for n, v in modules.items()})
        require(all(report['inputs_after'][n]['sha256'] == v['sha256'] for n, v in inputs.items()), 'source bytes changed')
        require(all(report['tools_after'][n]['sha256'] == v['sha256'] for n, v in before.items()), 'tool bytes changed')
        require(all(report['lean_artifacts_after'][n]['sha256'] == v['sha256'] for n, v in artifacts.items()), 'Lean bytes changed')
        report.update(status='passed', counts=dict(new_reference=4, new_native=8, fault_reference=12, fault_native=12)); exit_code = 0
    except Exception as error:
        report.update(status='failed', failure=str(error))
    finally:
        for path in owned:
            if not path.is_file(): continue
            with path.open('rb') as stream: elf = stream.read(4) == b'\x7fELF'
            if elf:
                row = dict(path=str(path), **identity(path)); path.unlink(); report['retired'].append(row)
        save(); (out / 'actual.exit').write_text(str(exit_code) + '\n')
    print('Four new owned-product terminal controls: ' + report['status']); return exit_code


if __name__ == '__main__':
    raise SystemExit(main())
