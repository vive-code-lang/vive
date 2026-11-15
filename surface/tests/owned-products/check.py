"""Replay two frozen internal Core-generation controls; no Source-owned syntax grant."""
import argparse
import importlib.util
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
CORE = ROOT / 'core'
sys.path.insert(0, str(ROOT))
from surface.compiler.core_calls import CoreLibrary
from surface.compiler.frontend import Checked
from surface.compiler.owned_product_core import plan_for_product
from surface.compiler.owned_products import check_product
from surface.tools.provider_snapshot import decode


def require(value, message):
    if not value:
        raise ValueError(message)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('output', type=Path); parser.add_argument('--lake', type=Path, required=True)
    parser.add_argument('--revision'); parser.add_argument('--cc', default='cc')
    args = parser.parse_args(); out = args.output.absolute(); out.mkdir(parents=True, exist_ok=False)
    report = dict(status='running', commands=[], retired=[], reference=[], native=[], fault_reference=[],
                  classification='Two frozen internal generated-Core controls, not Source wrapper admission',
                  limits='No new Source syntax/default, owner IDs, allocation/native-free counts, performance or theorem claim; old163-word controls are not additive histories.')
    owned = []
    def git(*argv): return subprocess.check_output(['git', *map(str, argv)], cwd=ROOT, text=True).strip()
    def save(): (out / 'report.json').write_text(json.dumps(report, indent=2) + '\n')
    exit_code = 1
    try:
        head = git('rev-parse', 'HEAD')
        require(args.revision is None or head == git('rev-parse', args.revision), 'HEAD differs from revision')
        require(args.lake.is_absolute() and args.lake.is_file(), 'require absolute Lake')
        cc = shutil.which(args.cc); require(cc is not None, 'C compiler missing')
        helper_path = ROOT / 'surface/tests/resources/stack-four/check.py'
        spec = importlib.util.spec_from_file_location('owned_guard', helper_path)
        helper = importlib.util.module_from_spec(spec); spec.loader.exec_module(helper)
        identity, guarded, stat = helper.identity, helper.guarded_identity, helper.stat_identity
        for name in ('CASES.json', 'caller.vive'):
            path = HERE / name
            require(path.read_bytes() == subprocess.check_output(['git', 'show', f'1b3c7a9a0:{path.relative_to(ROOT)}'], cwd=ROOT), 'frozen fixture differs: ' + name)
        prototype = ROOT / 'surface/compiler/owned_product_core.py'
        original = subprocess.check_output(['git', 'show', '16c39a49d:surface/experiments/owned_product_core.py'], cwd=ROOT)
        require(prototype.read_bytes().startswith(original) and
                prototype.read_bytes()[len(original):].startswith(b'\n\ndef plan_for_product('),
                'reviewed physical worker implementation changed')
        packet = json.loads((HERE / 'CASES.json').read_text()); rows = packet['cases']
        require(len(rows) == 2, 'frozen cohort changed')
        reader = out / 'Reference.lean'; text = helper.REFERENCE.read_text()
        old = '("fault", toJson result.fault)]))'
        require(text.count(old) == 1, 'review Reference reader change')
        reader.write_text(text.replace(old, '("fault", toJson result.fault), ("reference_elements_held", toJson result.elementsHeld)]))'))
        roots, modules, sdk = helper.lean_project_closure()
        paths = [ROOT / p for p in git('ls-files', 'surface/compiler', 'surface/tools', 'surface/experiments').splitlines() if Path(p).suffix in ('.py', '.lean')]
        paths += [HERE / n for n in ('check.py', 'caller.vive', 'CASES.json')]
        paths += [ROOT / 'surface/tests/records/field-resources/source.vive', helper_path, helper.REFERENCE, CORE / 'lean-toolchain']
        paths += [v['source'] for v in modules.values()] + list((CORE / 'runtime').glob('*.h'))
        require(not git('status', '--porcelain', '--untracked-files=no', '--', 'core', *paths), 'guarded sources must be clean')
        inputs = {str(p): guarded(p) for p in sorted(set(paths))}; inputs[str(reader)] = guarded(reader)
        artifacts = {n: guarded(v['artifact']) for n, v in modules.items()}
        tools = {n: CORE / '.lake/build/bin' / n for n in ('vive', 'nativeC', 'declarations')}
        tools.update(lake=args.lake, lean=args.lake.parent / 'lean', cc=Path(cc), python=Path(sys.executable).resolve())
        before = {n: dict(path=str(p), **guarded(p)) for n, p in tools.items()}
        report.update(revision=head, core_tree=git('rev-parse', 'HEAD:core'), inputs=inputs, tools_before=before,
                      build_provenance='UNKNOWN: prebuilt executable hashes; no automatic build',
                      lean_closure=dict(roots=roots, modules={n: dict(source=str(v['source']), imports=v['imports']) for n, v in modules.items()}, artifacts_before=artifacts, sdk_boundaries=sdk),
                      fixture_pin='1b3c7a9a0', prototype_pin='16c39a49d (unchanged prefix; descriptor adapter at producing revision)', packet=packet)
        snapshot = None
        def guard():
            require(git('rev-parse', 'HEAD') == head, 'HEAD changed')
            require(not git('status', '--porcelain', '--untracked-files=no', '--', 'core'), 'Core sources changed')
            require(all(stat(Path(n)) == v['stat'] for n, v in inputs.items()), 'input changed')
            require(all(stat(tools[n]) == v['stat'] for n, v in before.items()), 'tool changed')
            require(all(stat(modules[n]['artifact']) == v['stat'] for n, v in artifacts.items()), 'Lean dependency changed')
            if snapshot is not None: snapshot.check_bytes()
        env = dict(os.environ, LC_ALL='C', PATH=str(args.lake.parent) + os.pathsep + os.environ.get('PATH', ''))
        def run(label, argv, expected=0):
            guard(); process = subprocess.run(list(map(str, argv)), cwd=CORE, env=env, text=True, capture_output=True, timeout=300)
            report['commands'].append(dict(label=label, argv=list(map(str, argv)), exit=process.returncode, stdout=process.stdout, stderr=process.stderr)); save()
            require(process.returncode == expected, f'{label}: unexpected exit {process.returncode}'); guard()
            return process.stdout
        provider = CORE / 'std/owned_vector.vive'
        snapshot = decode(provider, json.loads(run('provider-before', [tools['declarations'], '--snapshot', provider])))
        report['provider'] = dict(entry=snapshot.entry, revision=snapshot.revision, sources=snapshot.sources, interface=snapshot.interface)
        for name, _ in snapshot.sources: inputs[name] = guarded(Path(name))
        checked = Checked((ROOT / 'surface/tests/records/field-resources/source.vive').read_text(), CoreLibrary(provider, snapshot.interface))
        product = check_product(checked, 'Bundle', core_name=packet['product'],
                                owner_field='data', owner_nominal='Numbers',
                                metadata=[('first', 'Wide'), ('second', 'Wide')])
        plan = plan_for_product(product)
        report['semantic_product'] = dict(module=product.module, name=product.name,
            logical_fields=product.logical_fields, physical_fields=product.core_fields,
            metadata=[dict(name=f.name, kind=f.kind, bounds=f.bounds) for f in product.metadata],
            limits='Descriptor-to-Core projection only; no Source constructor or runtime metadata guard grant')
        require(plan.terminal_procedure == packet['terminal'] and list(plan.source_singletons) == packet['source_terminal_singletons'], 'checked plan differs from frozen contract')
        caller = (HERE / 'caller.vive').read_text(); marker = '# OWNED_PRODUCT_DEFINITIONS'
        require(caller.count(marker) == 1, 'definition marker changed')
        caller = caller.replace(caller.splitlines()[0], 'import ' + os.path.relpath(provider, out), 1)
        generated = caller.replace(marker, plan.render()); selected = 'pack box child s0 s1'
        require(generated.count(selected) == 1, 'fault selector changed')
        api = None
        for fault in (False, True):
            name = 'metadata-swap' if fault else 'generated'; source = out / (name + '.vive')
            source.write_text(generated.replace(selected, 'pack box child s1 s0') if fault else generated)
            inputs[str(source)] = guarded(source)
            run(name + '-admission', [tools['vive'], 'check', source])
            current = json.loads(run(name + '-api', [tools['declarations'], source]))
            if fault: require(current == api, 'fault changed public interface')
            else: api = current
            observed = [json.loads(line) for line in run(name + '-reference', [args.lake, 'env', 'lean', '--run', reader, source, 'probe', *[str(r['input']) for r in rows]]).splitlines()]
            require(len(observed) == len(rows), 'Reference row count changed')
            for row, actual in zip(rows, observed):
                require(actual['inputs'] == [row['input']] and actual['ok'] and actual['fault'] is None and actual['reference_elements_held'] == packet['reference_elements_held'], 'Reference status/heap differs')
                require((actual['words'] != [row['expected_word']]) if fault else (actual['words'] == [row['expected_word']]), 'unchanged Reference oracle did not discriminate')
            report['fault_reference' if fault else 'reference'] = observed
            unit = out / (name + '.c'); unit.write_text(run(name + '-export', [tools['nativeC'], 'export', source, 'probe', 'vive_owned_generated']))
            consumer = out / (name + '-consumer.c')
            consumer.write_text('#include <stdio.h>\n#include "' + unit.name + '"\nint main(void){uint64_t a=987654321,b=987654322;bool x=vive_owned_generated(0,&a),y=vive_owned_generated(7,&b);printf("%llu %llu\\n",(unsigned long long)a,(unsigned long long)b);return !(x&&y&&a==38&&b==108);}\n')
            for opt in (('O2',) if fault else ('O0', 'O2')):
                binary = out / (name + '-' + opt + '.bin'); owned.append(binary)
                run(name + '-cc-' + opt, [cc, '-std=c11', '-' + opt, '-Werror=implicit-function-declaration', '-Werror=incompatible-pointer-types', '-I', CORE / 'runtime', consumer, '-o', binary])
                output = run(name + '-native-' + opt, [binary], 1 if fault else 0)
                report['native'].append(dict(fault=fault, opt=opt, stdout=output, binary=identity(binary)))
        bad = out / 'no-drop.vive'; bad.write_text(packet['static']['source'])
        refused = run('no-implicit-wrapper-drop', [tools['vive'], 'check', bad], 1)
        require('no implicit disposer' in report['commands'][-1]['stderr'], 'wrong static refusal')
        after = decode(provider, json.loads(run('provider-after', [tools['declarations'], '--snapshot', provider])))
        require(after.revision == snapshot.revision and after.sources == snapshot.sources and after.interface == snapshot.interface, 'provider changed')
        guard(); report.update(inputs_after={n: identity(Path(n)) for n in inputs}, tools_after={n: identity(p) for n, p in tools.items()}, lean_artifacts_after={n: identity(v['artifact']) for n, v in modules.items()})
        require(all(report['tools_after'][n]['sha256'] == before[n]['sha256'] for n in tools), 'tool bytes changed')
        require(all(report['inputs_after'][n]['sha256'] == v['sha256'] for n, v in inputs.items()), 'source bytes changed')
        require(all(report['lean_artifacts_after'][n]['sha256'] == artifacts[n]['sha256'] for n in modules), 'compiled dependency bytes changed')
        report.update(status='passed', observations=dict(original_reference=2, original_native=4, fault_reference=2, fault_native=2, static_refusals=1)); exit_code = 0
    except Exception as error:
        report.update(status='failed', failure=str(error))
    finally:
        for path in owned:
            if not path.is_file(): continue
            with path.open('rb') as stream: elf = stream.read(4) == b'\x7fELF'
            if elf:
                row = dict(path=str(path), **identity(path)); path.unlink(); report['retired'].append(row)
        save(); (out / 'actual.exit').write_text(str(exit_code) + '\n')
    print('Two original owned-product Core controls: ' + report['status'])
    return exit_code


if __name__ == '__main__':
    raise SystemExit(main())
