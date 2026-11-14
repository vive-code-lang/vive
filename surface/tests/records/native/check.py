"""Frozen plain-record leaf layouts, pointer exports and generated value carriers."""
import argparse
import hashlib
import importlib.util
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
CORE = ROOT / 'core'
STACK = ROOT / 'surface/tests/resources/stack-four'
MAX_WORD = (1 << 64) - 1


def require(value, message):
    if not value:
        raise ValueError(message)


def word(value):
    require(type(value) is int or isinstance(value, str) and re.fullmatch(r'0|[1-9][0-9]*', value), 'require exact canonical integer word')
    result = int(value)
    require(0 <= result <= MAX_WORD, 'word outside uint64')
    return result


def validate_layout(api, entry, layout):
    """Expand logical schemas against independent paths before binding C fields."""
    wanted = layout['entries'][entry]; require(set(api['functions']) == {entry}, 'selected API contains extra entries'); fn = api['functions'][entry]
    require(fn['parameters'] == wanted['parameters'] and fn['result'] == wanted['result'], 'logical entry signature changed')
    require('surface_only' not in fn and 'native_words' in fn, 'plain record entry lacks native word plan')
    records, offsets, seen = api.get('records', {}), api.get('record_words', {}), set()
    def expand(kind, prefix=(), active=()):
        if kind in records:
            require(kind not in active and records[kind] == layout['records'][kind], 'record schema/order/nominal changed')
            seen.add(kind); leaves, fields, position = [], [], 0
            for name, child in records[kind]:
                part = expand(child, (*prefix, name), (*active, kind))
                fields.append([name, position, len(part)]); position += len(part); leaves += part
            require(offsets.get(kind) == fields, 'factored field offset/width changed')
            return leaves
        require(kind in layout['canonical_domains'], 'unknown independent leaf type')
        actual = [0, 1] if kind == 'Bool' else api['domains'][kind]
        require(list(map(word, actual)) == list(map(word, layout['canonical_domains'][kind])), 'leaf domain changed')
        return [(list(prefix), kind)]
    inputs, parameters, start = [], [], 0
    for name, kind in fn['parameters']:
        leaves = expand(kind, (name,)); parameters.append([name, start, len(leaves)])
        start += len(leaves); inputs += leaves
    outputs = expand(fn['result'])
    require([p for p, _ in inputs] == wanted['input_paths'] and [t for _, t in inputs] == wanted['input_types'], 'expanded input paths/types changed')
    require([p for p, _ in outputs] == wanted['result_paths'] and [t for _, t in outputs] == wanted['result_types'], 'expanded result paths/types changed')
    require(set(records) == set(offsets) == seen, 'factored record closure contains missing/extra schemas')
    plan = fn['native_words']; width = len(outputs)
    expected = dict(carrier='word-leaves-v1', parameters=parameters, result_words=width,
        input_formals=['v' + str(width + i) for i in range(len(inputs))], output_formals=['v' + str(i) for i in range(width)])
    require(plan == expected, 'physical formals do not match validated logical word positions')
    return dict(inputs=len(inputs), outputs=width, output_formals=plan['output_formals'], logical=wanted)


def pointer_header(plans):
    lines = ['#include <stdbool.h>', '#include <stdint.h>', '/* Authored test prototypes from independent logical word counts, not a product header. */']
    for entry, plan in plans.items():
        args = ['uint64_t x' + str(i) for i in range(plan['inputs'])]
        args += ['uint64_t *out' + str(i) for i in range(plan['outputs'])]
        lines.append('bool vive_r411_' + entry + '(' + ','.join(args) + ');')
    return '\n'.join(lines) + '\n'


def value_binding(header, symbol, plan):
    text = header.read_text()
    prototype = re.search(r'struct\s+(\w+)\s+' + re.escape(symbol) + r'\s*\(([^;]*)\)\s*;', text)
    require(prototype is not None, 'generated value-root prototype missing')
    tag, args = prototype.groups(); arguments = [a.strip() for a in args.split(',') if a.strip() and a.strip() != 'void']
    require(len(arguments) == plan['inputs'] and all(re.fullmatch(r'uint64_t\s+\w+', a) for a in arguments), 'generated input word arity/type changed')
    body = re.search(r'struct\s+' + re.escape(tag) + r'\s*\{([^}]*)\}\s*;', text, re.S)
    require(body is not None and re.search(r'\bbool\s+ok\s*;', body[1]), 'generated status carrier missing')
    fields = re.findall(r'\buint64_t\s+(\w+)\s*;', body[1])
    require(fields == ['out_' + name for name in plan['output_formals']], 'generated payload fields differ from validated formal positions')
    return dict(symbol=symbol, struct=tag, fields=fields, header=header.name)


def consumer(cases, plans, *, bindings=None, misuses=()):
    includes = ['#include <stdint.h>', '#include <stdbool.h>', '#include <stdio.h>']
    includes += ['#include "' + name + '"' for name in dict.fromkeys(b['header'] for b in bindings.values())] if bindings else ['#include "pointer-contract.h"']
    lines = [*includes, '#define CHECK(x) do {if (!(x)) {fprintf(stderr,"check failed at line %d\\n",__LINE__);return 1;}} while(0)', 'int main(void) {']
    def record(case_id, count):
        fmt = json.dumps(dict(id=case_id))[:-1] + ',"ok":%s,"words":[' + ','.join(['%llu'] * count) + ']}\n'
        return 'printf(' + json.dumps(fmt) + ',ok?"true":"false",' + ','.join('(unsigned long long)words[' + str(i) + ']' for i in range(count)) + ');'
    for case in cases:
        entry = case['entry']; plan = plans[entry]; n = plan['outputs']
        args = [f'UINT64_C({word(v)})' for v in case['flat_inputs']]
        require(len(args) == plan['inputs'], 'manual input word count changed')
        wanted = case['expected']['value_root' if bindings else 'pointer_root']
        require(len(wanted['words']) == n, 'manual result word count changed')
        lines += ['{']
        if bindings:
            bound = bindings[entry]
            lines += ['struct ' + bound['struct'] + ' value=' + bound['symbol'] + '(' + ','.join(args) + ');', 'bool ok=value.ok;',
                      'uint64_t words[]={' + ','.join('value.' + f for f in bound['fields']) + '};']
        else:
            lines += ['uint64_t words[]={' + ','.join('UINT64_C(' + str(987654321 + i) + ')' for i in range(n)) + '};',
                      'bool ok=vive_r411_' + entry + '(' + ','.join([*args, *('&words[' + str(i) + ']' for i in range(n))]) + ');']
        lines += [record(case['id'], n), 'CHECK(ok==' + str(wanted['ok']).lower() + ');']
        lines += [f'CHECK(words[{i}]==UINT64_C({word(value)}));' for i, value in enumerate(wanted['words'])]
        lines += ['}']
    for misuse in misuses:
        args = [f'UINT64_C({word(v)})' for v in misuse['flat_inputs']]
        outputs = ['words', 'NULL'] if misuse['id'] == 'null-second-result' else ['words', 'words']
        lines += ['{', 'uint64_t words[]={UINT64_C(987654321)};',
            'bool ok=vive_r411_project(' + ','.join([*args, *outputs]) + ');', record(misuse['id'], 1),
            'CHECK(!ok && words[0]==UINT64_C(987654321));', '}']
    return '\n'.join([*lines, 'return 0;', '}']) + '\n'


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('output', type=Path); parser.add_argument('--revision', required=True)
    parser.add_argument('--lake', type=Path, required=True); parser.add_argument('--cc', default='cc')
    args = parser.parse_args(); out = args.output.resolve(); out.mkdir(parents=True, exist_ok=False)
    def git(*argv): return subprocess.check_output(['git', *map(str, argv)], cwd=ROOT, text=True).strip()
    head = git('rev-parse', 'HEAD'); require(head == git('rev-parse', args.revision), 'HEAD differs from authorized revision')
    cc, readelf = shutil.which(args.cc), shutil.which('readelf')
    require(cc is not None and args.lake.is_absolute(), 'require compiler and absolute pinned Lake'); cc = str(Path(cc).absolute())
    pins = [('71a1902a1', HERE / n) for n in ('source.vive', 'shapes.vive', 'CASES.json', 'LAYOUT.json', 'CONTRACT.md', 'CONSUMER.md')]
    pins += [('2c793a68c', HERE / n) for n in ('ADOPTION.json', 'MISUSE.json', 'REUSED-CONTROLS.json', 'peer.vive')]
    pins += [('2c793a68c', p) for p in sorted((HERE / 'negative').glob('*.vive'))]
    pins += [('eae1fdc06', HERE / 'informed' / n) for n in ('order.vive', 'CASES.json')]
    pins += [('013c964e1', HERE / n) for n in ('mixed.vive', 'native_records.vive')]
    pins += [('3bb5b8990', STACK / 'check.py')]
    reused = json.loads((HERE / 'REUSED-CONTROLS.json').read_text()); old = ROOT / reused['native_scalar_bytes_controls']['directory']
    pins += [('61835b376', old / (name + ext)) for name in ('scalar', 'boolean', 'bytes', 'words', 'outcome') for ext in ('.vive', '.c')]
    for revision, path in pins:
        require(path.read_bytes() == subprocess.check_output(['git', 'show', f'{revision}:{path.relative_to(ROOT)}'], cwd=ROOT), f'frozen input differs: {path}')
    require((HERE / 'native_records.vive').read_bytes() == (HERE / 'source.vive').read_bytes(), 'corrected mixed dependency copy changed')
    spec = importlib.util.spec_from_file_location('record_receiver_helpers', STACK / 'check.py')
    helper = importlib.util.module_from_spec(spec); spec.loader.exec_module(helper)
    identity, guarded_identity, stat_identity = helper.identity, helper.guarded_identity, helper.stat_identity
    roots, modules, sdk = helper.lean_project_closure()
    adoption = json.loads((HERE / 'ADOPTION.json').read_text()); misuse = json.loads((HERE / 'MISUSE.json').read_text())
    scalar_control = reused['scalar_api_control']; outcome_control = ROOT / misuse['deferred_existing_boundary']['source']
    guarded = [ROOT / p for p in git('ls-files', 'surface/compiler', 'surface/tools').splitlines() if Path(p).suffix in ('.py', '.lean')]
    guarded += [p for _, p in pins] + [v['source'] for v in modules.values()] + list((CORE / 'runtime').glob('*.h'))
    guarded += [Path(__file__), ROOT / 'surface/compiler/entry_layout.py', helper.REFERENCE, CORE / 'lean-toolchain', ROOT / 'surface/vive', ROOT / 'LICENSE', ROOT / 'NOTICE', outcome_control,
                ROOT / scalar_control['source'], ROOT / 'surface/tests/records/public/shapes.vive', ROOT / 'surface/tests/records/public/CASES.json']
    identities = {str(p.relative_to(ROOT)): guarded_identity(p) for p in sorted(set(guarded))}
    require(not git('status', '--porcelain', '--', *identities), 'guarded sources must be committed and clean')
    artifacts = {n: dict(path=str(v['artifact']), **guarded_identity(v['artifact'])) for n, v in modules.items()}
    tools = {n: CORE / '.lake/build/bin' / n for n in ('vive', 'nativeC')}
    tools.update(cc=Path(cc), lake=args.lake, lean=args.lake.parent / 'lean', python=Path(sys.executable).resolve())
    if readelf: tools['readelf'] = Path(readelf)
    tool_ids = {n: dict(path=str(p), **guarded_identity(p)) for n, p in tools.items()}
    original = json.loads((HERE / 'CASES.json').read_text()); layout = json.loads((HERE / 'LAYOUT.json').read_text())
    informed = json.loads((HERE / 'informed/CASES.json').read_text())
    require(len(original['cases']) == 17 and len(layout['entries']) == 8 and len(informed['cases']) == 4, 'frozen cohort counts changed')
    order_layout = dict(canonical_domains={'field_order.N': [2, 17]}, records={'field_order.Odd': [['z', 'field_order.N'], ['a', 'field_order.N']]}, entries={'project': dict(parameters=[['value', 'field_order.Odd']], result='field_order.N', input_paths=informed['input_paths'], input_types=['field_order.' + kind for kind in informed['input_types']], result_paths=[[]], result_types=['field_order.N'])})
    order_cases = [dict(id=r['id'], cohort='informed-post-draft-order', entry='project', flat_inputs=r['inputs'], expected=dict(status='returned' if r['ok'] else 'trap', flat_result=r['words'],
        pointer_root=dict(ok=r['ok'], words=r['words'] if r['ok'] else [987654321]), value_root=dict(ok=r['ok'], words=r['words'] if r['ok'] else [0]))) for r in informed['cases']]
    report = dict(status='running', revision=head, inputs=identities, tools=tool_ids, commands=[], layouts=[], reference=[], pointer=[], value=[], pointer_misuse=[], controls=[], bundles=[], retired_binaries=[],
        freezes=[dict(revision=r, path=str(p.relative_to(ROOT))) for r, p in pins], core_tool_build_provenance='UNKNOWN: exact prebuilt executable hashes; no matching/fresh Core build attestation',
        lean_import_closure=dict(roots=roots, modules={n: dict(source=str(v['source'].relative_to(ROOT)), imports=v['imports']) for n, v in modules.items()}, artifacts_before=artifacts, sdk_import_boundaries=sdk,
            limits='Project source-header inventory only; SDK separately version/tool-hash bounded; no automatic rebuild, cache bundling or source/artifact consistency attestation.'),
        cohorts='17 original independent histories; four separately informed declaration-order/lower-bound controls. Route/optimization repeats and historical scalar consumers are not new record histories.',
        mixed_corrections='Original S_SYNTAX/S_IMPORT receipts retained at /tmp/vive-native-record-mixed-{first,second,corrected}-411.json; root package corrected at013c964e1, no oracle correction.',
        limits='Existing Core uint64 leaf transport only. Pointer prototypes are authored test contracts; value carriers use actual generated headers. No application C record/padding/packed-layout, first-constructor-failure-order, native theorem, size/performance or whole-agent claim.')
    def save():
        (out / 'report.tmp').write_text(json.dumps(report, indent=2) + '\n'); (out / 'report.tmp').replace(out / 'report.json')
    def guard():
        require(git('rev-parse', 'HEAD') == head, 'HEAD changed')
        require(all(stat_identity(ROOT / n) == v['stat'] for n, v in identities.items()), 'input stat changed')
        require(all(stat_identity(tools[n]) == v['stat'] for n, v in tool_ids.items()), 'tool stat changed')
        require(all(stat_identity(modules[n]['artifact']) == v['stat'] for n, v in artifacts.items()), 'Lean artifact stat changed')
    environment = dict(os.environ, PATH=str(args.lake.parent) + os.pathsep + os.environ.get('PATH', ''))
    def run(label, argv, expected=(0,), library=None):
        guard(); argv = list(map(str, argv)); env = dict(environment, LD_LIBRARY_PATH=str(library)) if library else environment
        try: r = subprocess.run(argv, cwd=CORE, env=env, capture_output=True, text=True, timeout=600)
        except subprocess.TimeoutExpired as e:
            report['commands'].append(dict(label=label, argv=argv, outcome='timeout', stdout=repr(e.stdout), stderr=repr(e.stderr))); save(); raise
        report['commands'].append(dict(label=label, argv=argv, cwd=str(CORE), exit=r.returncode, stdout=r.stdout, stderr=r.stderr, library_directory=str(library) if library else None)); save()
        require(r.returncode in expected, f'{label} exited {r.returncode}: {r.stderr}'); guard(); return r
    def api(source, entry): return json.loads(run('api-' + source.stem + '-' + entry, [ROOT / 'surface/vive', 'api', source, '--entry', entry]).stdout)
    def emit(source, entry, calls, path):
        run('emit-' + path.stem, [ROOT / 'surface/vive', 'emit-core-export', source, '--entry', entry, '--export-name', 'record411_' + entry, '--calls', calls, '--output', path])
        run('core-' + path.stem, [tools['vive'], 'check', path]); return path
    def pointer_exports(label, source, entries, calls):
        directory = out / label; directory.mkdir()
        for entry in entries: emit(source, entry, calls, directory / (entry + '.vive'))
        core = directory / 'all.vive'; core.write_text(''.join('import ' + e + '.vive\n' for e in entries))
        run(label + '-core', [tools['vive'], 'check', core]); products = directory / 'exports'
        pairs = [p for e in entries for p in ('record411_' + e, 'vive_r411_' + e)]
        run(label + '-export', [tools['nativeC'], 'export-many', core, products, *pairs])
        report.setdefault('pointer_exports', []).append(dict(label=label, generated_headers=[p.name for p in products.glob('*.h')], prototype_boundary='Bare pointer route: authored reviewed test header, not a generated declaration', files={str(p.relative_to(out)): identity(p) for p in directory.rglob('*') if p.is_file()})); save()
        return directory, products
    def bundle(label, source, entries, calls, opt, apis):
        destination = out / label
        run(label + '-build', [ROOT / 'surface/vive', 'build-lib', source, '--entries', *entries, '--calls', calls, '--opt', opt, '--output', destination])
        manifest = json.loads((destination / 'manifest.json').read_text())
        require(manifest['status'] == 'built-native-library-group' and manifest['calls'] == calls and manifest['optimization'] == opt, 'wrong value bundle mode')
        require([r['entry'] for r in manifest['entries']] == entries and 'provider' not in manifest, 'wrong pure group membership')
        require(set(manifest['files']) == {p.name for p in destination.iterdir()} - {'manifest.json'}, 'bundle inventory mismatch')
        for item in manifest['entries']:
            e = item['entry']; require(item['symbol'] == 'vive_' + e and item['header'] == 'vive_' + e + '.h' and item['api'] == 'vive_' + e + '.api.json' and item['fingerprint'] == apis[e]['fingerprint'], 'value entry/header/API mapping mismatch')
            require(json.loads((destination / item['api']).read_text()) == apis[e], 'bundle selected API changed')
        for name, info in manifest['files'].items(): require(all(identity(destination / name)[k] == info[k] for k in ('bytes', 'sha256')), 'bundle hash mismatch')
        report['bundles'].append(dict(label=label, manifest=manifest, files={p.name: identity(p) for p in destination.iterdir()})); save(); return destination, manifest
    def reference(cases, calls, directory, group):
        for case in cases:
            wanted = dict(inputs=list(map(word, case['flat_inputs'])), ok=case['expected']['status'] == 'returned', words=list(map(word, case['expected']['flat_result'])), fault=None)
            observed = json.loads(run('reference-' + group + '-' + calls + '-' + case['id'], [args.lake, 'env', 'lean', '--run', helper.REFERENCE, directory / (case['entry'] + '.vive'), 'record411_' + case['entry'], ','.join(map(str, wanted['inputs']))]).stdout)
            require(observed == wanted, 'reference differs from frozen scalar leaves/trap')
            report['reference'].append(dict(group=group, calls=calls, id=case['id'], observed=observed, expected=wanted)); save()
    def execute(label, directory, products, cases, plans, form, calls, opt, group, bindings=None, misuses=(), expected=(0,)):
        caller = directory / (label + '.c'); caller.write_text(consumer(cases, plans, bindings=bindings, misuses=misuses)); binary = out / (label + '.bin')
        if bindings:
            argv = [cc, '-std=c11', '-O' + opt, '-I', products, caller, '-L', products, '-lvive', '-Wl,-rpath,' + str(products), '-o', binary]
        else:
            header = directory / 'pointer-contract.h'; header.write_text(pointer_header(plans))
            argv = [cc, '-std=c11', '-O' + opt, '-Werror=incompatible-pointer-types', '-Werror=implicit-function-declaration', '-I', CORE / 'runtime', '-include', header,
                    *(products / ('vive_r411_' + e + '.c') for e in plans), caller, '-o', binary]
        run(label + '-cc', argv); result = run(label + '-consumer', [binary], expected, products if bindings else None)
        if readelf:
            run(label + '-dependencies', [readelf, '-d', binary])
            if bindings: run(label + '-library-dependencies', [readelf, '-d', products / 'libvive.so'])
        rows = [json.loads(line) for line in result.stdout.splitlines()]
        if expected == (0,):
            require(len(rows) == len(cases) + len(misuses), 'consumer did not report every call')
            for case, row in zip(cases, rows):
                wanted = case['expected']['value_root' if bindings else 'pointer_root']
                require(row == dict(id=case['id'], ok=wanted['ok'], words=list(map(word, wanted['words']))), 'native differs from unchanged oracle')
                report[form].append(dict(group=group, calls=calls, optimization=opt, id=case['id'], observed=row))
            for misuse, row in zip(misuses, rows[len(cases):]):
                require(row == dict(id=misuse['id'], ok=False, words=[987654321]), 'pointer misuse partially published')
                report['pointer_misuse'].append(dict(calls=calls, optimization=opt, observed=row, oracle=misuse))
        report.setdefault('consumers', []).append(dict(label=label, prototype_form=form, exit=result.returncode, caller=identity(caller), binary=identity(binary))); save(); return rows
    save()
    try:
        for name in identities:
            p = out / 'captured' / name; p.parent.mkdir(parents=True, exist_ok=True); shutil.copy2(ROOT / name, p)
        run('cc-version', [cc, '--version']); report['lean_sdk_version'] = run('lean-version', [args.lake, 'env', 'lean', '--version']).stdout.strip(); save()
        scalar = run('reused-scalar-api', [ROOT / 'surface/vive', 'api', ROOT / scalar_control['source'], '--entry', scalar_control['entry']]).stdout
        require(scalar == json.dumps(scalar_control['expected_api'], sort_keys=True) + '\n', 'legacy selected scalar API bytes/fingerprint changed')
        report['controls'].append(dict(id='selected-scalar-api', classification='exact historical bytes/fingerprint reuse', stdout=scalar)); save()
        for row in misuse['sources']:
            source = HERE / row['source']
            if 'package' in row:
                directory = out / ('misuse-' + row['id']); directory.mkdir()
                for name, origin in row['package'].items(): shutil.copy2(HERE / origin, directory / name)
                source = directory / 'source.vive'
            commands = ('emit-core', 'run', 'build') if row['id'] == 'standalone-record-json' else ('emit-core-export',)
            for command in commands:
                result = run('source-' + row['id'] + '-' + command, [ROOT / 'surface/vive', command, source, '--entry', row['entry'], '--output', out / ('refused-' + row['id']), *(['--inputs', '[0,0]'] if command != 'emit-core-export' else [])], (2,))
                code = 'S_UNSUPPORTED' if row['id'] == 'standalone-record-json' else row['expected']
                require(json.loads(result.stderr)['diagnostic']['code'] == code and not (out / ('refused-' + row['id'])).exists(), 'Source misuse cause/output changed')
                report['controls'].append(dict(id=row['id'], command=command, exit=result.returncode, diagnostic=code)); save()
        deferred = misuse['deferred_existing_boundary']
        result = run('record-outcome-remains-source-only', [ROOT / 'surface/vive', 'emit-core-export', outcome_control, '--entry', deferred['entry'], '--output', out / 'refused-outcome.vive'], (2,))
        require(json.loads(result.stderr)['diagnostic']['code'] == 'S_ENTRY', 'record outcome boundary widened')
        report['controls'].append(dict(id='record-bearing-outcome', exit=result.returncode, diagnostic='S_ENTRY', remains_source_only=True)); save()
        historical = adoption['adoptions'][0]; old_source = ROOT / historical['source_path']
        require(old_source.read_text() == historical['original_source'], 'historical record adoption Source changed')
        for calls in ('inline', 'shared'):
            for entry in historical['original_row']['functions']:
                emit(old_source, entry, calls, out / ('adopted-' + calls + '-' + entry + '.vive'))
                require('native_words' in api(old_source, entry)['functions'][entry], 'adopted callable lacks explicit word mapping')
        old_bundle = out / 'adopted-old-build-lib'
        run('adopted-old-build-lib', [ROOT / 'surface/vive', 'build-lib', old_source, '--entry', 'make', '--output', old_bundle])
        old_manifest = json.loads((old_bundle / 'manifest.json').read_text())
        require(old_manifest['status'] == 'built-native-library' and old_manifest['header'] == 'vive_entry.h' and old_manifest['symbol'] == 'vive_entry', 'old build-lib adoption did not complete correct transport')
        for name, info in old_manifest['files'].items(): require(all(identity(old_bundle / name)[k] == info[k] for k in ('bytes', 'sha256')), 'adopted bundle identity mismatch')
        report['controls'].append(dict(id='historical-plain-record-adoptions', record=adoption, source_core_only_entries=8, old_build_lib_admitted=True, manifest=old_manifest, no_new_numerical_histories=True)); save()
        all_apis, all_plans = {}, {}
        groups = [('original', HERE / 'source.vive', original['cases'], layout), ('informed-order', HERE / 'informed/order.vive', order_cases, order_layout)]
        for group, source, cases, independent in groups:
            entries = list(independent['entries']); apis = {e: api(source, e) for e in entries}
            plans = {e: validate_layout(apis[e], e, independent) for e in entries}
            all_apis[group], all_plans[group] = apis, plans
            report['layouts'].append(dict(group=group, source=str(source.relative_to(ROOT)), APIs=apis, independent_layout=independent, validated=True)); save()
            for calls in ('inline', 'shared'):
                directory, products = pointer_exports(group + '-pointer-' + calls, source, entries, calls)
                reference(cases, calls, directory, group)
                for opt in ('0', '2'):
                    label = group + '-pointer-' + calls + '-O' + opt
                    execute(label, directory, products, cases, plans, 'pointer', calls, opt, group, misuses=misuse['pointer_caller_misuse'] if group == 'original' else ())
                    label = group + '-value-' + calls + '-O' + opt; destination, manifest = bundle(label, source, entries, calls, opt, apis)
                    bindings = {r['entry']: value_binding(destination / r['header'], r['symbol'], plans[r['entry']]) for r in manifest['entries']}
                    report.setdefault('generated_value_bindings', []).append(dict(label=label, bindings=bindings, logical_mapping_validated_first=True)); save()
                    execute(label, out, destination, cases, plans, 'value', calls, opt, group, bindings=bindings)
        for name, count in [('scalar', 3), ('boolean', 3), ('bytes', 2), ('words', 3), ('outcome', 3)]:
            destination = out / ('reused-' + name); run('reused-build-' + name, [ROOT / 'surface/vive', 'build-lib', old / (name + '.vive'), '--entry', 'run', '--output', destination])
            binary = out / ('reused-' + name + '.bin')
            run('reused-cc-' + name, [cc, '-std=c11', '-O2', '-I', destination, old / (name + '.c'), '-L', destination, '-lvive', '-Wl,-rpath,' + str(destination), '-o', binary])
            run('reused-observe-' + name, [binary], library=destination)
            report['controls'].append(dict(id='historical-' + name, classification='explicit #403 numerical reuse', asserted_calls=count, exit=0)); save()
        mixed = HERE / 'mixed.vive'; mixed_apis = {e: api(mixed, e) for e in ('flip', 'scalar')}
        mixed_plans = {'flip': validate_layout(mixed_apis['flip'], 'flip', layout)}
        scalar_fn = mixed_apis['scalar']['functions']['scalar']
        require(scalar_fn == dict(parameters=[['value', 'shapes.Count']], result='shapes.Count') and 'record_words' not in mixed_apis['scalar'], 'mixed scalar contract widened')
        mixed_plans['scalar'] = dict(inputs=1, outputs=1, output_formals=['v0'])
        scalar_cases = [dict(id='mixed-scalar-17', entry='scalar', flat_inputs=[17], expected=dict(value_root=dict(ok=True, words=[17]))), dict(id='mixed-scalar-18', entry='scalar', flat_inputs=[18], expected=dict(value_root=dict(ok=False, words=[0])))]
        mixed_cases = [next(c for c in original['cases'] if c['id'] == 'pair-upper-true-snapshot'), *scalar_cases]
        destination, manifest = bundle('mixed-reused', mixed, ['flip', 'scalar'], 'inline', '2', mixed_apis)
        bindings = {r['entry']: value_binding(destination / r['header'], r['symbol'], mixed_plans[r['entry']]) for r in manifest['entries']}
        execute('mixed-reused', out, destination, mixed_cases, mixed_plans, 'value', 'inline', '2', 'informed-mixed-reuse', bindings=bindings)
        mutation = out / 'wrong-nested-child'; mutation.mkdir(); shutil.copy2(HERE / 'shapes.vive', mutation / 'shapes.vive')
        text = (HERE / 'source.vive').read_text(); require(text.count('return value.right;') == 1, 'nested child selector drift')
        source = mutation / 'source.vive'; source.write_text(text.replace('return value.right;', 'return value.left;', 1))
        mutated_api = api(source, 'project'); require(mutated_api == all_apis['original']['project'], 'wrong-child control changed only metadata instead of behavior')
        plan = validate_layout(mutated_api, 'project', layout); directory, products = pointer_exports('wrong-nested-pointer', source, ['project'], 'inline')
        case = next(c for c in original['cases'] if c['id'] == 'project-right-child')
        rows = execute('wrong-nested-pointer', directory, products, [case], {'project': plan}, 'pointer', 'inline', '2', 'mutation', expected=(1,))
        require(len(rows) == 1 and rows[0]['ok'] and rows[0]['words'] != list(map(word, case['expected']['flat_result'])), 'unchanged native oracle failed to detect admitted nested-child fault')
        modeled = json.loads(run('wrong-nested-reference', [args.lake, 'env', 'lean', '--run', helper.REFERENCE, directory / 'project.vive', 'record411_project', ','.join(map(str, case['flat_inputs']))]).stdout)
        require(modeled['ok'] and modeled['words'] != list(map(word, case['expected']['flat_result'])), 'reference failed to detect wrong nested child')
        report['controls'].append(dict(id='admitted-wrong-nested-child', unchanged_api=True, source_core_admitted=True, original_oracle=case, native=rows, native_assertion_exit=1, reference=modeled, no_expected_rewrite=True)); save()
        for group, expected_ref, expected_native in [('original', 34, 68), ('informed-order', 8, 16)]:
            require(sum(r['group'] == group for r in report['reference']) == expected_ref, 'incomplete Reference cohort')
            require(all(sum(r['group'] == group for r in report[form]) == expected_native for form in ('pointer', 'value')), 'incomplete native form cohort')
        require(len(report['pointer_misuse']) == 8, 'incomplete separate pointer misuse observations')
        guard(); report.update(status='passed', original_histories=17, original_reference=34, original_pointer_native=68, original_value_native=68,
            informed_order_histories=4, informed_order_reference=8, informed_order_pointer_native=16, informed_order_value_native=16,
            separate_pointer_misuse_observations=8, historical_library_assertions_reused=14, mixed_reused_calls=3, admitted_mutation_controls=1)
    except BaseException as error:
        report.update(status='failed', error=repr(error)); raise
    finally:
        prior_pass, closing_error = report['status'] == 'passed', None
        try:
            final_inputs = {n: guarded_identity(ROOT / n) for n in identities}; final_tools = {n: guarded_identity(p) for n, p in tools.items()}; final_lean = {n: guarded_identity(v['artifact']) for n, v in modules.items()}
            report['final_inputs'] = final_inputs; report['final_tools'] = final_tools; report['lean_import_closure']['artifacts_after'] = final_lean
            require(final_inputs == identities, 'input bytes/stat changed')
            require(all(v == {k: w for k, w in tool_ids[n].items() if k != 'path'} for n, v in final_tools.items()), 'tool bytes/stat changed')
            require(all(v == {k: w for k, w in artifacts[n].items() if k != 'path'} for n, v in final_lean.items()), 'Lean artifact bytes/stat changed')
        except BaseException as error: closing_error = error; report.update(status='failed', final_guard_error=repr(error))
        for path in sorted(out.rglob('*')):
            if path.is_file() and not path.is_symlink():
                with path.open('rb') as stream: elf = stream.read(4) == b'\x7fELF'
                if elf: report['retired_binaries'].append(dict(path=str(path.relative_to(out)), **identity(path))); path.unlink()
        report['retired_logical_bytes'] = sum(r['bytes'] for r in report['retired_binaries']); report['retired_allocated_bytes'] = sum(r['allocated_bytes'] for r in report['retired_binaries']); save()
        if prior_pass and closing_error is not None: raise closing_error
    print('PASS:17 original record histories plus separate informed/reused controls; pointer and generated value carriers; wrong nested child detected')
    return 0


if __name__ == '__main__':
    try: code = main()
    except BaseException as error:
        code = error.code if isinstance(error, SystemExit) and isinstance(error.code, int) else 130 if isinstance(error, KeyboardInterrupt) else 1
        if len(sys.argv) > 1 and not sys.argv[1].startswith('-') and Path(sys.argv[1]).is_dir(): (Path(sys.argv[1]) / 'exit-code.txt').write_text(str(code) + '\n')
        raise
    else:
        (Path(sys.argv[1]) / 'exit-code.txt').write_text(str(code) + '\n'); sys.exit(code)
