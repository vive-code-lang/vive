"""Frozen counted four-owner receiver: explicit409 or compact --scopes410."""
import argparse
import hashlib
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
STACK = HERE.parent / 'stack-four'
REFERENCE = ROOT / 'surface/tests/results/Reference.lean'
PIN408 = '3bb5b8990'

# The frozen packets describe earlier admission boundaries. Composed ownership
# (9122a659b, d9dfe115f) admits these quota/placement neighbors as Source only.
CURRENT_ADOPTIONS = {
    'fifth-counted-owner': 'S_RESOURCE',
    'acquire-in-active-loop': 'S_RESOURCE',
    'explicit-instance-two-owners': 'S_RESOURCE',
    'fifth-count-scope-owner': 'S_SCOPE',
    'marked-acquisition-inside-count': 'S_SCOPE',
    'mixed-marked-unmarked-preserved': 'S_RESOURCE',
    'N02-second-acquisition-before-first-release': 'S_RESOURCE',
}
CUSTODY_REFUSALS = {
    'consume-before-continue': 'loop control must preserve entry owner custody',
    'consume-before-break': 'loop control must preserve entry owner custody',
    'consume-before-backedge': 'loop back edge must preserve entry owner custody',
    'outer-first-inside-count': 'consume the innermost live owner first',
}


def require(value, message):
    if not value:
        raise ValueError(message)


def imported(name, path):
    spec = importlib.util.spec_from_file_location(name, path)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('output', type=Path)
    parser.add_argument('--revision', required=True)
    parser.add_argument('--lake', type=Path, required=True)
    parser.add_argument('--cc', default='cc')
    parser.add_argument('--scopes', action='store_true', help='qualify frozen compact marked-count410 Source with12 reused+1 additive histories')
    parser.add_argument('--propagation', action='store_true', help='with --scopes, qualify the informed post-freeze complete-assignment propagation variant')
    args = parser.parse_args()
    if args.propagation and not args.scopes:
        parser.error('--propagation requires --scopes')
    scopes = HERE / 'scopes'
    propagation = scopes / 'propagation'
    source_path = propagation / 'program.vive' if args.propagation else scopes / 'program.vive' if args.scopes else HERE / 'program.vive'
    out = args.output.resolve(); out.mkdir(parents=True, exist_ok=False)
    def git(*argv):
        return subprocess.check_output(['git', *map(str, argv)], cwd=ROOT, text=True).strip()
    head = git('rev-parse', 'HEAD')
    require(head == git('rev-parse', args.revision), 'HEAD differs from authorized revision')
    cc, readelf = shutil.which(args.cc), shutil.which('readelf')
    require(cc is not None and args.lake.is_absolute(), 'require C compiler and absolute pinned Lake')
    cc = str(Path(cc).absolute())
    freezes = [('1b40c7981', HERE / name) for name in ('program.vive', 'CASES.json', 'CONTRACT.md')]
    freezes += [('d41bb48d9', HERE / name) for name in ('ADOPTION.json', 'NEGATIVES.json', 'PRESERVED-BOUNDARIES.json', 'adopted-count-two.vive', 'adopted-r1-count-two.vive', 'controls/explicit-reader-original.vive')]
    freezes += [('d41bb48d9', p) for p in sorted((HERE / 'negative').glob('*.vive'))]
    freezes += [(PIN408, STACK / name) for name in ('model.py', 'observer.c', 'PROVIDERS.h', 'CALLER.h', 'library.vive', 'PROVIDER.json')]
    freezes += [('ea5b0d87a', STACK / 'check.py'), ('624058c81', REFERENCE)]
    sequential = ROOT / 'surface/tests/collections/counted/sequential'
    r1 = ROOT / 'surface/tests/resources/count-iteration/rejections/cases.json'
    freezes += [(PIN408, sequential / name) for name in ('CASES.json', 'source.vive', 'alpha.vive', 'beta.vive')]
    freezes += [(PIN408, r1), ('188b50db0', STACK / 'negative/count-two-owners.vive')]
    if args.scopes:
        freezes += [('11b21466f', scopes / name) for name in ('program.vive', 'REUSED-CASES.json', 'ADDITIVE-CASES.json', 'explicit-409.vive', 'DELTA.md')]
        freezes += [('49539c1be', scopes / name) for name in ('PACKET.json', 'COUNTS.json', 'count_authored.py')]
        freezes += [('49539c1be', path) for path in sorted((scopes / 'negative').glob('*.vive'))]
        freezes += [('b83b7c615', scopes / 'ADOPTION.json')]
    if args.propagation:
        freezes += [('b83b7c615', propagation / name) for name in ('program.vive', 'DELTA.md', 'COUNTS.json', 'count_authored.py', 'explicit-409.vive', 'primary-410.vive')]
    for revision, path in freezes:
        require(path.read_bytes() == subprocess.check_output(['git', 'show', f'{revision}:{path.relative_to(ROOT)}'], cwd=ROOT), f'frozen input differs: {path}')
    helper = imported('count_four_stack_helpers', STACK / 'check.py')
    model = imported('count_four_provider_model', STACK / 'model.py')
    identity, guarded_identity, stat_identity = helper.identity, helper.guarded_identity, helper.stat_identity
    lean_roots, lean_modules, sdk_imports = helper.lean_project_closure(reader=REFERENCE, core=CORE)
    native_dependencies = helper.lean_native_dependencies(lean_modules, core=CORE)
    # Record native binaries without bundling them in captured source inputs.
    native_artifacts = {str(p.relative_to(ROOT)): guarded_identity(p)
                        for p in native_dependencies if '.lake' in p.relative_to(CORE).parts}
    negatives = json.loads((HERE / 'NEGATIVES.json').read_text())['cases']
    boundaries = json.loads((HERE / 'PRESERVED-BOUNDARIES.json').read_text())
    adoption = json.loads((HERE / 'ADOPTION.json').read_text())
    cases = json.loads((HERE / 'CASES.json').read_text())
    selected = cases['cases']; sentinels = cases['trap_sentinels']
    require(len(selected) == 12 and len(negatives) == 7, 'require frozen12 histories and7 refusals')
    additive_ids = set()
    if args.scopes:
        require((scopes / 'REUSED-CASES.json').read_bytes() == (HERE / 'CASES.json').read_bytes(), 'reused409 cases must remain byte-exact')
        require((scopes / 'explicit-409.vive').read_bytes() == (HERE / 'program.vive').read_bytes(), 'explicit409 Source control changed')
        additive = json.loads((scopes / 'ADDITIVE-CASES.json').read_text())['cases']
        require(len(additive) == 1 and additive[0]['inputs'] == [3, 0] and additive[0]['expected']['words'] == [0, 51], 'require separate frozen Count3 additive history')
        additive_ids = {case['id'] for case in additive}
        require(not additive_ids & {case['id'] for case in selected}, 'additive history must remain separate from reused cases')
        selected = [*selected, *additive]
    if args.propagation:
        require((propagation / 'primary-410.vive').read_bytes() == (scopes / 'program.vive').read_bytes(), 'informed variant primary comparison Source changed')
        require((propagation / 'explicit-409.vive').read_bytes() == (HERE / 'program.vive').read_bytes(), 'informed variant explicit comparison Source changed')
    providers = {ROOT / row['provider'] for row in negatives}
    providers |= {ROOT / boundaries['explicit_control']['provider'], ROOT / boundaries['opaque_imported_refusal']['provider'], ROOT / adoption['additional_historical_adoptions'][0]['original_case']['provider']['path']}
    guarded = [ROOT / p for p in git('ls-files', 'surface/compiler', 'surface/tools').splitlines() if Path(p).suffix in ('.py', '.lean')]
    guarded += [p for _, p in freezes] + list(providers) + list((CORE / 'runtime').glob('*.h'))
    guarded += [row['source'] for row in lean_modules.values()]
    guarded += [p for p in native_dependencies if str(p.relative_to(ROOT)) not in native_artifacts]
    guarded += [Path(__file__), HERE / 'shim.c', HERE / 'CALLER.h', CORE / 'lean-toolchain', ROOT / 'surface/vive', ROOT / 'LICENSE', ROOT / 'NOTICE']
    identities = {str(p.relative_to(ROOT)): guarded_identity(p) for p in sorted(set(guarded))}
    require(not git('status', '--porcelain', '--', *identities), 'guarded sources must be committed and clean')
    lean_artifacts = {name: dict(path=str(row['artifact']), **guarded_identity(row['artifact'])) for name, row in lean_modules.items()}
    tools = {n: CORE / '.lake/build/bin' / n for n in ('surfaceCompiler', 'vive', 'nativeC', 'declarations')}
    tools.update(cc=Path(cc), lake=args.lake, lean=args.lake.parent / 'lean', python=Path(sys.executable).resolve())
    if readelf: tools['readelf'] = Path(readelf)
    tool_ids = {name: dict(path=str(path), **guarded_identity(path)) for name, path in tools.items()}
    report = dict(status='running', mode='informed-propagation-count-scopes-410' if args.propagation else 'compact-count-scopes-410' if args.scopes else 'explicit-count-four-409',
        main_source=str(source_path.relative_to(ROOT)), revision=head, inputs=identities, tools=tool_ids, commands=[], providers=[], provider_models=[], reference=[], native=[], admission=[], controls=[], retired_binaries=[],
        freezes=[dict(revision=r, path=str(p.relative_to(ROOT))) for r, p in freezes],
        core_tool_build_provenance='UNKNOWN: prebuilt executable hashes; no matching/fresh Core build claim',
        lean_import_closure=dict(roots=lean_roots, modules={n: dict(source=str(v['source'].relative_to(ROOT)), imports=v['imports']) for n, v in lean_modules.items()}, artifacts_before=lean_artifacts, native_artifacts_before=native_artifacts, sdk_import_boundaries=sdk_imports,
            limits='Selected reader source-header imports and local native inputs; no artifact/source consistency attestation. Standard SDK is a separate version/tool-hash boundary. No automatic rebuild or cache bundling.'),
        baseline='Original cap1 second-acquisition refusal retained at /tmp/vive-count-owner-baseline-409.json.',
        cohorts='12 new frozen manual counted histories; inline/shared24 Reference and O0/O2 native48 are repeated route checks, not new histories. Adoptions and admission neighbors are Source-only. Mutation reuses unchanged four-distinct-reads oracle.',
        shim='Authored caller contract and test-only entry4 forwarding; original408 model/observer/provider contracts remain pinned unchanged. Entry3 stub aborts and is never executed evidence.',
        limits='Runtime covers only the frozen standalone implicit one-family count histories. Quota and placement adoptions are Source-only; four custody violations remain refused. No provider/ABI/runtime change, generalized streaming, performance, whole-agent or native theorem claim.')
    if args.scopes:
        report.update(
            baseline='Original409 cap1 baseline remains /tmp/vive-count-owner-baseline-409.json; compact pre-promotion admission is a separate Root receipt, not supplied by this receiver.',
            cohorts='12 byte-exact reused409 histories plus1 independent additive Count3=>51 holdout. Both call strategies give26 Reference observations; O0/O2 give52 native observations. Repeated routes are not new histories; routing mutation reuses the original full-sum/event oracle.',
            scopes_packet=json.loads((scopes / 'PACKET.json').read_text()),
            informed_scope_adoption=dict(record=json.loads((scopes / 'ADOPTION.json').read_text()),
                classification='Informed historical N12 keep/replace Source-only adoption after focused-test discovery; not an initial/preimplementation freeze',
                receiver_executed=False, verification_boundary='Separate Source-only component gate checks both policies against its recorded interface; no synthetic provider metadata or additional runtime history claimed here'),
            authored_source_counts=json.loads((scopes / 'COUNTS.json').read_text()),
            authored_count_boundary='Frozen complete-authored-source lexical counts only; this receiver does not rerun the scanner or measure model tokens, loaded context, runtime cost or whole-agent savings.',
            limits='Runtime covers only the frozen standalone implicit same-policy marked-count histories. Mixed marked/unmarked acquisition, the fifth marker and active-loop acquisition are Source-only adoptions; four custody violations remain refused. No grammar/default-policy/provider/ABI/shim/runtime or general while-only grant, performance or whole-agent theorem.')
    if args.propagation:
        report.update(
            cohorts='Informed propagation Source reruns the same12 reused409 histories and same1 primary410 additive Count3=>51 history:26 Reference/52 native. No new expected values or independent histories; routing mutation still uses unchanged original event oracle.',
            informed_source_variant=dict(freeze='b83b7c615', classification='Authored after primary11b21466f freeze; informed Source variant, not a fresh holdout', new_independent_histories=0, primary_source=str((scopes / 'program.vive').relative_to(ROOT)),
                delta=str((propagation / 'DELTA.md').relative_to(ROOT))),
            authored_source_counts=json.loads((propagation / 'COUNTS.json').read_text()),
            complete_authored_lexical_units=dict(propagation=346, frozen_primary=422, explicit409=695),
            authored_count_boundary='Frozen independent complete-authored-Source lexical counts346/422/695 only; no model-token, loaded-provider/context/tool/edit, runtime or whole-agent claim. Scanner is not rerun by receiver.')
    def save():
        (out / 'report.tmp').write_text(json.dumps(report, indent=2) + '\n'); (out / 'report.tmp').replace(out / 'report.json')
    def guard():
        require(git('rev-parse', 'HEAD') == head, 'HEAD changed')
        require(all(stat_identity(ROOT / n) == v['stat'] for n, v in identities.items()), 'guarded input stat changed')
        require(all(stat_identity(tools[n]) == v['stat'] for n, v in tool_ids.items()), 'tool stat changed')
        require(all(stat_identity(lean_modules[n]['artifact']) == v['stat'] for n, v in lean_artifacts.items()), 'project Lean artifact stat changed')
        require(all(stat_identity(ROOT / n) == v['stat'] for n, v in native_artifacts.items()), 'Lean native artifact stat changed')
    environment = dict(os.environ, PATH=str(args.lake.parent) + os.pathsep + os.environ.get('PATH', ''))
    def run(label, argv, expected=(0,)):
        guard(); argv = list(map(str, argv))
        try: result = subprocess.run(argv, cwd=CORE, env=environment, capture_output=True, text=True, timeout=600)
        except subprocess.TimeoutExpired as error:
            report['commands'].append(dict(label=label, argv=argv, outcome='timeout', stdout=repr(error.stdout), stderr=repr(error.stderr))); save(); raise
        report['commands'].append(dict(label=label, argv=argv, cwd=str(CORE), exit=result.returncode, stdout=result.stdout, stderr=result.stderr)); save()
        require(result.returncode in expected, f'{label} exited {result.returncode}: {result.stderr}')
        guard(); return result
    def snapshot(label, provider, capture=False):
        captured = helper.decode(provider, json.loads(run(label, [tools['declarations'], '--snapshot', provider]).stdout))
        if capture:
            for name, text in captured.sources:
                relative = str(Path(name).relative_to(ROOT))
                require(not git('status', '--porcelain', '--', relative), 'provider input dirty')
                identities[relative] = guarded_identity(Path(name))
                target = out / 'captured' / relative; target.parent.mkdir(parents=True, exist_ok=True); target.write_bytes(text.encode())
            report['providers'].append(dict(entry=captured.entry, revision=captured.revision, sources=[n for n, _ in captured.sources])); save()
        return captured
    def check_source(label, source, provider, diagnostic=None, message=None):
        result = run(label, [ROOT / 'surface/vive', 'check', source, '--core-library', provider, '--core-query', 'compiled', '--lake', args.lake], (2,) if diagnostic else (0,))
        summary = json.loads(result.stderr if diagnostic else result.stdout)
        if diagnostic:
            require(summary['diagnostic']['code'] == diagnostic, 'wrong Source refusal cause')
            if message: require(message in summary['diagnostic']['message'], 'wrong preserved profile boundary')
        else: require(summary['status'] == 'checked', 'missing checked Source summary')
        report['admission'].append(dict(id=label, exit=result.returncode, summary=summary, runtime=False)); save()
    def adopt_source(label, actor, historical_code, source, provider):
        require(CURRENT_ADOPTIONS.get(actor) == historical_code, 'unexpected historical Source admission boundary')
        check_source(label, source, provider)
        report['admission'][-1].update(historical_expected_diagnostic=historical_code,
                                       classification='current Source-only adoption')
        save()
    def emit(label, source, provider, calls, path):
        run(label + '-emit', [ROOT / 'surface/vive', 'emit-core-export', source, '--entry', 'run', '--export-name', 'count409_run', '--calls', calls,
            '--core-library', provider, '--core-query', 'compiled', '--lake', args.lake, '--output', path])
        run(label + '-core', [tools['vive'], 'check', path]); return path
    def exports(label, source, calls):
        directory = out / label; directory.mkdir()
        client = emit(label, source, STACK / 'library.vive', calls, directory / 'client.vive')
        products = directory / 'exports'
        run(label + '-export', [tools['nativeC'], 'export-many', client, products, 'count409_run', 'vive_count409_run', '--trust-foreign-module', STACK / 'library.vive'])
        report.setdefault('exports', []).append(dict(label=label, files={str(p.relative_to(out)): identity(p) for p in directory.rglob('*') if p.is_file()},
            authored_abi_headers=['count-four/CALLER.h', 'stack-four/CALLER.h', 'stack-four/PROVIDERS.h'], generated_provider_headers=[p.name for p in products.glob('*.providers.h')])); save()
        return products
    def compile_native(label, products, opt):
        binary = out / (label + '.bin')
        run(label + '-cc', [cc, '-std=c11', '-O' + opt, '-Werror=incompatible-pointer-types', '-Werror=implicit-function-declaration',
            '-I', CORE / 'runtime', '-include', STACK / 'PROVIDERS.h', '-include', HERE / 'CALLER.h',
            products / 'vive_count409_run.c', HERE / 'shim.c', STACK / 'observer.c', '-o', binary])
        report.setdefault('binaries', []).append(dict(label=label, **identity(binary)))
        if readelf: run(label + '-dependencies', [readelf, '-d', binary])
        save(); return binary
    def observe(label, binary, case):
        controls = model.native_args(case['provider']); require(len(controls) == 28, 'require provider-only28 controls')
        return json.loads(run(label, [binary, '4', *case['inputs'], *controls]).stdout)
    model_cache, clients = {}, {}
    native_interface = None
    def reference_case(case, calls, source=source_path, treatment='normal'):
        key = hashlib.sha256(json.dumps(case['provider'], sort_keys=True, separators=(',', ':')).encode()).hexdigest()
        if key not in model_cache:
            directory = out / 'models' / key; directory.mkdir(parents=True)
            provider = directory / 'library.vive'; provider.write_text(model.core(case['provider']))
            run('model-' + key[:12], [tools['vive'], 'check', provider]); captured = snapshot('model-schema-' + key[:12], provider)
            require(helper.public_shape(captured.interface) == helper.public_shape(native_interface), 'model public schema changed')
            model_cache[key] = provider
            report['provider_models'].append(dict(provider_input_sha256=key, inputs=case['provider'], path=str(provider.relative_to(out)), file=identity(provider), interface=captured.interface, scope='values/custody only; no physical events')); save()
        cache_key = (key, calls, str(source))
        if cache_key not in clients:
            path = model_cache[key].parent / (treatment + '-' + calls + '.vive')
            clients[cache_key] = emit('model-' + treatment + '-' + calls + '-' + case['id'], source, model_cache[key], calls, path)
        observed = json.loads(run('reference-' + treatment + '-' + calls + '-' + case['id'], [args.lake, 'env', 'lean', '--run', REFERENCE, clients[cache_key], 'count409_run', ','.join(map(str, case['inputs']))]).stdout)
        expected = helper.expected_reference(case); require(observed == expected, 'Reference disagrees with frozen words/trap')
        return dict(id=case['id'], calls=calls, cohort=case['cohort'], observed=observed, expected=expected, client=str(clients[cache_key].relative_to(out)), client_file=identity(clients[cache_key]),
            **({'history_origin': 'additive-410' if case['id'] in additive_ids else 'reused-409'} if args.scopes else {}))
    save()
    try:
        for name in identities:
            target = out / 'captured' / name; target.parent.mkdir(parents=True, exist_ok=True); shutil.copy2(ROOT / name, target)
        run('cc-version', [cc, '--version']); report['lean_sdk_version'] = run('lean-version', [args.lake, 'env', 'lean', '--version']).stdout.strip(); save()
        for i, provider in enumerate(sorted(providers)):
            run('provider-core-' + str(i), [tools['vive'], 'check', provider]); captured = snapshot('provider-capture-' + str(i), provider, True)
            if provider == STACK / 'library.vive': native_interface = captured.interface
        require(native_interface is not None, 'missing native provider authority')
        for row in negatives:
            actor, expected = row['id'], row['expected_diagnostic']
            source, provider = HERE / row['source'], ROOT / row['provider']
            if actor in CURRENT_ADOPTIONS:
                adopt_source(actor, actor, expected, source, provider)
            else:
                check_source(actor, source, provider, expected, CUSTODY_REFUSALS[actor])
        if args.scopes:
            packet = report['scopes_packet']
            expected_neighbors = {'fifth-count-scope-owner', 'marked-acquisition-inside-count', 'mixed-marked-unmarked-preserved'}
            require({row['id'] for row in packet['refusal_neighbors']} == expected_neighbors, 'compact scope neighbor ledger changed')
            for row in packet['refusal_neighbors']:
                actor = row['id']
                expected = 'S_RESOURCE' if actor == 'mixed-marked-unmarked-preserved' else 'S_SCOPE'
                adopt_source('scopes-' + actor, actor, expected, scopes / row['source'], STACK / 'library.vive')
            check_source('scopes-explicit409-source-control', scopes / 'explicit-409.vive', STACK / 'library.vive')
        explicit = boundaries['explicit_control']; expected_explicit = explicit['origin_seed']['full_source']
        before, after = explicit['origin_control']['replace_once']; require(expected_explicit.count(before) == 1, 'explicit control recipe drift')
        require((HERE / explicit['source']).read_text() == expected_explicit.replace(before, after, 1), 'explicit control differs from original recipe')
        check_source('preserved-explicit-positive', HERE / explicit['source'], ROOT / explicit['provider'])
        require((ROOT / adoption['original_path']).read_text() == adoption['original_source'] == (HERE / adoption['copied_source']).read_text(), 'first historical adoption changed')
        check_source('adopted-408-count-two-source-only', HERE / adoption['copied_source'], STACK / 'library.vive')
        additional = adoption['additional_historical_adoptions']; require(len(additional) == 1, 'require second explicit historical adoption')
        old_actor = additional[0]['original_case']; original = next(r for r in json.loads(r1.read_text())['cases'] if r['id'] == old_actor['id'])
        require(original == old_actor and (HERE / additional[0]['copied_source']).read_text() == old_actor['files']['source.vive'], 'R1 historical actor changed')
        check_source('adopted-r1-count-two-source-only', HERE / additional[0]['copied_source'], ROOT / old_actor['provider']['path'])
        report['adoptions'] = dict(record=adoption, source_only_accepted=2, old_one_file_observers_executed=False); save()
        opaque = boundaries['opaque_imported_refusal']; recipe = opaque['case']
        original = next(r for r in json.loads((ROOT / opaque['origin_path']).read_text())['refused'] if r['id'] == recipe['id'])
        require(original == recipe, 'N02 frozen recipe changed')
        project = out / 'preserved-N02'; project.mkdir()
        for name in ('source.vive', 'alpha.vive', 'beta.vive'): shutil.copy2(sequential / name, project / name)
        source = project / recipe['file']; text = source.read_text()
        for before, after in recipe['replace_once']:
            require(text.count(before) == 1, 'N02 replacement must be exact'); text = text.replace(before, after, 1)
        source.write_text(text)
        adopt_source('adopted-imported-N02', recipe['id'], recipe['expected']['code'], source, ROOT / opaque['provider'])
        report['controls'].append(dict(id=recipe['id'], source_recipe=recipe, checked_source_only=True, no_new_runtime_history=True)); save()
        for calls in ('inline', 'shared'):
            products = exports('native-' + calls, source_path, calls)
            for case in selected: report['reference'].append(reference_case(case, calls)); save()
            for opt in ('0', '2'):
                label = calls + '-O' + opt; binary = compile_native(label, products, opt)
                for case in selected:
                    observed = observe(label + '-' + case['id'], binary, case)
                    require(helper.native_projection(observed, case, sentinels) == case['expected'], 'native values/events/custody disagree with unchanged oracle')
                    report['native'].append(dict(id=case['id'], calls=calls, optimization=opt, cohort=case['cohort'], observed=observed,
                        **({'history_origin': 'additive-410' if case['id'] in additive_ids else 'reused-409'} if args.scopes else {}))); save()
        case = next(c for c in selected if c['id'] == 'four-distinct-reads')
        text = source_path.read_text()
        a, b = ('sample = read(a)?;', 'sample = read(b)?;') if args.propagation else ('sample = read(a);', 'sample = read(b);')
        require(text.count(a) == text.count(b) == 1, 'wrong-route mutation selector drift')
        mutant = out / 'wrong-read-routes.vive'; mutant.write_text(text.replace(a, 'sample = read(ROUTE_TEMP);', 1).replace(b, a, 1).replace('sample = read(ROUTE_TEMP);', b, 1))
        check_source('wrong-route-source-admitted', mutant, STACK / 'library.vive')
        products = exports('wrong-route-native', mutant, 'inline'); binary = compile_native('wrong-route-O2', products, '2')
        observed = observe('wrong-route-observe', binary, case); projection = helper.native_projection(observed, case, sentinels)
        differences = [k for k in case['expected'] if projection[k] != case['expected'][k]]
        require(differences == ['events'] and observed['events'][4].startswith('read:B:') and observed['events'][5].startswith('read:A:'), 'admitted routing mutation not detected by original event oracle')
        reference = reference_case(case, 'inline', mutant, 'mutation')
        report['controls'].append(dict(id='swap-first-two-read-routes', defined_in='receiver after manual packet freeze; no new independent holdout', admitted=True,
            original_expected=case['expected'], observed=observed, differing_fields=differences, reference=reference, public_words_unchanged=True, original_oracle_unchanged=True)); save()
        guard(); report.update(status='passed', reference_observations=2 * len(selected), native_observations=4 * len(selected),
            source_negative_controls=len(CUSTODY_REFUSALS), source_positive_controls=2 if args.scopes else 1,
            source_only_adoptions=2 + sum('historical_expected_diagnostic' in row for row in report['admission']),
            mutation_reference_observations=1, mutation_native_observations=1)
        if args.scopes:
            report.update(reused_histories=12, additive_histories=1, total_histories=13,
                reused_reference_observations=24, additive_reference_observations=2,
                reused_native_observations=48, additive_native_observations=4,
                historical409_negative_controls=7, historical_scope_negative_controls=3, explicit409_source_control=1)
        else: report['manual_histories'] = 12
    except BaseException as error:
        report.update(status='failed', error=repr(error)); raise
    finally:
        prior_pass, closing_error = report['status'] == 'passed', None
        try:
            final_inputs = {n: guarded_identity(ROOT / n) for n in identities}
            final_tools = {n: guarded_identity(p) for n, p in tools.items()}
            final_lean = {n: guarded_identity(row['artifact']) for n, row in lean_modules.items()}
            report['final_input_identities'] = final_inputs; report['final_tool_identities'] = final_tools; report['lean_import_closure']['artifacts_after'] = final_lean
            final_native = {n: guarded_identity(ROOT / n) for n in native_artifacts}
            report['lean_import_closure']['native_artifacts_after'] = final_native
            require(final_native == native_artifacts, 'Lean native artifact bytes/stat changed')
            require(final_inputs == identities, 'input bytes/stat changed')
            require(all(v == {k: value for k, value in tool_ids[n].items() if k != 'path'} for n, v in final_tools.items()), 'tool bytes/stat changed')
            require(all(v == {k: value for k, value in lean_artifacts[n].items() if k != 'path'} for n, v in final_lean.items()), 'Lean artifact bytes/stat changed')
        except BaseException as error:
            closing_error = error; report.update(status='failed', final_guard_error=repr(error))
        # Every synchronous consumer/compiler has exited; shared Core/Cargo caches stay untouched.
        for path in sorted(out.rglob('*')):
            if path.is_file() and not path.is_symlink():
                with path.open('rb') as stream: elf = stream.read(4) == b'\x7fELF'
                if elf: report['retired_binaries'].append(dict(path=str(path.relative_to(out)), **identity(path))); path.unlink()
        report['retired_logical_bytes'] = sum(r['bytes'] for r in report['retired_binaries']); report['retired_allocated_bytes'] = sum(r['allocated_bytes'] for r in report['retired_binaries']); save()
        if prior_pass and closing_error is not None: raise closing_error
    if args.propagation:
        print('PASS:informed propagation variant; same12 reused+1 additive histories,26 Reference/52 native observations; wrong routing detected')
    elif args.scopes:
        print('PASS:12 reused+1 additive compact counted histories,26 Reference/52 native observations; custody refusals and Source-only adoptions checked; wrong routing detected')
    else:
        print('PASS:12 manual counted histories,24 Reference/48 native observations; custody refusals and Source-only adoptions checked; wrong routing detected')
    return 0


if __name__ == '__main__':
    try: code = main()
    except BaseException as error:
        code = error.code if isinstance(error, SystemExit) and isinstance(error.code, int) else 130 if isinstance(error, KeyboardInterrupt) else 1
        if len(sys.argv) > 1 and not sys.argv[1].startswith('-') and Path(sys.argv[1]).is_dir(): (Path(sys.argv[1]) / 'exit-code.txt').write_text(str(code) + '\n')
        raise
    else:
        (Path(sys.argv[1]) / 'exit-code.txt').write_text(str(code) + '\n'); sys.exit(code)
