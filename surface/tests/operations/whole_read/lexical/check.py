#!/usr/bin/env python3
"""Execute the explicit-input internal plan against independent Core observations."""
import argparse
from copy import deepcopy
import json
import os
from pathlib import Path
import subprocess
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[4]
CORE = ROOT / 'core'
PEER = CORE / 'bench/resource/read-continuations'
sys.path.insert(0, str(ROOT))
from surface.compiler.core_calls import CoreLibrary
from surface.compiler.operation_trees import derive, emit_private

PROFILES = {'clang_O0': ['-O0'], 'clang_O2': ['-O2'],
    'sanitized': ['-O1', '-g', '-fsanitize=address,undefined', '-fno-sanitize-recover=all']}
ENVIRONMENT = {'ASAN_OPTIONS': 'detect_leaks=1', 'UBSAN_OPTIONS': 'halt_on_error=1'}


def expected_rows(base, variant):
    """Transform only the separately frozen refusal/policy observations."""
    reference = [line.split('\t') for line in base['reference'].splitlines()]
    native = [line.split() for line in base['native'].splitlines()]
    differences = 0
    for ref, nat in zip(reference, native, strict=True):
        if ref[3] == '1': continue
        handler = ref[4].split()[0]
        if handler == variant.get('handler_refuses'):
            ref[5:7] = ['false', '']
            nat[:5] = ['0', '29', '29', '29', '29']
            differences += 1
        elif variant['id'] == 'mislabel-retirement' and handler == 'on_retired':
            words = ref[6].split(); words[0] = '2'; ref[6] = ' '.join(words)
            nat[1] = '2'; differences += 1
        elif variant['id'] == 'write-before-target-validation' and handler == 'on_pending':
            assert ',99)' in ref[4]
            ref[4] = ref[4].replace(',99)', ',0)')
            words = ref[6].split(); words[1] = '0'; ref[6] = ' '.join(words)
            nat[2] = nat[7] = '0'; differences += 1
    assert differences > 0 if variant['id'] not in ('baseline', 'hand-core') else differences == 0
    return '\n'.join('\t'.join(row) for row in reference) + '\n', '\n'.join(' '.join(row) for row in native) + '\n'


def main():
    assert __debug__, 'qualification requires assertions'
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--artifacts', type=Path, required=True)
    parser.add_argument('--lake', type=Path, required=True)
    parser.add_argument('--core-tools-built-from', required=True)
    parser.add_argument('--source', choices=('selector', 'explicit-exits'),
                        help='parse an isolated frozen source; normal CLI must still reject it')
    parser.add_argument('--direct-entry', action='store_true', help='call the parsed source directly without a test wrapper')
    parser.add_argument('--compact-core', action='store_true', help='execute the independently authored fixed-zero Core control in every variant')
    parser.add_argument('--module-source', action='store_true', help='use the opt-in module graph, never the isolated source probe')
    parser.add_argument('--public-source', action='store_true', help='use normal CLI check, context and unit emission')
    args = parser.parse_args()
    if args.direct_entry and not args.source: parser.error('--direct-entry requires --source')
    if args.compact_core and (args.source or args.direct_entry): parser.error('--compact-core is a separate Core control')
    if args.module_source and not args.source: parser.error('--module-source requires --source')
    if args.public_source and (not args.source or args.module_source):
        parser.error('--public-source requires --source and excludes --module-source')
    out = args.artifacts.resolve(); out.mkdir(parents=True, exist_ok=False)
    lake = args.lake.absolute(); lean = lake.with_name('lean')
    revision = subprocess.check_output(['git', 'rev-parse', 'HEAD'], cwd=ROOT, text=True).strip()
    tools = subprocess.check_output(['git', 'rev-parse', args.core_tools_built_from], cwd=ROOT, text=True).strip()
    assert revision == tools
    assert not subprocess.check_output(['git', 'status', '--porcelain', '--', 'surface/compiler',
        str(HERE.relative_to(ROOT)), 'core'], cwd=ROOT, text=True).strip()
    corpus = json.loads((HERE / 'cases.json').read_text())
    base = json.loads((ROOT / 'docs/research/results/core-read-continuations-replayed.json').read_text())['runs'][0]
    report = dict(status='running', source_revision=revision, core_tools_built_from=tools, working_changes=[],
        route='internal explicit-input plan; not public Surface source', public_admission=False,
        physical_adapter=False, commands=[], contracts={}, variants=corpus['receiver_variants'],
        environment=ENVIRONMENT, counts=dict(reference=0, native=0), limits=corpus['limits'])
    if args.source:
        report.update(route='isolated parsed lexical source; not public Surface source',
                      source_kind=args.source, source_maps={})
    if args.direct_entry or args.compact_core:
        report.update(direct_entry=True, core_control='surface/tests/operations/whole_read/lexical/direct/finish.vive')
    if args.direct_entry: report['entry_layout'] = 'colocated private client and test probe'
    if args.compact_core: report['route'] = 'compact fixed-zero Core control'
    if args.module_source:
        report.update(route='opt-in module graph; default CLI remains closed',
                      module_profile='experimental-private-lexical-continuation', context_locations=True)
    if args.public_source:
        report.update(route='normal public CLI', public_admission=True,
                      module_profile='private-lexical-operation-continuation', context_locations=True)

    def save():
        tmp = out / 'report.tmp'; tmp.write_text(json.dumps(report, indent=2) + '\n'); tmp.replace(out / 'report.json')

    def run(label, argv, *, stdin=None, export=False, expected=0):
        process = subprocess.run(list(map(str, argv)), input=stdin, cwd=ROOT, text=True, capture_output=True,
            timeout=180, env={**os.environ, **ENVIRONMENT, 'LEAN_PATH': str(CORE / '.lake/build/lib/lean')})
        norm = lambda s: s.replace(str(out), '$RUNS').replace(str(lake), '$LAKE').replace(str(lean), '$LEAN').replace(str(ROOT), '$VIVE_ROOT')
        row = dict(label=label, argv=[norm(str(a)) for a in argv], exit_code=process.returncode,
                   stdout=norm(process.stdout), stderr=norm(process.stderr))
        if stdin is not None: row['stdin'] = stdin
        if export: row.update(stdout='Generated C remains outside Git.', stdout_bytes=len(process.stdout.encode()))
        report['commands'].append(row); save()
        assert process.returncode == expected, (label, process.stdout, process.stderr)
        assert not process.stderr if expected == 0 else not process.stdout and process.stderr
        return process.stdout if expected == 0 else process.stderr

    save()
    try:
        run('clang-version', ['clang-18', '--version'])
        variants = [dict(id='hand-core', handler_refuses=None), *corpus['receiver_variants']]
        for variant in variants:
            key = variant['id']; directory = out / key; directory.mkdir()
            provider = (CORE / corpus['provider'].removeprefix('core/')).read_text()
            handlers = (PEER / 'fixture.vive.in').read_text()
            if key == 'write-before-target-validation':
                old = '  unpack source p data\n  call matches p n else wrong'
                assert provider.count(old) == 1
                provider = provider.replace(old, '  unpack source p data\n  set written value\n'
                    '  buffer.exchange data 0 written else wrong\n  call matches p n else wrong')
            if key == 'mislabel-retirement':
                assert handlers.count('  set kind 3') == 1
                handlers = handlers.replace('  set kind 3', '  set kind 2')
            if variant.get('handler_refuses'):
                marker = 'proc ' + variant['handler_refuses'] + ' '
                start = handlers.index(marker); end = handlers.index('\nend', start)
                body = handlers[start:end]; assert body.count('  return ok') == 1
                body = body.replace('  return ok', '\n'.join('  drop ' + n for n in corpus['plan']['result_words']) + '\n  return err')
                handlers = handlers[:start] + body + handlers[end:]
            path = directory / 'provider.vive'; path.write_text(provider + handlers)
            if key == 'hand-core' or args.compact_core:
                control = HERE / 'direct/finish.vive' if args.direct_entry or args.compact_core else PEER / 'finish.vive.in'
                client = 'import provider.vive\n' + control.read_text()
            else:
                query = json.loads(run(key + '-query', [ROOT / 'surface/vive', 'core-api', path,
                    '--core-query', 'compiled', '--lake', lake]))
                assert not {'fixture_ready', 'decode_ack', 'decode_target'} & {p['name'] for p in query['procedures']}
                library = CoreLibrary(path, query, output_directory=directory)
                wrapper = (HERE / 'wrapper.vive.inc').read_text()
                if args.source:
                    authored = (HERE / 'source' / (args.source + '.vive')).read_text()
                    candidate = directory / 'candidate.vive'; candidate.write_text(authored)
                    if args.public_source:
                        def command(action, *extra):
                            return [ROOT / 'surface/vive', action, candidate, *extra, '--core-library', path,
                                    '--core-query', 'compiled', '--lake', lake]
                        admitted = json.loads(run(key + '-surface-check', command('check')))
                        assert admitted['private_unit_profile'] == report['module_profile']
                        contexts = {}
                        for mode in (('structured', 'source', 'auto') if key == 'baseline' else ('structured',)):
                            contexts[mode] = json.loads(run(key + '-context-' + mode,
                                [sys.executable, ROOT / 'surface/tools/context.py', candidate, '--entry', 'finish',
                                 '--format', mode, '--core-library', path, '--lake', lake]))
                        contract = {k: v for k, v in contexts['structured']['functions']['finish'].items()
                                    if k not in ('body', 'declaration', 'locations')}
                        emitted = directory / 'client.vive'; mapping = directory / 'map.json'
                        run(key + '-surface-emit', command('emit-core-unit', '--entry', 'finish',
                            '--output', emitted, '--map', mapping))
                        client = emitted.read_text(); report['source_maps'][key] = json.loads(mapping.read_text())['mappings']
                        if key == 'baseline':
                            api = json.loads(run('baseline-api', command('api')))
                            report['module_snapshot'] = dict(api=api, contexts=contexts)
                    else:
                        refusal = json.loads(run(key + '-public-refusal', [ROOT / 'surface/vive', 'check', candidate,
                            '--core-library', path, '--core-query', 'compiled', '--lake', lake], expected=2))
                        assert refusal['diagnostic']['code'] == 'S_SYNTAX'
                    if args.module_source:
                        from surface.compiler.modules import load
                        from surface.compiler.operation_units import emit_unit
                        from surface.tools.context import inspect
                        checked = load(candidate, library, experimental_lexical=True)
                        assert checked.api()['functions'] == {}
                        contract = checked.operation_contract('finish')
                        client, report['source_maps'][key] = emit_unit(checked, 'finish')
                        if key == 'baseline':
                            report['module_snapshot'] = dict(api=checked.api(), contexts={mode:
                                inspect(candidate, 'finish', library=library, output_format=mode, experimental_lexical=True)
                                for mode in ('structured', 'source', 'auto')})
                    elif not args.public_source:
                        from surface.compiler.operation_lexical_source import probe
                        source = probe(authored, library, source_name='candidate.vive')
                        contract = source.contract()
                        client, report['source_maps'][key] = source.emit()
                    boundary = json.loads((HERE / 'source/boundary.json').read_text())['formals']
                    assert contract['roles'] == boundary
                    report['contracts'][key] = contract
                    old = 'call surface_finish_read slot both target ack kind payload identity receipt'
                    assert wrapper.count(old) == 1
                    wrapper = wrapper.replace(old, 'call surface_finish slot both target ack identity kind payload receipt')
                else:
                    plan = derive(library, **deepcopy(corpus['plan']))
                    for edge in ('entry', 'ok', 'err'):
                        assert list(plan.boundary.roles(edge)) == corpus['expected'][edge]
                    report['contracts'][key] = [vars(f) for f in plan.boundary.formals]
                    client = 'import storage\nimport provider.vive\n' + emit_private(plan, 'finish_read')
                if not args.direct_entry: client += '\n' + wrapper
            (directory / 'client.vive').write_text(client)
            entry = directory / 'entry.vive'
            entry_text = (PEER / 'entry.vive.in').read_text()
            if args.direct_entry or args.compact_core:
                old = '  set word 0\n  call finish_read slot both target ack word kind payload identity receipt else bad_slot'
                assert entry_text.count(old) == 1
                selected = ('surface_finish slot both target ack identity kind payload receipt'
                    if args.direct_entry and key != 'hand-core' else 'finish_read slot both target ack kind payload identity receipt')
                entry_text = entry_text.replace(old, '  call ' + selected + ' else bad_slot')
            if args.direct_entry and key != 'hand-core':
                # Private source stays private: the authored probe is in its
                # module. Never export the generated function to avoid a wrapper.
                entry.write_text(client + '\n' + entry_text)
            else:
                entry.write_text('import provider.vive\nimport client.vive\n' + entry_text)
            run(key + '-check', [CORE / '.lake/build/bin/vive', 'check', entry])
            trace = (PEER / 'Trace.lean').read_text()
            if key != 'hand-core' and not args.compact_core:
                assert trace.count('findProc checked "finish_read"') == 1
                selected = 'surface_finish' if args.source else 'surface_finish_read'
                trace = trace.replace('findProc checked "finish_read"', 'findProc checked "' + selected + '"')
            (directory / 'Trace.lean').write_text(trace)
            want_reference, want_native = expected_rows(base, variant)
            reference = run(key + '-reference', [lean, '--run', directory / 'Trace.lean', entry])
            assert reference == want_reference, key
            report['counts']['reference'] += len(reference.splitlines())
            generated = run(key + '-export', [CORE / '.lake/build/bin/nativeC', 'export', entry, 'probe', 'vive_finish_probe'], export=True)
            (directory / 'generated.c').write_text(generated)
            for profile, flags in PROFILES.items():
                binary = directory / profile
                run(key + '-' + profile + '-build', ['clang-18', '-std=c11', *flags,
                    '-I', CORE / 'runtime', '-I', directory, PEER / 'host.c', '-o', binary])
                native = run(key + '-' + profile + '-run', [binary], stdin=base['inputs'])
                assert native == want_native, (key, profile)
                report['counts']['native'] += len(native.splitlines())
        assert all(contract == report['contracts']['baseline'] for contract in report['contracts'].values())
        report['status'] = 'passed'; save(); print('PASS:', report['route'], args.source, report['counts'])
    except BaseException:
        report['status'] = 'failed'; save(); raise


if __name__ == '__main__':
    main()
