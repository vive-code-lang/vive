#!/usr/bin/env python3
"""Qualify frozen lexical clients against actual same-path provider edits."""
import argparse
import json
import os
from pathlib import Path
import re
import subprocess
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[6]
CORE = ROOT / 'core'
PEER = CORE / 'bench/resource/read-continuations'
LEXICAL = HERE.parents[1]
sys.path.insert(0, str(ROOT))
from surface.compiler.core_calls import CoreLibrary
from surface.compiler.frontend import Diagnostic
from surface.compiler.operation_lexical_source import probe
from surface.tests.operations.whole_read.lexical.check import ENVIRONMENT, PROFILES


def replace_once(text, old, new):
    assert text.count(old) == 1, old
    return text.replace(old, new)


def edit_procedure(text, name, change):
    start = text.index('proc ' + name + ' ')
    end = text.index('\nend', start)
    return text[:start] + change(text[start:end]) + text[end:]


def provider_source(key):
    provider = (CORE / 'bench/resource/owned-read/protocol.vive').read_text()
    handlers = (PEER / 'fixture.vive.in').read_text()
    if key.startswith('reorder-'):
        handlers = edit_procedure(handlers, 'on_ready', lambda s: replace_once(s,
            'kind?:word payload?:word identity?:word receipt?:word',
            'receipt?:word identity?:word payload?:word kind?:word'))
    elif key.startswith('rename-'):
        handlers = edit_procedure(handlers, 'on_ready', lambda s: re.sub(r'\bidentity\b', 'generation', s))
    elif key == 'ambient-input':
        provider = edit_procedure(provider, 'late_ack', lambda s: replace_once(s,
            'done?:Settled@slot ok slot done err slot late',
            'done?:Settled@slot context:buffer<word> ok slot done context err slot late context'))
        handlers = replace_once(handlers, 'call late_ack slot late ack done else fresh_ack',
                                'call late_ack slot late ack done data else fresh_ack')
    elif key.startswith('retained-'):
        def retain(s):
            s = replace_once(s, 'err slot\n', 'err slot data\n')
            return replace_once(s, '  drop data\n  return ok',
                '  drop kind\n  drop payload\n  drop identity\n  drop receipt\n  return err')
        handlers = edit_procedure(handlers, 'on_late', retain)
    return provider + handlers


def source_text(key):
    source = (LEXICAL / 'source/selector.vive').read_text()
    if key == 'rename-repaired':
        source = replace_once(source, 'return on_ready();', 'return on_ready(generation:identity);')
    elif key == 'swap-source-outputs':
        source = replace_once(source, 'return on_ready();', 'return on_ready(identity:payload,payload:identity);')
    elif key == 'retained-handled':
        source = replace_once(source, 'return on_late();',
            'on_late() { return ok(kind,payload,identity,receipt); } else { return on_retired(); }')
    return source


def expected_rows(base, key):
    """Only the independently frozen word permutations/recovery policy differ."""
    reference = [line.split('\t') for line in base['reference'].splitlines()]
    native = [line.split() for line in base['native'].splitlines()]
    changed = 0
    for ref, nat in zip(reference, native, strict=True):
        if ref[3] == '1': continue
        handler = ref[4].split()[0]
        if handler == 'on_ready' and key in ('reorder-stale', 'swap-source-outputs'):
            order = [3, 2, 1, 0] if key == 'reorder-stale' else [0, 2, 1, 3]
            words = ref[6].split(); ref[6] = ' '.join(words[i] for i in order)
            words = nat[1:5]; nat[1:5] = [words[i] for i in order]
            changed += 1
        elif handler == 'on_late' and key == 'retained-handled':
            assert ' data=buffer(0) ' in ref[4]
            ref[4] += '; on_retired slot=slice(0,0) data=buffer(0)'
            ref[6] = '3 0 0 0'; nat[1:5] = ['3', '0', '0', '0']; changed += 1
    assert (changed > 0) == (key in ('reorder-stale', 'swap-source-outputs', 'retained-handled'))
    return '\n'.join('\t'.join(r) for r in reference) + '\n', '\n'.join(' '.join(r) for r in native) + '\n'


def main():
    assert __debug__, 'qualification requires assertions'
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--artifacts', type=Path, required=True)
    parser.add_argument('--lake', type=Path, required=True)
    parser.add_argument('--core-tools-built-from', required=True)
    parser.add_argument('--module-source', action='store_true', help='use the gated module graph, never the isolated probe')
    parser.add_argument('--public-source', action='store_true', help='use normal CLI admission, context and unit emission')
    args = parser.parse_args()
    if args.public_source and args.module_source: parser.error('select one source route')
    out = args.artifacts.resolve(); out.mkdir(parents=True, exist_ok=False)
    lake = args.lake.absolute(); lean = lake.with_name('lean')
    revision = subprocess.check_output(['git', 'rev-parse', 'HEAD'], cwd=ROOT, text=True).strip()
    tools = subprocess.check_output(['git', 'rev-parse', args.core_tools_built_from], cwd=ROOT, text=True).strip()
    assert revision == tools
    assert not subprocess.check_output(['git', 'status', '--porcelain', '--', 'surface/compiler',
        str(LEXICAL.relative_to(ROOT)), 'core'], cwd=ROOT, text=True).strip()
    corpus = json.loads((HERE / 'cases.json').read_text())
    base = json.loads((ROOT / corpus['baseline']).read_text())['runs'][0]
    boundary = json.loads((LEXICAL / 'source/boundary.json').read_text())['formals']
    report = dict(status='running', source_revision=revision, core_tools_built_from=tools,
        working_changes=[], public_admission=False, physical_adapter=False, commands=[],
        cases=corpus['cases'], contracts={}, source_maps={}, execution_routes={}, refusals={}, environment=ENVIRONMENT,
        counts=dict(reference=0, native=0), limits=corpus['limits'])
    if args.module_source:
        report['route'] = 'opt-in module graph; default CLI remains closed'
    if args.public_source:
        report.update(route='normal public CLI', public_admission=True)

    def elaborate_candidate(candidate, source, library):
        if args.module_source:
            from surface.compiler.modules import load
            return load(candidate, library, experimental_lexical=True)
        return probe(source, library, source_name='candidate.vive')

    def save():
        tmp = out / 'report.tmp'; tmp.write_text(json.dumps(report, indent=2) + '\n'); tmp.replace(out / 'report.json')

    def run(label, argv, *, stdin=None, export=False, expected=0):
        p = subprocess.run(list(map(str, argv)), input=stdin, cwd=ROOT, text=True, capture_output=True,
            timeout=180, env={**os.environ, **ENVIRONMENT, 'LEAN_PATH': str(CORE / '.lake/build/lib/lean')})
        norm = lambda s: s.replace(str(out), '$RUNS').replace(str(lake), '$LAKE').replace(str(lean), '$LEAN').replace(str(ROOT), '$VIVE_ROOT')
        row = dict(label=label, argv=[norm(str(a)) for a in argv], exit_code=p.returncode,
                   stdout=norm(p.stdout), stderr=norm(p.stderr))
        if stdin is not None: row['stdin'] = stdin
        if export: row.update(stdout='Generated C remains outside Git.', stdout_bytes=len(p.stdout.encode()))
        report['commands'].append(row); save()
        assert p.returncode == expected, (label, p.stdout, p.stderr)
        assert not p.stderr if expected == 0 else not p.stdout and p.stderr
        return p.stdout if expected == 0 else p.stderr

    save()
    try:
        run('clang-version', ['clang-18', '--version'])
        baseline_client = None
        for case in corpus['cases']:
            key = case['id']; directory = out / key; directory.mkdir()
            provider = out / 'provider.vive'; provider.write_text(provider_source(key))
            (directory / 'provider.vive').write_text(provider.read_text())
            source = source_text(key); candidate = out / 'candidate.vive'; candidate.write_text(source)
            (directory / 'candidate.vive').write_text(source)
            queries = [json.loads(run(key + '-' + engine + '-query', [ROOT / 'surface/vive', 'core-api',
                provider, '--core-query', engine, '--lake', lake])) for engine in ('interpreted', 'compiled')]
            assert queries[0] == queries[1], key
            library = CoreLibrary(provider, queries[1], output_directory=out)
            def command(action, *extra):
                return [ROOT / 'surface/vive', action, candidate, *extra, '--core-library', provider,
                        '--core-query', 'compiled', '--lake', lake]
            if 'refusal' in case:
                if args.public_source:
                    error = json.loads(run(key + '-surface-refusal', command('check'), expected=2))['diagnostic']
                    assert error['code'] == case['refusal'] and error['source'] == 'candidate.vive'
                    report['refusals'][key] = {k: v for k, v in error.items() if k != 'source'}
                else:
                    try: elaborate_candidate(candidate, source, library)
                    except Diagnostic as error:
                        assert error.code == case['refusal'], (key, error.code, error.message)
                        report['refusals'][key] = dict(code=error.code, message=error.message,
                            line=error.token.line, column=error.token.column)
                    else: raise AssertionError('accepted incompatible source: ' + key)
                save(); continue
            if args.public_source:
                checked = json.loads(run(key + '-surface-check', command('check')))
                assert checked['private_unit_profile'] == 'private-lexical-operation-continuation'
                context = json.loads(run(key + '-context', [sys.executable, ROOT / 'surface/tools/context.py', candidate,
                    '--entry', 'finish', '--core-library', provider, '--lake', lake]))
                contract = {k: v for k, v in context['functions']['finish'].items()
                            if k not in ('body', 'declaration', 'locations')}
                emitted = out / 'fresh.vive'; mapping = directory / 'map.json'
                run(key + '-surface-emit', command('emit-core-unit', '--entry', 'finish', '--output', emitted, '--map', mapping))
                client = emitted.read_text(); report['source_maps'][key] = json.loads(mapping.read_text())['mappings']
            else:
                unit = elaborate_candidate(candidate, source, library)
                contract = unit.operation_contract('finish') if args.module_source else unit.contract()
            assert contract['roles'] == boundary
            report['contracts'][key] = contract
            if args.module_source:
                from surface.compiler.operation_units import emit_unit
                client, report['source_maps'][key] = emit_unit(unit, 'finish')
            elif not args.public_source:
                client, report['source_maps'][key] = unit.emit()
            report['execution_routes'][key] = 'freshly generated against current provider'
            wrapper = replace_once((LEXICAL / 'wrapper.vive.inc').read_text(),
                'call surface_finish_read slot both target ack kind payload identity receipt',
                'call surface_finish slot both target ack identity kind payload receipt')
            client += '\n' + wrapper
            if key == 'baseline':
                baseline_client = client
                if not args.public_source:
                    refused = json.loads(run('baseline-public-refusal', [ROOT / 'surface/vive', 'check', candidate,
                        '--core-library', provider, '--core-query', 'compiled', '--lake', lake], expected=2))
                    assert refused['diagnostic']['code'] == 'S_SYNTAX'
            elif key == 'reorder-stale':
                assert baseline_client is not None and client != baseline_client
                client = baseline_client
                report['execution_routes'][key] = 'baseline Core reused; fresh candidate contract is not the executed binding'
                report['source_maps'][key] = report['source_maps']['baseline']
            elif key == 'ambient-input':
                original = report['contracts']['baseline']
                assert contract['resolved_calls'] != original['resolved_calls']
                call = next(c for c in contract['resolved_calls'] if c['operation'] == 'late_ack')
                assert next(b['actual'] for b in call['bindings'] if b['formal'] == 'context') == 'data'
                assert call['ambient_before'] == []
            (out / 'client.vive').write_text(client); (directory / 'client.vive').write_text(client)
            entry = out / 'entry.vive'
            entry.write_text('import provider.vive\nimport client.vive\n' + (PEER / 'entry.vive.in').read_text())
            run(key + '-check', [CORE / '.lake/build/bin/vive', 'check', entry])
            trace = replace_once((PEER / 'Trace.lean').read_text(),
                'findProc checked "finish_read"', 'findProc checked "surface_finish"')
            if key == 'retained-handled':
                trace = replace_once(trace,
                    '        if edge.isSome then throw "selected two continuations"\n'
                    '        trace p client handlers policy remaining next rest m (some (← inputs name next))',
                    '        let observed ← inputs name next\n'
                    '        let joined := match edge with\n'
                    '          | none => observed\n'
                    '          | some previous => previous ++ "; " ++ observed\n'
                    '        trace p client handlers policy remaining next rest m (some joined)')
            (directory / 'Trace.lean').write_text(trace)
            want_ref, want_native = expected_rows(base, key)
            observed = run(key + '-reference', [lean, '--run', directory / 'Trace.lean', entry])
            assert observed == want_ref, (key, 'reference'); report['counts']['reference'] += 40
            c = run(key + '-export', [CORE / '.lake/build/bin/nativeC', 'export', entry, 'probe', 'vive_finish_probe'], export=True)
            (directory / 'generated.c').write_text(c)
            for profile, flags in PROFILES.items():
                binary = directory / profile
                run(key + '-' + profile + '-build', ['clang-18', '-std=c11', *flags, '-I', CORE / 'runtime',
                    '-I', directory, PEER / 'host.c', '-o', binary])
                observed = run(key + '-' + profile + '-run', [binary], stdin=base['inputs'])
                assert observed == want_native, (key, profile); report['counts']['native'] += 40
                if key in ('reorder-stale', 'swap-source-outputs', 'retained-handled'):
                    assert observed != base['native']
        assert report['counts'] == dict(reference=280, native=840)
        assert len(report['refusals']) == 2
        report['status'] = 'passed'; save(); print('PASS: actual lexical provider edits', report['counts'])
    except BaseException:
        report['status'] = 'failed'; save(); raise


if __name__ == '__main__':
    main()
