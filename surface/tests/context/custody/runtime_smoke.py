#!/usr/bin/env python3
"""Four frozen informed client compatibility rows; no public custody facts claim."""
import argparse
from collections import Counter
from copy import deepcopy
import hashlib
import importlib.util
import json
import os
from pathlib import Path
import stat
import sys

sys.dont_write_bytecode = True
ROOT = next(p for p in Path(__file__).resolve().parents
            if (p / 'AGENTS.md').is_file() and (p / 'surface/vive').is_file())
HERE = 'surface/tests/context/custody/'
PUBLIC = HERE + 'runtime_smoke.py'
CASE = HERE + 'native-smoke.json'
ORACLE = HERE + 'oracle.json'
FREEZE = '5802fd4c3cc054ea6265c3473a2c4b8ae74d0192'
SOURCE = 'ee961c25208e173ec74c7f1fd39b47f2e7480a44'
CORE = '540c6c0c66f4e9baa93104aa3425f636ea90939b'
CORE_TREE = 'babafb062254710ec3592f853e8a8a4b1271777b'
ADAPTER = '5d082c9142a4f1dfafbf8233c9741bfcb844e050'
TRANSPORT = 'd9cefe1b98b08d908433bfe20e99a087be62404a'
PACKET = 'surface/tests/resources/count-iteration/scopes/'
CODEC = PACKET + 'runtime_codecs.py'
LATCH = 'surface/tests/count-iteration/latch/runtime.py'
POSITIVE = 'surface/authoring/count-resource/runtime.py'
ADIR = 'surface/authoring/count-resource/'
OLD = 'surface/tests/resources/count-iteration/'
TARGETS = ['Vive', 'vive', 'nativeC', 'nativeRust', 'nativeOwn', 'declarations', 'packageCore']
COUNTS = dict(version=2, admit=15, snapshot=15, **{'Source-check': 1}, api=2,
              emit=2, Reference=8, **{'grant-denial': 6}, export=2, build=6, native=24)
PASSED = 'passed-custody-client-current-Core-smoke4'
LIMITS = ('Four informed compatibility histories from the exact frozen 53-line client. '
          'Scripted Reference is not physical FILE/token evidence. Historical adapter/transport '
          'pins remain historical. This wrapper is not a cryptographic query seal, public '
          'facts/edit qualification, native refinement, cost, performance or whole-agent result.')


def require(value, message):
    if not value:
        raise ValueError(message)


def same(actual, expected, message):
    require(json.dumps(actual, sort_keys=True, allow_nan=False) ==
            json.dumps(expected, sort_keys=True, allow_nan=False), message)


def load(path, name):
    require(path.resolve() == path and not path.is_symlink(), 'redirected helper')
    spec = importlib.util.spec_from_file_location(name, path)
    require(spec is not None and spec.loader is not None, 'missing helper')
    module = importlib.util.module_from_spec(spec); sys.modules[name] = module
    spec.loader.exec_module(module)
    require(Path(module.__file__).resolve() == path, 'wrong loaded helper origin')
    return module


def rows(case):
    same((case['format'], case['source_oracle_revision'], case['source_oracle_path'], case['entry'],
          case['provider_revision'], case['provider_path'], case['raw_adapter_revision'],
          case['typed_transport_revision']),
         ('custody-client-current-Core-smoke-1', SOURCE, ORACLE, 'run',
          '7a9aa1b858579e54110695b1252e3bf868365551', OLD + 'preserved/provider.vive', ADAPTER, TRANSPORT),
         'frozen source/provider/adapter contract changed')
    same([row['id'] for row in case['cases']],
         ['M01-zero-trips-still-close', 'M02-shadow-continue-two-reads',
          'M03-read-zero-close-nine', 'M04-read-guard-trap-discards-close-payload'],
         'changed frozen four-row inventory')
    return [dict(deepcopy(row), provider_kind='reader',
                 provider={**deepcopy(case['controls']), **deepcopy(row['control_changes'])})
            for row in case['cases']]


def api_literal(selected):
    domains = dict(Count=[0, 3], Byte=[0, 63], Total=[0, 255], Code=[0, 63], Done=[0, 0])
    if selected:
        domains = {k: v for k, v in domains.items() if k in ('Count', 'Total', 'Code')}
    value = dict(profile='scalar-0', module='custody_context', domains=domains,
                 functions={name: dict(parameters=[['limit', 'Count']], result={'Result': ['Total', 'Code']})
                            for name in (('run',) if selected else ('run', 'idle'))})
    canonical = json.dumps(value, sort_keys=True, separators=(',', ':'), allow_nan=False)
    return dict(value, fingerprint=hashlib.sha256(canonical.encode()).hexdigest())


def build_provenance(data):
    same([data.get(k) for k in ('status', 'source_revision', 'actual_core_tools_built_from',
                               'core_tree', 'targets', 'failures')],
         ['built-current-integrated-Core', CORE, CORE, CORE_TREE, TARGETS, []],
         'wrong or incomplete actual seven-target Core receipt')
    commands = data.get('commands', [])
    require(len(commands) == 7 and [r.get('target') for r in commands] == TARGETS and all(
        r.get('outcome') == 'completed' and type(r.get('returncode')) is int and
        r['returncode'] == 0 and r['argv'][-2:] == ['build', r['target']] for r in commands),
        'incomplete seven-target build actors')


def receiver_class(latch, positive, codec):
    rt = positive.rt; Base = latch.receiver_class(positive)
    class Receiver(Base):
        def __init__(self, args, tools, processes):
            args.phase = 'custody-client-native-smoke'; args.fixture_revision = FREEZE
            super().__init__(args, tools, processes, None)
            self.declared = []; self.interfaces = {}; self.scripts = {}; self.current_stage = 'setup'
            self.data.update(format='custody-client-native-smoke-1', status='running',
                actual_core_tools_built_from=CORE, core_tree=CORE_TREE, source_oracle_revision=SOURCE,
                independent_case_revision=FREEZE, projections=[], raw_leaf_projections=[],
                grant_refusals=[], limits=LIMITS)
            self.save()

        def guard(self, phase):
            super().guard(phase)
            same(self.git('status', '--porcelain', '--', HERE, CODEC, ADIR), '', 'dirty smoke dependency')

        def fail(self, error, stage):
            super().fail(error, stage); self.data['status'] = 'failed-custody-client-native-smoke'; self.save()

        def setup(self):
            same(self.args.core_tools_built_from, CORE, 'wrong actual Core build')
            same(self.git('rev-parse', self.args.source_revision + ':core').strip(), CORE_TREE,
                 'current Core differs from actual seven-target build')
            same(self.git('rev-parse', CORE + ':core').strip(), CORE_TREE, 'wrong actual Core tree')
            for path in (PUBLIC, CODEC, LATCH, POSITIVE, latch.OLD, latch.PROCESS, latch.REFERENCE, latch.ABI):
                self.bind(self.args.source_revision, path)
            for path in ('core', 'surface/compiler', 'surface/tools', 'surface/vive'):
                self.data['source_objects'][path] = self.git('rev-parse', self.args.source_revision + ':' + path).strip()
            self.case = rt.decode(self.bind(FREEZE, CASE)); self.rows = rows(self.case)
            oracle = rt.decode(self.bind(SOURCE, ORACLE))
            literal = oracle['fixtures']['client.vive']; require(len(literal) == 53, 'changed frozen Source53')
            source = '\n'.join(literal) + '\n'
            self.source = self.out / 'source.vive'; self.provider = self.out / 'provider.vive'
            provider = self.bind(self.case['provider_revision'], self.case['provider_path'])
            self.retain(self.source, source, role='exact-frozen-53-line-Source')
            self.retain(self.provider, provider, role='exact-original-declaring-Reader-provider')
            receipt = self.args.build_report.absolute(); info = receipt.lstat()
            require(receipt.resolve() == receipt and stat.S_ISREG(info.st_mode) and
                    info.st_uid == os.getuid() and info.st_nlink == 1, 'unsafe actual build receipt')
            text = receipt.read_text()
            self.receipts[receipt] = (text, [info.st_dev, info.st_ino, info.st_size,
                                           info.st_mtime_ns, stat.S_IMODE(info.st_mode)])
            build_provenance(rt.decode(text))
            self.retain(self.out / 'prerequisites/actual-Core-build.json', text, role='separate-actual-seven-target-build-receipt')
            self.data['build_receipt_boundary'] = ('Completed source/tree/target receipt plus guarded live tools. '
                                                  'Not a cryptographic build/query correspondence seal.')
            for path in (ADIR + 'adapters.py', OLD + 'reference.py'):
                self.bind(ADAPTER, path)
            adapter = load(ROOT / ADIR / 'adapters.py', '_custody_smoke_qualified_raw_adapter')
            same(str(Path(adapter._legacy.__file__).resolve()), str(ROOT / OLD / 'reference.py'), 'wrong legacy adapter')
            for row in self.rows:
                adapter._legacy.validate_script(row['provider'])
                key = codec.canonical(row['provider'])
                if key in self.scripts:
                    continue
                ident = 'script-' + str(len(self.scripts))
                text = adapter.transform_provider(provider, row['provider'])
                changes = positive.raw_leaf_projection(provider, text, adapter._legacy)
                script = dict(id=ident, path=self.out / 'scripted' / ident / 'provider.vive')
                self.retain(script['path'], text, role='reversible-qualified-raw-leaf-script')
                self.scripts[key] = script
                self.data['raw_leaf_projections'].append(self.normalize(dict(id=ident, controls=row['provider'], changes=changes)))
            require(len(self.scripts) == 3, 'changed deduplicated scripted environments')
            self.transport = self.out / 'transport/result.c'
            self.retain(self.transport, self.bind(TRANSPORT, PACKET + 'transport/result.c'), role='frozen-typed-Result2-test-transport')
            self.observer = self.out / 'observer-tree' / ADIR / 'observer.c'
            for path in (ADIR + 'observer.c', OLD + 'observer.c'):
                self.retain(self.out / 'observer-tree' / path, self.bind(ADAPTER, path), role='unchanged-physical-REPORT-observer')
            self.units = [dict(id=style, style=style, directory=self.out / 'units' / style,
                               core=self.out / 'units' / style / 'generated.vive') for style in ('inline', 'shared')]
            self.plan = plan(self, latch, codec); self.data['planned_actors'] = self.normalize(self.plan); self.save()

        def run(self, spec):
            return positive.Qualifier.run(self, spec)
    return Receiver


def plan(r, latch, codec):
    result = []; core = ROOT / 'core/.lake/build/bin'
    def add(label, kind, argv, **facts):
        result.append(dict(label=label, kind=kind, argv=list(map(str, argv)), **facts))
    def snapshot(label, path, subject, **facts):
        add(label + '-check', 'admit', [core / 'vive', 'check', path], **facts)
        add(label + '-snapshot', 'snapshot', [core / 'declarations', '--snapshot', path],
            path=str(path), subject=subject, **facts)
    add('cc-version', 'version', [r.tools['cc'], '--version'])
    add('lean-version', 'version', [r.tools['lake'], 'env', 'lean', '--version'], cwd=str(ROOT / 'core'))
    snapshot('provider-before', r.provider, 'provider')
    for script in r.scripts.values():
        snapshot(script['id'], script['path'], 'provider')
    base = [r.tools['python'], ROOT / 'surface/vive']
    options = ['--core-library', r.provider, '--core-query', 'compiled', '--lake', r.tools['lake']]
    add('Source-check', 'Source-check', [*base, 'check', r.source, *options])
    for selected in (False, True):
        add('api-' + str(selected), 'api', [*base, 'api', r.source,
            *(['--entry', 'run'] if selected else []), *options], selected=selected)
    for unit in r.units:
        ident = unit['id']; directory = unit['directory']
        add(ident + '-emit', 'emit', [*base, 'emit-core-export', r.source, '--entry', 'run', '--calls', ident,
            '--export-name', 'surface_export', '--output', unit['core'], '--map', directory / 'source-map.json', *options], unit=ident)
        snapshot(ident, unit['core'], 'client', unit=ident)
        for row in r.rows:
            script = r.scripts[codec.canonical(row['provider'])]
            projection = r.out / 'reference' / ident / row['id'] / 'client.vive'
            label = ident + '-' + row['id']
            snapshot(label, projection, 'client', unit=ident, case=row['id'],
                     project=dict(path=str(projection), provider=str(script['path'])))
            add(label + '-Reference', 'Reference', [r.tools['lake'], 'env', 'lean', '--run', ROOT / latch.REFERENCE,
                projection, 'surface_export', ','.join(map(str, row['inputs']))], unit=ident, case=row['id'], cwd=str(ROOT / 'core'))
        export = [core / 'nativeC', 'export', unit['core'], 'surface_export', 'vive_r2_entry']
        for category, path in [('missing', None), ('Source-path', r.source), ('importing-client', unit['core'])]:
            add(ident + '-' + category + '-denied', 'grant-denial',
                [*export, *(['--trust-foreign-module', path] if path else [])], unit=ident, category=category)
        add(ident + '-export', 'export', [*export, '--trust-foreign-module', r.provider], unit=ident)
        for mode, flags in latch.MODES.items():
            binary = directory / (mode + '.bin')
            add(ident + '-' + mode + '-build', 'build', [r.tools['cc'], '-std=c11', *flags,
                '-Werror=implicit-function-declaration', '-Werror=incompatible-pointer-types',
                '-DVIVE_OBSERVER_REPORT', '-DVIVE_R2_INPUT_WORDS=1', '-I', ROOT / 'core/runtime',
                directory / 'generated.c', r.transport, r.observer, '-o', binary], unit=ident, binary=str(binary))
            for index, row in enumerate(r.rows):
                add(ident + '-' + mode + '-' + row['id'], 'native', [binary, *codec.native_arguments(row)],
                    unit=ident, mode=mode, case=row['id'], binary=str(binary), retire=index == len(r.rows) - 1)
    snapshot('provider-after', r.provider, 'provider')
    same(dict(Counter(item['kind'] for item in result)), COUNTS, 'changed bounded smoke actor inventory')
    require(len(result) == len({s['label'] for s in result}) == 83, 'missing/duplicate smoke actor')
    return result


def execute(r, codec, abi, rt):
    for spec in r.plan:
        r.current_stage = spec['label']; kind = spec['kind']
        unit = next((u for u in r.units if u['id'] == spec.get('unit')), None)
        row = next((v for v in r.rows if v['id'] == spec.get('case')), None)
        if kind == 'emit':
            unit['directory'].mkdir(mode=0o700, parents=True, exist_ok=False)
        if kind == 'admit' and spec.get('project'):
            projection = spec['project']
            text, changes = rt.project_imports(r.regular(unit['core']), str(unit['core']), projection['path'],
                                               str(r.provider), projection['provider'])
            require(len(changes) == 1, 'unexpected non-provider import in fresh product')
            r.retain(Path(projection['path']), text, role='fresh-Source-product-import-only-Reference-projection')
            r.data['projections'].append(r.normalize(dict(unit=unit['id'], case=row['id'], changes=changes)))
        text = r.run(spec)
        if kind == 'Source-check':
            value = rt.decode(text)
            same((value['status'], value['profile'], value['core_admission']),
                 ('checked', 'scalar-0', 'not-run'), 'wrong normal Source boundary')
        elif kind == 'api':
            value = rt.decode(text); same(value, api_literal(spec['selected']), 'wrong exact public Source API')
            r.data['APIs'].append(dict(selected=spec['selected'], actual=value))
        elif kind == 'emit':
            same(text, '', 'file emission wrote stdout')
            r.retain(unit['core'], role='fresh-Source-Core-product')
            mapping = unit['directory'] / 'source-map.json'; r.retain(mapping, role='fresh-authored-source-map')
            same(rt.decode(r.regular(mapping))['source'], 'source.vive', 'map belongs to another Source')
        elif kind == 'snapshot':
            value = r.normalize(rt.decode(text)); path = r.norm(spec['path'])
            same((value['entry'], value['version'], value['sources']),
                 (path, 1, rt.checked_sources(path, r.data['files'])), 'snapshot lost exact admitted closure')
            if spec['subject'] == 'provider':
                codec.provider_abi(value['interface'], 'reader'); key = 'provider'
            else:
                codec.check_core_abi(value['interface'], 1)
                abi.check_abi(value['interface'], dict(style=unit['style'], rows=r.rows, outputs=2)); key = unit['id']
            if key in r.interfaces:
                same(value['interface'], r.interfaces[key], 'provider or projected callable metadata changed')
            else:
                r.interfaces[key] = value['interface']
        elif kind == 'Reference':
            value = rt.decode(text); same(value, codec.reference_literal(row, 'result'), 'Reference result/trap/Fault differs')
            r.data['observations'].append(dict(backend='Reference', unit=unit['id'], case=row['id'], actual=value))
        elif kind == 'grant-denial':
            require('requires host trust for declaring module ' + repr(r.norm(r.provider)) in r.data['commands'][-1]['stderr'],
                    'wrong exact declaring-provider grant refusal')
            r.data['grant_refusals'].append(dict(unit=unit['id'], category=spec['category']))
        elif kind == 'export':
            codec.check_c_abi(text, 1); r.retain(unit['directory'] / 'generated.c', text, role='actual-typed-Result2-C-export')
        elif kind == 'native':
            raw = rt.decode(text); actual = codec.check_native(raw, row, 'result')
            r.data['observations'].append(dict(backend='native', unit=unit['id'], mode=spec['mode'],
                                               case=row['id'], actual_raw=raw, actual_Result=actual))
            if spec['retire']:
                r.retire(Path(spec['binary']), spec['label'])
        elif kind == 'admit':
            require(text.startswith('checked '), 'actual generated/provider Core admission absent')
        elif kind == 'build':
            same(text, '', 'C compiler wrote stdout')
            require(Path(spec['binary']) in r.binary_facts, 'owned build identity absent')
        elif kind == 'version':
            require(bool(text.strip()), 'tool version absent')
        r.data['validated_stages'].append(spec['label']); r.save()


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--artifacts', type=Path, required=True)
    parser.add_argument('--source-revision', required=True)
    parser.add_argument('--core-tools-built-from', required=True)
    parser.add_argument('--build-report', type=Path, required=True)
    parser.add_argument('--lake', required=True); parser.add_argument('--cc', default='clang')
    args = parser.parse_args(argv)
    require(Path(__file__).resolve() == ROOT / PUBLIC, 'promote reviewed public receiver before execution')
    latch = load(ROOT / LATCH, '_custody_smoke_latch')
    positive = load(ROOT / POSITIVE, '_custody_smoke_guarded_recorder'); rt = positive.rt
    codec = load(ROOT / CODEC, '_custody_smoke_pure_codec')
    abi = load(ROOT / latch.ABI, '_custody_smoke_style_aware_abi')
    processes = load(ROOT / latch.PROCESS, '_custody_smoke_processes')
    for revision in (args.source_revision, args.core_tools_built_from):
        rt.immutable(revision)
    lake = rt.executable(args.lake)
    tools = dict(python=rt.executable(sys.executable), lake=lake,
                 lean=rt.executable(str(Path(lake).parent / 'lean')), cc=rt.executable(args.cc))
    r = receiver_class(latch, positive, codec)(args, tools, processes); error = None
    try:
        r.guard('initial'); r.setup(); execute(r, codec, abi, rt)
        same(r.data['validated_stages'], [s['label'] for s in r.plan], 'unvalidated or missing smoke actor')
        same(dict(Counter(c['kind'] for c in r.data['commands'])), COUNTS, 'actual actor inventory differs')
        same(dict(Counter(o['backend'] for o in r.data['observations'])), dict(Reference=8, native=24), 'missing observations')
    except BaseException as exc:
        error = exc; r.fail(exc, r.current_stage)
    finally:
        for binary in r.owned:
            if binary not in r.retired:
                try:
                    r.retire(binary, 'failure-finalization')
                except BaseException as exc:
                    if error is None:
                        error = exc
                    r.fail(exc, 'retirement')
        r.data['remaining_outputs'] = [r.norm(p) for p in r.owned if p.exists() or p.is_symlink()]
        r.data['recovered_bytes'] = sum(c['bytes'] for c in r.data['cleanup'])
        r.data['recovered_allocated_bytes'] = sum(c['allocated_bytes'] for c in r.data['cleanup'])
        try:
            r.guard('final')
        except BaseException as exc:
            if error is None:
                error = exc
            r.fail(exc, 'final-guard')
        r.save()
    if error is not None:
        raise error
    try:
        require(len(r.data['commands']) == 83 and len(r.data['projections']) == 8 and
                len(r.data['grant_refusals']) == 6 and len(r.data['cleanup']) == 6 and
                not r.data['remaining_outputs'] and not r.data['failures'] and r.data['first_failure'] is None and
                all(c['removed'] is True and c['absent'] is True and c['consumers'] == [] and
                    c['bytes'] > 0 and c['allocated_bytes'] > 0 for c in r.data['cleanup']), 'incomplete or unsafe smoke completion')
        r.data.update(status=PASSED, coverage=dict(commands=83, informed_histories=4, Source_emissions=2,
            Reference=8, native=24, C_exports=2, grant_denials=6, C_builds=6, retirements=6))
        r.save()
    except BaseException as exc:
        r.fail(exc, 'completion'); raise
    print(json.dumps(dict(status=PASSED, coverage=r.data['coverage']))); return 0


if __name__ == '__main__':
    raise SystemExit(main())
