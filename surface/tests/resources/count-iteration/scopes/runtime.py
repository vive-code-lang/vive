#!/usr/bin/env python3
"""Primary39 R2 Source/Reference/native replay; no context, edits, mutations or costs."""
import argparse
from copy import deepcopy
import hashlib
import importlib.util
import json
import os
from pathlib import Path
import stat
import sys

sys.dont_write_bytecode = True
ROOT = next(p for p in Path(__file__).resolve().parents if (p / 'AGENTS.md').is_file() and (p / 'surface/vive').is_file())
PACKET = 'surface/tests/resources/count-iteration/scopes/'
PUBLIC = PACKET + 'runtime.py'
CODECS = PACKET + 'runtime_codecs.py'
PLAN = PACKET + 'runtime_plan.py'
PREREQUISITES = PACKET + 'runtime_prerequisites.py'
ADMISSION = PACKET + 'admission.py'
LATCH = 'surface/tests/count-iteration/latch/runtime.py'
POSITIVE = 'surface/authoring/count-resource/runtime.py'
ADAPTER_DIR = 'surface/authoring/count-resource/'
OLD = 'surface/tests/resources/count-iteration/'
ADAPTER = '5d082c9142a4f1dfafbf8233c9741bfcb844e050'
TRANSPORT = 'd9cefe1b98b08d908433bfe20e99a087be62404a'
LEASE_QUALIFIER = PACKET + 'qualify_lease_adapter.py'
PASSED = 'passed-primary39-count-scope-Source-Reference-native'
FAILED = 'failed-primary39-count-scope-runtime'


def require(value, message):
    if not value:
        raise ValueError(message)


def load(path, name):
    require(path.resolve() == path and not path.is_symlink(), 'redirected helper')
    spec = importlib.util.spec_from_file_location(name, path)
    require(spec is not None and spec.loader is not None, 'missing helper loader')
    module = importlib.util.module_from_spec(spec); sys.modules[name] = module; spec.loader.exec_module(module)
    require(Path(module.__file__).resolve() == path, 'wrong helper origin')
    return module


def receiver_class(latch, positive, admission, codec, prerequisites, planner):
    rt = positive.rt; Base = latch.receiver_class(positive)
    class Receiver(Base):
        def __init__(self, args, tools, processes):
            args.phase = 'R2-primary-runtime'; args.fixture_revision = admission.FREEZE
            # This base initializer/guard does not run its old setup or tool baseline.
            super().__init__(args, tools, processes, None)
            self.root, self.codec = ROOT, codec
            self.declared = []; self.sources = []; self.scripts = {}; self.interfaces = {}
            self.data.update(format='count-scope-primary-runtime-1', status='running',
                actual_core_tools_built_from=admission.CORE_BUILD, original_histories=34,
                original_Reader=31, original_Lease=3, additive_histories=5,
                projections=[], raw_leaf_projections=[], payload_products=[], grant_refusals=[],
                limits='Finite frozen Reader31/Lease3 plus informed additive5. Scripted state is not '
                       'physical identity. No context/edit/mutation/cost, native theorem, async/SSH '
                       'or general resource claim. Actual Core tools remain b985.')
            self.save()

        def guard(self, phase):
            super().guard(phase)
            rt.same(self.git('status', '--porcelain', '--', PACKET), '', 'dirty R2 receiver/fixture dependency')

        def fail(self, error, stage):
            super().fail(error, stage); self.data['status'] = FAILED; self.save()

        def receipt(self, path, name):
            path = path.absolute(); info = path.lstat()
            require(path.resolve() == path and stat.S_ISREG(info.st_mode) and info.st_uid == os.getuid(), 'unsafe prerequisite')
            text = path.read_text()
            self.receipts[path] = (text, [info.st_dev, info.st_ino, info.st_size, info.st_mtime_ns, stat.S_IMODE(info.st_mode)])
            self.retain(self.out / 'prerequisites' / name, text, role='separately-qualified-prerequisite')
            return rt.decode(text)

        def setup(self):
            rt.same(self.args.core_tools_built_from, admission.CORE_BUILD, 'wrong actual Core tool pin')
            rt.same(self.args.core_source_review, self.args.source_revision, 'exact producing Core delta needs owner review')
            delta = self.git('diff', '--name-only', admission.CORE_BUILD, self.args.source_revision, '--', 'core').splitlines()
            rt.same(delta, admission.CORE_DELTA_PATHS, 'Core changed beyond owner-reviewed docs/host-text tests')
            for path in delta[2:]:
                rt.same(self.git('rev-parse', self.args.source_revision + ':' + path).strip(),
                    self.git('rev-parse', TRANSPORT + ':' + path).strip(), 'Core host-text test delta changed')
            self.retain(self.out / 'reviewed-Core-delta.patch',
                self.git('diff', admission.CORE_BUILD, self.args.source_revision, '--', 'core'), role='explicit-reviewed-Core-source-delta')
            self.data['reviewed_core_delta'] = dict(paths=delta, revision=self.args.core_source_review,
                basis='Owner-reviewed paired spec docs and pinned host-text regression fixtures; '
                      'Core implementation unchanged. This is not a rebuilt current Core tool claim.')
            helpers = [PUBLIC, CODECS, PLAN, PREREQUISITES, ADMISSION, LATCH, POSITIVE, latch.OLD,
                       latch.PROCESS, latch.REFERENCE, LEASE_QUALIFIER, PACKET + 'transport/check.py']
            for path in helpers:
                self.bind(self.args.source_revision, path)
            self.data['helper_inventory'] = helpers
            for path in ('core', 'surface/compiler', 'surface/tools', 'surface/vive'):
                self.data['source_objects'][path] = self.git('rev-parse', self.args.source_revision + ':' + path).strip()
            original_text = self.bind(admission.FREEZE, PACKET + 'matrix.json')
            extra_text = self.bind(admission.ADDITIONS, PACKET + 'additions/matrix.json')
            self.retain(self.out / 'inputs/original34.json', original_text, role='frozen-original34-literals')
            self.retain(self.out / 'inputs/additive5.json', extra_text, role='frozen-informed-additive5-literals')
            self.rows = codec.rows(rt.decode(original_text), rt.decode(extra_text))
            reader = self.bind(admission.READER, admission.READER_PATH)
            lease = self.bind(admission.PROVIDERS, PACKET + 'providers/lease.vive')
            self.providers = {}
            for kind, text in [('reader', reader), ('lease', lease)]:
                path = self.out / 'providers' / (kind + '.vive')
                self.retain(path, text, role='exact-native-declaring-provider', provider=kind)
                self.providers[kind] = path
            build = self.receipt(self.args.build_report, 'actual-Core-build.json')
            admission.build_provenance(build)
            self.data['build_provenance_review'] = dict(source=admission.CORE_BUILD, core_tree=admission.CORE_TREE,
                basis='Completed six-target owner-reviewed build receipt and guarded current tools; no historical inode requirement.')
            # Reuse qualified raw Leaf implementations only, never their application oracle.
            for path in (ADAPTER_DIR + 'adapters.py', OLD + 'reference.py'):
                self.bind(ADAPTER, path)
            self.adapter = load(ROOT / ADAPTER_DIR / 'adapters.py', '_r2_runtime_raw_adapter')
            require(Path(self.adapter._legacy.__file__).resolve() == ROOT / OLD / 'reference.py', 'wrong raw helper origin')
            raw_reader = self.receipt(self.args.reader_adapter_report, 'Reader-raw-qualified.json')
            prerequisites.reader(raw_reader, positive, self.adapter, ROOT)
            for path, text in raw_reader['inputs'].items():
                rt.same(text, self.bind(ADAPTER, path), 'qualified Reader raw input changed')
            raw_cases = rt.decode(self.bind(ADAPTER, ADAPTER_DIR + 'adapter-cases.json'))['cases']
            mapping = rt.decode(self.bind(ADAPTER, ADAPTER_DIR + 'adapter-fault-mapping.json'))
            probe = self.bind(ADAPTER, ADAPTER_DIR + 'adapter-probe.vive.inc')
            lease_module = load(ROOT / LEASE_QUALIFIER, '_r2_runtime_Lease_prerequisite')
            renamed, alpha = lease_module.rename_provider(reader)
            rt.same(renamed, lease, 'Lease differs beyond four frozen declaration lines')
            self.data['Lease_provider_alpha'] = alpha
            prerequisites.lease(self.receipt(self.args.lease_adapter_report, 'Lease-raw-qualified.json'),
                lease_module, latch, self.adapter, positive, raw_cases, mapping, probe, lease, ROOT)
            for path in ('result.c', 'driver.c', 'check.py'):
                self.bind(TRANSPORT, PACKET + 'transport/' + path)
            transport_module = load(ROOT / PACKET / 'transport/check.py', '_r2_runtime_transport_prerequisite')
            prerequisites.transport(self.receipt(self.args.transport_report, 'typed-transport-qualified.json'), transport_module, ROOT)
            self.transport = self.out / 'transport/result.c'
            self.retain(self.transport, self.bind(TRANSPORT, PACKET + 'transport/result.c'), role='qualified-direct-result-place-transport')
            self.observer = self.out / 'observer-tree' / ADAPTER_DIR / 'observer.c'
            for path in (ADAPTER_DIR + 'observer.c', OLD + 'observer.c'):
                self.retain(self.out / 'observer-tree' / path, self.bind(ADAPTER, path), role='qualified-real-file-observer')
            # Scripts are shared only for the same nominal provider and identical explicit controls.
            for row in self.rows:
                self.adapter._legacy.validate_script(row['provider'])
                key = row['provider_kind'] + ':' + codec.canonical(row['provider'])
                if key not in self.scripts:
                    kind = row['provider_kind']; ident = 'script-' + str(len(self.scripts)).zfill(2)
                    script = dict(id=ident, kind=kind, controls=row['provider'], path=self.out / 'scripted' / ident / 'provider.vive')
                    source = reader if kind == 'reader' else lease
                    transformed = self.adapter.transform_provider(source, row['provider'])
                    changes = positive.raw_leaf_projection(source, transformed, self.adapter._legacy)
                    self.retain(script['path'], transformed, role='qualified-raw-leaf-only-script', provider=kind)
                    self.data['raw_leaf_projections'].append(self.normalize(dict(id=ident, provider=kind,
                        controls=row['provider'], changes=changes)))
                    self.scripts[key] = script
            require(len(self.scripts) == 14, 'changed explicit provider/control grouping')
            for policy in ('keep', 'replace'):
                for template, entries in admission.MODULES.items():
                    revision = admission.ADDITIONS if template.startswith('additions/') else admission.FREEZE
                    text = admission.expand(self.bind(revision, PACKET + template), policy)
                    ident = template.removesuffix('.vive.in').replace('/', '-') + '-' + policy
                    source = dict(id=ident, path=self.out / 'sources' / (ident + '.vive'), text=text,
                        template=template, policy=policy, provider='lease' if template == 'lease.vive.in' else 'reader',
                        api=admission.public_api(text, entries))
                    self.retain(source['path'], text, role='fresh-frozen-policy-Source', policy=policy)
                    self.sources.append(source)
                    for entry in entries:
                        selected = [r for r in self.rows if r['template'] == template and r['entry'] == entry]
                        require(selected, 'public entry has no frozen runtime history')
                        arity = len(source['api']['functions'][entry]['parameters'])
                        require(all(len(r['inputs']) == arity for r in selected), 'frozen input/declaration arity mismatch')
                        for style in ('inline', 'shared'):
                            name = ident + '-' + entry + '-' + style
                            directory = self.out / 'units' / name
                            unit = dict(id=name, directory=directory, core=directory / 'generated.vive', source=source,
                                entry=entry, style=style, arity=arity, rows=selected, groups=[])
                            for key, script in self.scripts.items():
                                rows = [r for r in selected if r['provider_kind'] + ':' + codec.canonical(r['provider']) == key]
                                if rows:
                                    unit['groups'].append(dict(script=script, rows=rows,
                                        path=self.out / 'reference' / name / script['id'] / 'client.vive'))
                            self.units.append(unit)
            require(len(self.sources) == 18 and len(self.units) == 48 and sum(len(u['rows']) for u in self.units) == 156 and
                sum(len(u['groups']) for u in self.units) == 112, 'changed primary grouping')
            self.plan, actor_counts = planner.build(self, latch)
            self.data['planned_actors'] = self.normalize(self.plan)
            self.data['coverage'] = dict(commands=len(self.plan), actor_counts=actor_counts,
                original_Reader=31, original_Lease=3, additive=5, Reference=156, native=468,
                exports=48, C_builds=144, retirements=144, grant_refusals=144)
            self.save()

        def run(self, spec):
            # The reviewed shared launcher records before launch, bounds owned groups,
            # captures partial build identity and uses the requested cwd (Lean runs in core/).
            return positive.Qualifier.run(self, spec)

    return Receiver


def execute(r, latch, positive, admission):
    rt = positive.rt; codec = r.codec
    for spec in r.plan:
        r.current_stage = spec['label']; kind = spec['kind']
        unit = next((u for u in r.units if u['id'] == spec.get('unit')), None)
        group = next((g for g in unit['groups'] if g['script']['id'] == spec.get('group')), None) if unit else None
        source = unit['source'] if unit else next((s for s in r.sources if s['id'] == spec.get('source')), None)
        if kind == 'emit':
            unit['directory'].mkdir(mode=0o700, parents=True, exist_ok=False)
        if spec.get('project') and kind == 'admit':
            projected, changes = rt.project_imports(r.regular(unit['core']), str(unit['core']), str(group['path']),
                str(r.providers[source['provider']]), str(group['script']['path']))
            require(len(changes) == 1, 'Reference projection changed more than the one provider import')
            r.retain(group['path'], projected, role='fresh-product-reversible-import-only-projection', unit=unit['id'])
            r.data['projections'].append(r.normalize(dict(unit=unit['id'], group=group['script']['id'],
                changes=changes, original=str(unit['core']), projected=str(group['path']), fresh_Source_product=True)))
        text = r.run(spec)
        if kind == 'Source-check':
            value = rt.decode(text)
            rt.same((value['status'], value['profile'], value['core_admission']), ('checked', 'scalar-0', 'not-run'), 'wrong Source admission')
        elif kind == 'api':
            value = rt.decode(text); expected = deepcopy(source['api'])
            expected['fingerprint'] = hashlib.sha256(codec.canonical(expected).encode()).hexdigest()
            rt.same(value, expected, 'independent public declaration/ABI changed')
            r.data['APIs'].append(dict(source=source['id'], actual=value))
        elif kind == 'emit':
            rt.same(text, '', 'file emission wrote stdout')
            r.retain(unit['core'], role='fresh-Source-product', unit=unit['id'])
            r.retain(unit['directory'] / 'source-map.json', role='authored-source-map', unit=unit['id'])
            mapping = rt.decode(r.regular(unit['directory'] / 'source-map.json'))
            require(mapping['source'] == source['path'].name and mapping['mappings'], 'missing authored map')
            needs_read = (source['template'], unit['entry']) in {
                ('reader.vive.in', 'run'), ('worker.vive.in', 'via_worker'), ('lease.vive.in', 'run'),
                ('additions/assignment.vive.in', 'assign'), ('additions/endpoint-guard.vive.in', 'endpoint'),
                ('additions/captured-local.vive.in', 'capture')}
            facts = codec.payload_guards(r.regular(unit['core']), mapping, needs_read, source['text'])
            r.data['payload_products'].append(dict(unit=unit['id'], actual=facts))
        elif kind == 'admit':
            require(text.startswith('checked '), 'missing actual Core admission')
        elif kind == 'snapshot':
            value = r.normalize(rt.decode(text)); path = r.norm(spec['path'])
            rt.same((value['entry'], value['version'], value['sources']),
                (path, 1, rt.checked_sources(path, r.data['files'])), 'snapshot lost exact retained source closure')
            if spec['subject'] in ('provider', 'script'):
                codec.provider_abi(value['interface'], spec['provider'])
                if spec['subject'] == 'provider' and spec['provider'] not in r.interfaces:
                    r.interfaces[spec['provider']] = value['interface']
                else:
                    rt.same(value['interface'], r.interfaces[spec['provider']], 'provider/script public contract changed')
            else:
                codec.check_core_abi(value['interface'], unit['arity'])
                if spec['subject'] == 'client':
                    r.interfaces[unit['id']] = value['interface']
                else:
                    rt.same(value['interface'], r.interfaces[unit['id']], 'import-only projection changed interface')
        elif kind == 'Reference':
            actual = [rt.decode(line) for line in text.splitlines()]
            expected = [codec.reference_literal(row, source['policy']) for row in group['rows']]
            require(codec.canonical(actual) == codec.canonical(expected), 'Reference literal mismatch or Fault coerced into trap')
            for row, value in zip(group['rows'], actual):
                r.data['observations'].append(dict(backend='Reference', unit=unit['id'], cohort=row['cohort'],
                    provider=row['provider_kind'], case=row['id'], actual=value))
        elif kind == 'grant-denial':
            require('requires host trust for declaring module ' + repr(r.norm(r.providers[source['provider']])) in
                r.data['commands'][-1]['stderr'],
                    'denied wrong provider authority')
            r.data['grant_refusals'].append(dict(unit=unit['id'], category=spec['category']))
        elif kind == 'export':
            codec.check_c_abi(text, unit['arity'])
            r.retain(unit['directory'] / 'generated.c', text, role='actual-typed-C-export', unit=unit['id'])
        elif kind == 'build':
            rt.same(text, '', 'C compiler wrote stdout')
            require(Path(spec['binary']) in r.binary_facts, 'completed native output lacks identity')
        elif kind == 'native':
            row = next(row for row in unit['rows'] if row['id'] == spec['case']); raw = rt.decode(text)
            projected = codec.check_native(raw, row, source['policy'])
            r.data['observations'].append(dict(backend='native', unit=unit['id'], mode=spec['mode'],
                cohort=row['cohort'], provider=row['provider_kind'], case=row['id'], actual_raw=raw, actual_Result=projected))
            if spec['retire']:
                r.retire(Path(spec['binary']), spec['label'])
        elif kind == 'version':
            require(bool(text.strip()), 'missing actual tool version')
        r.validated.append(spec['label']); r.data['validated_stages'].append(spec['label']); r.save()


def finish(r, positive):
    rt = positive.rt
    rt.same(r.data['validated_stages'], [s['label'] for s in r.plan], 'missing validated primary actor')
    require(len(r.data['commands']) == 1358 and len(r.declared) == 1358 and
        len(r.data['projections']) == 112 and len(r.data['payload_products']) == 48 and
        len(r.data['grant_refusals']) == 144 and len(r.data['cleanup']) == 144 and
        r.data['first_failure'] is None and r.data['failures'] == [] and r.data['remaining_outputs'] == [],
        'incomplete primary qualification/retirement')
    for kind, expected in [('Reference', 156), ('native', 468)]:
        require(sum(o['backend'] == kind for o in r.data['observations']) == expected, 'missing actual primary observations')
    for command, intended in zip(r.data['commands'], r.declared):
        require(command['outcome'] == 'completed' and all(command[k] == v for k, v in intended.items()), 'changed declared actor')
    require(all(c['removed'] and c['absent'] and not c['consumers'] for c in r.data['cleanup']), 'unsafe/incomplete retirement')
    for row in r.data['files']:
        rt.same(r.norm(r.regular(r.physical(row['path']))), row['text'], 'retained evidence changed')
    r.data['status'] = PASSED; r.save()


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ('source-revision', 'core-tools-built-from', 'core-source-review', 'lake', 'build-report',
                 'reader-adapter-report', 'lease-adapter-report', 'transport-report', 'artifacts'):
        parser.add_argument('--' + name, required=True, type=Path if name.endswith('report') or name == 'artifacts' else str)
    parser.add_argument('--cc', default='clang'); args = parser.parse_args(argv)
    require(Path(__file__).resolve() == ROOT / PUBLIC, 'review/promote/commit draft before qualification')
    latch = load(ROOT / LATCH, '_r2_runtime_latch')
    positive = load(ROOT / POSITIVE, '_r2_runtime_retirement'); rt = positive.rt
    admission = load(ROOT / ADMISSION, '_r2_runtime_admission_codec')
    codec = load(ROOT / CODECS, '_r2_runtime_literal_codecs')
    prerequisites = load(ROOT / PREREQUISITES, '_r2_runtime_prerequisites')
    planner = load(ROOT / PLAN, '_r2_runtime_plan')
    processes = load(ROOT / latch.PROCESS, '_r2_runtime_processes')
    rt.immutable(args.source_revision); rt.immutable(args.core_tools_built_from)
    tools = dict(python=rt.executable(sys.executable), lake=rt.executable(args.lake), cc=rt.executable(args.cc))
    r = receiver_class(latch, positive, admission, codec, prerequisites, planner)(args, tools, processes); error = None
    try:
        r.guard('initial'); r.setup(); execute(r, latch, positive, admission)
    except BaseException as exc:
        error = exc; r.fail(exc, getattr(r, 'current_stage', 'setup'))
    finally:
        for binary in r.owned:
            if binary.exists() or binary.is_symlink():
                try:
                    r.retire(binary, 'failure-finalization')
                except BaseException as exc:
                    if error is None: error = exc
                    r.fail(exc, 'retirement')
        r.data['remaining_outputs'] = [r.norm(p) for p in r.owned if p.exists() or p.is_symlink()]
        r.data['recovered_bytes'] = sum(c['bytes'] for c in r.data['cleanup'])
        r.data['recovered_allocated_bytes'] = sum(c['allocated_bytes'] for c in r.data['cleanup'])
        try:
            r.guard('final')
        except BaseException as exc:
            if error is None: error = exc
            r.fail(exc, 'final-guard')
        r.save()
    if error is not None: raise error
    try:
        finish(r, positive)
    except BaseException as exc:
        r.fail(exc, 'seal'); raise
    print(json.dumps(dict(status=PASSED, coverage=r.data['coverage'], recovered_allocated_bytes=r.data['recovered_allocated_bytes'])))


if __name__ == '__main__':
    main()
