#!/usr/bin/env python3
"""Qualify the informed two-export owner/count source-cost diagnostic.

Intended public path: surface/authoring/count-resource/runtime.py.
No token/performance accounting. Original20 and informed36 stay distinct.
"""
import argparse
from copy import deepcopy
import hashlib
import importlib.util
import json
import os
from pathlib import Path
import resource
import stat
import sys
import time

if len(sys.argv) > 1 and sys.argv[1] == '--_exec':
    resource.setrlimit(resource.RLIMIT_CORE, (0, 0))
    os.execv(sys.argv[2], sys.argv[2:])

ROOT = Path(__file__).resolve().parents[3]
OLD = 'surface/tests/resources/count-iteration/'
HERE = 'surface/authoring/count-resource/'
BASE = '7a9aa1b858579e54110695b1252e3bf868365551'
MANUAL = '0f01694437f9d7fc911b1e63668ede235fd0d37d'
BOUNDARY = '4ae304636052fab711414f4c5d3c43a6e1f46b68'
CORE = 'a603557438004418a81ffba1eeaae8262180434d'
PROVIDER = OLD + 'preserved/provider.vive'
EDITORIAL = ['core/spec/SPEC.html', 'core/spec/SPEC.md']
PROFILE = 'cost-close-payload-v1'
PASSED = 'passed-informed-owner-count-two-export-56'
MODES = dict(O0=['-O0'], O2=['-O2'], sanitized=['-O1', '-g',
    '-fsanitize=address,undefined', '-fno-sanitize-recover=all', '-fno-omit-frame-pointer'])
COVERAGE = dict(original_histories=20, informed_boundaries=36, treatments=3,
    Source_checks=1, Source_APIs=3, Source_emissions=4, manual_graphs=1,
    manual_entries=2, scripted_providers=14, Reference_projections=57,
    Reference_batches=57, Reference=168, native=504, builds=18, retirements=18,
    commands=763)


def require(value, message):
    if not value: raise ValueError(message)


def load(path, name):
    require(path.resolve() == path and not path.is_symlink(), 'redirected helper origin')
    spec = importlib.util.spec_from_file_location(name, path)
    require(spec is not None and spec.loader is not None, 'missing explicit helper loader')
    module = importlib.util.module_from_spec(spec); sys.modules[name] = module
    spec.loader.exec_module(module)
    require(Path(module.__file__).resolve() == path, 'wrong loaded helper origin')
    return module


rt = load(ROOT / OLD / 'runtime.py', '_owner_count_cost_base_runtime')
require(rt.ROOT == ROOT, 'base helper has another repository root')


def canonical(value):
    return json.dumps(value, sort_keys=True, separators=(',', ':'), allow_nan=False)


def api_literal(entry):
    domains = dict(Count=[0, 3], Mode=[0, 5], Byte=[0, 63], Small=[0, 3],
                   Total=[0, 255], Code=[0, 63], Done=[0, 0])
    if entry: domains = {k: v for k, v in domains.items() if k not in ('Small', 'Done')}
    value = dict(profile='scalar-0', module='retained_reader_loops', domains=domains,
        functions={name: dict(parameters=[['limit', 'Count'], ['mode', 'Mode'], ['value', 'Byte']],
            result='Report') for name in ((entry,) if entry else ('run', 'early'))},
        sums=dict(Report=[['Ok', ['Total']], ['Read', ['Code']], ['Cleanup', ['Code']],
                          ['Both', ['Code', 'Code']], ['Open', ['Code']]]))
    return dict(value, fingerprint=hashlib.sha256(canonical(value).encode()).hexdigest())


class Qualifier(rt.Receiver):
    def __init__(self, args, helpers, tools):
        self.binary_facts, self.retired, self.baseline_files = {}, set(), {}
        super().__init__(args, helpers, tools)
        self.source = self.out / 'source/source.vive'
        self.provider = self.out / 'tree' / PROVIDER
        self.manual = self.out / 'tree' / HERE / 'control.vive'
        self.observer = self.out / 'tree' / HERE / 'observer.c'
        self.rows, self.units, self.scripts, self.plan = [], [], {}, []
        self.validated, self.declared, self.expected_files = [], [], {}
        self.data.update(format='count-resource-cost-runtime-1', first_failure=None,
            adapter_profile=PROFILE, coverage=deepcopy(COVERAGE), validated_stages=[],
            retirement_inspection_retries=[],
            mutation_controls='separate-unrun-gate',
            limits='Informed finite word-protocol diagnostic with opaque Reader custody; '
                'not full static nominal equivalence, tokens, timing, size, native proof or whole-agent acceptance.')
        for key in ('X2_API', 'input_objects'): self.data.pop(key, None)
        self.save()

    def guard(self, phase):
        super().guard(phase)
        rt.same(self.git('status', '--porcelain', '--', HERE), '', 'dirty cost-diagnostic sources')
        if hasattr(self, 'adapt'):
            rt.same(str(Path(self.adapt.__file__).resolve()), str(ROOT / HERE / 'adapters.py'), 'adapter origin changed')
            rt.same(str(Path(self.adapt._legacy.__file__).resolve()), str(ROOT / OLD / 'reference.py'), 'legacy adapter origin changed')
        for path, facts in self.binary_facts.items():
            if path in self.retired: continue
            rt.same(self.binary_identity(path), facts, 'owned executable changed')
        for path, facts in self.baseline_files.items():
            info = path.lstat()
            require(path.resolve() == path and stat.S_ISREG(info.st_mode), 'baseline receipt redirected')
            rt.same([info.st_dev, info.st_ino, info.st_size, info.st_mtime_ns, stat.S_IMODE(info.st_mode)],
                    facts, 'baseline receipt identity changed')

    def binary_identity(self, path):
        info = path.lstat()
        require(path.resolve() == path and stat.S_ISREG(info.st_mode) and info.st_uid == os.getuid()
            and info.st_nlink == 1, 'unsafe native output')
        return [info.st_dev, info.st_ino, info.st_size, info.st_mtime_ns, stat.S_IMODE(info.st_mode)]

    def retire(self, binary, label):
        # A newborn/exiting unrelated process can temporarily expose neither
        # exe nor cmdline. Reinspect; never interpret that as no consumer.
        # Identity is revalidated after each pause, before any unlink attempt.
        prefix = 'cannot inspect same-UID process identity before output retirement: '
        for attempt in range(4):
            if binary.exists() or binary.is_symlink():
                require(binary in self.binary_facts, 'output lacks a completed producer identity')
                rt.same(self.binary_identity(binary), self.binary_facts[binary], 'output identity changed before cleanup')
            try:
                super().retire(binary, label)
                self.retired.add(binary)
                return
            except ValueError as error:
                if not str(error).startswith(prefix) or attempt == 3:
                    raise
                self.data['retirement_inspection_retries'].append(dict(path=self.norm(binary),
                    after=label, attempt=attempt+1, reason=str(error), wait_ms=25))
                self.save()
                time.sleep(0.025)

    def fail(self, error, stage):
        failure = dict(stage=stage, type=type(error).__name__, message=self.norm(error))
        if self.data['first_failure'] is None: self.data['first_failure'] = deepcopy(failure)
        self.data['failures'].append(failure); self.data['status'] = 'failed-informed-owner-count'
        self.save()

    def input(self, revision, path):
        text = self.git('show', revision + ':' + path)
        rt.same(self.regular(ROOT / path), text, 'frozen/current input differs: ' + path)
        self.protected[ROOT / path] = text
        row = dict(path=path, revision=revision,
            blob=rt.immutable(self.git('rev-parse', revision + ':' + path).strip()), text=text)
        self.data.setdefault('source_inputs', []).append(row)
        return text

    def keep(self, path, text=None, **facts):
        label = self.norm(path)
        require(label not in self.expected_files, 'duplicate declared artifact')
        self.expected_files[label] = deepcopy(facts)
        self.retain(path, text, **facts)

    def run(self, spec):
        self.guard('before:' + spec['label'])
        binary = Path(spec['binary']) if spec.get('binary') else None
        if spec['kind'] == 'build':
            require(not binary.exists() and not binary.is_symlink(), 'preexisting native output')
            self.owned.append(binary)
        command = dict(label=spec['label'], kind=spec['kind'], argv=list(map(str, spec['argv'])),
            cwd=str(spec.get('cwd', ROOT)), timeout=300 if spec['kind'] in ('build', 'Reference') else 180,
            outcome='attempted')
        command['launcher_argv'] = [self.tools['python'], str(Path(__file__).resolve()), '--_exec', *command['argv']]
        self.declared.append({k: deepcopy(command[k]) for k in
            ('label', 'kind', 'argv', 'cwd', 'timeout', 'launcher_argv')})
        self.data['commands'].append(command); self.save()
        try:
            process = self.h['processes'].run_process(command['launcher_argv'], cwd=command['cwd'],
                timeout=command['timeout'], env={**os.environ, **rt.ENV})
        except BaseException as error:
            command.update(outcome=type(error).__name__, stdout=self.norm(getattr(error, 'stdout', '') or ''),
                stderr=self.norm(getattr(error, 'stderr', '') or '')); self.save()
            if spec['kind'] == 'build' and (binary.exists() or binary.is_symlink()):
                try: self.binary_facts[binary] = self.binary_identity(binary)
                except BaseException as capture_error:
                    self.data.setdefault('output_capture_errors', []).append(self.norm(capture_error)); self.save()
            raise
        command.update(outcome='completed', returncode=process.returncode,
            stdout=self.norm(process.stdout), stderr=self.norm(process.stderr)); self.save()
        if spec['kind'] == 'build' and (binary.exists() or binary.is_symlink()):
            self.binary_facts[binary] = self.binary_identity(binary)
        self.guard('after:' + spec['label'])
        expected_code = 1 if spec['kind'] == 'grant-denial' else 0
        require(type(process.returncode) is int and process.returncode == expected_code,
                'process failed rather than expected semantic result: ' + spec['label'])
        if expected_code:
            require(not process.stdout and 'requires host trust' in process.stderr, 'wrong grant refusal')
        else: require(not process.stderr, 'unexpected actor stderr: ' + spec['label'])
        return process.stdout

    def setup(self):
        for value, intended in ((self.args.core_tools_built_from, CORE), (self.args.manual_revision, MANUAL),
                                (self.args.boundary_revision, BOUNDARY)):
            rt.same(value, intended, 'changed selected immutable input')
        changed = self.git('diff', '--name-only', CORE, self.args.source_revision, '--', 'core').splitlines()
        rt.same(changed, EDITORIAL, 'Core differs beyond reviewed editorial specs')
        self.data['reviewed_core_editorial_delta'] = [dict(path=p,
            before=self.git('rev-parse', CORE + ':' + p).strip(),
            after=self.git('rev-parse', self.args.source_revision + ':' + p).strip(),
            diff=self.git('diff', CORE, self.args.source_revision, '--', p)) for p in EDITORIAL]
        own = Path(__file__).resolve().relative_to(ROOT).as_posix()
        paths = [own, OLD+'runtime.py', *rt.HELPER_PATHS.values(), 'surface/tests/results/Reference.lean', HERE+'adapters.py']
        for p in paths: self.input(self.args.source_revision, p)
        self.adapt = load(ROOT / HERE / 'adapters.py', '_owner_count_cost_adapter')
        require(Path(self.adapt._legacy.__file__).resolve() == ROOT / OLD / 'reference.py',
                'adapter imported an unreviewed legacy helper')
        self.data['helper_objects'] = {row['path']: row['blob'] for row in self.data['source_inputs']}
        self.data['source_objects'] = {p: self.git('rev-parse', self.args.source_revision+':'+p).strip()
            for p in rt.DEPENDENCIES if p not in rt.INITIALIZERS}
        source = self.input(BASE, OLD+'legacy/candidate.vive')
        old_text = self.input(BASE, OLD+'legacy/observations.json')
        provider = self.input(BASE, PROVIDER)
        control = self.input(MANUAL, HERE+'control.vive')
        boundaries = self.input(BOUNDARY, HERE+'boundaries/cases.json')
        self.keep(self.source, source, role='unchanged-frozen-Source')
        self.keep(self.provider, provider, role='unchanged-frozen-provider')
        self.keep(self.manual, control, role='exact-handwritten-Core')
        self.keep(self.out/'fixtures/original20.json', old_text, role='frozen-original20')
        self.keep(self.out/'fixtures/boundaries36.json', boundaries, role='frozen-informed36')
        require(rt.imported_paths(PROVIDER, provider) == [], 'Reader provider acquired an unbound import')
        rt.same(rt.imported_paths(HERE+'control.vive', control), [PROVIDER], 'manual closure changed')
        for path in (HERE+'observer.c', OLD+'observer.c'):
            self.keep(self.out/'tree'/path, self.input(self.args.source_revision, path), role='physical-observer')
        original, additions = rt.decode(old_text), rt.decode(boundaries)
        rt.same((len(original['cases']), additions['new_rows'], additions['required_adapter_profile']),
                (20, 36, PROFILE), 'changed literal cohorts/profile')
        for cohort, rows in (('original20', original['cases']), ('informed36', additions['cases'])):
            for raw in rows:
                row = deepcopy(raw); row['cohort'] = cohort
                require(row['entry'] in ('run', 'early') and len(row['inputs']) == 3, 'invalid literal entry/arity')
                require(all(type(n) is int and 0 <= n < 2**64 for n in row['inputs']), 'invalid uint64 inputs')
                self.h['reference'].validate_script(row['provider'])
                ref = dict(inputs=row['inputs'], **row['expected_public'])
                require(type(ref['ok']) is bool and ref['fault'] is None
                    and len(ref['words']) == (3 if ref['ok'] else 0), 'invalid literal public outcome')
                rt.same(row.get('expected_reference', row.get('expected_Reference')), ref, 'Reference literal mismatch')
                row['reference_literal'] = ref
                row['native_literal'] = (self.h['contract'].native_expected(row) if cohort == 'original20'
                                          else deepcopy(row['expected_native']))
                if cohort == 'informed36':
                    rt.same(row['native_argv'], self.h['contract'].native_arguments(row), 'native input tape mismatch')
                self.rows.append(row)
        require(len(self.rows) == len({row['id'] for row in self.rows}) == 56, 'changed/duplicate histories')
        for row in self.rows:
            key = canonical(row['provider'])
            if key not in self.scripts:
                label = 'provider-' + str(len(self.scripts)).zfill(2)
                path = self.out/'scripted'/label/'provider.vive'
                text = self.adapt.transform_provider(provider, row['provider'])
                changes = raw_leaf_projection(provider, text, self.h['reference'])
                # The approved transform owns the raw leaves; all other bytes must restore exactly.
                legacy = self.h['reference'].transform_provider(provider, row['provider'], family='vloop')
                if row['provider']['close_code'] == 0 or row['provider']['open_refused'] or row['provider']['close_refused']:
                    rt.same(text, legacy, 'default/ordinary-refused adapter semantics changed')
                self.keep(path, text, role='scripted-raw-leaf-provider', provider=label)
                self.scripts[key] = dict(id=label, path=path, controls=deepcopy(row['provider']), changes=changes)
        self.data['raw_leaf_projections'] = self.normalize([dict(id=s['id'], path=str(s['path']),
            original=str(self.provider), controls=s['controls'], changes=s['changes']) for s in self.scripts.values()])
        for treatment in ('inline', 'shared', 'manual'):
            for entry in ('run', 'early'):
                name = treatment+'-'+entry; directory = self.out/'units'/name
                rows = [row for row in self.rows if row['entry'] == entry]
                core = self.manual if treatment == 'manual' else directory/'generated.vive'
                groups = []
                for key, script in self.scripts.items():
                    selected = [row for row in rows if canonical(row['provider']) == key]
                    if selected: groups.append(dict(script=script, rows=selected,
                        path=self.out/'reference'/name/script['id']/'client.vive'))
                self.units.append(dict(id=name, treatment=treatment, entry=entry, directory=directory,
                    core=core, procedure=entry if treatment == 'manual' else 'surface_export',
                    rows=rows, groups=groups, outputs=3))
        require(len(self.scripts) == 14 and sum(len(u['groups']) for u in self.units) == 57,
                'changed provider grouping')
        self.adapter_prerequisite()
        self.tool_baseline()
        self.plan = planned_actors(self)
        self.data['planned_actors'] = self.normalize(self.plan)
        dynamic = {'status', 'commands', 'git_commands', 'guards', 'files', 'projections', 'cleanup',
                   'failures', 'first_failure', 'remaining_outputs', 'validated_stages', 'recovered_bytes',
                   'recovered_allocated_bytes', 'retirement_inspection_retries'}
        self.setup_metadata = self.normalize({k: v for k, v in self.data.items() if k not in dynamic})
        self.setup_git = deepcopy(self.data['git_commands']); self.save()

    def normalize(self, value):
        return rt.decode(self.norm(json.dumps(value, allow_nan=False)))

    def adapter_prerequisite(self):
        path = self.args.adapter_report.absolute()
        require(path.resolve() == path and path.is_relative_to(ROOT/'.local') and not path.is_symlink(),
                'adapter report must be a canonical local artifact')
        text = self.regular(path); data = rt.decode(text)
        require(data['format'] == 'count-resource-cost-adapter-qualification-1'
            and data['status'] == 'passed-direct-raw-leaf-controls' and data['failures'] == []
            and data['language_client_executed'] is False and data['counts_executed'] is False,
            'adapter prerequisite has not passed independently')
        rt.same((data['source_revision'], data['actual_core_tools_built_from'], data['reviewed_core_difference']),
            (self.args.adapter_revision, CORE, EDITORIAL), 'adapter prerequisite source/Core mismatch')
        inputs = [HERE+n for n in ('adapters.py','observer.c','adapter-probe.c','adapter-probe.vive.inc',
            'adapter-cases.json','adapter-fault-mapping.json','qualify_adapters.py')]
        inputs += [OLD+n for n in ('reference.py','observer.c','preserved/provider.vive')]
        inputs += ['surface/tests/results/Reference.lean','surface/tests/cross_layer/processes.py']
        rt.same(sorted(data['inputs']), sorted(inputs), 'adapter prerequisite input inventory differs')
        for name in inputs: rt.same(data['inputs'][name], self.input(self.args.adapter_revision, name), 'adapter source binding changed')
        validate_adapter_receipt(data, self.tools, self.adapt, ROOT)
        self.protected[path] = text
        self.keep(self.out/'prerequisites/adapters-report.json', text, role='separate-qualified-adapter-receipt')
        self.data['adapter_prerequisite'] = dict(path=self.norm(path), revision=self.args.adapter_revision,
            commands=65, observations=34, retirements=6, inputs=12)

    def tool_baseline(self):
        path = self.args.primary_report.absolute(); info = path.lstat()
        require(path.resolve() == path and path.is_relative_to(ROOT/'.local') and stat.S_ISREG(info.st_mode)
            and info.st_uid == os.getuid() and stat.S_IMODE(info.st_mode) in (0o600, 0o644), 'unsafe primary receipt')
        baseline = rt.decode(path.read_text())
        rt.same((baseline['source_revision'], baseline['core_tools_built_from'], baseline['status'], baseline['failures']),
            ('df1622d504fb864ca6b897398e3be3e5f260bbe6', CORE, rt.PASSED, []), 'wrong primary tool baseline')
        for current, facts in self.tool_files.items():
            matched = [value for name, value in baseline['tool_files'].items()
                if self.physical(name).resolve() == current.resolve()]
            require(len(matched) == 1, 'tool absent/ambiguous in actual primary baseline')
            rt.same(facts, matched[0], 'actual tool identity changed since the primary campaign')
        self.baseline_files[path] = [info.st_dev, info.st_ino, info.st_size, info.st_mtime_ns, stat.S_IMODE(info.st_mode)]
        directory = ROOT/'.local/object-model-research/count-resource-development'
        build_text, log = (directory/'r1-build-source.json').read_text(), (directory/'r1-build.log').read_text()
        build = rt.decode(build_text)
        rt.same((build['status'], build['actual_core_tools_built_from'], build['core_tree']),
            ('built', CORE, self.git('rev-parse', CORE+':core').strip()), 'wrong actual Core build provenance')
        require(all(name in build['tools'] for name in ('vive', 'declarations', 'nativeC'))
            and log == 'Build completed successfully.\n', 'incomplete actual Core build record')
        self.keep(self.out/'prerequisites/build-source.json', build_text, role='actual-Core-build-record')
        self.keep(self.out/'prerequisites/build.log', log, role='actual-Core-build-log')
        self.data['primary_tool_baseline'] = dict(path=self.norm(path), source_revision=baseline['source_revision'],
            core_tools_built_from=CORE, tool_files=deepcopy(baseline['tool_files']),
            identity=self.baseline_files[path], limits='Recorded build provenance and file identities, not a cryptographic build proof or a new primary audit.')


def planned_actors(r):
    """Complete ordered command plan, determined before the first client actor."""
    result = []; core = ROOT/'core/.lake/build/bin'; lake = r.tools['lake']
    def add(label, kind, argv, **facts):
        result.append(dict(label=label, kind=kind, argv=list(map(str, argv)), **facts))
    def snapshot(label, path, **facts):
        add(label+'-check', 'admit', [core/'vive', 'check', path], **facts)
        add(label+'-snapshot', 'snapshot', [core/'declarations', '--snapshot', path], path=str(path),
            **{k: v for k, v in facts.items() if k != 'project'})
    add('lean-version', 'lean-version', [lake, 'env', 'lean', '--version'], cwd=str(ROOT/'core'))
    add('cc-version', 'cc-version', [r.tools['cc'], '--version'])
    snapshot('provider-before', r.provider, subject='provider')
    options = ['--core-library', r.provider, '--core-query', 'compiled', '--lake', lake]
    add('Source-check', 'Source-check', [r.tools['python'], ROOT/'surface/vive', 'check', r.source, *options])
    for entry in (None, 'run', 'early'):
        add('Source-api-'+(entry or 'full'), 'api', [r.tools['python'], ROOT/'surface/vive', 'api', r.source,
            *(['--entry', entry] if entry else []), *options], entry=entry)
    snapshot('manual-graph', r.manual, subject='manual')
    for script in r.scripts.values(): snapshot(script['id'], script['path'], subject='script')
    for unit in r.units:
        label, location = unit['id'], unit['directory']
        if unit['treatment'] != 'manual':
            add(label+'-emit', 'emit', [r.tools['python'], ROOT/'surface/vive', 'emit-core-export', r.source,
                '--entry', unit['entry'], '--calls', unit['treatment'], '--export-name', 'surface_export',
                '--output', unit['core'], '--map', location/'source-map.json', *options], unit=label)
            snapshot(label, unit['core'], subject='client', unit=label)
        for group in unit['groups']:
            prefix = label+'-'+group['script']['id']
            snapshot(prefix+'-projection', group['path'], subject='projection', unit=label,
                     group=group['script']['id'], project=True)
            add(prefix+'-Reference', 'Reference', [lake, 'env', 'lean', '--run', ROOT/'surface/tests/results/Reference.lean',
                group['path'], unit['procedure'], *[','.join(map(str, row['inputs'])) for row in group['rows']]],
                cwd=str(ROOT/'core'), unit=label, group=group['script']['id'])
        export = [core/'nativeC', 'export', unit['core'], unit['procedure'], 'vive_loop']
        add(label+'-missing-grant', 'grant-denial', export)
        add(label+'-wrong-grant', 'grant-denial', [*export, '--trust-foreign-module', r.source])
        add(label+'-export', 'export', [*export, '--trust-foreign-module', r.provider], unit=label)
        for mode, flags in MODES.items():
            binary = location/(mode+'.bin')
            add(label+'-'+mode+'-build', 'build', [r.tools['cc'], '-std=c11', *flags, '-DVIVE_OBSERVER_REPORT',
                '-I', ROOT/'core/runtime', location/'generated.c', r.observer, '-o', binary], binary=str(binary))
            for index, row in enumerate(unit['rows']):
                add(label+'-'+mode+'-'+row['id'], 'native', [binary, *map(str, r.h['contract'].native_arguments(row))],
                    unit=label, row=row['id'], binary=str(binary), retire=index == len(unit['rows'])-1)
    snapshot('provider-after', r.provider, subject='provider')
    require(len(result) == len({row['label'] for row in result}) == COVERAGE['commands'], 'changed complete actor plan')
    return result


def raw_leaf_projection(original, scripted, reference):
    restored, changes = scripted, []
    for name, signature in reference.SIGNATURES.items():
        header = f'private proc {name} {signature}\n'
        require(restored.count(header) == 1, 'scripted raw leaf is not unique')
        start = restored.index(header); end = restored.find('\nend\n', start)
        require(end != -1, 'unterminated scripted raw leaf'); end += len('\nend\n')
        before = f'private foreign trusted nounwind proc {name} c vloop_{name[4:]} {signature}\n'
        after = restored[start:end]
        changes.append(dict(name=name, before=before, after=after))
        restored = restored[:start] + before + restored[end:]
    rt.same(restored, original, 'scripted provider changed non-raw-leaf bytes')
    return changes


def validate_adapter_receipt(data, tools, adapter, root):
    """Recount the actual raw gate. Fault paths come from original argv, not report location."""
    inputs, commands = data['inputs'], data['commands']
    cases = rt.decode(inputs[HERE+'adapter-cases.json'])['cases']
    mapping = rt.decode(inputs[HERE+'adapter-fault-mapping.json'])
    require(len(commands) == 65 and len(data['observations']) == 34 and len(data['retirements']) == 6,
            'incomplete adapter gate')
    # The first build follows two identities and seven macro refusals. Its argv
    # retains the original out path even when this report has been relocated.
    original_root = Path(commands[9]['argv'][-1]).parent
    require(original_root.is_absolute() and original_root.is_relative_to(root/'.local')
        and '..' not in original_root.parts, 'unbound adapter original output basis')
    expected, observations, sources, binaries = [], [], {}, []
    def add(label, argv, *, cwd=root, environment=None, refusal=False, expected_value=None):
        expected.append(dict(label=label, argv=list(map(str, argv)), cwd=str(cwd),
            environment=environment or {}, refusal=refusal, expected_value=expected_value))
    add('cc-version', [tools['cc'], '--version'])
    add('lean-version', [tools['lake'], 'env', 'lean', '--version'], cwd=root/'core')
    for name, defines in [('none', []), ('preheader', ['-DVIVE_OBSERVER_PREHEADER']),
        ('m1', ['-DVIVE_OBSERVER_M1']), ('report-m1', ['-DVIVE_OBSERVER_REPORT','-DVIVE_OBSERVER_M1']),
        ('report-preheader', ['-DVIVE_OBSERVER_REPORT','-DVIVE_OBSERVER_PREHEADER']),
        ('preheader-m1', ['-DVIVE_OBSERVER_PREHEADER','-DVIVE_OBSERVER_M1']),
        ('all', ['-DVIVE_OBSERVER_REPORT','-DVIVE_OBSERVER_PREHEADER','-DVIVE_OBSERVER_M1'])]:
        add('refuse-profile-'+name, [tools['cc'], '-std=c11', '-fsyntax-only', *defines, root/HERE/'observer.c'], refusal=True)
    adapter_modes = dict(O0=['-O0'], O2=['-O2'], san=MODES['sanitized'])
    for profile, observer in [('legacy', root/OLD/'observer.c'), (PROFILE, root/HERE/'observer.c')]:
        for mode, flags in adapter_modes.items():
            binary = original_root/(profile+'-'+mode); binaries.append(str(binary))
            add(profile+'-build-'+mode, [tools['cc'], '-std=c11', '-Wall','-Wextra','-Werror',
                '-DVIVE_OBSERVER_REPORT', *flags, observer, root/HERE/'adapter-probe.c', '-o', binary])
            for case in cases:
                answer = case['expected_native'][profile]
                add(profile+'-'+mode+'-'+case['id'], [binary, *map(str, case['native_argv'])],
                    environment=rt.ENV if mode == 'san' else None, expected_value=answer)
                observations.append(dict(backend='native', profile=profile, mode=mode, case=case['id'], actual=answer))
    provider, probe = inputs[PROVIDER], inputs[HERE+'adapter-probe.vive.inc']
    for profile in ('legacy', PROFILE):
        for case in cases:
            transformed = (adapter._legacy.transform_provider(provider, case['provider'], family='vloop')
                if profile == 'legacy' else adapter.transform_provider(provider, case['provider']))
            raw_leaf_projection(provider, transformed, adapter._legacy)
            source = original_root/(profile+'-'+case['id']+'.vive')
            sources[source.name] = transformed+'\n'+probe
            label = profile+'-'+case['id']
            add(label+'-admit', [root/'core/.lake/build/bin/vive', 'check', source])
            add(label+'-snapshot', [root/'core/.lake/build/bin/declarations', '--snapshot', source])
            add(label+'-Reference', [tools['lake'], 'env','lean','--run', root/'surface/tests/results/Reference.lean',
                source, 'close_probe', '-'], cwd=root/'core', expected_value=case['expected_Reference'][profile])
            observations.append(dict(backend='Reference', profile=profile, case=case['id'], actual=case['expected_Reference'][profile]))
            if case['id'] == 'close-success1':
                lines = sources[source.name].splitlines()
                require(lines[40].startswith('private proc raw_close ') and lines[55].strip() == 'fault'
                    and lines[58].strip() == 'set data '+('0' if profile == 'legacy' else '1'), 'fault-site source mapping changed')
                answer = deepcopy(mapping['expected_Reference_template'])
                answer['fault'] = answer['fault'].replace('<scripted_source>', str(source))
                add(label+'-fake-close', [tools['lake'], 'env','lean','--run', root/'surface/tests/results/Reference.lean',
                    source, 'fake_close', '-'], cwd=root/'core', expected_value=answer)
                observations.append(dict(backend='Reference', profile=profile, case='fake-close', actual=answer))
    rt.same(data['scripted_sources'], sources, 'captured adapter scripted sources differ')
    rt.same(data['observations'], observations, 'adapter literal observations differ')
    for intended, actual in zip(expected, commands):
        for key in ('label','argv','cwd','environment'): rt.same(actual[key], intended[key], 'adapter command identity differs')
        require(actual['outcome'] == 'completed' and type(actual['returncode']) is int
            and type(actual['stdout']) is str and type(actual['stderr']) is str, 'incomplete adapter command')
        if intended['refusal']:
            require(actual['returncode'] != 0 and 'cost-close-payload-v1 requires only VIVE_OBSERVER_REPORT'
                in actual['stderr'], 'adapter macro refusal missing')
        else:
            require(actual['returncode'] == 0 and not actual['stderr'], 'adapter process failure')
            if intended['expected_value'] is not None:
                rt.same(rt.decode(actual['stdout']), intended['expected_value'], 'adapter raw stream differs from literal')
            elif actual['label'].endswith('-admit'): require(actual['stdout'].startswith('checked '), 'adapter admission absent')
            elif actual['label'].endswith('-snapshot'):
                value = rt.decode(actual['stdout']); source = Path(actual['argv'][-1])
                rt.same(value['sources'], [[str(source), sources[source.name]]], 'adapter snapshot source bytes differ')
                rt.same((value['entry'], value['version']), (str(source), 1), 'adapter snapshot entry/version differs')
            if actual['label'].endswith('-fake-close'):
                rt.same(actual['expected'], intended['expected_value'], 'fault expectation was not bound before execution')
    require(len(expected) == 65, 'changed adapter prerequisite command plan')
    rt.same([row['path'] for row in data['retirements']], binaries, 'adapter output retirement order differs')
    for row in data['retirements']:
        require(row['absent_after'] is True and type(row['logical_bytes']) is int and row['logical_bytes'] > 0
            and type(row['allocated_bytes']) is int and row['allocated_bytes'] > 0, 'adapter outputs not retired')
        require(not Path(row['path']).exists() and not Path(row['path']).is_symlink(), 'adapter output still present')


def check_manual_abi(interface, entry):
    """Pure actual-declaration contract, shared with admitted ABI counterfeits."""
    require(entry in ('run', 'early'), 'unknown manual export')
    names = [p['name'] for p in interface['procedures']]
    rt.same(sorted(names), sorted(['run','early','open_reader','read_reader','close_reader']), 'manual public/private procedure boundary changed')
    selected = [p for p in interface['procedures'] if p['name'] == entry]
    require(len(selected) == 1, 'manual entry missing/duplicate'); subject = selected[0]
    require(all(not subject[key] for key in ('params','keyParams','orderParams')), 'generic manual export')
    expected = [dict(ty=dict(kind='word'), entry=True, ok=True, err=True)]*3
    expected += [dict(ty=dict(kind='word'), entry=False, ok=True, err=False)]*3
    rt.same([{key: f[key] for key in ('ty','entry','ok','err')} for f in subject['formals']], expected, 'manual masks/types changed')
    for index, formal in enumerate(subject['formals']):
        marked = formal.get('valueInput')
        require(marked is True if index < 3 else marked is None or marked is False, 'manual val convention changed')
        require(all(formal.get(k) is None for k in ('loanFrom','loanFromAny','pairedFrom')), 'manual export has a loan dependency')


def execute(r):
    provider_interface, interfaces = None, {}
    for spec in r.plan:
        r.current_stage = spec['label']
        unit = next((u for u in r.units if u['id'] == spec.get('unit')), None)
        group = next((g for g in unit['groups'] if g['script']['id'] == spec.get('group')), None) if unit else None
        if spec['kind'] == 'emit': unit['directory'].mkdir(mode=0o700, parents=True, exist_ok=True)
        if spec.get('project'):
            original, target = unit['core'], group['path']
            text, changes = rt.project_imports(r.regular(original), str(original), str(target), str(r.provider), str(group['script']['path']))
            require(len(changes) == 1, 'Reference projection has an unexpected import closure')
            r.keep(target, text, role='reversible-import-only-client', unit=unit['id'], group=group['script']['id'])
            r.keep(target.with_name('inputs.json'), canonical(dict(row_ids=[x['id'] for x in group['rows']],
                inputs=[x['inputs'] for x in group['rows']]))+'\n', role='input-only-Reference-tape')
            r.data['projections'].append(r.normalize(dict(original=str(original), path=str(target),
                replacement=str(group['script']['path']), provider=str(r.provider), changes=changes,
                unit=unit['id'], source_emission=False)))
        if spec['kind'] == 'build': Path(spec['binary']).parent.mkdir(mode=0o700, parents=True, exist_ok=True)
        text = r.run(spec); kind = spec['kind']
        if kind == 'Source-check':
            value = rt.decode(text)
            rt.same((value['status'],value['profile'],value['core_admission']), ('checked','scalar-0','not-run'), 'Source check scope changed')
        elif kind == 'api': rt.same(rt.decode(text), api_literal(spec['entry']), 'actual Source API differs from manual contract')
        elif kind == 'admit': require(text.startswith('checked '), 'actual checked graph admission missing')
        elif kind == 'lean-version': require('Lean' in text and 'version' in text, 'missing Lean version')
        elif kind == 'cc-version': require('clang' in text.lower() or 'gcc' in text.lower(), 'missing C compiler identity')
        elif kind == 'emit':
            rt.same(text, '', 'file emission wrote stdout')
            r.keep(unit['core'], role='fresh-Source-Core-product', unit=unit['id'])
            r.keep(unit['directory']/'source-map.json', role='fresh-Source-map', unit=unit['id'])
            mapping = rt.decode(r.regular(unit['directory']/'source-map.json'))
            require(mapping['source'] == 'source.vive' and mapping['mappings'], 'missing actual Source map')
            for mark in mapping['mappings']:
                require(all(type(mark.get(k)) is int and mark[k] > 0 for k in ('core_line','line','column'))
                    and mark['core_line'] <= len(r.regular(unit['core']).splitlines())
                    and mark['line'] <= len(r.regular(r.source).splitlines()), 'map outside actual Source/Core')
        elif kind == 'snapshot':
            value = r.normalize(rt.decode(text)); entry = r.norm(spec['path'])
            rt.same((value['version'],value['entry']), (1,entry), 'checked snapshot identity/version changed')
            rt.same(value['sources'], rt.checked_sources(entry, r.data['files']), 'snapshot not bound to complete retained source closure')
            subject = spec['subject']
            if subject == 'provider':
                if provider_interface is None: provider_interface = value['interface']
                else: rt.same(value['interface'], provider_interface, 'provider changed after clients')
            elif subject == 'script': rt.same(value['interface'], provider_interface, 'raw-leaf script changed provider public declarations')
            elif subject == 'manual':
                for candidate in (u for u in r.units if u['treatment'] == 'manual'):
                    check_manual_abi(value['interface'], candidate['entry']); interfaces[candidate['id']] = value['interface']
            else:
                if unit['treatment'] == 'manual': check_manual_abi(value['interface'], unit['entry'])
                else: r.h['contract'].check_abi(value['interface'], dict(style=unit['treatment'], rows=unit['rows'], outputs=3))
                if subject == 'client': interfaces[unit['id']] = value['interface']
                else: rt.same(value['interface'], interfaces[unit['id']], 'import-only Reference projection changed checked public interface')
        elif kind == 'Reference':
            actual = [rt.decode(line) for line in text.splitlines()]
            rt.same(actual, [row['reference_literal'] for row in group['rows']], 'Reference literals differ or Fault/fuel was coerced')
        elif kind == 'build':
            rt.same(text, '', 'C compiler wrote unexpected stdout')
            require(Path(spec['binary']) in r.binary_facts and os.access(spec['binary'], os.X_OK),
                    'successful build did not produce its owned executable')
        elif kind == 'export':
            rt.check_c_abi(text, dict(rows=unit['rows'], outputs=3))
            unit['directory'].mkdir(mode=0o700, parents=True, exist_ok=True)
            r.keep(unit['directory']/'generated.c', text, role='actual-nativeC-export', unit=unit['id'])
        elif kind == 'native':
            row = next(x for x in unit['rows'] if x['id'] == spec['row'])
            rt.same(rt.decode(text), row['native_literal'], 'native Report/events/identity/liveness/sentinels differ')
            if spec['retire']: r.retire(Path(spec['binary']), spec['label'])
        r.validated.append(spec['label']); r.data['validated_stages'].append(spec['label']); r.save()


def expected_inventory(r):
    result = {}
    def add(path, **facts):
        name = r.norm(path); require(name not in result, 'duplicate planned artifact'); result[name] = facts
    for path, role in ((r.source,'unchanged-frozen-Source'), (r.provider,'unchanged-frozen-provider'),
        (r.manual,'exact-handwritten-Core'), (r.out/'fixtures/original20.json','frozen-original20'),
        (r.out/'fixtures/boundaries36.json','frozen-informed36'),
        (r.out/'prerequisites/adapters-report.json','separate-qualified-adapter-receipt'),
        (r.out/'prerequisites/build-source.json','actual-Core-build-record'),
        (r.out/'prerequisites/build.log','actual-Core-build-log')): add(path, role=role)
    for name in (HERE+'observer.c', OLD+'observer.c'): add(r.out/'tree'/name, role='physical-observer')
    for script in r.scripts.values(): add(script['path'], role='scripted-raw-leaf-provider', provider=script['id'])
    for unit in r.units:
        if unit['treatment'] != 'manual':
            add(unit['core'], role='fresh-Source-Core-product', unit=unit['id'])
            add(unit['directory']/'source-map.json', role='fresh-Source-map', unit=unit['id'])
        add(unit['directory']/'generated.c', role='actual-nativeC-export', unit=unit['id'])
        for group in unit['groups']:
            add(group['path'], role='reversible-import-only-client', unit=unit['id'], group=group['script']['id'])
            add(group['path'].with_name('inputs.json'), role='input-only-Reference-tape')
    require(len(result) == 152, 'changed exact artifact inventory')
    return result


def seal(data, trusted):
    """Integrity seal of live checked stages, with separately captured pre-actor setup."""
    rt.same(sorted(data), trusted['keys'], 'report field inventory changed')
    require(data['status'] == 'awaiting-owner-count-cost-seal' and data['first_failure'] is None
        and data['failures'] == [] and data['remaining_outputs'] == [], 'failed/premature receipt')
    for key, value in trusted['setup'].items(): rt.same(data[key], value, 'pre-actor metadata changed: '+key)
    for key, value in trusted['transcripts'].items(): rt.same(data[key], value, 'checked transcript changed: '+key)
    rt.same(data['validated_stages'], [row['label'] for row in data['planned_actors']], 'missing/unvalidated stage')
    require(len(data['commands']) == COVERAGE['commands'], 'missing process actor')
    for actual, intended in zip(data['commands'], trusted['declared']):
        for key, value in intended.items(): rt.same(actual[key], value, 'pre-exec command identity changed')
        require(actual['outcome'] == 'completed' and type(actual['returncode']) is int, 'incomplete actor')
    require(len(data['projections']) == 57 and len(data['cleanup']) == 18, 'missing projections/retirements')
    for row in data['cleanup']:
        require(row['removed'] is True and row['absent'] is True and row['consumers'] == []
            and type(row['bytes']) is int and row['bytes'] > 0, 'unfinished native output retirement')
    rt.same(data['coverage'], COVERAGE, 'changed coverage')
    return True


def prepare_seal(r):
    require(len(r.validated) == 763 and sum(len(g['rows']) for u in r.units for g in u['groups']) == 168
        and sum(len(u['rows'])*len(MODES) for u in r.units) == 504, 'missing exact observation coverage')
    inventory = expected_inventory(r)
    rt.same(r.expected_files, inventory, 'producer retained an unexpected artifact role/path')
    rt.same(sorted(row['path'] for row in r.data['files']), sorted(inventory), 'report artifact inventory differs')
    require(len(r.data['files']) == len(inventory), 'duplicate report artifact')
    physical = set()
    for path in r.out.rglob('*'):
        info = path.lstat()
        require(path.resolve() == path and not path.is_symlink(), 'redirected owned artifact')
        if stat.S_ISDIR(info.st_mode): continue
        require(stat.S_ISREG(info.st_mode), 'nonregular owned artifact')
        physical.add(r.norm(path))
    rt.same(sorted(physical), sorted([*inventory, r.norm(r.out/'report.json')]), 'unexpected/missing physical artifact')
    for row in r.data['files']:
        rt.same(r.norm(r.regular(r.physical(row['path']))), row['text'], 'retained artifact stream/bytes differ')
        rt.same({key: value for key, value in row.items() if key not in ('path','text','mode')},
                inventory[row['path']], 'artifact role facts changed')
    rt.same(r.data['git_commands'][:len(r.setup_git)], r.setup_git, 'ordered setup Git reads changed')
    rt.same(r.normalize(r.plan), r.data['planned_actors'], 'declared command plan changed')
    transcripts = {key:r.normalize(r.data[key]) for key in ('commands','git_commands','guards','files',
        'projections','cleanup','validated_stages','recovered_bytes','recovered_allocated_bytes',
        'retirement_inspection_retries')}
    return dict(keys=sorted(r.data), setup=deepcopy(r.setup_metadata),
        transcripts=transcripts, declared=r.normalize(r.declared))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ('artifacts','source-revision','manual-revision','boundary-revision','adapter-revision',
                 'adapter-report','primary-report','core-tools-built-from','lake'):
        parser.add_argument('--'+name, required=True,
            type=Path if name in ('artifacts','adapter-report','primary-report') else str)
    parser.add_argument('--cc', default='clang'); args = parser.parse_args()
    for name in ('source_revision','manual_revision','boundary_revision','adapter_revision','core_tools_built_from'):
        rt.immutable(getattr(args, name))
    helpers = rt.helpers()
    tools = dict(python=rt.executable(sys.executable), lake=rt.executable(args.lake), cc=rt.executable(args.cc))
    r = Qualifier(args, helpers, tools); error = None
    try:
        require(r.data['environment']['VIVE_LOOP_PROFILE'] is None, 'unset VIVE_LOOP_PROFILE')
        r.guard('initial')
        rt.same(r.git('check-ignore', r.data['artifacts_relative']).strip(), r.data['artifacts_relative'], 'output not ignored')
        r.setup(); execute(r)
    except BaseException as exc:
        error = exc; r.fail(exc, getattr(r, 'current_stage', 'setup'))
    finally:
        for binary in r.owned:
            if binary.exists() or binary.is_symlink():
                try: r.retire(binary, 'failure-finalization')
                except BaseException as exc:
                    if error is None: error = exc
                    r.fail(exc, 'cleanup')
        r.data['remaining_outputs'] = [r.norm(p) for p in r.owned if p.exists() or p.is_symlink()]
        r.data['recovered_bytes'] = sum(row['bytes'] for row in r.data['cleanup'])
        r.data['recovered_allocated_bytes'] = sum(row['allocated_bytes'] for row in r.data['cleanup'])
        try: r.guard('final')
        except BaseException as exc:
            if error is None: error = exc
            r.fail(exc, 'final-guard')
        r.save()
    if error is not None: raise error
    try:
        r.data['status'] = 'awaiting-owner-count-cost-seal'; r.save()
        trusted = prepare_seal(r)
        seal(rt.decode((r.out/'report.json').read_text()), trusted)
    except BaseException as exc:
        r.fail(exc, 'seal'); raise
    r.data['status'] = PASSED; r.save()
    print(json.dumps(dict(status=PASSED, coverage=COVERAGE,
        recovered_allocated_bytes=r.data['recovered_allocated_bytes']))); return 0


if __name__ == '__main__': raise SystemExit(main())
