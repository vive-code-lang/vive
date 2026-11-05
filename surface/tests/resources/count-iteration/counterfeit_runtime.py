#!/usr/bin/env python3
"""Informed Source-break/Core-latch controls; no client oracle generation.

Four focused units use actual admission and literal sensitivity controls.
Uses the reviewed intake/guard/process/cleanup machinery; primary remains intact.
"""
import argparse
from copy import deepcopy
import importlib.util
import json
import os
from pathlib import Path
import resource
import sys

if len(sys.argv) > 1 and sys.argv[1] == '--_exec':
    resource.setrlimit(resource.RLIMIT_CORE, (0, 0))
    os.execv(sys.argv[2], sys.argv[2:])

ROOT = Path(__file__).resolve().parents[4]
REL = 'surface/tests/resources/count-iteration/'
PRIMARY_SOURCE = 'df1622d504fb864ca6b897398e3be3e5f260bbe6'
PRIMARY_CORE = 'a603557438004418a81ffba1eeaae8262180434d'
PACKET_FILES = ('README.md',
    'source-break/candidate.vive', 'source-break/control.json', 'source-break/frozen-row.json',
    'core-latch/anchors.json', 'core-latch/control.json', 'core-latch/seed-row.json')
PASSED = 'passed-informed-Source-break-and-Core-latch-controls'
COVERAGE = dict(informed_controls=2, units=4, Source_checks=1, Source_APIs=2,
    Source_emissions=2, reused_nativeC_products=1, nativeC_translations=3,
    Reference=4, native=12, builds=12, original_oracle_rejections=12)
LIMITS = ('Informed sensitivity to one Source policy change and one exact Core stride '
    'change, outside original75/45. Source control covers both frozen emission styles; '
    'Core control shared only. Baseline latch gets a separate informed input, never '
    'relabeled as its seed row. The separately qualified first-payload-guard check is '
    'not repeated here. No editor/freshness gate, '
    'general mutation coverage, native theorem, OS unwind, performance/size/token claim.')


def require(value, message):
    if not value:
        raise ValueError(message)


def load_intake():
    for base in ('surface', 'surface/tests', 'surface/tests/resources', REL.rstrip('/'),
                 'surface/tests/cross_layer'):
        path = ROOT / base / '__init__.py'
        require(not path.exists() and not path.is_symlink(), 'unexpected namespace initializer')
    path = ROOT / REL / 'alias_runtime.py'
    require(path.resolve() == path and path.is_file() and not path.is_symlink(), 'wrong intake module origin')
    spec = importlib.util.spec_from_file_location('_vive_counterfeit_intake', path)
    require(spec is not None and spec.loader is not None, 'missing intake loader')
    module = importlib.util.module_from_spec(spec)
    sys.modules[spec.name] = module
    spec.loader.exec_module(module)
    require(Path(module.__file__).resolve() == path, 'wrong imported intake origin')
    return module


def strict_latch(text, mapping, anchors):
    """Exact frozen structural edit. No search for alternative slots/labels."""
    header = anchors['exact_procedure_header']
    before, after = anchors['expected_complete_before_block'], anchors['expected_complete_after_block']
    require(text.count(header) == anchors['expected_header_occurrences'] == 1, 'latch procedure header mismatch')
    header_lines = [line for line in text.splitlines(keepends=True) if header in line]
    require(len(header_lines) == 1 and header_lines[0] in (header + '\n', 'private ' + header + '\n'),
            'latch header has an unreviewed prefix/suffix')
    begin = text.index(header_lines[0])
    stop = text.index('\nend\n', begin) + len('\nend\n')
    procedure = text[begin:stop]
    require(text.count(before) == anchors['expected_block_occurrences_in_whole_product'] == 1
            and procedure.count(before) == 1, 'latch block is not unique inside selected procedure')
    instruction = before.splitlines(keepends=True)[1]
    require(text.count(instruction) == anchors['expected_latch_instruction_occurrences_in_whole_product'] == 1,
            'latch instruction is not globally unique')
    for fragment in anchors['required_same_procedure_fragments']:
        require(procedure.count(fragment) == 1, 'missing/ambiguous same-procedure fragment')
    block = text.index(before)
    addition_line = text[:block + len(before.splitlines(keepends=True)[0])].count('\n') + 1
    require(mapping['source'] == anchors['mapping']['Source_source'], 'wrong original Source map')
    for line, key in ((addition_line, 'latch_add_line_must_map_to'),
                      (addition_line + 1, 'range_guard_line_must_map_to')):
        positions = [[row['line'], row['column']] for row in mapping['mappings'] if row['core_line'] == line]
        require(positions and all(position == anchors['mapping'][key] for position in positions),
                'latch/guard Source-map identity changed')
    require(before.replace('add v10 v10 1', 'add v10 v10 2') == after,
            'frozen Core mutation changes more than stride1 to2')
    changed = text.replace(before, after, 1)
    require(len(changed) == len(text) and changed.count('\n') == text.count('\n'), 'latch edit changed layout')
    require(changed.replace(after, before, 1) == text, 'latch edit is not reversible')
    return changed


def plan(items, f, tools, c, rt):
    specs = []
    def add(label, argv, kind, **facts):
        specs.append(dict(label=label, argv=list(map(str, argv)), cwd='$VIVE_ROOT/core',
            kind=kind, timeout=300 if kind in ('reference', 'build') else 180, **facts))
    core = '$VIVE_ROOT/core/.lake/build/bin/'
    library = rt.provider_entry(f, 'reader')
    script = '$RUN_ROOT/reference/provider/tree/' + f['providers']['reader']['entry']
    public = [tools['python'], '$VIVE_ROOT/surface/vive']
    source = '$RUN_ROOT/source-break/source.vive'
    options = ['--core-library', library, '--core-query', 'compiled', '--lake', tools['lake']]
    add('lean-version', [tools['lake'], 'env', 'lean', '--version'], 'version')
    add('cc-version', [tools['cc'], '--version'], 'cc-version')
    for path, kind in ((library, 'original'), (script, 'script')):
        add(kind + '-provider-check', [core + 'vive', 'check', path], 'admit')
        add(kind + '-provider-snapshot', [core + 'declarations', '--snapshot', path], 'provider-snapshot', script=kind == 'script')
    add('Source-break-check', [*public, 'check', source, *options], 'Source-check')
    for entry in (None, 'run'):
        add('Source-break-api-' + (entry or 'full'), [*public, 'api', source,
            *(['--entry', entry] if entry else []), *options], 'Source-api', entry=entry)
    for item in items:
        prefix = item['id']
        if item['fresh_Source']:
            add(prefix + '-emit', [*public, 'emit-core-export', source, '--entry', 'run', '--calls', item['style'],
                '--export-name', 'surface_export', '--output', item['core'], '--map', item['map'], *options],
                'emit', unit=prefix)
        add(prefix + '-native-check', [core + 'vive', 'check', item['core']], 'admit', unit=prefix)
        add(prefix + '-native-snapshot', [core + 'declarations', '--snapshot', item['core']], 'native-snapshot', unit=prefix)
        projected = '$RUN_ROOT/reference/clients/' + prefix + '/client.vive'
        add(prefix + '-projection-check', [core + 'vive', 'check', projected], 'admit', unit=prefix, project=True)
        add(prefix + '-projection-snapshot', [core + 'declarations', '--snapshot', projected], 'projection-snapshot', unit=prefix)
        add(prefix + '-Reference', [tools['lake'], 'env', 'lean', '--run', '$VIVE_ROOT/surface/tests/results/Reference.lean',
            projected, 'surface_export', ','.join(map(str, item['control']['inputs']))], 'reference', unit=prefix)
        if item['fresh_C']:
            export = [core + 'nativeC', 'export', item['core'], 'surface_export', 'vive_loop']
            add(prefix + '-missing-grant', export, 'grant-denial', unit=prefix)
            add(prefix + '-wrong-grant', [*export, '--trust-foreign-module', source], 'grant-denial', unit=prefix)
            add(prefix + '-export', [*export, '--trust-foreign-module', library], 'export', unit=prefix)
        for mode, flags in c.MODES.items():
            binary = '$RUN_ROOT/native/bin/' + prefix + '-' + mode + '.bin'
            add(prefix + '-' + mode + '-build', [tools['cc'], '-std=c11', *flags, '-D' + item['macro'],
                '-I', '$VIVE_ROOT/core/runtime', item['c'], '$RUN_ROOT/observer.c', '-o', binary],
                'build', unit=prefix, binary=binary)
            add(prefix + '-' + mode, [binary, *map(str, item['control']['native_argv'])],
                'native', unit=prefix, binary=binary, retire=True)
    require(len(specs) == len({spec['label'] for spec in specs}) == 64, 'changed counterfeit actor program')
    return specs


def score(spec, command, data, items, h, snapshots, primary, rt):
    for key in ('label', 'argv', 'cwd', 'timeout', 'kind'):
        rt.same(command[key], spec[key], 'counterfeit actor identity changed')
    require(command['outcome'] == 'completed' and type(command['returncode']) is int
            and type(command['stdout']) is str and type(command['stderr']) is str, 'incomplete counterfeit actor')
    kind, text = spec['kind'], command['stdout']
    if kind == 'grant-denial':
        require(command['returncode'] == 1 and not text and 'requires host trust' in command['stderr'], 'foreign grant did not refuse')
        return
    require(command['returncode'] == 0 and not command['stderr'], 'target refusal/crash/Fault/timeout is not sensitivity success')
    item = next((row for row in items if row['id'] == spec.get('unit')), None)
    if kind in ('reference', 'native'):
        actual = rt.decode(text)
        selected = item['control'][item['answer']]
        expected = selected['Reference' if kind == 'reference' else 'native_observer']
        rt.same(actual, expected, 'actual does not match the exact hand-authored answer')
        if item['answer'] == 'counterfeit':
            original = item['control']['baseline']['Reference' if kind == 'reference' else 'native_observer']
            require(actual != original, 'counterfeit did not reject the original oracle')
    elif kind.endswith('snapshot'):
        value = rt.decode(text)
        require(type(value['version']) is int and value['version'] == 1, 'bad checked snapshot')
        rt.same(value['entry'], spec['argv'][-1], 'snapshot targets another entry')
        rt.same(value['sources'], rt.checked_sources(value['entry'], data['files']), 'snapshot closure changed')
        if kind == 'provider-snapshot':
            if spec['script']:
                rt.same(value['interface'], snapshots['provider'], 'raw-leaf substitution changed public facts')
            else:
                snapshots['provider'] = value['interface']
        else:
            h['contract'].check_abi(value['interface'], item)
            if kind == 'native-snapshot':
                snapshots[item['id']] = value['interface']
                files = {row['path']: row['text'] for row in data['files']}
                mapping = rt.decode(files[item['map']])
                require(mapping['source'] == 'source.vive' and type(mapping['mappings']) is list and mapping['mappings'], 'missing retained Source map')
                if item['fresh_Source']:
                    source_text = files['$RUN_ROOT/source-break/source.vive']
                    for mark in mapping['mappings']:
                        require(all(type(mark.get(key)) is int and mark[key] >= 1 for key in ('core_line', 'line', 'column')),
                                'invalid emitted Source-map position')
                        require(mark['core_line'] <= len(files[item['core']].splitlines()) and mark['line'] <= len(source_text.splitlines()),
                                'emitted Source map leaves retained product/input')
                if item['id'] == 'latch-baseline':
                    original = rt.decode(next(row['stdout'] for row in primary['commands'] if row['label'] == 'legacy-candidate-run-shared-snapshot'))
                    rt.same(value['interface'], original['interface'], 'reused baseline public facts differ from primary')
                if item['id'] == 'latch-mutant':
                    rt.same(value['interface'], snapshots['latch-baseline'], 'stride edit changed checked interface')
            else:
                rt.same(value['interface'], snapshots[item['id']], 'Reference projection changed interface')
    elif kind == 'Source-api':
        label = 'legacy-candidate-api-' + (spec['entry'] or 'full')
        expected = next(row['stdout'] for row in primary['commands'] if row['label'] == label)
        rt.same(rt.decode(text), rt.decode(expected), 'Source counterfeit changed the public API')
    elif kind == 'Source-check':
        value = rt.decode(text)
        rt.same([value['status'], value['profile'], value['core_admission']], ['checked', 'scalar-0', 'not-run'], 'Source did not admit')
    elif kind == 'export':
        rt.check_c_abi(text, item)
        path = item['c']
        retained = next((row['text'] for row in data['files'] if row['path'] == path), None)
        if retained is not None:
            rt.same(retained, text, 'C product differs from producer stdout')
    elif kind == 'admit':
        require(text.startswith('checked '), 'Core did not admit')
    elif kind in ('emit', 'build'):
        rt.same(text, '', 'file producer unexpectedly published stdout')
    elif kind == 'version':
        require('Lean' in text and 'version' in text, 'missing Lean version')
    else:
        require(kind == 'cc-version' and text.strip(), 'missing C compiler identity')


def receiver_class(intake):
    rt = intake.rt
    class CounterfeitReceiver(intake.AliasReceiver):
        def __init__(self, args, h, tools):
            super().__init__(args, h, tools)
            self.trusted_files, self.trusted_projections = [], []
            self.packet, self.expected, self.items = {}, None, []
            for key in ('aliases_outside_original75', 'counterfeits', 'new_Source_emissions', 'new_nativeC_translations',
                        'X2_API', 'input_objects'):
                self.data.pop(key, None)
            self.data.update(format='count-resource-counterfeit-1', limits=LIMITS, coverage=deepcopy(COVERAGE),
                informed=True, input_original75_unchanged=True,
                mutation_controls='two-specific-informed-controls',
                payload_guard_position='separately-qualified-not-repeated-here',
                cleanup_errors=[], recovered_bytes=0, recovered_allocated_bytes=0, comparisons=[])
            self.save()

        def fail(self, error, stage):
            failure = dict(stage=stage, type=type(error).__name__, message=self.norm(error))
            self.data['failures'].append(failure)
            if self.data['first_failure'] is None:
                self.data['first_failure'] = failure
            self.data.update(format='count-resource-counterfeit-1', status='failed-counterfeit-controls')
            self.save()

        def retain(self, path, text=None, **facts):
            super().retain(path, text, **facts)
            self.trusted_files.append(deepcopy(self.data['files'][-1]))

        def setup(self):
            require(self.args.core_tools_built_from == PRIMARY_CORE, 'wrong actual Core tools')
            rt.same(self.git('diff', PRIMARY_SOURCE, self.args.source_revision, '--', *intake.DEPENDENCIES), '', 'Core/compiler changed since primary')
            origin_paths = [REL + 'runtime.py', *rt.HELPER_PATHS.values()]
            intake_paths = [REL + 'alias_runtime.py', REL + 'alias_seal.py']
            for revision, paths in ((PRIMARY_SOURCE, origin_paths), (self.args.intake_revision, intake_paths),
                                    (self.args.source_revision, [REL + 'counterfeit_runtime.py'])):
                for path in paths:
                    text = self.git('show', revision + ':' + path)
                    rt.same(self.regular(ROOT / path), text, 'helper/producer differs from its immutable source')
                    self.protected[ROOT / path] = text
            self.data['source_objects'] = {p: rt.immutable(self.git('rev-parse', self.args.source_revision + ':' + p).strip())
                for p in rt.DEPENDENCIES if p not in rt.INITIALIZERS}
            self.data['helper_objects'] = {p: rt.immutable(self.git('rev-parse', self.args.source_revision + ':' + p).strip())
                for p in (*origin_paths, *intake_paths, REL + 'counterfeit_runtime.py')}
            rt.same((self.primary['source_revision'], self.primary['core_tools_built_from']), (PRIMARY_SOURCE, PRIMARY_CORE), 'wrong primary gate')
            rt.same(self.primary_root.relative_to(ROOT).as_posix(), self.primary['artifacts_relative'], 'moved primary root')
            f = rt.contracts(PRIMARY_SOURCE, PRIMARY_CORE, self.primary['artifacts_relative'], git=self.git, h=self.h)
            rt.validate_report(self.primary, f, self.h)
            self.primary_validated, self.primary_contracts = True, f
            self.primary_files = {row['path']: row for row in self.primary['files']}
            self.verify_primary_files('before')
            self.data['primary'] = dict(source_revision=PRIMARY_SOURCE, actual_Core_build=PRIMARY_CORE,
                path=self.norm(self.primary_path), identity=self.primary_identity,
                artifacts_relative=self.primary['artifacts_relative'], status=rt.PASSED)
            self.data['intake_revision'] = self.args.intake_revision
            for name in PACKET_FILES:
                path = REL + 'counterfeits/' + name
                text = self.git('show', self.args.fixture_revision + ':' + path)
                blob = rt.immutable(self.git('rev-parse', self.args.fixture_revision + ':' + path).strip())
                rt.same(self.regular(ROOT / path), text, 'counterfeit fixture changed')
                self.protected[ROOT / path] = text
                self.packet[name] = text
                self.data['fixture_objects'].append(dict(path=path, revision=self.args.fixture_revision, blob=blob, text=text))
            source = rt.decode(self.packet['source-break/control.json'])
            latch = rt.decode(self.packet['core-latch/control.json'])
            self.anchors = rt.decode(self.packet['core-latch/anchors.json'])
            frozen_rows = next(context['rows'] for context in f['contexts'] if context['id'] == 'legacy-candidate')
            for packet, name, key in ((source, 'source-break/frozen-row.json', 'frozen_row'), (latch, 'core-latch/seed-row.json', 'seed')):
                original = next(row for row in frozen_rows if row['id'] == packet[key]['id'])
                rt.same(rt.decode(self.packet[name]), original, 'original row object changed')
                rt.same(packet['provider'], original['provider'], 'provider controls changed from frozen row')
                rt.same(self.h['contract'].native_arguments(packet), packet['native_argv'], 'incorrect native input words')
            self.source_control, self.latch_control = source, latch
            for control in (source, latch):
                require(control['independent_preimplementation_holdout'] is False and
                        control['main_frozen_packet_unchanged'] is True and control['require_actual_admission_before_scoring'] is True,
                        'informed control scope/admission premise changed')
                for answer in ('baseline', 'counterfeit'):
                    require(control[answer]['public']['ok'] is True and control[answer]['public']['fault'] is None,
                            'wrong-answer sensitivity requires an admitted ordinary success')
                    rt.same(control[answer]['Reference'], dict(inputs=control['inputs'], **control[answer]['public']),
                            'public/Reference literals disagree')
                require(control['baseline']['public'] != control['counterfeit']['public'], 'counterfeit literal equals original')
            rt.same(source['intended_styles'], ['inline', 'shared'], 'Source counterfeit requires both frozen styles')
            rt.same((self.anchors['Source_revision'], self.anchors['actual_Core_build']),
                    (PRIMARY_SOURCE, PRIMARY_CORE), 'Core anchor source/tool provenance differs')
            rt.same((latch['mutation']['before'], latch['mutation']['after'], latch['mutation']['expected_occurrences']),
                    (self.anchors['expected_complete_before_block'], self.anchors['expected_complete_after_block'], 1),
                    'control/anchor mutations disagree')
            original_source = next(row['text'] for row in f['inputs'] if row['path'] == source['mutation']['base']['path'])
            mutation = source['mutation']
            require(original_source.count(mutation['before']) == mutation['expected_occurrences'] == 1, 'Source mutation anchor is not unique')
            rt.same(original_source.splitlines(keepends=True)[mutation['source_line'] - 1], mutation['before'], 'Source anchor moved')
            offered = original_source.replace(mutation['before'], mutation['after'], 1)
            rt.same(offered, self.packet['source-break/candidate.vive'], 'offered Source contains additional edits')
            self.retain(self.out / 'source-break/source.vive', offered, role='one-line-Source-counterfeit')
            self.copy_primary('$RUN_ROOT/observer.c', role='reused-primary-input-observer')
            provider = f['providers']['reader']
            rt.same(source['provider'], latch['provider'], 'shared provider script controls differ')
            for row in provider['files']:
                self.copy_primary(rt.provider_path('reader') + row['path'], role='reused-primary-provider')
                scripted = self.h['reference'].transform_provider(row['text'], source['provider'], family='vloop')
                self.retain(self.out / 'reference/provider/tree' / row['path'], scripted, role='script-provider')
            self.native_provider = rt.provider_entry(f, 'reader')
            self.script_provider = '$RUN_ROOT/reference/provider/tree/' + provider['entry']
            for style in source['intended_styles']:
                require(style in self.h['contract'].STYLES, 'unsupported frozen Source style')
                self.items.append(dict(id='Source-break-' + style, style=style, outputs=3,
                    rows=[dict(inputs=source['inputs'])], macro=source['native_observer_macro'],
                    core='$RUN_ROOT/native/Source-break-' + style + '/generated.vive',
                    map='$RUN_ROOT/native/Source-break-' + style + '/source-map.json',
                    c='$RUN_ROOT/native/Source-break-' + style + '/generated.c',
                    control=source, answer='counterfeit', fresh_Source=True, fresh_C=True))
            root = '$RUN_ROOT/native/legacy-candidate-run-shared/'
            for name in ('generated.vive', 'source-map.json', 'generated.c'):
                self.copy_primary(root + name, role='reused-primary-shared-baseline')
            self.data['imported_products'].append(dict(primary_unit='legacy-candidate-run-shared',
                primary_Source_emit='legacy-candidate-run-shared-emit', primary_nativeC_export='legacy-candidate-run-shared-export',
                products=[root + name for name in ('generated.vive', 'source-map.json', 'generated.c')],
                new_Source_emission=False, new_nativeC_translation=False))
            baseline = self.regular(self.physical(root + 'generated.vive'))
            mapping = rt.decode(self.regular(self.physical(root + 'source-map.json')))
            mutant = strict_latch(baseline, mapping, self.anchors)
            self.retain(self.physical(root + 'counterfeit.vive'), mutant, role='one-stride-Core-counterfeit')
            for answer in ('baseline', 'counterfeit'):
                self.items.append(dict(id='latch-' + ('baseline' if answer == 'baseline' else 'mutant'),
                    style='shared', outputs=3, rows=[dict(inputs=latch['inputs'])], macro=latch['native_observer_macro'],
                    core=root + ('generated.vive' if answer == 'baseline' else 'counterfeit.vive'),
                    map=root + 'source-map.json', c=root + ('generated.c' if answer == 'baseline' else 'counterfeit.c'),
                    control=latch, answer=answer, fresh_Source=False, fresh_C=answer != 'baseline'))
            require(len(self.items) == 4, 'wrong counterfeit unit count')
            rt.check_c_abi(self.regular(self.physical(root + 'generated.c')), self.items[-2])
            self.data['units'] = deepcopy(self.items)
            self.save()

        def project(self, item):
            projected = '$RUN_ROOT/reference/clients/' + item['id'] + '/client.vive'
            text = self.regular(self.physical(item['core']))
            code, changes = rt.project_imports(text, str(self.physical(item['core'])), str(self.physical(projected)),
                str(self.physical(self.native_provider)), str(self.physical(self.script_provider)))
            self.retain(self.physical(projected), code, role='import-only-Reference-client', Source_emission=False)
            record = dict(original=item['core'], path=projected, provider=self.native_provider,
                replacement=self.script_provider, changes=rt.decode(self.norm(json.dumps(changes))), Source_emission=False)
            self.data['projections'].append(record)
            self.trusted_projections.append(deepcopy(record))

        def actor(self, spec):
            self.guard('before:' + spec['label'])
            item = next((item for item in self.items if item['id'] == spec.get('unit')), None)
            if spec.get('project'):
                self.project(item)
            if spec['kind'] == 'emit':
                self.physical(item['core']).parent.mkdir(mode=0o700, parents=True, exist_ok=False)
            if spec['kind'] == 'build':
                binary = self.physical(spec['binary'])
                binary.parent.mkdir(mode=0o700, parents=True, exist_ok=True)
                require(not binary.exists() and not binary.is_symlink(), 'native output exists')
                self.owned.append(binary)
            command = {key: spec[key] for key in ('label', 'argv', 'cwd', 'timeout', 'kind')}
            argv = [str(self.physical(value)) if value.startswith(('$RUN_ROOT', '$VIVE_ROOT')) else value for value in spec['argv']]
            command.update(outcome='attempted', launcher_argv=[self.tools['python'], str(Path(__file__).resolve()), '--_exec', *argv])
            self.data['commands'].append(command); self.save()
            try:
                p = self.h['processes'].run_process(command['launcher_argv'], cwd=self.physical(spec['cwd']),
                    env={**os.environ, **rt.ENV}, timeout=spec['timeout'])
            except BaseException as error:
                command.update(outcome=type(error).__name__, stdout=self.norm(getattr(error, 'stdout', '') or ''),
                    stderr=self.norm(getattr(error, 'stderr', '') or '')); self.save(); raise
            command.update(outcome='completed', returncode=p.returncode, stdout=self.norm(p.stdout), stderr=self.norm(p.stderr)); self.save()
            if spec['kind'] == 'emit' and p.returncode == 0:
                for key in ('core', 'map'):
                    self.retain(self.physical(item[key]), role='fresh-Source-product')
            self.guard('after:' + spec['label'])
            score(spec, command, self.data, self.items, self.h, self.snapshots, self.primary, rt)
            if spec['kind'] in ('reference', 'native'):
                self.data['comparisons'].append(dict(label=spec['label'], unit=item['id'],
                    exact_literal_match=True, original_oracle_rejected=item['answer'] == 'counterfeit',
                    baseline_answer_preserved=item['answer'] == 'baseline'))
            if spec['kind'] == 'export':
                self.retain(self.physical(item['c']), p.stdout, role='fresh-nativeC-product')
            if spec.get('retire'):
                self.retire(self.physical(spec['binary']), spec['label'])
            self.save()
    return CounterfeitReceiver


def validate_seal(receiver, specs, expected_setup):
    """Seal from separate trusted setup/producer captures, never summary-only."""
    rt = receiver.h_runtime
    data = rt.decode((receiver.out / 'report.json').read_text())
    normalize = lambda value: rt.decode(receiver.norm(json.dumps(value)))
    rt.same(sorted(data), expected_setup['keys'], 'unexpected/missing counterfeit report field')
    for key, value in expected_setup['bindings'].items():
        rt.same(data[key], value, 'bound counterfeit setup metadata changed: ' + key)
    require(data['status'] == 'awaiting-counterfeit-seal' and not data['failures'] and data['first_failure'] is None
        and not data['cleanup_errors'] and not data['remaining_outputs'], 'failed/incomplete counterfeit receipt')
    rt.same(data['files'], normalize(receiver.trusted_files), 'retained input/product inventory changed')
    rt.same(data['projections'], normalize(receiver.trusted_projections), 'projection inventory changed')
    declared = normalize(specs)
    require(len(data['commands']) == len(declared), 'missing/extra counterfeit actors')
    snapshots = {}
    for spec, command in zip(declared, data['commands']):
        argv = [str(receiver.physical(value)) if value.startswith(('$RUN_ROOT', '$VIVE_ROOT')) else value for value in spec['argv']]
        rt.same(command['launcher_argv'], normalize([receiver.tools['python'], str(Path(__file__).resolve()), '--_exec', *argv]), 'actual launcher changed')
        score(spec, command, data, normalize(receiver.items), receiver.h, snapshots, receiver.primary, rt)
    items = {item['id']: item for item in receiver.items}
    expected_comparisons = [dict(label=spec['label'], unit=spec['unit'], exact_literal_match=True,
        original_oracle_rejected=items[spec['unit']]['answer'] == 'counterfeit',
        baseline_answer_preserved=items[spec['unit']]['answer'] == 'baseline')
        for spec in declared if spec['kind'] in ('reference', 'native')]
    rt.same(data['comparisons'], expected_comparisons, 'wrong-answer/original-oracle comparison evidence changed')
    end = expected_setup['end']
    rt.same(data['git_commands'][:end], expected_setup['git'], 'ordered setup Git commands/streams changed')
    phases = ['initial', *(phase + ':' + spec['label'] for spec in declared for phase in ('before', 'after')), 'final']
    spans = [(0, 2)] + [(end + n * 2, end + n * 2 + 2) for n in range(2 * len(specs) + 1)]
    protected = expected_setup['protected_after_setup']
    protected_counts = [0]
    for spec in declared:
        protected_counts.append(protected)
        protected += 2 if spec['kind'] == 'emit' else 1 if spec.get('project') else 0
        protected_counts.append(protected)
        if spec['kind'] == 'export':
            protected += 1
    protected_counts.append(protected)
    rt.same(data['guards'], [dict(phase=phase, first=span[0], last=span[1], protected=count)
        for phase, span, count in zip(phases, spans, protected_counts)], 'guard phase/interval/protected inventory changed')
    require(len(data['git_commands']) == end + 4 * len(specs) + 2, 'missing/extra Git operation')
    for guard in data['guards']:
        for index, (argv, stdout) in enumerate([
            (['git', 'rev-parse', 'HEAD'], receiver.args.source_revision + '\n'),
            (['git', 'status', '--porcelain', '--', *rt.DEPENDENCIES], '')], guard['first']):
            row = data['git_commands'][index]
            rt.same(row, dict(argv=argv, cwd='$VIVE_ROOT', timeout=30, outcome='completed',
                            returncode=0, stdout=stdout, stderr=''), 'raw source guard changed')
    expected_cleanup = [(spec['binary'], spec['label']) for spec in declared if spec.get('retire')]
    rt.same([(row['path'], row['after']) for row in data['cleanup']], expected_cleanup, 'missing/early native retirement')
    for row in data['cleanup']:
        require(row['consumers'] == [] and row['removed'] is True and row['absent'] is True and
                type(row['bytes']) is int and row['bytes'] > 0 and type(row['allocated_bytes']) is int and row['allocated_bytes'] > 0,
                'unsafe or missing output retirement')
    rt.same([data['recovered_bytes'], data['recovered_allocated_bytes']],
        [sum(row['bytes'] for row in data['cleanup']), sum(row['allocated_bytes'] for row in data['cleanup'])], 'cleanup totals changed')
    rt.same(data['primary_physical_checks'], [dict(phase=phase, files=len(receiver.primary['files'])) for phase in ('before', 'after')], 'primary physical verification missing')
    for projection in data['projections']:
        files = {row['path']: row['text'] for row in data['files']}
        text, changes = rt.project_imports(files[projection['original']], projection['original'], projection['path'], projection['provider'], projection['replacement'])
        rt.same([files[projection['path']], projection['changes']], [text, changes], 'non-import projection mutation')
    return True


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ('primary-report', 'artifacts'):
        parser.add_argument('--' + name, type=Path, required=True)
    for name in ('source-revision', 'fixture-revision', 'intake-revision', 'core-tools-built-from', 'lake'):
        parser.add_argument('--' + name, required=True)
    parser.add_argument('--cc', default='clang')
    args = parser.parse_args()
    intake = load_intake(); rt = intake.rt
    for value in (args.source_revision, args.fixture_revision, args.intake_revision, args.core_tools_built_from):
        rt.immutable(value)
    h = rt.helpers()
    tools = dict(lake=rt.executable(args.lake), cc=rt.executable(args.cc), python=rt.executable(sys.executable))
    receiver = receiver_class(intake)(args, h, tools)
    receiver.h_runtime = rt
    specs, expected, error = [], None, None
    try:
        require(receiver.data['environment']['VIVE_LOOP_PROFILE'] is None, 'unset VIVE_LOOP_PROFILE')
        receiver.guard('initial')
        rt.same(receiver.git('check-ignore', receiver.data['artifacts_relative']).strip(), receiver.data['artifacts_relative'], 'output is not ignored')
        receiver.setup()
        specs = plan(receiver.items, receiver.primary_contracts, tools, h['contract'], rt)
        receiver.data.update(planned_actors=len(specs), setup_git_end=len(receiver.data['git_commands']))
        dynamic = {'status', 'commands', 'git_commands', 'guards', 'files', 'projections', 'cleanup', 'failures',
            'cleanup_errors', 'remaining_outputs', 'first_failure', 'recovered_bytes', 'recovered_allocated_bytes', 'primary_physical_checks', 'comparisons'}
        expected = dict(end=len(receiver.data['git_commands']), keys=sorted(receiver.data),
            protected_after_setup=len(receiver.protected),
            git=rt.decode(receiver.norm(json.dumps(receiver.data['git_commands']))),
            bindings=rt.decode(receiver.norm(json.dumps({key: value for key, value in receiver.data.items() if key not in dynamic}))))
        receiver.save()
        for spec in specs:
            receiver.actor(spec)
    except BaseException as exc:
        error = exc; receiver.fail(exc, 'counterfeit-campaign')
    finally:
        for binary in receiver.owned:
            if binary.exists() or binary.is_symlink():
                try:
                    receiver.retire(binary, 'failure-finalization')
                except BaseException as exc:
                    receiver.data['cleanup_errors'].append(receiver.norm(exc))
                    if error is None: error = exc
                    receiver.fail(exc, 'cleanup')
        receiver.data['remaining_outputs'] = [receiver.norm(path) for path in receiver.owned if path.exists() or path.is_symlink()]
        receiver.data['recovered_bytes'] = sum(row['bytes'] for row in receiver.data['cleanup'])
        receiver.data['recovered_allocated_bytes'] = sum(row['allocated_bytes'] for row in receiver.data['cleanup'])
        try:
            if receiver.primary_validated:
                receiver.verify_primary_files('after')
            receiver.guard('final')
        except BaseException as exc:
            if error is None: error = exc
            receiver.fail(exc, 'final-guard')
        receiver.data['status'] = 'awaiting-counterfeit-seal' if error is None else 'failed-counterfeit-controls'
        receiver.save()
    if error is not None:
        raise error
    try:
        require(expected is not None, 'trusted setup not captured')
        validate_seal(receiver, specs, expected)
    except BaseException as exc:
        receiver.fail(exc, 'counterfeit-seal'); raise
    receiver.data['status'] = PASSED
    receiver.save()
    print(json.dumps(dict(status=PASSED, coverage=COVERAGE)))
    return 0


if __name__ == '__main__':
    raise SystemExit(main())
