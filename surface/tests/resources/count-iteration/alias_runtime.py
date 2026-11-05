#!/usr/bin/env python3
"""Supplement a sealed R1 receipt with four informed unsigned transport aliases.

Reuses verified Source/nativeC products with their original pins; it performs
no new Surface emission or nativeC translation.
"""
import argparse
from copy import deepcopy
import importlib.util
import json
import os
from pathlib import Path
import resource
import stat
import sys

if len(sys.argv) > 1 and sys.argv[1] == '--_exec':
    resource.setrlimit(resource.RLIMIT_CORE, (0, 0))
    os.execv(sys.argv[2], sys.argv[2:])

ROOT = Path(__file__).resolve().parents[4]
REL = 'surface/tests/resources/count-iteration/'
PRIMARY_SOURCE = 'df1622d504fb864ca6b897398e3be3e5f260bbe6'
PRIMARY_CORE = 'a603557438004418a81ffba1eeaae8262180434d'
FIXTURES = tuple(REL + 'supplement/' + name for name in ('aliases.json', 'M1.vive', 'Reader.vive'))
DEPENDENCIES = ('core', 'surface/compiler', 'surface/tools', 'surface/vive')
PASSED = 'passed-informed-four-transport-alias-supplement'
LIMITS = ('Four informed postimplementation rows outside the original75/45; '
          'no new Source emission or nativeC translation, no counterfeits, '
          'general integer/range proof, resource expansion, size/speed/token claim.')


def require(value, message):
    if not value:
        raise ValueError(message)


def load_runtime():
    path = ROOT / REL / 'runtime.py'
    require(path.resolve() == path and not path.is_symlink(), 'unexpected public runtime origin')
    spec = importlib.util.spec_from_file_location('_vive_alias_public_runtime', path)
    require(spec is not None and spec.loader is not None, 'missing public runtime loader')
    module = importlib.util.module_from_spec(spec)
    sys.modules[spec.name] = module
    spec.loader.exec_module(module)
    require(Path(module.__file__).resolve() == path and module.ROOT == ROOT, 'wrong runtime import')
    return module


rt = load_runtime()


def load_seal():
    path = ROOT / REL / 'alias_seal.py'
    require(path.resolve() == path and not path.is_symlink(), 'unexpected public seal helper origin')
    spec = importlib.util.spec_from_file_location('_vive_alias_public_seal', path)
    require(spec is not None and spec.loader is not None, 'missing public seal helper loader')
    module = importlib.util.module_from_spec(spec)
    sys.modules[spec.name] = module
    spec.loader.exec_module(module)
    require(Path(module.__file__).resolve() == path, 'wrong seal helper import')
    return module


seal = load_seal()
COVERAGE = dict(informed_aliases=4, Source_emissions=0, reused_client_products=4,
                Reference=8, native=24, builds=12)


def file_identity(path):
    info = path.lstat()
    require(path.resolve() == path and stat.S_ISREG(info.st_mode) and info.st_uid == os.getuid(),
            'unsafe primary report path/owner')
    return [info.st_dev, info.st_ino, info.st_size, info.st_mtime_ns, stat.S_IMODE(info.st_mode)]


class AliasReceiver(rt.Receiver):
    def __init__(self, args, h, tools):
        primary_path, out = args.primary_report.absolute(), args.artifacts.absolute()
        require(primary_path.resolve() == primary_path and primary_path.name == 'report.json'
                and primary_path.is_relative_to(ROOT / '.local'), 'use the canonical raw primary report')
        require(not out.is_relative_to(primary_path.parent) and not primary_path.parent.is_relative_to(out),
                'supplement must not overlap primary artifacts')
        identity = file_identity(primary_path)
        super().__init__(args, h, tools)
        self.primary_path, self.primary_root, self.primary_identity = primary_path, primary_path.parent, identity
        self.primary_files = {}
        self.primary_validated = False
        self.trusted_source_objects, self.trusted_helper_objects, self.trusted_fixtures = {}, {}, []
        self.aliases, self.items, self.primary_contracts = None, [], None
        self.data.update(format='count-resource-alias-supplement-1', limits=LIMITS,
            first_failure=None, primary={}, imported_products=[], fixture_objects=[],
            new_Source_emissions=0, new_nativeC_translations=0, aliases_outside_original75=4,
            counterfeits='deferred-separate-producer', primary_physical_checks=[],
            cleanup_errors=[], recovered_bytes=0, recovered_allocated_bytes=0, coverage=deepcopy(COVERAGE))
        self.save()
        try:
            self.primary_text = self.primary_path.read_text()
            self.primary_stat_guard()
            self.primary = rt.decode(self.primary_text)
        except BaseException as error:
            self.fail(error, 'primary-intake'); raise

    def primary_stat_guard(self):
        rt.same(file_identity(self.primary_path), self.primary_identity, 'primary report changed')

    def guard(self, phase):
        self.primary_stat_guard()
        super().guard(phase)

    def fail(self, error, stage):
        failure = dict(stage=stage, type=type(error).__name__, message=self.norm(error))
        self.data['failures'].append(failure)
        if self.data['first_failure'] is None:
            self.data['first_failure'] = failure
        self.data['status'] = 'failed-informed-alias-supplement'
        self.save()

    def primary_physical(self, label):
        require(label.startswith('$RUN_ROOT/'), 'invalid primary retained path')
        return Path(label.replace('$RUN_ROOT', str(self.primary_root)).replace('$VIVE_ROOT', str(ROOT)))

    def primary_norm(self, text):
        return text.replace(str(self.primary_root), '$RUN_ROOT').replace(str(ROOT), '$VIVE_ROOT')

    def verify_primary_files(self, phase):
        require(self.primary_validated, 'primary receipt has not passed its public validator')
        self.primary_stat_guard()
        rt.same(self.primary_path.read_text(), self.primary_text, 'raw primary receipt changed')
        for row in self.primary['files']:
            rt.same(self.primary_norm(self.regular(self.primary_physical(row['path']))), row['text'],
                    'primary physical artifact differs from its raw receipt')
        self.data['primary_physical_checks'].append(dict(phase=phase, files=len(self.primary['files'])))
        self.save()

    def copy_primary(self, label, *, role):
        row = self.primary_files[label]
        path = self.primary_physical(label)
        text = self.regular(path)
        rt.same(self.primary_norm(text), row['text'], 'reused primary artifact changed')
        self.protected[path] = text
        target = self.physical(label)
        self.retain(target, text, role=role, primary_path=self.norm(path), primary_label=label,
                    source_emission=False, nativeC_translation=False)
        return text

    def setup(self):
        require(self.args.core_tools_built_from == PRIMARY_CORE, 'this supplement selects the actual a603 Core build')
        rt.same(self.git('diff', PRIMARY_SOURCE, self.args.source_revision, '--', *DEPENDENCIES), '',
                'client/compiler/Core code changed since the selected primary gate')
        paths = [REL + 'runtime.py', *rt.HELPER_PATHS.values()]
        for path in paths:
            text = self.git('show', PRIMARY_SOURCE + ':' + path)
            rt.same(self.regular(ROOT / path), text, 'approved helper differs from primary machinery')
            self.protected[ROOT / path] = text
        own_paths = [Path(__file__).resolve(), Path(seal.__file__).resolve()]
        for own in own_paths:
            rt.same(self.regular(own), self.git('show', self.args.source_revision + ':' + own.relative_to(ROOT).as_posix()),
                    'producer/seal helper does not match its recorded source revision')
            self.protected[own] = self.regular(own)
        self.trusted_source_objects = {path: rt.immutable(self.git('rev-parse', self.args.source_revision + ':' + path).strip())
            for path in rt.DEPENDENCIES if path not in rt.INITIALIZERS}
        self.trusted_helper_objects = {path: rt.immutable(self.git('rev-parse', self.args.source_revision + ':' + path).strip())
            for path in (*(own.relative_to(ROOT).as_posix() for own in own_paths), *paths)}
        self.data['source_objects'], self.data['helper_objects'] = deepcopy(self.trusted_source_objects), deepcopy(self.trusted_helper_objects)
        rt.same((self.primary['source_revision'], self.primary['core_tools_built_from']),
                (PRIMARY_SOURCE, PRIMARY_CORE), 'wrong primary source/Core pin')
        rt.same(self.primary_root.relative_to(ROOT).as_posix(), self.primary['artifacts_relative'],
                'primary receipt moved without its declared physical root')
        f = rt.contracts(PRIMARY_SOURCE, PRIMARY_CORE, self.primary['artifacts_relative'], git=self.git, h=self.h)
        rt.validate_report(self.primary, f, self.h)
        self.primary_validated = True
        self.primary_contracts = f
        self.primary_files = {row['path']: row for row in self.primary['files']}
        self.verify_primary_files('before')
        self.data['primary'] = dict(path=self.norm(self.primary_path), identity=self.primary_identity,
            source_revision=PRIMARY_SOURCE, actual_Core_build=PRIMARY_CORE, status=rt.PASSED,
            commands=len(self.primary['commands']), artifacts_relative=self.primary['artifacts_relative'],
            source_objects=f['source_objects'], helper_objects=f['helper_objects'])
        literal_texts = {}
        for path in FIXTURES:
            text = self.git('show', self.args.fixture_revision + ':' + path)
            blob = rt.immutable(self.git('rev-parse', self.args.fixture_revision + ':' + path).strip())
            rt.same(self.regular(ROOT / path), text, 'supplement fixture changed after its freeze')
            self.protected[ROOT / path] = text
            literal_texts[Path(path).name] = text
            fixture = dict(path=path, revision=self.args.fixture_revision, blob=blob, text=text)
            self.trusted_fixtures.append(deepcopy(fixture)); self.data['fixture_objects'].append(fixture)
        self.aliases = rt.decode(literal_texts['aliases.json'])
        rows = self.aliases['cases']
        require(len(rows) == len({row['id'] for row in rows}) == 4, 'wrong alias cohort')
        rt.same([row['inputs'] for row in rows], [[4294967296], [4294967297],
            [4294967296, 0, 0], [4294967297, 0, 0]], 'changed informed alias inputs')
        rt.same(self.aliases['authoring_Source'], PRIMARY_SOURCE, 'wrong informed authorship pin')
        rt.same(self.aliases['actual_Core_build'], PRIMARY_CORE, 'wrong informed Core pin')
        rt.same(self.aliases['source_freeze'], self.h['contract'].FREEZES['base'], 'wrong alias Source freeze')
        rt.same((self.aliases['original75_unchanged'], self.aliases['original45_refusals_unchanged'], self.aliases['new_rows']),
                (True, True, 4), 'alias packet changes the original cohort claim')
        frozen = {row['path']: row for row in f['inputs']}
        for row in rows:
            rt.same((row['classification'], row['in_original75'], row['independent_preimplementation_holdout'], row['entry']),
                    ('informed-postimplementation-transport-holdout', False, False, 'run'), 'alias row scope changed')
            rt.same(row['expected_public'], dict(ok=False, words=[], fault=None), 'changed literal entry rejection')
            rt.same(row['expected_Reference'], dict(inputs=row['inputs'], **row['expected_public']), 'wrong Reference literal')
            rt.same(row['source']['blob'], frozen[row['source']['path']]['blob'], 'wrong frozen client Source')
            rt.same(row['source']['revision'], frozen[row['source']['path']]['revision'], 'wrong client Source revision')
            rt.same(literal_texts[row['source']['source_copy']], frozen[row['source']['path']]['text'], 'wrong literal Source copy')
            self.h['reference'].validate_script(row['provider'])
            rt.same(row['provider'], dict(bytes=[2, 3, 5], open_refused=False, open_code=0,
                read_error_at=0, read_code=0, close_refused=False, close_code=0), 'provider controls must be explicit and unchanged')
            rt.same(self.h['contract'].native_arguments(row), row['native_argv'], 'wrong native input transport')
        self.copy_primary('$RUN_ROOT/observer.c', role='reused-primary-observer')
        for provider in ('reader', 'M1'):
            for source in f['providers'][provider]['files']:
                self.copy_primary(rt.provider_path(provider) + source['path'], role='reused-primary-provider')
            leaf = REL + 'migration/provider/exit-policy-foreign.vive' if provider == 'M1' else f['providers'][provider]['entry']
            for source in f['providers'][provider]['files']:
                text = source['text']
                if source['path'] == leaf:
                    text = self.h['reference'].transform_provider(text, rows[0]['provider'],
                        family='vexit' if provider == 'M1' else 'vloop')
                self.retain(self.out/'reference/providers'/provider/'tree'/source['path'], text,
                            role='scripted-provider-input', original=source['path'], controls=deepcopy(rows[0]['provider']))
        for provider, context in (('M1', 'M1-candidate'), ('reader', 'legacy-candidate')):
            selected = [row for row in rows if len(row['inputs']) == (1 if provider == 'M1' else 3)]
            original_source = REL + next(item['source'] for item in f['contexts'] if item['id'] == context)
            api = rt.decode(next(row['stdout'] for row in self.primary['commands'] if row['label'] == context+'-api-run'))
            for row in selected:
                rt.same(row['source']['path'], original_source, 'alias row names a different primary client')
                domain = row['declared_entry_domain']
                rt.same(api['functions']['run']['parameters'][0][1], domain['name'], 'primary entry domain changed')
                rt.same(api['domains'][domain['name']], [domain['lower'], domain['upper']], 'manual entry range differs from primary API')
                rt.same(row['provider_binding']['id'], provider, 'alias provider role differs from primary')
                rt.same((row['provider_binding']['path'], row['provider_binding']['revision']),
                        (f['providers'][provider]['entry'], self.h['contract'].FREEZES['base']), 'alias provider binding changed')
                grant = REL+'migration/provider/exit-policy-foreign.vive' if provider == 'M1' else f['providers'][provider]['entry']
                rt.same(row['provider_binding']['native_declaring_grant'], grant, 'alias declaring grant changed')
                rt.same(row['provider_binding']['M1_setup_correction'], REL+'migration/setup-correction.json'
                        if provider == 'M1' else None, 'alias prerequisite correction binding changed')
            for style in self.h['contract'].STYLES:
                item = deepcopy(next(u for u in f['units'] if u['id'] == context + '-run-' + style))
                item['rows'], item['provider_id'] = selected, provider
                for row in selected:
                    rt.same(row['native_observer_macro'], item['macro'], 'wrong typed observer macro')
                    rt.same(row['native_input_C_types'], ['uint64_t']*len(row['inputs']), 'wrong input C transport')
                    rt.same(row['native_output_C_types'], ['uint64_t *']*item['outputs'], 'wrong output C transport')
                self.items.append(item)
                for name in ('generated.vive', 'source-map.json', 'generated.c'):
                    self.copy_primary(rt.unit_path(item) + '/' + name, role='reused-primary-client-product')
                core = self.regular(self.physical(rt.unit_path(item) + '/generated.vive'))
                c_text = self.regular(self.physical(rt.unit_path(item) + '/generated.c'))
                rt.check_c_abi(c_text, item)
                original = str(self.physical(rt.unit_path(item) + '/generated.vive'))
                projected = self.out/'reference/clients'/item['id']/'client.vive'
                replacement = self.out/'reference/providers'/provider/'tree'/f['providers'][provider]['entry']
                transformed, changes = rt.project_imports(core, original, str(projected),
                    str(self.physical(rt.provider_entry(f, provider))), str(replacement))
                self.retain(projected, transformed, role='import-only-Reference-client', unit=item['id'], source_emission=False)
                self.data['projections'].append(dict(unit=item['id'], original=self.norm(original),
                    path=self.norm(projected), provider=rt.provider_entry(f, provider),
                    replacement=self.norm(replacement), changes=rt.decode(self.norm(json.dumps(changes))), source_emission=False))
                self.data['imported_products'].append(dict(unit=item['id'], entry='run', style=style,
                    source_context=context, primary_emit=item['id']+'-emit', primary_nativeC=item['id']+'-export'))
        self.save()

    def actor(self, spec):
        self.guard('before:' + spec['label'])
        if spec['kind'] == 'build':
            binary = self.physical(spec['binary'])
            require(not binary.exists() and not binary.is_symlink(), 'native output already exists')
            self.owned.append(binary)
        command = {key: spec[key] for key in ('label', 'argv', 'cwd', 'timeout', 'kind')}
        command['outcome'] = 'attempted'
        self.data['commands'].append(command); self.save()
        argv = [str(self.physical(v)) if v.startswith(('$RUN_ROOT', '$VIVE_ROOT')) else v for v in spec['argv']]
        command['launcher_argv'] = [self.tools['python'], str(Path(__file__).resolve()), '--_exec', *argv]
        self.save()
        try:
            p = self.h['processes'].run_process(command['launcher_argv'], cwd=self.physical(spec['cwd']),
                timeout=spec['timeout'], env={**os.environ, **rt.ENV})
        except BaseException as error:
            command.update(outcome=type(error).__name__, stdout=self.norm(getattr(error, 'stdout', '') or ''),
                           stderr=self.norm(getattr(error, 'stderr', '') or ''))
            self.save(); raise
        command.update(outcome='completed', returncode=p.returncode, stdout=self.norm(p.stdout), stderr=self.norm(p.stderr))
        self.save(); self.guard('after:' + spec['label'])
        validate_actor(spec, command, self.data, self.items, self.aliases['cases'], self.h, self.snapshots)
        if spec.get('retire'):
            self.retire(self.physical(spec['binary']), spec['label'])
        self.save()


def plan(items, f, tools, c):
    specs = []
    def add(label, argv, kind, **facts):
        specs.append(dict(label=label, argv=list(map(str, argv)), cwd='$VIVE_ROOT/core',
            kind=kind, timeout=300 if kind in ('build', 'reference') else 180, **facts))
    core = '$VIVE_ROOT/core/.lake/build/bin/'
    add('lean-version', [tools['lake'], 'env', 'lean', '--version'], 'version')
    add('cc-version', [tools['cc'], '--version'], 'cc-version')
    for provider in ('reader', 'M1'):
        for script in (False, True):
            path = ('$RUN_ROOT/reference/providers/' + provider + '/tree/' + f['providers'][provider]['entry']
                    if script else rt.provider_entry(f, provider))
            prefix = provider + ('-script' if script else '-original')
            add(prefix+'-check', [core+'vive', 'check', path], 'admit')
            add(prefix+'-snapshot', [core+'declarations', '--snapshot', path],
                'provider-snapshot', provider=provider, script=script)
    for item in items:
        prefix, location = item['id'], rt.unit_path(item)
        generated = location + '/generated.vive'
        projected = '$RUN_ROOT/reference/clients/' + prefix + '/client.vive'
        for source, label in ((generated, 'native'), (projected, 'projection')):
            add(prefix+'-'+label+'-check', [core+'vive', 'check', source], 'admit')
            add(prefix+'-'+label+'-snapshot', [core+'declarations', '--snapshot', source],
                label+'-snapshot', unit=prefix)
        for row in item['rows']:
            add(prefix+'-'+row['id']+'-Reference', [tools['lake'], 'env', 'lean', '--run',
                '$VIVE_ROOT/surface/tests/results/Reference.lean', projected, 'surface_export',
                ','.join(map(str, row['inputs']))], 'reference', unit=prefix, row=row['id'])
        for mode, flags in c.MODES.items():
            binary = location + '/' + mode + '.bin'
            add(prefix+'-'+mode+'-build', [tools['cc'], '-std=c11', *flags, '-D'+item['macro'],
                '-I', '$VIVE_ROOT/core/runtime', location+'/generated.c', '$RUN_ROOT/observer.c',
                '-o', binary], 'build', unit=prefix, binary=binary)
            for i, row in enumerate(item['rows']):
                add(prefix+'-'+mode+'-'+row['id'], [binary, *map(str, row['native_argv'])], 'native',
                    unit=prefix, row=row['id'], binary=binary, retire=i == len(item['rows'])-1)
    require(len(specs) == len({s['label'] for s in specs}) == 70, 'changed alias actor program')
    return specs


def validate_actor(spec, command, data, items, rows, h, snapshots):
    for key in ('label', 'argv', 'cwd', 'timeout', 'kind'):
        rt.same(command.get(key), spec[key], 'changed alias actor identity')
    require(command.get('outcome') == 'completed' and type(command.get('returncode')) is int
            and command['returncode'] == 0 and command.get('stderr') == '', 'alias actor process failed')
    kind, stdout = spec['kind'], command['stdout']
    item = next((i for i in items if i['id'] == spec.get('unit')), None)
    literal = next((row for row in rows if row['id'] == spec.get('row')), None)
    if kind.endswith('snapshot'):
        value = rt.decode(stdout)
        rt.same(value['entry'], spec['argv'][-1], 'snapshot entry changed')
        rt.same(value['sources'], rt.checked_sources(value['entry'], data['files']), 'snapshot physical closure changed')
        require(type(value['version']) is int and value['version'] == 1, 'wrong snapshot version')
        if kind == 'provider-snapshot':
            if spec['script']:
                rt.same(value['interface'], snapshots[spec['provider']], 'script changed public provider declarations')
            else:
                snapshots[spec['provider']] = value['interface']
        else:
            h['contract'].check_abi(value['interface'], item)
            if kind == 'native-snapshot':
                snapshots[item['id']] = value['interface']
            else:
                rt.same(value['interface'], snapshots[item['id']], 'projection changed checked interface')
    elif kind == 'reference':
        rt.same(rt.decode(stdout), literal['expected_Reference'], 'alias Reference result/Fault differs from literal')
    elif kind == 'native':
        rt.same(rt.decode(stdout), literal['expected_native'], 'alias native outputs/events/liveness differ from literal')
    elif kind == 'admit':
        require(stdout.startswith('checked '), 'missing actual Core admission')
    elif kind == 'build':
        rt.same(stdout, '', 'build unexpectedly published stdout')
    elif kind == 'version':
        require('Lean' in stdout and 'version' in stdout, 'missing Lean version')
    else:
        require(kind == 'cc-version' and stdout.strip(), 'missing compiler identity')


def capture_expected(receiver, specs):
    """Freeze trusted live setup before actors; never read expectations from report.json.

    Setup has already bound these facts to Git, the fully validated primary and
    physical files. The callback uses frozen literals/public pure ABI helpers;
    no client outputs are copied into this context or used as expected answers.
    """
    def normalized(value):
        return rt.decode(receiver.norm(json.dumps(value)))
    require(receiver.primary_validated and not receiver.data['commands'] and not receiver.owned,
            'capture trusted setup only after primary validation and before actors')
    require(len(specs) == 70 and receiver.data['setup_git_end'] == len(receiver.data['git_commands']),
            'capture requires the complete declared plan/setup boundary')
    dynamic = {'status', 'commands', 'git_commands', 'guards', 'files', 'projections',
        'cleanup', 'failures', 'cleanup_errors', 'remaining_outputs', 'first_failure',
        'recovered_bytes', 'recovered_allocated_bytes', 'primary_physical_checks'}
    declared = normalized(specs)
    items, rows, h = normalized(receiver.items), normalized(receiver.aliases['cases']), dict(receiver.h)
    def check_actors(commands, files):
        snapshots = {}
        for spec, command in zip(declared, commands):
            validate_actor(spec, command, dict(files=files), items, rows, h, snapshots)
    launchers = []
    for spec in specs:
        argv = [str(receiver.physical(v)) if v.startswith(('$RUN_ROOT', '$VIVE_ROOT')) else v for v in spec['argv']]
        launchers.append(normalized([receiver.tools['python'], str(Path(__file__).resolve()), '--_exec', *argv]))
    guard_git = [dict(argv=argv, cwd='$VIVE_ROOT', timeout=30, outcome='completed',
                      returncode=0, stdout=stdout, stderr='') for argv, stdout in (
        (['git', 'rev-parse', 'HEAD'], receiver.args.source_revision+'\n'),
        (['git', 'status', '--porcelain', '--', *rt.DEPENDENCIES], ''))]
    bindings = normalized({key: value for key, value in receiver.data.items() if key not in dynamic})
    # These expectations come directly from trusted setup inputs/measurements,
    # not an end-of-run receipt's claims or any observed client result.
    bindings.update(format='count-resource-alias-supplement-1', source_revision=receiver.args.source_revision,
        core_tools_built_from=PRIMARY_CORE, tools=normalized(receiver.tools), limits=LIMITS,
        environment=dict(VIVE_LOOP_PROFILE=None, **rt.ENV), coverage=deepcopy(COVERAGE),
        source_objects=deepcopy(receiver.trusted_source_objects), helper_objects=deepcopy(receiver.trusted_helper_objects),
        fixture_objects=normalized(receiver.trusted_fixtures),
        tool_files=normalized({receiver.norm(path): facts for path, facts in receiver.tool_files.items()}),
        artifacts_relative=receiver.out.relative_to(ROOT).as_posix(), planned_actors=70,
        new_Source_emissions=0, new_nativeC_translations=0, aliases_outside_original75=4,
        counterfeits='deferred-separate-producer',
        primary=dict(path=receiver.norm(receiver.primary_path), identity=list(receiver.primary_identity),
            source_revision=PRIMARY_SOURCE, actual_Core_build=PRIMARY_CORE, status=rt.PASSED,
            commands=len(receiver.primary['commands']), artifacts_relative=receiver.primary_root.relative_to(ROOT).as_posix(),
            source_objects=deepcopy(receiver.primary_contracts['source_objects']),
            helper_objects=deepcopy(receiver.primary_contracts['helper_objects'])),
        imported_products=[dict(unit=item['id'], entry='run', style=item['style'],
            source_context=item['context'], primary_emit=item['id']+'-emit', primary_nativeC=item['id']+'-export')
            for item in receiver.items])
    for key, value in bindings.items():
        seal.same(normalized(receiver.data[key]), value, 'live setup binding.' + key)
    return dict(report_keys=sorted(receiver.data), sealed_status=PASSED,
        bindings=bindings,
        files=normalized(receiver.data['files']), projections=normalized(receiver.data['projections']),
        plan=declared, launchers=launchers, setup_git=normalized(receiver.data['git_commands']),
        guard_git=guard_git, protected_initial=0, protected_after_setup=len(receiver.protected),
        primary_checks=[dict(phase=phase, files=len(receiver.primary['files'])) for phase in ('before', 'after')],
        cleanup_after=[dict(path=s['binary'], after=s['label']) for s in declared if s.get('retire')],
        check_actors=check_actors)


def validate_live_seal(receiver, expected):
    """Adapt the persisted pending report to the pure validator, then publish later."""
    require(expected is not None, 'missing independently captured setup context')
    data = rt.decode((receiver.out / 'report.json').read_text())
    require(data['status'] == 'awaiting-alias-seal', 'report is not pending its seal')
    data['status'] = PASSED
    return seal.validate_seal(data, expected)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--primary-report', type=Path, required=True)
    parser.add_argument('--artifacts', type=Path, required=True)
    parser.add_argument('--source-revision', required=True)
    parser.add_argument('--fixture-revision', required=True)
    parser.add_argument('--core-tools-built-from', required=True)
    parser.add_argument('--lake', required=True)
    parser.add_argument('--cc', default='clang')
    args = parser.parse_args()
    for value in (args.source_revision, args.fixture_revision, args.core_tools_built_from): rt.immutable(value)
    h = rt.helpers()
    tools = dict(lake=rt.executable(args.lake), cc=rt.executable(args.cc), python=rt.executable(sys.executable))
    receiver = AliasReceiver(args, h, tools)
    error, specs, expected = None, [], None
    try:
        require(receiver.data['environment']['VIVE_LOOP_PROFILE'] is None, 'unset VIVE_LOOP_PROFILE')
        receiver.guard('initial')
        rt.same(receiver.git('check-ignore', receiver.data['artifacts_relative']).strip(), receiver.data['artifacts_relative'], 'output is not ignored')
        receiver.setup()
        specs = plan(receiver.items, receiver.primary_contracts, tools, h['contract'])
        receiver.data['planned_actors'] = len(specs)
        receiver.data['setup_git_end'] = len(receiver.data['git_commands']); receiver.save()
        expected = capture_expected(receiver, specs)
        for spec in specs: receiver.actor(spec)
    except BaseException as exc:
        error = exc; receiver.fail(exc, 'campaign')
    finally:
        for binary in receiver.owned:
            if binary.exists() or binary.is_symlink():
                try: receiver.retire(binary, 'failure-finalization')
                except BaseException as exc:
                    receiver.data.setdefault('cleanup_errors', []).append(receiver.norm(exc))
                    if error is None: error = exc
                    receiver.fail(exc, 'cleanup')
        receiver.data['remaining_outputs'] = [receiver.norm(p) for p in receiver.owned if p.exists() or p.is_symlink()]
        receiver.data['recovered_bytes'] = sum(row['bytes'] for row in receiver.data['cleanup'])
        receiver.data['recovered_allocated_bytes'] = sum(row['allocated_bytes'] for row in receiver.data['cleanup'])
        try:
            if receiver.primary_validated: receiver.verify_primary_files('after')
            receiver.guard('final')
        except BaseException as exc:
            if error is None: error = exc
            receiver.fail(exc, 'final-guard')
        receiver.data['status'] = 'awaiting-alias-seal' if error is None else 'failed-informed-alias-supplement'
        receiver.save()
    if error is not None: raise error
    try: validate_live_seal(receiver, expected)
    except BaseException as exc:
        receiver.fail(exc, 'seal'); raise
    receiver.data.update(status=PASSED, coverage=dict(informed_aliases=4, Source_emissions=0,
        reused_client_products=4, Reference=8, native=24, builds=12))
    receiver.save(); print(json.dumps(dict(status=PASSED, coverage=receiver.data['coverage'])))
    return 0


if __name__ == '__main__':
    raise SystemExit(main())
