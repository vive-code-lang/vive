#!/usr/bin/env python3
"""Normal R1 editor/context/freshness checks and an informed Ok7 callable client.

A separate informed normal-tool qualification. No direct
resource_edit API or new recheck mode is implemented by this receiver.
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
CASE = REL + 'normal-tools/case.json'
PASSED = 'passed-informed-normal-R1-tools-and-Ok7-client'
COVERAGE = dict(engines=2, commands=160, changed_Source_units=4, Reference=4, builds=12, native=12)


def require(value, message):
    if not value: raise ValueError(message)


def public_runtime():
    path = ROOT / REL / 'runtime.py'
    require(path.resolve() == path and not path.is_symlink(), 'unexpected public helper origin')
    spec = importlib.util.spec_from_file_location('_count_resource_normal_runtime', path)
    require(spec is not None and spec.loader is not None, 'missing public runtime loader')
    module = importlib.util.module_from_spec(spec); sys.modules[spec.name] = module
    spec.loader.exec_module(module)
    require(module.ROOT == ROOT and Path(module.__file__).resolve() == path, 'wrong public runtime')
    return module


rt = public_runtime()


def identity(path):
    info = path.lstat()
    return [info.st_dev, info.st_ino, info.st_size, info.st_mtime_ns, info.st_nlink, stat.S_IMODE(info.st_mode)]


def tree(root):
    result = {}
    for path in sorted(root.rglob('*')):
        info = path.lstat(); name = path.relative_to(root).as_posix()
        require(path.resolve() == path and not path.is_symlink(), 'redirected workspace file')
        if stat.S_ISDIR(info.st_mode): result[name] = dict(kind='directory', mode=oct(stat.S_IMODE(info.st_mode)))
        else:
            require(stat.S_ISREG(info.st_mode) and info.st_nlink == 1, 'nonregular/hardlinked workspace input')
            result[name] = dict(kind='file', mode=oct(stat.S_IMODE(info.st_mode)), text=path.read_text())
    return result


class Tools(rt.Receiver):
    def __init__(self, args, h, tools):
        super().__init__(args, h, tools)
        self.work, self.work_state = self.out/'work', None
        self.source, self.provider = self.work/'source.vive', self.work/'provider.vive'
        self.case, self.original, self.provider_original = None, None, None
        self.declared_commands = []
        self.data.update(format='count-resource-normal-tools-1', first_failure=None,
            mutations=[], editor_snapshots=[], checks=[], coverage=deepcopy(COVERAGE),
            mutation_controls='separate-informed-counterfeit-qualification-not-repeated-here',
            limits='Informed normal CLI/editor/context and changed-Ok7 client only; not original75/45, a new recheck implementation, flow-sensitive custody map, concurrency/atomicity proof or rich standalone run/build support.')
        self.data.pop('X2_API', None)
        self.data.pop('input_objects', None)
        self.save()

    def guard(self, phase):
        super().guard(phase)
        if self.work_state is not None: rt.same(tree(self.work), self.work_state, 'unexpected workspace change')

    def fail(self, error, stage):
        row = dict(stage=stage, type=type(error).__name__, message=self.norm(error))
        if self.data['first_failure'] is None: self.data['first_failure'] = row
        self.data['failures'].append(row); self.data['status'] = 'failed-normal-tools'
        self.save()
        if self.work.exists():
            try: self.data['failure_workspace'] = tree(self.work)
            except BaseException as snapshot_error: self.data['failure_workspace_error'] = self.norm(snapshot_error)
        self.save()

    def setup(self):
        rt.same(self.git('diff', self.args.core_tools_built_from, self.args.source_revision, '--', 'core'), '', 'stale Core tools')
        own = Path(__file__).resolve().relative_to(ROOT).as_posix()
        paths = [own, REL+'runtime.py', *rt.HELPER_PATHS.values(), 'surface/tools/context.py',
            'surface/tools/edit_command.py', 'surface/tools/resource_edit.py', 'surface/tools/provider_snapshot.py']
        for path in paths:
            text = self.git('show', self.args.source_revision+':'+path)
            rt.same(self.regular(ROOT/path), text, 'tool/producer differs from its source pin')
            self.protected[ROOT/path] = text
        self.data['helper_objects'] = {path: self.git('rev-parse', self.args.source_revision+':'+path).strip() for path in paths}
        self.data['source_objects'] = {path: self.git('rev-parse', self.args.source_revision+':'+path).strip()
            for path in rt.DEPENDENCIES if path not in rt.INITIALIZERS}
        text = self.git('show', self.args.fixture_revision+':'+CASE)
        rt.same(self.regular(ROOT/CASE), text, 'normal-tool expectations changed after freeze')
        self.protected[ROOT/CASE] = text; self.case = rt.decode(text)
        rt.same((self.case['format'], self.case['engines'], self.case['entries'], self.case['formats']),
            ('informed-count-resource-normal-tools-1', ['interpreted', 'compiled'], ['run', 'scan'],
             ['structured', 'source', 'auto']), 'changed normal-tool fixture profile')
        rt.same((self.case['runtime']['styles'], self.case['runtime']['native_profiles']),
            (list(self.h['contract'].STYLES), list(self.h['contract'].MODES)), 'changed callable runtime profiles')
        self.data['case_object'] = dict(path=CASE, revision=self.args.fixture_revision,
            blob=self.git('rev-parse', self.args.fixture_revision+':'+CASE).strip(), text=text)
        self.original = self.git('show', self.case['base_revision']+':'+self.case['source_path'])
        self.provider_original = self.git('show', self.case['base_revision']+':'+self.case['provider_path'])
        self.data['frozen_inputs'] = [dict(path=self.case[key], revision=self.case['base_revision'],
            blob=self.git('rev-parse', self.case['base_revision']+':'+self.case[key]).strip(), text=value)
            for key, value in (('source_path', self.original), ('provider_path', self.provider_original))]
        require(self.original.count(self.case['body_before']) == 1, 'authored scan body is not unique')
        self.retain(self.out/'originals/source.vive', self.original, role='frozen-original')
        self.retain(self.out/'originals/provider.vive', self.provider_original, role='frozen-original')
        observer = self.git('show', self.args.source_revision+':'+REL+'observer.c')
        rt.same(self.regular(ROOT/REL/'observer.c'), observer, 'observer differs from producer source pin')
        self.retain(self.out/'observer.c', observer, role='typed-real-file-observer')
        self.work.mkdir(mode=0o700)
        for path, value, mode in [(self.source, self.original, 0o640), (self.provider, self.provider_original, 0o644)]:
            path.write_text(value); path.chmod(mode)
        for name, body in [('good', self.case['body_after']), ('stale', self.case['body_stale']),
                           *[(row['id'], row['body']) for row in self.case['bad_bodies']]]:
            path = self.work/(name+'.txt'); path.write_text(body); path.chmod(0o644)
        self.work_state = tree(self.work)
        self.data['initial_workspace'] = deepcopy(self.work_state); self.save()
        dynamic = {'status', 'commands', 'git_commands', 'guards', 'files', 'projections', 'mutations',
            'editor_snapshots', 'checks', 'cleanup', 'failures', 'first_failure', 'remaining_outputs'}
        self.setup_metadata = rt.decode(self.norm(json.dumps({key: value for key, value in self.data.items() if key not in dynamic})))

    def mutation(self, label, path, text):
        self.guard('before-mutation:'+label)
        require(path in (self.source, self.provider), 'unknown controlled mutation')
        expected = deepcopy(self.work_state); expected[path.name]['text'] = text
        before = deepcopy(self.work_state); path.write_text(text)
        rt.same(tree(self.work), expected, 'controlled mutation changed another input')
        self.work_state = expected
        self.data['mutations'].append(dict(label=label, path=self.norm(path), before=before, after=deepcopy(expected)))
        self.guard('after-mutation:'+label)

    def run(self, label, argv, *, code=0, publication=None, editor=False, raw=False, cwd=ROOT):
        self.guard('before:'+label)
        before, old_identity = deepcopy(self.work_state), identity(self.source)
        command = dict(label=label, argv=[str(a) for a in argv], cwd=str(cwd), timeout=300, outcome='attempted')
        command['launcher_argv'] = [self.tools['python'], str(Path(__file__).resolve()), '--_exec', *command['argv']]
        self.declared_commands.append(dict(**{key: deepcopy(command[key]) for key in
            ('label', 'argv', 'cwd', 'timeout', 'launcher_argv')}, returncode=code))
        self.data['commands'].append(command); self.save()
        try:
            p = self.h['processes'].run_process(command['launcher_argv'], cwd=cwd, timeout=300, env={**os.environ, **rt.ENV})
        except BaseException as error:
            command.update(outcome=type(error).__name__, stdout=self.norm(getattr(error, 'stdout', '') or ''),
                           stderr=self.norm(getattr(error, 'stderr', '') or '')); self.save(); raise
        command.update(outcome='completed', returncode=p.returncode, stdout=self.norm(p.stdout), stderr=self.norm(p.stderr)); self.save()
        require(p.returncode == code and not (p.stderr if code == 0 else p.stdout), 'wrong process result/channel: '+label)
        if publication is not None:
            require(code == 0, 'a refusal cannot authorize publication')
            expected = deepcopy(before); expected['source.vive']['text'] = publication
            rt.same(tree(self.work), expected, 'publication changed bytes/mode/inventory outside selected Source')
            self.work_state = expected
        else:
            rt.same(identity(self.source), old_identity, 'read/refused editor command published or touched Source')
        self.guard('after:'+label)
        if editor:
            self.data['editor_snapshots'].append(dict(label=label, before=before, after=tree(self.work),
                source_identity_before=old_identity, source_identity_after=identity(self.source)))
        self.save()
        value = p.stdout if code == 0 else p.stderr
        return value if raw else rt.decode(value)

    def options(self, engine):
        return ['--core-library', self.provider, '--core-query', engine, '--lake', self.tools['lake']]

    def inspect(self, label, engine, expected_body):
        value = self.run(label, [self.tools['python'], ROOT/'surface/vive', 'edit', 'inspect', self.source,
            '--entry', 'scan', *self.options(engine)], editor=True)
        boundary = self.case['inspect_boundary']
        for key, answer in boundary.items(): rt.same(value[key], answer, 'edit boundary changed: '+key)
        rt.same((value['entry'], value['body'], value['validation']),
            ('scan', expected_body, 'surface-check-passed'), 'inspect body/validation changed')
        for key in ('revision', 'provider_revision'): rt.immutable(value[key])
        require('context' not in value, 'normal inspect unexpectedly claims context CLI support')
        return value

    def api(self, label, engine):
        result = {}
        for entry in (None, 'run'):
            value = self.run(label+'-'+(entry or 'full'), [self.tools['python'], ROOT/'surface/vive',
                'api', self.source, *(['--entry', entry] if entry else []), *self.options(engine)])
            signature = {key: self.case['signatures']['run'][key] for key in ('parameters', 'result')}
            expected = dict(profile='scalar-0', module='retained_reader_loops',
                domains={name: bounds for name, bounds in self.case['domains'].items()
                    if entry is None or name not in ('Done', 'Small')},
                functions={name: signature for name in (('run', 'early') if entry is None else ('run',))},
                sums=dict(Report=self.case['report_variants']))
            rt.same({key: val for key, val in value.items() if key != 'fingerprint'}, expected, 'API declaration contract changed')
            require(type(value.get('fingerprint')) is str and len(value['fingerprint']) == 64
                and all(ch in '0123456789abcdef' for ch in value['fingerprint']), 'invalid canonical API fingerprint')
            result[entry or 'full'] = value
        return result

    def contexts(self, label, engine, edited):
        selected = {}
        for entry in self.case['entries']:
            results = {}
            for mode in self.case['formats']:
                value = self.run(label+'-'+entry+'-'+mode, [self.tools['python'], ROOT/'surface/tools/context.py',
                    self.source, '--entry', entry, '--format', mode, *self.options(engine)])
                if mode != 'auto': validate_context(value, self.case, self.source.read_text(), entry, edited, mode)
                results[mode] = value
            source, structured = results['source'], results['structured']
            rt.same(source['revision'], structured['revision'], 'context formats bind different Source')
            size = lambda value: len(json.dumps(value, separators=(',', ':'), ensure_ascii=False).encode())
            rt.same(results['auto'], source if size(source) < size(structured) else structured, 'auto selection changed')
            selected[entry] = results
        return selected


def validate_context(value, case, source, entry, edited, mode):
    rt.same((value['profile'], value['validation'], value['module'], value['entry']),
        ('scalar-0', 'surface-check-passed', 'retained_reader_loops', entry), 'wrong checked context')
    rt.same(value['boundaries'], case['context_boundary'], 'context exceeded its custody/revision boundary')
    rt.immutable(value['revision'])
    if mode == 'source':
        rt.same((value['format'], value['files']), ('source', {'source.vive': source}), 'source context omitted/changed bytes')
        return
    key = 'run' if entry == 'run' else ('scan_after' if edited else 'scan_before')
    rt.same(sorted(value['functions']), case['context_functions'][key], 'context callable closure changed')
    rt.same(value['resources'], dict(Reader=dict(trap_finalizer='close_reader')), 'finalizer contract absent')
    rt.same(value['callers'], case['context_callers'][entry], 'context callers changed')
    rt.same(value['omitted_functions'], 9-len(case['context_functions'][key]), 'context omission count changed')
    domains = {name: bounds for name, bounds in case['domains'].items() if name != 'Small' or key == 'scan_before'}
    rt.same(value['domains'], domains, 'context omitted/changed declared domains')
    rt.same(value['sums'], dict(Report=case['report_variants']) if entry == 'run' else {}, 'context sum contract changed')
    for name, record in value['functions'].items():
        for field, answer in case['signatures'][name].items(): rt.same(record[field], answer, 'context signature changed')
        if name == entry:
            expected_body = case['run_body'] if entry == 'run' else case['body_after'] if edited else case['body_before']
            rt.same((record['body'], record['calls']), (expected_body, case['context_calls'][key]), 'selected context body/calls changed')
        else:
            expected_body = 'Core binding' if name in ('open_reader', 'read_reader', 'close_reader') else 'omitted; use --expand '+name
            rt.same(record['body'], expected_body, 'context advertised unrequested behavior')


def snapshot(r, label, path):
    checked = r.run(label+'-check', [ROOT/'core/.lake/build/bin/vive', 'check', path], raw=True)
    require(checked.startswith('checked '), 'missing actual Core admission')
    value = r.run(label+'-snapshot', [ROOT/'core/.lake/build/bin/declarations', '--snapshot', path])
    require(type(value['version']) is int and value['version'] == 1 and value['entry'] == str(path), 'wrong actual snapshot')
    for name, text in value['sources']: rt.same(Path(name).read_text(), text, 'snapshot not bound to physical source')
    return value


def changed_client(r, engine):
    row = r.case['runtime']; directory = r.out/'runtime'/engine; directory.mkdir(parents=True)
    r.retain(directory/'source.vive', r.source.read_text(), role='edited-Ok7-Source-snapshot')
    script = directory/'script-provider.vive'
    r.retain(script, r.h['reference'].transform_provider(r.provider_original, row['provider'], family='vloop'), role='scripted-provider')
    scripted = snapshot(r, engine+'-script', script)
    rt.same(scripted['interface'], r.provider_snapshot['interface'], 'script changed provider public contracts')
    for style in r.h['contract'].STYLES:
        unit = directory/style; unit.mkdir(); core, mapping = unit/'generated.vive', unit/'source-map.json'
        label = engine+'-'+style
        emitted = r.run(label+'-emit', [r.tools['python'], ROOT/'surface/vive', 'emit-core-export', r.source,
            '--entry', 'run', '--calls', style, '--output', core, '--map', mapping, *r.options(engine)], raw=True)
        rt.same(emitted, '', 'file emission unexpectedly wrote stdout')
        r.retain(core, role='fresh-Source-product'); r.retain(mapping, role='fresh-Source-map')
        source_map = rt.decode(mapping.read_text())
        require(source_map['source'] == 'source.vive' and source_map['mappings'], 'missing actual Source map')
        for mark in source_map['mappings']:
            require(all(type(mark.get(key)) is int and mark[key] > 0 for key in ('core_line', 'line', 'column'))
                and mark['core_line'] <= len(core.read_text().splitlines())
                and mark['line'] <= len(r.source.read_text().splitlines()), 'map position outside actual Source/Core')
        item = dict(style=style, rows=[row], outputs=3)
        actual = snapshot(r, label+'-client', core); r.h['contract'].check_abi(actual['interface'], item)
        projected = unit/'reference.vive'
        text, changes = rt.project_imports(core.read_text(), str(core), str(projected), str(r.provider), str(script))
        r.retain(projected, text, role='import-only-Reference-client')
        r.data['projections'].append(dict(path=r.norm(projected), original=r.norm(core),
            provider=r.norm(r.provider), replacement=r.norm(script), changes=rt.decode(r.norm(json.dumps(changes))), source_emission=False))
        projected_snapshot = snapshot(r, label+'-projection', projected)
        rt.same(projected_snapshot['interface'], actual['interface'], 'Reference projection changed ABI')
        reference = r.run(label+'-Reference', [r.tools['lake'], 'env', 'lean', '--run',
            ROOT/'surface/tests/results/Reference.lean', projected, 'surface_export', ','.join(map(str, row['inputs']))], cwd=ROOT/'core')
        rt.same(reference, row['expected_Reference'], 'actual changed-program Reference differs from authored Ok7')
        export = [ROOT/'core/.lake/build/bin/nativeC', 'export', core, 'surface_export', 'vive_loop']
        for suffix, grant in (('missing', []), ('wrong', ['--trust-foreign-module', r.source])):
            text = r.run(label+'-'+suffix+'-grant', [*export, *grant], code=1, raw=True)
            require('requires host trust' in text, 'wrong/missing grant did not refuse')
        c_text = r.run(label+'-C-export', [*export, '--trust-foreign-module', r.provider], raw=True)
        rt.check_c_abi(c_text, item); c = unit/'generated.c'; r.retain(c, c_text, role='fresh-nativeC-product')
        for mode, flags in r.h['contract'].MODES.items():
            binary = unit/(mode+'.bin'); require(not binary.exists(), 'existing native output'); r.owned.append(binary)
            r.run(label+'-'+mode+'-build', [r.tools['cc'], '-std=c11', *flags, '-DVIVE_OBSERVER_REPORT',
                '-I', ROOT/'core/runtime', c, r.out/'observer.c', '-o', binary], raw=True)
            value = r.run(label+'-'+mode+'-native', [binary, *map(str, r.h['contract'].native_arguments(row))])
            rt.same(value, row['expected_native'], 'actual Ok7 outputs/events/physical lifecycle differs')
            r.retire(binary, label+'-'+mode+'-native')


def workflow(r):
    baseline = None
    for engine in r.case['engines']:
        prefix = engine+'-'
        before = r.inspect(prefix+'inspect-before', engine, r.case['body_before'])
        if baseline is not None: rt.same(before, baseline, 'declaration engines disagree on the same checked bytes')
        baseline = before
        original_api = r.api(prefix+'api-before', engine)
        contexts_before = r.contexts(prefix+'context-before', engine, False)
        for contexts in contexts_before.values():
            rt.same(contexts['structured']['revision'], r.data['frozen_inputs'][0]['blob'], 'standalone context revision is not the exact Source blob')
        r.provider_snapshot = snapshot(r, prefix+'provider-before', r.provider)
        for bad in r.case['bad_bodies']:
            value = r.run(prefix+bad['id'], [r.tools['python'], ROOT/'surface/vive', 'edit', 'apply', r.source,
                '--entry', 'scan', '--expect', before['revision'], '--body-file', r.work/(bad['id']+'.txt'),
                *r.options(engine)], code=2, editor=True)
            rt.same((value['status'], value['diagnostic']['code']), ('rejected', bad['diagnostic']), 'wrong unsafe edit refusal')
            rt.same(r.inspect(prefix+bad['id']+'-inspect', engine, r.case['body_before']), before, 'refused edit changed old revision')
        expected_source = r.original.replace(r.case['body_before'], r.case['body_after'], 1)
        applied = r.run(prefix+'apply-Ok7', [r.tools['python'], ROOT/'surface/vive', 'edit', 'apply', r.source,
            '--entry', 'scan', '--expect', before['revision'], '--body-file', r.work/'good.txt',
            *r.options(engine)], publication=expected_source, editor=True)
        rt.same((applied['status'], applied['validation'], applied['durability']),
            ('applied', 'surface-check-passed', 'fsync-completed'), 'edit did not publish durably')
        for key, answer in r.case['inspect_boundary'].items(): rt.same(applied[key], answer, 'apply boundary changed')
        after = r.inspect(prefix+'inspect-Ok7', engine, r.case['body_after'])
        rt.same(after['revision'], applied['revision'], 'apply/inspect revisions differ')
        require(after['revision'] != before['revision'] and after['provider_revision'] == before['provider_revision']
            and applied['provider_revision'] == before['provider_revision'], 'wrong edit revision scope')
        rt.same(r.api(prefix+'api-Ok7', engine), original_api, 'private body edit changed public API')
        contexts_after = r.contexts(prefix+'context-Ok7', engine, True)
        for entry in contexts_after:
            require(contexts_after[entry]['structured']['revision'] != contexts_before[entry]['structured']['revision'],
                'private body edit did not invalidate Source-only context revision')
        changed_client(r, engine)
        def stale(label, token):
            value = r.run(prefix+label, [r.tools['python'], ROOT/'surface/vive', 'edit', 'apply', r.source,
                '--entry', 'scan', '--expect', token, '--body-file', r.work/'stale.txt', *r.options(engine)], code=2, editor=True)
            rt.same((value['status'], value['code']), ('rejected', 'E_STALE'), 'old combined revision authorized publication')
        stale('stale-pre-edit-token', before['revision'])
        r.mutation(prefix+'outside-body-comment', r.source, expected_source+r.case['source_comment'])
        stale('stale-Source', after['revision'])
        changed = r.inspect(prefix+'inspect-commented-Source', engine, r.case['body_after'])
        require(changed['revision'] != after['revision'], 'outside-body Source change did not invalidate edit token')
        rt.same(r.api(prefix+'api-commented-Source', engine), original_api, 'Source comment changed API')
        r.mutation(prefix+'restore-Ok7-Source', r.source, expected_source)
        r.mutation(prefix+'provider-comment', r.provider, r.provider_original+r.case['provider_comment'])
        stale('stale-provider', after['revision'])
        changed = r.inspect(prefix+'inspect-commented-provider', engine, r.case['body_after'])
        require(changed['revision'] != after['revision'] and changed['provider_revision'] != after['provider_revision'], 'provider comment did not invalidate combined edit token')
        provider_after = snapshot(r, prefix+'provider-commented', r.provider)
        rt.same(provider_after['interface'], r.provider_snapshot['interface'], 'comment changed checked provider declarations')
        require(provider_after['sources'] != r.provider_snapshot['sources'], 'provider snapshots failed to retain changed bytes')
        rt.same(r.api(prefix+'api-commented-provider', engine), original_api, 'provider comment changed public API')
        rt.same(r.contexts(prefix+'context-commented-provider', engine, True), contexts_after,
                'provider comment changed Source-only context facts/revision')
        r.mutation(prefix+'restore-provider', r.provider, r.provider_original)
        unsupported(r, engine)
        r.mutation(prefix+'restore-original-Source', r.source, r.original)
        rt.same(r.inspect(prefix+'inspect-restored', engine, r.case['body_before']), before, 'exact restoration changed source/provider identity')
        r.data['checks'].append(dict(engine=engine, status='completed-normal-tools'))


def unsupported(r, engine):
    for case in r.case['unsupported']:
        if case['id'] == 'provider-free-context':
            argv = [r.tools['python'], ROOT/'surface/tools/context.py', r.source, '--entry', 'run']
        elif case['id'] == 'source-context-invalid-expand':
            argv = [r.tools['python'], ROOT/'surface/tools/context.py', r.source, '--entry', 'run',
                    '--format', 'source', '--expand', 'absent', *r.options(engine)]
        else:
            argv = [r.tools['python'], ROOT/'surface/vive', case['command'], r.source,
                    '--entry', case.get('entry', 'run'), *r.options(engine)]
            if case['command'] in ('run', 'build'): argv += ['--inputs', '[3,0,0]']
            if case['command'] == 'build': argv += ['--output', r.out/(engine+'-forbidden-build.bin')]
        value = r.run(engine+'-'+case['id'], argv, code=2)
        code = value.get('code', value.get('diagnostic', {}).get('code'))
        rt.same((value['status'], code), ('rejected', case['diagnostic']), 'unsupported tool/profile did not refuse')
        require(not (r.out/(engine+'-forbidden-build.bin')).exists(), 'unsupported build published output')


def declared_stages(case):
    """Independent workflow order/codes, not an observed-command recount."""
    result = []
    def add(label, code=0): result.append([label, code])
    def apis(prefix):
        for entry in ('full', 'run'): add(prefix+'-'+entry)
    def contexts(prefix):
        for entry in ('run', 'scan'):
            for mode in ('structured', 'source', 'auto'): add(prefix+'-'+entry+'-'+mode)
    def snap(prefix): add(prefix+'-check'); add(prefix+'-snapshot')
    for engine in ('interpreted', 'compiled'):
        prefix = engine+'-'
        add(prefix+'inspect-before'); apis(prefix+'api-before'); contexts(prefix+'context-before')
        snap(prefix+'provider-before')
        for bad in ('index-write', 'close-continue'):
            add(prefix+bad, 2); add(prefix+bad+'-inspect')
        add(prefix+'apply-Ok7'); add(prefix+'inspect-Ok7'); apis(prefix+'api-Ok7'); contexts(prefix+'context-Ok7')
        snap(engine+'-script')
        for style in ('inline', 'shared'):
            unit = prefix+style
            add(unit+'-emit'); snap(unit+'-client'); snap(unit+'-projection'); add(unit+'-Reference')
            add(unit+'-missing-grant', 1); add(unit+'-wrong-grant', 1); add(unit+'-C-export')
            for mode in ('O0', 'O2', 'sanitized'):
                add(unit+'-'+mode+'-build'); add(unit+'-'+mode+'-native')
        add(prefix+'stale-pre-edit-token', 2); add(prefix+'stale-Source', 2)
        add(prefix+'inspect-commented-Source'); apis(prefix+'api-commented-Source')
        add(prefix+'stale-provider', 2); add(prefix+'inspect-commented-provider')
        snap(prefix+'provider-commented'); apis(prefix+'api-commented-provider')
        contexts(prefix+'context-commented-provider')
        for item in ('rich-run', 'rich-build', 'private-api', 'provider-free-context', 'source-context-invalid-expand'):
            add(prefix+item, 2)
        add(prefix+'inspect-restored')
    require(len(result) == len({row[0] for row in result}) == 160, 'changed declared normal-tool stages')
    return result


def seal_report(data, trusted):
    """Integrity seal of live semantically checked stages; never an answer oracle.

    trusted is captured by this producer after the literal/ABI/context checks,
    not loaded from the untrusted saved receipt. Qualification still requires
    the actual live tool/runtime validations; this is not a summary-only grader.
    """
    rt.same(sorted(data), trusted['keys'], 'loaded report field inventory changed')
    for key, value in trusted['metadata'].items(): rt.same(data[key], value, 'loaded metadata changed: '+key)
    require(data['status'] == 'awaiting-normal-tools-seal' and not data['failures']
        and data['first_failure'] is None and not data['remaining_outputs'], 'failed/premature normal-tool seal')
    for key in ('commands', 'git_commands', 'guards', 'files', 'projections', 'mutations', 'editor_snapshots',
                'checks', 'cleanup', 'recovered_allocated_bytes'):
        rt.same(data[key], trusted[key], 'validated live transcript changed: '+key)
    rt.same([[row['label'], row['returncode']] for row in data['commands']], trusted['stages'], 'missing/reordered stage')
    for actual, intended in zip(data['commands'], trusted['declared_commands']):
        require(actual['outcome'] == 'completed', 'process failure is not a semantic refusal')
        for key in ('label', 'argv', 'cwd', 'timeout', 'launcher_argv', 'returncode'):
            rt.same(actual[key], intended[key], 'actual process differs from pre-exec identity')
    require(len(data['cleanup']) == 12 and all(row['removed'] is True and row['absent'] is True
        and row['consumers'] == [] and row['bytes'] > 0 for row in data['cleanup']), 'native outputs were not safely retired')
    require(len(data['projections']) == 4 and len(data['mutations']) == 10, 'missing projected clients/freshness changes')
    return True


def trusted_seal_context(r):
    require(not r.data['failures'] and len(r.data['checks']) == 2, 'workflow has not validated all semantics')
    norm = lambda value: rt.decode(r.norm(json.dumps(value)))
    result = dict(keys=sorted(r.data), metadata=deepcopy(r.setup_metadata),
        stages=declared_stages(r.case), declared_commands=norm(r.declared_commands))
    for key in ('commands', 'git_commands', 'guards', 'files', 'projections', 'mutations', 'editor_snapshots',
                'checks', 'cleanup', 'recovered_allocated_bytes'): result[key] = norm(r.data[key])
    return result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ('artifacts', 'source-revision', 'fixture-revision', 'core-tools-built-from', 'lake'):
        parser.add_argument('--'+name, required=True, type=Path if name == 'artifacts' else str)
    parser.add_argument('--cc', default='clang'); args = parser.parse_args()
    for value in (args.source_revision, args.fixture_revision, args.core_tools_built_from): rt.immutable(value)
    h = rt.helpers(); tools = dict(python=rt.executable(sys.executable), lake=rt.executable(args.lake), cc=rt.executable(args.cc))
    r = Tools(args, h, tools); error = None
    try:
        require(r.data['environment']['VIVE_LOOP_PROFILE'] is None, 'unset VIVE_LOOP_PROFILE')
        r.guard('initial'); rt.same(r.git('check-ignore', r.data['artifacts_relative']).strip(), r.data['artifacts_relative'], 'output not ignored')
        r.setup(); workflow(r)
        rt.same([[row['label'], row['returncode']] for row in r.data['commands']], declared_stages(r.case), 'missing/reordered actual command')
        rt.same(tree(r.work), r.data['initial_workspace'], 'successful workflow did not restore original Source/provider bytes/modes/inventory')
        rt.same(r.data['checks'], [dict(engine=e, status='completed-normal-tools') for e in r.case['engines']], 'missing tool engine')
        require(len(r.data['cleanup']) == 12 and len(r.data['projections']) == 4, 'missing runtime/cleanup stages')
    except BaseException as exc:
        error = exc; r.fail(exc, 'workflow')
    finally:
        for binary in r.owned:
            if binary.exists() or binary.is_symlink():
                try: r.retire(binary, 'failure-finalization')
                except BaseException as exc:
                    if error is None: error = exc
                    r.fail(exc, 'cleanup')
        r.data['remaining_outputs'] = [r.norm(p) for p in r.owned if p.exists() or p.is_symlink()]
        try: r.guard('final')
        except BaseException as exc:
            if error is None: error = exc
            r.fail(exc, 'final-guard')
        r.data['recovered_allocated_bytes'] = sum(row['allocated_bytes'] for row in r.data['cleanup']); r.save()
    if error is not None: raise error
    require(not r.data['failures'] and not r.data['remaining_outputs'], 'failed tool receipt')
    r.data.update(status='awaiting-normal-tools-seal', coverage=deepcopy(COVERAGE)); r.save()
    trusted = trusted_seal_context(r)
    try: seal_report(rt.decode((r.out/'report.json').read_text()), trusted)
    except BaseException as exc:
        r.fail(exc, 'seal'); raise
    r.data['status'] = PASSED
    r.save(); print(json.dumps(dict(status=PASSED, coverage=r.data['coverage']))); return 0


if __name__ == '__main__': raise SystemExit(main())
