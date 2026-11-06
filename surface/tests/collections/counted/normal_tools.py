"""Guarded normal tool and edit replay for counted closed instances.

Normal CLI/context/editor only. Native/runtime follow-through is an unrun handoff.
No checkout compiler modules or historical qualification setup are imported.
"""
import argparse
from copy import deepcopy
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import stat
import subprocess
import sys
import types

sys.dont_write_bytecode = True
ROOT = next(p for p in Path(__file__).resolve().parents if (p/'AGENTS.md').is_file() and (p/'surface/vive').is_file())
CORE = ROOT/'core'
PUBLIC = 'surface/tests/collections/counted/normal_tools.py'
PACKET = 'surface/tests/collections/counted/normal-tools/'
FREEZE = '78b8c4bbc382076192ece70ed05eee82a83a81ec'
PROCESS = 'surface/tests/cross_layer/processes.py'


def require(value, message):
    if not value: raise RuntimeError(message)


def canonical(value):
    return json.dumps(value, sort_keys=True, separators=(',', ':'), ensure_ascii=False, allow_nan=False).encode()


def same(actual, expected, message):
    if isinstance(actual, bytes) or isinstance(expected, bytes):
        require(type(actual) is bytes and type(expected) is bytes and actual == expected, message)
    else: require(canonical(actual) == canonical(expected), message)


def blob(raw):
    return hashlib.sha1(b'blob '+str(len(raw)).encode()+b'\0'+raw).hexdigest()


def identity(path, content=False):
    info = path.lstat()
    require(path.resolve() == path and stat.S_ISREG(info.st_mode) and info.st_nlink == 1, 'redirected/nonregular/hardlinked input: '+str(path))
    value = [info.st_dev, info.st_ino, info.st_size, info.st_mtime_ns, info.st_nlink, stat.S_IMODE(info.st_mode)]
    return dict(identity=value, blob=blob(path.read_bytes())) if content else value


def tree(root):
    result = {}
    for path in sorted(root.rglob('*')):
        require(not path.is_symlink(), 'workspace symlink')
        if path.is_dir(): result[path.relative_to(root).as_posix()] = dict(directory=stat.S_IMODE(path.stat().st_mode))
        else: result[path.relative_to(root).as_posix()] = identity(path, True)
    return result


def tool_identity(path, content=False):
    target = path.resolve(strict=True); info = target.stat(); link = path.lstat()
    require(stat.S_ISREG(info.st_mode) and os.access(target, os.X_OK), 'nonexecutable tool')
    value = dict(requested=str(path), canonical=str(target), identity=[info.st_dev, info.st_ino, info.st_size, info.st_mtime_ns, stat.S_IMODE(info.st_mode)],
                 requested_identity=[link.st_dev, link.st_ino, link.st_size, link.st_mtime_ns, link.st_mode])
    return dict(value, blob=blob(target.read_bytes())) if content else value


def expected_context(case, raw, body, source_format=False):
    lit = case['context_literal']; api = case['api_literal']
    common = {key: deepcopy(lit[key]) for key in ('profile', 'module', 'entry', 'validation', 'boundaries')}
    common['revision'] = blob(raw)
    if source_format: return dict(common, format='source', files={'source.vive': raw.decode()})
    functions = deepcopy(lit['functions']); functions['run']['body'] = body
    return dict(common, domains=deepcopy(api['full_domains']), sums=deepcopy(api['sums']),
                resources=deepcopy(lit['resources']), functions=functions, callers=[], omitted_functions=0)


def expected_api(case, selected):
    lit = case['api_literal']; value = {k: deepcopy(lit[k]) for k in ('profile', 'module', 'functions', 'sums')}
    value['domains'] = {k: v for k, v in lit['full_domains'].items() if not selected or k in lit['selected_domain_keys']}
    return dict(value, fingerprint=hashlib.sha256(canonical(value)).hexdigest())


def plan(engines):
    rows = [('provider-original', 0)]
    for engine in engines:
        for label in ('provider-before', 'check-before', 'api-before-full', 'api-before-run',
                      'context-before-structured', 'context-before-source', 'context-before-auto', 'inspect-before',
                      'apply-count', 'check-after', 'api-after-full', 'api-after-run',
                      'context-after-structured', 'context-after-source', 'context-after-auto', 'inspect-after',
                      'old-while-revision', 'immutable-index', 'consume-before-continue', 'source-stale', 'inspect-restored',
                      'provider-comment', 'check-provider', 'api-provider-full', 'api-provider-run',
                      'context-provider-structured', 'context-provider-source', 'context-provider-auto',
                      'provider-source-stale', 'inspect-provider'):
            rows.append((engine+'-'+label, 2 if label in ('old-while-revision', 'immutable-index', 'consume-before-continue', 'source-stale', 'provider-source-stale') else 0))
    return rows + [('provider-final', 0)]


class Receiver:
    def __init__(self, args):
        self.args = args; self.out = args.out.absolute(); self.current = 'setup'; self.watched = {}; self.tool_files = {}; self.work_state = None
        require(self.out.resolve() == self.out and self.out.is_relative_to(ROOT/'.local') and not self.out.exists(), 'fresh canonical .local output required')
        self.out.mkdir(mode=0o700); self.work = self.out/'work'; self.work.mkdir(mode=0o700)
        self.data = dict(status='running', format='counted-instance-normal-tools-1', source_revision=args.source_revision,
                         packet_revision=FREEZE, core_tools_built_from=args.core_tools_built_from, python_optimize=sys.flags.optimize,
                         commands=[], git_commands=[], files=[], mutations=[], checks=[], first_failure=None, runtime_executed=False,
                         handoffs=[], limits='Normal existing CLI/context/editor only; no captured authority, runtime, cost or native theorem.')
        self.save()

    def save(self):
        temporary = self.out/'report.tmp'; temporary.write_bytes(json.dumps(self.data, indent=2, allow_nan=False).encode()+b'\n'); temporary.replace(self.out/'report.json')

    def git(self, *args):
        row = dict(argv=['git', *args], cwd=str(ROOT), outcome='attempted'); self.data['git_commands'].append(row); self.save()
        result = subprocess.run(row['argv'], cwd=ROOT, capture_output=True, timeout=60)
        row.update(returncode=result.returncode, stdout=result.stdout.decode(), stderr=result.stderr.decode(), outcome='completed'); self.save()
        require(result.returncode == 0 and not result.stderr, 'Git source read failed'); return result.stdout

    def retain(self, relative, raw, role):
        path = self.out/relative; path.parent.mkdir(parents=True, exist_ok=True)
        require(not path.exists(), 'refuse retained evidence overwrite'); path.write_bytes(raw); self.watched[path] = identity(path, True)
        self.data['files'].append(dict(path=relative, blob=blob(raw), bytes=len(raw), role=role)); self.save(); return path

    def bind(self, revision, path):
        raw = self.git('show', revision+':'+path)
        require((ROOT/path).read_bytes() == raw, 'current input differs from Git: '+path)
        self.retain('inputs/'+revision+'/'+path, raw, 'Git-bound-input'); return raw

    def guard(self, full=False):
        same(self.git('rev-parse', 'HEAD').decode().strip(), self.args.source_revision, 'HEAD changed')
        require(not self.git('status', '--porcelain', '--untracked-files=normal'), 'dirty producing checkout')
        require(not (ROOT/'surface/__init__.py').exists() and not (ROOT/'surface/__init__.py').is_symlink(), 'unreviewed Surface namespace initializer')
        for path, value in self.watched.items(): same(identity(path, True), value, 'bound file/receipt changed')
        for path, value in self.tool_files.items(): same(tool_identity(path, full), value if full else {k: v for k, v in value.items() if k != 'blob'}, 'live tool changed')
        if self.work_state is not None: same(tree(self.work), self.work_state, 'unexpected workspace bytes/identity/inventory change')

    def refresh(self):
        self.work_state = tree(self.work)

    def mutate(self, label, path, raw):
        self.guard(); before = deepcopy(self.work_state); path.write_bytes(raw); after = tree(self.work); key = path.relative_to(self.work).as_posix()
        same({k: v for k, v in after.items() if k != key}, {k: v for k, v in before.items() if k != key}, 'mutation touched another input')
        same(after[key]['blob'], blob(raw), 'wrong mutation bytes'); same(after[key]['identity'][-1], before[key]['identity'][-1], 'mutation changed mode')
        self.work_state = after; self.data['mutations'].append(dict(label=label, path=str(path), before=before[key], after=after[key])); self.save()

    def run(self, label, argv, code=0, publication=None):
        self.current = label; self.guard(); same([label, code], self.data['plan'][len(self.data['commands'])], 'unplanned/reordered actor')
        before = deepcopy(self.work_state); directory = self.out/'commands'/('%03d-' % len(self.data['commands'])+label); directory.mkdir(parents=True)
        row = dict(label=label, argv=list(map(str, argv)), cwd=str(ROOT), timeout=300, expected_exit=code, outcome='attempted', directory=str(directory.relative_to(self.out)))
        self.data['commands'].append(row); self.save()
        try: result = self.processes.run_process(row['argv'], cwd=ROOT, timeout=300, env=self.env)
        except BaseException as error:
            for key in ('stdout', 'stderr'):
                value = getattr(error, key, '') or ''; (directory/(key+'.bin')).write_bytes(value.encode() if type(value) is str else value)
            row.update(outcome=type(error).__name__, message=str(error)); self.save(); raise
        (directory/'stdout.txt').write_text(result.stdout); (directory/'stderr.txt').write_text(result.stderr)
        row.update(outcome='completed', returncode=result.returncode); self.save()
        require(result.returncode == code and not (result.stderr if code == 0 else result.stdout), label+': wrong exit/channel')
        require('Traceback (most recent call last)' not in result.stderr, 'traceback is not an expected refusal')
        if publication is not None:
            path, raw = publication; after = tree(self.work); key = path.relative_to(self.work).as_posix()
            same({k: v for k, v in after.items() if k != key}, {k: v for k, v in before.items() if k != key}, 'publication changed other workspace files/products')
            same(after[key]['blob'], blob(raw), 'publication not byte-identical frozen count'); same(after[key]['identity'][-1], before[key]['identity'][-1], 'publication changed mode')
            require(after[key]['identity'][:2] != before[key]['identity'][:2], 'successful edit did not replace Source inode')
            self.work_state = after
        self.guard(); self.data['checks'].append(dict(label=label, workspace_before=before, workspace_after=deepcopy(self.work_state))); self.save()
        return json.loads(result.stdout if code == 0 else result.stderr)

    def snapshot(self, label, provider):
        value = self.run(label, [self.tools['declarations'], '--snapshot', provider])
        same(sorted(value), ['entry', 'interface', 'sources', 'version'], 'incomplete provider snapshot')
        same([value['version'], value['entry']], [1, str(provider)], 'wrong provider snapshot root')
        require(type(value['interface']) is dict and type(value['sources']) is list and 1 <= len(value['sources']) <= 128, 'invalid full provider closure/interface')
        names = set(); size = 0
        for name, text in value['sources']:
            path = Path(name); require(name not in names and path.resolve() == path and path.is_file(), 'duplicate/redirected closure source'); names.add(name)
            raw = text.encode(); size += len(raw); require(path.read_bytes() == raw, 'provider snapshot/source bytes differ')
            if provider.is_relative_to(CORE):
                require(path.is_relative_to(CORE) and path.suffix == '.vive', 'closure outside Core library sources')
                require(self.git('show', self.args.source_revision+':'+path.relative_to(ROOT).as_posix()) == raw, 'provider differs from producing Git')
            else: require(path.is_relative_to(provider.parent.parent) and path.is_relative_to(self.work), 'copied provider escaped owned library tree')
        same(value['sources'][0][0], str(provider), 'closure root not first'); require(size <= 4*1024*1024, 'provider closure exceeds existing profile')
        manifest = {key: value[key] for key in ('entry', 'sources')}
        return value, blob(b'vive-core-provider-source-v1\0'+canonical(manifest))

    def setup(self):
        require(Path(__file__).resolve() == ROOT/PUBLIC, 'promote and commit receiver before use')
        for pin in (self.args.source_revision, self.args.core_tools_built_from): require(re.fullmatch('[0-9a-f]{40}', pin) is not None, 'full Git pins required')
        self.guard(); self.data['source_tree'] = self.git('rev-parse', 'HEAD^{tree}').decode().strip()
        self.tools = {'python': Path(sys.executable).absolute(), 'lake': Path(shutil.which(self.args.lake) or self.args.lake).absolute(),
                      **{name: CORE/'.lake/build/bin'/name for name in ('vive', 'declarations', 'nativeC')}}
        self.tool_files = {path: tool_identity(path, True) for path in self.tools.values()}; self.data['tools'] = {k: self.tool_files[v] for k, v in self.tools.items()}
        receipt = self.args.build_report.absolute(); self.watched[receipt] = identity(receipt, True)
        require(receipt.lstat().st_uid == os.getuid(), 'build receipt not task-owner controlled')
        raw = receipt.read_bytes(); same(blob(raw), self.watched[receipt]['blob'], 'build receipt changed while reading')
        self.retain('prerequisites/actual-Core-build.json', raw, 'separate-actual-build-receipt'); build = json.loads(raw)
        core_tree = self.git('rev-parse', self.args.core_tools_built_from+':core').decode().strip()
        same([build['status'], build['revision'], build['core_tree'], build['exit_code']], ['passed', self.args.core_tools_built_from, core_tree, 0], 'wrong actual build receipt')
        same(build['command'], [str(self.tools['lake']), 'build', 'vive', 'declarations', 'nativeC'], 'wrong coherent build command'); same(build['cwd'], str(CORE), 'wrong build cwd')
        same(self.git('rev-parse', self.args.source_revision+':core').decode().strip(), core_tree, 'Core tree differs from actual build; no implicit delta waiver')
        self.bind(self.args.source_revision, PUBLIC)
        helper = self.bind(self.args.source_revision, PROCESS); self.processes = types.ModuleType('_counted_tools_processes')
        exec(compile(helper, str(ROOT/PROCESS), 'exec', dont_inherit=True, optimize=sys.flags.optimize), self.processes.__dict__)
        self.case = json.loads(self.bind(FREEZE, PACKET+'case.json')); self.bind(FREEZE, PACKET+'CONTRACT.md')
        same([self.case['schema'], self.case['engines']], ['proposed-counted-instance-normal-tools/1', ['interpreted', 'compiled']], 'changed frozen case profile')
        self.data['plan'] = [list(row) for row in plan(self.case['engines'])]
        c = self.case['source']; self.before = self.bind(self.case['freeze_git'], c['before']['path']); self.after = self.bind(self.case['freeze_git'], c['after']['path'])
        same([blob(self.before), blob(self.after)], [c['before']['blob'], c['after']['blob']], 'frozen Source blobs differ')
        changed = self.before.decode()
        for edit in c['authored_changes']:
            same(changed.count(edit['old']), edit['occurrences'], 'authored edit not unique'); changed = changed.replace(edit['old'], edit['new'], edit['occurrences'])
        same(changed.encode(), self.after, 'authored changes do not yield frozen Source')
        self.body = '\n'.join(c['body_after_lines']); header, sep, tail = self.after.decode().partition('pub run(')
        require(sep and tail.endswith('}\n'), 'ambiguous frozen run source'); start = tail.index('{')
        self.old_body = self.before.decode().split('pub run(', 1)[1]; self.old_body = self.old_body[self.old_body.index('{'):-1]
        same(tail[start:-1], self.body, 'literal replacement body differs from frozen count')
        self.env = {k: v for k, v in os.environ.items() if k in ('PATH', 'HOME', 'LANG', 'LD_LIBRARY_PATH', 'TMPDIR')}
        self.env.update(PATH=str(self.tools['lake'].parent)+os.pathsep+self.env.get('PATH', ''), LC_ALL='C', TZ='UTC', PYTHONDONTWRITEBYTECODE='1')
        self.data['environment'] = {key: self.env[key] for key in ('LC_ALL', 'TZ', 'PYTHONDONTWRITEBYTECODE')}
        self.public = [self.tools['python'], '-I', '-S', '-B', '-X', 'pycache_prefix='+str(self.out/'unused-pyc'), *(['-O'] if sys.flags.optimize else []), ROOT/'surface/vive']
        self.refresh(); self.save()

    def inspect(self, label, source, options, body, provider_revision):
        value = self.run(label, [*self.public, 'edit', 'inspect', source, '--entry', 'run', *options])
        expected = {k: deepcopy(self.case['edit_literal'][k]) for k in ('entry', 'profile', 'experiment', 'revision_scope', 'core_admission', 'validation', 'boundaries')}
        revision = blob(b'vive-provider-bound-edit-v1\0'+json.dumps([blob(source.read_bytes()), provider_revision], separators=(',', ':')).encode())
        same(value, dict(expected, body=body, provider_revision=provider_revision, revision=revision), 'inspect body/revisions/boundary changed'); return value

    def ordinary(self, prefix, source, options, body):
        same(self.run(prefix.replace('ordinary', 'check'), [*self.public, 'check', source, *options]), self.case['check_literal'], 'normal check changed')
        outputs = {}
        for selected in (False, True):
            label = prefix.replace('ordinary', 'api')+('-run' if selected else '-full')
            value = self.run(label, [*self.public, 'api', source, *(['--entry', 'run'] if selected else []), *options])
            same(value, expected_api(self.case, selected), 'literal API/fingerprint changed')
        raw = source.read_bytes(); structured = expected_context(self.case, raw, body); full = expected_context(self.case, raw, body, True)
        for mode in ('structured', 'source', 'auto'):
            value = self.run(prefix.replace('ordinary', 'context')+'-'+mode, [*self.public[:len(self.public)-1], ROOT/'surface/tools/context.py', source, '--entry', 'run', '--format', mode, *options])
            expected = full if mode == 'source' or (mode == 'auto' and len(canonical(full)) < len(canonical(structured))) else structured
            same(value, expected, 'literal context/revision/format differs'); outputs[mode] = value
        return outputs

    def refuse(self, label, source, options, bodyfile, revision, code):
        value = self.run(label, [*self.public, 'edit', 'apply', source, '--entry', 'run', '--expect', revision, '--body-file', bodyfile, *options], 2)
        same(sorted(value), ['code', 'message', 'status'] if code == 'E_STALE' else ['diagnostic', 'status'], 'unexpected refusal payload shape')
        same(value.get('status'), 'rejected', 'tool error is not intended refusal')
        same(value.get('code') if code == 'E_STALE' else value.get('diagnostic', {}).get('code'), code, 'wrong refusal code/path')
        require(not ({'facts', 'dependencies', 'revision'} & value.keys()), 'refusal advertised successful payload')
        if code != 'E_STALE':
            diagnostic = value['diagnostic']; require(type(diagnostic.get('line')) is int and diagnostic['line'] > 0 and type(diagnostic.get('column')) is int and diagnostic['column'] > 0 and type(diagnostic.get('message')) is str, 'unlocated/malformed semantic refusal')
            if 'source' in diagnostic: require(diagnostic['source'] in (str(source), source.name), 'diagnostic refers to wrong authored source')

    def execute(self):
        original, _ = self.snapshot('provider-original', ROOT/self.case['source']['provider'])
        for engine in self.case['engines']:
            self.guard(); directory = self.work/engine; directory.mkdir(); source = directory/'source.vive'; source.write_bytes(self.before); source.chmod(0o640)
            for name, text in original['sources']:
                path = directory/'core'/Path(name).relative_to(CORE); path.parent.mkdir(parents=True, exist_ok=True); path.write_text(text); path.chmod(0o644)
            provider = directory/self.case['source']['provider']; good = directory/'count.body'; good.write_text(self.body)
            bodies = {}
            for row in self.case['refusals']:
                if 'replace_once' not in row: continue
                edit = row['replace_once']; require(self.body.count(edit['old']) == 1, 'ambiguous invalid-body edit')
                path = directory/(row['id']+'.body'); path.write_text(self.body.replace(edit['old'], edit['new'], 1)); bodies[row['id']] = path
            self.refresh(); self.data['mutations'].append(dict(label=engine+'-materialize', workspace=deepcopy(self.work_state))); self.save()
            options = ['--core-library', provider, '--lake', self.tools['lake'], '--core-query', engine]; p = engine+'-'
            before_provider, provider_revision = self.snapshot(p+'provider-before', provider)
            self.ordinary(p+'ordinary-before', source, options, self.old_body)
            old = self.inspect(p+'inspect-before', source, options, self.old_body, provider_revision)
            applied = self.run(p+'apply-count', [*self.public, 'edit', 'apply', source, '--entry', 'run', '--expect', old['revision'], '--body-file', good, *options], publication=(source, self.after))
            expected = {k: deepcopy(self.case['edit_literal'][k]) for k in ('profile', 'experiment', 'revision_scope', 'core_admission', 'validation', 'boundaries')}
            revision = blob(b'vive-provider-bound-edit-v1\0'+json.dumps([blob(self.after), provider_revision], separators=(',', ':')).encode())
            same(applied, dict(expected, **self.case['edit_literal']['apply'], provider_revision=provider_revision, revision=revision), 'applied boundary/durability/revision changed')
            contexts = self.ordinary(p+'ordinary-after', source, options, self.body)
            current = self.inspect(p+'inspect-after', source, options, self.body, provider_revision)
            self.refuse(p+'old-while-revision', source, options, good, old['revision'], 'E_STALE')
            for row in self.case['refusals']:
                if row['id'] in bodies: self.refuse(p+row['id'], source, options, bodies[row['id']], current['revision'], row['expected_code'])
            self.mutate(p+'source-LF', source, b'\n'+self.after); self.refuse(p+'source-stale', source, options, good, current['revision'], 'E_STALE')
            self.mutate(p+'restore-count', source, self.after); restored = self.inspect(p+'inspect-restored', source, options, self.body, provider_revision)
            self.mutate(p+'provider-LF', provider, b'\n'+provider.read_bytes()); after_provider, changed_revision = self.snapshot(p+'provider-comment', provider)
            same(after_provider['interface'], before_provider['interface'], 'provider blank line changed interface')
            same(after_provider['sources'], [[name, ('\n' if name == str(provider) else '')+text] for name, text in before_provider['sources']], 'provider edit changed unexpected closure members')
            require(changed_revision != provider_revision, 'provider revision missed actual byte edit')
            same(self.ordinary(p+'ordinary-provider', source, options, self.body), contexts, 'provider-only edit contaminated Source-only contexts')
            self.refuse(p+'provider-source-stale', source, options, good, restored['revision'], 'E_STALE')
            fresh = self.inspect(p+'inspect-provider', source, options, self.body, changed_revision); require(fresh['revision'] != restored['revision'], 'edit revision missed provider change')
            require(source.read_bytes() == self.after, 'edited runtime source differs from frozen candidate')
            self.data['handoffs'].append(dict(engine=engine, source=str(source), source_blob=blob(self.after), source_identity=identity(source), provider=str(provider),
                provider_revision=changed_revision, edit_revision=fresh['revision'], case_id='denied-growth', runtime_status='unrun', original32='separate cohort'))
            self.save()
        final, _ = self.snapshot('provider-final', ROOT/self.case['source']['provider']); same(final, original, 'shared original provider changed')
        same(len(self.data['commands']), len(self.data['plan']), 'incomplete bounded actor plan'); self.guard(True)
        self.data.update(status='passed-normal-tools-runtime-unrun', runtime_handoff=next(row for row in self.data['handoffs'] if row['engine'] == 'compiled'),
                         target_actor_count=len(self.data['commands']), created_native_outputs=0, rust_outputs=0)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ('source-revision', 'core-tools-built-from', 'lake'): parser.add_argument('--'+name, required=True)
    for name in ('build-report', 'out'): parser.add_argument('--'+name, required=True, type=Path)
    receiver = Receiver(parser.parse_args())
    try: receiver.setup(); receiver.execute()
    except BaseException as error:
        receiver.data.update(status='failed', first_failure=dict(stage=receiver.current, type=type(error).__name__, message=str(error)))
        try: receiver.data['failure_workspace'] = tree(receiver.work)
        except BaseException as snapshot_error: receiver.data['failure_workspace_error'] = str(snapshot_error)
        raise
    finally: receiver.save()


if __name__ == '__main__': main()
