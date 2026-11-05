#!/usr/bin/env python3
"""Guarded finite R1 replay; no token, performance or general resource claim.

Authored for surface/tests/resources/count-iteration/runtime.py. Reference clients
are explicitly import-only projections of fresh Source products, not additional
Source emissions. A complete receipt requires every declared actor and retained artifact.
"""
import argparse
from copy import deepcopy
import importlib.util
import json
import os
from pathlib import Path, PurePosixPath
import posixpath
import re
import shutil
import stat
import sys


ROOT = Path(__file__).resolve().parents[4]
HERE = 'surface/tests/resources/count-iteration/'
INITIALIZERS = tuple(path + '/__init__.py' for path in
    ('surface', 'surface/tests', 'surface/tests/cross_layer', 'surface/tests/resources',
     'surface/tests/resources/count-iteration'))
HELPER_PATHS = dict(contract=HERE + 'contract.py', reference=HERE + 'reference.py',
                    processes='surface/tests/cross_layer/processes.py')
DEPENDENCIES = ('core', 'surface/compiler', 'surface/tools', 'surface/vive', HERE.rstrip('/'),
                'surface/tests/results/Reference.lean', HELPER_PATHS['processes'], *INITIALIZERS)
PASSED = 'passed-count-resource-R1-75-and-explicit-while'
INERT = dict(bytes=[], open_refused=False, open_code=0, read_error_at=0,
             read_code=0, close_refused=False, close_code=0)
ENV = dict(ASAN_OPTIONS='detect_leaks=1:halt_on_error=1:abort_on_error=1',
           UBSAN_OPTIONS='halt_on_error=1:print_stacktrace=1')
LIMITS = ('Finite 75 literal histories, candidate/while and inline/shared; ordinary '
          'modeled traps remain distinct from Core Fault, fuel exhaustion and process '
          'failure. Scripted private-word Reference is not a physical file/identity '
          'observation. Native C observes a real bounded file and exact logical token. '
          'No foreign unwind, cancellation, R2 failure scopes, generic resource support, '
          'native theorem, performance, size, token or whole-agent result. Wrong-translation '
          'mutation controls remain a separately unqualified gate.')


def require(value, message):
    if not value:
        raise ValueError(message)


def same(actual, expected, message):
    require(json.dumps(actual, sort_keys=True, allow_nan=False) ==
            json.dumps(expected, sort_keys=True, allow_nan=False), message)


def decode(text):
    def pairs(rows):
        result = {}
        for key, value in rows:
            require(key not in result, 'duplicate JSON key: ' + key)
            result[key] = value
        return result
    def number(value):
        raise ValueError('nonfinite JSON value: ' + value)
    return json.loads(text, object_pairs_hook=pairs, parse_constant=number,
                      parse_float=lambda value: (_ for _ in ()).throw(ValueError('unexpected float')))


def immutable(value):
    require(type(value) is str and re.fullmatch(r'[0-9a-f]{40}', value) is not None,
            'supply an immutable full revision')
    return value


def executable(name):
    # Elan and similar shims dispatch on argv[0]; resolving their symlink
    # changes which command runs. Guard the target inode without renaming it.
    path = Path(os.path.abspath(shutil.which(name) or name))
    require(path.is_file() and os.access(path, os.X_OK), 'missing executable tool')
    return str(path)


def relative(value):
    require(type(value) is str and value and not value.startswith('/') and
            posixpath.normpath(value) == value and '..' not in PurePosixPath(value).parts,
            'noncanonical relative path')
    return value


def no_initializers():
    require(not any((ROOT / path).exists() or (ROOT / path).is_symlink()
                    for path in INITIALIZERS), 'unreviewed namespace initializer')


def helpers():
    """Load only reviewed, explicit file origins, without package discovery."""
    no_initializers()
    result = {}
    for name, relative_path in HELPER_PATHS.items():
        path = ROOT / relative_path
        require(path.is_file() and not path.is_symlink() and path.resolve() == path,
                'unexpected helper file origin')
        key = '_count_resource_' + name
        if key in sys.modules:
            module = sys.modules[key]
        else:
            spec = importlib.util.spec_from_file_location(key, path)
            require(spec is not None and spec.loader is not None, 'missing helper loader')
            module = importlib.util.module_from_spec(spec)
            sys.modules[key] = module
            spec.loader.exec_module(module)
        require(Path(module.__file__).resolve() == path, 'wrong imported helper origin')
        result[name] = module
    return result


def imported_paths(path, text):
    """Mirror concrete relative Core imports; reject unreviewed build selections."""
    result = []
    for line in text.splitlines():
        words = line.split('#', 1)[0].split()
        if not words or words[0] != 'import':
            continue
        require(len(words) == 2 and (words[1].endswith('.vive') or '/' in words[1]),
                'nonconcrete Core import in fixture')
        require(not words[1].startswith('/'), 'absolute fixture import')
        target = posixpath.normpath(posixpath.join(posixpath.dirname(path), words[1]))
        result.append(relative(target))
    return result


def read_contracts(git, c):
    """Bind all physical language/data inputs; editorial Markdown is not refrozen."""
    rows = {}
    for family, revision in c.FREEZES.items():
        prefix = HERE + (family + '/' if family in ('acquirers', 'representations') else '')
        listing = git('ls-tree', '-r', revision, '--', prefix)
        for line in listing.splitlines():
            header, path = line.split('\t', 1)
            mode, kind, blob = header.split()
            if Path(path).suffix not in ('.vive', '.json', '.inc'):
                continue
            if family == 'base' and path.startswith((HERE + 'acquirers/', HERE + 'representations/')):
                continue
            require(mode == '100644' and kind == 'blob', 'nonregular frozen input')
            rows[path] = dict(path=path, revision=revision, blob=immutable(blob),
                              text=git('show', revision + ':' + path), mode='0644')
    require(rows, 'missing frozen packet')
    read = lambda path: rows[HERE + relative(path)]['text']
    contexts = c.contexts(read)
    units = c.units(contexts)
    require(len(contexts) == 16 and len(units) == 36 and
            sum(len(unit['rows']) for unit in units) == 300, 'changed R1 grouping')
    refusals = deepcopy(decode(read('rejections/cases.json'))['cases'])
    for row in refusals:
        for name, text in row['files'].items():
            same(text, read('rejections/sources/' + row['id'] + '/' + relative(name)),
                 'embedded rejection differs from frozen physical file')
        row['provider_id'] = ('operation' if row['id'] == 'private-operation-unit' else
                              'host' if row['id'] == 'owner-host-mixture' else 'reader')
    for row in deepcopy(decode(read('acquirers/refusals.json'))['cases']):
        for name, text in row['files'].items():
            same(text, read('acquirers/refusals/' + row['id'] + '/' + relative(name)),
                 'embedded acquirer rejection differs from physical file')
        row['provider_id'] = 'reader'
        refusals.append(row)
    representations = decode(read('representations/cases.json'))['cases']
    admitted = None
    for row in representations:
        row = deepcopy(row)
        row['files'] = {'source.vive': read('representations/' + row['candidate'])}
        row['provider_id'] = {'X1': 'reader', 'X2': 'scalar', 'X3': 'vector', 'X4': 'deque'}[row['id'][:2]]
        if row['intended_R1']['status'] == 'rejected':
            refusals.append(row)
        else:
            admitted = row
    require(len(refusals) == 45 and admitted is not None and admitted['id'].startswith('X2'), 'changed diagnostic cohort')
    return dict(inputs=list(rows.values()), contexts=contexts, units=units, refusals=refusals,
                admitted=admitted, migration=decode(read('migration/contract.json')))


def provider_inventory(f, git):
    """Materialize immutable complete provider closures without import rewriting."""
    inputs = {row['path']: row for row in f['inputs']}
    base = next(row['revision'] for row in f['inputs'] if row['path'] == HERE + 'preserved/provider.vive')
    reps = next(row['revision'] for row in f['inputs'] if row['path'].endswith('representations/cases.json'))
    external = '0e10d74fad9868d0a910bfa7f7fd34a0c08e8610'
    host = '062c7bfb846537c8f4d7c13666584d65e45c7fb6'
    definitions = {
        'reader': (HERE + 'preserved/provider.vive', base),
        'M1': (HERE + 'migration/provider/owned/library.vive', base),
        'scalar': (HERE + 'representations/providers/reader-and-scalar.vive', reps),
        'operation': ('core/bench/resource/owned-read/protocol.vive', external),
        'host': (HERE + 'providers/reader-with-host.vive', base),
        'vector': ('core/std/owned_vector.vive', external),
        'deque': ('core/std/owned_deque.vive', external),
    }
    result = {}
    for name, (entry, revision) in definitions.items():
        closure = []
        seen = set()
        def visit(path):
            if path in seen:
                return
            seen.add(path)
            if path in inputs:
                row = deepcopy(inputs[path])
            else:
                pin = host if name == 'host' and path.startswith('core/') else revision
                row = dict(path=path, revision=pin, blob=git('rev-parse', pin + ':' + path).strip(),
                           text=git('show', pin + ':' + path), mode='0644')
                immutable(row['blob'])
            closure.append(row)
            for child in imported_paths(path, row['text']):
                visit(child)
        visit(entry)
        result[name] = dict(id=name, entry=entry, files=closure)
    return result


def contracts(source_revision, core_tools_built_from, artifacts_relative, *, git, h):
    """Read-only Git binding, also usable to independently reconstruct a receipt.

    Every setup read is explicit and reproducible. The caller supplies the Git
    transport; no compiler or target is invoked by this function.
    """
    immutable(source_revision); immutable(core_tools_built_from)
    relative(artifacts_relative)
    require(artifacts_relative.startswith('.local/'), 'nonlocal artifact identity')
    reads = []
    def get(*argv):
        text = git(*argv)
        require(type(text) is str, 'Git read returned nontext')
        reads.append(dict(argv=['git', *argv], cwd='$VIVE_ROOT', timeout=30,
                          outcome='completed', returncode=0, stdout=text, stderr=''))
        return text
    same(get('rev-parse', '--verify', source_revision + '^{commit}').strip(), source_revision, 'wrong Source pin')
    same(get('rev-parse', '--verify', core_tools_built_from + '^{commit}').strip(), core_tools_built_from, 'wrong actual Core tool pin')
    same(get('diff', core_tools_built_from, source_revision, '--', 'core'), '', 'stale actual Core tools')
    same(get('check-ignore', artifacts_relative).strip(), artifacts_relative, 'output is not ignored')
    source_objects = {path: immutable(get('rev-parse', source_revision + ':' + path).strip())
                      for path in DEPENDENCIES if path not in INITIALIZERS}
    helper_objects = {path: immutable(get('rev-parse', source_revision + ':' + path).strip())
                      for path in HELPER_PATHS.values()}
    f = read_contracts(get, h['contract'])
    f['providers'] = provider_inventory(f, get)
    machinery = []
    for name in ('reference-controls.json', 'reference-controls.vive.inc', 'observer.c'):
        path = HERE + name
        machinery.append(dict(path=path, revision=source_revision, mode='0644',
            blob=immutable(get('rev-parse', source_revision + ':' + path).strip()),
            text=get('show', source_revision + ':' + path)))
    f.update(source_revision=source_revision, core_tools_built_from=core_tools_built_from,
             artifacts_relative=artifacts_relative, source_objects=source_objects,
             helper_objects=helper_objects, machinery=machinery,
             adapter_controls=decode(machinery[0]['text']), adapter_include=machinery[1]['text'],
             observer=machinery[2]['text'])
    same([row['entry'] for row in f['adapter_controls']['cases']], ['retry', 'seventh', 'fake_handle'],
         'changed explicit adapter control identities')
    f['setup_reads'] = reads
    return f


def provider_path(provider_id):
    return '$RUN_ROOT/providers/' + provider_id + '/tree/'


def provider_entry(f, provider_id):
    return provider_path(provider_id) + f['providers'][provider_id]['entry']


def source_path(context):
    return '$RUN_ROOT/sources/' + context + '/source.vive'


def library_options(f, tools, provider):
    return ['--core-library', provider_entry(f, provider), '--core-query', 'compiled', '--lake', tools['lake']]


def unit_path(unit):
    return '$RUN_ROOT/native/' + unit['id']


def reference_path(context, row):
    return '$RUN_ROOT/reference/' + context + '/' + row['id']


def obligations(tools, f, c):
    """Exact ordered public command program; actor answers stay in frozen rows."""
    specs = []
    def add(label, argv, kind, *, cwd='$VIVE_ROOT', **details):
        specs.append(dict(label=label, argv=list(map(str, argv)), kind=kind, cwd=cwd,
                          timeout=300 if kind in ('build', 'reference') else 180, **details))
    core = '$VIVE_ROOT/core/.lake/build/bin/'
    add('lean-version', [tools['lake'], 'env', 'lean', '--version'], 'version', cwd='$VIVE_ROOT/core')
    add('cc-version', [tools['cc'], '--version'], 'cc-version')
    for name in f['providers']:
        path = provider_entry(f, name)
        add(name + '-provider-check', [core + 'vive', 'check', path], 'admit')
        add(name + '-provider-snapshot', [core + 'declarations', '--snapshot', path],
            'provider-snapshot', provider=name)
    controls = '$RUN_ROOT/adapter-controls/provider.vive'
    add('adapter-controls-check', [core + 'vive', 'check', controls], 'admit')
    add('adapter-controls-snapshot', [core + 'declarations', '--snapshot', controls], 'adapter-snapshot')
    for row in f['adapter_controls']['cases']:
        add('adapter-control-' + row['entry'], [tools['lake'], 'env', 'lean', '--run',
            '$VIVE_ROOT/surface/tests/results/Reference.lean', controls, row['entry'], '-'],
            'adapter-reference', cwd='$VIVE_ROOT/core', entry=row['entry'])
    for context in f['contexts']:
        provider = 'M1' if context['id'].startswith('M1-') else 'reader'
        source = source_path(context['id'])
        options = library_options(f, tools, provider)
        public = [tools['python'], '$VIVE_ROOT/surface/vive']
        add(context['id'] + '-check', [*public, 'check', source, *options], 'check', context=context['id'])
        for entry in (None, *dict.fromkeys(row['entry'] for row in context['rows'])):
            add(context['id'] + '-api-' + (entry or 'full'),
                [*public, 'api', source, *(['--entry', entry] if entry else []), *options],
                'api', context=context['id'], entry=entry)
        for row in context['rows']:
            location = reference_path(context['id'], row)
            script = location + '/tree/' + f['providers'][provider]['entry']
            prefix = context['id'] + '-' + row['id']
            add(prefix + '-script-provider-check', [core + 'vive', 'check', script], 'admit')
            add(prefix + '-script-provider-snapshot', [core + 'declarations', '--snapshot', script],
                'script-snapshot', context=context['id'], row=row['id'], provider=provider)
        for unit in (u for u in f['units'] if u['context'] == context['id']):
            location = unit_path(unit)
            generated = location + '/generated.vive'
            add(unit['id'] + '-emit', [*public, 'emit-core-export', source, '--entry', unit['entry'],
                '--calls', unit['style'], '--export-name', 'surface_export', '--output', generated,
                '--map', location + '/source-map.json', *options], 'emit', unit=unit['id'])
            add(unit['id'] + '-check', [core + 'vive', 'check', generated], 'admit')
            add(unit['id'] + '-snapshot', [core + 'declarations', '--snapshot', generated],
                'client-snapshot', unit=unit['id'])
            for row in unit['rows']:
                projected = reference_path(context['id'], row) + '/' + unit['style'] + '/client.vive'
                prefix = unit['id'] + '-' + row['id']
                add(prefix + '-projection-check', [core + 'vive', 'check', projected],
                    'admit', unit=unit['id'], row=row['id'], project=True)
                add(prefix + '-projection-snapshot', [core + 'declarations', '--snapshot', projected],
                    'projection-snapshot', unit=unit['id'], row=row['id'])
                add(prefix + '-reference', [tools['lake'], 'env', 'lean', '--run',
                    '$VIVE_ROOT/surface/tests/results/Reference.lean', projected, 'surface_export',
                    ','.join(map(str, row['inputs'])) or '-'], 'reference',
                    cwd='$VIVE_ROOT/core', unit=unit['id'], row=row['id'])
            export = [core + 'nativeC', 'export', generated, 'surface_export', 'vive_loop']
            if provider != 'M1':
                add(unit['id'] + '-missing-grant', export, 'grant-denial', unit=unit['id'])
                add(unit['id'] + '-wrong-grant', [*export, '--trust-foreign-module', source],
                    'grant-denial', unit=unit['id'])
            else:
                add(unit['id'] + '-no-reachable-foreign', export, 'ungranted-export', unit=unit['id'])
            grant = (provider_path('M1') + HERE + 'migration/provider/exit-policy-foreign.vive'
                     if provider == 'M1' else provider_entry(f, 'reader'))
            add(unit['id'] + '-export', [*export, '--trust-foreign-module', grant], 'export', unit=unit['id'])
            for mode, flags in c.MODES.items():
                binary = location + '/' + mode + '.bin'
                add(unit['id'] + '-' + mode + '-build', [tools['cc'], '-std=c11', *flags,
                    '-D' + unit['macro'], '-I', '$VIVE_ROOT/core/runtime', location + '/generated.c',
                    '$RUN_ROOT/observer.c', '-o', binary], 'build', unit=unit['id'], binary=binary)
                for index, row in enumerate(unit['rows']):
                    add(unit['id'] + '-' + mode + '-' + row['id'],
                        [binary, *map(str, c.native_arguments(row))], 'native', unit=unit['id'],
                        row=row['id'], retire=index == len(unit['rows']) - 1, binary=binary)
    for row in (*f['refusals'], f['admitted']):
        source = '$RUN_ROOT/refusals/' + row['id'] + '/source.vive'
        options = library_options(f, tools, row['provider_id'])
        status = row['intended_R1']['status']
        add('diagnostic-' + row['id'], [tools['python'], '$VIVE_ROOT/surface/vive', 'check', source, *options],
            'refusal' if status == 'rejected' else 'check', refusal=row['id'])
        if status == 'checked':
            for entry in (None, 'run'):
                add(row['id'] + '-api-' + (entry or 'full'), [tools['python'], '$VIVE_ROOT/surface/vive',
                    'api', source, *(['--entry', entry] if entry else []), *options], 'extra-api', entry=entry)
    for name in f['providers']:
        path = provider_entry(f, name)
        add(name + '-provider-check-after', [core + 'vive', 'check', path], 'admit')
        add(name + '-provider-snapshot-after', [core + 'declarations', '--snapshot', path],
            'provider-snapshot', provider=name, after=True)
    require(len({s['label'] for s in specs}) == len(specs), 'duplicate actor label')
    counts = {kind: sum(s['kind'] == kind for s in specs) for kind in ('reference', 'native', 'build', 'refusal')}
    same(counts, dict(reference=300, native=900, build=108, refusal=45), 'changed runtime actor coverage')
    return specs


def checked_sources(entry, files):
    by_path = {row['path']: row['text'] for row in files}
    result, seen = [], set()
    def visit(path):
        if path in seen:
            return
        seen.add(path)
        require(path in by_path, 'snapshot closure has an unknown import: ' + path)
        text = by_path[path]
        result.append([path, text])
        for child in imported_paths(path, text):
            visit(child)
    visit(entry)
    return result


def project_imports(text, original, projected, provider, replacement):
    """One provider substitution plus reversible relative-import relocation."""
    lines = text.splitlines(keepends=True)
    replacements = []
    for index, line in enumerate(lines):
        words = line.strip().split()
        if not words or words[0] != 'import':
            continue
        require(len(words) == 2 and not words[1].startswith('/'), 'unexpected generated import syntax')
        target = posixpath.normpath(posixpath.join(posixpath.dirname(original), words[1]))
        chosen = replacement if target == provider else target
        after = 'import ' + posixpath.relpath(chosen, posixpath.dirname(projected)) + '\n'
        replacements.append(dict(line=index, before=line, after=after, target=target, chosen=chosen))
        lines[index] = after
    require(sum(row['target'] == provider for row in replacements) == 1,
            'generated client must import its intended provider exactly once')
    result = ''.join(lines)
    reversed_lines = result.splitlines(keepends=True)
    for change in replacements:
        same(reversed_lines[change['line']], change['after'], 'projection reverse anchor changed')
        reversed_lines[change['line']] = change['before']
    same(''.join(reversed_lines), text, 'projection changed non-import bytes')
    return result, replacements


def active_consumers(path, inspections=None):
    result = []
    require(Path('/proc').is_dir(), 'output retirement requires Linux /proc observation')
    for proc in Path('/proc').iterdir():
        if not proc.name.isdigit():
            continue
        try:
            if proc.stat().st_uid != os.getuid():
                continue
            exe = None
            try:
                exe = Path(os.readlink(proc / 'exe'))
            except PermissionError:
                pass
            except FileNotFoundError:
                if not proc.exists():
                    continue
            if exe == path:
                result.append(int(proc.name)); continue
            try:
                raw = (proc / 'cmdline').read_bytes()
                argv = raw.split(b'\0')
            except PermissionError:
                argv = None
            if argv is not None and any(argv):
                matched = os.fsencode(path) in argv
                if matched:
                    result.append(int(proc.name))
                if exe is None and inspections is not None:
                    # Never retain unrelated process argv, which can be private.
                    inspections.append(dict(pid=int(proc.name), identity='cmdline-fallback', matched=matched))
                continue
            status = (proc / 'status').read_text()
            if re.search(r'^State:\s+[ZX]', status, re.M):
                continue
            require(exe is not None and not any(name in exe.name for name in ('clang', 'gcc', 'cc1', 'rustc')),
                    'cannot inspect same-UID process identity before output retirement: ' + proc.name)
        except FileNotFoundError:
            # A vanished /proc entry is not a live output consumer.
            continue
    return result


class Receiver:
    def __init__(self, args, h, tools):
        self.args, self.h, self.tools = args, h, tools
        self.out = args.artifacts.absolute()
        require(self.out.resolve() == self.out and self.out.is_relative_to(ROOT / '.local')
                and self.out != ROOT / '.local', 'use a fresh canonical .local child directory')
        self.out.mkdir(mode=0o700, parents=False, exist_ok=False)
        self.protected, self.owned = {}, []
        executables = [*tools.values(), *(str(ROOT / 'core/.lake/build/bin' / name)
                                         for name in ('vive', 'declarations', 'nativeC'))]
        self.tool_files = {}
        for name in dict.fromkeys(executables):
            path = Path(name)
            info = path.stat()
            require(stat.S_ISREG(info.st_mode) and os.access(path, os.X_OK),
                    'unexpected producer executable origin')
            self.tool_files[path] = [info.st_dev, info.st_ino, info.st_size, info.st_mtime_ns, stat.S_IMODE(info.st_mode)]
        self.apis, self.snapshots, self.projections = {}, {}, {}
        self.f = None
        self.data = dict(format='count-resource-R1-runtime-1', status='running',
            source_revision=args.source_revision, core_tools_built_from=args.core_tools_built_from,
            tools=tools, artifacts_relative=self.out.relative_to(ROOT).as_posix(),
            environment=dict(VIVE_LOOP_PROFILE=os.environ.get('VIVE_LOOP_PROFILE'), **ENV),
            commands=[], git_commands=[], guards=[], files=[], projections=[], cleanup=[], failures=[],
            source_objects={}, input_objects=[], helper_objects={}, remaining_outputs=[],
            tool_files={self.norm(path): facts for path, facts in self.tool_files.items()},
            mutation_controls='unrun-separate-gate', X2_API='captured-not-independent-equivalence', limits=LIMITS)
        self.save()

    def norm(self, value):
        return str(value).replace(str(self.out), '$RUN_ROOT').replace(str(ROOT), '$VIVE_ROOT')

    def physical(self, label):
        return Path(label.replace('$RUN_ROOT', str(self.out)).replace('$VIVE_ROOT', str(ROOT)))

    def save(self):
        temporary = self.out / 'report.next.json'
        target = self.out / 'report.json'
        require(not temporary.exists() and not temporary.is_symlink(), 'checkpoint collision')
        if target.exists() or target.is_symlink():
            require(stat.S_ISREG(target.lstat().st_mode) and not target.is_symlink(), 'unsafe report replacement')
        fd = os.open(temporary, os.O_WRONLY | os.O_CREAT | os.O_EXCL | os.O_NOFOLLOW, 0o600)
        with os.fdopen(fd, 'w', encoding='utf-8', newline='') as stream:
            stream.write(self.norm(json.dumps(self.data, separators=(',', ':'), allow_nan=False)) + '\n')
            stream.flush(); os.fsync(stream.fileno())
        temporary.replace(target)
        directory_fd = os.open(self.out, os.O_RDONLY | os.O_DIRECTORY)
        try:
            os.fsync(directory_fd)
        finally:
            os.close(directory_fd)

    def git(self, *argv):
        row = dict(argv=['git', *argv], cwd='$VIVE_ROOT', timeout=30, outcome='attempted')
        self.data['git_commands'].append(row); self.save()
        try:
            p = self.h['processes'].run_process(row['argv'], cwd=ROOT, timeout=30)
        except BaseException as error:
            row.update(outcome=type(error).__name__, stdout=self.norm(getattr(error, 'stdout', '') or ''),
                       stderr=self.norm(getattr(error, 'stderr', '') or '')); self.save(); raise
        row.update(outcome='completed', returncode=p.returncode, stdout=self.norm(p.stdout), stderr=self.norm(p.stderr))
        self.save()
        require(p.returncode == 0 and not p.stderr, 'Git prerequisite failed')
        return p.stdout

    def regular(self, path):
        info = path.lstat()
        require(stat.S_ISREG(info.st_mode) and path.resolve() == path
                and stat.S_IMODE(info.st_mode) == 0o644, 'protected file kind/mode changed')
        return path.read_text(encoding='utf-8')

    def guard(self, phase):
        first = len(self.data['git_commands'])
        same(self.git('rev-parse', 'HEAD').strip(), self.args.source_revision, 'HEAD changed')
        same(self.git('status', '--porcelain', '--', *DEPENDENCIES), '', 'dirty guarded dependency')
        no_initializers()
        for name, module in self.h.items():
            same(str(Path(module.__file__).resolve()), str(ROOT / HELPER_PATHS[name]), 'helper origin changed')
        for path, expected in self.tool_files.items():
            info = path.stat()
            require(stat.S_ISREG(info.st_mode), 'producer executable redirected')
            same([info.st_dev, info.st_ino, info.st_size, info.st_mtime_ns, stat.S_IMODE(info.st_mode)],
                 expected, 'producer executable changed during replay')
        for path, text in self.protected.items():
            same(self.regular(path), text, 'protected source/artifact changed: ' + self.norm(path))
        self.data['guards'].append(dict(phase=phase, first=first, last=len(self.data['git_commands']),
                                       protected=len(self.protected)))
        self.save()

    def retain(self, path, text=None, **facts):
        require(path.is_relative_to(self.out) and path != self.out, 'artifact escaped owned directory')
        if text is not None:
            path.parent.mkdir(mode=0o700, parents=True, exist_ok=True)
            with path.open('x', encoding='utf-8', newline='') as stream:
                stream.write(text)
            path.chmod(0o644)
        text = self.regular(path)
        require(path not in self.protected, 'duplicate retained artifact')
        self.protected[path] = text
        self.data['files'].append(dict(path=self.norm(path), text=self.norm(text), mode='0644', **facts))
        self.save()

    def retire(self, binary, label):
        require(binary in self.owned and binary.is_relative_to(self.out) and binary.resolve() == binary,
                'unknown or redirected executable retirement')
        inspections = []
        consumers = active_consumers(binary, inspections)
        row = dict(path=self.norm(binary), after=label, consumers=consumers, removed=False,
                   absent=False, bytes=0, allocated_bytes=0, process_inspections=inspections)
        self.data['cleanup'].append(row); self.save()
        require(not consumers, 'owned executable has active consumers')
        if binary.exists() or binary.is_symlink():
            info = binary.lstat()
            require(stat.S_ISREG(info.st_mode) and info.st_uid == os.getuid(), 'unexpected executable owner/kind')
            row.update(bytes=info.st_size, allocated_bytes=info.st_blocks * 512)
            binary.unlink()
        row.update(removed=True, absent=not binary.exists() and not binary.is_symlink()); self.save()

    def materialize(self):
        f, c, reference = self.f, self.h['contract'], self.h['reference']
        for row in f['inputs']:
            path = ROOT / row['path']
            same(self.regular(path), row['text'], 'frozen physical input changed')
            self.protected[path] = row['text']
        self.data['input_objects'] = deepcopy(f['inputs'])
        self.data['machinery_objects'] = deepcopy(f['machinery'])
        for row in f['machinery']:
            same(self.regular(ROOT / row['path']), row['text'], 'current adapter control machinery changed')
            self.protected[ROOT / row['path']] = row['text']
        for name, provider in f['providers'].items():
            for row in provider['files']:
                self.retain(self.physical(provider_path(name) + row['path']), row['text'],
                            role='provider', origin=row['path'], revision=row['revision'], blob=row['blob'])
        self.retain(self.out / 'observer.c', f['observer'], role='input-only-native-observer')
        reader = f['providers']['reader']['files'][0]['text']
        adapted = reference.transform_provider(reader, f['adapter_controls']['controls'], family='vloop')
        self.retain(self.out / 'adapter-controls/provider.vive', adapted + '\n' + f['adapter_include'],
                    role='explicit-Reference-adapter-controls')
        frozen = {row['path']: row['text'] for row in f['inputs']}
        for context in f['contexts']:
            self.retain(self.physical(source_path(context['id'])), frozen[HERE + context['source']],
                        role='Source', origin=HERE + context['source'])
            provider_id = 'M1' if context['id'].startswith('M1-') else 'reader'
            provider = f['providers'][provider_id]
            leaf = (HERE + 'migration/provider/exit-policy-foreign.vive' if provider_id == 'M1'
                    else provider['entry'])
            for row in context['rows']:
                controls = deepcopy(row.get('provider', INERT))
                reference.validate_script(controls)
                for source in provider['files']:
                    text = source['text']
                    if source['path'] == leaf:
                        text = reference.transform_provider(text, controls,
                            family='vexit' if provider_id == 'M1' else 'vloop')
                    self.retain(self.physical(reference_path(context['id'], row) + '/tree/' + source['path']),
                                text, role='script-provider', context=context['id'], row=row['id'],
                                origin=source['path'])
        for row in (*f['refusals'], f['admitted']):
            for name, text in row['files'].items():
                self.retain(self.out / 'refusals' / row['id'] / relative(name), text,
                            role='Source-diagnostic', case=row['id'])

    def files(self):
        return self.data['files']

    def project(self, item, row):
        original = unit_path(item) + '/generated.vive'
        projected = reference_path(item['context'], row) + '/' + item['style'] + '/client.vive'
        provider = 'M1' if item['context'].startswith('M1-') else 'reader'
        replacement = reference_path(item['context'], row) + '/tree/' + self.f['providers'][provider]['entry']
        text = self.regular(self.physical(original))
        generated, changes = project_imports(text, str(self.physical(original)), str(self.physical(projected)),
            str(self.physical(provider_entry(self.f, provider))), str(self.physical(replacement)))
        self.retain(self.physical(projected), generated, role='import-only-Reference-client',
                    unit=item['id'], row=row['id'])
        self.data['projections'].append(dict(path=projected, original=original, provider=provider_entry(self.f, provider),
            replacement=replacement, changes=decode(self.norm(json.dumps(changes))), source_emission=False))

    def actor(self, spec):
        self.guard('before:' + spec['label'])
        item = next((u for u in self.f['units'] if u['id'] == spec.get('unit')), None)
        row = next((r for r in item['rows'] if r['id'] == spec.get('row')), None) if item else None
        if spec.get('project'):
            self.project(item, row)
        if spec['kind'] == 'emit':
            self.physical(unit_path(item)).mkdir(mode=0o700, parents=True, exist_ok=False)
        if spec['kind'] == 'build':
            binary = self.physical(spec['binary'])
            require(not binary.exists() and not binary.is_symlink(), 'native output already exists')
            self.owned.append(binary)
        command = dict(**{key: spec[key] for key in ('label', 'argv', 'cwd', 'timeout', 'kind')},
                       outcome='attempted')
        self.data['commands'].append(command); self.save()
        argv = [str(self.physical(value)) if value.startswith(('$RUN_ROOT', '$VIVE_ROOT')) else value
                for value in spec['argv']]
        cwd = self.physical(spec['cwd'])
        try:
            p = self.h['processes'].run_process(argv, cwd=cwd, timeout=spec['timeout'], env={**os.environ, **ENV})
        except BaseException as error:
            command.update(outcome=type(error).__name__, stdout=self.norm(getattr(error, 'stdout', '') or ''),
                           stderr=self.norm(getattr(error, 'stderr', '') or '')); self.save(); raise
        command.update(outcome='completed', returncode=p.returncode,
                       stdout=self.norm(p.stdout), stderr=self.norm(p.stderr)); self.save()
        if spec['kind'] == 'emit' and p.returncode == 0:
            for name in ('generated.vive', 'source-map.json'):
                self.retain(self.physical(unit_path(item) + '/' + name), role='fresh-Source-product', unit=item['id'])
        self.guard('after:' + spec['label'])
        validate_actor(spec, command, self.data, self.f, self.h['contract'], self.apis, self.snapshots)
        if spec['kind'] == 'export':
            self.retain(self.physical(unit_path(item) + '/generated.c'), p.stdout,
                        role='fresh-nativeC-product', unit=item['id'])
        if spec.get('retire'):
            self.retire(self.physical(spec['binary']), spec['label'])
        self.save()


def validate_actor(spec, row, data, f, c, apis, snapshots):
    for field in ('label', 'argv', 'cwd', 'timeout', 'kind'):
        same(row.get(field), spec[field], 'actor identity changed: ' + field)
    require(row.get('outcome') == 'completed' and type(row.get('returncode')) is int
            and type(row.get('stdout')) is str and type(row.get('stderr')) is str, 'incomplete actor')
    kind = spec['kind']
    if kind == 'refusal':
        expected = next(r for r in f['refusals'] if r['id'] == spec['refusal'])['intended_R1']['code']
        require(row['returncode'] == 2 and not row['stdout'], 'not a public diagnostic refusal')
        response = decode(row['stderr'])
        same((response['status'], response['diagnostic']['code']), ('rejected', expected), 'wrong refusal code')
        return
    if kind == 'grant-denial':
        require(row['returncode'] == 1 and not row['stdout'] and 'requires host trust' in row['stderr'],
                'missing/wrong declaring-module grant did not refuse')
        return
    require(row['returncode'] == 0 and not row['stderr'], 'actor process failed: ' + spec['label'])
    text = row['stdout']
    if kind in ('api', 'extra-api'):
        value = decode(text)
        require(type(value.get('fingerprint')) is str and re.fullmatch('[0-9a-f]{64}', value['fingerprint']),
                'missing canonical Source API')
        if kind == 'api':
            context = spec['context']; entry = spec['entry']
            apis[(context, entry)] = value
            if context.startswith('M1-'):
                expected = f['migration']['intended_R1']['API']['selected_run' if entry else 'full']
                same(value, expected, 'M1 manual API changed')
            if context.endswith('-while'):
                same(value, apis[(context.removesuffix('-while') + '-candidate', entry)], 'candidate/while API differs')
    elif kind == 'check':
        value = decode(text)
        same((value['status'], value['profile'], value['core_admission']),
             ('checked', 'scalar-0', 'not-run'), 'Source check changed admission scope')
    elif kind == 'admit':
        require(text.startswith('checked '), 'missing actual Core check')
    elif kind == 'version':
        require('Lean' in text and 'version' in text, 'missing Lean version')
    elif kind == 'cc-version':
        require(text.strip() and any(word in text.lower() for word in ('clang', 'gcc', 'free software foundation')),
                'missing compiler identity')
    elif kind.endswith('snapshot'):
        value = decode(text)
        require(value['version'] == 1 and type(value['sources']) is list and value['sources'], 'invalid checked snapshot')
        files = data['files']
        entry = spec['argv'][-1]
        same(value['entry'], entry, 'snapshot entry changed')
        same(value['sources'], checked_sources(entry, files), 'snapshot closure differs from retained physical inputs')
        if kind == 'adapter-snapshot':
            original = snapshots[provider_entry(f, 'reader')]
            signatures = value['interface']
            same(signatures['nominals'], original['nominals'], 'adapter probes changed nominal declarations')
            originals = {p['name']: p for p in original['procedures']}
            actual = {p['name']: p for p in signatures['procedures']}
            require(len(actual) == len(signatures['procedures']), 'duplicate adapter probe procedure')
            same(sorted(actual), sorted(set(originals) | {'retry', 'seventh', 'fake_handle'}), 'unexpected adapter probe declaration')
            for name, procedure in originals.items():
                same(actual[name], procedure, 'adapter probes changed original public procedure facts')
            for name, outputs in (('retry', 4), ('seventh', 1), ('fake_handle', 1)):
                subject = deepcopy(actual[name]); subject['name'] = 'surface_export'
                c.check_abi(dict(procedures=[subject]), dict(style='shared', rows=[dict(inputs=[])], outputs=outputs))
        elif kind in ('client-snapshot', 'projection-snapshot'):
            item = next(u for u in f['units'] if u['id'] == spec['unit'])
            c.check_abi(value['interface'], item)
            snapshots[entry] = value['interface']
            if kind == 'client-snapshot':
                core = next(file['text'] for file in files if file['path'] == entry)
                mapping = decode(next(file['text'] for file in files if file['path'] == unit_path(item) + '/source-map.json'))
                require(mapping['source'] == 'source.vive' and type(mapping['mappings']) is list and mapping['mappings'],
                        'missing real Source map')
                source = next(file['text'] for file in files if file['path'] == source_path(item['context']))
                for mark in mapping['mappings']:
                    require(all(type(mark.get(k)) is int and mark[k] >= 1 for k in ('core_line', 'line', 'column')),
                            'invalid Source map position')
                    require(mark['core_line'] <= len(core.splitlines()) and mark['line'] <= len(source.splitlines()),
                            'Source map out of physical source range')
        else:
            original = provider_entry(f, spec['provider'])
            if kind == 'provider-snapshot' and not spec.get('after'):
                snapshots[original] = value['interface']
            else:
                same(value['interface'], snapshots[original], 'script/after provider public declarations changed')
    elif kind == 'emit':
        same(text, '', 'file emission unexpectedly published stdout')
    elif kind in ('export', 'ungranted-export'):
        item = next(u for u in f['units'] if u['id'] == spec['unit'])
        check_c_abi(text, item)
        if kind == 'export':
            retained = next(file['text'] for file in data['files']
                            if file['path'] == unit_path(item) + '/generated.c') if any(
                file['path'] == unit_path(item) + '/generated.c' for file in data['files']) else None
            # During live validation the file is written immediately afterward;
            # the retained final validator requires and compares it below.
            if retained is not None:
                same(retained, text, 'native C product differs from its producer stream')
    elif kind == 'adapter-reference':
        expected = next(r['expected'] for r in f['adapter_controls']['cases'] if r['entry'] == spec['entry'])
        actual = decode(text)
        if expected['fault'] == 'nonempty-string':
            same(sorted(actual), ['fault', 'inputs', 'ok', 'words'], 'adapter Fault response fields changed')
            same((actual['inputs'], actual['ok'], actual['words']), ([], False, []), 'adapter bound did not fail closed')
            require(type(actual['fault']) is str and bool(actual['fault']), 'adapter Fault missing or coerced to Err0')
        else:
            same(actual, expected, 'adapter retry differs from independent literal')
    elif kind == 'reference':
        item = next(u for u in f['units'] if u['id'] == spec['unit'])
        literal = next(r for r in item['rows'] if r['id'] == spec['row'])
        same(decode(text), dict(inputs=literal['inputs'], **literal['expected_public']),
             'actual Reference differs from frozen literal (Fault/fuel must fail)')
    elif kind == 'native':
        item = next(u for u in f['units'] if u['id'] == spec['unit'])
        literal = next(r for r in item['rows'] if r['id'] == spec['row'])
        same(decode(text), c.native_expected(literal), 'actual file observer differs from frozen literal')


def check_c_abi(text, item):
    definitions = re.findall(r'\bbool\s+vive_loop\s*\(([^()]*)\)\s*\{', text)
    require(len(definitions) == 1, 'missing/duplicate actual typed C wrapper definition')
    parameters = definitions[0].split(',') if definitions[0].strip() else []
    arity = len(item['rows'][0]['inputs'])
    require(len(parameters) == arity + item['outputs'], 'wrong actual C callable arity')
    for index, declaration in enumerate(parameters):
        value = re.sub(r'\b(?:restrict|__restrict|__restrict__)\b', '', declaration).strip()
        pattern = (r'uint64_t\s+[A-Za-z_]\w*' if index < arity else
                   r'uint64_t\s*\*\s*[A-Za-z_]\w*')
        require(re.fullmatch(pattern, value) is not None, 'actual C callable type/order differs from authored ABI')


def expected_fixture_files(f, reference):
    """Independent input inventory, excluding generated Core/C/map products."""
    result = {}
    def add(path, text):
        require(path not in result, 'duplicate expected physical input')
        result[path] = text
    for name, provider in f['providers'].items():
        for row in provider['files']:
            add(provider_path(name) + row['path'], row['text'])
    add('$RUN_ROOT/observer.c', f['observer'])
    reader = f['providers']['reader']['files'][0]['text']
    add('$RUN_ROOT/adapter-controls/provider.vive',
        reference.transform_provider(reader, f['adapter_controls']['controls'], family='vloop') + '\n' + f['adapter_include'])
    frozen = {row['path']: row['text'] for row in f['inputs']}
    for context in f['contexts']:
        add(source_path(context['id']), frozen[HERE + context['source']])
        name = 'M1' if context['id'].startswith('M1-') else 'reader'
        provider = f['providers'][name]
        leaf = HERE + 'migration/provider/exit-policy-foreign.vive' if name == 'M1' else provider['entry']
        for row in context['rows']:
            controls = deepcopy(row.get('provider', INERT))
            for source in provider['files']:
                text = source['text']
                if source['path'] == leaf:
                    text = reference.transform_provider(text, controls, family='vexit' if name == 'M1' else 'vloop')
                add(reference_path(context['id'], row) + '/tree/' + source['path'], text)
    for row in (*f['refusals'], f['admitted']):
        for name, text in row['files'].items():
            add('$RUN_ROOT/refusals/' + row['id'] + '/' + relative(name), text)
    return result


def validate_report(data, f=None, h=None):
    """Pure retained consistency checks, plus explicitly supplied immutable inputs.

    Callers must supply freshly Git-bound inputs; no summary substitutes for the
    complete transcript. The validator does not auto-load arbitrary code.
    """
    require(f is not None and h is not None, 'supply Git-bound contract and approved helper objects')
    c = h['contract']
    same(data['format'], 'count-resource-R1-runtime-1', 'wrong receipt format')
    same(data['status'], PASSED, 'receipt is not completed')
    immutable(data['source_revision']); immutable(data['core_tools_built_from'])
    require(not data['failures'] and not data.get('cleanup_errors') and not data['remaining_outputs'],
            'failed receipt cannot qualify')
    same((data['mutation_controls'], data['X2_API'], data['limits']),
         ('unrun-separate-gate', 'captured-not-independent-equivalence', LIMITS), 'unqualified claim limits changed')
    require(data['environment'] == dict(VIVE_LOOP_PROFILE=None, **ENV), 'wrong sanitizer/profile envelope')
    same((data['source_revision'], data['core_tools_built_from'], data['artifacts_relative']),
         (f['source_revision'], f['core_tools_built_from'], f['artifacts_relative']), 'qualification pin binding changed')
    same(data['input_objects'], f['inputs'], 'frozen input objects changed')
    same(data['machinery_objects'], f['machinery'], 'current adapter machinery objects changed')
    same(data['source_objects'], f['source_objects'], 'actual Source dependency object binding changed')
    same(data['helper_objects'], f['helper_objects'], 'actual imported helper object binding changed')
    specs = obligations(data['tools'], f, c)
    same(data['planned_actors'], len(specs), 'planned actor total changed')
    require(len(data['commands']) == len(specs), 'omitted/extra actors')
    files = data['files']
    require(len({file['path'] for file in files}) == len(files), 'duplicate retained file path')
    for file in files:
        require(file['mode'] == '0644' and type(file['text']) is str and file['path'].startswith('$RUN_ROOT/'),
                'malformed retained physical file')
    by_path = {row['path']: row for row in files}
    fixtures = expected_fixture_files(f, h['reference'])
    for path, text in fixtures.items():
        require(path in by_path, 'missing physical frozen input: ' + path)
        same(by_path[path]['text'], text, 'retained fixture changed from Git/adapter input: ' + path)
    product_paths = {unit_path(item) + '/' + name for item in f['units']
                     for name in ('generated.vive', 'source-map.json', 'generated.c')}
    product_paths.update(reference_path(item['context'], row) + '/' + item['style'] + '/client.vive'
                         for item in f['units'] for row in item['rows'])
    same(sorted(by_path), sorted(set(fixtures) | product_paths), 'omitted/extra retained file')
    apis, snapshots = {}, {}
    for spec, row in zip(specs, data['commands']):
        validate_actor(spec, row, data, f, c, apis, snapshots)
    phases = ['initial', *(phase + ':' + spec['label'] for spec in specs for phase in ('before', 'after')), 'final']
    same([g['phase'] for g in data['guards']], phases, 'missing/reordered actor guards')
    occupied = set()
    for guard in data['guards']:
        first, last = guard['first'], guard['last']
        require(type(first) is int and last == first + 2 and first >= 0, 'invalid guard span')
        expected = [(['git', 'rev-parse', 'HEAD'], data['source_revision'] + '\n'),
                    (['git', 'status', '--porcelain', '--', *DEPENDENCIES], '')]
        for index, (argv, stdout) in enumerate(expected, first):
            require(index not in occupied, 'overlapping guard records')
            occupied.add(index)
            row = data['git_commands'][index]
            same((row['argv'], row['cwd'], row['timeout'], row['outcome'], row['returncode'], row['stdout'], row['stderr']),
                 (argv, '$VIVE_ROOT', 30, 'completed', 0, stdout, ''), 'wrong raw Git guard')
    # There is one setup between the initial guard and the first actor. No
    # arbitrary successful Git command may substitute for object/provenance reads.
    setup_start = 2
    setup_end = setup_start + len(f['setup_reads'])
    same(data['git_commands'][setup_start:setup_end], f['setup_reads'], 'wrong ordered Git setup program or raw outputs')
    require(len(data['git_commands']) == setup_end + 4 * len(specs) + 2, 'omitted/extra Git operation')
    expected_spans = [(0, 2)]
    expected_spans += [(setup_end + offset * 2, setup_end + offset * 2 + 2)
                       for offset in range(2 * len(specs) + 1)]
    same([(g['first'], g['last']) for g in data['guards']], expected_spans, 'Git guards were not around their exact actors')
    expected_projections = [(unit_path(item) + '/generated.vive',
        reference_path(item['context'], row) + '/' + item['style'] + '/client.vive',
        provider_entry(f, 'M1' if item['context'].startswith('M1-') else 'reader'),
        reference_path(item['context'], row) + '/tree/' +
        f['providers']['M1' if item['context'].startswith('M1-') else 'reader']['entry'])
        for item in f['units'] for row in item['rows']]
    same([(p['original'], p['path'], p['provider'], p['replacement']) for p in data['projections']],
         expected_projections, 'Reference projection was retargeted')
    for projection in data['projections']:
        original = next(file['text'] for file in files if file['path'] == projection['original'])
        actual = next(file['text'] for file in files if file['path'] == projection['path'])
        expected, changes = project_imports(original, projection['original'], projection['path'],
                                            projection['provider'], projection['replacement'])
        same((actual, projection['changes'], projection['source_emission']), (expected, changes, False),
             'Reference import-only projection changed')
    expected_projection_paths = [reference_path(item['context'], row) + '/' + item['style'] + '/client.vive'
                                 for item in f['units'] for row in item['rows']]
    same([p['path'] for p in data['projections']], expected_projection_paths, 'missing/duplicate/reordered Reference projection')
    builds = [s for s in specs if s['kind'] == 'build']
    native_last = [s for s in specs if s.get('retire')]
    require(len(data['cleanup']) == len(builds) == 108, 'missing native output retirements')
    for cleanup, last in zip(data['cleanup'], native_last):
        same((cleanup['path'], cleanup['after'], cleanup['consumers'], cleanup['removed'], cleanup['absent']),
             (last['binary'], last['label'], [], True, True), 'unsafe/late native output retirement')
        require(type(cleanup['bytes']) is int and cleanup['bytes'] > 0 and
                type(cleanup['allocated_bytes']) is int and cleanup['allocated_bytes'] > 0, 'missing recovered sizes')
    same(data['recovered_bytes'], sum(r['bytes'] for r in data['cleanup']), 'logical cleanup total changed')
    same(data['recovered_allocated_bytes'], sum(r['allocated_bytes'] for r in data['cleanup']), 'allocated cleanup total changed')
    same(data['coverage'], dict(contexts=16, native_units=36, source_checks=17, Source_emissions=36,
        Reference_projections=300, Reference=300, adapter_Reference=3, native=900, builds=108, refusals=45), 'coverage changed')
    require(data['artifacts_verified'] is True, 'final file checks not completed')
    expected_tools = [*data['tools'].values(), *('$VIVE_ROOT/core/.lake/build/bin/' + name
                                                for name in ('vive', 'declarations', 'nativeC'))]
    same(sorted(data['tool_files']), sorted(set(expected_tools)), 'producer origin inventory changed')
    for facts in data['tool_files'].values():
        require(type(facts) is list and len(facts) == 5 and all(type(n) is int and n >= 0 for n in facts),
                'malformed producer file guard')
    return True


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--artifacts', type=Path, required=True)
    parser.add_argument('--source-revision', required=True)
    parser.add_argument('--core-tools-built-from', required=True)
    parser.add_argument('--lake', required=True)
    parser.add_argument('--cc', default='clang')
    args = parser.parse_args(argv)
    immutable(args.source_revision); immutable(args.core_tools_built_from)
    h = helpers()
    tools = dict(lake=executable(args.lake), cc=executable(args.cc), python=executable(sys.executable))
    receiver = Receiver(args, h, tools)
    error = None
    try:
        require(receiver.data['environment']['VIVE_LOOP_PROFILE'] is None, 'unset VIVE_LOOP_PROFILE')
        receiver.guard('initial')
        f = contracts(args.source_revision, args.core_tools_built_from, receiver.data['artifacts_relative'],
                      git=receiver.git, h=h)
        receiver.data['source_objects'] = deepcopy(f['source_objects'])
        receiver.data['helper_objects'] = deepcopy(f['helper_objects'])
        receiver.f = f
        receiver.materialize()
        specs = obligations(tools, f, h['contract'])
        receiver.data['planned_actors'] = len(specs)
        receiver.save()
        for spec in specs:
            receiver.actor(spec)
        receiver.data['coverage'] = dict(contexts=16, native_units=36, source_checks=17, Source_emissions=36,
            Reference_projections=300, Reference=300, adapter_Reference=3, native=900, builds=108, refusals=45)
    except BaseException as exc:
        error = exc
        receiver.data['status'] = 'failed-count-resource-R1'
        receiver.data['failures'].append(dict(type=type(exc).__name__, message=receiver.norm(exc)))
    finally:
        for binary in receiver.owned:
            if binary.exists() or binary.is_symlink():
                try:
                    receiver.retire(binary, 'failure-finalization')
                except BaseException as exc:
                    receiver.data.setdefault('cleanup_errors', []).append(receiver.norm(exc))
        receiver.data['remaining_outputs'] = [receiver.norm(path) for path in receiver.owned
                                               if path.exists() or path.is_symlink()]
        receiver.data['recovered_bytes'] = sum(row['bytes'] for row in receiver.data['cleanup'])
        receiver.data['recovered_allocated_bytes'] = sum(row['allocated_bytes'] for row in receiver.data['cleanup'])
        try:
            receiver.guard('final')
            receiver.data['artifacts_verified'] = True
        except BaseException as exc:
            if error is None:
                error = exc
            receiver.data['failures'].append(dict(type=type(exc).__name__, message=receiver.norm(exc)))
        if error or receiver.data.get('cleanup_errors') or receiver.data['remaining_outputs']:
            receiver.data['status'] = 'failed-count-resource-R1'
        receiver.save()
    if error is not None:
        raise error
    proposed = decode((receiver.out / 'report.json').read_text())
    proposed['status'] = PASSED
    try:
        validate_report(proposed, receiver.f, h)
    except BaseException as exc:
        receiver.data['status'] = 'failed-count-resource-R1-seal'
        receiver.data['failures'].append(dict(type=type(exc).__name__, message=receiver.norm(exc)))
        receiver.save(); raise
    receiver.data['status'] = PASSED
    receiver.save()
    print(json.dumps(dict(status=PASSED, actors=len(receiver.data['commands']),
        coverage=receiver.data['coverage'], recovered_allocated_bytes=receiver.data['recovered_allocated_bytes'])))
    return 0


if __name__ == '__main__':
    raise SystemExit(main())
