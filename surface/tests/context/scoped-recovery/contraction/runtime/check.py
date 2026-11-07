#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
"""Private fixed A-runtime controller. Root execution selection is pending.

Four retained A products,14 independent histories,176 fresh target actors and
8 owned ELF retirements. No historical campaign constructor/factory is loaded.
"""
import argparse
import ast
from copy import deepcopy
import hashlib
import json
import os
from pathlib import Path, PurePosixPath
import re
import signal
import stat
import subprocess
import sys
import time
from types import ModuleType, SimpleNamespace

sys.dont_write_bytecode = True
HERE = Path(__file__).resolve().parent
PUBLIC = 'surface/tests/context/scoped-recovery/contraction/runtime/'
ROOT_EXECUTION_SELECTION = dict(
    git='e79f9526aebacd93ef650c47a6b6e913bde757f8',
    path='surface/tests/context/scoped-recovery/contraction/runtime/execution-selection.json',
    bytes=5783, blob='7f79f1b5b3c196bb7fa266998ad29ffcb199612b',
)  # Exact Root-selected tools, approved transport, saved inputs and fresh output.
BUILD_APPROVAL = dict(git='372c80cc98b3d6942a811e54fc7541cf126c1f88',
    path='surface/tests/context/scoped-recovery/contraction/build-approval.json', bytes=10000,
    blob='387a274cb27e36d5a228f597b445522559055700')
PROCESS_SOURCE = dict(git='fb8bf7aebac174bc1d93c6fa748238e9a820ce58',
    path='surface/tests/cross_layer/linux_processes.py', bytes=4686,
    blob='ac4b2db41d7bb290bc9c78144357560458f64e59')
COMPILER_TREE = '2952ec757b32dd4400be848c45574ddafba72345'
OLD = 'surface/tests/resources/count-iteration/'
ADIR = 'surface/authoring/count-resource/'
REFERENCE = 'surface/tests/results/Reference.lean'
PREREQ_GIT = '3e1c04db5029fa8b07333d3294e1059363288cd1'
PREREQ_BLOB = '027f1c47b4787d66a1fe7a37cfc23fdb532a21c4'
CE8 = 'ce8f679340fcfc4578ff39afe102248c9376bd9c'
PLAN_OBJECTS = {'PLAN.md':(10821,'3fb693d34534ae6944ea8d2c45806ede06b1807c'),
 'COUNTS.json':(792,'9b2874088b0d3c76392a2c318f12af0496be8b71'),
 'OBSERVATIONS.json':(25391,'070a4dd0688bc4d2f5dad8067c653bb7f6a0f6dc'),
 'PINS.json':(7600,'fa735728b1ac8333841083b36afc78d7d8bf4d41')}
SOURCE_SELECTION_BLOB = '1ebf8246d9de39fcf9e1d30b3b1b374680e963c8'
SAN = ['-O1','-g','-fsanitize=address,undefined','-fno-sanitize-recover=all','-fno-omit-frame-pointer']
SAN_ENV = dict(ASAN_OPTIONS='detect_leaks=1:halt_on_error=1:abort_on_error=1',UBSAN_OPTIONS='halt_on_error=1:print_stacktrace=1')
PROFILE = 'cost-close-payload-v1'

# Ordinary trusted Python installation; the actual target preflight additionally
# binds these exact maintained source bytes at the selected producing HEAD.
_data = ModuleType('_A_recovery_data')
exec(compile((HERE/'receiver.py').read_bytes(),str(HERE/'receiver.py'),'exec',dont_inherit=True),_data.__dict__)
d = _data


def selected_execution():
    d.need(ROOT_EXECUTION_SELECTION is not None,'Root external execution selection pending')
    d.need(type(ROOT_EXECUTION_SELECTION) is dict and set(ROOT_EXECUTION_SELECTION)=={'git','path','bytes','blob'},'closed Root selector required')
    d.pin(ROOT_EXECUTION_SELECTION['git']);d.pin(ROOT_EXECUTION_SELECTION['blob'])
    return deepcopy(ROOT_EXECUTION_SELECTION)


def initialize_sigchld():
    # Owned standalone runner only. On this reviewed CPython/Linux branch,
    # PyOS_setsig installs a fresh sigaction, clearing inherited SA_NOCLDWAIT.
    # No external reaper or later/concurrent disposition mutation is permitted.
    d.need(sys.platform == 'linux' and sys.implementation.name == 'cpython'
           and tuple(sys.version_info[:3]) == (3, 12, 7), 'reviewed CPython3.12.7 Linux runner required')
    signal.signal(signal.SIGCHLD, signal.SIG_DFL)


def validate_critical_inputs(actual, approved):
    # The complete actual report remains bound by its independent fixed hash.
    # Its blob rows also carry full file facts, while approval projects Git rows.
    keys = ('path', 'mode', 'kind', 'object')
    d.need(type(actual) is list and len(actual) == 18
           and all(type(row) is dict and all(key in row for key in keys) for row in actual),
           'complete18 actual critical inputs')
    projected = [{key: row[key] for key in keys} for row in actual]
    d.same(projected, approved, 'selected actual critical Git inputs differ')


def identity(path):
    s=path.stat();return [s.st_dev,s.st_ino,s.st_size,s.st_mtime_ns,s.st_ctime_ns,s.st_mode]


def validate_controller_python(record):
    actual = Path(sys.executable).absolute()
    d.same(str(actual), record['logical'], 'actual controller Python logical association differs')
    d.same(str(actual.resolve(strict=True)), record['path'], 'actual controller Python canonical association differs')


def regular(path):
    d.need(path.is_absolute() and path==path.resolve(strict=True) and not path.is_symlink(),'redirected input')
    with os.fdopen(os.open(path,os.O_RDONLY|os.O_CLOEXEC|os.O_NONBLOCK|getattr(os,'O_NOFOLLOW',0)),'rb') as stream:
        a=os.fstat(stream.fileno());d.need(stat.S_ISREG(a.st_mode),'nonregular input')
        d.need(a.st_size<=32*1024*1024,'unbounded retained data input')
        raw=stream.read();b=os.fstat(stream.fileno())
    d.same([a.st_dev,a.st_ino,a.st_size,a.st_mtime_ns,a.st_ctime_ns,a.st_mode],identity(path),'input changed while read')
    d.same([b.st_dev,b.st_ino,b.st_size,b.st_mtime_ns,b.st_ctime_ns,b.st_mode],identity(path),'opened input changed')
    d.same(len(raw),a.st_size,'partial file read');return raw


def facts(path):
    d.need(path.is_absolute() and path==path.resolve(strict=True) and not path.is_symlink(),'redirected fact input')
    with os.fdopen(os.open(path,os.O_RDONLY|os.O_CLOEXEC|os.O_NONBLOCK|getattr(os,'O_NOFOLLOW',0)),'rb') as stream:
        a=os.fstat(stream.fileno());d.need(stat.S_ISREG(a.st_mode),'nonregular fact input')
        git=hashlib.sha1(b'blob '+str(a.st_size).encode()+b'\0');sha=hashlib.sha256();total=0
        while chunk:=stream.read(1024*1024):git.update(chunk);sha.update(chunk);total+=len(chunk)
        b=os.fstat(stream.fileno())
    previous=[a.st_dev,a.st_ino,a.st_size,a.st_mtime_ns,a.st_ctime_ns,a.st_mode]
    d.same(previous,identity(path),'file changed during hash')
    d.same(previous,[b.st_dev,b.st_ino,b.st_size,b.st_mtime_ns,b.st_ctime_ns,b.st_mode],'opened file changed during hash')
    d.same(total,a.st_size,'partial hash')
    return dict(path=str(path),identity=previous,bytes=total,blob=git.hexdigest(),sha256=sha.hexdigest(),allocated_bytes=a.st_blocks*512)

def canonical(value):
    return (json.dumps(value,sort_keys=True,ensure_ascii=False,separators=(',',':'),allow_nan=False)+'\n').encode()

def exact_object(raw, record, label):
    for key,actual in [('bytes',len(raw)),('blob',d.blob(raw)),('sha256',hashlib.sha256(raw).hexdigest())]:
        if key in record:d.same(actual,record[key],label+' '+key)

def selected_functions(raw, names, globals_, filename):
    """Compile only named, reviewed pure definitions; never module initializers."""
    tree=ast.parse(raw,filename);nodes=[n for n in tree.body if isinstance(n,(ast.FunctionDef,ast.AsyncFunctionDef)) and n.name in names]
    d.same({n.name for n in nodes},set(names),'missing selected helper definition')
    module=ModuleType('_recovery_selected_'+str(len(sys.modules)));module.__dict__.update(globals_)
    exec(compile(ast.Module(body=nodes,type_ignores=[]),filename,'exec',dont_inherit=True),module.__dict__)
    return module

def pure_module(raw, name, filename):
    d.need(name not in sys.modules,'pure helper reused')
    module=ModuleType(name);module.__file__=filename;sys.modules[name]=module
    exec(compile(raw,filename,'exec',dont_inherit=True),module.__dict__)
    return module


class Controller:
    def __init__(self, args):
        # An absent selector refuses before creating a run directory.
        selected_execution()
        initialize_sigchld()  # Before first Git/Popen/threads; not a helper-wide reset.
        self.a = args
        self.root = args.root.resolve(strict=True)
        self.out = args.artifacts.absolute()
        d.need(self.root == args.root and self.out == self.out.resolve()
               and self.out.is_relative_to(self.root / '.local/object-model-research')
               and not self.out.exists() and not self.out.is_symlink(), 'fresh canonical owned run required')
        self.out.mkdir(mode=0o700)
        self.protected, self.tools_facts, self.namespaces = {}, {}, {}
        self.owned, self.built, self.groups, self.plans = [], {}, [], []
        self.stage = 'preflight'
        self.report = dict(schema='A-recovery-runtime/1', status='preparing', source_revision=args.source_revision,
            inputs=[], files=[], commands=[], guards=[], projections=[], observations=[], units=[],
            built_outputs=[], cleanup=[], failures=[], first_failure=None, remaining_outputs=[],
            limits='Four retained A products,14 frozen histories,176 fresh actors only; no historical runtime reuse, native theorem, size/performance/editor/public-basis or cost claim.')
        self.save()

    def save(self):
        pending = self.out / 'report.tmp'
        pending.write_text(json.dumps(self.report, indent=2, ensure_ascii=False, allow_nan=False) + '\n')
        pending.replace(self.out / 'report.json')

    def fail(self, error, stage):
        record = dict(stage=stage, type=type(error).__name__, message=str(error))
        if self.report['first_failure'] is None:
            self.report['first_failure'] = deepcopy(record)
        self.report['failures'].append(record)
        self.report['status'] = 'failed-A-recovery-runtime'
        self.save()

    def git(self, *args):
        done = subprocess.run(['git', *map(str, args)], cwd=self.root, capture_output=True, timeout=90)
        d.need(done.returncode == 0 and done.stderr == b'', 'read-only Git failed')
        return done.stdout

    def keep(self, path, raw, role):
        if type(raw) is str:
            raw = raw.encode('utf-8')
        d.need(type(raw) is bytes and path == path.resolve() and path.is_relative_to(self.out)
               and not path.exists() and not path.is_symlink(), 'unknown/preexisting owned input')
        path.parent.mkdir(mode=0o700, parents=True, exist_ok=True)
        with path.open('xb') as stream:
            stream.write(raw)
        path.chmod(0o644)
        self.retain(path, role)
        return path

    def retain(self, path, role):
        d.need(path not in self.protected, 'retained twice')
        raw = regular(path)
        self.protected[path] = (raw, identity(path))
        self.report['files'].append(dict(role=role, **facts(path)))

    def protect(self, path, raw=None):
        raw = regular(path) if raw is None else raw
        d.same(regular(path), raw, 'selected input changed')
        self.protected[path] = (raw, identity(path))
        return raw

    def frozen(self, record):
        d.need(type(record) is dict and set(record) == {'git', 'path', 'bytes', 'blob'}, 'closed Git object selector')
        d.pin(record['git']); d.pin(record['blob'])
        rel = PurePosixPath(record['path'])
        d.need(not rel.is_absolute() and '..' not in rel.parts, 'unsafe selected Git path')
        raw = self.git('show', record['git'] + ':' + record['path'])
        exact_object(raw, record, 'Root-selected Git object')
        self.protect(self.root / record['path'], raw)
        self.report['inputs'].append(deepcopy(record))
        return raw

    def selected_data(self, record, role, *, metadata=False):
        d.need(type(record) is dict and set(record) == {'path', 'bytes', 'blob'}, 'closed saved-data selector')
        path = Path(record['path'])
        raw = self.protect(path)
        exact_object(raw, record, role)
        self.keep(self.out / 'prerequisites' / (role + '.json'), raw, role)
        return d.decode(raw, metadata=metadata)

    def protect_namespace(self, directory):
        d.need(directory == directory.resolve(strict=True) and directory.is_dir(), 'redirected namespace')
        members = []
        for path in sorted(directory.rglob('*')):
            d.need(not path.is_symlink(), 'namespace symlink')
            members.append(str(path))
            if path.is_file():
                self.protect(path)
            else:
                d.need(path.is_dir(), 'unknown namespace node')
        self.namespaces[directory] = members

    def guard(self, label, *, discovery=False, full_tools=False):
        d.same(self.git('rev-parse', 'HEAD').decode().strip(), self.a.source_revision, 'producing HEAD changed')
        d.same(self.git('diff', '--no-ext-diff', '--exit-code', 'HEAD', '--'), b'', 'tracked source changed')
        if discovery:
            d.same(self.git('ls-files', '--others', '--exclude-standard'), b'', 'unexpected untracked source')
        for directory, expected in self.namespaces.items():
            paths = sorted(directory.rglob('*'))
            d.need(not any(path.is_symlink() for path in paths), 'namespace link changed')
            d.same([str(path) for path in paths], expected, 'selected namespace changed')
        for path, (raw, stamp) in self.protected.items():
            d.same(regular(path), raw, 'selected/owned bytes changed')
            d.same(identity(path), stamp, 'selected/owned identity changed')
        for name, previous in self.tools_facts.items():
            if name == 'python':
                validate_controller_python(previous)
            logical, target = Path(previous['logical']), Path(previous['path'])
            d.same([str(logical.resolve(strict=True)), identity(target),
                    [logical.lstat().st_dev, logical.lstat().st_ino, logical.lstat().st_size,
                     logical.lstat().st_mtime_ns, logical.lstat().st_ctime_ns, logical.lstat().st_mode]],
                   [str(target), previous['identity'], previous['logical_identity']], 'tool association/identity changed')
            if full_tools:
                d.same(facts(target), {k: v for k, v in previous.items() if k not in ('logical', 'logical_identity')},
                       'full installed tool bytes changed')
        self.report['guards'].append(dict(label=label, discovery=discovery, full_tools=full_tools))
        self.save()

    def bind_tools(self, approval, build, intake):
        selected = approval['build']
        d.same(approval['schema'], 'scoped-recovery-contraction-build-approval/1', 'unknown current build approval schema')
        d.same(build['schema'], 'Vive-actual-Core-build/1', 'unknown actual build schema')
        d.same([build[k] for k in ('status', 'revision', 'core_tree', 'exit_code', 'controller_exit_code', 'first_failure')],
               ['passed', selected['revision'], selected['core_tree'], 0, 0, None], 'actual current build incomplete')
        for field in ('command', 'environment', 'tool_artifacts'):
            d.same(build[field], selected[field], 'selected actual build field differs: ' + field)
        validate_critical_inputs(build['critical_inputs'], selected['critical_inputs'])
        d.same(build['command'][1:], ['build', 'Vive', 'vive', 'declarations', 'nativeC', 'packageCore'], 'Core114 build targets')
        d.same(len(build['commands']), 1, 'actual build command count')
        command = build['commands'][0]
        d.same([command[k] for k in ('argv', 'outcome', 'launched', 'completed', 'returncode')],
               [build['command'], 'completed', True, True, 0], 'actual build command did not complete')
        d.same(self.git('rev-parse', self.a.source_revision + ':core').decode().strip(), selected['core_tree'], 'current Core is not actual built tree')
        d.same(self.git('ls-tree', '-r', selected['revision'], '--', 'core').decode().splitlines(), build['tracked_core_inputs'], 'complete build Core inventory')
        d.same(self.git('ls-tree', '-r', self.a.source_revision, '--', 'core').decode().splitlines(), build['tracked_core_inputs'], 'no current Core delta waiver')
        d.same(len(selected['critical_inputs']), 18, 'complete selected critical-input closure')
        for row in selected['critical_inputs']:
            d.same(self.git('rev-parse', self.a.source_revision + ':' + row['path']).decode().strip(), row['object'], 'critical current object')
            d.same(self.git('ls-tree', selected['revision'], '--', row['path']).decode().strip().split(None, 3)[:3],
                   [row['mode'], row['kind'], row['object']], 'critical build object')
            if row['kind'] == 'blob':
                raw = self.git('show', selected['revision'] + ':' + row['path'])
                self.protect(self.root / row['path'], raw)
        d.same(intake['status'], 'passed-five-actor-postbuild-intake', 'current Reader/owner intake incomplete')
        d.same(intake['first_failure'], None, 'intake first failure')
        d.same([intake['plan']['Core_tree'], intake['plan']['build_report_blob']],
               [selected['core_tree'], selected['report_blob']], 'intake build association')
        d.same([len(intake['rows']), intake['theorem_count'], sorted(intake['axioms']), intake['Reference_native']],
               [5, approval['intake']['theorem_count'], sorted(approval['intake']['allowed_axioms']), 0], 'intake contract')
        d.same([row['returncode'] for row in intake['rows']], [0, 0, 0, 0, 1], 'intake exact stage statuses')
        for row in intake['rows']:
            d.same(row['status'], 'completed', 'intake actor incomplete')
            for channel in ('stdout', 'stderr'):
                record = row[channel]
                payload = self.protect(Path(record['path']))
                exact_object(payload, record, 'actual intake raw stream')
        self.env = deepcopy(selected['environment'])
        d.same([self.env['LEAN_NUM_THREADS'], self.env['PYTHONDONTWRITEBYTECODE']], ['1', '1'], 'selected environment policy')
        self.tools = {}
        for name, record in self.authority['auxiliary_tools'].items():
            if name == 'python':
                validate_controller_python(record)
            logical = Path(record['logical']); target = logical.resolve(strict=True)
            current = facts(target)
            d.need(os.access(logical, os.X_OK), 'auxiliary executable permission')
            d.same({key: current[key] for key in ('path', 'bytes', 'blob', 'identity')},
                   {key: record[key] for key in ('path', 'bytes', 'blob', 'identity')}, 'Root-selected auxiliary executable')
            link = logical.lstat()
            logical_identity = [link.st_dev, link.st_ino, link.st_size, link.st_mtime_ns, link.st_ctime_ns, link.st_mode]
            d.same(logical_identity, record['logical_identity'], 'Root-selected auxiliary logical association')
            current.update(logical=str(logical), logical_identity=logical_identity)
            self.tools[name] = str(logical); self.tools_facts[name] = current
        d.same(set(self.tools), {'python', 'cc', 'lake', 'lean'}, 'closed auxiliary tool set')
        for record in selected['tool_artifacts']:
            path = Path(record['path']); current = facts(path)
            d.same({key: current[key] for key in ('path', 'bytes', 'blob', 'identity')}, record, 'actual installed Core artifact')
            d.need(os.access(path, os.X_OK), 'Core executable permission')
            current.update(logical=str(path), logical_identity=identity(path))
            name = path.name; self.tools[name] = str(path); self.tools_facts[name] = current
        d.same(set(self.tools), {'python', 'cc', 'lake', 'lean', 'vive', 'declarations', 'nativeC', 'packageCore'}, 'complete current tools')
        self.report.update(tools=deepcopy(self.tools), environment=deepcopy(self.env), actual_build=selected['revision'],
                           Core_tree=selected['core_tree'], current_tool_facts_initial=deepcopy(self.tools_facts))

    def preflight(self):
        d.pin(self.a.source_revision)
        d.need(sys.flags.optimize == 0 and sys.dont_write_bytecode, 'selected normal Python -B controller required')
        d.need(HERE == self.root / PUBLIC, 'promote reviewed controller before targets')
        self.guard('initial', discovery=True)
        for name in ('check.py', 'receiver.py'):
            self.protect(self.root / PUBLIC / name, self.git('show', self.a.source_revision + ':' + PUBLIC + name))
        self.authority = d.decode(self.frozen(selected_execution()), metadata=True)
        required = {'schema', 'artifacts', 'packet', 'source_selection', 'build_approval', 'build_report', 'intake_report',
                    'source_products', 'historical_runtime', 'raw_receipts', 'process_helper', 'process_approval', 'auxiliary_tools'}
        d.same(set(self.authority), required, 'closed Root execution selection keys')
        d.same(self.authority['schema'], 'Root-A-recovery-execution-selection/1', 'Root execution selection schema')
        d.same(self.authority['artifacts'], str(self.out), 'Root-selected owned output root')
        source_selection = self.frozen(self.authority['source_selection'])
        d.same(d.blob(source_selection), SOURCE_SELECTION_BLOB, 'Root source-only plan selection')
        packet = {}
        d.same(set(self.authority['packet']), set(PLAN_OBJECTS), 'complete selected packet')
        for name, record in self.authority['packet'].items():
            raw = self.frozen(record)
            d.same([len(raw), d.blob(raw)], list(PLAN_OBJECTS[name]), 'manual before-code packet differs')
            packet[name] = raw
            self.keep(self.out / 'packet' / name, raw, 'fixed-before-code-packet')
        self.pins = d.decode(packet['PINS.json'])
        self.receiver = d.Receiver(packet['OBSERVATIONS.json'])
        self.groups = self.receiver.groups()
        d.same(self.git('rev-parse', self.a.source_revision + ':surface/compiler').decode().strip(), COMPILER_TREE, 'Source compiler changed')
        self.selection = d.decode(self.frozen(dict(git=PREREQ_GIT, path='surface/tests/context/scoped-recovery/runtime/prerequisites.json',
                            bytes=7406, blob=PREREQ_BLOB)))
        d.same(self.authority['build_approval'], BUILD_APPROVAL, 'fixed current build approval selector')
        approval = d.decode(self.frozen(BUILD_APPROVAL), metadata=True)
        build = self.selected_data(self.authority['build_report'], 'actual-current-build', metadata=True)
        d.same([len(regular(Path(self.authority['build_report']['path']))), d.blob(regular(Path(self.authority['build_report']['path'])))],
               [approval['build']['report_bytes'], approval['build']['report_blob']], 'externally approved actual build')
        intake = self.selected_data(self.authority['intake_report'], 'actual-current-intake', metadata=True)
        exact_object(regular(Path(self.authority['intake_report']['path'])),
                     dict(bytes=approval['intake']['report_bytes'], blob=approval['intake']['report_blob']), 'current intake approval')
        self.bind_tools(approval, build, intake)
        self.bind_helpers()
        self.recount_prerequisites()
        self.bind_source_products()
        self.materialize()
        self.plans = self.register_plan()
        d.same([len(self.plans), len(self.owned)], [176, 8], 'registered176 actors/eight outputs')
        self.report.update(status='registered-unrun', planned=deepcopy(self.plans), owned_outputs=list(map(str, self.owned)),
                           expected_counts=deepcopy(d.EXPECTED_COUNTS), model_requests=0, Source_commands=0)
        self.guard('registered-before-first-target', discovery=True, full_tools=True)

    def bind_helpers(self):
        sources = {}
        for section in ('raw_close', 'Result2_bridge', 'saved_receipt_recount'):
            for row in self.selection[section]['sources']:
                record = {key: row[key] for key in ('git', 'path', 'bytes', 'blob')}
                sources[row['path']] = self.frozen(record)
        self.legacy = pure_module(sources[OLD + 'reference.py'], '_A_pure_leaf_reference', str(self.root / OLD / 'reference.py'))
        self.adapter = selected_functions(sources[ADIR + 'adapters.py'], ['transform_provider'], {'_legacy': self.legacy}, ADIR + 'adapters.py')
        self.adapter._legacy = self.legacy
        transport = SimpleNamespace(same=d.same, decode=d.decode, ENV=SAN_ENV)
        self.positive = selected_functions(sources[ADIR + 'runtime.py'], ['raw_leaf_projection', 'validate_adapter_receipt'],
            dict(require=d.need, rt=transport, Path=Path, deepcopy=deepcopy, HERE=ADIR, OLD=OLD,
                 PROVIDER=OLD + 'preserved/provider.vive', PROFILE=PROFILE, MODES={'sanitized': SAN}), ADIR + 'runtime.py')
        self.prereq = selected_functions(sources[OLD + 'scopes/runtime_prerequisites.py'], ['reader', 'transport'],
            dict(require=d.need, Path=Path, signal=signal, READER_GATE=self.selection['raw_close']['source_revision'],
                 TRANSPORT_GATE=self.selection['Result2_bridge']['source_revision']), OLD + 'scopes/runtime_prerequisites.py')
        constants = {}
        for node in ast.parse(sources[OLD + 'scopes/transport/check.py']).body:
            if (isinstance(node, ast.Assign) and len(node.targets) == 1 and isinstance(node.targets[0], ast.Name)
                    and node.targets[0].id in ('MODES', 'INPUTS', 'OUTPUTS')):
                constants[node.targets[0].id] = ast.literal_eval(node.value)
        d.same(set(constants), {'MODES', 'INPUTS', 'OUTPUTS'}, 'typed bridge literal constants')
        self.transport_constants = SimpleNamespace(**constants)
        process_record = self.authority['process_helper']
        d.same(process_record, PROCESS_SOURCE, 'fixed new Linux process source; no old ce8/default offer')
        process_approval = d.decode(self.frozen(self.authority['process_approval']))
        d.same(process_approval['schema'], 'Root-Linux-process-OS-approval/1', 'process OS approval remains pending')
        d.same(process_approval['helper'], PROCESS_SOURCE, 'OS approval/helper source association')
        d.same([process_approval['actual_OS_smoke']['completed_actors'], process_approval['actual_OS_smoke']['actual_exit']],
               [6, 0], 'actual six-case process smoke approval absent')
        self.process = pure_module(self.frozen(process_record), '_A_reviewed_process_transport', str(self.root / process_record['path']))
        d.need(callable(self.process.run_process), 'selected process function absent')
        old_raw = self.git('show', CE8 + ':' + OLD + 'runtime.py')
        self.protect(self.root / OLD / 'runtime.py', old_raw)
        self.retirement = selected_functions(old_raw, ['active_consumers'], dict(require=d.need, Path=Path, os=os, re=re), OLD + 'runtime.py')
        self.protect(self.root / REFERENCE, self.git('show', CE8 + ':' + REFERENCE))
        self.bridge = self.keep(self.out / 'observer-tree' / OLD / 'scopes/transport/result.c',
                                sources[OLD + 'scopes/transport/result.c'], 'typed-real-output-pointer-bridge')
        self.observer = self.keep(self.out / 'observer-tree' / ADIR / 'observer.c', sources[ADIR + 'observer.c'], 'cost-close-physical-observer')
        self.keep(self.out / 'observer-tree' / OLD / 'observer.c', sources[OLD + 'observer.c'], 'physical-FILE-identity-observer')
        for relative in ('surface/compiler', 'surface/tools', 'core/runtime'):
            self.protect_namespace(self.root / relative)
        for relative in ('surface/__init__.py', 'surface/compiler/__init__.py', 'surface/tools/__init__.py'):
            path = self.root / relative
            if path.exists():
                self.protect(path, self.git('show', self.a.source_revision + ':' + relative))

    def recount_prerequisites(self):
        d.same(set(self.authority['raw_receipts']), {'raw_close', 'Result2_bridge'}, 'two fixed raw prerequisite receipts')
        raw = self.selected_data(self.authority['raw_receipts']['raw_close'], 'raw-close')
        bridge = self.selected_data(self.authority['raw_receipts']['Result2_bridge'], 'typed-Result2')
        for name, value in (('raw_close', raw), ('Result2_bridge', bridge)):
            original = regular(Path(self.authority['raw_receipts'][name]['path']))
            exact_object(original, self.selection[name]['receipt'], 'independent raw receipt')
        self.prereq.reader(raw, self.positive, self.adapter, self.root)
        self.prereq.transport(bridge, self.transport_constants, self.root)
        historical = self.authority['historical_runtime']
        d.same(set(historical), {'report', 'directory', 'origin_artifacts'}, 'closed historical runtime selection')
        report = self.selected_data(historical['report'], 'historical03912', metadata=True)
        exact_object(regular(Path(historical['report']['path'])),
            dict(bytes=4556438, blob='11822f6007cd8f6f185530d2ea58d63aa1d23d7b'), 'complete actual03912 report')
        d.same([report['status'], report['source_revision'], report['first_failure'], report['failures'], report['remaining_outputs']],
            ['passed-finite-scoped-recovery-runtime', '03912cf88eb880ec52f62c5d52cc8f1214446d4c', None, [], []], 'historical runtime completion')
        d.same([len(report['commands']), len(report['observations']), len(report['cleanup'])], [662, 290, 37], 'historical finite counts')
        d.need(all(row['validated'] is True and row['outcome'] == 'completed' for row in report['commands']), 'historical incomplete actor')
        directory = Path(historical['directory']); origin = PurePosixPath(historical['origin_artifacts'])
        d.need(directory == Path(historical['report']['path']).parent and origin.is_absolute(), 'historical report basis')
        known = {}
        for row in report['files']:
            path = PurePosixPath(row['path'])
            d.need(path.is_relative_to(origin), 'historical retained-file basis changed')
            relative = path.relative_to(origin).as_posix()
            d.need(relative not in known, 'duplicate historical retained file')
            known[relative] = row
            target = directory / relative; payload = self.protect(target)
            exact_object(payload, row, 'historical retained raw file')
            d.same(stat.S_IMODE(target.stat().st_mode), stat.S_IMODE(row['identity'][-1]), 'historical saved mode')
        physical = set()
        for path in directory.rglob('*'):
            d.need(not path.is_symlink() and (path.is_file() or path.is_dir()), 'unknown historical namespace node')
            if path.is_file():
                physical.add(path.relative_to(directory).as_posix())
        d.same(physical, set(known) | {'report.json'}, 'complete retained03912 namespace')
        d.need(all(row['removed'] is True and row['consumers'] == [] for row in report['cleanup']), 'historical retirement incomplete')
        self.report['prerequisites'] = dict(raw_close_commands=65, raw_close_observations=34,
            Result2_commands=55, Result2_observations=36, old_runtime_commands=662, old_runtime_observations=290,
            old_runtime_retirements=37, old_runtime_current_tool_authority=False,
            limit='Fixed selected historical bytes and source/retention association only, not a new execution authentication or current-tool permission.')

    def bind_source_products(self):
        selected = self.authority['source_products']
        d.same(set(selected), {'directory'}, 'closed retained Source product selection')
        self.source_root = Path(selected['directory'])
        d.need(self.source_root == self.source_root.resolve(strict=True), 'retained Source path redirected')
        data = {}
        for row in self.pins['Source_evidence_selection']:
            path = self.source_root / row['relative']; raw = self.protect(path)
            exact_object(raw, row, 'complete Source prerequisite product evidence')
            data[row['relative']] = d.decode(raw)
        self.manual_api = data['API.json']
        d.same(self.manual_api['checked_functions'], 6, 'whole API includes all ordinary functions')
        d.same(set(self.manual_api['full']['domains']), {'Byte', 'Code', 'Done', 'Wide'}, 'full API Done contract')
        d.same(set(self.manual_api['full']['functions']), {'run', 'fallback_trap'}, 'fallback body remains checked')
        for mode in (0, 1):
            report = data['mode-' + str(mode) + '/report.json']
            d.same([report['optimize'], report['first_failure']], [mode, None], 'Source source-only mode receipt')
            d.same(report['blocked_attempts'], [], 'Source receipt attempted a forbidden operation')
            d.same(len(report['rows']), 8, 'complete Source unit/style evidence')
            for row in report['rows']:
                d.same([row['full_API'], row['run_API']], [self.manual_api['full'], self.manual_api['run']], 'complete Source APIs')
        self.products = {}
        for row in self.pins['complete_A_product_files']:
            normal = self.protect(self.source_root / row['normal_relative'])
            optimized = self.protect(self.source_root / row['optimized_relative'])
            exact_object(normal, row, 'complete A normal product')
            d.same(optimized, normal, 'complete A normal/optimized Core or map differs')
            self.products[row['normal_relative']] = normal
        for row in self.pins['A_inputs']:
            raw = self.git('show', row['git'] + ':' + row['path'])
            exact_object(raw, row, 'fixed A whole source/provider input')
            self.protect(self.root / row['path'], raw)
            self.keep(self.out / row['copy'], raw, 'frozen-A-input')
        self.provider_interface = d.decode(self.protected[self.root / 'surface/tests/context/scope-origins/captured/PROVIDER.json'][0])['interface']
        self.reader = self.keep(self.out / 'Core/provider.vive', self.protected[self.root / 'surface/tests/context/scoped-recovery/core-controls/provider.vive'][0], 'actual-declaring-provider')
        d.need(not re.search(r'^import\s', regular(self.reader).decode(), re.M), 'declaring provider must remain one file')
        self.protect_namespace(self.source_root)

    def materialize(self):
        for group in self.groups:
            directory = self.out / 'units' / group['id']; group['directory'] = directory
            relative = 'mode-0/' + group['source_label'] + '/' + group['style'] + '.vive'
            raw = self.products[relative]; original = self.source_root / relative
            group['original'] = self.keep(directory / 'original.vive', raw, 'unchanged-retained-A-Core')
            mapping = self.products[relative.replace('.vive', '.map.json')]
            d.need(type(d.decode(mapping)) is list and len(d.decode(mapping)) > 0, 'complete retained map list')
            self.keep(directory / 'original.map.json', mapping, 'unchanged-complete-A-map')
            target = directory / 'generated.vive'
            projected, proof = d.project_import(raw.decode(), original, target, self.source_root / 'inputs/provider.vive', self.reader)
            group['core'] = self.keep(target, projected, 'sole-reversible-provider-IMPORT-relocation')
            self.keep(directory / 'projection.json', canonical(proof), 'retained-provider-import-proof')
            group['C'] = directory / 'generated.c'; group['unity'] = directory / 'unity.c'
            group['source_path'] = self.root / ('surface/tests/context/scoped-recovery/contraction/' + group['source_label'] + '.vive')
            group['binaries'] = {mode: directory / ('native-' + mode) for mode in d.MODES}
            self.owned.extend(group['binaries'].values())
            self.keep(group['unity'], '#include "generated.c"\n#include ' + json.dumps(str(self.bridge)) + '\n#include ' + json.dumps(str(self.observer)) + '\n', 'same-TU-real-pointer-driver')
            group['expected_interface'] = d.source_interface(raw.decode(), self.provider_interface, group['style'])
            for number, row in enumerate(group['rows'], 1):
                folder = directory / 'Reference' / str(number)
                script = self.adapter.transform_provider(regular(self.reader).decode(), row['provider'])
                proof = self.positive.raw_leaf_projection(regular(self.reader).decode(), script, self.legacy)
                row['_script'] = self.keep(folder / 'provider.vive', script, 'raw-leaf-only-Reference-provider')
                row['_client'] = folder / 'client.vive'
                self.report['projections'].append(dict(group=group['id'], history=row['id'], raw_leaf_changes=proof,
                                                       provider_controls=deepcopy(row['provider'])))

    def register_plan(self):
        plan = d.actor_plan(self.groups)
        lookup = {group['id']: group for group in self.groups}
        for spec in plan:
            group = lookup.get(spec.get('group')); kind = spec['kind']; label = spec['label']
            if kind in ('check', 'snapshot'):
                path = self.reader if group is None else group['core']
                if '-Ref-' in label:
                    row = group['rows'][spec['row'] - 1]
                    path = row['_script'] if label.endswith('provider-check') else row['_client']
                argv = [self.tools['vive' if kind == 'check' else 'declarations'],
                        'check' if kind == 'check' else '--snapshot', path]
                spec['subject'] = str(path)
            elif kind == 'Reference':
                row = group['rows'][spec['row'] - 1]
                argv = [self.tools['lake'], 'env', self.tools['lean'], '--run', self.root / REFERENCE,
                        row['_client'], 'surface_export', ','.join(map(str, row['inputs']))]
            elif kind in ('denial', 'export'):
                argv = [self.tools['nativeC'], 'export', group['core'], 'surface_export', 'vive_r2_entry']
                cause = spec.get('cause')
                grant = None if cause == 'missing' else group['source_path'] if cause == 'Source' else group['core'] if cause == 'importer' else self.reader
                if grant is not None:
                    argv += ['--trust-foreign-module', grant]
            elif kind == 'build':
                binary = group['binaries'][spec['mode']]; spec['binary'] = str(binary)
                argv = [self.tools['cc'], '-std=c11', '-' + spec['mode'], '-Werror=implicit-function-declaration',
                        '-Werror=incompatible-pointer-types', '-DVIVE_OBSERVER_REPORT', '-DVIVE_R2_INPUT_WORDS=1',
                        '-I', self.root / 'core/runtime', group['unity'], '-o', binary]
            elif kind == 'native':
                binary = group['binaries'][spec['mode']]; spec['binary'] = str(binary)
                argv = [binary, *d.native_arguments(group['rows'][spec['row'] - 1])]
            else:
                raise ValueError('unregistered fixed actor')
            spec.update(argv=list(map(str, argv)), cwd=str(self.root / 'core' if kind == 'Reference' else self.root),
                        timeout=300 if kind in ('Reference', 'build') else 180, environment=deepcopy(self.env))
        d.same(len(self.owned), len(set(self.owned)), 'distinct eight owned outputs')
        d.need(all(not path.exists() and not path.is_symlink() and path.is_relative_to(self.out) for path in self.owned), 'preexisting/foreign native output')
        self.registered_plan = tuple(canonical(spec) for spec in plan)
        return plan

    def prepare_projection(self, group, row):
        if row['_client'].exists():
            d.same(regular(row['_client']), self.protected[row['_client']][0], 'scripted client changed')
            return
        text, proof = d.project_import(regular(group['core']).decode(), group['core'], row['_client'], self.reader, row['_script'])
        self.keep(row['_client'], text, 'reversible-raw-leaf-Reference-client-import')
        self.keep(row['_client'].with_suffix('.projection.json'), canonical(proof), 'Reference-import-proof')

    def streams(self, command, stdout, stderr):
        for channel, value in (('stdout', stdout), ('stderr', stderr)):
            d.need(type(value) is bytes, 'actual process diagnostic changed wire type')
            path = self.keep(self.out / 'commands' / command['label'] / (channel + '.bin'), value, 'actual-' + channel)
            command[channel] = dict(path=str(path), bytes=len(value), blob=d.blob(value))

    def capture_output(self, spec, done):
        if spec['kind'] != 'build':
            return
        path = Path(spec['binary'])
        if path.exists() or path.is_symlink():
            item = facts(path)
            d.need(path.stat().st_uid == os.getuid() and path.stat().st_nlink == 1, 'unsafe produced output')
            item['completed_build'] = done is not None and done.returncode == 0
            self.built[path] = item
            self.report['built_outputs'].append(deepcopy(item))
            self.save()

    def validate_actor(self, spec):
        position = len(self.report['commands'])
        d.need(position < len(self.registered_plan), 'unregistered extra actor')
        d.same(canonical(spec), self.registered_plan[position], 'registered actor order/arguments changed')
        if spec['kind'] in ('native', 'build'):
            d.need(Path(spec['binary']) in self.owned, 'unregistered native output association')
            if spec['kind'] == 'native':
                d.same(spec['argv'][0], spec['binary'], 'native executable/output association changed')
            else:
                d.same(spec['argv'][-2:], ['-o', spec['binary']], 'build output association changed')

    def run_actor(self, spec):
        self.stage = spec['label']
        self.validate_actor(spec)
        self.guard('before:' + self.stage)
        if spec['kind'] == 'native':
            path = Path(spec['binary'])
            d.need(path in self.built and self.built[path]['completed_build'], 'native lacks completed build')
            d.same(identity(path), self.built[path]['identity'], 'owned native identity changed')
        if spec['kind'] == 'build':
            d.need(not Path(spec['binary']).exists() and not Path(spec['binary']).is_symlink(), 'stale build output')
        command = deepcopy(spec); command.update(outcome='attempted', validated=False)
        self.report['commands'].append(command); self.save()
        started = time.monotonic()
        try:
            done = self.process.run_process(spec['argv'], cwd=spec['cwd'], env=spec['environment'], timeout=spec['timeout'], binary=True)
        except BaseException as error:
            # Preserve the original failure before secondary capture/guard/cleanup.
            self.fail(error, 'process:' + self.stage)
            for stage, action in (
                ('streams', lambda: self.streams(command, getattr(error, 'stdout', b'') or b'', getattr(error, 'stderr', b'') or b'')),
                ('partial-output', lambda: self.capture_output(spec, None)),
                ('final-guard', lambda: self.guard('after-error:' + self.stage))):
                try:
                    action()
                except BaseException as secondary:
                    self.fail(secondary, stage + ':' + self.stage)
            command.update(outcome=type(error).__name__, elapsed=time.monotonic() - started)
            self.save()
            raise
        command.update(outcome='completed', returncode=done.returncode, elapsed=time.monotonic() - started)
        self.streams(command, done.stdout, done.stderr)
        self.capture_output(spec, done)
        self.save(); self.guard('after:' + self.stage)
        if spec['kind'] == 'denial':
            d.receive_denial(returncode=done.returncode, stdout=done.stdout, stderr=done.stderr,
                             entry=spec['argv'][2], declaring_provider=self.reader)
        else:
            d.need(type(done.returncode) is int and done.returncode == 0 and done.stderr == b'', 'process failure is not a modeled trap')
        return done

    def dispatch(self, spec, done, group):
        kind = spec['kind']
        if kind == 'check':
            d.need(done.stdout.startswith(b'checked '), 'actual Core admission missing')
        elif kind == 'snapshot':
            subject = Path(spec['subject'])
            sources = [[str(subject), regular(subject).decode()]]
            interface = self.provider_interface
            if group:
                sources.append([str(self.reader), regular(self.reader).decode()])
                interface = group['expected_interface']
            actual = d.receive_snapshot(done.stdout, returncode=done.returncode, stderr=done.stderr,
                entry=subject, sources=sources, interface=interface)
            self.keep(self.out / 'snapshots' / (spec['label'] + '.json'), canonical(actual), 'fresh-full-snapshot')
            if group:
                self.report['units'].append(dict(id=group['id'], style=group['style'], Core=str(group['core']), interface=actual['interface']))
        elif kind in ('Reference', 'native'):
            actual = self.receiver.receive(kind, spec['history'], stdout=done.stdout, stderr=done.stderr, returncode=done.returncode)
            self.report['observations'].append(dict(unit=group['id'], history=spec['history'], backend=kind,
                mode=spec.get('mode'), actual=actual, expected_packet_blob=d.OBSERVATIONS_BLOB))
        elif kind == 'export':
            d.validate_c_export(done.stdout)
            self.keep(group['C'], done.stdout, 'fresh-actual-C-export-with-declaring-provider-grant')
        elif kind == 'build':
            path = Path(spec['binary'])
            d.need(self.built[path]['completed_build'] is True, 'incomplete native build')
            with path.open('rb') as stream:
                d.same(stream.read(4), b'\x7fELF', 'new native output is not ELF')
        elif kind != 'denial':
            raise ValueError('unknown dispatch kind')
        self.report['commands'][-1]['validated'] = True
        self.save()

    def retire(self, path, label):
        if not path.exists() and not path.is_symlink():
            return
        d.need(path in self.owned and path in self.built, 'unregistered owned output')
        recorded = self.built[path]
        expected = {key: value for key, value in recorded.items() if key != 'completed_build'}
        d.same(facts(path), expected, 'owned output changed before retirement')
        d.need(path.stat().st_uid == os.getuid() and path.stat().st_nlink == 1, 'unsafe output ownership/link count')
        inspections = []
        for attempt in range(4):
            try:
                active = self.retirement.active_consumers(path, inspections)
                break
            except ValueError as error:
                if not str(error).startswith('cannot inspect same-UID process identity before output retirement: ') or attempt == 3:
                    raise
                self.report.setdefault('retirement_retries', []).append(dict(path=str(path), wait_ms=25, reason=str(error)))
                self.save(); time.sleep(0.025)
        d.same(active, [], 'active native consumer; retain output')
        d.same(facts(path), expected, 'output changed after consumer check')
        path.unlink()
        d.need(not path.exists() and not path.is_symlink(), 'owned output remains')
        self.report['cleanup'].append(dict(path=str(path), after=label, built=deepcopy(recorded), removed=True,
            absent=True, consumers=active, inspections=inspections,
            limit='Bounded same-UID executable/cmdline/status inspection after waited process-group completion; no whole-system/mapping authentication.'))
        self.save()

    def execute(self):
        lookup = {group['id']: group for group in self.groups}
        self.report['status'] = 'running-A-recovery-runtime'; self.save()
        for spec in self.plans:
            group = lookup.get(spec.get('group'))
            if group and '-Ref-' in spec['label']:
                self.prepare_projection(group, group['rows'][spec['row'] - 1])
            done = self.run_actor(spec)
            self.dispatch(spec, done, group)
            if spec['kind'] == 'native' and spec['row'] == len(group['rows']):
                self.retire(Path(spec['binary']), spec['label'])
        d.same([len(self.report['commands']), sum(row['validated'] for row in self.report['commands'])], [176, 176], 'incomplete176 commands')
        d.same({kind: sum(row['kind'] == kind for row in self.report['commands']) for kind in d.EXPECTED_COUNTS}, d.EXPECTED_COUNTS, 'actor-kind counts')
        d.same([sum(row['backend'] == kind for row in self.report['observations']) for kind in ('Reference', 'native')], [28, 56], 'complete fresh observations')
        d.same([len(self.report['units']), len(self.built), len(self.report['cleanup'])], [4, 8, 8], 'complete artifacts/builds/retirements')
        self.guard('final', discovery=True, full_tools=True)
        self.report.update(status='passed-finite-A-recovery-runtime', completed_actors=176, validated_actors=176,
            Reference=28, native=56, retired_outputs=8, remaining_outputs=[], current_tool_facts_final=deepcopy(self.tools_facts),
            reclaimed_allocated_bytes=sum(row['built']['allocated_bytes'] for row in self.report['cleanup']))
        self.save()

    def cleanup(self):
        for path in self.owned:
            if path.exists() or path.is_symlink():
                try:
                    self.retire(path, 'finally:' + self.stage)
                except BaseException as error:
                    self.fail(error, 'cleanup:' + str(path))
        if self.report['status'] != 'passed-finite-A-recovery-runtime':
            try:
                self.guard('failure-final', discovery=True, full_tools=True)
            except BaseException as error:
                self.fail(error, 'failure-final-guard')
        self.report['remaining_outputs'] = [str(path) for path in self.owned if path.exists() or path.is_symlink()]
        self.save()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--root', type=Path, required=True)
    parser.add_argument('--source-revision', required=True)
    parser.add_argument('--artifacts', type=Path, required=True)
    args = parser.parse_args()
    controller = Controller(args)
    try:
        controller.preflight(); controller.execute()
    except BaseException as error:
        controller.fail(error, controller.stage)
    finally:
        controller.cleanup()
    d.need(controller.report['status'] == 'passed-finite-A-recovery-runtime'
           and not controller.report['failures'] and not controller.report['remaining_outputs'], 'qualification failed; retain first report/streams')


if __name__ == '__main__':
    main()
