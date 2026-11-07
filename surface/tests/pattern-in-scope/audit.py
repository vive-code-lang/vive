"""Independent saved #316 reader. Never import/execute producer or compiler."""
import argparse
import ast
from collections import Counter
from copy import deepcopy
import hashlib
import json
import math
from pathlib import Path, PurePosixPath
import posixpath
import re
import stat
import subprocess
import sys

ROOT = next(p for p in Path(__file__).resolve().parents if (p / 'surface/AGENTS.md').is_file())
HERE = 'surface/tests/pattern-in-scope/'
LEGACY = 'surface/tests/pattern-scope-composition/replay.py'
BASE = '6e5e919bb606f3e077a5bf39064daff8a24f441d'
ADDITIONS = 'e7a1f0930b4b80114d247baf059f9fe0b2097466'
HELPER = 'ce8f679340fcfc4578ff39afe102248c9376bd9c'
APPROVAL = '82309b561a213af02744c0fa1cb379186d00dbb1'
INTAKE = '7b33caca835a4dd42c58e4c384dbdfc2f7f81222'
BUILD = 'fbc5e80fc795024f12d9307a948958c1de44eb11'
CORE_TREE = 'df85702d674e12560e51cd8d0bc0000deaf414a5'
ADAPTER = '5d082c9142a4f1dfafbf8233c9741bfcb844e050'
TRANSPORT = 'd9cefe1b98b08d908433bfe20e99a087be62404a'
OLD = 'surface/tests/resources/count-iteration/'
ADIR = 'surface/authoring/count-resource/'
HELPERS = [ADIR+'runtime.py', 'surface/tests/count-iteration/latch/runtime.py',
    'surface/tests/cross_layer/processes.py', OLD+'contract.py', OLD+'scopes/runtime_codecs.py',
    'surface/tests/context/focused-edits/runtime.py', OLD+'scopes/runtime_prerequisites.py',
    OLD+'scopes/transport/check.py']
CRITICAL = ['core/Vive','core/runtime','core/tools','core/FrontendMain.lean','core/NativeMain.lean',
    'core/HostOwnMain.lean','core/PackageMain.lean','core/Vive.lean','core/lakefile.toml',
    'core/lake-manifest.json','core/lean-toolchain','core/std/structural_keys.vive',
    'core/std/byte_scans.vive','core/std/byte_search.vive','core/std/word_byte_lanes.vive',
    'core/std/ieee_bits.vive','core/ViveKeySource.lean','core/ViveScanSources.lean']
MODES = [('O0',['-O0']), ('O2',['-O2'])]
_GIT = {}


def need(value, message):
    if not value: raise ValueError(message)


def same(a, b, message):
    def equal(x, y):
        if type(x) is not type(y): return False
        if isinstance(x, dict): return x.keys() == y.keys() and all(equal(x[k], y[k]) for k in x)
        if isinstance(x, (list, tuple)): return len(x) == len(y) and all(equal(v,w) for v,w in zip(x,y))
        return x == y
    need(equal(a,b), message)


def decode(raw, floats=False):
    def pairs(rows):
        result = {}
        for key,value in rows:
            need(key not in result, 'duplicate JSON key'); result[key] = value
        return result
    def bad(value): raise ValueError('unexpected JSON number: '+value)
    def fractional(value):
        number = float(value); need(floats and math.isfinite(number), 'unexpected fractional metadata'); return number
    return json.loads(raw, object_pairs_hook=pairs, parse_constant=bad, parse_float=fractional)


def canonical(value): return json.dumps(value, sort_keys=True, ensure_ascii=False, separators=(',',':'), allow_nan=False)
def blob(raw): return hashlib.sha1(b'blob '+str(len(raw)).encode()+b'\0'+raw).hexdigest()
def pin(value):
    need(type(value) is str and re.fullmatch('[0-9a-f]{40}', value), 'full immutable revision required'); return value


def git(*args):
    need(args and args[0] in ('show','rev-parse','ls-tree','diff'), 'only immutable Git data reads are permitted')
    if args not in _GIT:
        result = subprocess.run(['git',*args], cwd=ROOT, capture_output=True, timeout=60)
        need(result.returncode == 0 and not result.stderr, 'Git data read failed')
        _GIT[args] = result.stdout.decode('utf-8')
    return _GIT[args]


def frozen(revision, path): return git('show', pin(revision)+':'+path)


def groups(base, api, extra, extra_api):
    """Manual literals supply every answer; independently expand their cohorts."""
    same([row['id'].split('-')[0] for row in base['cases']], ['S%02d'%n for n in range(1,17)], 'base16 identities')
    same([shape['id'] for shape in extra['shapes']],
         ['err-tag','discard','local-result','bool-payload','different-errors','recover-after-close','prefix'], 'seven shape order')
    need(len(extra['cases']) == 20 and len({r['id'] for r in extra['cases']}) == 20, 'additive20 identities')
    apis = {row['shape']:row for row in extra_api['shapes']}
    need(len(apis) == len(extra_api['shapes']) == 7, 'duplicate/missing additive API')
    result = []
    for cohort, packet, forms in [('base',base,['pattern','match','helper']), ('additive',extra,['pattern','match'])]:
        for policy in ['keep','replace']:
            for form in forms:
                choices = ([dict(source=base['sources'][form][policy], entry=entry, shape=None)
                            for entry in dict.fromkeys(row['entry'] for row in base['cases'])] if cohort == 'base' else
                           [dict(source=s['sources'][policy][form], entry='run', shape=s['id']) for s in extra['shapes']])
                for choice in choices:
                    rows = []
                    for original in packet['cases']:
                        if original['entry'] != choice['entry'] or (cohort == 'additive' and original['shape'] != choice['shape']): continue
                        expected = original['expected'][policy]; native = expected['native']
                        need(type(original['inputs']) is list and len(original['inputs']) == 1 and
                             all(type(x) is int and 0 <= x < 2**64 for x in original['inputs']), 'manual input word')
                        rows.append(dict(id=cohort+'/'+original['id']+'/'+policy, classification=original['classification'],
                            inputs=deepcopy(original['inputs']), provider_kind='reader', provider=deepcopy(original['provider']),
                            result=deepcopy(expected['answer']), events=deepcopy(native['events']),
                            custody={k:native[k] for k in ('acquisitions','read_attempts','close_attempts','finalizations','live')},
                            literal_reference=deepcopy(expected['reference']), literal_native=deepcopy(native),
                            literal_native_arguments=deepcopy(original['native_arguments'])))
                    selected = api if cohort == 'base' else apis[choice['shape']]
                    result.append(dict(cohort=cohort, fixture_git=BASE if cohort == 'base' else ADDITIONS,
                        **choice, profile='reader', policy=policy, treatment=form, rows=rows,
                        check_literal=deepcopy(api['check_literals'][form] if cohort == 'base' else selected['check_literal']),
                        full_api=deepcopy(selected['full']), selected_api=deepcopy(selected['selected'][choice['entry']] if cohort == 'base' else selected['selected'])))
    same([len(result),len({g['source'] for g in result}),sum(len(g['rows']) for g in result)], [40,34,176], 'independent grouping')
    return result


def project(text, original, destination, provider, replacement):
    lines = text.splitlines(keepends=True); changes = []
    for index,line in enumerate(lines):
        words = line.strip().split()
        if not words or words[0] != 'import': continue
        need(len(words) == 2 and not words[1].startswith('/'), 'unreviewed import syntax')
        target = posixpath.normpath(posixpath.join(posixpath.dirname(original), words[1]))
        chosen = replacement if target == provider else target
        after = 'import '+posixpath.relpath(chosen, posixpath.dirname(destination))+'\n'
        changes.append(dict(line=index,before=line,after=after,target=target,chosen=chosen)); lines[index] = after
    need(sum(c['target'] == provider for c in changes) == 1, 'exact provider substitution missing')
    return ''.join(lines), changes


def tape(source, controls):
    """Independent raw input tape reconstruction; never compute a client answer."""
    signatures = dict(raw_open='in handle?:word data?:word ok handle data err data',
        raw_read='in handle:word data?:word ok handle data err handle data',
        raw_close='in handle:word data?:word ok data err data')
    attempt = cursor = 0; reads = []; states = [0]
    if not controls['open_refused']:
        for n in range(1,7):
            before = attempt*4+cursor
            if n == controls['read_error_at']: ok,value = False,controls['read_code']
            elif cursor == len(controls['bytes']): ok,value = False,0
            else: ok,value = True,controls['bytes'][cursor]; cursor += 1
            attempt = n; after = attempt*4+cursor; states.append(after)
            reads += [f'eq handle {before} else adapter_next_{n}',f'set handle {after}',f'set data {value}',
                      'return '+('ok' if ok else 'err'),f'adapter_next_{n}:']
    reads += ['fault']; closes = ['fault']
    if not controls['open_refused']:
        closes = []
        for n,state in enumerate(states): closes += [f'eq handle {state} -> adapter_close adapter_close_next_{n}',f'adapter_close_next_{n}:']
        closes += ['fault','adapter_close:','drop handle',f"set data {controls['close_code']}", 'return '+('err' if controls['close_refused'] else 'ok')]
    opened = [f"set data {controls['open_code']}",'return err'] if controls['open_refused'] else ['set handle 0','set data 0','return ok']
    for name,body in [('raw_open',opened),('raw_read',reads),('raw_close',closes)]:
        signature = signatures[name]
        old = f'private foreign trusted nounwind proc {name} c vloop_{name[4:]} {signature}\n'
        new = f'private proc {name} {signature}\n  '+'\n  '.join(body)+'\nend\n'
        need(source.count(old) == 1, 'raw leaf declaration not unique'); source = source.replace(old,new)
    return source


class Audit:
    def __init__(self, args):
        self.args = args; self.out = args.artifacts.absolute()
        need(self.out.resolve() == self.out and self.out.is_dir(), 'canonical complete restored root required')
        self.origin = str(args.origin_root); need(posixpath.normpath(self.origin) == self.origin and self.origin.startswith('/'), 'canonical original root basis')
        self.r = decode(self.read('report.json')); relative = self.r['artifacts_relative']
        need(type(relative) is str and relative.startswith('.local/object-model-research/') and
             posixpath.normpath(relative) == relative and '..' not in PurePosixPath(relative).parts, 'unsafe original run identity')
        self.original = self.origin+'/'+relative
        self.files = {row['path']:row for row in self.r['files']}; need(len(self.files) == len(self.r['files']), 'duplicate file ledger')
        self.visited = set(); self.streams = set(); self.commands = self.r['commands']; self.position = 0
        self.labels = []; self.observations = []; self.expected_cleanup = []; self.bindings = []
        self.allowed_git_queries = set()
        self.guards = [dict(phase='initial',untracked='full')]
        self.flags = ([] if args.source_optimize == 0 else ['-O' if args.source_optimize == 1 else '-OO'])+['-B']

    def norm(self, text): return str(text).replace(self.original,'$RUN_ROOT').replace(self.origin,'$VIVE_ROOT')
    def data_norm(self, value): return decode(self.norm(json.dumps(value,allow_nan=False)), floats=True)
    def read(self, relative):
        need(type(relative) is str and relative and not relative.startswith('/') and
             posixpath.normpath(relative) == relative and '..' not in PurePosixPath(relative).parts, 'unsafe saved member')
        path = self.out/relative; info = path.lstat()
        need(path.resolve() == path and stat.S_ISREG(info.st_mode), 'missing/nonregular/redirected saved member')
        return path.read_bytes()

    def artifact(self, path, expected=None, role=None):
        need(type(path) is str and path.startswith('$RUN_ROOT/'), 'no old-path artifact fallback')
        relative = path[len('$RUN_ROOT/'):]; raw = self.read(relative); self.visited.add(path)
        row = self.files.get(path); need(row is not None, 'artifact absent from ledger: '+path)
        same(row['mode'],'0644','retained artifact mode receipt')
        same(stat.S_IMODE((self.out/relative).lstat().st_mode),0o644,'restored retained mode')
        text = self.norm(raw.decode('utf-8')); same(text,row['text'],'retained full text differs')
        if expected is not None: same(text,expected,'independent artifact/projection differs: '+path)
        if role is not None: same(row['role'],role,'artifact role differs')
        return text

    def input(self, revision, path):
        self.allowed_git_queries.add(('show',revision+':'+path))
        text = frozen(revision,path)
        self.artifact('$RUN_ROOT/inputs/'+revision+'/'+path,self.norm(text),'Git-frozen-input')
        return text

    def bind(self, revision, path):
        self.allowed_git_queries.update({('show',revision+':'+path),('rev-parse',revision+':'+path)})
        text = frozen(revision,path)
        self.bindings.append(dict(path=path,revision=revision,blob=blob(text.encode()),text=self.norm(text)))

    def actor(self, label, argv, *, kind='success', timeout=180, native=False):
        need(self.position < len(self.commands), 'missing actor: '+label)
        row = self.commands[self.position]; self.position += 1; self.labels.append(label)
        same(set(row),{'label','argv','cwd','environment','timeout','outcome','validated','launcher_argv','returncode','stdout','stderr'},'complete command envelope')
        same({k:row[k] for k in ('label','argv','cwd','environment','timeout','outcome','validated','launcher_argv')},
             dict(label=label,argv=list(map(str,argv)),cwd='$VIVE_ROOT/core',environment=self.env,timeout=timeout,
                  outcome='completed',validated=True,launcher_argv=[self.tools['python'],*self.flags,'$VIVE_ROOT/'+LEGACY,'--_exec',*map(str,argv)]), 'actor identity/mode: '+label)
        sampling = 'source-boundary-sampled' if native else 'full'
        self.guards += [dict(phase='before:'+label,untracked=sampling),dict(phase='after:'+label,untracked=sampling)]
        values = []
        for channel in ('stdout','stderr'):
            metadata = row[channel]; path = '$RUN_ROOT/streams/'+label+'/'+channel+'.bin'
            same(metadata['path'],path,'stream association'); raw = self.read(path[len('$RUN_ROOT/'):]); self.streams.add(path)
            same([metadata['bytes'],metadata['blob']],[len(raw),blob(raw)],'complete raw stream digest: '+label)
            values.append(self.norm(raw.decode('utf-8')))
        stdout,stderr = values
        same(row['returncode'],2 if kind == 'refusal' else 1 if kind == 'denial' else 0,'actual recorded exit: '+label)
        if kind == 'success': same(stderr,'','unexpected process stderr: '+label)
        else: need(not stdout and bool(stderr),'refusal/denial stream framing')
        if kind == 'denial': need('requires host trust' in stderr,'wrong grant refusal cause')
        return stderr if kind == 'refusal' else stdout

    def check(self, path, label):
        value = self.actor(label,['$VIVE_ROOT/core/.lake/build/bin/vive','check',path])
        need(value.startswith('checked ') and value.endswith('\n'),'missing Core check status')

    def snapshot(self, path, label, closure):
        value = decode(self.actor(label,['$VIVE_ROOT/core/.lake/build/bin/declarations','--snapshot',path]))
        same(set(value),{'entry','interface','sources','version'},'snapshot envelope')
        same({k:value[k] for k in ('entry','sources','version')},dict(entry=path,sources=closure,version=1),'complete ordered source closure')
        same(decode(self.artifact('$RUN_ROOT/snapshots/'+label+'.json',role='full-actual-Core-snapshot')),value,'saved/raw snapshot mismatch')
        return value['interface']

    def source(self, action, path, label, *, entry=None, style=None, output=None, variant=False, refusal=False):
        p = self.providers['variant' if variant else 'reader']; evidence = '$RUN_ROOT/python-modes/'+label+'.json'
        argv = [self.tools['python'],*self.flags,'$VIVE_ROOT/'+LEGACY,'--_source',action,path,p['root'],p['snapshot'],
                '--expect-optimize',str(self.args.source_optimize),'--mode-evidence',evidence]
        if variant: argv.append('--variant')
        for flag,value in [('--entry',entry),('--style',style),('--output',output)]:
            if value is not None: argv += [flag,value]
        value = decode(self.actor(label,argv,kind='refusal' if refusal else 'success'))
        same(decode(self.artifact(evidence,role='actual-preimport-Source-Python-mode')),
             dict(optimization=self.args.source_optimize,expected=self.args.source_optimize,
                  interpreter=self.tools['python'],dont_write_bytecode=True,compiler_modules_loaded=[]),'actual Source preimport mode')
        return value

    def preflight(self):
        r = self.r; producer = pin(self.args.producer)
        fields = set('format status phase source_revision fixture_revision core_tools_built_from tools artifacts_relative commands '
            'git_commands guards files cleanup retirement_inspection_retries failures first_failure source_inputs source_objects '
            'observations APIs validated_stages tool_files remaining_outputs environment counts_executed guard_elision_claim limits '
            'provider_profiles units admissions planned fixture_pins source_python_optimization runtime_trust selected_environment '
            'Core_source_correspondence prerequisites completed_actors validated_actors'.split())
        if self.args.variant: fields.add('variant_import_projection')
        same(set(r),fields,'unknown/partial saved report envelope')
        same([r[k] for k in ('format','status','phase','source_revision','fixture_revision','core_tools_built_from')],
             ['pattern-in-scope-replay/1','passed-pattern-in-scope-replay','pattern-in-scope',producer,BASE,BUILD], 'completed source/build identity')
        same([r[k] for k in ('first_failure','failures','remaining_outputs','counts_executed','guard_elision_claim')],
             [None,[],[],True,False], 'failure/unexecuted/authority state')
        same(r['fixture_pins'],dict(base=BASE,additions=ADDITIONS),'manual packet pins')
        same(r['source_python_optimization'],self.args.source_optimize,'selected actual Source mode')
        for key in ('limits','runtime_trust'):
            values = [node.value.value for node in ast.walk(ast.parse(frozen(producer,HERE+'replay.py')))
                      if isinstance(node,ast.keyword) and node.arg == key and isinstance(node.value,ast.Constant) and type(node.value.value) is str]
            need(len(values) == 1,'ambiguous frozen descriptive boundary')
            same(r[key],self.norm(values[0]),'saved boundary text differs from its producing source')
        same([r['source_objects'],r['APIs'],r['validated_stages']],[{},[],[]],'unexpected inherited metadata')
        same(r['environment'],dict(ASAN_OPTIONS='detect_leaks=1:halt_on_error=1:abort_on_error=1',
             UBSAN_OPTIONS='halt_on_error=1:print_stacktrace=1'),'inherited configuration metadata; not sanitizer evidence')
        self.approved = decode(frozen(APPROVAL,HERE+'build-approval.json'))['build']
        same([self.approved['revision'],self.approved['core_tree']],[BUILD,CORE_TREE],'fixed Root build authority')
        self.review = decode(frozen(INTAKE,HERE+'core-intake.json'))
        same([self.review[k] for k in ('schema','status','actual_build_revision','actual_build_approval_git','actual_build_core_tree','changed_paths')],
             ['pattern-in-scope-Core-source-correspondence/1','Root-approved-exact-fresh-build',BUILD,APPROVAL,CORE_TREE,[]], 'fixed Root intake identity')
        same(r['Core_source_correspondence'],self.data_norm(self.review),'offered Root review differs from fixed Git bytes')
        for revision in (producer,BUILD):
            self.allowed_git_queries.add(('rev-parse',revision+':core'))
            same(git('rev-parse',revision+':core').strip(),CORE_TREE,'exact producer/build Core tree')
        self.allowed_git_queries.add(('diff','--name-only','--no-renames',BUILD,producer,'--','core'))
        same(git('diff','--name-only','--no-renames',BUILD,producer,'--','core').splitlines(),[],'unexpected post-build Core delta')
        for revision,path in [(APPROVAL,HERE+'build-approval.json'),(INTAKE,HERE+'core-intake.json')]: self.input(revision,path)
        self.artifact('$RUN_ROOT/actual-build.json',role='fixed-approved-actual-build')
        raw = self.read('actual-build.json')
        same(blob(raw),self.approved['report_blob'],'fixed observed actual build report')
        same(self.approved['report_blob'],self.review['build_report_blob'],'A/B build association')
        build = decode(raw,True)
        same([build[k] for k in ('schema','revision','core_tree','status','exit_code','first_failure','admission_approval','theorem_audit')],
             ['Vive-actual-Core-build/1',BUILD,CORE_TREE,'passed',0,None,False,'not-run'],'actual build/audit boundary')
        for key in ('command','environment','tool_artifacts'): same(build[key],self.approved[key],'fixed build '+key)
        same([row['path'] for row in build['critical_inputs']],CRITICAL,'critical18 order')
        for row in build['critical_inputs']:
            self.allowed_git_queries.add(('ls-tree',BUILD,'--',row['path']))
            header,path = git('ls-tree',BUILD,'--',row['path']).strip().split('\t'); mode,kind,obj = header.split()
            same([row[k] for k in ('path','mode','kind','object')],[path,mode,kind,obj],'critical Git record')
            if kind == 'blob': same([row['file']['path'],row['file']['blob']],[self.origin+'/'+path,obj],'critical file record')
        same(build['tracked_core_inputs'],git('ls-tree','-r',BUILD,'--','core').splitlines(),'complete Core object/mode ledger')
        same(build['source_paths'],git('ls-tree','-r','--name-only',BUILD,'--','core').splitlines(),'complete Core path ledger')
        self.allowed_git_queries.update({('ls-tree','-r',BUILD,'--','core'),('ls-tree','-r','--name-only',BUILD,'--','core')})
        same(self.review['tool_artifacts'],[dict(path='core/.lake/build/bin/'+name,bytes=row['bytes'],blob=row['blob'])
             for name,row in zip(('vive','declarations','nativeC'),self.approved['tool_artifacts'])],'A/B portable artifact association')
        need(len(build['commands']) == 1,'actual build actor count')
        command = build['commands'][0]
        same([command[k] for k in ('launched','completed','outcome','returncode','argv','cwd')],
             [True,True,'completed',0,self.approved['command'],self.approved['cwd']],'actual build command completion')
        self.tools = dict(python=self.norm(self.args.python_tool),lake=self.norm(self.approved['command'][0]),
                          lean=self.norm(posixpath.dirname(self.approved['command'][0])+'/lean'),cc=self.args.cc_tool)
        same(r['tools'],self.tools,'Root-selected tool paths')
        same(self.norm(build['command'][0]),self.tools['lake'],'Lake authority path')
        same(build['command'][1:],['build','Vive','vive','declarations','nativeC'],'exact ordered build targets')
        same([self.norm(self.approved['cwd']),self.norm(build['target_directory'])],
             ['$VIVE_ROOT/core','$VIVE_ROOT/core/.lake/build'],'build roots')
        same(set(r['tool_files']),(set(self.tools.values())|{'$VIVE_ROOT/core/.lake/build/bin/'+n for n in ('vive','declarations','nativeC')}),'historical tool inventory')
        for values in r['tool_files'].values():
            need(type(values) is list and len(values) == 5 and all(type(n) is int and n >= 0 for n in values) and values[-1] & 0o111,'historical tool stat shape/types')
        for name,record in zip(('vive','declarations','nativeC'),self.approved['tool_artifacts']):
            s = record['identity']; same(r['tool_files']['$VIVE_ROOT/core/.lake/build/bin/'+name],
                [s[0],s[1],s[2],s[3],stat.S_IMODE(s[5])],'historical actual Core tool stat association')
        self.env = r['selected_environment']
        need(set(self.env) <= {'PATH','HOME','LANG','LD_LIBRARY_PATH','TMPDIR','LC_ALL','TZ','PYTHONDONTWRITEBYTECODE','LEAN_NUM_THREADS'} and
             all(type(value) is str for value in self.env.values()), 'unexpected actor environment')
        same({key:self.env[key] for key in ('PATH','LC_ALL','TZ','PYTHONDONTWRITEBYTECODE','LEAN_NUM_THREADS')},
             dict(PATH=posixpath.dirname(self.tools['lake'])+':/usr/sbin:/usr/bin:/bin',LC_ALL='C.UTF-8',TZ='UTC',PYTHONDONTWRITEBYTECODE='1',LEAN_NUM_THREADS='1'),'selected finite environment')
        for path in [*HELPERS,LEGACY,OLD+'runtime.py',ADIR+'adapters.py',OLD+'reference.py','surface/tests/results/Reference.lean']:
            self.bind(HELPER,path); self.bind(producer,path)
        for path in (HERE+'replay.py',HERE+'packet.py'): self.bind(producer,path)
        data = {}
        for revision,relative in [(BASE,'cases.json'),(BASE,'api.json'),(ADDITIONS,'additions/cases.json'),
                                  (ADDITIONS,'additions/api.json'),(BASE,'refusals.json'),(ADDITIONS,'additions/admission.json')]:
            self.bind(revision,HERE+relative); data[relative] = decode(self.input(revision,HERE+relative))
        self.groups = groups(data['cases.json'],data['api.json'],data['additions/cases.json'],data['additions/api.json'])
        ordinary = data['refusals.json']['cases']
        same([c['id'].split('-')[0] for c in ordinary],['R%02d'%n for n in range(1,11)],'R01-R10 inventory')
        self.refusals = [dict(c,profile=c.get('provider','reader'),fixture_git=BASE) for c in ordinary
                         if self.args.variant or c['id'] != 'R07-real-VariantCall']
        for c in data['additions/admission.json']['cases']:
            for policy in ('keep','replace'):
                self.refusals.append(dict(id=c['id']+'-'+policy,source=c['sources'][policy],expected=c['expected'],profile='reader',fixture_git=ADDITIONS))
        need(len(self.refusals) == (16 if self.args.variant else 15),'refusal inventory')
        for group in self.groups: self.bind(group['fixture_git'],HERE+group['source'])
        for row in self.refusals: self.bind(row['fixture_git'],HERE+row['source'])
        for path in (ADIR+'adapters.py',OLD+'reference.py'):
            self.artifact('$RUN_ROOT/adapter-tree/'+path,self.norm(self.input(ADAPTER,path)),'qualified-raw-leaf-helper')
        for path in (ADIR+'observer.c',OLD+'observer.c'):
            self.artifact('$RUN_ROOT/observer-tree/'+path,self.norm(self.input(ADAPTER,path)),'qualified-physical-FILE-observer')
        self.artifact('$RUN_ROOT/transport/result.c',self.norm(self.input(TRANSPORT,OLD+'scopes/transport/result.c')),'typed-Result2-transport')
        for name,expected in [('reader','7e6f2b98b099dfd50b73e3fd4e8b9c6ec6b45669'),('transport','d39e08c1e746bd6e37398e13503ea8e2f7b9c302')]:
            self.artifact('$RUN_ROOT/prerequisites/'+name+'.json',role='fixed-historical-prerequisite')
            same(blob(self.read('prerequisites/'+name+'.json')),expected,'fixed historical prerequisite bytes')
        same(r['prerequisites'],dict(reader='pure-recount-historical5d',Result2='pure-recount-historicald9',historical_tools='record-only'),'prerequisite authority boundary')
        self.providers = {}
        for name in ['reader']+(['variant'] if self.args.variant else []): self.provider(name)
        same(set(r['provider_profiles']),set(self.providers),'provider cohort')
        self.reader = self.providers['reader']['root']
        self.admissions = []

    def provider(self, name):
        offered = self.review['provider_profiles'][name]; closure = []; tree = '$RUN_ROOT/provider-tree/'
        for row in offered['closure']:
            if row['kind'] == 'import-only-materialization':
                template = self.input(row['source_git'],row['template_path'])
                same(blob(template.encode()),row['template_blob'],'fixed variant template')
                need(template.count('@QUALIFIED_VARIANT_PROVIDER@') == 1,'unique import-only template token')
                same(template.replace('@QUALIFIED_VARIANT_PROVIDER@',row['qualified_relative_import']),row['qualified_text'],'historical template qualification')
                path = tree+row['path']; target = tree+row['target_repository_path']
                replacement = posixpath.relpath(target,posixpath.dirname(path)); text = template.replace('@QUALIFIED_VARIANT_PROVIDER@',replacement)
                same(self.r['variant_import_projection'],dict(template=row['template_path'],replacement=replacement,
                     bytes=len(text.encode()),blob=blob(text.encode())),'sole import-token relocation')
            else:
                self.bind(row['source_git'],row['path']); text = self.input(row['source_git'],row['path'])
                same([len(text.encode()),blob(text.encode())],[row['bytes'],row['blob']],'approved provider source')
                self.allowed_git_queries.add(('ls-tree',row['source_git'],'--',row['path']))
                same(git('ls-tree',row['source_git'],'--',row['path']).split()[0],row['mode'],'provider mode')
                path = tree+row['path']
            self.artifact(path,self.norm(text),'complete-approved-provider-member'); closure.append([path,self.norm(text)])
        same(len(closure),offered['source_count'],'complete provider source count')
        root = tree+offered['root']['path']; same(closure[0][0],root,'provider entry closure order')
        self.check(root,'provider-'+name+'-check')
        interface = self.snapshot(root,'provider-'+name+'-snapshot',closure)
        wire = (canonical(interface)+'\n').encode()
        same([len(wire),blob(wire),hashlib.sha256(wire).hexdigest()],
             [offered['interface'][k] for k in ('bytes','blob','sha256')],'complete Root-approved provider interface')
        self.providers[name] = dict(root=root,closure=closure,interface=interface,snapshot='$RUN_ROOT/snapshots/provider-'+name+'-snapshot.json')
        same(self.r['provider_profiles'][name],dict(root=root,sources=closure,interface=interface),'provider descriptor preservation')

    def admission_run(self):
        for row in self.refusals:
            variant = row['profile'] == 'variant'; label = 'admission-'+row['id']
            value = self.source('check','$VIVE_ROOT/'+HERE+row['source'],label,variant=variant,refusal=True)
            same(set(value),{'status','diagnostic','token_text'}|({'actual_VariantCall_before_check'} if variant else set()),'refusal complete envelope')
            same(value['status'],'rejected','refusal status')
            diagnostic = value['diagnostic']
            same(set(diagnostic),{'code','message','line','column','source'},'complete Diagnostic.record')
            need(type(diagnostic['message']) is str and diagnostic['message'] and
                 type(diagnostic['line']) is int and type(diagnostic['column']) is int and
                 diagnostic['line'] > 0 and diagnostic['column'] > 0,'diagnostic types')
            same(diagnostic['source'],posixpath.basename(row['source']),'diagnostic source association')
            lines = frozen(row['fixture_git'],HERE+row['source']).splitlines()
            need(diagnostic['line'] <= len(lines) and type(value['token_text']) is str and value['token_text'] and
                 lines[diagnostic['line']-1][diagnostic['column']-1:].startswith(value['token_text']),'authored diagnostic span')
            for key,expected in row['expected'].items():
                if key != 'admission': same(value['token_text'] if key == 'token_text' else diagnostic[key],expected,'frozen refusal cause/anchor')
            if variant:
                same(value['actual_VariantCall_before_check'],dict(procedure='replace_key',inputs=['resident','candidate'],
                     formals=['resident','candidate','choice'],result='choice',storage='BTreeSetReplace<word>',copyable=True,
                     alternatives=[['Inserted',[]],['Displaced',['Key']],['Refused',['Key']]]),'genuine matched VariantCall')
                same(value['token_text'],'Displaced','genuine VariantCall pattern'); need('variant-backed' in diagnostic['message'],'VariantCall causal diagnostic')
            self.admissions.append(dict(case=row['id'],actual=value))
        same(self.r['admissions'],self.admissions,'complete admission observation ledger')

    def product(self, interface, style):
        same(set(interface),{'nominals','procedures'},'complete product interface fields')
        provider = self.providers['reader']['interface']
        same(interface['nominals'],provider['nominals'],'opaque owner metadata')
        same([p for p in interface['procedures'] if p['name'] != 'surface_export'],provider['procedures'],'complete imported declaration metadata')
        entries = [p for p in interface['procedures'] if p['name'] == 'surface_export']; need(len(entries) == 1,'unique callable')
        entry = entries[0]; same(set(entry),{'name','params','keyParams','orderParams','formals'},'callable metadata')
        same([entry[k] for k in ('params','keyParams','orderParams')],[[],[],[]],'nongeneric callable')
        same([{k:f[k] for k in ('ty','entry','ok','err')} for f in entry['formals']],
             [dict(ty=dict(kind='word'),entry=True,ok=True,err=True)]+
             [dict(ty=dict(kind='word'),entry=False,ok=True,err=False)]*2,'exact1-word/Result2 occupancy')
        for index,formal in enumerate(entry['formals']):
            need({'name','ty','entry','ok','err','loanFrom'} <= set(formal) <= {'name','ty','entry','ok','err','loanFrom','valueInput'},'formal fields')
            need(formal['loanFrom'] is None and type(formal['name']) is str and formal['name'],'formal dependencies/name')
            need(formal.get('valueInput') is True if index == 0 and style == 'inline' else
                 formal.get('valueInput') is None or formal.get('valueInput') is False,'style-aware val input')
        need(len({f['name'] for f in entry['formals']}) == 3,'aliased callable formals')

    def mapping(self, core, source, source_path):
        value = decode(self.artifact(core[:-5]+'.map.json',role='complete-fresh-Source-map'))
        same(set(value),{'mappings'},'map envelope'); need(type(value['mappings']) is list and value['mappings'],'empty map')
        core_lines,source_lines = self.files[core]['text'].splitlines(),source.splitlines()
        numbers = []
        for row in value['mappings']:
            need({'core_line','line','column'} <= set(row) <= {'core_line','line','column','source'},'map row metadata')
            need(all(type(row[k]) is int for k in ('core_line','line','column')) and
                 1 <= row['core_line'] <= len(core_lines) and 1 <= row['line'] <= len(source_lines) and
                 1 <= row['column'] <= len(source_lines[row['line']-1])+1,'map coordinate bounds')
            if 'source' in row: same(row['source'],posixpath.basename(source_path),'map authored source association')
            numbers.append(row['core_line'])
        need(len(set(numbers)) == len(numbers),'duplicate mapped Core line')

    def reference(self, unit, row, number, core, directory):
        prefix = unit+'-Reference-'+str(number); directory += '/Reference/'+str(number)
        scripted = directory+'/reader.vive'; original = self.files[self.reader]['text']
        self.artifact(scripted,tape(original,row['provider']),'raw-leaf-only-script')
        self.check(scripted,prefix+'-reader-check')
        projected = directory+'/client.vive'
        text,changes = project(self.files[core]['text'],core,projected,self.reader,scripted)
        self.artifact(projected,text,'fresh-product-import-only-Reference-projection')
        same(decode(self.artifact(directory+'/client-projection.json',role='reversible-client-import-projection')),changes,'reversible import-only projection')
        self.check(projected,prefix+'-client-check')
        observed = [decode(line) for line in self.actor(prefix,[self.tools['lake'],'env',self.tools['lean'],'--run',
            '$VIVE_ROOT/surface/tests/results/Reference.lean',projected,'surface_export',','.join(map(str,row['inputs']))],timeout=300).splitlines()]
        same(observed,[row['literal_reference']],'independent full Reference literal/Err0/SourceTrap/CoreFault')
        self.observations.append(dict(backend='Reference',unit=unit,history=row['id'],actual=observed))

    def runtime_run(self):
        seen = set(); units = []; offered_units = self.r['units']
        for number,group in enumerate(self.groups,1):
            source = '$VIVE_ROOT/'+HERE+group['source']; source_text = frozen(group['fixture_git'],HERE+group['source'])
            if source not in seen:
                value = self.source('check',source,'source-'+str(number)+'-check')
                same(value,{**group['check_literal'],'ownership_validated':True,'experimental_word_outcomes':False},'full Source check')
                same(self.source('api',source,'source-'+str(number)+'-full-api'),group['full_api'],'independent full API')
                seen.add(source)
            same(self.source('api',source,'source-'+str(number)+'-selected-api',entry=group['entry']),group['selected_api'],'independent selected API')
            for style in ('inline','shared'):
                label = 'unit-%02d-%s'%(number,style); directory = '$RUN_ROOT/'+label; core = directory+'/client.vive'
                same(self.source('emit',source,label+'-emit',entry=group['entry'],style=style,output=core),
                     dict(status='emitted',core_admission='not-run',experimental_word_outcomes=False),'emission envelope')
                self.artifact(core,role='fresh-Source-Core'); self.mapping(core,source_text,group['source']); self.check(core,label+'-check')
                interface = self.snapshot(core,label+'-snapshot',[[core,self.files[core]['text']],*self.providers['reader']['closure']])
                self.product(interface,style)
                need(len(units) < len(offered_units),'missing unit')
                unit = offered_units[len(units)]
                expected = dict(id=label,source=group['source'],profile='reader',entry=group['entry'],policy=group['policy'],
                    treatment=group['treatment'],cohort=group['cohort'],style=style,core=core,rows=group['rows'])
                same({k:v for k,v in unit.items() if k != 'native_ELFs'},expected,'independent complete unit/history identity')
                for index,row in enumerate(group['rows'],1): self.reference(label,row,index,core,directory)
                export = ['$VIVE_ROOT/core/.lake/build/bin/nativeC','export',core,'surface_export','vive_r2_entry']
                for suffix,grant in [('missing',None),('Source',source),('importing',core)]:
                    self.actor(label+'-denial-'+suffix,export+([] if grant is None else ['--trust-foreign-module',grant]),kind='denial')
                c = self.actor(label+'-export',export+['--trust-foreign-module',self.reader])
                signatures = re.findall(r'\bbool\s+vive_r2_entry\s*\(([^()]*)\)\s*\{',c)
                need(len(signatures) == 1,'unique C entry definition'); params = signatures[0].split(',')
                need(len(params) == 3,'C Result2 physical arity')
                for index,value in enumerate(params):
                    value = re.sub(r'\b(?:restrict|__restrict|__restrict__)\b','',value).strip()
                    need(re.fullmatch(r'uint64_t\s+\w+' if index == 0 else r'uint64_t\s*\*\s*\w+',value),'C physical parameter type')
                self.artifact(directory+'/generated.c',c,'actual-complete-typed-Result2-C')
                need(len(unit['native_ELFs']) == 2,'completed native output inventory')
                for mode_index,(mode,flags) in enumerate(MODES):
                    binary = directory+'/native-'+mode
                    argv = [self.tools['cc'],'-std=c11',*flags,'-Werror=implicit-function-declaration','-Werror=incompatible-pointer-types',
                        '-DVIVE_OBSERVER_REPORT','-DVIVE_R2_INPUT_WORDS=1','-I','$VIVE_ROOT/core/runtime',directory+'/generated.c',
                        '$RUN_ROOT/transport/result.c','$RUN_ROOT/observer-tree/'+ADIR+'observer.c','-o',binary]
                    same(self.actor(label+'-'+mode+'-build',argv,timeout=300),'','native compiler stdout')
                    elf = unit['native_ELFs'][mode_index]; same(set(elf),{'path','bytes','blob','identity'},'completed ELF record')
                    same(elf['path'],binary,'completed ELF association'); need(type(elf['bytes']) is int and elf['bytes'] > 0,'ELF byte count')
                    pin(elf['blob']); info = elf['identity']
                    need(type(info) is list and len(info) == 6 and all(type(n) is int for n in info) and
                         info[2] == elf['bytes'] and stat.S_ISREG(info[5]) and info[5] & 0o111,'historical completed ELF stat')
                    for index,row in enumerate(group['rows'],1):
                        actual = decode(self.actor(label+'-'+mode+'-'+str(index),[binary,*map(str,row['literal_native_arguments'])],timeout=30,native=True))
                        same(actual,row['literal_native'],'independent full physical/FILE/events/custody/Result2/sentinels')
                        self.observations.append(dict(backend='native',unit=label,mode=mode,history=row['id'],actual=actual))
                    self.expected_cleanup.append((binary,label+'-'+mode+'-'+str(len(group['rows'])),elf))
                units.append(expected)
        same(len(offered_units),len(units),'extra/missing units')

    def finish(self):
        for name,p in self.providers.items():
            self.check(p['root'],'provider-'+name+'-final-check')
            same(self.snapshot(p['root'],'provider-'+name+'-final-snapshot',p['closure']),p['interface'],'final complete provider freshness')
        count = 2612 if self.args.variant else 2607
        same([self.position,len(self.commands)],[count,count],'exact complete actor plan')
        same([sum(row['backend'] == name for row in self.observations) for name in ('Reference','native')],[352,704],'manual observation matrix')
        same(self.r['observations'],self.observations,'ordered complete observed record association')
        same(self.r['planned'],dict(target_actors=count,Sources=34,units=80,Reference=352,native=704,owned_ELFs=160,
             full_APIs=34,selected_APIs=40,grant_refusals=240,variant_refusal=self.args.variant),'independently reconstructed plan')
        same([self.r['completed_actors'],self.r['validated_actors']],[count,count],'reported completion counts')
        same(decode(self.artifact('$RUN_ROOT/plan.json',role='pretarget-exact-actor-labels')),self.labels,'saved preregistered plan')
        same(self.r['source_inputs'],self.bindings,'complete immutable source/helper bindings')
        same(len(self.r['cleanup']),160,'exact retirement rows')
        for row,(path,after,elf) in zip(self.r['cleanup'],self.expected_cleanup):
            same({k:row[k] for k in ('path','after','consumers','removed','absent','bytes')},
                 dict(path=path,after=after,consumers=[],removed=True,absent=True,bytes=elf['bytes']),'saved output retirement association')
            need(type(row['allocated_bytes']) is int and row['allocated_bytes'] >= 0 and row['allocated_bytes']%512 == 0,'allocated-byte record')
            for inspection in row['process_inspections']:
                same(set(inspection),{'pid','identity','matched'},'saved retirement inspection shape')
                need(type(inspection['pid']) is int and inspection['pid'] > 0 and inspection['identity'] == 'cmdline-fallback' and
                     inspection['matched'] is False,'saved retirement inspection result')
            physical = self.out/path[len('$RUN_ROOT/'):]
            need(not physical.exists() and not physical.is_symlink(),'retired executable present in selected evidence')
        for retry in self.r['retirement_inspection_retries']:
            need(retry['path'] in {p for p,_,_ in self.expected_cleanup} and type(retry['attempt']) is int and
                 1 <= retry['attempt'] <= 3 and retry['wait_ms'] == 25 and type(retry['reason']) is str and
                 retry['reason'].startswith('cannot inspect same-UID process identity before output retirement: '),'saved retirement retry')
        self.guards.append(dict(phase='final',untracked='full')); same(self.r['guards'],self.guards,'complete guard sampling order')
        counted = Counter()
        for row in self.r['git_commands']:
            args = row['argv'][1:]; need(row['argv'][0] == 'git','recorded Git command')
            key = tuple(args); counted[key] += 1
            if key == ('rev-parse','HEAD'): expected = self.args.producer+'\n'
            elif args[0] == 'status':
                need(args in (['status','--porcelain','--untracked-files=normal'],['status','--porcelain','--untracked-files=no']),'unreviewed status guard')
                expected = ''
            else:
                need(key in self.allowed_git_queries,'unregistered saved Git data query; never execute offered flags')
                expected = self.norm(git(*args))
            same(row,dict(argv=['git',*args],cwd='$VIVE_ROOT',timeout=30,outcome='completed',returncode=0,stdout=expected,stderr=''),'saved raw Git/source provenance')
        same(counted[('rev-parse','HEAD')],len(self.guards),'missing source HEAD guards')
        for suffix,sampling in [('no','source-boundary-sampled'),('normal','full')]:
            same(counted[('status','--porcelain','--untracked-files='+suffix)],sum(g['untracked'] == sampling for g in self.guards),'missing source cleanliness guards')
        same(set(self.files),self.visited,'uninspected/missing retained artifacts')
        actual = set()
        for path in self.out.rglob('*'):
            need(not path.is_symlink(),'symlink in selected restored tree')
            if path.is_file(): actual.add('$RUN_ROOT/'+path.relative_to(self.out).as_posix())
        same(actual,self.visited|self.streams|{'$RUN_ROOT/report.json'},'complete physical retained/stream inventory')
        return dict(status='passed-independent-saved-pattern-in-scope',producer=self.args.producer,
            actors=count,units=80,Reference=352,native=704,retirements=160,files=len(actual),
            allocated_bytes_recorded=sum(row['allocated_bytes'] for row in self.r['cleanup']),
            actual_Source_optimization=self.args.source_optimize,reader_optimization=sys.flags.optimize,
            limits='Saved consistency against fixed manual literals and Root Git approvals only. No producer/compiler execution, '
                   'current historical-inode assertion, execution authentication, native theorem or new admission authority.')


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--artifacts',required=True,type=Path)
    parser.add_argument('--producer',required=True,type=pin)
    parser.add_argument('--origin-root',type=Path,default=Path('/home/shahzad/~~/vive'))
    parser.add_argument('--source-optimize',required=True,type=int,choices=(0,1,2))
    parser.add_argument('--variant',required=True,choices=('true','false'))
    parser.add_argument('--python-tool',required=True)
    parser.add_argument('--cc-tool',default='/usr/sbin/clang')
    args = parser.parse_args(); args.variant = args.variant == 'true'
    auditor = Audit(args); auditor.preflight(); auditor.admission_run(); auditor.runtime_run()
    print(json.dumps(auditor.finish(),sort_keys=True)); return 0


if __name__ == '__main__':
    raise SystemExit(main())
