#!/usr/bin/env python3
"""Finite pattern-helper/scope replay. No Core rebuild, historical setup or oracle execution.

The internal --_source process is an explicitly selected qualification profile;
WordGroup opt-in is never inferred from the presence of a scope marker.

After Root reviews/commits this receiver, from the repository root:
  python3 -B surface/tests/pattern-scope-composition/replay.py \
    --source-revision PRODUCER --lake /absolute/path/to/lake \
    --build-report /absolute/path/to/core-refresh-post-deque-01/build.json \
    --reader-report /absolute/path/to/count-resource-adapter-runtime-02/report.json \
    --transport-report /absolute/path/to/r2-transport-01/report.json \
    --core-review-git ROOT_SELECTED_REFRESH_INTAKE_COMMIT \
    --core-review-blob 498e9b1dabf106160c66681662f30f1be030364e \
    --artifacts "$PWD/.local/object-model-research/pattern-scope-replay-normal-01"
Repeat with python3 -O -B and a different fresh artifacts directory. This receiver
uses the shared native Surface frontend with separately supplied checked Core
interfaces; the actor does not exercise public CLI/editor
revision semantics. Admission-only budget rows do not instrument clone allocation.
The selected incremental build completed at 5d8 with unchanged installed ELF
bytes and identities. Historical normal02 uses its original 7c/ab2/e4 profile.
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

sys.dont_write_bytecode = True
ROOT = next(p for p in Path(__file__).resolve().parents if (p/'surface/AGENTS.md').is_file())
HERE = 'surface/tests/pattern-scope-composition/'
FIXTURE = 'bae5e3e6db2268b8f00e66564a53c9bc45af5815'
BUILD = '5d8dd9d14ad0ee5f5df065f4926bcf4e2762dce5'
BUILD_TREE = 'f98cf8aa54e78a6624b172588fe17af15c31c8b1'
BUILD_APPROVAL = '5266bb8dd8a96a1c3121dc137229376d2226d1d1'
BUILD_APPROVAL_PATH = HERE+'refresh-build-approval.json'
CORE_REVIEW_PATH = HERE+'core-intake-refresh.json'
CORE_REVIEW_BLOB = '498e9b1dabf106160c66681662f30f1be030364e'
ADAPTER = '5d082c9142a4f1dfafbf8233c9741bfcb844e050'
TRANSPORT = 'd9cefe1b98b08d908433bfe20e99a087be62404a'
ADIR = 'surface/authoring/count-resource/'
OLD = 'surface/tests/resources/count-iteration/'
SCOPES = OLD+'scopes/'
HELPERS = dict(positive=ADIR+'runtime.py', latch='surface/tests/count-iteration/latch/runtime.py',
    process='surface/tests/cross_layer/processes.py', abi=OLD+'contract.py',
    codec=SCOPES+'runtime_codecs.py', focus='surface/tests/context/focused-edits/runtime.py',
    prerequisites=SCOPES+'runtime_prerequisites.py',transport_gate=SCOPES+'transport/check.py')
MODES = {'O0':['-O0'], 'O2':['-O2']}


def need(value, message):
    if not value: raise ValueError(message)


def blob(raw):
    return hashlib.sha1(b'blob '+str(len(raw)).encode()+b'\0'+raw).hexdigest()


def same(a, b, message):
    need(json.dumps(a, sort_keys=True, allow_nan=False) ==
         json.dumps(b, sort_keys=True, allow_nan=False), message)


def python_flags():
    """Interpreter flags are per process; execv does not inherit -O."""
    need(sys.flags.optimize in (0, 1, 2), 'unsupported Python optimization level')
    return ([] if sys.flags.optimize == 0 else ['-O' if sys.flags.optimize == 1 else '-OO']) + ['-B']


def source_actor(argv):
    """Fresh ordinary graph + actual complete interface, with no target execution."""
    p = argparse.ArgumentParser(); p.add_argument('action', choices=('check','api','emit'))
    p.add_argument('source', type=Path); p.add_argument('provider', type=Path)
    p.add_argument('snapshot', type=Path); p.add_argument('--word', action='store_true')
    p.add_argument('--variant', action='store_true'); p.add_argument('--entry')
    p.add_argument('--style', choices=('inline','shared')); p.add_argument('--output', type=Path)
    p.add_argument('--expect-optimize', type=int, choices=(0,1,2), required=True)
    p.add_argument('--mode-evidence', type=Path, required=True)
    a = p.parse_args(argv)
    mode = dict(optimization=sys.flags.optimize, expected=a.expect_optimize,
                interpreter=sys.executable, dont_write_bytecode=sys.dont_write_bytecode,
                compiler_modules_loaded=sorted(n for n in sys.modules if n.startswith('surface.compiler')))
    a.mode_evidence.parent.mkdir(parents=True, exist_ok=True)
    with a.mode_evidence.open('x') as stream:
        stream.write(json.dumps(mode, sort_keys=True) + '\n')
    a.mode_evidence.chmod(0o644)
    need(mode['optimization'] == mode['expected'], 'Source interpreter optimization differs from request')
    need(mode['compiler_modules_loaded'] == [], 'Source compiler imported before mode admission')
    sys.path.insert(0, str(ROOT))
    from surface.tests.native import Diagnostic, Provider, export, load, request
    from surface.tests.component.pattern_scope_support import token_at
    # Finite strict JSON is shared with the parent, never a supplied authority.
    rt = checked_helper(OLD+'runtime.py', '_pattern_source_json')
    saved = rt.decode(a.snapshot.read_text())
    need(saved['entry'] == str(a.provider) and saved['version'] == 1, 'wrong actual provider snapshot')
    for path, text in saved['sources']:
        need(Path(path).resolve() == Path(path) and Path(path).read_bytes() == text.encode(),
             'provider snapshot source stale')
    lib = Provider(a.provider, saved['interface'], a.output.parent if a.output else None,
                   experimental_word_outcomes=a.word)
    binding = None
    if a.variant:
        # The candidate fails at its consumer. Admit the same declarations and provider with
        # that single consumer removed, then inspect the compiler's actual physical call plan.
        source = a.source.read_text()
        marker = '\nbad_variant('
        need(source.count(marker) == 1, 'missing unique variant refusal consumer')
        declarations, _ = source.split(marker)
        control = load(a.source, lib, source=declarations)
        plan = control.observation['providers']['replace_key']
        stored = plan['stored']
        need(stored is not None, 'replace_key did not bind a stored variant')
        names = [formal['name'] for formal in plan['formals']]
        result = control.functions['replace_key']['result']
        binding = dict(procedure=plan['callee'], inputs=[names[i] for i in plan['inputs']],
                       formals=names, result=names[stored['slot']], storage=stored['type'],
                       copyable=stored['copyable'], alternatives=control.observation['sums'][result])
    try:
        checked = load(a.source, lib)
        ownership_checked = checked.observation['failure_scope_report']['ownership_checked']
        need(ownership_checked, 'missing ordinary custody validation')
        if a.word:
            plan = checked.observation['providers']['triple']
            need(plan['callee'] == 'triple' and plan['stored'] is None and
                 len(plan['ok']['outputs']) == 3, 'triple did not bind three success words')
        if a.action == 'api':
            value = checked.api(a.entry)
        elif a.action == 'check':
            value = dict(request('check', **checked.fields), ownership_validated=ownership_checked,
                         experimental_word_outcomes=a.word)
        else:
            text, mappings = export(checked, a.entry, calls=a.style, export_name='surface_export')
            need(not a.output.exists() and not a.output.with_suffix('.map.json').exists(), 'preexisting Source products')
            a.output.write_text(text)
            a.output.with_suffix('.map.json').write_text(json.dumps(dict(mappings=mappings),indent=2)+'\n')
            a.output.chmod(0o644);a.output.with_suffix('.map.json').chmod(0o644)
            value = dict(status='emitted', core_admission='not-run', experimental_word_outcomes=a.word)
    except Diagnostic as error:
        path = a.source.parent / error.token.source if error.token.source else a.source
        value = dict(status='rejected', diagnostic=error.record(), token_text=token_at(path.read_text(), error))
        if binding is not None: value['actual_VariantCall_before_check'] = binding
        print(json.dumps(value, sort_keys=True), file=sys.stderr); return 2
    print(json.dumps(value, sort_keys=True)); return 0


def git(*argv):
    import subprocess
    done = subprocess.run(['git',*argv], cwd=ROOT, capture_output=True, timeout=60)
    need(done.returncode == 0 and not done.stderr, 'read-only Git failed')
    return done.stdout


def checked_helper(path, name, revision=None):
    target = ROOT/path; raw = target.read_bytes()
    need(target.resolve() == target and not target.is_symlink(), 'redirected helper')
    if revision is not None: need(raw == git('show',revision+':'+path), 'helper not Git-bound: '+path)
    need(name not in sys.modules, 'helper reused')
    module = importlib.util.module_from_spec(importlib.util.spec_from_file_location(name,target))
    sys.modules[name] = module
    exec(compile(raw,str(target),'exec',dont_inherit=True,optimize=sys.flags.optimize),module.__dict__)
    return module


def literal_groups(packet):
    """Unpack only preimplementation literals; never evaluate fixture Source."""
    same([r['id'].split('-')[0] for r in packet['cases']], ['C%02d'%i for i in range(1,21)], 'not twenty frozen cases')
    groups = {}
    for case in packet['cases']:
        if 'entry' not in case: continue
        rows = case.get('histories', [case])
        profile = case.get('provider_profile', 'reader')
        for index, offered in enumerate(rows):
            expected = offered['expected']
            policies = [p for p in ('keep','replace') if p in expected]
            for policy in policies:
                sources = ([(case['source'],'candidate')] if 'source' in case else
                    [(case['sources'][policy],'candidate')] if 'sources' in case else
                    [(packet['sources'][policy],'candidate'), (packet['sources']['match_controls'][policy],'match')])
                for source, treatment in sources:
                    key = (source, profile, case['entry'], policy, treatment)
                    row = dict(id=case['id']+'/'+str(index+1), inputs=deepcopy(offered['inputs']),
                        provider_kind='reader', provider={**packet['provider']['default_controls'],**offered['control_changes']},
                        result=deepcopy(expected[policy]), events=deepcopy(expected['events']),
                        custody=dict(zip(packet['custody_order'],expected['custody'])))
                    groups.setdefault(key,[]).append(row)
    need(len(groups)==13 and sum(map(len,groups.values()))==51, 'changed runtime grouping')
    return [dict(source=k[0],profile=k[1],entry=k[2],policy=k[3],treatment=k[4],rows=v) for k,v in groups.items()]


def identity(path):
    s = path.lstat()
    need(path.resolve() == path and stat.S_ISREG(s.st_mode), 'redirected regular file')
    return [s.st_dev,s.st_ino,s.st_size,s.st_mtime_ns,s.st_ctime_ns,s.st_mode,s.st_uid,s.st_nlink]


def receiver(args):
    h = {k:checked_helper(v,'_pattern_replay_'+k,args.source_revision) for k,v in HELPERS.items()}
    rt = h['positive'].rt; Base = h['latch'].receiver_class(h['positive'])
    class Receiver(Base):
        def binary_identity(self, path):
            value = identity(path)
            need(value[-2:] == [os.getuid(),1], 'unsafe owned output')
            return value

        def fail(self, error, stage):
            super().fail(error, stage)
            self.data['status']='failed-pattern-scope-replay';self.save()

        def guard(self, phase, native=None):
            same(self.git('rev-parse','HEAD').strip(), args.source_revision, 'producing HEAD changed')
            if native is not None:
                need(native in self.binary_facts and native not in self.retired, 'unregistered native execution')
                same(identity(native), self.binary_facts[native], 'completed native ELF changed')
            same(self.git('status','--porcelain','--untracked-files='+('no' if native else 'normal')),
                 '', 'dirty qualification source')
            rt.no_initializers()
            for path, value in self.identities.items(): same(identity(path),value,'tool/input identity changed')
            for path, value in self.protected.items(): same(self.regular(path),value,'protected bytes changed')
            for path, value in self.binary_facts.items():
                if path not in self.retired: same(identity(path),value,'owned ELF changed')
            self.data['guards'].append(dict(phase=phase,untracked='source-boundary-sampled' if native else 'full'))
            self.save()
    args.fixture_revision = FIXTURE; args.core_tools_built_from = BUILD; args.phase = 'pattern-scope-composition'
    tools = dict(python=rt.executable(sys.executable),lake=rt.executable(args.lake),
        lean=rt.executable(str(Path(args.lake).parent/'lean')),cc=rt.executable(args.cc))
    r = Receiver(args,tools,h['process'],h['abi']); r.identities = {}; r.h.update(h)
    r.data.update(format='pattern-scope-replay/1',status='preflight-runtime-pending',
        limits='Finite informed composition cases. Reference raw-word projection is not a physical FILE observation. '
            'Native observer alone checks FILE/token/events/custody/sentinels. No helper-call trace, budget allocation '
            'instrumentation, static parity, native theorem, provider algorithm, normal tool/editor, cost or whole-agent claim.',
        runtime_trust='Ordinary Python/Lake/Lean/Clang installation, compiled Lean modules, OS and shared libraries remain '
            'trusted; this receiver is not a captured/sealed checker or an atomic filesystem certificate.',
        profile=dict(styles=['inline','shared'],native=list(MODES),WordGroup='explicit internal opt-in only',
                     Source_Python_optimization=sys.flags.optimize,
                     untracked_discovery='full at every source/tool boundary and final; tracked-only at registered native ELF calls'),
        provider_profiles={},units=[],admissions=[],observations=[],planned=None)
    for path in [*tools.values(), ROOT/'core/.lake/build/bin/surfaceCompiler']:
        # Lake/Lean can be executable symlinks. Guard their canonical targets too.
        p = Path(path).resolve(); r.identities[p] = identity(p)
    try:
        r.guard('initial')
        for path in [*HELPERS.values(),HERE+'replay.py',OLD+'runtime.py',ADIR+'adapters.py',OLD+'reference.py',
                     'surface/tests/native.py','surface/tools/native_frontend.py',
                     'surface/tests/component/pattern_scope_support.py','surface/tests/results/Reference.lean']:
            r.bind(args.source_revision,path)
    except BaseException as error:
        r.fail(error,'initial-source-helper-preflight');raise
    return r


class Replay:
    def __init__(self, args):
        self.args = args; self.r = receiver(args); self.rt = self.r.h['positive'].rt
        self.stage = 'preflight'; self.validated = []
        self.env = {k:os.environ[k] for k in ('PATH','HOME','LANG','LD_LIBRARY_PATH','TMPDIR') if k in os.environ}
        self.env.update(PATH=str(Path(self.r.tools['lake']).parent)+':/usr/sbin:/usr/bin:/bin',
                        LC_ALL='C.UTF-8',TZ='UTC',PYTHONDONTWRITEBYTECODE='1',LEAN_NUM_THREADS='1')
        self.r.data['selected_environment'] = self.env

    def keep(self, path, text, role):
        self.r.retain(path,text,role=role); return path

    def frozen(self, revision, path):
        text = self.r.git('show',revision+':'+path)
        self.keep(self.r.out/'inputs'/revision/path,text,'Git-frozen-input')
        return text

    def run(self, label, argv, *, binary=None, native=False, timeout=180):
        self.stage = label; r = self.r; r.guard('before:'+label,binary if native else None)
        need(not any(x['label']==label for x in r.data['commands']), 'duplicate actor')
        if binary is not None and not native:
            need(not binary.exists() and not binary.is_symlink(), 'preexisting native output');r.owned.append(binary)
        row = dict(label=label,argv=list(map(str,argv)),cwd=str(ROOT/'core'),environment=self.env,
                   timeout=timeout,outcome='attempted',validated=False)
        row['launcher_argv'] = [r.tools['python'],*python_flags(),str(ROOT/HERE/'replay.py'),'--_exec',*row['argv']]
        r.data['commands'].append(row);r.save()
        def streams(error):
            for key in ('stdout','stderr'):
                raw = getattr(error,key,b'') or b''; need(type(raw) is bytes,'binary process helper lost bytes')
                path = r.out/'streams'/label/(key+'.bin');path.parent.mkdir(parents=True,exist_ok=True)
                with path.open('xb') as f: f.write(raw)
                row[key] = dict(path=str(path),bytes=len(raw),blob=blob(raw))
        try:
            done = r.h['process'].run_process(row['launcher_argv'],cwd=ROOT/'core',env=self.env,
                                             timeout=timeout,binary=True)
        except BaseException as error:
            row['outcome'] = type(error).__name__; streams(error);r.save();raise
        finally:
            if binary is not None and not native and binary.exists():
                r.binary_facts[binary] = r.binary_identity(binary)
        row.update(outcome='completed',returncode=done.returncode);streams(done);r.save()
        r.guard('after:'+label,binary if native else None)
        return done

    def success(self, done):
        need(done.returncode == 0 and not done.stderr, 'actor failed outside modeled result: '+self.stage)
        return done.stdout.decode('utf-8')

    def valid(self):
        self.r.data['commands'][-1]['validated'] = True
        self.validated.append(self.stage);self.r.save()

    def check(self, path, label):
        need(self.success(self.run(label,[ROOT/'core/.lake/build/bin/vive','check',path])).startswith('checked '),
             'missing actual Core check');self.valid()

    def snapshot(self, path, label, closure):
        value = self.rt.decode(self.success(self.run(label,[ROOT/'core/.lake/build/bin/declarations','--snapshot',path])))
        same(sorted(value),['entry','interface','sources','version'],'partial snapshot envelope')
        same({k:value[k] for k in ('entry','sources','version')},
             dict(version=1,entry=str(path),sources=[[str(p),text] for p,text in closure]),
             'complete ordered Core closure differs')
        self.keep(self.r.out/'snapshots'/(label+'.json'),json.dumps(value,sort_keys=True)+'\n','full-actual-Core-snapshot')
        return value

    def source(self, action, source, profile, label, *, entry=None, style=None, output=None, word=None, variant=False):
        p = self.providers[profile]
        evidence = self.r.out/'python-modes'/(label+'.json')
        argv = [self.r.tools['python'],*python_flags(),ROOT/HERE/'replay.py','--_source',
                action,source,p['root'],p['snapshot'],'--expect-optimize',str(sys.flags.optimize),
                '--mode-evidence',evidence]
        selected_word = word if word is not None else profile == 'word_group'
        if selected_word: argv.append('--word')
        if variant: argv.append('--variant')
        for flag,value in [('--entry',entry),('--style',style),('--output',output)]:
            if value is not None: argv.extend([flag,value])
        done = self.run(label,argv)
        actual = self.rt.decode(evidence.read_text())
        same(actual,dict(optimization=sys.flags.optimize,expected=sys.flags.optimize,
                        interpreter=self.r.tools['python'],dont_write_bytecode=True,
                        compiler_modules_loaded=[]),'Source child did not prove requested Python mode')
        self.r.retain(evidence,role='actual-preimport-Source-Python-mode')
        return done

    def preflight(self):
        a=self.args;r=self.r
        need(sys.platform.startswith('linux'), 'native FILE/retirement receiver requires Linux')
        for pin in (a.source_revision,a.core_review_git,a.core_review_blob):self.rt.immutable(pin)
        same(a.core_review_path,CORE_REVIEW_PATH,'wrong fixed current intake path')
        same(a.core_review_blob,CORE_REVIEW_BLOB,'wrong fixed current intake object')
        review_text = self.frozen(a.core_review_git,a.core_review_path)
        need(blob(review_text.encode()) == a.core_review_blob, 'wrong independently selected Core intake blob')
        review = self.rt.decode(review_text)
        same(review['schema'],'pattern-scope-Core-source-correspondence/2','wrong Core intake schema')
        same(review['status'],'Root-approved-exact-fresh-build','Core intake not independently approved')
        same([review[k] for k in ('actual_build_revision','actual_build_approval_git','actual_build_core_tree')],
             [BUILD,BUILD_APPROVAL,BUILD_TREE],'actual build correspondence changed')
        same(r.git('rev-parse',a.source_revision+':core').strip(),review['reviewed_core_tree'],'current Core tree not approved')
        same(r.git('rev-parse',BUILD+':core').strip(),BUILD_TREE,'actual build tree pin differs')
        changed=review['changed_paths']
        same(changed,[],'current fixed fresh-build profile permits no Core postimage delta')
        same(r.git('diff','--name-only','--no-renames',BUILD,a.source_revision,'--','core').splitlines(),
             [x['path'] for x in changed],'Core delta exceeds fixed review')
        for row in changed:
            for pin,key in ((BUILD,'before'),(a.source_revision,'after')):
                same(r.git('rev-parse',pin+':'+row['path']).strip(),row[key],'Core reviewed blob differs')
                same(r.git('ls-tree',pin,'--',row['path']).split()[0],row[key+'_mode'],'Core reviewed mode differs')
        critical=review['unchanged_compiler_runtime_tool_build_and_embedded_inputs']
        need(len(critical)==16,'incomplete critical build input review')
        for row in critical:
            for pin in (BUILD,a.source_revision):
                same(r.git('rev-parse',pin+':'+row['path']).strip(),row['before'],'critical Core input differs')
            same(row['before'],row['after'],'critical Core input changed')
        authority=self.rt.decode(self.frozen(BUILD_APPROVAL,BUILD_APPROVAL_PATH))
        same([authority['schema'],authority['status']],
             ['pattern-scope-refresh-build-approval/1','Root-approved-completed-actual-build'],
             'wrong fixed fresh-build authority')
        approval=authority['build']
        raw=a.build_report.read_bytes()
        need(blob(raw)==approval['report_blob']==review['build_report_blob'],'wrong actual build receipt')
        # Fixed approved build metadata alone may contain finite elapsed floats.
        build=json.loads(raw)
        same(build['schema'],'Vive-actual-Core-build/1','wrong actual fresh-build receipt schema')
        same([build[k] for k in ('revision','core_tree','status','exit_code')],[BUILD,BUILD_TREE,'passed',0],'actual build failed/mislabeled')
        same(build['first_failure'],None,'actual build retained a failure')
        same(build['command'],approval['command'],'actual build command differs')
        same(build['environment'],approval['environment'],'actual build environment differs')
        same(build['command'],[r.tools['lake'],'build','Vive','vive','declarations','nativeC'],
             'wrong actual refresh target set/order')
        same(build['target_directory'],str(ROOT/'core/.lake/build'),'wrong actual refresh target directory')
        same(build['source_paths'],r.git('ls-tree','-r','--name-only',BUILD,'--','core').splitlines(),
             'actual build source path inventory differs')
        need(len(build['commands'])==1,'actual refresh command inventory differs')
        command=build['commands'][0]
        same({k:command[k] for k in ('label','argv','cwd','outcome','returncode')},
             dict(label='actual-Core-refresh',argv=build['command'],cwd=approval['cwd'],
                  outcome='completed',returncode=0),'actual refresh command incomplete')
        same(approval['cwd'],str(ROOT/'core'),'actual build cwd differs')
        for key in ('stdout','stderr'):
            stream=command[key]
            need(type(stream['bytes']) is int and stream['bytes']>=0 and
                 type(stream['identity']) is list and len(stream['identity'])==6,
                 'actual build stream record incomplete')
            self.rt.immutable(stream['blob'])
        same(build['tool_artifacts'],approval['tool_artifacts'],'wrong actual build artifacts')
        same(review['tool_artifacts'],[dict(path='core/.lake/build/bin/'+n,bytes=x['bytes'],blob=x['blob'])
             for n,x in zip(('vive','declarations','nativeC'),approval['tool_artifacts'])],
             'intake actual ELF inventory differs')
        self.keep(r.out/'actual-build.json',raw.decode('utf-8'),'fixed-approved-actual-build-receipt')
        r.identities[a.build_report]=identity(a.build_report)
        self.actual_elfs={}
        for name,expected in zip(('vive','declarations','nativeC'),approval['tool_artifacts']):
            path=ROOT/'core/.lake/build/bin'/name;actual=r.h['focus'].elf(path)
            same(actual,expected,'actual Core ELF differs from retained build')
            self.actual_elfs[path]=expected;r.identities[path]=identity(path)
        self.review=review;r.data['Core_source_correspondence']=review
        listing=r.git('ls-tree','-r',FIXTURE,'--',HERE).splitlines()
        for line in listing:
            header,path=line.split('\t');mode,kind,_=header.split()
            need((mode,kind)==('100644','blob'),'nonregular frozen fixture')
            r.bind(FIXTURE,path)
        self.packet=self.rt.decode((ROOT/HERE/'cases.json').read_text())
        need(self.packet['pending_cases']==[],'unfinished independent packet')
        self.groups=literal_groups(self.packet)
        for path in (ADIR+'adapters.py',OLD+'reference.py'):
            self.keep(r.out/'adapter-tree'/path,self.frozen(ADAPTER,path),'qualified-raw-leaf-helper')
        self.adapter=checked_loaded(r.out/'adapter-tree'/ADIR/'adapters.py','_pattern_cost_adapter')
        need(Path(self.adapter._legacy.__file__).resolve()==r.out/'adapter-tree'/OLD/'reference.py','wrong legacy adapter origin')
        self.observer=r.out/'observer-tree'/ADIR/'observer.c'
        for path in (ADIR+'observer.c',OLD+'observer.c'):
            self.keep(r.out/'observer-tree'/path,self.frozen(ADAPTER,path),'qualified-physical-FILE-observer')
        self.transport=self.keep(r.out/'transport/result.c',self.frozen(TRANSPORT,SCOPES+'transport/result.c'),'typed-Result2-transport')
        prerequisite_values={}
        for name,path,expected in [('reader',a.reader_report,'7e6f2b98b099dfd50b73e3fd4e8b9c6ec6b45669'),
                                  ('transport',a.transport_report,'d39e08c1e746bd6e37398e13503ea8e2f7b9c302')]:
            r.identities[path]=identity(path);raw=path.read_bytes()
            same(blob(raw),expected,'wrong Root-selected historical '+name+' receipt')
            self.keep(r.out/'prerequisites'/(name+'.json'),raw.decode('utf-8'),'historical-qualified-prerequisite')
            # The exact fixed old receipt may carry elapsed floats; it is not an outcome codec.
            prerequisite_values[name]=json.loads(raw)
        r.h['prerequisites'].reader(prerequisite_values['reader'],r.h['positive'],self.adapter,ROOT)
        r.h['prerequisites'].transport(prerequisite_values['transport'],r.h['transport_gate'],ROOT)
        r.data['prerequisites']=dict(raw_reader='pure-recount-passed-historical-5d',
                                    typed_Result2='pure-recount-passed-historical-d9',record_only_tools=True)
        r.data['planned']=dict(runtime_units=26,Reference=102,native=204,native_ELFs=52,
                               histories_per_style=51,admission_cases=9,WordGroup_flag_off=2,target_actors=809)
        self.prepare_providers()
        r.data['status']='running';r.save()

    def prepare_providers(self):
        r=self.r;profiles=self.review['provider_profiles'];self.providers={}
        same(sorted(profiles),['migration','reader','variant','word_group'],'incomplete approved profiles')
        tree=r.out/'provider-tree'
        for name in ('reader','word_group','migration','variant'):
            offered=profiles[name];closure=[];root_recipe=offered['root']
            for row in offered['closure']:
                if row['kind']=='import-only-materialization':
                    same(name,'variant','unknown provider transformation')
                    need(row['source_git']==FIXTURE and row['template_path']==HERE+'providers/reader-variant.vive.in',
                         'unreviewed variant template')
                    template=(ROOT/row['template_path']).read_text()
                    same(blob(template.encode()),row['template_blob'],'variant template changed')
                    same([len(row['qualified_text'].encode()),blob(row['qualified_text'].encode())],
                         [row['bytes'],row['blob']],'historical materialization identity differs')
                    same(template.replace('@QUALIFIED_VARIANT_PROVIDER@',row['qualified_relative_import']),
                         row['qualified_text'],'historical wrapper differs beyond single import token')
                    path=tree/HERE/'providers/reader-variant.vive'
                    target=tree/row['target_repository_path']
                    replacement=os.path.relpath(target,path.parent)
                    need(template.count('@QUALIFIED_VARIANT_PROVIDER@')==1 and
                         (path.parent/replacement).resolve()==target,'invalid import-only variant relocation')
                    text=template.replace('@QUALIFIED_VARIANT_PROVIDER@',replacement)
                    r.data['variant_root_materialization']=dict(template=row['template_path'],
                        replacement=replacement,bytes=len(text.encode()),blob=blob(text.encode()),
                        historical_bytes=row['bytes'],historical_blob=row['blob'])
                else:
                    need(row['kind'] in ('contract-copy','repository'),'unknown provider closure member kind')
                    self.rt.relative(row['path']);self.rt.immutable(row['source_git'])
                    text=r.git('show',row['source_git']+':'+row['path'])
                    same([len(text.encode()),blob(text.encode())],[row['bytes'],row['blob']], 'provider frozen member differs')
                    same(r.git('ls-tree',row['source_git'],'--',row['path']).split()[0],row['mode'],'provider member mode differs')
                    same(r.regular(ROOT/row['path']),text,'current provider closure differs from exact review')
                    r.protected[ROOT/row['path']]=text;r.identities[ROOT/row['path']]=identity(ROOT/row['path'])
                    path=tree/row['path']
                if path in r.protected: same(r.protected[path],text,'inconsistent shared provider member')
                else:self.keep(path,text,'complete-reviewed-provider-member')
                closure.append((path,text))
            same(len(closure),offered['source_count'],'incomplete materialized provider closure')
            root=(tree/HERE/'providers/reader-variant.vive' if name=='variant' else tree/root_recipe['path'])
            need(closure[0][0]==root,'provider entry is not first closure member')
            self.check(root,'provider-'+name+'-check')
            snapshot=self.snapshot(root,'provider-'+name+'-snapshot',closure)
            canonical=(json.dumps(snapshot['interface'],sort_keys=True,ensure_ascii=False,separators=(',',':'),allow_nan=False)+'\n').encode()
            same([len(canonical),blob(canonical),hashlib.sha256(canonical).hexdigest()],
                 [offered['interface'][k] for k in ('bytes','blob','sha256')],
                 'complete provider interface differs from independently approved actual interface')
            self.valid()
            snapshot_path=r.out/'snapshots'/('provider-'+name+'-snapshot.json')
            self.providers[name]=dict(root=root,closure=closure,snapshot=snapshot_path,interface=snapshot['interface'])
            r.data['provider_profiles'][name]=dict(root=str(root),snapshot=str(snapshot_path),
                source_count=len(closure),interface_identity=offered['interface'],
                sources=[dict(path=str(p),bytes=len(t.encode()),blob=blob(t.encode())) for p,t in closure])
        r.h['codec'].provider_abi(self.providers['reader']['interface'],'reader')
        self.reader=tree/HERE/'providers/reader.vive'

    def validate_product(self, snapshot, profile, arity, style):
        interface=snapshot['interface'];provider=self.providers[profile]['interface']
        same(sorted(interface),['nominals','procedures'],'extra/partial product interface')
        same(interface['nominals'],provider['nominals'],'product nominal/resource metadata differs')
        self.r.h['abi'].check_abi(interface,dict(style=style,rows=[dict(inputs=[0]*arity)],outputs=2))
        proc=[p for p in interface['procedures'] if p['name']=='surface_export']
        need(len(proc)==1,'missing unique actual public export')
        same([p for p in interface['procedures'] if p['name']!='surface_export'],provider['procedures'],
             'complete imported provider API differs in client snapshot')
        root=proc[0];same(sorted(root),['formals','keyParams','name','orderParams','params'],'unexpected public procedure metadata')
        allowed={'entry','ok','err','name','ty','loanFrom','valueInput'}
        for f in root['formals']:
            need(set(f)<=allowed and {'entry','ok','err','name','ty','loanFrom'}<=set(f), 'unreviewed export formal metadata')
            need(type(f['name']) is str and f['name'], 'missing actual formal name')
        need(len({f['name'] for f in root['formals']})==len(root['formals']),'aliased output/input names')

    def admissions(self):
        r=self.r
        for case in self.packet['cases']:
            if 'entry' in case:continue
            name=case['id'];profile=case.get('provider_profile','reader');path=ROOT/HERE/case['source']
            done=self.source('check',path,profile,name,variant=profile=='variant')
            if case['expected']['admission']=='refused':
                need(done.returncode==2 and not done.stdout,'expected structured Source refusal')
                value=self.rt.decode(done.stderr.decode());same(value['status'],'rejected','not Source refusal')
                same(value['diagnostic']['code'],case['expected']['code'],'wrong independent admission reason')
                if profile=='variant':
                    need(value.get('actual_VariantCall_before_check') and value['token_text']=='Displaced' and
                         'variant-backed' in value['diagnostic']['message'], 'C14 did not reach genuine VariantCall pattern gate')
            else:
                value=self.rt.decode(self.success(done))
                need(value['status']=='checked' and value['ownership_validated'] is True and
                     value['core_admission']=='not-run','migration Source check overclaimed')
            r.data['admissions'].append(dict(case=name,actual=value));self.valid()
            if case['expected']['admission']=='checked':
                for style in ('inline','shared'):
                    directory=r.out/'admission-migration'/style;directory.mkdir(parents=True)
                    core=directory/'client.vive'
                    self.success(self.source('emit',path,profile,name+'-'+style+'-emit',entry='run',style=style,output=core));self.valid()
                    r.retain(core,role='fresh-migration-Core');r.retain(core.with_suffix('.map.json'),role='fresh-source-map')
                    self.check(core,name+'-'+style+'-Core-check')
                    snap=self.snapshot(core,name+'-'+style+'-snapshot',[(core,core.read_text()),*self.providers[profile]['closure']])
                    self.validate_product(snap,profile,5,style);self.valid()
        for policy in ('keep','replace'):
            done=self.source('check',ROOT/HERE/self.packet['cases'][9]['sources'][policy],'word_group',
                             'WordGroup-flag-off-'+policy,word=False)
            need(done.returncode==2 and not done.stdout,'WordGroup flag-off gate disappeared')
            value=self.rt.decode(done.stderr.decode());same(value['diagnostic']['code'],'S_LIBRARY','wrong WordGroup flag-off refusal')
            r.data['admissions'].append(dict(case='WordGroup-flag-off-'+policy,actual=value));self.valid()

    def api_literal(self, group):
        if group['profile']=='word_group':
            module='pattern_scope_word';domains=dict(A=[0,10],Code=[0,63],Input=[0,9],Mode=[0,1])
            params=[['n','Input'],['mode','Mode']];result=['A','Code']
        elif group['source'].startswith('sources/modules/'):
            module='entry';domains={'choices.Code':[0,63],'choices.Total':[0,255]}
            params=[['flag','Bool']];result=['choices.Total','choices.Code']
        else:
            module='pattern_scope_reader';domains=dict(Code=[0,63],Total=[0,255])
            params=[['flag','Bool']];result=['Total','Code']
        value=dict(profile='scalar-0',module=module,domains=domains,
                   functions={group['entry']:dict(parameters=params,result={'Result':result})})
        return dict(value,fingerprint=hashlib.sha256(json.dumps(value,sort_keys=True,separators=(',',':')).encode()).hexdigest())

    def runtime(self):
        r=self.r;seen=set()
        for index,group in enumerate(self.groups,1):
            source=ROOT/HERE/group['source'];profile=group['profile'];p=self.providers[profile]
            if source not in seen:
                value=self.rt.decode(self.success(self.source('check',source,profile,'source-'+str(index)+'-check')))
                need(value['status']=='checked' and value['ownership_validated'] is True and value['core_admission']=='not-run',
                     'Source graph was not normally validated');self.valid();seen.add(source)
            actual=self.rt.decode(self.success(self.source('api',source,profile,'source-'+str(index)+'-api',entry=group['entry'])))
            same(actual,self.api_literal(group),'selected complete Source API differs from authored declarations');self.valid()
            for style in ('inline','shared'):
                label='unit-%02d-%s'%(index,style);directory=r.out/label;directory.mkdir()
                core=directory/'client.vive';arity=len(group['rows'][0]['inputs'])
                need(all(len(x['inputs'])==arity for x in group['rows']),'heterogeneous Source input arity')
                self.success(self.source('emit',source,profile,label+'-emit',entry=group['entry'],style=style,output=core));self.valid()
                r.retain(core,role='fresh-Source-Core');r.retain(core.with_suffix('.map.json'),role='fresh-source-map')
                self.check(core,label+'-check')
                snap=self.snapshot(core,label+'-snapshot',[(core,core.read_text()),*p['closure']])
                self.validate_product(snap,profile,arity,style);self.valid()
                unit=dict(id=label,source=group['source'],profile=profile,entry=group['entry'],policy=group['policy'],
                          treatment=group['treatment'],style=style,core=str(core),rows=deepcopy(group['rows']))
                r.data['units'].append(unit);r.save()
                for number,row in enumerate(group['rows'],1):self.reference(unit,row,number,core,p,directory)
                exporter=ROOT/'core/.lake/build/bin/nativeC'
                export=[exporter,'export',core,'surface_export','vive_r2_entry']
                wrong=(p['root'] if profile=='word_group' else core)
                for suffix,grant in [('missing',None),('Source',source),('importing',wrong)]:
                    done=self.run(label+'-denial-'+suffix,export+([] if grant is None else ['--trust-foreign-module',grant]))
                    need(done.returncode==1 and not done.stdout and b'requires host trust' in done.stderr,
                         'grant denial did not identify missing declaring-provider authority');self.valid()
                generated=self.success(self.run(label+'-export',export+['--trust-foreign-module',self.reader]))
                r.h['codec'].check_c_abi(generated,arity);self.valid()
                cfile=self.keep(directory/'generated.c',generated,'actual-typed-Result2-C-export')
                for mode,flags in MODES.items():
                    binary=directory/('native-'+mode)
                    argv=[r.tools['cc'],'-std=c11',*flags,'-Werror=implicit-function-declaration',
                        '-Werror=incompatible-pointer-types','-DVIVE_OBSERVER_REPORT','-DVIVE_R2_INPUT_WORDS='+str(arity),
                        '-I',ROOT/'core/runtime',cfile,self.transport,self.observer,'-o',binary]
                    same(self.success(self.run(label+'-'+mode+'-build',argv,binary=binary,timeout=300)), '', 'unexpected C compiler stdout');self.valid()
                    # Record the completed object's bytes once, then protect exact identity per call.
                    unit.setdefault('native_ELFs',[]).append(r.h['focus'].elf(binary));r.save()
                    for number,row in enumerate(group['rows'],1):
                        actual=self.rt.decode(self.success(self.run(label+'-'+mode+'-'+str(number),
                            [binary,*r.h['codec'].native_arguments(row)],binary=binary,native=True,timeout=30)))
                        r.h['codec'].check_native(actual,row,'result')
                        same({k:actual[k] for k in row['custody']},row['custody'],'custody literal differs')
                        r.data['observations'].append(dict(backend='native',unit=label,mode=mode,history=row['id'],actual=actual));self.valid()
                    same(r.h['focus'].elf(binary),unit['native_ELFs'][-1],'owned ELF bytes changed during execution')
                    r.retire(binary,self.stage)

    def reference(self, unit, row, number, core, provider, directory):
        r=self.r;prefix=unit['id']+'-Reference-'+str(number);root=directory/'Reference'/str(number)
        scripted=self.keep(root/'reader.vive',self.adapter.transform_provider(self.reader.read_text(),row['provider']),'raw-leaf-only-script')
        r.h['positive'].raw_leaf_projection(self.reader.read_text(),scripted.read_text(),self.adapter._legacy)
        self.check(scripted,prefix+'-reader-check')
        if provider['root']==self.reader:
            replacement=scripted
        else:
            replacement=root/'provider.vive'
            text,changes=self.rt.project_imports(provider['root'].read_text(),str(provider['root']),str(replacement),
                                                str(self.reader),str(scripted))
            self.keep(replacement,text,'import-only-provider-wrapper');self.check(replacement,prefix+'-wrapper-check')
            self.keep(root/'wrapper-projection.json',json.dumps(changes,sort_keys=True)+'\n','reversible-wrapper-import-projection')
        projected=root/'client.vive'
        text,changes=self.rt.project_imports(core.read_text(),str(core),str(projected),str(provider['root']),str(replacement))
        self.keep(projected,text,'fresh-product-import-only-Reference-projection')
        self.keep(root/'client-projection.json',json.dumps(changes,sort_keys=True)+'\n','reversible-client-import-projection')
        self.check(projected,prefix+'-client-check')
        done=self.run(prefix,[r.tools['lake'],'env',r.tools['lean'],'--run',ROOT/'surface/tests/results/Reference.lean',
                     projected,'surface_export',','.join(map(str,row['inputs']))],timeout=300)
        actual=[self.rt.decode(line) for line in self.success(done).splitlines()]
        same(actual,[r.h['codec'].reference_literal(row,'result')],'Reference ordinary/trap/Fault literal differs')
        r.data['observations'].append(dict(backend='Reference',unit=unit['id'],history=row['id'],actual=actual));self.valid()

    def finish(self):
        r=self.r
        same([sum(x['backend']==b for x in r.data['observations']) for b in ('Reference','native')],
             [102,204],'incomplete runtime observation matrix')
        same([len(r.data['units']),len(r.owned),len(r.retired)],[26,52,52],'incomplete units/builds/retirements')
        need(len(r.data['admissions'])==11 and all(x['validated'] for x in r.data['commands']),
             'incomplete admission/actor validation')
        for name,p in self.providers.items():
            self.check(p['root'],'provider-'+name+'-final-check')
            snap=self.snapshot(p['root'],'provider-'+name+'-final-snapshot',p['closure'])
            same(snap['interface'],p['interface'],'final full provider interface changed');self.valid()
        for path,expected in self.actual_elfs.items():same(r.h['focus'].elf(path),expected,'final actual Core ELF differs')
        same(len(r.data['commands']),809,'complete bounded actor count differs')
        r.guard('final');r.data.update(status='passed-finite-pattern-scope-replay',counts_executed=True,
            completed_actors=len(r.data['commands']),validated_actors=len(self.validated),remaining_outputs=[])
        r.save()


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--source-revision',required=True);p.add_argument('--lake',required=True)
    p.add_argument('--cc',default='/usr/sbin/clang');p.add_argument('--build-report',required=True,type=Path)
    p.add_argument('--reader-report',required=True,type=Path);p.add_argument('--transport-report',required=True,type=Path)
    p.add_argument('--core-review-git',required=True);p.add_argument('--core-review-blob',required=True)
    p.add_argument('--core-review-path',default=CORE_REVIEW_PATH)
    p.add_argument('--artifacts',required=True,type=Path);args=p.parse_args()
    need(Path(__file__).resolve()==ROOT/HERE/'replay.py','promote/freeze this receiver before use')
    replay=None;failure=None
    try:
        replay=Replay(args);replay.preflight();replay.admissions();replay.runtime();replay.finish()
    except BaseException as error:
        failure=error
        if replay is not None:replay.r.fail(error,replay.stage)
    finally:
        if replay is not None:
            r=replay.r
            for binary in r.owned:
                if binary in r.retired:continue
                try:r.retire(binary,'outer-cleanup')
                except BaseException as error:
                    r.fail(error,'owned-output-cleanup');failure=failure or error
            r.data['remaining_outputs']=[r.norm(b) for b in r.owned if b.exists() or b.is_symlink()];r.save()
    if failure is not None:raise failure
    print('passed-finite-pattern-scope-replay');return 0


def checked_loaded(path, name):
    """Only previously Git-bound, task-owned source trees (including nested helper)."""
    need(path.resolve()==path and name not in sys.modules,'unsafe task helper')
    module=importlib.util.module_from_spec(importlib.util.spec_from_file_location(name,path));sys.modules[name]=module
    exec(compile(path.read_bytes(),str(path),'exec',dont_inherit=True,optimize=sys.flags.optimize),module.__dict__)
    return module


if __name__=='__main__':
    if len(sys.argv)>1 and sys.argv[1]=='--_exec':
        resource.setrlimit(resource.RLIMIT_CORE,(0,0));os.execv(sys.argv[2],sys.argv[2:])
    if len(sys.argv)>1 and sys.argv[1]=='--_source':sys.exit(source_actor(sys.argv[2:]))
    sys.exit(main())
