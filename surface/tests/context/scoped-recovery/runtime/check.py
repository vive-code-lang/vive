#!/usr/bin/env python3
"""UNRUN finite scoped-recovery receiver. Root must approve source before targets.

This receiver owns its guard/plan/recorder. Only explicitly selected, byte-bound
pure helper functions are reused; no historical campaign factory is loaded.
"""
import argparse
import ast
from copy import deepcopy
import hashlib
import json
import os
from pathlib import Path
import re
import signal
import stat
import subprocess
import sys
import time
from types import ModuleType, SimpleNamespace

sys.dont_write_bytecode = True
HERE = Path(__file__).resolve().parent
_data = ModuleType('_recovery_data')
exec(compile((HERE/'data.py').read_bytes(), str(HERE/'data.py'), 'exec', dont_inherit=True), _data.__dict__)
d = _data
ROOT = next((p for p in HERE.parents if (p/'AGENTS.md').is_file() and (p/'surface/AGENTS.md').is_file()), None)
PUBLIC = 'surface/tests/context/scoped-recovery/runtime/'
PACKET = 'd51cd67c0a9f310982910c92fec1d095006edb23'
CONTROL = '2ec39bc78249189b812f11c2ea391a284bb619b7'
MANUAL = 'f9191c883cba180d2aa6c04e60aab22973d75768'
SELECTION = '3e1c04db5029fa8b07333d3294e1059363288cd1'
SELECTION_BLOB = '027f1c47b4787d66a1fe7a37cfc23fdb532a21c4'
CE8 = 'ce8f679340fcfc4578ff39afe102248c9376bd9c'
BUILD = 'fbc5e80fc795024f12d9307a948958c1de44eb11'
CORE_TREE = 'df85702d674e12560e51cd8d0bc0000deaf414a5'
COMPILER_TREE = '2952ec757b32dd4400be848c45574ddafba72345'
OLD = 'surface/tests/resources/count-iteration/'
ADIR = 'surface/authoring/count-resource/'
PROCESS = 'surface/tests/cross_layer/processes.py'
SOURCE_ACTOR = 'surface/tests/pattern-scope-composition/replay.py'
REFERENCE = 'surface/tests/results/Reference.lean'
PROFILE = 'cost-close-payload-v1'
SAN = ['-O1','-g','-fsanitize=address,undefined','-fno-sanitize-recover=all','-fno-omit-frame-pointer']
SAN_ENV = dict(ASAN_OPTIONS='detect_leaks=1:halt_on_error=1:abort_on_error=1', UBSAN_OPTIONS='halt_on_error=1:print_stacktrace=1')


def canonical(value):
    return (json.dumps(value,sort_keys=True,ensure_ascii=False,separators=(',',':'),allow_nan=False)+'\n').encode()


def identity(path):
    s=path.stat()
    return [s.st_dev,s.st_ino,s.st_size,s.st_mtime_ns,s.st_ctime_ns,s.st_mode]


def regular(path):
    path=Path(path)
    d.need(path.is_absolute() and path==path.resolve() and not path.is_symlink(),'noncanonical/redirected file: '+str(path))
    s=path.lstat();d.need(stat.S_ISREG(s.st_mode),'nonregular file: '+str(path))
    before=identity(path);raw=path.read_bytes();d.same(identity(path),before,'file changed while read')
    d.same(len(raw),s.st_size,'partial file read');return raw


def facts(path):
    raw=regular(path)
    return dict(path=str(path),identity=identity(path),bytes=len(raw),blob=d.blob(raw),sha256=hashlib.sha256(raw).hexdigest(),allocated_bytes=path.stat().st_blocks*512)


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


def selected_api(full):
    """Closed scalar API projection, following the public canonical contract."""
    value=deepcopy(full);value.pop('fingerprint');fn=value['functions']['run']
    d.same(set(fn),{'parameters','result'},'non-scalar selected API')
    used={k for _,k in fn['parameters']};used.update(fn['result']['Result'])
    value['functions']={'run':fn};value['domains']={k:v for k,v in value['domains'].items() if k in used}
    d.need(set(value)=={'profile','module','domains','functions'},'unreviewed Source API fields')
    value['fingerprint']=hashlib.sha256(json.dumps(value,sort_keys=True,separators=(',',':')).encode()).hexdigest()
    return value



def literal_body_span(text,name):
    """Mechanical balanced braces for these fixed literal no-string fixtures."""
    d.need('"' not in text and "'" not in text,'unreviewed literal body spelling')
    found=list(re.finditer(r'(?m)^(?:pub )?'+re.escape(name)+r'\([^\n]*\)[^\n{]*\{',text))
    d.same(len(found),1,'literal selected function not unique')
    start=found[0].end()-1;depth=0
    for n in range(start,len(text)):
        if text[n]=='{':depth+=1
        elif text[n]=='}':
            depth-=1
            if depth==0:return start,n+1
    raise ValueError('unclosed literal body')


def source_interface(text, provider, style):
    """Full public interface: one generated scalar export plus exact provider."""
    lines=[line for line in text.splitlines() if re.match(r'^proc surface_export in ',line)]
    d.need(len(lines)==1,'missing public Source Core header')
    header=lines[0].split(' in ',1)[1].split(' ok ',1)[0]
    pieces=re.findall(r'(?:(val)\s+)?([A-Za-z_][A-Za-z_0-9]*)(\?)?:word',header)
    d.need(len(pieces)==3,'non-word Source public header')
    formals=[]
    for n,(marked,name,optional) in enumerate(pieces):
        d.same(bool(optional),n>0,'unexpected Source optional/input order')
        row=dict(name=name,ty={'kind':'word'},entry=n==0,ok=True,err=n==0,loanFrom=None)
        if marked:row['valueInput']=True
        d.same(bool(marked),style=='inline' and n==0,'style-dependent Source val convention')
        formals.append(row)
    d.need(len({f['name'] for f in formals})==3,'duplicate C ABI formal')
    return dict(nominals=deepcopy(provider['nominals']),procedures=[dict(name='surface_export',params=[],keyParams=[],orderParams=[],formals=formals),*deepcopy(provider['procedures'])])



class Receiver:
    def __init__(self,args):
        self.a=args;self.root=ROOT;self.out=args.artifacts.absolute()
        d.need(self.root is not None and sys.platform.startswith('linux'),'Linux repository installation required')
        d.need(self.out==self.out.resolve() and self.out.is_relative_to(self.root/'.local/object-model-research') and not self.out.exists(),'fresh canonical owned task required')
        self.out.mkdir(mode=0o700)
        self.protected={};self.toolfacts={};self.plans=[];self.owned=[];self.built={};self.groups=[]
        self.report=dict(schema='scoped-recovery-runtime/1',status='preparing',source_revision=args.source_revision,
            commands=[],git_commands=[],inputs=[],files=[],tools={},guards=[],units=[],projections=[],observations=[],
            controls=[],owned_outputs=[],built_outputs=[],cleanup=[],failures=[],first_failure=None,remaining_outputs=[],
            model_requests=0,limits=['Finite informed development screen; no native theorem, public facts/edit authority, token/performance/size or minimum2x claim.',
                'Reference scripts model provider leaves; only native observes physical FILE identity. Ordinary OS/toolchain/compiled Lean imports remain trusted.'])
        self.stage='preflight';self.save()

    def save(self):
        raw=(json.dumps(self.report,ensure_ascii=False,indent=2,allow_nan=False)+'\n').encode()
        tmp=self.out/'report.tmp';tmp.write_bytes(raw);tmp.replace(self.out/'report.json')

    def git(self,*argv):
        result=subprocess.run(['git',*map(str,argv)],cwd=self.root,capture_output=True,timeout=90)
        d.need(result.returncode==0 and not result.stderr,'read-only Git failed: '+str(argv))
        self.report['git_commands'].append(dict(argv=['git',*map(str,argv)],returncode=result.returncode,stdout_bytes=len(result.stdout),stdout_blob=d.blob(result.stdout)))
        return result.stdout

    def freeze(self,revision,path):
        d.pin(revision);raw=self.git('show',revision+':'+path)
        target=self.root/path;d.same(regular(target),raw,'current selected Git input differs: '+path)
        if target not in self.protected:
            self.protected[target]=(raw,identity(target));self.report['inputs'].append(dict(path=str(target),git=revision,blob=d.blob(raw),bytes=len(raw),identity=identity(target)))
            self.keep(self.out/'inputs'/path,raw,'selected-Git-input')
        return raw

    def external(self,path,selection,label,metadata=False):
        raw=regular(path);exact_object(raw,selection,label)
        self.protected[path]=(raw,identity(path));self.report['inputs'].append(dict(role=label,**facts(path)))
        self.keep(self.out/'prerequisites'/(label+'.json'),raw,label)
        return d.decode(raw,metadata=metadata)

    def keep(self,path,raw,role):
        if isinstance(raw,str):raw=raw.encode()
        d.need(path.is_relative_to(self.out) and path==path.resolve() and not path.exists() and not path.is_symlink(),'preexisting/unowned retained artifact')
        path.parent.mkdir(mode=0o700,parents=True,exist_ok=True)
        with path.open('xb') as f:f.write(raw)
        path.chmod(0o644);self.retain(path,role);return path

    def retain(self,path,role):
        raw=regular(path);d.need(path not in self.protected,'artifact retained twice')
        self.protected[path]=(raw,identity(path));self.report['files'].append(dict(role=role,**facts(path)))
        return path

    def full_untracked(self):
        d.same(self.git('ls-files','--others','--exclude-standard'),b'','unexpected untracked repository namespace')

    def guard(self,label,*,discovery=False,full_tools=False):
        d.same(self.git('rev-parse','HEAD').decode().strip(),self.a.source_revision,'HEAD changed')
        d.same(self.git('diff','--no-ext-diff','--exit-code','HEAD','--'),b'','tracked installation changed')
        if discovery:self.full_untracked()
        for base in getattr(self,'namespace_roots',[]):
            d.same([str(f) for f in sorted(base.rglob('*'))],self.namespace_members[str(base)],'selected namespace membership changed')
        for p,(raw,ident) in self.protected.items():
            d.same(regular(p),raw,'selected/owned input changed: '+str(p));d.same(identity(p),ident,'selected/owned identity changed: '+str(p))
        for name,old in self.toolfacts.items():
            logical=Path(old['logical']);target=Path(old['path'])
            d.same(str(logical.resolve(strict=True)),str(target),'tool logical target changed')
            d.same(list(logical.lstat()[:3]),old['logical_lstat_prefix'],'tool logical link changed')
            d.same(identity(target),old['identity'],'tool identity changed: '+name)
            if full_tools:d.same(facts(target),{k:v for k,v in old.items() if k not in ('logical','logical_lstat_prefix')},'full installed tool bytes changed')
        self.report['guards'].append(dict(label=label,tracked=True,selected_inputs=len(self.protected),untracked_discovery=discovery,tool_full_hashes=full_tools))

    def bind_tools(self,approval,build):
        d.same(build['schema'],'Vive-actual-Core-build/1','wrong actual build report')
        d.same([build[k] for k in ('status','revision','core_tree','exit_code','controller_exit_code','first_failure')],['passed',BUILD,CORE_TREE,0,0,None],'incomplete actual build')
        d.same(build['command'],approval['build']['command'],'build command differs')
        d.same(build['environment'],approval['build']['environment'],'build environment differs')
        d.same(len(build['commands']),1,'actual build command count')
        d.same(build['commands'][0]['argv'],build['command'],'actual build argv differs')
        cmd=build['commands'][0]
        d.same([cmd[k] for k in ('outcome','launched','completed','returncode')],['completed',True,True,0],'build was not actually completed')
        d.same(build['command'][1:],['build','Vive','vive','declarations','nativeC'],'ordered four build targets')
        d.same([build['admission_approval'],build['theorem_audit']],[False,'not-run'],'build is not admission/audit')
        d.same(len(build['critical_inputs']),18,'critical input count')
        d.same(self.git('ls-tree','-r',BUILD,'--','core').decode().splitlines(),build['tracked_core_inputs'],'full actual Core inventory')
        d.same(self.git('ls-tree','-r',self.a.source_revision,'--','core').decode().splitlines(),build['tracked_core_inputs'],'current Core differs from actual build')
        for row in build['critical_inputs']:
            got=self.git('ls-tree',BUILD,'--',row['path']).decode().strip().split(None,3)
            d.same(got[:3],[row['mode'],row['kind'],row['object']],'actual critical Git record')
            d.same(self.git('rev-parse',self.a.source_revision+':'+row['path']).decode().strip(),row['object'],'critical current object')
            if row['kind']=='blob':self.freeze(BUILD,row['path'])
            else:
                p=self.root/row['path'];d.need(p==p.resolve() and p.is_dir() and not p.is_symlink(),'critical tree redirected')
        d.same(build['tool_artifacts'],approval['build']['tool_artifacts'],'actual build ELF authority')
        self.tools=dict(python=str(self.root/'.venv/bin/python'),cc='/usr/sbin/clang',lake=build['command'][0],lean=str(Path(build['command'][0]).parent/'lean'))
        for row in approval['build']['tool_artifacts']:self.tools[Path(row['path']).name]=row['path']
        self.env=deepcopy(build['environment'])
        d.same(self.env['HOME'],os.environ.get('HOME'),'HOME differs from actual build installation')
        for key,val in [('LEAN_NUM_THREADS','1'),('PYTHONDONTWRITEBYTECODE','1')]:d.same(self.env[key],val,'selected env differs')
        for name,path in self.tools.items():
            logical=Path(path);target=logical.resolve(strict=True);item=facts(target)
            item.update(logical=path,logical_lstat_prefix=list(logical.lstat()[:3]));self.toolfacts[name]=item
        for row in approval['build']['tool_artifacts']:
            item=self.toolfacts[Path(row['path']).name]
            d.same({k:item[k] for k in ('path','bytes','blob','identity')},row,'installed actual Core artifact')
            d.need(regular(Path(item['path']))[:4]==b'\x7fELF','Core tool is not ELF')
        self.report.update(tools=deepcopy(self.tools),tool_artifacts_initial=deepcopy(self.toolfacts),environment=self.env,
            actual_build=BUILD,Core_tree=CORE_TREE,compiler_tree=COMPILER_TREE,build_admission=False,build_audit=False)

    def preflight(self):
        a=self.a;d.pin(a.source_revision)
        d.same([a.prerequisites_git,a.prerequisites_blob],[SELECTION,SELECTION_BLOB],'wrong fixed Root prerequisite selection')
        d.need(sys.flags.optimize==0 and sys.dont_write_bytecode,'run this selected normal Source gate with Python -B')
        d.need(HERE==self.root/PUBLIC,'promote/review this receiver before target execution')
        self.freeze(a.source_revision,PUBLIC+'check.py');self.freeze(a.source_revision,PUBLIC+'data.py')
        d.same(self.git('rev-parse',a.source_revision+':surface/compiler').decode().strip(),COMPILER_TREE,'unreviewed compiler installation')
        d.same(self.git('rev-parse',a.source_revision+':core').decode().strip(),CORE_TREE,'unknown Core tree')
        self.guard('initial',discovery=True)
        selection_raw=self.freeze(SELECTION,PUBLIC+'prerequisites.json');d.same(d.blob(selection_raw),SELECTION_BLOB,'prerequisite object')
        self.selection=d.decode(selection_raw)
        d.same(self.selection['schema'],'vive-scoped-recovery-external-prerequisites/1','wrong fixed selection schema')
        self.report['external_selection']=dict(git=SELECTION,path=PUBLIC+'prerequisites.json',blob=SELECTION_BLOB)
        self.packet=d.decode(self.freeze(PACKET,PUBLIC+'OBSERVATIONS.json'))
        # Root's exact later documentation link is reviewed separately. Semantic
        # observations/counts/guard policy retain their original pre-code objects.
        self.freeze(SELECTION,PUBLIC+'PLAN.md')
        for name in ('COUNTS.json','RECEIVER.md'):self.freeze(PACKET,PUBLIC+name)
        for name in ('CONTRACT.md','HISTORIES.json','ADDENDUM.json'):self.freeze(MANUAL,d.FIXTURES+name)
        for name in ('candidate-inventory.json','worker.body','shadow.body'):self.freeze(CONTROL,d.FIXTURES+name)
        self.manual=d.decode(self.freeze(CONTROL,d.FIXTURES+'core-controls/expected-interfaces.json'))['interfaces']
        self.manifest=d.decode(self.freeze(CONTROL,d.FIXTURES+'core-controls/manifest.json'))
        for name in ('BOUNDARY.md',):self.freeze(CONTROL,d.FIXTURES+'core-controls/'+name)
        authority={}
        for name,row in self.selection['current_tools'].items():
            if type(row) is dict and 'path' in row:
                raw=self.freeze(row['git'],row['path']);exact_object(raw,row,name);authority[name]=d.decode(raw)
        approval=authority['build_approval'];intake=authority['intake']
        d.same([intake[k] for k in ('schema','actual_build_revision','actual_build_core_tree','reviewed_core_tree','changed_paths')],
            ['pattern-in-scope-Core-source-correspondence/1',BUILD,CORE_TREE,CORE_TREE,[]],'unknown Core/tool correspondence')
        build=self.external(a.build_report,{'blob':approval['build']['report_blob']},'actual-build',metadata=True)
        self.bind_tools(approval,build)
        self.reader=self.keep(self.out/'Core/provider.vive',self.freeze(CONTROL,d.FIXTURES+'core-controls/provider.vive'),'actual-declaring-provider')
        d.need(not re.search(r'^import\s',regular(self.reader).decode(),re.M),'Reader acquired an import')
        d.same(d.blob(regular(self.reader)),self.manifest['provider']['blob'],'fixed provider')
        self.provider_interface=deepcopy(self.manual['main'])
        self.provider_interface['procedures']=[p for p in self.provider_interface['procedures'] if p['name'] not in ('run','fallback_trap')]
        raw=canonical(self.provider_interface);exact_object(raw,intake['provider_profiles']['reader']['interface'],'full Reader interface')
        self.bind_pure_helpers()
        self.recount_prerequisites()
        self.validate_body_splices()
        self.groups=d.groups(self.packet)
        self.materialize()
        self.plans=self.register_plan()
        d.same(len(self.owned),37,'registered binary count')
        self.report.update(planned=self.plans,counts=d.decode(self.freeze(PACKET,PUBLIC+'COUNTS.json')),
            frozen_observation_blob=d.blob(self.freeze(PACKET,PUBLIC+'OBSERVATIONS.json')),
            status='registered-unrun',owned_outputs=[str(p) for p in self.owned],
            guard_cost_policy='Frozen RECEIVER.md: full tool hashes initial/final; per-actor identity6, HEAD/tracked and selected/owned input bytes; full namespace discovery at preflight/Source boundaries/final.')
        self.guard('registered-before-first-target',discovery=True,full_tools=True);self.save()

    def bind_pure_helpers(self):
        sources={}
        for section in ('raw_close','Result2_bridge','saved_receipt_recount'):
            for row in self.selection[section]['sources']:
                raw=self.freeze(row['git'],row['path']);exact_object(raw,row,'selected historical helper')
                sources[row['path']]=raw
        self.legacy=pure_module(sources[OLD+'reference.py'],'_recovery_legacy_reference',str(self.root/OLD/'reference.py'))
        self.adapter=selected_functions(sources[ADIR+'adapters.py'],['transform_provider'],{'_legacy':self.legacy},ADIR+'adapters.py')
        self.adapter._legacy=self.legacy
        rt=SimpleNamespace(same=d.same,decode=d.decode,ENV=SAN_ENV)
        self.positive=selected_functions(sources[ADIR+'runtime.py'],['raw_leaf_projection','validate_adapter_receipt'],
            dict(require=d.need,rt=rt,Path=Path,deepcopy=deepcopy,HERE=ADIR,OLD=OLD,PROVIDER=OLD+'preserved/provider.vive',PROFILE=PROFILE,MODES={'sanitized':SAN}),ADIR+'runtime.py')
        self.prereq=selected_functions(sources[OLD+'scopes/runtime_prerequisites.py'],['reader','transport'],
            dict(require=d.need,Path=Path,signal=signal,READER_GATE=self.selection['raw_close']['source_revision'],TRANSPORT_GATE=self.selection['Result2_bridge']['source_revision']),OLD+'scopes/runtime_prerequisites.py')
        # Exact reviewed historical transport constants, without its launcher imports.
        tree=ast.parse(sources[OLD+'scopes/transport/check.py']);constants={}
        for node in tree.body:
            if isinstance(node,ast.Assign) and len(node.targets)==1 and isinstance(node.targets[0],ast.Name) and node.targets[0].id in ('MODES','INPUTS','OUTPUTS'):
                constants[node.targets[0].id]=ast.literal_eval(node.value)
        d.same(set(constants),{'MODES','INPUTS','OUTPUTS'},'missing typed bridge constants')
        self.transport_constants=SimpleNamespace(**constants)
        process_raw=self.freeze(CE8,PROCESS)
        self.process=selected_functions(process_raw,['run_process'],dict(subprocess=subprocess,os=os,signal=signal),PROCESS)
        # run_process has one stdlib import local to its body; its exact dependencies
        # are supplied below, rather than executing any campaign/helper initializer.
        from concurrent.futures import ThreadPoolExecutor
        self.process.ThreadPoolExecutor=ThreadPoolExecutor
        self.freeze(CE8,SOURCE_ACTOR);old_raw=self.freeze(CE8,OLD+'runtime.py');self.freeze(CE8,REFERENCE)
        self.retirement=selected_functions(old_raw,['active_consumers'],dict(require=d.need,Path=Path,os=os,re=re),OLD+'runtime.py')
        self.source_actor=self.root/SOURCE_ACTOR
        # Bind complete current packages and initializers. Ordinary Python/Lean import
        # installation remains trusted; this is explicitly not captured-source loading.
        namespace=[]
        for base in ('surface/compiler','surface/tools'):
            p=self.root/base;d.need(p==p.resolve() and p.is_dir(),'redirected Source package')
            for f in sorted(p.rglob('*')):
                d.need(not f.is_symlink(),'redirected package member')
                if f.is_dir():continue
                raw=regular(f);self.protected[f]=(raw,identity(f));namespace.append(dict(path=str(f),bytes=len(raw),blob=d.blob(raw),identity=identity(f)))
        self.namespace_roots=[self.root/'surface/compiler',self.root/'surface/tools']
        self.namespace_members={str(p):[str(f) for f in sorted(p.rglob('*'))] for p in self.namespace_roots}
        self.report['ordinary_import_namespace']=namespace
        for path in ('surface/__init__.py','surface/compiler/__init__.py','surface/tools/__init__.py'):
            if (self.root/path).exists():self.freeze(self.a.source_revision,path)
        self.bridge=self.keep(self.out/'observer-tree'/OLD/'scopes/transport/result.c',sources[OLD+'scopes/transport/result.c'],'typed-real-pointer-Result2-bridge')
        self.observer=self.keep(self.out/'observer-tree'/ADIR/'observer.c',sources[ADIR+'observer.c'],'physical-cost-close-observer')
        self.keep(self.out/'observer-tree'/OLD/'observer.c',sources[OLD+'observer.c'],'physical-Reader-observer')
        # Actual native headers are a recursively selected complete namespace.
        for f in sorted((self.root/'core/runtime').rglob('*')):
            d.need(not f.is_symlink(),'redirected runtime header namespace')
            if f.is_file():self.freeze(BUILD,f.relative_to(self.root).as_posix())
        self.namespace_roots.append(self.root/'core/runtime')
        self.namespace_members[str(self.root/'core/runtime')]=[str(f) for f in sorted((self.root/'core/runtime').rglob('*'))]

    def recount_prerequisites(self):
        raw=self.external(self.a.raw_close_report,self.selection['raw_close']['receipt'],'raw-close')
        bridge=self.external(self.a.transport_report,self.selection['Result2_bridge']['receipt'],'Result2-bridge')
        self.prereq.reader(raw,self.positive,self.adapter,self.root)
        self.prereq.transport(bridge,self.transport_constants,self.root)
        self.source_apis={}
        for mode,path in [(0,self.a.Source_report),(1,self.a.Source_optimized_report)]:
            record=self.selection['Source_prerequisites']['reports'][mode]
            value=self.external(path,record,'Source-mode-'+str(mode))
            d.same([value[k] for k in ('status','head','compiler_tree','mode','preimport_modules','ordinary_checks','index_constructions','fresh_Core_map_products','off_on_comparisons','process_attempts','projection_attempts','process_audit_events')],
                ['passed-Source-prerequisites-only',self.selection['Source_prerequisites']['git'],COMPILER_TREE,mode,[],12,6,40,20,0,0,0],'selected Source prerequisite contract')
            wanted=[(ed,form,trace) for ed in ('main','wrapper9','shadow') for form in ('seed','candidate') for trace in (False,True)]
            d.same([(r['edition'],r['form'],r['trace']) for r in value['rows']],wanted,'Source prerequisite rows')
            for row in value['rows']:
                edition={'main':'main','wrapper9':'wrapper9-neighbor','shadow':'shadow-neighbor'}[row['edition']]
                version='before' if row['form']=='seed' else 'intended';source=self.freeze(CONTROL,d.SOURCE[(edition,version)])
                d.same(d.blob(source),row['source_blob'],'Source prerequisite source association')
                key=(edition,version)
                if key in self.source_apis:d.same(row['api'],self.source_apis[key],'Source API changed across traces/modes')
                else:self.source_apis[key]=deepcopy(row['api'])
        value=self.external(self.a.Core_admission_report,self.selection['recovery_admission']['receipt'],'Core-admission',metadata=True)
        d.same([value[k] for k in ('status','head','first_failure','actual_build','Core_tree','final_guard')],
            ['passed-Core-admission-and-public-interfaces-only',CONTROL,None,BUILD,CORE_TREE,'passed'],'Core admission prerequisite')
        expected=[('provider','provider.vive',self.provider_interface)]+[(Path(name).stem,name,self.manual['shadow' if name.startswith('shadow') else 'main']) for name in d.CORE.values()]
        d.same(len(value['commands']),14,'complete Core prerequisite actor count')
        for n,(label,name,interface) in enumerate(expected):
            original=self.root/d.FIXTURES/'core-controls'/name;source=self.freeze(CONTROL,d.FIXTURES+'core-controls/'+name)
            for action in ('check','snapshot'):
                command=value['commands'][2*n+(action=='snapshot')]
                d.same([command[k] for k in ('label','argv','exit','validated')],[label+'-'+action,[self.tools['vive' if action=='check' else 'declarations'],'check' if action=='check' else '--snapshot',str(original)],0,True],'Core prerequisite command')
                streams={}
                for channel in ('stdout','stderr'):
                    relative=Path(command[channel]);d.need(not relative.is_absolute() and '..' not in relative.parts,'unsafe prerequisite stream')
                    p=self.a.Core_admission_report.parent/relative;payload=regular(p)
                    self.protected[p]=(payload,identity(p));self.keep(self.out/'prerequisites/Core-streams'/relative,payload,'actual-admission-stream');streams[channel]=payload
                d.same(streams['stderr'],b'','Core prerequisite stderr')
                if action=='check':d.need(streams['stdout'].startswith(b'checked '),'Core prerequisite admission missing')
                else:
                    closure=[[str(original),source.decode()]]
                    if name!='provider.vive':closure.append([str(self.root/d.FIXTURES/'core-controls/provider.vive'),regular(self.reader).decode()])
                    d.same(d.decode(streams['stdout']),dict(version=1,entry=str(original),sources=closure,interface=interface),'complete prerequisite interface/closure')
        self.report['prerequisite_recount']=dict(raw_close_commands=65,raw_close_observations=34,raw_close_retirements=6,Result2_commands=55,Result2_observations=36,padding_refusals=9,Result2_retirements=9,Core_admission_commands=14,Source_modes=[0,1],current_tool_authority='fixed A/B only; raw a603 historical')

    def validate_body_splices(self):
        inventory=d.decode(self.freeze(CONTROL,d.FIXTURES+'candidate-inventory.json'))
        d.same([r['edition'] for r in inventory['editions']],['main','wrapper9','shadow'],'mechanical Source editions')
        self.report['literal_body_splices']=[]
        for item in inventory['editions']:
            edition={'main':'main','wrapper9':'wrapper9-neighbor','shadow':'shadow-neighbor'}[item['edition']]
            before=self.freeze(CONTROL,d.SOURCE[(edition,'before')]);after=self.freeze(CONTROL,d.SOURCE[(edition,'intended')])
            exact_object(before,{'bytes':item['seed_bytes'],'blob':item['seed_blob']},'body seed')
            exact_object(after,{'bytes':item['candidate_bytes'],'sha256':item['candidate_sha256']},'body candidate')
            body=self.freeze(CONTROL,d.FIXTURES+item['body']).decode()
            d.need(body.endswith('}\n') and body.startswith('{'),'literal whole body')
            name='run' if edition=='shadow-neighbor' else 'worker'
            lo,hi=literal_body_span(before.decode(),name)
            d.same(before.decode()[:lo]+body[:-1]+before.decode()[hi:],after.decode(),'candidate is not the exact frozen body splice')
            a,b=literal_body_span(after.decode(),name)
            reverted=after.decode()[:a]+before.decode()[lo:hi]+after.decode()[b:]
            d.same(reverted,before.decode(),'body reversion is not the admitted before whole program')
            self.report['literal_body_splices'].append(dict(edition=edition,function=name,before_blob=d.blob(before),intended_blob=d.blob(after),body_blob=d.blob(body.encode()),reverted_blob=d.blob(reverted.encode()),outside_body_exact=True))

    def materialize(self):
        original=regular(self.reader).decode()
        for g in self.groups:
            directory=self.out/'units'/g['id'];g['directory']=directory
            if g['arm']=='Core':g['core']=self.keep(self.out/'Core'/d.CORE[(g['edition'],g['version'])],self.freeze(CONTROL,g['source']),'exact-handwritten-Core')
            else:g['core']=directory/'generated.vive'
            g['source_path']=self.root/g['source'];g['C']=directory/'generated.c';g['unity']=directory/'unity.c'
            g['binaries']={mode:directory/('native-'+mode) for mode in d.MODES}
            for p in g['binaries'].values():d.need(not p.exists(),'preexisting native output');self.owned.append(p)
            self.keep(g['unity'],'#include "generated.c"\n#include '+json.dumps(str(self.bridge))+'\n#include '+json.dumps(str(self.observer))+'\n','same-TU-typed-native-driver')
            for n,row in enumerate(g['rows'],1):
                root=directory/'Reference'/str(n);script=self.adapter.transform_provider(original,row['provider'])
                proof=self.positive.raw_leaf_projection(original,script,self.legacy)
                row['_script']=self.keep(root/'provider.vive',script,'scripted-raw-leaf-provider')
                row['_client']=root/'client.vive';row['_projection']=root/'projection.json'
                self.report['projections'].append(dict(unit=g['id'],history=row['id'],script=str(row['_script']),raw_leaf_changes=proof,controls=deepcopy(row['provider'])))
        ctrl=self.packet['controls']['ignored_Code64'];self.mutant=deepcopy(ctrl)
        source=self.freeze(CONTROL,d.FIXTURES+'core-controls/after.vive').decode()
        old='close_error:\n  le code 63 else failed\n';new='close_error:\n'
        d.same(source.count(old),1,'mutant guard not unique');mutant=source.replace(old,new,1)
        d.same(mutant.replace(new,old,1),source,'mutant changed extra bytes')
        directory=self.out/'mutant';self.mutant.update(id='ignored-Code64',arm='Core',style='direct',entry='run',directory=directory,
            core=self.keep(self.out/'Core/ignored-Code64.vive',mutant,'admitted-guard-omission-mutant'),C=directory/'generated.c',unity=directory/'unity.c',binaries={'O2':directory/'native-O2'})
        self.mutant['source_path']=self.mutant['core'];self.owned.append(self.mutant['binaries']['O2'])
        self.keep(self.mutant['unity'],'#include "generated.c"\n#include '+json.dumps(str(self.bridge))+'\n#include '+json.dumps(str(self.observer))+'\n','mutant-same-TU-driver')
        row=dict(id='ignored-Code64',inputs=ctrl['inputs'],provider=ctrl['provider'],expected_reference=ctrl['expected_wrong_reference'],expected_native_REPORT=ctrl['expected_wrong_native_REPORT'])
        root=directory/'Reference';script=self.adapter.transform_provider(original,row['provider'])
        proof=self.positive.raw_leaf_projection(original,script,self.legacy)
        row.update(_script=self.keep(root/'provider.vive',script,'mutant-raw-leaf-script'),_client=root/'client.vive',_projection=root/'projection.json')
        self.mutant['rows']=[row];self.report['mutant_recipe']=dict(before_blob=d.blob(source.encode()),after_blob=d.blob(mutant.encode()),old=old,new=new,raw_leaf_changes=proof,source_before_targets=True)

    def register_plan(self):
        plan=d.actor_plan(self.groups);by={g['id']:g for g in [*self.groups,self.mutant]}
        for spec in plan:
            g=by.get(spec.get('group'));kind=spec['kind'];label=spec['label'];argv=None
            if kind=='Source':
                action=spec['action'];modepath=self.out/'python-modes'/(label+'.json')
                argv=[self.tools['python'],'-B',self.source_actor,'--_source',('api' if action.endswith('api') else action),
                    g['source_path'],self.reader,self.out/'snapshots/provider-initial-snapshot.json','--expect-optimize','0','--mode-evidence',modepath]
                if action in ('selected-api','emit'):argv+=['--entry','run']
                if action=='emit':argv+=['--style',g['style'],'--output',g['core']]
                spec['mode_evidence']=str(modepath)
            elif kind in ('check','snapshot'):
                if g:
                    path=g['core']
                    if '-Ref-' in label:
                        row=g['rows'][spec['row']-1];path=row['_script'] if label.endswith('provider-check') else row['_client']
                else:path=self.reader
                argv=[self.tools['vive' if kind=='check' else 'declarations'],'check' if kind=='check' else '--snapshot',path];spec['subject']=str(path)
            elif kind=='Reference':
                row=g['rows'][spec['row']-1]
                argv=[self.tools['lake'],'env',self.tools['lean'],'--run',self.root/REFERENCE,row['_client'],g['entry'],','.join(map(str,row['inputs']))]
            elif kind in ('denial','export'):
                argv=[self.tools['nativeC'],'export',g['core'],g['entry'],'vive_r2_entry']
                cause=spec.get('cause')
                # Mutant declarations share the direct Core denial pair.
                if kind=='denial' and cause is None:cause='missing' if label.endswith('missing') else 'importer';spec['cause']=cause
                grant=None if cause=='missing' else g['source_path'] if cause=='Source' else g['core'] if cause=='importer' else self.reader
                if grant is not None:argv+=['--trust-foreign-module',grant]
            elif kind=='build':
                binary=g['binaries'][spec['mode']];spec['binary']=str(binary)
                argv=[self.tools['cc'],'-std=c11',*d.MODES[spec['mode']],'-Werror=implicit-function-declaration','-Werror=incompatible-pointer-types',
                    '-DVIVE_OBSERVER_REPORT','-DVIVE_R2_INPUT_WORDS=1','-I',self.root/'core/runtime',g['unity'],'-o',binary]
            elif kind=='native':
                binary=g['binaries'][spec['mode']];spec['binary']=str(binary)
                argv=[binary,*d.native_arguments(g['rows'][spec['row']-1])]
            else:raise ValueError('unregistered actor kind')
            spec.update(argv=list(map(str,argv)),cwd=str(self.root/'core' if kind=='Reference' else self.root),
                timeout=300 if kind in ('Reference','build') else 180,environment=deepcopy(self.env))
        return plan

    def fail(self,error,stage):
        row=dict(stage=stage,type=type(error).__name__,message=str(error))
        if self.report['first_failure'] is None:self.report['first_failure']=deepcopy(row)
        self.report['failures'].append(row);self.report['status']='failed-scoped-recovery-runtime';self.save()

    def run(self,spec):
        self.stage=spec['label'];kind=spec['kind'];source=kind=='Source'
        self.guard('before:'+self.stage,discovery=source)
        if kind=='native':
            path=Path(spec['binary']);d.need(path in self.built,'native output lacks completed producer')
            d.same(identity(path),self.built[path]['identity'],'native executable changed')
        if kind=='build':d.need(not Path(spec['binary']).exists() and not Path(spec['binary']).is_symlink(),'stale native build output')
        command=deepcopy(spec);command.update(outcome='attempted',validated=False)
        self.report['commands'].append(command);self.save()
        started=time.monotonic();done=None
        try:
            done=self.process.run_process(spec['argv'],cwd=spec['cwd'],timeout=spec['timeout'],env=spec['environment'],binary=True)
        except BaseException as e:
            command.update(outcome=type(e).__name__,elapsed=time.monotonic()-started)
            self.streams(command,getattr(e,'stdout',b'') or b'',getattr(e,'stderr',b'') or b'');self.save();raise
        finally:
            if kind=='build':
                path=Path(spec['binary'])
                if path.exists() or path.is_symlink():
                    item=facts(path);d.need(path.stat().st_uid==os.getuid() and path.stat().st_nlink==1,'unowned produced output')
                    item['completed_build']=done is not None and done.returncode==0
                    self.built[path]=item;self.report['built_outputs'].append(deepcopy(item));self.save()
        command.update(outcome='completed',returncode=done.returncode,elapsed=time.monotonic()-started)
        self.streams(command,done.stdout,done.stderr);self.save()
        self.guard('after:'+self.stage,discovery=source)
        if kind=='denial':
            d.need(type(done.returncode) is int and done.returncode==1 and done.stdout==b'' and b'requires host trust' in done.stderr,'grant denial failed for another cause')
        else:d.need(type(done.returncode) is int and done.returncode==0 and done.stderr==b'','actor process failure is not a modeled trap: '+self.stage)
        return done

    def streams(self,command,stdout,stderr):
        for key,raw in [('stdout',stdout),('stderr',stderr)]:
            if isinstance(raw,str):raw=raw.encode()
            path=self.out/'commands'/command['label']/(key+'.bin')
            self.keep(path,raw,'actual-'+key)
            command[key]=dict(path=str(path),bytes=len(raw),blob=d.blob(raw))

    def snapshot(self,spec,done,g):
        path=Path(spec['subject']);text=regular(path).decode()
        if g:
            closure=[[str(path),text],[str(self.reader),regular(self.reader).decode()]]
            interface=(self.manual['shadow' if g.get('edition')=='shadow-neighbor' else 'main'] if g['arm']=='Core' else source_interface(text,self.provider_interface,g['style']))
        else:closure=[[str(self.reader),text]];interface=self.provider_interface
        expected=dict(version=1,entry=str(path),sources=closure,interface=interface)
        value=d.decode(done.stdout);d.same(value,expected,'full actual snapshot/ordered closure differs')
        snapshot=self.keep(self.out/'snapshots'/(spec['label']+'.json'),canonical(value),'full-fresh-actual-Core-snapshot')
        if g:
            g['snapshot']=snapshot
            self.report['units'].append(dict(id=g['id'],arm=g['arm'],style=g['style'],entry=g['entry'],source=str(g['source_path']),Core=str(g['core']),snapshot=str(snapshot),interface=deepcopy(value['interface'])))

    def prepare_projection(self,g,row):
        if row['_client'].exists():return
        text,proof=d.project_import(regular(g['core']).decode(),g['core'],row['_client'],self.reader,row['_script'])
        self.keep(row['_client'],text,'reversible-import-only-Reference-client')
        self.keep(row['_projection'],canonical(proof),'import-only-projection-proof')
        self.report['projections'].append(dict(unit=g['id'],history=row['id'],client_projection=proof))

    def dispatch(self,spec,done,g):
        kind=spec['kind']
        if kind=='check':d.need(done.stdout.startswith(b'checked '),'actual Core admission missing')
        elif kind=='snapshot':self.snapshot(spec,done,g)
        elif kind=='Source':
            modepath=Path(spec['mode_evidence']);mode=d.decode(regular(modepath))
            d.same(mode,dict(optimization=0,expected=0,interpreter=self.tools['python'],dont_write_bytecode=True,compiler_modules_loaded=[]),'Source preimport mode did not match')
            self.retain(modepath,'actual-Source-preimport-mode')
            value=d.decode(done.stdout);action=spec['action']
            if action=='check':
                # The normal checked graph includes three resource declarations
                # as well as the authored bodies (one shadow body, three others).
                d.same(value,dict(status='checked',ownership_validated=True,profile='scalar-0',functions=4 if g['edition']=='shadow-neighbor' else 6,core_admission='not-run',experimental_word_outcomes=False),'Source full normal check contract')
            elif action.endswith('api'):
                expected=self.source_apis[(g['edition'],g['version'])]
                d.same(value,selected_api(expected) if action=='selected-api' else expected,'Source full/selected API contract')
                self.keep(self.out/'APIs'/(spec['label']+'.json'),canonical(value),'full-actual-Source-API')
            elif action=='emit':
                d.same(value,dict(status='emitted',core_admission='not-run',experimental_word_outcomes=False),'Source emission result')
                self.retain(g['core'],'fresh-Source-Core-product')
                path=g['core'].with_suffix('.map.json');mapping=d.decode(regular(path))
                d.need(type(mapping) is dict and set(mapping)=={'mappings'} and type(mapping['mappings']) is list and len(mapping['mappings'])>0,'complete Source map missing')
                self.retain(path,'complete-Source-map')
        elif kind in ('Reference','native'):
            row=g['rows'][spec['row']-1]
            expected=row['expected_reference' if kind=='Reference' else 'expected_native_REPORT']
            actual=d.observation(kind,done.stdout,done.stderr,done.returncode,expected)
            self.report['observations'].append(dict(unit=g['id'],history=row['id'],cohort=row.get('cohort','informed-mutant-control'),version=g.get('version'),backend=kind,mode=spec.get('mode'),actual=actual,expected_packet_blob=self.report['frozen_observation_blob'],expected_key='controls.ignored_Code64' if g is self.mutant else row['id']+'/'+row['version']))
            if g is self.mutant:
                intended=next(r for r in self.packet['rows'] if r['id'].startswith('A03') and r['version']=='intended')
                d.need(not d.equal(actual,intended['expected_reference' if kind=='Reference' else 'expected_native_REPORT']),'ignored-Code64 mutant was not detected')
                self.report['controls'].append(dict(control='ignored-Code64',backend=kind,actual=actual,intended_rejected=True))
            elif g['id']=='main-before-inline' and row['id'].startswith('R03'):
                intended=next(r for r in self.packet['rows'] if r['id']==row['id'] and r['version']=='intended')
                d.need(not d.equal(actual,intended['expected_reference' if kind=='Reference' else 'expected_native_REPORT']),'wrong-keep reversal was not detected')
                self.report['controls'].append(dict(control='wrong-keep-reversion',backend=kind,mode=spec.get('mode'),alias=spec['label'],actual=actual,intended_rejected=True,new_execution=False))
        elif kind=='export':
            text=done.stdout.decode('utf-8');d.c_abi(text)
            self.keep(g['C'],done.stdout,'actual-declaring-provider-granted-C-export')
        elif kind=='build':
            binary=Path(spec['binary']);d.need(self.built[binary]['completed_build'] is True and regular(binary)[:4]==b'\x7fELF','completed native ELF missing')
        elif kind!='denial':raise ValueError('unhandled planned actor')
        self.report['commands'][-1]['validated']=True;self.save()

    def retire(self,path,label):
        if not path.exists() and not path.is_symlink():return
        d.need(path in self.owned and path in self.built,'output lacks registered producer facts')
        before=self.built[path];d.same(facts(path),before_without_completion(before),'owned executable changed before retirement')
        d.need(path.stat().st_uid==os.getuid() and path.stat().st_nlink==1,'unsafe owned output')
        inspections=[];active=None
        for attempt in range(4):
            d.same(facts(path),before_without_completion(before),'output changed during consumer inspection')
            try:active=self.retirement.active_consumers(path,inspections);break
            except ValueError as e:
                if not str(e).startswith('cannot inspect same-UID process identity before output retirement: ') or attempt==3:raise
                self.report.setdefault('retirement_inspection_retries',[]).append(dict(path=str(path),attempt=attempt+1,wait_ms=25,reason=str(e)));self.save();time.sleep(0.025)
        d.same(active,[],'active native executable; retain it')
        d.same(facts(path),before_without_completion(before),'output changed after consumer check')
        path.unlink()
        d.need(not path.exists() and not path.is_symlink(),'owned ELF remains')
        self.report['cleanup'].append(dict(path=str(path),after=label,built=deepcopy(before),inspections=inspections,consumers=active,removed=True,absent=True,
            scope='Same-UID executable/cmdline/status observations after waited process-group completion, not complete shared-library mapping surveillance.'))
        self.save()

    def execute(self):
        lookup={g['id']:g for g in [*self.groups,self.mutant]}
        self.report['status']='running-scoped-recovery-runtime';self.save()
        for spec in self.plans:
            g=lookup.get(spec.get('group'))
            if g and '-Ref-' in spec['label']:self.prepare_projection(g,g['rows'][spec['row']-1])
            done=self.run(spec);self.dispatch(spec,done,g)
            if spec['kind']=='native' and spec['row']==len(g['rows']):self.retire(Path(spec['binary']),spec['label'])
        d.same([len(self.report['commands']),sum(x['validated'] for x in self.report['commands'])],[662,662],'incomplete actor plan')
        d.same({kind:sum(x['kind']==kind for x in self.report['commands']) for kind in d.EXPECTED},d.EXPECTED,'incomplete actor inventory')
        d.same([sum(x['backend']==k for x in self.report['observations']) for k in ('Reference','native')],[97,193],'incomplete fresh observations')
        d.same([len(self.report['units']),len(self.built),len(self.report['cleanup'])],[19,37,37],'incomplete artifacts or cleanup')
        d.same([sum(c['control']==name for c in self.report['controls']) for name in ('wrong-keep-reversion','ignored-Code64')],[3,2],'missing admitted mutation controls')
        self.guard('final',discovery=True,full_tools=True)
        self.report.update(status='passed-finite-scoped-recovery-runtime',completed_actors=662,validated_actors=662,primary_commands=652,mutant_commands=10,
            Reference=97,native=193,retired_outputs=37,remaining_outputs=[],tool_artifacts_final=deepcopy(self.toolfacts),
            reclaimed_allocated_bytes=sum(x['built']['allocated_bytes'] for x in self.report['cleanup']))
        self.save()

    def cleanup(self):
        for path in self.owned:
            if path.exists() or path.is_symlink():
                try:self.retire(path,'finally:'+self.stage)
                except BaseException as error:self.fail(error,'cleanup:'+str(path))
        self.report['remaining_outputs']=[str(p) for p in self.owned if p.exists() or p.is_symlink()];self.save()


def before_without_completion(value):
    return {k:v for k,v in value.items() if k!='completed_build'}


def main(argv=None):
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--source-revision',required=True)
    p.add_argument('--prerequisites-git',required=True);p.add_argument('--prerequisites-blob',required=True)
    for flag in ('artifacts','build-report','raw-close-report','transport-report','Source-report','Source-optimized-report','Core-admission-report'):
        p.add_argument('--'+flag,type=Path,required=True)
    args=p.parse_args(argv)
    for key,val in vars(args).items():
        if isinstance(val,Path):setattr(args,key,val.absolute())
    r=Receiver(args)
    try:r.preflight();r.execute()
    except BaseException as error:r.fail(error,r.stage)
    finally:r.cleanup()
    d.need(r.report['status']=='passed-finite-scoped-recovery-runtime' and not r.report['failures'] and not r.report['remaining_outputs'],'qualification failed; preserve first report/streams')
    print(json.dumps(dict(status=r.report['status'],commands=662,Reference=97,native=193,retired=37),sort_keys=True))


if __name__=='__main__':main()
