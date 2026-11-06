#!/usr/bin/env python3
"""Finite normal Surface/Core/Reference/C latch qualification; no cost stage.

Intended public location: surface/tests/count-iteration/latch/runtime.py.
Fixture literals are read from immutable Git; no expected answer is evaluated.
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

sys.dont_write_bytecode=True
if len(sys.argv)>1 and sys.argv[1]=='--_exec':
    resource.setrlimit(resource.RLIMIT_CORE,(0,0))
    os.execv(sys.argv[2],sys.argv[2:])

ROOT=next(p for p in Path(__file__).resolve().parents
          if (p/'AGENTS.md').is_file() and (p/'surface/vive').is_file())
FIXTURES='surface/tests/count-iteration/latch/'
FREEZE='352bc8e73f4b534e47fd8f2cbcdb916f50dc438b'
CORE_BUILD='d849cd99a4ea858dd157f01205877370f6e8599e'
CORE_TREE='e6ddfac4a3e3a23ee3cd062c166caba765d748ad'
POSITIVE='surface/authoring/count-resource/runtime.py'
OLD='surface/tests/resources/count-iteration/runtime.py'
PROCESS='surface/tests/cross_layer/processes.py'
ABI='surface/tests/resources/count-iteration/contract.py'
REFERENCE='surface/tests/results/Reference.lean'
MODES={'O0':['-O0'],'O2':['-O2'],'sanitized':['-O1','-g',
    '-fsanitize=address,undefined','-fno-sanitize-recover=all','-fno-omit-frame-pointer']}
ENV={'ASAN_OPTIONS':'detect_leaks=1:halt_on_error=1:abort_on_error=1',
     'UBSAN_OPTIONS':'halt_on_error=1:print_stacktrace=1'}
PASSED='passed-finite-normal-for-latch-25-inline-shared'
FAILED='failed-finite-normal-for-latch'
BUILD_TARGETS=['Vive','vive','nativeC','nativeRust','nativeOwn','declarations']

CALLER=r'''#include <stdbool.h>
#include <stdint.h>
#include <inttypes.h>
#include <stdio.h>
#include <stdlib.h>
extern bool vive_loop(uint64_t, uint64_t *);
static bool decimal(const char *s, uint64_t *out) {
    if (!s || !*s) return false;
    uint64_t value = 0;
    for (const unsigned char *p=(const unsigned char *)s; *p; ++p) {
        if (*p<'0' || *p>'9') return false;
        unsigned digit=*p-'0';
        if (value>(UINT64_MAX-digit)/10) return false;
        value=value*10+digit;
    }
    *out=value; return true;
}
int main(int argc, char **argv) {
    uint64_t input;
    if (argc!=2 || !decimal(argv[1],&input)) return 2;
    uint64_t output=91;
    bool ok=vive_loop(input,&output);
    printf("{\"ok\":%s,\"words\":[",ok?"true":"false");
    if (ok) printf("%" PRIu64,output);
    printf("],\"outputs_before\":[91],\"outputs_after\":[%" PRIu64 "]}\n",output);
    if (fflush(stdout)==EOF || ferror(stdout)) return 3;
    return 0;
}
'''


def require(value,message):
    if not value: raise ValueError(message)


def load(path,name):
    require(path.resolve()==path and not path.is_symlink(),'redirected helper')
    spec=importlib.util.spec_from_file_location(name,path)
    require(spec is not None and spec.loader is not None,'missing helper loader')
    module=importlib.util.module_from_spec(spec); sys.modules[name]=module
    spec.loader.exec_module(module)
    require(Path(module.__file__).resolve()==path,'loaded helper origin changed')
    return module


def native_literal(row):
    """Only the authored literal's scalar publication codec, never its program."""
    answer=row['expected']
    return dict(ok=answer['ok'],words=deepcopy(answer['words']),outputs_before=[91],
                outputs_after=deepcopy(answer['words']) if answer['ok'] else [91])


def api_literal(entry,writeback=False):
    domain='High' if entry=='high' else 'Zero' if entry=='zero' else 'N'
    result='High' if entry=='high' else 'Total'
    ranges={'N':[0,3],'Zero':[0,0],'High':[0,4294967295],'Total':[0,255]}
    value=dict(profile='scalar-0',module='latch_writeback' if writeback else 'latch_review',
        domains={n:ranges[n] for n in sorted({domain,result})},
        functions={entry:dict(parameters=[['n',domain]],result=result)})
    canonical=json.dumps(value,sort_keys=True,separators=(',',':'))
    return dict(value,fingerprint=hashlib.sha256(canonical.encode()).hexdigest())


def check_api(actual,entry,writeback,same):
    same(actual,api_literal(entry,writeback),'actual Source API differs from independent declaration')


def check_native(actual,row,same):
    same(actual,native_literal(row),'native scalar/result sentinel mismatch')


def check_reference(actual,rows,same):
    same(actual,[dict(inputs=row['inputs'],**row['expected']) for row in rows],
         'Reference literal mismatch, ordinary false or true Fault changed')


def group_rows(cases):
    require(len(cases['cases'])==24 and len(cases['writeback_cases'])==1,'changed25 literal rows')
    require(len({r['id'] for r in [*cases['cases'],*cases['writeback_cases']]})==25,
            'duplicate literal case ID')
    groups=[]
    for writeback,rows in ((False,cases['cases']),(True,cases['writeback_cases'])):
        for entry in dict.fromkeys(r['entry'] for r in rows):
            selected=[deepcopy(r) for r in rows if r['entry']==entry]
            for row in selected:
                answer=row['expected']
                require(len(row['inputs'])==1 and all(type(n) is int and 0<=n<2**64 for n in row['inputs']),
                        'invalid callable input words')
                require(type(answer['ok']) is bool and answer['fault'] is None and
                        len(answer['words'])==(1 if answer['ok'] else 0),'invalid manual scalar literal')
            groups.append(dict(entry=entry,writeback=writeback,rows=selected))
    require(len(groups)==16,'changed16 scalar entry groups')
    return groups


def receiver_class(retirement):
    rt=retirement.rt

    class Receiver(retirement.Qualifier):
        """Reuse only reviewed retirement/identity and atomic record utilities.

        This initializer/guard deliberately has no historical tool baseline,
        owner fixture setup, owner ABI validator or historical Core build pin.
        """
        def __init__(self,args,tools,processes,abi):
            self.args,self.tools=args,tools
            self.h={'processes':processes}
            self.abi=abi
            self.out=args.artifacts.absolute()
            require(self.out.resolve()==self.out and self.out.is_relative_to(ROOT/'.local') and
                    self.out!=ROOT/'.local','use a fresh canonical .local task directory')
            self.out.mkdir(mode=0o700,parents=False,exist_ok=False)
            self.protected={}; self.owned=[]; self.binary_facts={}; self.retired=set()
            self.receipts={}; self.units=[]; self.validated=[]
            self.tool_files={}
            for name in dict.fromkeys([*tools.values(),*(str(ROOT/'core/.lake/build/bin'/n)
                                                       for n in ('vive','declarations','nativeC'))]):
                p=Path(name); s=p.stat()
                require(stat.S_ISREG(s.st_mode) and os.access(p,os.X_OK),'unsafe executable tool')
                self.tool_files[p]=[s.st_dev,s.st_ino,s.st_size,s.st_mtime_ns,stat.S_IMODE(s.st_mode)]
            self.data=dict(format='normal-for-latch-qualification-1',status='running',phase=args.phase,
                source_revision=args.source_revision,fixture_revision=args.fixture_revision,
                core_tools_built_from=args.core_tools_built_from,tools=tools,
                artifacts_relative=self.out.relative_to(ROOT).as_posix(),commands=[],git_commands=[],
                guards=[],files=[],cleanup=[],retirement_inspection_retries=[],failures=[],first_failure=None,
                source_inputs=[],source_objects={},observations=[],APIs=[],validated_stages=[],
                tool_files={self.norm(p):v for p,v in self.tool_files.items()},remaining_outputs=[],
                environment=deepcopy(ENV),
                counts_executed=False,guard_elision_claim=False,
                limits='Finite normal scalar/call-writeback observations. Raw callable domain refusals '
                    'are not Source literal admission. No native theorem, generic range certificate, '
                    'MAX32 terminal-latch execution, performance, token or whole-agent claim.')
            self.save()

        def guard(self,phase):
            rt.same(self.git('rev-parse','HEAD').strip(),self.args.source_revision,'HEAD changed')
            paths=['core','surface/compiler','surface/tools','surface/vive',FIXTURES.rstrip('/'),
                   'surface/__init__.py',POSITIVE,OLD,PROCESS,ABI,REFERENCE,
                   Path(__file__).resolve().relative_to(ROOT).as_posix()]
            rt.same(self.git('status','--porcelain','--',*paths),'','dirty qualification dependency')
            initializer=ROOT/'surface/__init__.py'
            require(not initializer.exists() and not initializer.is_symlink(),
                    'unreviewed Surface namespace initializer')
            rt.no_initializers()
            for p,facts in self.tool_files.items():
                s=p.stat()
                require(stat.S_ISREG(s.st_mode),'redirected tool')
                rt.same([s.st_dev,s.st_ino,s.st_size,s.st_mtime_ns,stat.S_IMODE(s.st_mode)],facts,
                        'tool changed during qualification')
            for p,text in self.protected.items(): rt.same(self.regular(p),text,'protected bytes changed')
            for p,(text,facts) in self.receipts.items():
                s=p.lstat()
                require(p.resolve()==p and stat.S_ISREG(s.st_mode),'redirected build receipt')
                rt.same([s.st_dev,s.st_ino,s.st_size,s.st_mtime_ns,stat.S_IMODE(s.st_mode)],facts,
                        'build receipt identity changed')
                rt.same(p.read_text(),text,'build receipt bytes changed')
            for p,facts in self.binary_facts.items():
                if p not in self.retired: rt.same(self.binary_identity(p),facts,'owned executable changed')
            self.data['guards'].append(dict(phase=phase,protected=len(self.protected)))
            self.save()

        def fail(self,error,stage):
            item=dict(stage=stage,type=type(error).__name__,message=self.norm(error))
            if self.data['first_failure'] is None: self.data['first_failure']=deepcopy(item)
            self.data['failures'].append(item); self.data['status']=FAILED; self.save()

        def bind(self,revision,path):
            text=self.git('show',revision+':'+path)
            rt.same(self.regular(ROOT/path),text,'frozen/current input differs: '+path)
            self.protected[ROOT/path]=text
            self.data['source_inputs'].append(dict(path=path,revision=revision,
                blob=self.git('rev-parse',revision+':'+path).strip(),text=text))
            self.save(); return text

        def setup(self):
            rt.same(self.args.fixture_revision,FREEZE,'changed independent fixture freeze')
            rt.same(self.args.core_tools_built_from,CORE_BUILD,'unreviewed actual Core build')
            rt.same(self.git('rev-parse',CORE_BUILD+':core').strip(),CORE_TREE,'build Core tree mismatch')
            delta=self.git('diff','--name-only',CORE_BUILD,self.args.source_revision,'--','core').splitlines()
            require(set(delta)<=set(['core/spec/SPEC.md','core/spec/SPEC.html']),
                    'Core differs beyond reviewed editorial specs; rebuild/review first')
            self.data['reviewed_core_delta']=delta
            own=Path(__file__).resolve().relative_to(ROOT).as_posix()
            for path in (own,POSITIVE,OLD,PROCESS,ABI,REFERENCE): self.bind(self.args.source_revision,path)
            self.data['helper_inventory']=[own,POSITIVE,OLD,PROCESS,ABI,REFERENCE]
            for path in ('core','surface/compiler','surface/tools','surface/vive'):
                self.data['source_objects'][path]=self.git('rev-parse',self.args.source_revision+':'+path).strip()
            texts={name:self.bind(FREEZE,FIXTURES+name) for name in
                ('program.vive','cases.json','rejections.json','writeback-client.vive',
                 'writeback-provider.vive','CONTRACT.md')}
            self.input_dir=self.out/'inputs'
            for name,text in texts.items(): self.retain(self.input_dir/name,text,role='frozen-independent-fixture')
            self.retain(self.out/'caller.c',CALLER,role='typed-one-input-native-caller')
            self.groups=group_rows(rt.decode(texts['cases.json']))
            self.rejections=rt.decode(texts['rejections.json'])['cases']
            require(len(self.rejections)==4 and len({x['id'] for x in self.rejections})==4,
                    'changed source refusal inventory')
            for row in self.rejections:
                self.retain(self.out/'refusals'/(row['id']+'.vive'),row['source']+'\n',
                            role='independent-source-refusal',case=row['id'])
            report=self.args.build_report.absolute(); s=report.lstat()
            require(report.resolve()==report and stat.S_ISREG(s.st_mode) and s.st_uid==os.getuid(),
                    'unsafe actual Core build receipt')
            text=report.read_text(); build=rt.decode(text)
            rt.same((build['status'],build['source_revision'],build['actual_core_tools_built_from'],
                     build['core_tree'],build['targets'],build['failures']),
                    ('built-current-integrated-Core',CORE_BUILD,CORE_BUILD,CORE_TREE,BUILD_TARGETS,[]),
                    'actual integrated-Core build receipt differs from explicit reviewed provenance')
            rt.same([x['target'] for x in build['commands']],BUILD_TARGETS,'missing build target receipt')
            for command in build['commands']:
                require(command['outcome']=='completed' and command['returncode']==0,
                        'actual Core build did not complete')
                rt.same(command['argv'][1:],['build',command['target']],
                        'actual build receipt target/command mismatch')
            self.receipts[report]=(text,[s.st_dev,s.st_ino,s.st_size,s.st_mtime_ns,stat.S_IMODE(s.st_mode)])
            self.retain(self.out/'prerequisites/core-build.json',text,role='reviewed-integrated-Core-build-receipt')
            self.data['build_provenance_review']=dict(source=CORE_BUILD,core_tree=CORE_TREE,
                review_owner='Shahzad/Codex',report=self.norm(report),
                basis='Explicit owner-reviewed actual integrated build receipt, completed targets, '
                    'Git/source delta and guarded live tool identities; no independent rebuild or cryptographic source-build claim.')
            for style in ('inline','shared'):
                for group in self.groups:
                    ident=style+'-'+('writeback-' if group['writeback'] else '')+group['entry']
                    self.units.append(dict(group,id=ident,style=style,directory=self.out/'units'/ident))
            self.plan=plan(self); self.data['planned_actors']=self.normalize(self.plan)
            self.data['coverage']=dict(commands=len(self.plan),scalar_histories=24,writeback_histories=1,
                entries=16,styles=2,Source_checks=2,APIs=16,Source_refusals=4,Source_emissions=32,
                Core_admissions=33,Core_snapshots=33,Reference_batches=32,Reference=50,
                C_exports=32,C_builds=96,native=150,retirements=96)
            self.save()

        def normalize(self,value): return rt.decode(self.norm(json.dumps(value,allow_nan=False)))

        def run(self,spec):
            self.guard('before:'+spec['label'])
            binary=Path(spec['binary']) if spec.get('binary') else None
            if spec['kind']=='build':
                require(not binary.exists() and not binary.is_symlink(),'preexisting owned output')
                self.owned.append(binary)
            argv=list(map(str,spec['argv']))
            command=dict(label=spec['label'],kind=spec['kind'],argv=argv,
                launcher_argv=[self.tools['python'],str(Path(__file__).resolve()),'--_exec',*argv],
                cwd=str(spec.get('cwd',ROOT)),timeout=300,outcome='attempted')
            command['environment']=deepcopy(ENV)
            self.data['commands'].append(command); self.save()
            try:
                result=self.h['processes'].run_process(command['launcher_argv'],cwd=command['cwd'],
                    timeout=300,env={**os.environ,**ENV})
            except BaseException as error:
                command.update(outcome='exception',message=self.norm(error),
                    stdout=self.norm(getattr(error,'stdout','') or ''),
                    stderr=self.norm(getattr(error,'stderr','') or '')); self.save(); raise
            finally:
                if spec['kind']=='build' and binary.exists(): self.binary_facts[binary]=self.binary_identity(binary)
            command.update(outcome='completed',returncode=result.returncode,
                stdout=self.norm(result.stdout),stderr=self.norm(result.stderr)); self.save()
            self.guard('after:'+spec['label'])
            expected=2 if spec['kind']=='refusal' else 0
            require(type(result.returncode) is int and result.returncode==expected,
                    'process failed instead of intended semantic outcome: '+spec['label'])
            if expected:
                require(not result.stdout,'source refusal wrote stdout')
                value=rt.decode(result.stderr)
                rt.same((value['status'],value['diagnostic']['code']),('rejected',spec['code']),
                        'unrelated Source refusal or tool error')
                require(type(value['diagnostic']['line']) is int and value['diagnostic']['line']>0 and
                        type(value['diagnostic']['column']) is int and value['diagnostic']['column']>0,
                        'source refusal lost original span')
            else: require(not result.stderr,'unexpected successful actor stderr')
            return result.stdout

    return Receiver


def library_options(r,writeback):
    return (['--core-library',str(r.input_dir/'writeback-provider.vive'),
             '--lake',r.tools['lake'],'--core-query','compiled'] if writeback else [])


def plan(r):
    specs=[]; core=ROOT/'core/.lake/build/bin'; surface=[r.tools['python'],ROOT/'surface/vive']
    def add(label,kind,argv,**facts): specs.append(dict(label=label,kind=kind,argv=list(map(str,argv)),**facts))
    add('lean-version','version',[r.tools['lake'],'env','lean','--version'],cwd=str(ROOT/'core'))
    add('cc-version','version',[r.tools['cc'],'--version'])
    provider=r.input_dir/'writeback-provider.vive'
    add('writeback-provider-check','admit',[core/'vive','check',provider])
    add('writeback-provider-snapshot','provider-snapshot',[core/'declarations','--snapshot',provider])
    for writeback in (False,True):
        source=r.input_dir/('writeback-client.vive' if writeback else 'program.vive')
        add('writeback-check' if writeback else 'program-check','Source-check',
            [*surface,'check',source,*library_options(r,writeback)])
    for group in r.groups:
        source=r.input_dir/('writeback-client.vive' if group['writeback'] else 'program.vive')
        add(('writeback-' if group['writeback'] else '')+group['entry']+'-api','api',
            [*surface,'api',source,'--entry',group['entry'],*library_options(r,group['writeback'])],
            entry=group['entry'],writeback=group['writeback'])
    for row in r.rejections:
        add(row['id']+'-refuse','refusal',
            [*surface,'check',r.out/'refusals'/(row['id']+'.vive')],code=row['expected_code'])
    for unit in r.units:
        ident=unit['id']; directory=unit['directory']; corefile=directory/'generated.vive'
        source=r.input_dir/('writeback-client.vive' if unit['writeback'] else 'program.vive')
        add(ident+'-emit','emit',[*surface,'emit-core-export',source,'--entry',unit['entry'],
            '--calls',unit['style'],'--export-name','surface_export','--output',corefile,
            '--map',directory/'source-map.json',*library_options(r,unit['writeback'])],unit=ident)
        add(ident+'-check','admit',[core/'vive','check',corefile],unit=ident)
        add(ident+'-snapshot','snapshot',[core/'declarations','--snapshot',corefile],unit=ident)
        add(ident+'-Reference','Reference',[r.tools['lake'],'env','lean','--run',ROOT/REFERENCE,
            corefile,'surface_export',*(','.join(map(str,row['inputs'])) for row in unit['rows'])],
            unit=ident,cwd=str(ROOT/'core'))
        add(ident+'-export','export',[core/'nativeC','export',corefile,'surface_export','vive_loop'],unit=ident)
        for mode,flags in MODES.items():
            binary=directory/(mode+'.bin')
            add(ident+'-'+mode+'-build','build',[r.tools['cc'],'-std=c11',*flags,
                '-I',ROOT/'core/runtime',directory/'generated.c',r.out/'caller.c','-o',binary],
                unit=ident,binary=str(binary))
            for index,row in enumerate(unit['rows']):
                add(ident+'-'+mode+'-'+row['id'],'native',[binary,*map(str,row['inputs'])],
                    unit=ident,case=row['id'],binary=str(binary),retire=index==len(unit['rows'])-1)
    require(len(specs)==432 and len({x['label'] for x in specs})==432,'changed bounded actor plan')
    return specs


def execute(r):
    rt=r.rt
    for spec in r.plan:
        r.current_stage=spec['label']
        unit=next((x for x in r.units if x['id']==spec.get('unit')),None)
        if spec['kind']=='emit': unit['directory'].mkdir(mode=0o700,parents=True,exist_ok=False)
        text=r.run(spec); kind=spec['kind']
        if kind=='Source-check':
            value=rt.decode(text)
            rt.same((value['status'],value['profile'],value['core_admission']),
                    ('checked','scalar-0','not-run'),'Source check boundary changed')
        elif kind=='api':
            value=rt.decode(text); check_api(value,spec['entry'],spec['writeback'],rt.same)
            r.data['APIs'].append(dict(entry=spec['entry'],writeback=spec['writeback'],actual=value))
        elif kind=='emit':
            rt.same(text,'','file emission wrote stdout')
            r.retain(unit['directory']/'generated.vive',role='fresh-Surface-emission',unit=unit['id'])
            r.retain(unit['directory']/'source-map.json',role='actual-Source-map',unit=unit['id'])
            mapping=rt.decode(r.regular(unit['directory']/'source-map.json'))
            require(mapping['mappings'] and mapping['source']==
                ('writeback-client.vive' if unit['writeback'] else 'program.vive'),'missing Source map')
        elif kind=='provider-snapshot':
            value=rt.decode(text)
            rt.same(value['sources'],[[str(r.input_dir/'writeback-provider.vive'),
                r.regular(r.input_dir/'writeback-provider.vive')]],'provider snapshot source mismatch')
            procs=value['interface']['procedures']
            require(len(procs)==1 and procs[0]['name']=='probe','provider graph changed')
            subject=procs[0]
            require(all(not subject[k] for k in ('params','keyParams','orderParams')) and
                [x['name'] for x in subject['formals']]==['value','result'],
                'writeback provider names/generic signature changed')
            rt.same([{k:f[k] for k in ('ty','entry','ok','err')} for f in subject['formals']],
                [dict(ty=dict(kind='word'),entry=True,ok=True,err=True),
                 dict(ty=dict(kind='word'),entry=False,ok=True,err=True)],'actual scalar writeback ABI changed')
            require(not subject['formals'][0].get('valueInput'),'provider scalar became readonly/val')
        elif kind=='snapshot':
            value=r.normalize(rt.decode(text)); path=r.norm(unit['directory']/'generated.vive')
            rt.same((value['version'],value['entry']),(1,path),'checked graph identity changed')
            rt.same(value['sources'],rt.checked_sources(path,r.data['files']),
                    'snapshot not bound to exact retained graph')
            r.abi.check_abi(value['interface'],dict(style=unit['style'],rows=unit['rows'],outputs=1))
        elif kind=='Reference':
            values=[rt.decode(line) for line in text.splitlines()]
            check_reference(values,unit['rows'],rt.same)
            for row,value in zip(unit['rows'],values):
                r.data['observations'].append(dict(backend='Reference',unit=unit['id'],case=row['id'],actual=value))
        elif kind=='export':
            rt.check_c_abi(text,dict(rows=unit['rows'],outputs=1))
            r.retain(unit['directory']/'generated.c',text,role='actual-nativeC-export',unit=unit['id'])
        elif kind=='native':
            row=next(x for x in unit['rows'] if x['id']==spec['case']); value=rt.decode(text)
            check_native(value,row,rt.same)
            r.data['observations'].append(dict(backend='native',unit=unit['id'],case=row['id'],
                mode=Path(spec['binary']).stem,actual=value))
            if spec['retire']: r.retire(Path(spec['binary']),spec['label'])
        elif kind=='build':
            rt.same(text,'','C compiler wrote stdout')
            require(Path(spec['binary']) in r.binary_facts,'build did not create an identified owned output')
        elif kind=='admit': require(text.startswith('checked '),'missing public Core admission')
        elif kind=='version': require(bool(text.strip()),'tool version missing')
        r.validated.append(spec['label']); r.data['validated_stages'].append(spec['label']); r.save()


def finish(r):
    rt=r.rt
    rt.same(r.data['validated_stages'],[x['label'] for x in r.plan],'missing validated stage')
    require(len(r.data['commands'])==432 and len(r.data['APIs'])==16 and
        sum(x['backend']=='Reference' for x in r.data['observations'])==50 and
        sum(x['backend']=='native' for x in r.data['observations'])==150 and
        len(r.data['cleanup'])==96 and r.data['remaining_outputs']==[] and
        r.data['failures']==[] and r.data['first_failure'] is None,'incomplete finite latch qualification')
    for item in r.data['cleanup']:
        require(item['removed'] is True and item['absent'] is True and item['consumers']==[],
                'unfinished native retirement')
    for item in r.data['files']:
        rt.same(r.norm(r.regular(r.physical(item['path']))),item['text'],'retained bytes changed')
    # Atomic receipts and live guards are the evidence boundary. This is not a
    # global range certificate or an independent reconstruction of target code.
    r.data['status']=PASSED; r.save()


def main(argv=None):
    parser=argparse.ArgumentParser(description=__doc__)
    for name in ('artifacts','source-revision','fixture-revision','core-tools-built-from','build-report','lake'):
        parser.add_argument('--'+name,required=True,
            type=Path if name in ('artifacts','build-report') else str)
    parser.add_argument('--phase',choices=('baseline','candidate'),required=True)
    parser.add_argument('--cc',default='clang'); args=parser.parse_args(argv)
    retirement=load(ROOT/POSITIVE,'_latch_reviewed_retirement')
    rt=retirement.rt
    for name in ('source_revision','fixture_revision','core_tools_built_from'): rt.immutable(getattr(args,name))
    processes=load(ROOT/PROCESS,'_latch_public_processes')
    abi=load(ROOT/ABI,'_latch_public_scalar_ABI')
    tools=dict(python=rt.executable(sys.executable),lake=rt.executable(args.lake),cc=rt.executable(args.cc))
    r=receiver_class(retirement)(args,tools,processes,abi); r.rt=rt; error=None
    try:
        r.guard('initial'); r.setup(); execute(r)
    except BaseException as exc:
        error=exc; r.fail(exc,getattr(r,'current_stage','setup'))
    finally:
        for binary in r.owned:
            if binary.exists() or binary.is_symlink():
                try: r.retire(binary,'failure-finalization')
                except BaseException as exc:
                    if error is None: error=exc
                    r.fail(exc,'cleanup')
        r.data['remaining_outputs']=[r.norm(p) for p in r.owned if p.exists() or p.is_symlink()]
        r.data['recovered_bytes']=sum(x['bytes'] for x in r.data['cleanup'])
        r.data['recovered_allocated_bytes']=sum(x['allocated_bytes'] for x in r.data['cleanup'])
        try: r.guard('final')
        except BaseException as exc:
            if error is None: error=exc
            r.fail(exc,'final-guard')
        r.save()
    if error is not None: raise error
    try: finish(r)
    except BaseException as exc: r.fail(exc,'completion'); raise
    print(json.dumps(dict(status=PASSED,coverage=r.data['coverage'],
        recovered_allocated_bytes=r.data['recovered_allocated_bytes'])))
    return 0


if __name__=='__main__': raise SystemExit(main())
