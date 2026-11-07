#!/usr/bin/env python3
"""Prospective #316 receiver. Source-only draft; NEW Core approvals are pending.

Never calls #313 preflight/admissions/setup/finish. Read README.md before use.
Root must promote/freeze this file and packet.py and independently select the
new actual-build approval/intake before any target. No automatic Core rebuild.
"""
import argparse
from copy import deepcopy
import hashlib
import importlib.util
import json
import os
from pathlib import Path
import sys

sys.dont_write_bytecode = True
ROOT = next(p for p in Path(__file__).resolve().parents if (p/'surface/AGENTS.md').is_file())
HERE = 'surface/tests/pattern-in-scope/'
LEGACY = 'surface/tests/pattern-scope-composition/replay.py'
HELPER_GIT = 'ce8f679340fcfc4578ff39afe102248c9376bd9c'
HELPER_BLOB = '9b169e01e138f52d4d264a12384586e24e044145'
APPROVAL_PATH = HERE+'build-approval.json'
INTAKE_PATH = HERE+'core-intake.json'
CRITICAL_INPUTS = (
    'core/Vive','core/runtime','core/tools','core/FrontendMain.lean','core/NativeMain.lean',
    'core/HostOwnMain.lean','core/PackageMain.lean','core/Vive.lean','core/lakefile.toml',
    'core/lake-manifest.json','core/lean-toolchain','core/std/structural_keys.vive',
    'core/std/byte_scans.vive','core/std/byte_search.vive','core/std/word_byte_lanes.vive',
    'core/std/ieee_bits.vive','core/ViveKeySource.lean','core/ViveScanSources.lean')


def need(value, message):
    if not value:
        raise ValueError(message)


def load(path, name, raw):
    need(path.resolve()==path and name not in sys.modules, 'redirected/reused receiver helper')
    module=importlib.util.module_from_spec(importlib.util.spec_from_file_location(name,path))
    sys.modules[name]=module
    exec(compile(raw,str(path),'exec',dont_inherit=True,optimize=sys.flags.optimize),module.__dict__)
    return module


def factory(args, old):
    """Only the decoupled guarded recorder/retirement initializer is reused."""
    h={key:old.checked_helper(path,'_inside_scope_'+key,HELPER_GIT) for key,path in old.HELPERS.items()}
    rt=h['positive'].rt
    Base=h['latch'].receiver_class(h['positive'])
    class Receipt(Base):
        def binary_identity(self,path):
            value=old.identity(path)
            need(value[-2:]==[os.getuid(),1], 'unsafe owned output')
            return value

        def fail(self,error,stage):
            super().fail(error,stage)
            self.data['status']='failed-pattern-in-scope-replay';self.save()

        def guard(self,phase,native=None):
            old.same(self.git('rev-parse','HEAD').strip(),args.source_revision,'producing HEAD changed')
            if native is not None:
                need(native in self.binary_facts and native not in self.retired,'unregistered native execution')
                old.same(old.identity(native),self.binary_facts[native],'completed native ELF changed')
            old.same(self.git('status','--porcelain','--untracked-files='+('no' if native else 'normal')),
                     '', 'dirty qualification source')
            rt.no_initializers()
            for path,value in self.identities.items():old.same(old.identity(path),value,'tool/input identity changed')
            for path,value in self.protected.items():old.same(self.regular(path),value,'protected bytes changed')
            for path,value in self.binary_facts.items():
                if path not in self.retired:old.same(old.identity(path),value,'owned ELF changed')
            self.data['guards'].append(dict(phase=phase,untracked='source-boundary-sampled' if native else 'full'))
            self.save()
    args.fixture_revision='6e5e919bb606f3e077a5bf39064daff8a24f441d'
    args.core_tools_built_from='pending-independent-Root-selection'
    args.phase='pattern-in-scope'
    tools=dict(python=rt.executable(sys.executable),lake=rt.executable(args.lake),
               lean=rt.executable(str(Path(args.lake).parent/'lean')),cc=rt.executable(args.cc))
    r=Receipt(args,tools,h['process'],h['abi']);r.identities={};r.h.update(h)
    r.data.update(format='pattern-in-scope-replay/1',status='preflight-runtime-pending',
        provider_profiles={},units=[],admissions=[],observations=[],planned=None,
        fixture_pins=dict(base='6e5e919bb606f3e077a5bf39064daff8a24f441d',
                          additions='e7a1f0930b4b80114d247baf059f9fe0b2097466'),
        source_python_optimization=sys.flags.optimize,
        limits='Informed finite Source composition histories. Saved raw prerequisites do not approve current tools. '
          'No helper-call trace, clone-allocation instrument, sealed authority, full Core static parity, native theorem, '
          'normal CLI/editor, heldout, token, performance, deployment or whole-agent claim.',
        runtime_trust='Ordinary Python/Lake/Lean/Clang installation, compiled Lean modules, OS/shared libraries; '
          'full clean source at each source/tool boundary and final, tracked-only at immutable registered native ELF calls.')
    for path in tools.values():
        p=Path(path).resolve();r.identities[p]=old.identity(p)
    try:
        r.guard('initial')
        for path in [*old.HELPERS.values(),LEGACY,old.OLD+'runtime.py',old.ADIR+'adapters.py',
                     old.OLD+'reference.py','surface/tests/results/Reference.lean']:
            r.bind(HELPER_GIT,path);r.bind(args.source_revision,path)
        for path in (HERE+'replay.py',HERE+'packet.py'):
            r.bind(args.source_revision,path)
    except BaseException as error:
        r.fail(error,'initial-source-helper-preflight');raise
    return r


def driver_class(old):
    class Replay(old.Replay):
        def __init__(self,args):
            self.args=args;self.r=factory(args,old);self.rt=self.r.h['positive'].rt
            self.stage='preflight';self.validated=[]
            self.env={k:os.environ[k] for k in ('PATH','HOME','LANG','LD_LIBRARY_PATH','TMPDIR') if k in os.environ}
            self.env.update(PATH=str(Path(self.r.tools['lake']).parent)+':/usr/sbin:/usr/bin:/bin',
                LC_ALL='C.UTF-8',TZ='UTC',PYTHONDONTWRITEBYTECODE='1',LEAN_NUM_THREADS='1')
            self.r.data['selected_environment']=self.env
            self.packet_helper=None

        def frozen(self,revision,path):
            # Shared declaring sources are one retained artifact, even when
            # two approved provider closures refer to the exact same object.
            text=self.r.git('show',revision+':'+path)
            target=self.r.out/'inputs'/revision/path
            if target in self.r.protected:
                old.same(self.r.protected[target],text,'shared frozen object differs')
                old.same(self.r.regular(target),text,'retained shared frozen input changed')
            else:
                self.keep(target,text,'Git-frozen-input')
            return text

        def input(self,pin,relative):
            path=HERE+relative;self.r.bind(pin,path)
            return self.rt.decode(self.frozen(pin,path))

        def approval(self,pin,path,expected):
            self.rt.immutable(pin);self.rt.immutable(expected)
            text=self.frozen(pin,path)
            need(old.blob(text.encode())==expected,'wrong externally Root-selected approval blob')
            return self.rt.decode(text)

        def preflight(self):
            a=self.args;r=self.r;same=old.same
            need(sys.platform.startswith('linux'),'physical FILE/retirement receiver requires Linux')
            self.rt.immutable(a.source_revision)
            path=ROOT/HERE/'packet.py'
            self.packet_helper=load(path,'_inside_scope_packet',old.git('show',a.source_revision+':'+HERE+'packet.py'))
            # These fixed-path schemas are PROPOSED until Root's future actual
            # build/intake is independently reviewed/frozen. No old fallback.
            authority=self.approval(a.build_approval_git,APPROVAL_PATH,a.build_approval_blob)
            same([authority['schema'],authority['status']],
                 ['pattern-in-scope-build-approval/1','Root-approved-completed-actual-build'],'new build authority absent')
            review=self.approval(a.core_review_git,INTAKE_PATH,a.core_review_blob)
            same([review['schema'],review['status']],
                 ['pattern-in-scope-Core-source-correspondence/1','Root-approved-exact-fresh-build'],'new Core intake absent')
            approved=authority['build'];build_pin=approved['revision'];self.rt.immutable(build_pin)
            same([review[k] for k in ('actual_build_revision','actual_build_approval_git','actual_build_core_tree')],
                 [build_pin,a.build_approval_git,approved['core_tree']],'new intake/build approval mismatch')
            same(r.git('rev-parse',a.source_revision+':core').strip(),approved['core_tree'],'current Core not exact approved build tree')
            same(r.git('rev-parse',build_pin+':core').strip(),approved['core_tree'],'actual build Core tree differs')
            same(review['changed_paths'],[],'this receiver admits no post-build Core delta')
            same(r.git('diff','--name-only','--no-renames',build_pin,a.source_revision,'--','core').splitlines(),[],
                 'new Core sources exceed exact build approval')
            raw=a.build_report.read_bytes()
            need(old.blob(raw)==approved['report_blob']==review['build_report_blob'],'wrong exact actual build report')
            # Only this exact independently approved build object may contain
            # elapsed floats. Outcome/fixture/word JSON stays the strict codec.
            build=json.loads(raw)
            same([build[k] for k in ('schema','revision','core_tree','status','exit_code','first_failure')],
                 ['Vive-actual-Core-build/1',build_pin,approved['core_tree'],'passed',0,None],'actual build incomplete')
            for key in ('command','environment','tool_artifacts'):same(build[key],approved[key],'actual build '+key+' differs')
            same(build['command'],[r.tools['lake'],'build','Vive','vive','declarations','nativeC'],
                 'wrong exact ordered actual build targets')
            same([build['admission_approval'],build['theorem_audit']],[False,'not-run'],
                 'build receipt must not stand in for separate admission/audit approval')
            same([row['path'] for row in build['critical_inputs']],list(CRITICAL_INPUTS),
                 'actual build critical18 inventory differs')
            for row in build['critical_inputs']:
                metadata,path=r.git('ls-tree',build_pin,'--',row['path']).strip().split('\t')
                mode,kind,obj=metadata.split()
                same([row[k] for k in ('path','mode','kind','object')],[path,mode,kind,obj],
                     'critical input Git record differs')
                if kind=='blob':
                    same([row['file']['path'],row['file']['blob']],[str(ROOT/path),obj],
                         'critical input file fact differs from build Git object')
            same(build['tracked_core_inputs'],r.git('ls-tree','-r',build_pin,'--','core').splitlines(),
                 'complete actual Core input object/mode inventory differs')
            same(build['source_paths'],r.git('ls-tree','-r','--name-only',build_pin,'--','core').splitlines(),'actual build source inventory')
            need(len(build['commands'])==1,'actual build actor inventory')
            command=build['commands'][0]
            same([command['launched'],command['completed']],[True,True],
                 'actual build actor did not launch and complete')
            same([command[k] for k in ('argv','cwd','outcome','returncode')],
                 [approved['command'],approved['cwd'],'completed',0],'actual build command incomplete')
            same([approved['cwd'],build['target_directory']],[str(ROOT/'core'),str(ROOT/'core/.lake/build')],'wrong actual build roots')
            for key in ('stdout','stderr'):
                stream=command[key]
                need(type(stream['bytes']) is int and stream['bytes']>=0 and
                     type(stream['identity']) is list and len(stream['identity'])==6,'actual build stream metadata incomplete')
                self.rt.immutable(stream['blob'])
            self.actual_elfs={}
            need(len(approved['tool_artifacts'])==3,'actual tool inventory is not three ordered tools')
            for name,expected in zip(('vive','declarations','nativeC'),approved['tool_artifacts']):
                path=ROOT/'core/.lake/build/bin'/name
                same(r.h['focus'].elf(path),expected,'actual Core ELF differs from new build approval')
                self.actual_elfs[path]=expected;r.identities[path]=old.identity(path)
            same(review['tool_artifacts'],[dict(path='core/.lake/build/bin/'+n,bytes=e['bytes'],blob=e['blob'])
                for n,e in zip(('vive','declarations','nativeC'),approved['tool_artifacts'])],'new intake ELF projection differs')
            self.keep(r.out/'actual-build.json',raw.decode('utf-8'),'fixed-approved-actual-build')
            r.identities[a.build_report]=old.identity(a.build_report)
            a.core_tools_built_from=build_pin;r.data['core_tools_built_from']=build_pin
            self.review=review;r.data['Core_source_correspondence']=review
            p=self.packet_helper
            self.packet=self.input(p.BASE,'cases.json');api=self.input(p.BASE,'api.json')
            additions=self.input(p.ADDITIONS,'additions/cases.json');additional_api=self.input(p.ADDITIONS,'additions/api.json')
            self.groups=p.groups(self.packet,api,additions,additional_api,same,need,r.h['codec'])
            self.refusals=p.refusals(self.input(p.BASE,'refusals.json'),self.input(p.ADDITIONS,'additions/admission.json'),a.variant_refusal)
            for group in self.groups:r.bind(group['fixture_git'],HERE+group['source'])
            for row in self.refusals:r.bind(p.ADDITIONS if row['id'].startswith('A') else p.BASE,HERE+row['source'])
            self.labels=p.actor_labels(self.groups,self.refusals,a.variant_refusal)
            same(len(self.labels),2612 if a.variant_refusal else 2607,'bounded actor plan changed')
            need(len(set(self.labels))==len(self.labels),'duplicate actor labels')
            self.keep(r.out/'plan.json',json.dumps(self.labels,indent=2)+'\n','pretarget-exact-actor-labels')
            r.data['planned']=dict(target_actors=len(self.labels),Sources=34,units=80,Reference=352,native=704,
                owned_ELFs=160,full_APIs=34,selected_APIs=40,grant_refusals=240,variant_refusal=a.variant_refusal)
            for path in (old.ADIR+'adapters.py',old.OLD+'reference.py'):
                self.keep(r.out/'adapter-tree'/path,self.frozen(old.ADAPTER,path),'qualified-raw-leaf-helper')
            self.adapter=old.checked_loaded(r.out/'adapter-tree'/old.ADIR/'adapters.py','_inside_scope_raw_adapter')
            need(Path(self.adapter._legacy.__file__).resolve()==r.out/'adapter-tree'/old.OLD/'reference.py','wrong raw helper origin')
            self.observer=r.out/'observer-tree'/old.ADIR/'observer.c'
            for path in (old.ADIR+'observer.c',old.OLD+'observer.c'):
                self.keep(r.out/'observer-tree'/path,self.frozen(old.ADAPTER,path),'qualified-physical-FILE-observer')
            self.transport=self.keep(r.out/'transport/result.c',self.frozen(old.TRANSPORT,old.SCOPES+'transport/result.c'),'typed-Result2-transport')
            values={}
            for name,path,expected in [('reader',a.reader_report,'7e6f2b98b099dfd50b73e3fd4e8b9c6ec6b45669'),
                                       ('transport',a.transport_report,'d39e08c1e746bd6e37398e13503ea8e2f7b9c302')]:
                value=path.read_bytes();need(old.blob(value)==expected,'wrong fixed historical '+name+' report')
                self.keep(r.out/'prerequisites'/(name+'.json'),value.decode('utf-8'),'fixed-historical-prerequisite')
                r.identities[path]=old.identity(path);values[name]=json.loads(value)
            r.h['prerequisites'].reader(values['reader'],r.h['positive'],self.adapter,ROOT)
            r.h['prerequisites'].transport(values['transport'],r.h['transport_gate'],ROOT)
            r.data['prerequisites']=dict(reader='pure-recount-historical5d',Result2='pure-recount-historicald9',historical_tools='record-only')
            if a.authority_only:
                r.guard('authority-only-final')
                need(r.data['commands']==[] and r.owned==[], 'authority-only preflight launched a target')
                r.data.update(status='passed-pattern-in-scope-authority-preflight',counts_executed=False,
                    completed_actors=0,validated_actors=0,remaining_outputs=[])
                r.save()
                return
            self.prepare_current_providers();r.data['status']='running';r.save()

        def prepare_current_providers(self):
            r=self.r;self.providers={};tree=r.out/'provider-tree'
            names=['reader']+(['variant'] if self.args.variant_refusal else [])
            profiles=self.review['provider_profiles']
            need(set(profiles)<=set(('reader','variant')) and set(names)<=set(profiles),'incomplete/unreviewed provider profiles')
            for name in names:
                offered=profiles[name];closure=[]
                for row in offered['closure']:
                    if row['kind']=='import-only-materialization':
                        need(name=='variant','unexpected provider transformation')
                        self.rt.relative(row['path']);self.rt.relative(row['target_repository_path'])
                        template=self.frozen(row['source_git'],row['template_path'])
                        need(old.blob(template.encode())==row['template_blob'] and
                             template.count('@QUALIFIED_VARIANT_PROVIDER@')==1,'variant frozen template differs')
                        old.same([len(row['qualified_text'].encode()),old.blob(row['qualified_text'].encode())],
                                 [row['bytes'],row['blob']],'qualified historical variant root differs')
                        old.same(template.replace('@QUALIFIED_VARIANT_PROVIDER@',row['qualified_relative_import']),
                                 row['qualified_text'],'variant root differs beyond one import token')
                        path=tree/row['path'];target=tree/row['target_repository_path']
                        replacement=os.path.relpath(target,path.parent)
                        need((path.parent/replacement).resolve()==target,'variant import relocation escaped')
                        text=template.replace('@QUALIFIED_VARIANT_PROVIDER@',replacement)
                        r.data['variant_import_projection']=dict(template=row['template_path'],replacement=replacement,
                            bytes=len(text.encode()),blob=old.blob(text.encode()))
                    else:
                        need(row['kind'] in ('contract-copy','repository'),'unknown closure member kind')
                        self.rt.relative(row['path']);r.bind(row['source_git'],row['path'])
                        text=self.frozen(row['source_git'],row['path'])
                        old.same([len(text.encode()),old.blob(text.encode())],[row['bytes'],row['blob']],'provider closure bytes')
                        old.same(r.git('ls-tree',row['source_git'],'--',row['path']).split()[0],row['mode'],'provider closure mode')
                        path=tree/row['path']
                    if path in r.protected:old.same(r.protected[path],text,'shared provider member differs')
                    else:self.keep(path,text,'complete-approved-provider-member')
                    closure.append((path,text))
                root=tree/offered['root']['path']
                need(len(closure)==offered['source_count'] and closure[0][0]==root,'complete ordered provider closure differs')
                if name=='reader':
                    old.same(len(closure),1,'Reader closure must remain one file')
                    old.same(old.blob(closure[0][1].encode()),'aa3cdb92e5f1d93ce57dcd991b9fdff7f07fb614','Reader not frozen7a9')
                self.check(root,'provider-'+name+'-check')
                snap=self.snapshot(root,'provider-'+name+'-snapshot',closure)
                canonical=(json.dumps(snap['interface'],sort_keys=True,ensure_ascii=False,separators=(',',':'),allow_nan=False)+'\n').encode()
                old.same([len(canonical),old.blob(canonical),hashlib.sha256(canonical).hexdigest()],
                         [offered['interface'][k] for k in ('bytes','blob','sha256')],'complete approved provider interface differs')
                self.valid()
                self.providers[name]=dict(root=root,closure=closure,interface=snap['interface'],
                    snapshot=r.out/'snapshots'/('provider-'+name+'-snapshot.json'))
                r.data['provider_profiles'][name]=dict(root=str(root),sources=[[str(p),t] for p,t in closure],interface=deepcopy(snap['interface']))
            self.reader=self.providers['reader']['root'];r.h['codec'].provider_abi(self.providers['reader']['interface'],'reader')

        def admissions(self):
            for row in self.refusals:
                variant=row['profile']=='variant';done=self.source('check',ROOT/HERE/row['source'],row['profile'],
                    'admission-'+row['id'],variant=variant)
                need(done.returncode==2 and not done.stdout,'expected structured Source refusal')
                value=self.rt.decode(done.stderr.decode());old.same(value['status'],'rejected','missing refusal')
                for key,expected in row['expected'].items():
                    if key=='admission':continue
                    old.same(value['token_text'] if key=='token_text' else value['diagnostic'][key],expected,'independent refusal anchor/cause')
                if variant:
                    need(value.get('actual_VariantCall_before_check') and value['token_text']=='Displaced' and
                         'variant-backed' in value['diagnostic']['message'],'R07 lacks genuine matched VariantCall cause')
                self.r.data['admissions'].append(dict(case=row['id'],actual=value));self.valid()

        def runtime(self):
            r=self.r;seen=set();p=self.providers['reader']
            for i,g in enumerate(self.groups,1):
                source=ROOT/HERE/g['source']
                if g['source'] not in seen:
                    value=self.rt.decode(self.success(self.source('check',source,'reader','source-'+str(i)+'-check')))
                    old.same(value,{**g['check_literal'],'ownership_validated':True,'experimental_word_outcomes':False},'complete Source check differs')
                    self.valid()
                    value=self.rt.decode(self.success(self.source('api',source,'reader','source-'+str(i)+'-full-api')))
                    old.same(value,g['full_api'],'complete full Source API differs');self.valid();seen.add(g['source'])
                value=self.rt.decode(self.success(self.source('api',source,'reader','source-'+str(i)+'-selected-api',entry=g['entry'])))
                old.same(value,g['selected_api'],'complete selected Source API differs');self.valid()
                for style in ('inline','shared'):
                    label='unit-%02d-%s'%(i,style);directory=r.out/label;directory.mkdir()
                    core=directory/'client.vive'
                    value=self.rt.decode(self.success(self.source('emit',source,'reader',label+'-emit',entry=g['entry'],style=style,output=core)))
                    old.same(value,dict(status='emitted',core_admission='not-run',experimental_word_outcomes=False),'emission status differs');self.valid()
                    r.retain(core,role='fresh-Source-Core');r.retain(core.with_suffix('.map.json'),role='complete-fresh-Source-map')
                    self.check(core,label+'-check')
                    snap=self.snapshot(core,label+'-snapshot',[(core,core.read_text()),*p['closure']])
                    self.validate_product(snap,'reader',1,style);self.valid()
                    unit=dict(id=label,source=g['source'],profile='reader',entry=g['entry'],policy=g['policy'],
                        treatment=g['treatment'],cohort=g['cohort'],style=style,core=str(core),rows=deepcopy(g['rows']))
                    r.data['units'].append(unit);r.save()
                    for n,row in enumerate(g['rows'],1):
                        self.reference(unit,row,n,core,p,directory)
                        old.same(r.data['observations'][-1]['actual'],[row['literal_reference']],'complete manual Reference literal differs')
                    export=[ROOT/'core/.lake/build/bin/nativeC','export',core,'surface_export','vive_r2_entry']
                    for suffix,grant in [('missing',None),('Source',source),('importing',core)]:
                        done=self.run(label+'-denial-'+suffix,export+([] if grant is None else ['--trust-foreign-module',grant]))
                        need(done.returncode==1 and not done.stdout and b'requires host trust' in done.stderr,'grant denial cause');self.valid()
                    generated=self.success(self.run(label+'-export',export+['--trust-foreign-module',self.reader]))
                    r.h['codec'].check_c_abi(generated,1);self.valid()
                    cfile=self.keep(directory/'generated.c',generated,'actual-complete-typed-Result2-C')
                    for mode,flags in old.MODES.items():
                        binary=directory/('native-'+mode)
                        argv=[r.tools['cc'],'-std=c11',*flags,'-Werror=implicit-function-declaration','-Werror=incompatible-pointer-types',
                            '-DVIVE_OBSERVER_REPORT','-DVIVE_R2_INPUT_WORDS=1','-I',ROOT/'core/runtime',cfile,self.transport,self.observer,'-o',binary]
                        old.same(self.success(self.run(label+'-'+mode+'-build',argv,binary=binary,timeout=300)),'','unexpected Clang stdout');self.valid()
                        unit.setdefault('native_ELFs',[]).append(r.h['focus'].elf(binary));r.save()
                        for n,row in enumerate(g['rows'],1):
                            actual=self.rt.decode(self.success(self.run(label+'-'+mode+'-'+str(n),[binary,*row['literal_native_arguments']],
                                binary=binary,native=True,timeout=30)))
                            old.same(actual,row['literal_native'],'complete frozen native physical/custody/events/sentinels differ')
                            r.h['codec'].check_native(actual,row,'result')
                            r.data['observations'].append(dict(backend='native',unit=label,mode=mode,history=row['id'],actual=actual));self.valid()
                        old.same(r.h['focus'].elf(binary),unit['native_ELFs'][-1],'owned ELF bytes changed');r.retire(binary,self.stage)

        def finish(self):
            r=self.r
            old.same([sum(o['backend']==b for o in r.data['observations']) for b in ('Reference','native')],[352,704],'incomplete independent runtime matrix')
            old.same([len(r.data['units']),len(r.owned),len(r.retired)],[80,160,160],'incomplete units/builds/retirements')
            for name,p in self.providers.items():
                self.check(p['root'],'provider-'+name+'-final-check')
                snap=self.snapshot(p['root'],'provider-'+name+'-final-snapshot',p['closure'])
                old.same(snap['interface'],p['interface'],'final full interface changed');self.valid()
            for path,value in self.actual_elfs.items():old.same(r.h['focus'].elf(path),value,'final actual Core ELF differs')
            old.same([x['label'] for x in r.data['commands']],self.labels,'complete exact actor plan differs')
            need(all(x['validated'] is True for x in r.data['commands']) and len(self.validated)==len(self.labels),'incomplete validation')
            r.guard('final');r.data.update(status='passed-pattern-in-scope-replay',counts_executed=True,
                completed_actors=len(self.labels),validated_actors=len(self.validated),remaining_outputs=[]);r.save()
    return Replay


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    for name in ('source-revision','lake','build-approval-git','build-approval-blob','core-review-git','core-review-blob'):
        parser.add_argument('--'+name,required=True)
    for name in ('build-report','reader-report','transport-report','artifacts'):
        parser.add_argument('--'+name,required=True,type=Path)
    parser.add_argument('--cc',default='/usr/sbin/clang');parser.add_argument('--variant-refusal',action='store_true')
    parser.add_argument('--authority-only',action='store_true')
    args=parser.parse_args()
    need(Path(__file__).resolve()==ROOT/HERE/'replay.py','promote/freeze this receiver before use')
    import subprocess
    done=subprocess.run(['git','show',HELPER_GIT+':'+LEGACY],cwd=ROOT,capture_output=True,timeout=60)
    need(done.returncode==0 and not done.stderr,'frozen helper read failed')
    raw=done.stdout
    need(hashlib.sha1(b'blob '+str(len(raw)).encode()+b'\0'+raw).hexdigest()==HELPER_BLOB and
         (ROOT/LEGACY).read_bytes()==raw,'reused stable helper is not the frozen ce8f object')
    old=load(ROOT/LEGACY,'_inside_scope_stable_replay',raw)
    driver=None;failure=None
    try:
        driver=driver_class(old)(args);driver.preflight()
        if not args.authority_only:
            driver.admissions();driver.runtime();driver.finish()
    except BaseException as error:
        failure=error
        if driver is not None:driver.r.fail(error,driver.stage)
    finally:
        if driver is not None:
            r=driver.r
            for binary in r.owned:
                if binary in r.retired:continue
                try:r.retire(binary,'outer-cleanup')
                except BaseException as error:r.fail(error,'owned-output-cleanup');failure=failure or error
            r.data['remaining_outputs']=[r.norm(b) for b in r.owned if b.exists() or b.is_symlink()]
            if r.data['remaining_outputs']:
                error=ValueError('owned outputs remain after completed consumers/cleanup')
                r.fail(error,'owned-output-cleanup');failure=failure or error
            r.save()
    if failure is not None:raise failure
    print('passed-pattern-in-scope-authority-preflight' if args.authority_only else 'passed-pattern-in-scope-replay');return 0


if __name__=='__main__':
    sys.exit(main())
